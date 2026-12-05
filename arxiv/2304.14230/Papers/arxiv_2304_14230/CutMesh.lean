module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Papers.arxiv_2304_14230.StokesOperators

import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Unfitted Simplicial Meshes, Cut Elements, Hausdorff Boundary Integrals, and Macroelements

This module formalizes the geometric mesh infrastructure from Sections 2.1–2.2 and Section 6.1 of
Frachon, Nilsson, and Zahedi (`arXiv:2304.14230v1`) on canonical `Affine.Triangle ℝ Vec2` and
1-dimensional Euclidean Hausdorff measure `μHE[1]`:

1. **Interior mesh edges (`MeshEdge2D`)**: shared segments `F = T^+ ∩ T^- = [p_0, p_1]` with
   unit tangent `\mathbf{t}_F`, unit normal `\mathbf{n}_F` satisfying
   `\mathrm{rot}_{\pi/2}(\mathbf{n}_F) = \mathbf{t}_F`, and 1D Hausdorff edge inner product
   `edgeInner`.
2. **Active triangulation (`CutMesh2D`)**: background mesh `\mathcal{T}_{0,h}`, physical fluid
   domain `\Omega \subseteq \Omega_0`, active elements `\mathcal{T}_h` (`eq. (5)`), active
   domain `\Omega_{\mathcal{T}_h}` (`eq. (6)`), cut elements `\mathcal{G}_h` (`eq. (8)`),
   ghost-penalty facet sets `\mathcal{F}_h` and `\mathcal{F}_{h,\partial\Omega}`, and additive
   decomposition of `\Omega`-integrals over `\mathcal{T}_h`.
3. **Cut boundary geometry (`IsAdmissibleCutBoundary`)**: 1D Hausdorff integration over
   `T ∩ \partial\Omega` and `\partial\Omega`, outward unit normal `\mathbf{n}`, and
   counterclockwise tangent `\mathbf{t} = \mathrm{rot}_{\pi/2}(\mathbf{n})`.
4. **Macroelement partitions (`MacroElement2D`, `MacroElementPartition2D`)**: large-intersection
   elements `\mathcal{T}_H` (`\label{eq:largeel}`) and connected macroelement patches
   `\mathcal{M}_h` (`Section 6.1`).

## Main declarations

* `MeshEdge2D`, `MeshEdge2D.length`, `MeshEdge2D.tangent`, `MeshEdge2D.normal`,
  `MeshEdge2D.rotQuarterFinTwoₗᵢ_normal_eq_tangent`, `edgeInner`,
  `edgeInner_self_eq_zero_iff_eqOn`.
* `activeTriangulation`, `activeDomain`, `elemDiam`, `CutMesh2D`,
  `CutMesh2D.omega_subset_activeDomain`, `CutMesh2D.integral_omega_eq_sum`,
  `CutMesh2D.ghostEdges`, `CutMesh2D.bdryGhostEdges`.
* `bdryTangent`, `bdryCellInner`, `bdryInner`, `IsAdmissibleCutBoundary`,
  `IsAdmissibleCutBoundary.bdryInner_eq_setIntegral`.
* `CutMesh2D.largeElems`, `MacroElement2D`, `MacroElement2D.intEdges`,
  `MacroElementPartition2D`.

## Source correspondence

* `Mesh.tex` (`\label{sec:mesh_struct}`, eqs. `(4)`–`(14)`):
  `MeshEdge2D`, `activeTriangulation`, `activeDomain`, `CutMesh2D`, `CutMesh2D.ghostEdges`,
  `CutMesh2D.bdryGhostEdges`, `bdryTangent`, `bdryCellInner`, `bdryInner`.
* `NumericalMethods.tex` (`Section 6.1`, `\label{eq:largeel}`):
  `CutMesh2D.largeElems`, `MacroElement2D`, `MacroElementPartition2D`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Interior Mesh Edges and 1D Hausdorff Edge Inner Products -/

/-- An interior edge `F = \partial T^+ \cap \partial T^-` shared by two distinct active triangles
`posElem` and `negElem`, equipped with a fixed unit normal `\mathbf{n}_F` and unit tangent
`\mathbf{t}_F` obtained by rotating `\mathbf{n}_F` counterclockwise by `\pi/2` (Section 2.2). -/
structure MeshEdge2D where
  /-- First endpoint `p_0` of the edge segment. -/
  p0 : Vec2
  /-- Second endpoint `p_1` of the edge segment. -/
  p1 : Vec2
  /-- Non-degeneracy of the edge segment (`|F| > 0`). -/
  endpoints_ne : p0 ≠ p1
  /-- Positive-side active triangle `T^+` in `\llbracket p \rrbracket`. -/
  posElem : Affine.Triangle ℝ Vec2
  /-- Negative-side active triangle `T^-` in `\llbracket p \rrbracket`. -/
  negElem : Affine.Triangle ℝ Vec2
  /-- Distinctness of the two adjacent triangles. -/
  elems_ne : posElem ≠ negElem
  /-- Shared closed edge `T^+ \cap T^- = [p_0, p_1]`. -/
  shared_segment : posElem.closedInterior ∩ negElem.closedInterior = segment ℝ p0 p1

/-- Euclidean length `|F| = \mathrm{dist}(p_0, p_1) > 0` of an interior mesh edge. -/
noncomputable def MeshEdge2D.length (e : MeshEdge2D) : ℝ :=
  dist e.p0 e.p1

lemma MeshEdge2D.length_def (e : MeshEdge2D) : e.length = dist e.p0 e.p1 := by
  rw [MeshEdge2D.length]

lemma MeshEdge2D.length_pos (e : MeshEdge2D) : 0 < e.length :=
  dist_pos.mpr e.endpoints_ne

lemma MeshEdge2D.length_ne_zero (e : MeshEdge2D) : e.length ≠ 0 :=
  e.length_pos.ne'

/-- Unit tangent vector `\mathbf{t}_F = |F|^{-1}(p_1 - p_0)` along `e`. -/
noncomputable def MeshEdge2D.tangent (e : MeshEdge2D) : Vec2 :=
  (e.length)⁻¹ • (e.p1 - e.p0)

/-- Unit normal vector `\mathbf{n}_F` to `e` such that `\mathbf{t}_F` is the counterclockwise
rotation by `\pi/2` of `\mathbf{n}_F` (`Mesh.tex:80`). -/
noncomputable def MeshEdge2D.normal (e : MeshEdge2D) : Vec2 :=
  vec2 (e.tangent 1) (-e.tangent 0)

lemma MeshEdge2D.tangent_def (e : MeshEdge2D) :
    e.tangent = (e.length)⁻¹ • (e.p1 - e.p0) := by rw [MeshEdge2D.tangent]

lemma MeshEdge2D.normal_def (e : MeshEdge2D) :
    e.normal = vec2 (e.tangent 1) (-e.tangent 0) := by rw [MeshEdge2D.normal]

@[simp] lemma MeshEdge2D.normal_zero (e : MeshEdge2D) : e.normal 0 = e.tangent 1 := by
  rw [MeshEdge2D.normal_def, vec2_zero]

@[simp] lemma MeshEdge2D.normal_one (e : MeshEdge2D) : e.normal 1 = -e.tangent 0 := by
  rw [MeshEdge2D.normal_def, vec2_one]

/-- Counterclockwise rotation by `\pi/2` maps `\mathbf{n}_F` to `\mathbf{t}_F` (`Mesh.tex:80`). -/
theorem MeshEdge2D.rotQuarterFinTwoₗᵢ_normal_eq_tangent (e : MeshEdge2D) :
    EuclideanSpace.rotQuarterFinTwoₗᵢ e.normal = e.tangent := by
  ext i
  fin_cases i
  · simp [EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero]
  · simp [EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]

/-- The edge tangent `\mathbf{t}_F` has Euclidean unit norm. -/
theorem MeshEdge2D.norm_tangent (e : MeshEdge2D) : ‖e.tangent‖ = 1 := by
  rw [MeshEdge2D.tangent_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr e.length_pos), ← dist_eq_norm',
    ← MeshEdge2D.length_def, inv_mul_cancel₀ e.length_ne_zero]

/-- The edge normal `\mathbf{n}_F` has Euclidean unit norm. -/
theorem MeshEdge2D.norm_normal (e : MeshEdge2D) : ‖e.normal‖ = 1 := by
  have hnorm : ‖EuclideanSpace.rotQuarterFinTwoₗᵢ e.normal‖ = ‖e.normal‖ :=
    LinearIsometryEquiv.norm_map _ _
  rw [← hnorm, MeshEdge2D.rotQuarterFinTwoₗᵢ_normal_eq_tangent, e.norm_tangent]

/-- The edge normal `\mathbf{n}_F` and tangent `\mathbf{t}_F` are orthogonal. -/
theorem MeshEdge2D.inner_normal_tangent (e : MeshEdge2D) : ⟪e.normal, e.tangent⟫_ℝ = 0 := by
  rw [inner_vec2_eq, e.normal_zero, e.normal_one]
  ring

/-- 1-dimensional Hausdorff inner product `(f, g)_F = \int_F f(x) g(x)\,\mathrm{d}s` along an
interior mesh edge `F = [p_0, p_1]` (`\label{eq:innerp}`). -/
noncomputable def edgeInner (e : MeshEdge2D) (f g : Vec2 → ℝ) : ℝ :=
  ∫ x in segment ℝ e.p0 e.p1, f x * g x ∂μHE[1]

lemma edgeInner_def (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    edgeInner e f g = ∫ x in segment ℝ e.p0 e.p1, f x * g x ∂μHE[1] := by rw [edgeInner]

private lemma isCompact_segment_vec2 (x y : Vec2) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image ((continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const))

private lemma euclideanHausdorffMeasure_segment_lt_top (x y : Vec2) :
    (μHE[1] : Measure Vec2) (segment ℝ x y) < ⊤ := by
  rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_segment]
  exact edist_lt_top x y

private lemma integrableOn_segment_of_continuous {f : Vec2 → ℝ} (hf : Continuous f)
    (x y : Vec2) : IntegrableOn f (segment ℝ x y) μHE[1] := by
  obtain ⟨M, hM⟩ := (isCompact_segment_vec2 x y).exists_bound_of_continuousOn hf.continuousOn
  exact Measure.integrableOn_of_bounded (euclideanHausdorffMeasure_segment_lt_top x y).ne
    hf.aestronglyMeasurable
    ((ae_restrict_iff' (isCompact_segment_vec2 x y).measurableSet).mpr
      (Eventually.of_forall fun z hz ↦ hM z hz))

lemma edgeInner_add_left (e : MeshEdge2D) {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    edgeInner e (fun x ↦ f₁ x + f₂ x) g = edgeInner e f₁ g + edgeInner e f₂ g := by
  rw [edgeInner_def, edgeInner_def, edgeInner_def]
  have heq : (fun x ↦ (f₁ x + f₂ x) * g x) = fun x ↦ f₁ x * g x + f₂ x * g x := by
    ext x; ring
  rw [heq]
  exact integral_add (integrableOn_segment_of_continuous (hf₁.mul hg) e.p0 e.p1)
    (integrableOn_segment_of_continuous (hf₂.mul hg) e.p0 e.p1)

lemma edgeInner_smul_left (e : MeshEdge2D) (c : ℝ) (f g : Vec2 → ℝ) :
    edgeInner e (fun x ↦ c * f x) g = c * edgeInner e f g := by
  rw [edgeInner_def, edgeInner_def]
  have heq : (fun x ↦ c * f x * g x) = fun x ↦ c * (f x * g x) := by ext x; ring
  rw [heq, integral_const_mul]

lemma edgeInner_symm (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    edgeInner e f g = edgeInner e g f := by
  rw [edgeInner_def, edgeInner_def]
  have heq : (fun x ↦ f x * g x) = fun x ↦ g x * f x := by ext x; ring
  rw [heq]

@[simp] lemma edgeInner_zero_left (e : MeshEdge2D) (g : Vec2 → ℝ) :
    edgeInner e 0 g = 0 := by
  rw [edgeInner_def]; simp

@[simp] lemma edgeInner_zero_right (e : MeshEdge2D) (f : Vec2 → ℝ) :
    edgeInner e f 0 = 0 := by
  rw [edgeInner_def]; simp

lemma edgeInner_add_right (e : MeshEdge2D) {f g₁ g₂ : Vec2 → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    edgeInner e f (fun x ↦ g₁ x + g₂ x) = edgeInner e f g₁ + edgeInner e f g₂ := by
  rw [edgeInner_symm, edgeInner_add_left e hg₁ hg₂ hf, edgeInner_symm e g₁ f,
    edgeInner_symm e g₂ f]

lemma edgeInner_smul_right (e : MeshEdge2D) (c : ℝ) (f g : Vec2 → ℝ) :
    edgeInner e f (fun x ↦ c * g x) = c * edgeInner e f g := by
  rw [edgeInner_symm, edgeInner_smul_left, edgeInner_symm]

lemma edgeInner_nonneg (e : MeshEdge2D) (f : Vec2 → ℝ) :
    0 ≤ edgeInner e f f := by
  rw [edgeInner_def]
  exact setIntegral_nonneg (isCompact_segment_vec2 e.p0 e.p1).measurableSet
    fun x _ ↦ mul_self_nonneg (f x)

/-- 1-dimensional Hausdorff inner product `(f, g)_{E \cap \Omega} =
\int_{E \cap \Omega} f(x) g(x)\,\mathrm{d}s` along the physical-domain edge intersection
`F = E \cap \Omega \in \mathcal{E}_{h,\Omega}` (`Mesh.tex:23`). -/
noncomputable def cutEdgeInner (omega : Set Vec2) (e : MeshEdge2D) (f g : Vec2 → ℝ) : ℝ :=
  ∫ x in segment ℝ e.p0 e.p1 ∩ omega, f x * g x ∂μHE[1]

lemma cutEdgeInner_def (omega : Set Vec2) (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    cutEdgeInner omega e f g = ∫ x in segment ℝ e.p0 e.p1 ∩ omega, f x * g x ∂μHE[1] := by
  rw [cutEdgeInner]

lemma cutEdgeInner_symm (omega : Set Vec2) (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    cutEdgeInner omega e f g = cutEdgeInner omega e g f := by
  rw [cutEdgeInner_def, cutEdgeInner_def]
  have heq : (fun x ↦ f x * g x) = fun x ↦ g x * f x := by ext x; ring
  rw [heq]

@[simp] lemma cutEdgeInner_zero_left (omega : Set Vec2) (e : MeshEdge2D) (g : Vec2 → ℝ) :
    cutEdgeInner omega e 0 g = 0 := by
  rw [cutEdgeInner_def]; simp

@[simp] lemma cutEdgeInner_zero_right (omega : Set Vec2) (e : MeshEdge2D) (f : Vec2 → ℝ) :
    cutEdgeInner omega e f 0 = 0 := by
  rw [cutEdgeInner_def]; simp

lemma cutEdgeInner_smul_left (omega : Set Vec2) (e : MeshEdge2D) (c : ℝ) (f g : Vec2 → ℝ) :
    cutEdgeInner omega e (fun x ↦ c * f x) g = c * cutEdgeInner omega e f g := by
  rw [cutEdgeInner_def, cutEdgeInner_def]
  have heq : (fun x ↦ c * f x * g x) = fun x ↦ c * (f x * g x) := by ext x; ring
  rw [heq, integral_const_mul]

lemma cutEdgeInner_smul_right (omega : Set Vec2) (e : MeshEdge2D) (c : ℝ) (f g : Vec2 → ℝ) :
    cutEdgeInner omega e f (fun x ↦ c * g x) = c * cutEdgeInner omega e f g := by
  rw [cutEdgeInner_symm, cutEdgeInner_smul_left, cutEdgeInner_symm]

lemma cutEdgeInner_add_left (omega : Set Vec2) (e : MeshEdge2D) {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    cutEdgeInner omega e (fun x ↦ f₁ x + f₂ x) g =
      cutEdgeInner omega e f₁ g + cutEdgeInner omega e f₂ g := by
  rw [cutEdgeInner_def, cutEdgeInner_def, cutEdgeInner_def]
  have heq : (fun x ↦ (f₁ x + f₂ x) * g x) = fun x ↦ f₁ x * g x + f₂ x * g x := by
    ext x; ring
  rw [heq]
  exact integral_add
    ((integrableOn_segment_of_continuous (hf₁.mul hg) e.p0 e.p1).mono_set Set.inter_subset_left)
    ((integrableOn_segment_of_continuous (hf₂.mul hg) e.p0 e.p1).mono_set Set.inter_subset_left)

lemma cutEdgeInner_add_right (omega : Set Vec2) (e : MeshEdge2D) {f g₁ g₂ : Vec2 → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    cutEdgeInner omega e f (fun x ↦ g₁ x + g₂ x) =
      cutEdgeInner omega e f g₁ + cutEdgeInner omega e f g₂ := by
  rw [cutEdgeInner_symm, cutEdgeInner_add_left omega e hg₁ hg₂ hf,
    cutEdgeInner_symm omega e g₁ f, cutEdgeInner_symm omega e g₂ f]

lemma edgeInner_neg_left (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    edgeInner e (fun x ↦ -f x) g = -edgeInner e f g := by
  rw [edgeInner_def, edgeInner_def]
  have heq : (fun x ↦ (-f x) * g x) = fun x ↦ -(f x * g x) := by ext x; ring
  rw [heq, integral_neg]

lemma edgeInner_neg_right (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    edgeInner e f (fun x ↦ -g x) = -edgeInner e f g := by
  rw [edgeInner_symm, edgeInner_neg_left, edgeInner_symm]

lemma edgeInner_sub_left (e : MeshEdge2D) {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    edgeInner e (fun x ↦ f₁ x - f₂ x) g = edgeInner e f₁ g - edgeInner e f₂ g := by
  rw [edgeInner_def, edgeInner_def, edgeInner_def]
  have heq : (fun x ↦ (f₁ x - f₂ x) * g x) = fun x ↦ f₁ x * g x - f₂ x * g x := by
    ext x; ring
  rw [heq]
  exact integral_sub (integrableOn_segment_of_continuous (hf₁.mul hg) e.p0 e.p1)
    (integrableOn_segment_of_continuous (hf₂.mul hg) e.p0 e.p1)

lemma edgeInner_sub_right (e : MeshEdge2D) {f g₁ g₂ : Vec2 → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    edgeInner e f (fun x ↦ g₁ x - g₂ x) = edgeInner e f g₁ - edgeInner e f g₂ := by
  rw [edgeInner_symm, edgeInner_sub_left e hg₁ hg₂ hf, edgeInner_symm e g₁ f,
    edgeInner_symm e g₂ f]

lemma edgeInner_congr_left (e : MeshEdge2D) {f₁ f₂ g : Vec2 → ℝ}
    (h : ∀ x ∈ segment ℝ e.p0 e.p1, f₁ x = f₂ x) :
    edgeInner e f₁ g = edgeInner e f₂ g := by
  rw [edgeInner_def, edgeInner_def]
  refine setIntegral_congr_fun (isCompact_segment_vec2 e.p0 e.p1).measurableSet fun x hx ↦ ?_
  rw [h x hx]

lemma edgeInner_congr_right (e : MeshEdge2D) {f g₁ g₂ : Vec2 → ℝ}
    (h : ∀ x ∈ segment ℝ e.p0 e.p1, g₁ x = g₂ x) :
    edgeInner e f g₁ = edgeInner e f g₂ := by
  rw [edgeInner_symm, edgeInner_congr_left e h, edgeInner_symm]

lemma cutEdgeInner_neg_left (omega : Set Vec2) (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    cutEdgeInner omega e (fun x ↦ -f x) g = -cutEdgeInner omega e f g := by
  rw [cutEdgeInner_def, cutEdgeInner_def]
  have heq : (fun x ↦ (-f x) * g x) = fun x ↦ -(f x * g x) := by ext x; ring
  rw [heq, integral_neg]

lemma cutEdgeInner_neg_right (omega : Set Vec2) (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    cutEdgeInner omega e f (fun x ↦ -g x) = -cutEdgeInner omega e f g := by
  rw [cutEdgeInner_symm, cutEdgeInner_neg_left, cutEdgeInner_symm]

lemma cutEdgeInner_sub_left (omega : Set Vec2) (e : MeshEdge2D) {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    cutEdgeInner omega e (fun x ↦ f₁ x - f₂ x) g =
      cutEdgeInner omega e f₁ g - cutEdgeInner omega e f₂ g := by
  rw [cutEdgeInner_def, cutEdgeInner_def, cutEdgeInner_def]
  have heq : (fun x ↦ (f₁ x - f₂ x) * g x) = fun x ↦ f₁ x * g x - f₂ x * g x := by
    ext x; ring
  rw [heq]
  exact integral_sub
    ((integrableOn_segment_of_continuous (hf₁.mul hg) e.p0 e.p1).mono_set Set.inter_subset_left)
    ((integrableOn_segment_of_continuous (hf₂.mul hg) e.p0 e.p1).mono_set Set.inter_subset_left)

lemma cutEdgeInner_sub_right (omega : Set Vec2) (e : MeshEdge2D) {f g₁ g₂ : Vec2 → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    cutEdgeInner omega e f (fun x ↦ g₁ x - g₂ x) =
      cutEdgeInner omega e f g₁ - cutEdgeInner omega e f g₂ := by
  rw [cutEdgeInner_symm, cutEdgeInner_sub_left omega e hg₁ hg₂ hf,
    cutEdgeInner_symm omega e g₁ f, cutEdgeInner_symm omega e g₂ f]

lemma cutEdgeInner_congr_left {omega : Set Vec2} (hm : MeasurableSet omega) (e : MeshEdge2D)
    {f₁ f₂ g : Vec2 → ℝ} (h : ∀ x ∈ segment ℝ e.p0 e.p1 ∩ omega, f₁ x = f₂ x) :
    cutEdgeInner omega e f₁ g = cutEdgeInner omega e f₂ g := by
  rw [cutEdgeInner_def, cutEdgeInner_def]
  refine setIntegral_congr_fun ((isCompact_segment_vec2 e.p0 e.p1).measurableSet.inter hm)
    fun x hx ↦ ?_
  rw [h x hx]

lemma cutEdgeInner_congr_right {omega : Set Vec2} (hm : MeasurableSet omega) (e : MeshEdge2D)
    {f g₁ g₂ : Vec2 → ℝ} (h : ∀ x ∈ segment ℝ e.p0 e.p1 ∩ omega, g₁ x = g₂ x) :
    cutEdgeInner omega e f g₁ = cutEdgeInner omega e f g₂ := by
  rw [cutEdgeInner_symm, cutEdgeInner_congr_left hm e h, cutEdgeInner_symm]

/-- Vanishing of `(f, f)_F` for a continuous function `f` implies `f = 0` pointwise on the edge
segment `F = [p_0, p_1]`. -/
theorem edgeInner_self_eq_zero_iff_eqOn (e : MeshEdge2D) {f : Vec2 → ℝ} (hf : Continuous f) :
    edgeInner e f f = 0 ↔ Set.EqOn f 0 (segment ℝ e.p0 e.p1) := by
  constructor
  · intro hzero x hx
    by_contra hfx
    have hcont_sq : Continuous (fun y ↦ f y * f y) := hf.mul hf
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ht_mem, rfl⟩
    let γ : ℝ → Vec2 := fun s ↦ e.p0 + s • (e.p1 - e.p0)
    have hγt : (1 - t) • e.p0 + t • e.p1 = γ t := by dsimp only [γ]; module
    have hpos_x : 0 < f (γ t) * f (γ t) := by
      rw [← hγt]; exact mul_self_pos.mpr hfx
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hcont_sq.continuousAt (x := γ t)) ((f (γ t) * f (γ t)) / 2) (half_pos hpos_x)
    let L : ℝ := dist e.p0 e.p1
    have hL_pos : 0 < L := e.length_pos
    let r : ℝ := min (1 / 2) (δ / (2 * L))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hδ_pos (mul_pos two_pos hL_pos))
    have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
    obtain ⟨a, b, ha0, hb1, hab, hta, htb⟩ :
        ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ t - r ≤ a ∧ b ≤ t + r := by
      by_cases ht_half : t ≤ 1 / 2
      · refine ⟨t, t + r, ht_mem.1, by linarith, by linarith, by linarith, le_rfl⟩
      · refine ⟨t - r, t, by linarith, ht_mem.2, by linarith, le_rfl, by linarith⟩
    let S : Set Vec2 := segment ℝ (γ a) (γ b)
    have hS_sub : S ⊆ segment ℝ e.p0 e.p1 := by
      intro z hz
      dsimp only [S] at hz
      rw [segment_eq_image] at hz ⊢
      rcases hz with ⟨u, hu, rfl⟩
      refine ⟨(1 - u) * a + u * b, ⟨?_, ?_⟩, ?_⟩
      · nlinarith [hu.1, hu.2]
      · nlinarith [hu.1, hu.2]
      · dsimp only [γ]; module
    have hS_ball : S ⊆ Metric.ball (γ t) δ := by
      intro z hz
      dsimp only [S] at hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨u, hu, rfl⟩
      have hdiff : ((1 - u) • γ a + u • γ b) - γ t =
          (((1 - u) * a + u * b) - t) • (e.p1 - e.p0) := by
        dsimp only [γ]; module
      rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm',
        dist_comm]
      have habs : |(1 - u) * a + u * b - t| ≤ r := by
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2]
      calc |(1 - u) * a + u * b - t| * dist e.p1 e.p0
          = |(1 - u) * a + u * b - t| * L := by rw [dist_comm]
        _ ≤ r * L := mul_le_mul_of_nonneg_right habs hL_pos.le
        _ ≤ (δ / (2 * L)) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le
        _ = δ / 2 := by field_simp [hL_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have hγ_ne : γ a ≠ γ b := by
      intro heq
      have h0 : (b - a) • (e.p1 - e.p0) = 0 := by
        have : γ b - γ a = (b - a) • (e.p1 - e.p0) := by dsimp only [γ]; module
        rw [← this, heq, sub_self]
      rcases smul_eq_zero.mp h0 with hba | hp01
      · linarith
      · exact e.endpoints_ne (sub_eq_zero.mp hp01).symm
    have hS_meas_pos : 0 < (μHE[1] : Measure Vec2) S := by
      dsimp only [S]
      rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_segment, edist_pos]
      exact hγ_ne
    have hS_meas_lt : (μHE[1] : Measure Vec2) S < ⊤ :=
      euclideanHausdorffMeasure_segment_lt_top (γ a) (γ b)
    let c : ℝ := (f (γ t) * f (γ t)) / 2
    have hc_pos : 0 < c := half_pos hpos_x
    have hS_lower : c * (μHE[1]).real S ≤ ∫ z in S, f z * f z ∂μHE[1] := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const hS_meas_lt.ne)
        (integrableOn_segment_of_continuous hcont_sq (γ a) (γ b))
        (isCompact_segment_vec2 (γ a) (γ b)).measurableSet fun z hz ↦ ?_
      have hdist_z := hδ (hS_ball hz)
      rw [Real.dist_eq, abs_lt] at hdist_z
      dsimp only [c]; linarith
    have hmono : ∫ z in S, f z * f z ∂μHE[1] ≤ edgeInner e f f := by
      rw [edgeInner_def]
      exact setIntegral_mono_set (integrableOn_segment_of_continuous hcont_sq e.p0 e.p1)
        (Eventually.of_forall fun z ↦ mul_self_nonneg (f z)) hS_sub.eventuallySubset
    have hreal_pos : 0 < (μHE[1]).real S :=
      ENNReal.toReal_pos hS_meas_pos.ne' hS_meas_lt.ne
    linarith [mul_pos hc_pos hreal_pos]
  · intro heq
    rw [edgeInner_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [heq hx]

/-! ### 2. Active Triangulation, Cut Elements, and Cut-Boundary Integration -/

/-- Active mesh `\mathcal{T}_h = \{T \in \mathcal{T}_{0,h} : |T \cap \Omega| > 0\}` (`eq. (5)`). -/
noncomputable def activeTriangulation (bgMesh : Finset (Affine.Triangle ℝ Vec2))
    (Omega : Set Vec2) : Finset (Affine.Triangle ℝ Vec2) :=
  bgMesh.filter fun T ↦ 0 < MeasureTheory.volume.real (T.closedInterior ∩ Omega)

lemma mem_activeTriangulation_iff (bgMesh : Finset (Affine.Triangle ℝ Vec2))
    (Omega : Set Vec2) (T : Affine.Triangle ℝ Vec2) :
    T ∈ activeTriangulation bgMesh Omega ↔
      T ∈ bgMesh ∧ 0 < MeasureTheory.volume.real (T.closedInterior ∩ Omega) := by
  rw [activeTriangulation, Finset.mem_filter]

/-- Active domain `\Omega_{\mathcal{T}_h} = \bigcup_{T \in \mathcal{T}_h} T` (`eq. (6)`). -/
noncomputable def activeDomain (Th : Finset (Affine.Triangle ℝ Vec2)) : Set Vec2 :=
  ⋃ T ∈ Th, T.closedInterior

lemma activeDomain_def (Th : Finset (Affine.Triangle ℝ Vec2)) :
    activeDomain Th = ⋃ T ∈ Th, T.closedInterior := by
  rw [activeDomain]

/-- Element mesh diameter `h_T = \mathrm{diam}(T)` (`Mesh.tex:6`). -/
noncomputable def elemDiam (T : Affine.Triangle ℝ Vec2) : ℝ :=
  Metric.diam T.closedInterior

lemma elemDiam_def (T : Affine.Triangle ℝ Vec2) :
    elemDiam T = Metric.diam T.closedInterior := by rw [elemDiam]

/-- Unfitted 2D simplicial mesh configuration (`\label{sec:mesh_struct}`): background mesh
`\mathcal{T}_{0,h}`, physical fluid domain `\Omega \subseteq \Omega_0`, active mesh
`\mathcal{T}_h`, interior edges `\mathcal{E}_h`, cut elements `\mathcal{G}_h`, and
ghost-penalty edge sets `\mathcal{F}_h` and `\mathcal{F}_{h,\partial\Omega}`. -/
structure CutMesh2D where
  /-- Background computational domain `\Omega_0`. -/
  omega0 : Set Vec2
  /-- Physical fluid domain `\Omega \subseteq \Omega_0`. -/
  omega : Set Vec2
  /-- Openness of the physical domain `\Omega`. -/
  omega_open : IsOpen omega
  /-- Inclusion `\Omega \subseteq \Omega_0`. -/
  omega_subset : omega ⊆ omega0
  /-- Background simplicial mesh `\mathcal{T}_{0,h}`. -/
  bgMesh : Finset (Affine.Triangle ℝ Vec2)
  /-- Background mesh covers `\Omega_0` (`eq. (4)`). -/
  bgMesh_covers : omega0 ⊆ activeDomain bgMesh
  /-- Pairwise disjoint open element interiors in the background triangulation. -/
  bgMesh_pairwiseDisjoint :
    (bgMesh : Set (Affine.Triangle ℝ Vec2)).PairwiseDisjoint fun T ↦ interior T.closedInterior
  /-- Interior edges `\mathcal{E}_h` shared by two elements in `\mathcal{T}_h`. -/
  intEdges : Finset MeshEdge2D
  /-- Every interior edge connects two elements of the active mesh `\mathcal{T}_h`. -/
  intEdges_mem_active : ∀ e ∈ intEdges,
    e.posElem ∈ activeTriangulation bgMesh omega ∧
      e.negElem ∈ activeTriangulation bgMesh omega
  /-- Cut elements `\mathcal{G}_h \subseteq \mathcal{T}_h` intersected by `\partial\Omega`. -/
  cutElems : Finset (Affine.Triangle ℝ Vec2)
  /-- Cut elements belong to the active mesh `\mathcal{T}_h`. -/
  cutElems_subset_active : cutElems ⊆ activeTriangulation bgMesh omega

/-- Active triangulation `\mathcal{T}_h` of a `CutMesh2D`. -/
noncomputable def CutMesh2D.activeElems (M : CutMesh2D) : Finset (Affine.Triangle ℝ Vec2) :=
  activeTriangulation M.bgMesh M.omega

lemma CutMesh2D.activeElems_def (M : CutMesh2D) :
    M.activeElems = activeTriangulation M.bgMesh M.omega := by
  rw [CutMesh2D.activeElems]

lemma elemDiam_pos (T : Affine.Triangle ℝ Vec2) : 0 < elemDiam T :=
  FiniteElement.diam_closedInterior_pos T

lemma CutMesh2D.activeElem_inter_pos (M : CutMesh2D) {T : Affine.Triangle ℝ Vec2}
    (hT : T ∈ M.activeElems) :
    0 < MeasureTheory.volume.real (T.closedInterior ∩ M.omega) :=
  (Finset.mem_filter.mp hT).2

/-- The physical domain `\Omega` is covered by the active domain `\Omega_{\mathcal{T}_h}`. -/
theorem CutMesh2D.omega_subset_activeDomain (M : CutMesh2D) :
    M.omega ⊆ activeDomain M.activeElems := by
  intro x hx
  have hx0 : x ∈ activeDomain M.bgMesh := M.bgMesh_covers (M.omega_subset hx)
  simp only [activeDomain, mem_iUnion, exists_prop] at hx0 ⊢
  rcases hx0 with ⟨T, hT_bg, hxT⟩
  refine ⟨T, Finset.mem_filter.mpr ⟨hT_bg, ?_⟩, hxT⟩
  rw [← FiniteElement.closure_interior_closedInterior T] at hxT
  obtain ⟨y, hy_om, hy_int⟩ :=
    mem_closure_iff_nhds.mp hxT M.omega (M.omega_open.mem_nhds hx)
  have hopen_inter : IsOpen (interior T.closedInterior ∩ M.omega) :=
    isOpen_interior.inter M.omega_open
  have hpos : 0 < volume (interior T.closedInterior ∩ M.omega) :=
    hopen_inter.measure_pos volume ⟨y, hy_int, hy_om⟩
  have hlt : volume (T.closedInterior ∩ M.omega) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (FiniteElement.isCompact_closedInterior T).measure_lt_top
  exact ENNReal.toReal_pos
    ((lt_of_lt_of_le hpos (measure_mono (Set.inter_subset_inter_left _ interior_subset))).ne')
    hlt.ne

/-- Decomposition of Lebesgue integrals over `\Omega` into the sum over active elements
`T \in \mathcal{T}_h` of integrals over `T \cap \Omega`. -/
theorem CutMesh2D.integral_omega_eq_sum (M : CutMesh2D) {f : Vec2 → ℝ}
    (hf : IntegrableOn f M.omega) :
    ∫ x in M.omega, f x = ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, f x := by
  classical
  have hsub : ⋃ T ∈ M.activeElems, (T.closedInterior ∩ M.omega) ⊆ M.omega :=
    iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hdiff_null :
      volume (M.omega \ ⋃ T ∈ M.activeElems, (T.closedInterior ∩ M.omega)) = 0 := by
    have hdiff_sub : M.omega \ ⋃ T ∈ M.activeElems, (T.closedInterior ∩ M.omega) ⊆
        ⋃ T ∈ M.bgMesh \ M.activeElems, (T.closedInterior ∩ M.omega) := by
      intro x ⟨hx_om, hx_not⟩
      have hx0 := M.bgMesh_covers (M.omega_subset hx_om)
      simp only [activeDomain, mem_iUnion, exists_prop] at hx0
      rcases hx0 with ⟨T, hT_bg, hxT⟩
      simp only [mem_iUnion, exists_prop, Finset.mem_sdiff]
      refine ⟨T, ⟨hT_bg, fun hT_act ↦ hx_not ?_⟩, hxT, hx_om⟩
      simp only [mem_iUnion, exists_prop]
      exact ⟨T, hT_act, hxT, hx_om⟩
    refine measure_mono_null hdiff_sub ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun T hT ↦ ?_
    rcases Finset.mem_sdiff.mp hT with ⟨hT_bg, hT_not_act⟩
    have hle : volume.real (T.closedInterior ∩ M.omega) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact hT_not_act (Finset.mem_filter.mpr ⟨hT_bg, hgt⟩)
    have hlt : volume (T.closedInterior ∩ M.omega) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left)
        (FiniteElement.isCompact_closedInterior T).measure_lt_top
    have hzero_real : volume.real (T.closedInterior ∩ M.omega) = 0 :=
      le_antisymm hle ENNReal.toReal_nonneg
    calc volume (T.closedInterior ∩ M.omega)
        = ENNReal.ofReal (volume.real (T.closedInterior ∩ M.omega)) :=
          (ENNReal.ofReal_toReal hlt.ne).symm
      _ = ENNReal.ofReal 0 := by rw [hzero_real]
      _ = 0 := ENNReal.ofReal_zero
  have hae_eq : M.omega =ᵐ[volume] ⋃ T ∈ M.activeElems, (T.closedInterior ∩ M.omega) := by
    rw [Filter.eventuallyEqSet_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hdiff_null
    by_cases hx_om : x ∈ M.omega
    · exact ⟨hx_om, fun hx_u ↦ hx (iff_of_true hx_om hx_u)⟩
    · exact False.elim (hx (iff_of_false hx_om fun hx_u ↦ hx_om (hsub hx_u)))
  rw [setIntegral_congr_set hae_eq]
  refine TauCeti.MeasureTheory.integral_biUnion_finset₀ M.activeElems ?_ ?_ (hf.mono_set hsub)
  · intro T₁ hT₁ T₂ hT₂ hne
    have hdisj := M.bgMesh_pairwiseDisjoint
      (Finset.mem_filter.mp hT₁).1 (Finset.mem_filter.mp hT₂).1 hne
    have hae1 : (T₁.closedInterior ∩ M.omega : Set Vec2) =ᵐ[volume]
        interior T₁.closedInterior ∩ M.omega :=
      (FiniteElement.ae_eq_volume_interior_closedInterior T₁).symm.inter EventuallyEqSet.rfl
    have hae2 : (T₂.closedInterior ∩ M.omega : Set Vec2) =ᵐ[volume]
        interior T₂.closedInterior ∩ M.omega :=
      (FiniteElement.ae_eq_volume_interior_closedInterior T₂).symm.inter EventuallyEqSet.rfl
    refine AEDisjoint.congr (Disjoint.aedisjoint ?_) hae1 hae2
    exact hdisj.mono Set.inter_subset_left Set.inter_subset_left
  · intro T _
    exact ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
      M.omega_open.measurableSet).nullMeasurableSet

/-- Ghost-penalty facet set `\mathcal{F}_h` (`Mesh.tex:36`): interior edges in `\mathcal{E}_h`
adjacent to at least one cut element in `\mathcal{G}_h`. -/
noncomputable def CutMesh2D.ghostEdges (M : CutMesh2D) : Finset MeshEdge2D := by
  classical
  exact M.intEdges.filter fun e ↦ e.posElem ∈ M.cutElems ∨ e.negElem ∈ M.cutElems

/-- Boundary ghost-penalty facet set `\mathcal{F}_{h,\partial\Omega}` (`Mesh.tex:36`): interior
edges of `\mathcal{G}_h` shared by two cut elements. -/
noncomputable def CutMesh2D.bdryGhostEdges (M : CutMesh2D) : Finset MeshEdge2D := by
  classical
  exact M.intEdges.filter fun e ↦ e.posElem ∈ M.cutElems ∧ e.negElem ∈ M.cutElems

lemma CutMesh2D.bdryGhostEdges_subset_ghostEdges (M : CutMesh2D) :
    M.bdryGhostEdges ⊆ M.ghostEdges := by
  classical
  intro e he
  rw [CutMesh2D.bdryGhostEdges, Finset.mem_filter] at he
  rw [CutMesh2D.ghostEdges, Finset.mem_filter]
  exact ⟨he.1, Or.inl he.2.1⟩

/-- Counterclockwise `\pi/2`-rotated unit tangent `\mathbf{t}` along `\partial\Omega`
(`Mesh.tex:80`). -/
noncomputable def bdryTangent (bdryNormal : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (bdryNormal x)

lemma bdryTangent_def (bdryNormal : Vec2 → Vec2) (x : Vec2) :
    bdryTangent bdryNormal x = EuclideanSpace.rotQuarterFinTwoₗᵢ (bdryNormal x) := by
  rw [bdryTangent]

@[simp] lemma bdryTangent_zero (bdryNormal : Vec2 → Vec2) (x : Vec2) :
    bdryTangent bdryNormal x 0 = -bdryNormal x 1 := by
  rw [bdryTangent_def, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero]

@[simp] lemma bdryTangent_one (bdryNormal : Vec2 → Vec2) (x : Vec2) :
    bdryTangent bdryNormal x 1 = bdryNormal x 0 := by
  rw [bdryTangent_def, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]

lemma norm_bdryTangent {bdryNormal : Vec2 → Vec2} {x : Vec2} (hn : ‖bdryNormal x‖ = 1) :
    ‖bdryTangent bdryNormal x‖ = 1 := by
  rw [bdryTangent_def, LinearIsometryEquiv.norm_map, hn]

lemma inner_bdryTangent_normal (bdryNormal : Vec2 → Vec2) (x : Vec2) :
    ⟪bdryTangent bdryNormal x, bdryNormal x⟫_ℝ = 0 := by
  rw [bdryTangent_def]
  exact EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self (bdryNormal x)

/-- Cut-element boundary inner product `(f, g)_{T \cap \partial\Omega} =
\int_{T \cap \partial\Omega} f(x) g(x)\,\mathrm{d}s` (`\label{eq:innerp}`). -/
noncomputable def bdryCellInner (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (f g : Vec2 → ℝ) : ℝ :=
  ∫ x in T.closedInterior ∩ bdryOmega, f x * g x ∂μHE[1]

lemma bdryCellInner_def (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (f g : Vec2 → ℝ) :
    bdryCellInner bdryOmega T f g =
      ∫ x in T.closedInterior ∩ bdryOmega, f x * g x ∂μHE[1] := by
  rw [bdryCellInner]

@[simp] lemma bdryCellInner_zero_left (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (g : Vec2 → ℝ) :
    bdryCellInner bdryOmega T 0 g = 0 := by
  rw [bdryCellInner_def]; simp

@[simp] lemma bdryCellInner_zero_right (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (f : Vec2 → ℝ) :
    bdryCellInner bdryOmega T f 0 = 0 := by
  rw [bdryCellInner_def]; simp

lemma bdryCellInner_symm (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (f g : Vec2 → ℝ) :
    bdryCellInner bdryOmega T f g = bdryCellInner bdryOmega T g f := by
  rw [bdryCellInner_def, bdryCellInner_def]
  have heq : (fun x ↦ f x * g x) = fun x ↦ g x * f x := by ext x; ring
  rw [heq]

lemma bdryCellInner_smul_left (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (c : ℝ) (f g : Vec2 → ℝ) :
    bdryCellInner bdryOmega T (fun x ↦ c * f x) g = c * bdryCellInner bdryOmega T f g := by
  rw [bdryCellInner_def, bdryCellInner_def]
  have heq : (fun x ↦ c * f x * g x) = fun x ↦ c * (f x * g x) := by ext x; ring
  rw [heq, integral_const_mul]

lemma bdryCellInner_smul_right (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (c : ℝ) (f g : Vec2 → ℝ) :
    bdryCellInner bdryOmega T f (fun x ↦ c * g x) = c * bdryCellInner bdryOmega T f g := by
  rw [bdryCellInner_symm, bdryCellInner_smul_left, bdryCellInner_symm]

lemma bdryCellInner_neg_left (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (f g : Vec2 → ℝ) :
    bdryCellInner bdryOmega T (fun x ↦ -f x) g = -bdryCellInner bdryOmega T f g := by
  rw [bdryCellInner_def, bdryCellInner_def]
  have heq : (fun x ↦ (-f x) * g x) = fun x ↦ -(f x * g x) := by ext x; ring
  rw [heq, integral_neg]

lemma bdryCellInner_neg_right (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    (f g : Vec2 → ℝ) :
    bdryCellInner bdryOmega T f (fun x ↦ -g x) = -bdryCellInner bdryOmega T f g := by
  rw [bdryCellInner_symm, bdryCellInner_neg_left, bdryCellInner_symm]

lemma bdryCellInner_add_left (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : IntegrableOn (fun x ↦ f₁ x * g x) (T.closedInterior ∩ bdryOmega) μHE[1])
    (hf₂ : IntegrableOn (fun x ↦ f₂ x * g x) (T.closedInterior ∩ bdryOmega) μHE[1]) :
    bdryCellInner bdryOmega T (fun x ↦ f₁ x + f₂ x) g =
      bdryCellInner bdryOmega T f₁ g + bdryCellInner bdryOmega T f₂ g := by
  rw [bdryCellInner_def, bdryCellInner_def, bdryCellInner_def]
  have heq : (fun x ↦ (f₁ x + f₂ x) * g x) = fun x ↦ f₁ x * g x + f₂ x * g x := by
    ext x; ring
  rw [heq]
  exact integral_add hf₁ hf₂

lemma bdryCellInner_add_right (bdryOmega : Set Vec2) (T : Affine.Triangle ℝ Vec2)
    {f g₁ g₂ : Vec2 → ℝ}
    (hg₁ : IntegrableOn (fun x ↦ f x * g₁ x) (T.closedInterior ∩ bdryOmega) μHE[1])
    (hg₂ : IntegrableOn (fun x ↦ f x * g₂ x) (T.closedInterior ∩ bdryOmega) μHE[1]) :
    bdryCellInner bdryOmega T f (fun x ↦ g₁ x + g₂ x) =
      bdryCellInner bdryOmega T f g₁ + bdryCellInner bdryOmega T f g₂ := by
  have hg₁' : IntegrableOn (fun x ↦ g₁ x * f x) (T.closedInterior ∩ bdryOmega) μHE[1] := by
    simpa [mul_comm] using hg₁
  have hg₂' : IntegrableOn (fun x ↦ g₂ x * f x) (T.closedInterior ∩ bdryOmega) μHE[1] := by
    simpa [mul_comm] using hg₂
  rw [bdryCellInner_symm, bdryCellInner_add_left bdryOmega T hg₁' hg₂',
    bdryCellInner_symm bdryOmega T g₁ f, bdryCellInner_symm bdryOmega T g₂ f]

lemma bdryCellInner_congr_left {bdryOmega : Set Vec2} (hm : MeasurableSet bdryOmega)
    (T : Affine.Triangle ℝ Vec2) {f₁ f₂ g : Vec2 → ℝ}
    (h : ∀ x ∈ T.closedInterior ∩ bdryOmega, f₁ x = f₂ x) :
    bdryCellInner bdryOmega T f₁ g = bdryCellInner bdryOmega T f₂ g := by
  rw [bdryCellInner_def, bdryCellInner_def]
  refine setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter hm) fun x hx ↦ ?_
  rw [h x hx]

lemma bdryCellInner_congr_right {bdryOmega : Set Vec2} (hm : MeasurableSet bdryOmega)
    (T : Affine.Triangle ℝ Vec2) {f g₁ g₂ : Vec2 → ℝ}
    (h : ∀ x ∈ T.closedInterior ∩ bdryOmega, g₁ x = g₂ x) :
    bdryCellInner bdryOmega T f g₁ = bdryCellInner bdryOmega T f g₂ := by
  rw [bdryCellInner_symm, bdryCellInner_congr_left hm T h, bdryCellInner_symm]

lemma bdryCellInner_nonneg {bdryOmega : Set Vec2} (hm : MeasurableSet bdryOmega)
    (T : Affine.Triangle ℝ Vec2) (f : Vec2 → ℝ) :
    0 ≤ bdryCellInner bdryOmega T f f := by
  rw [bdryCellInner_def]
  exact setIntegral_nonneg ((FiniteElement.isCompact_closedInterior T).measurableSet.inter hm)
    fun x _ ↦ mul_self_nonneg (f x)

/-- Total boundary inner product `(f, g)_{\partial\Omega} =
\sum_{T \in \mathcal{G}_h} (f, g)_{T \cap \partial\Omega}`. -/
noncomputable def bdryInner (M : CutMesh2D) (bdryOmega : Set Vec2) (f g : Vec2 → ℝ) : ℝ :=
  ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T f g

lemma bdryInner_def (M : CutMesh2D) (bdryOmega : Set Vec2) (f g : Vec2 → ℝ) :
    bdryInner M bdryOmega f g = ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T f g := by
  rw [bdryInner]

@[simp] lemma bdryInner_zero_left (M : CutMesh2D) (bdryOmega : Set Vec2) (g : Vec2 → ℝ) :
    bdryInner M bdryOmega 0 g = 0 := by
  rw [bdryInner_def]
  simp

@[simp] lemma bdryInner_zero_right (M : CutMesh2D) (bdryOmega : Set Vec2) (f : Vec2 → ℝ) :
    bdryInner M bdryOmega f 0 = 0 := by
  rw [bdryInner_def]
  simp

lemma bdryInner_symm (M : CutMesh2D) (bdryOmega : Set Vec2) (f g : Vec2 → ℝ) :
    bdryInner M bdryOmega f g = bdryInner M bdryOmega g f := by
  rw [bdryInner_def, bdryInner_def]
  refine Finset.sum_congr rfl fun T _ ↦ bdryCellInner_symm bdryOmega T f g

lemma bdryInner_smul_left (M : CutMesh2D) (bdryOmega : Set Vec2) (c : ℝ) (f g : Vec2 → ℝ) :
    bdryInner M bdryOmega (fun x ↦ c * f x) g = c * bdryInner M bdryOmega f g := by
  rw [bdryInner_def, bdryInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ bdryCellInner_smul_left bdryOmega T c f g

lemma bdryInner_smul_right (M : CutMesh2D) (bdryOmega : Set Vec2) (c : ℝ) (f g : Vec2 → ℝ) :
    bdryInner M bdryOmega f (fun x ↦ c * g x) = c * bdryInner M bdryOmega f g := by
  rw [bdryInner_symm, bdryInner_smul_left, bdryInner_symm]

lemma bdryInner_add_left (M : CutMesh2D) (bdryOmega : Set Vec2) {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ f₁ x * g x) (T.closedInterior ∩ bdryOmega) μHE[1])
    (hf₂ : ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ f₂ x * g x) (T.closedInterior ∩ bdryOmega) μHE[1]) :
    bdryInner M bdryOmega (fun x ↦ f₁ x + f₂ x) g =
      bdryInner M bdryOmega f₁ g + bdryInner M bdryOmega f₂ g := by
  rw [bdryInner_def, bdryInner_def, bdryInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦
    bdryCellInner_add_left bdryOmega T (hf₁ T hT) (hf₂ T hT)

lemma bdryInner_add_right (M : CutMesh2D) (bdryOmega : Set Vec2) {f g₁ g₂ : Vec2 → ℝ}
    (hg₁ : ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ f x * g₁ x) (T.closedInterior ∩ bdryOmega) μHE[1])
    (hg₂ : ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ f x * g₂ x) (T.closedInterior ∩ bdryOmega) μHE[1]) :
    bdryInner M bdryOmega f (fun x ↦ g₁ x + g₂ x) =
      bdryInner M bdryOmega f g₁ + bdryInner M bdryOmega f g₂ := by
  rw [bdryInner_def, bdryInner_def, bdryInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦
    bdryCellInner_add_right bdryOmega T (hg₁ T hT) (hg₂ T hT)

/-- Geometric admissibility of `\partial\Omega` relative to the cut elements `\mathcal{G}_h`
(`Mesh.tex:29`): `\partial\Omega` is partitioned up to 1D Hausdorff null sets by
`\{T \cap \partial\Omega : T \in \mathcal{G}_h\}` with finite 1D Hausdorff measure on each cut
cell and unit outward normal `\mathbf{n}`. -/
structure IsAdmissibleCutBoundary (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) : Prop where
  /-- Measurability of `\partial\Omega`. -/
  bdry_measurable : MeasurableSet bdryOmega
  /-- Finite 1D Hausdorff length on each cut element `T \in \mathcal{G}_h`. -/
  cell_lt_top : ∀ T ∈ M.cutElems, (μHE[1] : Measure Vec2) (T.closedInterior ∩ bdryOmega) < ⊤
  /-- Pairwise 1D Hausdorff null overlap between distinct cut elements (`Mesh.tex:29`). -/
  cell_pairwise_aeDisjoint : ∀ T₁ ∈ M.cutElems, ∀ T₂ ∈ M.cutElems, T₁ ≠ T₂ →
    (μHE[1] : Measure Vec2) ((T₁.closedInterior ∩ bdryOmega) ∩ (T₂.closedInterior ∩ bdryOmega)) = 0
  /-- `\partial\Omega` is covered up to a 1D Hausdorff null set by `\mathcal{G}_h`. -/
  cover_ae : (μHE[1] : Measure Vec2)
    (bdryOmega \ ⋃ T ∈ M.cutElems, (T.closedInterior ∩ bdryOmega)) = 0
  /-- Outward unit normal property `\|\mathbf{n}(x)\| = 1` on `\partial\Omega`. -/
  normal_unit : ∀ x ∈ bdryOmega, ‖bdryNormal x‖ = 1
  /-- Measurability of the outward unit normal along `\partial\Omega`. -/
  normal_aestronglyMeasurable : AEStronglyMeasurable bdryNormal (μHE[1].restrict bdryOmega)

/-- For any continuous functions `f, g : Vec2 → ℝ`, the cut-element sum `bdryInner` equals the
1-dimensional Hausdorff boundary integral `\int_{\partial\Omega} f(x) g(x)\,\mathrm{d}s`. -/
theorem IsAdmissibleCutBoundary.bdryInner_eq_setIntegral {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {f g : Vec2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    bdryInner M bdryOmega f g = ∫ x in bdryOmega, f x * g x ∂μHE[1] := by
  have hsub : ⋃ T ∈ M.cutElems, (T.closedInterior ∩ bdryOmega) ⊆ bdryOmega :=
    iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hae_eq : bdryOmega =ᵐ[μHE[1]] ⋃ T ∈ M.cutElems, (T.closedInterior ∩ bdryOmega) := by
    rw [Filter.eventuallyEqSet_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hB.cover_ae
    by_cases hx_b : x ∈ bdryOmega
    · exact ⟨hx_b, fun hx_u ↦ hx (iff_of_true hx_b hx_u)⟩
    · exact False.elim (hx (iff_of_false hx_b fun hx_u ↦ hx_b (hsub hx_u)))
  rw [bdryInner, setIntegral_congr_set hae_eq]
  symm
  refine TauCeti.MeasureTheory.integral_biUnion_finset₀ M.cutElems ?_ ?_ ?_
  · intro T₁ hT₁ T₂ hT₂ hne
    exact hB.cell_pairwise_aeDisjoint T₁ hT₁ T₂ hT₂ hne
  · intro T _
    exact ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
      hB.bdry_measurable).nullMeasurableSet
  · rw [integrableOn_finset_iUnion]
    intro T hT
    obtain ⟨B, hB_bound⟩ :=
      (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
        (hf.mul hg).continuousOn
    exact Measure.integrableOn_of_bounded (hB.cell_lt_top T hT).ne
      (hf.mul hg).aestronglyMeasurable
      ((ae_restrict_iff' ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
        hB.bdry_measurable)).mpr (Eventually.of_forall fun x hx ↦ hB_bound x hx.1))

/-! ### 3. Large-Intersection Elements and Macroelement Partitions (Section 6.1) -/

/-- Large-intersection element set `\mathcal{T}_H = \{T \in \mathcal{T}_h : |T \cap \Omega| \ge
\delta |T|\}` (`\label{eq:largeel}`). -/
noncomputable def CutMesh2D.largeElems (M : CutMesh2D) (delta : ℝ) :
    Finset (Affine.Triangle ℝ Vec2) :=
  M.activeElems.filter fun T ↦
    delta * MeasureTheory.volume.real T.closedInterior ≤
      MeasureTheory.volume.real (T.closedInterior ∩ M.omega)

/-- A single macroelement `M_L = \bigcup_{T \in \mathcal{T}_h(T_L)} T` (`Section 6.1`, eq. `(52)`)
anchored at a large-intersection root element `T_L \in \mathcal{T}_H`. -/
structure MacroElement2D (M : CutMesh2D) (delta : ℝ) where
  /-- Root element `T_L \in \mathcal{T}_H` with large `\Omega`-intersection. -/
  rootElem : Affine.Triangle ℝ Vec2
  /-- Root element has large intersection with `\Omega`. -/
  rootElem_mem_large : rootElem ∈ M.largeElems delta
  /-- Constituent active elements `\mathcal{T}_h(T_L) \subseteq \mathcal{T}_h`. -/
  elems : Finset (Affine.Triangle ℝ Vec2)
  /-- Every constituent element is active. -/
  elems_subset_active : elems ⊆ M.activeElems
  /-- The root element belongs to its own macroelement. -/
  rootElem_mem : rootElem ∈ elems
  /-- Every non-root element in `\mathcal{T}_h(T_L)` is a cut element in `\mathcal{G}_h`. -/
  nonroot_mem_cut : ∀ T ∈ elems, T ≠ rootElem → T ∈ M.cutElems

/-- Interior macroelement edge set `\mathcal{F}_h(M_L)` (`Section 6.1`, line 346): edges in
`\mathcal{E}_h` whose two adjacent triangles both lie in `\mathcal{T}_h(T_L)`. -/
noncomputable def MacroElement2D.intEdges {M : CutMesh2D} {delta : ℝ}
    (mac : MacroElement2D M delta) : Finset MeshEdge2D := by
  classical
  exact M.intEdges.filter fun e ↦ e.posElem ∈ mac.elems ∧ e.negElem ∈ mac.elems

lemma MacroElement2D.intEdges_subset_ghostEdges {M : CutMesh2D} {delta : ℝ}
    (mac : MacroElement2D M delta) : mac.intEdges ⊆ M.ghostEdges := by
  classical
  intro e he
  rw [MacroElement2D.intEdges, Finset.mem_filter] at he
  rw [CutMesh2D.ghostEdges, Finset.mem_filter]
  refine ⟨he.1, ?_⟩
  by_cases hpr : e.posElem = mac.rootElem
  · exact Or.inr (mac.nonroot_mem_cut e.negElem he.2.2 (fun hnr ↦ e.elems_ne (hpr.trans hnr.symm)))
  · exact Or.inl (mac.nonroot_mem_cut e.posElem he.2.1 hpr)

/-- Macroelement partition `\mathcal{M}_h` of `\Omega_{\mathcal{T}_h}` (`Section 6.1`) with
parameter `0 < \delta \le 1`. -/
structure MacroElementPartition2D (M : CutMesh2D) where
  /-- Large-intersection threshold `0 < \delta \le 1`. -/
  delta : ℝ
  /-- Positivity of `\delta`. -/
  delta_pos : 0 < delta
  /-- Upper bound `\delta \le 1`. -/
  delta_le_one : delta ≤ 1
  /-- Finite set of macroelements `\mathcal{M}_h`. -/
  macros : Finset (MacroElement2D M delta)
  /-- Pairwise disjointness of macroelement submeshes `\mathcal{T}_h(T_L)`. -/
  pairwiseDisjoint : ∀ m₁ ∈ macros, ∀ m₂ ∈ macros, m₁ ≠ m₂ → Disjoint m₁.elems m₂.elems
  /-- Every active element `T \in \mathcal{T}_h` belongs to some macroelement. -/
  cover_active : ∀ T ∈ M.activeElems, ∃ m ∈ macros, T ∈ m.elems
  /-- Inductive path-connectivity to `rootElem`: any predicate on `m.elems` holding at
  `m.rootElem` and propagating across `m.intEdges` holds on all of `m.elems`. -/
  reachable_from_root : ∀ m ∈ macros, ∀ (P : Affine.Triangle ℝ Vec2 → Prop),
    P m.rootElem →
    (∀ e ∈ m.intEdges, (P e.posElem → P e.negElem) ∧ (P e.negElem → P e.posElem)) →
    ∀ T ∈ m.elems, P T

lemma CutMesh2D.mem_ghostEdges_iff (M : CutMesh2D) (e : MeshEdge2D) :
    e ∈ M.ghostEdges ↔ e ∈ M.intEdges ∧ (e.posElem ∈ M.cutElems ∨ e.negElem ∈ M.cutElems) := by
  classical
  rw [CutMesh2D.ghostEdges, Finset.mem_filter]

lemma CutMesh2D.mem_bdryGhostEdges_iff (M : CutMesh2D) (e : MeshEdge2D) :
    e ∈ M.bdryGhostEdges ↔
      e ∈ M.intEdges ∧ e.posElem ∈ M.cutElems ∧ e.negElem ∈ M.cutElems := by
  classical
  rw [CutMesh2D.bdryGhostEdges, Finset.mem_filter]

lemma MacroElement2D.mem_intEdges_iff {M : CutMesh2D} {delta : ℝ}
    (mac : MacroElement2D M delta) (e : MeshEdge2D) :
    e ∈ mac.intEdges ↔ e ∈ M.intEdges ∧ e.posElem ∈ mac.elems ∧ e.negElem ∈ mac.elems := by
  classical
  rw [MacroElement2D.intEdges, Finset.mem_filter]

lemma CutMesh2D.mem_largeElems_iff (M : CutMesh2D) (delta : ℝ) (T : Affine.Triangle ℝ Vec2) :
    T ∈ M.largeElems delta ↔
      T ∈ M.activeElems ∧
      delta * MeasureTheory.volume.real T.closedInterior ≤
        MeasureTheory.volume.real (T.closedInterior ∩ M.omega) := by
  rw [CutMesh2D.largeElems, Finset.mem_filter]

lemma CutMesh2D.largeElems_subset_active (M : CutMesh2D) (delta : ℝ) :
    M.largeElems delta ⊆ M.activeElems := by
  intro T hT
  exact ((M.mem_largeElems_iff delta T).mp hT).1

end Papers.arxiv_2304_14230
