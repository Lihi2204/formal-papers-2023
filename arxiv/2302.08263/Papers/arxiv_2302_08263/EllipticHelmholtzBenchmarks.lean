module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhong Ye, Xiang Huang, Hongsheng Liu,
   Bin Dong, "Meta-Auto-Decoder: A Meta-Learning Based Reduced Order Model for Solving
   Parametric Partial Differential Equations", arXiv:2302.08263,
   https://arxiv.org/abs/2302.08263v2, DOI: https://doi.org/10.1007/s42967-023-00293-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2302_08263.PhysicsInformedLoss
public import Papers.arxiv_2302_08263.SinusoidalDecoder
public import Papers.arxiv_2302_08263.VariableDomainWidths

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Variable-Domain 2D Laplace and Heterogeneous Complex PML Helmholtz Benchmarks

This module formalizes the two-dimensional elliptic and acoustic wave PDE benchmarks from Sections
4.3 and 4.4 of Zhanhong Ye, Xiang Huang, Hongsheng Liu, and Bin Dong, *Meta-Auto-Decoder: A
Meta-Learning Based Reduced Order Model for Solving Parametric Partial Differential Equations*
(`arXiv:2302.08263v2`):

1. **Variable-domain 2D Laplace's equation on subdomains of the unit disk**: the 2D Laplacian
   residual `laplaceResidual2D` and Dirichlet boundary residual `dirichletBoundaryResidual`, the
   compact convex master unit disk `unitDisk2D`, convex polygonal subdomains `polygonDomain` and
   interior elliptical extrapolation subdomains `ellipseDomain`, smooth real and imaginary harmonic
   Fourier modes `harmonicRealMode` and `harmonicImagMode` together with `M`-mode linear
   combinations `harmonicCombo`, exact vanishing of continuous and Monte Carlo physics-informed
   losses under boundary-trace agreement on `frontier Ω`, the `√M`-Lipschitz master-domain harmonic
   decoder `harmonicDiskDecoder` achieving `masterDecoderWidth = 0` across arbitrary heterogeneous
   subdomain families inside `unitDisk2D`, and pre-trained latent centroid initialization
   `latentCentroid`.
2. **2D heterogeneous complex PML Helmholtz equation and complex sinusoidal decoders**: the domain
   `helmholtzDomain = [0, 4]²`, physical core `helmholtzPhysicalCore L = [L, 4 - L]²`, and open
   core `helmholtzOpenCore L = (L, 4 - L)²`, the smooth Gaussian source `helmholtzGaussSource`, the
   perfectly matched layer damping `pmlDamping` and nonvanishing complex coordinate-stretching
   profile `pmlProfile` (including everywhere differentiability on `ℝ` for `L < 2`, unit value on
   the physical core, and strict positive imaginary part on the absorption strip), the complex PML
   Helmholtz operator `pmlHelmholtzOp` and its exact reduction to the unweighted Helmholtz operator
   on the open physical core, the `2π`-periodic smooth skull-ring harmonic boundary curve
   `skullHarmonicCurve`, normalized complex plane waves `helmholtzNormalizedWave` with unit
   source-center amplitude and vanishing PML-excluded physics-informed losses, and the real linear
   isometries `euclidTwoComplexLinearIsometryEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` and
   `continuousMapComplexLinearIsometryEquiv : C(X, EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] C(X, ℂ)` lifting
   two-channel `SinusoidalNet` and `SinusoidalILNet` decoders to `C(Ω, ℂ)` with preserved
   Lipschitz constants.

## Main declarations

* `Papers.arxiv_2302_08263.laplaceResidual2D`, `Papers.arxiv_2302_08263.unitDisk2D`,
  `Papers.arxiv_2302_08263.dirichletBoundaryResidual`,
  `Papers.arxiv_2302_08263.polygonDomain`, `Papers.arxiv_2302_08263.ellipseDomain`:
  2D Laplace PDE/boundary operators, master unit disk, and variable polygonal/elliptical subdomains.
* `Papers.arxiv_2302_08263.harmonicRealMode`, `Papers.arxiv_2302_08263.harmonicImagMode`,
  `Papers.arxiv_2302_08263.harmonicCombo`, `Papers.arxiv_2302_08263.harmonicDiskLip`,
  `Papers.arxiv_2302_08263.harmonicDiskDecoder`, `Papers.arxiv_2302_08263.latentCentroid`,
  `Papers.arxiv_2302_08263.masterDecoderWidth_harmonicDisk_eq_zero`,
  `Papers.arxiv_2302_08263.sInf_madFineTuneLObj_le_latentCentroid`:
  harmonic Fourier modes, zero `piLoss` / `mcPiLoss`, vanishing master-domain decoder width over
  heterogeneous subdomains, and latent centroid initialization.
* `Papers.arxiv_2302_08263.helmholtzDomain`, `Papers.arxiv_2302_08263.pmlDamping`,
  `Papers.arxiv_2302_08263.helmholtzOpenCore`, `Papers.arxiv_2302_08263.pmlProfile`,
  `Papers.arxiv_2302_08263.helmholtzPhysicalCore`, `Papers.arxiv_2302_08263.pmlHelmholtzOp`,
  `Papers.arxiv_2302_08263.helmholtzGaussSource`,
  `Papers.arxiv_2302_08263.pmlHelmholtzResidual`,
  `Papers.arxiv_2302_08263.pmlHelmholtzOp_eq_on_openPhysicalCore`:
  2D heterogeneous complex PML Helmholtz geometry, Gaussian source, nonvanishing differentiable PML
  profile, and physical-core operator reduction.
* `Papers.arxiv_2302_08263.skullHarmonicCurve`,
  `Papers.arxiv_2302_08263.helmholtzNormalizedWave`,
  `Papers.arxiv_2302_08263.pmlHelmholtzResidual_helmholtzNormalizedWave_eq_zero`,
  `Papers.arxiv_2302_08263.piLoss_helmholtzNormalizedWave_eq_zero`,
  `Papers.arxiv_2302_08263.mcPiLoss_helmholtzNormalizedWave_eq_zero`: smooth `2π`-periodic skull
  curve and source-normalized complex plane waves with zero PML-excluded losses.
* `Papers.arxiv_2302_08263.euclidTwoComplexLinearIsometryEquiv`,
  `Papers.arxiv_2302_08263.continuousMapComplexLinearIsometryEquiv`,
  `Papers.arxiv_2302_08263.SinusoidalNet.complexDecoder`,
  `Papers.arxiv_2302_08263.SinusoidalNet.lipschitzWith_complexDecoder`,
  `Papers.arxiv_2302_08263.SinusoidalILNet.complexDecoder`,
  `Papers.arxiv_2302_08263.SinusoidalILNet.lipschitzWith_complexDecoder`: isometric
  identifications `ℝ² ≃ₗᵢ[ℝ] ℂ` and `C(X, ℝ²) ≃ₗᵢ[ℝ] C(X, ℂ)`, and complex-valued `MAD` / `MAD-IL`
  decoders.

## Source correspondence

* `sn-article.tex` (`arXiv:2302.08263v2`):
  - `sec:laplace`, `def:laplace`, `fig:laplace_polygon_result`, `fig:laplace_ellipse_result`:
    `Papers.arxiv_2302_08263.laplaceResidual2D`,
    `Papers.arxiv_2302_08263.dirichletBoundaryResidual`, `Papers.arxiv_2302_08263.unitDisk2D`,
    `Papers.arxiv_2302_08263.polygonDomain`, `Papers.arxiv_2302_08263.ellipseDomain`,
    `Papers.arxiv_2302_08263.polygonDomain_subset_unitDisk2D`,
    `Papers.arxiv_2302_08263.isCompact_ellipseDomain`,
    `Papers.arxiv_2302_08263.ellipseDomain_subset_unitDisk2D`,
    `Papers.arxiv_2302_08263.harmonicRealMode`, `Papers.arxiv_2302_08263.harmonicImagMode`,
    `Papers.arxiv_2302_08263.harmonicCombo`, `Papers.arxiv_2302_08263.harmonicDiskLip`,
    `Papers.arxiv_2302_08263.laplaceResidual2D_harmonicRealMode`,
    `Papers.arxiv_2302_08263.laplaceResidual2D_harmonicImagMode`,
    `Papers.arxiv_2302_08263.laplaceResidual2D_harmonicCombo`,
    `Papers.arxiv_2302_08263.piLoss_laplace_harmonicCombo_eq_zero`,
    `Papers.arxiv_2302_08263.mcPiLoss_laplace_harmonicCombo_eq_zero`,
    `Papers.arxiv_2302_08263.harmonicDiskDecoder`, `Papers.arxiv_2302_08263.latentCentroid`,
    `Papers.arxiv_2302_08263.lipschitzWith_harmonicDiskDecoder`,
    `Papers.arxiv_2302_08263.masterDecoderWidth_harmonicDisk_eq_zero`,
    `Papers.arxiv_2302_08263.masterDecoderWidth_polygon_harmonic_eq_zero`,
    `Papers.arxiv_2302_08263.masterDecoderWidth_ellipse_harmonic_eq_zero`,
    `Papers.arxiv_2302_08263.latentCentroid_mem_closedBall`,
    `Papers.arxiv_2302_08263.sInf_madFineTuneLObj_le_latentCentroid`
  - `sec:helmholtz`, `fig:helmholtz_sos_eg`, `fig:helmholtz_NNarch2`, `fig:helmholtz_MAD_lm_il`:
    `Papers.arxiv_2302_08263.helmholtzDomain`, `Papers.arxiv_2302_08263.pmlDamping`,
    `Papers.arxiv_2302_08263.helmholtzOpenCore`, `Papers.arxiv_2302_08263.pmlProfile`,
    `Papers.arxiv_2302_08263.helmholtzPhysicalCore`, `Papers.arxiv_2302_08263.pmlHelmholtzOp`,
    `Papers.arxiv_2302_08263.helmholtzGaussSource`,
    `Papers.arxiv_2302_08263.contDiff_helmholtzGaussSource`,
    `Papers.arxiv_2302_08263.helmholtzGaussSource_pos`,
    `Papers.arxiv_2302_08263.helmholtzGaussSource_le_one`,
    `Papers.arxiv_2302_08263.helmholtzGaussSource_center`,
    `Papers.arxiv_2302_08263.one_le_norm_pmlProfile`,
    `Papers.arxiv_2302_08263.pmlProfile_ne_zero`, `Papers.arxiv_2302_08263.pmlProfile_im_pos`,
    `Papers.arxiv_2302_08263.pmlProfile_eq_one_of_mem_Icc`,
    `Papers.arxiv_2302_08263.differentiable_pmlDamping_sq`,
    `Papers.arxiv_2302_08263.differentiable_pmlProfile`,
    `Papers.arxiv_2302_08263.pmlHelmholtzResidual`,
    `Papers.arxiv_2302_08263.pmlHelmholtzOp_eq_on_openPhysicalCore`,
    `Papers.arxiv_2302_08263.skullHarmonicCurve`,
    `Papers.arxiv_2302_08263.contDiff_skullHarmonicCurve`,
    `Papers.arxiv_2302_08263.periodic_skullHarmonicCurve`,
    `Papers.arxiv_2302_08263.helmholtzNormalizedWave`,
    `Papers.arxiv_2302_08263.helmholtzNormalizedWave_source_center`,
    `Papers.arxiv_2302_08263.norm_helmholtzNormalizedWave`,
    `Papers.arxiv_2302_08263.helmholtzNormalizedWave_quarter_wavelength`,
    `Papers.arxiv_2302_08263.pmlHelmholtzResidual_helmholtzNormalizedWave_eq_zero`,
    `Papers.arxiv_2302_08263.piLoss_helmholtzNormalizedWave_eq_zero`,
    `Papers.arxiv_2302_08263.mcPiLoss_helmholtzNormalizedWave_eq_zero`,
    `Papers.arxiv_2302_08263.euclidTwoComplexLinearIsometryEquiv`,
    `Papers.arxiv_2302_08263.continuousMapComplexLinearIsometryEquiv`,
    `Papers.arxiv_2302_08263.SinusoidalNet.complexDecoder`,
    `Papers.arxiv_2302_08263.SinusoidalNet.lipschitzWith_complexDecoder`,
    `Papers.arxiv_2302_08263.SinusoidalILNet.complexDecoder`,
    `Papers.arxiv_2302_08263.SinusoidalILNet.lipschitzWith_complexDecoder`,
    `Papers.arxiv_2302_08263.decoderWidth_complexWavefield_eq`,
    `Papers.arxiv_2302_08263.helmholtzSinusoidalDecoders_nonconstant`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_08263

open MeasureTheory Set
open scoped NNReal Matrix

/-! ### 1. Variable-Domain 2D Laplace Operator and Subdomains of the Unit Disk -/

section LaplaceDomains

/-- Two-dimensional Laplacian residual `∂²u/∂x₀² + ∂²u/∂x₁²` evaluated via iterated directional
coordinate derivatives on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def laplaceResidual2D (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) s) (x 0) +
    deriv (fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) s) (x 1)
theorem laplaceResidual2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : laplaceResidual2D u x =
      deriv (fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) s) (x 0) +
        deriv (fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) s) (x 1) := by rfl

/-- Scalar Dirichlet boundary residual `u y - g y` against boundary data `g` on `ℝ²`. -/
def dirichletBoundaryResidual (g u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ := u y - g y
theorem dirichletBoundaryResidual_def (g u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : dirichletBoundaryResidual g u y = u y - g y := by rfl
@[simp, grind =] theorem dirichletBoundaryResidual_self (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : dirichletBoundaryResidual g g y = 0 := by
  simp [dirichletBoundaryResidual_def]
@[simp, grind =] theorem dirichletBoundaryResidual_eq_zero_iff {g u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} : dirichletBoundaryResidual g u y = 0 ↔ u y = g y := by
  rw [dirichletBoundaryResidual_def, sub_eq_zero]

/-- Closed Euclidean unit disk `{x ∈ ℝ² | ‖x‖ ≤ 1}` serving as the master domain for variable
polygonal and interior elliptical Laplace domains. -/
noncomputable def unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
theorem unitDisk2D_def : unitDisk2D = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl
@[simp, grind =] theorem mem_unitDisk2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitDisk2D ↔ ‖x‖ ≤ 1 := by simp [unitDisk2D_def]
/-- Compactness of the closed unit disk `unitDisk2D`. -/
theorem isCompact_unitDisk2D : IsCompact unitDisk2D := by
  rw [unitDisk2D_def]; exact isCompact_closedBall 0 1
/-- Compact-space instance on `unitDisk2D`. -/
scoped instance instCompactSpaceUnitDisk2D : CompactSpace unitDisk2D :=
  isCompact_iff_compactSpace.mp isCompact_unitDisk2D
/-- Convexity of the closed unit disk `unitDisk2D`. -/
theorem convex_unitDisk2D : Convex ℝ unitDisk2D := by
  rw [unitDisk2D_def]; exact convex_closedBall 0 1
/-- Nonemptiness of the closed unit disk `unitDisk2D`. -/
scoped instance instNonemptyUnitDisk2D : Nonempty unitDisk2D :=
  ⟨⟨0, by simp⟩⟩

/-- Convex polygonal computational domain spanned by `k` vertices `verts : Fin k → ℝ²`. -/
def polygonDomain {k : ℕ} (verts : Fin k → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range verts)
theorem polygonDomain_def {k : ℕ} (verts : Fin k → EuclideanSpace ℝ (Fin 2)) :
    polygonDomain verts = convexHull ℝ (Set.range verts) := by rfl
/-- Every vertex `verts i` belongs to `polygonDomain verts`. -/
theorem mem_polygonDomain_verts {k : ℕ} (verts : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    verts i ∈ polygonDomain verts := by
  rw [polygonDomain_def]; exact subset_convexHull ℝ (Set.range verts) ⟨i, rfl⟩
/-- Convexity of `polygonDomain verts`. -/
theorem convex_polygonDomain {k : ℕ} (verts : Fin k → EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (polygonDomain verts) := by
  rw [polygonDomain_def]; exact convex_convexHull ℝ (Set.range verts)
/-- Compactness of `polygonDomain verts` as the convex hull of a finite vertex set in `ℝ²`. -/
theorem isCompact_polygonDomain {k : ℕ} (verts : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCompact (polygonDomain verts) := by
  rw [polygonDomain_def]; exact (Set.finite_range verts).isCompact_convexHull ℝ
/-- Compact-space instance on `polygonDomain verts`. -/
scoped instance instCompactSpacePolygonDomain {k : ℕ} (verts : Fin k → EuclideanSpace ℝ (Fin 2)) :
    CompactSpace (polygonDomain verts) := isCompact_iff_compactSpace.mp (isCompact_polygonDomain _)
/-- For `0 < k`, `polygonDomain verts` is nonempty. -/
theorem nonempty_polygonDomain {k : ℕ} (hk : 0 < k) (verts : Fin k → EuclideanSpace ℝ (Fin 2)) :
    (polygonDomain verts).Nonempty := ⟨verts ⟨0, hk⟩, mem_polygonDomain_verts verts ⟨0, hk⟩⟩
/-- Any polygon whose vertices lie in the closed unit disk (in particular, any `k`-gon inscribed
in the unit circle) is contained in `unitDisk2D`. -/
theorem polygonDomain_subset_unitDisk2D {k : ℕ} {verts : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hverts : ∀ i, ‖verts i‖ ≤ 1) : polygonDomain verts ⊆ unitDisk2D := by
  rw [polygonDomain_def]
  exact convexHull_min (Set.range_subset_iff.mpr fun i ↦ mem_unitDisk2D_iff.mpr (hverts i))
    convex_unitDisk2D

/-- Axis-aligned elliptical computational domain `{x ∈ ℝ² | ((x₀ - c₀)/a)² + ((x₁ - c₁)/b)² ≤ 1}`
for the variable-domain Laplace extrapolation benchmark. -/
def ellipseDomain (center : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ((x 0 - center 0) / a) ^ 2 + ((x 1 - center 1) / b) ^ 2 ≤ 1}
theorem ellipseDomain_def (center : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ellipseDomain center a b =
      {x | ((x 0 - center 0) / a) ^ 2 + ((x 1 - center 1) / b) ^ 2 ≤ 1} := by rfl
@[simp, grind =] theorem mem_ellipseDomain_iff {center x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    x ∈ ellipseDomain center a b ↔
      ((x 0 - center 0) / a) ^ 2 + ((x 1 - center 1) / b) ^ 2 ≤ 1 := by rfl
/-- The center `center` always belongs to `ellipseDomain center a b`. -/
theorem center_mem_ellipseDomain (center : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    center ∈ ellipseDomain center a b := by simp
/-- Nonemptiness of `ellipseDomain center a b`. -/
theorem nonempty_ellipseDomain (center : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    (ellipseDomain center a b).Nonempty := ⟨center, center_mem_ellipseDomain center a b⟩

/-- Convexity of `ellipseDomain center a b`. -/
theorem convex_ellipseDomain (center : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    Convex ℝ (ellipseDomain center a b) := by
  intro x hx y hy u v hu hv huv; rw [mem_ellipseDomain_iff] at hx hy ⊢
  set A₁ : ℝ := (x 0 - center 0) / a; set B₁ : ℝ := (x 1 - center 1) / b
  set A₂ : ℝ := (y 0 - center 0) / a; set B₂ : ℝ := (y 1 - center 1) / b
  have h0 : ((u • x + v • y) 0 - center 0) / a = u * A₁ + v * A₂ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A₁, A₂]
    conv_lhs => rw [show center 0 = (u + v) * center 0 by rw [huv, one_mul]]
    ring
  have h1 : ((u • x + v • y) 1 - center 1) / b = u * B₁ + v * B₂ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, B₁, B₂]
    conv_lhs => rw [show center 1 = (u + v) * center 1 by rw [huv, one_mul]]
    ring
  rw [h0, h1]
  have hid : (u * A₁ + v * A₂) ^ 2 + (u * B₁ + v * B₂) ^ 2 =
      (u + v) * (u * (A₁ ^ 2 + B₁ ^ 2) + v * (A₂ ^ 2 + B₂ ^ 2)) -
        u * v * ((A₁ - A₂) ^ 2 + (B₁ - B₂) ^ 2) := by ring
  rw [huv, one_mul] at hid
  have hdiff : 0 ≤ u * v * ((A₁ - A₂) ^ 2 + (B₁ - B₂) ^ 2) := by positivity
  linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]

/-- Closedness of `ellipseDomain center a b` in `ℝ²`. -/
theorem isClosed_ellipseDomain (center : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IsClosed (ellipseDomain center a b) := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  exact isClosed_le (by fun_prop) continuous_const

/-- For `0 < a` and `0 < b`, every `x ∈ ellipseDomain center a b` satisfies
`‖x - center‖ ≤ max a b`. -/
theorem norm_sub_center_le_of_mem_ellipseDomain {center x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ ellipseDomain center a b) : ‖x - center‖ ≤ max a b := by
  rw [mem_ellipseDomain_iff] at hx; set M : ℝ := max a b
  have hx0 : (x 0 - center 0) ^ 2 ≤ M ^ 2 * ((x 0 - center 0) / a) ^ 2 := by
    rw [show (x 0 - center 0) ^ 2 = a ^ 2 * ((x 0 - center 0) / a) ^ 2 by field_simp [ha.ne']]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (le_max_left a b) 2) (sq_nonneg _)
  have hx1 : (x 1 - center 1) ^ 2 ≤ M ^ 2 * ((x 1 - center 1) / b) ^ 2 := by
    rw [show (x 1 - center 1) ^ 2 = b ^ 2 * ((x 1 - center 1) / b) ^ 2 by field_simp [hb.ne']]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (le_max_right a b) 2) (sq_nonneg _)
  have hsq : ‖x - center‖ ^ 2 ≤ M ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg M]
  exact nonneg_le_nonneg_of_sq_le_sq (ha.le.trans (le_max_left a b)) (by simpa [sq] using hsq)

/-- Compactness of `ellipseDomain center a b` for positive semi-axes `0 < a` and `0 < b`. -/
theorem isCompact_ellipseDomain (center : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IsCompact (ellipseDomain center a b) :=
  (isCompact_closedBall center (max a b)).of_isClosed_subset (isClosed_ellipseDomain center a b)
    fun _ hx ↦ Metric.mem_closedBall.mpr
      ((dist_eq_norm _ _).trans_le (norm_sub_center_le_of_mem_ellipseDomain ha hb hx))

/-- Any ellipse with `0 < a`, `0 < b`, and `‖center‖ + max a b ≤ 1` lies inside `unitDisk2D`. -/
theorem ellipseDomain_subset_unitDisk2D {center : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsub : ‖center‖ + max a b ≤ 1) :
    ellipseDomain center a b ⊆ unitDisk2D := by
  intro x hx; rw [mem_unitDisk2D_iff]
  calc ‖x‖ = ‖center + (x - center)‖ := by rw [add_sub_cancel]
    _ ≤ ‖center‖ + max a b := (norm_add_le _ _).trans
      (add_le_add_right (norm_sub_center_le_of_mem_ellipseDomain ha hb hx) _)
    _ ≤ 1 := hsub

end LaplaceDomains

/-! ### 2. Harmonic Fourier Modes, Master-Domain Decoder Width, and Latent Centroid -/

section LaplaceHarmonicAndWidth

private noncomputable def planarComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
private lemma contDiff_planarComplex : ContDiff ℝ ⊤ planarComplex :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2) (i := 0))).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2) (i := 1))))

/-- Degree-`m` real harmonic polynomial mode `Re((x₀ + i x₁)^m)` on `ℝ²`. -/
noncomputable def harmonicRealMode (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).re
theorem harmonicRealMode_def (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicRealMode m x = (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).re := by rfl

/-- Degree-`m` imaginary harmonic polynomial mode `Im((x₀ + i x₁)^m)` on `ℝ²`. -/
noncomputable def harmonicImagMode (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).im
theorem harmonicImagMode_def (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicImagMode m x = (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).im := by rfl

/-- `M`-mode Fourier-harmonic linear combination on `ℝ²` with `2 * M` real coefficients `c`. -/
noncomputable def harmonicCombo {M : ℕ} (c : EuclideanSpace ℝ (Fin (2 * M)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ m : Fin M,
    (c (Fin.cast (two_mul M).symm (Fin.castAdd M m)) * harmonicRealMode (m.1 + 1) x +
      c (Fin.cast (two_mul M).symm (Fin.natAdd M m)) * harmonicImagMode (m.1 + 1) x)
theorem harmonicCombo_def {M : ℕ} (c : EuclideanSpace ℝ (Fin (2 * M)))
    (x : EuclideanSpace ℝ (Fin 2)) : harmonicCombo c x =
      ∑ m : Fin M,
        (c (Fin.cast (two_mul M).symm (Fin.castAdd M m)) * harmonicRealMode (m.1 + 1) x +
          c (Fin.cast (two_mul M).symm (Fin.natAdd M m)) * harmonicImagMode (m.1 + 1) x) := by rfl

/-- `C^∞` smoothness of `harmonicRealMode m` on `ℝ²`. -/
theorem contDiff_harmonicRealMode (m : ℕ) : ContDiff ℝ ⊤ (harmonicRealMode m) := by
  rw [funext (harmonicRealMode_def m)]
  exact Complex.reCLM.contDiff.comp (contDiff_planarComplex.pow m)
/-- `C^∞` smoothness of `harmonicImagMode m` on `ℝ²`. -/
theorem contDiff_harmonicImagMode (m : ℕ) : ContDiff ℝ ⊤ (harmonicImagMode m) := by
  rw [funext (harmonicImagMode_def m)]
  exact Complex.imCLM.contDiff.comp (contDiff_planarComplex.pow m)
/-- `C^∞` smoothness of `harmonicCombo c` on `ℝ²`. -/
theorem contDiff_harmonicCombo {M : ℕ} (c : EuclideanSpace ℝ (Fin (2 * M))) :
    ContDiff ℝ ⊤ (harmonicCombo c) := by
  rw [funext (harmonicCombo_def c)]
  exact ContDiff.sum fun m _ ↦ (contDiff_const.mul (contDiff_harmonicRealMode (m.1 + 1))).add
    (contDiff_const.mul (contDiff_harmonicImagMode (m.1 + 1)))

private def HasSecondPartials2D (u uxx uyy : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ ux uy : EuclideanSpace ℝ (Fin 2) → ℝ,
    (∀ (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      HasDerivAt (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) (ux (WithLp.toLp 2 ![s, x 1])) s) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun s ↦ ux (WithLp.toLp 2 ![s, x 1])) (uxx x) (x 0)) ∧
    (∀ (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      HasDerivAt (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) (uy (WithLp.toLp 2 ![x 0, s])) s) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun s ↦ uy (WithLp.toLp 2 ![x 0, s])) (uyy x) (x 1))

private lemma laplaceResidual2D_of_hasSecondPartials2D {u uxx uyy : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : HasSecondPartials2D u uxx uyy) (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceResidual2D u x = uxx x + uyy x := by
  obtain ⟨ux, uy, hux, huxx, huy, huyy⟩ := h
  rw [laplaceResidual2D_def, show (fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) s) =
      fun s ↦ ux (WithLp.toLp 2 ![s, x 1]) from funext fun s ↦ (hux x s).deriv,
    (huxx x).deriv, show (fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) s) =
      fun s ↦ uy (WithLp.toLp 2 ![x 0, s]) from funext fun s ↦ (huy x s).deriv, (huyy x).deriv]

private lemma hasSecondPartials2D_const_mul (a : ℝ) {u uxx uyy : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : HasSecondPartials2D u uxx uyy) :
    HasSecondPartials2D (fun x ↦ a * u x) (fun x ↦ a * uxx x) (fun x ↦ a * uyy x) := by
  obtain ⟨ux, uy, hux, huxx, huy, huyy⟩ := h
  exact ⟨fun x ↦ a * ux x, fun x ↦ a * uy x, fun x s ↦ (hux x s).const_mul a,
    fun x ↦ (huxx x).const_mul a, fun x s ↦ (huy x s).const_mul a, fun x ↦ (huyy x).const_mul a⟩

private lemma hasSecondPartials2D_add {u₁ uxx₁ uyy₁ u₂ uxx₂ uyy₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : HasSecondPartials2D u₁ uxx₁ uyy₁) (h₂ : HasSecondPartials2D u₂ uxx₂ uyy₂) :
    HasSecondPartials2D (fun x ↦ u₁ x + u₂ x) (fun x ↦ uxx₁ x + uxx₂ x)
      (fun x ↦ uyy₁ x + uyy₂ x) := by
  obtain ⟨ux₁, uy₁, hux₁, huxx₁, huy₁, huyy₁⟩ := h₁
  obtain ⟨ux₂, uy₂, hux₂, huxx₂, huy₂, huyy₂⟩ := h₂
  exact ⟨fun x ↦ ux₁ x + ux₂ x, fun x ↦ uy₁ x + uy₂ x, fun x s ↦ (hux₁ x s).add (hux₂ x s),
    fun x ↦ (huxx₁ x).add (huxx₂ x), fun x s ↦ (huy₁ x s).add (huy₂ x s),
    fun x ↦ (huyy₁ x).add (huyy₂ x)⟩

private lemma hasSecondPartials2D_sum {ι : Type*} (s : Finset ι)
    {u uxx uyy : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : ∀ i ∈ s, HasSecondPartials2D (u i) (uxx i) (uyy i)) :
    HasSecondPartials2D (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, uxx i x)
      (fun x ↦ ∑ i ∈ s, uyy i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, fun _ _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ),
      fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ),
      fun _ _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ),
      fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ)⟩
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using hasSecondPartials2D_add
      (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private noncomputable def cpowDeriv : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, z => ((n + 1 : ℕ) : ℂ) * z ^ n
private lemma hasDerivAt_ofReal_complex (s : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := by
  simpa using! (hasDerivAt_id s).ofReal_comp
private lemma hasDerivAt_re_comp {g : ℝ → ℂ} {g' : ℂ} {s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ (g t).re) g'.re s := by
  simpa using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hg
private lemma hasDerivAt_im_comp {g : ℝ → ℂ} {g' : ℂ} {s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ (g t).im) g'.im s := by
  simpa using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hg
private lemma hasDerivAt_cpow {g : ℝ → ℂ} {g' : ℂ} {s : ℝ} (hg : HasDerivAt g g' s) :
    ∀ m : ℕ, HasDerivAt (fun t ↦ g t ^ m) (cpowDeriv m (g s) * g') s
  | 0 => by simpa [cpowDeriv] using hasDerivAt_const s (1 : ℂ)
  | 1 => by simpa [cpowDeriv] using hg
  | n + 2 => (hasDerivAt_cpow hg (n + 1)).mul hg |>.congr_deriv (by simp [cpowDeriv]; ring)
private lemma hasDerivAt_cpowDeriv {g : ℝ → ℂ} {g' : ℂ} {s : ℝ} (hg : HasDerivAt g g' s) :
    ∀ m : ℕ, HasDerivAt (fun t ↦ cpowDeriv m (g t) * g')
      (cpowDeriv (m - 1) (g s) * ((m : ℂ) * (g' * g'))) s
  | 0 => by simpa [cpowDeriv] using hasDerivAt_const s (0 : ℂ)
  | n + 1 => (((hasDerivAt_cpow hg n).const_mul ((n + 1 : ℕ) : ℂ)).mul_const g').congr_deriv
      (by simp only [cpowDeriv, Nat.add_sub_cancel]; push_cast; ring)

private lemma hasSecondPartials2D_harmonicModes (m : ℕ) :
    ∃ w : EuclideanSpace ℝ (Fin 2) → ℂ,
      HasSecondPartials2D (harmonicRealMode m) (fun x ↦ (w x).re) (fun x ↦ -(w x).re) ∧
      HasSecondPartials2D (harmonicImagMode m) (fun x ↦ (w x).im) (fun x ↦ -(w x).im) := by
  let vx : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ cpowDeriv m (planarComplex x) * 1
  let vy : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ cpowDeriv m (planarComplex x) * Complex.I
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    cpowDeriv (m - 1) (planarComplex x) * ((m : ℂ) * (1 * 1))
  have hx1 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ planarComplex (WithLp.toLp 2 ![t, x 1]) ^ m)
        (vx (WithLp.toLp 2 ![s, x 1])) s := fun x s ↦
    hasDerivAt_cpow ((hasDerivAt_ofReal_complex s).add_const (Complex.I * (x 1 : ℂ))) m
  have hx2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun s : ℝ ↦ vx (WithLp.toLp 2 ![s, x 1])) (w x) (x 0) := fun x ↦
    hasDerivAt_cpowDeriv ((hasDerivAt_ofReal_complex (x 0)).add_const (Complex.I * (x 1 : ℂ))) m
  have hy_lin : ∀ (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ (x 0 : ℂ) + Complex.I * (t : ℂ)) Complex.I s := fun x s ↦ by
    simpa [mul_one] using ((hasDerivAt_ofReal_complex s).const_mul Complex.I).const_add (x 0 : ℂ)
  have hy1 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ planarComplex (WithLp.toLp 2 ![x 0, t]) ^ m)
        (vy (WithLp.toLp 2 ![x 0, s])) s := fun x s ↦ hasDerivAt_cpow (hy_lin x s) m
  have hy2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun s : ℝ ↦ vy (WithLp.toLp 2 ![x 0, s])) (-w x) (x 1) := fun x ↦
    (hasDerivAt_cpowDeriv (hy_lin x (x 1)) m).congr_deriv (by
      dsimp [planarComplex, w]
      linear_combination cpowDeriv (m - 1) ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) * (m : ℂ) *
        Complex.I_mul_I)
  exact ⟨w,
    ⟨fun x ↦ (vx x).re, fun x ↦ (vy x).re, fun x s ↦ hasDerivAt_re_comp (hx1 x s),
      fun x ↦ hasDerivAt_re_comp (hx2 x), fun x s ↦ hasDerivAt_re_comp (hy1 x s),
      fun x ↦ by simpa using hasDerivAt_re_comp (hy2 x)⟩,
    ⟨fun x ↦ (vx x).im, fun x ↦ (vy x).im, fun x s ↦ hasDerivAt_im_comp (hx1 x s),
      fun x ↦ hasDerivAt_im_comp (hx2 x), fun x s ↦ hasDerivAt_im_comp (hy1 x s),
      fun x ↦ by simpa using hasDerivAt_im_comp (hy2 x)⟩⟩

/-- Exact harmonicity of every real Fourier mode `harmonicRealMode m` on `ℝ²`. -/
@[simp, grind =] theorem laplaceResidual2D_harmonicRealMode (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceResidual2D (harmonicRealMode m) x = 0 := by
  obtain ⟨w, hre, -⟩ := hasSecondPartials2D_harmonicModes m
  rw [laplaceResidual2D_of_hasSecondPartials2D hre x, add_neg_cancel]

/-- Exact harmonicity of every imaginary Fourier mode `harmonicImagMode m` on `ℝ²`. -/
@[simp, grind =] theorem laplaceResidual2D_harmonicImagMode (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceResidual2D (harmonicImagMode m) x = 0 := by
  obtain ⟨w, -, him⟩ := hasSecondPartials2D_harmonicModes m
  rw [laplaceResidual2D_of_hasSecondPartials2D him x, add_neg_cancel]

/-- Exact harmonicity of every `M`-mode Fourier-harmonic linear combination `harmonicCombo c`. -/
@[simp, grind =] theorem laplaceResidual2D_harmonicCombo {M : ℕ}
    (c : EuclideanSpace ℝ (Fin (2 * M))) (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceResidual2D (harmonicCombo c) x = 0 := by
  have hterm : ∀ m : Fin M, ∃ uxx uyy : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasSecondPartials2D
        (fun y ↦ c (Fin.cast (two_mul M).symm (Fin.castAdd M m)) * harmonicRealMode (m.1 + 1) y +
          c (Fin.cast (two_mul M).symm (Fin.natAdd M m)) * harmonicImagMode (m.1 + 1) y)
        uxx uyy ∧ ∀ y, uxx y + uyy y = 0 := fun m ↦ by
    obtain ⟨w, hre, him⟩ := hasSecondPartials2D_harmonicModes (m.1 + 1)
    exact ⟨_, _, hasSecondPartials2D_add (hasSecondPartials2D_const_mul _ hre)
      (hasSecondPartials2D_const_mul _ him), fun y ↦ by ring⟩
  choose uxx uyy hpart hzero using hterm
  have hsum := hasSecondPartials2D_sum Finset.univ fun m _ ↦ hpart m
  rw [funext (harmonicCombo_def c), laplaceResidual2D_of_hasSecondPartials2D hsum x,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun m _ ↦ hzero m x

/-- When boundary data `g` agrees with `harmonicCombo c` on `∂Ω = frontier Ω` and `μ_bc` is
supported on `frontier Ω` (`μ_bc (frontier Ω)ᶜ = 0`), `piLoss` vanishes identically. -/
theorem piLoss_laplace_harmonicCombo_eq_zero {M : ℕ} (c : EuclideanSpace ℝ (Fin (2 * M)))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (μ_int : Measure (EuclideanSpace ℝ (Fin 2))) {μ_bc : Measure (EuclideanSpace ℝ (Fin 2))}
    (w_bc : ℝ) (hg : Set.EqOn g (harmonicCombo c) (frontier Ω)) (hμ_bc : μ_bc (frontier Ω)ᶜ = 0) :
    piLoss laplaceResidual2D (dirichletBoundaryResidual g) μ_int μ_bc w_bc (harmonicCombo c) =
      0 := by
  rw [piLoss_def]
  have hint : (∫ x, ‖laplaceResidual2D (harmonicCombo c) x‖ ^ 2 ∂μ_int) = 0 := by simp
  have hae : (fun y ↦ ‖dirichletBoundaryResidual g (harmonicCombo c) y‖ ^ 2) =ᵐ[μ_bc] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hμ_bc
    intro hmem; exact hy (by simp [dirichletBoundaryResidual_def, hg hmem])
  rw [hint, integral_eq_zero_of_ae hae]; ring

/-- When boundary data `g` agrees with `harmonicCombo c` on `∂Ω = frontier Ω` and all boundary
collocation points `x_bc j` lie in `frontier Ω`, `mcPiLoss` vanishes identically. -/
theorem mcPiLoss_laplace_harmonicCombo_eq_zero {M M_r M_bc : ℕ}
    (c : EuclideanSpace ℝ (Fin (2 * M))) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (w_bc : ℝ) (x_r : Fin M_r → EuclideanSpace ℝ (Fin 2))
    {x_bc : Fin M_bc → EuclideanSpace ℝ (Fin 2)} (hg : Set.EqOn g (harmonicCombo c) (frontier Ω))
    (hx_bc : ∀ j, x_bc j ∈ frontier Ω) :
    mcPiLoss laplaceResidual2D (dirichletBoundaryResidual g) w_bc x_r x_bc (harmonicCombo c) =
      0 := by
  have hbc : ∀ j : Fin M_bc, dirichletBoundaryResidual g (harmonicCombo c) (x_bc j) = 0 :=
    fun j ↦ by simp [dirichletBoundaryResidual_def, hg (hx_bc j)]
  simp [mcPiLoss_def, hbc]

/-- Explicit Lipschitz constant `√M` of the `M`-mode unit-disk decoder `harmonicDiskDecoder M`. -/
noncomputable def harmonicDiskLip (M : ℕ) : ℝ≥0 := Real.toNNReal (Real.sqrt M)
theorem harmonicDiskLip_def (M : ℕ) : harmonicDiskLip M = Real.toNNReal (Real.sqrt M) := by rfl
@[simp, grind =] theorem coe_harmonicDiskLip (M : ℕ) : (harmonicDiskLip M : ℝ) = Real.sqrt M := by
  rw [harmonicDiskLip_def]; exact Real.coe_toNNReal _ (Real.sqrt_nonneg _)

/-- Master-domain `M`-mode harmonic decoder `EuclideanSpace ℝ (Fin (2 * M)) → C(unitDisk2D, ℝ)`. -/
noncomputable def harmonicDiskDecoder (M : ℕ) (c : EuclideanSpace ℝ (Fin (2 * M))) :
    C(unitDisk2D, ℝ) :=
  ⟨fun x ↦ harmonicCombo c x.1, (contDiff_harmonicCombo c).continuous.comp continuous_subtype_val⟩
theorem harmonicDiskDecoder_def (M : ℕ) (c : EuclideanSpace ℝ (Fin (2 * M))) :
    harmonicDiskDecoder M c =
      ⟨fun x ↦ harmonicCombo c x.1,
        (contDiff_harmonicCombo c).continuous.comp continuous_subtype_val⟩ := by rfl
@[simp, grind =] theorem harmonicDiskDecoder_apply (M : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * M))) (x : unitDisk2D) :
    harmonicDiskDecoder M c x = harmonicCombo c x.1 := by rfl

private lemma normSq_planarComplex_le_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDisk2D) :
    Complex.normSq (planarComplex x) ≤ 1 := by
  have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [mem_unitDisk2D_iff.mp hx, norm_nonneg x]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hx_sq
  rw [Complex.normSq_apply]; simpa [planarComplex, Real.norm_eq_abs, sq_abs, sq] using hx_sq

private lemma sum_fin_two_mul {M : ℕ} (f : Fin (2 * M) → ℝ) :
    (∑ j : Fin (2 * M), f j) = ∑ m : Fin M,
      (f (Fin.cast (two_mul M).symm (Fin.castAdd M m)) +
        f (Fin.cast (two_mul M).symm (Fin.natAdd M m))) := by
  rw [(Fintype.sum_equiv (finCongr (two_mul M)) f
    (fun j ↦ f (Fin.cast (two_mul M).symm j)) fun _ ↦ rfl),
    Fin.sum_univ_add, ← Finset.sum_add_distrib]

/-- On `unitDisk2D`, `harmonicDiskDecoder M` is `(harmonicDiskLip M)`-Lipschitz (`l = √M`). -/
theorem lipschitzWith_harmonicDiskDecoder (M : ℕ) :
    LipschitzWith (harmonicDiskLip M) (harmonicDiskDecoder M) := by
  refine LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_harmonicDiskLip]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  let d : EuclideanSpace ℝ (Fin (2 * M)) := c₁ - c₂
  let ψ : Fin (2 * M) → ℝ := fun j ↦
    Fin.addCases (fun m : Fin M ↦ harmonicRealMode (m.1 + 1) x.1)
      (fun m : Fin M ↦ harmonicImagMode (m.1 + 1) x.1) (finCongr (two_mul M) j)
  have hψ_cast : ∀ m : Fin M,
      ψ (Fin.cast (two_mul M).symm (Fin.castAdd M m)) = harmonicRealMode (m.1 + 1) x.1 ∧
      ψ (Fin.cast (two_mul M).symm (Fin.natAdd M m)) = harmonicImagMode (m.1 + 1) x.1 := fun m ↦ by
    have hc : finCongr (two_mul M) (Fin.cast (two_mul M).symm (Fin.castAdd M m)) =
        Fin.castAdd M m := (finCongr (two_mul M)).apply_symm_apply _
    have hn : finCongr (two_mul M) (Fin.cast (two_mul M).symm (Fin.natAdd M m)) =
        Fin.natAdd M m := (finCongr (two_mul M)).apply_symm_apply _
    exact ⟨by dsimp only [ψ]; rw [hc, Fin.addCases_left],
      by dsimp only [ψ]; rw [hn, Fin.addCases_right]⟩
  have hdiff : (harmonicDiskDecoder M c₁ - harmonicDiskDecoder M c₂) x =
      ∑ j : Fin (2 * M), d j * ψ j := by
    rw [sum_fin_two_mul, ContinuousMap.sub_apply, harmonicDiskDecoder_apply,
      harmonicDiskDecoder_apply, harmonicCombo_def, harmonicCombo_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [(hψ_cast m).1, (hψ_cast m).2]; simp only [d, PiLp.sub_apply]; ring
  have hψ_le : (∑ j : Fin (2 * M), (ψ j) ^ 2) ≤ M := by
    rw [sum_fin_two_mul]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun m _ ↦ ?_).trans_eq (by simp)
    rw [(hψ_cast m).1, (hψ_cast m).2]
    have hnsq : (harmonicRealMode (m.1 + 1) x.1) ^ 2 + (harmonicImagMode (m.1 + 1) x.1) ^ 2 =
        (Complex.normSq (planarComplex x.1)) ^ (m.1 + 1) := by
      rw [harmonicRealMode_def, harmonicImagMode_def, ← map_pow]
      simp [planarComplex, Complex.normSq_apply, sq]
    exact hnsq ▸ pow_le_one₀ (Complex.normSq_nonneg _) (normSq_planarComplex_le_one x.2)
  have hcs : (∑ j : Fin (2 * M), d j * ψ j) ^ 2 ≤ (Real.sqrt M * ‖c₁ - c₂‖) ^ 2 := by
    have hd_norm : (∑ j : Fin (2 * M), (d j) ^ 2) = ‖c₁ - c₂‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [d, Real.norm_eq_abs, sq_abs]
    calc (∑ j : Fin (2 * M), d j * ψ j) ^ 2
        ≤ (∑ j : Fin (2 * M), (d j) ^ 2) * (∑ j : Fin (2 * M), (ψ j) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ d j) ψ
      _ ≤ ‖c₁ - c₂‖ ^ 2 * M := by rw [hd_norm]; exact mul_le_mul_of_nonneg_left hψ_le (sq_nonneg _)
      _ = (Real.sqrt M * ‖c₁ - c₂‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), mul_comm]
  rw [Real.norm_eq_abs, hdiff]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (by positivity))

/-- **Vanishing variable-domain master decoder width for unit-disk Fourier-harmonic families**: for
any heterogeneous parameter family `η : A` specifying compact subdomains `Ω η ⊆ unitDisk2D` and
unit-ball Fourier coefficients `c η ∈ Metric.closedBall 0 1`, the restricted harmonic solution
family `u η = (harmonicDiskDecoder M (c η))|_{Ω η}` has vanishing
`(2 * M, harmonicDiskLip M)`-master-domain decoder width. -/
theorem masterDecoderWidth_harmonicDisk_eq_zero {A : Type*} {M : ℕ}
    {Ω : A → Set (EuclideanSpace ℝ (Fin 2))} [∀ η, CompactSpace (Ω η)]
    (hΩ : ∀ η, Ω η ⊆ unitDisk2D) {c : A → EuclideanSpace ℝ (Fin (2 * M))}
    (hc : ∀ η, c η ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * M))) 1) :
    masterDecoderWidth hΩ (fun η ↦ restrictSubdomainCLM (hΩ η) (harmonicDiskDecoder M (c η)))
      (2 * M) (harmonicDiskLip M) = 0 :=
  masterDecoderWidth_eq_zero_of_forall_exists_mem_closedBall hΩ
    (lipschitzWith_harmonicDiskDecoder M) fun η ↦ ⟨c η, hc η, rfl⟩

/-- Variable-polygon specialization: across any heterogeneous family of `k η`-vertex polygons with
vertices in the unit disk (`‖verts η i‖ ≤ 1`) and unit-ball Fourier coefficients `c η`, the
master-domain `(2 * M, √M)`-decoder width vanishes. -/
theorem masterDecoderWidth_polygon_harmonic_eq_zero {A : Type*} {M : ℕ} {k : A → ℕ}
    {verts : ∀ η, Fin (k η) → EuclideanSpace ℝ (Fin 2)}
    (hverts : ∀ η i, ‖verts η i‖ ≤ 1) {c : A → EuclideanSpace ℝ (Fin (2 * M))}
    (hc : ∀ η, c η ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * M))) 1) :
    masterDecoderWidth (fun η ↦ polygonDomain_subset_unitDisk2D (hverts η))
      (fun η ↦ restrictSubdomainCLM (polygonDomain_subset_unitDisk2D (hverts η))
        (harmonicDiskDecoder M (c η))) (2 * M) (harmonicDiskLip M) = 0 :=
  masterDecoderWidth_harmonicDisk_eq_zero (fun η ↦ polygonDomain_subset_unitDisk2D (hverts η)) hc

/-- Extrapolation variable-ellipse specialization: across any family of interior ellipses
`ellipseDomain (center η) (a η) (b η)` with `0 < a η`, `0 < b η`, and
`‖center η‖ + max (a η) (b η) ≤ 1`, and unit-ball Fourier coefficients `c η`, the master-domain
`(2 * M, √M)`-decoder width vanishes. -/
theorem masterDecoderWidth_ellipse_harmonic_eq_zero {A : Type*} {M : ℕ}
    {center : A → EuclideanSpace ℝ (Fin 2)} {a b : A → ℝ}
    (ha : ∀ η, 0 < a η) (hb : ∀ η, 0 < b η) (hsub : ∀ η, ‖center η‖ + max (a η) (b η) ≤ 1)
    {c : A → EuclideanSpace ℝ (Fin (2 * M))}
    (hc : ∀ η, c η ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * M))) 1) :
    let _ : ∀ η, CompactSpace (ellipseDomain (center η) (a η) (b η)) := fun η ↦
      isCompact_iff_compactSpace.mp (isCompact_ellipseDomain (center η) (ha η) (hb η))
    masterDecoderWidth (fun η ↦ ellipseDomain_subset_unitDisk2D (ha η) (hb η) (hsub η))
      (fun η ↦ restrictSubdomainCLM (ellipseDomain_subset_unitDisk2D (ha η) (hb η) (hsub η))
        (harmonicDiskDecoder M (c η))) (2 * M) (harmonicDiskLip M) = 0 := by
  let _ : ∀ η, CompactSpace (ellipseDomain (center η) (a η) (b η)) := fun η ↦
    isCompact_iff_compactSpace.mp (isCompact_ellipseDomain (center η) (ha η) (hb η))
  exact masterDecoderWidth_harmonicDisk_eq_zero
    (fun η ↦ ellipseDomain_subset_unitDisk2D (ha η) (hb η) (hsub η)) hc

/-- Empirical centroid `(N : ℝ)⁻¹ • ∑ i, z i` of `N` pre-trained latent vectors in `ℝ^n`, used to
initialize fine-tuning when PDE parameters `(Ω, g)` are heterogeneous. -/
noncomputable def latentCentroid {N n : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := (N : ℝ)⁻¹ • ∑ i : Fin N, z i
theorem latentCentroid_def {N n : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin n)) :
    latentCentroid z = (N : ℝ)⁻¹ • ∑ i : Fin N, z i := by rfl

/-- Constant-sample evaluation of `latentCentroid` for `0 < N`. -/
theorem latentCentroid_const {N n : ℕ} (hN : 0 < N) (v : EuclideanSpace ℝ (Fin n)) :
    latentCentroid (fun _ : Fin N ↦ v) = v := by
  have hNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [latentCentroid_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNe, one_smul]

/-- For `0 < N`, if every `z i` lies in `Metric.closedBall 0 R`, then `latentCentroid z` also lies
in `Metric.closedBall 0 R`. -/
theorem latentCentroid_mem_closedBall {N n : ℕ} {R : ℝ} {z : Fin N → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hz : ∀ i, z i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    latentCentroid z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  rw [Metric.mem_closedBall, dist_zero_right, latentCentroid_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, z i‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖z i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ z) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, R := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz i)
        (inv_nonneg.mpr hNpos.le)
    _ = R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hNpos.ne', one_mul]

/-- For nonnegative `loss`, the `MAD-L` fine-tuning infimum is bounded above by the objective at
`latentCentroid z_pre`. -/
theorem sInf_madFineTuneLObj_le_latentCentroid {Θ U : Type*} {N n : ℕ} {loss : U → ℝ}
    (hloss : ∀ u, 0 ≤ loss u) (σ : ℝ) (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U)
    (θ_star : Θ) (z_pre : Fin N → EuclideanSpace ℝ (Fin n)) :
    sInf (Set.range (madFineTuneLObj loss σ ansatz θ_star)) ≤
      madFineTuneLObj loss σ ansatz θ_star (latentCentroid z_pre) :=
  sInf_madFineTuneLObj_le_apply hloss σ ansatz θ_star (latentCentroid z_pre)

end LaplaceHarmonicAndWidth

/-! ### 3. 2D Heterogeneous Complex PML Helmholtz Operator, Skull Curve, and Plane Waves -/

section HelmholtzOperatorAndWaves

/-- Closed square computational domain `[0, 4]² ⊆ ℝ²` of the 2D PML Helmholtz benchmark. -/
def helmholtzDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Icc 0 4}
theorem helmholtzDomain_def :
    helmholtzDomain = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Icc 0 4} := by
  rfl
@[simp, grind =] theorem mem_helmholtzDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ helmholtzDomain ↔ x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Icc 0 4 := by rfl

/-- Compactness of `helmholtzDomain = [0, 4]²`. -/
theorem isCompact_helmholtzDomain : IsCompact helmholtzDomain := by
  have hclosed : IsClosed helmholtzDomain := by
    rw [helmholtzDomain_def]
    exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 8).of_isClosed_subset hclosed
    fun x hx ↦ ?_
  obtain ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ := mem_helmholtzDomain_iff.mp hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 8 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

/-- Compact-space instance on `helmholtzDomain = [0, 4]²`. -/
scoped instance instCompactSpaceHelmholtzDomain : CompactSpace helmholtzDomain :=
  isCompact_iff_compactSpace.mp isCompact_helmholtzDomain
/-- Nonemptiness of `helmholtzDomain = [0, 4]²`. -/
scoped instance instNonemptyHelmholtzDomain : Nonempty helmholtzDomain := ⟨⟨0, by simp⟩⟩

/-- Physical non-absorbing core `[L, 4 - L]² ⊆ ℝ²` complementing the PML strip of thickness `L`. -/
def helmholtzPhysicalCore (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc L (4 - L) ∧ x 1 ∈ Set.Icc L (4 - L)}
theorem helmholtzPhysicalCore_def (L : ℝ) : helmholtzPhysicalCore L =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc L (4 - L) ∧ x 1 ∈ Set.Icc L (4 - L)} := by rfl
@[simp, grind =] theorem mem_helmholtzPhysicalCore_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ helmholtzPhysicalCore L ↔ x 0 ∈ Set.Icc L (4 - L) ∧ x 1 ∈ Set.Icc L (4 - L) := by rfl

/-- Compactness of `helmholtzPhysicalCore L`. -/
theorem isCompact_helmholtzPhysicalCore (L : ℝ) : IsCompact (helmholtzPhysicalCore L) := by
  have hclosed : IsClosed (helmholtzPhysicalCore L) := by
    rw [helmholtzPhysicalCore_def]
    exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  set M : ℝ := max |L| |4 - L|
  have hloM : -M ≤ L := by linarith [neg_le_abs L, le_max_left |L| |4 - L|]
  have hhiM : 4 - L ≤ M := (le_abs_self (4 - L)).trans (le_max_right |L| |4 - L|)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * M)).of_isClosed_subset
    hclosed fun x hx ↦ ?_
  obtain ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ := mem_helmholtzPhysicalCore_iff.mp hx
  have h0sq := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hloM.trans hx0_lo, hx0_hi.trans hhiM⟩) 2
  have h1sq := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hloM.trans hx1_lo, hx1_hi.trans hhiM⟩) 2
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]; nlinarith [sq_nonneg M]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

/-- Compact-space instance on `helmholtzPhysicalCore L`. -/
scoped instance instCompactSpaceHelmholtzPhysicalCore (L : ℝ) :
    CompactSpace (helmholtzPhysicalCore L) :=
  isCompact_iff_compactSpace.mp (isCompact_helmholtzPhysicalCore L)
/-- For `L ≤ 2`, `helmholtzPhysicalCore L` is nonempty (containing the domain midpoint `(2, 2)`). -/
theorem nonempty_helmholtzPhysicalCore {L : ℝ} (hL : L ≤ 2) :
    (helmholtzPhysicalCore L).Nonempty := by
  refine ⟨WithLp.toLp 2 ![2, 2], mem_helmholtzPhysicalCore_iff.mpr ?_⟩
  exact ⟨⟨by simpa using hL, by simp; linarith⟩, ⟨by simpa using hL, by simp; linarith⟩⟩
/-- For `0 ≤ L`, `helmholtzPhysicalCore L` is contained in `helmholtzDomain = [0, 4]²`. -/
theorem helmholtzPhysicalCore_subset_helmholtzDomain {L : ℝ} (hL : 0 ≤ L) :
    helmholtzPhysicalCore L ⊆ helmholtzDomain := by
  intro x hx
  obtain ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ := mem_helmholtzPhysicalCore_iff.mp hx
  exact mem_helmholtzDomain_iff.mpr
    ⟨⟨hL.trans hx0_lo, hx0_hi.trans (by linarith)⟩, ⟨hL.trans hx1_lo, hx1_hi.trans (by linarith)⟩⟩

/-- Open physical core `(L, 4 - L)² ⊆ ℝ²` where PML stretching vanishes locally. -/
def helmholtzOpenCore (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo L (4 - L) ∧ x 1 ∈ Set.Ioo L (4 - L)}
theorem helmholtzOpenCore_def (L : ℝ) : helmholtzOpenCore L =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo L (4 - L) ∧ x 1 ∈ Set.Ioo L (4 - L)} := by rfl
@[simp, grind =] theorem mem_helmholtzOpenCore_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ helmholtzOpenCore L ↔ x 0 ∈ Set.Ioo L (4 - L) ∧ x 1 ∈ Set.Ioo L (4 - L) := by rfl
/-- Openness of `helmholtzOpenCore L` in `ℝ²`. -/
theorem isOpen_helmholtzOpenCore (L : ℝ) : IsOpen (helmholtzOpenCore L) := by
  rw [helmholtzOpenCore_def]
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
/-- `helmholtzOpenCore L` is contained in `helmholtzPhysicalCore L`. -/
theorem helmholtzOpenCore_subset_helmholtzPhysicalCore (L : ℝ) :
    helmholtzOpenCore L ⊆ helmholtzPhysicalCore L := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := mem_helmholtzOpenCore_iff.mp hx
  exact mem_helmholtzPhysicalCore_iff.mpr ⟨Set.Ioo_subset_Icc_self hx0, Set.Ioo_subset_Icc_self hx1⟩

/-- Isotropic 2D Gaussian acoustic source `exp (-((x₀ - x_src)² + (x₁ - y_src)²) / (2 τ²))`. -/
noncomputable def helmholtzGaussSource (x₀ y₀ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2) / (2 * τ ^ 2)))
theorem helmholtzGaussSource_def (x₀ y₀ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGaussSource x₀ y₀ τ x =
      Real.exp (-(((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2) / (2 * τ ^ 2))) := by rfl

/-- `C^∞` smoothness of the Gaussian acoustic source `helmholtzGaussSource x₀ y₀ τ`. -/
theorem contDiff_helmholtzGaussSource (x₀ y₀ τ : ℝ) :
    ContDiff ℝ ⊤ (helmholtzGaussSource x₀ y₀ τ) := by
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    contDiff_piLp_apply (p := 2) (i := 0)
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    contDiff_piLp_apply (p := 2) (i := 1)
  have hdiv : helmholtzGaussSource x₀ y₀ τ =
      fun x ↦ Real.exp (-(((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2) * (2 * τ ^ 2)⁻¹)) := by
    ext x; rw [helmholtzGaussSource_def, div_eq_mul_inv]
  rw [hdiv]; fun_prop

/-- Strict positivity of `helmholtzGaussSource x₀ y₀ τ` everywhere on `ℝ²`. -/
theorem helmholtzGaussSource_pos (x₀ y₀ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < helmholtzGaussSource x₀ y₀ τ x := by
  rw [helmholtzGaussSource_def]; exact Real.exp_pos _
/-- Uniform upper bound `helmholtzGaussSource x₀ y₀ τ x ≤ 1` on `ℝ²`. -/
theorem helmholtzGaussSource_le_one (x₀ y₀ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGaussSource x₀ y₀ τ x ≤ 1 := by
  rw [helmholtzGaussSource_def, Real.exp_le_one_iff]
  linarith [show 0 ≤ ((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2) / (2 * τ ^ 2) by positivity]
/-- Peak normalization `helmholtzGaussSource x₀ y₀ τ (x₀, y₀) = 1` at the source center. -/
@[simp, grind =] theorem helmholtzGaussSource_center (x₀ y₀ τ : ℝ) :
    helmholtzGaussSource x₀ y₀ τ (WithLp.toLp 2 ![x₀, y₀]) = 1 := by simp [helmholtzGaussSource_def]
/-- For `τ ≠ 0`, `helmholtzGaussSource x₀ y₀ τ x < 1` strictly away from `(x₀, y₀)`. -/
theorem helmholtzGaussSource_lt_one_of_ne {x₀ y₀ τ : ℝ} (hτ : τ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ WithLp.toLp 2 ![x₀, y₀]) :
    helmholtzGaussSource x₀ y₀ τ x < 1 := by
  rw [helmholtzGaussSource_def, Real.exp_lt_one_iff, neg_lt_zero]
  have hnum : 0 < (x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2 := by
    by_contra! hle
    have h0 : x 0 = x₀ := by nlinarith [sq_nonneg (x 0 - x₀), sq_nonneg (x 1 - y₀)]
    have h1 : x 1 = y₀ := by nlinarith [sq_nonneg (x 0 - x₀), sq_nonneg (x 1 - y₀)]
    exact hx (by ext i; fin_cases i <;> simp [h0, h1])
  exact div_pos hnum (mul_pos zero_lt_two (sq_pos_of_ne_zero hτ))

/-- One-dimensional PML boundary penetration depth `L - min(s, 4 - s, L)` for `[0, 4]`. -/
def pmlDamping (L s : ℝ) : ℝ := L - min (min s (4 - s)) L
theorem pmlDamping_def (L s : ℝ) : pmlDamping L s = L - min (min s (4 - s)) L := by rfl
/-- Nonnegativity of `pmlDamping L s`. -/
theorem pmlDamping_nonneg (L s : ℝ) : 0 ≤ pmlDamping L s := by
  rw [pmlDamping_def]; exact sub_nonneg.mpr (min_le_right _ L)
/-- On the closed physical core interval `[L, 4 - L]`, `pmlDamping L s` vanishes identically. -/
theorem pmlDamping_eq_zero_of_mem_Icc {L s : ℝ} (hs : s ∈ Set.Icc L (4 - L)) :
    pmlDamping L s = 0 := by
  obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp hs
  rw [pmlDamping_def, min_eq_right (le_min hlo (by linarith)), sub_self]
/-- Inside the PML absorption strips (`s < L` or `4 - L < s`), `pmlDamping L s` is positive. -/
theorem pmlDamping_pos_of_lt_or_gt {L s : ℝ} (hs : s < L ∨ 4 - L < s) : 0 < pmlDamping L s := by
  rw [pmlDamping_def, sub_pos]
  rcases hs with hlt | hgt
  · exact (min_le_left _ L).trans_lt ((min_le_left s (4 - s)).trans_lt hlt)
  · exact (min_le_left _ L).trans_lt ((min_le_right s (4 - s)).trans_lt (by linarith))

private lemma sub_min_eq_max_zero_sub (L a : ℝ) : L - min a L = max 0 (L - a) := by
  rcases le_total a L with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
  · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h)]

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max 0 u) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun u : ℝ ↦ (max 0 u) ^ 2) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with u (hu : u < 0)
      rw [max_eq_left hu.le, sq, zero_mul]
    simpa [max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have hbig : (fun h : ℝ ↦ (max 0 (0 + h)) ^ 2 - (max 0 (0 : ℝ)) ^ 2 - h • (0 : ℝ)) =O[nhds 0]
        fun h : ℝ ↦ h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)
      simp only [zero_add, max_self, sq, zero_mul, sub_zero, smul_zero, one_mul, Real.norm_eq_abs]
      rcases le_total h 0 with hh | hh
      · rw [max_eq_left hh, zero_mul, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right hh]
    exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_id (by decide : 1 < 2))
  · have hev : (fun u : ℝ ↦ (max 0 u) ^ 2) =ᶠ[nhds t] fun u ↦ u ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u); rw [max_eq_right hu.le]
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using! (hasDerivAt_id t).pow 2
    simpa [max_eq_right ht.le] using hd.congr_of_eventuallyEq hev

/-- For PML thickness `L < 2`, `(pmlDamping L ·) ^ 2` is everywhere differentiable on `ℝ`. -/
theorem differentiable_pmlDamping_sq {L : ℝ} (hL : L < 2) :
    Differentiable ℝ (fun s ↦ (pmlDamping L s) ^ 2) := by
  intro s; rcases lt_trichotomy s 2 with hs | rfl | hs
  · have hev : (fun u : ℝ ↦ (pmlDamping L u) ^ 2) =ᶠ[nhds s]
        ((fun v : ℝ ↦ (max 0 v) ^ 2) ∘ fun u : ℝ ↦ L - u) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with u (hu : u < 2)
      have hmin : min u (4 - u) = u := min_eq_left (by linarith)
      simp only [Function.comp_apply, pmlDamping_def, hmin, sub_min_eq_max_zero_sub]
    exact (((hasDerivAt_max_zero_sq (L - s)).comp s
      ((hasDerivAt_id s).const_sub L)).congr_of_eventuallyEq hev).differentiableAt
  · have hmem : (2 : ℝ) ∈ Set.Ioo L (4 - L) := ⟨hL, by linarith⟩
    have hev : (fun u : ℝ ↦ (pmlDamping L u) ^ 2) =ᶠ[nhds 2] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with u hu
      rw [pmlDamping_eq_zero_of_mem_Icc (Set.Ioo_subset_Icc_self hu), sq, zero_mul]
    exact ((hasDerivAt_const (2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev).differentiableAt
  · have hev : (fun u : ℝ ↦ (pmlDamping L u) ^ 2) =ᶠ[nhds s]
        ((fun v : ℝ ↦ (max 0 v) ^ 2) ∘ fun u : ℝ ↦ u - (4 - L)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u (hu : 2 < u)
      have hmin : min u (4 - u) = 4 - u := min_eq_right (by linarith)
      have hsub : L - (4 - u) = u - (4 - L) := by ring
      simp only [Function.comp_apply, pmlDamping_def, hmin, sub_min_eq_max_zero_sub, hsub]
    exact (((hasDerivAt_max_zero_sq (s - (4 - L))).comp s
      ((hasDerivAt_id s).sub_const (4 - L))).congr_of_eventuallyEq hev).differentiableAt

/-- Complex coordinate-stretching PML profile `1 + i (σ_max / (ω L²)) (pmlDamping L s)²`. -/
noncomputable def pmlProfile (ω L σ_max s : ℝ) : ℂ :=
  1 + Complex.I * (((σ_max / (ω * L ^ 2)) * (pmlDamping L s) ^ 2 : ℝ) : ℂ)
theorem pmlProfile_def (ω L σ_max s : ℝ) : pmlProfile ω L σ_max s =
    1 + Complex.I * (((σ_max / (ω * L ^ 2)) * (pmlDamping L s) ^ 2 : ℝ) : ℂ) := by rfl
/-- Real part `(pmlProfile ω L σ_max s).re = 1` for all real parameters. -/
@[simp, grind =] theorem pmlProfile_re (ω L σ_max s : ℝ) : (pmlProfile ω L σ_max s).re = 1 := by
  rw [pmlProfile_def]; generalize (σ_max / (ω * L ^ 2)) * (pmlDamping L s) ^ 2 = r; simp
/-- Imaginary part `(pmlProfile ω L σ_max s).im = (σ_max / (ω * L ^ 2)) * (pmlDamping L s) ^ 2`. -/
@[simp, grind =] theorem pmlProfile_im (ω L σ_max s : ℝ) :
    (pmlProfile ω L σ_max s).im = (σ_max / (ω * L ^ 2)) * (pmlDamping L s) ^ 2 := by
  rw [pmlProfile_def]; generalize (σ_max / (ω * L ^ 2)) * (pmlDamping L s) ^ 2 = r; simp
/-- Universal lower norm bound `1 ≤ ‖pmlProfile ω L σ_max s‖`. -/
theorem one_le_norm_pmlProfile (ω L σ_max s : ℝ) : 1 ≤ ‖pmlProfile ω L σ_max s‖ := by
  exact (by simp : (1 : ℝ) = |(pmlProfile ω L σ_max s).re|).trans_le (Complex.abs_re_le_norm _)
/-- `pmlProfile ω L σ_max s` never vanishes for any `ω, L, σ_max, s : ℝ`, guarding all complex
reciprocals `(pmlProfile ω L σ_max s)⁻¹` in `pmlHelmholtzOp`. -/
theorem pmlProfile_ne_zero (ω L σ_max s : ℝ) : pmlProfile ω L σ_max s ≠ 0 := fun h ↦ by
  have h1 := one_le_norm_pmlProfile ω L σ_max s; rw [h, norm_zero] at h1; norm_num at h1
/-- On the closed physical core `[L, 4 - L]`, `pmlProfile ω L σ_max s = 1`. -/
theorem pmlProfile_eq_one_of_mem_Icc (ω : ℝ) {L : ℝ} (σ_max : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc L (4 - L)) : pmlProfile ω L σ_max s = 1 := by
  simp [pmlProfile_def, pmlDamping_eq_zero_of_mem_Icc hs]
/-- Inside the PML strip (`s < L ∨ 4 - L < s`), for `0 < ω`, `0 < L`, `0 < σ_max`,
`0 < (pmlProfile ω L σ_max s).im`. -/
theorem pmlProfile_im_pos {ω L σ_max s : ℝ} (hω : 0 < ω) (hL : 0 < L) (hσ : 0 < σ_max)
    (hs : s < L ∨ 4 - L < s) : 0 < (pmlProfile ω L σ_max s).im := by
  rw [pmlProfile_im]
  exact mul_pos (div_pos hσ (mul_pos hω (sq_pos_of_pos hL)))
    (sq_pos_of_pos (pmlDamping_pos_of_lt_or_gt hs))
/-- For `L < 2`, `pmlProfile ω L σ_max` is everywhere differentiable over `ℝ`. -/
theorem differentiable_pmlProfile (ω : ℝ) {L : ℝ} (σ_max : ℝ) (hL : L < 2) :
    Differentiable ℝ (pmlProfile ω L σ_max) := by
  rw [funext (pmlProfile_def ω L σ_max)]
  exact ((Complex.ofRealCLM.differentiable.comp
    ((differentiable_pmlDamping_sq hL).const_mul _)).const_mul Complex.I).const_add 1

/-- Two-dimensional heterogeneous complex PML Helmholtz differential operator
`ε_x⁻¹ ∂_x (ε_x⁻¹ ∂_x u) + ε_y⁻¹ ∂_y (ε_y⁻¹ ∂_y u) + (ω / c(x))² u(x)` on `ℝ²`. -/
noncomputable def pmlHelmholtzOp (ω L σ_max : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (pmlProfile ω L σ_max (x 0))⁻¹ *
      deriv (fun s ↦ (pmlProfile ω L σ_max s)⁻¹ *
        deriv (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) s) (x 0) +
    (pmlProfile ω L σ_max (x 1))⁻¹ *
      deriv (fun s ↦ (pmlProfile ω L σ_max s)⁻¹ *
        deriv (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) s) (x 1) +
    (((ω / c x : ℝ) : ℂ) ^ 2) * u x
theorem pmlHelmholtzOp_def (ω L σ_max : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmlHelmholtzOp ω L σ_max c u x =
      (pmlProfile ω L σ_max (x 0))⁻¹ *
          deriv (fun s ↦ (pmlProfile ω L σ_max s)⁻¹ *
            deriv (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) s) (x 0) +
        (pmlProfile ω L σ_max (x 1))⁻¹ *
          deriv (fun s ↦ (pmlProfile ω L σ_max s)⁻¹ *
            deriv (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) s) (x 1) +
        (((ω / c x : ℝ) : ℂ) ^ 2) * u x := by rfl

/-- Complex PDE residual `pmlHelmholtzOp ω L σ_max c u x - ρ(x)` against real acoustic source. -/
noncomputable def pmlHelmholtzResidual (ω L σ_max : ℝ) (c ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  pmlHelmholtzOp ω L σ_max c u x - (ρ x : ℂ)
theorem pmlHelmholtzResidual_def (ω L σ_max : ℝ) (c ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmlHelmholtzResidual ω L σ_max c ρ u x = pmlHelmholtzOp ω L σ_max c u x - (ρ x : ℂ) := by rfl

/-- On the open physical core `x 0 ∈ (L, 4 - L)` and `x 1 ∈ (L, 4 - L)`, `pmlHelmholtzOp` reduces
identically to the classical unweighted 2D Helmholtz operator. -/
theorem pmlHelmholtzOp_eq_on_openPhysicalCore (ω L σ_max : ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ∈ Set.Ioo L (4 - L)) (hx1 : x 1 ∈ Set.Ioo L (4 - L)) :
    pmlHelmholtzOp ω L σ_max c u x =
      deriv (fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) s) (x 0) +
        deriv (fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) s) (x 1) +
        (((ω / c x : ℝ) : ℂ) ^ 2) * u x := by
  have hp0 := pmlProfile_eq_one_of_mem_Icc ω σ_max (Set.Ioo_subset_Icc_self hx0)
  have hp1 := pmlProfile_eq_one_of_mem_Icc ω σ_max (Set.Ioo_subset_Icc_self hx1)
  have hev0 : (fun s ↦ (pmlProfile ω L σ_max s)⁻¹ *
      deriv (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) s) =ᶠ[nhds (x 0)]
      fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![t, x 1])) s := by
    filter_upwards [isOpen_Ioo.mem_nhds hx0] with s hs
    rw [pmlProfile_eq_one_of_mem_Icc ω σ_max (Set.Ioo_subset_Icc_self hs), inv_one, one_mul]
  have hev1 : (fun s ↦ (pmlProfile ω L σ_max s)⁻¹ *
      deriv (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) s) =ᶠ[nhds (x 1)]
      fun s ↦ deriv (fun t ↦ u (WithLp.toLp 2 ![x 0, t])) s := by
    filter_upwards [isOpen_Ioo.mem_nhds hx1] with s hs
    rw [pmlProfile_eq_one_of_mem_Icc ω σ_max (Set.Ioo_subset_Icc_self hs), inv_one, one_mul]
  rw [pmlHelmholtzOp_def, hp0, hp1, inv_one, one_mul, one_mul, hev0.deriv_eq, hev1.deriv_eq]

/-- Closed four-harmonic skull-like ring centerline curve `(x_curve(s), y_curve(s))` on `ℝ²`
with offsets `(2.11, 2)` and harmonic amplitudes/phases `a_x, φ_x, a_y, φ_y : Fin 4 → ℝ`. -/
noncomputable def skullHarmonicCurve (a_x φ_x a_y φ_y : Fin 4 → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(211 / 100 : ℝ) + ∑ i : Fin 4, a_x i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * s + φ_x i),
      (2 : ℝ) + ∑ i : Fin 4, a_y i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * s + φ_y i)]
theorem skullHarmonicCurve_def (a_x φ_x a_y φ_y : Fin 4 → ℝ) (s : ℝ) :
    skullHarmonicCurve a_x φ_x a_y φ_y s = WithLp.toLp 2
      ![(211 / 100 : ℝ) + ∑ i : Fin 4, a_x i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * s + φ_x i),
        (2 : ℝ) + ∑ i : Fin 4, a_y i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * s + φ_y i)] := by rfl
@[simp, grind =] theorem skullHarmonicCurve_zero (a_x φ_x a_y φ_y : Fin 4 → ℝ) (s : ℝ) :
    skullHarmonicCurve a_x φ_x a_y φ_y s 0 =
      (211 / 100 : ℝ) + ∑ i : Fin 4, a_x i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * s + φ_x i) := by rfl
@[simp, grind =] theorem skullHarmonicCurve_one (a_x φ_x a_y φ_y : Fin 4 → ℝ) (s : ℝ) :
    skullHarmonicCurve a_x φ_x a_y φ_y s 1 =
      (2 : ℝ) + ∑ i : Fin 4, a_y i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * s + φ_y i) := by rfl

/-- `C^∞` smoothness of `skullHarmonicCurve a_x φ_x a_y φ_y` on `ℝ`. -/
theorem contDiff_skullHarmonicCurve (a_x φ_x a_y φ_y : Fin 4 → ℝ) :
    ContDiff ℝ ⊤ (skullHarmonicCurve a_x φ_x a_y φ_y) := by
  rw [contDiff_piLp]; intro j; fin_cases j
  · simp only [Fin.zero_eta, skullHarmonicCurve_zero]
    exact contDiff_const.add (ContDiff.sum fun i _ ↦ by fun_prop)
  · simp only [Fin.mk_one, skullHarmonicCurve_one]
    exact contDiff_const.add (ContDiff.sum fun i _ ↦ by fun_prop)

/-- Exact `2π`-periodicity of `skullHarmonicCurve a_x φ_x a_y φ_y`, certifying closure on
`[0, 2π]`. -/
theorem periodic_skullHarmonicCurve (a_x φ_x a_y φ_y : Fin 4 → ℝ) :
    Function.Periodic (skullHarmonicCurve a_x φ_x a_y φ_y) (2 * Real.pi) := by
  intro s; ext j; fin_cases j
  · simp only [Fin.zero_eta, skullHarmonicCurve_zero]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [show ((i.1 + 1 : ℕ) : ℝ) * (s + 2 * Real.pi) + φ_x i =
        (((i.1 + 1 : ℕ) : ℝ) * s + φ_x i) + (i.1 + 1 : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi])
  · simp only [Fin.mk_one, skullHarmonicCurve_one]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [show ((i.1 + 1 : ℕ) : ℝ) * (s + 2 * Real.pi) + φ_y i =
        (((i.1 + 1 : ℕ) : ℝ) * s + φ_y i) + (i.1 + 1 : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi])

/-- Complex acoustic plane wave normalized to `1 + 0i` at `(x₀, y₀)` with angle `θ`, frequency
`ω`, and sound speed `c₀`. -/
noncomputable def helmholtzNormalizedWave (ω c₀ x₀ y₀ θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp
    (Complex.I * (((ω / c₀) * (Real.cos θ * (x 0 - x₀) + Real.sin θ * (x 1 - y₀)) : ℝ) : ℂ))
theorem helmholtzNormalizedWave_def (ω c₀ x₀ y₀ θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzNormalizedWave ω c₀ x₀ y₀ θ x =
      Complex.exp (Complex.I *
        (((ω / c₀) * (Real.cos θ * (x 0 - x₀) + Real.sin θ * (x 1 - y₀)) : ℝ) : ℂ)) := by rfl

/-- `C^∞` smoothness of `helmholtzNormalizedWave ω c₀ x₀ y₀ θ` on `ℝ²`. -/
theorem contDiff_helmholtzNormalizedWave (ω c₀ x₀ y₀ θ : ℝ) :
    ContDiff ℝ ⊤ (helmholtzNormalizedWave ω c₀ x₀ y₀ θ) := by
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    contDiff_piLp_apply (p := 2) (i := 0)
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    contDiff_piLp_apply (p := 2) (i := 1)
  have hreal : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (ω * c₀⁻¹) * (Real.cos θ * (x 0 - x₀) + Real.sin θ * (x 1 - y₀))) := by fun_prop
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (ω / c₀) * (Real.cos θ * (x 0 - x₀) + Real.sin θ * (x 1 - y₀))) =
      fun x ↦ (ω * c₀⁻¹) * (Real.cos θ * (x 0 - x₀) + Real.sin θ * (x 1 - y₀)) := by
    ext; rw [div_eq_mul_inv]
  rw [funext (helmholtzNormalizedWave_def ω c₀ x₀ y₀ θ)]
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (heq.symm ▸ hreal)))

/-- Source-center normalization `helmholtzNormalizedWave ω c₀ x₀ y₀ θ (x₀, y₀) = 1`. -/
@[simp, grind =] theorem helmholtzNormalizedWave_source_center (ω c₀ x₀ y₀ θ : ℝ) :
    helmholtzNormalizedWave ω c₀ x₀ y₀ θ (WithLp.toLp 2 ![x₀, y₀]) = 1 := by
  simp [helmholtzNormalizedWave_def]
/-- Unit complex modulus `‖helmholtzNormalizedWave ω c₀ x₀ y₀ θ x‖ = 1` everywhere on `ℝ²`. -/
@[simp, grind =] theorem norm_helmholtzNormalizedWave (ω c₀ x₀ y₀ θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖helmholtzNormalizedWave ω c₀ x₀ y₀ θ x‖ = 1 := by
  rw [helmholtzNormalizedWave_def, Complex.norm_exp]; simp

/-- Genuine spatial oscillation for `ω ≠ 0` and `c₀ ≠ 0`: advancing a quarter wavelength
`π c₀ / (2 ω)` from `(x₀, y₀)` along `(cos θ, sin θ)` shifts the wavefield from `1` to `i`. -/
theorem helmholtzNormalizedWave_quarter_wavelength {ω c₀ : ℝ} (x₀ y₀ θ : ℝ)
    (hω : ω ≠ 0) (hc₀ : c₀ ≠ 0) :
    let q := Real.pi * c₀ / (2 * ω)
    helmholtzNormalizedWave ω c₀ x₀ y₀ θ
        (WithLp.toLp 2 ![x₀ + q * Real.cos θ, y₀ + q * Real.sin θ]) = Complex.I := by
  intro q; rw [helmholtzNormalizedWave_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_sub_cancel_left]
  have htrig : Real.cos θ * (q * Real.cos θ) + Real.sin θ * (q * Real.sin θ) = q := by
    linear_combination q * Real.cos_sq_add_sin_sq θ
  have hphase : (ω / c₀) * (Real.cos θ * (q * Real.cos θ) + Real.sin θ * (q * Real.sin θ)) =
      Real.pi / 2 := by rw [htrig]; dsimp [q]; field_simp [hω, hc₀]
  rw [hphase, mul_comm, Complex.exp_mul_I]; push_cast; simp

private lemma hasDerivAt_cexp_linear (a b s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((a * t + b : ℝ) : ℂ)))
      ((Complex.I * (a : ℂ)) * Complex.exp (Complex.I * ((a * s + b : ℝ) : ℂ))) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a s := by
    simpa [mul_one] using ((hasDerivAt_id s).const_mul a).add_const b
  exact (((hlin.ofReal_comp).const_mul Complex.I).cexp).congr_deriv (mul_comm _ _)

/-- On the open physical core `x ∈ helmholtzOpenCore L`, the source-free homogeneous-speed PML
Helmholtz residual of `helmholtzNormalizedWave ω c₀ x₀ y₀ θ` vanishes identically. -/
theorem pmlHelmholtzResidual_helmholtzNormalizedWave_eq_zero (ω L σ_max c₀ x₀ y₀ θ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ helmholtzOpenCore L) :
    pmlHelmholtzResidual ω L σ_max (fun _ ↦ c₀) (fun _ ↦ 0)
      (helmholtzNormalizedWave ω c₀ x₀ y₀ θ) x = 0 := by
  obtain ⟨hx0, hx1⟩ := mem_helmholtzOpenCore_iff.mp hx
  rw [pmlHelmholtzResidual_def, Complex.ofReal_zero, sub_zero,
    pmlHelmholtzOp_eq_on_openPhysicalCore ω L σ_max _ _ hx0 hx1]
  set k : ℝ := ω / c₀
  set a₀ : ℝ := k * Real.cos θ; set b₀ : ℝ := k * (-Real.cos θ * x₀ + Real.sin θ * (x 1 - y₀))
  set a₁ : ℝ := k * Real.sin θ; set b₁ : ℝ := k * (Real.cos θ * (x 0 - x₀) - Real.sin θ * y₀)
  have hx2 : WithLp.toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  have hslice0 : (fun t : ℝ ↦ helmholtzNormalizedWave ω c₀ x₀ y₀ θ (WithLp.toLp 2 ![t, x 1])) =
      fun t ↦ Complex.exp (Complex.I * ((a₀ * t + b₀ : ℝ) : ℂ)) := by
    ext t; rw [helmholtzNormalizedWave_def]; congr 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, k, a₀, b₀]
    push_cast; ring
  have hslice1 : (fun t : ℝ ↦ helmholtzNormalizedWave ω c₀ x₀ y₀ θ (WithLp.toLp 2 ![x 0, t])) =
      fun t ↦ Complex.exp (Complex.I * ((a₁ * t + b₁ : ℝ) : ℂ)) := by
    ext t; rw [helmholtzNormalizedWave_def]; congr 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, k, a₁, b₁]
    push_cast; ring
  have hd0_first : (fun s : ℝ ↦
      deriv (fun t ↦ helmholtzNormalizedWave ω c₀ x₀ y₀ θ (WithLp.toLp 2 ![t, x 1])) s) =
      fun s ↦ (Complex.I * (a₀ : ℂ)) * Complex.exp (Complex.I * ((a₀ * s + b₀ : ℝ) : ℂ)) :=
    funext fun s ↦ by rw [hslice0, (hasDerivAt_cexp_linear a₀ b₀ s).deriv]
  have hd1_first : (fun s : ℝ ↦
      deriv (fun t ↦ helmholtzNormalizedWave ω c₀ x₀ y₀ θ (WithLp.toLp 2 ![x 0, t])) s) =
      fun s ↦ (Complex.I * (a₁ : ℂ)) * Complex.exp (Complex.I * ((a₁ * s + b₁ : ℝ) : ℂ)) :=
    funext fun s ↦ by rw [hslice1, (hasDerivAt_cexp_linear a₁ b₁ s).deriv]
  have hd0_second : deriv (fun s ↦
      deriv (fun t ↦ helmholtzNormalizedWave ω c₀ x₀ y₀ θ (WithLp.toLp 2 ![t, x 1])) s) (x 0) =
      (Complex.I * (a₀ : ℂ)) ^ 2 * helmholtzNormalizedWave ω c₀ x₀ y₀ θ x := by
    rw [hd0_first, ((hasDerivAt_cexp_linear a₀ b₀ (x 0)).const_mul (Complex.I * (a₀ : ℂ))).deriv,
      ← congr_fun hslice0 (x 0), hx2, ← mul_assoc, ← sq]
  have hd1_second : deriv (fun s ↦
      deriv (fun t ↦ helmholtzNormalizedWave ω c₀ x₀ y₀ θ (WithLp.toLp 2 ![x 0, t])) s) (x 1) =
      (Complex.I * (a₁ : ℂ)) ^ 2 * helmholtzNormalizedWave ω c₀ x₀ y₀ θ x := by
    rw [hd1_first, ((hasDerivAt_cexp_linear a₁ b₁ (x 1)).const_mul (Complex.I * (a₁ : ℂ))).deriv,
      ← congr_fun hslice1 (x 1), hx2, ← mul_assoc, ← sq]
  rw [hd0_second, hd1_second]
  have hcoeff : (Complex.I * (a₀ : ℂ)) ^ 2 + (Complex.I * (a₁ : ℂ)) ^ 2 + ((k : ℂ) ^ 2) = 0 := by
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    simp only [a₀, a₁, Complex.ofReal_mul, mul_pow, Complex.I_sq]
    linear_combination -((k : ℂ) ^ 2) * hcs
  linear_combination helmholtzNormalizedWave ω c₀ x₀ y₀ θ x * hcoeff

/-- **PML-excluded zero continuous $L^2$ physics-informed loss**: for any interior measure `μ_int`
supported on `helmholtzOpenCore L` (`μ_int (helmholtzOpenCore L)ᶜ = 0`) and boundary measure `μ_bc`
supported on `Γ` where `g` agrees with `helmholtzNormalizedWave ω c₀ x₀ y₀ θ`, `piLoss` vanishes. -/
theorem piLoss_helmholtzNormalizedWave_eq_zero (ω L σ_max c₀ x₀ y₀ θ : ℝ)
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    {μ_int μ_bc : Measure (EuclideanSpace ℝ (Fin 2))} (w_bc : ℝ)
    (hg : Set.EqOn g (helmholtzNormalizedWave ω c₀ x₀ y₀ θ) Γ)
    (hμ_int : μ_int (helmholtzOpenCore L)ᶜ = 0) (hμ_bc : μ_bc Γᶜ = 0) :
    piLoss (pmlHelmholtzResidual ω L σ_max (fun _ ↦ c₀) (fun _ ↦ 0))
      (fun u y ↦ u y - g y) μ_int μ_bc w_bc (helmholtzNormalizedWave ω c₀ x₀ y₀ θ) = 0 := by
  rw [piLoss_def]
  have hae_int : (fun x ↦
      ‖pmlHelmholtzResidual ω L σ_max (fun _ ↦ c₀) (fun _ ↦ 0)
        (helmholtzNormalizedWave ω c₀ x₀ y₀ θ) x‖ ^ 2) =ᵐ[μ_int] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hμ_int
    intro hcore
    have h0 := pmlHelmholtzResidual_helmholtzNormalizedWave_eq_zero ω L σ_max c₀ x₀ y₀ θ hcore
    exact hx (by simp [h0])
  have hae_bc : (fun y ↦ ‖helmholtzNormalizedWave ω c₀ x₀ y₀ θ y - g y‖ ^ 2) =ᵐ[μ_bc] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hμ_bc
    intro hmem; exact hy (by simp [hg hmem])
  rw [integral_eq_zero_of_ae hae_int, integral_eq_zero_of_ae hae_bc]; ring

/-- **PML-excluded zero Monte Carlo physics-informed loss**: when all interior collocation points
`x_r j` lie in `helmholtzOpenCore L` and all boundary collocation points `x_bc j` lie in `Γ` where
`g` agrees with `helmholtzNormalizedWave ω c₀ x₀ y₀ θ`, `mcPiLoss` vanishes identically. -/
theorem mcPiLoss_helmholtzNormalizedWave_eq_zero {M_r M_bc : ℕ}
    (ω L σ_max c₀ x₀ y₀ θ : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (w_bc : ℝ)
    {x_r : Fin M_r → EuclideanSpace ℝ (Fin 2)} {x_bc : Fin M_bc → EuclideanSpace ℝ (Fin 2)}
    (hg : Set.EqOn g (helmholtzNormalizedWave ω c₀ x₀ y₀ θ) Γ)
    (hx_r : ∀ j, x_r j ∈ helmholtzOpenCore L) (hx_bc : ∀ j, x_bc j ∈ Γ) :
    mcPiLoss (pmlHelmholtzResidual ω L σ_max (fun _ ↦ c₀) (fun _ ↦ 0))
      (fun u y ↦ u y - g y) w_bc x_r x_bc (helmholtzNormalizedWave ω c₀ x₀ y₀ θ) = 0 := by
  have hr : ∀ j : Fin M_r, pmlHelmholtzResidual ω L σ_max (fun _ ↦ c₀) (fun _ ↦ 0)
      (helmholtzNormalizedWave ω c₀ x₀ y₀ θ) (x_r j) = 0 := fun j ↦
    pmlHelmholtzResidual_helmholtzNormalizedWave_eq_zero ω L σ_max c₀ x₀ y₀ θ (hx_r j)
  have hbc : ∀ j : Fin M_bc, helmholtzNormalizedWave ω c₀ x₀ y₀ θ (x_bc j) - g (x_bc j) = 0 :=
    fun j ↦ sub_eq_zero.mpr (hg (hx_bc j)).symm
  simp [mcPiLoss_def, hr, hbc]

end HelmholtzOperatorAndWaves

/-! ### 4. Complex-Valued Lifting of Two-Channel Sinusoidal MAD and `MAD-IL` Decoders -/

section ComplexSinusoidalDecoders

/-- Surjective real linear isometry `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` identifying two-channel
real network outputs `(v 0, v 1)` with complex acoustic wavefields `v 0 + i (v 1)`. -/
noncomputable def euclidTwoComplexLinearIsometryEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv z := Complex.ext rfl rfl
  map_add' u v := Complex.ext (by simp) (by simp)
  map_smul' c v := Complex.ext (by simp) (by simp)
  norm_map' v := by
    have hsq : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq]
    exact le_antisymm
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg v) (by simpa [sq] using hsq.le))
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq.ge))
@[simp, grind =] theorem euclidTwoComplexLinearIsometryEquiv_apply (v : EuclideanSpace ℝ (Fin 2)) :
    euclidTwoComplexLinearIsometryEquiv v = ⟨v 0, v 1⟩ := by rfl
@[simp, grind =] theorem euclidTwoComplexLinearIsometryEquiv_symm_apply (z : ℂ) :
    euclidTwoComplexLinearIsometryEquiv.symm z = WithLp.toLp 2 ![z.re, z.im] := by rfl

/-- Surjective real linear isometry `C(X, EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] C(X, ℂ)` on any compact
domain `X` induced by post-composition with `euclidTwoComplexLinearIsometryEquiv`. -/
noncomputable def continuousMapComplexLinearIsometryEquiv (X : Type*) [TopologicalSpace X]
    [CompactSpace X] : C(X, EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] C(X, ℂ) where
  toFun f := ContinuousMap.mk (fun x ↦ euclidTwoComplexLinearIsometryEquiv (f x))
    (euclidTwoComplexLinearIsometryEquiv.continuous.comp f.continuous)
  invFun g := ContinuousMap.mk (fun x ↦ euclidTwoComplexLinearIsometryEquiv.symm (g x))
    (euclidTwoComplexLinearIsometryEquiv.symm.continuous.comp g.continuous)
  left_inv f := by ext x i; fin_cases i <;> rfl
  right_inv g := by ext x; exact euclidTwoComplexLinearIsometryEquiv.apply_symm_apply (g x)
  map_add' f₁ f₂ := by ext x; exact euclidTwoComplexLinearIsometryEquiv.map_add (f₁ x) (f₂ x)
  map_smul' c f := by ext x; exact euclidTwoComplexLinearIsometryEquiv.map_smul c (f x)
  norm_map' f := by
    let F : C(X, ℂ) := ContinuousMap.mk (fun x ↦ euclidTwoComplexLinearIsometryEquiv (f x))
      (euclidTwoComplexLinearIsometryEquiv.continuous.comp f.continuous)
    refine le_antisymm ?_ ?_
    · refine (F.norm_le (norm_nonneg f)).mpr fun x ↦ ?_
      change ‖euclidTwoComplexLinearIsometryEquiv (f x)‖ ≤ ‖f‖
      rw [euclidTwoComplexLinearIsometryEquiv.norm_map]; exact f.norm_coe_le_norm x
    · refine (f.norm_le (norm_nonneg F)).mpr fun x ↦ ?_
      rw [← euclidTwoComplexLinearIsometryEquiv.norm_map (f x)]; exact F.norm_coe_le_norm x
@[simp, grind =] theorem continuousMapComplexLinearIsometryEquiv_apply {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (f : C(X, EuclideanSpace ℝ (Fin 2))) (x : X) :
    continuousMapComplexLinearIsometryEquiv X f x = euclidTwoComplexLinearIsometryEquiv (f x) := by
  rfl

/-- Isometric invariance of `Metric.decoderWidth` between two-channel real wavefields in
`C(X, EuclideanSpace ℝ (Fin 2))` and complex wavefields in `C(X, ℂ)` on any compact domain `X`. -/
theorem decoderWidth_complexWavefield_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {S : Set C(X, EuclideanSpace ℝ (Fin 2))} (hS : Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) :
    Metric.decoderWidth (continuousMapComplexLinearIsometryEquiv X '' S) n l =
      Metric.decoderWidth S n l :=
  decoderWidth_image_linearIsometryEquiv (continuousMapComplexLinearIsometryEquiv X) hS n l

/-- Complex-valued Banach-space decoder `ℝ^{d_z} → C(Ω, ℂ)` induced by a two-output (`d_u = 2`)
standard `SinusoidalNet` via `euclidTwoComplexLinearIsometryEquiv`. -/
noncomputable def SinusoidalNet.complexDecoder {d_x d_z W L : ℕ}
    (θ : SinusoidalNet d_x d_z W L 2) (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (z : EuclideanSpace ℝ (Fin d_z)) : C(Ω, ℂ) :=
  ContinuousMap.mk (fun x ↦ euclidTwoComplexLinearIsometryEquiv (θ.decoder Ω z x))
    (euclidTwoComplexLinearIsometryEquiv.continuous.comp (θ.decoder Ω z).continuous)
theorem SinusoidalNet.complexDecoder_def {d_x d_z W L : ℕ}
    (θ : SinusoidalNet d_x d_z W L 2) (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (z : EuclideanSpace ℝ (Fin d_z)) : θ.complexDecoder Ω z =
      ContinuousMap.mk (fun x ↦ euclidTwoComplexLinearIsometryEquiv (θ.decoder Ω z x))
        (euclidTwoComplexLinearIsometryEquiv.continuous.comp (θ.decoder Ω z).continuous) := by rfl
@[simp, grind =] theorem SinusoidalNet.complexDecoder_apply {d_x d_z W L : ℕ}
    (θ : SinusoidalNet d_x d_z W L 2) (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (z : EuclideanSpace ℝ (Fin d_z)) (x : Ω) :
    θ.complexDecoder Ω z x = euclidTwoComplexLinearIsometryEquiv (θ.eval x.1 z) := by
  rw [SinusoidalNet.complexDecoder_def, ContinuousMap.coe_mk, θ.decoder_apply Ω z x]

/-- Lifting `SinusoidalNet.decoder` to `C(Ω, ℂ)` on any compact domain `Ω` preserves the exact
Frobenius-product Lipschitz constant `θ.lipConst`. -/
theorem SinusoidalNet.lipschitzWith_complexDecoder {d_x d_z W L : ℕ}
    (θ : SinusoidalNet d_x d_z W L 2) {Ω : Set (EuclideanSpace ℝ (Fin d_x))} [CompactSpace Ω] :
    LipschitzWith θ.lipConst (θ.complexDecoder Ω) := by
  have heq : θ.complexDecoder Ω = continuousMapComplexLinearIsometryEquiv Ω ∘ θ.decoder Ω := by
    ext z x; simp
  rw [heq]
  simpa [one_mul] using (continuousMapComplexLinearIsometryEquiv Ω).isometry.lipschitzWith.comp
    (θ.lipschitzWith_decoder (Ω := Ω))

/-- Complex-valued Banach-space decoder `ℝ^{d_z} → C(Ω, ℂ)` induced by a two-output (`d_u = 2`)
inserting-latent `SinusoidalILNet` via `euclidTwoComplexLinearIsometryEquiv`. -/
noncomputable def SinusoidalILNet.complexDecoder {d_x d_z W W_mid : ℕ}
    (θ : SinusoidalILNet d_x d_z W W_mid 2) (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (z : EuclideanSpace ℝ (Fin d_z)) : C(Ω, ℂ) :=
  ContinuousMap.mk (fun x ↦ euclidTwoComplexLinearIsometryEquiv (θ.decoder Ω z x))
    (euclidTwoComplexLinearIsometryEquiv.continuous.comp (θ.decoder Ω z).continuous)
theorem SinusoidalILNet.complexDecoder_def {d_x d_z W W_mid : ℕ}
    (θ : SinusoidalILNet d_x d_z W W_mid 2) (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (z : EuclideanSpace ℝ (Fin d_z)) : θ.complexDecoder Ω z =
      ContinuousMap.mk (fun x ↦ euclidTwoComplexLinearIsometryEquiv (θ.decoder Ω z x))
        (euclidTwoComplexLinearIsometryEquiv.continuous.comp (θ.decoder Ω z).continuous) := by
  rfl
@[simp, grind =] theorem SinusoidalILNet.complexDecoder_apply {d_x d_z W W_mid : ℕ}
    (θ : SinusoidalILNet d_x d_z W W_mid 2) (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (z : EuclideanSpace ℝ (Fin d_z)) (x : Ω) :
    θ.complexDecoder Ω z x = euclidTwoComplexLinearIsometryEquiv (θ.eval x.1 z) := by
  rw [SinusoidalILNet.complexDecoder_def, ContinuousMap.coe_mk, θ.decoder_apply Ω z x]

/-- Lifting `SinusoidalILNet.decoder` to `C(Ω, ℂ)` on any compact domain `Ω` preserves the exact
skip-concatenated Lipschitz constant `θ.lipConst`. -/
theorem SinusoidalILNet.lipschitzWith_complexDecoder {d_x d_z W W_mid : ℕ}
    (θ : SinusoidalILNet d_x d_z W W_mid 2) {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    [CompactSpace Ω] : LipschitzWith θ.lipConst (θ.complexDecoder Ω) := by
  have heq : θ.complexDecoder Ω = continuousMapComplexLinearIsometryEquiv Ω ∘ θ.decoder Ω := by
    ext z x; simp
  rw [heq]
  simpa [one_mul] using (continuousMapComplexLinearIsometryEquiv Ω).isometry.lipschitzWith.comp
    (θ.lipschitzWith_decoder (Ω := Ω))

private lemma sin_iterate_one_pos (k : ℕ) :
    0 < Real.sin^[k] (1 : ℝ) ∧ Real.sin^[k] (1 : ℝ) ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨Real.sin_pos_of_pos_of_lt_pi ih.1 (by linarith [Real.two_le_pi]), Real.sin_le_one _⟩

/-- Concrete Helmholtz instantiations: on `helmholtzDomain = [0, 4]²`, both
`helmholtzSinusoidalNet.complexDecoder` and `helmholtzSinusoidalILNet.complexDecoder` satisfy their
exact `lipConst` Lipschitz bounds, and both complex decoders are genuinely non-constant across
latent vectors `z ∈ ℝ⁶⁴`. -/
theorem helmholtzSinusoidalDecoders_nonconstant :
    LipschitzWith helmholtzSinusoidalNet.lipConst
      (helmholtzSinusoidalNet.complexDecoder helmholtzDomain) ∧
    LipschitzWith helmholtzSinusoidalILNet.lipConst
      (helmholtzSinusoidalILNet.complexDecoder helmholtzDomain) ∧
    (∃ z₁ z₂ : EuclideanSpace ℝ (Fin 64),
      helmholtzSinusoidalNet.complexDecoder helmholtzDomain z₁ ≠
        helmholtzSinusoidalNet.complexDecoder helmholtzDomain z₂) ∧
    (∃ z₁ z₂ : EuclideanSpace ℝ (Fin 64),
      helmholtzSinusoidalILNet.complexDecoder helmholtzDomain z₁ ≠
        helmholtzSinusoidalILNet.complexDecoder helmholtzDomain z₂) := by
  let x₀ : helmholtzDomain := ⟨0, by simp⟩
  let z₁ : EuclideanSpace ℝ (Fin 64) := WithLp.toLp 2 fun _ ↦ 1
  have hsin_zero : ∀ k : ℕ, Real.sin^[k] (0 : ℝ) = 0 := fun k ↦ by induction k <;> simp [*]
  refine ⟨helmholtzSinusoidalNet.lipschitzWith_complexDecoder,
    helmholtzSinusoidalILNet.lipschitzWith_complexDecoder, ⟨z₁, 0, fun h ↦ ?_⟩,
    ⟨z₁, 0, fun h ↦ ?_⟩⟩
  · have him := congr_arg (fun f : C(helmholtzDomain, ℂ) ↦ (f x₀).im) h
    simp only [SinusoidalNet.complexDecoder_apply, euclidTwoComplexLinearIsometryEquiv_apply,
      x₀, fun z ↦ (helmholtzSinusoidalNet_eval 0 z).2, PiLp.zero_apply, hsin_zero] at him
    linarith [(sin_iterate_one_pos 6).1]
  · have him := congr_arg (fun f : C(helmholtzDomain, ℂ) ↦ (f x₀).im) h
    simp only [SinusoidalILNet.complexDecoder_apply, euclidTwoComplexLinearIsometryEquiv_apply,
      x₀, fun z ↦ (helmholtzSinusoidalILNet_eval 0 z).2, PiLp.zero_apply, hsin_zero] at him
    linarith [(sin_iterate_one_pos 2).1]

end ComplexSinusoidalDecoders

end Papers.arxiv_2302_08263
