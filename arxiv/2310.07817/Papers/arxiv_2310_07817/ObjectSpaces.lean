module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Geometry.Metric.HadamardBarycenter
public import PaperLib.MeasureTheory.OptimalTransport.SphericalSlicedWasserstein
public import Papers.arxiv_2310_07817.Estimation
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Dirac

/-!
# Response Object Spaces and Empirical Hilbert-Isometric Projections

This module formalizes the geometric response-space constructions and empirical projection
theorems of Sections 6–7 of Bhattacharjee, Li, and Xue,
*Nonlinear global Fréchet regression for random objects via weak conditional expectation*
(`draft3.tex`): weighted squared-distance minimization along closed
convex Hilbert-space isometries, the sliced Wasserstein distance and conditionally negative
definiteness of `SW_2^2`, the shared Frobenius embedding of matrices, the Frobenius spaces of
correlation matrices and bounded-weight graph Laplacians, and concrete finite-dimensional witnesses.

## Main declarations

* `sum_weights_norm_sub_sq_eq`, `sum_weights_dist_sq_eq_norm_sub_sq_add`,
  `isMinOn_sum_weights_dist_sq_iff_norm_sub_sq`,
  `existsUnique_isMinOn_sum_weights_dist_sq_of_isometry`,
  `existsUnique_empFrechetEstimator_wasserstein`.
* `slicedWassersteinDist`, `slicedWassersteinDist_def`, `slicedWassersteinDist_nonneg`,
  `slicedWassersteinDist_self`, `slicedWassersteinDist_comm`,
  `slicedWassersteinEDist_ne_top_of_hasFiniteMoment`, `slicedWassersteinDist_triangle`,
  `slicedWassersteinDist_eq_rpow_integral`,
  `sphericalSlicedWassersteinDist_eq_slicedWassersteinDist`,
  `sphericalSlicedWassersteinDist_eq_rpow_integral`,
  `sphericalSlicedWassersteinDist_eq_zero_iff`,
  `isConditionallyNegDef_sphericalSlicedWassersteinDist_sq`,
  `posSemidef_real_exp_neg_sphericalSlicedWassersteinDist_sq`,
  `isConditionallyNegDef_wassersteinSpace_sphericalSlicedWassersteinDist_sq`,
  `posSemidef_real_exp_neg_wassersteinSpace_sphericalSlicedWassersteinDist_sq`.
* `matrixToEuclidean`, `matrixToEuclidean_def`, `matrixToEuclidean_ofLp`,
  `norm_matrixToEuclidean`, `isometry_matrixToEuclidean`, `continuous_matrixToEuclidean_symm`.
* `correlationMatrixSet`, `correlationMatrixSet_def`, `mem_correlationMatrixSet_iff`,
  `nonempty_correlationMatrixSet`, `convex_correlationMatrixSet`, `isClosed_correlationMatrixSet`,
  `existsUnique_empFrechetEstimator_correlation`.
* `graphLaplacianSet`, `graphLaplacianSet_def`, `mem_graphLaplacianSet_iff`,
  `nonempty_graphLaplacianSet`, `convex_graphLaplacianSet`, `isClosed_graphLaplacianSet`,
  `isCompact_graphLaplacianSet`, `posSemidef_of_mem_graphLaplacianSet`,
  `existsUnique_empFrechetEstimator_graphLaplacian`.
* `exists_empTikhonov_finTwo_witness`, `mem_graphLaplacianSet_finTwo_witness`,
  `notMem_graphLaplacianSet_finTwo_witness`.

## Source correspondence

In `draft3.tex`:
* Section 6 Scenario 1 (`\label{sec:simu:univ:dist}`, lines 813–817):
  `sum_weights_dist_sq_eq_norm_sub_sq_add`,
  `existsUnique_isMinOn_sum_weights_dist_sq_of_isometry`,
  `existsUnique_empFrechetEstimator_wasserstein`.
* Section 6 Scenario 2 (`\label{sec:simu:mult:dist}`, lines 968–979):
  `slicedWassersteinDist`, `slicedWassersteinDist_triangle`,
  `slicedWassersteinDist_eq_rpow_integral`,
  `sphericalSlicedWassersteinDist_eq_zero_iff`,
  `isConditionallyNegDef_sphericalSlicedWassersteinDist_sq`,
  `posSemidef_real_exp_neg_sphericalSlicedWassersteinDist_sq`,
  `isConditionallyNegDef_wassersteinSpace_sphericalSlicedWassersteinDist_sq`,
  `posSemidef_real_exp_neg_wassersteinSpace_sphericalSlicedWassersteinDist_sq`
  (strictly generalizing `draft3.tex` line 969's Lebesgue-domination assumption to all Borel
  probability measures with finite `p`-th moment, matching empirical measures at line 984).
* Section 6 Scenario 3 (`\label{sec:simu:spd}`, lines 1022–1040):
  `correlationMatrixSet`, `existsUnique_empFrechetEstimator_correlation`.
* Section 6 Scenario 4 (`\label{sec:simu:netwrok}`, lines 1060–1064):
  `graphLaplacianSet`, `nonempty_graphLaplacianSet`, `convex_graphLaplacianSet`,
  `isClosed_graphLaplacianSet`, `isCompact_graphLaplacianSet`,
  `posSemidef_of_mem_graphLaplacianSet`, `existsUnique_empFrechetEstimator_graphLaplacian`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2310_07817

/-! ### 4. Weighted Hilbert-Isometric Projection Theorems (Section 6 Scenarios 1, 3, 4) -/

section HilbertIsometricProjection

/-- Algebraic variance decomposition in any real inner product space: for weights `w : Fin n → ℝ`
summing to `1`,
`∑ i, w i * ‖x_i - y‖² = ‖y - ∑ i, w i • x_i‖² + (∑ i, w i * ‖x_i‖² - ‖∑ i, w i • x_i‖²)`. -/
theorem sum_weights_norm_sub_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) (x : Fin n → H) (y : H) :
    ∑ i : Fin n, w i * ‖x i - y‖ ^ 2 =
      ‖y - ∑ i : Fin n, w i • x i‖ ^ 2 +
        ((∑ i : Fin n, w i * ‖x i‖ ^ 2) - ‖∑ i : Fin n, w i • x i‖ ^ 2) := by
  set m : H := ∑ i : Fin n, w i • x i
  have hterm (i : Fin n) :
      w i * ‖x i - y‖ ^ 2 =
        w i * ‖x i‖ ^ 2 - 2 * ⟪w i • x i, y⟫_ℝ + w i * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← sum_inner, hw, one_mul]
  rw [norm_sub_sq_real, real_inner_comm y m]
  ring

/-- Weighted squared-distance decomposition along an isometry `ρ : Ω_Y → H` into a real inner
product space: for weights `w` summing to `1`,
`∑ i, w i * dist (Y i) y ^ 2 = ‖ρ y - ∑ i, w i • ρ (Y i)‖² + C(w, Y)`. -/
theorem sum_weights_dist_sq_eq_norm_sub_sq_add {Ω_Y H : Type*} [PseudoMetricSpace Ω_Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ρ : Ω_Y → H} (hρ : Isometry ρ)
    {n : ℕ} {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) (Y : Fin n → Ω_Y) (y : Ω_Y) :
    ∑ i : Fin n, w i * dist (Y i) y ^ 2 =
      ‖ρ y - ∑ i : Fin n, w i • ρ (Y i)‖ ^ 2 +
        ((∑ i : Fin n, w i * ‖ρ (Y i)‖ ^ 2) - ‖∑ i : Fin n, w i • ρ (Y i)‖ ^ 2) := by
  have hdist (i : Fin n) : dist (Y i) y = ‖ρ (Y i) - ρ y‖ := by
    rw [← hρ.dist_eq, dist_eq_norm]
  simp_rw [hdist]
  exact sum_weights_norm_sub_sq_eq hw (fun i ↦ ρ (Y i)) (ρ y)

/-- Equivalence of minimizers between the weighted Fréchet objective and orthogonal projection onto
`ρ(Ω_Y)` when `∑ i, w i = 1`. -/
theorem isMinOn_sum_weights_dist_sq_iff_norm_sub_sq {Ω_Y H : Type*} [PseudoMetricSpace Ω_Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ρ : Ω_Y → H} (hρ : Isometry ρ)
    {n : ℕ} {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) (Y : Fin n → Ω_Y) (y₀ : Ω_Y) :
    IsMinOn (fun y ↦ ∑ i : Fin n, w i * dist (Y i) y ^ 2) Set.univ y₀ ↔
      IsMinOn (fun y ↦ ‖ρ y - ∑ i : Fin n, w i • ρ (Y i)‖ ^ 2) Set.univ y₀ := by
  simp only [isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [sum_weights_dist_sq_eq_norm_sub_sq_add hρ hw Y y₀,
    sum_weights_dist_sq_eq_norm_sub_sq_add hρ hw Y y, add_le_add_iff_right]

/-- **General Weighted Hilbert-Isometric Projection Theorem**: if `ρ : Ω_Y → H` is an isometry
from a metric space `Ω_Y` onto a nonempty closed convex subset of a real Hilbert space `H`, then
for any weights `w : Fin n → ℝ` with `∑ i, w i = 1`, the weighted Fréchet objective
`y ↦ ∑ i, w i * dist (Y i) y ^ 2` admits a unique global minimizer, coinciding with the unique
orthogonal projection of `∑ i, w i • ρ (Y i)` onto `Set.range ρ`. -/
theorem existsUnique_isMinOn_sum_weights_dist_sq_of_isometry {Ω_Y H : Type*} [MetricSpace Ω_Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ρ : Ω_Y → H} (hρ : Isometry ρ) (hne : (Set.range ρ).Nonempty)
    (hclosed : IsClosed (Set.range ρ)) (hconv : Convex ℝ (Set.range ρ))
    {n : ℕ} {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) (Y : Fin n → Ω_Y) :
    ∃! y₀ : Ω_Y, IsMinOn (fun y ↦ ∑ i : Fin n, w i * dist (Y i) y ^ 2) Set.univ y₀ := by
  set h : H := ∑ i : Fin n, w i • ρ (Y i)
  set K : Set H := Set.range ρ
  obtain ⟨v, hvK, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv h
  obtain ⟨y₀, rfl⟩ := hvK
  have hy₀_proj : IsMinOn (fun y ↦ ‖ρ y - h‖ ^ 2) Set.univ y₀ := by
    rw [isMinOn_univ_iff]
    intro y
    have hle : ‖h - ρ y₀‖ ≤ ‖h - ρ y‖ := by
      rw [hv_min]
      exact ciInf_le (f := fun z : K ↦ ‖h - (z : H)‖)
        ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨ρ y, y, rfl⟩
    rw [norm_sub_rev (ρ y₀) h, norm_sub_rev (ρ y) h]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine ⟨y₀, (isMinOn_sum_weights_dist_sq_iff_norm_sub_sq hρ hw Y y₀).2 hy₀_proj, fun y₁ hy₁ ↦ ?_⟩
  have hy₁_proj : IsMinOn (fun y ↦ ‖ρ y - h‖ ^ 2) Set.univ y₁ :=
    (isMinOn_sum_weights_dist_sq_iff_norm_sub_sq hρ hw Y y₁).1 hy₁
  have heq_sq : ‖ρ y₁ - h‖ ^ 2 = ‖ρ y₀ - h‖ ^ 2 :=
    le_antisymm ((isMinOn_univ_iff.1 hy₁_proj) y₀) ((isMinOn_univ_iff.1 hy₀_proj) y₁)
  have hmK : (2⁻¹ : ℝ) • ρ y₀ + (2⁻¹ : ℝ) • ρ y₁ ∈ K :=
    hconv ⟨y₀, rfl⟩ ⟨y₁, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨η, hη⟩ := hmK
  have hmid_le : ‖ρ y₀ - h‖ ^ 2 ≤ ‖((2⁻¹ : ℝ) • ρ y₀ + (2⁻¹ : ℝ) • ρ y₁) - h‖ ^ 2 := by
    simpa only [hη] using (isMinOn_univ_iff.1 hy₀_proj) η
  have hpar := parallelogram_law_with_norm ℝ (ρ y₀ - h) (ρ y₁ - h)
  have hsum : (ρ y₀ - h) + (ρ y₁ - h) =
      (2 : ℝ) • (((2⁻¹ : ℝ) • ρ y₀ + (2⁻¹ : ℝ) • ρ y₁) - h) := by
    rw [smul_sub, smul_add, smul_smul, smul_smul]
    norm_num
    rw [two_smul]
    abel
  have hdiff : (ρ y₀ - h) - (ρ y₁ - h) = ρ y₀ - ρ y₁ := sub_sub_sub_cancel_right (ρ y₀) (ρ y₁) h
  rw [hsum, hdiff, norm_smul, Real.norm_ofNat, mul_pow] at hpar
  have hzero : ‖ρ y₀ - ρ y₁‖ = 0 := by nlinarith [norm_nonneg (ρ y₀ - ρ y₁)]
  exact hρ.injective (sub_eq_zero.1 (norm_eq_zero.1 hzero)).symm

/-- Helper lifting `existsUnique_isMinOn_sum_weights_dist_sq_of_isometry` to the empirical
Tikhonov objective `empTikhonovObjective`. -/
private lemma existsUnique_empFrechetEstimator_of_isometry {Ω_X Ω_Y H : Type*} [MetricSpace Ω_Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {ρ : Ω_Y → H} (hρ : Isometry ρ) (hne : (Set.range ρ).Nonempty)
    (hclosed : IsClosed (Set.range ρ)) (hconv : Convex ℝ (Set.range ρ))
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X) (Y : Fin n → Ω_Y) {ε : ℝ} (hε : 0 < ε) (x : Ω_X) :
    ∃! y₀ : Ω_Y,
      IsMinOn (fun y ↦ empTikhonovObjective M X Y hε x y) Set.univ y₀ ∧
      IsMinOn (fun y ↦ ‖ρ y - ∑ i : Fin n, empTikhonovWeights M X hε x i • ρ (Y i)‖ ^ 2)
        Set.univ y₀ := by
  have hw : ∑ i : Fin n, empTikhonovWeights M X hε x i = 1 :=
    sum_empTikhonovWeights_eq_one M hn X hε x
  have hobj : (fun y ↦ empTikhonovObjective M X Y hε x y) =
      fun y ↦ ∑ i : Fin n, empTikhonovWeights M X hε x i * dist (Y i) y ^ 2 := by
    ext y; exact empTikhonovObjective_eq_sum_weights M X Y hε x y
  obtain ⟨y₀, hy₀, huniq⟩ :=
    existsUnique_isMinOn_sum_weights_dist_sq_of_isometry hρ hne hclosed hconv hw Y
  refine ⟨y₀, ⟨hobj ▸ hy₀, (isMinOn_sum_weights_dist_sq_iff_norm_sub_sq hρ hw Y y₀).1 hy₀⟩,
    fun y₁ hy₁ ↦ huniq y₁ (hobj ▸ hy₁.1)⟩

/-- **Section 6 Scenario 1 (Univariate Wasserstein-2 Empirical Estimator)**:
for `0 < n` and `0 < ε`, the empirical Tikhonov Fréchet objective on `TauCeti.WassersteinSpace 2 ℝ`
admits a unique global minimizer, which coincides with the unique `L²(0, 1)`-orthogonal projection
of the weighted quantile average `∑ i, w_i(x) • quantileLp (Y i)` onto the quantile cone. -/
theorem existsUnique_empFrechetEstimator_wasserstein {Ω_X : Type*} (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X) (Y : Fin n → TauCeti.WassersteinSpace 2 ℝ)
    {ε : ℝ} (hε : 0 < ε) (x : Ω_X) :
    ∃! ν : TauCeti.WassersteinSpace 2 ℝ,
      IsMinOn (fun y ↦ empTikhonovObjective M X Y hε x y) Set.univ ν ∧
      IsMinOn (fun y ↦ ‖TauCeti.WassersteinSpace.quantileLp y -
        ∑ i : Fin n, empTikhonovWeights M X hε x i • TauCeti.WassersteinSpace.quantileLp (Y i)‖ ^ 2)
        Set.univ ν :=
  existsUnique_empFrechetEstimator_of_isometry M
    (TauCeti.WassersteinSpace.isometry_quantileLp (p := 2))
    MeasureTheory.nonempty_range_quantileLp_two
    MeasureTheory.isClosed_range_quantileLp_two
    MeasureTheory.convex_range_quantileLp_two hn X Y hε x

end HilbertIsometricProjection


/-! ### 6. Sliced Wasserstein Metric (Section 6 Scenario 2, `draft3.tex` lines 968–979) -/

section SlicedWasserstein

/-- **Definition 6 (Sliced `p`-Wasserstein distance, Eq. `eq:sliced:wass`)**:
real-valued `p`-Wasserstein distance between measures `μ₁, μ₂` on `EuclideanSpace ℝ (Fin d)`
sliced along `T_θ(x) = ⟪θ, x⟫_ℝ` against a measure `σ` on `Metric.sphere 0 1`, defined via
canonical `MeasureTheory.slicedWassersteinEDist`.

This definition (and its probability/moment-guarded theorems below) strictly generalizes the
Lebesgue-domination phrasing of `draft3.tex` line 969 to all Borel probability measures with finite
`p`-th moment, matching empirical discrete measures (`draft3.tex` line 984). -/
def slicedWassersteinDist {d : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (p : ℝ≥0∞) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (MeasureTheory.slicedWassersteinEDist p
    (fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)
    σ μ₁ μ₂).toReal

/-- Definitional formula for `slicedWassersteinDist`. -/
theorem slicedWassersteinDist_def {d : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (p : ℝ≥0∞) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    slicedWassersteinDist σ p μ₁ μ₂ =
      (MeasureTheory.slicedWassersteinEDist p
        (fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
          (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)
        σ μ₁ μ₂).toReal := by rw [slicedWassersteinDist]

/-- The sliced Wasserstein distance is always nonnegative. -/
theorem slicedWassersteinDist_nonneg {d : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (p : ℝ≥0∞) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ slicedWassersteinDist σ p μ₁ μ₂ := ENNReal.toReal_nonneg

/-- The sliced Wasserstein distance from a measure to itself vanishes. -/
theorem slicedWassersteinDist_self {d : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (p : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    slicedWassersteinDist σ p μ μ = 0 := by
  rw [slicedWassersteinDist_def, MeasureTheory.slicedWassersteinEDist_self]; simp

/-- Symmetry of the sliced Wasserstein distance: `SW_p(μ₁, μ₂) = SW_p(μ₂, μ₁)`. -/
theorem slicedWassersteinDist_comm {d : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (p : ℝ≥0∞) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    slicedWassersteinDist σ p μ₁ μ₂ = slicedWassersteinDist σ p μ₂ μ₁ := by
  rw [slicedWassersteinDist_def, slicedWassersteinDist_def,
    MeasureTheory.slicedWassersteinEDist_comm measurable_edist]

private lemma measurable_uncurry_sphere_inner (d : ℕ) :
    Measurable (Function.uncurry
      fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) :=
  (continuous_inner.comp (continuous_subtype_val.prodMap continuous_id)).measurable

/-- Finiteness of `MeasureTheory.slicedWassersteinEDist` for probability measures with finite
`p`-th moment (`TauCeti.HasFiniteMoment p`) and probability slicing measure `σ`. -/
theorem slicedWassersteinEDist_ne_top_of_hasFiniteMoment {d : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsProbabilityMeasure σ]
    {p : ℝ≥0∞} (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment p μ₁) (hμ₂ : TauCeti.HasFiniteMoment p μ₂) :
    MeasureTheory.slicedWassersteinEDist p
      (fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)
      σ μ₁ μ₂ ≠ ⊤ := by
  let L : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun θ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d))
  have hL_eq : (fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) =
      fun θ x ↦ L θ x :=
    funext fun θ ↦ funext fun x ↦
      (InnerProductSpace.toDual_apply_apply (x := (θ : EuclideanSpace ℝ (Fin d))) (y := x)).symm
  have hL_meas : Measurable (Function.uncurry fun θ x ↦ L θ x) :=
    hL_eq ▸ measurable_uncurry_sphere_inner d
  have hL_norm : ∀ᵐ θ ∂σ, ‖L θ‖ ≤ 1 :=
    Filter.Eventually.of_forall fun θ ↦ by simp [L, norm_eq_of_mem_sphere θ]
  have hle_max := hL_eq ▸ MeasureTheory.slicedWassersteinEDist_le_maxSlicedWassersteinEDist
    p hL_meas σ hL_norm μ₁ μ₂
  have hle_W := hle_max.trans
    (MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure p μ₁ μ₂)
  have hW_ne : TauCeti.wassersteinEDist p μ₁ μ₂ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ₁).mp hμ₂
  exact ne_top_of_le_ne_top hW_ne hle_W

/-- Triangle inequality for `slicedWassersteinDist` when `1 ≤ p`, `σ` is a probability measure on
`S^{d-1}`, and `μ₁, μ₂, μ₃` are Borel probability measures with finite `p`-th moment. -/
theorem slicedWassersteinDist_triangle {d : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsProbabilityMeasure σ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (μ₁ μ₂ μ₃ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    (h₁ : TauCeti.HasFiniteMoment p μ₁) (h₂ : TauCeti.HasFiniteMoment p μ₂)
    (h₃ : TauCeti.HasFiniteMoment p μ₃) :
    slicedWassersteinDist σ p μ₁ μ₃ ≤
      slicedWassersteinDist σ p μ₁ μ₂ + slicedWassersteinDist σ p μ₂ μ₃ := by
  rw [slicedWassersteinDist_def, slicedWassersteinDist_def, slicedWassersteinDist_def]
  have htri := MeasureTheory.slicedWassersteinEDist_triangle
    (measurable_uncurry_sphere_inner d) hp σ μ₁ μ₂ μ₃
  have h12 := slicedWassersteinEDist_ne_top_of_hasFiniteMoment σ μ₁ μ₂ h₁ h₂
  have h23 := slicedWassersteinEDist_ne_top_of_hasFiniteMoment σ μ₂ μ₃ h₂ h₃
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12, h23⟩) htri).trans_eq
    (ENNReal.toReal_add h12 h23)

/-- Integral representation of `slicedWassersteinDist` matching Eq. `eq:sliced:wass` (`draft3.tex`
line 976) for `0 < p < ∞`, slicing measure `σ`, and probability measures `μ₁, μ₂`
with finite `p`-th moment. -/
theorem slicedWassersteinDist_eq_rpow_integral {d : ℕ}
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment p μ₁) (hμ₂ : TauCeti.HasFiniteMoment p μ₂) :
    slicedWassersteinDist σ p μ₁ μ₂ =
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (TauCeti.wassersteinEDist p
          (μ₁.map fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)
          (μ₂.map fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)).toReal ^ p.toReal ∂σ) ^
        (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hm := MeasureTheory.measurable_projectedWassersteinEDist
    (measurable_uncurry_sphere_inner d) p μ₁ μ₂
  have hed := MeasureTheory.slicedWassersteinEDist_eq_lintegral_rpow (σ := σ) hp0 hp_top
    hm.aestronglyMeasurable
  rw [slicedWassersteinDist_def, hed, ← ENNReal.toReal_rpow]
  congr 1
  have hf_ne_top : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      MeasureTheory.projectedWassersteinEDist p
        (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) μ₁ μ₂ ≠ ⊤ := fun θ ↦ by
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d))
    have hℓ_norm : ‖ℓ‖ ≤ 1 := by simp [ℓ, norm_eq_of_mem_sphere θ]
    have hℓ_fun : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) =
        fun x ↦ ℓ x :=
      funext fun x ↦
        (InnerProductSpace.toDual_apply_apply (x := (θ : EuclideanSpace ℝ (Fin d))) (y := x)).symm
    have hle : MeasureTheory.projectedWassersteinEDist p
        (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) μ₁ μ₂ ≤
        TauCeti.wassersteinEDist p μ₁ μ₂ := by
      rw [MeasureTheory.projectedWassersteinEDist_def, hℓ_fun]
      exact (MeasureTheory.le_maxSlicedWassersteinEDist hℓ_norm).trans
        (MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure
          p μ₁ μ₂)
    have hW_ne : TauCeti.wassersteinEDist p μ₁ μ₂ ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hμ₁).mp hμ₂
    exact ne_top_of_le_ne_top hW_ne hle
  have hpow_ne_top : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      MeasureTheory.projectedWassersteinEDist p
        (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) μ₁ μ₂ ^ p.toReal < ⊤ := fun θ ↦
    (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (hf_ne_top θ)).lt_top
  rw [← MeasureTheory.integral_toReal (hm.pow_const p.toReal).aemeasurable
    (Filter.Eventually.of_forall hpow_ne_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [← ENNReal.toReal_rpow, MeasureTheory.projectedWassersteinEDist_def]

/-- Identification of `(MeasureTheory.sphericalSlicedWassersteinEDist p μ₁ μ₂).toReal` with
`slicedWassersteinDist (TauCeti.Probability.uniformSphereMeasure _) p μ₁ μ₂`. -/
theorem sphericalSlicedWassersteinDist_eq_slicedWassersteinDist {d : ℕ}
    (p : ℝ≥0∞) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    (MeasureTheory.sphericalSlicedWassersteinEDist p μ₁ μ₂).toReal =
      slicedWassersteinDist
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) p μ₁ μ₂ := by
  rw [MeasureTheory.sphericalSlicedWassersteinEDist_def, slicedWassersteinDist_def]

/-- Integral representation of the uniform-sphere sliced `p`-Wasserstein distance (`draft3.tex`
lines 968–977) for `1 < d`, `0 < p < ∞`, and finite-`p`-moment probability measures. -/
theorem sphericalSlicedWassersteinDist_eq_rpow_integral {d : ℕ} (hd : 1 < d)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment p μ₁) (hμ₂ : TauCeti.HasFiniteMoment p μ₂) :
    slicedWassersteinDist
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) p μ₁ μ₂ =
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (TauCeti.wassersteinEDist p
          (μ₁.map fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)
          (μ₂.map fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)).toReal ^ p.toReal
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ^
        (1 / p.toReal) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact slicedWassersteinDist_eq_rpow_integral
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) hp0 hp_top μ₁ μ₂ hμ₁ hμ₂

/-- Separation (metric definiteness) of the uniform-sphere sliced `p`-Wasserstein distance (`1 < d`,
`p ≠ 0`) for probability measures with finite `p`-th moment: `SW_p(μ₁, μ₂) = 0 ↔ μ₁ = μ₂`. -/
theorem sphericalSlicedWassersteinDist_eq_zero_iff {d : ℕ} (hd : 1 < d)
    {p : ℝ≥0∞} (hp : p ≠ 0) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment p μ₁) (hμ₂ : TauCeti.HasFiniteMoment p μ₂) :
    slicedWassersteinDist
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) p μ₁ μ₂ = 0 ↔
      μ₁ = μ₂ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [← sphericalSlicedWassersteinDist_eq_slicedWassersteinDist, ENNReal.toReal_eq_zero_iff]
  have hne_top : MeasureTheory.sphericalSlicedWassersteinEDist p μ₁ μ₂ ≠ ⊤ := by
    rw [MeasureTheory.sphericalSlicedWassersteinEDist_def]
    exact slicedWassersteinEDist_ne_top_of_hasFiniteMoment
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) μ₁ μ₂ hμ₁ hμ₂
  simp only [hne_top, or_false]
  exact MeasureTheory.sphericalSlicedWassersteinEDist_eq_zero_iff hp μ₁ μ₂

private lemma radialQuantileHelper_dirac_zero {d : ℕ} :
    MeasureTheory.radialQuantileHelper
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  funext x
  rw [MeasureTheory.radialQuantileHelper_def]
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0}
  · rw [Set.indicator_of_mem hx]
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪‖x‖⁻¹ • x, y⟫_ℝ) := by fun_prop
    have hmap : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).map
        (fun y ↦ ⟪‖x‖⁻¹ • x, y⟫_ℝ) = Measure.dirac (0 : ℝ) := by
      rw [Measure.map_dirac' hm 0, inner_zero_right]
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hx1 : ‖x‖ ≤ 1 := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp hx.1).le
    rw [hmap, MeasureTheory.Measure.quantile_dirac 0 hx0 hx1, mul_zero, Pi.zero_apply]
  · rw [Set.indicator_of_notMem hx]; rfl

private lemma memLp_radialQuantileHelper {d : ℕ} (hd : 1 < d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    MemLp (MeasureTheory.radialQuantileHelper μ) 2 volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  change eLpNorm (MeasureTheory.radialQuantileHelper μ) 2 volume < ⊤
  have hiso := MeasureTheory.sphericalSlicedWassersteinEDist_two_eq_eLpNorm_radialQuantileHelper
    μ (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
  rw [radialQuantileHelper_dirac_zero] at hiso
  simp only [Pi.zero_apply, sub_zero] at hiso
  have hSW_ne : MeasureTheory.sphericalSlicedWassersteinEDist 2 μ
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    have hle := MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist (p := 2)
      μ (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
    have hW_ne : TauCeti.wassersteinEDist 2 μ
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist
        (0 : EuclideanSpace ℝ (Fin d)) μ).mp hμ
    exact ne_top_of_le_ne_top hW_ne hle
  set s : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ
  have hs0 : s ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr
      (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hstop : s ≠ ⊤ := measure_ne_top _ _
  have hmul := congrArg (fun a : ℝ≥0∞ ↦ s ^ (1 / 2 : ℝ) * a) hiso
  have hrhs_eq : s ^ (1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) *
      eLpNorm (MeasureTheory.radialQuantileHelper μ) 2 volume) =
      eLpNorm (MeasureTheory.radialQuantileHelper μ) 2 volume := by
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ hs0 hstop, add_neg_cancel, ENNReal.rpow_zero, one_mul]
  rw [hrhs_eq] at hmul
  rw [← hmul]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hstop) hSW_ne.lt_top

private lemma sphericalSlicedWassersteinDist_two_sq_eq_smul_norm_sq {d : ℕ} (hd : 1 < d)
    (μ₁ μ₂ : {μ : Measure (EuclideanSpace ℝ (Fin d)) //
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ}) :
    slicedWassersteinDist
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
        2 μ₁.1 μ₂.1 ^ 2 =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal ^ (-1 : ℝ) *
        ‖(@memLp_radialQuantileHelper d hd μ₁.1 μ₁.2.1 μ₁.2.2).toLp
            (MeasureTheory.radialQuantileHelper μ₁.1) -
          (@memLp_radialQuantileHelper d hd μ₂.1 μ₂.2.1 μ₂.2.2).toLp
            (MeasureTheory.radialQuantileHelper μ₂.1)‖ ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : IsProbabilityMeasure μ₁.1 := μ₁.2.1
  have : IsProbabilityMeasure μ₂.1 := μ₂.2.1
  let m₁ := memLp_radialQuantileHelper hd μ₁.1 μ₁.2.2
  let m₂ := memLp_radialQuantileHelper hd μ₂.1 μ₂.2.2
  have hiso := MeasureTheory.sphericalSlicedWassersteinEDist_two_eq_eLpNorm_radialQuantileHelper
    μ₁.1 μ₂.1
  rw [← sphericalSlicedWassersteinDist_eq_slicedWassersteinDist, hiso, ENNReal.toReal_mul,
    ENNReal.toReal_rpow]
  have heLp_eq :
      (eLpNorm (fun x ↦ MeasureTheory.radialQuantileHelper μ₁.1 x -
          MeasureTheory.radialQuantileHelper μ₂.1 x) 2 volume).toReal =
        ‖m₁.toLp (MeasureTheory.radialQuantileHelper μ₁.1) -
          m₂.toLp (MeasureTheory.radialQuantileHelper μ₂.1)‖ := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (m₁.toLp (MeasureTheory.radialQuantileHelper μ₁.1))
      (m₂.toLp (MeasureTheory.radialQuantileHelper μ₂.1)),
      m₁.coeFn_toLp, m₂.coeFn_toLp] with x hx1 hx2 hx3
    dsimp only [Pi.sub_apply] at hx1 ⊢
    rw [hx1, hx2, hx3]
  rw [heLp_eq, mul_pow]
  congr 1
  rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Real.rpow_two,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

/-- **Conditional negative definiteness of `SW_2^2`** (`draft3.tex` line 979, Kolouri et al. 2016):
for `1 < d`, the squared uniform-sphere sliced `2`-Wasserstein distance `(μ₁, μ₂) ↦ SW_2(μ₁, μ₂)^2`
is conditionally negative definite on Borel probability measures with finite second moment. -/
theorem isConditionallyNegDef_sphericalSlicedWassersteinDist_sq {d : ℕ} (hd : 1 < d) :
    TauCeti.IsConditionallyNegDef
      (fun μ₁ μ₂ : {μ : Measure (EuclideanSpace ℝ (Fin d)) //
          IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ} ↦
        slicedWassersteinDist
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
          2 μ₁.1 μ₂.1 ^ 2) := by
  let φ : {μ : Measure (EuclideanSpace ℝ (Fin d)) //
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ} →
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun μ ↦
    (@memLp_radialQuantileHelper d hd μ.1 μ.2.1 μ.2.2).toLp
      (MeasureTheory.radialQuantileHelper μ.1)
  have hcnd : TauCeti.IsConditionallyNegDef
      (fun μ₁ μ₂ ↦
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal ^ (-1 : ℝ) *
          ‖φ μ₁ - φ μ₂‖ ^ 2) :=
    (TauCeti.isConditionallyNegDef_norm_sub_sq.comp φ).smul
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  exact hcnd.congr fun μ₁ μ₂ ↦ (sphericalSlicedWassersteinDist_two_sq_eq_smul_norm_sq hd μ₁ μ₂).symm

/-- **Positive definiteness of the sliced Wasserstein-2 Gaussian RBF kernel** (`draft3.tex`
line 979): for `1 < d` and `γ ≥ 0`, `(μ₁, μ₂) ↦ exp(-γ SW_2^2(μ₁, μ₂))` is positive
semidefinite on Borel probability measures with finite second moment. -/
theorem posSemidef_real_exp_neg_sphericalSlicedWassersteinDist_sq {d : ℕ} (hd : 1 < d)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    Matrix.PosSemidef
      (fun μ₁ μ₂ : {μ : Measure (EuclideanSpace ℝ (Fin d)) //
          IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ} ↦
        Real.exp (-(γ * slicedWassersteinDist
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
          2 μ₁.1 μ₂.1 ^ 2))) :=
  (isConditionallyNegDef_sphericalSlicedWassersteinDist_sq hd).posSemidef_real_exp_of_nonneg hγ

/-- **Conditional negative definiteness of `SW_2^2` on `TauCeti.WassersteinSpace 2`**:
for `1 < d`, `(μ₁, μ₂) ↦ SW_2(μ₁, μ₂)^2` is conditionally negative definite on
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`. -/
theorem isConditionallyNegDef_wassersteinSpace_sphericalSlicedWassersteinDist_sq
    {d : ℕ} (hd : 1 < d) :
    TauCeti.IsConditionallyNegDef
      (fun μ₁ μ₂ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
        slicedWassersteinDist
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
          2 ((μ₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d)))
          ((μ₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d))) ^ 2) :=
  (isConditionallyNegDef_sphericalSlicedWassersteinDist_sq hd).comp
    (fun μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
      ⟨((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure _), inferInstance,
        TauCeti.WassersteinSpace.hasFiniteMoment μ⟩)

/-- **Positive definiteness of the sliced Wasserstein-2 Gaussian RBF kernel on
`TauCeti.WassersteinSpace 2`** (`draft3.tex` line 979): for `1 < d` and `γ ≥ 0`,
`(μ₁, μ₂) ↦ exp(-γ SW_2^2(μ₁, μ₂))` is positive semidefinite on
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`. -/
theorem posSemidef_real_exp_neg_wassersteinSpace_sphericalSlicedWassersteinDist_sq
    {d : ℕ} (hd : 1 < d) {γ : ℝ} (hγ : 0 ≤ γ) :
    Matrix.PosSemidef
      (fun μ₁ μ₂ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-(γ * slicedWassersteinDist
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
          2 ((μ₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d)))
          ((μ₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d))) ^ 2))) :=
  (isConditionallyNegDef_wassersteinSpace_sphericalSlicedWassersteinDist_sq
    hd).posSemidef_real_exp_of_nonneg hγ

end SlicedWasserstein

/-! ### 7. Correlation Matrices and Graph Laplacian Space (Section 6 Scenarios 3 & 4) -/

section MatrixObjectSpaces

/-- Set of `r × r` correlation matrices: symmetric positive semidefinite matrices with unit
diagonal (Section 3 Example 2 and Section 6 Scenario 3). -/
def correlationMatrixSet (r : ℕ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  {A | A.IsSymm ∧ A.PosSemidef ∧ ∀ i : Fin r, A i i = 1}

/-- Definitional formula for `correlationMatrixSet`. -/
theorem correlationMatrixSet_def (r : ℕ) :
    correlationMatrixSet r = {A | A.IsSymm ∧ A.PosSemidef ∧ ∀ i : Fin r, A i i = 1} := by rfl

/-- Membership characterization for `correlationMatrixSet`. -/
@[simp, grind =]
theorem mem_correlationMatrixSet_iff {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} :
    A ∈ correlationMatrixSet r ↔ A.IsSymm ∧ A.PosSemidef ∧ ∀ i : Fin r, A i i = 1 :=
  Iff.rfl

/-- The identity matrix belongs to `correlationMatrixSet r`, so the set is nonempty. -/
theorem nonempty_correlationMatrixSet (r : ℕ) : (correlationMatrixSet r).Nonempty :=
  ⟨1, Matrix.isSymm_one, Matrix.PosSemidef.one, fun i ↦ by simp⟩

/-- `correlationMatrixSet r` is convex. -/
theorem convex_correlationMatrixSet (r : ℕ) : Convex ℝ (correlationMatrixSet r) := by
  intro A hA B hB a b ha hb hab
  refine ⟨(hA.1.smul a).add (hB.1.smul b), (hA.2.1.smul ha).add (hB.2.1.smul hb), fun i ↦ ?_⟩
  simp [hA.2.2 i, hB.2.2 i, hab]

/-- Helper: the set of symmetric `r × r` real matrices is closed. -/
private lemma isClosed_isSymm_matrix (r : ℕ) :
    IsClosed {A : Matrix (Fin r) (Fin r) ℝ | A.IsSymm} := by
  have heq : {A : Matrix (Fin r) (Fin r) ℝ | A.IsSymm} =
      ⋂ i : Fin r, ⋂ j : Fin r, {A : Matrix (Fin r) (Fin r) ℝ | A j i = A i j} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm, ← Matrix.ext_iff,
      Matrix.transpose_apply]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (continuous_id.matrix_elem j i) (continuous_id.matrix_elem i j)

/-- `correlationMatrixSet r` is closed in `Matrix (Fin r) (Fin r) ℝ`. -/
theorem isClosed_correlationMatrixSet (r : ℕ) : IsClosed (correlationMatrixSet r) := by
  have h1 : IsClosed {A : Matrix (Fin r) (Fin r) ℝ | A.IsSymm} := isClosed_isSymm_matrix r
  have h2 : IsClosed {A : Matrix (Fin r) (Fin r) ℝ | A.PosSemidef} := by
    have heq : {A : Matrix (Fin r) (Fin r) ℝ | A.PosSemidef} =
        {A : Matrix (Fin r) (Fin r) ℝ | A.IsSymm} ∩
          ⋂ x : Fin r → ℝ, {A : Matrix (Fin r) (Fin r) ℝ | 0 ≤ x ⬝ᵥ (A *ᵥ x)} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial, Matrix.IsSymm]
    rw [heq]
    refine h1.inter (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
    have hcont : Continuous fun A : Matrix (Fin r) (Fin r) ℝ ↦
        ∑ i : Fin r, x i * ∑ j : Fin r, A i j * x j := by
      have h1 : ∀ i : Fin r, Continuous fun A : Matrix (Fin r) (Fin r) ℝ ↦
          x i * ∑ j : Fin r, A i j * x j := fun i ↦
        continuous_const.mul <| by fun_prop
      fun_prop
    simpa only [dotProduct, Matrix.mulVec] using hcont
  have h3 : IsClosed {A : Matrix (Fin r) (Fin r) ℝ | ∀ i : Fin r, A i i = 1} := by
    have heq : {A : Matrix (Fin r) (Fin r) ℝ | ∀ i : Fin r, A i i = 1} =
        ⋂ i : Fin r, {A : Matrix (Fin r) (Fin r) ℝ | A i i = 1} := by
      ext A; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_eq (continuous_id.matrix_elem i i) continuous_const
  exact h1.inter (h2.inter h3)

/-- **Graph Laplacian space `ℒ_r`** (Section 6 Scenario 4, line 1062):
symmetric `r × r` matrices with zero row sums and off-diagonal entries in `[-W, 0]`. -/
def graphLaplacianSet (r : ℕ) (W : ℝ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  {A | A.IsSymm ∧ (∀ i : Fin r, ∑ j : Fin r, A i j = 0) ∧
    (∀ i j : Fin r, i ≠ j → -W ≤ A i j ∧ A i j ≤ 0)}

/-- Definitional formula for `graphLaplacianSet`. -/
theorem graphLaplacianSet_def (r : ℕ) (W : ℝ) :
    graphLaplacianSet r W =
      {A | A.IsSymm ∧ (∀ i : Fin r, ∑ j : Fin r, A i j = 0) ∧
        (∀ i j : Fin r, i ≠ j → -W ≤ A i j ∧ A i j ≤ 0)} := by rfl

/-- Membership characterization for `graphLaplacianSet`. -/
@[simp, grind =]
theorem mem_graphLaplacianSet_iff {r : ℕ} {W : ℝ} {A : Matrix (Fin r) (Fin r) ℝ} :
    A ∈ graphLaplacianSet r W ↔
      A.IsSymm ∧ (∀ i : Fin r, ∑ j : Fin r, A i j = 0) ∧
        (∀ i j : Fin r, i ≠ j → -W ≤ A i j ∧ A i j ≤ 0) :=
  Iff.rfl

/-- For `0 ≤ W`, the zero matrix belongs to `graphLaplacianSet r W`, so it is nonempty. -/
theorem nonempty_graphLaplacianSet (r : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (graphLaplacianSet r W).Nonempty :=
  ⟨0, Matrix.isSymm_zero, fun _ ↦ by simp,
    fun i j _ ↦ by simp only [Matrix.zero_apply]; exact ⟨by linarith, le_rfl⟩⟩

/-- The graph Laplacian space `graphLaplacianSet r W` is convex. -/
theorem convex_graphLaplacianSet (r : ℕ) (W : ℝ) : Convex ℝ (graphLaplacianSet r W) := by
  intro A hA B hB a b ha hb hab
  refine ⟨(hA.1.smul a).add (hB.1.smul b), fun i ↦ ?_, fun i j hij ↦ ⟨?_, ?_⟩⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hA.2.1 i, hB.2.1 i]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : a * (-W) ≤ a * A i j := mul_le_mul_of_nonneg_left (hA.2.2 i j hij).1 ha
    have h2 : b * (-W) ≤ b * B i j := mul_le_mul_of_nonneg_left (hB.2.2 i j hij).1 hb
    have hsum : (a + b) * (-W) ≤ a * A i j + b * B i j := by linarith
    simpa [hab] using hsum
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : a * A i j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hA.2.2 i j hij).2
    have h2 : b * B i j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hB.2.2 i j hij).2
    linarith

/-- The graph Laplacian space `graphLaplacianSet r W` is closed in `Matrix (Fin r) (Fin r) ℝ`. -/
theorem isClosed_graphLaplacianSet (r : ℕ) (W : ℝ) : IsClosed (graphLaplacianSet r W) := by
  have h1 : IsClosed {A : Matrix (Fin r) (Fin r) ℝ | A.IsSymm} := isClosed_isSymm_matrix r
  have h2 : IsClosed {A : Matrix (Fin r) (Fin r) ℝ | ∀ i : Fin r, ∑ j : Fin r, A i j = 0} := by
    have heq : {A : Matrix (Fin r) (Fin r) ℝ | ∀ i : Fin r, ∑ j : Fin r, A i j = 0} =
        ⋂ i : Fin r, {A : Matrix (Fin r) (Fin r) ℝ | ∑ j : Fin r, A i j = 0} := by
      ext A; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {A : Matrix (Fin r) (Fin r) ℝ |
      ∀ i j : Fin r, i ≠ j → -W ≤ A i j ∧ A i j ≤ 0} := by
    have heq : {A : Matrix (Fin r) (Fin r) ℝ |
        ∀ i j : Fin r, i ≠ j → -W ≤ A i j ∧ A i j ≤ 0} =
        ⋂ i : Fin r, ⋂ j : Fin r, ⋂ (_ : i ≠ j),
          ({A : Matrix (Fin r) (Fin r) ℝ | -W ≤ A i j} ∩
            {A : Matrix (Fin r) (Fin r) ℝ | A i j ≤ 0}) := by
      ext A; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      (isClosed_le continuous_const (continuous_id.matrix_elem i j)).inter
        (isClosed_le (continuous_id.matrix_elem i j) continuous_const)
  exact h1.inter (h2.inter h3)

/-- The graph Laplacian space `graphLaplacianSet r W` is compact for `0 ≤ W` (line 1063). -/
theorem isCompact_graphLaplacianSet (r : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    IsCompact (graphLaplacianSet r W) := by
  let B : ℝ := (r : ℝ) * W
  have hbox : IsCompact ((Set.Icc (-B) B).matrix : Set (Matrix (Fin r) (Fin r) ℝ)) :=
    (isCompact_Icc (a := -B) (b := B)).matrix
  refine hbox.of_isClosed_subset (isClosed_graphLaplacianSet r W) fun A hA i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hrow := hA.2.1 i
    have hdiag : A i i = -∑ k ∈ Finset.univ.erase i, A i k := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ A i k) (Finset.mem_univ i)
      linarith
    have hnonneg : 0 ≤ A i i := by
      rw [hdiag, neg_nonneg]
      exact Finset.sum_nonpos fun k hk ↦ (hA.2.2 i k (Finset.ne_of_mem_erase hk).symm).2
    have hupper : A i i ≤ B := by
      rw [hdiag]
      have hsum_ge : -((Finset.univ.erase i).card : ℝ) * W ≤ ∑ k ∈ Finset.univ.erase i, A i k := by
        calc -((Finset.univ.erase i).card : ℝ) * W
            = ∑ _k ∈ Finset.univ.erase i, (-W) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ k ∈ Finset.univ.erase i, A i k :=
              Finset.sum_le_sum fun k hk ↦ (hA.2.2 i k (Finset.ne_of_mem_erase hk).symm).1
      have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (r : ℝ) := by
        have hle : (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin r)).card :=
          Finset.card_le_card (Finset.erase_subset i Finset.univ)
        simp [Fintype.card_fin] at hle ⊢
      have hB : ((Finset.univ.erase i).card : ℝ) * W ≤ B :=
        mul_le_mul_of_nonneg_right hcard hW
      linarith
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg r) hW], hupper⟩
  · have hpos : (1 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.pos i)
    have hWB : W ≤ B := by
      dsimp only [B]
      nlinarith
    exact ⟨by linarith [(hA.2.2 i j hij).1], by linarith [(hA.2.2 i j hij).2, hW, hWB]⟩

/-- Quadratic-form identity for any matrix `A ∈ graphLaplacianSet r W`:
`xᵀ A x = (1/2) ∑ i, ∑ j, (-A i j) * (x i - x j)²`, hence `A` is positive semidefinite
(line 1063). -/
theorem posSemidef_of_mem_graphLaplacianSet {r : ℕ} {W : ℝ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A ∈ graphLaplacianSet r W) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq,
    fun x ↦ ?_⟩
  have hsym (i j : Fin r) : A j i = A i j := congrFun (congrFun hA.1.eq i) j
  have hquad : star x ⬝ᵥ (A *ᵥ x) =
      (2 : ℝ)⁻¹ * ∑ i : Fin r, ∑ j : Fin r, (-A i j) * (x i - x j) ^ 2 := by
    have hsum1 : ∑ i : Fin r, ∑ j : Fin r, A i j * x i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul, hA.2.1 i, zero_mul]
    have hsum2 : ∑ i : Fin r, ∑ j : Fin r, A i j * x j ^ 2 = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hcol : ∑ i : Fin r, A i j = 0 := by
        simpa only [hsym] using hA.2.1 j
      rw [← Finset.sum_mul, hcol, zero_mul]
    have hexpand :
        ∑ i : Fin r, ∑ j : Fin r, (-A i j) * (x i - x j) ^ 2 =
          -(∑ i : Fin r, ∑ j : Fin r, A i j * x i ^ 2) +
          2 * (∑ i : Fin r, ∑ j : Fin r, x i * (A i j * x j)) -
          (∑ i : Fin r, ∑ j : Fin r, A i j * x j ^ 2) := by
      have hterm (i j : Fin r) :
          (-A i j) * (x i - x j) ^ 2 =
            -(A i j * x i ^ 2) + 2 * (x i * (A i j * x j)) - A i j * x j ^ 2 := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    have hdot : star x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin r, ∑ j : Fin r, x i * (A i j * x j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hexpand, hsum1, hsum2, hdot]
    ring
  rw [hquad]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (neg_nonneg.mpr (hA.2.2 i j hij).2) (sq_nonneg _)

/-- Canonical Frobenius-isometric embedding of `Matrix (Fin r) (Fin r) ℝ` into
`EuclideanSpace ℝ (Fin r × Fin r)` via `WithLp.toLp 2 (Function.uncurry A)`. -/
def matrixToEuclidean (r : ℕ) :
    Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin r × Fin r) where
  toFun A := WithLp.toLp 2 (Function.uncurry A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `matrixToEuclidean`. -/
theorem matrixToEuclidean_def {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    matrixToEuclidean r A = WithLp.toLp 2 (Function.uncurry A) := by rw [matrixToEuclidean]; rfl

/-- Coordinate access for `matrixToEuclidean`. -/
@[simp, grind =]
theorem matrixToEuclidean_ofLp {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (p : Fin r × Fin r) :
    (matrixToEuclidean r A).ofLp p = A p.1 p.2 := by rfl

open scoped Matrix.Norms.Frobenius in
/-- `matrixToEuclidean r` preserves the Frobenius norm. -/
theorem norm_matrixToEuclidean (r : ℕ) (A : Matrix (Fin r) (Fin r) ℝ) :
    ‖matrixToEuclidean r A‖ = ‖A‖ := by
  have hL : ‖A‖ = (∑ i : Fin r, ∑ j : Fin r, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Matrix.frobenius_norm_def A
  have hR : ‖matrixToEuclidean r A‖ =
      (∑ p : Fin r × Fin r, ‖A p.1 p.2‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_two _).symm
  rw [hR, hL, Fintype.sum_prod_type]

open scoped Matrix.Norms.Frobenius in
/-- `matrixToEuclidean r` is an `Isometry` from the Frobenius metric to `EuclideanSpace`. -/
theorem isometry_matrixToEuclidean (r : ℕ) : Isometry (matrixToEuclidean r) :=
  Isometry.of_dist_eq fun A B ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_matrixToEuclidean]

/-- Continuity of the coordinate inverse
`EuclideanSpace ℝ (Fin r × Fin r) → Matrix (Fin r) (Fin r) ℝ`. -/
theorem continuous_matrixToEuclidean_symm (r : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin r × Fin r) ↦
      Matrix.of fun i j : Fin r ↦ v.ofLp (i, j)) := by
  refine continuous_matrix fun i j ↦ ?_
  exact (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin r × Fin r ↦ ℝ))

/-- Helper: empirical Frobenius projection onto any nonempty closed convex set of real `r × r`
matrices. -/
private lemma existsUnique_empFrechetEstimator_matrix {Ω_X : Type*} (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {r n : ℕ} {S : Set (Matrix (Fin r) (Fin r) ℝ)} (hne : S.Nonempty)
    (hclosed : IsClosed S) (hconv : Convex ℝ S) (hn : 0 < n) (X : Fin n → Ω_X)
    (Y : Fin n → S) {ε : ℝ} (hε : 0 < ε) (x : Ω_X) :
    let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin r) (n := Fin r) (α := ℝ)
    ∃! C : S,
      IsMinOn (fun y ↦ empTikhonovObjective M X Y hε x y) Set.univ C ∧
      IsMinOn (fun y : S ↦
        ‖(y : Matrix (Fin r) (Fin r) ℝ) -
          ∑ i : Fin n, empTikhonovWeights M X hε x i • (Y i : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2)
        Set.univ C := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin r) (n := Fin r) (α := ℝ)
  let ρ : S → EuclideanSpace ℝ (Fin r × Fin r) := fun y ↦ matrixToEuclidean r y.1
  have hρ : Isometry ρ := (isometry_matrixToEuclidean r).comp isometry_subtype_coe
  have hrange : Set.range ρ = matrixToEuclidean r '' S := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Subtype.exists, ρ]
    exact exists_congr fun A ↦ ⟨fun ⟨hA, h⟩ ↦ ⟨hA, h⟩, fun ⟨hA, h⟩ ↦ ⟨hA, h⟩⟩
  have hne' : (Set.range ρ).Nonempty := hrange ▸ hne.image _
  have hconv' : Convex ℝ (Set.range ρ) := hrange ▸ hconv.linear_image (matrixToEuclidean r)
  have hclosed' : IsClosed (Set.range ρ) := by
    have hpre : Set.range ρ =
        (fun v : EuclideanSpace ℝ (Fin r × Fin r) ↦
          Matrix.of fun i j : Fin r ↦ v.ofLp (i, j)) ⁻¹' S := by
      ext v
      rw [hrange]
      constructor
      · rintro ⟨A, hA, rfl⟩
        have hEq : (Matrix.of fun i j : Fin r ↦ (matrixToEuclidean r A).ofLp (i, j)) = A := by
          ext i j; rfl
        change (Matrix.of fun i j : Fin r ↦ (matrixToEuclidean r A).ofLp (i, j)) ∈ S
        rwa [hEq]
      · intro hv
        refine ⟨Matrix.of fun i j : Fin r ↦ v.ofLp (i, j), hv, ?_⟩
        ext ⟨i, j⟩; rfl
    rw [hpre]
    exact hclosed.preimage (continuous_matrixToEuclidean_symm r)
  have hnorm_eq (y : S) :
      ‖ρ y - ∑ i : Fin n, empTikhonovWeights M X hε x i • ρ (Y i)‖ ^ 2 =
        ‖(y : Matrix (Fin r) (Fin r) ℝ) -
          ∑ i : Fin n, empTikhonovWeights M X hε x i • (Y i : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2 := by
    have hlin : ρ y - ∑ i : Fin n, empTikhonovWeights M X hε x i • ρ (Y i) =
        matrixToEuclidean r ((y : Matrix (Fin r) (Fin r) ℝ) -
          ∑ i : Fin n, empTikhonovWeights M X hε x i • (Y i : Matrix (Fin r) (Fin r) ℝ)) := by
      simp only [ρ, map_sub, map_sum, map_smul]
    have hdist := (isometry_matrixToEuclidean r).dist_eq
      ((y : Matrix (Fin r) (Fin r) ℝ) -
        ∑ i : Fin n, empTikhonovWeights M X hε x i • (Y i : Matrix (Fin r) (Fin r) ℝ)) 0
    simp only [dist_zero_right, map_zero] at hdist
    rw [hlin, hdist]
  obtain ⟨C, hC, huniq⟩ := existsUnique_empFrechetEstimator_of_isometry M hρ hne' hclosed' hconv'
    hn X Y hε x
  refine ⟨C, ⟨hC.1, ?_⟩, fun C' hC' ↦ huniq C' ⟨hC'.1, ?_⟩⟩
  · simpa only [hnorm_eq] using hC.2
  · simpa only [← hnorm_eq] using hC'.2

open scoped Matrix.Norms.Frobenius in
/-- **Section 6 Scenario 3 (Correlation Matrices under Frobenius Metric)**:
for `0 < n` and `0 < ε`, the empirical Tikhonov Fréchet objective over `correlationMatrixSet r`
admits a unique global minimizer, coinciding with the Frobenius orthogonal projection of
`∑ i, w_i(x) • Y_i` onto `correlationMatrixSet r`. -/
theorem existsUnique_empFrechetEstimator_correlation {Ω_X : Type*} (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {r n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X)
    (Y : Fin n → correlationMatrixSet r) {ε : ℝ} (hε : 0 < ε) (x : Ω_X) :
    ∃! C : correlationMatrixSet r,
      IsMinOn (fun y ↦ empTikhonovObjective M X Y hε x y) Set.univ C ∧
      IsMinOn (fun y : correlationMatrixSet r ↦
        ‖(y : Matrix (Fin r) (Fin r) ℝ) -
          ∑ i : Fin n, empTikhonovWeights M X hε x i • (Y i : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2)
        Set.univ C :=
  existsUnique_empFrechetEstimator_matrix M (nonempty_correlationMatrixSet r)
    (isClosed_correlationMatrixSet r) (convex_correlationMatrixSet r) hn X Y hε x

open scoped Matrix.Norms.Frobenius in
/-- **Section 6 Scenario 4 (Graph Laplacians under Frobenius Metric)**:
for `0 ≤ W`, `0 < n`, and `0 < ε`, the empirical Tikhonov Fréchet objective over
`graphLaplacianSet r W` admits a unique global minimizer, coinciding with the Frobenius orthogonal
projection of `∑ i, w_i(x) • Y_i` onto `graphLaplacianSet r W`. -/
theorem existsUnique_empFrechetEstimator_graphLaplacian {Ω_X : Type*} (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {r n : ℕ} {W : ℝ} (hW : 0 ≤ W) (hn : 0 < n) (X : Fin n → Ω_X)
    (Y : Fin n → graphLaplacianSet r W) {ε : ℝ} (hε : 0 < ε) (x : Ω_X) :
    ∃! L : graphLaplacianSet r W,
      IsMinOn (fun y ↦ empTikhonovObjective M X Y hε x y) Set.univ L ∧
      IsMinOn (fun y : graphLaplacianSet r W ↦
        ‖(y : Matrix (Fin r) (Fin r) ℝ) -
          ∑ i : Fin n, empTikhonovWeights M X hε x i • (Y i : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2)
        Set.univ L :=
  existsUnique_empFrechetEstimator_matrix M (nonempty_graphLaplacianSet r hW)
    (isClosed_graphLaplacianSet r W) (convex_graphLaplacianSet r W) hn X Y hε x

end MatrixObjectSpaces

/-! ### 8. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Concrete nontrivial witness on a scalar linear-kernel RKHS over `ℝ` with `n = 2` sample points
`X = (-1, 1)` and regularization `ε = 1`: the centered Gram matrix equals `[[1, -1], [-1, 1]]`,
the empirical Tikhonov weights at `x = 1` are `(1/4, 3/4)` (summing to `1`), and for responses
`Y = (0, 2)` the empirical Tikhonov objective evaluates at `y = 1` to `1`. -/
theorem exists_empTikhonov_finTwo_witness :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M ℝ ℝ),
      let X : Fin 2 → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 1
      let Y : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 2
      centeredGramMatrix M X 0 0 = 1 ∧
      centeredGramMatrix M X 0 1 = -1 ∧
      empTikhonovWeights M X zero_lt_one 1 0 = 1 / 4 ∧
      empTikhonovWeights M X zero_lt_one 1 1 = 3 / 4 ∧
      empTikhonovObjective M X Y zero_lt_one 1 1 = 1 := by
  let k : Matrix ℝ ℝ ℝ := Matrix.of fun a b ↦ a * b
  have hk_psd : k.PosSemidef :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := id) fun a b ↦ by
      simp [k, RCLike.inner_apply, mul_comm]
  let K : Matrix ℝ ℝ (ℝ →L[ℝ] ℝ) := TauCeti.positiveDefiniteKernelOperator k
  have hK : K.PosSemidef := TauCeti.posSemidef_positiveDefiniteKernelOperator hk_psd
  let : Fact K.PosSemidef := ⟨hK⟩
  let M := RKHS.OfKernel K
  have hMker : ∀ a b : ℝ, RKHS.kernel M a b 1 = a * b := fun a b ↦ by
    change (RKHS.kernel (RKHS.OfKernel K) a b) 1 = a * b
    rw [RKHS.OfKernel.kernel_ofKernel]
    simpa [K, k] using TauCeti.positiveDefiniteKernelOperator_apply k a b (1 : ℝ)
  let X : Fin 2 → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 1
  let Y : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 2
  have hneg : RKHS.kerFun M (-1) 1 + RKHS.kerFun M 1 1 = 0 := by
    have hsq : ‖RKHS.kerFun M (-1) 1 + RKHS.kerFun M 1 1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, RKHS.norm_sq_kerFun_one, RKHS.norm_sq_kerFun_one,
        RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, hMker, hMker, hMker]
      norm_num
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hmean_zero : empFeatureMean M X = 0 := by
    rw [empFeatureMean_def, Fin.sum_univ_two]
    simp only [X, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hneg, smul_zero]
  have hfeat (i : Fin 2) : empCenteredFeature M X i = RKHS.kerFun M (X i) 1 := by
    rw [empCenteredFeature_def, hmean_zero, sub_zero]
  have hG00 : centeredGramMatrix M X 0 0 = 1 := by
    rw [centeredGramMatrix_apply_eq_inner, hfeat, RKHS.inner_kerFun_one_real, RKHS.kerFun_apply,
      hMker]
    simp [X]
  have hG01 : centeredGramMatrix M X 0 1 = -1 := by
    rw [centeredGramMatrix_apply_eq_inner, hfeat, hfeat, RKHS.inner_kerFun_one_real,
      RKHS.kerFun_apply, hMker]
    simp [X]
  have hG10 : centeredGramMatrix M X 1 0 = -1 := by
    have hsym := congrFun (congrFun (centeredGramMatrix_isSymm M X).eq 0) 1
    simpa [Matrix.transpose_apply, hG01] using hsym
  have hG11 : centeredGramMatrix M X 1 1 = 1 := by
    rw [centeredGramMatrix_apply_eq_inner, hfeat, RKHS.inner_kerFun_one_real, RKHS.kerFun_apply,
      hMker]
    simp [X]
  have hR_apply (i : Fin 2) :
      (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) zero_lt_one)
        ((4 : ℝ)⁻¹ • empCenteredFeature M X i) = (2 : ℝ)⁻¹ • empCenteredFeature M X i := by
    have hneg_feat : empCenteredFeature M X 0 + empCenteredFeature M X 1 = 0 := by
      simpa [Fin.sum_univ_two] using sum_empCenteredFeature M two_pos X
    have hf1 : empCenteredFeature M X 1 = -empCenteredFeature M X 0 :=
      eq_neg_of_add_eq_zero_right hneg_feat
    have hi00 : ⟪empCenteredFeature M X 0, empCenteredFeature M X 0⟫_ℝ = 1 := by
      rw [← centeredGramMatrix_apply_eq_inner, hG00]
    have hi01 : ⟪empCenteredFeature M X 0, empCenteredFeature M X 1⟫_ℝ = -1 := by
      rw [← centeredGramMatrix_apply_eq_inner, hG01]
    have hi10 : ⟪empCenteredFeature M X 1, empCenteredFeature M X 0⟫_ℝ = -1 := by
      rw [← centeredGramMatrix_apply_eq_inner, hG10]
    have hi11 : ⟪empCenteredFeature M X 1, empCenteredFeature M X 1⟫_ℝ = 1 := by
      rw [← centeredGramMatrix_apply_eq_inner, hG11]
    fin_cases i
    · change (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) zero_lt_one)
        ((4 : ℝ)⁻¹ • empCenteredFeature M X 0) = (2 : ℝ)⁻¹ • empCenteredFeature M X 0
      rw [ContinuousLinearMap.posAddSmulEquiv_apply, empCenteredCovOp_apply, Fin.sum_univ_two,
        one_smul, real_inner_smul_right, real_inner_smul_right, hi00, hi10, hf1]
      norm_num; module
    · change (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) zero_lt_one)
        ((4 : ℝ)⁻¹ • empCenteredFeature M X 1) = (2 : ℝ)⁻¹ • empCenteredFeature M X 1
      rw [ContinuousLinearMap.posAddSmulEquiv_apply, empCenteredCovOp_apply, Fin.sum_univ_two,
        one_smul, real_inner_smul_right, real_inner_smul_right, hi01, hi11, hf1]
      norm_num; module
  have hR_symm (i : Fin 2) :
      (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) zero_lt_one).symm
        ((2 : ℝ)⁻¹ • empCenteredFeature M X i) = (4 : ℝ)⁻¹ • empCenteredFeature M X i := by
    rw [← hR_apply i, ContinuousLinearEquiv.symm_apply_apply]
  have hw_eval (i : Fin 2) : empTikhonovWeights M X zero_lt_one 1 i =
      (2 : ℝ)⁻¹ + (4 : ℝ)⁻¹ * (1 * X i) := by
    rw [empTikhonovWeights_def, hmean_zero, sub_zero]
    have h2 : ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2, hR_symm i, real_inner_smul_right, hfeat, RKHS.inner_kerFun_one_real,
      RKHS.kerFun_apply, hMker]
    ring
  have hw0 : empTikhonovWeights M X zero_lt_one 1 0 = 1 / 4 := by
    rw [hw_eval 0]; simp [X]; norm_num
  have hw1 : empTikhonovWeights M X zero_lt_one 1 1 = 3 / 4 := by
    rw [hw_eval 1]; simp [X]; norm_num
  have hobj : empTikhonovObjective M X Y zero_lt_one 1 1 = 1 := by
    rw [empTikhonovObjective_eq_sum_weights, Fin.sum_univ_two, hw0, hw1]
    simp only [Y, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Real.dist_eq]
    norm_num
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    hG00, hG01, hw0, hw1, hobj⟩

/-- Positive witness for `graphLaplacianSet 2 1`: the 2-vertex complete graph Laplacian
`[[1, -1], [-1, 1]]` lies in `graphLaplacianSet 2 1` (and is positive semidefinite). -/
theorem mem_graphLaplacianSet_finTwo_witness :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1) ∈ graphLaplacianSet 2 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Negative witness for `graphLaplacianSet 2 1`: the `2 × 2` identity matrix does not lie in
`graphLaplacianSet 2 1` because its row sums are `1 ≠ 0`. -/
theorem notMem_graphLaplacianSet_finTwo_witness :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ graphLaplacianSet 2 1 := by
  intro h
  have hrow := h.2.1 0
  simp [Fin.sum_univ_two] at hrow

end Witnesses

end Papers.arxiv_2310_07817
