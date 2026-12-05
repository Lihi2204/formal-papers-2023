module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Piero Colli
   Franzone, "A subgradient method with constant step-size for $\ell_1$-composite optimization",
   arXiv:2302.12105, https://arxiv.org/abs/2302.12105v2, DOI:
   https://doi.org/10.1007/s40574-023-00389-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2302_12105.Defs

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Preliminary Results for $\ell_1$-Composite Constant-Step Subgradient Optimization

This module formalizes the convex-analytic and smooth-composite preliminary theory for constant
step-size subgradient methods on $\ell_1$-penalized composite objectives:

1. **Minimal-norm subgradient operator**: metric projection of `0` onto the closed convex Hilbert
   subdifferential `Optimization.hilbertSubdiff f x`, together with subdifferential nonemptiness,
   compactness, and unique norm / squared-norm minimization for finite-dimensional convex functions.
2. **Nonsmooth Polyak–Łojasiewicz inequality**: quadratic subgradient lower bound for strongly
   convex functions, subdifferential quadratic-tilt shift rule, global suboptimality upper bounds
   `f x - f xstar ≤ 1 / (2 * μ) * ‖y‖ ^ 2` and
   `f x - f xstar ≤ 1 / (2 * μ) * ‖minNormSubgrad f x‖ ^ 2`, and unique global minimizer existence.
3. **Composite $\ell_1$ objective and closed-form minimal-norm subgradient**: convexity, strong
   convexity, and continuity of `l1Composite g γ x = g x + Optimization.weightedL1 γ x`, exact
   Moreau–Rockafellar subdifferential formula in standard basis coordinates, coordinate
   subdifferentials `coordSubdiff`, and explicit soft-thresholding coordinate formula for
   `minNormSubgrad (l1Composite g γ) x`.
4. **Coordinate sign partition and directional decrease**: disjointness and exhaustion of the sign
   partition `(posCoords x, negCoords x, zeroCoords x)` of `Fin n`, the smooth quadratic upper
   bound under Lipschitz gradient, and the composite directional quadratic upper bound under
   `IsAdmissibleDecreaseDir`.

## Main declarations

- `Papers.arxiv_2302_12105.minNormSubgrad_eq_hilbertProjection`,
  `Papers.arxiv_2302_12105.minNormSubgrad_of_eq_empty`,
  `Papers.arxiv_2302_12105.hilbertSubdiff_nonempty_of_convexOn`,
  `Papers.arxiv_2302_12105.isCompact_hilbertSubdiff_of_convexOn`,
  `Papers.arxiv_2302_12105.minNormSubgrad_mem_hilbertSubdiff`,
  `Papers.arxiv_2302_12105.norm_minNormSubgrad_le`,
  `Papers.arxiv_2302_12105.norm_minNormSubgrad_sq_le`,
  `Papers.arxiv_2302_12105.eq_minNormSubgrad_iff`,
  `Papers.arxiv_2302_12105.existsUnique_minNormSubgrad`,
  `Papers.arxiv_2302_12105.existsUnique_minNormSubgrad_sq`.
- `Papers.arxiv_2302_12105.add_inner_add_half_norm_sq_le_of_mem_hilbertSubdiff`,
  `Papers.arxiv_2302_12105.hilbertSubdiff_sub_half_norm_sq`,
  `Papers.arxiv_2302_12105.sub_le_div_two_mul_norm_sq_of_mem_hilbertSubdiff`,
  `Papers.arxiv_2302_12105.sub_le_div_two_mul_norm_minNormSubgrad_sq`,
  `Papers.arxiv_2302_12105.existsUnique_isMinOn_and_nonSmoothPL`.
- `Papers.arxiv_2302_12105.convexOn_l1Composite`,
  `Papers.arxiv_2302_12105.strongConvexOn_l1Composite`,
  `Papers.arxiv_2302_12105.continuous_l1Composite`,
  `Papers.arxiv_2302_12105.gradient_apply_eq_fderiv_single`,
  `Papers.arxiv_2302_12105.gradient_apply_eq_deriv_single`,
  `Papers.arxiv_2302_12105.hilbertSubdiff_eq_singleton_gradient`,
  `Papers.arxiv_2302_12105.mem_hilbertSubdiff_l1Composite_iff`,
  `Papers.arxiv_2302_12105.hilbertSubdiff_l1Composite_eq`,
  `Papers.arxiv_2302_12105.coordSubdiff_eq_image_inner_single`,
  `Papers.arxiv_2302_12105.coordSubdiff_l1Composite_of_ne_zero`,
  `Papers.arxiv_2302_12105.coordSubdiff_l1Composite_of_eq_zero`,
  `Papers.arxiv_2302_12105.minNormSubgrad_l1Composite_apply`,
  `Papers.arxiv_2302_12105.minNormSubgrad_l1Composite_of_ne_zero`,
  `Papers.arxiv_2302_12105.minNormSubgrad_l1Composite_of_eq_zero`.
- `Papers.arxiv_2302_12105.disjoint_posCoords_negCoords`,
  `Papers.arxiv_2302_12105.disjoint_posCoords_zeroCoords`,
  `Papers.arxiv_2302_12105.disjoint_negCoords_zeroCoords`,
  `Papers.arxiv_2302_12105.posCoords_union_negCoords_union_zeroCoords`,
  `Papers.arxiv_2302_12105.smooth_add_le_of_lipschitzWith_gradient`,
  `Papers.arxiv_2302_12105.inner_gradient_add_weightedL1_sub_eq_inner_minNormSubgrad`,
  `Papers.arxiv_2302_12105.l1Composite_add_le_of_isAdmissibleDecreaseDir`,
  `Papers.arxiv_2302_12105.l1Composite_direction_decrease`.

## Source correspondence

Anchored to `sub_arxiv_2.tex` (`arXiv:2302.12105v2`, Section 1
, lines 134–383):

- ,  (lines 145–160):
  `Papers.arxiv_2302_12105.minNormSubgrad` and its projection, compactness, and unique
  norm-minimization theorems (`Papers.arxiv_2302_12105.existsUnique_minNormSubgrad`,
  `Papers.arxiv_2302_12105.existsUnique_minNormSubgrad_sq`).
- , , ,
   (lines 165–211):
  `Papers.arxiv_2302_12105.add_inner_add_half_norm_sq_le_of_mem_hilbertSubdiff`,
  `Papers.arxiv_2302_12105.hilbertSubdiff_sub_half_norm_sq`,
  `Papers.arxiv_2302_12105.sub_le_div_two_mul_norm_sq_of_mem_hilbertSubdiff`,
  `Papers.arxiv_2302_12105.sub_le_div_two_mul_norm_minNormSubgrad_sq`,
  `Papers.arxiv_2302_12105.existsUnique_isMinOn_and_nonSmoothPL`.
- , , ,
   (lines 213–247): `Papers.arxiv_2302_12105.l1Composite`,
  `Papers.arxiv_2302_12105.hilbertSubdiff_l1Composite_eq`,
  `Papers.arxiv_2302_12105.coordSubdiff`,
  `Papers.arxiv_2302_12105.coordSubdiff_l1Composite_of_ne_zero`,
  `Papers.arxiv_2302_12105.coordSubdiff_l1Composite_of_eq_zero`,
  `Papers.arxiv_2302_12105.minNormSubgrad_l1Composite_apply`.
- ,  (lines 252–261):
  `Papers.arxiv_2302_12105.posCoords`, `Papers.arxiv_2302_12105.negCoords`,
  `Papers.arxiv_2302_12105.zeroCoords`,
  `Papers.arxiv_2302_12105.posCoords_union_negCoords_union_zeroCoords`.
- , , ,
  ,  (lines 265–382):
  `Papers.arxiv_2302_12105.smooth_add_le_of_lipschitzWith_gradient`,
  `Papers.arxiv_2302_12105.IsAdmissibleDecreaseDir`,
  `Papers.arxiv_2302_12105.inner_gradient_add_weightedL1_sub_eq_inner_minNormSubgrad`,
  `Papers.arxiv_2302_12105.l1Composite_add_le_of_isAdmissibleDecreaseDir`,
  `Papers.arxiv_2302_12105.l1Composite_direction_decrease`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_12105

open Filter Set PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Pointwise Topology

/-! ### 1. Minimal-norm subgradient operator -/

section MinNormSubgradComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `Optimization.hilbertSubdiff f x` is nonempty, `minNormSubgrad f x` coincides with the
Hilbert metric projection of `0` onto `Optimization.hilbertSubdiff f x`. -/
theorem minNormSubgrad_eq_hilbertProjection {f : E → ℝ} {x : E}
    (h : (Optimization.hilbertSubdiff f x).Nonempty) :
    minNormSubgrad f x =
      GameTheory.hilbertProjection (Optimization.hilbertSubdiff f x) h
        (Optimization.isClosed_hilbertSubdiff f x).isComplete
        (Optimization.convex_hilbertSubdiff f x) 0 := by
  rw [minNormSubgrad_def]; exact dite_eq_left h

/-- When `Optimization.hilbertSubdiff f x` is empty, `minNormSubgrad f x` evaluates to `0`. -/
theorem minNormSubgrad_of_eq_empty {f : E → ℝ} {x : E}
    (h : Optimization.hilbertSubdiff f x = ∅) : minNormSubgrad f x = 0 := by
  rw [minNormSubgrad_def, dite_eq_right]; rwa [Set.not_nonempty_iff_eq_empty]

private lemma norm_sq_add_sub_le_of_nonempty {f : E → ℝ} {x y : E}
    (hne : (Optimization.hilbertSubdiff f x).Nonempty)
    (hy : y ∈ Optimization.hilbertSubdiff f x) :
    ‖minNormSubgrad f x‖ ^ 2 + ‖y - minNormSubgrad f x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set p := minNormSubgrad f x
  have hp_eq := minNormSubgrad_eq_hilbertProjection hne
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne
    (Optimization.isClosed_hilbertSubdiff f x).isComplete
    (Optimization.convex_hilbertSubdiff f x) 0 hy
  rw [← hp_eq, zero_sub, inner_neg_left] at hvi
  have hpyth : ‖y‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
    calc ‖y‖ ^ 2 = ‖p + (y - p)‖ ^ 2 := by rw [add_sub_cancel]
      _ = ‖p‖ ^ 2 + 2 * ⟪p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := norm_add_sq_real p (y - p)
  linarith

end MinNormSubgradComplete

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  simpa only [Set.mem_univ, ↓reduceIte] using
    (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set E)) (u := f)).mp hf

section MinNormSubgradFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every real-valued function convex on `Set.univ` over a finite-dimensional real inner product
space has a nonempty Hilbert subdifferential at every point. -/
theorem hilbertSubdiff_nonempty_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (Optimization.hilbertSubdiff f x).Nonempty := by
  rw [Optimization.hilbertSubdiff_def]
  refine TauCeti.nonempty_subdifferential_of_mem_interior
    (convex_epigraph_coe_of_convexOn hf) (fun z ↦ EReal.coe_ne_bot (f z)) ?_
  simp

/-- For a real-valued function convex on `Set.univ` over a finite-dimensional real inner product
space, the Hilbert subdifferential at every point is compact. -/
theorem isCompact_hilbertSubdiff_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    IsCompact (Optimization.hilbertSubdiff f x) := by
  rw [Optimization.hilbertSubdiff_def, ← TauCeti.subgradientImage_singleton]
  refine TauCeti.isCompact_subgradientImage (convex_epigraph_coe_of_convexOn hf)
    (fun z ↦ EReal.coe_ne_bot (f z)) isCompact_singleton ?_
  simp

/-- For `f : E → ℝ` convex on `Set.univ` in finite dimensions, `minNormSubgrad f x` belongs to
`Optimization.hilbertSubdiff f x`. -/
theorem minNormSubgrad_mem_hilbertSubdiff {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    minNormSubgrad f x ∈ Optimization.hilbertSubdiff f x := by
  have hne := hilbertSubdiff_nonempty_of_convexOn hf x
  rw [minNormSubgrad_eq_hilbertProjection hne]
  exact GameTheory.hilbertProjection_mem _ hne _ _ 0

/-- Every subgradient `y ∈ Optimization.hilbertSubdiff f x` of a finite-dimensional convex function
`f : E → ℝ` has squared norm at least `‖minNormSubgrad f x‖ ^ 2`. -/
theorem norm_minNormSubgrad_sq_le {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E)
    {y : E} (hy : y ∈ Optimization.hilbertSubdiff f x) :
    ‖minNormSubgrad f x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  linarith [norm_sq_add_sub_le_of_nonempty (hilbertSubdiff_nonempty_of_convexOn hf x) hy,
    sq_nonneg ‖y - minNormSubgrad f x‖]

/-- Every subgradient `y ∈ Optimization.hilbertSubdiff f x` of a finite-dimensional convex function
`f : E → ℝ` has norm at least `‖minNormSubgrad f x‖`. -/
theorem norm_minNormSubgrad_le {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E)
    {y : E} (hy : y ∈ Optimization.hilbertSubdiff f x) :
    ‖minNormSubgrad f x‖ ≤ ‖y‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_minNormSubgrad_sq_le hf x hy)

/-- Characterization of `minNormSubgrad f x` as the unique norm-minimizing element of
`Optimization.hilbertSubdiff f x` for convex `f : E → ℝ` in finite dimensions. -/
theorem eq_minNormSubgrad_iff {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x p : E} :
    p = minNormSubgrad f x ↔
      p ∈ Optimization.hilbertSubdiff f x ∧
        ∀ y ∈ Optimization.hilbertSubdiff f x, ‖p‖ ≤ ‖y‖ := by
  refine ⟨fun h ↦ h ▸ ⟨minNormSubgrad_mem_hilbertSubdiff hf x,
      fun _ hy ↦ norm_minNormSubgrad_le hf x hy⟩, fun ⟨hp, hmin⟩ ↦ ?_⟩
  have hpyth := norm_sq_add_sub_le_of_nonempty (hilbertSubdiff_nonempty_of_convexOn hf x) hp
  have hp_le := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (hmin _ (minNormSubgrad_mem_hilbertSubdiff hf x))
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))

/-- Existence and uniqueness of the minimal-norm subgradient in `Optimization.hilbertSubdiff f x`
for convex `f : E → ℝ` in finite dimensions. -/
theorem existsUnique_minNormSubgrad {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    ∃! p : E, p ∈ Optimization.hilbertSubdiff f x ∧
      ∀ y ∈ Optimization.hilbertSubdiff f x, ‖p‖ ≤ ‖y‖ :=
  ⟨minNormSubgrad f x,
    ⟨minNormSubgrad_mem_hilbertSubdiff hf x, fun _ hy ↦ norm_minNormSubgrad_le hf x hy⟩,
    fun _ hp ↦ (eq_minNormSubgrad_iff hf).mpr hp⟩

/-- Equivalent quadratic-programming characterization of `minNormSubgrad f x` as the unique element
of `Optimization.hilbertSubdiff f x` minimizing `‖y‖ ^ 2`. -/
theorem existsUnique_minNormSubgrad_sq {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    ∃! p : E, p ∈ Optimization.hilbertSubdiff f x ∧
      ∀ y ∈ Optimization.hilbertSubdiff f x, ‖p‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  refine ⟨minNormSubgrad f x,
    ⟨minNormSubgrad_mem_hilbertSubdiff hf x, fun _ hy ↦ norm_minNormSubgrad_sq_le hf x hy⟩,
    fun p ⟨hp, hmin⟩ ↦ ?_⟩
  have hpyth := norm_sq_add_sub_le_of_nonempty (hilbertSubdiff_nonempty_of_convexOn hf x) hp
  have hp_le := hmin _ (minNormSubgrad_mem_hilbertSubdiff hf x)
  have hzero : ‖p - minNormSubgrad f x‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))

end MinNormSubgradFiniteDimensional

/-! ### 2. Nonsmooth Polyak–Łojasiewicz inequality -/

section NonSmoothPLGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic subgradient lower bound for a `μ`-strongly convex function `f : E → ℝ`: every
`y ∈ Optimization.hilbertSubdiff f x` satisfies
`f x + ⟪y, z - x⟫_ℝ + μ / 2 * ‖z - x‖ ^ 2 ≤ f z` for all `z : E`. -/
theorem add_inner_add_half_norm_sq_le_of_mem_hilbertSubdiff {f : E → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) {x y : E} (hy : y ∈ Optimization.hilbertSubdiff f x)
    (z : E) :
    f x + ⟪y, z - x⟫_ℝ + μ / 2 * ‖z - x‖ ^ 2 ≤ f z := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f x + ⟪y, z - x⟫_ℝ + (1 - t) * (μ / 2 * ‖z - x‖ ^ 2) ≤ f z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hf.2 (mem_univ x) (mem_univ z) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hseg : (1 - t) • x + t • z - x = t • (z - x) := by module
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hy ((1 - t) • x + t • z)
    rw [hseg, inner_smul_right] at hsub
    simp only [smul_eq_mul, norm_sub_rev x z] at hconv
    have hmul : t * (f x + ⟪y, z - x⟫_ℝ + (1 - t) * (μ / 2 * ‖z - x‖ ^ 2)) ≤ t * f z := by
      nlinarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ f x + ⟪y, z - x⟫_ℝ + (1 - t) * (μ / 2 * ‖z - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 (f x + ⟪y, z - x⟫_ℝ + (1 - 0) * (μ / 2 * ‖z - x‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- Subdifferential shift rule under quadratic deflation: for `0 ≤ μ` and `f : E → ℝ` `μ`-strongly
convex on `Set.univ`, the subdifferential of `z ↦ f z - μ / 2 * ‖z - xstar‖ ^ 2` at `x` equals
`Optimization.hilbertSubdiff f x - {μ • (x - xstar)}`. -/
theorem hilbertSubdiff_sub_half_norm_sq {f : E → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn Set.univ μ f) (x xstar : E) :
    Optimization.hilbertSubdiff (fun z ↦ f z - μ / 2 * ‖z - xstar‖ ^ 2) x =
      Optimization.hilbertSubdiff f x - {μ • (x - xstar)} := by
  have hquad : ∀ z : E, ‖z - xstar‖ ^ 2 - ‖x - xstar‖ ^ 2 =
      2 * ⟪x - xstar, z - x⟫_ℝ + ‖z - x‖ ^ 2 := fun z ↦ by
    have h := norm_add_sq_real (x - xstar) (z - x)
    rw [show (x - xstar) + (z - x) = z - xstar by abel] at h
    linarith
  ext p
  simp only [Set.mem_sub, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hp
    refine ⟨p + μ • (x - xstar), Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ ?_,
      add_sub_cancel_right _ _⟩
    have hpz := Optimization.mem_hilbertSubdiff_iff.mp hp z
    have hq := hquad z
    have hnn : 0 ≤ μ / 2 * ‖z - x‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    rw [inner_add_left, real_inner_smul_left]; nlinarith
  · rintro ⟨y, hy, rfl⟩
    refine Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ ?_
    have hyz := add_inner_add_half_norm_sq_le_of_mem_hilbertSubdiff hf hy z
    have hq := hquad z
    rw [inner_sub_left, real_inner_smul_left]; nlinarith

/-- Nonsmooth Polyak–Łojasiewicz inequality for arbitrary subgradients: if `0 < μ`, `f : E → ℝ` is
`μ`-strongly convex on `Set.univ`, and `y ∈ Optimization.hilbertSubdiff f x`, then for every
`xstar : E`, `f x - f xstar ≤ 1 / (2 * μ) * ‖y‖ ^ 2`. -/
theorem sub_le_div_two_mul_norm_sq_of_mem_hilbertSubdiff {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) {x y : E} (hy : y ∈ Optimization.hilbertSubdiff f x)
    (xstar : E) :
    f x - f xstar ≤ 1 / (2 * μ) * ‖y‖ ^ 2 := by
  have hlow := add_inner_add_half_norm_sq_le_of_mem_hilbertSubdiff hf hy xstar
  have hsq : 0 ≤ ‖y + μ • (xstar - x)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ.le,
    mul_pow] at hsq
  have hdiv : 0 ≤ (‖y‖ ^ 2 + 2 * (μ * ⟪y, xstar - x⟫_ℝ) + μ ^ 2 * ‖xstar - x‖ ^ 2) / (2 * μ) :=
    div_nonneg hsq (by positivity)
  have hident :
      (‖y‖ ^ 2 + 2 * (μ * ⟪y, xstar - x⟫_ℝ) + μ ^ 2 * ‖xstar - x‖ ^ 2) / (2 * μ) =
        1 / (2 * μ) * ‖y‖ ^ 2 + ⟪y, xstar - x⟫_ℝ + μ / 2 * ‖xstar - x‖ ^ 2 := by
    field_simp [hμ.ne']
  linarith

end NonSmoothPLGeneral

section NonSmoothPLFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nonsmooth Polyak–Łojasiewicz inequality in terms of the minimal-norm subgradient: for `0 < μ`
and `f : E → ℝ` `μ`-strongly convex on `Set.univ` over a finite-dimensional real inner product
space, `f x - f xstar ≤ 1 / (2 * μ) * ‖minNormSubgrad f x‖ ^ 2` for every `x xstar : E`. -/
theorem sub_le_div_two_mul_norm_minNormSubgrad_sq {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) (x xstar : E) :
    f x - f xstar ≤ 1 / (2 * μ) * ‖minNormSubgrad f x‖ ^ 2 := by
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf.mono hμ.le)
  exact sub_le_div_two_mul_norm_sq_of_mem_hilbertSubdiff hμ hf
    (minNormSubgrad_mem_hilbertSubdiff hconv x) xstar

/-- Full nonsmooth Polyak–Łojasiewicz theorem in finite dimensions: a `μ`-strongly convex function
`f : E → ℝ` (`0 < μ`) admits a unique global minimizer `xstar`, at which both subgradient and
minimal-norm subgradient Polyak–Łojasiewicz bounds hold globally. -/
theorem existsUnique_isMinOn_and_nonSmoothPL {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) :
    ∃! xstar : E, IsMinOn f Set.univ xstar ∧
      (∀ x y, y ∈ Optimization.hilbertSubdiff f x →
        f x - f xstar ≤ 1 / (2 * μ) * ‖y‖ ^ 2) ∧
      (∀ x, f x - f xstar ≤ 1 / (2 * μ) * ‖minNormSubgrad f x‖ ^ 2) := by
  obtain ⟨xstar, hxstar_min, hxstar_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hf
  refine ⟨xstar,
    ⟨hxstar_min,
      fun x y hy ↦ sub_le_div_two_mul_norm_sq_of_mem_hilbertSubdiff hμ hf hy xstar,
      fun x ↦ sub_le_div_two_mul_norm_minNormSubgrad_sq hμ hf x xstar⟩,
    fun z hz ↦ hxstar_uniq z hz.1⟩

end NonSmoothPLFiniteDimensional

/-! ### 3. Composite $\ell_1$ objective, subdifferential, and closed-form $\partial^- f$ -/

section SmoothSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a convex, globally differentiable function `g : E → ℝ` on a complete real inner product
space, the Hilbert subdifferential at every `x : E` is the singleton `{gradient g x}`. -/
theorem hilbertSubdiff_eq_singleton_gradient {g : E → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_diff : Differentiable ℝ g) (x : E) :
    Optimization.hilbertSubdiff g x = {gradient g x} := by
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · intro hp
    set v : E := p - gradient g x
    have hfd : HasFDerivAt g (innerSL ℝ (gradient g x)) x :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg_diff x).hasGradientAt
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hderiv : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) ⟪gradient g x, v⟫_ℝ 0 := by
      have hf0 : HasFDerivAt g (innerSL ℝ (gradient g x)) (x + (0 : ℝ) • v) := by
        simpa using hfd
      simpa [Function.comp_def, innerSL_apply_apply] using
        (hf0.comp (0 : ℝ) hpath.hasFDerivAt).hasDerivAt
    have hslope_lim := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ⟪p, v⟫_ℝ ≤ slope (fun s : ℝ ↦ g (x + s • v)) 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hsub := Optimization.mem_hilbertSubdiff_iff.mp hp (x + t • v)
      rw [add_sub_cancel_left, inner_smul_right] at hsub
      rw [slope_def_field, sub_zero, zero_smul, add_zero]
      exact (le_div_iff₀ (Set.mem_Ioi.mp ht)).mpr (by linarith)
    have hle : ⟪p, v⟫_ℝ ≤ ⟪gradient g x, v⟫_ℝ := ge_of_tendsto hslope_lim hslope_ge
    have hv_sq : ‖v‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪p - gradient g x, v⟫_ℝ ≤ 0
      rw [inner_sub_left]
      linarith
    exact sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_sq (sq_nonneg _))))
  · rintro rfl
    refine Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ ?_
    exact hg_conv.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg_diff x).hasGradientAt) z

end SmoothSubdiff

section L1Composite

variable {n : ℕ}

/-- For convex `g` and `0 ≤ γ`, `l1Composite g γ` is convex on `Set.univ`. -/
theorem convexOn_l1Composite {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (l1Composite g γ) :=
  hg.add (Optimization.convexOn_weightedL1 hγ)

/-- For `μ`-strongly convex `g` and `0 ≤ γ`, `l1Composite g γ` is `μ`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_l1Composite {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ γ : ℝ}
    (hg : StrongConvexOn Set.univ μ g) (hγ : 0 ≤ γ) :
    StrongConvexOn Set.univ μ (l1Composite g γ) := by
  rw [strongConvexOn_iff_convex]
  convert (strongConvexOn_iff_convex.mp hg).add (Optimization.convexOn_weightedL1 hγ) using 1
  ext x; simp only [l1Composite_def, Pi.add_apply]; ring

/-- For continuous `g`, `l1Composite g γ` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_l1Composite {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (γ : ℝ) :
    Continuous (l1Composite g γ) :=
  hg.add (Optimization.continuous_weightedL1 γ)

/-- The `i`-th coordinate of `gradient g x` equals the Fréchet derivative of `g` at `x` applied to
the `i`-th standard basis vector `EuclideanSpace.single i 1`. -/
theorem gradient_apply_eq_fderiv_single {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  have hfd : HasFDerivAt g (innerSL ℝ (gradient g x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hg.hasGradientAt
  rw [hfd.fderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-- The `i`-th coordinate of `gradient g x` equals the directional derivative of `g` at `x` along
`EuclideanSpace.single i 1`. -/
theorem gradient_apply_eq_deriv_single {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    gradient g x i = deriv (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i 1)) 0 := by
  rw [gradient_apply_eq_fderiv_single hg i]
  have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hg.hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i 1))
      (fderiv ℝ g x (EuclideanSpace.single i 1)) 0 := by
    simpa [Function.comp_def] using (hfd.comp (0 : ℝ) hpath.hasFDerivAt).hasDerivAt
  exact hcomp.deriv.symm

private lemma hilbertSubdiff_l1Composite_add_eq {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hilbertSubdiff (l1Composite g γ) x =
      {gradient g x} + Optimization.hilbertSubdiff (Optimization.weightedL1 γ) x := by
  let x₀ : EuclideanSpace ℝ (Fin n) := 0
  have hcoe : (fun z : EuclideanSpace ℝ (Fin n) ↦ (l1Composite g γ z : EReal)) =
      (fun z ↦ (g z : EReal)) + (fun z ↦ (Optimization.weightedL1 γ z : EReal)) := by
    ext z; rw [Pi.add_apply, l1Composite_def, EReal.coe_add]
  have hf_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (g p.1 : EReal) ≤ p.2} :=
    convex_epigraph_coe_of_convexOn hg_conv
  have hg_epi : Convex ℝ
      {q : EuclideanSpace ℝ (Fin n) × ℝ | (Optimization.weightedL1 γ q.1 : EReal) ≤ q.2} :=
    Optimization.convex_epigraph_weightedL1_ereal hγ
  have hqual : ∃ z₀ : EuclideanSpace ℝ (Fin n),
      (g z₀ : EReal) ≠ ⊤ ∧ (Optimization.weightedL1 γ z₀ : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (Optimization.weightedL1 γ w : EReal) ≤ M := by
    refine ⟨x₀, EReal.coe_ne_top _, EReal.coe_ne_top _, 1, ?_⟩
    have hcont := (Optimization.continuous_weightedL1 γ).continuousAt (x := x₀)
    have hlt : Optimization.weightedL1 γ x₀ < 1 := by simp [x₀]
    exact (hcont.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ hw ↦
      EReal.coe_le_coe_iff.mpr hw.le
  rw [Optimization.hilbertSubdiff_def, hcoe,
    TauCeti.subdifferential_innerₗ_add_eq hf_epi hg_epi
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x,
    ← Optimization.hilbertSubdiff_def, ← Optimization.hilbertSubdiff_def,
    hilbertSubdiff_eq_singleton_gradient hg_conv hg_diff x]

/-- Coordinatewise characterization of the Hilbert subdifferential of `l1Composite g γ` at `x`:
for convex differentiable `g` and `0 ≤ γ`, `y ∈ Optimization.hilbertSubdiff (l1Composite g γ) x`
if and only if `y i = gradient g x i + γ * Real.sign (x i)` wherever `x i ≠ 0` and
`|y i - gradient g x i| ≤ γ` wherever `x i = 0`. -/
theorem mem_hilbertSubdiff_l1Composite_iff {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ Optimization.hilbertSubdiff (l1Composite g γ) x ↔
      (∀ i : Fin n, x i ≠ 0 → y i = gradient g x i + γ * Real.sign (x i)) ∧
        (∀ i : Fin n, x i = 0 → |y i - gradient g x i| ≤ γ) := by
  rw [hilbertSubdiff_l1Composite_add_eq hg_conv hg_diff hγ x, Set.singleton_add]
  have hmem : y ∈ (gradient g x + ·) '' Optimization.hilbertSubdiff (Optimization.weightedL1 γ) x ↔
      y - gradient g x ∈ Optimization.hilbertSubdiff (Optimization.weightedL1 γ) x := by
    refine ⟨?_, fun hξ ↦ ⟨y - gradient g x, hξ, add_sub_cancel _ _⟩⟩
    rintro ⟨ξ, hξ, rfl⟩; simpa using hξ
  rw [hmem, Optimization.hilbertSubdiff_def,
    Optimization.mem_subdifferential_weightedL1_iff hγ x (y - gradient g x)]
  constructor
  · rintro ⟨habs, hpos, hneg⟩
    refine ⟨fun i hxi ↦ ?_, fun i _ ↦ by simpa using habs i⟩
    rcases lt_or_gt_of_ne hxi with hlt | hgt
    · have hi : y i - gradient g x i = -γ := by simpa using hneg i hlt
      rw [Real.sign_of_neg hlt]; linarith
    · have hi : y i - gradient g x i = γ := by simpa using hpos i hgt
      rw [Real.sign_of_pos hgt]; linarith
  · rintro ⟨hne, hzero⟩
    refine ⟨fun i ↦ ?_, fun i hpos ↦ ?_, fun i hneg ↦ ?_⟩
    · by_cases hxi : x i = 0
      · simpa using hzero i hxi
      · have hi := hne i hxi
        have hdiff : (y - gradient g x) i = γ * Real.sign (x i) := by
          change y i - gradient g x i = γ * Real.sign (x i); linarith
        rw [hdiff, abs_mul, abs_of_nonneg hγ]
        rcases Real.sign_apply_eq_of_ne_zero (x i) hxi with hs | hs <;> simp [hs]
    · have hi := hne i hpos.ne'
      rw [Real.sign_of_pos hpos] at hi; change y i - gradient g x i = γ; linarith
    · have hi := hne i hneg.ne
      rw [Real.sign_of_neg hneg] at hi; change y i - gradient g x i = -γ; linarith

private lemma sum_smul_single_apply (ν : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, ν j • EuclideanSpace.single j (1 : ℝ)) i = ν i := by
  simp [Pi.single_apply]

private lemma exists_mem_Icc_mul_eq_iff {γ r : ℝ} (hγ : 0 ≤ γ) :
    (∃ ν ∈ Set.Icc (-1 : ℝ) 1, r = γ * ν) ↔ |r| ≤ γ := by
  constructor
  · rintro ⟨ν, ⟨hlo, hhi⟩, rfl⟩
    rw [abs_mul, abs_of_nonneg hγ]
    have hν : |ν| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
    nlinarith
  · intro hr
    rcases hγ.eq_or_lt with rfl | hγ_pos
    · have hr0 : r = 0 := abs_nonpos_iff.mp hr
      exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [hr0]⟩
    · refine ⟨r / γ, ?_, (mul_div_cancel₀ r hγ_pos.ne').symm⟩
      rw [Set.mem_Icc, div_le_iff₀ hγ_pos, le_div_iff₀ hγ_pos]
      have hbounds := abs_le.mp hr
      exact ⟨by linarith, by linarith⟩

/-- Standard-basis expansion of the Hilbert subdifferential of `l1Composite g γ` at `x`: for convex
differentiable `g` and `0 ≤ γ`,
`Optimization.hilbertSubdiff (l1Composite g γ) x` consists of all vectors
`gradient g x + γ • ∑ i, ν i • EuclideanSpace.single i 1` with `ν i = Real.sign (x i)` when
`x i ≠ 0` and `ν i ∈ [-1, 1]` when `x i = 0`. -/
theorem hilbertSubdiff_l1Composite_eq {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hilbertSubdiff (l1Composite g γ) x =
      {y | ∃ ν : Fin n → ℝ,
        (∀ i, x i ≠ 0 → ν i = Real.sign (x i)) ∧
        (∀ i, x i = 0 → ν i ∈ Set.Icc (-1 : ℝ) 1) ∧
        y = gradient g x + γ • ∑ i : Fin n, ν i • EuclideanSpace.single i (1 : ℝ)} := by
  ext y
  rw [mem_hilbertSubdiff_l1Composite_iff hg_conv hg_diff hγ, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne, hzero⟩
    classical
    have hex : ∀ i : Fin n, ∃ c : ℝ,
        (x i ≠ 0 → c = Real.sign (x i)) ∧
        (x i = 0 → c ∈ Set.Icc (-1 : ℝ) 1) ∧
        y i = gradient g x i + γ * c := fun i ↦ by
      by_cases hxi : x i = 0
      · obtain ⟨c, hcIcc, hceq⟩ := (exists_mem_Icc_mul_eq_iff hγ).mpr (hzero i hxi)
        exact ⟨c, fun h ↦ absurd hxi h, fun _ ↦ hcIcc, by linarith⟩
      · exact ⟨Real.sign (x i), fun _ ↦ rfl, fun h ↦ absurd h hxi, hne i hxi⟩
    choose ν hν_ne hν_zero hν_eq using hex
    refine ⟨ν, hν_ne, hν_zero, ?_⟩
    ext i
    simp [sum_smul_single_apply, hν_eq i]
  · rintro ⟨ν, hν_ne, hν_zero, rfl⟩
    refine ⟨fun i hxi ↦ ?_, fun i hxi ↦ ?_⟩
    · simp [sum_smul_single_apply, hν_ne i hxi]
    · have hcoord : (gradient g x + γ • ∑ j : Fin n, ν j • EuclideanSpace.single j (1 : ℝ)) i -
          gradient g x i = γ * ν i := by
        simp [sum_smul_single_apply]
      rw [hcoord]
      exact (exists_mem_Icc_mul_eq_iff hγ).mp ⟨ν i, hν_zero i hxi, rfl⟩

/-- Equivalence of `coordSubdiff f i x` with the image of `Optimization.hilbertSubdiff f x` under
inner product with the standard basis vector `EuclideanSpace.single i 1`. -/
theorem coordSubdiff_eq_image_inner_single (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordSubdiff f i x =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ) ''
        Optimization.hilbertSubdiff f x := by
  rw [coordSubdiff_def]; exact Set.image_congr fun y _ ↦ by simp [EuclideanSpace.inner_single_left]

/-- At any active coordinate `x i ≠ 0`, `coordSubdiff (l1Composite g γ) i x` is the singleton
`{gradient g x i + γ * Real.sign (x i)}`. -/
theorem coordSubdiff_l1Composite_of_ne_zero {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hxi : x i ≠ 0) :
    coordSubdiff (l1Composite g γ) i x = {gradient g x i + γ * Real.sign (x i)} := by
  ext r; rw [mem_coordSubdiff_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hy, hr⟩ ↦ hr ▸
    ((mem_hilbertSubdiff_l1Composite_iff hg_conv hg_diff hγ).mp hy).1 i hxi, ?_⟩
  rintro rfl; classical
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
    if x j ≠ 0 then gradient g x j + γ * Real.sign (x j) else gradient g x j
  refine ⟨y, (mem_hilbertSubdiff_l1Composite_iff hg_conv hg_diff hγ).mpr ⟨?_, ?_⟩, by simp [y, hxi]⟩
  · intro j hxj; simp [y, hxj]
  · intro j hxj; simp [y, hxj, hγ]

/-- At any zero coordinate `x i = 0`, `coordSubdiff (l1Composite g γ) i x` equals
`{gradient g x i + γ * ν | ν ∈ Set.Icc (-1) 1}`. -/
theorem coordSubdiff_l1Composite_of_eq_zero {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hxi : x i = 0) :
    coordSubdiff (l1Composite g γ) i x =
      (fun ν : ℝ ↦ gradient g x i + γ * ν) '' Set.Icc (-1 : ℝ) 1 := by
  ext r; rw [mem_coordSubdiff_iff, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨ν, hν, hreq⟩ := (exists_mem_Icc_mul_eq_iff hγ).mpr
      (((mem_hilbertSubdiff_l1Composite_iff hg_conv hg_diff hγ).mp hy).2 i hxi)
    exact ⟨ν, hν, by linarith⟩
  · rintro ⟨ν, hν, rfl⟩; classical
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
      if j = i then gradient g x i + γ * ν
      else if x j ≠ 0 then gradient g x j + γ * Real.sign (x j) else gradient g x j
    refine ⟨y, (mem_hilbertSubdiff_l1Composite_iff hg_conv hg_diff hγ).mpr ⟨?_, ?_⟩, by simp [y]⟩
    · intro j hxj; simp [y, show j ≠ i from fun h ↦ hxj (h ▸ hxi), hxj]
    · intro j hxj
      by_cases hji : j = i
      · subst hji; rw [show y j - gradient g x j = γ * ν by simp [y]]
        exact (exists_mem_Icc_mul_eq_iff hγ).mp ⟨ν, hν, rfl⟩
      · simp [y, hji, hxj, hγ]

private lemma scalar_shrink_sub_abs_le {d γ : ℝ} (hγ : 0 ≤ γ) :
    |Real.sign d * max (|d| - γ) 0 - d| ≤ γ := by
  rcases le_or_gt |d| γ with hle | hgt
  · simpa [max_eq_right (by linarith : |d| - γ ≤ 0)] using hle
  · rw [max_eq_left (by linarith : 0 ≤ |d| - γ)]
    rcases lt_or_gt_of_ne (abs_pos.mp (hγ.trans_lt hgt)) with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg,
        show (-1 : ℝ) * (-d - γ) - d = γ by ring, abs_of_nonneg hγ]
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos,
        show (1 : ℝ) * (d - γ) - d = -γ by ring, abs_neg, abs_of_nonneg hγ]

private lemma scalar_shrink_sq_le_of_abs_sub_le {d γ r : ℝ} (hr : |r - d| ≤ γ) :
    (Real.sign d * max (|d| - γ) 0) ^ 2 ≤ r ^ 2 := by
  rcases le_or_gt (|d| - γ) 0 with hle | hgt
  · rw [max_eq_right hle, mul_zero, zero_pow two_ne_zero]; exact sq_nonneg r
  · have hγ_nonneg : 0 ≤ γ := (abs_nonneg (r - d)).trans hr
    rw [max_eq_left hgt.le]
    have hbounds := abs_le.mp hr
    rcases lt_or_gt_of_ne (abs_pos.mp (by linarith : 0 < |d|)) with hneg | hpos
    · have habs : |d| = -d := abs_of_neg hneg
      rw [Real.sign_of_neg hneg, habs, show (-1 : ℝ) * (-d - γ) = d + γ by ring]
      nlinarith
    · have habs : |d| = d := abs_of_pos hpos
      rw [Real.sign_of_pos hpos, habs, one_mul]
      nlinarith

/-- Explicit coordinate formula for `minNormSubgrad (l1Composite g γ) x`: at `x i ≠ 0` it equals
`gradient g x i + γ * Real.sign (x i)`, and at `x i = 0` it equals the soft-thresholded value
`Real.sign (gradient g x i) * max (|gradient g x i| - γ) 0`. -/
theorem minNormSubgrad_l1Composite_apply {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minNormSubgrad (l1Composite g γ) x i =
      if x i ≠ 0 then gradient g x i + γ * Real.sign (x i)
      else Real.sign (gradient g x i) * max (|gradient g x i| - γ) 0 := by
  classical
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
    if x j ≠ 0 then gradient g x j + γ * Real.sign (x j)
    else Real.sign (gradient g x j) * max (|gradient g x j| - γ) 0
  have hw_mem : w ∈ Optimization.hilbertSubdiff (l1Composite g γ) x := by
    refine (mem_hilbertSubdiff_l1Composite_iff hg_conv hg_diff hγ).mpr ⟨?_, ?_⟩
    · intro j hxj; simp [w, hxj]
    · intro j hxj; simpa [w, hxj] using scalar_shrink_sub_abs_le hγ
  have hw_min : ∀ y ∈ Optimization.hilbertSubdiff (l1Composite g γ) x, ‖w‖ ≤ ‖y‖ := by
    intro y hy
    obtain ⟨hne, hzero⟩ := (mem_hilbertSubdiff_l1Composite_iff hg_conv hg_diff hγ).mp hy
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hxj : x j = 0
    · simpa [w, hxj] using scalar_shrink_sq_le_of_abs_sub_le (hzero j hxj)
    · have hyj := hne j hxj; simp [w, hxj, hyj]
  have hw_eq : w = minNormSubgrad (l1Composite g γ) x :=
    (eq_minNormSubgrad_iff (convexOn_l1Composite hg_conv hγ)).mpr ⟨hw_mem, hw_min⟩
  simpa [w] using (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hw_eq).symm

/-- Active-coordinate formula for `minNormSubgrad (l1Composite g γ) x i` when `x i ≠ 0`. -/
theorem minNormSubgrad_l1Composite_of_ne_zero {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hxi : x i ≠ 0) :
    minNormSubgrad (l1Composite g γ) x i = gradient g x i + γ * Real.sign (x i) := by
  rw [minNormSubgrad_l1Composite_apply hg_conv hg_diff hγ x i, ite_eq_left hxi]

/-- Zero-coordinate soft-thresholding formula for `minNormSubgrad (l1Composite g γ) x i` when
`x i = 0`. -/
theorem minNormSubgrad_l1Composite_of_eq_zero {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hxi : x i = 0) :
    minNormSubgrad (l1Composite g γ) x i =
      Real.sign (gradient g x i) * max (|gradient g x i| - γ) 0 := by
  rw [minNormSubgrad_l1Composite_apply hg_conv hg_diff hγ x i, ite_eq_right (not_not.mpr hxi)]

end L1Composite

/-! ### 4. Coordinate sign partition and directional decrease -/

section SignPartition

variable {n : ℕ}

/-- `posCoords x` and `negCoords x` are disjoint. -/
theorem disjoint_posCoords_negCoords (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (posCoords x) (negCoords x) :=
  Finset.disjoint_left.mpr fun _ hpos hneg ↦
    (lt_asymm (mem_posCoords_iff.mp hpos) (mem_negCoords_iff.mp hneg)).elim

/-- `posCoords x` and `zeroCoords x` are disjoint. -/
theorem disjoint_posCoords_zeroCoords (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (posCoords x) (zeroCoords x) :=
  Finset.disjoint_left.mpr fun _ hpos hzero ↦
    (mem_posCoords_iff.mp hpos).ne' (mem_zeroCoords_iff.mp hzero)

/-- `negCoords x` and `zeroCoords x` are disjoint. -/
theorem disjoint_negCoords_zeroCoords (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (negCoords x) (zeroCoords x) :=
  Finset.disjoint_left.mpr fun _ hneg hzero ↦
    (mem_negCoords_iff.mp hneg).ne (mem_zeroCoords_iff.mp hzero)

/-- The sign sets `posCoords x`, `negCoords x`, and `zeroCoords x` exhaust `Finset.univ`. -/
theorem posCoords_union_negCoords_union_zeroCoords (x : EuclideanSpace ℝ (Fin n)) :
    posCoords x ∪ negCoords x ∪ zeroCoords x = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_posCoords_iff, mem_negCoords_iff, mem_zeroCoords_iff,
    Finset.mem_univ, iff_true]
  rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
  · exact Or.inl (Or.inr hneg)
  · exact Or.inr hzero
  · exact Or.inl (Or.inl hpos)

end SignPartition

section SmoothDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Quadratic upper bound for any globally differentiable function `φ : E → ℝ` whose gradient is
`L`-Lipschitz (`0 ≤ L`): `φ (x + v) ≤ φ x + ⟪gradient φ x, v⟫_ℝ + 1 / 2 * L * ‖v‖ ^ 2`. -/
theorem smooth_add_le_of_lipschitzWith_gradient {φ : E → ℝ} {L : ℝ}
    (hφ : Differentiable ℝ φ) (hL : 0 ≤ L) (hlip : LipschitzWith L.toNNReal (gradient φ))
    (x v : E) :
    φ (x + v) ≤ φ x + ⟪gradient φ x, v⟫_ℝ + 1 / 2 * L * ‖v‖ ^ 2 := by
  have hsmooth : TauCeti.HasLipschitzGrad L φ (gradient φ) := by
    refine ⟨hL, fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hφ z).hasGradientAt,
      fun z w ↦ ?_⟩
    have hd := hlip.dist_le_mul z w
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hd
  have hbound := hsmooth.apply_le_add_inner_add_div_norm_sq x (x + v)
  rw [add_sub_cancel_left] at hbound
  linarith

end SmoothDescent

section DirectionalDecrease

variable {n : ℕ}

private lemma scalar_shrink_eq_add_of_neg {d γ : ℝ}
    (h : Real.sign d * max (|d| - γ) 0 < 0) :
    Real.sign d * max (|d| - γ) 0 = d + γ := by
  have hmax_pos : 0 < max (|d| - γ) 0 := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (le_max_right _ _), mul_zero] at h; exact lt_irrefl 0 h
  have hgt : 0 < |d| - γ := by
    by_contra hle; push Not at hle; rw [max_eq_right hle] at hmax_pos; exact lt_irrefl 0 hmax_pos
  have hd_neg : d < 0 := by
    rcases lt_trichotomy d 0 with hneg | rfl | hpos
    · exact hneg
    · simp at h
    · rw [Real.sign_of_pos hpos, one_mul] at h; exact absurd h (not_lt_of_gt hmax_pos)
  rw [Real.sign_of_neg hd_neg, max_eq_left hgt.le, abs_of_neg hd_neg]; ring

private lemma scalar_shrink_eq_sub_of_pos {d γ : ℝ}
    (h : 0 < Real.sign d * max (|d| - γ) 0) :
    Real.sign d * max (|d| - γ) 0 = d - γ := by
  have hneg : Real.sign (-d) * max (|-d| - γ) 0 < 0 := by
    rw [Real.sign_neg, abs_neg]; linarith
  have heq := scalar_shrink_eq_add_of_neg hneg
  rw [Real.sign_neg, abs_neg] at heq; linarith

/-- Along any admissible displacement `v`, the directional slope of `g` plus the exact $\ell_1$
increment `Optimization.weightedL1 γ (x + v) - Optimization.weightedL1 γ x` equals the inner
product `⟪minNormSubgrad (l1Composite g γ) x, v⟫_ℝ`. -/
theorem inner_gradient_add_weightedL1_sub_eq_inner_minNormSubgrad
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    {x v : EuclideanSpace ℝ (Fin n)}
    (hv : IsAdmissibleDecreaseDir (l1Composite g γ) x v) :
    ⟪gradient g x, v⟫_ℝ + (Optimization.weightedL1 γ (x + v) - Optimization.weightedL1 γ x) =
      ⟪minNormSubgrad (l1Composite g γ) x, v⟫_ℝ := by
  obtain ⟨hv_pos, hv_neg, hv_zero_eq, hv_zero_lt, hv_zero_gt⟩ := hv
  rw [PiLp.inner_apply, PiLp.inner_apply, Optimization.weightedL1_def, Optimization.weightedL1_def,
    ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_add, Pi.add_apply]
  rcases lt_trichotomy (x i) 0 with hxi_neg | hxi_zero | hxi_pos
  · have hm := minNormSubgrad_l1Composite_of_ne_zero hg_conv hg_diff hγ hxi_neg.ne
    rw [Real.sign_of_neg hxi_neg] at hm
    rw [hm, abs_of_nonpos (hv_neg i (mem_negCoords_iff.mpr hxi_neg)), abs_of_neg hxi_neg]; ring
  · have hmem : i ∈ zeroCoords x := mem_zeroCoords_iff.mpr hxi_zero
    have hm0 := minNormSubgrad_l1Composite_of_eq_zero hg_conv hg_diff hγ hxi_zero
    rw [hxi_zero, zero_add, abs_zero, sub_zero]
    rcases lt_trichotomy (v i) 0 with hvi_neg | hvi_zero | hvi_pos
    · have hm_pos : 0 < minNormSubgrad (l1Composite g γ) x i := by
        rcases lt_trichotomy (minNormSubgrad (l1Composite g γ) x i) 0 with hlt | heq | hgt
        · exact absurd (hv_zero_lt i hmem hlt) (not_le_of_gt hvi_neg)
        · exact absurd (hv_zero_eq i hmem heq) hvi_neg.ne
        · exact hgt
      have hm_eq : minNormSubgrad (l1Composite g γ) x i = gradient g x i - γ := by
        rw [hm0] at hm_pos ⊢; exact scalar_shrink_eq_sub_of_pos hm_pos
      rw [hm_eq, abs_of_neg hvi_neg]; ring
    · simp [hvi_zero]
    · have hm_neg : minNormSubgrad (l1Composite g γ) x i < 0 := by
        rcases lt_trichotomy (minNormSubgrad (l1Composite g γ) x i) 0 with hlt | heq | hgt
        · exact hlt
        · exact absurd (hv_zero_eq i hmem heq) hvi_pos.ne'
        · exact absurd (hv_zero_gt i hmem hgt) (not_le_of_gt hvi_pos)
      have hm_eq : minNormSubgrad (l1Composite g γ) x i = gradient g x i + γ := by
        rw [hm0] at hm_neg ⊢; exact scalar_shrink_eq_add_of_neg hm_neg
      rw [hm_eq, abs_of_pos hvi_pos]; ring
  · have hm := minNormSubgrad_l1Composite_of_ne_zero hg_conv hg_diff hγ hxi_pos.ne'
    rw [Real.sign_of_pos hxi_pos] at hm
    rw [hm, abs_of_nonneg (hv_pos i (mem_posCoords_iff.mpr hxi_pos)), abs_of_pos hxi_pos]; ring

/-- Directional quadratic decrease estimate for `l1Composite g γ` under `IsAdmissibleDecreaseDir`:
if `g` is convex and differentiable with `L`-Lipschitz gradient (`0 ≤ L`) and `0 ≤ γ`, then every
admissible displacement `v` at `x` satisfies
`l1Composite g γ (x + v) ≤ l1Composite g γ x + ⟪minNormSubgrad (l1Composite g γ) x, v⟫_ℝ +
1 / 2 * L * ‖v‖ ^ 2`. -/
theorem l1Composite_add_le_of_isAdmissibleDecreaseDir
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    {x v : EuclideanSpace ℝ (Fin n)}
    (hv : IsAdmissibleDecreaseDir (l1Composite g γ) x v) :
    l1Composite g γ (x + v) ≤
      l1Composite g γ x + ⟪minNormSubgrad (l1Composite g γ) x, v⟫_ℝ + 1 / 2 * L * ‖v‖ ^ 2 := by
  have hg_step := smooth_add_le_of_lipschitzWith_gradient hg_diff hL hg_lip x v
  have hl1_step := inner_gradient_add_weightedL1_sub_eq_inner_minNormSubgrad
    hg_conv hg_diff hγ hv
  rw [l1Composite_def, l1Composite_def]; linarith

/-- Unfolded statement of the composite directional quadratic decrease estimate under $C^1$
regularity (`ContDiff ℝ 1 g`), positive weight `0 < γ`, positive Lipschitz constant `0 < L`, and
the five explicit coordinate admissibility conditions on `v`. -/
theorem l1Composite_direction_decrease
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_c1 : ContDiff ℝ 1 g)
    (hγ : 0 < γ) (hL : 0 < L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    {x v : EuclideanSpace ℝ (Fin n)}
    (hv_pos : ∀ i ∈ posCoords x, 0 ≤ x i + v i)
    (hv_neg : ∀ i ∈ negCoords x, x i + v i ≤ 0)
    (hv_zero_eq : ∀ i ∈ zeroCoords x, minNormSubgrad (l1Composite g γ) x i = 0 → v i = 0)
    (hv_zero_lt : ∀ i ∈ zeroCoords x, minNormSubgrad (l1Composite g γ) x i < 0 → 0 ≤ v i)
    (hv_zero_gt : ∀ i ∈ zeroCoords x, 0 < minNormSubgrad (l1Composite g γ) x i → v i ≤ 0) :
    l1Composite g γ (x + v) ≤
      l1Composite g γ x + ⟪minNormSubgrad (l1Composite g γ) x, v⟫_ℝ + 1 / 2 * L * ‖v‖ ^ 2 :=
  l1Composite_add_le_of_isAdmissibleDecreaseDir hg_conv hg_c1.differentiable_one hγ.le hL.le hg_lip
    ⟨hv_pos, hv_neg, hv_zero_eq, hv_zero_lt, hv_zero_gt⟩

end DirectionalDecrease

end Papers.arxiv_2302_12105
