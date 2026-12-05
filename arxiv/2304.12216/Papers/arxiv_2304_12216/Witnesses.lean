module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Chor, Milad Sefidgaran, and
   Abdellatif Zaidi, "More Communication Does Not Result in Smaller Generalization Error in
   Federated Learning", arXiv:2304.12216 (v1), https://arxiv.org/abs/2304.12216. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_12216.Defs
public import Papers.arxiv_2304_12216.LeaveOneOut
public import Papers.arxiv_2304_12216.TwoRoundsAndOneShot
public import Papers.arxiv_2304_12216.MultiRounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ordinary Least Squares Loss, Non-Degenerate 2D Witness, and Communication Rounds Comparison

This module formalizes:

1. **Quadratic Ordinary Least Squares (OLS) regression loss**: the scalar
   quadratic potential `olsPotential1D y = y ^ 2` (`C^1` and strictly convex on `ℝ`), the OLS loss
   `olsLoss (x, y) w = (⟪w, x⟫_ℝ - y) ^ 2` represented as the scalar Bregman divergence of
   `olsPotential1D` between `⟪w, x⟫_ℝ` and `y`, its gradient `2 * (⟪w, x⟫_ℝ - y) • x`, and its
   `(2 * B ^ 2)`-Lipschitz gradient bound when `‖x‖ ≤ B`.
2. **Non-degenerate 2D intended-domain joint-satisfiability witness**: the symmetric 2D Rademacher
   cross probability distribution `rademacher2D` supported equally on `{±e₀, ±e₁}` in
   `EuclideanSpace ℝ (Fin 2)` together with the quadratic Bregman loss `halfNormSqLoss2D`,
   `K = 2` clients, `R = 2` communication rounds, `τ = 2` local steps, constant step size
   `η ≡ 1 / 2`, and distinct non-zero initial client weights `w₀ = ![e₀, e₁]`, verifying all
   structural and Bochner integrability hypotheses of `th_multi_rounds_euclidean` simultaneously
   and instantiating the generalization upper bound.
3. **Communication rounds comparison (`R = 1` vs. `R = 2`)**: proof
   that the cross-round coupling term in `th_multi_rounds` vanishes when `R = 1` and is strictly
   positive (`> 0`) on the non-degenerate 2D `R = 2` instance.

## Main declarations

- **OLS regression loss**: `Papers.arxiv_2304_12216.olsPotential1D`,
  `Papers.arxiv_2304_12216.olsPotential1D_def`,
  `Papers.arxiv_2304_12216.olsPotential1D_apply`,
  `Papers.arxiv_2304_12216.contDiff_olsPotential1D`,
  `Papers.arxiv_2304_12216.strictConvexOn_olsPotential1D`,
  `Papers.arxiv_2304_12216.olsLoss`, `Papers.arxiv_2304_12216.olsLoss_def`,
  `Papers.arxiv_2304_12216.olsLoss_apply`,
  `Papers.arxiv_2304_12216.olsLoss_eq_bregmanDivergence`,
  `Papers.arxiv_2304_12216.hasGradientAt_olsLoss`,
  `Papers.arxiv_2304_12216.gradient_olsLoss`,
  `Papers.arxiv_2304_12216.olsLoss_gradient_lipschitz`.
- **2D Bregman setup and Rademacher cross measure**: `Papers.arxiv_2304_12216.unitVec2D0`,
  `Papers.arxiv_2304_12216.unitVec2D1`, `Papers.arxiv_2304_12216.halfNormSq2D`,
  `Papers.arxiv_2304_12216.halfNormSqLoss2D`,
  `Papers.arxiv_2304_12216.isBregmanLoss_halfNormSq2D`,
  `Papers.arxiv_2304_12216.isLSmoothGradient_halfNormSq2D`,
  `Papers.arxiv_2304_12216.rademacher2D`,
  `Papers.arxiv_2304_12216.isProbabilityMeasure_rademacher2D`,
  `Papers.arxiv_2304_12216.integral_rademacher2D_id`.
- **2D joint satisfiability and rounds comparison**: `Papers.arxiv_2304_12216.eta2D`,
  `Papers.arxiv_2304_12216.wInit2D`,
  `Papers.arxiv_2304_12216.joint_satisfiability_th_multi_rounds_2d`,
  `Papers.arxiv_2304_12216.multiRound_coupling_sum_oneShot_eq_zero`,
  `Papers.arxiv_2304_12216.multiRound_coupling_sum_twoRounds_pos`.

## Source correspondence

- `main.tex` (`arXiv:2304.12216v1`):
  - Section II-B:
    `joint_satisfiability_th_multi_rounds_2d`.
  - Section II-C:
    `multiRound_coupling_sum_oneShot_eq_zero`, `multiRound_coupling_sum_twoRounds_pos`.
  - Section III: `olsPotential1D`, `strictConvexOn_olsPotential1D`,
    `contDiff_olsPotential1D`, `olsLoss`, `olsLoss_eq_bregmanDivergence`, `hasGradientAt_olsLoss`,
    `gradient_olsLoss`, `olsLoss_gradient_lipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2304_12216

/-! ### Quadratic Ordinary Least Squares (OLS) regression loss -/

section OlsRegression

/-- One-dimensional quadratic potential `y ↦ y ^ 2` generating the ordinary least squares
regression loss as a scalar Bregman divergence. -/
noncomputable def olsPotential1D (y : ℝ) : ℝ := y ^ 2

/-- Definitional unfolding of `olsPotential1D`. -/
theorem olsPotential1D_def (y : ℝ) : olsPotential1D y = y ^ 2 := rfl

/-- Pointwise evaluation of `olsPotential1D`. -/
@[simp, grind =]
theorem olsPotential1D_apply (y : ℝ) : olsPotential1D y = y ^ 2 := rfl

/-- The scalar quadratic potential `olsPotential1D` is continuously differentiable (`C^1`) on
`ℝ`. -/
theorem contDiff_olsPotential1D : ContDiff ℝ 1 olsPotential1D := contDiff_id.pow 2

/-- Pointwise scalar derivative of `olsPotential1D` at `y : ℝ`. -/
theorem hasDerivAt_olsPotential1D (y : ℝ) : HasDerivAt olsPotential1D (2 * y) y := by
  have h : 2 * y = ((2 : ℕ) : ℝ) * y ^ (2 - 1) := by norm_num
  rw [h]
  exact hasDerivAt_pow 2 y

/-- The scalar Bregman divergence generated by `olsPotential1D` equals `(x - y) ^ 2`. -/
theorem bregmanDivergence_olsPotential1D (x y : ℝ) :
    bregmanDivergence olsPotential1D x y = (x - y) ^ 2 := by
  rw [(hasDerivAt_olsPotential1D y).hasFDerivAt.bregmanDivergence_eq x]
  simp only [olsPotential1D_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- The scalar quadratic potential `olsPotential1D` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_olsPotential1D : StrictConvexOn ℝ Set.univ olsPotential1D := by
  have hdiff : Differentiable ℝ olsPotential1D := contDiff_olsPotential1D.differentiable one_ne_zero
  rw [strictConvexOn_univ_iff_bregmanDivergence_pos hdiff]
  intro x y hxy
  rw [bregmanDivergence_olsPotential1D]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)

/-- Quadratic ordinary least squares (OLS) regression loss `(⟪w, z.1⟫_ℝ - z.2) ^ 2` for
feature-label sample `z : EuclideanSpace ℝ (Fin d) × ℝ` and parameter vector
`w : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def olsLoss {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟪w, z.1⟫_ℝ - z.2) ^ 2

/-- Definitional unfolding of `olsLoss`. -/
theorem olsLoss_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    olsLoss z w = (⟪w, z.1⟫_ℝ - z.2) ^ 2 := rfl

/-- Pointwise evaluation of `olsLoss`. -/
@[simp, grind =]
theorem olsLoss_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    olsLoss z w = (⟪w, z.1⟫_ℝ - z.2) ^ 2 := rfl

/-- Characterization of `olsLoss` as the scalar Bregman divergence generated by `olsPotential1D`
between linear prediction `⟪w, z.1⟫_ℝ` and scalar response `z.2`. -/
theorem olsLoss_eq_bregmanDivergence {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    olsLoss z w = bregmanDivergence olsPotential1D ⟪w, z.1⟫_ℝ z.2 := by
  rw [olsLoss_apply, bregmanDivergence_olsPotential1D]

/-- Pointwise Hilbert-space gradient of `olsLoss z` at `w : EuclideanSpace ℝ (Fin d)`. -/
theorem hasGradientAt_olsLoss {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (olsLoss z) ((2 * (⟪w, z.1⟫_ℝ - z.2)) • z.1) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin :
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z.1⟫_ℝ - z.2) (innerSL ℝ z.1) w := by
    have heq :
        (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z.1⟫_ℝ - z.2) =
          fun u ↦ innerSL ℝ z.1 u + (-z.2) := by
      ext u; simp only [innerSL_apply_apply, real_inner_comm, sub_eq_add_neg]
    rw [heq]
    exact (innerSL ℝ z.1).hasFDerivAt.add_const (-z.2)
  have hcomp := (hasDerivAt_pow 2 (⟪w, z.1⟫_ℝ - z.2)).comp_hasFDerivAt w hlin
  have hfun :
      (fun x : ℝ ↦ x ^ 2) ∘ (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z.1⟫_ℝ - z.2) = olsLoss z :=
    funext fun _ ↦ rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]

/-- Gradient formula `gradient (olsLoss z) w = (2 * (⟪w, z.1⟫_ℝ - z.2)) • z.1`. -/
theorem gradient_olsLoss {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (olsLoss z) w = (2 * (⟪w, z.1⟫_ℝ - z.2)) • z.1 :=
  (hasGradientAt_olsLoss z w).gradient

/-- Lipschitz continuity of the gradient of `olsLoss z`: when `‖z.1‖ ≤ B`, the gradient map
`w ↦ gradient (olsLoss z) w` is `(2 * B ^ 2)`-Lipschitz. -/
theorem olsLoss_gradient_lipschitz {d : ℕ} {B : ℝ} (z : EuclideanSpace ℝ (Fin d) × ℝ)
    (hz : ‖z.1‖ ≤ B) (w w' : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (olsLoss z) w - gradient (olsLoss z) w'‖ ≤ (2 * B ^ 2) * ‖w - w'‖ := by
  rw [gradient_olsLoss, gradient_olsLoss]
  have hdiff :
      (2 * (⟪w, z.1⟫_ℝ - z.2)) • z.1 - (2 * (⟪w', z.1⟫_ℝ - z.2)) • z.1 =
        (2 * ⟪w - w', z.1⟫_ℝ) • z.1 := by
    rw [← sub_smul, inner_sub_left]; congr 1; ring
  have hB : 0 ≤ B := (norm_nonneg z.1).trans hz
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |⟪w - w', z.1⟫_ℝ| * ‖z.1‖ ≤ 2 * (‖w - w'‖ * ‖z.1‖) * ‖z.1‖ := by
          gcongr; exact abs_real_inner_le_norm (w - w') z.1
    _ ≤ 2 * (‖w - w'‖ * B) * B := by gcongr
    _ = (2 * B ^ 2) * ‖w - w'‖ := by ring

end OlsRegression

/-! ### Two-dimensional quadratic Bregman setup and symmetric Rademacher cross measure -/

section Setup2D

/-- First standard orthonormal basis vector `e₀` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec2D0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Second standard orthonormal basis vector `e₁` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec2D1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- The basis vector `unitVec2D0` has Euclidean norm `1`. -/
@[simp]
theorem norm_unitVec2D0 : ‖unitVec2D0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0

/-- The basis vector `unitVec2D1` has Euclidean norm `1`. -/
@[simp]
theorem norm_unitVec2D1 : ‖unitVec2D1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 1

/-- `unitVec2D0` is nonzero. -/
theorem unitVec2D0_ne_zero : unitVec2D0 ≠ 0 := by
  intro h; have hnorm : ‖unitVec2D0‖ = 0 := by rw [h, norm_zero]
  rw [norm_unitVec2D0] at hnorm; norm_num at hnorm

/-- `unitVec2D1` is nonzero. -/
theorem unitVec2D1_ne_zero : unitVec2D1 ≠ 0 := by
  intro h; have hnorm : ‖unitVec2D1‖ = 0 := by rw [h, norm_zero]
  rw [norm_unitVec2D1] at hnorm; norm_num at hnorm

/-- `unitVec2D0` and `unitVec2D1` are distinct vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem unitVec2D0_ne_unitVec2D1 : unitVec2D0 ≠ unitVec2D1 := by
  intro h
  have horth : ⟪unitVec2D0, unitVec2D1⟫_ℝ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).inner_eq_zero (by decide)
  have hinner : ⟪unitVec2D0, unitVec2D0⟫_ℝ = ⟪unitVec2D0, unitVec2D1⟫_ℝ := congrArg _ h
  rw [real_inner_self_eq_norm_sq, norm_unitVec2D0, one_pow, horth] at hinner
  norm_num at hinner

/-- Half-squared-norm potential `w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def halfNormSq2D (w : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖w‖ ^ 2

/-- The gradient of `halfNormSq2D` at `w` is `w`. -/
@[simp]
theorem gradient_halfNormSq2D (w : EuclideanSpace ℝ (Fin 2)) : gradient halfNormSq2D w = w := by
  have hfd : HasFDerivAt halfNormSq2D (innerSL ℝ w) w := hasFDerivAt_half_norm_sq w
  apply _root_.ext_inner_right ℝ
  intro y
  rw [hfd.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Bregman divergence loss generated by `halfNormSq2D`. -/
noncomputable def halfNormSqLoss2D (z w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bregmanDivergence halfNormSq2D w z

/-- `halfNormSqLoss2D` satisfies `IsBregmanLoss` with generating potential `halfNormSq2D`. -/
theorem isBregmanLoss_halfNormSq2D : IsBregmanLoss halfNormSqLoss2D halfNormSq2D := by
  have hcd : ContDiff ℝ 1 halfNormSq2D := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hsc : StrictConvexOn ℝ Set.univ halfNormSq2D := by
    rw [strictConvexOn_univ_iff_bregmanDivergence_pos (hcd.differentiable one_ne_zero)]
    intro x y hxy
    rw [show halfNormSq2D = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 from rfl, bregmanDivergence_half_norm_sq]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    positivity
  rw [isBregmanLoss_iff]
  exact ⟨hcd, hsc, fun _ _ ↦ rfl⟩

/-- `halfNormSq2D` has a `1`-smooth (`1`-Lipschitz) gradient. -/
theorem isLSmoothGradient_halfNormSq2D : IsLSmoothGradient 1 halfNormSq2D := by
  rw [isLSmoothGradient_iff]
  refine ⟨one_pos, fun w w' ↦ ?_⟩
  rw [gradient_halfNormSq2D, gradient_halfNormSq2D, one_mul]

/-- Symmetric 2D Rademacher cross probability measure supported equally on
`{-unitVec2D0, unitVec2D0, -unitVec2D1, unitVec2D1}` with weight `1 / 4` each. -/
noncomputable def rademacher2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (-unitVec2D0) + (1 / 4 : ℝ≥0∞) • Measure.dirac unitVec2D0 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (-unitVec2D1) + (1 / 4 : ℝ≥0∞) • Measure.dirac unitVec2D1

/-- `rademacher2D` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isProbabilityMeasure_rademacher2D : IsProbabilityMeasure rademacher2D := by
  constructor
  rw [rademacher2D, add_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  have hsum : (1 / 4 : ℝ≥0∞) + 1 / 4 + 1 / 4 + 1 / 4 = (4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) := by ring
  rw [hsum, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

instance instIsProbabilityMeasureRademacher2D : IsProbabilityMeasure rademacher2D :=
  isProbabilityMeasure_rademacher2D

end Setup2D

/-! ### Finite-support integration and Bochner integrability on 2D product measures -/

section Integrability2D

private lemma quarter_ennreal_ne_top : (1 / 4 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)

private lemma quarter_ennreal_toReal : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma integrable_quarter_dirac {α F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F] (x : α) (f : α → F) :
    Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure quarter_ennreal_ne_top

/-- Every function on `EuclideanSpace ℝ (Fin 2)` into a normed group is Bochner integrable with
respect to `rademacher2D`. -/
theorem integrable_rademacher2D {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin 2) → F) : Integrable f rademacher2D := by
  rw [rademacher2D]
  exact (((integrable_quarter_dirac (-unitVec2D0) f).add_measure
    (integrable_quarter_dirac unitVec2D0 f)).add_measure
    (integrable_quarter_dirac (-unitVec2D1) f)).add_measure
    (integrable_quarter_dirac unitVec2D1 f)

/-- Evaluation of the Bochner integral against `rademacher2D` in any Banach space. -/
theorem integral_rademacher2D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : EuclideanSpace ℝ (Fin 2) → F) :
    ∫ x, f x ∂rademacher2D =
      (1 / 4 : ℝ) • f (-unitVec2D0) + (1 / 4 : ℝ) • f unitVec2D0 +
        (1 / 4 : ℝ) • f (-unitVec2D1) + (1 / 4 : ℝ) • f unitVec2D1 := by
  rw [rademacher2D]
  have h1 := integrable_quarter_dirac (-unitVec2D0) f
  have h2 := integrable_quarter_dirac unitVec2D0 f
  have h3 := integrable_quarter_dirac (-unitVec2D1) f
  have h4 := integrable_quarter_dirac unitVec2D1 f
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
    integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac, quarter_ennreal_toReal]

/-- Scalar specialization of `integral_rademacher2D`. -/
theorem integral_rademacher2D_real (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂rademacher2D =
      (1 / 4 : ℝ) * f (-unitVec2D0) + (1 / 4 : ℝ) * f unitVec2D0 +
        (1 / 4 : ℝ) * f (-unitVec2D1) + (1 / 4 : ℝ) * f unitVec2D1 := by
  simpa only [smul_eq_mul] using integral_rademacher2D f

/-- `rademacher2D` has zero mean `∫ x, x ∂rademacher2D = 0`. -/
theorem integral_rademacher2D_id : ∫ x, x ∂rademacher2D = 0 := by
  rw [integral_rademacher2D]; simp only [smul_neg]; module

/-- Product of `rademacher2D` with an arbitrary `SFinite` measure decomposes into four mapped
slices. -/
theorem rademacher2D_prod {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν] :
    rademacher2D.prod ν =
      (1 / 4 : ℝ≥0∞) • Measure.map (Prod.mk (-unitVec2D0)) ν +
        (1 / 4 : ℝ≥0∞) • Measure.map (Prod.mk unitVec2D0) ν +
        (1 / 4 : ℝ≥0∞) • Measure.map (Prod.mk (-unitVec2D1)) ν +
        (1 / 4 : ℝ≥0∞) • Measure.map (Prod.mk unitVec2D1) ν := by
  rw [rademacher2D, Measure.add_prod, Measure.add_prod, Measure.add_prod,
    Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.prod_smul_left, Measure.dirac_prod, Measure.dirac_prod, Measure.dirac_prod,
    Measure.dirac_prod]

private lemma integrable_quarter_map_prodMk {β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] {ν : Measure β} (x : EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) × β → F} (hf : Integrable (fun y ↦ f (x, y)) ν) :
    Integrable f ((1 / 4 : ℝ≥0∞) • Measure.map (Prod.mk x) ν) :=
  ((measurableEmbedding_prodMk_left x).integrable_map_iff.mpr hf).smul_measure
    quarter_ennreal_ne_top

/-- Integrability against `rademacher2D.prod ν` reduces to slice integrability on the four
atoms `±unitVec2D0, ±unitVec2D1`. -/
theorem integrable_rademacher2D_prod {β F : Type*} [MeasurableSpace β] [NormedAddCommGroup F]
    {ν : Measure β} [SFinite ν] {f : EuclideanSpace ℝ (Fin 2) × β → F}
    (h0n : Integrable (fun y ↦ f (-unitVec2D0, y)) ν)
    (h0p : Integrable (fun y ↦ f (unitVec2D0, y)) ν)
    (h1n : Integrable (fun y ↦ f (-unitVec2D1, y)) ν)
    (h1p : Integrable (fun y ↦ f (unitVec2D1, y)) ν) :
    Integrable f (rademacher2D.prod ν) := by
  rw [rademacher2D_prod]
  exact (((integrable_quarter_map_prodMk (-unitVec2D0) h0n).add_measure
    (integrable_quarter_map_prodMk unitVec2D0 h0p)).add_measure
    (integrable_quarter_map_prodMk (-unitVec2D1) h1n)).add_measure
    (integrable_quarter_map_prodMk unitVec2D1 h1p)

/-- Evaluation of the scalar Bochner integral against `rademacher2D.prod ν`. -/
theorem integral_rademacher2D_prod_real {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite ν] {f : EuclideanSpace ℝ (Fin 2) × β → ℝ}
    (h0n : Integrable (fun y ↦ f (-unitVec2D0, y)) ν)
    (h0p : Integrable (fun y ↦ f (unitVec2D0, y)) ν)
    (h1n : Integrable (fun y ↦ f (-unitVec2D1, y)) ν)
    (h1p : Integrable (fun y ↦ f (unitVec2D1, y)) ν) :
    ∫ p, f p ∂(rademacher2D.prod ν) =
      (1 / 4 : ℝ) * ∫ y, f (-unitVec2D0, y) ∂ν + (1 / 4 : ℝ) * ∫ y, f (unitVec2D0, y) ∂ν +
        (1 / 4 : ℝ) * ∫ y, f (-unitVec2D1, y) ∂ν + (1 / 4 : ℝ) * ∫ y, f (unitVec2D1, y) ∂ν := by
  rw [rademacher2D_prod]
  have i0n := integrable_quarter_map_prodMk (-unitVec2D0) h0n
  have i0p := integrable_quarter_map_prodMk unitVec2D0 h0p
  have i1n := integrable_quarter_map_prodMk (-unitVec2D1) h1n
  have i1p := integrable_quarter_map_prodMk unitVec2D1 h1p
  rw [integral_add_measure ((i0n.add_measure i0p).add_measure i1n) i1p,
    integral_add_measure (i0n.add_measure i0p) i1n, integral_add_measure i0n i0p,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    (measurableEmbedding_prodMk_left (-unitVec2D0)).integral_map,
    (measurableEmbedding_prodMk_left unitVec2D0).integral_map,
    (measurableEmbedding_prodMk_left (-unitVec2D1)).integral_map,
    (measurableEmbedding_prodMk_left unitVec2D1).integral_map, quarter_ennreal_toReal]
  simp only [smul_eq_mul]

/-- Every function on `Fin n → EuclideanSpace ℝ (Fin 2)` is Bochner integrable with respect to
`Measure.pi (fun _ : Fin n ↦ rademacher2D)`. -/
theorem integrable_pi_fin_rademacher2D {F : Type*} [NormedAddCommGroup F] :
    ∀ (n : ℕ) (f : (Fin n → EuclideanSpace ℝ (Fin 2)) → F),
      Integrable f (Measure.pi fun _ : Fin n ↦ rademacher2D)
  | 0, f => by
    have hf : f = fun _ ↦ f default := funext fun d ↦ congrArg f (Subsingleton.elim d default)
    rw [hf]; exact integrable_const _
  | n + 1, f => by
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ rademacher2D) 0).symm
    rw [← he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact integrable_rademacher2D_prod
      (integrable_pi_fin_rademacher2D n _) (integrable_pi_fin_rademacher2D n _)
      (integrable_pi_fin_rademacher2D n _) (integrable_pi_fin_rademacher2D n _)

/-- Every function on `(Fin n → EuclideanSpace ℝ (Fin 2)) × β` is integrable against
`(Measure.pi fun _ : Fin n ↦ rademacher2D).prod ν` whenever every function on `β` is integrable
against `ν`. -/
theorem integrable_pi_fin_rademacher2D_prod {β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] {ν : Measure β} [SFinite ν]
    (hν : ∀ g : β → F, Integrable g ν) :
    ∀ (n : ℕ) (f : (Fin n → EuclideanSpace ℝ (Fin 2)) × β → F),
      Integrable f ((Measure.pi fun _ : Fin n ↦ rademacher2D).prod ν)
  | 0, f => by
    let e0 := MeasurableEquiv.ofUniqueOfUnique (Fin 0 → EuclideanSpace ℝ (Fin 2)) Unit
    have hmp : MeasurePreserving (e0.prodCongr (MeasurableEquiv.refl β))
        ((Measure.pi fun _ : Fin 0 ↦ rademacher2D).prod ν) ((Measure.dirac ()).prod ν) :=
      (measurePreserving_pi_empty _).prod (MeasurePreserving.id ν)
    rw [← hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), Measure.dirac_prod]
    exact (measurableEmbedding_prodMk_left ()).integrable_map_iff.mpr (hν _)
  | n + 1, f => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin 2)) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ rademacher2D) 0
    let eqv := (e.prodCongr (MeasurableEquiv.refl β)).trans MeasurableEquiv.prodAssoc
    have hcomp : MeasurePreserving eqv.symm
        (rademacher2D.prod ((Measure.pi fun _ : Fin n ↦ rademacher2D).prod ν))
        ((Measure.pi fun _ : Fin (n + 1) ↦ rademacher2D).prod ν) :=
      ((MeasureTheory.measurePreserving_prodAssoc rademacher2D
        (Measure.pi fun _ : Fin n ↦ rademacher2D) ν).comp (he.prod (MeasurePreserving.id ν))).symm
    rw [← hcomp.integrable_comp_emb eqv.symm.measurableEmbedding]
    exact integrable_rademacher2D_prod
      (integrable_pi_fin_rademacher2D_prod hν n _) (integrable_pi_fin_rademacher2D_prod hν n _)
      (integrable_pi_fin_rademacher2D_prod hν n _) (integrable_pi_fin_rademacher2D_prod hν n _)

/-- Every function on three-level sample arrays is Bochner integrable with respect to
`ThreeLevelPi K R τ rademacher2D`. -/
theorem integrable_piThree_rademacher2D {K R τ : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 2)) → F) :
    Integrable f (ThreeLevelPi K R τ rademacher2D) := by
  have he := (measurePreserving_piFinThree K R τ rademacher2D).symm
  rw [← he.integrable_comp_emb
    (piFinThree K R τ (EuclideanSpace ℝ (Fin 2))).symm.measurableEmbedding]
  exact integrable_pi_fin_rademacher2D (K * (R * τ)) _

/-- Every function on `(S, z)` is Bochner integrable against
`(ThreeLevelPi K R τ rademacher2D).prod rademacher2D`. -/
theorem integrable_piThree_prod_rademacher2D {K R τ : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) → F) :
    Integrable f ((ThreeLevelPi K R τ rademacher2D).prod rademacher2D) := by
  have he := (measurePreserving_piFinThree K R τ rademacher2D).prod
    (MeasurePreserving.id rademacher2D)
  let eqv := (piFinThree K R τ (EuclideanSpace ℝ (Fin 2))).prodCongr
    (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 2)))
  rw [← he.symm.integrable_comp_emb eqv.symm.measurableEmbedding]
  exact integrable_pi_fin_rademacher2D_prod integrable_rademacher2D (K * (R * τ)) _

/-- Every function on `(S, S')` is Bochner integrable against
`(ThreeLevelPi K R τ rademacher2D).prod (ThreeLevelPi K R τ rademacher2D)`. -/
theorem integrable_piThree_prod_piThree_rademacher2D {K R τ : ℕ} {F : Type*}
    [NormedAddCommGroup F]
    (f : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 2)) ×
        (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 2)) → F) :
    Integrable f ((ThreeLevelPi K R τ rademacher2D).prod (ThreeLevelPi K R τ rademacher2D)) := by
  have hmp := (measurePreserving_piFinThree K R τ rademacher2D).prod
    (measurePreserving_piFinThree K R τ rademacher2D)
  let eqv := (piFinThree K R τ (EuclideanSpace ℝ (Fin 2))).prodCongr
    (piFinThree K R τ (EuclideanSpace ℝ (Fin 2)))
  rw [← hmp.symm.integrable_comp_emb eqv.symm.measurableEmbedding]
  exact integrable_pi_fin_rademacher2D_prod
    (integrable_pi_fin_rademacher2D (K * (R * τ))) (K * (R * τ)) _

end Integrability2D

/-! ### Non-degenerate 2D intended-domain joint-satisfiability witness -/

section JointSatisfiability2D

/-- Constant step-size schedule `η r t = 1 / 2` for `R = 2` rounds and `τ = 2` local steps. -/
noncomputable def eta2D : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)

/-- Distinct non-zero initial client weights `![unitVec2D0, unitVec2D1]` for `K = 2` clients in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def wInit2D : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![unitVec2D0, unitVec2D1]

/-- **Joint satisfiability witness for `th_multi_rounds_euclidean`**: on the non-degenerate 2D
instance `K = 2`, `R = 2`, `τ = 2`, `L = 1`, `halfNormSqLoss2D`, `rademacher2D`, `eta2D ≡ 1 / 2`,
and distinct non-zero initial weights `wInit2D = ![unitVec2D0, unitVec2D1]`, all structural,
smoothness, nonnegativity, and Bochner integrability hypotheses of `th_multi_rounds_euclidean`
hold simultaneously and yield the explicit multi-round generalization upper bound. -/
theorem joint_satisfiability_th_multi_rounds_2d :
    0 < (2 : ℕ) ∧ unitVec2D0 ≠ unitVec2D1 ∧ unitVec2D0 ≠ 0 ∧ unitVec2D1 ≠ 0 ∧
      IsProbabilityMeasure rademacher2D ∧ IsBregmanLoss halfNormSqLoss2D halfNormSq2D ∧
      IsLSmoothGradient 1 halfNormSq2D ∧ (∀ r t, 0 ≤ eta2D r t) ∧
      Integrable (fun p ↦ halfNormSqLoss2D p.2 (flSgdOutput halfNormSqLoss2D eta2D wInit2D p.1))
        ((ThreeLevelPi 2 2 2 rademacher2D).prod rademacher2D) ∧
      (∀ k r t, Integrable
        (fun s ↦ halfNormSqLoss2D (s k r t) (flSgdOutput halfNormSqLoss2D eta2D wInit2D s))
        (ThreeLevelPi 2 2 2 rademacher2D)) ∧
      Integrable (fun s ↦ halfNormSq2D (flSgdOutput halfNormSqLoss2D eta2D wInit2D s))
        (ThreeLevelPi 2 2 2 rademacher2D) ∧
      (∀ k j r q i, Integrable
        (fun p ↦ ⟪gradient halfNormSq2D (p.2 k r i),
          flSgdInnovation halfNormSqLoss2D eta2D wInit2D p.1 q j -
            flSgdInnovation halfNormSqLoss2D eta2D wInit2D (replaceSample p.1 p.2 k r i) q j⟫_ℝ)
        ((ThreeLevelPi 2 2 2 rademacher2D).prod (ThreeLevelPi 2 2 2 rademacher2D))) ∧
      (∀ r k d', Integrable
        (fun S ↦ localSgdRun halfNormSqLoss2D (eta2D r)
          (flSgdRoundInit halfNormSqLoss2D eta2D wInit2D S r k) d')
        (ThreeLevelPi 2 2 2 rademacher2D)) ∧
      (∀ r k, Integrable
        (fun p ↦ halfNormSqLoss2D p.2
          (avgRoundSgd halfNormSqLoss2D eta2D wInit2D rademacher2D r k p.1))
        ((Measure.pi fun _ : Fin 2 ↦ rademacher2D).prod rademacher2D)) ∧
      (∀ r k i, Integrable
        (fun d' ↦ halfNormSqLoss2D (d' i)
          (avgRoundSgd halfNormSqLoss2D eta2D wInit2D rademacher2D r k d'))
        (Measure.pi fun _ : Fin 2 ↦ rademacher2D)) ∧
      (∀ r k, Integrable
        (fun d' ↦ halfNormSq2D (avgRoundSgd halfNormSqLoss2D eta2D wInit2D rademacher2D r k d'))
        (Measure.pi fun _ : Fin 2 ↦ rademacher2D)) ∧
      (∀ k r i, Integrable
        (fun p ↦ ‖gradient halfNormSq2D (p.2 k r i)‖ *
          ‖flSgdClientModel halfNormSqLoss2D eta2D wInit2D (replaceSample p.1 p.2 k r i) r k -
            flSgdClientModel halfNormSqLoss2D eta2D wInit2D p.1 r k‖)
        ((ThreeLevelPi 2 2 2 rademacher2D).prod (ThreeLevelPi 2 2 2 rademacher2D))) ∧
      (∫ S, (samplePopulationRisk rademacher2D halfNormSqLoss2D
            (flSgdOutput halfNormSqLoss2D eta2D wInit2D S) -
          flEmpiricalRisk halfNormSqLoss2D S (flSgdOutput halfNormSqLoss2D eta2D wInit2D S))
        ∂(ThreeLevelPi 2 2 2 rademacher2D) ≤
      ((2 * 2 ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 2, ∑ k : Fin 2,
        ∫ d', sampleGenError rademacher2D halfNormSqLoss2D d'
          (avgRoundSgd halfNormSqLoss2D eta2D wInit2D rademacher2D r k d')
          ∂(Measure.pi fun _ : Fin 2 ↦ rademacher2D) +
      ∑ r : Fin 2,
        ((1 : ℝ) * repairedMultiRoundCoeff eta2D 1 r / ((2 * (2 * 2) * 2 : ℕ) : ℝ)) *
          ∑ i : Fin 2, ∑ k : Fin 2,
            ∫ p, ‖gradient halfNormSq2D (p.2 k r i)‖ *
              ‖flSgdClientModel halfNormSqLoss2D eta2D wInit2D
                  (replaceSample p.1 p.2 k r i) r k -
                flSgdClientModel halfNormSqLoss2D eta2D wInit2D p.1 r k‖
              ∂((ThreeLevelPi 2 2 2 rademacher2D).prod (ThreeLevelPi 2 2 2 rademacher2D))) := by
  have hη : ∀ r t, 0 ≤ eta2D r t := fun _ _ ↦ by norm_num [eta2D]
  have h_pop := integrable_piThree_prod_rademacher2D (K := 2) (R := 2) (τ := 2)
    (fun p ↦ halfNormSqLoss2D p.2 (flSgdOutput halfNormSqLoss2D eta2D wInit2D p.1))
  have h_emp := fun k r t ↦ integrable_piThree_rademacher2D (K := 2) (R := 2) (τ := 2)
    (fun s ↦ halfNormSqLoss2D (s k r t) (flSgdOutput halfNormSqLoss2D eta2D wInit2D s))
  have hF_int := integrable_piThree_rademacher2D (K := 2) (R := 2) (τ := 2)
    (fun s ↦ halfNormSq2D (flSgdOutput halfNormSqLoss2D eta2D wInit2D s))
  have h_innov := fun k j r q i ↦
    integrable_piThree_prod_piThree_rademacher2D (K := 2) (R := 2) (τ := 2)
      (fun p ↦ ⟪gradient halfNormSq2D (p.2 k r i),
        flSgdInnovation halfNormSqLoss2D eta2D wInit2D p.1 q j -
          flSgdInnovation halfNormSqLoss2D eta2D wInit2D (replaceSample p.1 p.2 k r i) q j⟫_ℝ)
  have h_avg_int := fun r k d' ↦ integrable_piThree_rademacher2D (K := 2) (R := 2) (τ := 2)
    (fun S ↦ localSgdRun halfNormSqLoss2D (eta2D r)
      (flSgdRoundInit halfNormSqLoss2D eta2D wInit2D S r k) d')
  have h_pop_round := fun r k ↦ integrable_pi_fin_rademacher2D_prod integrable_rademacher2D 2
    (fun p ↦ halfNormSqLoss2D p.2
      (avgRoundSgd halfNormSqLoss2D eta2D wInit2D rademacher2D r k p.1))
  have h_emp_round := fun r k i ↦ integrable_pi_fin_rademacher2D 2
    (fun d' ↦ halfNormSqLoss2D (d' i)
      (avgRoundSgd halfNormSqLoss2D eta2D wInit2D rademacher2D r k d'))
  have hF_round := fun r k ↦ integrable_pi_fin_rademacher2D 2
    (fun d' ↦ halfNormSq2D (avgRoundSgd halfNormSqLoss2D eta2D wInit2D rademacher2D r k d'))
  have h_norm_int := fun k r i ↦
    integrable_piThree_prod_piThree_rademacher2D (K := 2) (R := 2) (τ := 2)
      (fun p ↦ ‖gradient halfNormSq2D (p.2 k r i)‖ *
        ‖flSgdClientModel halfNormSqLoss2D eta2D wInit2D (replaceSample p.1 p.2 k r i) r k -
          flSgdClientModel halfNormSqLoss2D eta2D wInit2D p.1 r k‖)
  refine ⟨two_pos, unitVec2D0_ne_unitVec2D1, unitVec2D0_ne_zero, unitVec2D1_ne_zero,
    isProbabilityMeasure_rademacher2D, isBregmanLoss_halfNormSq2D, isLSmoothGradient_halfNormSq2D,
    hη, h_pop, h_emp, hF_int, h_innov, h_avg_int, h_pop_round, h_emp_round, hF_round,
    h_norm_int, ?_⟩
  exact th_multi_rounds_euclidean two_pos two_pos two_pos rademacher2D
    isBregmanLoss_halfNormSq2D isLSmoothGradient_halfNormSq2D hη wInit2D
    h_pop h_emp hF_int h_innov h_avg_int h_pop_round h_emp_round hF_round h_norm_int

end JointSatisfiability2D

/-! ### Communication rounds comparison (`R = 1` vs. `R = 2`) -/

section CommunicationRoundsComparison

/-- For one-shot federated learning (`R = 1`), the cross-round coupling sum in `th_multi_rounds`
vanishes identically (`= 0`). -/
theorem multiRound_coupling_sum_oneShot_eq_zero {K τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (loss : E → E → ℝ) (F : E → ℝ) (L : ℝ)
    (η : Fin 1 → Fin τ → ℝ) (w₀ : Fin K → E) :
    ∑ r : Fin 1,
      (L * repairedMultiRoundCoeff η L r / ((K * (1 * τ) * K : ℕ) : ℝ)) *
        ∑ i : Fin τ, ∑ k : Fin K,
          ∫ p : (Fin K → Fin 1 → Fin τ → E) × (Fin K → Fin 1 → Fin τ → E),
            ‖gradient F (p.2 k r i)‖ *
              ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
                flSgdClientModel loss η w₀ p.1 r k‖
            ∂((ThreeLevelPi K 1 τ μ).prod (ThreeLevelPi K 1 τ μ)) = 0 := by
  rw [Fin.sum_univ_one, repairedMultiRoundCoeff_last η L 0 rfl]
  simp

private lemma sgdStep_halfNormSqLoss2D_half (z w : EuclideanSpace ℝ (Fin 2)) :
    sgdStep halfNormSqLoss2D (1 / 2 : ℝ) z w = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z := by
  rw [sgdStep_bregman isBregmanLoss_halfNormSq2D, gradient_halfNormSq2D, gradient_halfNormSq2D]
  module

private lemma localSgdRun_halfNormSqLoss2D_two (wInit : EuclideanSpace ℝ (Fin 2))
    (d : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    localSgdRun halfNormSqLoss2D (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) wInit d =
      (1 / 4 : ℝ) • wInit + (1 / 4 : ℝ) • d 0 + (1 / 2 : ℝ) • d 1 := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h0 : (0 : Fin 2).castSucc = 0 := rfl
  rw [localSgdRun_eq_last]
  change localSgdIter halfNormSqLoss2D (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) wInit d (1 : Fin 2).succ = _
  rw [localSgdIter_succ, Fin.castSucc_one, h1, localSgdIter_succ, h0, localSgdIter_zero,
    sgdStep_halfNormSqLoss2D_half, sgdStep_halfNormSqLoss2D_half]
  module

private lemma flSgdClientModel_round0_sub_replaceSample_2d
    (S S' : Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) (k i : Fin 2) :
    flSgdClientModel halfNormSqLoss2D eta2D wInit2D (replaceSample S S' k 0 i) 0 k -
        flSgdClientModel halfNormSqLoss2D eta2D wInit2D S 0 k =
      (if i = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)) • (S' k 0 i - S k 0 i) := by
  have h0 : (0 : Fin 2) = ⟨0, two_pos⟩ := rfl
  rw [flSgdClientModel_def, flSgdClientModel_def, h0,
    flSgdRoundInit_zero halfNormSqLoss2D eta2D wInit2D _ two_pos k,
    flSgdRoundInit_zero halfNormSqLoss2D eta2D wInit2D _ two_pos k]
  change localSgdRun halfNormSqLoss2D (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (wInit2D k)
        (replaceSample S S' k 0 i k 0) -
      localSgdRun halfNormSqLoss2D (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (wInit2D k) (S k 0) = _
  rw [localSgdRun_halfNormSqLoss2D_two, localSgdRun_halfNormSqLoss2D_two, replaceSample_self_round]
  fin_cases i <;> simp <;> module

private lemma measurePreserving_evalThree2D {K R τ : ℕ} (k : Fin K) (r : Fin R) (t : Fin τ) :
    MeasurePreserving (fun s : Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 2) ↦ s k r t)
      (ThreeLevelPi K R τ rademacher2D) rademacher2D :=
  ((measurePreserving_eval (fun _ : Fin τ ↦ rademacher2D) t).comp
    (measurePreserving_eval (fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher2D) r)).comp
    (measurePreserving_eval
      (fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher2D) k)

private lemma integral_rademacher2D_pair_norm_pos {c : ℝ} (hc : 0 < c) :
    0 < ∫ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖q.2‖ * (c * ‖q.2 - q.1‖) ∂(rademacher2D.prod rademacher2D) := by
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ ‖y‖ * (c * ‖y - x‖)
  have hnn : ∀ x y, 0 ≤ h x y := fun x y ↦ by dsimp only [h]; positivity
  have hwit : 0 < h unitVec2D0 (-unitVec2D0) := by
    dsimp only [h]
    have hsub : -unitVec2D0 - unitVec2D0 = (-2 : ℝ) • unitVec2D0 := by module
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_unitVec2D0]
    linarith
  change 0 < ∫ q, h q.1 q.2 ∂(rademacher2D.prod rademacher2D)
  rw [integral_rademacher2D_prod_real (integrable_rademacher2D _) (integrable_rademacher2D _)
    (integrable_rademacher2D _) (integrable_rademacher2D _),
    integral_rademacher2D_real, integral_rademacher2D_real,
    integral_rademacher2D_real, integral_rademacher2D_real]
  linarith [hnn (-unitVec2D0) (-unitVec2D0), hnn (-unitVec2D0) unitVec2D0,
    hnn (-unitVec2D0) (-unitVec2D1), hnn (-unitVec2D0) unitVec2D1,
    hnn unitVec2D0 unitVec2D0, hnn unitVec2D0 (-unitVec2D1), hnn unitVec2D0 unitVec2D1,
    hnn (-unitVec2D1) (-unitVec2D0), hnn (-unitVec2D1) unitVec2D0,
    hnn (-unitVec2D1) (-unitVec2D1), hnn (-unitVec2D1) unitVec2D1,
    hnn unitVec2D1 (-unitVec2D0), hnn unitVec2D1 unitVec2D0,
    hnn unitVec2D1 (-unitVec2D1), hnn unitVec2D1 unitVec2D1]

private lemma integral_coupling_factor_round0_pos (k i : Fin 2) :
    0 < ∫ p : (Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
              (Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)),
          ‖gradient halfNormSq2D (p.2 k 0 i)‖ *
            ‖flSgdClientModel halfNormSqLoss2D eta2D wInit2D
                (replaceSample p.1 p.2 k 0 i) 0 k -
              flSgdClientModel halfNormSqLoss2D eta2D wInit2D p.1 0 k‖
          ∂((ThreeLevelPi 2 2 2 rademacher2D).prod (ThreeLevelPi 2 2 2 rademacher2D)) := by
  let c : ℝ := if i = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)
  have hc : 0 < c := by dsimp only [c]; split_ifs <;> norm_num
  let h : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ ‖q.2‖ * (c * ‖q.2 - q.1‖)
  have hcont : Continuous h :=
    continuous_snd.norm.mul (continuous_const.mul (continuous_snd.sub continuous_fst).norm)
  have hmp := (measurePreserving_evalThree2D (K := 2) (R := 2) (τ := 2) k 0 i).prod
    (measurePreserving_evalThree2D (K := 2) (R := 2) (τ := 2) k 0 i)
  have hmap := integral_map hmp.aemeasurable hcont.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  have hpt :
      (fun p : (Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
              (Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦
        ‖gradient halfNormSq2D (p.2 k 0 i)‖ *
          ‖flSgdClientModel halfNormSqLoss2D eta2D wInit2D
              (replaceSample p.1 p.2 k 0 i) 0 k -
            flSgdClientModel halfNormSqLoss2D eta2D wInit2D p.1 0 k‖) =
      fun p ↦ h (Prod.map (fun s ↦ s k 0 i) (fun s ↦ s k 0 i) p) := by
    ext p; dsimp only [Prod.map, h, c]
    rw [gradient_halfNormSq2D, flSgdClientModel_round0_sub_replaceSample_2d, norm_smul,
      Real.norm_of_nonneg (by split_ifs <;> norm_num)]
  rw [hpt, ← hmap]
  exact integral_rademacher2D_pair_norm_pos hc

/-- On the non-degenerate 2D instance (`K = 2`, `R = 2`, `τ = 2`, `eta2D ≡ 1 / 2`,
`wInit2D = ![unitVec2D0, unitVec2D1]`, `rademacher2D`), the cross-round coupling term in
`th_multi_rounds_euclidean` is strictly positive (`> 0`), contrasting with the `R = 1` vanishing
in `multiRound_coupling_sum_oneShot_eq_zero`. -/
theorem multiRound_coupling_sum_twoRounds_pos :
    0 < ∑ r : Fin 2,
      ((1 : ℝ) * repairedMultiRoundCoeff eta2D 1 r / ((2 * (2 * 2) * 2 : ℕ) : ℝ)) *
        ∑ i : Fin 2, ∑ k : Fin 2,
          ∫ p : (Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
                (Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)),
            ‖gradient halfNormSq2D (p.2 k r i)‖ *
              ‖flSgdClientModel halfNormSqLoss2D eta2D wInit2D
                  (replaceSample p.1 p.2 k r i) r k -
                flSgdClientModel halfNormSqLoss2D eta2D wInit2D p.1 r k‖
            ∂((ThreeLevelPi 2 2 2 rademacher2D).prod (ThreeLevelPi 2 2 2 rademacher2D)) := by
  rw [Fin.sum_univ_two, repairedMultiRoundCoeff_last eta2D 1 (1 : Fin 2) rfl]
  simp only [zero_div, mul_zero]
  have hcoeff :
      (1 : ℝ) * repairedMultiRoundCoeff eta2D 1 (0 : Fin 2) / ((2 * (2 * 2) * 2 : ℕ) : ℝ) =
        (5 / 64 : ℝ) := by
    rw [repairedMultiRoundCoeff_twoRounds, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun h : Fin 2 ↦ h < 0) = ∅ := by ext h; fin_cases h <;> simp
    have hf1 : Finset.univ.filter (fun h : Fin 2 ↦ h < 1) = {0} := by ext h; fin_cases h <;> simp
    rw [hf0, hf1]
    simp only [eta2D, Finset.prod_empty, Finset.prod_singleton]
    norm_num
  rw [hcoeff, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  linarith [integral_coupling_factor_round0_pos 0 0, integral_coupling_factor_round0_pos 1 0,
    integral_coupling_factor_round0_pos 0 1, integral_coupling_factor_round0_pos 1 1]

end CommunicationRoundsComparison

end Papers.arxiv_2304_12216
