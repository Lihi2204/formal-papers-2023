module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zenon Gniazdowski, "On the Correlation
   between Random Variables and their Principal Components", arXiv:2310.06139 (v1),
   https://arxiv.org/abs/2310.06139v1, DOI: https://doi.org/10.26348/znwwsi.28.41. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.Samuelson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for Correlation Between Random Variables and Principal Components

Formalization of Section 2 ("Preliminaries") of Zenon Gniazdowski, *"On the Correlation between
Random Variables and their Principal Components"* (`arXiv:2310.06139v1`, Zeszyty Naukowe WWSI,
No 28, Vol. 17, 2023, pp. 41–55), stated on canonical `Mathlib` and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06139.IsCentered`: predicate stating zero sample mean (`sampleMean x = 0`).
- `Papers.arxiv_2310_06139.loadedVariance`, `Papers.arxiv_2310_06139.unloadedVariance`:
  population-normalized (`d = n`) and Bessel-corrected (`d = n - 1`) variance estimators, ratio
  `(n - 1) / n`, limit `tendsto_loaded_unloaded_variance_ratio`, relative underestimation error
  `1 / n`, and threshold bounds for `n > 30` and `n > 150`.
- `Papers.arxiv_2310_06139.stdZScore`: `(x i - sampleMean x) / sampleStdDev x`, verified to
  have zero mean, unit variance, and unit standard deviation when `0 < sampleVariance x`.
- `Papers.arxiv_2310_06139.decomp_mean_add_centerVec`,
  `Papers.arxiv_2310_06139.affine_mean_eq`,
  `Papers.arxiv_2310_06139.affine_centerVec_eq`,
  `Papers.arxiv_2310_06139.angle_centerVec_affine_pos`,
  `Papers.arxiv_2310_06139.angle_centerVec_affine_neg`: affine decomposition and direction/angle
  preservation for the random component under `a + b * X`.
- `Papers.arxiv_2310_06139.empiricalCorrelation_eq_cos_angle`,
  `Papers.arxiv_2310_06139.abs_empiricalCorrelation_affine`: geometric cosine-of-angle
  representation of Pearson correlation on `EuclideanSpace ℝ ι` and affine modulus invariance.
- `Papers.arxiv_2310_06139.detCoeff`: coefficient of determination `r_{X,Y}^2 ∈ [0, 1]` and its
  affine invariance.
- `Papers.arxiv_2310_06139.hadamard_self_apply`: Hadamard product (`Matrix.hadamard`) and
  Hadamard square evaluation.

## Source correspondence

From `LinAlg.tex` (`arXiv:2310.06139v1`, Section 2):

- Subsection 2.1: `ProbabilityTheory.sampleMean`.
- Subsection 2.2: `ProbabilityTheory.centerVec`, `IsCentered`,
  `isCentered_centerVec`.
- Subsection 2.3: `loadedVariance`, `unloadedVariance`,
  `loadedVariance_eq_ratio_mul_unloadedVariance`, `tendsto_loaded_unloaded_variance_ratio`,
  `unloadedVariance_sub_loadedVariance_div`, `variance_rel_error_lt_of_gt_30`,
  `variance_rel_error_lt_of_gt_150`.
- Subsection 2.4: `ProbabilityTheory.sampleStdDev`, `sampleStdDev_eq_sqrt_sum`.
- Subsection 2.5 (standardized variable): `stdZScore`, `sampleVariance_stdZScore`,
  `sampleStdDev_stdZScore`.
- Subsection 2.6: `decomp_mean_add_centerVec`, `affine_mean_eq`,
  `affine_centerVec_eq`, `angle_centerVec_affine_pos`, `angle_centerVec_affine_neg`,
  `angle_centerVec_stdZScore`.
- Subsection 2.7:
  `empiricalCorrelation_eq_div_sum_sq`, `empiricalCorrelation_eq_cos_angle`,
  `abs_empiricalCorrelation_affine`.
- Subsection 2.8 (coefficient of determination): `detCoeff`, `detCoeff_nonneg`, `detCoeff_le_one`,
  `detCoeff_affine`.
- Subsection 2.9: `Matrix.hadamard`, `hadamard_apply_eq`,
  `hadamard_self_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06139

open Filter Matrix ProbabilityTheory Real InnerProductGeometry
open scoped RealInnerProductSpace Topology

section Section2Preliminaries

variable {ι : Type*} [Fintype ι]

/-! ### Subsections 2.1–2.2: Mean Value and Random Component -/

/-- A sample vector `x : ι → ℝ` is centered (a random component) when its empirical sample mean
vanishes (`sampleMean x = 0`). -/
@[expose] def IsCentered (x : ι → ℝ) : Prop :=
  sampleMean x = 0

lemma isCentered_def (x : ι → ℝ) : IsCentered x ↔ sampleMean x = 0 :=
  Iff.rfl

/-- Unfolding equivalence `IsCentered x ↔ sampleMean x = 0`. -/
@[simp, grind =]
lemma isCentered_iff (x : ι → ℝ) : IsCentered x ↔ sampleMean x = 0 :=
  Iff.rfl

/-- Every centered vector has coordinate sum equal to zero. -/
lemma IsCentered.sum_eq_zero {x : ι → ℝ} (hx : IsCentered x) : ∑ i : ι, x i = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [isCentered_iff, sampleMean_apply, div_eq_zero_iff] at hx
    exact hx.resolve_right hcard

/-- If `x` is centered (`IsCentered x`), then `centerVec x = x`. -/
lemma IsCentered.centerVec_eq {x : ι → ℝ} (hx : IsCentered x) : centerVec x = x := by
  ext i
  rw [centerVec_apply, (isCentered_iff x).mp hx, sub_zero]

/-- Any sample vector whose coordinates sum to zero is centered. -/
lemma isCentered_of_sum_eq_zero {x : ι → ℝ} (hx : ∑ i : ι, x i = 0) : IsCentered x := by
  rw [isCentered_iff, sampleMean_apply, hx, zero_div]

/-- The random component `centerVec x` of any variable `x` is centered (`sampleMean = 0`). -/
theorem isCentered_centerVec (x : ι → ℝ) : IsCentered (centerVec x) :=
  sampleMean_centerVec x

/-- For a centered vector `x`, `sampleVariance x = (∑ i, x i ^ 2) / n`. -/
lemma IsCentered.sampleVariance_eq {x : ι → ℝ} (hx : IsCentered x) :
    sampleVariance x = (∑ i : ι, x i ^ 2) / (Fintype.card ι : ℝ) := by
  rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, hx.centerVec_eq]

/-- For centered vectors `x, y`, `sampleCovariance x y = (∑ i, x i * y i) / n`. -/
lemma IsCentered.sampleCovariance_eq {x y : ι → ℝ} (hx : IsCentered x) (hy : IsCentered y) :
    sampleCovariance x y = (∑ i : ι, x i * y i) / (Fintype.card ι : ℝ) := by
  rw [sampleCovariance_eq_sum_centerVec, hx.centerVec_eq, hy.centerVec_eq]

/-! ### Subsections 2.3–2.4: Loaded vs. Unloaded Variance and Standard Deviation -/

/-- Loaded (population-normalized, `d = n`) variance estimator `sampleVariance`. -/
@[expose] noncomputable def loadedVariance (x : ι → ℝ) : ℝ :=
  sampleVariance x

lemma loadedVariance_def (x : ι → ℝ) : loadedVariance x = sampleVariance x :=
  rfl

@[simp, grind =]
lemma loadedVariance_eq (x : ι → ℝ) : loadedVariance x = sampleVariance x :=
  rfl

/-- Unloaded (Bessel-corrected, `d = n - 1`) variance estimator `unbiasedSampleVariance`. -/
@[expose] noncomputable def unloadedVariance (x : ι → ℝ) : ℝ :=
  unbiasedSampleVariance x

lemma unloadedVariance_def (x : ι → ℝ) : unloadedVariance x = unbiasedSampleVariance x :=
  rfl

@[simp, grind =]
lemma unloadedVariance_eq (x : ι → ℝ) : unloadedVariance x = unbiasedSampleVariance x :=
  rfl

/-- Subsection 2.3: loaded (`d = n`) vs. unloaded (`d = n - 1`) variance ratio
`v_loaded = ((n - 1) / n) * v_unloaded` for `2 ≤ n`. -/
theorem loadedVariance_eq_ratio_mul_unloadedVariance (hcard : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    loadedVariance x =
      (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * unloadedVariance x := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  rw [loadedVariance_eq, unloadedVariance_eq, unbiasedSampleVariance_eq_div_mul_sampleVariance]
  field_simp [hn_pos.ne', hm1_pos.ne']

/-- Subsection 2.3: asymptotic limit `lim_{n → ∞} (n - 1) / n = 1`. -/
theorem tendsto_loaded_unloaded_variance_ratio :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Relative underestimation error `(v_unloaded - v_loaded) / v_unloaded = 1 / n` when
`2 ≤ n` and `0 < unloadedVariance x`. -/
theorem unloadedVariance_sub_loadedVariance_div (hcard : 2 ≤ Fintype.card ι) {x : ι → ℝ}
    (hx : 0 < unloadedVariance x) :
    (unloadedVariance x - loadedVariance x) / unloadedVariance x =
      1 / (Fintype.card ι : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  rw [loadedVariance_eq_ratio_mul_unloadedVariance hcard x]
  have hne : unloadedVariance x ≠ 0 := hx.ne'
  field_simp [hn_pos.ne', hne]
  ring

/-- Subsection 2.3 threshold: for `n > 30`, the relative underestimation error `1 / n` is strictly
below `3.3% = 33 / 1000`. -/
theorem variance_rel_error_lt_of_gt_30 {n : ℕ} (hn : 30 < n) :
    (1 : ℝ) / (n : ℝ) < 33 / 1000 := by
  have hn31 : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 1000)]
  linarith

/-- Subsection 2.3 threshold: for `n > 150`, the relative underestimation error `1 / n` is strictly
below `0.67% = 67 / 10000`. -/
theorem variance_rel_error_lt_of_gt_150 {n : ℕ} (hn : 150 < n) :
    (1 : ℝ) / (n : ℝ) < 67 / 10000 := by
  have hn151 : (151 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 10000)]
  linarith

/-- Subsection 2.4: `sampleStdDev x = √((∑ i, centerVec x i ^ 2) / n)`. -/
theorem sampleStdDev_eq_sqrt_sum (x : ι → ℝ) :
    sampleStdDev x = √((∑ i : ι, centerVec x i ^ 2) / (Fintype.card ι : ℝ)) := by
  rw [sampleStdDev_def, sampleVariance_def, sampleCentralMoment_eq_sum_centerVec]

/-! ### Subsection 2.5: Standardized Random Variable (Unit Variance) -/

/-- Statistical standardization (`z`-score): `z_i = (x_i - \bar{x}) / s`, having sample mean `0`
and population-normalized variance `1` whenever `0 < sampleVariance x`. -/
@[expose] noncomputable def stdZScore (x : ι → ℝ) (i : ι) : ℝ :=
  centerVec x i / sampleStdDev x

lemma stdZScore_def (x : ι → ℝ) :
    stdZScore x = fun i ↦ centerVec x i / sampleStdDev x :=
  rfl

@[simp, grind =]
lemma stdZScore_apply (x : ι → ℝ) (i : ι) :
    stdZScore x i = centerVec x i / sampleStdDev x :=
  rfl

/-- Bridge between statistical standardization `stdZScore` (`s = √(v)`) and $\ell_2$
standardization `standardizeVec` (`‖x‖₂ = √n * s`): `stdZScore x i = √n * standardizeVec x i`. -/
lemma stdZScore_eq_sqrt_card_mul_standardizeVec (x : ι → ℝ) (i : ι) :
    stdZScore x i = √(Fintype.card ι : ℝ) * standardizeVec x i := by
  rw [stdZScore_apply, standardizeVec_apply, sampleStdDev_def,
    sampleVariance_eq_centeredL2Norm_sq_div,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (centeredL2Norm_nonneg x)]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : (Fintype.card ι : ℝ) = 0 := by simp
    rw [this, Real.sqrt_zero, zero_mul, div_zero, div_zero]
  · have hpos : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    field_simp [hpos.ne']

/-- Subsection 2.5: the standardized variable `stdZScore x` is centered (`sampleMean = 0`). -/
theorem isCentered_stdZScore (x : ι → ℝ) : IsCentered (stdZScore x) := by
  rw [isCentered_iff, sampleMean_apply, show (∑ i : ι, stdZScore x i) = 0 by
    simp_rw [stdZScore_apply, ← Finset.sum_div, sum_centerVec, zero_div], zero_div]

/-- Subsection 2.5: for any nonconstant variable (`0 < sampleVariance x`), `stdZScore x` has
sample variance `1`. -/
theorem sampleVariance_stdZScore {x : ι → ℝ} (hx : 0 < sampleVariance x) :
    sampleVariance (stdZScore x) = 1 := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  rw [(isCentered_stdZScore x).sampleVariance_eq]
  simp_rw [stdZScore_apply, div_pow, ← Finset.sum_div, div_div, mul_comm (sampleStdDev x ^ 2),
    ← div_div, sampleStdDev_sq]
  change sampleVariance x / sampleVariance x = 1
  exact div_self hx.ne'

/-- Subsection 2.5: for any nonconstant variable (`0 < sampleVariance x`), `stdZScore x` has
sample standard deviation `1`. -/
theorem sampleStdDev_stdZScore {x : ι → ℝ} (hx : 0 < sampleVariance x) :
    sampleStdDev (stdZScore x) = 1 := by
  rw [sampleStdDev_def, sampleVariance_stdZScore hx, Real.sqrt_one]

/-- Scalar-product identity `∑ i, stdZScore x i * stdZScore y i = n * empiricalCorrelation x y`. -/
lemma sum_stdZScore_mul_eq (x y : ι → ℝ) :
    ∑ i : ι, stdZScore x i * stdZScore y i =
      (Fintype.card ι : ℝ) * empiricalCorrelation x y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [empiricalCorrelation_of_isEmpty]
  · have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [empiricalCorrelation_def, sampleCovariance_eq_sum_centerVec]
    simp_rw [stdZScore_apply]
    have h1 : ∀ i : ι,
        centerVec x i / sampleStdDev x * (centerVec y i / sampleStdDev y) =
          (centerVec x i * centerVec y i) / (sampleStdDev x * sampleStdDev y) := fun _ ↦ by ring
    simp_rw [h1, ← Finset.sum_div]
    field_simp [hn_ne]

/-! ### Subsection 2.6: Linear Transformation of a Random Variable -/

/-- Subsection 2.6: decomposition `X = \bar{X} + x` (`x = centerVec X`). -/
theorem decomp_mean_add_centerVec (x : ι → ℝ) (i : ι) :
    x i = sampleMean x + centerVec x i := by
  rw [centerVec_apply]; ring

/-- Subsection 2.6: affine transformation mean
`sampleMean (a + b * X) = a + b * \bar{X}` when `ι` is nonempty. -/
theorem affine_mean_eq [Nonempty ι] (a b : ℝ) (x : ι → ℝ) :
    sampleMean (fun i ↦ a + b * x i) = a + b * sampleMean x := by
  rw [show (fun i ↦ a + b * x i) = (fun i ↦ b * x i + a) by ext i; ring,
    sampleMean_add_const, sampleMean_const_mul, add_comm]

/-- Subsection 2.6: affine transformation random component
`centerVec (a + b * X) = b * centerVec X`. -/
theorem affine_centerVec_eq (a b : ℝ) (x : ι → ℝ) :
    centerVec (fun i ↦ a + b * x i) = fun i ↦ b * centerVec x i := by
  rw [show (fun i ↦ a + b * x i) = (fun i ↦ b * x i + a) by ext i; ring,
    centerVec_add_const, centerVec_const_mul]

private lemma toLp_centerVec_ne_zero {x : ι → ℝ} (hx : 0 < sampleVariance x) :
    WithLp.toLp 2 (centerVec x) ≠ 0 := by
  intro h0
  have hc : ∀ i, centerVec x i = 0 := fun i ↦ congrArg (fun v ↦ v i) h0
  have hsum : ∑ i : ι, centerVec x i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [hc i, zero_pow two_ne_zero]
  have hvar0 : sampleVariance x = 0 := by
    rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, hsum, zero_div]
  exact hx.ne' hvar0

/-- Subsection 2.6: positive scaling (`b > 0`) of an affine transform preserves vector orientation
(`angle = 0` in `EuclideanSpace ℝ ι`) when `0 < sampleVariance x`. -/
theorem angle_centerVec_affine_pos {b : ℝ} (hb : 0 < b) (a : ℝ) {x : ι → ℝ}
    (hx : 0 < sampleVariance x) :
    angle (WithLp.toLp 2 (centerVec x))
      (WithLp.toLp 2 (centerVec (fun i ↦ a + b * x i))) = 0 := by
  have hsmul : WithLp.toLp 2 (centerVec (fun i ↦ a + b * x i)) =
      b • WithLp.toLp 2 (centerVec x) := by
    ext i
    rw [affine_centerVec_eq]
    rfl
  rw [hsmul, angle_smul_right_of_pos _ _ hb, angle_self (toLp_centerVec_ne_zero hx)]

/-- Subsection 2.6: negative scaling (`b < 0`) reverses orientation (`angle = π` in
`EuclideanSpace ℝ ι`) when `0 < sampleVariance x`. -/
theorem angle_centerVec_affine_neg {b : ℝ} (hb : b < 0) (a : ℝ) {x : ι → ℝ}
    (hx : 0 < sampleVariance x) :
    angle (WithLp.toLp 2 (centerVec x))
      (WithLp.toLp 2 (centerVec (fun i ↦ a + b * x i))) = π := by
  have hsmul : WithLp.toLp 2 (centerVec (fun i ↦ a + b * x i)) =
      b • WithLp.toLp 2 (centerVec x) := by
    ext i
    rw [affine_centerVec_eq]
    rfl
  rw [hsmul, angle_smul_right_of_neg _ _ hb,
    angle_self_neg_of_ne_zero (toLp_centerVec_ne_zero hx)]

/-- Standardization does not change the direction of the random vector (`angle = 0`) when
`0 < sampleVariance x`. -/
theorem angle_centerVec_stdZScore {x : ι → ℝ} (hx : 0 < sampleVariance x) :
    angle (WithLp.toLp 2 (centerVec x)) (WithLp.toLp 2 (stdZScore x)) = 0 := by
  have hσ : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hsmul : WithLp.toLp 2 (stdZScore x) =
      (sampleStdDev x)⁻¹ • WithLp.toLp 2 (centerVec x) := by
    ext i
    simp [stdZScore_apply, div_eq_inv_mul]
  rw [hsmul, angle_smul_right_of_pos _ _ (inv_pos.mpr hσ),
    angle_self (toLp_centerVec_ne_zero hx)]

/-! ### Subsection 2.7–2.8: Geometric Interpretation of Correlation and Coefficient of
Determination -/

/-- Subsection 2.7: `empiricalCorrelation` equals
`(∑ i, x̃_i ỹ_i) / (√(∑ i, x̃_i^2) * √(∑ i, ỹ_i^2))`. -/
theorem empiricalCorrelation_eq_div_sum_sq (x y : ι → ℝ) :
    empiricalCorrelation x y =
      (∑ i : ι, centerVec x i * centerVec y i) /
        (√(∑ i : ι, centerVec x i ^ 2) * √(∑ i : ι, centerVec y i ^ 2)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [empiricalCorrelation_of_isEmpty]
  · have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [empiricalCorrelation_def, sampleCovariance_eq_sum_centerVec, sampleStdDev_eq_sqrt_sum,
      sampleStdDev_eq_sqrt_sum, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsq : √(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    calc ((∑ i, centerVec x i * centerVec y i) / (Fintype.card ι : ℝ)) /
          (√(∑ i, centerVec x i ^ 2) / √(Fintype.card ι : ℝ) *
            (√(∑ i, centerVec y i ^ 2) / √(Fintype.card ι : ℝ)))
      _ = ((∑ i, centerVec x i * centerVec y i) / (Fintype.card ι : ℝ)) /
            ((√(∑ i, centerVec x i ^ 2) * √(∑ i, centerVec y i ^ 2)) / (Fintype.card ι : ℝ)) := by
          rw [div_mul_div_comm, hsq]
      _ = (∑ i, centerVec x i * centerVec y i) /
            (√(∑ i, centerVec x i ^ 2) * √(∑ i, centerVec y i ^ 2)) := by
          exact div_div_div_cancel_right₀ hn_pos.ne' _ _

/-- Subsection 2.7: Pearson correlation equals the cosine of the Euclidean
angle between the centered random components `centerVec x` and `centerVec y` in
`EuclideanSpace ℝ ι`. -/
theorem empiricalCorrelation_eq_cos_angle (x y : ι → ℝ) :
    empiricalCorrelation x y =
      Real.cos (angle (WithLp.toLp 2 (centerVec x)) (WithLp.toLp 2 (centerVec y))) := by
  rw [empiricalCorrelation_eq_div_sum_sq, InnerProductGeometry.cos_angle]
  have hinner :
      inner ℝ (WithLp.toLp 2 (centerVec x)) (WithLp.toLp 2 (centerVec y)) =
        ∑ i : ι, centerVec x i * centerVec y i := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, mul_comm]
  have hnormx : ‖WithLp.toLp 2 (centerVec x)‖ = √(∑ i : ι, centerVec x i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hnormy : ‖WithLp.toLp 2 (centerVec y)‖ = √(∑ i : ι, centerVec y i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hinner, hnormx, hnormy]

/-- Subsection 2.7: arbitrary nondegenerate affine transformations `(a₁ + b₁ X, a₂ + b₂ Y)`
preserve `|r_{X,Y}|`. -/
theorem abs_empiricalCorrelation_affine (a₁ a₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (x y : ι → ℝ) :
    |empiricalCorrelation (fun i ↦ a₁ + b₁ * x i) (fun i ↦ a₂ + b₂ * y i)| =
      |empiricalCorrelation x y| := by
  rw [show (fun i ↦ a₁ + b₁ * x i) = (fun i ↦ b₁ * x i + a₁) by ext i; ring,
    show (fun i ↦ a₂ + b₂ * y i) = (fun i ↦ b₂ * y i + a₂) by ext i; ring,
    empiricalCorrelation_add_const_left, empiricalCorrelation_add_const_right]
  rcases lt_or_gt_of_ne hb₁ with hb₁_neg | hb₁_pos
  · rcases lt_or_gt_of_ne hb₂ with hb₂_neg | hb₂_pos
    · rw [empiricalCorrelation_const_mul_neg_left hb₁_neg,
        empiricalCorrelation_const_mul_neg_right hb₂_neg, neg_neg]
    · rw [empiricalCorrelation_const_mul_neg_left hb₁_neg,
        empiricalCorrelation_const_mul_pos_right hb₂_pos, abs_neg]
  · rcases lt_or_gt_of_ne hb₂ with hb₂_neg | hb₂_pos
    · rw [empiricalCorrelation_const_mul_pos_left hb₁_pos,
        empiricalCorrelation_const_mul_neg_right hb₂_neg, abs_neg]
    · rw [empiricalCorrelation_const_mul_pos_left hb₁_pos,
        empiricalCorrelation_const_mul_pos_right hb₂_pos]

/-- Subsection 2.8: coefficient of determination `R^2 = r_{X,Y}^2`. -/
@[expose] noncomputable def detCoeff (x y : ι → ℝ) : ℝ :=
  empiricalCorrelation x y ^ 2

lemma detCoeff_def (x y : ι → ℝ) : detCoeff x y = empiricalCorrelation x y ^ 2 :=
  rfl

@[simp, grind =]
lemma detCoeff_eq (x y : ι → ℝ) : detCoeff x y = empiricalCorrelation x y ^ 2 :=
  rfl

/-- Subsection 2.8: `0 ≤ detCoeff x y`. -/
theorem detCoeff_nonneg (x y : ι → ℝ) : 0 ≤ detCoeff x y :=
  sq_nonneg _

/-- Subsection 2.8: `detCoeff x y ≤ 1`. -/
theorem detCoeff_le_one (x y : ι → ℝ) : detCoeff x y ≤ 1 := by
  rw [detCoeff_eq, ← sq_abs]
  have habs := abs_empiricalCorrelation_le_one x y
  nlinarith [abs_nonneg (empiricalCorrelation x y)]

/-- Subsection 2.8: affine transformations preserve the coefficient of determination. -/
theorem detCoeff_affine (a₁ a₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (x y : ι → ℝ) :
    detCoeff (fun i ↦ a₁ + b₁ * x i) (fun i ↦ a₂ + b₂ * y i) = detCoeff x y := by
  rw [detCoeff_eq, detCoeff_eq, ← sq_abs (empiricalCorrelation _ _),
    abs_empiricalCorrelation_affine a₁ a₂ hb₁ hb₂ x y, sq_abs]

/-! ### Subsection 2.9: Hadamard Product and Hadamard Square -/

/-- Subsection 2.9: entrywise Hadamard product evaluation
using `Mathlib`'s canonical `Matrix.hadamard` (`⊙`). -/
theorem hadamard_apply_eq {m n : Type*} (A B : Matrix m n ℝ) (i : m) (j : n) :
    (A ⊙ B) i j = A i j * B i j :=
  Matrix.hadamard_apply A B i j

/-- Subsection 2.9: entrywise Hadamard square evaluation `(A ⊙ A) i j = A i j ^ 2`. -/
theorem hadamard_self_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    (A ⊙ A) i j = A i j ^ 2 := by
  rw [Matrix.hadamard_apply, sq]

end Section2Preliminaries

end Papers.arxiv_2310_06139
