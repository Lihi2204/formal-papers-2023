module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Basic
public import Papers.arxiv_2309_13338.MainTheorems

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Complex Diophantine Approximation by Gaussian Rationals

Hausdorff dimension formulas for weighted-exponent liminf Diophantine approximation sets on the
closed complex fundamental square `[-1 / 2, 1 / 2] × [-1 / 2, 1 / 2] i ⊂ ℂ` by Gaussian rationals
`p / q ∈ [-1 / 2, 1 / 2] × [-1 / 2, 1 / 2] i` (`p, q ∈ GaussianInt`).

## Main declarations

- **Ambient square and Ahlfors-regular measure**:
  `Papers.arxiv_2309_13338.complexUnitSquare`,
  `Papers.arxiv_2309_13338.isCompact_complexUnitSquare`,
  `Papers.arxiv_2309_13338.completeSpace_complexUnitSquare`,
  `Papers.arxiv_2309_13338.totallyBounded_complexUnitSquare`,
  `Papers.arxiv_2309_13338.complexSquareMeasure`, and
  `Papers.arxiv_2309_13338.isOpenBallAhlforsRegularWith_complexSquareMeasure`.
- **Gaussian rational system**:
  `Papers.arxiv_2309_13338.gaussianRatSet`,
  `Papers.arxiv_2309_13338.zero_mem_gaussianRatSet`,
  `Papers.arxiv_2309_13338.isSeparatedBy_gaussianRatSet`, and
  `Papers.arxiv_2309_13338.exists_mem_gaussianRatSet_dist_le` (`κ = 2` covering).
- **Complex liminf approximation sets and exact Hausdorff dimension**:
  `Papers.arxiv_2309_13338.complexLiminfApproxSet`,
  `Papers.arxiv_2309_13338.eventuallyComplexLiminfApproxSet`,
  `Papers.arxiv_2309_13338.image_complexLiminfApproxSet_eq_liminfApproxSet`,
  `Papers.arxiv_2309_13338.image_eventuallyComplexLiminfApproxSet_eq_eventuallyLiminfApproxSet`,
  `Papers.arxiv_2309_13338.dimH_complexLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_eventuallyComplexLiminfApproxSet_eq`, and
  `Papers.arxiv_2309_13338.dimH_complexLiminfApproxSet_pow_two_witness`.

## Source correspondence

- `liminf_approximation.tex`: Section 2.3 (complex Diophantine
  approximation on the closed fundamental square `[-1 / 2, 1 / 2] × [-1 / 2, 1 / 2] i`).

## Formalization Notes

- In Section 2.3, the source defines `β(a + b i)` simultaneously as the Euclidean norm `‖a + b i‖`
  and its square `a ^ 2 + b ^ 2`; here we use the Euclidean norm `β(q) = ‖(q : ℂ)‖` so that
  `gaussianRatSet q` is `‖(q : ℂ)‖⁻¹`-separated.
- Because `gaussianRatSet q` is truncated to `complexUnitSquare`, it fails even weak maximality at
  boundary/corner points; instead we prove uniform covering with factor `κ = 2` via inward clamping
  and Hurwitz nearest-Gaussian-integer rounding (`HurwitzContFract.round`), applying the general
  `κ`-cover common-center theorem `dimH_liminfApproxSet_eq_of_cover_of_common_center` with `p₀ = 0`.
- The approximation radius `‖q_j‖ ^ (-(τ + 1))` corresponds to abstract-rational exponent `τ + 1`,
  requiring `0 < τ` and `τ + 1 < h_S` (rather than `1 < τ < h_S`), and uses
  `Filter.limsup (cumLogRatio ...) Filter.atTop` in place of `Filter.liminf`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

/-! ### Complex Fundamental Square and Open-Ball Ahlfors Regularity -/

section ComplexSquare

/-- The closed complex fundamental square `[-1 / 2, 1 / 2] × [-1 / 2, 1 / 2] i ⊂ ℂ`, realized as
`closure HurwitzContFract.square`. -/
@[expose] noncomputable def complexUnitSquare : Set ℂ :=
  closure HurwitzContFract.square

/-- Definitional equation for `complexUnitSquare`. -/
theorem complexUnitSquare_def :
    complexUnitSquare = closure HurwitzContFract.square := rfl

/-- Characterization of `complexUnitSquare` as the complex rectangle
`Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Icc (-1 / 2 : ℝ) (1 / 2)`. -/
theorem complexUnitSquare_eq_reProdIm :
    complexUnitSquare = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [complexUnitSquare_def, HurwitzContFract.closure_square]

/-- Coordinatewise characterization of membership in `complexUnitSquare`. -/
@[simp, grind =]
theorem mem_complexUnitSquare_iff {z : ℂ} :
    z ∈ complexUnitSquare ↔ -1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ -1 / 2 ≤ z.im ∧ z.im ≤ 1 / 2 := by
  rw [complexUnitSquare_eq_reProdIm, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- The origin `0 : ℂ` belongs to `complexUnitSquare`. -/
theorem zero_mem_complexUnitSquare : (0 : ℂ) ∈ complexUnitSquare := by
  rw [mem_complexUnitSquare_iff]
  norm_num

/-- `complexUnitSquare` is closed in `ℂ`. -/
theorem isClosed_complexUnitSquare : IsClosed complexUnitSquare := by
  rw [complexUnitSquare_def]
  exact isClosed_closure

/-- `complexUnitSquare` is Borel measurable in `ℂ`. -/
theorem measurableSet_complexUnitSquare : MeasurableSet complexUnitSquare :=
  isClosed_complexUnitSquare.measurableSet

/-- `complexUnitSquare` is compact in `ℂ`. -/
theorem isCompact_complexUnitSquare : IsCompact complexUnitSquare := by
  rw [complexUnitSquare_eq_reProdIm]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-- As a closed subspace of `ℂ`, `complexUnitSquare` is complete. -/
theorem completeSpace_complexUnitSquare : CompleteSpace complexUnitSquare :=
  isClosed_complexUnitSquare.completeSpace_coe

/-- As a compact metric space, `Set.univ : Set complexUnitSquare` is totally bounded. -/
theorem totallyBounded_complexUnitSquare : TotallyBounded (Set.univ : Set complexUnitSquare) := by
  have _ : CompactSpace complexUnitSquare :=
    isCompact_iff_compactSpace.mp isCompact_complexUnitSquare
  exact isCompact_univ.totallyBounded

/-- `complexUnitSquare` is nonempty (witnessed by `0`). -/
theorem nonempty_complexUnitSquare : Nonempty complexUnitSquare :=
  ⟨⟨0, zero_mem_complexUnitSquare⟩⟩

/-- Every element of `complexUnitSquare` has Euclidean norm at most `(√2)⁻¹`. -/
theorem norm_le_inv_sqrt_two_of_mem_complexUnitSquare {z : ℂ} (hz : z ∈ complexUnitSquare) :
    ‖z‖ ≤ (Real.sqrt 2)⁻¹ := by
  obtain ⟨hre1, hre2, him1, him2⟩ := mem_complexUnitSquare_iff.mp hz
  have hre_sq : z.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, hre2⟩) 2
  have him_sq : z.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, him2⟩) 2
  have hnorm_sq : ‖z‖ ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, inv_pow, Real.sq_sqrt (by norm_num)]
    linarith [sq z.re, sq z.im]
  nlinarith [norm_nonneg z, inv_nonneg.mpr (Real.sqrt_nonneg 2)]

/-- Pullback of planar Lebesgue measure on `ℂ` to `complexUnitSquare`. -/
@[expose] noncomputable def complexSquareMeasure : Measure complexUnitSquare :=
  (volume : Measure ℂ).comap Subtype.val

/-- Definitional equation for `complexSquareMeasure`. -/
theorem complexSquareMeasure_def :
    complexSquareMeasure = (volume : Measure ℂ).comap Subtype.val := rfl

/-- Evaluation of `complexSquareMeasure` on any subset `s : Set complexUnitSquare` equals the
planar Lebesgue measure of `Subtype.val '' s`. -/
@[simp, grind =]
theorem complexSquareMeasure_apply (s : Set complexUnitSquare) :
    complexSquareMeasure s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_complexUnitSquare).comap_apply volume s

private lemma volume_reProdIm {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (volume : Measure ℂ) (s ×ℂ t) = volume s * volume t := by
  have hpre : s ×ℂ t = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) := by
    ext z
    simp [Complex.mem_reProdIm]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((hs.prod ht).nullMeasurableSet)]
  change (volume.prod volume) (s ×ˢ t) = volume s * volume t
  exact Measure.prod_prod s t

/-- `complexSquareMeasure` is open-ball Ahlfors `(2, 4)`-regular up to scale `r₀ = 1`. -/
theorem isOpenBallAhlforsRegularWith_complexSquareMeasure :
    IsOpenBallAhlforsRegularWith complexSquareMeasure 2 4 1 := by
  rw [isOpenBallAhlforsRegularWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun x r hr hr1 ↦ ?_⟩
  rw [complexSquareMeasure_apply, Real.rpow_two]
  refine ⟨?_, ?_⟩
  · let x₀ : ℝ := if (x : ℂ).re ≤ 0 then (x : ℂ).re else (x : ℂ).re - r / 2
    let y₀ : ℝ := if (x : ℂ).im ≤ 0 then (x : ℂ).im else (x : ℂ).im - r / 2
    obtain ⟨hx_re1, hx_re2, hx_im1, hx_im2⟩ := mem_complexUnitSquare_iff.mp x.2
    have hsub : Set.Ioo x₀ (x₀ + r / 2) ×ℂ Set.Ioo y₀ (y₀ + r / 2) ⊆
        Subtype.val '' Metric.ball x r := by
      intro w hw
      rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hw
      obtain ⟨⟨hw_re1, hw_re2⟩, ⟨hw_im1, hw_im2⟩⟩ := hw
      have hw_re_bound : -1 / 2 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ |w.re - (x : ℂ).re| < r / 2 := by
        dsimp only [x₀] at hw_re1 hw_re2
        split_ifs at hw_re1 hw_re2 with hle
        · exact ⟨by linarith, by linarith, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
        · push Not at hle
          exact ⟨by linarith, by linarith, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
      have hw_im_bound : -1 / 2 ≤ w.im ∧ w.im ≤ 1 / 2 ∧ |w.im - (x : ℂ).im| < r / 2 := by
        dsimp only [y₀] at hw_im1 hw_im2
        split_ifs at hw_im1 hw_im2 with hle
        · exact ⟨by linarith, by linarith, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
        · push Not at hle
          exact ⟨by linarith, by linarith, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
      have hw_mem : w ∈ complexUnitSquare := mem_complexUnitSquare_iff.mpr
        ⟨hw_re_bound.1, hw_re_bound.2.1, hw_im_bound.1, hw_im_bound.2.1⟩
      refine ⟨⟨w, hw_mem⟩, Metric.mem_ball.mpr ?_, rfl⟩
      rw [Subtype.dist_eq, Complex.dist_eq]
      have hre_sq : (w - (x : ℂ)).re ^ 2 < (r / 2) ^ 2 := by
        rw [Complex.sub_re, ← sq_abs]
        exact pow_lt_pow_left₀ hw_re_bound.2.2 (abs_nonneg _) (by norm_num)
      have him_sq : (w - (x : ℂ)).im ^ 2 < (r / 2) ^ 2 := by
        rw [Complex.sub_im, ← sq_abs]
        exact pow_lt_pow_left₀ hw_im_bound.2.2 (abs_nonneg _) (by norm_num)
      have hnorm_sq : ‖w - (x : ℂ)‖ ^ 2 < r ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hr_sq : 0 < r ^ 2 := sq_pos_of_pos hr
        nlinarith [sq (w - (x : ℂ)).re, sq (w - (x : ℂ)).im]
      nlinarith [norm_nonneg (w - (x : ℂ))]
    calc ENNReal.ofReal (4⁻¹ * r ^ 2)
        = ENNReal.ofReal (r / 2) * ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
      _ = volume (Set.Ioo x₀ (x₀ + r / 2) ×ℂ Set.Ioo y₀ (y₀ + r / 2)) := by
          rw [volume_reProdIm measurableSet_Ioo measurableSet_Ioo,
            Real.volume_Ioo, Real.volume_Ioo]
          congr 2 <;> ring
      _ ≤ volume (Subtype.val '' Metric.ball x r) := measure_mono hsub
  · have hsub_up : Subtype.val '' Metric.ball x r ⊆
        Set.Ioo ((x : ℂ).re - r) ((x : ℂ).re + r) ×ℂ
          Set.Ioo ((x : ℂ).im - r) ((x : ℂ).im + r) := by
      rintro w ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Complex.dist_eq] at hy
      have hre : |((y : ℂ) - (x : ℂ)).re| < r := (Complex.abs_re_le_norm _).trans_lt hy
      have him : |((y : ℂ) - (x : ℂ)).im| < r := (Complex.abs_im_le_norm _).trans_lt hy
      rw [Complex.sub_re, abs_sub_lt_iff] at hre
      rw [Complex.sub_im, abs_sub_lt_iff] at him
      rw [Complex.mem_reProdIm]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    calc volume (Subtype.val '' Metric.ball x r)
        ≤ volume (Set.Ioo ((x : ℂ).re - r) ((x : ℂ).re + r) ×ℂ
            Set.Ioo ((x : ℂ).im - r) ((x : ℂ).im + r)) := measure_mono hsub_up
      _ = ENNReal.ofReal (((x : ℂ).re + r) - ((x : ℂ).re - r)) *
            ENNReal.ofReal (((x : ℂ).im + r) - ((x : ℂ).im - r)) := by
          rw [volume_reProdIm measurableSet_Ioo measurableSet_Ioo,
            Real.volume_Ioo, Real.volume_Ioo]
      _ = ENNReal.ofReal (4 * r ^ 2) := by
          rw [← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring

end ComplexSquare

/-! ### Gaussian Rational System, Separation, and `κ = 2` Covering -/

section GaussianRationalSystem

/-- The set of Gaussian rational points `p / q` lying in `complexUnitSquare`. -/
@[expose] noncomputable def gaussianRatSet (q : GaussianInt) : Set complexUnitSquare :=
  {z : complexUnitSquare | ∃ p : GaussianInt, (z : ℂ) = (p : ℂ) / (q : ℂ)}

/-- Definitional equation for `gaussianRatSet`. -/
theorem gaussianRatSet_def (q : GaussianInt) :
    gaussianRatSet q =
      {z : complexUnitSquare | ∃ p : GaussianInt, (z : ℂ) = (p : ℂ) / (q : ℂ)} := rfl

/-- Membership characterization for `gaussianRatSet`. -/
@[simp, grind =]
theorem mem_gaussianRatSet_iff {q : GaussianInt} {z : complexUnitSquare} :
    z ∈ gaussianRatSet q ↔ ∃ p : GaussianInt, (z : ℂ) = (p : ℂ) / (q : ℂ) := Iff.rfl

/-- The origin `0` belongs to `gaussianRatSet q` for every Gaussian integer `q`. -/
theorem zero_mem_gaussianRatSet (q : GaussianInt) :
    (⟨0, zero_mem_complexUnitSquare⟩ : complexUnitSquare) ∈ gaussianRatSet q :=
  ⟨0, by simp [GaussianInt.toComplex_zero]⟩

private lemma one_le_norm_of_ne_zero {a : GaussianInt} (ha : a ≠ 0) : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
  have hcoord : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (Zsqrtd.ext h.1 h.2)
  have hsq : (1 : ℝ) ≤ (a.re : ℝ) ^ 2 + (a.im : ℝ) ^ 2 := by
    rcases hcoord with hre | him
    · have h1 : (1 : ℝ) ≤ |(a.re : ℝ)| := by
        exact_mod_cast Int.one_le_abs hre
      have hre_sq : (1 : ℝ) ≤ (a.re : ℝ) ^ 2 := by
        rw [← sq_abs (a.re : ℝ)]
        nlinarith
      linarith [sq_nonneg (a.im : ℝ)]
    · have h1 : (1 : ℝ) ≤ |(a.im : ℝ)| := by
        exact_mod_cast Int.one_le_abs him
      have him_sq : (1 : ℝ) ≤ (a.im : ℝ) ^ 2 := by
        rw [← sq_abs (a.im : ℝ)]
        nlinarith
      linarith [sq_nonneg (a.re : ℝ)]
  have hnorm_sq : ‖(a : ℂ)‖ ^ 2 = (a.re : ℝ) ^ 2 + (a.im : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← GaussianInt.intCast_re,
      ← GaussianInt.intCast_im]
    ring
  nlinarith [norm_nonneg (a : ℂ)]

/-- For every nonzero Gaussian integer `q`, `gaussianRatSet q` is `‖(q : ℂ)‖⁻¹`-separated. -/
theorem isSeparatedBy_gaussianRatSet {q : GaussianInt} (hq : q ≠ 0) :
    Metric.IsSeparatedBy (‖(q : ℂ)‖)⁻¹ (gaussianRatSet q) := by
  have hqC : (q : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hq
  have hq_pos : 0 < ‖(q : ℂ)‖ := norm_pos_iff.mpr hqC
  rintro z₁ ⟨p₁, hp₁⟩ z₂ ⟨p₂, hp₂⟩ hne
  have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (Subtype.ext (by rw [hp₁, hp₂, h]))
  have hdiff_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hp_ne
  have hnum : (1 : ℝ) ≤ ‖((p₁ - p₂ : GaussianInt) : ℂ)‖ := one_le_norm_of_ne_zero hdiff_ne
  rw [Subtype.dist_eq, Complex.dist_eq, hp₁, hp₂, ← sub_div, ← GaussianInt.toComplex_sub,
    norm_div, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hnum hq_pos.le

private lemma clamp_mem_and_abs_sub_le {r t : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2)
    (ht_lo : -1 / 2 ≤ t) (ht_hi : t ≤ 1 / 2) :
    -1 / 2 + r ≤ max (-1 / 2 + r) (min (1 / 2 - r) t) ∧
      max (-1 / 2 + r) (min (1 / 2 - r) t) ≤ 1 / 2 - r ∧
      |max (-1 / 2 + r) (min (1 / 2 - r) t) - t| ≤ r := by
  have hmid : -1 / 2 + r ≤ 1 / 2 - r := by linarith
  refine ⟨le_max_left _ _, max_le hmid (min_le_left _ _), ?_⟩
  by_cases h1 : t ≤ -1 / 2 + r
  · have hmin : min (1 / 2 - r) t = t := min_eq_right (h1.trans hmid)
    rw [hmin, max_eq_left h1, abs_le]
    exact ⟨by linarith, by linarith⟩
  · push Not at h1
    by_cases h2 : t ≤ 1 / 2 - r
    · have hmin : min (1 / 2 - r) t = t := min_eq_right h2
      rw [hmin, max_eq_right h1.le, sub_self, abs_zero]
      exact hr_pos.le
    · push Not at h2
      have hmin : min (1 / 2 - r) t = 1 / 2 - r := min_eq_left h2.le
      rw [hmin, max_eq_right hmid, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Uniform `κ = 2` covering property for `gaussianRatSet q`: for every nonzero Gaussian integer
`q` and every `z ∈ complexUnitSquare`, there exists `w ∈ gaussianRatSet q` within distance
`2 * ‖(q : ℂ)‖⁻¹` of `z`. -/
theorem exists_mem_gaussianRatSet_dist_le {q : GaussianInt} (hq : q ≠ 0) (z : complexUnitSquare) :
    ∃ w ∈ gaussianRatSet q, dist w z ≤ 2 * (‖(q : ℂ)‖)⁻¹ := by
  have hqC : (q : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hq
  have hq_pos : 0 < ‖(q : ℂ)‖ := norm_pos_iff.mpr hqC
  by_cases hq_small : ‖(q : ℂ)‖ < Real.sqrt 2
  · refine ⟨⟨0, zero_mem_complexUnitSquare⟩, zero_mem_gaussianRatSet q, ?_⟩
    rw [Subtype.dist_eq, Complex.dist_eq, zero_sub, norm_neg]
    have hz_le := norm_le_inv_sqrt_two_of_mem_complexUnitSquare z.2
    have hinv_lt : (Real.sqrt 2)⁻¹ < (‖(q : ℂ)‖)⁻¹ :=
      inv_strictAnti₀ hq_pos hq_small
    linarith [inv_nonneg.mpr hq_pos.le]
  · push Not at hq_small
    let r : ℝ := (Real.sqrt 2)⁻¹ * (‖(q : ℂ)‖)⁻¹
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hr_pos : 0 < r := mul_pos (inv_pos.mpr hsqrt2_pos) (inv_pos.mpr hq_pos)
    have hr_le : r ≤ 1 / 2 := by
      have hinv_le : (‖(q : ℂ)‖)⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
        inv_anti₀ hsqrt2_pos hq_small
      have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num), inv_eq_one_div]
      calc r ≤ (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr hsqrt2_pos.le)
        _ = 1 / 2 := hsq
    obtain ⟨hz_re1, hz_re2, hz_im1, hz_im2⟩ := mem_complexUnitSquare_iff.mp z.2
    let x₀ : ℝ := max (-1 / 2 + r) (min (1 / 2 - r) (z : ℂ).re)
    let y₀ : ℝ := max (-1 / 2 + r) (min (1 / 2 - r) (z : ℂ).im)
    have hx₀ : -1 / 2 + r ≤ x₀ ∧ x₀ ≤ 1 / 2 - r ∧ |x₀ - (z : ℂ).re| ≤ r :=
      clamp_mem_and_abs_sub_le hr_pos hr_le hz_re1 hz_re2
    have hy₀ : -1 / 2 + r ≤ y₀ ∧ y₀ ≤ 1 / 2 - r ∧ |y₀ - (z : ℂ).im| ≤ r :=
      clamp_mem_and_abs_sub_le hr_pos hr_le hz_im1 hz_im2
    let z₀ : ℂ := ⟨x₀, y₀⟩
    have hz₀_dist : ‖z₀ - (z : ℂ)‖ ≤ (‖(q : ℂ)‖)⁻¹ := by
      have hre_sq : (z₀.re - (z : ℂ).re) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx₀.2.2 2
      have him_sq : (z₀.im - (z : ℂ).im) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy₀.2.2 2
      have hnorm_sq : ‖z₀ - (z : ℂ)‖ ^ 2 ≤ ((‖(q : ℂ)‖)⁻¹) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        have hr_sq : 2 * r ^ 2 = ((‖(q : ℂ)‖)⁻¹) ^ 2 := by
          dsimp only [r]
          rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
          ring
        linarith
      nlinarith [norm_nonneg (z₀ - (z : ℂ)), inv_nonneg.mpr hq_pos.le]
    let p : GaussianInt := HurwitzContFract.round ((q : ℂ) * z₀)
    let w : ℂ := (p : ℂ) / (q : ℂ)
    have hw_dist_z₀ : ‖w - z₀‖ ≤ r := by
      have hround := HurwitzContFract.norm_sub_round_le_inv_sqrt_two ((q : ℂ) * z₀)
      have hrew : w - z₀ = -(((q : ℂ) * z₀ - (p : ℂ)) / (q : ℂ)) := by
        dsimp only [w]
        field_simp [hqC]
        ring
      rw [hrew, norm_neg, norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hround (inv_nonneg.mpr hq_pos.le)
    have hw_mem : w ∈ complexUnitSquare := by
      have hre_abs : |w.re - x₀| ≤ r := (Complex.abs_re_le_norm (w - z₀)).trans hw_dist_z₀
      have him_abs : |w.im - y₀| ≤ r := (Complex.abs_im_le_norm (w - z₀)).trans hw_dist_z₀
      rw [abs_le] at hre_abs him_abs
      exact mem_complexUnitSquare_iff.mpr
        ⟨by linarith [hx₀.1], by linarith [hx₀.2.1], by linarith [hy₀.1], by linarith [hy₀.2.1]⟩
    refine ⟨⟨w, hw_mem⟩, ⟨p, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, Complex.dist_eq]
    have htri : ‖w - (z : ℂ)‖ ≤ ‖w - z₀‖ + ‖z₀ - (z : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub w z₀ z
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_sqrt_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
    have hsum_le : r + (‖(q : ℂ)‖)⁻¹ ≤ 2 * (‖(q : ℂ)‖)⁻¹ := by
      have hr_le_inv : r ≤ (‖(q : ℂ)‖)⁻¹ := by
        dsimp only [r]
        calc (Real.sqrt 2)⁻¹ * (‖(q : ℂ)‖)⁻¹ ≤ 1 * (‖(q : ℂ)‖)⁻¹ :=
              mul_le_mul_of_nonneg_right hinv_sqrt_lt.le (inv_nonneg.mpr hq_pos.le)
          _ = (‖(q : ℂ)‖)⁻¹ := one_mul _
      linarith
    linarith

end GaussianRationalSystem

/-! ### Complex Liminf Approximation Sets and Bridges to `liminfApproxSet` -/

section ComplexLiminfSets

/-- Complex liminf Diophantine approximation set `𝔚_ℂ^S(τ)` on `complexUnitSquare`: points
`z ∈ complexUnitSquare` admitting at every level `j : ℕ` a Gaussian rational
`p / S j ∈ complexUnitSquare` within distance `‖S j‖ ^ (-(τ + 1))`. -/
@[expose] noncomputable def complexLiminfApproxSet (S : ℕ → GaussianInt) (τ : ℝ) :
    Set complexUnitSquare :=
  {z : complexUnitSquare | ∀ j : ℕ, ∃ p : GaussianInt,
    ((p : ℂ) / (S j : ℂ)) ∈ complexUnitSquare ∧
    ‖(z : ℂ) - (p : ℂ) / (S j : ℂ)‖ < ‖(S j : ℂ)‖ ^ (-(τ + 1))}

/-- Definitional equation for `complexLiminfApproxSet`. -/
theorem complexLiminfApproxSet_def (S : ℕ → GaussianInt) (τ : ℝ) :
    complexLiminfApproxSet S τ =
      {z : complexUnitSquare | ∀ j : ℕ, ∃ p : GaussianInt,
        ((p : ℂ) / (S j : ℂ)) ∈ complexUnitSquare ∧
        ‖(z : ℂ) - (p : ℂ) / (S j : ℂ)‖ < ‖(S j : ℂ)‖ ^ (-(τ + 1))} := rfl

/-- Membership characterization for `complexLiminfApproxSet`. -/
@[simp, grind =]
theorem mem_complexLiminfApproxSet_iff {S : ℕ → GaussianInt} {τ : ℝ} {z : complexUnitSquare} :
    z ∈ complexLiminfApproxSet S τ ↔
      ∀ j : ℕ, ∃ p : GaussianInt, ((p : ℂ) / (S j : ℂ)) ∈ complexUnitSquare ∧
        ‖(z : ℂ) - (p : ℂ) / (S j : ℂ)‖ < ‖(S j : ℂ)‖ ^ (-(τ + 1)) := Iff.rfl

/-- Eventually-liminf complex Diophantine approximation set on `complexUnitSquare`: points
`z ∈ complexUnitSquare` admitting for all sufficiently large `j : ℕ` a Gaussian rational
`p / S j ∈ complexUnitSquare` within distance `‖S j‖ ^ (-(τ + 1))`. -/
@[expose] noncomputable def eventuallyComplexLiminfApproxSet (S : ℕ → GaussianInt) (τ : ℝ) :
    Set complexUnitSquare :=
  {z : complexUnitSquare | ∀ᶠ j in Filter.atTop, ∃ p : GaussianInt,
    ((p : ℂ) / (S j : ℂ)) ∈ complexUnitSquare ∧
    ‖(z : ℂ) - (p : ℂ) / (S j : ℂ)‖ < ‖(S j : ℂ)‖ ^ (-(τ + 1))}

/-- Definitional equation for `eventuallyComplexLiminfApproxSet`. -/
theorem eventuallyComplexLiminfApproxSet_def (S : ℕ → GaussianInt) (τ : ℝ) :
    eventuallyComplexLiminfApproxSet S τ =
      {z : complexUnitSquare | ∀ᶠ j in Filter.atTop, ∃ p : GaussianInt,
        ((p : ℂ) / (S j : ℂ)) ∈ complexUnitSquare ∧
        ‖(z : ℂ) - (p : ℂ) / (S j : ℂ)‖ < ‖(S j : ℂ)‖ ^ (-(τ + 1))} := rfl

/-- Membership characterization for `eventuallyComplexLiminfApproxSet`. -/
@[simp, grind =]
theorem mem_eventuallyComplexLiminfApproxSet_iff {S : ℕ → GaussianInt} {τ : ℝ}
    {z : complexUnitSquare} :
    z ∈ eventuallyComplexLiminfApproxSet S τ ↔
      ∀ᶠ j in Filter.atTop, ∃ p : GaussianInt, ((p : ℂ) / (S j : ℂ)) ∈ complexUnitSquare ∧
        ‖(z : ℂ) - (p : ℂ) / (S j : ℂ)‖ < ‖(S j : ℂ)‖ ^ (-(τ + 1)) := Iff.rfl

/-- Inclusion `complexLiminfApproxSet S τ ⊆ eventuallyComplexLiminfApproxSet S τ`. -/
theorem complexLiminfApproxSet_subset_eventuallyComplexLiminfApproxSet
    (S : ℕ → GaussianInt) (τ : ℝ) :
    complexLiminfApproxSet S τ ⊆ eventuallyComplexLiminfApproxSet S τ :=
  fun _ hz ↦ Filter.Eventually.of_forall (mem_complexLiminfApproxSet_iff.mp hz)

private lemma isometry_constUnit :
    Isometry (fun z : complexUnitSquare ↦ fun _ : Unit ↦ z) :=
  Isometry.of_dist_eq fun z₁ z₂ ↦
    le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun _ ↦ le_rfl)
      (dist_le_pi_dist (fun _ : Unit ↦ z₁) (fun _ : Unit ↦ z₂) ())

private lemma mem_coordLayer_gaussianRatSet_iff {q : GaussianInt} {e : ℝ}
    {z : complexUnitSquare} :
    z ∈ coordLayer (fun q : GaussianInt ↦ ‖(q : ℂ)‖) gaussianRatSet q e ↔
      ∃ p : GaussianInt, ((p : ℂ) / (q : ℂ)) ∈ complexUnitSquare ∧
        ‖(z : ℂ) - (p : ℂ) / (q : ℂ)‖ < ‖(q : ℂ)‖ ^ (-e) := by
  rw [mem_coordLayer_iff]
  constructor
  · rintro ⟨w, ⟨p, hp⟩, hdist⟩
    rw [Subtype.dist_eq, Complex.dist_eq, hp] at hdist
    exact ⟨p, hp ▸ w.2, hdist⟩
  · rintro ⟨p, hw, hdist⟩
    refine ⟨⟨(p : ℂ) / (q : ℂ), hw⟩, ⟨p, rfl⟩, ?_⟩
    rwa [Subtype.dist_eq, Complex.dist_eq]

/-- Isometric identification of `complexLiminfApproxSet S τ` with the `Unit`-indexed product
`liminfApproxSet` for `gaussianRatSet`. -/
theorem image_complexLiminfApproxSet_eq_liminfApproxSet (S : ℕ → GaussianInt) (τ : ℝ) :
    (fun z : complexUnitSquare ↦ fun _ : Unit ↦ z) '' complexLiminfApproxSet S τ =
      liminfApproxSet (fun q : GaussianInt ↦ ‖(q : ℂ)‖) (fun _ : Unit ↦ gaussianRatSet) S
        (fun _ : Unit ↦ τ + 1) := by
  ext x
  simp only [Set.mem_image, mem_complexLiminfApproxSet_iff, mem_liminfApproxSet_iff,
    mem_prodLayer_iff, mem_coordLayer_gaussianRatSet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩ j _
    exact hz j
  · intro hx
    refine ⟨x (), fun j ↦ hx j (), ?_⟩
    ext u
    cases u
    rfl

/-- Isometric identification of `eventuallyComplexLiminfApproxSet S τ` with the `Unit`-indexed
product `eventuallyLiminfApproxSet` for `gaussianRatSet`. -/
theorem image_eventuallyComplexLiminfApproxSet_eq_eventuallyLiminfApproxSet
    (S : ℕ → GaussianInt) (τ : ℝ) :
    (fun z : complexUnitSquare ↦ fun _ : Unit ↦ z) '' eventuallyComplexLiminfApproxSet S τ =
      eventuallyLiminfApproxSet (fun q : GaussianInt ↦ ‖(q : ℂ)‖)
        (fun _ : Unit ↦ gaussianRatSet) S (fun _ : Unit ↦ τ + 1) := by
  ext x
  simp only [Set.mem_image, mem_eventuallyComplexLiminfApproxSet_iff,
    mem_eventuallyLiminfApproxSet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    filter_upwards [hz] with j hj
    exact mem_prodLayer_iff.mpr fun _ ↦ mem_coordLayer_gaussianRatSet_iff.mpr hj
  · intro hx
    refine ⟨x (), ?_, by ext u; cases u; rfl⟩
    filter_upwards [hx] with j hj
    exact mem_coordLayer_gaussianRatSet_iff.mp ((mem_prodLayer_iff.mp hj) ())

end ComplexLiminfSets

/-! ### Exact Hausdorff Dimension Theorems for Complex Diophantine Approximation -/

section ComplexMainTheorems

/-- Exact Hausdorff dimension of the complex liminf Diophantine approximation set
`complexLiminfApproxSet S τ`: if `S : ℕ → GaussianInt` consists of nonzero Gaussian integers with
`1 < ‖(S 0 : ℂ)‖`, uniform logarithmic growth ratio `h_S ≤ growthRatio (fun k ↦ ‖(S k : ℂ)‖) j`
for all `j`, `0 < τ`, and `τ + 1 < h_S`, then
`dimH (complexLiminfApproxSet S τ) = ENNReal.ofReal ((2 / (τ + 1)) * (1 - α_S * τ))` where
`α_S = Filter.limsup (cumLogRatio (fun k ↦ ‖(S k : ℂ)‖)) Filter.atTop`. -/
theorem dimH_complexLiminfApproxSet_eq {S : ℕ → GaussianInt} {τ h_S : ℝ}
    (hS_ne : ∀ j, S j ≠ 0) (hS₀ : 1 < ‖(S 0 : ℂ)‖)
    (hτ_pos : 0 < τ) (hτ_lt : τ + 1 < h_S)
    (hgrowth : ∀ j, h_S ≤ growthRatio (fun k ↦ ‖(S k : ℂ)‖) j) :
    dimH (complexLiminfApproxSet S τ) =
      ENNReal.ofReal ((2 / (τ + 1)) *
        (1 - Filter.limsup (cumLogRatio (fun k ↦ ‖(S k : ℂ)‖)) Filter.atTop * τ)) := by
  have _ : CompleteSpace complexUnitSquare := completeSpace_complexUnitSquare
  have hS_pos : ∀ j, 0 < ‖(S j : ℂ)‖ := fun j ↦
    norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr (hS_ne j))
  have hmain := dimH_liminfApproxSet_eq_of_cover_of_common_center
    (ι := Unit) (𝒩 := GaussianInt) (F := fun _ ↦ complexUnitSquare)
    (fun _ ↦ totallyBounded_complexUnitSquare)
    (μ := fun _ ↦ complexSquareMeasure) (δ := fun _ ↦ 2) (C := fun _ ↦ 4) (r₀ := fun _ ↦ 1)
    (fun _ ↦ isOpenBallAhlforsRegularWith_complexSquareMeasure)
    (β := fun q : GaussianInt ↦ ‖(q : ℂ)‖) (P := fun _ ↦ gaussianRatSet)
    (S := S) (τ := fun _ ↦ τ + 1) (h := h_S) (κ := 2)
    zero_lt_two hS_pos hS₀
    (Filter.Eventually.of_forall fun j _ ↦
      ⟨isSeparatedBy_gaussianRatSet (hS_ne j), exists_mem_gaussianRatSet_dist_le (hS_ne j)⟩)
    (fun _ ↦ by linarith) (fun _ ↦ hτ_lt) hgrowth
    (p₀ := fun _ ↦ ⟨0, zero_mem_complexUnitSquare⟩)
    (fun j _ ↦ zero_mem_gaussianRatSet (S j))
  rw [← isometry_constUnit.dimH_image (complexLiminfApproxSet S τ),
    image_complexLiminfApproxSet_eq_liminfApproxSet, hmain, liminfDimFormula_unique]
  have hcomp :
      ((fun q : GaussianInt ↦ ‖(q : ℂ)‖) ∘ S) = fun k ↦ ‖(S k : ℂ)‖ := rfl
  rw [hcomp]
  congr 2
  ring

/-- Exact Hausdorff dimension of the eventually-liminf complex Diophantine approximation set
`eventuallyComplexLiminfApproxSet S τ` under asymptotic lower bound
`h_S ≤ Filter.liminf (growthRatio (fun k ↦ ‖(S k : ℂ)‖)) Filter.atTop`, `∀ᶠ j, 1 < ‖(S j : ℂ)‖`,
`0 < τ`, and `τ + 1 < h_S`. -/
theorem dimH_eventuallyComplexLiminfApproxSet_eq {S : ℕ → GaussianInt} {τ h_S : ℝ}
    (hS_one : ∀ᶠ j in Filter.atTop, 1 < ‖(S j : ℂ)‖)
    (hτ_pos : 0 < τ) (hτ_lt : τ + 1 < h_S)
    (hlim : h_S ≤ Filter.liminf (growthRatio (fun k ↦ ‖(S k : ℂ)‖)) Filter.atTop) :
    dimH (eventuallyComplexLiminfApproxSet S τ) =
      ENNReal.ofReal ((2 / (τ + 1)) *
        (1 - Filter.limsup (cumLogRatio (fun k ↦ ‖(S k : ℂ)‖)) Filter.atTop * τ)) := by
  have _ : CompleteSpace complexUnitSquare := completeSpace_complexUnitSquare
  have _ : Nonempty complexUnitSquare := nonempty_complexUnitSquare
  have hS_ne : ∀ᶠ j in Filter.atTop, S j ≠ 0 :=
    hS_one.mono fun j hj ↦
      GaussianInt.toComplex_eq_zero.not.mp (norm_pos_iff.mp (zero_lt_one.trans hj))
  have hmain := dimH_eventuallyLiminfApproxSet_eq_of_cover_of_le_liminf
    (ι := Unit) (𝒩 := GaussianInt) (F := fun _ ↦ complexUnitSquare)
    (fun _ ↦ totallyBounded_complexUnitSquare)
    (μ := fun _ ↦ complexSquareMeasure) (δ := fun _ ↦ 2) (C := fun _ ↦ 4) (r₀ := fun _ ↦ 1)
    (fun _ ↦ isOpenBallAhlforsRegularWith_complexSquareMeasure)
    (β := fun q : GaussianInt ↦ ‖(q : ℂ)‖) (P := fun _ ↦ gaussianRatSet)
    (S := S) (τ := fun _ ↦ τ + 1) (h := h_S) (κ := 2)
    zero_lt_two hS_one
    (hS_ne.mono fun j hj _ ↦
      ⟨isSeparatedBy_gaussianRatSet hj, exists_mem_gaussianRatSet_dist_le hj⟩)
    (fun _ ↦ by linarith) (fun _ ↦ hτ_lt) hlim
  rw [← isometry_constUnit.dimH_image (eventuallyComplexLiminfApproxSet S τ),
    image_eventuallyComplexLiminfApproxSet_eq_eventuallyLiminfApproxSet, hmain,
    liminfDimFormula_unique]
  have hcomp :
      ((fun q : GaussianInt ↦ ‖(q : ℂ)‖) ∘ S) = fun k ↦ ‖(S k : ℂ)‖ := rfl
  rw [hcomp]
  congr 2
  ring

/-- Convergent-growth-ratio specialization of `dimH_eventuallyComplexLiminfApproxSet_eq`: when
`growthRatio (fun k ↦ ‖(S k : ℂ)‖)` converges to `k` with `τ + 1 < k` and `0 < τ`, the Hausdorff
dimension equals `ENNReal.ofReal ((2 / (τ + 1)) * (1 - τ / (k - 1)))`. -/
theorem dimH_eventuallyComplexLiminfApproxSet_eq_of_tendsto {S : ℕ → GaussianInt} {τ k : ℝ}
    (hS_one : ∀ᶠ j in Filter.atTop, 1 < ‖(S j : ℂ)‖)
    (hτ_pos : 0 < τ) (hτ_lt : τ + 1 < k)
    (htend : Filter.Tendsto (growthRatio (fun j ↦ ‖(S j : ℂ)‖)) Filter.atTop (𝓝 k)) :
    dimH (eventuallyComplexLiminfApproxSet S τ) =
      ENNReal.ofReal ((2 / (τ + 1)) * (1 - τ / (k - 1))) := by
  have hk : 1 < k := by linarith
  have hlim : k ≤ Filter.liminf (growthRatio (fun j ↦ ‖(S j : ℂ)‖)) Filter.atTop :=
    htend.liminf_eq.ge
  rw [dimH_eventuallyComplexLiminfApproxSet_eq hS_one hτ_pos hτ_lt hlim,
    limsup_cumLogRatio_eq_of_tendsto_growthRatio hk hS_one htend]
  congr 2
  ring

/-- Explicit joint non-vacuity witness for `dimH_complexLiminfApproxSet_eq` using
`S j = ((2 ^ (2 ^ j) : ℕ) : GaussianInt)` (`‖S j‖ = 2 ^ (2 ^ j)`, constant growth ratio `2`,
`α_S = 1`) and `τ = 1 / 2` (`0 < τ`, `τ + 1 < 2`), yielding exact Hausdorff dimension `2 / 3`. -/
theorem dimH_complexLiminfApproxSet_pow_two_witness :
    let S : ℕ → GaussianInt := fun j ↦ ((2 ^ (2 ^ j) : ℕ) : GaussianInt)
    (∀ j, S j ≠ 0) ∧
    1 < ‖(S 0 : ℂ)‖ ∧
    (∀ j, (2 : ℝ) ≤ growthRatio (fun k ↦ ‖(S k : ℂ)‖) j) ∧
    Filter.limsup (cumLogRatio (fun k ↦ ‖(S k : ℂ)‖)) Filter.atTop = 1 ∧
    dimH (complexLiminfApproxSet S (1 / 2)) = ENNReal.ofReal (2 / 3) ∧
    (complexLiminfApproxSet S (1 / 2)).Nonempty := by
  intro S
  have hnorm : ∀ j, ‖(S j : ℂ)‖ = (2 : ℝ) ^ (2 ^ j) := fun j ↦ by
    dsimp only [S]
    have hcoe : (((2 ^ (2 ^ j) : ℕ) : GaussianInt) : ℂ) = ((2 ^ (2 ^ j) : ℕ) : ℂ) :=
      map_natCast GaussianInt.toComplex (2 ^ (2 ^ j))
    rw [hcoe, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hS_ne : ∀ j, S j ≠ 0 := fun j ↦ by
    have hpos : 0 < ‖(S j : ℂ)‖ := by rw [hnorm]; positivity
    exact GaussianInt.toComplex_eq_zero.not.mp (norm_pos_iff.mp hpos)
  have hS₀ : 1 < ‖(S 0 : ℂ)‖ := by rw [hnorm]; norm_num
  have hgrow_eq : ∀ j, growthRatio (fun k ↦ ‖(S k : ℂ)‖) j = 2 := fun j ↦ by
    rw [growthRatio_def, hnorm, hnorm, Real.log_pow, Real.log_pow, pow_succ', Nat.cast_mul,
      Nat.cast_ofNat, mul_div_mul_right _ _ (Real.log_pos one_lt_two).ne']
    have h2 : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h2]
  have hS_one : ∀ᶠ j in Filter.atTop, 1 < ‖(S j : ℂ)‖ := Filter.Eventually.of_forall fun j ↦ by
    rw [hnorm]
    exact one_lt_pow₀ one_lt_two (by positivity : 2 ^ j ≠ 0)
  have hlimsup : Filter.limsup (cumLogRatio (fun k ↦ ‖(S k : ℂ)‖)) Filter.atTop = 1 := by
    simpa only [show (1 : ℝ) / (2 - 1) = 1 by norm_num] using
      limsup_cumLogRatio_eq_of_tendsto_growthRatio one_lt_two hS_one
        (tendsto_const_nhds.congr fun j ↦ (hgrow_eq j).symm)
  have hdim : dimH (complexLiminfApproxSet S (1 / 2)) = ENNReal.ofReal (2 / 3) := by
    rw [dimH_complexLiminfApproxSet_eq hS_ne hS₀ (by norm_num) (by norm_num)
      (fun j ↦ (hgrow_eq j).ge), hlimsup]
    congr 1
    norm_num
  have hne : (complexLiminfApproxSet S (1 / 2)).Nonempty := by
    refine ⟨⟨0, zero_mem_complexUnitSquare⟩, mem_complexLiminfApproxSet_iff.mpr fun j ↦ ?_⟩
    refine ⟨0, ?_, ?_⟩
    · simpa [GaussianInt.toComplex_zero] using zero_mem_complexUnitSquare
    · rw [GaussianInt.toComplex_zero, zero_div, sub_zero, norm_zero]
      have hpos : 0 < ‖(S j : ℂ)‖ :=
        norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr (hS_ne j))
      exact Real.rpow_pos_of_pos hpos _
  exact ⟨hS_ne, hS₀, fun j ↦ (hgrow_eq j).ge, hlimsup, hdim, hne⟩

end ComplexMainTheorems

end Papers.arxiv_2309_13338
