module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Zapf, Johannes Haubner, Lukas
   Baumgärtner, Stephan Schmidt, "Medical Image Registration Using Optimal Control of a Linear
   Hyperbolic Transport Equation with a DG Discretization", arXiv:2305.03020,
   https://arxiv.org/abs/2305.03020, DOI: https://doi.org/10.1137/23m1570727. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Reduced Optimal Control Objective, Huber Loss, and Tukey Biweight Discrepancy

Formalizes Sections 3, 3.1, 3.1.1, and the Tukey discrepancy norm of Section 3.4 of Zapf,
Haubner, Baumgärtner, and Schmidt (`arXiv:2305.03020`), proved under standard Lean axioms:

1. **Huber loss & reduced optimal control objective (`\eqref{eq:huber}`,
   `\eqref{eq:data-discrepancy}`, `\eqref{eq::reducedfunctional}`, `\eqref{general_opt_prob}`,
   `\eqref{optprob::reduced}`)**: `huberLoss`, `huberLossDeriv`, `hasDerivAt_huberLoss`,
   `contDiff_huberLoss`, `abs_huberLoss_taylor_le`, `convexOn_huberLoss`,
   `huberLoss_eq_mul_variationalHuberLoss`, `dataDiscrepancy`, `convexOn_dataDiscrepancy`,
   `convexOn_dataDiscrepancy_Lp`, `dataDiscrepancyFDeriv`, `hasFDerivAt_dataDiscrepancy_Lp`,
   `velocityL2Reg`, `admissibleNormalVelocitySet`, `admissibleNormalVelocitySet_timeDep`,
   `reducedRegistrationFunctional`, and `generalRegistrationFunctional`.
2. **Tukey's biweight loss and discrepancy norm (Sections 3.1.1 and 3.4,
   Table `\ref{tab:errornorm}`)**: `tukeyBiweight`, `tukeyBiweightDeriv`, `tukeyBiweight_nonneg`,
   `tukeyBiweight_le`, `abs_tukeyBiweightDeriv_le`, `hasDerivAt_tukeyBiweight`,
   `tukeyDiscrepancy`, `tukeyDiscrepancy_nonneg`, and `tukeyDiscrepancy_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_03020

open Filter Function MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

section HuberAndObjective

/-- Huber loss function (`\eqref{eq:huber}`, Section 3):
`f(x) = x^2 / 2` if `|x| ≤ δ`, and `δ (|x| - δ / 2)` otherwise. -/
@[expose] def huberLoss (δ x : ℝ) : ℝ :=
  if |x| ≤ δ then x ^ 2 / 2 else δ * (|x| - δ / 2)

/-- Derivative of the Huber loss function: `f'(x) = min δ (max (-δ) x)`. -/
@[expose] def huberLossDeriv (δ x : ℝ) : ℝ :=
  min δ (max (-δ) x)

theorem huberLoss_def (δ x : ℝ) :
    huberLoss δ x = if |x| ≤ δ then x ^ 2 / 2 else δ * (|x| - δ / 2) := rfl

@[simp, grind =]
theorem huberLoss_zero {δ : ℝ} (hδ : 0 ≤ δ) : huberLoss δ 0 = 0 := by simp [huberLoss, hδ]

theorem huberLoss_neg (δ x : ℝ) : huberLoss δ (-x) = huberLoss δ x := by simp [huberLoss]

theorem huberLoss_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ huberLoss δ x := by
  simp only [huberLoss]
  split_ifs with h
  · positivity
  · exact mul_nonneg hδ (by linarith [lt_of_not_ge h])

theorem huberLoss_le_half_sq (δ x : ℝ) : huberLoss δ x ≤ x ^ 2 / 2 := by
  simp only [huberLoss]
  split_ifs
  · exact le_rfl
  · have hdiff : x ^ 2 / 2 - δ * (|x| - δ / 2) = (|x| - δ) ^ 2 / 2 := by rw [← sq_abs x]; ring
    linarith [sq_nonneg (|x| - δ)]

theorem huberLoss_le_linear {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : huberLoss δ x ≤ δ * |x| := by
  simp only [huberLoss]
  split_ifs with h
  · have hsq : x ^ 2 ≤ δ * |x| := by
      rw [← sq_abs x, sq]; exact mul_le_mul_of_nonneg_right h (abs_nonneg x)
    linarith [mul_nonneg hδ (abs_nonneg x)]
  · linarith [sq_nonneg δ, show δ * (|x| - δ / 2) = δ * |x| - δ ^ 2 / 2 by ring]

/-- Clamping identity `f'(x) = max(-δ, min(δ, x))` for `0 ≤ δ` (`\eqref{eq:huber}`, Section 3). -/
theorem huberLossDeriv_eq_max_min {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    huberLossDeriv δ x = max (-δ) (min δ x) := by
  rw [huberLossDeriv, min_max_distrib_left, min_eq_right (neg_le_self hδ)]

theorem abs_huberLossDeriv_le {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : |huberLossDeriv δ x| ≤ δ := by
  rw [huberLossDeriv_eq_max_min hδ, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hδ) (min_le_left _ _)⟩

theorem monotone_huberLossDeriv (δ : ℝ) : Monotone (huberLossDeriv δ) :=
  fun _ _ hxy ↦ min_le_min_left δ (max_le_max_left (-δ) hxy)

/-- Continuity of the Huber derivative `f'` for every `δ : ℝ` (`\eqref{eq:huber}`, Section 3). -/
theorem continuous_huberLossDeriv (δ : ℝ) : Continuous (huberLossDeriv δ) :=
  continuous_const.min (continuous_const.max continuous_id)

private theorem huberLoss_of_abs_le {δ x : ℝ} (h : |x| ≤ δ) : huberLoss δ x = x ^ 2 / 2 := by
  simp [huberLoss, h]

private theorem huberLoss_of_lt_abs {δ x : ℝ} (h : δ < |x|) :
    huberLoss δ x = δ * (|x| - δ / 2) := by simp [huberLoss, not_le.mpr h]

private theorem huberLossDeriv_of_abs_le {δ x : ℝ} (h : |x| ≤ δ) : huberLossDeriv δ x = x := by
  rw [huberLossDeriv, max_eq_right (abs_le.mp h).1, min_eq_right (abs_le.mp h).2]

private theorem huberLossDeriv_of_le {δ x : ℝ} (hδ : 0 ≤ δ) (hx : δ ≤ x) :
    huberLossDeriv δ x = δ := by
  rw [huberLossDeriv, max_eq_right ((neg_le_self hδ).trans hx), min_eq_left hx]

private theorem huberLossDeriv_neg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    huberLossDeriv δ (-x) = -huberLossDeriv δ x := by
  rw [huberLossDeriv, huberLossDeriv]
  rcases le_total x (-δ) with h1 | h1 <;> rcases le_total x δ with h2 | h2 <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

private theorem hasDerivAt_huberLoss_nonneg {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (huberLoss δ) (huberLossDeriv δ x) x := by
  have hd_in : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := fun y ↦ by
    simpa using (hasDerivAt_pow 2 y).div_const 2
  have hd_out : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ δ * (z - δ / 2)) δ y := fun y ↦ by
    simpa using ((hasDerivAt_id y).sub_const (δ / 2)).const_mul δ
  rcases lt_trichotomy x δ with hlt | heq | hgt
  · have habs : |x| ≤ δ := abs_le.mpr ⟨by linarith, hlt.le⟩
    rw [huberLossDeriv_of_abs_le habs]
    refine (hd_in x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (by linarith : -δ < x), eventually_lt_nhds hlt] with
      z hz1 hz2 using huberLoss_of_abs_le (abs_le.mpr ⟨hz1.le, hz2.le⟩)
  · rw [heq, huberLossDeriv_of_le hδ.le le_rfl]
    have hval : huberLoss δ δ = δ ^ 2 / 2 := huberLoss_of_abs_le (by rw [abs_of_pos hδ])
    have hleft : HasDerivWithinAt (huberLoss δ) δ (Iic δ) δ := by
      refine (hd_in δ).hasDerivWithinAt.congr_of_eventuallyEq ?_ hval
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (by linarith : -δ < δ)),
        self_mem_nhdsWithin] with z hz1 hz2
      exact huberLoss_of_abs_le (abs_le.mpr ⟨hz1.le, mem_Iic.mp hz2⟩)
    have hright : HasDerivWithinAt (huberLoss δ) δ (Ici δ) δ := by
      refine (hd_out δ).hasDerivWithinAt.congr (fun z hz ↦ ?_) (by rw [hval]; ring)
      rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hzgt
      · rw [hval]; ring
      · rw [huberLoss_of_lt_abs (by rw [abs_of_pos (hδ.trans hzgt)]; exact hzgt),
          abs_of_pos (hδ.trans hzgt)]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := δ)]; exact hleft.union hright
  · have habs : δ < |x| := by rwa [abs_of_pos (hδ.trans hgt)]
    rw [huberLossDeriv_of_le hδ.le hgt.le]
    refine (hd_out x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with z hz
    rw [huberLoss_of_lt_abs (by rw [abs_of_pos (hδ.trans hz)]; exact hz),
      abs_of_pos (hδ.trans hz)]

/-- **`C^1` differentiability of the Huber loss function (`\eqref{eq:huber}`)**
for every `δ > 0`. -/
theorem hasDerivAt_huberLoss {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (huberLoss δ) (huberLossDeriv δ x) x := by
  rcases le_or_gt 0 x with hx | hx
  · exact hasDerivAt_huberLoss_nonneg hδ hx
  · have hcomp := (hasDerivAt_huberLoss_nonneg hδ (by linarith : 0 ≤ -x)).comp x
      (hasDerivAt_neg x)
    rwa [show (huberLoss δ ∘ Neg.neg) = huberLoss δ from funext (huberLoss_neg δ),
      show huberLossDeriv δ (-x) * (-1) = huberLossDeriv δ x by
        rw [huberLossDeriv_neg hδ.le]; ring] at hcomp

theorem differentiable_huberLoss {δ : ℝ} (hδ : 0 < δ) : Differentiable ℝ (huberLoss δ) :=
  fun x ↦ (hasDerivAt_huberLoss hδ x).differentiableAt

/-- `C^1` smoothness of the Huber loss function (`\eqref{eq:huber}`, Section 3)
for every `δ > 0`. -/
theorem contDiff_huberLoss {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (huberLoss δ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_huberLoss hδ, ?_⟩
  rw [show fderiv ℝ (huberLoss δ) =
      fun x ↦ (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)) (huberLossDeriv δ x) from
    funext fun x ↦ (hasDerivAt_huberLoss hδ x).hasFDerivAt.fderiv]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
    (continuous_huberLossDeriv δ)

private theorem abs_huberLoss_taylor_le_of_nonneg {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s)
    (h : ℝ) :
    |huberLoss δ (s + h) - huberLoss δ s - huberLossDeriv δ s * h| ≤ h ^ 2 / 2 := by
  rcases le_or_gt s δ with hsδ | hsδ
  · have hs_abs : |s| ≤ δ := abs_le.mpr ⟨by linarith, hsδ⟩
    rw [huberLoss_of_abs_le hs_abs, huberLossDeriv_of_abs_le hs_abs]
    rcases le_or_gt |s + h| δ with hy | hy
    · rw [huberLoss_of_abs_le hy, show (s + h) ^ 2 / 2 - s ^ 2 / 2 - s * h = h ^ 2 / 2 by ring,
        abs_of_nonneg (by positivity)]
    · rw [huberLoss_of_lt_abs hy]
      rcases le_or_gt 0 (s + h) with hy0 | hy0
      · rw [abs_of_nonneg hy0, show δ * (s + h - δ / 2) - s ^ 2 / 2 - s * h =
            h ^ 2 / 2 - (s + h - δ) ^ 2 / 2 by ring, abs_le]
        have hygt : δ < s + h := by rwa [abs_of_nonneg hy0] at hy
        have hsq : (s + h - δ) ^ 2 ≤ h ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
        constructor <;> linarith [sq_nonneg (s + h - δ)]
      · rw [abs_of_neg hy0, show δ * (-(s + h) - δ / 2) - s ^ 2 / 2 - s * h =
            h ^ 2 / 2 - (s + h + δ) ^ 2 / 2 by ring, abs_le]
        have hneg : s + h < -δ := by rw [abs_of_neg hy0] at hy; linarith
        have hsq : (s + h + δ) ^ 2 ≤ h ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
        constructor <;> linarith [sq_nonneg (s + h + δ)]
  · have hs_gt : δ < |s| := by rwa [abs_of_pos (hδ.trans hsδ)]
    rw [huberLoss_of_lt_abs hs_gt, abs_of_pos (hδ.trans hsδ), huberLossDeriv_of_le hδ.le hsδ.le]
    rcases le_or_gt |s + h| δ with hy | hy
    · rw [huberLoss_of_abs_le hy,
        show (s + h) ^ 2 / 2 - δ * (s - δ / 2) - δ * h = (s + h - δ) ^ 2 / 2 by ring,
        abs_of_nonneg (by positivity)]
      obtain ⟨_, hyr⟩ := abs_le.mp hy; nlinarith
    · rw [huberLoss_of_lt_abs hy]
      rcases le_or_gt 0 (s + h) with hy0 | hy0
      · rw [abs_of_nonneg hy0,
          show δ * (s + h - δ / 2) - δ * (s - δ / 2) - δ * h = 0 by ring, abs_zero]; positivity
      · rw [abs_of_neg hy0,
          show δ * (-(s + h) - δ / 2) - δ * (s - δ / 2) - δ * h = -2 * δ * (s + h) by ring,
          abs_of_nonneg (by nlinarith)]
        nlinarith [sq_nonneg (s - δ + (-(s + h) - δ))]

/-- **Quadratic Taylor remainder bound for the Huber loss** (`\eqref{eq:huber}`, Section 3):
`|f(s + h) - f(s) - f'(s) h| ≤ h^2 / 2` for every `δ > 0` and `s, h ∈ ℝ`, establishing Fréchet
differentiability of `dataDiscrepancy` on `L^2(Ω)`. -/
theorem abs_huberLoss_taylor_le {δ : ℝ} (hδ : 0 < δ) (s h : ℝ) :
    |huberLoss δ (s + h) - huberLoss δ s - huberLossDeriv δ s * h| ≤ h ^ 2 / 2 := by
  rcases le_or_gt 0 s with hs | hs
  · exact abs_huberLoss_taylor_le_of_nonneg hδ hs h
  · have hstep := abs_huberLoss_taylor_le_of_nonneg hδ (by linarith : 0 ≤ -s) (-h)
    rwa [show -s + -h = -(s + h) by ring, huberLoss_neg, huberLoss_neg,
      show huberLossDeriv δ (-s) * -h = huberLossDeriv δ s * h by
        rw [huberLossDeriv_neg hδ.le]; ring,
      show (-h) ^ 2 / 2 = h ^ 2 / 2 by ring] at hstep

/-- **Global convexity of the Huber loss function (`\eqref{eq:huber}`)** for every `δ > 0`. -/
theorem convexOn_huberLoss {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ Set.univ (huberLoss δ) := by
  refine Monotone.convexOn_univ_of_deriv (differentiable_huberLoss hδ) ?_
  rw [show deriv (huberLoss δ) = huberLossDeriv δ from
    funext fun x ↦ (hasDerivAt_huberLoss hδ x).deriv]
  exact monotone_huberLossDeriv δ

/-- **Canonical variational bridge**: for every `δ > 0`, `huberLoss δ x` equals `δ` times
`VariationalAnalysis.huberLoss δ x`. -/
theorem huberLoss_eq_mul_variationalHuberLoss {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    huberLoss δ x = δ * VariationalAnalysis.huberLoss δ x := by
  rw [huberLoss_def, VariationalAnalysis.huberLoss_def]; split_ifs
  · field_simp [hδ.ne']
  · rfl

/-- Data mismatch functional (`\eqref{eq:data-discrepancy}`, Section 3):
`𝒥_d(φ(·, T), φ_e) = ∫_Ω f(φ(x, T) - φ_e(x)) dx`. -/
@[expose] def dataDiscrepancy {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    (δ : ℝ) (φT φe : E → ℝ) : ℝ :=
  ∫ x, huberLoss δ (φT x - φe x) ∂μΩ

theorem dataDiscrepancy_nonneg {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 ≤ δ) (φT φe : E → ℝ) : 0 ≤ dataDiscrepancy μΩ δ φT φe :=
  integral_nonneg fun x ↦ huberLoss_nonneg hδ (φT x - φe x)

theorem dataDiscrepancy_symm {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    (δ : ℝ) (φT φe : E → ℝ) : dataDiscrepancy μΩ δ φT φe = dataDiscrepancy μΩ δ φe φT := by
  simp only [dataDiscrepancy]; congr 1 with x; rw [← neg_sub, huberLoss_neg]

theorem abs_huberLossDeriv_le_abs {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    |huberLossDeriv δ x| ≤ |x| := by
  rw [huberLossDeriv_eq_max_min hδ, abs_le]
  exact ⟨(le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hδ) (neg_abs_le x)).trans
    (le_max_right _ _), max_le ((neg_nonpos.mpr hδ).trans (abs_nonneg x))
    ((min_le_right δ x).trans (le_abs_self x))⟩

private theorem continuous_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) : Continuous (huberLoss δ) := by
  rcases eq_or_lt_of_le hδ with rfl | hpos
  · have h0 : huberLoss 0 = fun _ ↦ 0 := funext fun x ↦ by
      simp only [huberLoss, abs_nonpos_iff]; split_ifs with hx <;> simp [hx]
    rw [h0]; exact continuous_const
  · exact (differentiable_huberLoss hpos).continuous

private theorem integrable_huberLoss_of_memLp {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 ≤ δ) {f g : E → ℝ} (hf : MemLp f 2 μΩ) (hg : MemLp g 2 μΩ) :
    Integrable (fun x ↦ huberLoss δ (f x - g x)) μΩ := by
  have hfg : MemLp (fun x ↦ f x - g x) 2 μΩ := hf.sub hg
  have hsq : Integrable (fun x ↦ (f x - g x) ^ 2 / 2) μΩ := by
    simpa [Real.norm_eq_abs, sq_abs] using hfg.integrable_sq.div_const 2
  have hae := (continuous_huberLoss hδ).comp_aestronglyMeasurable hfg.aestronglyMeasurable
  refine hsq.mono' hae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (huberLoss_nonneg hδ _)]; exact huberLoss_le_half_sq δ _

/-- **Global convexity of the Huber data discrepancy functional** on the convex set of measurable
discrepancy differences with finite Huber integral (`\eqref{eq:data-discrepancy}`, Section 3). -/
theorem convexOn_dataDiscrepancy {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 < δ) (φe : E → ℝ) :
    ConvexOn ℝ
      {φT : E → ℝ | AEStronglyMeasurable (fun x ↦ φT x - φe x) μΩ ∧
        Integrable (fun x ↦ huberLoss δ (φT x - φe x)) μΩ}
      (fun φT ↦ dataDiscrepancy μΩ δ φT φe) := by
  have hconv : Convex ℝ
      {φT : E → ℝ | AEStronglyMeasurable (fun x ↦ φT x - φe x) μΩ ∧
        Integrable (fun x ↦ huberLoss δ (φT x - φe x)) μΩ} := by
    intro φ₁ h₁ φ₂ h₂ a b ha hb hab
    have hsub : (fun x ↦ (a • φ₁ + b • φ₂) x - φe x) =
        fun x ↦ a * (φ₁ x - φe x) + b * (φ₂ x - φe x) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (φe x) * hab
    have hae_diff : AEStronglyMeasurable (fun x ↦ (a • φ₁ + b • φ₂) x - φe x) μΩ := by
      rw [hsub]; exact (h₁.1.const_mul a).add (h₂.1.const_mul b)
    have hae_loss := (continuous_huberLoss hδ.le).comp_aestronglyMeasurable hae_diff
    have hint_dom := (h₁.2.const_mul a).add (h₂.2.const_mul b)
    refine ⟨hae_diff, hint_dom.mono' hae_loss (Filter.Eventually.of_forall fun x ↦ ?_)⟩
    rw [Real.norm_of_nonneg (huberLoss_nonneg hδ.le _), congrFun hsub x]
    exact (convexOn_huberLoss hδ).2 (mem_univ _) (mem_univ _) ha hb hab
  refine ⟨hconv, fun φ₁ h₁ φ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hmem := hconv h₁ h₂ ha hb hab
  have hle : ∀ x : E, huberLoss δ ((a • φ₁ + b • φ₂) x - φe x) ≤
      a * huberLoss δ (φ₁ x - φe x) + b * huberLoss δ (φ₂ x - φe x) := fun x ↦ by
    rw [show (a • φ₁ + b • φ₂) x - φe x = a * (φ₁ x - φe x) + b * (φ₂ x - φe x) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (φe x) * hab]
    exact (convexOn_huberLoss hδ).2 (mem_univ _) (mem_univ _) ha hb hab
  calc dataDiscrepancy μΩ δ (a • φ₁ + b • φ₂) φe
      = ∫ x, huberLoss δ ((a • φ₁ + b • φ₂) x - φe x) ∂μΩ := rfl
    _ ≤ ∫ x, (a * huberLoss δ (φ₁ x - φe x) + b * huberLoss δ (φ₂ x - φe x)) ∂μΩ :=
        integral_mono hmem.2 ((h₁.2.const_mul a).add (h₂.2.const_mul b)) hle
    _ = a * dataDiscrepancy μΩ δ φ₁ φe + b * dataDiscrepancy μΩ δ φ₂ φe := by
        rw [integral_add (h₁.2.const_mul a) (h₂.2.const_mul b), integral_const_mul,
          integral_const_mul]; rfl

/-- **Global convexity of `dataDiscrepancy` on `L²(μΩ)`** for `δ > 0` and `φe ∈ L²(μΩ)`. -/
theorem convexOn_dataDiscrepancy_Lp {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 < δ) {φe : E → ℝ} (hφe : MemLp φe 2 μΩ) :
    ConvexOn ℝ Set.univ
      (fun φT : MeasureTheory.Lp ℝ 2 μΩ ↦ dataDiscrepancy μΩ δ (φT : E → ℝ) φe) := by
  refine ⟨convex_univ, fun φ₁ _ φ₂ _ a b ha hb hab ↦ ?_⟩
  have hmemLp : ∀ ψ : MeasureTheory.Lp ℝ 2 μΩ, (ψ : E → ℝ) ∈
      {φT : E → ℝ | AEStronglyMeasurable (fun x ↦ φT x - φe x) μΩ ∧
        Integrable (fun x ↦ huberLoss δ (φT x - φe x)) μΩ} := fun ψ ↦
    ⟨((Lp.memLp ψ).sub hφe).aestronglyMeasurable,
      integrable_huberLoss_of_memLp μΩ hδ.le (Lp.memLp ψ) hφe⟩
  have hae : (fun x ↦ huberLoss δ (((a • φ₁ + b • φ₂ : MeasureTheory.Lp ℝ 2 μΩ) : E → ℝ) x -
        φe x)) =ᵐ[μΩ]
      fun x ↦ huberLoss δ ((a • (φ₁ : E → ℝ) + b • (φ₂ : E → ℝ)) x - φe x) := by
    filter_upwards [Lp.coeFn_add (a • φ₁) (b • φ₂), Lp.coeFn_smul a φ₁,
      Lp.coeFn_smul b φ₂] with x hadd hsa hsb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsa hsb ⊢; rw [hadd, hsa, hsb]
  change dataDiscrepancy μΩ δ ((a • φ₁ + b • φ₂ : MeasureTheory.Lp ℝ 2 μΩ) : E → ℝ) φe ≤
    a * dataDiscrepancy μΩ δ (φ₁ : E → ℝ) φe + b * dataDiscrepancy μΩ δ (φ₂ : E → ℝ) φe
  rw [dataDiscrepancy, integral_congr_ae hae]
  exact (convexOn_dataDiscrepancy μΩ hδ φe).2 (hmemLp φ₁) (hmemLp φ₂) ha hb hab

private theorem memLp_huberLossDeriv_sub {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 ≤ δ) (φT : MeasureTheory.Lp ℝ 2 μΩ) {φe : E → ℝ} (hφe : MemLp φe 2 μΩ) :
    MemLp (fun x ↦ huberLossDeriv δ ((φT : E → ℝ) x - φe x)) 2 μΩ := by
  have hr : MemLp (fun x ↦ (φT : E → ℝ) x - φe x) 2 μΩ := (Lp.memLp φT).sub hφe
  have hae := (continuous_huberLossDeriv δ).comp_aestronglyMeasurable hr.aestronglyMeasurable
  refine hr.mono hae (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_huberLossDeriv_le_abs hδ _

/-- Continuous linear functional representing the `L²(μΩ)` Fréchet derivative of
`φT ↦ dataDiscrepancy μΩ δ φT φe`: `h ↦ ∫ x, huberLossDeriv δ (φT x - φe x) * h x ∂μΩ`. -/
def dataDiscrepancyFDeriv {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 ≤ δ) (φT : MeasureTheory.Lp ℝ 2 μΩ) {φe : E → ℝ} (hφe : MemLp φe 2 μΩ) :
    MeasureTheory.Lp ℝ 2 μΩ →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_huberLossDeriv_sub μΩ hδ φT hφe).toLp _)

@[simp]
theorem dataDiscrepancyFDeriv_apply {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 ≤ δ) (φT : MeasureTheory.Lp ℝ 2 μΩ) {φe : E → ℝ} (hφe : MemLp φe 2 μΩ)
    (h : MeasureTheory.Lp ℝ 2 μΩ) :
    dataDiscrepancyFDeriv μΩ hδ φT hφe h =
      ∫ x, huberLossDeriv δ ((φT : E → ℝ) x - φe x) * (h : E → ℝ) x ∂μΩ := by
  rw [dataDiscrepancyFDeriv, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_huberLossDeriv_sub μΩ hδ φT hφe)] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Fréchet differentiability of `dataDiscrepancy` on `L²(μΩ)`** (`\eqref{eq:data-discrepancy}`,
Section 3) for `δ > 0` and `φe ∈ L²(μΩ)`. -/
theorem hasFDerivAt_dataDiscrepancy_Lp {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 < δ) {φe : E → ℝ} (hφe : MemLp φe 2 μΩ) (φT : MeasureTheory.Lp ℝ 2 μΩ) :
    HasFDerivAt (fun ψ : MeasureTheory.Lp ℝ 2 μΩ ↦ dataDiscrepancy μΩ δ (ψ : E → ℝ) φe)
      (dataDiscrepancyFDeriv μΩ hδ.le φT hφe) φT := by
  refine (hasFDerivAt_iff_isLittleO_nhds_zero).mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : MeasureTheory.Lp ℝ 2 μΩ) (by positivity : 0 < 2 * c)]
    with h hh
  have hh_norm : ‖h‖ < 2 * c := by simpa [dist_zero_right] using hh
  have h_sum_ae : (fun x ↦ huberLoss δ (((φT + h : MeasureTheory.Lp ℝ 2 μΩ) : E → ℝ) x -
        φe x)) =ᵐ[μΩ]
      fun x ↦ huberLoss δ (((φT : E → ℝ) x - φe x) + (h : E → ℝ) x) := by
    filter_upwards [Lp.coeFn_add φT h] with x hx; rw [hx, Pi.add_apply]; ring_nf
  have hi_sum := (integrable_huberLoss_of_memLp μΩ hδ.le (Lp.memLp (φT + h)) hφe).congr h_sum_ae
  have hi_base := integrable_huberLoss_of_memLp μΩ hδ.le (Lp.memLp φT) hφe
  have hi_deriv := (memLp_huberLossDeriv_sub μΩ hδ.le φT hφe).integrable_mul (Lp.memLp h)
  have hrem_eq : dataDiscrepancy μΩ δ ((φT + h : MeasureTheory.Lp ℝ 2 μΩ) : E → ℝ) φe -
      dataDiscrepancy μΩ δ (φT : E → ℝ) φe - dataDiscrepancyFDeriv μΩ hδ.le φT hφe h =
      ∫ x, (huberLoss δ (((φT : E → ℝ) x - φe x) + (h : E → ℝ) x) -
        huberLoss δ ((φT : E → ℝ) x - φe x) -
        huberLossDeriv δ ((φT : E → ℝ) x - φe x) * (h : E → ℝ) x) ∂μΩ := by
    rw [dataDiscrepancy, integral_congr_ae h_sum_ae, dataDiscrepancy,
      dataDiscrepancyFDeriv_apply, ← integral_sub hi_sum hi_base]
    exact (integral_sub (hi_sum.sub hi_base) hi_deriv).symm
  have hi_sq : Integrable (fun x ↦ ((h : E → ℝ) x) ^ 2 / 2) μΩ := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp h).integrable_sq.div_const 2
  have h_sq_int : ∫ x, ((h : E → ℝ) x) ^ 2 / 2 ∂μΩ = (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    have hL2 : ∫ x, ((h : E → ℝ) x) ^ 2 ∂μΩ = ‖h‖ ^ 2 := by
      have hinner : ⟪h, h⟫_ℝ = ∫ x, ⟪(h : E → ℝ) x, (h : E → ℝ) x⟫_ℝ ∂μΩ := L2.inner_def h h
      rw [real_inner_self_eq_norm_sq] at hinner; rw [hinner]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [← hL2, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hbound : ‖dataDiscrepancy μΩ δ ((φT + h : MeasureTheory.Lp ℝ 2 μΩ) : E → ℝ) φe -
      dataDiscrepancy μΩ δ (φT : E → ℝ) φe - dataDiscrepancyFDeriv μΩ hδ.le φT hφe h‖ ≤
      (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    rw [hrem_eq]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono ((hi_sum.sub hi_base).sub hi_deriv).norm hi_sq fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_huberLoss_taylor_le hδ _ _).trans_eq h_sq_int)
  nlinarith [norm_nonneg h]

/-- `L^2` velocity regularization functional (`\mathcal{R}(v) = ∫_Ω ‖ṽ(x)‖^2 dx`, Section 3.3). -/
@[expose] def velocityL2Reg {E F : Type*} [NormedAddCommGroup F] [MeasurableSpace E]
    (μΩ : Measure E) (vtilde : E → F) : ℝ := ∫ x, ‖vtilde x‖ ^ 2 ∂μΩ

theorem velocityL2Reg_def {E F : Type*} [NormedAddCommGroup F] [MeasurableSpace E]
    (μΩ : Measure E) (vtilde : E → F) : velocityL2Reg μΩ vtilde = ∫ x, ‖vtilde x‖ ^ 2 ∂μΩ := rfl

/-- Admissible normal-vanishing velocity field set
`V_{ad} = {v : ℝ^d → ℝ^d | ∀ x ∈ ∂Ω, ⟪v x, n x⟫_ℝ = 0}` (`\eqref{eq::reducedfunctional}`,
Section 3). -/
@[expose] def admissibleNormalVelocitySet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ x ∈ frontier Ω, ⟪v x, n x⟫_ℝ = 0}

@[simp, grind =]
theorem mem_admissibleNormalVelocitySet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    v ∈ admissibleNormalVelocitySet Ω n ↔ ∀ x ∈ frontier Ω, ⟪v x, n x⟫_ℝ = 0 := Iff.rfl

theorem zero_mem_admissibleNormalVelocitySet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∈
      admissibleNormalVelocitySet Ω n := fun x _ ↦ by simp only [Pi.zero_apply, inner_zero_left]

theorem add_mem_admissibleNormalVelocitySet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {n u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ admissibleNormalVelocitySet Ω n) (hv : v ∈ admissibleNormalVelocitySet Ω n) :
    u + v ∈ admissibleNormalVelocitySet Ω n := fun x hx ↦ by
  simp only [Pi.add_apply, inner_add_left, hu x hx, hv x hx, add_zero]

theorem smul_mem_admissibleNormalVelocitySet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (c : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ admissibleNormalVelocitySet Ω n) :
    c • v ∈ admissibleNormalVelocitySet Ω n := fun x hx ↦ by
  simp only [Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, hv x hx, mul_zero]

theorem neg_mem_admissibleNormalVelocitySet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ admissibleNormalVelocitySet Ω n) : -v ∈ admissibleNormalVelocitySet Ω n := by
  simpa using smul_mem_admissibleNormalVelocitySet (-1) hv

theorem sub_mem_admissibleNormalVelocitySet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {n u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ admissibleNormalVelocitySet Ω n) (hv : v ∈ admissibleNormalVelocitySet Ω n) :
    u - v ∈ admissibleNormalVelocitySet Ω n := by
  rw [sub_eq_add_neg]
  exact add_mem_admissibleNormalVelocitySet hu (neg_mem_admissibleNormalVelocitySet hv)

/-- Linear subspace structure on `admissibleNormalVelocitySet Ω n`
(`\eqref{eq::reducedfunctional}`, Section 3). -/
@[expose] def admissibleNormalVelocitySet_submodule {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) where
  carrier := admissibleNormalVelocitySet Ω n
  zero_mem' := zero_mem_admissibleNormalVelocitySet Ω n
  add_mem' := add_mem_admissibleNormalVelocitySet
  smul_mem' := smul_mem_admissibleNormalVelocitySet

@[simp]
theorem coe_admissibleNormalVelocitySet_submodule {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (admissibleNormalVelocitySet_submodule Ω n :
      Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) =
      admissibleNormalVelocitySet Ω n := rfl

@[simp]
theorem mem_admissibleNormalVelocitySet_submodule {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    v ∈ admissibleNormalVelocitySet_submodule Ω n ↔ v ∈ admissibleNormalVelocitySet Ω n := Iff.rfl

/-- Any velocity field vanishing identically on `frontier Ω` belongs to
`admissibleNormalVelocitySet Ω n`. -/
theorem mem_admissibleNormalVelocitySet_of_eqOn_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ∀ x ∈ frontier Ω, v x = 0) :
    v ∈ admissibleNormalVelocitySet Ω n := fun x hx ↦ by rw [hv x hx, inner_zero_left]

/-- Time-dependent admissible normal-vanishing velocity field set on `Σ_T = ∂Ω × (0, T)`
(`V_{ad} = {v : ℝ^d × ℝ → ℝ^d | ∀ (x, t) ∈ Σ_T, ⟪v (x, t), n x⟫_ℝ = 0}`,
`\eqref{eq::reducedfunctional}`, Section 3). -/
@[expose] def admissibleNormalVelocitySet_timeDep {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ p ∈ frontier Ω ×ˢ Ioo 0 T, ⟪v p, n p.1⟫_ℝ = 0}

@[simp, grind =]
theorem mem_admissibleNormalVelocitySet_timeDep {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)) :
    v ∈ admissibleNormalVelocitySet_timeDep Ω T n ↔
      ∀ p ∈ frontier Ω ×ˢ Ioo 0 T, ⟪v p, n p.1⟫_ℝ = 0 := Iff.rfl

/-- Linear subspace structure on `admissibleNormalVelocitySet_timeDep Ω T n`
(`\eqref{eq::reducedfunctional}`, Section 3). -/
@[expose] def admissibleNormalVelocitySet_timeDep_submodule {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)) where
  carrier := admissibleNormalVelocitySet_timeDep Ω T n
  zero_mem' p _ := by simp only [Pi.zero_apply, inner_zero_left]
  add_mem' hu hv p hp := by simp only [Pi.add_apply, inner_add_left, hu p hp, hv p hp, add_zero]
  smul_mem' c _ hv p hp := by
    simp only [Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, hv p hp, mul_zero]

/-- Any autonomous admissible velocity field `v ∈ admissibleNormalVelocitySet Ω n` embeds as a
time-independent velocity field `(x, t) ↦ v x` in `admissibleNormalVelocitySet_timeDep Ω T n`. -/
theorem mem_admissibleNormalVelocitySet_timeDep_of_autonomous {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (T : ℝ)
    {n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ admissibleNormalVelocitySet Ω n) :
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ v p.1) ∈
      admissibleNormalVelocitySet_timeDep Ω T n := fun p hp ↦ hv p.1 hp.1

/-- Reduced PDE-constrained image registration objective (`\eqref{eq::reducedfunctional}`,
`\eqref{optprob::reduced}`): `(1/2) 𝒥_d(φ(·, T), φ_e) + γ ℛ(v)`. -/
@[expose] def reducedRegistrationFunctional {E F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace E] (μΩ : Measure E) (δ γ : ℝ) (φT φe : E → ℝ) (vtilde : E → F) : ℝ :=
  ((1 : ℝ) / 2) * dataDiscrepancy μΩ δ φT φe + γ * velocityL2Reg μΩ vtilde

theorem reducedRegistrationFunctional_def {E F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace E] (μΩ : Measure E) (δ γ : ℝ) (φT φe : E → ℝ) (vtilde : E → F) :
    reducedRegistrationFunctional μΩ δ γ φT φe vtilde =
      ((1 : ℝ) / 2) * dataDiscrepancy μΩ δ φT φe + γ * velocityL2Reg μΩ vtilde := rfl

theorem reducedRegistrationFunctional_nonneg {E F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace E] (μΩ : Measure E) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (φT φe : E → ℝ) (vtilde : E → F) :
    0 ≤ reducedRegistrationFunctional μΩ δ γ φT φe vtilde := by
  have h1 := dataDiscrepancy_nonneg μΩ hδ φT φe
  have h2 : 0 ≤ velocityL2Reg μΩ vtilde := integral_nonneg fun _ ↦ sq_nonneg _
  rw [reducedRegistrationFunctional]; positivity

/-- The reduced registration objective vanishes when `φ(·, T) = φ_e` and `ṽ = 0`
(`\eqref{eq::reducedfunctional}`, Section 3). -/
theorem reducedRegistrationFunctional_zero_of_eq {E F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace E] (μΩ : Measure E) {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ)
    {φT φe : E → ℝ} (hφ : φT = φe) :
    reducedRegistrationFunctional μΩ δ γ φT φe (0 : E → F) = 0 := by
  subst hφ; simp [reducedRegistrationFunctional, dataDiscrepancy, velocityL2Reg, hδ]

/-- General transformation-based image registration objective (`\eqref{general_opt_prob}`,
Section 3.1): `(1 / 2) 𝒥_d(φ_a ∘ τ, φ_e) + γ ℛ_τ(τ)`. -/
@[expose] def generalRegistrationFunctional {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    (δ γ : ℝ) (φa φe : E → ℝ) (regTau : (E → E) → ℝ) (τ : E → E) : ℝ :=
  (1 / 2 : ℝ) * dataDiscrepancy μΩ δ (φa ∘ τ) φe + γ * regTau τ

theorem generalRegistrationFunctional_def {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    (δ γ : ℝ) (φa φe : E → ℝ) (regTau : (E → E) → ℝ) (τ : E → E) :
    generalRegistrationFunctional μΩ δ γ φa φe regTau τ =
      (1 / 2 : ℝ) * dataDiscrepancy μΩ δ (φa ∘ τ) φe + γ * regTau τ := rfl

theorem generalRegistrationFunctional_nonneg {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (φa φe : E → ℝ) {regTau : (E → E) → ℝ}
    {τ : E → E} (hreg : 0 ≤ regTau τ) :
    0 ≤ generalRegistrationFunctional μΩ δ γ φa φe regTau τ := by
  have h1 := dataDiscrepancy_nonneg μΩ hδ (φa ∘ τ) φe
  rw [generalRegistrationFunctional]; positivity

theorem generalRegistrationFunctional_zero_of_eq {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) {φa φe : E → ℝ} {regTau : (E → E) → ℝ} {τ : E → E}
    (hφ : φa ∘ τ = φe) (hreg : regTau τ = 0) :
    generalRegistrationFunctional μΩ δ γ φa φe regTau τ = 0 := by
  have hpt : ∀ x, φa (τ x) = φe x := congrFun hφ
  simp [generalRegistrationFunctional, dataDiscrepancy, hpt, hreg, hδ]

end HuberAndObjective

section TukeyBiweight

/-- Tukey's biweight loss function (Sections 3.1.1 and 3.4):
`ρ(x) = (c^2 / 2) (1 - (1 - x^2 / c^2)^3)` for `|x| ≤ c`, and `c^2 / 2` otherwise. -/
@[expose] def tukeyBiweight (c x : ℝ) : ℝ :=
  if |x| ≤ c then (c ^ 2 / 2) * (1 - (1 - x ^ 2 / c ^ 2) ^ 3) else c ^ 2 / 2

/-- Derivative of Tukey's biweight function:
`ρ'(x) = 3 x (1 - x^2 / c^2)^2` for `|x| ≤ c`, and `0` otherwise. -/
@[expose] def tukeyBiweightDeriv (c x : ℝ) : ℝ :=
  if |x| ≤ c then 3 * x * (1 - x ^ 2 / c ^ 2) ^ 2 else 0

@[simp, grind =]
theorem tukeyBiweight_zero {c : ℝ} (hc : 0 ≤ c) : tukeyBiweight c 0 = 0 := by
  simp only [tukeyBiweight, abs_zero, hc, ↓reduceIte]; ring

theorem tukeyBiweight_neg (c x : ℝ) : tukeyBiweight c (-x) = tukeyBiweight c x := by
  simp only [tukeyBiweight, abs_neg, neg_sq]

private theorem sq_div_sq_le_one_of_abs_le {c x : ℝ} (h : |x| ≤ c) : x ^ 2 / c ^ 2 ≤ 1 := by
  have hxle : x ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs, ← sq_abs c]; exact sq_le_sq.mpr (by simpa using h.trans (le_abs_self c))
  rcases eq_or_lt_of_le (sq_nonneg c) with h0 | hpos
  · simp only [← h0, div_zero, zero_le_one]
  · exact (div_le_one hpos).mpr hxle

theorem tukeyBiweight_nonneg (c x : ℝ) : 0 ≤ tukeyBiweight c x := by
  simp only [tukeyBiweight]
  split_ifs with h
  · have h01 : 0 ≤ 1 - x ^ 2 / c ^ 2 := sub_nonneg.mpr (sq_div_sq_le_one_of_abs_le h)
    have hle1 : 1 - x ^ 2 / c ^ 2 ≤ 1 := sub_le_self 1 (div_nonneg (sq_nonneg x) (sq_nonneg c))
    have h1 : 0 ≤ 1 - (1 - x ^ 2 / c ^ 2) ^ 3 :=
      sub_nonneg.mpr ((pow_le_pow_left₀ h01 hle1 3).trans_eq (one_pow 3))
    positivity
  · positivity

theorem tukeyBiweight_le (c x : ℝ) : tukeyBiweight c x ≤ c ^ 2 / 2 := by
  simp only [tukeyBiweight]
  split_ifs with h
  · have hcube : 0 ≤ (1 - x ^ 2 / c ^ 2) ^ 3 :=
      pow_nonneg (sub_nonneg.mpr (sq_div_sq_le_one_of_abs_le h)) 3
    nlinarith [sq_nonneg c]
  · exact le_rfl

/-- Uniform outlier gradient bound for Tukey's biweight derivative (Section 3.1.1):
`|ρ'(x)| ≤ 3 c` for all `c ≥ 0` and `x ∈ ℝ`. -/
theorem abs_tukeyBiweightDeriv_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    |tukeyBiweightDeriv c x| ≤ 3 * c := by
  simp only [tukeyBiweightDeriv]
  split_ifs with h
  · have h01 : 0 ≤ 1 - x ^ 2 / c ^ 2 := sub_nonneg.mpr (sq_div_sq_le_one_of_abs_le h)
    have hle1 : 1 - x ^ 2 / c ^ 2 ≤ 1 := sub_le_self 1 (div_nonneg (sq_nonneg x) (sq_nonneg c))
    have hsq1 : (1 - x ^ 2 / c ^ 2) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ h01 hle1 2).trans_eq (one_pow 2)
    have hpos_sq : |((1 - x ^ 2 / c ^ 2) ^ 2)| = (1 - x ^ 2 / c ^ 2) ^ 2 :=
      abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), hpos_sq]
    calc 3 * |x| * (1 - x ^ 2 / c ^ 2) ^ 2 ≤ 3 * c * 1 := by gcongr
      _ = 3 * c := mul_one _
  · rw [abs_zero]; positivity

private theorem tukeyBiweight_of_abs_gt {c x : ℝ} (h : c < |x|) :
    tukeyBiweight c x = c ^ 2 / 2 := by simp only [tukeyBiweight, not_le.mpr h, ↓reduceIte]

private theorem hasDerivAt_tukeyBiweight_nonneg {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (tukeyBiweight c) (tukeyBiweightDeriv c x) x := by
  have hd_in (y : ℝ) : HasDerivAt (fun z : ℝ ↦ (c ^ 2 / 2) * (1 - (1 - z ^ 2 / c ^ 2) ^ 3))
      (3 * y * (1 - y ^ 2 / c ^ 2) ^ 2) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2 / c ^ 2) (-(2 * y / c ^ 2)) y := by
      simpa using ((hasDerivAt_pow 2 y).div_const (c ^ 2)).const_sub 1
    have h2 : HasDerivAt (fun z : ℝ ↦ (c ^ 2 / 2) * (1 - (1 - z ^ 2 / c ^ 2) ^ 3))
        ((c ^ 2 / 2) * -(3 * (1 - y ^ 2 / c ^ 2) ^ 2 * -(2 * y / c ^ 2))) y := by
      simpa using ((h1.pow 3).const_sub 1).const_mul (c ^ 2 / 2)
    rwa [show (c ^ 2 / 2) * -(3 * (1 - y ^ 2 / c ^ 2) ^ 2 * -(2 * y / c ^ 2)) =
      3 * y * (1 - y ^ 2 / c ^ 2) ^ 2 by field_simp [hc.ne']] at h2
  have hd_out (y : ℝ) : HasDerivAt (fun _ : ℝ ↦ c ^ 2 / 2) 0 y := hasDerivAt_const y _
  rcases lt_trichotomy x c with hlt | heq | hgt
  · rw [tukeyBiweightDeriv, ite_eq_left (abs_le.mpr ⟨by linarith, hlt.le⟩)]
    refine (hd_in x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (by linarith : -c < x), eventually_lt_nhds hlt] with
      z hz1 hz2 using by simp only [tukeyBiweight, abs_le.mpr ⟨hz1.le, hz2.le⟩, ↓reduceIte]
  · rw [heq]
    have hderiv_val : tukeyBiweightDeriv c c = 0 := by
      simp only [tukeyBiweightDeriv, abs_of_pos hc, le_refl, ↓reduceIte]; field_simp [hc.ne']; ring
    have hval_c : tukeyBiweight c c = c ^ 2 / 2 := by
      simp only [tukeyBiweight, abs_of_pos hc, le_refl, ↓reduceIte]
      rw [div_self (pow_ne_zero 2 hc.ne')]; norm_num
    rw [hderiv_val]
    have hleft : HasDerivWithinAt (tukeyBiweight c) 0 (Iic c) c := by
      have h0 : 3 * c * (1 - c ^ 2 / c ^ 2) ^ 2 = 0 := by
        rw [div_self (pow_ne_zero 2 hc.ne'), sub_self]; ring
      refine (h0 ▸ hd_in c).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
        simp only [tukeyBiweight, abs_of_pos hc, le_refl, ↓reduceIte])
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (by linarith : -c < c)),
        self_mem_nhdsWithin] with z hz1 hz2
      simp only [tukeyBiweight, abs_le.mpr ⟨hz1.le, mem_Iic.mp hz2⟩, ↓reduceIte]
    have hright : HasDerivWithinAt (tukeyBiweight c) 0 (Ici c) c := by
      refine (hd_out c).hasDerivWithinAt.congr (fun z hz ↦ ?_) hval_c
      rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hzgt
      · exact hval_c
      · exact tukeyBiweight_of_abs_gt (by rw [abs_of_pos (by linarith)]; linarith)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]; exact hleft.union hright
  · have hgt_abs : c < |x| := by rw [abs_of_pos (by linarith)]; linarith
    rw [tukeyBiweightDeriv, ite_eq_right fun hle ↦ (not_le.mpr hgt_abs hle).elim]
    refine (hd_out x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with z hz
    exact tukeyBiweight_of_abs_gt (by rw [abs_of_pos (by linarith)]; linarith)

/-- **`C^1` smoothness of Tukey's biweight function** for every `c > 0`. -/
theorem hasDerivAt_tukeyBiweight {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (tukeyBiweight c) (tukeyBiweightDeriv c x) x := by
  rcases le_or_gt 0 x with hx | hx
  · exact hasDerivAt_tukeyBiweight_nonneg hc hx
  · have hcomp := (hasDerivAt_tukeyBiweight_nonneg hc (by linarith : 0 ≤ -x)).comp x
      (hasDerivAt_neg x)
    rwa [show (tukeyBiweight c ∘ Neg.neg) = tukeyBiweight c from funext (tukeyBiweight_neg c),
      show tukeyBiweightDeriv c (-x) * (-1) = tukeyBiweightDeriv c x by
        simp only [tukeyBiweightDeriv, abs_neg, neg_sq]; split_ifs <;> ring] at hcomp

/-- Tukey biweight data discrepancy functional (Section 3.4, Table `\ref{tab:errornorm}`):
`∫_Ω ρ_c(φ(x, T) - φ_e(x)) dx`. -/
@[expose] def tukeyDiscrepancy {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    (c : ℝ) (φT φe : E → ℝ) : ℝ := ∫ x, tukeyBiweight c (φT x - φe x) ∂μΩ

theorem tukeyDiscrepancy_nonneg {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    (c : ℝ) (φT φe : E → ℝ) : 0 ≤ tukeyDiscrepancy μΩ c φT φe :=
  integral_nonneg fun x ↦ tukeyBiweight_nonneg c (φT x - φe x)

theorem tukeyDiscrepancy_le {E : Type*} [MeasurableSpace E] (μΩ : Measure E)
    [IsFiniteMeasure μΩ] (c : ℝ) (φT φe : E → ℝ) :
    tukeyDiscrepancy μΩ c φT φe ≤ (c ^ 2 / 2) * μΩ.real Set.univ := by
  rw [tukeyDiscrepancy]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ tukeyBiweight_nonneg c _)
    (integrable_const (c ^ 2 / 2)) (Filter.Eventually.of_forall fun x ↦
      tukeyBiweight_le c _)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])

end TukeyBiweight

end Papers.arxiv_2305_03020

end
