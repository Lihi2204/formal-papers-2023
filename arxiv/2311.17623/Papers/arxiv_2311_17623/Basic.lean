module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One-Sided Derivatives and Convex M-Estimator Criteria

This module develops the foundational convex analysis and integral calculus for univariate convex
M-estimators in Ferger (`arXiv:2311.17623v1`, Sections 1–3):

1. Right and left derivatives `rightDeriv` and `leftDeriv` of convex functions on `ℝ`, their
   monotonicity, secant inequalities, measurability under parameter dependence, and reflection
   under `t ↦ -t`.
2. The population criterion `criterionFun Q h t₀ t = ∫ x, (h x t - h x t₀) ∂Q` under integrability
   of one-sided derivatives, its convexity, and differentiation under the integral sign
   `D^± M(t) = ∫ x, D^± h(x, t) ∂Q`.
3. The minimum set `argminSet f`, its derivative characterization `D^- f(m) ≤ 0 ≤ D^+ f(m)`, the
   smallest and largest minimizers `smallestArgmin f` and `largestArgmin f`, the threshold
   equivalences `t < smallestArgmin f ↔ rightDeriv f t < 0` and
   `largestArgmin f < t ↔ 0 < leftDeriv f t`, and the empirical criterion `empiricalCriterion`.

## Main declarations

* `Papers.arxiv_2311_17623.rightDeriv`, `Papers.arxiv_2311_17623.leftDeriv`: right and left
  derivatives on `ℝ`.
* `Papers.arxiv_2311_17623.criterionFun`, `Papers.arxiv_2311_17623.empiricalCriterion`:
  population and empirical convex M-estimation criteria.
* `Papers.arxiv_2311_17623.rightDeriv_criterionFun`,
  `Papers.arxiv_2311_17623.leftDeriv_criterionFun`: differentiation under the integral sign.
* `Papers.arxiv_2311_17623.argminSet`, `Papers.arxiv_2311_17623.smallestArgmin`,
  `Papers.arxiv_2311_17623.largestArgmin`: minimum set and extreme minimizers.
* `Papers.arxiv_2311_17623.lt_smallestArgmin_iff_rightDeriv_neg`,
  `Papers.arxiv_2311_17623.smallestArgmin_le_iff_rightDeriv_nonneg`: smallest-minimizer
  equivalences.

## Source correspondence

* `supremal.tex`, Section 1: `criterionFun`,
  `HasIntegrableOneSidedDerivs`, `empiricalCriterion`.
* `supremal.tex`, Section 2: `mem_argminSet_iff_deriv`,
  `lt_smallestArgmin_iff_rightDeriv_neg`, `smallestArgmin_le_iff_rightDeriv_nonneg`.
* `supremal.tex`, Section 3: `rightDeriv_criterionFun`,
  `leftDeriv_criterionFun`, `mem_argminSet_iff_deriv`.
* `supremal.tex`, Section 6 (closing remark on largest minimizers):
  `largestArgmin_eq_neg_smallestArgmin`, `largestArgmin_lt_iff_leftDeriv_pos`,
  `le_largestArgmin_iff_leftDeriv_nonpos`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory Set
open scoped Topology Pointwise

/-! ### 1. One-sided derivatives of convex functions on `ℝ` -/

/-- The right derivative `D^+ f(t)` of a real function `f : ℝ → ℝ` at `t`. -/
noncomputable def rightDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin f (Ioi t) t

/-- Unfolding lemma for `rightDeriv`. -/
theorem rightDeriv_def (f : ℝ → ℝ) (t : ℝ) :
    rightDeriv f t = derivWithin f (Ioi t) t := rfl

/-- The left derivative `D^- f(t)` of a real function `f : ℝ → ℝ` at `t`. -/
noncomputable def leftDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin f (Iio t) t

/-- Unfolding lemma for `leftDeriv`. -/
theorem leftDeriv_def (f : ℝ → ℝ) (t : ℝ) :
    leftDeriv f t = derivWithin f (Iio t) t := rfl

section ConvexDeriv

variable {f : ℝ → ℝ}

private lemma mem_interior_univ_real (t : ℝ) : t ∈ interior (univ : Set ℝ) :=
  (interior_univ (X := ℝ)).symm ▸ mem_univ t

/-- A convex function on `ℝ` has a right derivative everywhere. -/
theorem hasDerivWithinAt_rightDeriv (hf : ConvexOn ℝ univ f) (t : ℝ) :
    HasDerivWithinAt f (rightDeriv f t) (Ioi t) t :=
  (hf.differentiableWithinAt_Ioi_of_mem_interior (mem_interior_univ_real t)).hasDerivWithinAt

/-- A convex function on `ℝ` has a left derivative everywhere. -/
theorem hasDerivWithinAt_leftDeriv (hf : ConvexOn ℝ univ f) (t : ℝ) :
    HasDerivWithinAt f (leftDeriv f t) (Iio t) t :=
  (hf.differentiableWithinAt_Iio_of_mem_interior (mem_interior_univ_real t)).hasDerivWithinAt

/-- At every point `t`, `leftDeriv f t ≤ rightDeriv f t` for convex `f : ℝ → ℝ`. -/
theorem leftDeriv_le_rightDeriv (hf : ConvexOn ℝ univ f) (t : ℝ) :
    leftDeriv f t ≤ rightDeriv f t :=
  hf.leftDeriv_le_rightDeriv_of_mem_interior (mem_interior_univ_real t)

/-- For `s < t`, `rightDeriv f s ≤ slope f s t` for convex `f : ℝ → ℝ`. -/
theorem rightDeriv_le_slope (hf : ConvexOn ℝ univ f) {s t : ℝ} (hst : s < t) :
    rightDeriv f s ≤ slope f s t :=
  hf.rightDeriv_le_slope_of_mem_interior (mem_interior_univ_real s) (mem_univ t) hst

/-- For `s < t`, `slope f s t ≤ leftDeriv f t` for convex `f : ℝ → ℝ`. -/
theorem slope_le_leftDeriv (hf : ConvexOn ℝ univ f) {s t : ℝ} (hst : s < t) :
    slope f s t ≤ leftDeriv f t :=
  hf.slope_le_leftDeriv_of_mem_interior (mem_univ s) (mem_interior_univ_real t) hst

/-- For `s < t`, `rightDeriv f s ≤ leftDeriv f t` for convex `f : ℝ → ℝ`. -/
theorem rightDeriv_le_leftDeriv_of_lt (hf : ConvexOn ℝ univ f) {s t : ℝ} (hst : s < t) :
    rightDeriv f s ≤ leftDeriv f t :=
  (rightDeriv_le_slope hf hst).trans (slope_le_leftDeriv hf hst)

/-- The right derivative of a convex function on `ℝ` is monotone nondecreasing. -/
theorem monotone_rightDeriv (hf : ConvexOn ℝ univ f) : Monotone (rightDeriv f) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact (rightDeriv_le_leftDeriv_of_lt hf hlt).trans (leftDeriv_le_rightDeriv hf t)

/-- The left derivative of a convex function on `ℝ` is monotone nondecreasing. -/
theorem monotone_leftDeriv (hf : ConvexOn ℝ univ f) : Monotone (leftDeriv f) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact (leftDeriv_le_rightDeriv hf s).trans (rightDeriv_le_leftDeriv_of_lt hf hlt)

/-- Supporting-line lower bound from the right derivative:
`f s + rightDeriv f s * (t - s) ≤ f t`. -/
theorem add_rightDeriv_mul_le (hf : ConvexOn ℝ univ f) (s t : ℝ) :
    f s + rightDeriv f s * (t - s) ≤ f t := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have h1 := rightDeriv_le_slope hf hlt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h1
    linarith
  · simp
  · have h1 := slope_le_leftDeriv hf hgt
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h1
    have h2 : leftDeriv f s * (s - t) ≤ rightDeriv f s * (s - t) :=
      mul_le_mul_of_nonneg_right (leftDeriv_le_rightDeriv hf s) (sub_nonneg.mpr hgt.le)
    linarith

/-- Supporting-line lower bound from the left derivative:
`f s + leftDeriv f s * (t - s) ≤ f t`. -/
theorem add_leftDeriv_mul_le (hf : ConvexOn ℝ univ f) (s t : ℝ) :
    f s + leftDeriv f s * (t - s) ≤ f t := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have h1 := rightDeriv_le_slope hf hlt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h1
    have h2 : leftDeriv f s * (t - s) ≤ rightDeriv f s * (t - s) :=
      mul_le_mul_of_nonneg_right (leftDeriv_le_rightDeriv hf s) (sub_nonneg.mpr hlt.le)
    linarith
  · simp
  · have h1 := slope_le_leftDeriv hf hgt
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h1
    linarith

/-- Difference bound for a convex function on `ℝ` via one-sided derivatives at the endpoints. -/
theorem abs_sub_le_max_deriv_mul (hf : ConvexOn ℝ univ f) (s t : ℝ) :
    |f t - f s| ≤ max (|leftDeriv f (min s t)|) (|rightDeriv f (max s t)|) * |t - s| := by
  rcases le_total s t with hst | hts
  · have hlo : leftDeriv f s * (t - s) ≤ f t - f s := by linarith [add_leftDeriv_mul_le hf s t]
    have hhi : f t - f s ≤ rightDeriv f t * (t - s) := by linarith [add_rightDeriv_mul_le hf t s]
    rw [min_eq_left hst, max_eq_right hst, abs_of_nonneg (sub_nonneg.mpr hst), abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [neg_abs_le (leftDeriv f s), le_max_left (|leftDeriv f s|) (|rightDeriv f t|),
        sub_nonneg.mpr hst]
    · nlinarith [le_abs_self (rightDeriv f t), le_max_right (|leftDeriv f s|) (|rightDeriv f t|),
        sub_nonneg.mpr hst]
  · have hlo : leftDeriv f t * (s - t) ≤ f s - f t := by linarith [add_leftDeriv_mul_le hf t s]
    have hhi : f s - f t ≤ rightDeriv f s * (s - t) := by linarith [add_rightDeriv_mul_le hf s t]
    rw [min_eq_right hts, max_eq_left hts, abs_sub_comm (f t) (f s), abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts), abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [neg_abs_le (leftDeriv f t), le_max_left (|leftDeriv f t|) (|rightDeriv f s|),
        sub_nonneg.mpr hts]
    · nlinarith [le_abs_self (rightDeriv f s), le_max_right (|leftDeriv f t|) (|rightDeriv f s|),
        sub_nonneg.mpr hts]

/-- At any point of differentiability, `rightDeriv f t = deriv f t`. -/
theorem rightDeriv_eq_deriv {t : ℝ} (hd : DifferentiableAt ℝ f t) :
    rightDeriv f t = deriv f t :=
  hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)

/-- At any point of differentiability, `leftDeriv f t = deriv f t`. -/
theorem leftDeriv_eq_deriv {t : ℝ} (hd : DifferentiableAt ℝ f t) :
    leftDeriv f t = deriv f t :=
  hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio t)

/-- Reflection identity: `D^+ (t ↦ f (-t))(t) = - D^- f(-t)`. -/
theorem rightDeriv_neg_fun (hf : ConvexOn ℝ univ f) (t : ℝ) :
    rightDeriv (fun u ↦ f (-u)) t = -leftDeriv f (-t) := by
  have h1 : HasDerivWithinAt (fun u ↦ f (-u)) (-leftDeriv f (-t)) (Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    have hd := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
      (hasDerivWithinAt_leftDeriv hf (-t))).neg
    have hmap : Tendsto (fun u : ℝ ↦ -u) (𝓝[>] t) (𝓝[<] (-t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hu ↦ neg_lt_neg hu⟩
    refine (hd.comp hmap).congr fun u ↦ ?_
    simp only [Function.comp_apply, slope_def_field]
    have hneg : -u - -t = -(u - t) := by ring
    rw [hneg, div_neg, neg_neg]
  exact h1.derivWithin (uniqueDiffWithinAt_Ioi t)

/-- Reflection identity: `D^- (t ↦ f (-t))(t) = - D^+ f(-t)`. -/
theorem leftDeriv_neg_fun (hf : ConvexOn ℝ univ f) (t : ℝ) :
    leftDeriv (fun u ↦ f (-u)) t = -rightDeriv f (-t) := by
  have h1 : HasDerivWithinAt (fun u ↦ f (-u)) (-rightDeriv f (-t)) (Iio t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
    have hd := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivWithinAt_rightDeriv hf (-t))).neg
    have hmap : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] t) (𝓝[>] (-t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hu ↦ neg_lt_neg hu⟩
    refine (hd.comp hmap).congr fun u ↦ ?_
    simp only [Function.comp_apply, slope_def_field]
    have hneg : -u - -t = -(u - t) := by ring
    rw [hneg, div_neg, neg_neg]
  exact h1.derivWithin (uniqueDiffWithinAt_Iio t)

/-- Measurability of `x ↦ rightDeriv (h x) t` when `h x` is convex for each `x` and
`x ↦ h x s` is measurable for each `s`. -/
theorem measurable_rightDeriv {S : Type*} [MeasurableSpace S] {h : S → ℝ → ℝ}
    (hmeas : ∀ s, Measurable (fun x ↦ h x s)) (hcvx : ∀ x, ConvexOn ℝ univ (h x)) (t : ℝ) :
    Measurable (fun x ↦ rightDeriv (h x) t) := by
  have hlim : ∀ x : S, Tendsto (fun k : ℕ ↦
      slope (h x) t (t + 1 / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 (rightDeriv (h x) t)) := by
    intro x
    have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivWithinAt_rightDeriv (hcvx x) t)
    refine hd.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩)
    · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simp only [mem_Ioi, lt_add_iff_pos_right]; positivity
  refine measurable_of_tendsto_metrizable (fun k ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  simp only [slope_def_field]
  exact ((hmeas _).sub (hmeas _)).div measurable_const

/-- Measurability of `x ↦ leftDeriv (h x) t` when `h x` is convex for each `x` and
`x ↦ h x s` is measurable for each `s`. -/
theorem measurable_leftDeriv {S : Type*} [MeasurableSpace S] {h : S → ℝ → ℝ}
    (hmeas : ∀ s, Measurable (fun x ↦ h x s)) (hcvx : ∀ x, ConvexOn ℝ univ (h x)) (t : ℝ) :
    Measurable (fun x ↦ leftDeriv (h x) t) := by
  have hlim : ∀ x : S, Tendsto (fun k : ℕ ↦
      slope (h x) (t - 1 / ((k + 1 : ℕ) : ℝ)) t) atTop (𝓝 (leftDeriv (h x) t)) := by
    intro x
    have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
      (hasDerivWithinAt_leftDeriv (hcvx x) t)
    have hcomm : (fun k : ℕ ↦ slope (h x) (t - 1 / ((k + 1 : ℕ) : ℝ)) t) =
        fun k : ℕ ↦ slope (h x) t (t - 1 / ((k + 1 : ℕ) : ℝ)) := by
      ext k; exact slope_comm (h x) _ _
    rw [hcomm]
    refine hd.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩)
    · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simp only [mem_Iio, sub_lt_self_iff]; positivity
  refine measurable_of_tendsto_metrizable (fun k ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  simp only [slope_def_field]
  exact ((hmeas _).sub (hmeas _)).div measurable_const

end ConvexDeriv

/-! ### 2. Population criterion `M(t)` and differentiation under the integral sign -/

section CriterionFun

variable {S : Type*} [MeasurableSpace S] (Q : Measure S) (h : S → ℝ → ℝ)

/-- The convex M-estimation criterion `M(t) = ∫ x, (h x t - h x t₀) ∂Q` (equation `(1)`). -/
noncomputable def criterionFun (t₀ t : ℝ) : ℝ :=
  ∫ x, (h x t - h x t₀) ∂Q

/-- Unfolding lemma for `criterionFun`. -/
theorem criterionFun_def (t₀ t : ℝ) :
    criterionFun Q h t₀ t = ∫ x, (h x t - h x t₀) ∂Q := rfl

/-- Standing integrability hypothesis `(2)` on the one-sided derivatives of `h`. -/
def HasIntegrableOneSidedDerivs : Prop :=
  ∀ t : ℝ, Integrable (fun x ↦ rightDeriv (h x) t) Q ∧ Integrable (fun x ↦ leftDeriv (h x) t) Q

/-- Unfolding lemma for `HasIntegrableOneSidedDerivs`. -/
theorem hasIntegrableOneSidedDerivs_def :
    HasIntegrableOneSidedDerivs Q h =
      ∀ t : ℝ, Integrable (fun x ↦ rightDeriv (h x) t) Q ∧
        Integrable (fun x ↦ leftDeriv (h x) t) Q :=
  rfl

/-- Under `HasIntegrableOneSidedDerivs`, `x ↦ h x t - h x t₀` is `Q`-integrable for all `t, t₀`. -/
theorem integrable_sub_of_hasIntegrableOneSidedDerivs
    (hmeas : ∀ t, Measurable (fun x ↦ h x t)) (hcvx : ∀ x, ConvexOn ℝ univ (h x))
    (hint : HasIntegrableOneSidedDerivs Q h) (t₀ t : ℝ) :
    Integrable (fun x ↦ h x t - h x t₀) Q := by
  have hdom : Integrable (fun x ↦
      (|leftDeriv (h x) (min t₀ t)| + |rightDeriv (h x) (max t₀ t)|) * |t - t₀|) Q :=
    (((hint (min t₀ t)).2.norm).add ((hint (max t₀ t)).1.norm)).mul_const |t - t₀|
  refine hdom.mono' ((hmeas t).sub (hmeas t₀)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_sub_le_max_deriv_mul (hcvx x) t₀ t).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- The population criterion `criterionFun Q h t₀` is convex on `ℝ`. -/
theorem convexOn_criterionFun
    (hmeas : ∀ t, Measurable (fun x ↦ h x t)) (hcvx : ∀ x, ConvexOn ℝ univ (h x))
    (hint : HasIntegrableOneSidedDerivs Q h) (t₀ : ℝ) :
    ConvexOn ℝ univ (criterionFun Q h t₀) := by
  refine ⟨convex_univ, fun s _ u _ a b ha hb hab ↦ ?_⟩
  have hs := integrable_sub_of_hasIntegrableOneSidedDerivs Q h hmeas hcvx hint t₀ s
  have hu := integrable_sub_of_hasIntegrableOneSidedDerivs Q h hmeas hcvx hint t₀ u
  have hcomb := integrable_sub_of_hasIntegrableOneSidedDerivs Q h hmeas hcvx hint t₀ (a * s + b * u)
  simp only [criterionFun_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hs.const_mul a) (hu.const_mul b)]
  refine integral_mono hcomb ((hs.const_mul a).add (hu.const_mul b)) fun x ↦ ?_
  have hcx : h x (a * s + b * u) ≤ a * h x s + b * h x u :=
    (hcvx x).2 (mem_univ s) (mem_univ u) ha hb hab
  have h0 : a * h x t₀ + b * h x t₀ = h x t₀ := by linear_combination h x t₀ * hab
  linarith

/-- Differentiation under the integral sign for the right derivative (equation `(27)`). -/
theorem rightDeriv_criterionFun
    (hmeas : ∀ t, Measurable (fun x ↦ h x t)) (hcvx : ∀ x, ConvexOn ℝ univ (h x))
    (hint : HasIntegrableOneSidedDerivs Q h) (t₀ t : ℝ) :
    rightDeriv (criterionFun Q h t₀) t = ∫ x, rightDeriv (h x) t ∂Q := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  let F : ℕ → S → ℝ := fun k x ↦ slope (h x) t (t + 1 / ((k + 1 : ℕ) : ℝ))
  let bound : S → ℝ := fun x ↦ |leftDeriv (h x) t| + |rightDeriv (h x) (t + 1)|
  have hbound_int : Integrable bound Q := ((hint t).2.norm).add ((hint (t + 1)).1.norm)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) Q := fun k ↦ by
    simp only [F, slope_def_field]
    exact (((hmeas _).sub (hmeas _)).div measurable_const).aestronglyMeasurable
  have hF_bound : ∀ k, ∀ᵐ x ∂Q, ‖F k x‖ ≤ bound x := fun k ↦ Eventually.of_forall fun x ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_le : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos k
    have hlo : leftDeriv (h x) t ≤ F k x :=
      (leftDeriv_le_rightDeriv (hcvx x) t).trans
        (rightDeriv_le_slope (hcvx x) (lt_add_of_pos_right t hk_pos))
    have hhi : F k x ≤ rightDeriv (h x) (t + 1) :=
      (slope_le_leftDeriv (hcvx x) (lt_add_of_pos_right t hk_pos)).trans
        ((leftDeriv_le_rightDeriv (hcvx x) _).trans
          (monotone_rightDeriv (hcvx x) (by linarith)))
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (leftDeriv (h x) t), abs_nonneg (rightDeriv (h x) (t + 1))]
    · linarith [le_abs_self (rightDeriv (h x) (t + 1)), abs_nonneg (leftDeriv (h x) t)]
  have hF_lim : ∀ᵐ x ∂Q, Tendsto (fun k ↦ F k x) atTop (𝓝 (rightDeriv (h x) t)) :=
    Eventually.of_forall fun x ↦ by
      have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hasDerivWithinAt_rightDeriv (hcvx x) t)
      refine hd.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩)
      · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · simp only [mem_Ioi, lt_add_iff_pos_right]; positivity
  have htend_int : Tendsto (fun k ↦ ∫ x, F k x ∂Q) atTop (𝓝 (∫ x, rightDeriv (h x) t ∂Q)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have hslope_eq : ∀ k : ℕ,
      ∫ x, F k x ∂Q = slope (criterionFun Q h t₀) t (t + 1 / ((k + 1 : ℕ) : ℝ)) := by
    intro k
    set δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
    have h1 := integrable_sub_of_hasIntegrableOneSidedDerivs Q h hmeas hcvx hint t₀ (t + δ)
    have h2 := integrable_sub_of_hasIntegrableOneSidedDerivs Q h hmeas hcvx hint t₀ t
    simp only [F, slope_def_field, criterionFun_def]
    rw [← integral_sub h1 h2, integral_div]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [δ]
    ring
  simp_rw [hslope_eq] at htend_int
  have hM_lim : Tendsto (fun k ↦ slope (criterionFun Q h t₀) t (t + 1 / ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 (rightDeriv (criterionFun Q h t₀) t)) := by
    have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivWithinAt_rightDeriv hM_cvx t)
    refine hd.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩)
    · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simp only [mem_Ioi, lt_add_iff_pos_right]; positivity
  exact tendsto_nhds_unique hM_lim htend_int

/-- Differentiation under the integral sign for the left derivative (equation `(27)`). -/
theorem leftDeriv_criterionFun
    (hmeas : ∀ t, Measurable (fun x ↦ h x t)) (hcvx : ∀ x, ConvexOn ℝ univ (h x))
    (hint : HasIntegrableOneSidedDerivs Q h) (t₀ t : ℝ) :
    leftDeriv (criterionFun Q h t₀) t = ∫ x, leftDeriv (h x) t ∂Q := by
  let h_neg : S → ℝ → ℝ := fun x u ↦ h x (-u)
  have hmeas_neg : ∀ u, Measurable (fun x ↦ h_neg x u) := fun u ↦ hmeas (-u)
  have hcvx_neg : ∀ x, ConvexOn ℝ univ (h_neg x) := fun x ↦
    (hcvx x).comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hint_neg : HasIntegrableOneSidedDerivs Q h_neg := by
    intro u
    refine ⟨?_, ?_⟩
    · simpa [h_neg, rightDeriv_neg_fun (hcvx _)] using (hint (-u)).2.neg
    · simpa [h_neg, leftDeriv_neg_fun (hcvx _)] using (hint (-u)).1.neg
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have h1 := rightDeriv_criterionFun Q h_neg hmeas_neg hcvx_neg hint_neg (-t₀) (-t)
  have hlhs : rightDeriv (criterionFun Q h_neg (-t₀)) (-t) =
      -leftDeriv (criterionFun Q h t₀) t := by
    have hfun : criterionFun Q h_neg (-t₀) = fun u ↦ criterionFun Q h t₀ (-u) := by
      ext u; simp [criterionFun_def, h_neg]
    rw [hfun, rightDeriv_neg_fun hM_cvx (-t), neg_neg]
  have hrhs : ∫ x, rightDeriv (h_neg x) (-t) ∂Q = -∫ x, leftDeriv (h x) t ∂Q := by
    have hpt : (fun x ↦ rightDeriv (h_neg x) (-t)) = fun x ↦ -leftDeriv (h x) t := by
      ext x; simp [h_neg, rightDeriv_neg_fun (hcvx x)]
    rw [hpt, integral_neg]
  linarith

end CriterionFun

/-! ### 3. Minimum set, smallest/largest minimizers, and threshold equivalences -/

section Argmin

/-- The set `A(f)` of global minimizers of `f : ℝ → ℝ`. -/
def argminSet (f : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | IsMinOn f univ t}

/-- Unfolding lemma for `argminSet`. -/
theorem argminSet_def (f : ℝ → ℝ) :
    argminSet f = {t : ℝ | IsMinOn f univ t} := rfl

/-- Membership characterization for `argminSet`. -/
@[simp, grind =]
theorem mem_argminSet_iff {f : ℝ → ℝ} {m : ℝ} :
    m ∈ argminSet f ↔ ∀ t : ℝ, f m ≤ f t :=
  ⟨fun hm t ↦ hm (mem_univ t), fun hm t _ ↦ hm t⟩

/-- Derivative characterization of minimizers of a convex function on `ℝ` (equations `(6)` and
`(28)`): `m ∈ argminSet f ↔ leftDeriv f m ≤ 0 ∧ 0 ≤ rightDeriv f m`. -/
theorem mem_argminSet_iff_deriv {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (m : ℝ) :
    m ∈ argminSet f ↔ leftDeriv f m ≤ 0 ∧ 0 ≤ rightDeriv f m := by
  constructor
  · intro hm
    rw [mem_argminSet_iff] at hm
    refine ⟨?_, ?_⟩
    · have hslope : ∀ t < m, slope f t m ≤ 0 := by
        intro t ht
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm t)) (sub_nonneg.mpr ht.le)
      have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
        (hasDerivWithinAt_leftDeriv hf m)
      have hd' : Tendsto (fun t ↦ slope f t m) (𝓝[<] m) (𝓝 (leftDeriv f m)) := by
        simpa only [slope_comm] using hd
      exact le_of_tendsto hd' (eventually_nhdsWithin_of_forall fun t ht ↦ hslope t ht)
    · have hslope : ∀ t > m, 0 ≤ slope f m t := by
        intro t ht
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hm t)) (sub_nonneg.mpr ht.le)
      have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hasDerivWithinAt_rightDeriv hf m)
      exact ge_of_tendsto hd (eventually_nhdsWithin_of_forall fun t ht ↦ hslope t ht)
  · rintro ⟨hld, hrd⟩
    rw [mem_argminSet_iff]
    intro t
    have h := add_rightDeriv_mul_le hf m t
    rcases le_total m t with hmt | htm
    · nlinarith [sub_nonneg.mpr hmt]
    · have h' := add_leftDeriv_mul_le hf m t
      nlinarith [sub_nonpos.mpr htm]

/-- The minimum set of a convex function `f : ℝ → ℝ` is closed. -/
theorem isClosed_argminSet {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    IsClosed (argminSet f) := by
  rcases (argminSet f).eq_empty_or_nonempty with hemp | ⟨m₀, hm₀⟩
  · rw [hemp]; exact isClosed_empty
  · have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    have heq : argminSet f = {t : ℝ | f t ≤ f m₀} := by
      ext t
      rw [mem_argminSet_iff, mem_ofPred_eq]
      exact ⟨fun ht ↦ ht m₀, fun ht s ↦ ht.trans (mem_argminSet_iff.mp hm₀ s)⟩
    rw [heq]
    exact isClosed_le hcont continuous_const

/-- The smallest minimizing point `sInf (argminSet f)` of `f : ℝ → ℝ`. -/
noncomputable def smallestArgmin (f : ℝ → ℝ) : ℝ :=
  sInf (argminSet f)

/-- Unfolding lemma for `smallestArgmin`. -/
theorem smallestArgmin_def (f : ℝ → ℝ) :
    smallestArgmin f = sInf (argminSet f) := rfl

/-- The largest minimizing point `sSup (argminSet f)` of `f : ℝ → ℝ`. -/
noncomputable def largestArgmin (f : ℝ → ℝ) : ℝ :=
  sSup (argminSet f)

/-- Unfolding lemma for `largestArgmin`. -/
theorem largestArgmin_def (f : ℝ → ℝ) :
    largestArgmin f = sSup (argminSet f) := rfl

/-- When `argminSet f` is nonempty and bounded below, `smallestArgmin f` belongs to
`argminSet f`. -/
theorem smallestArgmin_mem {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hne : (argminSet f).Nonempty) (hbdd : BddBelow (argminSet f)) :
    smallestArgmin f ∈ argminSet f :=
  (isClosed_argminSet hf).csInf_mem hne hbdd

/-- When `argminSet f` is nonempty and bounded above, `largestArgmin f` belongs to
`argminSet f`. -/
theorem largestArgmin_mem {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hne : (argminSet f).Nonempty) (hbdd : BddAbove (argminSet f)) :
    largestArgmin f ∈ argminSet f :=
  (isClosed_argminSet hf).csSup_mem hne hbdd

/-- Smallest-minimizer threshold equivalence (Ferger, Theorem 1):
`t < smallestArgmin f ↔ rightDeriv f t < 0`. -/
theorem lt_smallestArgmin_iff_rightDeriv_neg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hne : (argminSet f).Nonempty) (hbdd : BddBelow (argminSet f)) (t : ℝ) :
    t < smallestArgmin f ↔ rightDeriv f t < 0 := by
  set m_star := smallestArgmin f
  have hm_star : m_star ∈ argminSet f := smallestArgmin_mem hf hne hbdd
  have hm_deriv := (mem_argminSet_iff_deriv hf m_star).mp hm_star
  constructor
  · intro ht
    by_contra hnonneg
    push Not at hnonneg
    have hld_le : leftDeriv f t ≤ 0 := (monotone_leftDeriv hf ht.le).trans hm_deriv.1
    have ht_mem : t ∈ argminSet f := (mem_argminSet_iff_deriv hf t).mpr ⟨hld_le, hnonneg⟩
    exact not_lt_of_ge (csInf_le hbdd ht_mem) ht
  · intro hneg
    by_contra hle
    push Not at hle
    have hrd_le : rightDeriv f m_star ≤ rightDeriv f t := monotone_rightDeriv hf hle
    linarith [hm_deriv.2]

/-- Negated smallest-minimizer equivalence: `smallestArgmin f ≤ t ↔ 0 ≤ rightDeriv f t`. -/
theorem smallestArgmin_le_iff_rightDeriv_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hne : (argminSet f).Nonempty) (hbdd : BddBelow (argminSet f)) (t : ℝ) :
    smallestArgmin f ≤ t ↔ 0 ≤ rightDeriv f t := by
  rw [← not_lt, lt_smallestArgmin_iff_rightDeriv_neg hf hne hbdd t, not_lt]

/-- Reflection identity: `largestArgmin f = -smallestArgmin (fun t ↦ f (-t))`. -/
theorem largestArgmin_eq_neg_smallestArgmin (f : ℝ → ℝ) :
    largestArgmin f = -smallestArgmin (fun t ↦ f (-t)) := by
  have hset : argminSet (fun t ↦ f (-t)) = -argminSet f := by
    ext x
    simp only [mem_argminSet_iff, Set.mem_neg]
    exact ⟨fun hx t ↦ by simpa using hx (-t), fun hx t ↦ by simpa using hx (-t)⟩
  rw [largestArgmin_def, smallestArgmin_def, hset, Real.sInf_neg, neg_neg]

/-- Largest-minimizer threshold equivalence: `largestArgmin f < t ↔ 0 < leftDeriv f t`. -/
theorem largestArgmin_lt_iff_leftDeriv_pos {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hne : (argminSet f).Nonempty) (hbdd : BddAbove (argminSet f)) (t : ℝ) :
    largestArgmin f < t ↔ 0 < leftDeriv f t := by
  let g : ℝ → ℝ := fun u ↦ f (-u)
  have hg_cvx : ConvexOn ℝ univ g := hf.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hset : argminSet g = -argminSet f := by
    ext x
    simp only [mem_argminSet_iff, Set.mem_neg, g]
    exact ⟨fun hx s ↦ by simpa using hx (-s), fun hx s ↦ by simpa using hx (-s)⟩
  have hg_ne : (argminSet g).Nonempty := hset ▸ hne.neg
  have hg_bdd : BddBelow (argminSet g) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨-b, fun x hx ↦ ?_⟩
    rw [hset, Set.mem_neg] at hx
    exact neg_le.mp (hb hx)
  rw [largestArgmin_eq_neg_smallestArgmin, neg_lt,
    lt_smallestArgmin_iff_rightDeriv_neg hg_cvx hg_ne hg_bdd (-t)]
  have hrd : rightDeriv g (-t) = -leftDeriv f t := by
    simpa [g] using rightDeriv_neg_fun hf (-t)
  rw [hrd]
  constructor <;> intro h <;> linarith

/-- Negated largest-minimizer equivalence: `t ≤ largestArgmin f ↔ leftDeriv f t ≤ 0`. -/
theorem le_largestArgmin_iff_leftDeriv_nonpos {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hne : (argminSet f).Nonempty) (hbdd : BddAbove (argminSet f)) (t : ℝ) :
    t ≤ largestArgmin f ↔ leftDeriv f t ≤ 0 := by
  rw [← not_lt, largestArgmin_lt_iff_leftDeriv_pos hf hne hbdd t, not_lt]

end Argmin

/-! ### 4. Empirical criterion and convex M-estimators -/

section Empirical

variable {S Ω : Type*} (h : S → ℝ → ℝ) (t₀ : ℝ) (X : ℕ → Ω → S)

/-- The empirical criterion `M_n(t) = (1 / n) ∑_{i=0}^{n-1} (h(X_i, t) - h(X_i, t₀))`
(equation `(4)`). -/
noncomputable def empiricalCriterion (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (h (X i ω) t - h (X i ω) t₀)

/-- Unfolding lemma for `empiricalCriterion`. -/
theorem empiricalCriterion_def (n : ℕ) (ω : Ω) (t : ℝ) :
    empiricalCriterion h t₀ X n ω t =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (h (X i ω) t - h (X i ω) t₀) := rfl

/-- The empirical criterion `empiricalCriterion h t₀ X n ω` is convex on `ℝ`. -/
theorem convexOn_empiricalCriterion (hcvx : ∀ x, ConvexOn ℝ univ (h x)) (n : ℕ) (ω : Ω) :
    ConvexOn ℝ univ (empiricalCriterion h t₀ X n ω) := by
  have hsum : ConvexOn ℝ univ
      (fun t ↦ ∑ i ∈ Finset.range n, (h (X i ω) t - h (X i ω) t₀)) := by
    induction n with
    | zero => simpa using convexOn_const (0 : ℝ) convex_univ
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add ((hcvx (X k ω)).sub (concaveOn_const (h (X k ω) t₀) convex_univ))
  exact hsum.smul (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))

/-- Right derivative of the empirical criterion `M_n`. -/
theorem rightDeriv_empiricalCriterion (hcvx : ∀ x, ConvexOn ℝ univ (h x))
    (n : ℕ) (ω : Ω) (t : ℝ) :
    rightDeriv (empiricalCriterion h t₀ X n ω) t =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, rightDeriv (h (X i ω)) t := by
  have hsum : HasDerivWithinAt
      (fun u ↦ ∑ i ∈ Finset.range n, (h (X i ω) u - h (X i ω) t₀))
      (∑ i ∈ Finset.range n, rightDeriv (h (X i ω)) t) (Ioi t) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_rightDeriv (hcvx (X i ω)) t).sub_const (h (X i ω) t₀)
  exact (hsum.const_mul (1 / (n : ℝ))).derivWithin (uniqueDiffWithinAt_Ioi t)

/-- Left derivative of the empirical criterion `M_n`. -/
theorem leftDeriv_empiricalCriterion (hcvx : ∀ x, ConvexOn ℝ univ (h x))
    (n : ℕ) (ω : Ω) (t : ℝ) :
    leftDeriv (empiricalCriterion h t₀ X n ω) t =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, leftDeriv (h (X i ω)) t := by
  have hsum : HasDerivWithinAt
      (fun u ↦ ∑ i ∈ Finset.range n, (h (X i ω) u - h (X i ω) t₀))
      (∑ i ∈ Finset.range n, leftDeriv (h (X i ω)) t) (Iio t) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_leftDeriv (hcvx (X i ω)) t).sub_const (h (X i ω) t₀)
  exact (hsum.const_mul (1 / (n : ℝ))).derivWithin (uniqueDiffWithinAt_Iio t)

/-- The convex M-estimator `m̂_n` defined as the smallest minimizing point of `M_n`. -/
noncomputable def smallestConvexMEstimator (n : ℕ) (ω : Ω) : ℝ :=
  smallestArgmin (empiricalCriterion h t₀ X n ω)

/-- Unfolding lemma for `smallestConvexMEstimator`. -/
theorem smallestConvexMEstimator_def (n : ℕ) (ω : Ω) :
    smallestConvexMEstimator h t₀ X n ω =
      smallestArgmin (empiricalCriterion h t₀ X n ω) := rfl

/-- The largest convex M-estimator `m̌_n` defined as the largest minimizing point of `M_n`. -/
noncomputable def largestConvexMEstimator (n : ℕ) (ω : Ω) : ℝ :=
  largestArgmin (empiricalCriterion h t₀ X n ω)

/-- Unfolding lemma for `largestConvexMEstimator`. -/
theorem largestConvexMEstimator_def (n : ℕ) (ω : Ω) :
    largestConvexMEstimator h t₀ X n ω =
      largestArgmin (empiricalCriterion h t₀ X n ω) := rfl

end Empirical

end Papers.arxiv_2311_17623
