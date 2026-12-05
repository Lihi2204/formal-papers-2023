module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prit Pritam Paikaray, Sanghamitra Beuria,
   Nigam Chandra Parida, "Numerical Approximation of Stochastic Volterra-Fredholm Integral
   Equation using Walsh Function", arXiv:2305.16678, https://arxiv.org/abs/2305.16678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16678.Defs

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6: Numerical Examples 1 and 2

This module formalizes the mathematical formulations, kernel regularity/supremum bounds, and
zero-noise exact baseline solutions for Examples 1 (`\label{1}`, `main.tex:490-493`) and 2
(`\label{2}`, `main.tex:529-532`) of Paikaray, Beuria, and Parida (`arXiv:2305.16678`):

* **Example 1 (`example1K`, `example1K₁`, `example1K₂`, `example1FDet`, `example1F`,
  `example1SVFIE`)**: kernel Lipschitz/supremum bounds on `[0, 1]²` and verification that
  `x(t) = t²` solves the zero-noise equation when the free printed parameter `s` in `sin(s+t)`
  is set to `s = 1` (`example1_det_exact_solution`, `example1_det_isSVFIESolution`).
* **Example 2 (`example2K`, `example2K₁`, `example2K₂`, `example2FDet`, `example2F`,
  `example2SVFIE`)**: kernel Lipschitz/supremum bounds on `[0, 1]²` and verification that
  `x(t) = cos(t)` solves the zero-noise equation (`example2_det_exact_solution`,
  `example2_det_isSVFIESolution`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2305_16678

/-! ### Auxiliary Euclidean Sum and Exponential Lipschitz Helpers -/

private lemma abs_add_abs_le_sqrt_two_mul (a b : ℝ) :
    |a| + |b| ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hrt : Real.sqrt ((|a| + |b|) ^ 2) ≤ Real.sqrt (2 * (a ^ 2 + b ^ 2)) :=
    Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (add_nonneg (abs_nonneg a) (abs_nonneg b)),
    Real.sqrt_mul (by positivity)] at hrt
  exact hrt

private lemma abs_exp_sub_exp_le_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have hordered : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := by
    intro a b hab hb0
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
        Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
      have hexp_c : Real.exp c ≤ 1 := Real.exp_le_one_iff.mpr (le_trans hc.2.le hb0)
      have hsub : 0 < b - a := sub_pos.mpr hlt
      rw [eq_div_iff hsub.ne'] at hslope
      calc Real.exp b - Real.exp a = Real.exp c * (b - a) := hslope.symm
        _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right hexp_c hsub.le
        _ = b - a := one_mul _
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    simpa only [neg_sub] using hordered u v huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hordered v u hvu hu

/-! ### Section 6, Example 1 (`\label{1}`, `main.tex:490-493`) -/

/-- Fredholm kernel `k(s, t) = cos(s + t)` of Example 1. -/
def example1K (s t : ℝ) : ℝ := Real.cos (s + t)

@[simp] lemma example1K_apply (s t : ℝ) : example1K s t = Real.cos (s + t) := by rfl

/-- Deterministic Volterra kernel `k₁(s, t) = s + t` of Example 1. -/
def example1K₁ (s t : ℝ) : ℝ := s + t

@[simp] lemma example1K₁_apply (s t : ℝ) : example1K₁ s t = s + t := by rfl

/-- Stochastic Volterra kernel `k₂(s, t) = exp(-3(s + t))` of Example 1. -/
def example1K₂ (s t : ℝ) : ℝ := Real.exp (-3 * (s + t))

@[simp] lemma example1K₂_apply (s t : ℝ) : example1K₂ s t = Real.exp (-3 * (s + t)) := by rfl

/-- Deterministic forcing part of Example 1 (`main.tex:492`), retaining the printed parameter
`s_param` in `sin(s_param + t)` (`s_param = 1` gives the exact deterministic baseline). -/
def example1FDet (s_param t : ℝ) : ℝ :=
  t ^ 2 + Real.sin (s_param + t) - 2 * Real.cos (1 + t) - 2 * Real.sin t - 7 * t ^ 4 / 12

lemma example1FDet_def (s_param t : ℝ) :
    example1FDet s_param t =
      t ^ 2 + Real.sin (s_param + t) - 2 * Real.cos (1 + t) - 2 * Real.sin t - 7 * t ^ 4 / 12 := by
  rfl

/-- Full stochastic forcing function `f(t, ω) = example1FDet s_param t + (1/40) B(t, ω)`
of Example 1 (`main.tex:492`). -/
def example1F {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (s_param t : ℝ) (ω : Ω) : ℝ :=
  example1FDet s_param t + B t.toNNReal ω / 40

lemma example1F_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (s_param t : ℝ) (ω : Ω) :
    example1F B s_param t ω = example1FDet s_param t + B t.toNNReal ω / 40 := by rfl

/-- Linear SVFIE predicate for Example 1 (`\label{1}`, `main.tex:492`). -/
def example1SVFIE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (s_param : ℝ) (x : ℝ → Ω → ℝ) : Prop :=
  IsSVFIESolution hB (example1F B s_param) (fun s t _ ↦ example1K s t)
    (fun s t _ ↦ example1K₁ s t) (fun s t _ ↦ example1K₂ s t) x

lemma example1SVFIE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (s_param : ℝ) (x : ℝ → Ω → ℝ) :
    example1SVFIE hB s_param x ↔
      IsSVFIESolution hB (example1F B s_param) (fun s t _ ↦ example1K s t)
        (fun s t _ ↦ example1K₁ s t) (fun s t _ ↦ example1K₂ s t) x := by exact Iff.rfl

/-- Kernel Lipschitz and supremum bounds for Example 1 on `[0, 1]²`. -/
theorem example1_kernel_bounds :
    (∀ s t u v : ℝ, |example1K s t - example1K u v| ≤
      Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
    (∀ s t : ℝ, |example1K s t| ≤ 1) ∧
    (∀ s t u v : ℝ, |example1K₁ s t - example1K₁ u v| ≤
      Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |example1K₁ s t| ≤ 2) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |example1K₂ s t - example1K₂ u v| ≤
        3 * Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |example1K₂ s t| ≤ 1) := by
  refine ⟨fun s t u v ↦ ?_, fun s t ↦ ?_, fun s t u v ↦ ?_, fun s hs t ht ↦ ?_,
    fun s hs t ht u hu v hv ↦ ?_, fun s hs t ht ↦ ?_⟩
  · calc |Real.cos (s + t) - Real.cos (u + v)|
        ≤ |(s + t) - (u + v)| := Real.abs_cos_sub_cos_le _ _
      _ = |(s - u) + (t - v)| := by ring_nf
      _ ≤ |s - u| + |t - v| := abs_add_le _ _
      _ ≤ Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) := abs_add_abs_le_sqrt_two_mul _ _
  · exact Real.abs_cos_le_one _
  · calc |(s + t) - (u + v)| = |(s - u) + (t - v)| := by ring_nf
      _ ≤ |s - u| + |t - v| := abs_add_le _ _
      _ ≤ Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) := abs_add_abs_le_sqrt_two_mul _ _
  · rw [example1K₁_apply, abs_of_nonneg (add_nonneg hs.1 ht.1)]
    linarith [hs.2, ht.2]
  · have hst0 : -3 * (s + t) ≤ 0 := by linarith [hs.1, ht.1]
    have huv0 : -3 * (u + v) ≤ 0 := by linarith [hu.1, hv.1]
    calc |Real.exp (-3 * (s + t)) - Real.exp (-3 * (u + v))|
        ≤ |-3 * (s + t) - -3 * (u + v)| := abs_exp_sub_exp_le_of_nonpos hst0 huv0
      _ = 3 * |(s - u) + (t - v)| := by
          rw [show -3 * (s + t) - -3 * (u + v) = -(3 * ((s - u) + (t - v))) by ring, abs_neg,
            abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      _ ≤ 3 * (|s - u| + |t - v|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ 3 * (Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_add_abs_le_sqrt_two_mul _ _) (by norm_num)
      _ = 3 * Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) := by ring
  · rw [example1K₂_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [hs.1, ht.1]

/-- Deterministic forcing Lipschitz bound for Example 1 on `[0, 1]`. -/
theorem example1FDet_lipschitz (s_param : ℝ) :
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |example1FDet s_param u - example1FDet s_param v| ≤ (28 / 3 : ℝ) * |u - v| := by
  intro u hu v hv
  have hsq : |u ^ 2 - v ^ 2| ≤ 2 * |u - v| := by
    rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [abs_of_nonneg (add_nonneg hu.1 hv.1)]; linarith [hu.2, hv.2]) (abs_nonneg _)
  have hsin_st : |Real.sin (s_param + u) - Real.sin (s_param + v)| ≤ |u - v| := by
    calc |Real.sin (s_param + u) - Real.sin (s_param + v)|
        ≤ |(s_param + u) - (s_param + v)| := Real.abs_sin_sub_sin_le _ _
      _ = |u - v| := by ring_nf
  have hcos : |2 * Real.cos (1 + u) - 2 * Real.cos (1 + v)| ≤ 2 * |u - v| := by
    rw [← mul_sub, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left
      (by simpa [add_sub_add_left_eq_sub] using Real.abs_cos_sub_cos_le (1 + u) (1 + v))
      (by norm_num)
  have hsin : |2 * Real.sin u - 2 * Real.sin v| ≤ 2 * |u - v| := by
    rw [← mul_sub, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) (by norm_num)
  have hquart : |7 * u ^ 4 / 12 - 7 * v ^ 4 / 12| ≤ (7 / 3 : ℝ) * |u - v| := by
    have hfac : 7 * u ^ 4 / 12 - 7 * v ^ 4 / 12 =
        (7 / 12 : ℝ) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) * (u - v) := by ring
    rw [hfac, abs_mul, abs_mul]
    have hpoly : |u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3| ≤ 4 := by
      rw [abs_of_nonneg (by positivity [hu.1, hv.1])]
      have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu.1 hu.2
      have hv3 : v ^ 3 ≤ 1 := pow_le_one₀ hv.1 hv.2
      have hu2v : u ^ 2 * v ≤ 1 := by
        simpa using mul_le_mul (pow_le_one₀ hu.1 hu.2) hv.2 hv.1 zero_le_one
      have huv2 : u * v ^ 2 ≤ 1 := by
        simpa using mul_le_mul hu.2 (pow_le_one₀ hv.1 hv.2) (pow_nonneg hv.1 2) zero_le_one
      linarith
    have h712 : |(7 / 12 : ℝ)| = 7 / 12 := by norm_num
    rw [h712]
    nlinarith [abs_nonneg (u - v)]
  have hsplit : example1FDet s_param u - example1FDet s_param v =
      (u ^ 2 - v ^ 2) + (Real.sin (s_param + u) - Real.sin (s_param + v)) -
      (2 * Real.cos (1 + u) - 2 * Real.cos (1 + v)) - (2 * Real.sin u - 2 * Real.sin v) -
      (7 * u ^ 4 / 12 - 7 * v ^ 4 / 12) := by
    dsimp [example1FDet]; ring
  rw [hsplit]
  have htri :
      |(u ^ 2 - v ^ 2) + (Real.sin (s_param + u) - Real.sin (s_param + v)) -
        (2 * Real.cos (1 + u) - 2 * Real.cos (1 + v)) - (2 * Real.sin u - 2 * Real.sin v) -
        (7 * u ^ 4 / 12 - 7 * v ^ 4 / 12)| ≤
      |u ^ 2 - v ^ 2| + |Real.sin (s_param + u) - Real.sin (s_param + v)| +
        |2 * Real.cos (1 + u) - 2 * Real.cos (1 + v)| + |2 * Real.sin u - 2 * Real.sin v| +
        |7 * u ^ 4 / 12 - 7 * v ^ 4 / 12| := by
    calc _ ≤ |(u ^ 2 - v ^ 2) + (Real.sin (s_param + u) - Real.sin (s_param + v)) -
              (2 * Real.cos (1 + u) - 2 * Real.cos (1 + v)) - (2 * Real.sin u - 2 * Real.sin v)| +
              |7 * u ^ 4 / 12 - 7 * v ^ 4 / 12| := abs_sub _ _
      _ ≤ |(u ^ 2 - v ^ 2) + (Real.sin (s_param + u) - Real.sin (s_param + v)) -
            (2 * Real.cos (1 + u) - 2 * Real.cos (1 + v))| + |2 * Real.sin u - 2 * Real.sin v| +
            |7 * u ^ 4 / 12 - 7 * v ^ 4 / 12| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ |(u ^ 2 - v ^ 2) + (Real.sin (s_param + u) - Real.sin (s_param + v))| +
            |2 * Real.cos (1 + u) - 2 * Real.cos (1 + v)| + |2 * Real.sin u - 2 * Real.sin v| +
            |7 * u ^ 4 / 12 - 7 * v ^ 4 / 12| :=
          add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ ≤ |u ^ 2 - v ^ 2| + |Real.sin (s_param + u) - Real.sin (s_param + v)| +
            |2 * Real.cos (1 + u) - 2 * Real.cos (1 + v)| + |2 * Real.sin u - 2 * Real.sin v| +
            |7 * u ^ 4 / 12 - 7 * v ^ 4 / 12| :=
          add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
  linarith

/-- Exact zero-noise baseline solution for Example 1 (`\label{1}`, `main.tex:492`) with `s = 1`:
`x(t) = t²` satisfies `x(t) = example1FDet 1 t + ∫₀¹ cos(s+t) s² ds + ∫₀ᵗ (s+t) s² ds`. -/
theorem example1_det_exact_solution (t : ℝ) :
    t ^ 2 = example1FDet 1 t +
      (∫ s in (0 : ℝ)..1, example1K s t * s ^ 2) +
      (∫ s in (0 : ℝ)..t, example1K₁ s t * s ^ 2) := by
  let F₁ : ℝ → ℝ := fun s ↦
    s ^ 2 * Real.sin (s + t) + 2 * s * Real.cos (s + t) - 2 * Real.sin (s + t)
  have hF₁_deriv : ∀ s : ℝ, HasDerivAt F₁ (example1K s t * s ^ 2) s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ x ^ 2) (2 * s ^ 1) s := hasDerivAt_pow 2 s
    have hsin : HasDerivAt (fun x ↦ Real.sin (x + t)) (Real.cos (s + t) * 1) s :=
      ((hasDerivAt_id s).add_const t).sin
    have hcos : HasDerivAt (fun x ↦ Real.cos (x + t)) (-Real.sin (s + t) * 1) s :=
      ((hasDerivAt_id s).add_const t).cos
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) s := (hasDerivAt_id s).const_mul 2
    have hcomb := ((h1.mul hsin).add (hlin.mul hcos)).sub (hsin.const_mul 2)
    refine hcomb.congr_deriv ?_
    simp only [example1K_apply, pow_one, mul_one]
    ring
  have hint₁ : IntervalIntegrable (fun s ↦ example1K s t * s ^ 2) volume 0 1 :=
    (Continuous.mul (Real.continuous_cos.comp (continuous_id.add continuous_const))
      (continuous_pow 2)).intervalIntegrable 0 1
  have hI₁ : ∫ s in (0 : ℝ)..1, example1K s t * s ^ 2 =
      2 * Real.cos (1 + t) - Real.sin (1 + t) + 2 * Real.sin t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF₁_deriv s) hint₁]
    dsimp [F₁]
    simp only [one_pow, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, zero_add]
    ring
  let F₂ : ℝ → ℝ := fun s ↦ s ^ 4 / 4 + t * s ^ 3 / 3
  have hF₂_deriv : ∀ s : ℝ, HasDerivAt F₂ (example1K₁ s t * s ^ 2) s := fun s ↦ by
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) (4 * s ^ 3 / 4) s :=
      (hasDerivAt_pow 4 s).div_const 4
    have h3 : HasDerivAt (fun x : ℝ ↦ t * x ^ 3 / 3) (t * (3 * s ^ 2) / 3) s :=
      ((hasDerivAt_pow 3 s).const_mul t).div_const 3
    refine (h4.add h3).congr_deriv ?_
    simp only [example1K₁_apply]
    ring
  have hint₂ : IntervalIntegrable (fun s ↦ example1K₁ s t * s ^ 2) volume 0 t :=
    (Continuous.mul (continuous_id.add continuous_const) (continuous_pow 2)).intervalIntegrable 0 t
  have hI₂ : ∫ s in (0 : ℝ)..t, example1K₁ s t * s ^ 2 = 7 * t ^ 4 / 12 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF₂_deriv s) hint₂]
    dsimp [F₂]
    ring
  rw [hI₁, hI₂, example1FDet_def]
  ring

/-- `IsSVFIESolution` verification for the zero-noise baseline of Example 1 on the genuine
filtered Brownian motion `gluedWienerProcess`. -/
theorem example1_det_isSVFIESolution :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredPreBrownianReal ℱ B P),
      IsSVFIESolution hB (fun t _ ↦ example1FDet 1 t) (fun s t _ ↦ example1K s t)
        (fun s t _ ↦ example1K₁ s t) (fun _ _ _ ↦ 0) (fun t _ ↦ t ^ 2) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hB : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hB, ?_⟩
  rw [isSVFIESolution_def]
  intro t ht
  let T : ℝ≥0 := ⟨t, ht.1⟩
  have h0 := (hB.itoIntegral_zero_indist hc).ae_eq_eval T
  have hzero : (fun (s : ℝ≥0) (_ : ℕ → C(unitInterval, ℝ)) ↦ (0 : ℝ) * (s : ℝ) ^ 2) = 0 := by
    ext; simp
  filter_upwards [h0] with ω hω
  have hito : hB.itoIntegral (fun (s : ℝ≥0) _ ↦ (0 : ℝ) * (s : ℝ) ^ 2) T ω = 0 := by
    rw [hzero, hω]; simp only [Pi.zero_apply]
  change t ^ 2 = example1FDet 1 t + (∫ s in (0 : ℝ)..1, example1K s t * s ^ 2) +
    (∫ s in (0 : ℝ)..t, example1K₁ s t * s ^ 2) +
    hB.itoIntegral (fun (s : ℝ≥0) _ ↦ (0 : ℝ) * (s : ℝ) ^ 2) T ω
  rw [hito, add_zero]
  exact example1_det_exact_solution t

/-! ### Section 6, Example 2 (`\label{2}`, `main.tex:529-532`) -/

/-- Fredholm kernel `k(s, t) = s + t` of Example 2. -/
def example2K (s t : ℝ) : ℝ := s + t

@[simp] lemma example2K_apply (s t : ℝ) : example2K s t = s + t := by rfl

/-- Deterministic Volterra kernel `k₁(s, t) = s - t` of Example 2. -/
def example2K₁ (s t : ℝ) : ℝ := s - t

@[simp] lemma example2K₁_apply (s t : ℝ) : example2K₁ s t = s - t := by rfl

/-- Stochastic Volterra kernel `k₂(s, t) = sin(s + t) / 125` of Example 2. -/
def example2K₂ (s t : ℝ) : ℝ := Real.sin (s + t) / 125

@[simp] lemma example2K₂_apply (s t : ℝ) : example2K₂ s t = Real.sin (s + t) / 125 := by rfl

/-- Deterministic forcing part `2 - cos(1) - (1 + t) sin(1)` of Example 2 (`main.tex:531`). -/
def example2FDet (t : ℝ) : ℝ :=
  2 - Real.cos 1 - (1 + t) * Real.sin 1

lemma example2FDet_def (t : ℝ) :
    example2FDet t = 2 - Real.cos 1 - (1 + t) * Real.sin 1 := by rfl

/-- Full stochastic forcing function `f(t, ω) = example2FDet t + sin(B(t, ω)) / 250`
of Example 2 (`main.tex:531`). -/
def example2F {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  example2FDet t + Real.sin (B t.toNNReal ω) / 250

lemma example2F_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    example2F B t ω = example2FDet t + Real.sin (B t.toNNReal ω) / 250 := by rfl

/-- Linear SVFIE predicate for Example 2 (`\label{2}`, `main.tex:531`). -/
def example2SVFIE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (x : ℝ → Ω → ℝ) : Prop :=
  IsSVFIESolution hB (example2F B) (fun s t _ ↦ example2K s t)
    (fun s t _ ↦ example2K₁ s t) (fun s t _ ↦ example2K₂ s t) x

lemma example2SVFIE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (x : ℝ → Ω → ℝ) :
    example2SVFIE hB x ↔
      IsSVFIESolution hB (example2F B) (fun s t _ ↦ example2K s t)
        (fun s t _ ↦ example2K₁ s t) (fun s t _ ↦ example2K₂ s t) x := by exact Iff.rfl

/-- Kernel Lipschitz and supremum bounds for Example 2 on `[0, 1]²`. -/
theorem example2_kernel_bounds :
    (∀ s t u v : ℝ, |example2K s t - example2K u v| ≤
      Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |example2K s t| ≤ 2) ∧
    (∀ s t u v : ℝ, |example2K₁ s t - example2K₁ u v| ≤
      Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |example2K₁ s t| ≤ 1) ∧
    (∀ s t u v : ℝ, |example2K₂ s t - example2K₂ u v| ≤
      (Real.sqrt 2 / 125) * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
    (∀ s t : ℝ, |example2K₂ s t| ≤ 1 / 125) := by
  refine ⟨fun s t u v ↦ ?_, fun s hs t ht ↦ ?_, fun s t u v ↦ ?_, fun s hs t ht ↦ ?_,
    fun s t u v ↦ ?_, fun s t ↦ ?_⟩
  · calc |(s + t) - (u + v)| = |(s - u) + (t - v)| := by ring_nf
      _ ≤ |s - u| + |t - v| := abs_add_le _ _
      _ ≤ Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) := abs_add_abs_le_sqrt_two_mul _ _
  · rw [example2K_apply, abs_of_nonneg (add_nonneg hs.1 ht.1)]; linarith [hs.2, ht.2]
  · calc |(s - t) - (u - v)| = |(s - u) - (t - v)| := by ring_nf
      _ ≤ |s - u| + |t - v| := abs_sub _ _
      _ ≤ Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) := abs_add_abs_le_sqrt_two_mul _ _
  · rw [example2K₁_apply, abs_sub_le_iff]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  · rw [example2K₂_apply, example2K₂_apply, ← sub_div, abs_div, show |(125 : ℝ)| = 125 by norm_num]
    have hsin : |Real.sin (s + t) - Real.sin (u + v)| ≤
        Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) := by
      calc |Real.sin (s + t) - Real.sin (u + v)|
          ≤ |(s + t) - (u + v)| := Real.abs_sin_sub_sin_le _ _
        _ = |(s - u) + (t - v)| := by ring_nf
        _ ≤ |s - u| + |t - v| := abs_add_le _ _
        _ ≤ Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) := abs_add_abs_le_sqrt_two_mul _ _
    calc |Real.sin (s + t) - Real.sin (u + v)| / 125
        ≤ Real.sqrt 2 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) / 125 := by gcongr
      _ = (Real.sqrt 2 / 125) * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2) := by ring
  · rw [example2K₂_apply, abs_div, show |(125 : ℝ)| = 125 by norm_num]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by norm_num)

/-- Deterministic forcing Lipschitz bound for Example 2 (`C = 1`). -/
theorem example2FDet_lipschitz (u v : ℝ) :
    |example2FDet u - example2FDet v| ≤ 1 * |u - v| := by
  have hsub : example2FDet u - example2FDet v = -(Real.sin 1) * (u - v) := by
    dsimp [example2FDet]; ring
  rw [hsub, abs_mul, abs_neg, one_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one 1)

/-- Exact zero-noise baseline solution for Example 2 (`\label{2}`, `main.tex:531`):
`x(t) = cos(t)` satisfies `x(t) = example2FDet t + ∫₀¹ (s+t) cos(s) ds + ∫₀ᵗ (s-t) cos(s) ds`. -/
theorem example2_det_exact_solution (t : ℝ) :
    Real.cos t = example2FDet t +
      (∫ s in (0 : ℝ)..1, example2K s t * Real.cos s) +
      (∫ s in (0 : ℝ)..t, example2K₁ s t * Real.cos s) := by
  let G₁ : ℝ → ℝ := fun s ↦ (s + t) * Real.sin s + Real.cos s
  have hG₁_deriv : ∀ s : ℝ, HasDerivAt G₁ (example2K s t * Real.cos s) s := fun s ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ x + t) 1 s := (hasDerivAt_id s).add_const t
    have hcomb := (hlin.mul (Real.hasDerivAt_sin s)).add (Real.hasDerivAt_cos s)
    refine hcomb.congr_deriv ?_
    simp only [example2K_apply, one_mul]
    ring
  have hint₁ : IntervalIntegrable (fun s ↦ example2K s t * Real.cos s) volume 0 1 :=
    ((continuous_id.add continuous_const).mul Real.continuous_cos).intervalIntegrable 0 1
  have hI₁ : ∫ s in (0 : ℝ)..1, example2K s t * Real.cos s =
      (1 + t) * Real.sin 1 + Real.cos 1 - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG₁_deriv s) hint₁]
    dsimp [G₁]
    simp only [Real.sin_zero, mul_zero, Real.cos_zero, zero_add]
  let G₂ : ℝ → ℝ := fun s ↦ (s - t) * Real.sin s + Real.cos s
  have hG₂_deriv : ∀ s : ℝ, HasDerivAt G₂ (example2K₁ s t * Real.cos s) s := fun s ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ x - t) 1 s := (hasDerivAt_id s).sub_const t
    have hcomb := (hlin.mul (Real.hasDerivAt_sin s)).add (Real.hasDerivAt_cos s)
    refine hcomb.congr_deriv ?_
    simp only [example2K₁_apply, one_mul]
    ring
  have hint₂ : IntervalIntegrable (fun s ↦ example2K₁ s t * Real.cos s) volume 0 t :=
    ((continuous_id.sub continuous_const).mul Real.continuous_cos).intervalIntegrable 0 t
  have hI₂ : ∫ s in (0 : ℝ)..t, example2K₁ s t * Real.cos s = Real.cos t - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG₂_deriv s) hint₂]
    dsimp [G₂]
    simp only [sub_self, zero_mul, Real.sin_zero, mul_zero, Real.cos_zero, zero_add]
  rw [hI₁, hI₂, example2FDet_def]
  ring

/-- `IsSVFIESolution` verification for the zero-noise baseline of Example 2 on the genuine
filtered Brownian motion `gluedWienerProcess`. -/
theorem example2_det_isSVFIESolution :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredPreBrownianReal ℱ B P),
      IsSVFIESolution hB (fun t _ ↦ example2FDet t) (fun s t _ ↦ example2K s t)
        (fun s t _ ↦ example2K₁ s t) (fun _ _ _ ↦ 0) (fun t _ ↦ Real.cos t) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hB : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hB, ?_⟩
  rw [isSVFIESolution_def]
  intro t ht
  let T : ℝ≥0 := ⟨t, ht.1⟩
  have h0 := (hB.itoIntegral_zero_indist hc).ae_eq_eval T
  have hzero : (fun (s : ℝ≥0) (_ : ℕ → C(unitInterval, ℝ)) ↦ (0 : ℝ) * Real.cos (s : ℝ)) = 0 := by
    ext; simp
  filter_upwards [h0] with ω hω
  have hito : hB.itoIntegral (fun (s : ℝ≥0) _ ↦ (0 : ℝ) * Real.cos (s : ℝ)) T ω = 0 := by
    rw [hzero, hω]; simp only [Pi.zero_apply]
  change Real.cos t = example2FDet t + (∫ s in (0 : ℝ)..1, example2K s t * Real.cos s) +
    (∫ s in (0 : ℝ)..t, example2K₁ s t * Real.cos s) +
    hB.itoIntegral (fun (s : ℝ≥0) _ ↦ (0 : ℝ) * Real.cos (s : ℝ)) T ω
  rw [hito, add_zero]
  exact example2_det_exact_solution t

end Papers.arxiv_2305_16678

end
