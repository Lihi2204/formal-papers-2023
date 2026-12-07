module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v2), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10888.Defs
public import Papers.arxiv_2307_10888.TwoDimKnownDrift

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Type II Error Control for 2D Unknown-Drift Diffusion Test (`arXiv:2307.10888v2`, Section 3.3)

Formalization under standard Lean axioms of the lower sub-Gaussian tail inequality for `statEst2D`
and the Type II error bound of Theorem `thm:2d_test_unknown drift` (`main_arxiv.tex` `L816–824`).
Although out-of-sample OLS leverage inflates the expectation of `statEst2D` and invalidates the
finite-sample Type I bound (`exists_testEst2DReject_typeI_gt_alpha` in `TwoDimUnknownDrift.lean`),
the same variance inflation stochastically dominates the centered known-drift statistic in the
lower tail: conditioning on the first-subsample estimator `mseDriftEst2D` and completing the
square column-by-column bounds the Laplace transform `E[exp(-λ statEst2D)]` by the centered MGF,
yielding the exact Type II guarantee `P(¬ testEst2DReject) ≤ β` under `n_t > 48 (-log β)` and
condition `(eq:cond_2d_power_driftunknown)`.

## Main declarations

* `Papers.«arxiv-2307.10888».measureReal_statEst2D_sub_mean_le_neg`: lower sub-Gaussian tail bound
  for `statEst2D` on `2 ≤ n - nₑ - 1`, `Even (n - nₑ - 1)`, and `0 ≤ t`.
* `Papers.«arxiv-2307.10888».measureReal_not_testEst2DReject_le_beta`: Theorem
  `thm:2d_test_unknown drift` (Type II error bound `≤ β` under `(eq:cond_2d_power_driftunknown)`).

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v2`): Section 3.3 (`L801–824`,
  `eq:Stilde2D`, `thm:2d_test_unknown drift`, `eq:cond_2d_power_driftunknown`).

## Formalization notes

* While the Type I claim of `thm:2d_test_unknown drift` (`L815`) fails in finite samples due to
  positive out-of-sample leverage (`TwoDimUnknownDrift.exists_testEst2DReject_typeI_gt_alpha`),
  the Type II claim (`L816–823`) holds under the pair-count parity `2 ≤ n - nₑ - 1` and
  `Even (n - nₑ - 1)` implicit in `(eq:Stilde2D)` (`L803`), without requiring any leverage cap or
  `1 - β ≥ α`.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2307_10888

/-! ### Columnwise Gaussian Laplace-transform dominance -/

section LaplaceDominance

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma integral_bivariate_gaussian_exp_shift_le {γ : ℝ} (hγ : 0 ≤ γ)
    (x₀ y₀ c₁ c₂ : ℝ) :
    ∫ q : ℝ × ℝ, Real.exp (-(γ * (x₀ * (q.2 + c₂) - y₀ * (q.1 + c₁)) ^ 2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      ∫ q : ℝ × ℝ, Real.exp (-(γ * (x₀ * q.2 - y₀ * q.1) ^ 2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let ν₁ : Measure ℝ := gaussianReal 0 1
  have hint_prod : ∀ d₁ d₂ : ℝ,
      Integrable (fun q : ℝ × ℝ ↦ Real.exp (-(γ * (x₀ * (q.2 + d₂) - y₀ * (q.1 + d₁)) ^ 2)))
        (ν₁.prod ν₁) := fun d₁ d₂ ↦
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hγ (sq_nonneg _)))
  change ∫ q : ℝ × ℝ, _ ∂(ν₁.prod ν₁) ≤ ∫ q : ℝ × ℝ, _ ∂(ν₁.prod ν₁)
  rw [integral_prod _ (hint_prod c₁ c₂),
    show (fun q : ℝ × ℝ ↦ Real.exp (-(γ * (x₀ * q.2 - y₀ * q.1) ^ 2))) =
      fun q : ℝ × ℝ ↦ Real.exp (-(γ * (x₀ * (q.2 + 0) - y₀ * (q.1 + 0)) ^ 2)) by
      ext q; simp,
    integral_prod _ (hint_prod 0 0)]
  let D : ℝ := 1 / 2 + γ * (x₀ ^ 2 + y₀ ^ 2)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let μ : ℝ := x₀ * c₂ - y₀ * c₁
  let s₁ : ℝ := -(γ * y₀ * μ) / D
  let s₂ : ℝ := (γ * x₀ * μ) / D
  have hquad : ∀ q₁ q₂ : ℝ,
      (q₁ ^ 2 + q₂ ^ 2) / 2 + γ * (x₀ * (q₂ + c₂) - y₀ * (q₁ + c₁)) ^ 2 =
        ((q₁ + s₁) ^ 2 + (q₂ + s₂) ^ 2) / 2 +
          γ * (x₀ * (q₂ + s₂) - y₀ * (q₁ + s₁)) ^ 2 + (γ * μ ^ 2 / 2) / D := fun q₁ q₂ ↦ by
    dsimp only [s₁, s₂, μ, D]
    field_simp [hD_pos.ne']
    ring
  let F : ℝ → ℝ → ℝ := fun q₁ q₂ ↦
    (√(2 * Real.pi))⁻¹ * ((√(2 * Real.pi))⁻¹ *
      Real.exp (-((q₁ ^ 2 + q₂ ^ 2) / 2 + γ * (x₀ * q₂ - y₀ * q₁) ^ 2)))
  have hpdf_rewrite : ∀ d₁ d₂ q₁ : ℝ,
      ∫ q₂ : ℝ, Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2)) ∂ν₁ =
        ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₂ *
          Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2)) := fun d₁ d₂ q₁ ↦ by
    change ∫ q₂ : ℝ, _ ∂gaussianReal 0 1 = _
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
  simp_rw [hpdf_rewrite]
  change ∫ q₁ : ℝ, _ ∂gaussianReal 0 1 ≤ ∫ q₁ : ℝ, _ ∂gaussianReal 0 1
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, ← integral_const_mul]
  have hint_unit : ∀ d₁ d₂ q₁ : ℝ,
      Integrable (fun q₂ : ℝ ↦ gaussianPDFReal 0 1 q₂ *
        Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2))) := fun d₁ d₂ q₁ ↦ by
    refine Integrable.mono' (integrable_gaussianPDFReal 0 1)
      (by fun_prop) (Filter.Eventually.of_forall fun q₂ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 q₂) (Real.exp_nonneg _))]
    refine mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 q₂) ?_
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hγ (sq_nonneg _))
  have hint_inner : ∀ d₁ d₂ q₁ : ℝ,
      Integrable (fun q₂ : ℝ ↦ gaussianPDFReal 0 1 q₁ *
        (gaussianPDFReal 0 1 q₂ *
          Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2)))) :=
    fun d₁ d₂ q₁ ↦ (hint_unit d₁ d₂ q₁).const_mul _
  have hpdf_combine : ∀ d₁ d₂ q₁ q₂ : ℝ,
      gaussianPDFReal 0 1 q₁ *
        (gaussianPDFReal 0 1 q₂ *
          Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2))) =
        (√(2 * Real.pi))⁻¹ * ((√(2 * Real.pi))⁻¹ *
          Real.exp (-((q₁ ^ 2 + q₂ ^ 2) / 2 +
            γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2))) := fun d₁ d₂ q₁ q₂ ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hexp : Real.exp (-q₁ ^ 2 / 2) *
        (Real.exp (-q₂ ^ 2 / 2) *
          Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2))) =
        Real.exp (-((q₁ ^ 2 + q₂ ^ 2) / 2 +
          γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-q₁ ^ 2 / 2) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-q₂ ^ 2 / 2) *
            Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2)))
        = (√(2 * Real.pi))⁻¹ * ((√(2 * Real.pi))⁻¹ *
            (Real.exp (-q₁ ^ 2 / 2) * (Real.exp (-q₂ ^ 2 / 2) *
              Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2))))) := by ring
      _ = _ := by rw [hexp]
  have hF_eq : ∀ q₁ q₂ : ℝ,
      gaussianPDFReal 0 1 q₁ *
        (gaussianPDFReal 0 1 q₂ *
          Real.exp (-(γ * (x₀ * (q₂ + 0) - y₀ * (q₁ + 0)) ^ 2))) = F q₁ q₂ := fun q₁ q₂ ↦ by
    simpa [F] using hpdf_combine 0 0 q₁ q₂
  have hpt_le : ∀ q₁ q₂ : ℝ,
      gaussianPDFReal 0 1 q₁ *
        (gaussianPDFReal 0 1 q₂ *
          Real.exp (-(γ * (x₀ * (q₂ + c₂) - y₀ * (q₁ + c₁)) ^ 2))) ≤
        F (q₁ + s₁) (q₂ + s₂) := fun q₁ q₂ ↦ by
    rw [hpdf_combine c₁ c₂ q₁ q₂]
    dsimp only [F]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    rw [Real.exp_le_exp, hquad q₁ q₂]
    have hrem : 0 ≤ (γ * μ ^ 2 / 2) / D :=
      div_nonneg (div_nonneg (mul_nonneg hγ (sq_nonneg _)) zero_le_two) hD_pos.le
    linarith
  have hint_F_shift : ∀ q₁ : ℝ, Integrable (fun q₂ : ℝ ↦ F (q₁ + s₁) (q₂ + s₂)) := fun q₁ ↦ by
    have h0 := hint_inner 0 0 (q₁ + s₁)
    simp_rw [hF_eq] at h0
    exact h0.comp_add_right s₂
  have hinner_le : ∀ q₁ : ℝ,
      ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₁ *
        (gaussianPDFReal 0 1 q₂ *
          Real.exp (-(γ * (x₀ * (q₂ + c₂) - y₀ * (q₁ + c₁)) ^ 2))) ≤
        ∫ q₂ : ℝ, F (q₁ + s₁) q₂ := fun q₁ ↦
    (integral_mono (hint_inner c₁ c₂ q₁) (hint_F_shift q₁) (hpt_le q₁)).trans_eq
      (integral_add_right_eq_self (fun q₂ : ℝ ↦ F (q₁ + s₁) q₂) s₂)
  have hint_outer : ∀ d₁ d₂ : ℝ, Integrable (fun q₁ : ℝ ↦
      ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₁ *
        (gaussianPDFReal 0 1 q₂ *
          Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2)))) :=
    fun d₁ d₂ ↦ by
      have hmeas_int : AEStronglyMeasurable (fun q₁ : ℝ ↦
          ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₁ *
            (gaussianPDFReal 0 1 q₂ *
              Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2)))) volume :=
        (StronglyMeasurable.integral_prod_right'
          (f := fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 *
            (gaussianPDFReal 0 1 p.2 *
              Real.exp (-(γ * (x₀ * (p.2 + d₂) - y₀ * (p.1 + d₁)) ^ 2))))
          (by fun_prop)).aestronglyMeasurable
      refine Integrable.mono' (integrable_gaussianPDFReal 0 1) hmeas_int
        (Filter.Eventually.of_forall fun q₁ ↦ ?_)
      have hnn : 0 ≤ ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₁ *
          (gaussianPDFReal 0 1 q₂ *
            Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2))) :=
        integral_nonneg fun q₂ ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 q₁)
          (mul_nonneg (gaussianPDFReal_nonneg 0 1 q₂) (Real.exp_nonneg _))
      rw [Real.norm_of_nonneg hnn, integral_const_mul]
      refine mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 q₁) ?_
      calc ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₂ *
              Real.exp (-(γ * (x₀ * (q₂ + d₂) - y₀ * (q₁ + d₁)) ^ 2))
          ≤ ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₂ := by
              refine integral_mono (hint_unit d₁ d₂ q₁) (integrable_gaussianPDFReal 0 1)
                fun q₂ ↦ mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 q₂) ?_
              rw [Real.exp_le_one_iff]
              exact neg_nonpos.mpr (mul_nonneg hγ (sq_nonneg _))
        _ = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hint_outer_F : Integrable (fun q₁ : ℝ ↦ ∫ q₂ : ℝ, F q₁ q₂) := by
    have h0 := hint_outer 0 0
    simpa only [hF_eq] using h0
  calc ∫ q₁ : ℝ, ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₁ *
          (gaussianPDFReal 0 1 q₂ *
            Real.exp (-(γ * (x₀ * (q₂ + c₂) - y₀ * (q₁ + c₁)) ^ 2)))
      ≤ ∫ q₁ : ℝ, ∫ q₂ : ℝ, F (q₁ + s₁) q₂ :=
        integral_mono (hint_outer c₁ c₂) (hint_outer_F.comp_add_right s₁) hinner_le
    _ = ∫ q₁ : ℝ, ∫ q₂ : ℝ, F q₁ q₂ :=
        integral_add_right_eq_self (fun q₁ : ℝ ↦ ∫ q₂ : ℝ, F q₁ q₂) s₁
    _ = ∫ q₁ : ℝ, ∫ q₂ : ℝ, gaussianPDFReal 0 1 q₁ *
          (gaussianPDFReal 0 1 q₂ *
            Real.exp (-(γ * (x₀ * (q₂ + 0) - y₀ * (q₁ + 0)) ^ 2))) := by
        simp_rw [hF_eq]

private lemma integral_pi_exp_det_shift_col_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (hγ : 0 ≤ γ) {a b : ι} (hab : a ≠ b)
    {R x₀ y₀ c₁ c₂ : (ι → ℝ) → ℝ}
    (hR_meas : Measurable R) (hx₀_meas : Measurable x₀) (hy₀_meas : Measurable y₀)
    (hc₁_meas : Measurable c₁) (hc₂_meas : Measurable c₂)
    (hR_nn : ∀ u, 0 ≤ R u) (hR_le : ∀ u, R u ≤ 1)
    (hR_inv : ∀ u q₁ q₂, R (update (update u a q₁) b q₂) = R u)
    (hx₀_inv : ∀ u q₁ q₂, x₀ (update (update u a q₁) b q₂) = x₀ u)
    (hy₀_inv : ∀ u q₁ q₂, y₀ (update (update u a q₁) b q₂) = y₀ u)
    (hc₁_inv : ∀ u q₁ q₂, c₁ (update (update u a q₁) b q₂) = c₁ u)
    (hc₂_inv : ∀ u q₁ q₂, c₂ (update (update u a q₁) b q₂) = c₂ u) :
    ∫ u, R u * Real.exp (-(γ * (x₀ u * (u b + c₂ u) - y₀ u * (u a + c₁ u)) ^ 2))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ∫ u, R u * Real.exp (-(γ * (x₀ u * u b - y₀ u * u a) ^ 2))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let ν₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hmp := TauCeti.measurePreserving_update_update (fun _ : ι ↦ gaussianReal 0 1) hab
  let G₁ : (ι → ℝ) → ℝ :=
    fun u ↦ R u * Real.exp (-(γ * (x₀ u * (u b + c₂ u) - y₀ u * (u a + c₁ u)) ^ 2))
  let G₀ : (ι → ℝ) → ℝ :=
    fun u ↦ R u * Real.exp (-(γ * (x₀ u * u b - y₀ u * u a) ^ 2))
  have hG₁_meas : Measurable G₁ := by fun_prop
  have hG₀_meas : Measurable G₀ := by fun_prop
  change ∫ u, G₁ u ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
    ∫ u, G₀ u ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)
  rw [← integral_comp_measurePreserving hmp hG₁_meas,
    ← integral_comp_measurePreserving hmp hG₀_meas]
  have hcomp₁ : (fun w : (ι → ℝ) × ℝ × ℝ ↦ G₁ (update (update w.1 a w.2.1) b w.2.2)) =
      fun w ↦ R w.1 *
        Real.exp (-(γ * (x₀ w.1 * (w.2.2 + c₂ w.1) - y₀ w.1 * (w.2.1 + c₁ w.1)) ^ 2)) := by
    ext ⟨u, q₁, q₂⟩
    simp [G₁, hR_inv, hx₀_inv, hy₀_inv, hc₁_inv, hc₂_inv, Function.update_self,
      Function.update_of_ne hab]
  have hcomp₀ : (fun w : (ι → ℝ) × ℝ × ℝ ↦ G₀ (update (update w.1 a w.2.1) b w.2.2)) =
      fun w ↦ R w.1 * Real.exp (-(γ * (x₀ w.1 * w.2.2 - y₀ w.1 * w.2.1) ^ 2)) := by
    ext ⟨u, q₁, q₂⟩
    simp [G₀, hR_inv, hx₀_inv, hy₀_inv, Function.update_self, Function.update_of_ne hab]
  rw [hcomp₁, hcomp₀]
  have hint₁ : Integrable (fun w : (ι → ℝ) × ℝ × ℝ ↦
      R w.1 * Real.exp (-(γ * (x₀ w.1 * (w.2.2 + c₂ w.1) - y₀ w.1 * (w.2.1 + c₁ w.1)) ^ 2)))
      (μ.prod ν₂) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hR_nn w.1) (Real.exp_nonneg _))]
      refine (mul_le_of_le_one_right (hR_nn w.1) ?_).trans (hR_le w.1)
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hγ (sq_nonneg _)))
  have hint₀ : Integrable (fun w : (ι → ℝ) × ℝ × ℝ ↦
      R w.1 * Real.exp (-(γ * (x₀ w.1 * w.2.2 - y₀ w.1 * w.2.1) ^ 2))) (μ.prod ν₂) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hR_nn w.1) (Real.exp_nonneg _))]
      refine (mul_le_of_le_one_right (hR_nn w.1) ?_).trans (hR_le w.1)
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hγ (sq_nonneg _)))
  change ∫ w, _ ∂(μ.prod ν₂) ≤ ∫ w, _ ∂(μ.prod ν₂)
  rw [integral_prod _ hint₁, integral_prod _ hint₀]
  refine integral_mono hint₁.integral_prod_left hint₀.integral_prod_left fun u ↦ ?_
  dsimp only
  rw [integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_bivariate_gaussian_exp_shift_le hγ (x₀ u) (y₀ u) (c₁ u) (c₂ u)) (hR_nn u)

private lemma integral_pi_exp_det_shift_pair_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (hγ : 0 ≤ γ) {i₀₀ i₀₁ i₁₀ i₁₁ : ι}
    (h00_01 : i₀₀ ≠ i₀₁) (h00_10 : i₀₀ ≠ i₁₀) (h00_11 : i₀₀ ≠ i₁₁)
    (h01_10 : i₀₁ ≠ i₁₀) (h01_11 : i₀₁ ≠ i₁₁) (h10_11 : i₁₀ ≠ i₁₁)
    {R c₀₀ c₀₁ c₁₀ c₁₁ : (ι → ℝ) → ℝ}
    (hR_meas : Measurable R) (hc₀₀_meas : Measurable c₀₀) (hc₀₁_meas : Measurable c₀₁)
    (hc₁₀_meas : Measurable c₁₀) (hc₁₁_meas : Measurable c₁₁)
    (hR_nn : ∀ u, 0 ≤ R u) (hR_le : ∀ u, R u ≤ 1)
    (hR_inv : ∀ u (p : ι), p ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) → ∀ v, R (update u p v) = R u)
    (hc₀₀_inv : ∀ u (p : ι), p ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) →
      ∀ v, c₀₀ (update u p v) = c₀₀ u)
    (hc₀₁_inv : ∀ u (p : ι), p ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) →
      ∀ v, c₀₁ (update u p v) = c₀₁ u)
    (hc₁₀_inv : ∀ u (p : ι), p ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) →
      ∀ v, c₁₀ (update u p v) = c₁₀ u)
    (hc₁₁_inv : ∀ u (p : ι), p ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) →
      ∀ v, c₁₁ (update u p v) = c₁₁ u) :
    ∫ u, R u * Real.exp (-(γ *
          ((u i₀₀ + c₀₀ u) * (u i₁₁ + c₁₁ u) - (u i₀₁ + c₀₁ u) * (u i₁₀ + c₁₀ u)) ^ 2))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ∫ u, R u * Real.exp (-(γ * (u i₀₀ * u i₁₁ - u i₀₁ * u i₁₀) ^ 2))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hm00 : i₀₀ ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) := by simp
  have hm01 : i₀₁ ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) := by simp
  have hm10 : i₁₀ ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) := by simp
  have hm11 : i₁₁ ∈ ({i₀₀, i₀₁, i₁₀, i₁₁} : Finset ι) := by simp
  have step1 := integral_pi_exp_det_shift_col_le hγ h10_11
    (R := R) (x₀ := fun u ↦ u i₀₀ + c₀₀ u) (y₀ := fun u ↦ u i₀₁ + c₀₁ u)
    (c₁ := c₁₀) (c₂ := c₁₁)
    hR_meas ((measurable_pi_apply i₀₀).add hc₀₀_meas) ((measurable_pi_apply i₀₁).add hc₀₁_meas)
    hc₁₀_meas hc₁₁_meas hR_nn hR_le
    (fun u q₁ q₂ ↦ by rw [hR_inv _ i₁₁ hm11, hR_inv _ i₁₀ hm10])
    (fun u q₁ q₂ ↦ by
      rw [Function.update_of_ne h00_11, Function.update_of_ne h00_10,
        hc₀₀_inv _ i₁₁ hm11, hc₀₀_inv _ i₁₀ hm10])
    (fun u q₁ q₂ ↦ by
      rw [Function.update_of_ne h01_11, Function.update_of_ne h01_10,
        hc₀₁_inv _ i₁₁ hm11, hc₀₁_inv _ i₁₀ hm10])
    (fun u q₁ q₂ ↦ by rw [hc₁₀_inv _ i₁₁ hm11, hc₁₀_inv _ i₁₀ hm10])
    (fun u q₁ q₂ ↦ by rw [hc₁₁_inv _ i₁₁ hm11, hc₁₁_inv _ i₁₀ hm10])
  have hrewrite1 :
      (fun u : ι → ℝ ↦ R u * Real.exp (-(γ *
          ((u i₀₀ + c₀₀ u) * u i₁₁ - (u i₀₁ + c₀₁ u) * u i₁₀) ^ 2))) =
        fun u ↦ R u * Real.exp (-(γ *
          ((-u i₁₀) * (u i₀₁ + c₀₁ u) - (-u i₁₁) * (u i₀₀ + c₀₀ u)) ^ 2)) := by
    ext u; congr 3; ring
  have hrewrite2 :
      (fun u : ι → ℝ ↦ R u * Real.exp (-(γ *
          ((-u i₁₀) * u i₀₁ - (-u i₁₁) * u i₀₀) ^ 2))) =
        fun u ↦ R u * Real.exp (-(γ * (u i₀₀ * u i₁₁ - u i₀₁ * u i₁₀) ^ 2)) := by
    ext u; congr 3; ring
  have step2 := integral_pi_exp_det_shift_col_le hγ h00_01
    (R := R) (x₀ := fun u ↦ -u i₁₀) (y₀ := fun u ↦ -u i₁₁)
    (c₁ := c₀₀) (c₂ := c₀₁)
    hR_meas (measurable_pi_apply i₁₀).neg (measurable_pi_apply i₁₁).neg
    hc₀₀_meas hc₀₁_meas hR_nn hR_le
    (fun u q₁ q₂ ↦ by rw [hR_inv _ i₀₁ hm01, hR_inv _ i₀₀ hm00])
    (fun u q₁ q₂ ↦ by rw [Function.update_of_ne h01_10.symm, Function.update_of_ne h00_10.symm])
    (fun u q₁ q₂ ↦ by rw [Function.update_of_ne h01_11.symm, Function.update_of_ne h00_11.symm])
    (fun u q₁ q₂ ↦ by rw [hc₀₀_inv _ i₀₁ hm01, hc₀₀_inv _ i₀₀ hm00])
    (fun u q₁ q₂ ↦ by rw [hc₀₁_inv _ i₀₁ hm01, hc₀₁_inv _ i₀₀ hm00])
  rw [hrewrite1] at step1
  rw [hrewrite2] at step2
  exact step1.trans step2

end LaplaceDominance

/-! ### Sub-Gaussian lower tail and Type II bound for `statEst2D` -/

section UnknownDriftPower

private def σCoordP (σ₁ σ₂ : ℝ) : Fin 2 → ℝ := ![σ₁, σ₂]

@[simp]
private lemma σCoordP_zero (σ₁ σ₂ : ℝ) : σCoordP σ₁ σ₂ 0 = σ₁ := rfl

@[simp]
private lemma σCoordP_one (σ₁ σ₂ : ℝ) : σCoordP σ₁ σ₂ 1 = σ₂ := rfl

private lemma isTimeDriftSDE1D_coordP {Ω : Type*}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W) (l : Fin 2) :
    IsTimeDriftSDE1D (fun t ω ↦ X t ω l) (fun ω ↦ x₀ ω l) (fun s ↦ b s l)
      (σCoordP σ₁ σ₂ l) (fun t ω ↦ W t ω l) := by
  fin_cases l
  · simpa using hX.coord_zero
  · simpa using hX.coord_one

private lemma hasLaw_brownianGrid_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hW : IsStandardBrownianVec W P)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (N : ℕ) :
    HasLaw (fun ω (p : Fin 2 × Fin N) ↦
        TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω p.1)
          (uniformGrid Δ N) ω p.2)
      (Measure.pi fun _ : Fin 2 × Fin N ↦ gaussianReal 0 1) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Y : Fin 2 → Fin N → Ω → ℝ := fun l k ω ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l) (uniformGrid Δ N) ω k
  have hmeas_vec : ∀ l : Fin 2,
      Measurable (TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
        (uniformGrid Δ N)) := fun l ↦
    TauCeti.measurable_normalizedBrownianIncrements fun s ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).measurable.comp
        (hW.measurable_eval (uniformGrid Δ N s))
  have hY_meas : ∀ l k, Measurable (Y l k) := fun l k ↦
    (measurable_pi_apply k).comp (hmeas_vec l)
  have hlaw_coord : ∀ l k, HasLaw (Y l k) (gaussianReal 0 1) P := fun l k ↦
    ⟨(hY_meas l k).aemeasurable, by
      have hlaw := (hW.coord_preBrownian l).hasLaw_normalizedBrownianIncrements
        (uniformGrid_strictMono hΔ N)
      exact ((measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) k).comp
        (hlaw.measurePreserving (hmeas_vec l))).map_eq⟩
  let G : Fin 2 → (ℝ≥0 → ℝ) → (Fin N → ℝ) := fun _ g k ↦
    (g (uniformGrid Δ N k.succ) - g (uniformGrid Δ N k.castSucc)) /
      √((uniformGrid Δ N k.succ : ℝ) - (uniformGrid Δ N k.castSucc : ℝ))
  have hG_meas : ∀ l : Fin 2, Measurable (G l) := fun _ ↦
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply (uniformGrid Δ N k.succ)).sub
        (measurable_pi_apply (uniformGrid Δ N k.castSucc))).div_const _
  have h1 : iIndepFun (fun l ω k ↦ Y l k ω) P :=
    (hW.coord_indep.comp G hG_meas).congr fun l ↦ Filter.Eventually.of_forall fun ω ↦ by
      ext k; simp [Y, G, TauCeti.normalizedBrownianIncrements_apply]
  have h2 : ∀ l : Fin 2, iIndepFun (Y l) P := fun l ↦ by
    have hlaw : HasLaw (fun ω k ↦ Y l k ω) (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) P :=
      (hW.coord_preBrownian l).hasLaw_normalizedBrownianIncrements (uniformGrid_strictMono hΔ N)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hY_meas l k).aemeasurable).mpr ?_
    rw [hlaw.map_eq]
    congr 1; funext k; exact (hlaw_coord l k).map_eq.symm
  have hind : iIndepFun (fun (p : Fin 2 × Fin N) ω ↦ Y p.1 p.2 ω) P :=
    iIndepFun_uncurry' hY_meas h1 h2
  refine ⟨(measurable_pi_iff.mpr fun p : Fin 2 × Fin N ↦ hY_meas p.1 p.2).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun p : Fin 2 × Fin N ↦
    (hY_meas p.1 p.2).aemeasurable).mp hind]
  congr 1; funext p; exact (hlaw_coord p.1 p.2).map_eq

private lemma exp_neg_le_quadratic_power {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · norm_num
  · have h2 := (prop_u_exp hu_pos).2
    rw [div_le_iff₀ (sq_pos_of_pos hu_pos)] at h2; linarith

/-- **Sub-Gaussian lower tail bound for `statEst2D`**: for `2 ≤ n - nₑ - 1`, `Even (n - nₑ - 1)`,
`σ₁ ≠ 0`, `σ₂ ≠ 0`, `0 < Δ`, and `0 ≤ t`,
`P.real {ω | statEst2D X f n nₑ Δ ω - 2 * σ₁² σ₂² ≤ -t} ≤`
`exp (-((n - nₑ - 1) * t² / (96 * σ₁⁴ σ₂⁴)))`. -/
theorem measureReal_statEst2D_sub_mean_le_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : Fin 2 → ℝ} {σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {n nₑ : ℕ}
    (hn2 : 2 ≤ n - nₑ - 1) (hn : Even (n - nₑ - 1))
    {Δ : ℝ≥0} (hΔ : 0 < Δ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | statEst2D X f n nₑ Δ ω - 2 * σ₁ ^ 2 * σ₂ ^ 2 ≤ -t} ≤
      Real.exp (-(((n - nₑ - 1 : ℕ) : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hΔ_real : (0 : ℝ) < (Δ : ℝ) := NNReal.coe_pos.mpr hΔ
  have hsqrtΔ_ne : √(Δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hΔ_real).ne'
  have hσ_ne : ∀ l : Fin 2, σCoordP σ₁ σ₂ l ≠ 0 := fun l ↦ by
    fin_cases l
    · exact hσ₁
    · exact hσ₂
  let m : ℕ := (n - nₑ - 1) / 2
  have hm_eq : 2 * m = n - nₑ - 1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
  have hm_pos : 0 < m := by omega
  have hm_real : (2 : ℝ) * (m : ℝ) = ((n - nₑ - 1 : ℕ) : ℝ) := by exact_mod_cast hm_eq
  have hsub_cast : (n : ℝ) - (nₑ : ℝ) - 1 = ((n - nₑ - 1 : ℕ) : ℝ) := by
    have hle0 : nₑ ≤ n := by omega
    rw [Nat.cast_sub (by omega : 1 ≤ n - nₑ), Nat.cast_sub hle0, Nat.cast_one]
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let N : ℕ := nₑ + 1 + 2 * m
  let Φ : Ω → Fin 2 × Fin N → ℝ := fun ω p ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω p.1) (uniformGrid Δ N) ω p.2
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp
      (TauCeti.measurable_normalizedBrownianIncrements fun s ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) p.1).measurable.comp
          (hW.measurable_eval (uniformGrid Δ N s)))
  have hΦ_law : HasLaw Φ (Measure.pi fun _ : Fin 2 × Fin N ↦ gaussianReal 0 1) P :=
    hasLaw_brownianGrid_pi hW hΔ N
  let μ_pi : Measure (Fin 2 × Fin N → ℝ) := Measure.pi fun _ : Fin 2 × Fin N ↦ gaussianReal 0 1
  let intF : ℕ → Fin 2 → ℝ := fun k l ↦
    ∫ s in ((k : ℝ) * (Δ : ℝ))..(((k + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l
  let estU : Fin 2 → (Fin 2 × Fin N → ℝ) → ℝ := fun l u ↦
    (∑ k : Fin nₑ, (θ l * intF k.1 l + σCoordP σ₁ σ₂ l * √(Δ : ℝ) * u (l, ⟨k.1, by omega⟩)) *
      intF k.1 l) / (∑ k : Fin nₑ, intF k.1 l ^ 2)
  have hestU_meas : ∀ l : Fin 2, Measurable (estU l) := fun l ↦ by fun_prop
  have hestU_inv : ∀ l : Fin 2, ∀ u (p : Fin 2 × Fin N), nₑ ≤ p.2.1 → ∀ v,
      estU l (update u p v) = estU l u := fun l u p hp v ↦ by
    dsimp only [estU]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (l, (⟨k.1, by omega⟩ : Fin N)) ≠ p := by
      intro heq
      have hk := congrArg (fun q : Fin 2 × Fin N ↦ q.2.1) heq
      dsimp at hk; omega
    rw [Function.update_of_ne hne]
  have hincr_eq : ∀ (k : Fin N) (l : Fin 2) (ω : Ω),
      X (((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)) ω l - X ((k.1 : ℝ) * (Δ : ℝ)) ω l =
        θ l * intF k.1 l + σCoordP σ₁ σ₂ l * √(Δ : ℝ) * Φ ω (l, k) := fun k l ω ↦ by
    have h1d := isTimeDriftSDE1D_coordP hX l
    have hs0 : 0 ≤ (k.1 : ℝ) * (Δ : ℝ) := by positivity
    have hst : (k.1 : ℝ) * (Δ : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ k.1
    have hinc := h1d.increment_eq hs0 hst ω
    have hnn_s : ((k.1 : ℝ) * (Δ : ℝ)).toNNReal = uniformGrid Δ N k.castSucc := by
      ext; rw [Real.coe_toNNReal _ hs0, uniformGrid_apply]; simp
    have hnn_t : (((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)).toNNReal = uniformGrid Δ N k.succ := by
      ext; rw [Real.coe_toNNReal _ (hs0.trans hst), uniformGrid_apply]; simp
    have hdiff : (uniformGrid Δ N k.succ : ℝ) - (uniformGrid Δ N k.castSucc : ℝ) = (Δ : ℝ) := by
      simp only [uniformGrid_apply, Fin.val_succ, Fin.val_castSucc, NNReal.coe_mul,
        NNReal.coe_natCast]
      push_cast; ring
    have hint_c : (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
        (WithLp.toLp 2 fun j : Fin 2 ↦ θ j * f s j) l) = θ l * intF k.1 l :=
      intervalIntegral.integral_const_mul _ _
    rw [hnn_s, hnn_t, hint_c] at hinc
    dsimp only [Φ]
    rw [TauCeti.normalizedBrownianIncrements_apply, hdiff, hinc]
    field_simp [hsqrtΔ_ne]
  have hestU_eq : ∀ (l : Fin 2) (ω : Ω), mseDriftEst2D X f nₑ Δ l ω = estU l (Φ ω) :=
    fun l ω ↦ by
      rw [mseDriftEst2D_apply, mseDriftEst1D_apply]
      dsimp only [estU, intF]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hincr_eq ⟨k.1, by omega⟩ l ω]
  let shiftU : Fin m → Fin 2 → Fin 2 → (Fin 2 × Fin N → ℝ) → ℝ := fun r j l u ↦
    ((θ l - estU l u) / (σCoordP σ₁ σ₂ l * √(Δ : ℝ))) * intF (nₑ + 1 + 2 * r.1 + j.1) l
  have hshiftU_meas : ∀ r j l, Measurable (shiftU r j l) := fun r j l ↦ by
    dsimp only [shiftU]
    exact ((measurable_const.sub (hestU_meas l)).div_const _).mul_const _
  have hshiftU_inv : ∀ r j l u (p : Fin 2 × Fin N), nₑ ≤ p.2.1 → ∀ v,
      shiftU r j l (update u p v) = shiftU r j l u := fun r j l u p hp v ↦ by
    simp only [shiftU, hestU_inv l u p hp v]
  let idx : Fin m → Fin 2 → Fin 2 → Fin 2 × Fin N :=
    fun r j l ↦ (l, ⟨nₑ + 1 + 2 * r.1 + j.1, by omega⟩)
  let shiftedDetSq : Fin m → (Fin 2 × Fin N → ℝ) → ℝ := fun r u ↦
    ((u (idx r 0 0) + shiftU r 0 0 u) * (u (idx r 1 1) + shiftU r 1 1 u) -
      (u (idx r 0 1) + shiftU r 0 1 u) * (u (idx r 1 0) + shiftU r 1 0 u)) ^ 2
  let unshiftedDetSq : Fin m → (Fin 2 × Fin N → ℝ) → ℝ := fun r u ↦
    (u (idx r 0 0) * u (idx r 1 1) - u (idx r 0 1) * u (idx r 1 0)) ^ 2
  have hpair_eq : ∀ (r : Fin m) (ω : Ω),
      estPairDetSq2D X f nₑ Δ r.1 ω = σ₁ ^ 2 * σ₂ ^ 2 * shiftedDetSq r (Φ ω) := fun r ω ↦ by
    have hcoord : ∀ j l : Fin 2,
        estCenteredIncr2D X f nₑ Δ r.1 j l ω =
          σCoordP σ₁ σ₂ l * (Φ ω (idx r j l) + shiftU r j l (Φ ω)) := fun j l ↦ by
      rw [estCenteredIncr2D_apply, normIncr1D_apply,
        hincr_eq ⟨nₑ + 1 + 2 * r.1 + j.1, by omega⟩ l ω, hestU_eq l ω]
      dsimp only [idx, shiftU, intF]
      have hσl := hσ_ne l
      field_simp [hσl, hsqrtΔ_ne]
      ring
    rw [estPairDetSq2D_apply, hcoord 0 0, hcoord 1 1, hcoord 0 1, hcoord 1 0]
    simp only [σCoordP_zero, σCoordP_one, shiftedDetSq]
    ring
  let μ : ℝ := 2 * σ₁ ^ 2 * σ₂ ^ 2
  let c4 : ℝ := σ₁ ^ 4 * σ₂ ^ 4
  have hc4_pos : 0 < c4 := by dsimp [c4]; positivity
  let lam : ℝ := t / (24 * c4)
  have hlam : 0 ≤ lam := div_nonneg ht (by positivity)
  let γ : ℝ := lam * (σ₁ ^ 2 * σ₂ ^ 2)
  have hγ : 0 ≤ γ := mul_nonneg hlam (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let term : ℕ → Fin m → (Fin 2 × Fin N → ℝ) → ℝ := fun s r u ↦
    if r.1 < s then Real.exp (-(γ * unshiftedDetSq r u)) else Real.exp (-(γ * shiftedDetSq r u))
  have hterm_meas : ∀ s r, Measurable (term s r) := fun s r ↦ by
    dsimp only [term]
    split_ifs
    · dsimp only [unshiftedDetSq]; fun_prop
    · have h00 := hshiftU_meas r 0 0
      have h11 := hshiftU_meas r 1 1
      have h01 := hshiftU_meas r 0 1
      have h10 := hshiftU_meas r 1 0
      dsimp only [shiftedDetSq]; fun_prop
  have hterm_nn : ∀ s r u, 0 ≤ term s r u := fun s r u ↦ by
    dsimp only [term]; split_ifs <;> exact Real.exp_nonneg _
  have hterm_le1 : ∀ s r u, term s r u ≤ 1 := fun s r u ↦ by
    dsimp only [term]
    split_ifs <;> {
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hγ (sq_nonneg _))
    }
  have hind_step : ∀ s : ℕ, s ≤ m →
      ∫ u, (∏ r : Fin m, term 0 r u) ∂μ_pi ≤ ∫ u, (∏ r : Fin m, term s r u) ∂μ_pi := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      refine (ih (Nat.le_of_succ_le hs)).trans ?_
      let r₀ : Fin m := ⟨s, hs⟩
      let R : (Fin 2 × Fin N → ℝ) → ℝ := fun u ↦ ∏ r ∈ Finset.univ.erase r₀, term s r u
      have hprod_s : (fun u ↦ ∏ r : Fin m, term s r u) =
          fun u ↦ R u * Real.exp (-(γ * shiftedDetSq r₀ u)) := by
        ext u
        rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ term s r u) (Finset.mem_univ r₀),
          mul_comm]
        congr 1
        simp [term, r₀]
      have hprod_succ : (fun u ↦ ∏ r : Fin m, term (s + 1) r u) =
          fun u ↦ R u * Real.exp (-(γ * unshiftedDetSq r₀ u)) := by
        ext u
        rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ term (s + 1) r u) (Finset.mem_univ r₀),
          mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne : r.1 ≠ s := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
          have hiff : (r.1 < s + 1) ↔ (r.1 < s) := by omega
          simp [term, hiff]
        · simp [term, r₀]
      rw [hprod_s, hprod_succ]
      have hR_meas : Measurable R :=
        Finset.measurable_prod _ fun r _ ↦ hterm_meas s r
      have hR_nn : ∀ u, 0 ≤ R u := fun u ↦ Finset.prod_nonneg fun r _ ↦ hterm_nn s r u
      have hR_le : ∀ u, R u ≤ 1 := fun u ↦ by
        calc R u ≤ ∏ _r ∈ Finset.univ.erase r₀, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun r _ ↦ hterm_nn s r u) fun r _ ↦ hterm_le1 s r u
          _ = 1 := Finset.prod_const_one
      let S₄ : Finset (Fin 2 × Fin N) :=
        {idx r₀ 0 0, idx r₀ 0 1, idx r₀ 1 0, idx r₀ 1 1}
      have hp_ge : ∀ p ∈ S₄, nₑ ≤ p.2.1 := by
        intro p hp
        simp only [S₄, Finset.mem_insert, Finset.mem_singleton, idx] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> dsimp <;> omega
      have hidx_ne_other : ∀ r ∈ Finset.univ.erase r₀, ∀ j l : Fin 2, ∀ p ∈ S₄,
          idx r j l ≠ p := by
        intro r hr j l p hp heq
        have hne : r.1 ≠ s := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
        have hj : j.1 < 2 := j.2
        simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> {
          have hk := congrArg (fun q : Fin 2 × Fin N ↦ q.2.1) heq
          simp only [idx, r₀] at hk
          omega
        }
      have hR_inv : ∀ u p, p ∈ S₄ → ∀ v, R (update u p v) = R u := fun u p hp v ↦ by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have h00 := Function.update_of_ne (hidx_ne_other r hr 0 0 p hp) v u
        have h11 := Function.update_of_ne (hidx_ne_other r hr 1 1 p hp) v u
        have h01 := Function.update_of_ne (hidx_ne_other r hr 0 1 p hp) v u
        have h10 := Function.update_of_ne (hidx_ne_other r hr 1 0 p hp) v u
        have hs00 := hshiftU_inv r 0 0 u p (hp_ge p hp) v
        have hs11 := hshiftU_inv r 1 1 u p (hp_ge p hp) v
        have hs01 := hshiftU_inv r 0 1 u p (hp_ge p hp) v
        have hs10 := hshiftU_inv r 1 0 u p (hp_ge p hp) v
        dsimp only [term]
        split_ifs
        · simp [unshiftedDetSq, h00, h11, h01, h10]
        · simp [shiftedDetSq, h00, h11, h01, h10, hs00, hs11, hs01, hs10]
      exact integral_pi_exp_det_shift_pair_le hγ
        (by simp [idx]) (by simp [idx]) (by simp [idx])
        (by simp [idx]) (by simp [idx]) (by simp [idx])
        hR_meas (hshiftU_meas r₀ 0 0) (hshiftU_meas r₀ 0 1)
        (hshiftU_meas r₀ 1 0) (hshiftU_meas r₀ 1 1)
        hR_nn hR_le hR_inv
        (fun u p hp v ↦ hshiftU_inv r₀ 0 0 u p (hp_ge p hp) v)
        (fun u p hp v ↦ hshiftU_inv r₀ 0 1 u p (hp_ge p hp) v)
        (fun u p hp v ↦ hshiftU_inv r₀ 1 0 u p (hp_ge p hp) v)
        (fun u p hp v ↦ hshiftU_inv r₀ 1 1 u p (hp_ge p hp) v)
  let emb : Fin 2 × Fin (2 * m) ↪ Fin 2 × Fin N :=
    ⟨fun q ↦ (q.1, ⟨nₑ + 1 + q.2.1, by omega⟩), by
      rintro ⟨l₁, t₁⟩ ⟨l₂, t₂⟩ h
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      ext
      · exact h.1
      · dsimp; omega⟩
  have hmp_emb := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin 2 × Fin N ↦ gaussianReal 0 1) emb
  let Φ₂ : Ω → Fin 2 × Fin (2 * m) → ℝ := fun ω p ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω p.1)
      (uniformGrid Δ (2 * m)) ω p.2
  have hΦ₂_meas : Measurable Φ₂ := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp
      (TauCeti.measurable_normalizedBrownianIncrements fun s ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) p.1).measurable.comp
          (hW.measurable_eval (uniformGrid Δ (2 * m) s)))
  have hΦ₂_law : HasLaw Φ₂ (Measure.pi fun _ : Fin 2 × Fin (2 * m) ↦ gaussianReal 0 1) P :=
    hasLaw_brownianGrid_pi hW hΔ (2 * m)
  let X_zero : ℝ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun s ω ↦ WithLp.toLp 2 ![σ₁ * W s ω 0, σ₂ * W s ω 1]
  have hX_zero : IsTimeDriftSDE2D X_zero 0 0 σ₁ σ₂ W :=
    isTimeDriftSDE2D_iff.mpr
      ⟨fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ ↦ by simp [X_zero]⟩
  have hpair_zero : ∀ (r : Fin m) (ω : Ω),
      pairDetSq2D X_zero 0 Δ r.1 ω =
        σ₁ ^ 2 * σ₂ ^ 2 *
          (Φ₂ ω (0, ⟨2 * r.1, by omega⟩) * Φ₂ ω (1, ⟨2 * r.1 + 1, by omega⟩) -
            Φ₂ ω (1, ⟨2 * r.1, by omega⟩) * Φ₂ ω (0, ⟨2 * r.1 + 1, by omega⟩)) ^ 2 := fun r ω ↦ by
    have hcoord0 : ∀ j l : Fin 2,
        centeredIncr2D X_zero 0 Δ r.1 j ω l =
          σCoordP σ₁ σ₂ l * Φ₂ ω (l, ⟨2 * r.1 + j.1, by omega⟩) := fun j l ↦ by
      rw [centeredIncr2D_apply, centeredIncr1D_apply]
      have hs0 : 0 ≤ ((2 * r.1 + j.1 : ℕ) : ℝ) * (Δ : ℝ) := by positivity
      have hst : ((2 * r.1 + j.1 : ℕ) : ℝ) * (Δ : ℝ) ≤
          (((2 * r.1 + j.1 : ℕ) + 1 : ℕ) : ℝ) * (Δ : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (2 * r.1 + j.1)) Δ.coe_nonneg
      have h1d := isTimeDriftSDE1D_coordP hX_zero l
      have hinc := h1d.increment_eq hs0 hst ω
      have hnn_s : (((2 * r.1 + j.1 : ℕ) : ℝ) * (Δ : ℝ)).toNNReal =
          uniformGrid Δ (2 * m) (⟨2 * r.1 + j.1, by omega⟩ : Fin (2 * m)).castSucc := by
        ext; rw [Real.coe_toNNReal _ hs0, uniformGrid_apply]; simp
      have hnn_t : ((((2 * r.1 + j.1 : ℕ) + 1 : ℕ) : ℝ) * (Δ : ℝ)).toNNReal =
          uniformGrid Δ (2 * m) (⟨2 * r.1 + j.1, by omega⟩ : Fin (2 * m)).succ := by
        ext; rw [Real.coe_toNNReal _ (hs0.trans hst), uniformGrid_apply]; simp
      have hdiff :
          (uniformGrid Δ (2 * m) (⟨2 * r.1 + j.1, by omega⟩ : Fin (2 * m)).succ : ℝ) -
            (uniformGrid Δ (2 * m) (⟨2 * r.1 + j.1, by omega⟩ : Fin (2 * m)).castSucc : ℝ) =
            (Δ : ℝ) := by
        simp only [uniformGrid_apply, Fin.val_succ, Fin.val_castSucc, NNReal.coe_mul,
          NNReal.coe_natCast]
        push_cast; ring
      have h0_fn : (fun s : ℝ ↦ (0 : ℝ → EuclideanSpace ℝ (Fin 2)) s l) = fun _ ↦ 0 := rfl
      rw [hnn_s, hnn_t, h0_fn, intervalIntegral.integral_zero, zero_add] at hinc
      dsimp only [Φ₂]
      rw [TauCeti.normalizedBrownianIncrements_apply, hdiff, hinc, h0_fn,
        intervalIntegral.integral_zero, sub_zero]
      field_simp [hsqrtΔ_ne]
    rw [pairDetSq2D_apply, hcoord0 0 0, hcoord0 1 1, hcoord0 0 1, hcoord0 1 0]
    simp only [σCoordP_zero, σCoordP_one]
    have h0 : (⟨2 * r.1 + (0 : Fin 2).1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1, by omega⟩ := by
      ext; simp
    have h1 : (⟨2 * r.1 + (1 : Fin 2).1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1 + 1, by omega⟩ := by
      ext; simp
    rw [h0, h1]
    ring
  let H_2m : (Fin 2 × Fin (2 * m) → ℝ) → ℝ := fun v ↦
    ∏ r : Fin m, Real.exp (-(γ *
      (v (0, ⟨2 * r.1, by omega⟩) * v (1, ⟨2 * r.1 + 1, by omega⟩) -
        v (1, ⟨2 * r.1, by omega⟩) * v (0, ⟨2 * r.1 + 1, by omega⟩)) ^ 2))
  have hH_2m_meas : Measurable H_2m := by
    dsimp only [H_2m]; fun_prop
  have hunshifted_eq_zero :
      ∫ u, (∏ r : Fin m, term m r u) ∂μ_pi =
        ∫ ω, (∏ r : Fin m, Real.exp (-lam * pairDetSq2D X_zero 0 Δ r.1 ω)) ∂P := by
    have hterm_m : (fun u ↦ ∏ r : Fin m, term m r u) =
        fun u ↦ H_2m (fun q ↦ u (emb q)) := by
      ext u
      dsimp only [H_2m]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have he00 : idx r 0 0 = emb (0, ⟨2 * r.1, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by change (nₑ + 1) + 2 * r.1 + 0 = (nₑ + 1) + 2 * r.1; omega))
      have he11 : idx r 1 1 = emb (1, ⟨2 * r.1 + 1, by omega⟩) :=
        Prod.ext rfl
          (Fin.ext (by change (nₑ + 1) + 2 * r.1 + 1 = (nₑ + 1) + (2 * r.1 + 1); omega))
      have he01 : idx r 0 1 = emb (1, ⟨2 * r.1, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by change (nₑ + 1) + 2 * r.1 + 0 = (nₑ + 1) + 2 * r.1; omega))
      have he10 : idx r 1 0 = emb (0, ⟨2 * r.1 + 1, by omega⟩) :=
        Prod.ext rfl
          (Fin.ext (by change (nₑ + 1) + 2 * r.1 + 1 = (nₑ + 1) + (2 * r.1 + 1); omega))
      simp only [term, r.2, ↓reduceIte, unshiftedDetSq, he00, he11, he01, he10]
    rw [hterm_m, integral_comp_measurePreserving hmp_emb hH_2m_meas,
      ← integral_comp_measurePreserving (hΦ₂_law.measurePreserving hΦ₂_meas) hH_2m_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [H_2m]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [hpair_zero r ω]
    congr 1; dsimp only [γ]; ring
  let E₀ : Fin m → Ω → ℝ := fun r ω ↦ Real.exp (-lam * pairDetSq2D X_zero 0 Δ r.1 ω)
  have hS₀_ind : iIndepFun (fun r : Fin m ↦ pairDetSq2D X_zero 0 Δ r.1) P :=
    iIndepFun_pairDetSq2D hX_zero hW hΔ m
  have hS₀_mem : ∀ r : Fin m, MemLp (pairDetSq2D X_zero 0 Δ r.1) 2 P := fun r ↦
    memLp_pairDetSq2D_two hX_zero hW hΔ hσ₁ hσ₂ r.1
  have hS₀_nn : ∀ r : Fin m, ∀ ω, 0 ≤ pairDetSq2D X_zero 0 Δ r.1 ω := fun r ω ↦ by
    rw [pairDetSq2D_apply]; exact sq_nonneg _
  have hE₀_int : ∀ r : Fin m, Integrable (E₀ r) P := fun r ↦
    Integrable.of_bound
      ((hS₀_mem r).aestronglyMeasurable.aemeasurable.const_mul (-lam) |>.exp).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hlam (hS₀_nn r ω)))
  have hE₀_bound : ∀ r : Fin m, ∫ ω, E₀ r ω ∂P ≤ Real.exp (-lam * μ + 12 * lam ^ 2 * c4) :=
    fun r ↦ by
      have hS_int : Integrable (pairDetSq2D X_zero 0 Δ r.1) P :=
        (hS₀_mem r).integrable one_le_two
      have hS_sq_int : Integrable (fun ω ↦ pairDetSq2D X_zero 0 Δ r.1 ω ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm (hS₀_mem r).aestronglyMeasurable).mp (hS₀_mem r)
          |>.congr (Filter.Eventually.of_forall fun _ ↦ by simp)
      have hpt : ∀ ω, E₀ r ω ≤ 1 - lam * pairDetSq2D X_zero 0 Δ r.1 ω +
          (lam ^ 2 / 2) * pairDetSq2D X_zero 0 Δ r.1 ω ^ 2 := fun ω ↦ by
        have h := exp_neg_le_quadratic_power (mul_nonneg hlam (hS₀_nn r ω))
        change Real.exp (-lam * pairDetSq2D X_zero 0 Δ r.1 ω) ≤ _
        rw [neg_mul] at *; linarith [show (lam * pairDetSq2D X_zero 0 Δ r.1 ω) ^ 2 / 2 =
          (lam ^ 2 / 2) * pairDetSq2D X_zero 0 Δ r.1 ω ^ 2 by ring]
      have hint_rhs : Integrable (fun ω ↦ 1 - lam * pairDetSq2D X_zero 0 Δ r.1 ω +
          (lam ^ 2 / 2) * pairDetSq2D X_zero 0 Δ r.1 ω ^ 2) P :=
        ((integrable_const (1 : ℝ)).sub (hS_int.const_mul lam)).add
          (hS_sq_int.const_mul (lam ^ 2 / 2))
      have hi_le := integral_mono (hE₀_int r) hint_rhs hpt
      have hi_val : ∫ ω, (1 - lam * pairDetSq2D X_zero 0 Δ r.1 ω +
          (lam ^ 2 / 2) * pairDetSq2D X_zero 0 Δ r.1 ω ^ 2) ∂P =
          1 - lam * μ + 12 * lam ^ 2 * c4 := by
        have h1 : ∫ ω, (1 - lam * pairDetSq2D X_zero 0 Δ r.1 ω +
            (lam ^ 2 / 2) * pairDetSq2D X_zero 0 Δ r.1 ω ^ 2) ∂P =
            (∫ ω, (1 - lam * pairDetSq2D X_zero 0 Δ r.1 ω) ∂P) +
              ∫ ω, (lam ^ 2 / 2) * pairDetSq2D X_zero 0 Δ r.1 ω ^ 2 ∂P :=
          integral_add ((integrable_const (1 : ℝ)).sub (hS_int.const_mul lam))
            (hS_sq_int.const_mul (lam ^ 2 / 2))
        have h2 : ∫ ω, (1 - lam * pairDetSq2D X_zero 0 Δ r.1 ω) ∂P =
            (∫ _ : Ω, (1 : ℝ) ∂P) - ∫ ω, lam * pairDetSq2D X_zero 0 Δ r.1 ω ∂P :=
          integral_sub (integrable_const (1 : ℝ)) (hS_int.const_mul lam)
        rw [h1, h2, integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, integral_const_mul,
          integral_pairDetSq2D hX_zero hW hΔ hσ₁ hσ₂ r.1,
          show ∫ ω, pairDetSq2D X_zero 0 Δ r.1 ω ^ 2 ∂P = 24 * c4 by
            simpa [c4, mul_assoc] using integral_pairDetSq2D_sq hX_zero hW hΔ hσ₁ hσ₂ r.1]
        simp only [μ]; ring
      rw [hi_val] at hi_le
      exact hi_le.trans (by linarith [Real.add_one_le_exp (-lam * μ + 12 * lam ^ 2 * c4)])
  have hE₀_ind : iIndepFun E₀ P :=
    hS₀_ind.comp (fun _ x ↦ Real.exp (-lam * x)) (fun _ ↦ by fun_prop)
  have hzero_prod_le : ∫ ω, (∏ r : Fin m, E₀ r ω) ∂P ≤
      Real.exp (-((m : ℝ) * lam * μ) + 12 * (m : ℝ) * lam ^ 2 * c4) := by
    rw [hE₀_ind.integral_fun_prod_eq_prod_integral fun r ↦ (hE₀_int r).aestronglyMeasurable]
    calc ∏ r : Fin m, ∫ ω, E₀ r ω ∂P
        ≤ ∏ _r : Fin m, Real.exp (-lam * μ + 12 * lam ^ 2 * c4) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
            fun r _ ↦ hE₀_bound r
      _ = Real.exp ((m : ℝ) * (-lam * μ + 12 * lam ^ 2 * c4)) := by simp [← Real.exp_nat_mul]
      _ = Real.exp (-((m : ℝ) * lam * μ) + 12 * (m : ℝ) * lam ^ 2 * c4) := by congr 1; ring
  have hH₀_meas : Measurable (fun u ↦ ∏ r : Fin m, term 0 r u) :=
    Finset.measurable_prod _ fun r _ ↦ hterm_meas 0 r
  have hP_est_eq : ∫ ω, (∏ r : Fin m, Real.exp (-lam * estPairDetSq2D X f nₑ Δ r.1 ω)) ∂P =
      ∫ u, (∏ r : Fin m, term 0 r u) ∂μ_pi := by
    rw [← integral_comp_measurePreserving (hΦ_law.measurePreserving hΦ_meas) hH₀_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [term, Nat.not_lt_zero, ↓reduceIte, hpair_eq r ω]
    congr 1; dsimp only [γ]; ring
  have hP_est_le : ∫ ω, (∏ r : Fin m, Real.exp (-lam * estPairDetSq2D X f nₑ Δ r.1 ω)) ∂P ≤
      Real.exp (-((m : ℝ) * lam * μ) + 12 * (m : ℝ) * lam ^ 2 * c4) :=
    (hP_est_eq.trans_le (hind_step m le_rfl)).trans (hunshifted_eq_zero.trans_le hzero_prod_le)
  let Y_mgf : Ω → ℝ := fun ω ↦
    Real.exp (lam * (m : ℝ) * μ) * ∏ r : Fin m, Real.exp (-lam * estPairDetSq2D X f nₑ Δ r.1 ω)
  have hprod_est_meas : Measurable (fun ω ↦
      ∏ r : Fin m, Real.exp (-lam * estPairDetSq2D X f nₑ Δ r.1 ω)) := by
    have heq : (fun ω ↦ ∏ r : Fin m, Real.exp (-lam * estPairDetSq2D X f nₑ Δ r.1 ω)) =
        fun ω ↦ ∏ r : Fin m, term 0 r (Φ ω) := by
      ext ω; refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [term, Nat.not_lt_zero, ↓reduceIte, hpair_eq r ω]
      congr 1; dsimp only [γ]; ring
    rw [heq]
    exact hH₀_meas.comp hΦ_meas
  have hY_int : Integrable Y_mgf P := by
    refine (Integrable.of_bound hprod_est_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)).const_mul _
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
    calc ∏ r : Fin m, Real.exp (-lam * estPairDetSq2D X f nₑ Δ r.1 ω)
        ≤ ∏ _r : Fin m, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) fun r _ ↦ by
          rw [Real.exp_le_one_iff, neg_mul]
          exact neg_nonpos.mpr (mul_nonneg hlam (by rw [estPairDetSq2D_apply]; exact sq_nonneg _))
      _ = 1 := Finset.prod_const_one
  have hY_nn : 0 ≤ᵐ[P] Y_mgf := Filter.Eventually.of_forall fun ω ↦
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
  have hset_sub : {ω | statEst2D X f n nₑ Δ ω - μ ≤ -t} ⊆
      {ω | Real.exp (lam * (m : ℝ) * t) ≤ Y_mgf ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    rw [statEst2D_apply, hsub_cast, ← hm_real] at hω
    have hdiv_eq : (2 : ℝ) / (2 * (m : ℝ)) = 1 / (m : ℝ) := by field_simp
    change (2 / (2 * (m : ℝ))) * ∑ r : Fin m, estPairDetSq2D X f nₑ Δ r.1 ω - μ ≤ -t at hω
    rw [hdiv_eq] at hω
    have hsum_le : ∑ r : Fin m, estPairDetSq2D X f nₑ Δ r.1 ω ≤ (m : ℝ) * (μ - t) := by
      have h1 : (1 / (m : ℝ)) * ∑ r : Fin m, estPairDetSq2D X f nₑ Δ r.1 ω ≤ μ - t := by linarith
      have h := mul_le_mul_of_nonneg_left h1 hm_real_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hm_real_pos.ne', one_mul] at h
    have hexp_eq : Y_mgf ω =
        Real.exp (lam * (m : ℝ) * μ - lam * ∑ r : Fin m, estPairDetSq2D X f nₑ Δ r.1 ω) := by
      simp only [Y_mgf, ← Real.exp_sum, ← Real.exp_add, Finset.mul_sum]
      congr 1; simp only [neg_mul, Finset.sum_neg_distrib]; ring
    rw [hexp_eq, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hsum_le hlam; linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hY_nn hY_int (Real.exp (lam * (m : ℝ) * t))
  have hY_int_val : ∫ ω, Y_mgf ω ∂P ≤ Real.exp (12 * (m : ℝ) * lam ^ 2 * c4) := by
    calc ∫ ω, Y_mgf ω ∂P
        = Real.exp (lam * (m : ℝ) * μ) *
            ∫ ω, (∏ r : Fin m, Real.exp (-lam * estPairDetSq2D X f nₑ Δ r.1 ω)) ∂P :=
          integral_const_mul _ _
      _ ≤ Real.exp (lam * (m : ℝ) * μ) *
            Real.exp (-((m : ℝ) * lam * μ) + 12 * (m : ℝ) * lam ^ 2 * c4) :=
          mul_le_mul_of_nonneg_left hP_est_le (Real.exp_nonneg _)
      _ = Real.exp (12 * (m : ℝ) * lam ^ 2 * c4) := by rw [← Real.exp_add]; congr 1; ring
  calc P.real {ω | statEst2D X f n nₑ Δ ω - μ ≤ -t}
      ≤ P.real {ω | Real.exp (lam * (m : ℝ) * t) ≤ Y_mgf ω} := measureReal_mono hset_sub
    _ ≤ (∫ ω, Y_mgf ω ∂P) / Real.exp (lam * (m : ℝ) * t) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact hmarkov)
    _ ≤ Real.exp (12 * (m : ℝ) * lam ^ 2 * c4) / Real.exp (lam * (m : ℝ) * t) :=
        div_le_div_of_nonneg_right hY_int_val (Real.exp_nonneg _)
    _ = Real.exp (-lam * (m : ℝ) * t + 12 * (m : ℝ) * lam ^ 2 * c4) := by
        rw [← Real.exp_sub]; congr 1; ring
    _ = Real.exp (-(((n - nₑ - 1 : ℕ) : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4))) := by
        congr 1; rw [← hm_real]; simp only [lam, c4]; field_simp [hc4_pos.ne']; ring

/-- **`thm:2d_test_unknown drift` (Type II error, `main_arxiv.tex` `L816–824`)**: for
`2 ≤ n - nₑ - 1`, `Even (n - nₑ - 1)`, `0 < Δ`, `α, β ∈ (0, 1)`, `σ₁₀ ≠ 0`, `σ₂₀ ≠ 0`,
`n - nₑ > 48 * (-log β)`, and condition `(eq:cond_2d_power_driftunknown)`
`σ₁² σ₂² ≥ σ₁₀² σ₂₀² (√(10 / ((n - nₑ) α)) + 1) / (1 - 4 √(-(3 / (n - nₑ)) log β))`,
the Type II error `P.real {ω | ¬ testEst2DReject f n nₑ Δ σ₁₀ σ₂₀ α X ω}` is at most `β`. -/
theorem measureReal_not_testEst2DReject_le_beta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : Fin 2 → ℝ} {σ₁ σ₂ σ₁₀ σ₂₀ α β : ℝ}
    (hσ₁₀ : σ₁₀ ≠ 0) (hσ₂₀ : σ₂₀ ≠ 0) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    {n nₑ : ℕ} (hn2 : 2 ≤ n - nₑ - 1) (hn : Even (n - nₑ - 1))
    (hnβ : (n : ℝ) - (nₑ : ℝ) > 48 * (-Real.log β))
    (hH₁ : σ₁ ^ 2 * σ₂ ^ 2 ≥
      σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / (((n : ℝ) - (nₑ : ℝ)) * α)) + 1) /
        (1 - 4 * √(-(3 / ((n : ℝ) - (nₑ : ℝ))) * Real.log β)))
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) :
    P.real {ω | ¬ testEst2DReject f n nₑ Δ σ₁₀ σ₂₀ α X ω} ≤ β := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let nt : ℝ := (n : ℝ) - (nₑ : ℝ)
  have hnt_ge3 : (3 : ℝ) ≤ nt := by
    have : nₑ + 3 ≤ n := by omega
    have hcast : (nₑ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast this
    dsimp [nt]; linarith
  have hnt_pos : 0 < nt := by linarith
  have hnt_half_le : nt / 2 ≤ ((n - nₑ - 1 : ℕ) : ℝ) := by
    have hle0 : nₑ ≤ n := by omega
    have hcast : ((n - nₑ - 1 : ℕ) : ℝ) = nt - 1 := by
      dsimp [nt]
      rw [Nat.cast_sub (by omega : 1 ≤ n - nₑ), Nat.cast_sub hle0, Nat.cast_one]
    linarith
  have hlog_neg : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  have harg_nn : 0 ≤ -(3 / nt) * Real.log β := by
    rw [neg_mul, ← mul_neg]
    exact mul_nonneg (div_nonneg (by norm_num) hnt_pos.le) (by linarith)
  have hden_pos : 0 < 1 - 4 * √(-(3 / nt) * Real.log β) := by
    have hlt : 16 * (-(3 / nt) * Real.log β) < 1 := by
      have : 16 * (-(3 / nt) * Real.log β) = 48 * (-Real.log β) / nt := by ring
      rw [this, div_lt_one hnt_pos]; exact hnβ
    have h4sqrt : 4 * √(-(3 / nt) * Real.log β) < 1 := by
      have hsq : (4 * √(-(3 / nt) * Real.log β)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt harg_nn]; linarith
      nlinarith [Real.sqrt_nonneg (-(3 / nt) * Real.log β)]
    linarith
  have hnum_pos : 0 < σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / (nt * α)) + 1) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hσ₁₀) (sq_pos_of_ne_zero hσ₂₀))
      (add_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos hnt_pos hα.1))) one_pos)
  have hprod_pos : 0 < σ₁ ^ 2 * σ₂ ^ 2 := lt_of_lt_of_le (div_pos hnum_pos hden_pos) hH₁
  have hσ₁ : σ₁ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  have hσ₂ : σ₂ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  let t : ℝ := 2 * σ₁ ^ 2 * σ₂ ^ 2 - thresholdEst2D n nₑ σ₁₀ σ₂₀ α
  have hmul_le : thresholdEst2D n nₑ σ₁₀ σ₂₀ α ≤
      2 * (σ₁ ^ 2 * σ₂ ^ 2) * (1 - 4 * √(-(3 / nt) * Real.log β)) := by
    have h1 := (div_le_iff₀ hden_pos).mp hH₁
    rw [thresholdEst2D_def]
    dsimp [nt] at h1
    linarith
  have ht_ge : 8 * (σ₁ ^ 2 * σ₂ ^ 2) * √(-(3 / nt) * Real.log β) ≤ t := by
    simp only [t]; linarith
  have ht_nn : 0 ≤ t := le_trans
    (mul_nonneg (mul_nonneg (by norm_num) hprod_pos.le) (Real.sqrt_nonneg _)) ht_ge
  have hset : {ω | ¬ testEst2DReject f n nₑ Δ σ₁₀ σ₂₀ α X ω} ⊆
      {ω | statEst2D X f n nₑ Δ ω - 2 * σ₁ ^ 2 * σ₂ ^ 2 ≤ -t} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, testEst2DReject_iff, not_le] at hω ⊢
    simp only [t]; linarith
  have hsubg := measureReal_statEst2D_sub_mean_le_neg hσ₁ hσ₂ hX hW hn2 hn hΔ ht_nn
  have hexp_le : Real.exp (-(((n - nₑ - 1 : ℕ) : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4))) ≤ β := by
    have ht_sq : 64 * (σ₁ ^ 4 * σ₂ ^ 4) * (-(3 / nt) * Real.log β) ≤ t ^ 2 := by
      have hpow := pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by norm_num) hprod_pos.le) (Real.sqrt_nonneg _)) ht_ge 2
      rw [mul_pow, mul_pow, Real.sq_sqrt harg_nn] at hpow
      refine le_trans ?_ hpow; ring_nf; exact le_rfl
    have hc4 : 0 < 96 * σ₁ ^ 4 * σ₂ ^ 4 := by
      rw [mul_assoc, show σ₁ ^ 4 * σ₂ ^ 4 = (σ₁ ^ 2 * σ₂ ^ 2) ^ 2 by ring]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hprod_pos.ne')
    have harg : -Real.log β ≤ ((n - nₑ - 1 : ℕ) : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4) := by
      have heq : (nt / 2) * (64 * (σ₁ ^ 4 * σ₂ ^ 4) * (-(3 / nt) * Real.log β)) /
          (96 * σ₁ ^ 4 * σ₂ ^ 4) = -Real.log β := by
        field_simp [hnt_pos.ne', hσ₁, hσ₂]; ring
      calc -Real.log β
          = (nt / 2) * (64 * (σ₁ ^ 4 * σ₂ ^ 4) * (-(3 / nt) * Real.log β)) /
              (96 * σ₁ ^ 4 * σ₂ ^ 4) := heq.symm
        _ ≤ (nt / 2) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_sq (div_nonneg hnt_pos.le zero_le_two)) hc4.le
        _ ≤ ((n - nₑ - 1 : ℕ) : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnt_half_le (sq_nonneg t)) hc4.le
    calc Real.exp (-(((n - nₑ - 1 : ℕ) : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4)))
        ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr (by linarith)
      _ = β := Real.exp_log hβ.1
  exact (measureReal_mono hset).trans (hsubg.trans hexp_le)

end UnknownDriftPower

end Papers.arxiv_2307_10888
