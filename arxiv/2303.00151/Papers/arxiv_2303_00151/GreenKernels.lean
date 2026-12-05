module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofan Pan, Manuel Pinto, Yonghui Xia,
   "Exponential trichotomy and global linearization of non-autonomous differential equations",
   arXiv:2303.00151 (v1), https://arxiv.org/abs/2303.00151. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00151.Trichotomy

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Trichotomy Green Kernels, Variation-of-Constants Differentiation, and Continuity

This module defines the standard exponential trichotomy Green kernel `trichotomyGreen` (`G(t, s)`)
and the decomposed Green kernel `decompGreen` (`G̃(t, s)`), proves exponential decay and $L^1$
bounds, establishes almost-everywhere agreement under canonical projection splitting, and proves
variation-of-constants differentiation and parametric dominated-convergence continuity for both
Green operators.

## Main declarations

* `Papers.arxiv_2303_00151.trichotomyGreen`, `Papers.arxiv_2303_00151.decompGreen`:
  standard and decomposed trichotomy Green kernels.
* `Papers.arxiv_2303_00151.norm_trichotomyGreen_le`,
  `Papers.arxiv_2303_00151.norm_decompGreen_le`,
  `Papers.arxiv_2303_00151.integral_exp_neg_mul_abs`,
  `Papers.arxiv_2303_00151.decompGreen_ae_eq_trichotomyGreen`: pointwise norm bounds,
  exact Laplace-kernel integrals, and almost-everywhere kernel equivalence.
* `Papers.arxiv_2303_00151.integral_trichotomyGreen_eq_evol_add_intervalIntegral`,
  `Papers.arxiv_2303_00151.hasDerivAt_integral_trichotomyGreen`,
  `Papers.arxiv_2303_00151.hasDerivAt_integral_decompGreen_of_integrable_bound`,
  `Papers.arxiv_2303_00151.continuous_integral_trichotomyGreen_of_bounded`,
  `Papers.arxiv_2303_00151.continuous_integral_trichotomyGreen_of_integrable_bound`,
  `Papers.arxiv_2303_00151.continuous_integral_decompGreen_of_integrable_bound`:
  variation-of-constants differentiation and joint parametric continuity on `ℝ × Z`.

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* `\label{for2.4}`, `\label{for3.45}`:
  `trichotomyGreen`, `decompGreen`, `norm_trichotomyGreen_le`, `norm_decompGreen_le`,
  `integral_exp_neg_mul_abs`, `decompGreen_ae_eq_trichotomyGreen`,
  `integral_trichotomyGreen_eq_evol_add_intervalIntegral`,
  `hasDerivAt_integral_trichotomyGreen`, `hasDerivAt_integral_decompGreen_of_integrable_bound`,
  `continuous_integral_trichotomyGreen_of_bounded`,
  `continuous_integral_trichotomyGreen_of_integrable_bound`,
  `continuous_integral_decompGreen_of_integrable_bound`.

## Formalization Notes

None in the Green kernel estimates, variation-of-constants differentiation, and parametric
continuity lemmas formalized in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2303_00151

/-! ### 1. Green Kernels and Pointwise / Integral Estimates -/

section GreenKernels

variable {X : Type*} [NormedAddCommGroup X]

private lemma ae_ne_zero : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
  simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]

private lemma ae_ne_const (t : ℝ) : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
  simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]

private lemma ae_exp_neg_mul_abs_eq_add_indicator {α : ℝ} :
    (fun u : ℝ ↦ Real.exp (-α * |u|)) =ᶠ[ae volume] fun u ↦
      (Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-α * r)) u +
      (Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-α * r)) (-u) := by
  filter_upwards [ae_ne_zero] with u hu
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · simp [notMem_Ioi.mpr hlt.le, mem_Ioi.mpr (neg_pos.mpr hlt), abs_of_neg hlt]
  · exact absurd rfl hu
  · simp [mem_Ioi.mpr hgt, notMem_Ioi.mpr (by linarith : -u ≤ 0), abs_of_pos hgt]

/-- Exponentially weighted integrability of `g` from a uniform norm bound `‖g s‖ ≤ M`. -/
theorem integrable_norm_mul_exp_of_bounded {α : ℝ} (hα : 0 < α) {g : ℝ → X}
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ s : ℝ, ‖g s‖ ≤ M) :
    Integrable (fun s : ℝ ↦ ‖g s‖ * Real.exp (-α * |s|)) volume := by
  have hg₁ : Integrable ((Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-α * u))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)
  have hexp_int : Integrable (fun u : ℝ ↦ Real.exp (-α * |u|)) volume :=
    (hg₁.add hg₁.comp_neg).congr ae_exp_neg_mul_abs_eq_add_indicator.symm
  refine (hexp_int.const_mul (max M 0)).mono' (hg_meas.norm.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_abs)).aestronglyMeasurable) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right ((hM s).trans (le_max_left M 0)) (Real.exp_nonneg _)

/-- Exponentially weighted integrability of `g` from an $L^1$ majorant `‖g s‖ ≤ ϕ s`. -/
theorem integrable_norm_mul_exp_of_integrable_bound {α : ℝ} (hα : 0 < α) {g : ℝ → X}
    (hg_meas : AEStronglyMeasurable g volume) {ϕ : ℝ → ℝ} (hϕ : Integrable ϕ volume)
    (hbound : ∀ s : ℝ, ‖g s‖ ≤ ϕ s) :
    Integrable (fun s : ℝ ↦ ‖g s‖ * Real.exp (-α * |s|)) volume := by
  refine hϕ.mono' (hg_meas.norm.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).aestronglyMeasurable) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
  have hexp : Real.exp (-α * |s|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg s))
  exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans (by simpa using hbound s)

variable [NormedSpace ℝ X]

/-- Standard Green kernel `G(t, s)` associated with an exponential trichotomy `(U, P, Q)`. -/
noncomputable def trichotomyGreen (U : ℝ → X ≃L[ℝ] X) (P Q : X →L[ℝ] X)
    (t s : ℝ) : X →L[ℝ] X :=
  if 0 ≤ s then
    if s ≤ t then (U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)
    else -((U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X))
  else
    if s ≤ t then (U t : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)
    else -((U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X))

lemma trichotomyGreen_def (U : ℝ → X ≃L[ℝ] X) (P Q : X →L[ℝ] X) (t s : ℝ) :
    trichotomyGreen U P Q t s =
      if 0 ≤ s then
        if s ≤ t then (U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)
        else -((U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X))
      else
        if s ≤ t then (U t : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)
        else -((U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X)) := rfl

/-- Decomposed Green kernel `G̃(t, s)` corresponding to `∫_{-∞}^t U(t) P₁ U(s)⁻¹ +
∫_0^t U(t) P₂₃ U(s)⁻¹ - ∫_t^{+∞} U(t) P₄ U(s)⁻¹`. -/
noncomputable def decompGreen (U : ℝ → X ≃L[ℝ] X) (P₁ P₂₃ P₄ : X →L[ℝ] X)
    (t s : ℝ) : X →L[ℝ] X :=
  (if s ≤ t then (U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)
   else -((U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X))) +
  (if 0 ≤ s ∧ s ≤ t then (U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X)
   else if t ≤ s ∧ s < 0 then -((U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X))
   else 0)

lemma decompGreen_def (U : ℝ → X ≃L[ℝ] X) (P₁ P₂₃ P₄ : X →L[ℝ] X) (t s : ℝ) :
    decompGreen U P₁ P₂₃ P₄ t s =
      (if s ≤ t then (U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)
       else -((U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X))) +
      (if 0 ≤ s ∧ s ≤ t then (U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X)
       else if t ≤ s ∧ s < 0 then -((U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X))
       else 0) := rfl

/-- Pointwise exponential decay bound `‖G(t, s)‖ ≤ β * exp(-α * |t - s|)` on `ℝ × ℝ`. -/
theorem norm_trichotomyGreen_le {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X}
    {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α) (t s : ℝ) :
    ‖trichotomyGreen U P Q t s‖ ≤ β * Real.exp (-α * |t - s|) := by
  rcases hT with ⟨_, _, _, _, _, _, _, hb1, hb2, hb3, hb4⟩
  rw [trichotomyGreen_def]
  split_ifs with hs hst hst'
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hb1 s t hs hst
  · push Not at hst; rw [norm_neg, abs_of_neg (sub_neg.mpr hst), neg_sub]; exact hb2 s t hst.le hs
  · push Not at hs; rw [abs_of_nonneg (sub_nonneg.mpr hst')]; exact hb4 s t hst' hs.le
  · push Not at hs hst'; rw [norm_neg, abs_of_neg (sub_neg.mpr hst'), neg_sub]
    exact hb3 s t hst'.le hs.le

/-- Uniform operator-norm bound `‖decompGreen U P₁ P₂₃ P₄ t s‖ ≤ β + 2 * κ₁ + 2 * κ₂` when
`P₁ + P₂₃ = P`, `P₂₃ + P₄ = Q`, `‖U(t) P₁ U(s)⁻¹‖ ≤ κ₁`, and `‖U(t) P₄ U(s)⁻¹‖ ≤ κ₂`. -/
theorem norm_decompGreen_le {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X}
    {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    (t s : ℝ) :
    ‖decompGreen U P₁ P₂₃ P₄ t s‖ ≤ β + 2 * κ₁ + 2 * κ₂ := by
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hα : 0 < α := hT.2.2.2.2.1
  have hP23_pos : 0 ≤ s → s ≤ t →
      ‖(U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X)‖ ≤ β + κ₁ := by
    intro hs hst
    have hsplit : (U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X) =
        (U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X) -
          (U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X) := by
      have : P₂₃ = P - P₁ := eq_sub_of_add_eq' hP_eq
      rw [this]; noncomm_ring
    have hexp : Real.exp (-α * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hst))
    calc ‖(U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X)‖
      _ ≤ ‖(U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)‖ +
            ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ β * Real.exp (-α * (t - s)) + κ₁ :=
          add_le_add (hT.2.2.2.2.2.2.2.1 s t hs hst) (hκ₁ t s)
      _ ≤ β * 1 + κ₁ := add_le_add (mul_le_mul_of_nonneg_left hexp hβ) le_rfl
      _ = β + κ₁ := by ring
  have hP23_neg : t ≤ s → s ≤ 0 →
      ‖(U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X)‖ ≤ β + κ₂ := by
    intro hts hs
    have hsplit : (U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X) =
        (U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X) -
          (U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X) := by
      have : P₂₃ = Q - P₄ := eq_sub_of_add_eq hQ_eq
      rw [this]; noncomm_ring
    have hexp : Real.exp (-α * (s - t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hts))
    calc ‖(U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X)‖
      _ ≤ ‖(U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X)‖ +
            ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ β * Real.exp (-α * (s - t)) + κ₂ :=
          add_le_add (hT.2.2.2.2.2.2.2.2.2.1 s t hts hs) (hκ₂ t s)
      _ ≤ β * 1 + κ₂ := add_le_add (mul_le_mul_of_nonneg_left hexp hβ) le_rfl
      _ = β + κ₂ := by ring
  rw [decompGreen_def]
  refine (norm_add_le _ _).trans ?_
  have hterm1 : ‖if s ≤ t then (U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)
      else -((U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X))‖ ≤ κ₁ + κ₂ := by
    split_ifs
    · linarith [hκ₁ t s]
    · rw [norm_neg]; linarith [hκ₂ t s]
  have hterm2 : ‖if 0 ≤ s ∧ s ≤ t then (U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X)
      else if t ≤ s ∧ s < 0 then -((U t : X →L[ℝ] X) * P₂₃ * ((U s).symm : X →L[ℝ] X))
      else 0‖ ≤ β + κ₁ + κ₂ := by
    split_ifs with ha hb
    · linarith [hP23_pos ha.1 ha.2]
    · rw [norm_neg]; linarith [hP23_neg hb.1 hb.2.le]
    · rw [norm_zero]; linarith
  linarith

/-- Integrability of `s ↦ exp(-α * |t - s|)` on `ℝ` for `α > 0`. -/
theorem integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|)) volume := by
  have hg₁ : Integrable ((Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-α * u))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)
  exact (Measure.measurePreserving_sub_left volume t).integrable_comp_of_integrable
    ((hg₁.add hg₁.comp_neg).congr ae_exp_neg_mul_abs_eq_add_indicator.symm)

/-- Exact improper integral `∫ s : ℝ, β * exp(-α * |t - s|) = 2 * β * α⁻¹` for `α > 0`. -/
theorem integral_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) (β t : ℝ) :
    (∫ s : ℝ, β * Real.exp (-α * |t - s|)) = 2 * β * α⁻¹ := by
  rw [integral_const_mul, integral_sub_left_eq_self (fun u : ℝ ↦ Real.exp (-α * |u|)) volume t]
  let g₁ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-α * u))
  have hg₁ : Integrable g₁ volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)
  have hint_g₁ : (∫ u : ℝ, g₁ u) = α⁻¹ := by
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by linarith) 0]
    simp [div_eq_mul_inv]
  rw [integral_congr_ae ae_exp_neg_mul_abs_eq_add_indicator, integral_add hg₁ hg₁.comp_neg,
    integral_neg_eq_self, hint_g₁]
  ring

/-- Upper bound `∫ s : ℝ, β * exp(-α * |t - s|) ≤ 3 * β * α⁻¹` for `0 < α` and `0 ≤ β`. -/
theorem integral_exp_neg_mul_abs_le_three {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (t : ℝ) :
    (∫ s : ℝ, β * Real.exp (-α * |t - s|)) ≤ 3 * β * α⁻¹ := by
  rw [integral_exp_neg_mul_abs hα β t]
  linarith [mul_nonneg hβ (inv_nonneg.mpr hα.le)]

/-- Pointwise equality `decompGreen U (1 - Q) (P * Q) (1 - P) t s = trichotomyGreen U P Q t s`
at every `s ∉ {0, t}` whenever `P + Q - P * Q = 1`. -/
theorem decompGreen_eq_trichotomyGreen_of_ne (U : ℝ → X ≃L[ℝ] X) {P Q : X →L[ℝ] X}
    (hsum : P + Q - P * Q = 1) (t : ℝ) {s : ℝ} (hs0 : s ≠ 0) (hst : s ≠ t) :
    decompGreen U (1 - Q) (P * Q) (1 - P) t s = trichotomyGreen U P Q t s := by
  have hP : (1 - Q) + P * Q = P := by rw [← hsum]; abel
  have hQ : (1 - P) + P * Q = Q := by rw [← hsum]; abel
  rw [decompGreen_def, trichotomyGreen_def]
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · rcases lt_trichotomy s t with hst_lt | rfl | hts_lt
    · have h2 : ¬ (t ≤ s ∧ s < 0) := fun h ↦ absurd hst_lt (not_lt.mpr h.1)
      simp [hs_neg.not_ge, hst_lt.le, h2]
    · exact absurd rfl hst
    · have h2 : t ≤ s ∧ s < 0 := ⟨hts_lt.le, hs_neg⟩
      simp only [hs_neg.not_ge, hts_lt.not_ge, h2, ↓reduceIte]
      calc -((U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) +
            -((U t : X →L[ℝ] X) * (P * Q) * ((U s).symm : X →L[ℝ] X))
        _ = -((U t : X →L[ℝ] X) * ((1 - P) + P * Q) * ((U s).symm : X →L[ℝ] X)) := by noncomm_ring
        _ = -((U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X)) := by rw [hQ]
  · exact absurd rfl hs0
  · rcases lt_trichotomy s t with hst_lt | rfl | hts_lt
    · simp only [hs_pos.le, hst_lt.le, and_self, ↓reduceIte]
      calc (U t : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X) +
            (U t : X →L[ℝ] X) * (P * Q) * ((U s).symm : X →L[ℝ] X)
        _ = (U t : X →L[ℝ] X) * ((1 - Q) + P * Q) * ((U s).symm : X →L[ℝ] X) := by noncomm_ring
        _ = (U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X) := by rw [hP]
    · exact absurd rfl hst
    · have h2 : ¬ (t ≤ s ∧ s < 0) := fun h ↦ absurd hs_pos (not_lt.mpr h.2.le)
      simp [hs_pos.le, hts_lt.not_ge, h2]

/-- Almost-everywhere equality of `decompGreen U (1 - Q) (P * Q) (1 - P) t` and
`trichotomyGreen U P Q t` whenever `P + Q - P * Q = 1`. -/
theorem decompGreen_ae_eq_trichotomyGreen (U : ℝ → X ≃L[ℝ] X) {P Q : X →L[ℝ] X}
    (hsum : P + Q - P * Q = 1) (t : ℝ) :
    decompGreen U (1 - Q) (P * Q) (1 - P) t =ᶠ[ae volume] trichotomyGreen U P Q t := by
  filter_upwards [ae_ne_zero, ae_ne_const t] with s hs0 hst
  exact decompGreen_eq_trichotomyGreen_of_ne U hsum t hs0 hst

/-- Equality of Bochner integrals against `decompGreen U (1 - Q) (P * Q) (1 - P) t` and
`trichotomyGreen U P Q t` when `P + Q - P * Q = 1`. -/
theorem integral_decompGreen_eq_integral_trichotomyGreen (U : ℝ → X ≃L[ℝ] X) {P Q : X →L[ℝ] X}
    (hsum : P + Q - P * Q = 1) (g : ℝ → X) (t : ℝ) :
    (∫ s : ℝ, decompGreen U (1 - Q) (P * Q) (1 - P) t s (g s)) =
      ∫ s : ℝ, trichotomyGreen U P Q t s (g s) :=
  integral_congr_ae ((decompGreen_ae_eq_trichotomyGreen U hsum t).mono fun s hs ↦
    congrArg (· (g s)) hs)

end GreenKernels

/-! ### 2. Variation-of-Constants Differentiation and Parametric Continuity -/

section GreenCalculusAndContinuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma aestronglyMeasurable_trichotomyGreen_apply {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} (hU : IsFundamentalOperator A U) (P Q : X →L[ℝ] X)
    {g : ℝ → X} (hg : AEStronglyMeasurable g volume) (t : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ trichotomyGreen U P Q t s (g s)) volume := by
  have hlin : ∀ L : X →L[ℝ] X,
      AEStronglyMeasurable (fun s : ℝ ↦ (L * ((U s).symm : X →L[ℝ] X)) (g s)) volume := fun L ↦
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((continuous_const.mul (hU.continuous_symm_coe hA)).aestronglyMeasurable).prodMk hg)
  let s₁ := Ici (0 : ℝ) ∩ Iic t; let s₂ := Ici (0 : ℝ) ∩ Ioi t
  let s₃ := Iio (0 : ℝ) ∩ Iic t; let s₄ := Iio (0 : ℝ) ∩ Ioi t
  have hm₁ : AEStronglyMeasurable (s₁.indicator fun s ↦
      ((U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)) (g s)) volume :=
    (hlin ((U t : X →L[ℝ] X) * P)).indicator (measurableSet_Ici.inter measurableSet_Iic)
  have hm₂ : AEStronglyMeasurable (s₂.indicator fun s ↦
      (-((U t : X →L[ℝ] X) * (1 - P)) * ((U s).symm : X →L[ℝ] X)) (g s)) volume :=
    (hlin (-((U t : X →L[ℝ] X) * (1 - P)))).indicator (measurableSet_Ici.inter measurableSet_Ioi)
  have hm₃ : AEStronglyMeasurable (s₃.indicator fun s ↦
      ((U t : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)) (g s)) volume :=
    (hlin ((U t : X →L[ℝ] X) * (1 - Q))).indicator (measurableSet_Iio.inter measurableSet_Iic)
  have hm₄ : AEStronglyMeasurable (s₄.indicator fun s ↦
      (-((U t : X →L[ℝ] X) * Q) * ((U s).symm : X →L[ℝ] X)) (g s)) volume :=
    (hlin (-((U t : X →L[ℝ] X) * Q))).indicator (measurableSet_Iio.inter measurableSet_Ioi)
  refine ((hm₁.add hm₂).add (hm₃.add hm₄)).congr (Eventually.of_forall fun s ↦ ?_)
  by_cases hs : 0 ≤ s <;> by_cases hst : s ≤ t
  · simp [trichotomyGreen_def, s₁, s₂, s₃, s₄, hs, hst]
  · simp [trichotomyGreen_def, s₁, s₂, s₃, s₄, hs, hst, lt_of_not_ge hst]
  · simp [trichotomyGreen_def, s₁, s₂, s₃, s₄, hs, hst, lt_of_not_ge hs]
  · simp [trichotomyGreen_def, s₁, s₂, s₃, s₄, hs, hst, lt_of_not_ge hs, lt_of_not_ge hst]

private lemma exp_neg_mul_abs_sub_le {α : ℝ} (hα : 0 < α) (t s : ℝ) :
    Real.exp (-α * |t - s|) ≤ Real.exp (α * |t|) * Real.exp (-α * |s|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have habs : |s| - |t| ≤ |t - s| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub s t
  nlinarith

/-- Bochner integrability of `s ↦ trichotomyGreen U P Q t s (g s)` on `ℝ` whenever
`s ↦ ‖g s‖ * exp(-α * |s|)` is integrable. -/
theorem integrable_trichotomyGreen_apply {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {g : ℝ → X} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun s : ℝ ↦ ‖g s‖ * Real.exp (-α * |s|)) volume) (t : ℝ) :
    Integrable (fun s : ℝ ↦ trichotomyGreen U P Q t s (g s)) volume := by
  have hα : 0 < α := hT.2.2.2.2.1
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  refine (hg_int.const_mul (β * Real.exp (α * |t|))).mono'
    (aestronglyMeasurable_trichotomyGreen_apply hA hT.1 P Q hg_meas t) ?_
  filter_upwards with s
  calc ‖trichotomyGreen U P Q t s (g s)‖
    _ ≤ ‖trichotomyGreen U P Q t s‖ * ‖g s‖ := (trichotomyGreen U P Q t s).le_opNorm (g s)
    _ ≤ (β * Real.exp (-α * |t - s|)) * ‖g s‖ :=
        mul_le_mul_of_nonneg_right (norm_trichotomyGreen_le hT t s) (norm_nonneg _)
    _ ≤ (β * (Real.exp (α * |t|) * Real.exp (-α * |s|))) * ‖g s‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_neg_mul_abs_sub_le hα t s) hβ)
          (norm_nonneg _)
    _ = β * Real.exp (α * |t|) * (‖g s‖ * Real.exp (-α * |s|)) := by ring

/-- Bochner integrability of `s ↦ trichotomyGreen U P Q t s (g s)` for continuous bounded `g`. -/
theorem integrable_trichotomyGreen_apply_of_bounded {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {g : ℝ → X} (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ s : ℝ, ‖g s‖ ≤ M) (t : ℝ) :
    Integrable (fun s : ℝ ↦ trichotomyGreen U P Q t s (g s)) volume :=
  let ⟨_, hM⟩ := hg_bdd
  integrable_trichotomyGreen_apply hA hT hg_cont.aestronglyMeasurable
    (integrable_norm_mul_exp_of_bounded hT.2.2.2.2.1 hg_cont.aestronglyMeasurable hM) t

/-- Bochner integrability of `s ↦ trichotomyGreen U P Q t s (g s)` for continuous $L^1$-dominated
`g`. -/
theorem integrable_trichotomyGreen_apply_of_integrable_bound {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α) {g : ℝ → X} (hg_cont : Continuous g)
    (hg_l1 : ∃ ϕ : ℝ → ℝ, Integrable ϕ volume ∧ ∀ s : ℝ, ‖g s‖ ≤ ϕ s) (t : ℝ) :
    Integrable (fun s : ℝ ↦ trichotomyGreen U P Q t s (g s)) volume :=
  let ⟨_, hϕ, hbound⟩ := hg_l1
  integrable_trichotomyGreen_apply hA hT hg_cont.aestronglyMeasurable
    (integrable_norm_mul_exp_of_integrable_bound hT.2.2.2.2.1 hg_cont.aestronglyMeasurable
      hϕ hbound) t

/-- Variation-of-constants factorization of the whole-line Green integral into an initial
propagated vector plus a finite interval integral from `0` to `t`. -/
theorem integral_trichotomyGreen_eq_evol_add_intervalIntegral {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α) {g : ℝ → X} (hg_cont : Continuous g)
    (hg_int : Integrable (fun s : ℝ ↦ ‖g s‖ * Real.exp (-α * |s|)) volume) (t : ℝ) :
    (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) =
      ((U t : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X))
        (((∫ s in Iic 0, ((U 0 : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)) (g s)) -
          ∫ s in Ioi 0, ((U 0 : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s)) +
         ∫ s in (0 : ℝ)..t, ((U 0 : X →L[ℝ] X) * ((U s).symm : X →L[ℝ] X)) (g s)) := by
  let Φt : X →L[ℝ] X := (U t : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X)
  have hmul_Φ : ∀ (R : X →L[ℝ] X) (s : ℝ) (v : X),
      Φt (((U 0 : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X)) v) =
        ((U t : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X)) v := fun R s v ↦ by
    have hU0 : ((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X) = 1 := by ext; simp
    exact DFunLike.congr_fun (by
      calc Φt * ((U 0 : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X))
        _ = (U t : X →L[ℝ] X) * (((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X)) *
              R * ((U s).symm : X →L[ℝ] X) := by dsimp only [Φt]; noncomm_ring
        _ = (U t : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X) := by rw [hU0, mul_one]) v
  have hint_t := integrable_trichotomyGreen_apply hA hT hg_cont.aestronglyMeasurable hg_int t
  have hint_0 := integrable_trichotomyGreen_apply hA hT hg_cont.aestronglyMeasurable hg_int 0
  have hIic : (∫ s in Iic 0, trichotomyGreen U P Q 0 s (g s)) =
      ∫ s in Iic 0, ((U 0 : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)) (g s) := by
    refine setIntegral_congr_ae measurableSet_Iic ?_
    filter_upwards [ae_ne_zero] with s hs0 hs_le
    have hle : s ≤ 0 := hs_le
    have hs_neg : s < 0 := lt_of_le_of_ne hle hs0
    simp [trichotomyGreen_def, hs_neg.not_ge, hle]
  have hIoi : (∫ s in Ioi 0, trichotomyGreen U P Q 0 s (g s)) =
      -∫ s in Ioi 0, ((U 0 : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    simp [trichotomyGreen_def, hs_pos.le, hs_pos.not_ge]
  have hint_0_split : (∫ s : ℝ, trichotomyGreen U P Q 0 s (g s)) =
      (∫ s in Iic 0, ((U 0 : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)) (g s)) -
      ∫ s in Ioi 0, ((U 0 : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s) := by
    rw [← integral_add_compl measurableSet_Iic hint_0, compl_Iic, hIic, hIoi, ← sub_eq_add_neg]
  let h0s : ℝ → X := fun s ↦ ((U 0 : X →L[ℝ] X) * ((U s).symm : X →L[ℝ] X)) (g s)
  have hh0s_cont : Continuous h0s :=
    (continuous_const.mul (hT.1.continuous_symm_coe hA)).clm_apply hg_cont
  have h0_neg : ∀ {s : ℝ}, s < 0 → trichotomyGreen U P Q 0 s (g s) =
      ((U 0 : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)) (g s) := fun hs ↦ by
    simp [trichotomyGreen_def, hs.not_ge, hs.le]
  have h0_pos : ∀ {s : ℝ}, 0 < s → trichotomyGreen U P Q 0 s (g s) =
      -(((U 0 : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s)) := fun hs ↦ by
    simp [trichotomyGreen_def, hs.le, hs.not_ge]
  rcases le_total 0 t with ht | ht
  · have hdiff_ae : (fun s ↦ trichotomyGreen U P Q t s (g s) - Φt (trichotomyGreen U P Q 0 s (g s)))
        =ᶠ[ae volume] (Ioc 0 t).indicator (fun s ↦ Φt (h0s s)) := by
      filter_upwards [ae_ne_zero, ae_ne_const t] with s hs0 hst
      rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
      · have hnot : s ∉ Ioc 0 t := fun h ↦ absurd hs_neg (not_lt.mpr h.1.le)
        rw [h0_neg hs_neg, indicator_of_notMem hnot, trichotomyGreen_def]
        split_ifs with h1 _ h2
        · exact absurd h1 hs_neg.not_ge
        · exact absurd h1 hs_neg.not_ge
        · rw [hmul_Φ, sub_self]
        · exact absurd (hs_neg.le.trans ht) h2
      · exact absurd rfl hs0
      · rcases lt_trichotomy s t with hst_lt | rfl | hts_lt
        · have hmem : s ∈ Ioc 0 t := ⟨hs_pos, hst_lt.le⟩
          rw [h0_pos hs_pos, indicator_of_mem hmem, trichotomyGreen_def]
          split_ifs <;> first | exact absurd hs_pos.le ‹_› | exact absurd hst_lt.le ‹_› |
            (rw [map_neg, sub_neg_eq_add, hmul_Φ];
             change ((U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)) (g s) +
               ((U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s) =
               Φt (((U 0 : X →L[ℝ] X) * 1 * ((U s).symm : X →L[ℝ] X)) (g s));
             rw [hmul_Φ, ← add_apply]; congr 1; noncomm_ring)
        · exact absurd rfl hst
        · have hnot : s ∉ Ioc 0 t := fun h ↦ absurd hts_lt (not_lt.mpr h.2)
          rw [h0_pos hs_pos, indicator_of_notMem hnot, trichotomyGreen_def]
          split_ifs <;> first | exact absurd hs_pos.le ‹_› | exact absurd ‹s ≤ t› hts_lt.not_ge |
            (rw [map_neg, sub_neg_eq_add];
             change -(((U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s)) +
               Φt (((U 0 : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s)) = 0;
             rw [hmul_Φ, neg_add_cancel])
    have hint_diff : (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) -
        Φt (∫ s : ℝ, trichotomyGreen U P Q 0 s (g s)) = Φt (∫ s in (0 : ℝ)..t, h0s s) := by
      have hh0s_int : IntegrableOn h0s (Ioc 0 t) volume :=
        hh0s_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← Φt.integral_comp_comm hint_0, ← integral_sub hint_t (Φt.integrable_comp hint_0),
        integral_congr_ae hdiff_ae, integral_indicator measurableSet_Ioc,
        Φt.integral_comp_comm hh0s_int, intervalIntegral.integral_of_le ht]
    rw [← hint_0_split, eq_add_of_sub_eq hint_diff, add_comm, map_add]
  · have hdiff_ae : (fun s ↦ trichotomyGreen U P Q t s (g s) - Φt (trichotomyGreen U P Q 0 s (g s)))
        =ᶠ[ae volume] fun s ↦ -((Ioc t 0).indicator (fun r ↦ Φt (h0s r)) s) := by
      filter_upwards [ae_ne_zero, ae_ne_const t] with s hs0 hst
      rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
      · rcases lt_trichotomy s t with hst_lt | rfl | hts_lt
        · have hnot : s ∉ Ioc t 0 := fun h ↦ absurd hst_lt (not_lt.mpr h.1.le)
          rw [h0_neg hs_neg, indicator_of_notMem hnot, neg_zero, trichotomyGreen_def]
          split_ifs <;> first | exact absurd ‹0 ≤ s› hs_neg.not_ge |
            exact absurd hst_lt.le ‹_› | rw [hmul_Φ, sub_self]
        · exact absurd rfl hst
        · have hmem : s ∈ Ioc t 0 := ⟨hts_lt, hs_neg.le⟩
          rw [h0_neg hs_neg, indicator_of_mem hmem, trichotomyGreen_def]
          split_ifs <;> first | exact absurd ‹0 ≤ s› hs_neg.not_ge |
            exact absurd ‹s ≤ t› hts_lt.not_ge |
            (change -(((U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X)) (g s)) -
              Φt (((U 0 : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)) (g s)) =
              -Φt (((U 0 : X →L[ℝ] X) * 1 * ((U s).symm : X →L[ℝ] X)) (g s));
             rw [hmul_Φ, hmul_Φ, sub_eq_neg_add, ← neg_add, ← add_apply];
             congr 2; noncomm_ring)
      · exact absurd rfl hs0
      · have hnot : s ∉ Ioc t 0 := fun h ↦ absurd hs_pos (not_lt.mpr h.2)
        rw [h0_pos hs_pos, indicator_of_notMem hnot, neg_zero, trichotomyGreen_def]
        split_ifs <;> first | exact absurd hs_pos.le ‹_› |
          exact absurd ‹s ≤ t› (lt_of_le_of_lt ht hs_pos).not_ge |
          (rw [map_neg, sub_neg_eq_add];
           change -(((U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s)) +
             Φt (((U 0 : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s)) = 0;
           rw [hmul_Φ, neg_add_cancel])
    have hint_diff : (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) -
        Φt (∫ s : ℝ, trichotomyGreen U P Q 0 s (g s)) = Φt (∫ s in (0 : ℝ)..t, h0s s) := by
      have hh0s_int : IntegrableOn h0s (Ioc t 0) volume :=
        hh0s_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← Φt.integral_comp_comm hint_0, ← integral_sub hint_t (Φt.integrable_comp hint_0),
        integral_congr_ae hdiff_ae, integral_neg, integral_indicator measurableSet_Ioc,
        Φt.integral_comp_comm hh0s_int, ← intervalIntegral.integral_of_le ht,
        ← map_neg, ← intervalIntegral.integral_symm]
    rw [← hint_0_split, eq_add_of_sub_eq hint_diff, add_comm, map_add]

/-- Classical variation-of-constants differentiation of the whole-line Green integral:
`d/dt ∫_{-∞}^{+∞} G(t, s) g(s) ds = A(t) (∫_{-∞}^{+∞} G(t, s) g(s) ds) + g(t)`. -/
theorem hasDerivAt_integral_trichotomyGreen {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {g : ℝ → X} (hg_cont : Continuous g)
    (hg_int : Integrable (fun s : ℝ ↦ ‖g s‖ * Real.exp (-α * |s|)) volume) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s : ℝ, trichotomyGreen U P Q τ s (g s))
      (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t) t := by
  let c₀ : X :=
    (∫ s in Iic 0, ((U 0 : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)) (g s)) -
    ∫ s in Ioi 0, ((U 0 : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)) (g s)
  have hevol_left : ∀ τ : ℝ,
      (U τ : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) = TauCeti.dysonSeriesLeft A τ := fun τ ↦ by
    rw [hT.1.mul_symm_eq_linearODEEvol hA τ 0, Dynamics.linearODEEvol_def,
      TauCeti.dysonSeries_zero]; ext; simp
  have hevol_right : ∀ s : ℝ,
      (U 0 : X →L[ℝ] X) * ((U s).symm : X →L[ℝ] X) = TauCeti.dysonSeries (-A) s := fun s ↦ by
    rw [hT.1.mul_symm_eq_linearODEEvol hA 0 s, Dynamics.linearODEEvol_def,
      TauCeti.dysonSeriesLeft_zero]; ext; simp
  have hfun : ∀ τ : ℝ, (∫ s : ℝ, trichotomyGreen U P Q τ s (g s)) =
      TauCeti.dysonSeriesLeft A τ (c₀ + ∫ s in (0 : ℝ)..τ, TauCeti.dysonSeries (-A) s (g s)) := by
    intro τ
    rw [integral_trichotomyGreen_eq_evol_add_intervalIntegral hA hT hg_cont hg_int τ, hevol_left]
    simp_rw [hevol_right]; rfl
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hA hg_cont c₀ t
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall hfun)).congr_deriv (by rw [← hfun t])

/-- Classical differentiation of `τ ↦ ∫ s, trichotomyGreen U P Q τ s (g s)` for continuous
bounded `g`. -/
theorem hasDerivAt_integral_trichotomyGreen_of_bounded {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {g : ℝ → X} (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ s : ℝ, ‖g s‖ ≤ M) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s : ℝ, trichotomyGreen U P Q τ s (g s))
      (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t) t :=
  let ⟨_, hM⟩ := hg_bdd
  hasDerivAt_integral_trichotomyGreen hA hT hg_cont
    (integrable_norm_mul_exp_of_bounded hT.2.2.2.2.1 hg_cont.aestronglyMeasurable hM) t

/-- Classical differentiation of `τ ↦ ∫ s, trichotomyGreen U P Q τ s (g s)` for continuous
$L^1$-dominated `g`. -/
theorem hasDerivAt_integral_trichotomyGreen_of_integrable_bound {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α) {g : ℝ → X} (hg_cont : Continuous g)
    (hg_l1 : ∃ ϕ : ℝ → ℝ, Integrable ϕ volume ∧ ∀ s : ℝ, ‖g s‖ ≤ ϕ s) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s : ℝ, trichotomyGreen U P Q τ s (g s))
      (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t) t :=
  let ⟨_, hϕ, hbound⟩ := hg_l1
  hasDerivAt_integral_trichotomyGreen hA hT hg_cont
    (integrable_norm_mul_exp_of_integrable_bound hT.2.2.2.2.1 hg_cont.aestronglyMeasurable
      hϕ hbound) t

/-- Pointwise parametric continuity at `(t₀, z₀)` of `(t, z) ↦ ∫ s, G(t, s) F(s, t, z) ds` via
dominated convergence under an exponentially integrable majorant `ϕ`. -/
theorem continuousAt_integral_trichotomyGreen_of_exp_integrable
    {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {F : ℝ → ℝ → Z → X}
    (hF_meas : ∀ t : ℝ, ∀ z : Z, AEStronglyMeasurable (fun s ↦ F s t z) volume)
    {t₀ : ℝ} {z₀ : Z}
    (hF_cont : ∀ s : ℝ, ContinuousAt (fun p : ℝ × Z ↦ F s p.1 p.2) (t₀, z₀))
    {ϕ : ℝ → ℝ} (hϕ_int : Integrable (fun s : ℝ ↦ ϕ s * Real.exp (-α * |s|)) volume)
    (hF_bound : ∀ s t : ℝ, ∀ z : Z, ‖F s t z‖ ≤ ϕ s) :
    ContinuousAt (fun p : ℝ × Z ↦ ∫ s : ℝ, trichotomyGreen U P Q p.1 s (F s p.1 p.2))
      (t₀, z₀) := by
  have hα : 0 < α := hT.2.2.2.2.1
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hϕ_nn : ∀ s : ℝ, 0 ≤ ϕ s := fun s ↦ (norm_nonneg (F s t₀ z₀)).trans (hF_bound s t₀ z₀)
  let bound : ℝ → ℝ := fun s ↦ β * Real.exp (α * (|t₀| + 1)) * (ϕ s * Real.exp (-α * |s|))
  have hbound_int : Integrable bound volume := hϕ_int.const_mul (β * Real.exp (α * (|t₀| + 1)))
  have hmeas : ∀ᶠ p : ℝ × Z in 𝓝 (t₀, z₀),
      AEStronglyMeasurable (fun s ↦ trichotomyGreen U P Q p.1 s (F s p.1 p.2)) volume :=
    Eventually.of_forall fun p ↦
      aestronglyMeasurable_trichotomyGreen_apply hA hT.1 P Q (hF_meas p.1 p.2) p.1
  have hdom : ∀ᶠ p : ℝ × Z in 𝓝 (t₀, z₀), ∀ᵐ s : ℝ ∂volume,
      ‖trichotomyGreen U P Q p.1 s (F s p.1 p.2)‖ ≤ bound s := by
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds t₀ zero_lt_one) univ_mem] with p hp
    refine Eventually.of_forall fun s ↦ ?_
    have ht_le : |p.1| ≤ |t₀| + 1 := by
      have hdist : |p.1 - t₀| < 1 := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hp.1
      linarith [abs_sub_abs_le_abs_sub p.1 t₀]
    have hexp_le : Real.exp (α * |p.1|) ≤ Real.exp (α * (|t₀| + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le hα.le)
    calc ‖trichotomyGreen U P Q p.1 s (F s p.1 p.2)‖
      _ ≤ ‖trichotomyGreen U P Q p.1 s‖ * ‖F s p.1 p.2‖ :=
          (trichotomyGreen U P Q p.1 s).le_opNorm _
      _ ≤ (β * Real.exp (-α * |p.1 - s|)) * ϕ s :=
          mul_le_mul (norm_trichotomyGreen_le hT p.1 s) (hF_bound s p.1 p.2)
            (norm_nonneg _) (by positivity)
      _ ≤ (β * (Real.exp (α * |p.1|) * Real.exp (-α * |s|))) * ϕ s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (exp_neg_mul_abs_sub_le hα p.1 s) hβ) (hϕ_nn s)
      _ ≤ (β * (Real.exp (α * (|t₀| + 1)) * Real.exp (-α * |s|))) * ϕ s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)) hβ) (hϕ_nn s)
      _ = bound s := by dsimp only [bound]; ring
  have hlim : ∀ᵐ s : ℝ ∂volume,
      Tendsto (fun p : ℝ × Z ↦ trichotomyGreen U P Q p.1 s (F s p.1 p.2)) (𝓝 (t₀, z₀))
        (𝓝 (trichotomyGreen U P Q t₀ s (F s t₀ z₀))) := by
    filter_upwards [ae_ne_const t₀] with s hst₀
    have hG_cont : ContinuousAt (fun p : ℝ × Z ↦ trichotomyGreen U P Q p.1 s) (t₀, z₀) := by
      have hU_cont : Continuous (fun p : ℝ × Z ↦ (U p.1 : X →L[ℝ] X)) :=
        hT.1.continuous_coe.comp continuous_fst
      rcases lt_or_gt_of_ne hst₀ with hlt | hgt
      · let R : X →L[ℝ] X := if 0 ≤ s then P else 1 - Q
        have hev : (fun p : ℝ × Z ↦ trichotomyGreen U P Q p.1 s) =ᶠ[𝓝 (t₀, z₀)]
            fun p : ℝ × Z ↦ (U p.1 : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X) := by
          filter_upwards [prod_mem_nhds (Ioi_mem_nhds hlt) univ_mem] with p hp
          have hst : s ≤ p.1 := (mem_Ioi.mp hp.1).le
          by_cases hs : 0 ≤ s <;> simp [trichotomyGreen_def, R, hs, hst]
        have hmul : Continuous (fun p : ℝ × Z ↦
            (U p.1 : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X)) :=
          (hU_cont.mul continuous_const).mul continuous_const
        exact hmul.continuousAt.congr_of_eventuallyEq hev
      · let R : X →L[ℝ] X := if 0 ≤ s then 1 - P else Q
        have hev : (fun p : ℝ × Z ↦ trichotomyGreen U P Q p.1 s) =ᶠ[𝓝 (t₀, z₀)]
            fun p : ℝ × Z ↦ -((U p.1 : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X)) := by
          filter_upwards [prod_mem_nhds (Iio_mem_nhds hgt) univ_mem] with p hp
          have hst : ¬ s ≤ p.1 := not_le.mpr (mem_Iio.mp hp.1)
          by_cases hs : 0 ≤ s <;> simp [trichotomyGreen_def, R, hs, hst]
        have hmul : Continuous (fun p : ℝ × Z ↦
            -((U p.1 : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X))) :=
          ((hU_cont.mul continuous_const).mul continuous_const).neg
        exact hmul.continuousAt.congr_of_eventuallyEq hev
    exact (hG_cont.clm_apply (hF_cont s)).tendsto
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hlim

/-- Joint continuity on `ℝ × Z` of `(t, z) ↦ ∫ s, trichotomyGreen U P Q t s (F s t z)` for
uniformly bounded `F`. -/
theorem continuous_integral_trichotomyGreen_of_bounded
    {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {F : ℝ → ℝ → Z → X}
    (hF_meas : ∀ t : ℝ, ∀ z : Z, AEStronglyMeasurable (fun s ↦ F s t z) volume)
    (hF_cont : ∀ s : ℝ, ∀ t₀ : ℝ, ∀ z₀ : Z,
      ContinuousAt (fun p : ℝ × Z ↦ F s p.1 p.2) (t₀, z₀))
    {μ : ℝ} (hF_bdd : ∀ s t : ℝ, ∀ z : Z, ‖F s t z‖ ≤ μ) :
    Continuous (fun p : ℝ × Z ↦ ∫ s : ℝ, trichotomyGreen U P Q p.1 s (F s p.1 p.2)) := by
  have hϕ : Integrable (fun s : ℝ ↦ max μ 0 * Real.exp (-α * |s|)) volume := by
    simpa only [zero_sub, abs_neg] using
      (integrable_exp_neg_mul_abs hT.2.2.2.2.1 0).const_mul (max μ 0)
  exact continuous_iff_continuousAt.mpr fun ⟨t₀, z₀⟩ ↦
    continuousAt_integral_trichotomyGreen_of_exp_integrable hA hT hF_meas (hF_cont · t₀ z₀) hϕ
      fun s t z ↦ (hF_bdd s t z).trans (le_max_left μ 0)

/-- Joint continuity on `ℝ × Z` of `(t, z) ↦ ∫ s, trichotomyGreen U P Q t s (F s t z)` for
$L^1$-dominated `F`. -/
theorem continuous_integral_trichotomyGreen_of_integrable_bound
    {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {F : ℝ → ℝ → Z → X}
    (hF_meas : ∀ t : ℝ, ∀ z : Z, AEStronglyMeasurable (fun s ↦ F s t z) volume)
    (hF_cont : ∀ s : ℝ, ∀ t₀ : ℝ, ∀ z₀ : Z,
      ContinuousAt (fun p : ℝ × Z ↦ F s p.1 p.2) (t₀, z₀))
    {ϕ : ℝ → ℝ} (hϕ : Integrable ϕ volume)
    (hF_bdd : ∀ s t : ℝ, ∀ z : Z, ‖F s t z‖ ≤ ϕ s) :
    Continuous (fun p : ℝ × Z ↦ ∫ s : ℝ, trichotomyGreen U P Q p.1 s (F s p.1 p.2)) := by
  refine continuous_iff_continuousAt.mpr fun ⟨t₀, z₀⟩ ↦ ?_
  have hα : 0 < α := hT.2.2.2.2.1
  have hϕ_exp : Integrable (fun s : ℝ ↦ ϕ s * Real.exp (-α * |s|)) volume := by
    refine hϕ.mono' (hϕ.aestronglyMeasurable.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_abs)).aestronglyMeasurable) ?_
    filter_upwards with s
    have hϕ_nn : 0 ≤ ϕ s := (norm_nonneg (F s t₀ z₀)).trans (hF_bdd s t₀ z₀)
    have hexp : Real.exp (-α * |s|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg s))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hϕ_nn]
    exact (mul_le_mul_of_nonneg_left hexp hϕ_nn).trans_eq (mul_one _)
  exact continuousAt_integral_trichotomyGreen_of_exp_integrable hA hT hF_meas (hF_cont · t₀ z₀)
    hϕ_exp hF_bdd

end GreenCalculusAndContinuity

end Papers.arxiv_2303_00151
