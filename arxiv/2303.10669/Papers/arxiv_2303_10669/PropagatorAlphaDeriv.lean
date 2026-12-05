module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_10669.PropagatorRegularity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Parameter Derivative $\partial_\alpha B_\alpha(\lambda, t_0)$ on $(0, 1)$

This module formalizes Section 3 (`\label{derivative}`, lines 345--375) of Ravshan Ashurov and
Oqila Mukhiddinova, *"Inverse problem of determining the order of the fractional derivative in the
Rayleigh-Stokes equation"* (`arXiv:2303.10669v1`): the five integral components $I_1, \dots, I_5$
obtained by differentiating the rescaled Laplace-integral representation
$B_\alpha(\lambda, t_0) = t_0^{\alpha - 1} \int_0^\infty e^{-\xi} b_{\alpha, 1}(\lambda, t_0,
\xi)\,d\xi$ with respect to $\alpha \in (0, 1)$, uniform dominated convergence on compact
subintervals $[\alpha_0, \alpha_1] \subset (0, 1)$, and differentiability and continuity of
$\alpha \mapsto B_\alpha(\lambda, t_0)$ on $(0, 1)$.

## Main declarations

* `derivTerm1`, `derivTerm2`, `derivTerm3`, `derivTerm4`, `derivTerm5`: the five integral
  components $I_1, \dots, I_5$ of $\partial_\alpha B_\alpha(\lambda, t_0)$.
* `hasDerivAt_propagator_alpha`, `differentiableOn_propagator_alpha`,
  `continuousOn_propagator_alpha`: $\alpha$-differentiability and continuity of
  $B_\alpha(\lambda, t_0)$ on $(0, 1)$ with $\partial_\alpha B_\alpha(\lambda, t_0) =
  \sum_{k=1}^5 I_k$.
-/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2303_10669

/-! ### 1. Integral Components $I_1, \dots, I_5$ of $\partial_\alpha B_\alpha(\lambda, t_0)$ -/

/-- First integral term $I_1 = t_0^{\alpha - 1} \ln t_0 \int_0^\infty e^{-\xi}
b_{\alpha, 1}(\lambda, t_0, \xi)\,d\xi$ in $\partial_\alpha B_\alpha(\lambda, t_0)$. -/
noncomputable def derivTerm1 (γ α lam t₀ : ℝ) : ℝ :=
  t₀ ^ (α - 1) * Real.log t₀ *
    ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ

theorem derivTerm1_def (γ α lam t₀ : ℝ) :
    derivTerm1 γ α lam t₀ =
      t₀ ^ (α - 1) * Real.log t₀ *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ := rfl

/-- Second integral term $I_2$ obtained by differentiating the numerator $g(\xi, \alpha)$ in
$b_{\alpha, 1}(\lambda, t_0, \xi)$. -/
noncomputable def derivTerm2 (γ α lam t₀ : ℝ) : ℝ :=
  t₀ ^ (α - 1) * (γ / Real.pi) *
    ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) *
      ((lam * ξ ^ α * (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
        (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem derivTerm2_def (γ α lam t₀ : ℝ) :
    derivTerm2 γ α lam t₀ =
      t₀ ^ (α - 1) * (γ / Real.pi) *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) *
          ((lam * ξ ^ α *
              (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := rfl

/-- Third integral term $I_3$ arising from the $t_0$-logarithmic part of $\partial_\alpha f$ in
the denominator of $b_{\alpha, 1}(\lambda, t_0, \xi)$. -/
noncomputable def derivTerm3 (γ α lam t₀ : ℝ) : ℝ :=
  -t₀ ^ (α - 1) * Real.log t₀ *
    ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
      ((2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)) /
        (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem derivTerm3_def (γ α lam t₀ : ℝ) :
    derivTerm3 γ α lam t₀ =
      -t₀ ^ (α - 1) * Real.log t₀ *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
          ((2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)) /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := rfl

/-- Fourth integral term $I_4$ arising from the $\xi^\alpha \cos(\alpha\pi)$ part of
$\partial_\alpha f$ in the denominator of $b_{\alpha, 1}(\lambda, t_0, \xi)$. -/
noncomputable def derivTerm4 (γ α lam t₀ : ℝ) : ℝ :=
  -t₀ ^ (α - 1) *
    ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
      ((2 * rescaledShift γ α lam t₀ ξ * lam * γ * ξ ^ α *
          (Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi))) /
        (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem derivTerm4_def (γ α lam t₀ : ℝ) :
    derivTerm4 γ α lam t₀ =
      -t₀ ^ (α - 1) *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
          ((2 * rescaledShift γ α lam t₀ ξ * lam * γ * ξ ^ α *
              (Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi))) /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := rfl

/-- Fifth integral term $I_5$ arising from differentiating $g(\xi, \alpha)^2$ in the denominator
of $b_{\alpha, 1}(\lambda, t_0, \xi)$. -/
noncomputable def derivTerm5 (γ α lam t₀ : ℝ) : ℝ :=
  -t₀ ^ (α - 1) *
    ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
      ((2 * rescaledNum γ α lam ξ * lam * γ * ξ ^ α *
          (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
        (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem derivTerm5_def (γ α lam t₀ : ℝ) :
    derivTerm5 γ α lam t₀ =
      -t₀ ^ (α - 1) *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
          ((2 * rescaledNum γ α lam ξ * lam * γ * ξ ^ α *
              (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := rfl

/-! ### 2. Differentiating $B_\alpha(\lambda, t_0)$ Under the Integral Sign -/

lemma sin_mul_pi_ge_min {α₀ α₁ α : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₁ < 1)
    (hα : α ∈ Set.Icc α₀ α₁) :
    min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi)) ≤ Real.sin (α * Real.pi) := by
  by_cases hhalf : α ≤ 1 / 2
  · refine (min_le_left _ _).trans ?_
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_right hα.1 Real.pi_pos.le)
  · refine (min_le_right _ _).trans ?_
    rw [show Real.sin (α₁ * Real.pi) = Real.sin ((1 - α₁) * Real.pi) by
          rw [show (1 - α₁) * Real.pi = Real.pi - α₁ * Real.pi by ring, Real.sin_pi_sub],
        show Real.sin (α * Real.pi) = Real.sin ((1 - α) * Real.pi) by
          rw [show (1 - α) * Real.pi = Real.pi - α * Real.pi by ring, Real.sin_pi_sub]]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hα.2 1) Real.pi_pos.le)

lemma sin_min_pos {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁) :
    0 < min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi)) := by
  refine lt_min ?_ ?_
  · exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hα₀ Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos (hα₀₁.trans_lt hα₁))
  · exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (hα₀.trans_le hα₀₁) Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hα₁)

lemma rescaledDenom_pos {γ α lam t₀ ξ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hξ : 0 < ξ) :
    0 < rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 := by
  have hg := rescaledNum_pos hγ hα hlam hξ
  positivity

private lemma hasDerivAt_rescaledNum {γ lam ξ α : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun β ↦ rescaledNum γ β lam ξ)
      (lam * γ * ξ ^ α * (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)))
      α := by
  have h1 : HasDerivAt (fun β ↦ ξ ^ β) (ξ ^ α * Real.log ξ) α := by
    simpa [mul_comm] using (hasDerivAt_id α).const_rpow hξ
  have h2 : HasDerivAt (fun β ↦ Real.sin (β * Real.pi)) (Real.cos (α * Real.pi) * Real.pi) α := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (α * Real.pi)).comp α ((hasDerivAt_id α).mul_const Real.pi)
  have h3 := (h1.const_mul (lam * γ)).mul h2
  convert h3 using 1
  · ext β; simp [rescaledNum_def, mul_assoc]
  · ring

private lemma hasDerivAt_rescaledShift {γ lam t₀ ξ α : ℝ} (ht₀ : 0 < t₀) (hξ : 0 < ξ) :
    HasDerivAt (fun β ↦ rescaledShift γ β lam t₀ ξ)
      (Real.log t₀ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α) +
        lam * γ * ξ ^ α * (Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi)))
      α := by
  have ht1 : HasDerivAt (fun β ↦ t₀ ^ (β - 1)) (t₀ ^ (α - 1) * Real.log t₀) α := by
    simpa [mul_comm] using ((hasDerivAt_id α).sub_const 1).const_rpow ht₀
  have ht2 : HasDerivAt (fun β ↦ t₀ ^ β) (t₀ ^ α * Real.log t₀) α := by
    simpa [mul_comm] using (hasDerivAt_id α).const_rpow ht₀
  have hx1 : HasDerivAt (fun β ↦ ξ ^ β) (ξ ^ α * Real.log ξ) α := by
    simpa [mul_comm] using (hasDerivAt_id α).const_rpow hξ
  have hc1 : HasDerivAt (fun β ↦ Real.cos (β * Real.pi)) (-Real.sin (α * Real.pi) * Real.pi) α := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (α * Real.pi)).comp α ((hasDerivAt_id α).mul_const Real.pi)
  have hsum := ((ht1.const_mul (-ξ)).add ((hx1.const_mul (lam * γ)).mul hc1)).add
    (ht2.const_mul lam)
  convert hsum using 1
  · ext β; simp [rescaledShift_def, mul_assoc]
  · ring

/-- First numerator-differentiation piece of `∂_α b_{α, 1}(λ, t₀, ξ)` in Section 5. -/
noncomputable def derivPiece1 (γ α lam t₀ ξ : ℝ) : ℝ :=
  (γ / Real.pi) *
    ((lam * ξ ^ α * (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
      (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem derivPiece1_def (γ α lam t₀ ξ : ℝ) :
    derivPiece1 γ α lam t₀ ξ =
      (γ / Real.pi) *
        ((lam * ξ ^ α *
            (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := rfl

/-- Second quotient-differentiation piece of `∂_α b_{α, 1}(λ, t₀, ξ)` (from `f_α` via `log t₀`)
in Section 5. -/
noncomputable def derivPiece2 (γ α lam t₀ ξ : ℝ) : ℝ :=
  Real.log t₀ * rescaledDensity γ α lam t₀ ξ *
    ((2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)) /
      (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem derivPiece2_def (γ α lam t₀ ξ : ℝ) :
    derivPiece2 γ α lam t₀ ξ =
      Real.log t₀ * rescaledDensity γ α lam t₀ ξ *
        ((2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)) /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := rfl

/-- Third quotient-differentiation piece of `∂_α b_{α, 1}(λ, t₀, ξ)` (from `f_α` via `ξ^α`)
in Section 5. -/
noncomputable def derivPiece3 (γ α lam t₀ ξ : ℝ) : ℝ :=
  rescaledDensity γ α lam t₀ ξ *
    ((2 * rescaledShift γ α lam t₀ ξ * lam * γ * ξ ^ α *
        (Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi))) /
      (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem derivPiece3_def (γ α lam t₀ ξ : ℝ) :
    derivPiece3 γ α lam t₀ ξ =
      rescaledDensity γ α lam t₀ ξ *
        ((2 * rescaledShift γ α lam t₀ ξ * lam * γ * ξ ^ α *
            (Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi))) /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := rfl

/-- Fourth quotient-differentiation piece of `∂_α b_{α, 1}(λ, t₀, ξ)` (from `g_α`) in Section 5. -/
noncomputable def derivPiece4 (γ α lam t₀ ξ : ℝ) : ℝ :=
  rescaledDensity γ α lam t₀ ξ *
    ((2 * rescaledNum γ α lam ξ * lam * γ * ξ ^ α *
        (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
      (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))

theorem derivPiece4_def (γ α lam t₀ ξ : ℝ) :
    derivPiece4 γ α lam t₀ ξ =
      rescaledDensity γ α lam t₀ ξ *
        ((2 * rescaledNum γ α lam ξ * lam * γ * ξ ^ α *
            (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := rfl

private noncomputable def rescaledDensityDeriv (γ α lam t₀ ξ : ℝ) : ℝ :=
  derivPiece1 γ α lam t₀ ξ - derivPiece2 γ α lam t₀ ξ -
    derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ

private lemma hasDerivAt_rescaledDensity {γ α lam t₀ ξ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht₀ : 0 < t₀) (hξ : 0 < ξ) :
    HasDerivAt (fun β ↦ rescaledDensity γ β lam t₀ ξ)
      (rescaledDensityDeriv γ α lam t₀ ξ) α := by
  have hg := hasDerivAt_rescaledNum (γ := γ) (lam := lam) hξ (α := α)
  have hf := hasDerivAt_rescaledShift (γ := γ) (lam := lam) ht₀ hξ (α := α)
  have hd_pos : 0 < rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 :=
    rescaledDenom_pos hγ hα hlam hξ
  have hd := (hf.pow 2).add (hg.pow 2)
  have hq := (hg.div hd hd_pos.ne').const_mul (1 / Real.pi)
  convert hq using 1
  · ext β; simp [rescaledDensity_def]
  · dsimp only [rescaledDensityDeriv, derivPiece1, derivPiece2, derivPiece3, derivPiece4]
    rw [rescaledDensity_def]
    simp only [Pi.add_apply, Pi.pow_apply]
    have hd_ne : rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 ≠ 0 := hd_pos.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

private lemma measurable_derivPiece1 {γ α lam t₀ : ℝ} :
    Measurable (derivPiece1 γ α lam t₀) := by
  have hlog : Measurable Real.log := Real.measurable_log
  change Measurable (fun ξ ↦ derivPiece1 γ α lam t₀ ξ)
  simp only [derivPiece1_def, rescaledShift_def, rescaledNum_def]
  fun_prop (disch := measurability)

private lemma measurable_derivPiece2 {γ α lam t₀ : ℝ} :
    Measurable (derivPiece2 γ α lam t₀) := by
  have hlog : Measurable Real.log := Real.measurable_log
  change Measurable (fun ξ ↦ derivPiece2 γ α lam t₀ ξ)
  simp only [derivPiece2_def, rescaledDensity_def, rescaledShift_def, rescaledNum_def]
  fun_prop (disch := measurability)

private lemma measurable_derivPiece3 {γ α lam t₀ : ℝ} :
    Measurable (derivPiece3 γ α lam t₀) := by
  have hlog : Measurable Real.log := Real.measurable_log
  change Measurable (fun ξ ↦ derivPiece3 γ α lam t₀ ξ)
  simp only [derivPiece3_def, rescaledDensity_def, rescaledShift_def, rescaledNum_def]
  fun_prop (disch := measurability)

private lemma measurable_derivPiece4 {γ α lam t₀ : ℝ} :
    Measurable (derivPiece4 γ α lam t₀) := by
  have hlog : Measurable Real.log := Real.measurable_log
  change Measurable (fun ξ ↦ derivPiece4 γ α lam t₀ ξ)
  simp only [derivPiece4_def, rescaledDensity_def, rescaledShift_def, rescaledNum_def]
  fun_prop (disch := measurability)

lemma abs_log_add_pi_le {ξ : ℝ} (hξ : 0 < ξ) :
    |Real.log ξ| + Real.pi ≤ ξ⁻¹ + ξ + Real.pi := by
  by_cases h1 : 1 ≤ ξ
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hlog : Real.log ξ ≤ ξ := (Real.log_le_sub_one_of_pos hξ).trans (by linarith)
    linarith [inv_nonneg.mpr hξ.le]
  · push Not at h1
    rw [abs_of_nonpos (Real.log_nonpos hξ.le h1.le), ← Real.log_inv]
    have hlog : Real.log ξ⁻¹ ≤ ξ⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hξ)).trans (by linarith [inv_pos.mpr hξ])
    linarith

private lemma rescaledDenom_uniform_lower {γ α₀ α₁ lam t₀ : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁) (hlam : 0 < lam) (ht₀ : 0 < t₀) :
    ∃ cLow > 0, ∀ β ∈ Set.Icc α₀ α₁, ∀ ξ ∈ Set.Ioc (0 : ℝ) 1,
      cLow ≤ rescaledShift γ β lam t₀ ξ ^ 2 + rescaledNum γ β lam ξ ^ 2 := by
  let sMin : ℝ := min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))
  have hsMin : 0 < sMin := sin_min_pos hα₀ hα₁ hα₀₁
  let tLow : ℝ := min (t₀ ^ α₀) (t₀ ^ α₁)
  have htLow : 0 < tLow := lt_min (Real.rpow_pos_of_pos ht₀ _) (Real.rpow_pos_of_pos ht₀ _)
  let tSubHigh : ℝ := max (t₀ ^ (α₀ - 1)) (t₀ ^ (α₁ - 1))
  have htSubHigh : 0 < tSubHigh := lt_max_of_lt_left (Real.rpow_pos_of_pos ht₀ _)
  let A : ℝ := tSubHigh + lam * γ
  have hA : 0 < A := by positivity
  let δ : ℝ := min 1 (((lam * tLow) / (2 * A)) ^ (1 / α₀))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  let c₁ : ℝ := ((1 / 2) * lam * tLow) ^ 2
  let c₂ : ℝ := (lam * γ * δ ^ α₁ * sMin) ^ 2
  refine ⟨min c₁ c₂, lt_min (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)),
    fun β hβ ξ hξ ↦ ?_⟩
  have hβ_pos : 0 < β := hα₀.trans_le hβ.1
  by_cases hξδ : ξ ≤ δ
  · refine (min_le_left _ _).trans ?_
    have hξ_le_one : ξ ≤ 1 := hξδ.trans hδ_le_one
    have hξ_le_ξβ : ξ ≤ ξ ^ β :=
      (Real.rpow_one ξ).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hξ.1 hξ_le_one (le_of_lt (hβ.2.trans_lt hα₁)))
    have hξβ_le_ξα₀ : ξ ^ β ≤ ξ ^ α₀ :=
      Real.rpow_le_rpow_of_exponent_ge hξ.1 hξ_le_one hβ.1
    have hξα₀_le : ξ ^ α₀ ≤ (lam * tLow) / (2 * A) := by
      calc ξ ^ α₀ ≤ δ ^ α₀ := Real.rpow_le_rpow hξ.1.le hξδ hα₀.le
        _ ≤ (((lam * tLow) / (2 * A)) ^ (1 / α₀)) ^ α₀ :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα₀.le
        _ = (lam * tLow) / (2 * A) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one]
    have htSub_le : t₀ ^ (β - 1) ≤ tSubHigh := by
      by_cases ht1 : 1 ≤ t₀
      · exact (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hβ.2])).trans (le_max_right _ _)
      · push Not at ht1
        exact (Real.rpow_le_rpow_of_exponent_ge ht₀ ht1.le (by linarith [hβ.1])).trans
          (le_max_left _ _)
    have htLow_le : tLow ≤ t₀ ^ β := by
      by_cases ht1 : 1 ≤ t₀
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le ht1 hβ.1)
      · push Not at ht1
        exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge ht₀ ht1.le hβ.2)
    have hcos : -(lam * γ * ξ ^ β) ≤ lam * γ * ξ ^ β * Real.cos (β * Real.pi) := by
      have := Real.neg_one_le_cos (β * Real.pi)
      have := Real.rpow_nonneg hξ.1.le β
      have : 0 ≤ lam * γ * ξ ^ β := by positivity
      nlinarith
    have hpert : ξ * t₀ ^ (β - 1) + lam * γ * ξ ^ β ≤ A * ξ ^ α₀ := by
      have h1 : ξ * t₀ ^ (β - 1) ≤ ξ ^ α₀ * tSubHigh :=
        mul_le_mul (hξ_le_ξβ.trans hξβ_le_ξα₀) htSub_le (Real.rpow_nonneg ht₀.le _)
          (Real.rpow_nonneg hξ.1.le _)
      have h2 : lam * γ * ξ ^ β ≤ lam * γ * ξ ^ α₀ :=
        mul_le_mul_of_nonneg_left hξβ_le_ξα₀ (by positivity)
      dsimp [A]; linarith
    have hpert_half : A * ξ ^ α₀ ≤ (1 / 2) * lam * tLow := by
      calc A * ξ ^ α₀ ≤ A * ((lam * tLow) / (2 * A)) :=
            mul_le_mul_of_nonneg_left hξα₀_le hA.le
        _ = (1 / 2) * lam * tLow := by field_simp
    have hshift_ge : (1 / 2) * lam * tLow ≤ rescaledShift γ β lam t₀ ξ := by
      rw [rescaledShift_def]
      nlinarith
    have hsq : c₁ ≤ rescaledShift γ β lam t₀ ξ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hshift_ge 2
    exact hsq.trans (le_add_of_nonneg_right (sq_nonneg _))
  · push Not at hξδ
    refine (min_le_right _ _).trans ?_
    have hsin : sMin ≤ Real.sin (β * Real.pi) := sin_mul_pi_ge_min hα₀ hα₁ hβ
    have hξβ : δ ^ α₁ ≤ ξ ^ β := by
      calc δ ^ α₁ ≤ δ ^ β := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one hβ.2
        _ ≤ ξ ^ β := Real.rpow_le_rpow hδ_pos.le hξδ.le hβ_pos.le
    have hg_ge : lam * γ * δ ^ α₁ * sMin ≤ rescaledNum γ β lam ξ := by
      rw [rescaledNum_def]
      have : 0 < δ ^ α₁ := Real.rpow_pos_of_pos hδ_pos _
      have : 0 ≤ ξ ^ β := Real.rpow_nonneg hξ.1.le β
      calc lam * γ * δ ^ α₁ * sMin ≤ lam * γ * ξ ^ β * sMin := by gcongr
        _ ≤ lam * γ * ξ ^ β * Real.sin (β * Real.pi) := by gcongr
    have hsq : c₂ ≤ rescaledNum γ β lam ξ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hg_ge 2
    exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma exists_dominator_derivPieces {γ α₀ α₁ lam t₀ : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα₀₁ : α₀ ≤ α₁) (hlam : 0 < lam) (ht₀ : 0 < t₀) :
    ∃ (bound : ℝ → ℝ), IntegrableOn bound (Set.Ioi (0 : ℝ)) ∧
      ∀ β ∈ Set.Icc α₀ α₁, ∀ ξ ∈ Set.Ioi (0 : ℝ),
        Real.exp (-ξ) * (|derivPiece1 γ β lam t₀ ξ| + |derivPiece2 γ β lam t₀ ξ| +
          |derivPiece3 γ β lam t₀ ξ| + |derivPiece4 γ β lam t₀ ξ|) ≤ bound ξ := by
  obtain ⟨cLow, hcLow, hcLow_spec⟩ :=
    rescaledDenom_uniform_lower hγ hα₀ hα₁ hα₀₁ hlam ht₀
  set sMin : ℝ := min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))
  have hsMin : 0 < sMin := sin_min_pos hα₀ hα₁ hα₀₁
  set tHigh : ℝ := max (t₀ ^ α₀) (t₀ ^ α₁)
  have htHigh : 0 < tHigh := lt_max_of_lt_left (Real.rpow_pos_of_pos ht₀ _)
  set tSubHigh : ℝ := max (t₀ ^ (α₀ - 1)) (t₀ ^ (α₁ - 1))
  have htSubHigh : 0 < tSubHigh := lt_max_of_lt_left (Real.rpow_pos_of_pos ht₀ _)
  set Bmax : ℝ := max ((lam * γ) / (Real.pi * cLow)) (1 / (Real.pi * γ * lam * sMin))
  have hBmax : 0 < Bmax := lt_max_of_lt_left (by positivity)
  set Dinv : ℝ := max (1 / Real.sqrt cLow) (1 / (lam * γ * sMin))
  have hDinv : 0 < Dinv := lt_max_of_lt_left (by positivity)
  set K : ℝ := Bmax * ((4 / sMin) * (2 + Real.pi) +
    |Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh))
  refine ⟨fun ξ ↦ K * (Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ + 1)), ?_, fun β hβ ξ hξ ↦ ?_⟩
  · have hi1 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ ^ (α₀ - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent hα₀
    have hi2 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ ^ ((2 : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent two_pos
    have hi3 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ ^ ((1 : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent zero_lt_one
    have hi2' : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ) (Set.Ioi 0) :=
      hi2.congr_fun (fun ξ _ ↦ by norm_num) measurableSet_Ioi
    have hi3' : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * (1 : ℝ)) (Set.Ioi 0) :=
      hi3.congr_fun (fun ξ _ ↦ by norm_num) measurableSet_Ioi
    have hsum_int : IntegrableOn
        (fun ξ ↦ K * (((Real.exp (-ξ) * ξ ^ (α₀ - 1)) + Real.exp (-ξ) * ξ) +
          Real.exp (-ξ) * (1 : ℝ))) (Set.Ioi 0) :=
      ((hi1.add hi2').add hi3').const_mul K
    exact hsum_int.congr_fun (fun ξ _ ↦ by ring) measurableSet_Ioi
  · have hξ_pos : 0 < ξ := Set.mem_Ioi.mp hξ
    have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hβ.1, hβ.2.trans_lt hα₁⟩
    set f : ℝ := rescaledShift γ β lam t₀ ξ
    set g : ℝ := rescaledNum γ β lam ξ
    set D : ℝ := f ^ 2 + g ^ 2
    have hg_pos : 0 < g := rescaledNum_pos hγ hβ_Ioo hlam hξ_pos
    have hd_pos : 0 < D := rescaledDenom_pos hγ hβ_Ioo hlam hξ_pos
    have hsin : sMin ≤ Real.sin (β * Real.pi) := sin_mul_pi_ge_min hα₀ hα₁ hβ
    have hdens_nonneg : 0 ≤ rescaledDensity γ β lam t₀ ξ :=
      rescaledDensity_nonneg hγ hβ_Ioo hlam ht₀ hξ_pos.le
    have hdens_le_Bmax : rescaledDensity γ β lam t₀ ξ ≤ Bmax := by
      by_cases hξ1 : ξ ≤ 1
      · have hd_ge := hcLow_spec β hβ ξ ⟨hξ_pos, hξ1⟩
        have hg_le : g ≤ lam * γ := by
          dsimp only [g]; rw [rescaledNum_def]
          have h1 : ξ ^ β ≤ 1 := Real.rpow_le_one hξ_pos.le hξ1 hβ_Ioo.1.le
          have h2 : Real.sin (β * Real.pi) ≤ 1 := Real.sin_le_one _
          have h3 : 0 ≤ Real.sin (β * Real.pi) := hsMin.le.trans hsin
          calc lam * γ * ξ ^ β * Real.sin (β * Real.pi)
              ≤ (lam * γ * 1) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 h3 (by positivity)
            _ = lam * γ := by ring
        calc rescaledDensity γ β lam t₀ ξ
            = (1 / Real.pi) * (g / D) := rescaledDensity_def γ β lam t₀ ξ
          _ ≤ (1 / Real.pi) * ((lam * γ) / cLow) :=
              mul_le_mul_of_nonneg_left
                ((div_le_div_of_nonneg_left hg_pos.le hcLow hd_ge).trans
                  (div_le_div_of_nonneg_right hg_le hcLow.le)) (by positivity)
          _ = (lam * γ) / (Real.pi * cLow) := by ring
          _ ≤ Bmax := le_max_left _ _
      · push Not at hξ1
        have h1 : rescaledDensity γ β lam t₀ ξ ≤
            1 / (Real.pi * γ * lam * Real.sin (β * Real.pi)) * (1 / ξ ^ β) :=
          rescaledDensity_le_inv_rpow hγ hβ_Ioo hlam hξ_pos
        have h2 : 1 ≤ ξ ^ β := Real.one_le_rpow hξ1.le hβ_Ioo.1.le
        have h3 : 1 / ξ ^ β ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
        have h4 : 1 / (Real.pi * γ * lam * Real.sin (β * Real.pi)) ≤
            1 / (Real.pi * γ * lam * sMin) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        have hprod : 1 / (Real.pi * γ * lam * Real.sin (β * Real.pi)) * (1 / ξ ^ β) ≤
            1 / (Real.pi * γ * lam * sMin) * 1 :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
        exact ((h1.trans hprod).trans_eq (mul_one _)).trans (le_max_right _ _)
    have hdens_le_rpow : rescaledDensity γ β lam t₀ ξ ≤ Bmax * min 1 (ξ ^ α₀) := by
      by_cases hξ1 : ξ ≤ 1
      · have hd_ge := hcLow_spec β hβ ξ ⟨hξ_pos, hξ1⟩
        have hξβ_le : ξ ^ β ≤ ξ ^ α₀ :=
          Real.rpow_le_rpow_of_exponent_ge hξ_pos hξ1 hβ.1
        have hg_le : g ≤ lam * γ * ξ ^ α₀ := by
          dsimp only [g]; rw [rescaledNum_def]
          have h2 : Real.sin (β * Real.pi) ≤ 1 := Real.sin_le_one _
          have h3 : 0 ≤ Real.sin (β * Real.pi) := hsMin.le.trans hsin
          calc lam * γ * ξ ^ β * Real.sin (β * Real.pi)
              ≤ (lam * γ * ξ ^ α₀) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hξβ_le (by positivity)) h2 h3 (by positivity)
            _ = lam * γ * ξ ^ α₀ := mul_one _
        rw [min_eq_right (Real.rpow_le_one hξ_pos.le hξ1 hα₀.le)]
        calc rescaledDensity γ β lam t₀ ξ
            = (1 / Real.pi) * (g / D) := rescaledDensity_def γ β lam t₀ ξ
          _ ≤ (1 / Real.pi) * ((lam * γ * ξ ^ α₀) / cLow) :=
              mul_le_mul_of_nonneg_left
                ((div_le_div_of_nonneg_left hg_pos.le hcLow hd_ge).trans
                  (div_le_div_of_nonneg_right hg_le hcLow.le)) (by positivity)
          _ = ((lam * γ) / (Real.pi * cLow)) * ξ ^ α₀ := by ring
          _ ≤ Bmax * ξ ^ α₀ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ_pos.le _)
      · push Not at hξ1
        have h1 : 1 ≤ ξ ^ α₀ := Real.one_le_rpow hξ1.le hα₀.le
        rw [min_eq_left h1, mul_one]
        exact hdens_le_Bmax
    have htrig1 : |Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)| ≤
        |Real.log ξ| + Real.pi := by
      calc |Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)|
          ≤ |Real.log ξ * Real.sin (β * Real.pi)| + |Real.pi * Real.cos (β * Real.pi)| :=
            abs_add_le _ _
        _ = |Real.log ξ| * |Real.sin (β * Real.pi)| + Real.pi * |Real.cos (β * Real.pi)| := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ |Real.log ξ| * 1 + Real.pi * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
        _ = |Real.log ξ| + Real.pi := by ring
    have htrig2 : |Real.log ξ * Real.cos (β * Real.pi) - Real.pi * Real.sin (β * Real.pi)| ≤
        |Real.log ξ| + Real.pi := by
      calc |Real.log ξ * Real.cos (β * Real.pi) - Real.pi * Real.sin (β * Real.pi)|
          ≤ |Real.log ξ * Real.cos (β * Real.pi)| + |Real.pi * Real.sin (β * Real.pi)| :=
            abs_sub _ _
        _ = |Real.log ξ| * |Real.cos (β * Real.pi)| + Real.pi * |Real.sin (β * Real.pi)| := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ |Real.log ξ| * 1 + Real.pi * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = |Real.log ξ| + Real.pi := by ring
    have hDinv_bound : 1 / Real.sqrt D ≤ Dinv := by
      by_cases hξ1 : ξ ≤ 1
      · have hd_ge := hcLow_spec β hβ ξ ⟨hξ_pos, hξ1⟩
        exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hcLow)
          (Real.sqrt_le_sqrt hd_ge)).trans (le_max_left _ _)
      · push Not at hξ1
        have h1 : 1 ≤ ξ ^ β := Real.one_le_rpow hξ1.le hβ_Ioo.1.le
        have hg_ge : lam * γ * sMin ≤ g := by
          dsimp only [g]; rw [rescaledNum_def]
          calc lam * γ * sMin = lam * γ * 1 * sMin := by ring
            _ ≤ lam * γ * ξ ^ β * Real.sin (β * Real.pi) := by gcongr
        have hsqrt_ge : lam * γ * sMin ≤ Real.sqrt D := by
          calc lam * γ * sMin ≤ g := hg_ge
            _ = Real.sqrt (g ^ 2) := (Real.sqrt_sq hg_pos.le).symm
            _ ≤ Real.sqrt D := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg f))
        exact (one_div_le_one_div_of_le (by positivity) hsqrt_ge).trans (le_max_right _ _)
    have hf_div_D : |f| / D ≤ Dinv := by
      have hsq : f ^ 2 ≤ D := le_add_of_nonneg_right (sq_nonneg g)
      have habs : |f| ≤ Real.sqrt D := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      have hsqrt_eq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hd_pos.le
      calc |f| / D ≤ Real.sqrt D / D := div_le_div_of_nonneg_right habs hd_pos.le
        _ = Real.sqrt D / (Real.sqrt D * Real.sqrt D) := by rw [hsqrt_eq]
        _ = 1 / Real.sqrt D :=
            (div_mul_cancel_left₀ (Real.sqrt_pos.mpr hd_pos).ne' (Real.sqrt D)).trans
              (one_div _).symm
        _ ≤ Dinv := hDinv_bound
    have h2fg_D : 2 * |f| * g / D ≤ 1 := by
      rw [div_le_one hd_pos]
      dsimp only [D]
      nlinarith [sq_nonneg (|f| - g), sq_abs f]
    have h2gg_D : 2 * g * g / D ≤ 2 := by
      rw [div_le_iff₀ hd_pos]
      dsimp only [D]
      nlinarith [sq_nonneg f]
    have htSub_le : t₀ ^ (β - 1) ≤ tSubHigh := by
      by_cases ht1 : 1 ≤ t₀
      · exact (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hβ.2])).trans (le_max_right _ _)
      · push Not at ht1
        exact (Real.rpow_le_rpow_of_exponent_ge ht₀ ht1.le (by linarith [hβ.1])).trans
          (le_max_left _ _)
    have htHigh_le : t₀ ^ β ≤ tHigh := by
      by_cases ht1 : 1 ≤ t₀
      · exact (Real.rpow_le_rpow_of_exponent_le ht1 hβ.2).trans (le_max_right _ _)
      · push Not at ht1
        exact (Real.rpow_le_rpow_of_exponent_ge ht₀ ht1.le hβ.1).trans (le_max_left _ _)
    have hshift_num : |-ξ * t₀ ^ (β - 1) + lam * t₀ ^ β| ≤
        (tSubHigh + lam * tHigh) * (ξ + 1) := by
      have h1 : |-ξ * t₀ ^ (β - 1) + lam * t₀ ^ β| ≤
          ξ * t₀ ^ (β - 1) + lam * t₀ ^ β := by
        calc |-ξ * t₀ ^ (β - 1) + lam * t₀ ^ β|
            ≤ |-ξ * t₀ ^ (β - 1)| + |lam * t₀ ^ β| := abs_add_le _ _
          _ = ξ * t₀ ^ (β - 1) + lam * t₀ ^ β := by
              rw [abs_mul, abs_neg, abs_of_pos hξ_pos,
                abs_of_nonneg (Real.rpow_nonneg ht₀.le _),
                abs_of_nonneg (by positivity)]
      have h2 : ξ * t₀ ^ (β - 1) ≤ tSubHigh * ξ := by nlinarith
      have h3 : lam * t₀ ^ β ≤ lam * tHigh := by nlinarith
      have h4 : 0 ≤ lam * tHigh * ξ := by positivity
      nlinarith
    have hT1 : |derivPiece1 γ β lam t₀ ξ| ≤
        rescaledDensity γ β lam t₀ ξ * ((|Real.log ξ| + Real.pi) / sMin) := by
      dsimp only [derivPiece1]
      have heq : (γ / Real.pi) *
          ((lam * ξ ^ β *
              (Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi))) / D) =
          rescaledDensity γ β lam t₀ ξ *
            ((Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)) /
              Real.sin (β * Real.pi)) := by
        have hsin_ne : Real.sin (β * Real.pi) ≠ 0 := (hsMin.trans_le hsin).ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hres : rescaledDensity γ β lam t₀ ξ =
            (1 / Real.pi) * ((lam * γ * ξ ^ β * Real.sin (β * Real.pi)) / D) := by
          rw [rescaledDensity_def]; dsimp only [D, f, g]; rw [rescaledNum_def]
        calc (γ / Real.pi) *
              ((lam * ξ ^ β *
                  (Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi))) / D)
            = ((1 / Real.pi) * ((lam * γ * ξ ^ β * Real.sin (β * Real.pi)) / D)) *
                ((Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)) /
                  Real.sin (β * Real.pi)) := by
              rw [show ((1 / Real.pi) * ((lam * γ * ξ ^ β * Real.sin (β * Real.pi)) / D)) *
                    ((Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)) /
                      Real.sin (β * Real.pi)) =
                    ((γ / Real.pi) *
                      ((lam * ξ ^ β *
                          (Real.log ξ * Real.sin (β * Real.pi) +
                            Real.pi * Real.cos (β * Real.pi))) / D)) *
                    (Real.sin (β * Real.pi) / Real.sin (β * Real.pi)) by ring,
                  div_self hsin_ne, mul_one]
          _ = rescaledDensity γ β lam t₀ ξ *
                ((Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)) /
                  Real.sin (β * Real.pi)) := by rw [hres]
      rw [heq, abs_mul, abs_of_nonneg hdens_nonneg, abs_div,
        abs_of_pos (hsMin.trans_le hsin)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left (abs_nonneg _) hsMin hsin).trans
          (div_le_div_of_nonneg_right htrig1 hsMin.le)) hdens_nonneg
    have hT2 : |derivPiece2 γ β lam t₀ ξ| ≤
        rescaledDensity γ β lam t₀ ξ *
          (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1)) := by
      dsimp only [derivPiece2]
      rw [abs_mul, abs_mul, abs_of_nonneg hdens_nonneg, abs_div, abs_of_pos hd_pos, abs_mul,
        abs_mul]
      have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
      rw [h2abs]
      have hsub : 2 * |f| * |-ξ * t₀ ^ (β - 1) + lam * t₀ ^ β| / D ≤
          2 * Dinv * ((tSubHigh + lam * tHigh) * (ξ + 1)) := by
        calc 2 * |f| * |-ξ * t₀ ^ (β - 1) + lam * t₀ ^ β| / D
            = 2 * (|f| / D) * |-ξ * t₀ ^ (β - 1) + lam * t₀ ^ β| := by ring
          _ ≤ 2 * Dinv * ((tSubHigh + lam * tHigh) * (ξ + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hf_div_D zero_le_two) hshift_num
                (abs_nonneg _) (by positivity)
      calc |Real.log t₀| * rescaledDensity γ β lam t₀ ξ *
            (2 * |f| * |-ξ * t₀ ^ (β - 1) + lam * t₀ ^ β| / D)
          ≤ |Real.log t₀| * rescaledDensity γ β lam t₀ ξ *
              (2 * Dinv * ((tSubHigh + lam * tHigh) * (ξ + 1))) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = rescaledDensity γ β lam t₀ ξ *
              (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1)) := by ring
    have hT3 : |derivPiece3 γ β lam t₀ ξ| ≤
        rescaledDensity γ β lam t₀ ξ * ((|Real.log ξ| + Real.pi) / sMin) := by
      dsimp only [derivPiece3]
      have heq : (2 * f * lam * γ * ξ ^ β *
          (Real.log ξ * Real.cos (β * Real.pi) - Real.pi * Real.sin (β * Real.pi))) / D =
          (2 * f * g / D) *
            ((Real.log ξ * Real.cos (β * Real.pi) - Real.pi * Real.sin (β * Real.pi)) /
              Real.sin (β * Real.pi)) := by
        have hsin_ne : Real.sin (β * Real.pi) ≠ 0 := (hsMin.trans_le hsin).ne'
        calc (2 * f * lam * γ * ξ ^ β *
              (Real.log ξ * Real.cos (β * Real.pi) - Real.pi * Real.sin (β * Real.pi))) / D
            = (2 * f * (lam * γ * ξ ^ β * Real.sin (β * Real.pi)) / D) *
                ((Real.log ξ * Real.cos (β * Real.pi) - Real.pi * Real.sin (β * Real.pi)) /
                  Real.sin (β * Real.pi)) := by field_simp [hsin_ne]
          _ = (2 * f * g / D) *
                ((Real.log ξ * Real.cos (β * Real.pi) - Real.pi * Real.sin (β * Real.pi)) /
                  Real.sin (β * Real.pi)) := by dsimp only [g]; rw [← rescaledNum_def]
      rw [heq, abs_mul, abs_mul, abs_of_nonneg hdens_nonneg, abs_div, abs_of_pos hd_pos,
        abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hg_pos, abs_div,
        abs_of_pos (hsMin.trans_le hsin)]
      have hfac : (2 * |f| * g / D) *
          (|Real.log ξ * Real.cos (β * Real.pi) - Real.pi * Real.sin (β * Real.pi)| /
            Real.sin (β * Real.pi)) ≤ 1 * ((|Real.log ξ| + Real.pi) / sMin) :=
        mul_le_mul h2fg_D ((div_le_div_of_nonneg_left (abs_nonneg _) hsMin hsin).trans
          (div_le_div_of_nonneg_right htrig2 hsMin.le))
          (div_nonneg (abs_nonneg _) (hsMin.le.trans hsin)) zero_le_one
      linarith [mul_le_mul_of_nonneg_left hfac hdens_nonneg]
    have hT4 : |derivPiece4 γ β lam t₀ ξ| ≤
        rescaledDensity γ β lam t₀ ξ * (2 * ((|Real.log ξ| + Real.pi) / sMin)) := by
      dsimp only [derivPiece4]
      have heq : (2 * g * lam * γ * ξ ^ β *
          (Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi))) / D =
          (2 * g * g / D) *
            ((Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)) /
              Real.sin (β * Real.pi)) := by
        have hsin_ne : Real.sin (β * Real.pi) ≠ 0 := (hsMin.trans_le hsin).ne'
        calc (2 * g * lam * γ * ξ ^ β *
              (Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi))) / D
            = (2 * g * (lam * γ * ξ ^ β * Real.sin (β * Real.pi)) / D) *
                ((Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)) /
                  Real.sin (β * Real.pi)) := by field_simp [hsin_ne]
          _ = (2 * g * g / D) *
                ((Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)) /
                  Real.sin (β * Real.pi)) := by dsimp only [g]; rw [← rescaledNum_def]
      rw [heq, abs_mul, abs_mul, abs_of_nonneg hdens_nonneg, abs_div, abs_of_pos hd_pos,
        abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hg_pos, abs_div,
        abs_of_pos (hsMin.trans_le hsin)]
      have hfac : (2 * g * g / D) *
          (|Real.log ξ * Real.sin (β * Real.pi) + Real.pi * Real.cos (β * Real.pi)| /
            Real.sin (β * Real.pi)) ≤ 2 * ((|Real.log ξ| + Real.pi) / sMin) :=
        mul_le_mul h2gg_D ((div_le_div_of_nonneg_left (abs_nonneg _) hsMin hsin).trans
          (div_le_div_of_nonneg_right htrig1 hsMin.le))
          (div_nonneg (abs_nonneg _) (hsMin.le.trans hsin)) zero_le_two
      exact mul_le_mul_of_nonneg_left hfac hdens_nonneg
    have hprod_bound : rescaledDensity γ β lam t₀ ξ *
        ((4 / sMin) * (|Real.log ξ| + Real.pi) +
          |Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1)) ≤
        K * (ξ ^ (α₀ - 1) + ξ + 1) := by
      have hlog_pi := abs_log_add_pi_le hξ_pos
      have hmin_log : min 1 (ξ ^ α₀) * (ξ⁻¹ + ξ + Real.pi) ≤
          (2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ + 1) := by
        have h1 : min 1 (ξ ^ α₀) * ξ⁻¹ ≤ ξ ^ (α₀ - 1) := by
          calc min 1 (ξ ^ α₀) * ξ⁻¹ ≤ ξ ^ α₀ * ξ⁻¹ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hξ_pos.le)
            _ = ξ ^ (α₀ - 1) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hξ_pos]; ring_nf
        have h2 : min 1 (ξ ^ α₀) * (ξ + Real.pi) ≤ (2 + Real.pi) * (ξ + 1) := by
          calc min 1 (ξ ^ α₀) * (ξ + Real.pi)
              ≤ 1 * (ξ + Real.pi) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
            _ ≤ (2 + Real.pi) * (ξ + 1) := by nlinarith [Real.pi_pos, hξ_pos]
        have hpi2 : 0 ≤ 2 + Real.pi := by linarith [Real.pi_pos]
        have h3 : 0 ≤ (2 + Real.pi) * ξ ^ (α₀ - 1) :=
          mul_nonneg hpi2 (Real.rpow_nonneg hξ_pos.le _)
        calc min 1 (ξ ^ α₀) * (ξ⁻¹ + ξ + Real.pi)
            = min 1 (ξ ^ α₀) * ξ⁻¹ + min 1 (ξ ^ α₀) * (ξ + Real.pi) := by ring
          _ ≤ ξ ^ (α₀ - 1) + (2 + Real.pi) * (ξ + 1) := add_le_add h1 h2
          _ ≤ (2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ + 1) := by
              have hle : ξ ^ (α₀ - 1) ≤ (2 + Real.pi) * ξ ^ (α₀ - 1) :=
                le_mul_of_one_le_left (Real.rpow_nonneg hξ_pos.le _) (by linarith [Real.pi_pos])
              linarith
      have hmin_lin : min 1 (ξ ^ α₀) * (ξ + 1) ≤ ξ ^ (α₀ - 1) + ξ + 1 := by
        have h1 : min 1 (ξ ^ α₀) * (ξ + 1) ≤ 1 * (ξ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        have h0 : 0 ≤ ξ ^ (α₀ - 1) := Real.rpow_nonneg hξ_pos.le _
        linarith
      have hS1 : rescaledDensity γ β lam t₀ ξ * ((4 / sMin) * (|Real.log ξ| + Real.pi)) ≤
          Bmax * ((4 / sMin) * (2 + Real.pi)) * (ξ ^ (α₀ - 1) + ξ + 1) := by
        calc rescaledDensity γ β lam t₀ ξ * ((4 / sMin) * (|Real.log ξ| + Real.pi))
            ≤ (Bmax * min 1 (ξ ^ α₀)) * ((4 / sMin) * (ξ⁻¹ + ξ + Real.pi)) :=
              mul_le_mul hdens_le_rpow
                (mul_le_mul_of_nonneg_left hlog_pi (by positivity)) (by positivity) (by positivity)
          _ = Bmax * (4 / sMin) * (min 1 (ξ ^ α₀) * (ξ⁻¹ + ξ + Real.pi)) := by ring
          _ ≤ Bmax * (4 / sMin) * ((2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ + 1)) :=
              mul_le_mul_of_nonneg_left hmin_log (by positivity)
          _ = Bmax * ((4 / sMin) * (2 + Real.pi)) * (ξ ^ (α₀ - 1) + ξ + 1) := by ring
      have hS2 : rescaledDensity γ β lam t₀ ξ *
            (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1)) ≤
          Bmax * (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh)) *
            (ξ ^ (α₀ - 1) + ξ + 1) := by
        calc rescaledDensity γ β lam t₀ ξ *
              (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1))
            ≤ (Bmax * min 1 (ξ ^ α₀)) *
                (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1)) :=
              mul_le_mul_of_nonneg_right hdens_le_rpow (by positivity)
          _ = Bmax * (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh)) *
                (min 1 (ξ ^ α₀) * (ξ + 1)) := by ring
          _ ≤ Bmax * (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh)) *
                (ξ ^ (α₀ - 1) + ξ + 1) :=
              mul_le_mul_of_nonneg_left hmin_lin (by positivity)
      calc rescaledDensity γ β lam t₀ ξ *
            ((4 / sMin) * (|Real.log ξ| + Real.pi) +
              |Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1))
          = rescaledDensity γ β lam t₀ ξ * ((4 / sMin) * (|Real.log ξ| + Real.pi)) +
              rescaledDensity γ β lam t₀ ξ *
                (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1)) := by ring
        _ ≤ Bmax * ((4 / sMin) * (2 + Real.pi)) * (ξ ^ (α₀ - 1) + ξ + 1) +
              Bmax * (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh)) *
                (ξ ^ (α₀ - 1) + ξ + 1) := add_le_add hS1 hS2
        _ = K * (ξ ^ (α₀ - 1) + ξ + 1) := by dsimp only [K]; ring
    calc Real.exp (-ξ) * (|derivPiece1 γ β lam t₀ ξ| + |derivPiece2 γ β lam t₀ ξ| +
          |derivPiece3 γ β lam t₀ ξ| + |derivPiece4 γ β lam t₀ ξ|)
        ≤ Real.exp (-ξ) * (rescaledDensity γ β lam t₀ ξ *
            ((4 / sMin) * (|Real.log ξ| + Real.pi) +
              |Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hsum :
              rescaledDensity γ β lam t₀ ξ * ((|Real.log ξ| + Real.pi) / sMin) +
              rescaledDensity γ β lam t₀ ξ *
                (|Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1)) +
              rescaledDensity γ β lam t₀ ξ * ((|Real.log ξ| + Real.pi) / sMin) +
              rescaledDensity γ β lam t₀ ξ * (2 * ((|Real.log ξ| + Real.pi) / sMin)) =
              rescaledDensity γ β lam t₀ ξ *
                ((4 / sMin) * (|Real.log ξ| + Real.pi) +
                  |Real.log t₀| * 2 * Dinv * (tSubHigh + lam * tHigh) * (ξ + 1)) := by ring
          linarith
      _ ≤ Real.exp (-ξ) * (K * (ξ ^ (α₀ - 1) + ξ + 1)) :=
          mul_le_mul_of_nonneg_left hprod_bound (Real.exp_pos _).le
      _ = K * (Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ + 1)) := by ring

lemma integrableOn_derivPieces {γ α lam t₀ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht₀ : 0 < t₀) :
    IntegrableOn (fun ξ ↦ Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ) (Set.Ioi 0) ∧
    IntegrableOn (fun ξ ↦ Real.exp (-ξ) * derivPiece2 γ α lam t₀ ξ) (Set.Ioi 0) ∧
    IntegrableOn (fun ξ ↦ Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ) (Set.Ioi 0) ∧
    IntegrableOn (fun ξ ↦ Real.exp (-ξ) * derivPiece4 γ α lam t₀ ξ) (Set.Ioi 0) := by
  obtain ⟨bound, hbound_int, hbound⟩ :=
    exists_dominator_derivPieces hγ hα.1 hα.2 le_rfl hlam ht₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hbound_int.mono' ?_ ?_
    · exact ((Real.measurable_exp.comp measurable_neg).mul
        measurable_derivPiece1).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have h := hbound α ⟨le_rfl, le_rfl⟩ ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-ξ))]
      nlinarith [abs_nonneg (derivPiece2 γ α lam t₀ ξ), abs_nonneg (derivPiece3 γ α lam t₀ ξ),
        abs_nonneg (derivPiece4 γ α lam t₀ ξ), Real.exp_pos (-ξ)]
  · refine hbound_int.mono' ?_ ?_
    · exact ((Real.measurable_exp.comp measurable_neg).mul
        measurable_derivPiece2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have h := hbound α ⟨le_rfl, le_rfl⟩ ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-ξ))]
      nlinarith [abs_nonneg (derivPiece1 γ α lam t₀ ξ), abs_nonneg (derivPiece3 γ α lam t₀ ξ),
        abs_nonneg (derivPiece4 γ α lam t₀ ξ), Real.exp_pos (-ξ)]
  · refine hbound_int.mono' ?_ ?_
    · exact ((Real.measurable_exp.comp measurable_neg).mul
        measurable_derivPiece3).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have h := hbound α ⟨le_rfl, le_rfl⟩ ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-ξ))]
      nlinarith [abs_nonneg (derivPiece1 γ α lam t₀ ξ), abs_nonneg (derivPiece2 γ α lam t₀ ξ),
        abs_nonneg (derivPiece4 γ α lam t₀ ξ), Real.exp_pos (-ξ)]
  · refine hbound_int.mono' ?_ ?_
    · exact ((Real.measurable_exp.comp measurable_neg).mul
        measurable_derivPiece4).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have h := hbound α ⟨le_rfl, le_rfl⟩ ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-ξ))]
      nlinarith [abs_nonneg (derivPiece1 γ α lam t₀ ξ), abs_nonneg (derivPiece2 γ α lam t₀ ξ),
        abs_nonneg (derivPiece3 γ α lam t₀ ξ), Real.exp_pos (-ξ)]

/-- **Parameter derivative formula:** for $\gamma > 0$, $\alpha \in (0, 1)$,
$\lambda > 0$, and $t_0 > 0$, the mode propagator $\beta \mapsto B_\beta(\lambda, t_0)$ is
differentiable at $\alpha$ with derivative $\sum_{k=1}^5 I_k(\gamma, \alpha, \lambda, t_0)$. -/
theorem hasDerivAt_propagator_alpha {γ α lam t₀ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht₀ : 0 < t₀) :
    HasDerivAt (fun β ↦ propagator γ β lam t₀)
      (derivTerm1 γ α lam t₀ + derivTerm2 γ α lam t₀ + derivTerm3 γ α lam t₀ +
        derivTerm4 γ α lam t₀ + derivTerm5 γ α lam t₀) α := by
  let α₀ : ℝ := α / 2
  let α₁ : ℝ := (α + 1) / 2
  have hα₀ : 0 < α₀ := half_pos hα.1
  have hα₁ : α₁ < 1 := by dsimp [α₁]; linarith [hα.2]
  have hα₀₁ : α₀ ≤ α₁ := by dsimp [α₀, α₁]; linarith [hα.1, hα.2]
  obtain ⟨bound, hbound_int, hbound⟩ :=
    exists_dominator_derivPieces hγ hα₀ hα₁ hα₀₁ hlam ht₀
  have h_nhds : Set.Icc α₀ α₁ ∈ 𝓝 α :=
    Icc_mem_nhds (by dsimp [α₀]; linarith [hα.1]) (by dsimp [α₁]; linarith [hα.2])
  have hint_deriv : HasDerivAt
      (fun β ↦ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ β lam t₀ ξ)
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensityDeriv γ α lam t₀ ξ) α := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
      (F := fun β ξ ↦ Real.exp (-ξ) * rescaledDensity γ β lam t₀ ξ)
      (F' := fun β ξ ↦ Real.exp (-ξ) * rescaledDensityDeriv γ β lam t₀ ξ)
      h_nhds ?_ (integrableOn_exp_neg_mul_rescaledDensity hγ hα hlam ht₀) ?_ ?_
      hbound_int ?_).2
    · filter_upwards [h_nhds] with β hβ
      have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hβ.1, hβ.2.trans_lt hα₁⟩
      exact (integrableOn_exp_neg_mul_rescaledDensity hγ hβ_Ioo hlam ht₀).aestronglyMeasurable
    · exact ((Real.measurable_exp.comp measurable_neg).mul
        (((measurable_derivPiece1.sub measurable_derivPiece2).sub
          measurable_derivPiece3).sub measurable_derivPiece4)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ β hβ
      have h := hbound β hβ ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-ξ))]
      refine le_trans ?_ h
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      dsimp only [rescaledDensityDeriv]
      calc |derivPiece1 γ β lam t₀ ξ - derivPiece2 γ β lam t₀ ξ -
              derivPiece3 γ β lam t₀ ξ - derivPiece4 γ β lam t₀ ξ|
          ≤ |_ - _ - _| + |_| := abs_sub _ _
        _ ≤ |_ - _| + |_| + |_| := by gcongr; exact abs_sub _ _
        _ ≤ |_| + |_| + |_| + |_| := by gcongr; exact abs_sub _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ β hβ
      have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hβ.1, hβ.2.trans_lt hα₁⟩
      exact (hasDerivAt_rescaledDensity hγ hβ_Ioo hlam ht₀ (Set.mem_Ioi.mp hξ)).const_mul _
  have htpow : HasDerivAt (fun β ↦ t₀ ^ (β - 1)) (t₀ ^ (α - 1) * Real.log t₀) α := by
    simpa [mul_comm] using ((hasDerivAt_id α).sub_const 1).const_rpow ht₀
  have hprod := htpow.mul hint_deriv
  have heq_fn : (fun β ↦ propagator γ β lam t₀) =ᶠ[𝓝 α]
      (fun β ↦ t₀ ^ (β - 1) *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ β lam t₀ ξ) := by
    filter_upwards [h_nhds] with β hβ
    have hβ_Ioo : β ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hβ.1, hβ.2.trans_lt hα₁⟩
    exact propagator_eq_rpow_mul_integral hγ hβ_Ioo hlam ht₀
  obtain ⟨hp1, hp2, hp3, hp4⟩ := integrableOn_derivPieces hγ hα hlam ht₀
  have hsplit_int :
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensityDeriv γ α lam t₀ ξ) =
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ) -
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece2 γ α lam t₀ ξ) -
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ) -
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece4 γ α lam t₀ ξ) := by
    have heq_integrand :
        (fun ξ ↦ Real.exp (-ξ) * rescaledDensityDeriv γ α lam t₀ ξ) =
        (fun ξ ↦ ((Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ -
            Real.exp (-ξ) * derivPiece2 γ α lam t₀ ξ) -
          Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ) -
          Real.exp (-ξ) * derivPiece4 γ α lam t₀ ξ) := by
      ext ξ; dsimp only [rescaledDensityDeriv]; ring
    have hs1 := integral_sub ((hp1.sub hp2).sub hp3) hp4
    have hs2 := integral_sub (hp1.sub hp2) hp3
    have hs3 := integral_sub hp1 hp2
    simp only [Pi.sub_apply] at hs1 hs2 hs3
    rw [heq_integrand, hs1, hs2, hs3]
  have hpull1 :
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ) =
      (γ / Real.pi) *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) *
          ((lam * ξ ^ α *
              (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := by
    rw [← integral_const_mul]
    congr 1; ext ξ; dsimp only [derivPiece1]; ring
  have hpull2 :
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece2 γ α lam t₀ ξ) =
      Real.log t₀ *
        ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
          ((2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)) /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) := by
    rw [← integral_const_mul]
    congr 1; ext ξ; dsimp only [derivPiece2]; ring
  refine (hprod.congr_of_eventuallyEq heq_fn).congr_deriv ?_
  dsimp only [derivTerm1, derivTerm2, derivTerm3, derivTerm4, derivTerm5]
  rw [hsplit_int, hpull1, hpull2]
  dsimp only [derivPiece3, derivPiece4]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring

/-- For $\gamma > 0$, $\lambda > 0$, and $t_0 > 0$, the map $\alpha \mapsto B_\alpha(\lambda, t_0)$
is differentiable on $(0, 1)$. -/
theorem differentiableOn_propagator_alpha {γ lam t₀ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ht₀ : 0 < t₀) :
    DifferentiableOn ℝ (fun α ↦ propagator γ α lam t₀) (Set.Ioo 0 1) :=
  fun _ hα ↦ (hasDerivAt_propagator_alpha hγ hα hlam ht₀).differentiableAt.differentiableWithinAt

/-- For $\gamma > 0$, $\lambda > 0$, and $t_0 > 0$, the map $\alpha \mapsto B_\alpha(\lambda, t_0)$
is continuous on $(0, 1)$. -/
theorem continuousOn_propagator_alpha {γ lam t₀ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ht₀ : 0 < t₀) :
    ContinuousOn (fun α ↦ propagator γ α lam t₀) (Set.Ioo 0 1) :=
  (differentiableOn_propagator_alpha hγ hlam ht₀).continuousOn

end Papers.arxiv_2303_10669
