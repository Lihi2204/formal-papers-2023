/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W. Hager, "Extension of Switch
   Point Algorithm to Boundary-Value Problems", arXiv:2307.09722 (v1),
   https://arxiv.org/abs/2307.09722, DOI: https://doi.org/10.1007/s10589-023-00530-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09722.Basic

import PaperLib.Analysis.Calculus.ContractionRoot
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Stability with Respect to Terminal Constraint

Formalization of Section 3 of William W. Hager,
*Extension of Switch Point Algorithm to Boundary-Value Problems* (`arXiv:2307.09722v1`):

1. **Two-mode cut-off tube flow and perturbed IVP**: `twoModeTubeFlow` and
   `perturbedIVPSol`, with trapping inside `ball (x t) ρ'`, coincidence with `x` at `θ = 0`,
   the sharp exponential state-sensitivity bound `‖y_θ(t) - x(t)‖ ≤ exp (β * t) * ‖θ‖`
   (repairing `L` to `β` from `\label{beta}`), and the quadratic linearized Taylor remainder
   `‖y_θ(t) - x(t) - Φ(t)(θ)‖ ≤ C * ‖θ‖ ^ 2`.
2. **Fréchet differentiability and Lipschitz variational derivative of the shooting map**:
   `twoModeVariationalOp`, `hasFDerivAt_twoModeTubeFlow_terminal`,
   `norm_twoModeVariationalOp_sub_le`, `shootingMap`, `shootingDeriv`,
   `hasFDerivWithinAt_shootingMap`, and `norm_shootingDeriv_sub_zero_le`.
3. **Terminal-constraint stability (Lemma 1)**: `lemma_ic_stability`,
   establishing existence of solutions `x^π` to the perturbed terminal BVP for `π`
   near `0` with `‖x^π_J(0) - x_J(0)‖ ≤ c * ‖π‖` where `c` approaches `γ = ‖Φ_{EJ}(T)⁻¹‖` as
   `‖π‖ → 0`.
4. **Counterexample to the literal `e^{Lt}` rate**:
   `erratum_exponential_rate_L_counterexample`.

## Main declarations

* `Papers.arxiv_2307_09722.twoModeTubeFlow`, `Papers.arxiv_2307_09722.twoModeTubeFlow_def`,
  `Papers.arxiv_2307_09722.twoModeTubeFlow_zero`,
  `Papers.arxiv_2307_09722.twoModeTubeFlow_eq_self`,
  `Papers.arxiv_2307_09722.twoModeTubeFlow_mem_ball_and_bound`,
  `Papers.arxiv_2307_09722.norm_twoModeTubeFlow_sub_le`,
  `Papers.arxiv_2307_09722.twoModeTubeFlow_ac_ae_deriv`.
* `Papers.arxiv_2307_09722.perturbedIVPSol`, `Papers.arxiv_2307_09722.perturbedIVPSol_def`,
  `Papers.arxiv_2307_09722.perturbedIVPSol_zero`,
  `Papers.arxiv_2307_09722.perturbedIVPSol_init_proj`,
  `Papers.arxiv_2307_09722.perturbedIVPSol_init_compl`,
  `Papers.arxiv_2307_09722.norm_perturbedIVPSol_sub_le`,
  `Papers.arxiv_2307_09722.norm_perturbedIVPSol_sub_linearized_le`.
* `Papers.arxiv_2307_09722.twoModeVariationalOp`,
  `Papers.arxiv_2307_09722.twoModeVariationalOp_def`,
  `Papers.arxiv_2307_09722.twoModeVariationalOp_self`,
  `Papers.arxiv_2307_09722.norm_twoModeVariationalOp_sub_le`,
  `Papers.arxiv_2307_09722.hasFDerivAt_twoModeTubeFlow_terminal`,
  `Papers.arxiv_2307_09722.shootingMap`, `Papers.arxiv_2307_09722.shootingMap_def`,
  `Papers.arxiv_2307_09722.shootingDeriv`, `Papers.arxiv_2307_09722.shootingDeriv_def`,
  `Papers.arxiv_2307_09722.hasFDerivWithinAt_shootingMap`,
  `Papers.arxiv_2307_09722.norm_shootingDeriv_sub_zero_le`.
* `Papers.arxiv_2307_09722.lemma_ic_stability`.
* `Papers.arxiv_2307_09722.erratum_exponential_rate_L_counterexample`.

## Source correspondence

* `main.tex`, Section `\label{SBC}`:
  * `\label{IVP}`, `\label{yx}` (line 451), `\label{beta}`:
    `Papers.arxiv_2307_09722.perturbedIVPSol`,
    `Papers.arxiv_2307_09722.norm_perturbedIVPSol_sub_le`,
    `Papers.arxiv_2307_09722.erratum_exponential_rate_L_counterexample`.
  * `\label{LDE}`, `\label{deltabound}`:
    `Papers.arxiv_2307_09722.norm_perturbedIVPSol_sub_linearized_le`,
    `Papers.arxiv_2307_09722.hasFDerivWithinAt_shootingMap`,
    `Papers.arxiv_2307_09722.norm_shootingDeriv_sub_zero_le`.
  * Lemma 1:
    `Papers.arxiv_2307_09722.lemma_ic_stability`.

## Formalization Notes

* In `\label{yx}` (line 451 of `main.tex`), the exponential bound writes `e^{Lt} ‖θ‖`, where `L` is
  the spatial Lipschitz constant of `∇_x F_j` from `Dynamics Smoothness` rather than the operator
  norm bound `β` on `∇_x F` from `\label{beta}`. `norm_perturbedIVPSol_sub_le` establishes the
  corrected bound `exp (β * t) * ‖θ‖`, and `erratum_exponential_rate_L_counterexample` refutes the
  literal `e^{Lt} ‖θ‖` bound when `L = 0`.

-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Operator-norm exponential bound on `ODE.variationalPropagator` over `[a, b]`. -/
theorem norm_variationalPropagator_le [CompleteSpace V] {F : V → ℝ → V} {γ : ℝ → V}
    {a b β t s : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn (fun τ ↦ modeJacobian F (γ τ) τ) (Icc a b))
    (hβ : ∀ τ ∈ Icc a b, ‖modeJacobian F (γ τ) τ‖ ≤ β) :
    ‖ODE.variationalPropagator (fun τ χ ↦ F χ τ) γ a b hab t s‖ ≤ Real.exp (β * |t - s|) := by
  let M : ℝ → V →L[ℝ] V := fun τ ↦ modeJacobian F (γ τ) τ
  have hM_ext := TauCeti.continuous_extendIcc_of_continuousOn hab hM
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) τ s)
    (f' := fun τ ↦ TauCeti.extendIcc a b hab M τ *
      TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) τ s)
    (a := min t s) (b := max t s) (t₀ := s) (δ := 1) (K := β) (ε := 0)
    ⟨min_le_right _ _, le_max_right _ _⟩
    ((TauCeti.continuous_linearPropagator hM_ext).comp
      (continuous_id.prodMk continuous_const)).continuousOn
    (fun τ _ ↦ TauCeti.hasDerivAt_linearPropagator_left hM_ext τ s)
    (by rw [TauCeti.linearPropagator_self hM_ext s]; exact ContinuousLinearMap.norm_id_le)
    (fun τ _ ↦ by
      rw [add_zero, TauCeti.extendIcc_apply]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hβ _ (Set.projIcc a b hab τ).2) (norm_nonneg _)))
    t ⟨min_le_left _ _, le_max_left _ _⟩
  have hgen : ODE.variationalGenerator (fun τ χ ↦ F χ τ) γ a b hab =
      TauCeti.extendIcc a b hab M := rfl
  rw [ODE.variationalPropagator_def, hgen]
  simpa only [gronwallBound_ε0, one_mul] using hgr

/-- Norm bound `‖modeJacobian F (γ t) t‖ ≤ β` on `[a, b]` along any curve `γ` remaining inside
`closedBall (x t) ρ'`. -/
theorem isTubeSmooth_norm_modeJacobian_le {F : V → ℝ → V} {x γ : ℝ → V} {a b ρ' β : ℝ}
    (hβ : ∀ p ∈ ODE.tubeSet x a b ρ', ‖fderiv ℝ (fun y ↦ F y p.1) p.2‖ ≤ β)
    (hγ_mem : ∀ t ∈ Icc a b, γ t ∈ closedBall (x t) ρ') :
    ∀ t ∈ Icc a b, ‖modeJacobian F (γ t) t‖ ≤ β := fun t ht ↦
  hβ (t, γ t) ⟨ht, hγ_mem t ht⟩

/-- Continuity of `t ↦ modeJacobian F (γ t) t` on `[a, b]` along a continuous curve `γ` inside
`closedBall (x t) ρ'` (`ρ' < ρ`). -/
theorem isTubeSmooth_continuousOn_modeJacobian {F : V → ℝ → V} {x γ : ℝ → V} {a b ρ ρ' : ℝ}
    {L : ℝ≥0} (h : ODE.IsTubeSmooth (fun τ χ ↦ F χ τ) x a b ρ L)
    (hρ' : ρ' < ρ) (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_mem : ∀ t ∈ Icc a b, γ t ∈ closedBall (x t) ρ') :
    ContinuousOn (fun t ↦ modeJacobian F (γ t) t) (Icc a b) :=
  (h.continuousOn_tubeSpatialDeriv_of_lt hρ').1.comp
    (continuousOn_id.prodMk hγ_cont) fun t ht ↦ ⟨ht, hγ_mem t ht⟩

/-- Lipschitz comparison for `modeJacobian F` between two curves in `ball (x t) ρ`. -/
theorem isTubeSmooth_norm_modeJacobian_sub_le {F : V → ℝ → V} {x γ₁ γ₂ : ℝ → V} {a b ρ : ℝ}
    {L : ℝ≥0} (h : ODE.IsTubeSmooth (fun τ χ ↦ F χ τ) x a b ρ L) {t : ℝ} (ht : t ∈ Icc a b)
    (hγ₁ : γ₁ t ∈ ball (x t) ρ) (hγ₂ : γ₂ t ∈ ball (x t) ρ) :
    ‖modeJacobian F (γ₁ t) t - modeJacobian F (γ₂ t) t‖ ≤ (L : ℝ) * ‖γ₁ t - γ₂ t‖ := by
  have h1 := ODE.tubeSpatialDeriv_eq_fderiv_of_mem_ball (F := fun τ χ ↦ F χ τ) hγ₁
  have h2 := ODE.tubeSpatialDeriv_eq_fderiv_of_mem_ball (F := fun τ χ ↦ F χ τ) hγ₂
  have hlip := (h.lipschitzOnWith_tubeSpatialDeriv ht).dist_le_mul
    (γ₁ t) (ball_subset_closedBall hγ₁) (γ₂ t) (ball_subset_closedBall hγ₂)
  rw [h1, h2, dist_eq_norm, dist_eq_norm] at hlip
  exact hlip

end Helpers

/-! ### 1. Two-Mode Tube Flow and Perturbed Initial-Value Problem -/

section TwoModeTubeFlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two-mode glued cut-off tube flow on `[0, T]` switching at `s` from `F₀` to `F₁`, anchored at
initial state `ξ` at time `0`. -/
noncomputable def twoModeTubeFlow (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ)
    (ξ : V) (t : ℝ) : V :=
  if t ≤ s then
    ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ t
  else
    ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s
      (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s) t

/-- Defining formula for `Papers.arxiv_2307_09722.twoModeTubeFlow`. -/
theorem twoModeTubeFlow_def (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ) (ξ : V) (t : ℝ) :
    twoModeTubeFlow F₀ F₁ x s T ρ' ξ t =
      if t ≤ s then
        ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ t
      else
        ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s
          (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s) t := rfl

/-- Initial condition `twoModeTubeFlow F₀ F₁ x s T ρ' ξ 0 = ξ` when `0 ≤ s`. -/
@[simp, grind =]
theorem twoModeTubeFlow_zero (F₀ F₁ : V → ℝ → V) (x : ℝ → V) {s : ℝ} (hs₀ : 0 ≤ s)
    (T ρ' : ℝ) (ξ : V) :
    twoModeTubeFlow F₀ F₁ x s T ρ' ξ 0 = ξ := by
  rw [twoModeTubeFlow_def, ite_eq_left hs₀]
  exact ODE.tubeFlow_init (fun τ χ ↦ F₀ χ τ) x ⟨le_rfl, hs₀⟩ ξ

/-- Agreement of `twoModeTubeFlow` on `[0, s]` with the left-mode `ODE.tubeFlow`. -/
theorem twoModeTubeFlow_eq_left (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ) (ξ : V)
    {t : ℝ} (ht : t ≤ s) :
    twoModeTubeFlow F₀ F₁ x s T ρ' ξ t =
      ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ t := by
  rw [twoModeTubeFlow_def, ite_eq_left ht]

/-- Agreement of `twoModeTubeFlow` at `t = s` with the left-mode `ODE.tubeFlow`. -/
theorem twoModeTubeFlow_at_switch (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ) (ξ : V) :
    twoModeTubeFlow F₀ F₁ x s T ρ' ξ s =
      ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s :=
  twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ le_rfl

/-- Agreement of `twoModeTubeFlow` on `[s, T]` with the right-mode `ODE.tubeFlow` started at
`twoModeTubeFlow F₀ F₁ x s T ρ' ξ s`. -/
theorem twoModeTubeFlow_eq_right (F₀ F₁ : V → ℝ → V) (x : ℝ → V) {s T : ℝ} (hsT : s ≤ T)
    (ρ' : ℝ) (ξ : V) {t : ℝ} (ht : s ≤ t) :
    twoModeTubeFlow F₀ F₁ x s T ρ' ξ t =
      ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s
        (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s) t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [twoModeTubeFlow_at_switch, ODE.tubeFlow_init (fun τ χ ↦ F₁ χ τ) x ⟨le_rfl, hsT⟩]
  · rw [twoModeTubeFlow_def, ite_eq_right (not_le_of_gt hlt)]

section TwoModeProps

variable [CompleteSpace V] {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ ρ' β : ℝ} {L : ℝ≥0}

/-- Continuity of `twoModeTubeFlow F₀ F₁ x s T ρ' ξ` on `[0, T]` when `F₀` is tube-smooth on
`[0, s]` and `F₁` is tube-smooth on `[s, T]`. -/
theorem continuousOn_twoModeTubeFlow (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    (ξ : V) :
    ContinuousOn (twoModeTubeFlow F₀ F₁ x s T ρ' ξ) (Icc 0 T) := by
  have hc₀ := ODE.continuousOn_tubeFlow h₀ hρ'₀ hρ' hβ₀ ⟨le_rfl, hs.1.le⟩ ξ
  have hc₁ := ODE.continuousOn_tubeFlow h₁ hρ'₀ hρ' hβ₁ ⟨le_rfl, hs.2.le⟩
    (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s)
  have heq₀ : EqOn (twoModeTubeFlow F₀ F₁ x s T ρ' ξ)
      (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ) (Icc 0 s) := fun _ ht ↦
    twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ ht.2
  have heq₁ : EqOn (twoModeTubeFlow F₀ F₁ x s T ρ' ξ)
      (ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s
        (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s)) (Icc s T) := fun _ ht ↦
    twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ ht.1
  rw [← Icc_union_Icc_eq_Icc hs.1.le hs.2.le]
  exact (hc₀.congr heq₀).union_of_isClosed (hc₁.congr heq₁) isClosed_Icc isClosed_Icc

/-- Trapping inside `ball (x t) ρ'`, interior ODE solutions on `(0, s)` and `(s, T)`, and sharp
`β`-rate sensitivity `‖twoModeTubeFlow ... ξ t - x t‖ ≤ exp (β * t) * ‖ξ - x 0‖` whenever
`‖ξ - x 0‖ * exp (2 * β * T) < ρ'`. -/
theorem twoModeTubeFlow_mem_ball_and_bound
    (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hx₀ : ∀ t ∈ Ioo 0 s, HasDerivAt x (F₀ (x t) t) t)
    (hx₁ : ∀ t ∈ Ioo s T, HasDerivAt x (F₁ (x t) t) t)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    {ξ : V} (hξ : ‖ξ - x 0‖ * Real.exp (2 * β * T) < ρ') :
    (∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ t ∈ ball (x t) ρ') ∧
    (∀ t ∈ Icc 0 T, ‖twoModeTubeFlow F₀ F₁ x s T ρ' ξ t - x t‖ ≤
      Real.exp (β * t) * ‖ξ - x 0‖) ∧
    (∀ t ∈ Ioo 0 s, HasDerivAt (twoModeTubeFlow F₀ F₁ x s T ρ' ξ)
      (F₀ (twoModeTubeFlow F₀ F₁ x s T ρ' ξ t) t) t) ∧
    (∀ t ∈ Ioo s T, HasDerivAt (twoModeTubeFlow F₀ F₁ x s T ρ' ξ)
      (F₁ (twoModeTubeFlow F₀ F₁ x s T ρ' ξ t) t) t) := by
  have hξ₀ : ‖ξ - x 0‖ * Real.exp (2 * β * (s - 0)) < ρ' := by
    refine lt_of_le_of_lt ?_ hξ
    gcongr
    linarith [hs.2]
  obtain ⟨hball₀, hderiv₀⟩ := ODE.tubeFlow_mem_ball_of_isTubeSmooth
    h₀ hρ'₀ hρ' hβ₀ hx₀ ⟨le_rfl, hs.1.le⟩ hξ₀
  have hx₀_ball : ∀ t ∈ Icc 0 s,
      ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 (x 0) t ∈ ball (x t) ρ' :=
    (ODE.tubeFlow_mem_ball_of_isTubeSmooth h₀ hρ'₀ hρ' hβ₀ hx₀ ⟨le_rfl, hs.1.le⟩
      (by simpa using hρ'₀)).1
  have hx_eq₀ : EqOn x (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 (x 0)) (Icc 0 s) :=
    ODE.eqOn_tubeFlow_of_hasDerivAt h₀ hρ'₀ hρ' ⟨le_rfl, hs.1.le⟩
      h₀.continuousOn_center rfl hx₀ hx₀_ball
  have hbound₀ : ∀ t ∈ Icc 0 s,
      ‖ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ t - x t‖ ≤
        Real.exp (β * t) * ‖ξ - x 0‖ := fun t ht ↦ by
    have hs_exp := ODE.norm_tubeFlow_sub_le_exp h₀ hρ'₀ hρ' hβ₀ ⟨le_rfl, hs.1.le⟩
      (fun τ hτ ↦ ball_subset_closedBall (hx₀_ball τ hτ))
      (fun τ hτ ↦ ball_subset_closedBall (hball₀ τ hτ)) t ht
    rw [← hx_eq₀ ht, sub_zero, abs_of_nonneg ht.1] at hs_exp
    exact hs_exp.trans_eq (mul_comm _ _)
  have hs_bound := hbound₀ s ⟨hs.1.le, le_rfl⟩
  have hξ₁ : ‖ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s - x s‖ *
      Real.exp (2 * β * (T - s)) < ρ' := by
    have hmul : ‖ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s - x s‖ *
        Real.exp (2 * β * (T - s)) ≤
        (Real.exp (β * s) * ‖ξ - x 0‖) * Real.exp (2 * β * (T - s)) :=
      mul_le_mul_of_nonneg_right hs_bound (Real.exp_pos _).le
    have hexp : Real.exp (β * s) * Real.exp (2 * β * (T - s)) ≤ Real.exp (2 * β * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
    calc _ ≤ (Real.exp (β * s) * ‖ξ - x 0‖) * Real.exp (2 * β * (T - s)) := hmul
      _ = ‖ξ - x 0‖ * (Real.exp (β * s) * Real.exp (2 * β * (T - s))) := by ring
      _ ≤ ‖ξ - x 0‖ * Real.exp (2 * β * T) := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ < ρ' := hξ
  obtain ⟨hball₁, hderiv₁⟩ := ODE.tubeFlow_mem_ball_of_isTubeSmooth
    h₁ hρ'₀ hρ' hβ₁ hx₁ ⟨le_rfl, hs.2.le⟩ hξ₁
  have hx₁_ball : ∀ t ∈ Icc s T,
      ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s (x s) t ∈ ball (x t) ρ' :=
    (ODE.tubeFlow_mem_ball_of_isTubeSmooth h₁ hρ'₀ hρ' hβ₁ hx₁ ⟨le_rfl, hs.2.le⟩
      (by simpa using hρ'₀)).1
  have hx_eq₁ : EqOn x (ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s (x s)) (Icc s T) :=
    ODE.eqOn_tubeFlow_of_hasDerivAt h₁ hρ'₀ hρ' ⟨le_rfl, hs.2.le⟩
      h₁.continuousOn_center rfl hx₁ hx₁_ball
  have hbound₁ : ∀ t ∈ Icc s T,
      ‖ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s
          (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s) t - x t‖ ≤
        Real.exp (β * t) * ‖ξ - x 0‖ := fun t ht ↦ by
    have hs_exp := ODE.norm_tubeFlow_sub_le_exp h₁ hρ'₀ hρ' hβ₁ ⟨le_rfl, hs.2.le⟩
      (fun τ hτ ↦ ball_subset_closedBall (hx₁_ball τ hτ))
      (fun τ hτ ↦ ball_subset_closedBall (hball₁ τ hτ)) t ht
    rw [← hx_eq₁ ht, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hs_exp
    calc _ ≤ ‖ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s - x s‖ *
          Real.exp (β * (t - s)) := hs_exp
      _ ≤ (Real.exp (β * s) * ‖ξ - x 0‖) * Real.exp (β * (t - s)) :=
          mul_le_mul_of_nonneg_right hs_bound (Real.exp_pos _).le
      _ = (Real.exp (β * s) * Real.exp (β * (t - s))) * ‖ξ - x 0‖ := by ring
      _ = Real.exp (β * t) * ‖ξ - x 0‖ := by rw [← Real.exp_add]; congr 2; ring
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases le_or_gt t s with hts | hst
    · rw [twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ hts]
      exact hball₀ t ⟨ht.1, hts⟩
    · rw [twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ hst.le]
      exact hball₁ t ⟨hst.le, ht.2⟩
  · rcases le_or_gt t s with hts | hst
    · rw [twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ hts]
      exact hbound₀ t ⟨ht.1, hts⟩
    · rw [twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ hst.le]
      exact hbound₁ t ⟨hst.le, ht.2⟩
  · refine ((hderiv₀ t ht).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds ht.2] with τ hτ
      exact twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ hτ.le
    · rw [twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ ht.2.le]
  · refine ((hderiv₁ t ht).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht.1] with τ hτ
      exact twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ hτ.le
    · rw [twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ ht.1.le]

/-- Coincidence `twoModeTubeFlow F₀ F₁ x s T ρ' (x 0) t = x t` on `[0, T]` when `x` solves the
nominal switched ODE. -/
theorem twoModeTubeFlow_eq_self (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hx₀ : ∀ t ∈ Ioo 0 s, HasDerivAt x (F₀ (x t) t) t)
    (hx₁ : ∀ t ∈ Ioo s T, HasDerivAt x (F₁ (x t) t) t)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) :
    EqOn (twoModeTubeFlow F₀ F₁ x s T ρ' (x 0)) x (Icc 0 T) := by
  have hx₀_ball : ∀ t ∈ Icc 0 s,
      ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 (x 0) t ∈ ball (x t) ρ' := by
    obtain ⟨β₀, _, hβ₀⟩ := h₀.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
    exact (ODE.tubeFlow_mem_ball_of_isTubeSmooth h₀ hρ'₀ hρ' hβ₀ hx₀ ⟨le_rfl, hs.1.le⟩
      (by simpa using hρ'₀)).1
  have hx_eq₀ : EqOn x (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 (x 0)) (Icc 0 s) :=
    ODE.eqOn_tubeFlow_of_hasDerivAt h₀ hρ'₀ hρ' ⟨le_rfl, hs.1.le⟩
      h₀.continuousOn_center rfl hx₀ hx₀_ball
  have hx₁_ball : ∀ t ∈ Icc s T,
      ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s (x s) t ∈ ball (x t) ρ' := by
    obtain ⟨β₁, _, hβ₁⟩ := h₁.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
    exact (ODE.tubeFlow_mem_ball_of_isTubeSmooth h₁ hρ'₀ hρ' hβ₁ hx₁ ⟨le_rfl, hs.2.le⟩
      (by simpa using hρ'₀)).1
  have hx_eq₁ : EqOn x (ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s (x s)) (Icc s T) :=
    ODE.eqOn_tubeFlow_of_hasDerivAt h₁ hρ'₀ hρ' ⟨le_rfl, hs.2.le⟩
      h₁.continuousOn_center rfl hx₁ hx₁_ball
  intro t ht
  rcases le_or_gt t s with hts | hst
  · rw [twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' (x 0) hts]
    exact (hx_eq₀ ⟨ht.1, hts⟩).symm
  · rw [twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' (x 0) hst.le,
      ← hx_eq₀ ⟨hs.1.le, le_rfl⟩]
    exact (hx_eq₁ ⟨hst.le, ht.2⟩).symm

/-- Pairwise `β`-rate exponential comparison between two trajectories of `twoModeTubeFlow`
that stay inside `ball (x t) ρ'` on `[0, T]`. -/
theorem norm_twoModeTubeFlow_sub_le (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    {ξ₀ ξ₁ : V}
    (hmem₀ : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ₀ t ∈ ball (x t) ρ')
    (hmem₁ : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ₁ t ∈ ball (x t) ρ') :
    ∀ t ∈ Icc 0 T,
      ‖twoModeTubeFlow F₀ F₁ x s T ρ' ξ₁ t - twoModeTubeFlow F₀ F₁ x s T ρ' ξ₀ t‖ ≤
        Real.exp (β * t) * ‖ξ₁ - ξ₀‖ := by
  have hcb₀ : ∀ ξ, (∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ t ∈ ball (x t) ρ') →
      ∀ t ∈ Icc 0 s, ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ t ∈ closedBall (x t) ρ' :=
    fun ξ hmem t ht ↦ by
      rw [← twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ ht.2]
      exact ball_subset_closedBall (hmem t ⟨ht.1, ht.2.trans hs.2.le⟩)
  have hcb₁ : ∀ ξ, (∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ t ∈ ball (x t) ρ') →
      ∀ t ∈ Icc s T,
        ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s
          (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s) t ∈ closedBall (x t) ρ' :=
    fun ξ hmem t ht ↦ by
      rw [← twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ ht.1]
      exact ball_subset_closedBall (hmem t ⟨hs.1.le.trans ht.1, ht.2⟩)
  intro t ht
  have hs_exp :
      ‖ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ₁ s -
          ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ₀ s‖ ≤
        Real.exp (β * s) * ‖ξ₁ - ξ₀‖ := by
    have h := ODE.norm_tubeFlow_sub_le_exp h₀ hρ'₀ hρ' hβ₀ ⟨le_rfl, hs.1.le⟩
      (hcb₀ ξ₀ hmem₀) (hcb₀ ξ₁ hmem₁) s ⟨hs.1.le, le_rfl⟩
    rw [sub_zero, abs_of_nonneg hs.1.le] at h
    exact h.trans_eq (mul_comm _ _)
  rcases le_or_gt t s with hts | hst
  · rw [twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ₁ hts,
      twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ₀ hts]
    have h := ODE.norm_tubeFlow_sub_le_exp h₀ hρ'₀ hρ' hβ₀ ⟨le_rfl, hs.1.le⟩
      (hcb₀ ξ₀ hmem₀) (hcb₀ ξ₁ hmem₁) t ⟨ht.1, hts⟩
    rw [sub_zero, abs_of_nonneg ht.1] at h
    exact h.trans_eq (mul_comm _ _)
  · rw [twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ₁ hst.le,
      twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ₀ hst.le]
    have h := ODE.norm_tubeFlow_sub_le_exp h₁ hρ'₀ hρ' hβ₁ ⟨le_rfl, hs.2.le⟩
      (hcb₁ ξ₀ hmem₀) (hcb₁ ξ₁ hmem₁) t ⟨hst.le, ht.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hst.le)] at h
    calc _ ≤ ‖ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ₁ s -
          ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ₀ s‖ * Real.exp (β * (t - s)) := h
      _ ≤ (Real.exp (β * s) * ‖ξ₁ - ξ₀‖) * Real.exp (β * (t - s)) :=
          mul_le_mul_of_nonneg_right hs_exp (Real.exp_pos _).le
      _ = ‖ξ₁ - ξ₀‖ * (Real.exp (β * s) * Real.exp (β * (t - s))) := by ring
      _ = ‖ξ₁ - ξ₀‖ * Real.exp (β * t) := by rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (β * t) * ‖ξ₁ - ξ₀‖ := mul_comm _ _

/-- Absolute continuity and almost-everywhere differential equation on `[0, T]` for any
`twoModeTubeFlow` staying inside `ball (x t) ρ'`. -/
theorem twoModeTubeFlow_ac_ae_deriv (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    {ξ : V}
    (hmem : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ t ∈ ball (x t) ρ') :
    AbsolutelyContinuousOnInterval (twoModeTubeFlow F₀ F₁ x s T ρ' ξ) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (twoModeTubeFlow F₀ F₁ x s T ρ' ξ)
          (switchedDynamics F₀ F₁ s (twoModeTubeFlow F₀ F₁ x s T ρ' ξ t) t) t := by
  let γ := twoModeTubeFlow F₀ F₁ x s T ρ' ξ
  have hγ_cont : ContinuousOn γ (Icc 0 T) :=
    continuousOn_twoModeTubeFlow hs h₀ h₁ hρ'₀ hρ' hβ₀ hβ₁ ξ
  have hg₀_cont : ContinuousOn (fun t ↦ F₀ (γ t) t) (Icc 0 s) :=
    h₀.continuousOn_uncurry.comp
      (continuousOn_id.prodMk (hγ_cont.mono (Icc_subset_Icc_right hs.2.le)))
      fun t ht ↦ ⟨ht, closedBall_subset_closedBall hρ'.le
        (ball_subset_closedBall (hmem t ⟨ht.1, ht.2.trans hs.2.le⟩))⟩
  have hg₁_cont : ContinuousOn (fun t ↦ F₁ (γ t) t) (Icc s T) :=
    h₁.continuousOn_uncurry.comp
      (continuousOn_id.prodMk (hγ_cont.mono (Icc_subset_Icc_left hs.1.le)))
      fun t ht ↦ ⟨ht, closedBall_subset_closedBall hρ'.le
        (ball_subset_closedBall (hmem t ⟨hs.1.le.trans ht.1, ht.2⟩))⟩
  have hd₀ : ∀ t ∈ Ioo 0 s, HasDerivAt γ (F₀ (γ t) t) t := fun t ht ↦ by
    have htf := ODE.hasDerivAt_tubeFlow h₀ hρ'₀ hρ' hβ₀ ⟨le_rfl, hs.1.le⟩ ξ ht
    have hlt := twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ ht.2.le
    have hmem_cb : ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ t ∈ closedBall (x t) ρ' := by
      rw [← hlt]
      exact ball_subset_closedBall (hmem t ⟨ht.1.le, ht.2.le.trans hs.2.le⟩)
    refine (htf.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds ht.2] with τ hτ
      exact twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ hτ.le
    · dsimp only [γ]
      rw [hlt, ODE.tubeCutField_eq_of_mem_closedBall hmem_cb]
  have hd₁ : ∀ t ∈ Ioo s T, HasDerivAt γ (F₁ (γ t) t) t := fun t ht ↦ by
    have htf := ODE.hasDerivAt_tubeFlow h₁ hρ'₀ hρ' hβ₁ ⟨le_rfl, hs.2.le⟩
      (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s) ht
    have hrt := twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ ht.1.le
    have hmem_cb : ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s
        (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s) t ∈ closedBall (x t) ρ' := by
      rw [← hrt]
      exact ball_subset_closedBall (hmem t ⟨hs.1.le.trans ht.1.le, ht.2.le⟩)
    refine (htf.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht.1] with τ hτ
      exact twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ hτ.le
    · dsimp only [γ]
      rw [hrt, ODE.tubeCutField_eq_of_mem_closedBall hmem_cb]
  obtain ⟨hac, hae⟩ := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_piecewise
    (Ioo_subset_Icc_self hs) hγ_cont hg₀_cont hg₁_cont hd₀ hd₁
  refine ⟨hac, ?_⟩
  filter_upwards [hae] with t ht
  refine ht.congr_deriv ?_
  by_cases hlt : t < s
  · rw [ite_eq_left hlt, switchedDynamics_of_lt F₀ F₁ hlt]
  · rw [ite_eq_right hlt, switchedDynamics_of_le F₀ F₁ (not_lt.mp hlt)]

end TwoModeProps

section VariationalOp

/-- Composed two-mode variational operator along `twoModeTubeFlow F₀ F₁ x s T ρ' ξ` from `0` to
`T`. At `ξ = x 0`, this coincides with `stateFundamentalOp F₀ F₁ x s T hs T`. -/
noncomputable def twoModeVariationalOp (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ)
    (hs : s ∈ Icc 0 T) (ξ : V) : V →L[ℝ] V :=
  let γ := twoModeTubeFlow F₀ F₁ x s T ρ' ξ
  (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) γ s T hs.2 T s).comp
    (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) γ 0 s hs.1 s 0)

/-- Defining formula for `Papers.arxiv_2307_09722.twoModeVariationalOp`. -/
theorem twoModeVariationalOp_def (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ)
    (hs : s ∈ Icc 0 T) (ξ : V) :
    twoModeVariationalOp F₀ F₁ x s T ρ' hs ξ =
      let γ := twoModeTubeFlow F₀ F₁ x s T ρ' ξ
      (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) γ s T hs.2 T s).comp
        (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) γ 0 s hs.1 s 0) := rfl

variable [CompleteSpace V] {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ ρ' β : ℝ} {L : ℝ≥0}

/-- At `ξ = x 0`, `twoModeVariationalOp` equals `stateFundamentalOp F₀ F₁ x s T hs T`. -/
theorem twoModeVariationalOp_self (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hx₀ : ∀ t ∈ Ioo 0 s, HasDerivAt x (F₀ (x t) t) t)
    (hx₁ : ∀ t ∈ Ioo s T, HasDerivAt x (F₁ (x t) t) t)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) :
    twoModeVariationalOp F₀ F₁ x s T ρ' (Ioo_subset_Icc_self hs) (x 0) =
      stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hs) T := by
  have heq := twoModeTubeFlow_eq_self hs h₀ h₁ hx₀ hx₁ hρ'₀ hρ'
  have hgen₀ : ODE.variationalGenerator (fun τ χ ↦ F₀ χ τ)
      (twoModeTubeFlow F₀ F₁ x s T ρ' (x 0)) 0 s hs.1.le =
      ODE.variationalGenerator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le := by
    ext t v
    simp only [ODE.variationalGenerator_apply]
    have ht_mem : (Set.projIcc 0 s hs.1.le t : ℝ) ∈ Icc 0 T :=
      ⟨(Set.projIcc 0 s hs.1.le t).2.1, (Set.projIcc 0 s hs.1.le t).2.2.trans hs.2.le⟩
    rw [heq ht_mem]
  have hgen₁ : ODE.variationalGenerator (fun τ χ ↦ F₁ χ τ)
      (twoModeTubeFlow F₀ F₁ x s T ρ' (x 0)) s T hs.2.le =
      ODE.variationalGenerator (fun τ χ ↦ F₁ χ τ) x s T hs.2.le := by
    ext t v
    simp only [ODE.variationalGenerator_apply]
    have ht_mem : (Set.projIcc s T hs.2.le t : ℝ) ∈ Icc 0 T :=
      ⟨hs.1.le.trans (Set.projIcc s T hs.2.le t).2.1, (Set.projIcc s T hs.2.le t).2.2⟩
    rw [heq ht_mem]
  dsimp only [twoModeVariationalOp]
  rw [ODE.variationalPropagator_def, ODE.variationalPropagator_def,
    hgen₀, hgen₁, ← ODE.variationalPropagator_def, ← ODE.variationalPropagator_def,
    stateFundamentalOp_of_gt F₀ F₁ x s T (Ioo_subset_Icc_self hs) hs.2]

/-- Fréchet differentiability of `ξ ↦ twoModeTubeFlow F₀ F₁ x s T ρ' ξ T` at `ξ₀` with
derivative `twoModeVariationalOp F₀ F₁ x s T ρ' hs ξ₀`. -/
theorem hasFDerivAt_twoModeTubeFlow_terminal (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) {ξ₀ : V}
    (hmem : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ₀ t ∈ ball (x t) ρ') :
    HasFDerivAt (fun ξ ↦ twoModeTubeFlow F₀ F₁ x s T ρ' ξ T)
      (twoModeVariationalOp F₀ F₁ x s T ρ' (Ioo_subset_Icc_self hs) ξ₀) ξ₀ := by
  let g₀ : V → V := fun ξ ↦ ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ s
  let g₁ : V → V := fun ζ ↦ ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s ζ T
  have hmem₀ : ∀ τ ∈ Icc 0 s, ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ₀ τ ∈ ball (x τ) ρ' :=
    fun τ hτ ↦ by
      rw [← twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ₀ hτ.2]
      exact hmem τ ⟨hτ.1, hτ.2.trans hs.2.le⟩
  have hmem₁ : ∀ τ ∈ Icc s T,
      ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s (g₀ ξ₀) τ ∈ ball (x τ) ρ' := fun τ hτ ↦ by
    rw [← twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ₀ hτ.1]
    exact hmem τ ⟨hs.1.le.trans hτ.1, hτ.2⟩
  have hd₀ := ODE.hasFDerivAt_tubeFlow h₀ hρ'₀ hρ' ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hmem₀
  have hd₁ := ODE.hasFDerivAt_tubeFlow h₁ hρ'₀ hρ' ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hmem₁
  have hgen₀ : ODE.variationalGenerator (fun τ χ ↦ F₀ χ τ)
      (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 ξ₀) 0 s hs.1.le =
      ODE.variationalGenerator (fun τ χ ↦ F₀ χ τ)
        (twoModeTubeFlow F₀ F₁ x s T ρ' ξ₀) 0 s hs.1.le := by
    ext τ v
    simp only [ODE.variationalGenerator_apply]
    rw [twoModeTubeFlow_eq_left F₀ F₁ x s T ρ' ξ₀ (Set.projIcc 0 s hs.1.le τ).2.2]
  have hgen₁ : ODE.variationalGenerator (fun τ χ ↦ F₁ χ τ)
      (ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s (g₀ ξ₀)) s T hs.2.le =
      ODE.variationalGenerator (fun τ χ ↦ F₁ χ τ)
        (twoModeTubeFlow F₀ F₁ x s T ρ' ξ₀) s T hs.2.le := by
    ext τ v
    simp only [ODE.variationalGenerator_apply]
    rw [twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ₀ (Set.projIcc s T hs.2.le τ).2.1]
  have hcomp : HasFDerivAt (fun ξ ↦ g₁ (g₀ ξ))
      (twoModeVariationalOp F₀ F₁ x s T ρ' (Ioo_subset_Icc_self hs) ξ₀) ξ₀ := by
    refine (hd₁.comp ξ₀ hd₀).congr_fderiv ?_
    dsimp only [twoModeVariationalOp]
    rw [ODE.variationalPropagator_def, ODE.variationalPropagator_def, hgen₀, hgen₁,
      ← ODE.variationalPropagator_def, ← ODE.variationalPropagator_def]
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
  exact twoModeTubeFlow_eq_right F₀ F₁ x hs.2.le ρ' ξ hs.2.le

/-- Lipschitz perturbation estimate for `twoModeVariationalOp` between any two trajectories
staying inside `ball (x t) ρ'` on `[0, T]`. -/
theorem norm_twoModeVariationalOp_sub_le (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    {ξ₀ ξ₁ : V}
    (hmem₀ : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ₀ t ∈ ball (x t) ρ')
    (hmem₁ : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' ξ₁ t ∈ ball (x t) ρ') :
    ‖twoModeVariationalOp F₀ F₁ x s T ρ' (Ioo_subset_Icc_self hs) ξ₁ -
        twoModeVariationalOp F₀ F₁ x s T ρ' (Ioo_subset_Icc_self hs) ξ₀‖ ≤
      2 * (L : ℝ) * T * Real.exp (3 * β * T) * ‖ξ₁ - ξ₀‖ := by
  have hT_nn : 0 ≤ T := hs.1.le.trans hs.2.le
  let γ₀ := twoModeTubeFlow F₀ F₁ x s T ρ' ξ₀
  let γ₁ := twoModeTubeFlow F₀ F₁ x s T ρ' ξ₁
  have hγ_diff := norm_twoModeTubeFlow_sub_le hs h₀ h₁ hρ'₀ hρ' hβ₀ hβ₁ hmem₀ hmem₁
  have hγ₀_c := continuousOn_twoModeTubeFlow hs h₀ h₁ hρ'₀ hρ' hβ₀ hβ₁ ξ₀
  have hγ₁_c := continuousOn_twoModeTubeFlow hs h₀ h₁ hρ'₀ hρ' hβ₀ hβ₁ ξ₁
  have hγ₀_cb : ∀ t ∈ Icc 0 T, γ₀ t ∈ closedBall (x t) ρ' := fun t ht ↦
    ball_subset_closedBall (hmem₀ t ht)
  have hγ₁_cb : ∀ t ∈ Icc 0 T, γ₁ t ∈ closedBall (x t) ρ' := fun t ht ↦
    ball_subset_closedBall (hmem₁ t ht)
  have hM₀_0 := isTubeSmooth_continuousOn_modeJacobian h₀ hρ'
    (hγ₀_c.mono (Icc_subset_Icc_right hs.2.le)) fun t ht ↦ hγ₀_cb t ⟨ht.1, ht.2.trans hs.2.le⟩
  have hM₀_1 := isTubeSmooth_continuousOn_modeJacobian h₀ hρ'
    (hγ₁_c.mono (Icc_subset_Icc_right hs.2.le)) fun t ht ↦ hγ₁_cb t ⟨ht.1, ht.2.trans hs.2.le⟩
  have hM₁_0 := isTubeSmooth_continuousOn_modeJacobian h₁ hρ'
    (hγ₀_c.mono (Icc_subset_Icc_left hs.1.le)) fun t ht ↦ hγ₀_cb t ⟨hs.1.le.trans ht.1, ht.2⟩
  have hM₁_1 := isTubeSmooth_continuousOn_modeJacobian h₁ hρ'
    (hγ₁_c.mono (Icc_subset_Icc_left hs.1.le)) fun t ht ↦ hγ₁_cb t ⟨hs.1.le.trans ht.1, ht.2⟩
  have hb₀_0 := isTubeSmooth_norm_modeJacobian_le hβ₀ fun t ht ↦
    hγ₀_cb t ⟨ht.1, ht.2.trans hs.2.le⟩
  have hb₀_1 := isTubeSmooth_norm_modeJacobian_le hβ₀ fun t ht ↦
    hγ₁_cb t ⟨ht.1, ht.2.trans hs.2.le⟩
  have hb₁_0 := isTubeSmooth_norm_modeJacobian_le hβ₁ fun t ht ↦
    hγ₀_cb t ⟨hs.1.le.trans ht.1, ht.2⟩
  have hb₁_1 := isTubeSmooth_norm_modeJacobian_le hβ₁ fun t ht ↦
    hγ₁_cb t ⟨hs.1.le.trans ht.1, ht.2⟩
  have hdiff₀ : ∀ τ ∈ Icc 0 s,
      ‖modeJacobian F₀ (γ₁ τ) τ - modeJacobian F₀ (γ₀ τ) τ‖ ≤
        ((L : ℝ) * Real.exp (β * T) * ‖ξ₁ - ξ₀‖) := fun τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hs.2.le⟩
    have h1 := isTubeSmooth_norm_modeJacobian_sub_le h₀ hτ
      (closedBall_subset_ball hρ' (hγ₁_cb τ hτT)) (closedBall_subset_ball hρ' (hγ₀_cb τ hτT))
    have h2 : ‖γ₁ τ - γ₀ τ‖ ≤ Real.exp (β * T) * ‖ξ₁ - ξ₀‖ :=
      (hγ_diff τ hτT).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτT.2 hβ_nn)) (norm_nonneg _))
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 L.coe_nonneg).trans_eq (by ring))
  have hdiff₁ : ∀ τ ∈ Icc s T,
      ‖modeJacobian F₁ (γ₁ τ) τ - modeJacobian F₁ (γ₀ τ) τ‖ ≤
        ((L : ℝ) * Real.exp (β * T) * ‖ξ₁ - ξ₀‖) := fun τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T := ⟨hs.1.le.trans hτ.1, hτ.2⟩
    have h1 := isTubeSmooth_norm_modeJacobian_sub_le h₁ hτ
      (closedBall_subset_ball hρ' (hγ₁_cb τ hτT)) (closedBall_subset_ball hρ' (hγ₀_cb τ hτT))
    have h2 : ‖γ₁ τ - γ₀ τ‖ ≤ Real.exp (β * T) * ‖ξ₁ - ξ₀‖ :=
      (hγ_diff τ hτT).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτT.2 hβ_nn)) (norm_nonneg _))
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 L.coe_nonneg).trans_eq (by ring))
  have hP₀_sub := ODE.norm_linearPropagator_extendIcc_sub_le hs.1.le hM₀_1 hM₀_0 hb₀_1 hb₀_0
    hdiff₀ ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩
  have hP₁_sub := ODE.norm_linearPropagator_extendIcc_sub_le hs.2.le hM₁_1 hM₁_0 hb₁_1 hb₁_0
    hdiff₁ ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩
  have hP₀_norm := norm_variationalPropagator_le (t := s) (s := 0) hs.1.le hM₀_0 hb₀_0
  have hP₁_norm := norm_variationalPropagator_le (t := T) (s := s) hs.2.le hM₁_1 hb₁_1
  rw [sub_zero, abs_of_nonneg hs.1.le] at hP₀_sub hP₀_norm
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2.le)] at hP₁_sub hP₁_norm
  let P₀0 := ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) γ₀ 0 s hs.1.le s 0
  let P₀1 := ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) γ₁ 0 s hs.1.le s 0
  let P₁0 := ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) γ₀ s T hs.2.le T s
  let P₁1 := ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) γ₁ s T hs.2.le T s
  have hsplit : P₁1.comp P₀1 - P₁0.comp P₀0 =
      P₁1.comp (P₀1 - P₀0) + (P₁1 - P₁0).comp P₀0 := by
    ext v; simp [sub_apply]
  have hexp_12 : Real.exp (β * T) * Real.exp (β * T) = Real.exp (2 * β * T) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_13 : Real.exp (β * T) * Real.exp (2 * β * T) = Real.exp (3 * β * T) := by
    rw [← Real.exp_add]; congr 1; ring
  have hP₀_le : ‖P₀1 - P₀0‖ ≤ (L : ℝ) * T * Real.exp (2 * β * T) * ‖ξ₁ - ξ₀‖ := by
    have h1 : s * Real.exp (β * s) ≤ T * Real.exp (β * T) :=
      mul_le_mul hs.2.le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hβ_nn))
        (Real.exp_pos _).le hT_nn
    calc ‖P₀1 - P₀0‖ ≤ ((L : ℝ) * Real.exp (β * T) * ‖ξ₁ - ξ₀‖) * s * Real.exp (β * s) := hP₀_sub
      _ = ((L : ℝ) * ‖ξ₁ - ξ₀‖) * (s * Real.exp (β * s)) * Real.exp (β * T) := by ring
      _ ≤ ((L : ℝ) * ‖ξ₁ - ξ₀‖) * (T * Real.exp (β * T)) * Real.exp (β * T) := by gcongr
      _ = (L : ℝ) * T * (Real.exp (β * T) * Real.exp (β * T)) * ‖ξ₁ - ξ₀‖ := by ring
      _ = (L : ℝ) * T * Real.exp (2 * β * T) * ‖ξ₁ - ξ₀‖ := by rw [hexp_12]
  have hP₁_le : ‖P₁1 - P₁0‖ ≤ (L : ℝ) * T * Real.exp (2 * β * T) * ‖ξ₁ - ξ₀‖ := by
    have h1 : (T - s) * Real.exp (β * (T - s)) ≤ T * Real.exp (β * T) :=
      mul_le_mul (by linarith [hs.1]) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [hs.1]) hβ_nn)) (Real.exp_pos _).le hT_nn
    calc ‖P₁1 - P₁0‖ ≤ ((L : ℝ) * Real.exp (β * T) * ‖ξ₁ - ξ₀‖) * (T - s) *
          Real.exp (β * (T - s)) := hP₁_sub
      _ = ((L : ℝ) * ‖ξ₁ - ξ₀‖) * ((T - s) * Real.exp (β * (T - s))) * Real.exp (β * T) := by ring
      _ ≤ ((L : ℝ) * ‖ξ₁ - ξ₀‖) * (T * Real.exp (β * T)) * Real.exp (β * T) := by gcongr
      _ = (L : ℝ) * T * (Real.exp (β * T) * Real.exp (β * T)) * ‖ξ₁ - ξ₀‖ := by ring
      _ = (L : ℝ) * T * Real.exp (2 * β * T) * ‖ξ₁ - ξ₀‖ := by rw [hexp_12]
  have hP₀_bd : ‖P₀0‖ ≤ Real.exp (β * T) :=
    hP₀_norm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hβ_nn))
  have hP₁_bd : ‖P₁1‖ ≤ Real.exp (β * T) :=
    hP₁_norm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hβ_nn))
  have hvar_eq : twoModeVariationalOp F₀ F₁ x s T ρ' (Ioo_subset_Icc_self hs) ξ₁ -
      twoModeVariationalOp F₀ F₁ x s T ρ' (Ioo_subset_Icc_self hs) ξ₀ =
      P₁1.comp P₀1 - P₁0.comp P₀0 := rfl
  rw [hvar_eq, hsplit]
  calc ‖P₁1.comp (P₀1 - P₀0) + (P₁1 - P₁0).comp P₀0‖
      ≤ ‖P₁1.comp (P₀1 - P₀0)‖ + ‖(P₁1 - P₁0).comp P₀0‖ := norm_add_le _ _
    _ ≤ ‖P₁1‖ * ‖P₀1 - P₀0‖ + ‖P₁1 - P₁0‖ * ‖P₀0‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ Real.exp (β * T) * ((L : ℝ) * T * Real.exp (2 * β * T) * ‖ξ₁ - ξ₀‖) +
          ((L : ℝ) * T * Real.exp (2 * β * T) * ‖ξ₁ - ξ₀‖) * Real.exp (β * T) :=
        add_le_add (mul_le_mul hP₁_bd hP₀_le (norm_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul hP₁_le hP₀_bd (norm_nonneg _) (by positivity))
    _ = 2 * (L : ℝ) * T * (Real.exp (β * T) * Real.exp (2 * β * T)) * ‖ξ₁ - ξ₀‖ := by ring
    _ = 2 * (L : ℝ) * T * Real.exp (3 * β * T) * ‖ξ₁ - ξ₀‖ := by rw [hexp_13]

end VariationalOp

end TwoModeTubeFlow

/-! ### 2. Perturbed Initial-Value Problem `y_θ`, Sharp Bounds, and Linearized Error -/

section PerturbedIVP

/-- Perturbed initial-value trajectory `y_θ` starting at `x 0 + coordIncl b Iᶜ θ` using
`twoModeTubeFlow`. -/
noncomputable def perturbedIVPSol {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ)
    (I : Finset (Fin n)) (θ : coordSubspace b Iᶜ) (t : ℝ) : V :=
  twoModeTubeFlow F₀ F₁ x s T ρ' (x 0 + coordIncl b Iᶜ θ) t

/-- Defining formula for `Papers.arxiv_2307_09722.perturbedIVPSol`. -/
theorem perturbedIVPSol_def {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ)
    (I : Finset (Fin n)) (θ : coordSubspace b Iᶜ) (t : ℝ) :
    perturbedIVPSol b F₀ F₁ x s T ρ' I θ t =
      twoModeTubeFlow F₀ F₁ x s T ρ' (x 0 + coordIncl b Iᶜ θ) t := rfl

/-- Initial value `perturbedIVPSol ... θ 0 = x 0 + coordIncl b Iᶜ θ` when `0 ≤ s`. -/
@[simp, grind =]
theorem perturbedIVPSol_zero {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (x : ℝ → V) {s : ℝ} (hs₀ : 0 ≤ s)
    (T ρ' : ℝ) (I : Finset (Fin n)) (θ : coordSubspace b Iᶜ) :
    perturbedIVPSol b F₀ F₁ x s T ρ' I θ 0 = x 0 + coordIncl b Iᶜ θ :=
  twoModeTubeFlow_zero F₀ F₁ x hs₀ T ρ' (x 0 + coordIncl b Iᶜ θ)

/-- Initial `I`-projection of `perturbedIVPSol` matches `b_I`. -/
theorem perturbedIVPSol_init_proj {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ' : ℝ}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hs₀ : 0 ≤ s) (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (θ : coordSubspace b Iᶜ) :
    coordProj b I (perturbedIVPSol b F₀ F₁ x s T ρ' I θ 0) = b_I := by
  rw [perturbedIVPSol_zero b F₀ F₁ x hs₀ T ρ' I θ, map_add, hx.init_eq,
    coordProj_coordIncl_of_disjoint b disjoint_compl_right, add_zero]

/-- Initial `Iᶜ`-projection of `perturbedIVPSol` equals `coordProj b Iᶜ (x 0) + θ`. -/
theorem perturbedIVPSol_init_compl {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (x : ℝ → V) {s : ℝ} (hs₀ : 0 ≤ s)
    (T ρ' : ℝ) (I : Finset (Fin n)) (θ : coordSubspace b Iᶜ) :
    coordProj b Iᶜ (perturbedIVPSol b F₀ F₁ x s T ρ' I θ 0) = coordProj b Iᶜ (x 0) + θ := by
  rw [perturbedIVPSol_zero b F₀ F₁ x hs₀ T ρ' I θ, map_add, coordProj_coordIncl_self]

/-- Under `IsSwitchedBVPSol` and `DynamicsSmoothness`, if `β ≥ 0` bounds
`‖fderiv ℝ (fun y ↦ F_j y t) χ‖` on the `ρ'`-tubes (`0 < ρ' < ρ`) and
`‖θ‖ * exp (2 * β * T) < ρ'`, then `y_θ := perturbedIVPSol ... θ` stays in `ball (x t) ρ'`,
solves the switched ODE a.e. on `[0, T]`, satisfies `y_θ(0)_I = b_I`, and obeys
`‖y_θ(t) - x(t)‖ ≤ exp (β * t) * ‖θ‖` for all `t ∈ [0, T]`. -/
theorem norm_perturbedIVPSol_sub_le
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ ρ' β : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    {θ : coordSubspace b Iᶜ} (hθ : ‖θ‖ * Real.exp (2 * β * T) < ρ') :
    (∀ t ∈ Icc 0 T, perturbedIVPSol b F₀ F₁ x s T ρ' I θ t ∈ ball (x t) ρ') ∧
    (∀ t ∈ Icc 0 T, ‖perturbedIVPSol b F₀ F₁ x s T ρ' I θ t - x t‖ ≤
      Real.exp (β * t) * ‖θ‖) ∧
    AbsolutelyContinuousOnInterval (perturbedIVPSol b F₀ F₁ x s T ρ' I θ) 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (perturbedIVPSol b F₀ F₁ x s T ρ' I θ)
        (switchedDynamics F₀ F₁ s (perturbedIVPSol b F₀ F₁ x s T ρ' I θ t) t) t) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hξ : ‖(x 0 + coordIncl b Iᶜ θ) - x 0‖ * Real.exp (2 * β * T) < ρ' := by
    simpa [add_sub_cancel_left, norm_coordIncl] using hθ
  obtain ⟨hmem, hbound, _, _⟩ := twoModeTubeFlow_mem_ball_and_bound hds.hs_mem
    hds.tubeSmooth₀_left hds.tubeSmooth₁_right
    (fun t ht ↦ hx.hasDerivAt_left hds ht) (fun t ht ↦ hx.hasDerivAt_right hds ht)
    hρ'₀ hρ' hβ_nn hβ₀ hβ₁ hξ
  obtain ⟨hac, hae⟩ := twoModeTubeFlow_ac_ae_deriv hds.hs_mem
    hds.tubeSmooth₀_left hds.tubeSmooth₁_right hρ'₀ hρ' hβ₀ hβ₁ hmem
  refine ⟨hmem, fun t ht ↦ ?_, hac, hae⟩
  simpa [perturbedIVPSol, add_sub_cancel_left, norm_coordIncl] using hbound t ht

/-- Quadratic linearized approximation bound: for `‖θ‖ * exp (2 * β * T) < ρ'`, the discrepancy
`δ(t) := y_θ(t) - x(t) - Φ(t)(coordIncl b Iᶜ θ)` satisfies
`‖δ(t)‖ ≤ L * T * exp (3 * β * T) * ‖θ‖ ^ 2` for all `t ∈ [0, T]`. -/
theorem norm_perturbedIVPSol_sub_linearized_le
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ ρ' β : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    {θ : coordSubspace b Iᶜ} (hθ : ‖θ‖ * Real.exp (2 * β * T) < ρ') :
    ∀ t ∈ Icc 0 T,
      ‖perturbedIVPSol b F₀ F₁ x s T ρ' I θ t - x t -
          stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) t
            (coordIncl b Iᶜ θ)‖ ≤
        (L : ℝ) * T * Real.exp (3 * β * T) * ‖θ‖ ^ 2 := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let ξ := x 0 + coordIncl b Iᶜ θ
  have hξ : ‖ξ - x 0‖ * Real.exp (2 * β * T) < ρ' := by
    simpa [ξ, add_sub_cancel_left, norm_coordIncl] using hθ
  obtain ⟨hmem, hbound, hd₀, hd₁⟩ := twoModeTubeFlow_mem_ball_and_bound hds.hs_mem
    hds.tubeSmooth₀_left hds.tubeSmooth₁_right
    (fun t ht ↦ hx.hasDerivAt_left hds ht) (fun t ht ↦ hx.hasDerivAt_right hds ht)
    hρ'₀ hρ' hβ_nn hβ₀ hβ₁ hξ
  let γ := twoModeTubeFlow F₀ F₁ x s T ρ' ξ
  have hγ_c := continuousOn_twoModeTubeFlow hds.hs_mem hds.tubeSmooth₀_left hds.tubeSmooth₁_right
    hρ'₀ hρ' hβ₀ hβ₁ ξ
  have hs := hds.hs_mem
  have hs_nn : 0 ≤ s := hs.1.le
  have hTs_nn : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
  have hquad₀ : ∀ t ∈ Icc 0 s,
      ‖γ t - x t -
          ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le t 0 (coordIncl b Iᶜ θ)‖ ≤
        (L : ℝ) * s * Real.exp (3 * β * s) * ‖θ‖ ^ 2 := by
    intro t ht
    have hq := ODE.norm_tubeFlow_sub_sub_variationalPropagator_le hds.tubeSmooth₀_left hρ' hβ₀
      (left_mem_Icc.2 hs.1.le) (hds.continuousOn_x.mono (Icc_subset_Icc_right hs.2.le))
      (hγ_c.mono (Icc_subset_Icc_right hs.2.le))
      (fun τ _ ↦ mem_closedBall_self hρ'₀.le)
      (fun τ hτ ↦ ball_subset_closedBall (hmem τ ⟨hτ.1, hτ.2.trans hs.2.le⟩))
      (fun τ hτ ↦ hx.hasDerivAt_left hds hτ) hd₀ t ht
    have hinit : γ 0 - x 0 = coordIncl b Iᶜ θ := by
      dsimp only [γ]
      rw [twoModeTubeFlow_zero F₀ F₁ x hs.1.le T ρ' ξ]
      simp [ξ]
    rw [hinit, norm_coordIncl, sub_zero, max_eq_left hβ_nn] at hq
    exact hq
  have hM₁_cont := isTubeSmooth_continuousOn_modeJacobian hds.tubeSmooth₁_right hρ'
    (hds.continuousOn_x.mono (Icc_subset_Icc_left hs.1.le))
    fun τ _ ↦ mem_closedBall_self hρ'₀.le
  have hM₁_bd := isTubeSmooth_norm_modeJacobian_le hβ₁
    fun τ _ ↦ mem_closedBall_self hρ'₀.le
  intro t ht
  rcases le_or_gt t s with hts | hst
  · rw [perturbedIVPSol_def,
      stateFundamentalOp_of_le F₀ F₁ x s T (Ioo_subset_Icc_self hs) hts]
    have h1 := hquad₀ t ⟨ht.1, hts⟩
    have hsT : s * Real.exp (3 * β * s) ≤ T * Real.exp (3 * β * T) :=
      mul_le_mul hs.2.le (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (Real.exp_pos _).le
        (hs.1.le.trans hs.2.le)
    exact h1.trans (by
      calc (L : ℝ) * s * Real.exp (3 * β * s) * ‖θ‖ ^ 2
          = (L : ℝ) * (s * Real.exp (3 * β * s)) * ‖θ‖ ^ 2 := by ring
        _ ≤ (L : ℝ) * (T * Real.exp (3 * β * T)) * ‖θ‖ ^ 2 := by gcongr
        _ = (L : ℝ) * T * Real.exp (3 * β * T) * ‖θ‖ ^ 2 := by ring)
  · rw [perturbedIVPSol_def,
      stateFundamentalOp_of_gt F₀ F₁ x s T (Ioo_subset_Icc_self hs) hst,
      ContinuousLinearMap.comp_apply]
    let P₁ := ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2.le t s
    let P₀ := ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le s 0
    have hq₁ := ODE.norm_tubeFlow_sub_sub_variationalPropagator_le
      hds.tubeSmooth₁_right hρ' hβ₁
      (left_mem_Icc.2 hs.2.le) (hds.continuousOn_x.mono (Icc_subset_Icc_left hs.1.le))
      (hγ_c.mono (Icc_subset_Icc_left hs.1.le))
      (fun τ _ ↦ mem_closedBall_self hρ'₀.le)
      (fun τ hτ ↦ ball_subset_closedBall (hmem τ ⟨hs.1.le.trans hτ.1, hτ.2⟩))
      (fun τ hτ ↦ hx.hasDerivAt_right hds hτ) hd₁ t ⟨hst.le, ht.2⟩
    rw [max_eq_left hβ_nn] at hq₁
    have hs_bd : ‖γ s - x s‖ ≤ Real.exp (β * s) * ‖θ‖ := by
      simpa [γ, ξ, add_sub_cancel_left, norm_coordIncl] using hbound s ⟨hs.1.le, hs.2.le⟩
    have hsq_bd : ‖γ s - x s‖ ^ 2 ≤ Real.exp (2 * β * s) * ‖θ‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hs_bd 2
      rw [mul_pow, ← Real.exp_nat_mul] at hp
      exact hp.trans_eq (by rw [Nat.cast_ofNat]; ring_nf)
    have hexp_1 : Real.exp (3 * β * (T - s)) * Real.exp (2 * β * s) ≤ Real.exp (3 * β * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have hq₁' : ‖γ t - x t - P₁ (γ s - x s)‖ ≤
        (L : ℝ) * (T - s) * Real.exp (3 * β * T) * ‖θ‖ ^ 2 := by
      calc ‖γ t - x t - P₁ (γ s - x s)‖
          ≤ (L : ℝ) * (T - s) * Real.exp (3 * β * (T - s)) * ‖γ s - x s‖ ^ 2 := hq₁
        _ ≤ (L : ℝ) * (T - s) * Real.exp (3 * β * (T - s)) *
              (Real.exp (2 * β * s) * ‖θ‖ ^ 2) := by gcongr
        _ = (L : ℝ) * (T - s) * (Real.exp (3 * β * (T - s)) * Real.exp (2 * β * s)) *
              ‖θ‖ ^ 2 := by ring
        _ ≤ (L : ℝ) * (T - s) * Real.exp (3 * β * T) * ‖θ‖ ^ 2 := by gcongr
    have hP₁_bd : ‖P₁‖ ≤ Real.exp (β * (T - s)) :=
      (norm_variationalPropagator_le hs.2.le hM₁_cont hM₁_bd).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (sub_nonneg.mpr hst.le)]; linarith [ht.2]) hβ_nn))
    have hq₀ := hquad₀ s ⟨hs.1.le, le_rfl⟩
    have hexp_0 : Real.exp (β * (T - s)) * Real.exp (3 * β * s) ≤ Real.exp (3 * β * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
    have hrem₀ : ‖P₁ (γ s - x s - P₀ (coordIncl b Iᶜ θ))‖ ≤
        (L : ℝ) * s * Real.exp (3 * β * T) * ‖θ‖ ^ 2 := by
      calc ‖P₁ (γ s - x s - P₀ (coordIncl b Iᶜ θ))‖
          ≤ ‖P₁‖ * ‖γ s - x s - P₀ (coordIncl b Iᶜ θ)‖ := P₁.le_opNorm _
        _ ≤ Real.exp (β * (T - s)) * ((L : ℝ) * s * Real.exp (3 * β * s) * ‖θ‖ ^ 2) :=
            mul_le_mul hP₁_bd hq₀ (norm_nonneg _) (Real.exp_pos _).le
        _ = (L : ℝ) * s * (Real.exp (β * (T - s)) * Real.exp (3 * β * s)) * ‖θ‖ ^ 2 := by ring
        _ ≤ (L : ℝ) * s * Real.exp (3 * β * T) * ‖θ‖ ^ 2 := by gcongr
    have hsplit : γ t - x t - P₁ (P₀ (coordIncl b Iᶜ θ)) =
        (γ t - x t - P₁ (γ s - x s)) + P₁ (γ s - x s - P₀ (coordIncl b Iᶜ θ)) := by
      have hlin : P₁ (γ s - x s - P₀ (coordIncl b Iᶜ θ)) =
          P₁ (γ s - x s) - P₁ (P₀ (coordIncl b Iᶜ θ)) := map_sub P₁ _ _
      rw [hlin]
      abel
    rw [hsplit]
    calc ‖(γ t - x t - P₁ (γ s - x s)) + P₁ (γ s - x s - P₀ (coordIncl b Iᶜ θ))‖
        ≤ ‖γ t - x t - P₁ (γ s - x s)‖ + ‖P₁ (γ s - x s - P₀ (coordIncl b Iᶜ θ))‖ :=
          norm_add_le _ _
      _ ≤ (L : ℝ) * (T - s) * Real.exp (3 * β * T) * ‖θ‖ ^ 2 +
            (L : ℝ) * s * Real.exp (3 * β * T) * ‖θ‖ ^ 2 := add_le_add hq₁' hrem₀
      _ = (L : ℝ) * T * Real.exp (3 * β * T) * ‖θ‖ ^ 2 := by ring

end PerturbedIVP

/-! ### 3. Shooting Map and Lemma 1 -/

section ShootingAndICStability

/-- Terminal coordinate shooting residual `coordProj b E (twoModeTubeFlow ... T) - b_E`. -/
noncomputable def shootingMap {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ)
    (I E : Finset (Fin n)) (b_E : coordSubspace b E) (θ : coordSubspace b Iᶜ) :
    coordSubspace b E :=
  coordProj b E (twoModeTubeFlow F₀ F₁ x s T ρ' (x 0 + coordIncl b Iᶜ θ) T) - b_E

/-- Defining formula for `Papers.arxiv_2307_09722.shootingMap`. -/
theorem shootingMap_def {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ' : ℝ)
    (I E : Finset (Fin n)) (b_E : coordSubspace b E) (θ : coordSubspace b Iᶜ) :
    shootingMap b F₀ F₁ x s T ρ' I E b_E θ =
      coordProj b E (twoModeTubeFlow F₀ F₁ x s T ρ' (x 0 + coordIncl b Iᶜ θ) T) - b_E := rfl

/-- Derivative operator of `shootingMap` at `θ`, given by the `(E, Iᶜ)` coordinate block of
`twoModeVariationalOp`. -/
noncomputable def shootingDeriv {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (x : ℝ → V)
    (s T ρ' : ℝ) (I E : Finset (Fin n)) (hs : s ∈ Icc 0 T) (θ : coordSubspace b Iᶜ) :
    coordSubspace b Iᶜ →L[ℝ] coordSubspace b E :=
  coordBlock b E Iᶜ (twoModeVariationalOp F₀ F₁ x s T ρ' hs (x 0 + coordIncl b Iᶜ θ))

/-- Defining formula for `Papers.arxiv_2307_09722.shootingDeriv`. -/
theorem shootingDeriv_def {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (x : ℝ → V)
    (s T ρ' : ℝ) (I E : Finset (Fin n)) (hs : s ∈ Icc 0 T) (θ : coordSubspace b Iᶜ) :
    shootingDeriv b F₀ F₁ x s T ρ' I E hs θ =
      coordBlock b E Iᶜ (twoModeVariationalOp F₀ F₁ x s T ρ' hs (x 0 + coordIncl b Iᶜ θ)) := rfl

/-- Fréchet differentiability within `closedBall 0 r` of `shootingMap` at any `θ ∈ closedBall 0 r`
whose tube flow stays inside `ball (x t) ρ'` on `[0, T]`. -/
theorem hasFDerivWithinAt_shootingMap {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (b : Module.Basis (Fin n) ℝ V) {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ ρ' r : ℝ}
    {L : ℝ≥0} (I E : Finset (Fin n)) (b_E : coordSubspace b E)
    (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    {θ : coordSubspace b Iᶜ}
    (hmem : ∀ t ∈ Icc 0 T,
      twoModeTubeFlow F₀ F₁ x s T ρ' (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ') :
    HasFDerivWithinAt (shootingMap b F₀ F₁ x s T ρ' I E b_E)
      (shootingDeriv b F₀ F₁ x s T ρ' I E (Ioo_subset_Icc_self hs) θ)
      (closedBall (0 : coordSubspace b Iᶜ) r) θ := by
  have hξ : HasFDerivAt (fun z : coordSubspace b Iᶜ ↦ x 0 + coordIncl b Iᶜ z)
      (coordIncl b Iᶜ) θ :=
    (coordIncl b Iᶜ).hasFDerivAt.const_add (x 0)
  have hflow := hasFDerivAt_twoModeTubeFlow_terminal hs h₀ h₁ hρ'₀ hρ' hmem
  have hterm := ((coordProj b E).hasFDerivAt.comp θ (hflow.comp θ hξ)).sub_const b_E
  refine (hterm.congr_fderiv ?_).hasFDerivWithinAt
  ext v
  simp [shootingDeriv, coordBlock_apply]

/-- Lipschitz variation estimate for `shootingDeriv` relative to `θ = 0`. -/
theorem norm_shootingDeriv_sub_zero_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (b : Module.Basis (Fin n) ℝ V) {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ ρ' β : ℝ}
    {L : ℝ≥0} (I E : Finset (Fin n))
    (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s ρ L)
    (h₁ : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    {θ : coordSubspace b Iᶜ}
    (hmem₀ : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' (x 0) t ∈ ball (x t) ρ')
    (hmemθ : ∀ t ∈ Icc 0 T,
      twoModeTubeFlow F₀ F₁ x s T ρ' (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ') :
    ‖shootingDeriv b F₀ F₁ x s T ρ' I E (Ioo_subset_Icc_self hs) θ -
        shootingDeriv b F₀ F₁ x s T ρ' I E (Ioo_subset_Icc_self hs) 0‖ ≤
      (‖coordProj b E‖ * (2 * (L : ℝ) * T * Real.exp (3 * β * T)) * ‖coordIncl b Iᶜ‖) *
        ‖θ‖ := by
  let hs_Icc := Ioo_subset_Icc_self hs
  let ΔV := twoModeVariationalOp F₀ F₁ x s T ρ' hs_Icc (x 0 + coordIncl b Iᶜ θ) -
    twoModeVariationalOp F₀ F₁ x s T ρ' hs_Icc (x 0)
  have hvar := norm_twoModeVariationalOp_sub_le hs h₀ h₁ hρ'₀ hρ' hβ_nn hβ₀ hβ₁ hmem₀ hmemθ
  rw [add_sub_cancel_left, norm_coordIncl] at hvar
  have hblock : shootingDeriv b F₀ F₁ x s T ρ' I E hs_Icc θ -
      shootingDeriv b F₀ F₁ x s T ρ' I E hs_Icc 0 =
      (coordProj b E).comp (ΔV.comp (coordIncl b Iᶜ)) := by
    ext v
    simp [shootingDeriv, coordBlock_apply, ΔV]
  rw [hblock]
  calc ‖(coordProj b E).comp (ΔV.comp (coordIncl b Iᶜ))‖
      ≤ ‖coordProj b E‖ * ‖ΔV.comp (coordIncl b Iᶜ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖coordProj b E‖ * (‖ΔV‖ * ‖coordIncl b Iᶜ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖coordProj b E‖ * ((2 * (L : ℝ) * T * Real.exp (3 * β * T) * ‖θ‖) *
          ‖coordIncl b Iᶜ‖) := by gcongr
    _ = (‖coordProj b E‖ * (2 * (L : ℝ) * T * Real.exp (3 * β * T)) * ‖coordIncl b Iᶜ‖) *
          ‖θ‖ := by ring

/-- Under `IsSwitchedBVPSol`, `DynamicsSmoothness`, and invertibility of
`Φ_{EJ}(T) = coordBlock b E Iᶜ (stateFundamentalOp ... T)` with `γ := ‖Φ_{EJ}(T)⁻¹‖`, there exists
a neighborhood `ball 0 δ₀` of `0` in `coordSubspace b E`, a constant `c ≥ 0`, and a family of
perturbed BVP solutions `π ↦ xπ π` (`x_I(0) = b_I`, `x_E(T) = b_E + π`) with
`‖x^π_J(0) - x_J(0)‖ ≤ c * ‖π‖` on `ball 0 δ₀`, such that for every `c' > γ` the bound
`‖x^π_J(0) - x_J(0)‖ ≤ c' * ‖π‖` holds on a smaller ball around `0` (`c` approaches `γ` as
`‖π‖ → 0`). -/
theorem lemma_ic_stability
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hinv : (coordBlock b E Iᶜ
      (stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T)).IsInvertible) :
    let γ := ‖(coordBlock b E Iᶜ
      (stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T)).inverse‖
    ∃ (δ₀ c : ℝ) (xπ : coordSubspace b E → ℝ → V),
      0 < δ₀ ∧ 0 ≤ c ∧
      (∀ π ∈ ball (0 : coordSubspace b E) δ₀,
        IsSwitchedBVPSol b F₀ F₁ s T I E b_I (b_E + π) (xπ π) ∧
        ‖coordProj b Iᶜ (xπ π 0) - coordProj b Iᶜ (x 0)‖ ≤ c * ‖π‖) ∧
      (∀ c' > γ, ∃ δ > 0, ∀ π ∈ ball (0 : coordSubspace b E) δ,
        ‖coordProj b Iᶜ (xπ π 0) - coordProj b Iᶜ (x 0)‖ ≤ c' * ‖π‖) := by
  classical
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let hs_Icc := Ioo_subset_Icc_self hds.hs_mem
  have hT_nn : 0 ≤ T := hds.hs_mem.1.le.trans hds.hs_mem.2.le
  let L_op := coordBlock b E Iᶜ (stateFundamentalOp F₀ F₁ x s T hs_Icc T)
  let γ := ‖L_op.inverse‖
  let ρ' := ρ / 2
  have hρ'₀ : 0 < ρ' := half_pos hds.radius_pos
  have hρ' : ρ' < ρ := half_lt_self hds.radius_pos
  obtain ⟨β₀, hβ₀_nn, hβ₀⟩ := hds.tubeSmooth₀_left.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  obtain ⟨β₁, hβ₁_nn, hβ₁⟩ := hds.tubeSmooth₁_right.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  let β := max β₀ β₁
  have hβ_nn : 0 ≤ β := hβ₀_nn.trans (le_max_left β₀ β₁)
  have hβ₀' : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β := fun p hp ↦
    (hβ₀ p hp).trans (le_max_left β₀ β₁)
  have hβ₁' : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β := fun p hp ↦
    (hβ₁ p hp).trans (le_max_right β₀ β₁)
  let r_flow := ρ' / (2 * Real.exp (2 * β * T))
  have hr_flow : 0 < r_flow := div_pos hρ'₀ (by positivity)
  have hmem_ball : ∀ θ : coordSubspace b Iᶜ, θ ∈ closedBall (0 : coordSubspace b Iᶜ) r_flow →
      ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ' := by
    intro θ hθ
    have hθ_lt : ‖θ‖ * Real.exp (2 * β * T) < ρ' := by
      have hθ_le : ‖θ‖ ≤ r_flow := by simpa [mem_closedBall, dist_zero_right] using hθ
      calc ‖θ‖ * Real.exp (2 * β * T)
          ≤ r_flow * Real.exp (2 * β * T) := mul_le_mul_of_nonneg_right hθ_le (Real.exp_pos _).le
        _ = ρ' / 2 := by dsimp [r_flow]; field_simp
        _ < ρ' := half_lt_self hρ'₀
    exact (norm_perturbedIVPSol_sub_le b hx hds hρ'₀ hρ' hβ_nn hβ₀' hβ₁' hθ_lt).1
  let h_shoot := shootingMap b F₀ F₁ x s T ρ' I E b_E
  let Dh := shootingDeriv b F₀ F₁ x s T ρ' I E hs_Icc
  have hh0 : h_shoot 0 = 0 := by
    have heq := twoModeTubeFlow_eq_self hds.hs_mem hds.tubeSmooth₀_left hds.tubeSmooth₁_right
      (fun t ht ↦ hx.hasDerivAt_left hds ht) (fun t ht ↦ hx.hasDerivAt_right hds ht) hρ'₀ hρ'
    dsimp only [h_shoot, shootingMap]
    rw [map_zero, add_zero, heq ⟨hT_nn, le_rfl⟩, hx.term_eq, sub_self]
  have hDh0 : Dh 0 = L_op := by
    dsimp only [Dh, shootingDeriv, L_op]
    rw [map_zero, add_zero,
      twoModeVariationalOp_self hds.hs_mem hds.tubeSmooth₀_left hds.tubeSmooth₁_right
        (fun t ht ↦ hx.hasDerivAt_left hds ht) (fun t ht ↦ hx.hasDerivAt_right hds ht)
        hρ'₀ hρ']
  have hmem₀ : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s T ρ' (x 0) t ∈ ball (x t) ρ' := by
    have h := hmem_ball 0 (mem_closedBall_self hr_flow.le)
    rwa [map_zero, add_zero] at h
  let C_lip : ℝ := ‖coordProj b E‖ * (2 * (L : ℝ) * T * Real.exp (3 * β * T)) * ‖coordIncl b Iᶜ‖
  have hC_lip_nn : 0 ≤ C_lip := by positivity
  rcases hinv with ⟨e, he⟩
  have hγ_eq : γ = ‖(e.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ := by
    dsimp [γ, L_op]
    rw [← he, ContinuousLinearMap.inverse_equiv]
  have happrox_of : ∀ (ε r : ℝ), 0 ≤ ε → r ≤ r_flow → C_lip * r ≤ ε →
      ∀ π : coordSubspace b E,
        ApproximatesLinearOn (fun θ ↦ h_shoot θ - π)
          (e : coordSubspace b Iᶜ →L[ℝ] coordSubspace b E)
          (closedBall (0 : coordSubspace b Iᶜ) r) ε.toNNReal := by
    intro ε r hε hr_le hCr π
    refine ContractionRoot.approximatesLinearOn_of_hasFDerivWithinAt_closedBall hε
      (fun θ hθ ↦ (hasFDerivWithinAt_shootingMap b I E b_E hds.hs_mem
        hds.tubeSmooth₀_left hds.tubeSmooth₁_right hρ'₀ hρ'
        (hmem_ball θ (closedBall_subset_closedBall hr_le hθ))).sub_const π)
      (fun θ hθ ↦ ?_)
    have he_eq : (e : coordSubspace b Iᶜ →L[ℝ] coordSubspace b E) =
        shootingDeriv b F₀ F₁ x s T ρ' I E hs_Icc 0 := by
      rw [he]
      exact hDh0.symm
    rw [he_eq]
    have hθ_norm : ‖θ‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hθ
    exact (norm_shootingDeriv_sub_zero_le b I E hds.hs_mem hds.tubeSmooth₀_left
      hds.tubeSmooth₁_right hρ'₀ hρ' hβ_nn hβ₀' hβ₁' hmem₀
      (hmem_ball θ (closedBall_subset_closedBall hr_le hθ))).trans
      ((mul_le_mul_of_nonneg_left hθ_norm hC_lip_nn).trans hCr)
  let ε₀ : ℝ := if γ = 0 then 1 / 2 else 1 / (2 * γ)
  have hε₀_pos : 0 < ε₀ := by
    by_cases hγ0 : γ = 0
    · simp [ε₀, hγ0]
    · have hγ_pos : 0 < γ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hγ0)
      simp [ε₀, hγ0, hγ_pos]
  have hcontr₀ : ε₀ * γ < 1 := by
    by_cases hγ0 : γ = 0
    · simp [ε₀, hγ0]
    · have hγ_pos : 0 < γ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hγ0)
      simp only [ε₀, hγ0, ↓reduceIte]
      have hhalf : 1 / (2 * γ) * γ = 1 / 2 := by field_simp
      rw [hhalf]
      norm_num
  let r₀ : ℝ := min r_flow (ε₀ / (C_lip + 1))
  have hr₀_pos : 0 < r₀ := lt_min hr_flow (div_pos hε₀_pos (by linarith))
  have hr₀_le : r₀ ≤ r_flow := min_le_left _ _
  have hCr₀ : C_lip * r₀ ≤ ε₀ := by
    have hr₀_le2 : r₀ ≤ ε₀ / (C_lip + 1) := min_le_right _ _
    calc C_lip * r₀ ≤ C_lip * (ε₀ / (C_lip + 1)) := mul_le_mul_of_nonneg_left hr₀_le2 hC_lip_nn
      _ ≤ (C_lip + 1) * (ε₀ / (C_lip + 1)) := by gcongr; linarith
      _ = ε₀ := mul_div_cancel₀ _ (by linarith)
  let δ₀ : ℝ := if γ = 0 then 1 else r₀ * (1 - ε₀ * γ) / γ
  have hδ₀_pos : 0 < δ₀ := by
    by_cases hγ0 : γ = 0
    · simp [δ₀, hγ0]
    · have hγ_pos : 0 < γ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hγ0)
      simp only [δ₀, hγ0, ↓reduceIte]
      exact div_pos (mul_pos hr₀_pos (sub_pos.2 hcontr₀)) hγ_pos
  have hex_root : ∀ (ε r : ℝ), 0 ≤ ε → r ≤ r_flow → 0 ≤ r → C_lip * r ≤ ε →
      ε * γ < 1 → ∀ π : coordSubspace b E, γ * ‖π‖ ≤ r * (1 - ε * γ) →
        ∃ θ ∈ closedBall (0 : coordSubspace b Iᶜ) r,
          h_shoot θ = π ∧
          ‖θ‖ ≤ ‖π‖ * γ / (1 - ε * γ) ∧
          ∀ θ' ∈ closedBall (0 : coordSubspace b Iᶜ) r, h_shoot θ' = π → θ' = θ := by
    intro ε r hε hr_le hr_nn hCr hcontr π hres
    have hres' : ‖(e.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ *
        ‖(h_shoot 0 - π) - 0‖ ≤
        r * (1 - ε * ‖(e.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := by
      simpa [hh0, ← hγ_eq] using hres
    obtain ⟨θ, hθ_mem, hθ_eq, hθ_bd, hθ_uniq⟩ :=
      ContractionRoot.exists_unique_eq_of_approximatesLinearOn_closedBall
      hr_nn hε (happrox_of ε r hε hr_le hCr π) (by rwa [← hγ_eq]) hres'
    refine ⟨θ, hθ_mem, sub_eq_zero.1 hθ_eq, ?_, fun θ' hθ'_mem hθ'_eq ↦
      hθ_uniq θ' hθ'_mem (sub_eq_zero.2 hθ'_eq)⟩
    simpa [hh0, ← hγ_eq] using hθ_bd
  have hex₀ : ∀ π ∈ ball (0 : coordSubspace b E) δ₀,
      ∃ θ ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
        h_shoot θ = π ∧
        ‖θ‖ ≤ ‖π‖ * γ / (1 - ε₀ * γ) ∧
        ∀ θ' ∈ closedBall (0 : coordSubspace b Iᶜ) r₀, h_shoot θ' = π → θ' = θ := by
    intro π hπ
    have hπ_lt : ‖π‖ < δ₀ := by simpa [mem_ball, dist_zero_right] using hπ
    have hres : γ * ‖π‖ ≤ r₀ * (1 - ε₀ * γ) := by
      by_cases hγ0 : γ = 0
      · rw [hγ0, zero_mul, mul_zero, sub_zero, mul_one]
        exact hr₀_pos.le
      · have hγ_pos : 0 < γ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hγ0)
        simp only [δ₀, hγ0, ↓reduceIte] at hπ_lt
        have := (le_div_iff₀' hγ_pos).1 hπ_lt.le
        linarith
    exact hex_root ε₀ r₀ hε₀_pos.le hr₀_le hr₀_pos.le hCr₀ hcontr₀ π hres
  let θ_fun : coordSubspace b E → coordSubspace b Iᶜ := fun π ↦
    if hπ : π ∈ ball (0 : coordSubspace b E) δ₀ then (hex₀ π hπ).choose else 0
  let xπ : coordSubspace b E → ℝ → V := fun π ↦
    perturbedIVPSol b F₀ F₁ x s T ρ' I (θ_fun π)
  let c := γ / (1 - ε₀ * γ)
  have hc_nn : 0 ≤ c := div_nonneg (norm_nonneg _) (sub_pos.2 hcontr₀).le
  refine ⟨δ₀, c, xπ, hδ₀_pos, hc_nn, fun π hπ ↦ ?_, fun c' hc' ↦ ?_⟩
  · have hθ_mem : θ_fun π ∈ closedBall (0 : coordSubspace b Iᶜ) r₀ := by
      simp only [θ_fun, dite_eq_left hπ]
      exact (hex₀ π hπ).choose_spec.1
    have hθ_eq : h_shoot (θ_fun π) = π := by
      simp only [θ_fun, dite_eq_left hπ]
      exact (hex₀ π hπ).choose_spec.2.1
    have hθ_bd : ‖θ_fun π‖ ≤ ‖π‖ * γ / (1 - ε₀ * γ) := by
      simp only [θ_fun, dite_eq_left hπ]
      exact (hex₀ π hπ).choose_spec.2.2.1
    have hθ_lt : ‖θ_fun π‖ * Real.exp (2 * β * T) < ρ' := by
      have h1 : ‖θ_fun π‖ ≤ r_flow := (mem_closedBall_zero_iff.1 hθ_mem).trans hr₀_le
      calc ‖θ_fun π‖ * Real.exp (2 * β * T)
          ≤ r_flow * Real.exp (2 * β * T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = ρ' / 2 := by dsimp [r_flow]; field_simp
        _ < ρ' := half_lt_self hρ'₀
    obtain ⟨_, _, hac, hae⟩ := norm_perturbedIVPSol_sub_le b hx hds hρ'₀ hρ' hβ_nn hβ₀' hβ₁' hθ_lt
    have hterm : coordProj b E (xπ π T) = b_E + π := by
      have hsub : coordProj b E (xπ π T) - b_E = π := by
        simpa [xπ, perturbedIVPSol_def, h_shoot, shootingMap] using hθ_eq
      calc coordProj b E (xπ π T)
          = b_E + (coordProj b E (xπ π T) - b_E) := (add_sub_cancel b_E _).symm
        _ = b_E + π := by rw [hsub]
    have hinit := perturbedIVPSol_init_proj (ρ' := ρ') b hds.hs_mem.1.le hx (θ_fun π)
    have hcompl : coordProj b Iᶜ (xπ π 0) - coordProj b Iᶜ (x 0) = θ_fun π := by
      dsimp only [xπ]
      rw [perturbedIVPSol_init_compl b F₀ F₁ x hds.hs_mem.1.le T ρ' I (θ_fun π),
        add_sub_cancel_left]
    refine ⟨⟨hac, hae, hinit, hterm⟩, ?_⟩
    rw [hcompl]
    exact hθ_bd.trans_eq (by dsimp [c]; ring)
  · by_cases hγ0 : γ = 0
    · refine ⟨δ₀, hδ₀_pos, fun π hπ ↦ ?_⟩
      have hθ_bd : ‖θ_fun π‖ ≤ ‖π‖ * γ / (1 - ε₀ * γ) := by
        simp only [θ_fun, dite_eq_left hπ]
        exact (hex₀ π hπ).choose_spec.2.2.1
      rw [hγ0, mul_zero, zero_div] at hθ_bd
      have hcompl : coordProj b Iᶜ (xπ π 0) - coordProj b Iᶜ (x 0) = θ_fun π := by
        dsimp only [xπ]
        rw [perturbedIVPSol_init_compl b F₀ F₁ x hds.hs_mem.1.le T ρ' I (θ_fun π),
          add_sub_cancel_left]
      have hc'_nn : 0 ≤ c' := by
        have hc0 : (0 : ℝ) < c' := by simpa only [γ, L_op, hγ0] using hc'
        exact hc0.le
      rw [hcompl]
      exact hθ_bd.trans (mul_nonneg hc'_nn (norm_nonneg _))
    · have hγ_pos : 0 < γ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hγ0)
      have hc'_pos : 0 < c' := hγ_pos.trans hc'
      let ε : ℝ := (c' - γ) / (c' * γ)
      have hε_pos : 0 < ε := div_pos (sub_pos.2 hc') (mul_pos hc'_pos hγ_pos)
      have hε_contr : ε * γ < 1 := by
        have : ε * γ = 1 - γ / c' := by dsimp [ε]; field_simp
        rw [this]
        linarith [div_pos hγ_pos hc'_pos]
      have hγ_div_eq : γ / (1 - ε * γ) = c' := by
        have : 1 - ε * γ = γ / c' := by dsimp [ε]; field_simp; ring
        rw [this]
        field_simp
      let r : ℝ := min r₀ (ε / (C_lip + 1))
      have hr_pos : 0 < r := lt_min hr₀_pos (div_pos hε_pos (by linarith))
      have hr_r₀ : r ≤ r₀ := min_le_left _ _
      have hr_flow' : r ≤ r_flow := hr_r₀.trans hr₀_le
      have hCr : C_lip * r ≤ ε := by
        have h1 : r ≤ ε / (C_lip + 1) := min_le_right _ _
        calc C_lip * r ≤ C_lip * (ε / (C_lip + 1)) := mul_le_mul_of_nonneg_left h1 hC_lip_nn
          _ ≤ (C_lip + 1) * (ε / (C_lip + 1)) := by gcongr; linarith
          _ = ε := mul_div_cancel₀ _ (by linarith)
      let δ : ℝ := min δ₀ (r * (1 - ε * γ) / γ)
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos (mul_pos hr_pos (sub_pos.2 hε_contr)) hγ_pos)
      refine ⟨δ, hδ_pos, fun π hπ ↦ ?_⟩
      have hπ_lt : ‖π‖ < δ := by simpa [mem_ball, dist_zero_right] using hπ
      have hπ₀ : π ∈ ball (0 : coordSubspace b E) δ₀ :=
        mem_ball_zero_iff.2 (hπ_lt.trans_le (min_le_left _ _))
      have hres : γ * ‖π‖ ≤ r * (1 - ε * γ) :=
        (le_div_iff₀' hγ_pos).1 (hπ_lt.le.trans (min_le_right _ _))
      obtain ⟨θ₁, hθ₁_mem, hθ₁_eq, hθ₁_bd, _⟩ :=
        hex_root ε r hε_pos.le hr_flow' hr_pos.le hCr hε_contr π hres
      have hθ₁_uniq : θ₁ = θ_fun π := by
        have hθ₀_uniq := (hex₀ π hπ₀).choose_spec.2.2.2
        have heq_choose : θ_fun π = (hex₀ π hπ₀).choose := dite_eq_left hπ₀
        rw [heq_choose]
        exact hθ₀_uniq θ₁ (closedBall_subset_closedBall hr_r₀ hθ₁_mem) hθ₁_eq
      have hcompl : coordProj b Iᶜ (xπ π 0) - coordProj b Iᶜ (x 0) = θ_fun π := by
        dsimp only [xπ]
        rw [perturbedIVPSol_init_compl b F₀ F₁ x hds.hs_mem.1.le T ρ' I (θ_fun π),
          add_sub_cancel_left]
      rw [hcompl, ← hθ₁_uniq]
      calc ‖θ₁‖ ≤ ‖π‖ * γ / (1 - ε * γ) := hθ₁_bd
        _ = (γ / (1 - ε * γ)) * ‖π‖ := by ring
        _ = c' * ‖π‖ := by rw [hγ_div_eq]

end ShootingAndICStability

/-! ### 4. Counterexample for the Exponential Rate `L` vs. `β` -/

section ExponentialRateErratum

/-- Counterexample to the literal `e^{Lt} ‖θ‖` perturbation rate: on `V = ℝ` (`n = 1`, `I = ∅`,
`E = Finset.univ`, `|I| + |E| = 1`) with linear dynamics `F₀(χ, t) = F₁(χ, t) = 2 * χ`, `s = 1 / 2`,
`T = 1`, and nominal solution `x(t) = 0`, all standing hypotheses hold with tube radius `ρ = 1`,
inner cutoff radius `ρ' = 3 / 4`, spatial Jacobian Lipschitz constant `L = 0`, and invertible
`Φ_{EJ}(1)`, yet for `θ = 1 / 128` the perturbed IVP solution satisfies
`‖y_θ(1) - x(1)‖ = (1 / 128) * exp 2 > (1 / 128) * exp (0 * 1) = exp (L * 1) * ‖θ‖`. -/
theorem erratum_exponential_rate_L_counterexample :
    let b : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
    let F₀ : ℝ → ℝ → ℝ := fun χ _ ↦ 2 * χ
    let F₁ : ℝ → ℝ → ℝ := fun χ _ ↦ 2 * χ
    let x : ℝ → ℝ := fun _ ↦ 0
    let I : Finset (Fin 1) := ∅
    let E : Finset (Fin 1) := Finset.univ
    let s : ℝ := 1 / 2
    let T : ℝ := 1
    let ρ : ℝ := 1
    let ρ' : ℝ := 3 / 4
    let L : ℝ≥0 := 0
    let θ : coordSubspace b Iᶜ := ⟨1 / 128, by simp [I]⟩
    I.card + E.card = 1 ∧
      IsSwitchedBVPSol b F₀ F₁ s T I E 0 0 x ∧
      DynamicsSmoothness F₀ F₁ x s T ρ L ∧
      0 < ρ' ∧ ρ' < ρ ∧
      (coordBlock b E Iᶜ
        (stateFundamentalOp F₀ F₁ x s T ⟨by norm_num, by norm_num⟩ T)).IsInvertible ∧
      ¬ (‖perturbedIVPSol b F₀ F₁ x s T ρ' I θ T - x T‖ ≤
        Real.exp ((L : ℝ) * T) * ‖θ‖) := by
  intro b F₀ F₁ x I E s T ρ ρ' L θ
  have hx_sol : IsSwitchedBVPSol b F₀ F₁ s T I E 0 0 x := by
    refine ⟨contDiff_const.contDiffOn.absolutelyContinuousOnInterval,
      Filter.Eventually.of_forall fun t ↦ ?_, by ext; simp [I, x], by ext; simp [E, x]⟩
    simpa [x, switchedDynamics_def, F₀, F₁] using hasDerivAt_const t (0 : ℝ)
  have htube_lin : ∀ (a c : ℝ), a < c → ODE.IsTubeSmooth (fun _ χ : ℝ ↦ 2 * χ) x a c ρ L := by
    intro a c hac
    rw [ODE.isTubeSmooth_iff]
    refine ⟨continuousOn_const, hac, zero_lt_one,
      (contDiff_const.mul contDiff_snd).contDiffOn, fun t _ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hc : ∀ w ∈ closedBall (x t) ρ,
        ODE.tubeSpatialDeriv (fun _ χ : ℝ ↦ 2 * χ) x ρ t w =
          (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun w hw ↦ by
      rw [ODE.tubeSpatialDeriv_eq_fderiv_of_differentiableAt zero_lt_one hw
        (differentiableAt_id.const_mul 2)]
      exact ((hasFDerivAt_id w).const_mul (2 : ℝ)).fderiv
    rw [hc y₁ hy₁, hc y₂ hy₂, edist_self]; simp [L]
  have hds : DynamicsSmoothness F₀ F₁ x s T ρ L :=
    ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩,
      htube_lin 0 (min T (s + ρ)) (by norm_num [T, s, ρ]),
      htube_lin (max 0 (s - ρ)) T (by norm_num [T, s, ρ])⟩
  have hinv : (coordBlock b E Iᶜ
      (stateFundamentalOp F₀ F₁ x s T ⟨by norm_num, by norm_num⟩ T)).IsInvertible := by
    rcases stateFundamentalOp_isUnit ⟨by norm_num, by norm_num⟩ hds T with ⟨u, hu⟩
    let eΦ : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv :=
          { toFun := u.val, invFun := u.inv
            left_inv := fun z ↦ congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f z) u.inv_mul
            right_inv := fun z ↦ congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f z) u.mul_inv
            map_add' := u.val.map_add, map_smul' := u.val.map_smul }
        continuous_toFun := u.val.continuous, continuous_invFun := u.inv.continuous }
    let eI : coordSubspace b Iᶜ ≃L[ℝ] ℝ :=
      { toLinearEquiv :=
          { toFun := coordIncl b Iᶜ, invFun := coordProj b Iᶜ
            left_inv := coordProj_coordIncl_self b Iᶜ
            right_inv := fun z ↦ by
              have hadd := coordIncl_coordProj_add_compl b Iᶜ z
              have hz0 : coordProj b (Iᶜ : Finset (Fin 1))ᶜ z = 0 := by
                ext; simp [coordProj_apply_coe, show (Iᶜ : Finset (Fin 1))ᶜ = ∅ by simp [I]]
              rwa [hz0, map_zero, add_zero] at hadd
            map_add' := (coordIncl b Iᶜ).map_add, map_smul' := (coordIncl b Iᶜ).map_smul }
        continuous_toFun := (coordIncl b Iᶜ).continuous
        continuous_invFun := (coordProj b Iᶜ).continuous }
    let eE : ℝ ≃L[ℝ] coordSubspace b E :=
      { toLinearEquiv :=
          { toFun := coordProj b E, invFun := coordIncl b E
            left_inv := fun z ↦ by
              have hadd := coordIncl_coordProj_add_compl b E z
              have hz0 : coordProj b Eᶜ z = 0 := by
                ext; simp [coordProj_apply_coe, show Eᶜ = ∅ by simp [E]]
              rwa [hz0, map_zero, add_zero] at hadd
            right_inv := coordProj_coordIncl_self b E
            map_add' := (coordProj b E).map_add, map_smul' := (coordProj b E).map_smul }
        continuous_toFun := (coordProj b E).continuous
        continuous_invFun := (coordIncl b E).continuous }
    refine ⟨eI.trans (eΦ.trans eE), ?_⟩
    ext z
    have h_u : (u.val : ℝ →L[ℝ] ℝ) =
        stateFundamentalOp F₀ F₁ x s T ⟨by norm_num, by norm_num⟩ T := hu
    simp [eI, eΦ, eE, coordBlock_apply, h_u]
  let y : ℝ → ℝ := fun t ↦ (1 / 128 : ℝ) * Real.exp (2 * t)
  have hy_cont : Continuous y :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (2 * y t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact ((Real.hasDerivAt_exp (2 * t)).comp t hd1 |>.const_mul (1 / 128 : ℝ)).congr_deriv
      (by dsimp [y]; ring)
  have hβ_lin : ∀ a c : ℝ, ∀ p ∈ ODE.tubeSet x a c ρ',
      ‖fderiv ℝ (fun z : ℝ ↦ 2 * z) p.2‖ ≤ (2 : ℝ) := fun _ _ p _ ↦ by
    have hf : fderiv ℝ (fun z : ℝ ↦ 2 * z) p.2 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
      ((hasFDerivAt_id p.2).const_mul (2 : ℝ)).fderiv
    rw [hf, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hexp4 : Real.exp 4 < 81 := by
    have hpow : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [hpow]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)).trans_eq
      (by norm_num)
  have hξ_eq : x 0 + coordIncl b Iᶜ θ = 1 / 128 := by simp [x, θ]
  have hflow_ball₀ : ∀ t ∈ Icc (0 : ℝ) s,
      ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ' := by
    refine (ODE.tubeFlow_mem_ball_of_isTubeSmooth hds.tubeSmooth₀_left
      (by norm_num [ρ']) (by norm_num [ρ', ρ]) (hβ_lin 0 s)
      (fun t ht ↦ hx_sol.hasDerivAt_left hds ht) ⟨le_rfl, by norm_num [s]⟩ ?_).1
    rw [hξ_eq]
    have hnorm : ‖(1 / 128 : ℝ) - x 0‖ = 1 / 128 := by simp [x]
    have hexp2_lt : Real.exp 2 < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
    rw [hnorm, show 2 * 2 * (s - 0) = (2 : ℝ) by norm_num [s]]
    dsimp [ρ']; linarith
  have hy_left : EqOn y
      (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s ρ' 0 (x 0 + coordIncl b Iᶜ θ)) (Icc 0 s) :=
    ODE.eqOn_tubeFlow_of_hasDerivAt hds.tubeSmooth₀_left (by norm_num [ρ']) (by norm_num [ρ', ρ])
      ⟨le_rfl, by norm_num [s]⟩ hy_cont.continuousOn (by rw [hξ_eq]; simp [y])
      (fun t _ ↦ hy_deriv t) hflow_ball₀
  have hflow_ball₁ : ∀ t ∈ Icc s T,
      ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s (y s) t ∈ ball (x t) ρ' := by
    refine (ODE.tubeFlow_mem_ball_of_isTubeSmooth hds.tubeSmooth₁_right
      (by norm_num [ρ']) (by norm_num [ρ', ρ]) (hβ_lin s T)
      (fun t ht ↦ hx_sol.hasDerivAt_right hds ht) ⟨le_rfl, by norm_num [s, T]⟩ ?_).1
    have hys : ‖y s - x s‖ = (1 / 128 : ℝ) * Real.exp 1 := by
      rw [Real.norm_eq_abs, show x s = 0 from rfl, sub_zero, abs_of_pos (by dsimp [y]; positivity)]
      dsimp [y, s]; norm_num
    have hexp3_lt : Real.exp 3 < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
    rw [hys, mul_assoc, ← Real.exp_add, show 1 + 2 * 2 * (T - s) = (3 : ℝ) by norm_num [T, s]]
    dsimp [ρ']; linarith
  have hy_right : EqOn y (ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s T ρ' s (y s)) (Icc s T) :=
    ODE.eqOn_tubeFlow_of_hasDerivAt hds.tubeSmooth₁_right (by norm_num [ρ']) (by norm_num [ρ', ρ])
      ⟨le_rfl, by norm_num [s, T]⟩ hy_cont.continuousOn rfl (fun t _ ↦ hy_deriv t) hflow_ball₁
  have hy_term : perturbedIVPSol b F₀ F₁ x s T ρ' I θ T = y T := by
    rw [perturbedIVPSol_def, twoModeTubeFlow_eq_right F₀ F₁ x (by norm_num [s, T]) ρ'
      (x 0 + coordIncl b Iᶜ θ) (by norm_num [s, T]), (hy_left ⟨by norm_num [s], le_rfl⟩).symm]
    exact (hy_right ⟨by norm_num [s, T], le_rfl⟩).symm
  refine ⟨by simp [I, E], hx_sol, hds, by norm_num [ρ'], by norm_num [ρ', ρ], hinv, ?_⟩
  rw [hy_term, show ‖θ‖ = 1 / 128 by change ‖(1 / 128 : ℝ)‖ = 1 / 128; norm_num]
  have hyT_norm : ‖y T - x T‖ = (1 / 128 : ℝ) * Real.exp 2 := by
    rw [Real.norm_eq_abs, show x T = 0 from rfl, sub_zero, abs_of_pos (by dsimp [y]; positivity)]
    simp [y, T]
  rw [hyT_norm]
  simp only [L, NNReal.coe_zero, zero_mul, Real.exp_zero, one_mul, not_le]
  linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 2 by norm_num)]

end ExponentialRateErratum

end Papers.arxiv_2307_09722
