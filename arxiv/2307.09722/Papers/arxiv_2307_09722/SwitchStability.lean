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

public import Papers.arxiv_2307_09722.TerminalStability

import PaperLib.Analysis.Calculus.ContractionRoot
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Stability with Respect to the Switch Point

Formalization of Section 4 of William W. Hager,
*Extension of Switch Point Algorithm to Boundary-Value Problems* (`arXiv:2307.09722v1`):

1. **Perturbed-switch initial-value problem**:
   For a perturbed switch point `s' ∈ (0, T)` with `|s' - s| ≤ ρ`, `perturbedIVPSol b F₀ F₁ x s'
   T ρ' I θ` models `y_θ^+` (with `y^+ := y_0^+ = twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0)`):
   - `eqOn_unperturbedSwitchFlow_min`: `y^+(t) = x(t)` on `[0, min s s']`;
   - `norm_unperturbedSwitchFlow_sub_le`: `‖y^+(t) - x(t)‖ ≤ C₀ * |s' - s|`
     on `[0, T]` and trapping inside `ball (x t) ρ'`;
   - `norm_perturbedSwitchIVPSol_sub_unperturbed_le` (repaired `\label{yx+}`):
     `‖y_θ^+(t) - y^+(t)‖ ≤ exp (β * t) * ‖θ‖` on `[0, T]`;
   - `norm_perturbedSwitchIVPSol_sub_nominal_le`:
     `‖y_θ^+(t) - x(t)‖ ≤ C₀ * |s' - s| + exp (β * t) * ‖θ‖` on `[0, T]`.
2. **Variational propagator stability across perturbed switch points**:
   `norm_twoModeVariationalOp_switch_sub_le` establishes
   `‖Φ^+(T) - Φ(T)‖ ≤ C_Φ * |s' - s|` for both `s' ≥ s` and `s' < s`, yielding persistence of
   invertibility of `Φ_{EJ}^+(T)` with `‖Φ_{EJ}^+(T)⁻¹‖ ≤ 2 * γ` for `|s' - s|` small.
3. **Switch-point BVP stability (Lemma 2)**:
   `lemma_s_stability` proves existence of a neighborhood `ball s δ_s` of `s`, constants
   `c, c_x ≥ 0`, a tube radius `0 < ρ_u < ρ`, and a family `s' ↦ xs s'` of solutions to the
   perturbed-switch BVP satisfying `EqOn (xs s) x (Icc 0 T)`,
   `‖xs(s')_J(0) - x_J(0)‖ ≤ c * |s' - s|`, `‖xs(s')(t) - x(t)‖ ≤ c_x * |s' - s|`, and
   tube-localized uniqueness (`eqOn_perturbedIVPSol_of_isSwitchedBVPSol`).

## Main declarations

* `Papers.arxiv_2307_09722.DynamicsSmoothness.tubeSmooth_of_perturbed_switch`
* `Papers.arxiv_2307_09722.eqOn_unperturbedSwitchFlow_min`
* `Papers.arxiv_2307_09722.norm_unperturbedSwitchFlow_sub_le`
* `Papers.arxiv_2307_09722.norm_perturbedSwitchIVPSol_sub_unperturbed_le`
* `Papers.arxiv_2307_09722.norm_perturbedSwitchIVPSol_sub_nominal_le`
* `Papers.arxiv_2307_09722.norm_twoModeVariationalOp_switch_sub_le`
* `Papers.arxiv_2307_09722.eqOn_perturbedIVPSol_of_isSwitchedBVPSol`
* `Papers.arxiv_2307_09722.lemma_s_stability`

## Source correspondence

* `main.tex`, Section `\label{SSP}`:
  * `\label{IVP+}`, `\label{I-pert}`: `Papers.arxiv_2307_09722.eqOn_unperturbedSwitchFlow_min`.
  * `\label{E-pert}`: `Papers.arxiv_2307_09722.norm_unperturbedSwitchFlow_sub_le`.
  * `\label{yx+}`: `Papers.arxiv_2307_09722.norm_perturbedSwitchIVPSol_sub_unperturbed_le`.
  * `\label{ytheta+x}`: `Papers.arxiv_2307_09722.norm_perturbedSwitchIVPSol_sub_nominal_le`.
  * `\label{Phi+}`, `\label{ats+}`:
    `Papers.arxiv_2307_09722.norm_twoModeVariationalOp_switch_sub_le`.
  * Lemma `\label{s-stability}`: `Papers.arxiv_2307_09722.lemma_s_stability`,
    `Papers.arxiv_2307_09722.eqOn_perturbedIVPSol_of_isSwitchedBVPSol`.

## Formalization Notes

* In `\label{yx+}` (line 702 of `main.tex`), as in `\label{yx}`, the exponential rate is written
  with the spatial derivative Lipschitz constant `L` instead of the operator-norm bound `β` on
  `∇_x F_j`. `norm_perturbedSwitchIVPSol_sub_unperturbed_le` establishes the corrected bound
  `exp (β * t) * ‖θ‖`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

/-! ### 1. Tube Restriction and Propagator Subinterval Helpers -/

section SwitchWindowHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `s' ∈ (0, T)` satisfies `|s' - s| ≤ ρ`, then `[0, s']` and `[s', T]` lie inside the
`DynamicsSmoothness` tubes, yielding `ODE.IsTubeSmooth` for `F₀` on `[0, s']` and `F₁` on
`[s', T]`. -/
theorem DynamicsSmoothness.tubeSmooth_of_perturbed_switch
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s s' T ρ : ℝ} {L : ℝ≥0}
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hs'_pos : 0 < s') (hs'_lt : s' < T) (h_dist : |s' - s| ≤ ρ) :
    ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s' ρ L ∧
      ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s' T ρ L := by
  have hs'_le_min : s' ≤ min T (s + ρ) :=
    le_min hs'_lt.le (by linarith [(abs_le.mp h_dist).2])
  have hmax_le_s' : max 0 (s - ρ) ≤ s' :=
    max_le hs'_pos.le (by linarith [(abs_le.mp h_dist).1])
  exact ⟨hds.tubeSmooth₀.mono_time hs'_pos le_rfl hs'_le_min,
    hds.tubeSmooth₁.mono_time hs'_lt hmax_le_s' le_rfl⟩

private lemma perturbed_switch_tube_bounds
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s s' T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ) :
    ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s' ρ L ∧
      ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x s' T ρ L ∧
      (∀ p ∈ ODE.tubeSet x 0 s' ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β) ∧
      (∀ p ∈ ODE.tubeSet x s' T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β) := by
  obtain ⟨h₀_s', h₁_s'⟩ := hds.tubeSmooth_of_perturbed_switch hs'.1 hs'.2 h_dist
  have hs'_le_min : s' ≤ min T (s + ρ) :=
    le_min hs'.2.le (by linarith [(abs_le.mp h_dist).2])
  have hmax_le_s' : max 0 (s - ρ) ≤ s' :=
    max_le hs'.1.le (by linarith [(abs_le.mp h_dist).1])
  exact ⟨h₀_s', h₁_s',
    fun p hp ↦ hβ₀ p (ODE.tubeSet_mono_time le_rfl hs'_le_min hp),
    fun p hp ↦ hβ₁ p (ODE.tubeSet_mono_time hmax_le_s' le_rfl hp)⟩

/-- Restriction of `ODE.variationalPropagator` to a subinterval `[a', b'] ⊆ [a, b]` coincides with
the ambient propagator at all `t, u ∈ [a', b']`. -/
private lemma variationalPropagator_subinterval_eq [CompleteSpace V]
    {F : V → ℝ → V} {γ : ℝ → V} {a b a' b' : ℝ}
    (hab : a ≤ b) (ha'b' : a' ≤ b') (ha : a ≤ a') (hb : b' ≤ b)
    (hM : ContinuousOn (fun τ ↦ modeJacobian F (γ τ) τ) (Icc a b))
    {t u : ℝ} (ht : t ∈ Icc a' b') (hu : u ∈ Icc a' b') :
    ODE.variationalPropagator (fun τ χ ↦ F χ τ) γ a' b' ha'b' t u =
      ODE.variationalPropagator (fun τ χ ↦ F χ τ) γ a b hab t u := by
  let M : ℝ → V →L[ℝ] V := fun τ ↦ modeJacobian F (γ τ) τ
  have hM' : ContinuousOn M (Icc a' b') := hM.mono (Icc_subset_Icc ha hb)
  have hdiff := TauCeti.linearPropagator_sub_linearPropagator
    (TauCeti.continuous_extendIcc_of_continuousOn hab hM)
    (TauCeti.continuous_extendIcc_of_continuousOn ha'b' hM') t u
  have hzero : ∫ τ in u..t,
      TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) t τ *
        (TauCeti.extendIcc a' b' ha'b' M τ - TauCeti.extendIcc a b hab M τ) *
        TauCeti.linearPropagator (TauCeti.extendIcc a' b' ha'b' M) τ u = 0 := by
    have hcongr : ∫ τ in u..t,
        TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) t τ *
          (TauCeti.extendIcc a' b' ha'b' M τ - TauCeti.extendIcc a b hab M τ) *
          TauCeti.linearPropagator (TauCeti.extendIcc a' b' ha'b' M) τ u =
        ∫ _ in u..t, (0 : V →L[ℝ] V) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc a' b' := uIcc_subset_Icc hu ht hτ
      have hτ_ab : τ ∈ Icc a b := Icc_subset_Icc ha hb hτ'
      rw [TauCeti.extendIcc_of_mem ha'b' M hτ', TauCeti.extendIcc_of_mem hab M hτ_ab,
        sub_self, mul_zero, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Distance from the identity of `ODE.variationalPropagator` over `[u, t] ⊆ [a, b]`:
`‖Φ(t, u) - 1‖ ≤ β * |t - u| * exp (β * |t - u|)`. -/
private lemma norm_variationalPropagator_sub_one_le [CompleteSpace V]
    {F : V → ℝ → V} {γ : ℝ → V} {a b β t u : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn (fun τ ↦ modeJacobian F (γ τ) τ) (Icc a b))
    (hβ_nn : 0 ≤ β) (hβ : ∀ τ ∈ Icc a b, ‖modeJacobian F (γ τ) τ‖ ≤ β)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖ODE.variationalPropagator (fun τ χ ↦ F χ τ) γ a b hab t u - 1‖ ≤
      β * |t - u| * Real.exp (β * |t - u|) := by
  let M : ℝ → V →L[ℝ] V := fun τ ↦ modeJacobian F (γ τ) τ
  have hsub := ODE.norm_linearPropagator_extendIcc_sub_le (M₂ := fun _ ↦ 0)
    hab hM continuousOn_const hβ (fun _ _ ↦ by simpa using hβ_nn)
    (fun τ hτ ↦ by simpa using hβ τ hτ) hu ht
  have hext0 : TauCeti.extendIcc a b hab (fun _ : ℝ ↦ (0 : V →L[ℝ] V)) =
      fun _ : ℝ ↦ (0 : V →L[ℝ] V) := by
    ext τ v
    simp [TauCeti.extendIcc_apply]
  have hzero : TauCeti.linearPropagator
      (TauCeti.extendIcc a b hab (fun _ : ℝ ↦ (0 : V →L[ℝ] V))) t u = 1 := by
    rw [hext0]
    simp
  rw [hzero] at hsub
  exact hsub

/-- Sharp `β`-Lipschitz estimate comparing `ODE.tubeCutField` at `z` against the center evaluation
`F (x τ) τ` (without the factor `2` of general radial retraction, since radial retraction is
`1`-Lipschitz relative to the center). -/
private lemma norm_tubeCutField_sub_center_le {F : V → ℝ → V} {x : ℝ → V}
    {a b ρ ρ' β : ℝ} {L : ℝ≥0}
    (h : ODE.IsTubeSmooth (fun τ χ ↦ F χ τ) x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ ODE.tubeSet x a b ρ', ‖fderiv ℝ (fun y ↦ F y p.1) p.2‖ ≤ β)
    {τ : ℝ} (hτ : τ ∈ Icc a b) (z : V) :
    ‖ODE.tubeCutField (fun r χ ↦ F χ r) x ρ' τ z - F (x τ) τ‖ ≤ β * ‖z - x τ‖ := by
  have hreg := (h.continuousOn_tubeSpatialDeriv_of_lt hρ').2
  have hβ_nn : 0 ≤ β := (norm_nonneg _).trans (hβ (τ, x τ) ⟨hτ, mem_closedBall_self hρ'₀.le⟩)
  let w := TauCeti.centeredRadialRetraction (x τ) ρ' z
  have hw_mem : w ∈ closedBall (x τ) ρ' :=
    TauCeti.centeredRadialRetraction_mem_closedBall hρ'₀.le z
  have hmvt := (convex_closedBall (x τ) ρ').norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y ↦ F y τ)
    (fun y hy ↦ (hreg (τ, y) ⟨hτ, hy⟩).hasFDerivWithinAt)
    (fun y hy ↦ hβ (τ, y) ⟨hτ, hy⟩) (mem_closedBall_self hρ'₀.le) hw_mem
  have hw_dist : ‖w - x τ‖ ≤ ‖z - x τ‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    simp [w, TauCeti.dist_centeredRadialRetraction hρ'₀.le]
  rw [ODE.tubeCutField_apply]
  exact hmvt.trans (mul_le_mul_of_nonneg_left hw_dist hβ_nn)

end SwitchWindowHelpers

/-! ### 2. Perturbed-Switch Flow `y^+`, `y_θ^+`, and Quantitative Bounds -/

section PerturbedSwitchFlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For any `s' ∈ (0, T)` with `|s' - s| ≤ ρ` and any `0 < ρ' < ρ`, the unperturbed-IC switched
tube flow `y^+ := twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0)` coincides with the nominal state `x` on
`[0, min s s']`. -/
theorem eqOn_unperturbedSwitchFlow_min [CompleteSpace V]
    {n : ℕ} {b : Module.Basis (Fin n) ℝ V}
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s s' T ρ ρ' : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ) :
    EqOn (twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0)) x (Icc 0 (min s s')) := by
  obtain ⟨h₀_s', _⟩ := hds.tubeSmooth_of_perturbed_switch hs'.1 hs'.2 h_dist
  obtain ⟨β₀, _, hβ₀⟩ := h₀_s'.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  let s_min := min s s'
  have hs_min_pos : 0 < s_min := lt_min hds.hs_mem.1 hs'.1
  have hs_min_le_s : s_min ≤ s := min_le_left s s'
  have hs_min_le_s' : s_min ≤ s' := min_le_right s s'
  have h₀_min : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 s_min ρ L :=
    h₀_s'.mono_time hs_min_pos le_rfl hs_min_le_s'
  have hx_sol_min : ∀ t ∈ Ioo 0 s_min, HasDerivAt x (F₀ (x t) t) t :=
    fun t ht ↦ hx.hasDerivAt_left hds ⟨ht.1, ht.2.trans_le hs_min_le_s⟩
  let φ_s' := ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 (x 0)
  have hφ_cont : ContinuousOn φ_s' (Icc 0 s_min) :=
    (ODE.continuousOn_tubeFlow h₀_s' hρ'₀ hρ' hβ₀ ⟨le_rfl, hs'.1.le⟩ (x 0)).mono
      (Icc_subset_Icc_right hs_min_le_s')
  have hφ_init : φ_s' 0 = x 0 :=
    ODE.tubeFlow_init (fun τ χ ↦ F₀ χ τ) x ⟨le_rfl, hs'.1.le⟩ (x 0)
  have hF_lip := ODE.lipschitzOn_tubeCutField h₀_s' hρ'₀ hρ' hβ₀
  have hgr : ∀ t ∈ Icc 0 s_min, ‖φ_s' t - x t‖ ≤ 0 := fun t ht ↦ by
    have hg := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun τ ↦ φ_s' τ - x τ)
      (f' := fun τ ↦ ODE.tubeCutField (fun r χ ↦ F₀ χ r) x ρ' τ (φ_s' τ) -
        ODE.tubeCutField (fun r χ ↦ F₀ χ r) x ρ' τ (x τ))
      (a := 0) (b := s_min) (t₀ := 0) (δ := 0) (K := 2 * β₀) (ε := 0)
      ⟨le_rfl, hs_min_pos.le⟩
      (hφ_cont.sub h₀_min.continuousOn_center)
      (fun τ hτ ↦ by
        have hτ_s' : τ ∈ Ioo 0 s' := ⟨hτ.1, hτ.2.trans_le hs_min_le_s'⟩
        have hd_φ := ODE.hasDerivAt_tubeFlow h₀_s' hρ'₀ hρ' hβ₀ ⟨le_rfl, hs'.1.le⟩ (x 0) hτ_s'
        have hd_x : HasDerivAt x
            (ODE.tubeCutField (fun r χ ↦ F₀ χ r) x ρ' τ (x τ)) τ := by
          rw [ODE.tubeCutField_eq_of_mem_closedBall (mem_closedBall_self hρ'₀.le)]
          exact hx_sol_min τ hτ
        exact hd_φ.sub hd_x)
      (by simp [hφ_init])
      (fun τ hτ ↦ by
        rw [add_zero]
        exact hF_lip τ ⟨hτ.1.le, hτ.2.le.trans hs_min_le_s'⟩ _ _)
      t ht
    simpa only [gronwallBound_ε0_δ0] using hg
  intro t ht
  rw [twoModeTubeFlow_eq_left F₀ F₁ x s' T ρ' (x 0) (ht.2.trans hs_min_le_s')]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (hgr t ht))

/-- If `M_F ≥ 0` bounds `‖F₀ χ t‖` and `‖F₁ χ t‖` on the `ρ'`-tubes (`0 < ρ' < ρ`) and
`2 * M_F * |s' - s| * exp (β * T) < ρ'`, then the unperturbed-IC switched tube flow
`y^+ := twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0)` stays strictly inside `ball (x t) ρ'` on `[0, T]`
and satisfies `‖y^+(t) - x(t)‖ ≤ 2 * M_F * exp (β * T) * |s' - s|` for all `t ∈ [0, T]`. -/
theorem norm_unperturbedSwitchFlow_sub_le [CompleteSpace V]
    {n : ℕ} {b : Module.Basis (Fin n) ℝ V}
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s s' T ρ ρ' β M_F : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β) (hM_nn : 0 ≤ M_F)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    (hM₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖F₀ p.2 p.1‖ ≤ M_F)
    (hM₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖F₁ p.2 p.1‖ ≤ M_F)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ)
    (h_small : 2 * M_F * |s' - s| * Real.exp (β * T) < ρ') :
    (∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t ∈ ball (x t) ρ') ∧
      ∀ t ∈ Icc 0 T,
        ‖twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t - x t‖ ≤
          2 * M_F * Real.exp (β * T) * |s' - s| := by
  classical
  have hT_nn : 0 ≤ T := hds.hs_mem.1.le.trans hds.hs_mem.2.le
  obtain ⟨h₀_s', h₁_s', hβ₀_s', hβ₁_s'⟩ :=
    perturbed_switch_tube_bounds hds hβ₀ hβ₁ hs' h_dist
  have hs'_le_min : s' ≤ min T (s + ρ) :=
    le_min hs'.2.le (by linarith [(abs_le.mp h_dist).2])
  have hmax_le_s' : max 0 (s - ρ) ≤ s' :=
    max_le hs'.1.le (by linarith [(abs_le.mp h_dist).1])
  have hs_le_min : s ≤ min T (s + ρ) :=
    le_min hds.hs_mem.2.le (by linarith [hds.radius_pos])
  have hmax_le_s : max 0 (s - ρ) ≤ s :=
    max_le hds.hs_mem.1.le (by linarith [hds.radius_pos])
  let y_plus := twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0)
  have hy_cont : ContinuousOn y_plus (Icc 0 T) :=
    continuousOn_twoModeTubeFlow hs' h₀_s' h₁_s' hρ'₀ hρ' hβ₀_s' hβ₁_s' (x 0)
  have heq_min := eqOn_unperturbedSwitchFlow_min hx hds hρ'₀ hρ' hs' h_dist
  let t_min := min s s'
  let t_max := max s s'
  have ht_min_pos : 0 < t_min := lt_min hds.hs_mem.1 hs'.1
  have ht_max_lt : t_max < T := max_lt hds.hs_mem.2 hs'.2
  have ht_min_le_max : t_min ≤ t_max := (min_le_left s s').trans (le_max_left s s')
  have hcut₀_bd : ∀ τ ∈ Icc 0 (min T (s + ρ)), ∀ z : V,
      ‖ODE.tubeCutField (fun r χ ↦ F₀ χ r) x ρ' τ z‖ ≤ M_F := fun τ hτ z ↦
    hM₀ (τ, TauCeti.centeredRadialRetraction (x τ) ρ' z)
      ⟨hτ, TauCeti.centeredRadialRetraction_mem_closedBall hρ'₀.le z⟩
  have hcut₁_bd : ∀ τ ∈ Icc (max 0 (s - ρ)) T, ∀ z : V,
      ‖ODE.tubeCutField (fun r χ ↦ F₁ χ r) x ρ' τ z‖ ≤ M_F := fun τ hτ z ↦
    hM₁ (τ, TauCeti.centeredRadialRetraction (x τ) ρ' z)
      ⟨hτ, TauCeti.centeredRadialRetraction_mem_closedBall hρ'₀.le z⟩
  have hmid_bd : ∀ t ∈ Icc t_min t_max, ‖y_plus t - x t‖ ≤ 2 * M_F * |s' - s| := by
    rcases eq_or_lt_of_le ht_min_le_max with heq_ss' | hlt_ss'
    · intro t ht
      have ht_eq : t = t_min := le_antisymm (ht.2.trans heq_ss'.symm.le) ht.1
      dsimp only [y_plus]
      rw [ht_eq, heq_min ⟨ht_min_pos.le, le_rfl⟩, sub_self, norm_zero]
      positivity
    · intro t ht
      have hy_tmin : y_plus t_min - x t_min = 0 :=
        sub_eq_zero.mpr (heq_min ⟨ht_min_pos.le, le_rfl⟩)
      have hderiv_diff : ∀ τ ∈ Ioo t_min t_max,
          ∃ v : V, HasDerivAt (fun r ↦ y_plus r - x r) v τ ∧ ‖v‖ ≤ 2 * M_F := by
        intro τ hτ
        rcases lt_or_ge s s' with hss' | hs's
        · have hτ_ss' : τ ∈ Ioo s s' := by
            simpa [t_min, t_max, min_eq_left hss'.le, max_eq_right hss'.le] using hτ
          have hd_y : HasDerivAt y_plus
              (ODE.tubeCutField (fun r χ ↦ F₀ χ r) x ρ' τ
                (ODE.tubeFlow (fun r χ ↦ F₀ χ r) x 0 s' ρ' 0 (x 0) τ)) τ := by
            have hd0 := ODE.hasDerivAt_tubeFlow h₀_s' hρ'₀ hρ' hβ₀_s'
              ⟨le_rfl, hs'.1.le⟩ (x 0) ⟨hds.hs_mem.1.trans hτ_ss'.1, hτ_ss'.2⟩
            refine hd0.congr_of_eventuallyEq ?_
            filter_upwards [Iio_mem_nhds hτ_ss'.2] with r hr
            exact twoModeTubeFlow_eq_left F₀ F₁ x s' T ρ' (x 0) hr.le
          have hd_x : HasDerivAt x (F₁ (x τ) τ) τ :=
            hx.hasDerivAt_right hds ⟨hτ_ss'.1, hτ_ss'.2.trans hs'.2⟩
          have hb1 := hcut₀_bd τ ⟨(hds.hs_mem.1.trans hτ_ss'.1).le,
            hτ_ss'.2.le.trans hs'_le_min⟩
            (ODE.tubeFlow (fun r χ ↦ F₀ χ r) x 0 s' ρ' 0 (x 0) τ)
          have hb2 := hM₁ (τ, x τ) ⟨⟨hmax_le_s.trans hτ_ss'.1.le,
            (hτ_ss'.2.trans hs'.2).le⟩, mem_closedBall_self hρ'₀.le⟩
          exact ⟨_, hd_y.sub hd_x, (norm_sub_le _ _).trans (by linarith)⟩
        · have hτ_s's : τ ∈ Ioo s' s := by
            simpa [t_min, t_max, min_eq_right hs's, max_eq_left hs's] using hτ
          have hd_y : HasDerivAt y_plus
              (ODE.tubeCutField (fun r χ ↦ F₁ χ r) x ρ' τ
                (ODE.tubeFlow (fun r χ ↦ F₁ χ r) x s' T ρ' s'
                  (ODE.tubeFlow (fun r χ ↦ F₀ χ r) x 0 s' ρ' 0 (x 0) s') τ)) τ := by
            have hd1 := ODE.hasDerivAt_tubeFlow h₁_s' hρ'₀ hρ' hβ₁_s'
              ⟨le_rfl, hs'.2.le⟩
              (ODE.tubeFlow (fun r χ ↦ F₀ χ r) x 0 s' ρ' 0 (x 0) s')
              ⟨hτ_s's.1, hτ_s's.2.trans hds.hs_mem.2⟩
            refine hd1.congr_of_eventuallyEq ?_
            filter_upwards [Ioi_mem_nhds hτ_s's.1] with r hr
            exact twoModeTubeFlow_eq_right F₀ F₁ x hs'.2.le ρ' (x 0) hr.le
          have hd_x : HasDerivAt x (F₀ (x τ) τ) τ :=
            hx.hasDerivAt_left hds ⟨hs'.1.trans hτ_s's.1, hτ_s's.2⟩
          have hb1 := hcut₁_bd τ ⟨hmax_le_s'.trans hτ_s's.1.le,
            (hτ_s's.2.trans hds.hs_mem.2).le⟩
            (ODE.tubeFlow (fun r χ ↦ F₁ χ r) x s' T ρ' s'
              (ODE.tubeFlow (fun r χ ↦ F₀ χ r) x 0 s' ρ' 0 (x 0) s') τ)
          have hb2 := hM₀ (τ, x τ) ⟨⟨(hs'.1.trans hτ_s's.1).le,
            hτ_s's.2.le.trans hs_le_min⟩, mem_closedBall_self hρ'₀.le⟩
          exact ⟨_, hd_y.sub hd_x, (norm_sub_le _ _).trans (by linarith)⟩
      have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun r ↦ y_plus r - x r)
        (f' := fun r ↦ if hr : r ∈ Ioo t_min t_max then (hderiv_diff r hr).choose else 0)
        (a := t_min) (b := t_max) (t₀ := t_min) (δ := 0) (K := 0) (ε := 2 * M_F)
        ⟨le_rfl, ht_min_le_max⟩
        ((hy_cont.sub hds.continuousOn_x).mono
          (Icc_subset_Icc ht_min_pos.le ht_max_lt.le))
        (fun τ hτ ↦ by
          rw [dite_eq_left hτ]
          exact (hderiv_diff τ hτ).choose_spec.1)
        (by rw [hy_tmin, norm_zero])
        (fun τ hτ ↦ by
          rw [zero_mul, zero_add, dite_eq_left hτ]
          exact (hderiv_diff τ hτ).choose_spec.2)
        t ht
      have hlen : t_max - t_min = |s' - s| := by
        rcases le_total s s' with hss' | hs's
        · simp [t_min, t_max, min_eq_left hss', max_eq_right hss',
            abs_of_nonneg (sub_nonneg.mpr hss')]
        · rw [abs_sub_comm]
          simp [t_min, t_max, min_eq_right hs's, max_eq_left hs's,
            abs_of_nonneg (sub_nonneg.mpr hs's)]
      have ht_sub : |t - t_min| ≤ |s' - s| := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), ← hlen]
        linarith [ht.2]
      calc ‖y_plus t - x t‖
          ≤ gronwallBound 0 0 (2 * M_F) |t - t_min| := hgr
        _ ≤ (2 * M_F) * |t - t_min| * Real.exp (0 * |t - t_min|) :=
            TauCeti.gronwallBound_zero_le_mul_exp le_rfl (by positivity)
        _ = 2 * M_F * |t - t_min| := by simp
        _ ≤ 2 * M_F * |s' - s| := by gcongr
  have hright_bd : ∀ t ∈ Icc t_max T,
      ‖y_plus t - x t‖ ≤ 2 * M_F * Real.exp (β * T) * |s' - s| := by
    intro t ht
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun r ↦ y_plus r - x r)
      (f' := fun r ↦ ODE.tubeCutField (fun τ χ ↦ F₁ χ τ) x ρ' r (y_plus r) - F₁ (x r) r)
      (a := t_max) (b := T) (t₀ := t_max) (δ := 2 * M_F * |s' - s|) (K := β) (ε := 0)
      ⟨le_rfl, ht_max_lt.le⟩
      ((hy_cont.sub hds.continuousOn_x).mono
        (Icc_subset_Icc (ht_min_pos.le.trans ht_min_le_max) le_rfl))
      (fun τ hτ ↦ by
        have hτ_s' : s' < τ := (le_max_right s s').trans_lt hτ.1
        have hd1 := ODE.hasDerivAt_tubeFlow h₁_s' hρ'₀ hρ' hβ₁_s' ⟨le_rfl, hs'.2.le⟩
          (ODE.tubeFlow (fun r χ ↦ F₀ χ r) x 0 s' ρ' 0 (x 0) s') ⟨hτ_s', hτ.2⟩
        have hd_y : HasDerivAt y_plus
            (ODE.tubeCutField (fun r χ ↦ F₁ χ r) x ρ' τ (y_plus τ)) τ := by
          refine (hd1.congr_of_eventuallyEq ?_).congr_deriv ?_
          · filter_upwards [Ioi_mem_nhds hτ_s'] with r hr
            exact twoModeTubeFlow_eq_right F₀ F₁ x hs'.2.le ρ' (x 0) hr.le
          · dsimp only [y_plus]
            rw [twoModeTubeFlow_eq_right F₀ F₁ x hs'.2.le ρ' (x 0) hτ_s'.le]
        exact hd_y.sub (hx.hasDerivAt_right hds ⟨(le_max_left s s').trans_lt hτ.1, hτ.2⟩))
      (hmid_bd t_max ⟨ht_min_le_max, le_rfl⟩)
      (fun τ hτ ↦ by
        rw [add_zero]
        exact norm_tubeCutField_sub_center_le h₁_s' hρ'₀ hρ' hβ₁_s'
          ⟨(le_max_right s s').trans hτ.1.le, hτ.2.le⟩ (y_plus τ))
      t ht
    rw [gronwallBound_ε0, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hgr
    have hexp : Real.exp (β * (t - t_max)) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [ht.2, ht_min_pos, ht_min_le_max]) hβ_nn)
    calc ‖y_plus t - x t‖
        ≤ 2 * M_F * |s' - s| * Real.exp (β * (t - t_max)) := hgr
      _ ≤ 2 * M_F * |s' - s| * Real.exp (β * T) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 * M_F * Real.exp (β * T) * |s' - s| := by ring
  have hall_bd : ∀ t ∈ Icc 0 T,
      ‖y_plus t - x t‖ ≤ 2 * M_F * Real.exp (β * T) * |s' - s| := by
    intro t ht
    rcases le_or_gt t t_min with ht1 | ht1
    · dsimp only [y_plus]
      rw [heq_min ⟨ht.1, ht1⟩, sub_self, norm_zero]
      positivity
    · rcases le_or_gt t t_max with ht2 | ht2
      · have hexp1 : 1 ≤ Real.exp (β * T) := Real.one_le_exp (by positivity)
        calc ‖y_plus t - x t‖ ≤ 2 * M_F * |s' - s| := hmid_bd t ⟨ht1.le, ht2⟩
          _ = 2 * M_F * 1 * |s' - s| := by ring
          _ ≤ 2 * M_F * Real.exp (β * T) * |s' - s| := by gcongr
      · exact hright_bd t ⟨ht2.le, ht.2⟩
  refine ⟨fun t ht ↦ ?_, hall_bd⟩
  rw [mem_ball, dist_eq_norm]
  exact (hall_bd t ht).trans_lt (by simpa only [mul_right_comm] using h_small)

/-- Helper: when `y^+` stays inside `ball (x t) ρ''` (`0 < ρ'' < ρ' < ρ`) and
`‖θ‖ * exp (2 * β * T) < ρ' - ρ''`, `y_θ^+ := perturbedIVPSol b F₀ F₁ x s' T ρ' I θ` stays inside
`ball (x t) ρ'` on `[0, T]`. -/
private lemma perturbedSwitchIVPSol_mem_ball [CompleteSpace V]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s s' T ρ ρ' ρ'' β : ℝ} {L : ℝ≥0}
    (I : Finset (Fin n))
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ''₀ : 0 < ρ'') (hρ'' : ρ'' < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ)
    (hy_mem : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t ∈ ball (x t) ρ'')
    {θ : coordSubspace b Iᶜ} (hθ : ‖θ‖ * Real.exp (2 * β * T) < ρ' - ρ'') :
    ∀ t ∈ Icc 0 T, perturbedIVPSol b F₀ F₁ x s' T ρ' I θ t ∈ ball (x t) ρ' := by
  have hρ'₀ : 0 < ρ' := hρ''₀.trans hρ''
  obtain ⟨h₀_s', h₁_s', hβ₀_s', hβ₁_s'⟩ :=
    perturbed_switch_tube_bounds hds hβ₀ hβ₁ hs' h_dist
  let ξ := x 0 + coordIncl b Iᶜ θ
  have hF₀_cont := ODE.continuousOn_tubeCutField h₀_s'.continuousOn_center hρ'₀.le
    (h₀_s'.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
  have hF₀_lip := ODE.lipschitzOn_tubeCutField h₀_s' hρ'₀ hρ' hβ₀_s'
  have hF₁_cont := ODE.continuousOn_tubeCutField h₁_s'.continuousOn_center hρ'₀.le
    (h₁_s'.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
  have hF₁_lip := ODE.lipschitzOn_tubeCutField h₁_s' hρ'₀ hρ' hβ₁_s'
  have hξ_diff : dist ξ (x 0) = ‖θ‖ := by
    simp [ξ, dist_eq_norm]
  intro t ht
  rcases le_or_gt t s' with hts' | hs't
  · rw [perturbedIVPSol_def, twoModeTubeFlow_eq_left F₀ F₁ x s' T ρ' ξ hts']
    have hd0 := ODE.dist_nonautFlow_self_le ⟨le_rfl, hs'.1.le⟩ ⟨ht.1, hts'⟩
      hF₀_cont hF₀_lip ξ (x 0)
    rw [← ODE.tubeFlow_def, ← ODE.tubeFlow_def, hξ_diff, sub_zero, abs_of_nonneg ht.1] at hd0
    have hexp : Real.exp (2 * β * t) ≤ Real.exp (2 * β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have hlt_diff : dist (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 ξ t)
        (twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t) < ρ' - ρ'' := by
      rw [twoModeTubeFlow_eq_left F₀ F₁ x s' T ρ' (x 0) hts']
      exact hd0.trans_lt ((mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_lt hθ)
    have hy_lt : dist (twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t) (x t) < ρ'' :=
      mem_ball.mp (hy_mem t ht)
    rw [mem_ball]
    exact (dist_triangle _ (twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t) (x t)).trans_lt
      (by linarith)
  · rw [perturbedIVPSol_def, twoModeTubeFlow_eq_right F₀ F₁ x hs'.2.le ρ' ξ hs't.le]
    have hd_s' := ODE.dist_nonautFlow_self_le ⟨le_rfl, hs'.1.le⟩ ⟨hs'.1.le, le_rfl⟩
      hF₀_cont hF₀_lip ξ (x 0)
    rw [← ODE.tubeFlow_def, ← ODE.tubeFlow_def, hξ_diff, sub_zero, abs_of_nonneg hs'.1.le] at hd_s'
    have hd1 := ODE.dist_nonautFlow_self_le ⟨le_rfl, hs'.2.le⟩ ⟨hs't.le, ht.2⟩
      hF₁_cont hF₁_lip
      (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 ξ s')
      (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 (x 0) s')
    rw [← ODE.tubeFlow_def, ← ODE.tubeFlow_def, abs_of_nonneg (sub_nonneg.mpr hs't.le)] at hd1
    have hexp_sum : Real.exp (2 * β * s') * Real.exp (2 * β * (t - s')) ≤
        Real.exp (2 * β * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hlt_diff : dist
        (ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s' T ρ' s'
          (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 ξ s') t)
        (twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t) < ρ' - ρ'' := by
      rw [twoModeTubeFlow_eq_right F₀ F₁ x hs'.2.le ρ' (x 0) hs't.le]
      calc _ ≤ dist (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 ξ s')
              (ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 (x 0) s') *
              Real.exp (2 * β * (t - s')) := hd1
        _ ≤ (‖θ‖ * Real.exp (2 * β * s')) * Real.exp (2 * β * (t - s')) :=
            mul_le_mul_of_nonneg_right hd_s' (Real.exp_pos _).le
        _ = ‖θ‖ * (Real.exp (2 * β * s') * Real.exp (2 * β * (t - s'))) := by ring
        _ ≤ ‖θ‖ * Real.exp (2 * β * T) := mul_le_mul_of_nonneg_left hexp_sum (norm_nonneg _)
        _ < ρ' - ρ'' := hθ
    have hy_lt : dist (twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t) (x t) < ρ'' :=
      mem_ball.mp (hy_mem t ht)
    rw [mem_ball]
    exact (dist_triangle _ (twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t) (x t)).trans_lt
      (by linarith)

/-- When `y^+` stays in `ball (x t) ρ''` (`0 < ρ'' < ρ' < ρ`) and
`‖θ‖ * exp (2 * β * T) < ρ' - ρ''`, `y_θ^+ := perturbedIVPSol b F₀ F₁ x s' T ρ' I θ` stays in
`ball (x t) ρ'`, solves the `s'`-switched ODE a.e. on `[0, T]`, and satisfies
`‖y_θ^+(t) - y^+(t)‖ ≤ exp (β * t) * ‖θ‖` for all `t ∈ [0, T]`. -/
theorem norm_perturbedSwitchIVPSol_sub_unperturbed_le
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s s' T ρ ρ' ρ'' β : ℝ} {L : ℝ≥0}
    (I : Finset (Fin n))
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ''₀ : 0 < ρ'') (hρ'' : ρ'' < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ)
    (hy_mem : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t ∈ ball (x t) ρ'')
    {θ : coordSubspace b Iᶜ} (hθ : ‖θ‖ * Real.exp (2 * β * T) < ρ' - ρ'') :
    (∀ t ∈ Icc 0 T, perturbedIVPSol b F₀ F₁ x s' T ρ' I θ t ∈ ball (x t) ρ') ∧
      (∀ t ∈ Icc 0 T,
        ‖perturbedIVPSol b F₀ F₁ x s' T ρ' I θ t -
            twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t‖ ≤
          Real.exp (β * t) * ‖θ‖) ∧
      AbsolutelyContinuousOnInterval (perturbedIVPSol b F₀ F₁ x s' T ρ' I θ) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (perturbedIVPSol b F₀ F₁ x s' T ρ' I θ)
          (switchedDynamics F₀ F₁ s' (perturbedIVPSol b F₀ F₁ x s' T ρ' I θ t) t) t := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hρ'₀ : 0 < ρ' := hρ''₀.trans hρ''
  obtain ⟨h₀_s', h₁_s', hβ₀_s', hβ₁_s'⟩ :=
    perturbed_switch_tube_bounds hds hβ₀ hβ₁ hs' h_dist
  have hmemθ := perturbedSwitchIVPSol_mem_ball b I hds hρ''₀ hρ'' hρ' hβ_nn
    hβ₀ hβ₁ hs' h_dist hy_mem hθ
  have hmem₀ : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t ∈ ball (x t) ρ' :=
    fun t ht ↦ ball_subset_ball hρ''.le (hy_mem t ht)
  obtain ⟨hac, hae⟩ := twoModeTubeFlow_ac_ae_deriv hs' h₀_s' h₁_s' hρ'₀ hρ' hβ₀_s' hβ₁_s' hmemθ
  refine ⟨hmemθ, fun t ht ↦ ?_, hac, hae⟩
  have hsub := norm_twoModeTubeFlow_sub_le hs' h₀_s' h₁_s' hρ'₀ hρ' hβ₀_s' hβ₁_s' hmem₀ hmemθ t ht
  simpa [perturbedIVPSol_def, add_sub_cancel_left, norm_coordIncl] using hsub

/-- Combined switch and initial-condition perturbation bound:
`‖y_θ^+(t) - x(t)‖ ≤ 2 * M_F * exp (β * T) * |s' - s| + exp (β * t) * ‖θ‖` for all `t ∈ [0, T]`. -/
theorem norm_perturbedSwitchIVPSol_sub_nominal_le
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s s' T ρ ρ' ρ'' β M_F : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ''₀ : 0 < ρ'') (hρ'' : ρ'' < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β) (hM_nn : 0 ≤ M_F)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    (hM₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖F₀ p.2 p.1‖ ≤ M_F)
    (hM₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖F₁ p.2 p.1‖ ≤ M_F)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ)
    (h_small : 2 * M_F * |s' - s| * Real.exp (β * T) < ρ'')
    {θ : coordSubspace b Iᶜ} (hθ : ‖θ‖ * Real.exp (2 * β * T) < ρ' - ρ'') :
    ∀ t ∈ Icc 0 T,
      ‖perturbedIVPSol b F₀ F₁ x s' T ρ' I θ t - x t‖ ≤
        2 * M_F * Real.exp (β * T) * |s' - s| + Real.exp (β * t) * ‖θ‖ := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hρ'₀ : 0 < ρ' := hρ''₀.trans hρ''
  have h_small' : 2 * M_F * |s' - s| * Real.exp (β * T) < ρ' := h_small.trans hρ''
  have hy_bd := (norm_unperturbedSwitchFlow_sub_le hx hds hρ'₀ hρ' hβ_nn hM_nn
    hβ₀ hβ₁ hM₀ hM₁ hs' h_dist h_small').2
  have hy_mem'' : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t ∈ ball (x t) ρ'' := by
    intro t ht
    rw [mem_ball, dist_eq_norm]
    exact (hy_bd t ht).trans_lt (by simpa only [mul_right_comm] using h_small)
  have hyθ_bd := (norm_perturbedSwitchIVPSol_sub_unperturbed_le b I hds hρ''₀ hρ'' hρ' hβ_nn
    hβ₀ hβ₁ hs' h_dist hy_mem'' hθ).2.1
  intro t ht
  calc ‖perturbedIVPSol b F₀ F₁ x s' T ρ' I θ t - x t‖
      = ‖(twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t - x t) +
          (perturbedIVPSol b F₀ F₁ x s' T ρ' I θ t -
            twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t)‖ := by congr 1; abel
    _ ≤ ‖twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t - x t‖ +
          ‖perturbedIVPSol b F₀ F₁ x s' T ρ' I θ t -
            twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t‖ := norm_add_le _ _
    _ ≤ 2 * M_F * Real.exp (β * T) * |s' - s| + Real.exp (β * t) * ‖θ‖ :=
        add_le_add (hy_bd t ht) (hyθ_bd t ht)

end PerturbedSwitchFlow

/-! ### 3. Fundamental Variational Operator Stability -/

section SwitchVariationalStability

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For `s' ∈ (0, T)` with `|s' - s| ≤ ρ` and `2 * M_F * |s' - s| * exp (β * T) < ρ'`, the
unperturbed-IC switched variational operator
`Φ^+(T) := twoModeVariationalOp F₀ F₁ x s' T ρ' hs' (x 0)` satisfies
`‖Φ^+(T) - Φ(T)‖ ≤ C_Φ * |s' - s|` uniformly for both `s' ≥ s` and `s' < s`. -/
theorem norm_twoModeVariationalOp_switch_sub_le [CompleteSpace V]
    {n : ℕ} {b : Module.Basis (Fin n) ℝ V}
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s s' T ρ ρ' β M_F : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β) (hM_nn : 0 ≤ M_F)
    (hβ₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β)
    (hβ₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β)
    (hM₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖F₀ p.2 p.1‖ ≤ M_F)
    (hM₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖F₁ p.2 p.1‖ ≤ M_F)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ)
    (h_small : 2 * M_F * |s' - s| * Real.exp (β * T) < ρ') :
    ‖twoModeVariationalOp F₀ F₁ x s' T ρ' (Ioo_subset_Icc_self hs') (x 0) -
        stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T‖ ≤
      (2 * β + 2 * (L : ℝ) * M_F * T) * Real.exp (4 * β * T) * |s' - s| := by
  have hs := hds.hs_mem
  have hT_nn : 0 ≤ T := hs.1.le.trans hs.2.le
  obtain ⟨h₀_s', h₁_s', hβ₀_s', hβ₁_s'⟩ :=
    perturbed_switch_tube_bounds hds hβ₀ hβ₁ hs' h_dist
  obtain ⟨hy_ball, hy_bd⟩ := norm_unperturbedSwitchFlow_sub_le hx hds hρ'₀ hρ' hβ_nn hM_nn
    hβ₀ hβ₁ hM₀ hM₁ hs' h_dist h_small
  let y_plus := twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0)
  have hs_le_min : s ≤ min T (s + ρ) :=
    le_min hs.2.le (by linarith [hds.radius_pos])
  have hmax_le_s : max 0 (s - ρ) ≤ s :=
    max_le hs.1.le (by linarith [hds.radius_pos])
  have hβ₀_s : ∀ p ∈ ODE.tubeSet x 0 s ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β :=
    fun p hp ↦ hβ₀ p (ODE.tubeSet_mono_time le_rfl hs_le_min hp)
  have hβ₁_s : ∀ p ∈ ODE.tubeSet x s T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β :=
    fun p hp ↦ hβ₁ p (ODE.tubeSet_mono_time hmax_le_s le_rfl hp)
  have hy_cont : ContinuousOn y_plus (Icc 0 T) :=
    continuousOn_twoModeTubeFlow hs' h₀_s' h₁_s' hρ'₀ hρ' hβ₀_s' hβ₁_s' (x 0)
  have hy_cb : ∀ t ∈ Icc 0 T, y_plus t ∈ closedBall (x t) ρ' :=
    fun t ht ↦ ball_subset_closedBall (hy_ball t ht)
  have heq_min := eqOn_unperturbedSwitchFlow_min hx hds hρ'₀ hρ' hs' h_dist
  let t_min := min s s'
  let t_max := max s s'
  have ht_min_pos : 0 < t_min := lt_min hs.1 hs'.1
  have ht_max_lt : t_max < T := max_lt hs.2 hs'.2
  have ht_min_le_max : t_min ≤ t_max := (min_le_left s s').trans (le_max_left s s')
  have hMx₀ := isTubeSmooth_continuousOn_modeJacobian hds.tubeSmooth₀_left hρ'
    (hds.continuousOn_x.mono (Icc_subset_Icc_right hs.2.le))
    (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hMx₁ := isTubeSmooth_continuousOn_modeJacobian hds.tubeSmooth₁_right hρ'
    (hds.continuousOn_x.mono (Icc_subset_Icc_left hs.1.le))
    (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hMy₀ := isTubeSmooth_continuousOn_modeJacobian h₀_s' hρ'
    (hy_cont.mono (Icc_subset_Icc_right hs'.2.le))
    (fun t ht ↦ hy_cb t ⟨ht.1, ht.2.trans hs'.2.le⟩)
  have hMy₁ := isTubeSmooth_continuousOn_modeJacobian h₁_s' hρ'
    (hy_cont.mono (Icc_subset_Icc_left hs'.1.le))
    (fun t ht ↦ hy_cb t ⟨hs'.1.le.trans ht.1, ht.2⟩)
  have hbx₀ := isTubeSmooth_norm_modeJacobian_le hβ₀_s
    (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hbx₁ := isTubeSmooth_norm_modeJacobian_le hβ₁_s
    (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hby₀ := isTubeSmooth_norm_modeJacobian_le hβ₀_s'
    (fun t ht ↦ hy_cb t ⟨ht.1, ht.2.trans hs'.2.le⟩)
  have hby₁ := isTubeSmooth_norm_modeJacobian_le hβ₁_s'
    (fun t ht ↦ hy_cb t ⟨hs'.1.le.trans ht.1, ht.2⟩)
  let L_x := ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le t_min 0
  let L_y := ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) y_plus 0 s' hs'.1.le t_min 0
  have hL_eq : L_y = L_x := by
    have h1 := variationalPropagator_subinterval_eq hs.1.le ht_min_pos.le le_rfl
      (min_le_left s s') hMx₀ ⟨ht_min_pos.le, le_rfl⟩ ⟨le_rfl, ht_min_pos.le⟩
    have h2 := variationalPropagator_subinterval_eq hs'.1.le ht_min_pos.le le_rfl
      (min_le_right s s') hMy₀ ⟨ht_min_pos.le, le_rfl⟩ ⟨le_rfl, ht_min_pos.le⟩
    have hgen : ODE.variationalGenerator (fun τ χ ↦ F₀ χ τ) y_plus 0 t_min ht_min_pos.le =
        ODE.variationalGenerator (fun τ χ ↦ F₀ χ τ) x 0 t_min ht_min_pos.le := by
      ext τ v
      simp only [ODE.variationalGenerator_apply]
      dsimp only [y_plus]
      rw [heq_min (Set.projIcc 0 t_min ht_min_pos.le τ).2]
    dsimp only [L_y, L_x]
    rw [← h1, ← h2, ODE.variationalPropagator_def, ODE.variationalPropagator_def, hgen]
  let U_x := ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x t_max T ht_max_lt.le T t_max
  let U_y := ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) y_plus t_max T ht_max_lt.le T t_max
  have h₁_max : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x t_max T ρ L :=
    hds.tubeSmooth₁.mono_time ht_max_lt (hmax_le_s.trans (le_max_left s s')) le_rfl
  have hMx₁_max : ContinuousOn (fun τ ↦ modeJacobian F₁ (x τ) τ) (Icc t_max T) :=
    hMx₁.mono (Icc_subset_Icc_left (le_max_left s s'))
  have hMy₁_max : ContinuousOn (fun τ ↦ modeJacobian F₁ (y_plus τ) τ) (Icc t_max T) :=
    hMy₁.mono (Icc_subset_Icc_left (le_max_right s s'))
  have hbx₁_max : ∀ τ ∈ Icc t_max T, ‖modeJacobian F₁ (x τ) τ‖ ≤ β :=
    fun τ hτ ↦ hbx₁ τ ⟨(le_max_left s s').trans hτ.1, hτ.2⟩
  have hby₁_max : ∀ τ ∈ Icc t_max T, ‖modeJacobian F₁ (y_plus τ) τ‖ ≤ β :=
    fun τ hτ ↦ hby₁ τ ⟨(le_max_right s s').trans hτ.1, hτ.2⟩
  have hdiff_max : ∀ τ ∈ Icc t_max T,
      ‖modeJacobian F₁ (y_plus τ) τ - modeJacobian F₁ (x τ) τ‖ ≤
        (L : ℝ) * (2 * M_F * Real.exp (β * T) * |s' - s|) := fun τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T := ⟨(ht_min_pos.le.trans ht_min_le_max).trans hτ.1, hτ.2⟩
    have hlip := isTubeSmooth_norm_modeJacobian_sub_le h₁_max hτ
      (ball_subset_ball hρ'.le (hy_ball τ hτT)) (mem_ball_self hds.radius_pos)
    exact hlip.trans (mul_le_mul_of_nonneg_left (hy_bd τ hτT) L.coe_nonneg)
  have hU_sub_raw := ODE.norm_linearPropagator_extendIcc_sub_le ht_max_lt.le
    hMy₁_max hMx₁_max hby₁_max hbx₁_max hdiff_max
    ⟨le_rfl, ht_max_lt.le⟩ ⟨ht_max_lt.le, le_rfl⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ht_max_lt.le)] at hU_sub_raw
  have hU_sub : ‖U_y - U_x‖ ≤
      2 * (L : ℝ) * M_F * T * Real.exp (2 * β * T) * |s' - s| := by
    have hlen_le : T - t_max ≤ T := by linarith [ht_min_pos, ht_min_le_max]
    have hexp_le : Real.exp (β * (T - t_max)) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen_le hβ_nn)
    have hexp_12 : Real.exp (β * T) * Real.exp (β * T) = Real.exp (2 * β * T) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖U_y - U_x‖
        ≤ ((L : ℝ) * (2 * M_F * Real.exp (β * T) * |s' - s|)) * (T - t_max) *
            Real.exp (β * (T - t_max)) := hU_sub_raw
      _ ≤ ((L : ℝ) * (2 * M_F * Real.exp (β * T) * |s' - s|)) * T * Real.exp (β * T) := by
          gcongr
      _ = 2 * (L : ℝ) * M_F * T * (Real.exp (β * T) * Real.exp (β * T)) * |s' - s| := by ring
      _ = 2 * (L : ℝ) * M_F * T * Real.exp (2 * β * T) * |s' - s| := by rw [hexp_12]
  have hU_y_bd : ‖U_y‖ ≤ Real.exp (β * T) := by
    have hb := norm_variationalPropagator_le (t := T) (s := t_max) ht_max_lt.le hMy₁_max hby₁_max
    rw [abs_of_nonneg (sub_nonneg.mpr ht_max_lt.le)] at hb
    exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [ht_min_pos, ht_min_le_max]) hβ_nn))
  have hL_x_bd : ‖L_x‖ ≤ Real.exp (β * T) := by
    have hb := norm_variationalPropagator_le (t := t_min) (s := 0) hs.1.le hMx₀ hbx₀
    rw [sub_zero, abs_of_nonneg ht_min_pos.le] at hb
    exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ht_min_le_max.trans ht_max_lt.le) hβ_nn))
  let M_x : V →L[ℝ] V :=
    if s ≤ s' then
      ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2.le s' s
    else
      ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le s s'
  let M_y : V →L[ℝ] V :=
    if s ≤ s' then
      ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) y_plus 0 s' hs'.1.le s' s
    else
      ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) y_plus s' T hs'.2.le s s'
  have hΦ_x_decomp : stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hs) T =
      U_x * M_x * L_x := by
    rw [stateFundamentalOp_of_gt F₀ F₁ x s T (Ioo_subset_Icc_self hs) hs.2,
      ← ContinuousLinearMap.mul_def]
    rcases le_or_gt s s' with hss' | hs's
    · have ht_min_eq : t_min = s := min_eq_left hss'
      have ht_max_eq : t_max = s' := max_eq_right hss'
      have hU_eq : U_x = ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2.le T s' := by
        have h := variationalPropagator_subinterval_eq hs.2.le ht_max_lt.le
          (le_max_left s s') le_rfl hMx₁ ⟨ht_max_lt.le, le_rfl⟩ ⟨le_rfl, ht_max_lt.le⟩
        simpa [U_x, ht_max_eq] using h
      have hM_eq : M_x = ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2.le s' s :=
        ite_eq_left hss'
      have hL_eq' : L_x = ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le s 0 := by
        simp [L_x, ht_min_eq]
      rw [hU_eq, hM_eq, hL_eq', ODE.variationalPropagator_comp hs.2.le hMx₁ T s' s]
    · have ht_min_eq : t_min = s' := min_eq_right hs's.le
      have ht_max_eq : t_max = s := max_eq_left hs's.le
      have hU_eq : U_x = ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2.le T s := by
        simp [U_x, ht_max_eq]
      have hM_eq : M_x = ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le s s' :=
        ite_eq_right (not_le_of_gt hs's)
      have hL_eq' : L_x = ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le s' 0 := by
        simp [L_x, ht_min_eq]
      rw [hU_eq, hM_eq, hL_eq', mul_assoc, ODE.variationalPropagator_comp hs.1.le hMx₀ s s' 0]
  have hΦ_y_decomp : twoModeVariationalOp F₀ F₁ x s' T ρ' (Ioo_subset_Icc_self hs') (x 0) =
      U_y * M_y * L_x := by
    rw [twoModeVariationalOp_def, ← ContinuousLinearMap.mul_def, ← hL_eq]
    rcases le_or_gt s s' with hss' | hs's
    · have ht_min_eq : t_min = s := min_eq_left hss'
      have ht_max_eq : t_max = s' := max_eq_right hss'
      have hU_eq : U_y =
          ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) y_plus s' T hs'.2.le T s' := by
        simp [U_y, ht_max_eq]
      have hM_eq : M_y =
          ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) y_plus 0 s' hs'.1.le s' s :=
        ite_eq_left hss'
      have hL_eq' : L_y =
          ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) y_plus 0 s' hs'.1.le s 0 := by
        simp [L_y, ht_min_eq]
      rw [hU_eq, hM_eq, hL_eq', mul_assoc, ODE.variationalPropagator_comp hs'.1.le hMy₀ s' s 0]
    · have ht_min_eq : t_min = s' := min_eq_right hs's.le
      have ht_max_eq : t_max = s := max_eq_left hs's.le
      have hU_eq : U_y =
          ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) y_plus s' T hs'.2.le T s := by
        have h := variationalPropagator_subinterval_eq hs'.2.le ht_max_lt.le
          (le_max_right s s') le_rfl hMy₁ ⟨ht_max_lt.le, le_rfl⟩ ⟨le_rfl, ht_max_lt.le⟩
        simpa [U_y, ht_max_eq] using h
      have hM_eq : M_y =
          ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) y_plus s' T hs'.2.le s s' :=
        ite_eq_right (not_le_of_gt hs's)
      have hL_eq' : L_y =
          ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) y_plus 0 s' hs'.1.le s' 0 := by
        simp [L_y, ht_min_eq]
      rw [hU_eq, hM_eq, hL_eq', ODE.variationalPropagator_comp hs'.2.le hMy₁ T s s']
  have habs_le_T : |s' - s| ≤ T := by
    rw [abs_le]
    exact ⟨by linarith [hs'.1, hs.2], by linarith [hs'.2, hs.1]⟩
  have hM_x_bd : ‖M_x‖ ≤ Real.exp (β * T) := by
    rcases le_or_gt s s' with hss' | hs's
    · rw [show M_x = ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2.le s' s from
        ite_eq_left hss']
      exact (norm_variationalPropagator_le hs.2.le hMx₁ hbx₁).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le_T hβ_nn))
    · rw [show M_x = ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le s s' from
        ite_eq_right (not_le_of_gt hs's)]
      have h := norm_variationalPropagator_le (t := s) (s := s') hs.1.le hMx₀ hbx₀
      rw [abs_sub_comm] at h
      exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le_T hβ_nn))
  have hM_sub : ‖M_y - M_x‖ ≤ 2 * β * Real.exp (β * T) * |s' - s| := by
    have hM_y_one : ‖M_y - 1‖ ≤ β * |s' - s| * Real.exp (β * T) := by
      rcases le_or_gt s s' with hss' | hs's
      · rw [show M_y = ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) y_plus 0 s' hs'.1.le s' s from
          ite_eq_left hss']
        exact (norm_variationalPropagator_sub_one_le hs'.1.le hMy₀ hβ_nn hby₀
          ⟨hs.1.le, hss'⟩ ⟨hs'.1.le, le_rfl⟩).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left habs_le_T hβ_nn)) (by positivity))
      · rw [show M_y = ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) y_plus s' T hs'.2.le s s' from
          ite_eq_right (not_le_of_gt hs's)]
        have h := norm_variationalPropagator_sub_one_le hs'.2.le hMy₁ hβ_nn hby₁
          ⟨le_rfl, hs'.2.le⟩ ⟨hs's.le, hs.2.le⟩
        rw [abs_sub_comm] at h
        exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left habs_le_T hβ_nn)) (by positivity))
    have hM_x_one : ‖M_x - 1‖ ≤ β * |s' - s| * Real.exp (β * T) := by
      rcases le_or_gt s s' with hss' | hs's
      · rw [show M_x = ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2.le s' s from
          ite_eq_left hss']
        exact (norm_variationalPropagator_sub_one_le hs.2.le hMx₁ hβ_nn hbx₁
          ⟨le_rfl, hs.2.le⟩ ⟨hss', hs'.2.le⟩).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left habs_le_T hβ_nn)) (by positivity))
      · rw [show M_x = ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1.le s s' from
          ite_eq_right (not_le_of_gt hs's)]
        have h := norm_variationalPropagator_sub_one_le hs.1.le hMx₀ hβ_nn hbx₀
          ⟨hs'.1.le, hs's.le⟩ ⟨hs.1.le, le_rfl⟩
        rw [abs_sub_comm] at h
        exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left habs_le_T hβ_nn)) (by positivity))
    calc ‖M_y - M_x‖ = ‖(M_y - 1) - (M_x - 1)‖ := by congr 1; abel
      _ ≤ ‖M_y - 1‖ + ‖M_x - 1‖ := norm_sub_le _ _
      _ ≤ β * |s' - s| * Real.exp (β * T) + β * |s' - s| * Real.exp (β * T) :=
          add_le_add hM_y_one hM_x_one
      _ = 2 * β * Real.exp (β * T) * |s' - s| := by ring
  have hdecomp_sub : U_y * M_y * L_x - U_x * M_x * L_x =
      U_y * (M_y - M_x) * L_x + (U_y - U_x) * M_x * L_x := by
    noncomm_ring
  have hexp_3 : Real.exp (β * T) * Real.exp (β * T) * Real.exp (β * T) ≤
      Real.exp (4 * β * T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hT_nn])
  have hexp_4 : Real.exp (2 * β * T) * Real.exp (β * T) * Real.exp (β * T) =
      Real.exp (4 * β * T) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hterm1 : ‖U_y * (M_y - M_x) * L_x‖ ≤ 2 * β * Real.exp (4 * β * T) * |s' - s| := by
    calc ‖U_y * (M_y - M_x) * L_x‖
        ≤ ‖U_y‖ * ‖M_y - M_x‖ * ‖L_x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (β * T) * (2 * β * Real.exp (β * T) * |s' - s|) * Real.exp (β * T) :=
          mul_le_mul (mul_le_mul hU_y_bd hM_sub (norm_nonneg _) (Real.exp_pos _).le) hL_x_bd
            (norm_nonneg _) (by positivity)
      _ = 2 * β * (Real.exp (β * T) * Real.exp (β * T) * Real.exp (β * T)) * |s' - s| := by ring
      _ ≤ 2 * β * Real.exp (4 * β * T) * |s' - s| := by gcongr
  have hterm2 : ‖(U_y - U_x) * M_x * L_x‖ ≤
      2 * (L : ℝ) * M_F * T * Real.exp (4 * β * T) * |s' - s| := by
    calc ‖(U_y - U_x) * M_x * L_x‖
        ≤ ‖U_y - U_x‖ * ‖M_x‖ * ‖L_x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * (L : ℝ) * M_F * T * Real.exp (2 * β * T) * |s' - s|) * Real.exp (β * T) *
            Real.exp (β * T) :=
          mul_le_mul (mul_le_mul hU_sub hM_x_bd (norm_nonneg _) (by positivity)) hL_x_bd
            (norm_nonneg _) (by positivity)
      _ = 2 * (L : ℝ) * M_F * T *
            (Real.exp (2 * β * T) * Real.exp (β * T) * Real.exp (β * T)) * |s' - s| := by ring
      _ = 2 * (L : ℝ) * M_F * T * Real.exp (4 * β * T) * |s' - s| := by rw [hexp_4]
  rw [hΦ_y_decomp, hΦ_x_decomp, hdecomp_sub]
  calc ‖U_y * (M_y - M_x) * L_x + (U_y - U_x) * M_x * L_x‖
      ≤ ‖U_y * (M_y - M_x) * L_x‖ + ‖(U_y - U_x) * M_x * L_x‖ := norm_add_le _ _
    _ ≤ 2 * β * Real.exp (4 * β * T) * |s' - s| +
          2 * (L : ℝ) * M_F * T * Real.exp (4 * β * T) * |s' - s| := add_le_add hterm1 hterm2
    _ = (2 * β + 2 * (L : ℝ) * M_F * T) * Real.exp (4 * β * T) * |s' - s| := by ring

end SwitchVariationalStability

/-! ### 4. Tube Uniqueness and Lemma 2 -/

section SwitchPointStability

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Connectedness identification**: any switched BVP solution `y` for switch point `s'` that
stays inside `ball (x t) ρ'` on `[0, T]` coincides on `[0, T]` with the perturbed IVP flow
`perturbedIVPSol b F₀ F₁ x s' T ρ' I (coordProj b Iᶜ (y 0 - x 0))`. -/
theorem eqOn_perturbedIVPSol_of_isSwitchedBVPSol
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x y : ℝ → V} {s s' T ρ ρ' : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ)
    (hy : IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E y)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ') :
    EqOn y (perturbedIVPSol b F₀ F₁ x s' T ρ' I (coordProj b Iᶜ (y 0 - x 0))) (Icc 0 T) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨h₀_s', h₁_s'⟩ := hds.tubeSmooth_of_perturbed_switch hs'.1 hs'.2 h_dist
  obtain ⟨β₀, hβ₀_nn, hβ₀⟩ := h₀_s'.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  obtain ⟨β₁, hβ₁_nn, hβ₁⟩ := h₁_s'.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    simpa only [uIcc_of_le (hs'.1.le.trans hs'.2.le)] using hy.ac.continuousOn
  have hy_eq_init : x 0 + coordIncl b Iᶜ (coordProj b Iᶜ (y 0 - x 0)) = y 0 := by
    have hprojI : coordProj b I (y 0 - x 0) = 0 := by
      rw [map_sub, hy.init_eq, hx.init_eq, sub_self]
    have hsplit := coordIncl_coordProj_add_compl b I (y 0 - x 0)
    rw [hprojI, map_zero, zero_add] at hsplit
    rw [hsplit]
    abel
  -- Build `DynamicsSmoothness` around `y`? No, we already have `hy` solving `switchedDynamics` a.e.
  -- and `y` staying in `ball (x t) ρ'`, so `t ↦ F₀ (y t) t` is continuous on `[0, s']` and
  -- `t ↦ F₁ (y t) t` is continuous on `[s', T]`.
  have hF₀y_cont : ContinuousOn (fun t ↦ F₀ (y t) t) (Icc 0 s') :=
    h₀_s'.continuousOn_uncurry.comp
      (continuousOn_id.prodMk (hy_cont.mono (Icc_subset_Icc_right hs'.2.le)))
      fun t ht ↦ ⟨ht, closedBall_subset_closedBall hρ'.le
        (ball_subset_closedBall (hy_mem t ⟨ht.1, ht.2.trans hs'.2.le⟩))⟩
  have hF₁y_cont : ContinuousOn (fun t ↦ F₁ (y t) t) (Icc s' T) :=
    h₁_s'.continuousOn_uncurry.comp
      (continuousOn_id.prodMk (hy_cont.mono (Icc_subset_Icc_left hs'.1.le)))
      fun t ht ↦ ⟨ht, closedBall_subset_closedBall hρ'.le
        (ball_subset_closedBall (hy_mem t ⟨hs'.1.le.trans ht.1, ht.2⟩))⟩
  -- Express `y` via interval integral on `[0, T]`, then differentiate on `(0, s')` and `(s', T)`.
  let g : ℝ → V := fun τ ↦ switchedDynamics F₀ F₁ s' (y τ) τ
  have hg₀_int : IntegrableOn g (Icc 0 s') :=
    ((hF₀y_cont.integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
      (fun τ hτ ↦ (switchedDynamics_of_lt F₀ F₁ hτ.2 (y τ)).symm)
      measurableSet_Ico).congr_set_ae Ico_ae_eq_Icc.symm
  have hg₁_int : IntegrableOn g (Icc s' T) :=
    hF₁y_cont.integrableOn_Icc.congr_fun
      (fun τ hτ ↦ (switchedDynamics_of_le F₀ F₁ hτ.1 (y τ)).symm) measurableSet_Icc
  have hg_int : IntegrableOn g (Icc 0 T) :=
    (Icc_union_Icc_eq_Icc hs'.1.le hs'.2.le) ▸ hg₀_int.union hg₁_int
  have hy_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (hs'.1.le.trans hs'.2.le) hg_int).1 ⟨hy.ac, hy.ae_hasDerivAt⟩
  have hy_deriv₀ : ∀ t ∈ Ioo 0 s', HasDerivAt y (F₀ (y t) t) t := fun t ht ↦ by
    let f₀ := TauCeti.extendIcc 0 s' hs'.1.le (fun τ ↦ F₀ (y τ) τ)
    have hf₀ : Continuous f₀ := TauCeti.continuous_extendIcc_of_continuousOn hs'.1.le hF₀y_cont
    have hd : HasDerivAt (fun r ↦ y 0 + ∫ τ in 0..r, f₀ τ) (F₀ (y t) t) t := by
      simpa only [f₀, TauCeti.extendIcc_of_mem hs'.1.le _ (Ioo_subset_Icc_self ht)] using
        (hf₀.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (y 0)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [hy_int r ⟨hr.1.le, hr.2.le.trans hs'.2.le⟩]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1.le] at hτ
    rw [show g τ = F₀ (y τ) τ from switchedDynamics_of_lt F₀ F₁ (hτ.2.trans_lt hr.2) (y τ)]
    simp only [f₀, TauCeti.extendIcc_of_mem hs'.1.le _ ⟨hτ.1, hτ.2.trans hr.2.le⟩]
  have hy_deriv₁ : ∀ t ∈ Ioo s' T, HasDerivAt y (F₁ (y t) t) t := fun t ht ↦ by
    let f₁ := TauCeti.extendIcc s' T hs'.2.le (fun τ ↦ F₁ (y τ) τ)
    have hf₁ : Continuous f₁ := TauCeti.continuous_extendIcc_of_continuousOn hs'.2.le hF₁y_cont
    have hd : HasDerivAt (fun r ↦ y s' + ∫ τ in s'..r, f₁ τ) (F₁ (y t) t) t := by
      simpa only [f₁, TauCeti.extendIcc_of_mem hs'.2.le _ (Ioo_subset_Icc_self ht)] using
        (hf₁.integral_hasStrictDerivAt s' t).hasDerivAt.const_add (y s')
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have hg₀' : IntervalIntegrable g volume 0 s' :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs'.1.le).mpr hg₀_int
    have hg₁' : IntervalIntegrable g volume s' r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr
        (hg₁_int.mono_set (Icc_subset_Icc_right hr.2.le))
    rw [hy_int r ⟨hs'.1.le.trans hr.1.le, hr.2.le⟩, hy_int s' (Ioo_subset_Icc_self hs'),
      add_assoc, ← intervalIntegral.integral_add_adjacent_intervals hg₀' hg₁']
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1.le] at hτ
    rw [show g τ = F₁ (y τ) τ from switchedDynamics_of_le F₀ F₁ hτ.1 (y τ)]
    simp only [f₁, TauCeti.extendIcc_of_mem hs'.2.le _ ⟨hτ.1, hτ.2.trans hr.2.le⟩]
  -- Now compare `y` against `ODE.tubeFlow` on `[0, s']` and `[s', T]` via Grönwall uniqueness
  have hF₀_lip := ODE.lipschitzOn_tubeCutField h₀_s' hρ'₀ hρ' hβ₀
  have hF₁_lip := ODE.lipschitzOn_tubeCutField h₁_s' hρ'₀ hρ' hβ₁
  let φ₀ := ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 (y 0)
  have hφ₀_cont := ODE.continuousOn_tubeFlow h₀_s' hρ'₀ hρ' hβ₀ ⟨le_rfl, hs'.1.le⟩ (y 0)
  have hleft : EqOn y φ₀ (Icc 0 s') := fun t ht ↦ by
    have hg := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun τ ↦ y τ - φ₀ τ)
      (f' := fun τ ↦ ODE.tubeCutField (fun r χ ↦ F₀ χ r) x ρ' τ (y τ) -
        ODE.tubeCutField (fun r χ ↦ F₀ χ r) x ρ' τ (φ₀ τ))
      (a := 0) (b := s') (t₀ := 0) (δ := 0) (K := 2 * β₀) (ε := 0)
      ⟨le_rfl, hs'.1.le⟩ ((hy_cont.mono (Icc_subset_Icc_right hs'.2.le)).sub hφ₀_cont)
      (fun τ hτ ↦ by
        have hcb : y τ ∈ closedBall (x τ) ρ' :=
          ball_subset_closedBall (hy_mem τ ⟨hτ.1.le, hτ.2.le.trans hs'.2.le⟩)
        have hdy : HasDerivAt y (ODE.tubeCutField (fun r χ ↦ F₀ χ r) x ρ' τ (y τ)) τ := by
          rw [ODE.tubeCutField_eq_of_mem_closedBall hcb]
          exact hy_deriv₀ τ hτ
        exact hdy.sub (ODE.hasDerivAt_tubeFlow h₀_s' hρ'₀ hρ' hβ₀ ⟨le_rfl, hs'.1.le⟩ (y 0) hτ))
      (by simp [φ₀, ODE.tubeFlow_init (fun r χ ↦ F₀ χ r) x ⟨le_rfl, hs'.1.le⟩])
      (fun τ hτ ↦ by rw [add_zero]; exact hF₀_lip τ (Ioo_subset_Icc_self hτ) _ _)
      t ht
    rw [gronwallBound_ε0_δ0] at hg
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hg)
  have hys'_eq : y s' = φ₀ s' := hleft ⟨hs'.1.le, le_rfl⟩
  let φ₁ := ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s' T ρ' s' (φ₀ s')
  have hφ₁_cont := ODE.continuousOn_tubeFlow h₁_s' hρ'₀ hρ' hβ₁ ⟨le_rfl, hs'.2.le⟩ (φ₀ s')
  have hright : EqOn y φ₁ (Icc s' T) := fun t ht ↦ by
    have hg := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun τ ↦ y τ - φ₁ τ)
      (f' := fun τ ↦ ODE.tubeCutField (fun r χ ↦ F₁ χ r) x ρ' τ (y τ) -
        ODE.tubeCutField (fun r χ ↦ F₁ χ r) x ρ' τ (φ₁ τ))
      (a := s') (b := T) (t₀ := s') (δ := 0) (K := 2 * β₁) (ε := 0)
      ⟨le_rfl, hs'.2.le⟩ ((hy_cont.mono (Icc_subset_Icc_left hs'.1.le)).sub hφ₁_cont)
      (fun τ hτ ↦ by
        have hcb : y τ ∈ closedBall (x τ) ρ' :=
          ball_subset_closedBall (hy_mem τ ⟨hs'.1.le.trans hτ.1.le, hτ.2.le⟩)
        have hdy : HasDerivAt y (ODE.tubeCutField (fun r χ ↦ F₁ χ r) x ρ' τ (y τ)) τ := by
          rw [ODE.tubeCutField_eq_of_mem_closedBall hcb]
          exact hy_deriv₁ τ hτ
        exact hdy.sub
          (ODE.hasDerivAt_tubeFlow h₁_s' hρ'₀ hρ' hβ₁ ⟨le_rfl, hs'.2.le⟩ (φ₀ s') hτ))
      (by simp [φ₁, hys'_eq, ODE.tubeFlow_init (fun r χ ↦ F₁ χ r) x ⟨le_rfl, hs'.2.le⟩])
      (fun τ hτ ↦ by rw [add_zero]; exact hF₁_lip τ (Ioo_subset_Icc_self hτ) _ _)
      t ht
    rw [gronwallBound_ε0_δ0] at hg
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hg)
  intro t ht
  rw [perturbedIVPSol_def, hy_eq_init]
  rcases le_or_gt t s' with hts' | hs't
  · rw [twoModeTubeFlow_eq_left F₀ F₁ x s' T ρ' (y 0) hts']
    exact hleft ⟨ht.1, hts'⟩
  · rw [twoModeTubeFlow_eq_right F₀ F₁ x hs'.2.le ρ' (y 0) hs't.le]
    exact hright ⟨hs't.le, ht.2⟩

/-- Under `IsSwitchedBVPSol`, `DynamicsSmoothness`, and invertibility of
`Φ_{EJ}(T) = coordBlock b E Iᶜ (stateFundamentalOp ... T)`, there exist a radius `δ_s > 0` (with
`ball s δ_s ⊆ Ioo 0 T`), constants `c, c_x ≥ 0`, a tube radius `0 < ρ_u < ρ`, and a family
`s' ↦ xs s'` of perturbed-switch BVP solutions for every `s' ∈ ball s δ_s`, satisfying:
1. `EqOn (xs s) x (Icc 0 T)`;
2. `‖coordProj b Iᶜ (xs s' 0) - coordProj b Iᶜ (x 0)‖ ≤ c * |s' - s|`;
3. `‖xs s' t - x t‖ ≤ c_x * |s' - s|` for all `t ∈ [0, T]`;
4. Local uniqueness: any `IsSwitchedBVPSol` `y` for `s' ∈ ball s δ_s` staying in `ball (x t) ρ_u`
   for all `t ∈ [0, T]` coincides with `xs s'` on `[0, T]`. -/
theorem lemma_s_stability
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hinv : (coordBlock b E Iᶜ
      (stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T)).IsInvertible) :
    ∃ (δ_s c c_x ρ_u : ℝ) (xs : ℝ → ℝ → V),
      0 < δ_s ∧ 0 ≤ c ∧ 0 ≤ c_x ∧ 0 < ρ_u ∧ ρ_u < ρ ∧
      ball s δ_s ⊆ Ioo 0 T ∧
      EqOn (xs s) x (Icc 0 T) ∧
      ∀ s' ∈ ball s δ_s,
        IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E (xs s') ∧
        ‖coordProj b Iᶜ (xs s' 0) - coordProj b Iᶜ (x 0)‖ ≤ c * |s' - s| ∧
        (∀ t ∈ Icc 0 T, ‖xs s' t - x t‖ ≤ c_x * |s' - s|) ∧
        (∀ y : ℝ → V, IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E y →
          (∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ_u) → EqOn y (xs s') (Icc 0 T)) := by
  classical
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  let hs := hds.hs_mem
  let hs_Icc := Ioo_subset_Icc_self hs
  have hT_nn : 0 ≤ T := hs.1.le.trans hs.2.le
  -- Choose inner tube radii `0 < ρ'' < ρ' < ρ`
  let ρ' : ℝ := ρ / 2
  let ρ'' : ℝ := ρ / 4
  have hρ''₀ : 0 < ρ'' := by dsimp [ρ'']; linarith [hds.radius_pos]
  have hρ'' : ρ'' < ρ' := by dsimp [ρ'', ρ']; linarith [hds.radius_pos]
  have hρ'₀ : 0 < ρ' := hρ''₀.trans hρ''
  have hρ' : ρ' < ρ := half_lt_self hds.radius_pos
  -- Uniform Jacobian bound `β` on both full `ρ'`-tubes
  obtain ⟨β₀, hβ₀_nn, hβ₀_raw⟩ := hds.tubeSmooth₀.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  obtain ⟨β₁, hβ₁_nn, hβ₁_raw⟩ := hds.tubeSmooth₁.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  let β := max β₀ β₁
  have hβ_nn : 0 ≤ β := hβ₀_nn.trans (le_max_left β₀ β₁)
  have hβ₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ',
      ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β :=
    fun p hp ↦ (hβ₀_raw p hp).trans (le_max_left β₀ β₁)
  have hβ₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ',
      ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β :=
    fun p hp ↦ (hβ₁_raw p hp).trans (le_max_right β₀ β₁)
  -- Uniform field norm bound `M_F` on compact tubes `ODE.tubeSet`
  obtain ⟨M₀, hM₀_raw⟩ := (ODE.isCompact_tubeSet hds.tubeSmooth₀.continuousOn_center (ρ := ρ'))
    |>.exists_bound_of_continuousOn
      (hds.tubeSmooth₀.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
  obtain ⟨M₁, hM₁_raw⟩ := (ODE.isCompact_tubeSet hds.tubeSmooth₁.continuousOn_center (ρ := ρ'))
    |>.exists_bound_of_continuousOn
      (hds.tubeSmooth₁.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
  let M_F : ℝ := max (max M₀ M₁) 0
  have hM_nn : 0 ≤ M_F := le_max_right _ _
  have hM₀ : ∀ p ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖F₀ p.2 p.1‖ ≤ M_F :=
    fun p hp ↦ (hM₀_raw p hp).trans ((le_max_left M₀ M₁).trans (le_max_left _ _))
  have hM₁ : ∀ p ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖F₁ p.2 p.1‖ ≤ M_F :=
    fun p hp ↦ (hM₁_raw p hp).trans ((le_max_right M₀ M₁).trans (le_max_left _ _))
  -- Constants for shooting derivative and residual bounds
  let L_op := coordBlock b E Iᶜ (stateFundamentalOp F₀ F₁ x s T hs_Icc T)
  let γ : ℝ := ‖L_op.inverse‖
  have hγ_nn : 0 ≤ γ := norm_nonneg _
  let γ_plus : ℝ := 2 * γ
  have hγp_nn : 0 ≤ γ_plus := by positivity
  let C_y : ℝ := 2 * M_F * Real.exp (β * T)
  have hCy_nn : 0 ≤ C_y := by positivity
  let C_Φ : ℝ := (2 * β + 2 * (L : ℝ) * M_F * T) * Real.exp (4 * β * T)
  have hCΦ_nn : 0 ≤ C_Φ := by positivity
  let C_block : ℝ := ‖coordProj b E‖ * C_Φ * ‖coordIncl b Iᶜ‖
  have hCblock_nn : 0 ≤ C_block := by positivity
  let C_lip : ℝ := ‖coordProj b E‖ * (2 * (L : ℝ) * T * Real.exp (3 * β * T)) * ‖coordIncl b Iᶜ‖
  have hClip_nn : 0 ≤ C_lip := by positivity
  let C_res : ℝ := ‖coordProj b E‖ * C_y
  have hCres_nn : 0 ≤ C_res := by positivity
  -- Contraction parameters `ε₀` and `r₀` independent of `s'`
  let ε₀ : ℝ := if γ_plus = 0 then 1 / 2 else 1 / (2 * γ_plus)
  have hε₀_pos : 0 < ε₀ := by
    by_cases h0 : γ_plus = 0
    · simp [ε₀, h0]
    · have hpos : 0 < γ_plus := lt_of_le_of_ne hγp_nn (Ne.symm h0)
      simp [ε₀, h0, hpos]
  have hcontr₀ : ε₀ * γ_plus < 1 := by
    by_cases h0 : γ_plus = 0
    · simp [ε₀, h0]
    · have hpos : 0 < γ_plus := lt_of_le_of_ne hγp_nn (Ne.symm h0)
      simp only [ε₀, h0, ↓reduceIte]
      have hhalf : 1 / (2 * γ_plus) * γ_plus = 1 / 2 := by field_simp
      rw [hhalf]
      norm_num
  let r_flow : ℝ := (ρ' - ρ'') / (2 * Real.exp (2 * β * T))
  have hr_flow : 0 < r_flow := div_pos (sub_pos.mpr hρ'') (by positivity)
  let r₀ : ℝ := min r_flow (ε₀ / (C_lip + 1))
  have hr₀_pos : 0 < r₀ := lt_min hr_flow (div_pos hε₀_pos (by linarith))
  have hr₀_le_flow : r₀ ≤ r_flow := min_le_left _ _
  have hCr₀ : C_lip * r₀ ≤ ε₀ := by
    have h1 : r₀ ≤ ε₀ / (C_lip + 1) := min_le_right _ _
    calc C_lip * r₀ ≤ C_lip * (ε₀ / (C_lip + 1)) := mul_le_mul_of_nonneg_left h1 hClip_nn
      _ ≤ (C_lip + 1) * (ε₀ / (C_lip + 1)) := by gcongr; linarith
      _ = ε₀ := mul_div_cancel₀ _ (by linarith)
  -- Choose `δ_s > 0` satisfying all five smallness requirements
  let δ₁ : ℝ := min (min s (T - s)) ρ
  let δ₂ : ℝ := ρ'' / (C_y + 1)
  let δ₃ : ℝ := 1 / (2 * γ * C_block + 1)
  let δ₄ : ℝ := r₀ * (1 - ε₀ * γ_plus) / (γ_plus * C_res + 1)
  let δ_s : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hs.1 (sub_pos.mpr hs.2)) hds.radius_pos
  have hδ₂_pos : 0 < δ₂ := div_pos hρ''₀ (by positivity)
  have hδ₃_pos : 0 < δ₃ := div_pos zero_lt_one (by positivity)
  have hδ₄_pos : 0 < δ₄ := div_pos (mul_pos hr₀_pos (sub_pos.mpr hcontr₀)) (by positivity)
  have hδ_s_pos : 0 < δ_s := lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos hδ₄_pos)
  have hball_sub : ball s δ_s ⊆ Ioo 0 T := fun s' hs' ↦ by
    have hlt : |s' - s| < δ₁ := by
      have h1 : |s' - s| < δ_s := by simpa [mem_ball, Real.dist_eq] using hs'
      exact h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlt_s : |s' - s| < s := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlt_Ts : |s' - s| < T - s := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp hlt_s).1], by linarith [(abs_lt.mp hlt_Ts).2]⟩
  -- For every `s' ∈ ball s δ_s`, construct the unique root `θ ∈ closedBall 0 r₀` of `shootingMap`
  have hex_s' : ∀ s' ∈ ball s δ_s,
      ∃ θ ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
        shootingMap b F₀ F₁ x s' T ρ' I E b_E θ = 0 ∧
        ‖θ‖ ≤ (γ_plus * C_res / (1 - ε₀ * γ_plus)) * |s' - s| ∧
        ∀ θ' ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
          shootingMap b F₀ F₁ x s' T ρ' I E b_E θ' = 0 → θ' = θ := by
    intro s' hs'_ball
    have hs'_Ioo : s' ∈ Ioo 0 T := hball_sub hs'_ball
    have hs'_Icc : s' ∈ Icc 0 T := Ioo_subset_Icc_self hs'_Ioo
    have hdist_lt : |s' - s| < δ_s := by simpa [mem_ball, Real.dist_eq] using hs'_ball
    have hdist_ρ : |s' - s| ≤ ρ :=
      hdist_lt.le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hsmall_ρ'' : 2 * M_F * |s' - s| * Real.exp (β * T) < ρ'' := by
      have hlt2 : |s' - s| < δ₂ := hdist_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc 2 * M_F * |s' - s| * Real.exp (β * T)
          = C_y * |s' - s| := by dsimp [C_y]; ring
        _ ≤ (C_y + 1) * |s' - s| := by gcongr; linarith
        _ < (C_y + 1) * δ₂ := mul_lt_mul_of_pos_left hlt2 (by positivity)
        _ = ρ'' := mul_div_cancel₀ _ (by positivity)
    have hsmall_ρ' : 2 * M_F * |s' - s| * Real.exp (β * T) < ρ' := hsmall_ρ''.trans hρ''
    obtain ⟨h₀_s', h₁_s'⟩ := hds.tubeSmooth_of_perturbed_switch hs'_Ioo.1 hs'_Ioo.2 hdist_ρ
    have hs'_le_min : s' ≤ min T (s + ρ) :=
      le_min hs'_Ioo.2.le (by linarith [(abs_le.mp hdist_ρ).2])
    have hmax_le_s' : max 0 (s - ρ) ≤ s' :=
      max_le hs'_Ioo.1.le (by linarith [(abs_le.mp hdist_ρ).1])
    have hβ₀_s' : ∀ p ∈ ODE.tubeSet x 0 s' ρ', ‖fderiv ℝ (fun y ↦ F₀ y p.1) p.2‖ ≤ β :=
      fun p hp ↦ hβ₀ p (ODE.tubeSet_mono_time le_rfl hs'_le_min hp)
    have hβ₁_s' : ∀ p ∈ ODE.tubeSet x s' T ρ', ‖fderiv ℝ (fun y ↦ F₁ y p.1) p.2‖ ≤ β :=
      fun p hp ↦ hβ₁ p (ODE.tubeSet_mono_time hmax_le_s' le_rfl hp)
    have hy_bd := (norm_unperturbedSwitchFlow_sub_le hx hds hρ'₀ hρ' hβ_nn hM_nn
      hβ₀ hβ₁ hM₀ hM₁ hs'_Ioo hdist_ρ hsmall_ρ').2
    have hy_mem'' : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t ∈ ball (x t) ρ'' :=
      fun t ht ↦ by
        rw [mem_ball, dist_eq_norm]
        exact (hy_bd t ht).trans_lt (by simpa only [mul_right_comm] using hsmall_ρ'')
    have hy_mem' : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t ∈ ball (x t) ρ' :=
      fun t ht ↦ ball_subset_ball hρ''.le (hy_mem'' t ht)
    -- Step A: `L_plus := shootingDeriv ... s' 0` is invertible with `‖L_plus.inverse‖ ≤ γ_plus`
    let L_plus := shootingDeriv b F₀ F₁ x s' T ρ' I E hs'_Icc 0
    have hL_diff : ‖L_plus - L_op‖ ≤ C_block * |s' - s| := by
      let ΔΦ := twoModeVariationalOp F₀ F₁ x s' T ρ' hs'_Icc (x 0) -
        stateFundamentalOp F₀ F₁ x s T hs_Icc T
      have hΔΦ := norm_twoModeVariationalOp_switch_sub_le hx hds hρ'₀ hρ' hβ_nn hM_nn
        hβ₀ hβ₁ hM₀ hM₁ hs'_Ioo hdist_ρ hsmall_ρ'
      have heq : L_plus - L_op = (coordProj b E).comp (ΔΦ.comp (coordIncl b Iᶜ)) := by
        ext v
        simp [L_plus, L_op, shootingDeriv_def, coordBlock_apply, ΔΦ]
      rw [heq]
      calc ‖(coordProj b E).comp (ΔΦ.comp (coordIncl b Iᶜ))‖
          ≤ ‖coordProj b E‖ * ‖ΔΦ.comp (coordIncl b Iᶜ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖coordProj b E‖ * (‖ΔΦ‖ * ‖coordIncl b Iᶜ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖coordProj b E‖ * ((C_Φ * |s' - s|) * ‖coordIncl b Iᶜ‖) := by gcongr
        _ = C_block * |s' - s| := by dsimp [C_block]; ring
    have hγ_diff_le_half : γ * ‖L_plus - L_op‖ ≤ 1 / 2 := by
      have hlt3 : |s' - s| < δ₃ := hdist_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hmul : 2 * (γ * C_block * |s' - s|) ≤ 1 := by
        calc 2 * (γ * C_block * |s' - s|)
            = (2 * γ * C_block) * |s' - s| := by ring
          _ ≤ (2 * γ * C_block + 1) * |s' - s| := by gcongr; linarith
          _ ≤ (2 * γ * C_block + 1) * δ₃ := mul_le_mul_of_nonneg_left hlt3.le (by positivity)
          _ = 1 := mul_div_cancel₀ _ (by positivity)
      calc γ * ‖L_plus - L_op‖ ≤ γ * (C_block * |s' - s|) :=
            mul_le_mul_of_nonneg_left hL_diff hγ_nn
        _ ≤ 1 / 2 := by linarith
    have hγ_diff_lt : γ * ‖L_plus - L_op‖ < 1 := by linarith
    have hLp_inv : L_plus.IsInvertible :=
      hinv.of_mul_norm_sub_lt (M := γ) le_rfl hγ_diff_lt
    have hLp_norm_le : ‖L_plus.inverse‖ ≤ γ_plus := by
      have hnb := hinv.norm_inverse_le_of_mul_norm_sub_lt (M := γ) le_rfl hγ_diff_lt
      have hden : (1 / 2 : ℝ) ≤ 1 - γ * ‖L_plus - L_op‖ := by linarith
      calc ‖L_plus.inverse‖ ≤ γ / (1 - γ * ‖L_plus - L_op‖) := hnb
        _ ≤ γ / (1 / 2) := div_le_div_of_nonneg_left hγ_nn (by norm_num) hden
        _ = γ_plus := by dsimp [γ_plus]; ring
    -- Step B: Apply `ContractionRoot.exists_unique_eq_of_approximatesLinearOn_closedBall` to
    -- `shootingMap`
    rcases hLp_inv with ⟨e_plus, he_plus⟩
    have he_symm_le : ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ ≤ γ_plus := by
      rwa [← ContinuousLinearMap.inverse_equiv, he_plus]
    have hmem_ball_r₀ : ∀ θ ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
        ∀ t ∈ Icc 0 T,
          twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ' := by
      intro θ hθ
      have hθ_lt : ‖θ‖ * Real.exp (2 * β * T) < ρ' - ρ'' := by
        have h1 : ‖θ‖ ≤ r_flow := (mem_closedBall_zero_iff.mp hθ).trans hr₀_le_flow
        calc ‖θ‖ * Real.exp (2 * β * T)
            ≤ r_flow * Real.exp (2 * β * T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (ρ' - ρ'') / 2 := by dsimp [r_flow]; field_simp
          _ < ρ' - ρ'' := half_lt_self (sub_pos.mpr hρ'')
      exact perturbedSwitchIVPSol_mem_ball b I hds hρ''₀ hρ'' hρ' hβ_nn
        hβ₀ hβ₁ hs'_Ioo hdist_ρ hy_mem'' hθ_lt
    have happrox : ApproximatesLinearOn (shootingMap b F₀ F₁ x s' T ρ' I E b_E)
        (e_plus : coordSubspace b Iᶜ →L[ℝ] coordSubspace b E)
        (closedBall (0 : coordSubspace b Iᶜ) r₀) ε₀.toNNReal := by
      refine ContractionRoot.approximatesLinearOn_of_hasFDerivWithinAt_closedBall hε₀_pos.le
        (fun θ hθ ↦ hasFDerivWithinAt_shootingMap b I E b_E hs'_Ioo h₀_s' h₁_s' hρ'₀ hρ'
          (hmem_ball_r₀ θ hθ))
        (fun θ hθ ↦ ?_)
      rw [he_plus]
      have hθ_norm : ‖θ‖ ≤ r₀ := mem_closedBall_zero_iff.mp hθ
      exact (norm_shootingDeriv_sub_zero_le b I E hs'_Ioo h₀_s' h₁_s' hρ'₀ hρ' hβ_nn
        hβ₀_s' hβ₁_s' hy_mem' (hmem_ball_r₀ θ hθ)).trans
        ((mul_le_mul_of_nonneg_left hθ_norm hClip_nn).trans hCr₀)
    have hcontr_e : ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ < 1 :=
      (mul_le_mul_of_nonneg_left he_symm_le hε₀_pos.le).trans_lt hcontr₀
    have hg0_bd : ‖shootingMap b F₀ F₁ x s' T ρ' I E b_E 0‖ ≤ C_res * |s' - s| := by
      rw [shootingMap_def, map_zero, add_zero, ← hx.term_eq, ← map_sub]
      calc ‖coordProj b E (twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) T - x T)‖
          ≤ ‖coordProj b E‖ * ‖twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) T - x T‖ :=
            (coordProj b E).le_opNorm _
        _ ≤ ‖coordProj b E‖ * (2 * M_F * Real.exp (β * T) * |s' - s|) :=
            mul_le_mul_of_nonneg_left (hy_bd T ⟨hT_nn, le_rfl⟩) (norm_nonneg _)
        _ = C_res * |s' - s| := by dsimp [C_res, C_y]; ring
    have hres_e : ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ *
        ‖shootingMap b F₀ F₁ x s' T ρ' I E b_E 0 - 0‖ ≤
        r₀ * (1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := by
      rw [sub_zero]
      have hlt4 : |s' - s| < δ₄ := hdist_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : γ_plus * (C_res * |s' - s|) ≤ r₀ * (1 - ε₀ * γ_plus) := by
        calc γ_plus * (C_res * |s' - s|)
            = (γ_plus * C_res) * |s' - s| := by ring
          _ ≤ (γ_plus * C_res + 1) * |s' - s| := by gcongr; linarith
          _ ≤ (γ_plus * C_res + 1) * δ₄ := mul_le_mul_of_nonneg_left hlt4.le (by positivity)
          _ = r₀ * (1 - ε₀ * γ_plus) := mul_div_cancel₀ _ (by positivity)
      have h2 : r₀ * (1 - ε₀ * γ_plus) ≤
          r₀ * (1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := by
        gcongr
      calc ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ *
              ‖shootingMap b F₀ F₁ x s' T ρ' I E b_E 0‖
          ≤ γ_plus * (C_res * |s' - s|) :=
            mul_le_mul he_symm_le hg0_bd (norm_nonneg _) hγp_nn
        _ ≤ r₀ * (1 - ε₀ * γ_plus) := h1
        _ ≤ r₀ * (1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := h2
    obtain ⟨θ, hθ_mem, hθ_eq, hθ_bd, hθ_uniq⟩ :=
      ContractionRoot.exists_unique_eq_of_approximatesLinearOn_closedBall
        hr₀_pos.le hε₀_pos.le happrox hcontr_e hres_e
    rw [sub_zero, sub_zero] at hθ_bd
    have hθ_bd' : ‖θ‖ ≤ (γ_plus * C_res / (1 - ε₀ * γ_plus)) * |s' - s| := by
      have hnum : ‖shootingMap b F₀ F₁ x s' T ρ' I E b_E 0‖ *
          ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ ≤
          (C_res * |s' - s|) * γ_plus :=
        mul_le_mul hg0_bd he_symm_le (norm_nonneg _) (by positivity)
      have hden : 1 - ε₀ * γ_plus ≤
          1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ := by
        have := mul_le_mul_of_nonneg_left he_symm_le hε₀_pos.le
        linarith
      calc ‖θ‖ ≤ ‖shootingMap b F₀ F₁ x s' T ρ' I E b_E 0‖ *
              ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ /
              (1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := hθ_bd
        _ ≤ (C_res * |s' - s|) * γ_plus / (1 - ε₀ * γ_plus) :=
            div_le_div₀ (by positivity) hnum (sub_pos.mpr hcontr₀) hden
        _ = (γ_plus * C_res / (1 - ε₀ * γ_plus)) * |s' - s| := by ring
    exact ⟨θ, hθ_mem, hθ_eq, hθ_bd', hθ_uniq⟩
  -- Assemble the canonical family `xs` and tube-uniqueness radius `ρ_u`
  let θ_fun : ℝ → coordSubspace b Iᶜ := fun s' ↦
    if hs' : s' ∈ ball s δ_s then (hex_s' s' hs').choose else 0
  let xs : ℝ → ℝ → V := fun s' ↦
    perturbedIVPSol b F₀ F₁ x s' T ρ' I (θ_fun s')
  let c : ℝ := γ_plus * C_res / (1 - ε₀ * γ_plus)
  let c_x : ℝ := C_y + Real.exp (β * T) * c
  let ρ_u : ℝ := min ρ' (r₀ / (‖coordProj b Iᶜ‖ + 1))
  have hc_nn : 0 ≤ c := div_nonneg (by positivity) (sub_pos.mpr hcontr₀).le
  have hcx_nn : 0 ≤ c_x := by positivity
  have hρu_pos : 0 < ρ_u := lt_min hρ'₀ (div_pos hr₀_pos (by positivity))
  have hρu_lt_ρ : ρ_u < ρ := (min_le_left _ _).trans_lt hρ'
  have hxs_s : EqOn (xs s) x (Icc 0 T) := by
    have hs_mem_ball : s ∈ ball s δ_s := mem_ball_self hδ_s_pos
    have hθs_zero : θ_fun s = 0 := by
      have hbd : ‖(hex_s' s hs_mem_ball).choose‖ ≤ 0 :=
        (hex_s' s hs_mem_ball).choose_spec.2.2.1.trans_eq (by simp)
      have h0 : (hex_s' s hs_mem_ball).choose = 0 := norm_le_zero_iff.mp hbd
      dsimp only [θ_fun]
      rw [dite_eq_left hs_mem_ball, h0]
    intro t ht
    dsimp only [xs]
    rw [perturbedIVPSol_def, hθs_zero, map_zero, add_zero]
    exact twoModeTubeFlow_eq_self hs hds.tubeSmooth₀_left hds.tubeSmooth₁_right
      (fun τ hτ ↦ hx.hasDerivAt_left hds hτ) (fun τ hτ ↦ hx.hasDerivAt_right hds hτ) hρ'₀ hρ' ht
  refine ⟨δ_s, c, c_x, ρ_u, xs, hδ_s_pos, hc_nn, hcx_nn, hρu_pos, hρu_lt_ρ, hball_sub, hxs_s,
    fun s' hs'_ball ↦ ?_⟩
  have hs'_Ioo : s' ∈ Ioo 0 T := hball_sub hs'_ball
  have hdist_lt : |s' - s| < δ_s := by simpa [mem_ball, Real.dist_eq] using hs'_ball
  have hdist_ρ : |s' - s| ≤ ρ :=
    hdist_lt.le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hsmall_ρ'' : 2 * M_F * |s' - s| * Real.exp (β * T) < ρ'' := by
    have hlt2 : |s' - s| < δ₂ := hdist_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc 2 * M_F * |s' - s| * Real.exp (β * T)
        = C_y * |s' - s| := by dsimp [C_y]; ring
      _ ≤ (C_y + 1) * |s' - s| := by gcongr; linarith
      _ < (C_y + 1) * δ₂ := mul_lt_mul_of_pos_left hlt2 (by positivity)
      _ = ρ'' := mul_div_cancel₀ _ (by positivity)
  have hθ_mem : θ_fun s' ∈ closedBall (0 : coordSubspace b Iᶜ) r₀ := by
    simp only [θ_fun, dite_eq_left hs'_ball]
    exact (hex_s' s' hs'_ball).choose_spec.1
  have hθ_eq : shootingMap b F₀ F₁ x s' T ρ' I E b_E (θ_fun s') = 0 := by
    simp only [θ_fun, dite_eq_left hs'_ball]
    exact (hex_s' s' hs'_ball).choose_spec.2.1
  have hθ_bd : ‖θ_fun s'‖ ≤ c * |s' - s| := by
    simp only [θ_fun, dite_eq_left hs'_ball]
    exact (hex_s' s' hs'_ball).choose_spec.2.2.1
  have hθ_uniq : ∀ θ' ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
      shootingMap b F₀ F₁ x s' T ρ' I E b_E θ' = 0 → θ' = θ_fun s' := by
    simp only [θ_fun, dite_eq_left hs'_ball]
    exact (hex_s' s' hs'_ball).choose_spec.2.2.2
  have hθ_lt : ‖θ_fun s'‖ * Real.exp (2 * β * T) < ρ' - ρ'' := by
    have h1 : ‖θ_fun s'‖ ≤ r_flow := (mem_closedBall_zero_iff.mp hθ_mem).trans hr₀_le_flow
    calc ‖θ_fun s'‖ * Real.exp (2 * β * T)
        ≤ r_flow * Real.exp (2 * β * T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (ρ' - ρ'') / 2 := by dsimp [r_flow]; field_simp
      _ < ρ' - ρ'' := half_lt_self (sub_pos.mpr hρ'')
  have hy_bd := (norm_unperturbedSwitchFlow_sub_le hx hds hρ'₀ hρ' hβ_nn hM_nn
    hβ₀ hβ₁ hM₀ hM₁ hs'_Ioo hdist_ρ (hsmall_ρ''.trans hρ'')).2
  have hy_mem'' : ∀ t ∈ Icc 0 T, twoModeTubeFlow F₀ F₁ x s' T ρ' (x 0) t ∈ ball (x t) ρ'' :=
    fun t ht ↦ by
      rw [mem_ball, dist_eq_norm]
      exact (hy_bd t ht).trans_lt (by simpa only [mul_right_comm] using hsmall_ρ'')
  obtain ⟨_, _, hac, hae⟩ := norm_perturbedSwitchIVPSol_sub_unperturbed_le b I hds
    hρ''₀ hρ'' hρ' hβ_nn hβ₀ hβ₁ hs'_Ioo hdist_ρ hy_mem'' hθ_lt
  have hinit : coordProj b I (xs s' 0) = b_I := by
    dsimp only [xs]
    rw [perturbedIVPSol_zero b F₀ F₁ x hs'_Ioo.1.le T ρ' I (θ_fun s'), map_add, hx.init_eq,
      coordProj_coordIncl_of_disjoint b disjoint_compl_right, add_zero]
  have hterm : coordProj b E (xs s' T) = b_E := by
    have hsub : coordProj b E (xs s' T) - b_E = 0 := by
      simpa [xs, perturbedIVPSol_def, shootingMap_def] using hθ_eq
    exact sub_eq_zero.mp hsub
  have hcompl : coordProj b Iᶜ (xs s' 0) - coordProj b Iᶜ (x 0) = θ_fun s' := by
    dsimp only [xs]
    rw [perturbedIVPSol_init_compl b F₀ F₁ x hs'_Ioo.1.le T ρ' I (θ_fun s'), add_sub_cancel_left]
  have hstate_bd : ∀ t ∈ Icc 0 T, ‖xs s' t - x t‖ ≤ c_x * |s' - s| := fun t ht ↦ by
    have hnom := norm_perturbedSwitchIVPSol_sub_nominal_le b hx hds hρ''₀ hρ'' hρ' hβ_nn hM_nn
      hβ₀ hβ₁ hM₀ hM₁ hs'_Ioo hdist_ρ hsmall_ρ'' hθ_lt t ht
    have hexp_t : Real.exp (β * t) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hβ_nn)
    calc ‖xs s' t - x t‖
        ≤ C_y * |s' - s| + Real.exp (β * t) * ‖θ_fun s'‖ := hnom
      _ ≤ C_y * |s' - s| + Real.exp (β * T) * (c * |s' - s|) :=
          add_le_add_right (mul_le_mul hexp_t hθ_bd (norm_nonneg _) (Real.exp_pos _).le) _
      _ = c_x * |s' - s| := by dsimp [c_x]; ring
  refine ⟨⟨hac, hae, hinit, hterm⟩, by rwa [hcompl], hstate_bd, fun y hy hy_mem_u ↦ ?_⟩
  have hy_mem' : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ' :=
    fun t ht ↦ ball_subset_ball (min_le_left _ _) (hy_mem_u t ht)
  have hy_eq_flow := eqOn_perturbedIVPSol_of_isSwitchedBVPSol b hx hds hρ'₀ hρ'
    hs'_Ioo hdist_ρ hy hy_mem'
  let θ_y : coordSubspace b Iᶜ := coordProj b Iᶜ (y 0 - x 0)
  have hθy_mem : θ_y ∈ closedBall (0 : coordSubspace b Iᶜ) r₀ := by
    rw [mem_closedBall_zero_iff]
    have h0_lt : ‖y 0 - x 0‖ < ρ_u := by
      simpa [mem_ball, dist_eq_norm] using hy_mem_u 0 ⟨le_rfl, hT_nn⟩
    have hρu_le : ρ_u ≤ r₀ / (‖coordProj b Iᶜ‖ + 1) := min_le_right _ _
    calc ‖θ_y‖ ≤ ‖coordProj b Iᶜ‖ * ‖y 0 - x 0‖ := (coordProj b Iᶜ).le_opNorm _
      _ ≤ (‖coordProj b Iᶜ‖ + 1) * ρ_u :=
          mul_le_mul (by linarith) h0_lt.le (norm_nonneg _) (by positivity)
      _ ≤ (‖coordProj b Iᶜ‖ + 1) * (r₀ / (‖coordProj b Iᶜ‖ + 1)) :=
          mul_le_mul_of_nonneg_left hρu_le (by positivity)
      _ = r₀ := mul_div_cancel₀ _ (by positivity)
  have hθy_shoot : shootingMap b F₀ F₁ x s' T ρ' I E b_E θ_y = 0 := by
    rw [shootingMap_def, ← perturbedIVPSol_def b F₀ F₁ x s' T ρ' I θ_y T,
      ← hy_eq_flow ⟨hT_nn, le_rfl⟩, hy.term_eq, sub_self]
  have hθy_eq : coordProj b Iᶜ (y 0 - x 0) = θ_fun s' := hθ_uniq θ_y hθy_mem hθy_shoot
  intro t ht
  rw [hy_eq_flow ht, hθy_eq]

end SwitchPointStability

end Papers.arxiv_2307_09722
