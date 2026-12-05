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

public import Papers.arxiv_2307_09722.SwitchStability

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Objective Derivative with Respect to a Switch Point

Formalization of Section 5 (`\label{DSP}`, Theorem 1 `\label{sp-theorem}`) of
William W. Hager, *Extension of Switch Point Algorithm to Boundary-Value Problems*
(`arXiv:2307.09722v1`):

1. **Jump-linearized variation `Z`**:
   For any perturbed switch point `s' ∈ (0, T)` near `s` and corresponding perturbed BVP solution
   `x^+` with initial `Iᶜ`-shift `θ = coordProj b Iᶜ (x^+ 0 - x 0)`, we propagate the linearized
   perturbation `Z` along `F₀` on `[0, min s s']`, apply the exact switch-jump update
   `Z(max s s') = Z(min s s') + (s' - s) • (F₀(x(s), s) - F₁(x(s), s))`, and propagate along `F₁`
   on `[max s s', T]`. Using the quadratic variational Taylor remainder
   (`ODE.norm_tubeFlow_sub_sub_variationalPropagator_le`) and local joint Lipschitz continuity of
   `F₀, F₁` around `(s, x(s))` (`ODE.IsTubeSmooth.exists_jointLipschitz_near`), we prove uniformly
   for both `s' ≥ s` and `s' < s` that `‖x^+(T) - x(T) - Z(T)‖ ≤ C_δ * |s' - s| ^ 2`.
2. **Adjoint pairing identities**:
   For the unique costate solution `p` of `\label{pd}`, the dual–primal pairing `t ↦ p(t)(Z(t))`
   is constant on `[0, min s s']` and on `[max s s', T]`, giving
   `p(min s s')(Z(min s s')) = 0` and `p(T)(Z(T)) = p(max s s')(Z(max s s'))`.
3. **Switch-point derivative theorem (Theorem 1)**:
   - `hasDerivAt_objective_of_localized_branch`: for any locally tube-bounded family `s' ↦ xs s'`
     solving `\label{s+}` near `s` (with `xs s = x` on `[0, T]`), `s' ↦ C (xs s' T)` has
     two-sided derivative `modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s`
     at `s`.
   - `theorem_switch_point_derivative`: combining Lemma 2 (`lemma_s_stability`), costate existence
     and uniqueness (`existsUnique_isCostateSol`), and `hasDerivAt_objective_of_localized_branch`,
     constructs the canonical locally unique family `s' ↦ xs s'` of perturbed-switch BVP solutions
     and unique costate `p` on `[0, T]`, proving that `s' ↦ C (xs s' T)` has derivative
     `modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s` at `s` (and for every
     tube-localized solution branch).

## Main declarations

* `Papers.arxiv_2307_09722.hasDerivAt_objective_of_localized_branch`
* `Papers.arxiv_2307_09722.theorem_switch_point_derivative`

## Source correspondence

* `main.tex`, Section `\label{DSP}`:
  * `\label{eq0}`, `\label{final}`: proved inside
    `Papers.arxiv_2307_09722.hasDerivAt_objective_of_localized_branch`.
  * Theorem 1:
    `Papers.arxiv_2307_09722.theorem_switch_point_derivative`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

section SwitchDerivativeHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pairing constancy of a costate trajectory `p` against a variational solution `t ↦ Φ_F(t, t₀) v`
on any subinterval `[a, b]` contained in one mode interval where `p` solves the adjoint ODE. -/
private lemma costate_pairing_const_on_mode [CompleteSpace V]
    {F : V → ℝ → V} {x : ℝ → V} {p : ℝ → StrongDual ℝ V} {a b : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn (fun τ ↦ modeJacobian F (x τ) τ) (Icc a b))
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_deriv : ∀ τ ∈ Ioo a b, HasDerivAt p (-ODE.dualCompCLM (modeJacobian F (x τ) τ) (p τ)) τ)
    (t₀ : ℝ) (v : V) :
    p b (ODE.variationalPropagator (fun τ χ ↦ F χ τ) x a b hab b t₀ v) =
      p a (ODE.variationalPropagator (fun τ χ ↦ F χ τ) x a b hab a t₀ v) := by
  let M : ℝ → V →L[ℝ] V := fun τ ↦ modeJacobian F (x τ) τ
  let M_ext := TauCeti.extendIcc a b hab M
  have hM_ext : Continuous M_ext := TauCeti.continuous_extendIcc_of_continuousOn hab hM
  let z : ℝ → V := fun τ ↦ TauCeti.linearPropagator M_ext τ t₀ v
  have hz_cont : Continuous z :=
    ((TauCeti.continuous_linearPropagator hM_ext).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  let φ : ℝ → ℝ := fun τ ↦ p τ (z τ)
  have hφ_cont : ContinuousOn φ (Icc a b) := hp_cont.clm_apply hz_cont.continuousOn
  have hφ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt φ 0 τ := fun τ hτ ↦ by
    have hz_d : HasDerivAt z (modeJacobian F (x τ) τ (z τ)) τ := by
      have hd := TauCeti.hasDerivAt_linearPropagator_apply hM_ext t₀ v τ
      dsimp only [M_ext] at hd
      rwa [TauCeti.extendIcc_of_mem hab M (Ioo_subset_Icc_self hτ)] at hd
    exact ODE.hasDerivAt_dual_eval_zero (hp_deriv τ hτ) hz_d
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ φ τ - φ a) (f' := fun _ ↦ (0 : ℝ))
    (a := a) (b := b) (t₀ := a) (δ := 0) (K := 0) (ε := 0) ⟨le_rfl, hab⟩
    (hφ_cont.sub continuousOn_const)
    (fun τ hτ ↦ (hφ_deriv τ hτ).sub_const (φ a))
    (by simp) (fun _ _ ↦ by simp) b ⟨hab, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Integral representation and classical derivatives on `(0, s)` and `(s, T)` for any costate
solution `p` under `DynamicsSmoothness`. -/
private lemma isCostateSol_hasDerivAt_modes
    {n : ℕ} {b : Module.Basis (Fin n) ℝ V}
    {F₀ F₁ : V → ℝ → V} {C : V → ℝ} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {p : ℝ → StrongDual ℝ V}
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hp : IsCostateSol b F₀ F₁ C x s T I E p) :
    (∀ t ∈ Ioo 0 s, HasDerivAt p (-ODE.dualCompCLM (modeJacobian F₀ (x t) t) (p t)) t) ∧
      ∀ t ∈ Ioo s T, HasDerivAt p (-ODE.dualCompCLM (modeJacobian F₁ (x t) t) (p t)) t := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let hs := Ioo_subset_Icc_self hds.hs_mem
  have hρ'₀ : 0 < ρ / 2 := half_pos hds.radius_pos
  have hρ' : ρ / 2 < ρ := half_lt_self hds.radius_pos
  have h0T : 0 ≤ T := hds.hs_mem.1.le.trans hds.hs_mem.2.le
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    simpa only [uIcc_of_le h0T] using hp.1.continuousOn
  have hM₀ : ContinuousOn (fun τ ↦ modeJacobian F₀ (x τ) τ) (Icc 0 s) :=
    isTubeSmooth_continuousOn_modeJacobian hds.tubeSmooth₀_left hρ'
      (hds.continuousOn_x.mono (Icc_subset_Icc_right hs.2))
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hM₁ : ContinuousOn (fun τ ↦ modeJacobian F₁ (x τ) τ) (Icc s T) :=
    isTubeSmooth_continuousOn_modeJacobian hds.tubeSmooth₁_right hρ'
      (hds.continuousOn_x.mono (Icc_subset_Icc_left hs.1))
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hrhs₀ : ContinuousOn
      (fun τ ↦ -ODE.dualCompCLM (modeJacobian F₀ (x τ) τ) (p τ)) (Icc 0 s) :=
    ((ODE.dualCompCLM : (V →L[ℝ] V) →L[ℝ]
      (StrongDual ℝ V →L[ℝ] StrongDual ℝ V)).continuous.comp_continuousOn hM₀
      |>.clm_apply (hp_cont.mono (Icc_subset_Icc_right hs.2))).neg
  have hrhs₁ : ContinuousOn
      (fun τ ↦ -ODE.dualCompCLM (modeJacobian F₁ (x τ) τ) (p τ)) (Icc s T) :=
    ((ODE.dualCompCLM : (V →L[ℝ] V) →L[ℝ]
      (StrongDual ℝ V →L[ℝ] StrongDual ℝ V)).continuous.comp_continuousOn hM₁
      |>.clm_apply (hp_cont.mono (Icc_subset_Icc_left hs.1))).neg
  let g : ℝ → StrongDual ℝ V := fun τ ↦
    -(ODE.dualCompCLM
      (if τ < s then modeJacobian F₀ (x τ) τ else modeJacobian F₁ (x τ) τ) (p τ))
  have hg₀ : IntegrableOn g (Icc 0 s) :=
    ((hrhs₀.integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
      (fun τ hτ ↦ by simp [g, hτ.2]) measurableSet_Ico).congr_set_ae Ico_ae_eq_Icc.symm
  have hg₁ : IntegrableOn g (Icc s T) :=
    hrhs₁.integrableOn_Icc.congr_fun (fun τ hτ ↦ by simp [g, not_lt.mpr hτ.1]) measurableSet_Icc
  have hg_int : IntegrableOn g (Icc 0 T) :=
    (Icc_union_Icc_eq_Icc hs.1 hs.2) ▸ hg₀.union hg₁
  have hp_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h0T hg_int).1 ⟨hp.1, hp.2.1⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let f₀ := TauCeti.extendIcc 0 s hs.1
      (fun τ ↦ -ODE.dualCompCLM (modeJacobian F₀ (x τ) τ) (p τ))
    have hf₀ : Continuous f₀ := TauCeti.continuous_extendIcc_of_continuousOn hs.1 hrhs₀
    have hd : HasDerivAt (fun r ↦ p 0 + ∫ τ in 0..r, f₀ τ)
        (-ODE.dualCompCLM (modeJacobian F₀ (x t) t) (p t)) t := by
      simpa only [f₀, TauCeti.extendIcc_of_mem hs.1 _ (Ioo_subset_Icc_self ht)] using
        (hf₀.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (p 0)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [hp_int r ⟨hr.1.le, hr.2.le.trans hs.2⟩]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1.le] at hτ
    have hτ_lt : τ < s := hτ.2.trans_lt hr.2
    simp only [g, ite_eq_left hτ_lt, f₀, TauCeti.extendIcc_of_mem hs.1 _ ⟨hτ.1, hτ.2.trans hr.2.le⟩]
  · let f₁ := TauCeti.extendIcc s T hs.2
      (fun τ ↦ -ODE.dualCompCLM (modeJacobian F₁ (x τ) τ) (p τ))
    have hf₁ : Continuous f₁ := TauCeti.continuous_extendIcc_of_continuousOn hs.2 hrhs₁
    have hd : HasDerivAt (fun r ↦ p s + ∫ τ in s..r, f₁ τ)
        (-ODE.dualCompCLM (modeJacobian F₁ (x t) t) (p t)) t := by
      simpa only [f₁, TauCeti.extendIcc_of_mem hs.2 _ (Ioo_subset_Icc_self ht)] using
        (hf₁.integral_hasStrictDerivAt s t).hasDerivAt.const_add (p s)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have hg₀' : IntervalIntegrable g volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hg₀
    have hg₁' : IntervalIntegrable g volume s r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr
        (hg₁.mono_set (Icc_subset_Icc_right hr.2.le))
    rw [hp_int r ⟨hs.1.trans hr.1.le, hr.2.le⟩, hp_int s hs, add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals hg₀' hg₁']
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1.le] at hτ
    simp only [g, ite_eq_right (not_lt.mpr hτ.1), f₁,
      TauCeti.extendIcc_of_mem hs.2 _ ⟨hτ.1, hτ.2.trans hr.2.le⟩]

/-- First-order Taylor remainder over `[a, b]` for a curve `y` solving `y'(t) = F (y t) t` on
`(a, b)` when `F` is jointly `M`-Lipschitz near `(t₀, x₀)` and `y` stays close to `x₀`. -/
private lemma norm_sub_sub_smul_mode_le [CompleteSpace V]
    {F : V → ℝ → V} {y : ℝ → V} {a b t₀ δ : ℝ} {M : ℝ≥0} {x₀ : V}
    (hab : a ≤ b) (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ τ ∈ Ioo a b, HasDerivAt y (F (y τ) τ) τ)
    (hF_cont : ContinuousOn (fun τ ↦ F (y τ) τ) (Icc a b))
    (ht₀_mem : (t₀, x₀) ∈ (Icc a b ∩ closedBall t₀ δ) ×ˢ closedBall x₀ δ)
    (hsub_lip : LipschitzOnWith M (Function.uncurry fun τ χ ↦ F χ τ)
      ((Icc a b ∩ closedBall t₀ δ) ×ˢ closedBall x₀ δ))
    (hmem_t : ∀ τ ∈ Icc a b, τ ∈ closedBall t₀ δ)
    (hmem_y : ∀ τ ∈ Icc a b, y τ ∈ closedBall x₀ δ)
    {C_y : ℝ}
    (hdist_bound : ∀ τ ∈ Icc a b, max |τ - t₀| ‖y τ - x₀‖ ≤ C_y) :
    ‖y b - y a - (b - a) • F x₀ t₀‖ ≤ (M : ℝ) * C_y * (b - a) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hy_cont hy_deriv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hF_cont.integrableOn_Icc)
  have hsub_int : y b - y a - (b - a) • F x₀ t₀ =
      ∫ τ in a..b, (F (y τ) τ - F x₀ t₀) := by
    rw [intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hF_cont.integrableOn_Icc)
        intervalIntegrable_const,
      hftc, intervalIntegral.integral_const]
  rw [hsub_int]
  have hbd : ∀ τ ∈ uIoc a b, ‖F (y τ) τ - F x₀ t₀‖ ≤ (M : ℝ) * C_y := fun τ hτ ↦ by
    have hτ_Icc : τ ∈ Icc a b := Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hτ)
    have hlip := hsub_lip.dist_le_mul (τ, y τ) ⟨⟨hτ_Icc, hmem_t τ hτ_Icc⟩, hmem_y τ hτ_Icc⟩
      (t₀, x₀) ht₀_mem
    have hdist_prod : dist (τ, y τ) (t₀, x₀) ≤ C_y := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact hdist_bound τ hτ_Icc
    simpa only [Function.uncurry, dist_eq_norm] using
      hlip.trans (mul_le_mul_of_nonneg_left hdist_prod M.coe_nonneg)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hint

/-- Uniform Lipschitz modulus `‖x b - x a‖ ≤ M_F * |b - a|` of the nominal switched trajectory
`x` on `[0, T]` when `‖F₀‖, ‖F₁‖ ≤ M_F` on the `ρ'`-tubes. -/
private lemma nominal_lipschitz_on_Icc
    {n : ℕ} {b : Module.Basis (Fin n) ℝ V}
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ ρ' M_F : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ'₀ : 0 < ρ') (hM_nn : 0 ≤ M_F)
    (hM₀ : ∀ q ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖F₀ q.2 q.1‖ ≤ M_F)
    (hM₁ : ∀ q ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖F₁ q.2 q.1‖ ≤ M_F) :
    ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → ‖x v - x u‖ ≤ M_F * |v - u| := by
  have hs := hds.hs_mem
  have hs_mem₀ : s ∈ Icc 0 (min T (s + ρ)) :=
    ⟨hs.1.le, le_min hs.2.le (by linarith [hds.radius_pos])⟩
  have hs_mem₁ : s ∈ Icc (max 0 (s - ρ)) T :=
    ⟨max_le hs.1.le (by linarith [hds.radius_pos]), hs.2.le⟩
  have hseg₀ : ∀ u v : ℝ, u ∈ Icc 0 s → v ∈ Icc 0 s → u ≤ v →
      ‖x v - x u‖ ≤ M_F * (v - u) := by
    intro u v hu hv huv
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun r ↦ x r - x u) (f' := fun r ↦ F₀ (x r) r)
      (a := u) (b := v) (t₀ := u) (δ := 0) (K := 0) (ε := M_F) ⟨le_rfl, huv⟩
      ((hds.continuousOn_x.mono
        (Icc_subset_Icc hu.1 (hv.2.trans hs.2.le))).sub continuousOn_const)
      (fun τ hτ ↦ (hx.hasDerivAt_left hds ⟨hu.1.trans_lt hτ.1, hτ.2.trans_le hv.2⟩).sub_const _)
      (by simp)
      (fun τ hτ ↦ by
        rw [zero_mul, zero_add]
        exact hM₀ (τ, x τ) ⟨⟨hu.1.trans hτ.1.le, (hτ.2.le.trans hv.2).trans hs_mem₀.2⟩,
          mem_closedBall_self hρ'₀.le⟩)
      v ⟨huv, le_rfl⟩
    have hle := hgr.trans (TauCeti.gronwallBound_zero_le_mul_exp le_rfl hM_nn)
    simpa only [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (sub_nonneg.mpr huv)] using hle
  have hseg₁ : ∀ u v : ℝ, u ∈ Icc s T → v ∈ Icc s T → u ≤ v →
      ‖x v - x u‖ ≤ M_F * (v - u) := by
    intro u v hu hv huv
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun r ↦ x r - x u) (f' := fun r ↦ F₁ (x r) r)
      (a := u) (b := v) (t₀ := u) (δ := 0) (K := 0) (ε := M_F) ⟨le_rfl, huv⟩
      ((hds.continuousOn_x.mono
        (Icc_subset_Icc (hs.1.le.trans hu.1) hv.2)).sub continuousOn_const)
      (fun τ hτ ↦ (hx.hasDerivAt_right hds ⟨hu.1.trans_lt hτ.1, hτ.2.trans_le hv.2⟩).sub_const _)
      (by simp)
      (fun τ hτ ↦ by
        rw [zero_mul, zero_add]
        exact hM₁ (τ, x τ) ⟨⟨hs_mem₁.1.trans (hu.1.trans hτ.1.le), hτ.2.le.trans hv.2⟩,
          mem_closedBall_self hρ'₀.le⟩)
      v ⟨huv, le_rfl⟩
    have hle := hgr.trans (TauCeti.gronwallBound_zero_le_mul_exp le_rfl hM_nn)
    simpa only [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (sub_nonneg.mpr huv)] using hle
  have hord : ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → u ≤ v →
      ‖x v - x u‖ ≤ M_F * (v - u) := by
    intro u v hu hv huv
    rcases le_or_gt v s with hvs | hsv
    · exact hseg₀ u v ⟨hu.1, huv.trans hvs⟩ ⟨hu.1.trans huv, hvs⟩ huv
    · rcases le_or_gt s u with hsu | hus
      · exact hseg₁ u v ⟨hsu, hu.2⟩ ⟨hsu.trans huv, hv.2⟩ huv
      · have h1 := hseg₀ u s ⟨hu.1, hus.le⟩ ⟨hs.1.le, le_rfl⟩ hus.le
        have h2 := hseg₁ s v ⟨le_rfl, hs.2.le⟩ ⟨hsv.le, hv.2⟩ hsv.le
        calc ‖x v - x u‖ = ‖(x v - x s) + (x s - x u)‖ := by congr 1; abel
          _ ≤ ‖x v - x s‖ + ‖x s - x u‖ := norm_add_le _ _
          _ ≤ M_F * (v - s) + M_F * (s - u) := add_le_add h2 h1
          _ = M_F * (v - u) := by ring
  intro u v hu hv
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hord u v hu hv huv
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hord v u hv hu hvu

/-- Distance bound `|τ - s| ≤ |s' - s|` for any `τ ∈ [min s s', max s s']`. -/
private lemma abs_sub_le_of_mem_Icc_min_max {s s' τ : ℝ} (hτ : τ ∈ Icc (min s s') (max s s')) :
    |τ - s| ≤ |s' - s| := by
  rcases le_total s s' with hss' | hs's
  · rw [min_eq_left hss', max_eq_right hss'] at hτ
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hss')]
    linarith [hτ.2]
  · rw [min_eq_right hs's, max_eq_left hs's] at hτ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hs's)]
    linarith [hτ.1]

/-- Classical derivatives on `(0, s')` and `(s', T)` for any perturbed-switch BVP solution `y`
remaining in `ball (x t) ρ'` on `[0, T]`. -/
private lemma hasDerivAt_modes_of_perturbed_bvp
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x y : ℝ → V} {s s' T ρ ρ' β : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ₀ : ∀ q ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖fderiv ℝ (fun z ↦ F₀ z q.1) q.2‖ ≤ β)
    (hβ₁ : ∀ q ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖fderiv ℝ (fun z ↦ F₁ z q.1) q.2‖ ≤ β)
    (hs' : s' ∈ Ioo 0 T) (h_dist : |s' - s| ≤ ρ)
    (hy : IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E y)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ') :
    (∀ t ∈ Ioo 0 s', HasDerivAt y (F₀ (y t) t) t) ∧
      ∀ t ∈ Ioo s' T, HasDerivAt y (F₁ (y t) t) t := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hy_flow := eqOn_perturbedIVPSol_of_isSwitchedBVPSol b hx hds hρ'₀ hρ' hs' h_dist hy hy_mem
  obtain ⟨h₀_s', h₁_s'⟩ := hds.tubeSmooth_of_perturbed_switch hs'.1 hs'.2 h_dist
  have hs'_le_min : s' ≤ min T (s + ρ) :=
    le_min hs'.2.le (by linarith [(abs_le.mp h_dist).2])
  have hmax_le_s' : max 0 (s - ρ) ≤ s' :=
    max_le hs'.1.le (by linarith [(abs_le.mp h_dist).1])
  have hβ₀_s' : ∀ q ∈ ODE.tubeSet x 0 s' ρ', ‖fderiv ℝ (fun z ↦ F₀ z q.1) q.2‖ ≤ β :=
    fun q hq ↦ hβ₀ q (ODE.tubeSet_mono_time le_rfl hs'_le_min hq)
  have hβ₁_s' : ∀ q ∈ ODE.tubeSet x s' T ρ', ‖fderiv ℝ (fun z ↦ F₁ z q.1) q.2‖ ≤ β :=
    fun q hq ↦ hβ₁ q (ODE.tubeSet_mono_time hmax_le_s' le_rfl hq)
  have hy_init_eq : x 0 + coordIncl b Iᶜ (coordProj b Iᶜ (y 0 - x 0)) = y 0 := by
    have hprojI : coordProj b I (y 0 - x 0) = 0 := by
      rw [map_sub, hy.init_eq, hx.init_eq, sub_self]
    have hsp := coordIncl_coordProj_add_compl b I (y 0 - x 0)
    rw [hprojI, map_zero, zero_add] at hsp
    rw [hsp]
    abel
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have htf := ODE.hasDerivAt_tubeFlow h₀_s' hρ'₀ hρ' hβ₀_s' ⟨le_rfl, hs'.1.le⟩ (y 0) ht
    have hleft_eq : ∀ r ∈ Icc 0 s', y r = ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 (y 0) r := by
      intro r hr
      have heq := hy_flow ⟨hr.1, hr.2.trans hs'.2.le⟩
      rwa [perturbedIVPSol_def, hy_init_eq,
        twoModeTubeFlow_eq_left F₀ F₁ x s' T ρ' (y 0) hr.2] at heq
    have hcb : ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 (y 0) t ∈ closedBall (x t) ρ' := by
      rw [← hleft_eq t (Ioo_subset_Icc_self ht)]
      exact ball_subset_closedBall (hy_mem t ⟨ht.1.le, ht.2.le.trans hs'.2.le⟩)
    refine (htf.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact hleft_eq r (Ioo_subset_Icc_self hr)
    · rw [ODE.tubeCutField_eq_of_mem_closedBall hcb, ← hleft_eq t (Ioo_subset_Icc_self ht)]
  · let ξ₁ := ODE.tubeFlow (fun τ χ ↦ F₀ χ τ) x 0 s' ρ' 0 (y 0) s'
    have htf := ODE.hasDerivAt_tubeFlow h₁_s' hρ'₀ hρ' hβ₁_s' ⟨le_rfl, hs'.2.le⟩ ξ₁ ht
    have hright_eq : ∀ r ∈ Icc s' T,
        y r = ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s' T ρ' s' ξ₁ r := by
      intro r hr
      have heq := hy_flow ⟨hs'.1.le.trans hr.1, hr.2⟩
      rwa [perturbedIVPSol_def, hy_init_eq,
        twoModeTubeFlow_eq_right F₀ F₁ x hs'.2.le ρ' (y 0) hr.1] at heq
    have hcb : ODE.tubeFlow (fun τ χ ↦ F₁ χ τ) x s' T ρ' s' ξ₁ t ∈ closedBall (x t) ρ' := by
      rw [← hright_eq t (Ioo_subset_Icc_self ht)]
      exact ball_subset_closedBall (hy_mem t ⟨hs'.1.le.trans ht.1.le, ht.2.le⟩)
    refine (htf.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact hright_eq r (Ioo_subset_Icc_self hr)
    · rw [ODE.tubeCutField_eq_of_mem_closedBall hcb, ← hright_eq t (Ioo_subset_Icc_self ht)]

/-- Core quadratic Taylor-linearized approximation and adjoint pairing identities for a single
perturbed switch point `s'` near `s` and its corresponding perturbed BVP solution `y`. -/
private lemma jump_linearized_approximation_and_pairing
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {C : V → ℝ} {x y : ℝ → V} {p : ℝ → StrongDual ℝ V}
    {s s' T ρ ρ' β M_F c_x δ_lip : ℝ} {L M_lip₀ M_lip₁ : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hp : IsCostateSol b F₀ F₁ C x s T I E p)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β) (hM_nn : 0 ≤ M_F) (hcx_nn : 0 ≤ c_x)
    (hδ_lip : 0 < δ_lip)
    (hβ₀ : ∀ q ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖fderiv ℝ (fun z ↦ F₀ z q.1) q.2‖ ≤ β)
    (hβ₁ : ∀ q ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖fderiv ℝ (fun z ↦ F₁ z q.1) q.2‖ ≤ β)
    (hx_lip : ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → ‖x v - x u‖ ≤ M_F * |v - u|)
    (hlip₀ : LipschitzOnWith M_lip₀ (Function.uncurry fun τ χ ↦ F₀ χ τ)
      ((Icc 0 (min T (s + ρ)) ∩ closedBall s δ_lip) ×ˢ closedBall (x s) δ_lip))
    (hlip₁ : LipschitzOnWith M_lip₁ (Function.uncurry fun τ χ ↦ F₁ χ τ)
      ((Icc (max 0 (s - ρ)) T ∩ closedBall s δ_lip) ×ˢ closedBall (x s) δ_lip))
    (hs' : s' ∈ Ioo 0 T) (hdist_ρ : |s' - s| ≤ ρ) (hdist_lip : |s' - s| ≤ δ_lip)
    (hdist_tube : c_x * |s' - s| < ρ') (hdist_lip_y : (M_F + c_x + 1) * |s' - s| ≤ δ_lip)
    (hy : IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E y)
    (hy_bd : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ c_x * |s' - s|) :
    let ΔF : V := F₀ (x s) s - F₁ (x s) s
    let M_lip : ℝ := max (M_lip₀ : ℝ) (M_lip₁ : ℝ)
    let C_Z : ℝ := (c_x + ‖ΔF‖) * Real.exp (2 * β * T)
    let C_quad : ℝ := (L : ℝ) * T * Real.exp (3 * β * T) * c_x ^ 2
    let C_mid : ℝ := 2 * M_lip * (M_F + c_x + 1)
    let C_δ : ℝ := C_quad + Real.exp (β * T) * (C_quad + C_mid)
    ∃ (z_T z_min : V),
      ‖z_min‖ ≤ C_Z * |s' - s| ∧
      ‖y T - x T - z_T‖ ≤ C_δ * |s' - s| ^ 2 ∧
      p (min s s') z_min = 0 ∧
      p T z_T = p (max s s') (z_min + (s' - s) • ΔF) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hs := hds.hs_mem
  have hs_Icc := Ioo_subset_Icc_self hs
  have hT_nn : 0 ≤ T := hs.1.le.trans hs.2.le
  have hs_mem₀ : s ∈ Icc 0 (min T (s + ρ)) :=
    ⟨hs.1.le, le_min hs.2.le (by linarith [hds.radius_pos])⟩
  have hs_mem₁ : s ∈ Icc (max 0 (s - ρ)) T :=
    ⟨max_le hs.1.le (by linarith [hds.radius_pos]), hs.2.le⟩
  have hs'_le_min : s' ≤ min T (s + ρ) :=
    le_min hs'.2.le (by linarith [(abs_le.mp hdist_ρ).2])
  have hmax_le_s' : max 0 (s - ρ) ≤ s' :=
    max_le hs'.1.le (by linarith [(abs_le.mp hdist_ρ).1])
  have hy_mem_ball : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ' := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm]
    exact (hy_bd t ht).trans_lt hdist_tube
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    simpa only [uIcc_of_le hT_nn] using hy.ac.continuousOn
  obtain ⟨hy_deriv₀, hy_deriv₁⟩ := hasDerivAt_modes_of_perturbed_bvp b hx hds hρ'₀ hρ'
    hβ₀ hβ₁ hs' hdist_ρ hy hy_mem_ball
  obtain ⟨hp_d0, hp_d1⟩ := isCostateSol_hasDerivAt_modes hds hp
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    simpa only [uIcc_of_le hT_nn] using hp.1.continuousOn
  let t_min := min s s'
  let t_max := max s s'
  have ht_min_pos : 0 < t_min := lt_min hs.1 hs'.1
  have ht_max_lt : t_max < T := max_lt hs.2 hs'.2
  have ht_min_le_max : t_min ≤ t_max := (min_le_left s s').trans (le_max_left s s')
  have hmax_le_tmin : max 0 (s - ρ) ≤ t_min := le_min hs_mem₁.1 hmax_le_s'
  have htmax_le_min : t_max ≤ min T (s + ρ) := max_le hs_mem₀.2 hs'_le_min
  let ΔF : V := F₀ (x s) s - F₁ (x s) s
  let P_L := ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 t_min ht_min_pos.le t_min 0
  let P_R := ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x t_max T ht_max_lt.le T t_max
  let z_min : V := P_L (y 0 - x 0)
  let z_max : V := z_min + (s' - s) • ΔF
  let z_T : V := P_R z_max
  have h₀_min : ODE.IsTubeSmooth (fun τ χ ↦ F₀ χ τ) x 0 t_min ρ L :=
    hds.tubeSmooth₀_left.mono_time ht_min_pos le_rfl (min_le_left s s')
  have h₁_max : ODE.IsTubeSmooth (fun τ χ ↦ F₁ χ τ) x t_max T ρ L :=
    hds.tubeSmooth₁_right.mono_time ht_max_lt (le_max_left s s') le_rfl
  have hβ₀_min : ∀ q ∈ ODE.tubeSet x 0 t_min ρ', ‖fderiv ℝ (fun z ↦ F₀ z q.1) q.2‖ ≤ β :=
    fun q hq ↦ hβ₀ q (ODE.tubeSet_mono_time le_rfl ((min_le_left s s').trans hs_mem₀.2) hq)
  have hβ₁_max : ∀ q ∈ ODE.tubeSet x t_max T ρ', ‖fderiv ℝ (fun z ↦ F₁ z q.1) q.2‖ ≤ β :=
    fun q hq ↦ hβ₁ q (ODE.tubeSet_mono_time (hs_mem₁.1.trans (le_max_left s s')) le_rfl hq)
  have hM₀_min : ContinuousOn (fun τ ↦ modeJacobian F₀ (x τ) τ) (Icc 0 t_min) :=
    isTubeSmooth_continuousOn_modeJacobian h₀_min hρ'
      (hds.continuousOn_x.mono (Icc_subset_Icc_right (ht_min_le_max.trans ht_max_lt.le)))
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hM₁_max : ContinuousOn (fun τ ↦ modeJacobian F₁ (x τ) τ) (Icc t_max T) :=
    isTubeSmooth_continuousOn_modeJacobian h₁_max hρ'
      (hds.continuousOn_x.mono (Icc_subset_Icc_left (ht_min_pos.le.trans ht_min_le_max)))
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hbx₀_min : ∀ τ ∈ Icc 0 t_min, ‖modeJacobian F₀ (x τ) τ‖ ≤ β :=
    isTubeSmooth_norm_modeJacobian_le hβ₀_min (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hbx₁_max : ∀ τ ∈ Icc t_max T, ‖modeJacobian F₁ (x τ) τ‖ ≤ β :=
    isTubeSmooth_norm_modeJacobian_le hβ₁_max (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hPL_bd : ‖P_L‖ ≤ Real.exp (β * T) := by
    have hb := norm_variationalPropagator_le (t := t_min) (s := 0) ht_min_pos.le hM₀_min hbx₀_min
    rw [sub_zero, abs_of_nonneg ht_min_pos.le] at hb
    exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ht_min_le_max.trans ht_max_lt.le) hβ_nn))
  have hPR_bd : ‖P_R‖ ≤ Real.exp (β * T) := by
    have hb := norm_variationalPropagator_le (t := T) (s := t_max) ht_max_lt.le hM₁_max hbx₁_max
    rw [abs_of_nonneg (sub_nonneg.mpr ht_max_lt.le)] at hb
    exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [ht_min_pos, ht_min_le_max]) hβ_nn))
  have hy0_bd : ‖y 0 - x 0‖ ≤ c_x * |s' - s| := hy_bd 0 ⟨le_rfl, hT_nn⟩
  have hz_min_bd : ‖z_min‖ ≤ (c_x + ‖ΔF‖) * Real.exp (2 * β * T) * |s' - s| := by
    have hexp : Real.exp (β * T) ≤ Real.exp (2 * β * T) :=
      Real.exp_le_exp.mpr (by nlinarith [hT_nn])
    calc ‖z_min‖ ≤ ‖P_L‖ * ‖y 0 - x 0‖ := P_L.le_opNorm _
      _ ≤ Real.exp (β * T) * (c_x * |s' - s|) :=
          mul_le_mul hPL_bd hy0_bd (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * β * T) * ((c_x + ‖ΔF‖) * |s' - s|) :=
          mul_le_mul hexp (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg ΔF])
            (abs_nonneg _)) (by positivity) (Real.exp_pos _).le
      _ = (c_x + ‖ΔF‖) * Real.exp (2 * β * T) * |s' - s| := by ring
  let M_lip : ℝ := max (M_lip₀ : ℝ) (M_lip₁ : ℝ)
  let C_quad : ℝ := (L : ℝ) * T * Real.exp (3 * β * T) * c_x ^ 2
  let C_mid : ℝ := 2 * M_lip * (M_F + c_x + 1)
  -- Left quadratic remainder on `[0, t_min]`
  have hδ_min : ‖y t_min - x t_min - z_min‖ ≤ C_quad * |s' - s| ^ 2 := by
    have hq := ODE.norm_tubeFlow_sub_sub_variationalPropagator_le h₀_min hρ' hβ₀_min
      (left_mem_Icc.2 ht_min_pos.le)
      (hds.continuousOn_x.mono (Icc_subset_Icc_right (ht_min_le_max.trans ht_max_lt.le)))
      (hy_cont.mono (Icc_subset_Icc_right (ht_min_le_max.trans ht_max_lt.le)))
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
      (fun τ hτ ↦ ball_subset_closedBall
        (hy_mem_ball τ ⟨hτ.1, hτ.2.trans (ht_min_le_max.trans ht_max_lt.le)⟩))
      (fun τ hτ ↦ hx.hasDerivAt_left hds ⟨hτ.1, hτ.2.trans_le (min_le_left s s')⟩)
      (fun τ hτ ↦ hy_deriv₀ τ ⟨hτ.1, hτ.2.trans_le (min_le_right s s')⟩)
      t_min ⟨ht_min_pos.le, le_rfl⟩
    rw [sub_zero, max_eq_left hβ_nn] at hq
    have ht_le_T : t_min ≤ T := ht_min_le_max.trans ht_max_lt.le
    have hexp_le : Real.exp (3 * β * t_min) ≤ Real.exp (3 * β * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht_le_T])
    have hsq : ‖y 0 - x 0‖ ^ 2 ≤ c_x ^ 2 * |s' - s| ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hy0_bd 2
    calc ‖y t_min - x t_min - z_min‖
        ≤ (L : ℝ) * t_min * Real.exp (3 * β * t_min) * ‖y 0 - x 0‖ ^ 2 := hq
      _ ≤ (L : ℝ) * T * Real.exp (3 * β * T) * (c_x ^ 2 * |s' - s| ^ 2) := by gcongr
      _ = C_quad * |s' - s| ^ 2 := by dsimp [C_quad]; ring
  -- Jump remainder across `[t_min, t_max]`
  have hδ_jump : ‖(y t_max - x t_max - z_max) - (y t_min - x t_min - z_min)‖ ≤
      C_mid * |s' - s| ^ 2 := by
    have hmem_t_mid : ∀ τ ∈ Icc t_min t_max, τ ∈ closedBall s δ_lip := fun τ hτ ↦ by
      rw [mem_closedBall, Real.dist_eq]
      exact (abs_sub_le_of_mem_Icc_min_max hτ).trans hdist_lip
    have hdist_x_mid : ∀ τ ∈ Icc t_min t_max,
        max |τ - s| ‖x τ - x s‖ ≤ (M_F + c_x + 1) * |s' - s| := fun τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := ⟨ht_min_pos.le.trans hτ.1, hτ.2.trans ht_max_lt.le⟩
      have hτs := abs_sub_le_of_mem_Icc_min_max hτ
      have hxτ : ‖x τ - x s‖ ≤ M_F * |s' - s| :=
        (hx_lip s τ hs_Icc hτT).trans (mul_le_mul_of_nonneg_left hτs hM_nn)
      exact max_le (by nlinarith [abs_nonneg (s' - s)]) (by nlinarith [abs_nonneg (s' - s)])
    have hdist_y_mid : ∀ τ ∈ Icc t_min t_max,
        max |τ - s| ‖y τ - x s‖ ≤ (M_F + c_x + 1) * |s' - s| := fun τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := ⟨ht_min_pos.le.trans hτ.1, hτ.2.trans ht_max_lt.le⟩
      have hτs := abs_sub_le_of_mem_Icc_min_max hτ
      have hyτ : ‖y τ - x s‖ ≤ (M_F + c_x) * |s' - s| := by
        calc ‖y τ - x s‖ = ‖(y τ - x τ) + (x τ - x s)‖ := by congr 1; abel
          _ ≤ ‖y τ - x τ‖ + ‖x τ - x s‖ := norm_add_le _ _
          _ ≤ c_x * |s' - s| + M_F * |s' - s| :=
              add_le_add (hy_bd τ hτT)
                ((hx_lip s τ hs_Icc hτT).trans (mul_le_mul_of_nonneg_left hτs hM_nn))
          _ = (M_F + c_x) * |s' - s| := by ring
      exact max_le (by nlinarith [abs_nonneg (s' - s)]) (by nlinarith [abs_nonneg (s' - s)])
    have hmem_x_mid : ∀ τ ∈ Icc t_min t_max, x τ ∈ closedBall (x s) δ_lip := fun τ hτ ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact (le_max_right |τ - s| ‖x τ - x s‖).trans ((hdist_x_mid τ hτ).trans hdist_lip_y)
    have hmem_y_mid : ∀ τ ∈ Icc t_min t_max, y τ ∈ closedBall (x s) δ_lip := fun τ hτ ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact (le_max_right |τ - s| ‖y τ - x s‖).trans ((hdist_y_mid τ hτ).trans hdist_lip_y)
    have hF₀y_cont : ContinuousOn (fun τ ↦ F₀ (y τ) τ) (Icc t_min t_max) :=
      hds.tubeSmooth₀.continuousOn_uncurry.comp
        (continuousOn_id.prodMk (hy_cont.mono (Icc_subset_Icc ht_min_pos.le ht_max_lt.le)))
        fun τ hτ ↦ ⟨⟨ht_min_pos.le.trans hτ.1, hτ.2.trans htmax_le_min⟩,
          closedBall_subset_closedBall hρ'.le
            (ball_subset_closedBall (hy_mem_ball τ ⟨ht_min_pos.le.trans hτ.1,
              hτ.2.trans ht_max_lt.le⟩))⟩
    have hF₁y_cont : ContinuousOn (fun τ ↦ F₁ (y τ) τ) (Icc t_min t_max) :=
      hds.tubeSmooth₁.continuousOn_uncurry.comp
        (continuousOn_id.prodMk (hy_cont.mono (Icc_subset_Icc ht_min_pos.le ht_max_lt.le)))
        fun τ hτ ↦ ⟨⟨hmax_le_tmin.trans hτ.1, hτ.2.trans ht_max_lt.le⟩,
          closedBall_subset_closedBall hρ'.le
            (ball_subset_closedBall (hy_mem_ball τ ⟨ht_min_pos.le.trans hτ.1,
              hτ.2.trans ht_max_lt.le⟩))⟩
    have hF₀x_cont : ContinuousOn (fun τ ↦ F₀ (x τ) τ) (Icc t_min t_max) :=
      hds.tubeSmooth₀.continuousOn_uncurry.comp
        (continuousOn_id.prodMk
          (hds.continuousOn_x.mono (Icc_subset_Icc ht_min_pos.le ht_max_lt.le)))
        fun τ hτ ↦ ⟨⟨ht_min_pos.le.trans hτ.1, hτ.2.trans htmax_le_min⟩,
          mem_closedBall_self hds.radius_pos.le⟩
    have hF₁x_cont : ContinuousOn (fun τ ↦ F₁ (x τ) τ) (Icc t_min t_max) :=
      hds.tubeSmooth₁.continuousOn_uncurry.comp
        (continuousOn_id.prodMk
          (hds.continuousOn_x.mono (Icc_subset_Icc ht_min_pos.le ht_max_lt.le)))
        fun τ hτ ↦ ⟨⟨hmax_le_tmin.trans hτ.1, hτ.2.trans ht_max_lt.le⟩,
          mem_closedBall_self hds.radius_pos.le⟩
    have hlip₀_mid : LipschitzOnWith M_lip₀ (Function.uncurry fun τ χ ↦ F₀ χ τ)
        ((Icc t_min t_max ∩ closedBall s δ_lip) ×ˢ closedBall (x s) δ_lip) :=
      hlip₀.mono (prod_mono
        (inter_subset_inter_left _ (Icc_subset_Icc ht_min_pos.le htmax_le_min)) Subset.rfl)
    have hlip₁_mid : LipschitzOnWith M_lip₁ (Function.uncurry fun τ χ ↦ F₁ χ τ)
        ((Icc t_min t_max ∩ closedBall s δ_lip) ×ˢ closedBall (x s) δ_lip) :=
      hlip₁.mono (prod_mono
        (inter_subset_inter_left _ (Icc_subset_Icc hmax_le_tmin ht_max_lt.le)) Subset.rfl)
    have hs_mem_mid : (s, x s) ∈ (Icc t_min t_max ∩ closedBall s δ_lip) ×ˢ
        closedBall (x s) δ_lip :=
      ⟨⟨⟨min_le_left s s', le_max_left s s'⟩, mem_closedBall_self hδ_lip.le⟩,
        mem_closedBall_self hδ_lip.le⟩
    rcases le_or_gt s s' with hss' | hs's
    · have htmin_eq : t_min = s := min_eq_left hss'
      have htmax_eq : t_max = s' := max_eq_right hss'
      have hlen_eq : t_max - t_min = |s' - s| := by
        rw [htmax_eq, htmin_eq, abs_of_nonneg (sub_nonneg.mpr hss')]
      have hy_t := norm_sub_sub_smul_mode_le ht_min_le_max
        (hy_cont.mono (Icc_subset_Icc ht_min_pos.le ht_max_lt.le))
        (fun τ hτ ↦ hy_deriv₀ τ ⟨ht_min_pos.trans hτ.1, hτ.2.trans_eq htmax_eq⟩)
        hF₀y_cont hs_mem_mid hlip₀_mid hmem_t_mid hmem_y_mid hdist_y_mid
      have hx_t := norm_sub_sub_smul_mode_le ht_min_le_max
        (hds.continuousOn_x.mono (Icc_subset_Icc ht_min_pos.le ht_max_lt.le))
        (fun τ hτ ↦ hx.hasDerivAt_right hds ⟨htmin_eq ▸ hτ.1, hτ.2.trans ht_max_lt⟩)
        hF₁x_cont hs_mem_mid hlip₁_mid hmem_t_mid hmem_x_mid hdist_x_mid
      have halg : (y t_max - x t_max - z_max) - (y t_min - x t_min - z_min) =
          (y t_max - y t_min - (t_max - t_min) • F₀ (x s) s) -
            (x t_max - x t_min - (t_max - t_min) • F₁ (x s) s) := by
        dsimp only [z_max, ΔF]
        rw [htmax_eq, htmin_eq, smul_sub]
        abel
      rw [halg]
      calc ‖(y t_max - y t_min - (t_max - t_min) • F₀ (x s) s) -
              (x t_max - x t_min - (t_max - t_min) • F₁ (x s) s)‖
          ≤ ‖y t_max - y t_min - (t_max - t_min) • F₀ (x s) s‖ +
              ‖x t_max - x t_min - (t_max - t_min) • F₁ (x s) s‖ := norm_sub_le _ _
        _ ≤ (M_lip₀ : ℝ) * ((M_F + c_x + 1) * |s' - s|) * (t_max - t_min) +
              (M_lip₁ : ℝ) * ((M_F + c_x + 1) * |s' - s|) * (t_max - t_min) :=
            add_le_add hy_t hx_t
        _ ≤ M_lip * ((M_F + c_x + 1) * |s' - s|) * |s' - s| +
              M_lip * ((M_F + c_x + 1) * |s' - s|) * |s' - s| := by
            rw [hlen_eq]
            exact add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg _))
        _ = C_mid * |s' - s| ^ 2 := by dsimp [C_mid]; ring
    · have htmin_eq : t_min = s' := min_eq_right hs's.le
      have htmax_eq : t_max = s := max_eq_left hs's.le
      have hlen_eq : t_max - t_min = |s' - s| := by
        rw [htmax_eq, htmin_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs's.le)]
      have hy_t := norm_sub_sub_smul_mode_le ht_min_le_max
        (hy_cont.mono (Icc_subset_Icc ht_min_pos.le ht_max_lt.le))
        (fun τ hτ ↦ hy_deriv₁ τ ⟨htmin_eq ▸ hτ.1, hτ.2.trans ht_max_lt⟩)
        hF₁y_cont hs_mem_mid hlip₁_mid hmem_t_mid hmem_y_mid hdist_y_mid
      have hx_t := norm_sub_sub_smul_mode_le ht_min_le_max
        (hds.continuousOn_x.mono (Icc_subset_Icc ht_min_pos.le ht_max_lt.le))
        (fun τ hτ ↦ hx.hasDerivAt_left hds ⟨ht_min_pos.trans hτ.1, hτ.2.trans_eq htmax_eq⟩)
        hF₀x_cont hs_mem_mid hlip₀_mid hmem_t_mid hmem_x_mid hdist_x_mid
      have halg : (y t_max - x t_max - z_max) - (y t_min - x t_min - z_min) =
          (y t_max - y t_min - (t_max - t_min) • F₁ (x s) s) -
            (x t_max - x t_min - (t_max - t_min) • F₀ (x s) s) := by
        have hneg : s' - s = -(t_max - t_min) := by rw [htmax_eq, htmin_eq]; ring
        dsimp only [z_max, ΔF]
        rw [hneg, neg_smul, smul_sub]
        abel
      rw [halg]
      calc ‖(y t_max - y t_min - (t_max - t_min) • F₁ (x s) s) -
              (x t_max - x t_min - (t_max - t_min) • F₀ (x s) s)‖
          ≤ ‖y t_max - y t_min - (t_max - t_min) • F₁ (x s) s‖ +
              ‖x t_max - x t_min - (t_max - t_min) • F₀ (x s) s‖ := norm_sub_le _ _
        _ ≤ (M_lip₁ : ℝ) * ((M_F + c_x + 1) * |s' - s|) * (t_max - t_min) +
              (M_lip₀ : ℝ) * ((M_F + c_x + 1) * |s' - s|) * (t_max - t_min) :=
            add_le_add hy_t hx_t
        _ ≤ M_lip * ((M_F + c_x + 1) * |s' - s|) * |s' - s| +
              M_lip * ((M_F + c_x + 1) * |s' - s|) * |s' - s| := by
            rw [hlen_eq]
            exact add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (abs_nonneg _))
        _ = C_mid * |s' - s| ^ 2 := by dsimp [C_mid]; ring
  have hδ_max : ‖y t_max - x t_max - z_max‖ ≤ (C_quad + C_mid) * |s' - s| ^ 2 := by
    calc ‖y t_max - x t_max - z_max‖
        = ‖((y t_max - x t_max - z_max) - (y t_min - x t_min - z_min)) +
            (y t_min - x t_min - z_min)‖ := by congr 1; abel
      _ ≤ ‖(y t_max - x t_max - z_max) - (y t_min - x t_min - z_min)‖ +
            ‖y t_min - x t_min - z_min‖ := norm_add_le _ _
      _ ≤ C_mid * |s' - s| ^ 2 + C_quad * |s' - s| ^ 2 := add_le_add hδ_jump hδ_min
      _ = (C_quad + C_mid) * |s' - s| ^ 2 := by ring
  -- Right quadratic propagation on `[t_max, T]`
  have hδ_T :
      ‖y T - x T - z_T‖ ≤ (C_quad + Real.exp (β * T) * (C_quad + C_mid)) * |s' - s| ^ 2 := by
    have hqR := ODE.norm_tubeFlow_sub_sub_variationalPropagator_le h₁_max hρ' hβ₁_max
      (left_mem_Icc.2 ht_max_lt.le)
      (hds.continuousOn_x.mono (Icc_subset_Icc_left (ht_min_pos.le.trans ht_min_le_max)))
      (hy_cont.mono (Icc_subset_Icc_left (ht_min_pos.le.trans ht_min_le_max)))
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
      (fun τ hτ ↦ ball_subset_closedBall
        (hy_mem_ball τ ⟨(ht_min_pos.le.trans ht_min_le_max).trans hτ.1, hτ.2⟩))
      (fun τ hτ ↦ hx.hasDerivAt_right hds ⟨(le_max_left s s').trans_lt hτ.1, hτ.2⟩)
      (fun τ hτ ↦ hy_deriv₁ τ ⟨(le_max_right s s').trans_lt hτ.1, hτ.2⟩)
      T ⟨ht_max_lt.le, le_rfl⟩
    rw [max_eq_left hβ_nn] at hqR
    have hlen_le : T - t_max ≤ T := by linarith [ht_min_pos, ht_min_le_max]
    have hexp_le : Real.exp (3 * β * (T - t_max)) ≤ Real.exp (3 * β * T) :=
      Real.exp_le_exp.mpr (by nlinarith [hlen_le])
    have hytmax_bd : ‖y t_max - x t_max‖ ≤ c_x * |s' - s| :=
      hy_bd t_max ⟨ht_min_pos.le.trans ht_min_le_max, ht_max_lt.le⟩
    have hsq : ‖y t_max - x t_max‖ ^ 2 ≤ c_x ^ 2 * |s' - s| ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hytmax_bd 2
    have hqR' : ‖y T - x T - P_R (y t_max - x t_max)‖ ≤ C_quad * |s' - s| ^ 2 := by
      calc ‖y T - x T - P_R (y t_max - x t_max)‖
          ≤ (L : ℝ) * (T - t_max) * Real.exp (3 * β * (T - t_max)) *
              ‖y t_max - x t_max‖ ^ 2 := hqR
        _ ≤ (L : ℝ) * T * Real.exp (3 * β * T) * (c_x ^ 2 * |s' - s| ^ 2) := by gcongr
        _ = C_quad * |s' - s| ^ 2 := by dsimp [C_quad]; ring
    have hlin_rem : ‖P_R (y t_max - x t_max - z_max)‖ ≤
        Real.exp (β * T) * (C_quad + C_mid) * |s' - s| ^ 2 := by
      calc ‖P_R (y t_max - x t_max - z_max)‖
          ≤ ‖P_R‖ * ‖y t_max - x t_max - z_max‖ := P_R.le_opNorm _
        _ ≤ Real.exp (β * T) * ((C_quad + C_mid) * |s' - s| ^ 2) :=
            mul_le_mul hPR_bd hδ_max (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (β * T) * (C_quad + C_mid) * |s' - s| ^ 2 := by ring
    have hsp : y T - x T - z_T =
        (y T - x T - P_R (y t_max - x t_max)) + P_R (y t_max - x t_max - z_max) := by
      have hmap : P_R (y t_max - x t_max - z_max) = P_R (y t_max - x t_max) - z_T :=
        map_sub P_R _ _
      rw [hmap]
      abel
    rw [hsp]
    calc ‖(y T - x T - P_R (y t_max - x t_max)) + P_R (y t_max - x t_max - z_max)‖
        ≤ ‖y T - x T - P_R (y t_max - x t_max)‖ + ‖P_R (y t_max - x t_max - z_max)‖ :=
          norm_add_le _ _
      _ ≤ C_quad * |s' - s| ^ 2 + Real.exp (β * T) * (C_quad + C_mid) * |s' - s| ^ 2 :=
          add_le_add hqR' hlin_rem
      _ = (C_quad + Real.exp (β * T) * (C_quad + C_mid)) * |s' - s| ^ 2 := by ring
  -- Adjoint pairing identities on `[0, t_min]` and `[t_max, T]`
  have hpair_L : p t_min z_min = 0 := by
    have hconst := costate_pairing_const_on_mode ht_min_pos.le hM₀_min
      (hp_cont.mono (Icc_subset_Icc_right (ht_min_le_max.trans ht_max_lt.le)))
      (fun τ hτ ↦ hp_d0 τ ⟨hτ.1, hτ.2.trans_le (min_le_left s s')⟩)
      0 (y 0 - x 0)
    have hinit_prop :
        ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 t_min ht_min_pos.le 0 0 (y 0 - x 0) =
          y 0 - x 0 :=
      ODE.variationalPropagator_init ht_min_pos.le hM₀_min 0 (y 0 - x 0)
    rw [hinit_prop] at hconst
    rw [hconst]
    have hp0_mem : p 0 ∈ dualCoordSubspace b I := by
      have hadd := dualCoordIncl_dualCoordProj_add_compl b I (p 0)
      rw [hp.2.2.2, map_zero, add_zero] at hadd
      rw [← hadd]
      exact (dualCoordProj b I (p 0)).2
    have hy0_mem : y 0 - x 0 ∈ coordSubspace b Iᶜ := by
      rw [← coordProj_eq_zero_iff b I, map_sub, hy.init_eq, hx.init_eq, sub_self]
    exact dual_apply_eq_zero_of_disjoint b hp0_mem hy0_mem disjoint_compl_right
  have hpair_R : p T z_T = p t_max z_max := by
    have hconst := costate_pairing_const_on_mode ht_max_lt.le hM₁_max
      (hp_cont.mono (Icc_subset_Icc_left (ht_min_pos.le.trans ht_min_le_max)))
      (fun τ hτ ↦ hp_d1 τ ⟨(le_max_left s s').trans_lt hτ.1, hτ.2⟩)
      t_max z_max
    have hinit_prop :
        ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x t_max T ht_max_lt.le t_max t_max z_max =
          z_max :=
      ODE.variationalPropagator_init ht_max_lt.le hM₁_max t_max z_max
    rwa [hinit_prop] at hconst
  exact ⟨z_T, z_min, hz_min_bd, hδ_T, hpair_L, hpair_R⟩

end SwitchDerivativeHelpers

/-! ### 1. Objective Derivative Along Any Tube-Localized Branch -/

section SwitchPointDerivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Under `IsSwitchedBVPSol`, `DynamicsSmoothness`, `ContDiff ℝ 1 C`, and `IsCostateSol` for `p`,
if `s' ↦ xs s'` is any family of perturbed-switch BVP solutions on `ball s δ` (`δ > 0`) with
`EqOn (xs s) x (Icc 0 T)` and `‖xs s' t - x t‖ ≤ c_x * |s' - s|` on `[0, T]`, then
`s' ↦ C (xs s' T)` has exact two-sided derivative at `s` equal to the Hamiltonian jump
`modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s`. -/
theorem hasDerivAt_objective_of_localized_branch
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {C : V → ℝ} {x : ℝ → V} {p : ℝ → StrongDual ℝ V}
    {s T ρ : ℝ} {L : ℝ≥0} {I E : Finset (Fin n)}
    {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hC : ContDiff ℝ 1 C)
    (hp : IsCostateSol b F₀ F₁ C x s T I E p)
    {δ c_x : ℝ} (hδ : 0 < δ) (hcx_nn : 0 ≤ c_x)
    {xs : ℝ → ℝ → V} (hxs_s : EqOn (xs s) x (Icc 0 T))
    (hxs_sol : ∀ s' ∈ ball s δ,
      IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E (xs s') ∧
      ∀ t ∈ Icc 0 T, ‖xs s' t - x t‖ ≤ c_x * |s' - s|) :
    HasDerivAt (fun s' ↦ C (xs s' T))
      (modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s) s := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have hs := hds.hs_mem
  have hT_nn : 0 ≤ T := hs.1.le.trans hs.2.le
  let ρ' : ℝ := ρ / 2
  have hρ'₀ : 0 < ρ' := half_pos hds.radius_pos
  have hρ' : ρ' < ρ := half_lt_self hds.radius_pos
  obtain ⟨β₀, hβ₀_nn, hβ₀_raw⟩ := hds.tubeSmooth₀.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  obtain ⟨β₁, hβ₁_nn, hβ₁_raw⟩ := hds.tubeSmooth₁.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  let β := max β₀ β₁
  have hβ_nn : 0 ≤ β := hβ₀_nn.trans (le_max_left β₀ β₁)
  have hβ₀ : ∀ q ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ',
      ‖fderiv ℝ (fun y ↦ F₀ y q.1) q.2‖ ≤ β :=
    fun q hq ↦ (hβ₀_raw q hq).trans (le_max_left β₀ β₁)
  have hβ₁ : ∀ q ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ',
      ‖fderiv ℝ (fun y ↦ F₁ y q.1) q.2‖ ≤ β :=
    fun q hq ↦ (hβ₁_raw q hq).trans (le_max_right β₀ β₁)
  obtain ⟨M₀, hM₀_raw⟩ := (ODE.isCompact_tubeSet hds.tubeSmooth₀.continuousOn_center (ρ := ρ'))
    |>.exists_bound_of_continuousOn
      (hds.tubeSmooth₀.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
  obtain ⟨M₁, hM₁_raw⟩ := (ODE.isCompact_tubeSet hds.tubeSmooth₁.continuousOn_center (ρ := ρ'))
    |>.exists_bound_of_continuousOn
      (hds.tubeSmooth₁.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
  let M_F : ℝ := max (max M₀ M₁) 0
  have hM_nn : 0 ≤ M_F := le_max_right _ _
  have hM₀ : ∀ q ∈ ODE.tubeSet x 0 (min T (s + ρ)) ρ', ‖F₀ q.2 q.1‖ ≤ M_F :=
    fun q hq ↦ (hM₀_raw q hq).trans ((le_max_left M₀ M₁).trans (le_max_left _ _))
  have hM₁ : ∀ q ∈ ODE.tubeSet x (max 0 (s - ρ)) T ρ', ‖F₁ q.2 q.1‖ ≤ M_F :=
    fun q hq ↦ (hM₁_raw q hq).trans ((le_max_right M₀ M₁).trans (le_max_left _ _))
  have hs_mem₀ : s ∈ Icc 0 (min T (s + ρ)) :=
    ⟨hs.1.le, le_min hs.2.le (by linarith [hds.radius_pos])⟩
  have hs_mem₁ : s ∈ Icc (max 0 (s - ρ)) T :=
    ⟨max_le hs.1.le (by linarith [hds.radius_pos]), hs.2.le⟩
  obtain ⟨δ₀_lip, hδ₀_lip, M_lip₀, _, hlip₀_raw⟩ :=
    hds.tubeSmooth₀.exists_jointLipschitz_near hs_mem₀ (mem_ball_self hds.radius_pos)
  obtain ⟨δ₁_lip, hδ₁_lip, M_lip₁, _, hlip₁_raw⟩ :=
    hds.tubeSmooth₁.exists_jointLipschitz_near hs_mem₁ (mem_ball_self hds.radius_pos)
  let δ_lip : ℝ := min δ₀_lip δ₁_lip
  have hδ_lip : 0 < δ_lip := lt_min hδ₀_lip hδ₁_lip
  have hlip₀ : LipschitzOnWith M_lip₀ (Function.uncurry fun τ χ ↦ F₀ χ τ)
      ((Icc 0 (min T (s + ρ)) ∩ closedBall s δ_lip) ×ˢ closedBall (x s) δ_lip) :=
    hlip₀_raw.mono (prod_mono
      (inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_left _ _)))
      (closedBall_subset_closedBall (min_le_left _ _)))
  have hlip₁ : LipschitzOnWith M_lip₁ (Function.uncurry fun τ χ ↦ F₁ χ τ)
      ((Icc (max 0 (s - ρ)) T ∩ closedBall s δ_lip) ×ˢ closedBall (x s) δ_lip) :=
    hlip₁_raw.mono (prod_mono
      (inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_right _ _)))
      (closedBall_subset_closedBall (min_le_right _ _)))
  have hx_lip := nominal_lipschitz_on_Icc hx hds hρ'₀ hM_nn hM₀ hM₁
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    simpa only [uIcc_of_le hT_nn] using hp.1.continuousOn
  let δ_a : ℝ := min (min δ (min s (T - s)))
    (min (min ρ (ρ' / (c_x + 1))) (min δ_lip (δ_lip / (M_F + c_x + 1))))
  have hδa_pos : 0 < δ_a :=
    lt_min (lt_min hδ (lt_min hs.1 (sub_pos.mpr hs.2)))
      (lt_min (lt_min hds.radius_pos (div_pos hρ'₀ (by positivity)))
        (lt_min hδ_lip (div_pos hδ_lip (by positivity))))
  let ΔF : V := F₀ (x s) s - F₁ (x s) s
  let M_lip : ℝ := max (M_lip₀ : ℝ) (M_lip₁ : ℝ)
  have hMlip_nn : 0 ≤ M_lip := le_trans M_lip₀.coe_nonneg (le_max_left _ _)
  let C_Z : ℝ := (c_x + ‖ΔF‖) * Real.exp (2 * β * T)
  have hCZ_nn : 0 ≤ C_Z := by positivity
  let C_quad : ℝ := (L : ℝ) * T * Real.exp (3 * β * T) * c_x ^ 2
  let C_mid : ℝ := 2 * M_lip * (M_F + c_x + 1)
  let C_δ : ℝ := C_quad + Real.exp (β * T) * (C_quad + C_mid)
  have hCδ_nn : 0 ≤ C_δ := by positivity
  have hC_fd : HasFDerivAt C (fderiv ℝ C (x T)) (x T) :=
    (hC.differentiable one_ne_zero (x T)).hasFDerivAt
  have hC_lo : (fun w ↦ C w - C (x T) - fderiv ℝ C (x T) (w - x T)) =o[𝓝 (x T)]
      fun w ↦ w - x T := hasFDerivAt_iff_isLittleO.mp hC_fd
  have hp_cont_s : ContinuousAt p s := hp_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hC_ev := (Asymptotics.isLittleO_iff.mp hC_lo) (show 0 < ε / (4 * (c_x + 1)) by positivity)
  obtain ⟨η_C, hηC_pos, hηC⟩ := Metric.mem_nhds_iff.mp hC_ev
  have hp_ev : ∀ᶠ r in 𝓝 s, ‖p r - p s‖ ≤ ε / (4 * (2 * C_Z + ‖ΔF‖ + 1)) := by
    have hball := hp_cont_s.eventually
      (closedBall_mem_nhds (p s) (show 0 < ε / (4 * (2 * C_Z + ‖ΔF‖ + 1)) by positivity))
    filter_upwards [hball] with r hr
    simpa [mem_closedBall, dist_eq_norm] using hr
  obtain ⟨η_p, hηp_pos, hηp⟩ := Metric.mem_nhds_iff.mp hp_ev
  let K_quad : ℝ := (‖fderiv ℝ C (x T)‖ + ‖p T‖) * C_δ
  have hKq_nn : 0 ≤ K_quad := by positivity
  let η : ℝ := min (min δ_a (min η_p (η_C / (c_x + 1)))) (ε / (4 * (K_quad + 1)))
  have hη_pos : 0 < η :=
    lt_min (lt_min hδa_pos (lt_min hηp_pos (div_pos hηC_pos (by positivity))))
      (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds s hη_pos] with s' hs'_η
  have hdist_η : |s' - s| < η := by simpa [mem_ball, Real.dist_eq] using hs'_η
  have hs'_a : s' ∈ ball s δ_a :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hs'_η
  have hdist_a : |s' - s| < δ_a := by simpa [mem_ball, Real.dist_eq] using hs'_a
  have hs'_δ : s' ∈ ball s δ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hs'_a
  have hs'_Ioo : s' ∈ Ioo 0 T := by
    have h1 : |s' - s| < s :=
      hdist_a.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h2 : |s' - s| < T - s :=
      hdist_a.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
  have hdist_ρ : |s' - s| ≤ ρ :=
    hdist_a.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hdist_lip : |s' - s| ≤ δ_lip :=
    hdist_a.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hdist_tube : c_x * |s' - s| < ρ' := by
    have hlt := hdist_a.trans_le
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    calc c_x * |s' - s| ≤ (c_x + 1) * |s' - s| := by gcongr; linarith
      _ < (c_x + 1) * (ρ' / (c_x + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ρ' := mul_div_cancel₀ _ (by positivity)
  have hdist_lip_y : (M_F + c_x + 1) * |s' - s| ≤ δ_lip := by
    have hle := hdist_a.le.trans
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    calc (M_F + c_x + 1) * |s' - s| ≤ (M_F + c_x + 1) * (δ_lip / (M_F + c_x + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = δ_lip := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hxs'_sol, hxs'_bd⟩ := hxs_sol s' hs'_δ
  obtain ⟨z_T, z_min, hz_min_bd, hδ_T, hpair_L, hpair_R⟩ :=
    jump_linearized_approximation_and_pairing b hx hds hp hρ'₀ hρ' hβ_nn hM_nn hcx_nn hδ_lip
      hβ₀ hβ₁ hx_lip hlip₀ hlip₁ hs'_Ioo hdist_ρ hdist_lip hdist_tube hdist_lip_y
      hxs'_sol hxs'_bd
  have hgrad_eq_p : fderiv ℝ C (x T) (xs s' T - x T) = p T (xs s' T - x T) := by
    have hdiff_dual : fderiv ℝ C (x T) - p T ∈ dualCoordSubspace b E := by
      have hsp := dualCoordIncl_dualCoordProj_add_compl b E (fderiv ℝ C (x T) - p T)
      have hEcompl : dualCoordProj b Eᶜ (fderiv ℝ C (x T) - p T) = 0 := by
        rw [map_sub, hp.2.2.1, sub_self]
      rw [hEcompl, map_zero, add_zero] at hsp
      rw [← hsp]
      exact (dualCoordProj b E _).2
    have hdiff_primal : xs s' T - x T ∈ coordSubspace b Eᶜ := by
      rw [← coordProj_eq_zero_iff b E, map_sub, hxs'_sol.term_eq, hx.term_eq, sub_self]
    have hzero := dual_apply_eq_zero_of_disjoint b hdiff_dual hdiff_primal disjoint_compl_right
    rw [sub_apply] at hzero
    exact sub_eq_zero.mp hzero
  have hsplit_obj : C (xs s' T) - C (xs s T) -
      (s' - s) • (modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s) =
      (C (xs s' T) - C (x T) - fderiv ℝ C (x T) (xs s' T - x T)) +
        p T (xs s' T - x T - z_T) +
        (p (max s s') - p (min s s')) z_min +
        (s' - s) * (p (max s s') - p s) ΔF := by
    rw [hxs_s ⟨hT_nn, le_rfl⟩, hgrad_eq_p]
    have hpT_split : p T (xs s' T - x T) = p T (xs s' T - x T - z_T) + p T z_T := by
      have hm : p T (xs s' T - x T - z_T) = p T (xs s' T - x T) - p T z_T := map_sub (p T) _ _
      rw [hm]
      ring
    have hpR_split : p T z_T =
        (p (max s s') - p (min s s')) z_min + (s' - s) * (p (max s s') - p s) ΔF +
          (s' - s) * (modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s) := by
      rw [hpair_R, map_add, map_smul, smul_eq_mul, sub_apply, sub_apply, hpair_L, sub_zero]
      have hH : p s ΔF =
          modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s := by
        simp [ΔF, modeHamiltonian_apply]
      rw [hH]
      ring
    rw [hpT_split, hpR_split, smul_eq_mul]
    ring
  rw [hsplit_obj]
  have hxsT_bd : ‖xs s' T - x T‖ ≤ c_x * |s' - s| := hxs'_bd T ⟨hT_nn, le_rfl⟩
  have hxsT_mem : xs s' T ∈ ball (x T) η_C := by
    rw [mem_ball, dist_eq_norm]
    have hlt := hdist_η.trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    calc ‖xs s' T - x T‖ ≤ c_x * |s' - s| := hxsT_bd
      _ ≤ (c_x + 1) * |s' - s| := by gcongr; linarith
      _ < (c_x + 1) * (η_C / (c_x + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = η_C := mul_div_cancel₀ _ (by positivity)
  have hterm1 : ‖C (xs s' T) - C (x T) - fderiv ℝ C (x T) (xs s' T - x T)‖ ≤
      (ε / 4) * |s' - s| := by
    have h1 := hηC hxsT_mem
    have hc1 : c_x + 1 ≠ 0 := by linarith
    have halg1 : ε / (4 * (c_x + 1)) * (c_x + 1) = ε / 4 := by
      rw [← div_div, div_mul_cancel₀ _ hc1]
    calc ‖C (xs s' T) - C (x T) - fderiv ℝ C (x T) (xs s' T - x T)‖
        ≤ ε / (4 * (c_x + 1)) * ‖xs s' T - x T‖ := h1
      _ ≤ ε / (4 * (c_x + 1)) * (c_x * |s' - s|) :=
          mul_le_mul_of_nonneg_left hxsT_bd (by positivity)
      _ ≤ ε / (4 * (c_x + 1)) * ((c_x + 1) * |s' - s|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
            (by positivity)
      _ = (ε / (4 * (c_x + 1)) * (c_x + 1)) * |s' - s| := by ring
      _ = (ε / 4) * |s' - s| := by rw [halg1]
  have hterm2 : ‖p T (xs s' T - x T - z_T)‖ ≤ (ε / 4) * |s' - s| := by
    have hdist_q : |s' - s| ≤ ε / (4 * (K_quad + 1)) := hdist_η.le.trans (min_le_right _ _)
    have hK1_pos : 0 < K_quad + 1 := add_pos_of_nonneg_of_pos hKq_nn zero_lt_one
    have halg2 : (K_quad + 1) * (ε / (4 * (K_quad + 1))) = ε / 4 := by
      rw [← div_div, mul_comm, div_mul_cancel₀ _ hK1_pos.ne']
    have hpK : ‖p T‖ * C_δ ≤ K_quad :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hCδ_nn
    have hδ_T' : ‖xs s' T - x T - z_T‖ ≤ C_δ * |s' - s| ^ 2 := hδ_T
    calc ‖p T (xs s' T - x T - z_T)‖
        ≤ ‖p T‖ * ‖xs s' T - x T - z_T‖ := (p T).le_opNorm _
      _ ≤ ‖p T‖ * (C_δ * |s' - s| ^ 2) := mul_le_mul_of_nonneg_left hδ_T' (norm_nonneg _)
      _ = (‖p T‖ * C_δ) * |s' - s| ^ 2 := by ring
      _ ≤ K_quad * |s' - s| ^ 2 := mul_le_mul_of_nonneg_right hpK (sq_nonneg _)
      _ = (K_quad * |s' - s|) * |s' - s| := by ring
      _ ≤ ((K_quad + 1) * (ε / (4 * (K_quad + 1)))) * |s' - s| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_add_of_nonneg_right zero_le_one) hdist_q
              (abs_nonneg _) hK1_pos.le) (abs_nonneg _)
      _ = (ε / 4) * |s' - s| := by rw [halg2]
  have hmax_ηp : max s s' ∈ ball s η_p := by
    rw [mem_ball, Real.dist_eq]
    have hlt := hdist_η.trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    rcases le_total s s' with hss' | hs's
    · rwa [max_eq_right hss']
    · rw [max_eq_left hs's, sub_self, abs_zero]
      exact hηp_pos
  have hmin_ηp : min s s' ∈ ball s η_p := by
    rw [mem_ball, Real.dist_eq]
    have hlt := hdist_η.trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    rcases le_total s s' with hss' | hs's
    · rw [min_eq_left hss', sub_self, abs_zero]
      exact hηp_pos
    · rwa [min_eq_right hs's]
  let D_p : ℝ := 2 * C_Z + ‖ΔF‖ + 1
  have hDp_pos : 0 < D_p := by dsimp [D_p]; positivity
  have hDp_ne : D_p ≠ 0 := hDp_pos.ne'
  have halg_Dp : (ε / (4 * D_p)) * D_p = ε / 4 := by
    rw [← div_div, div_mul_cancel₀ _ hDp_ne]
  have hp_max_bd : ‖p (max s s') - p s‖ ≤ ε / (4 * D_p) := hηp hmax_ηp
  have hp_min_bd : ‖p (min s s') - p s‖ ≤ ε / (4 * D_p) := hηp hmin_ηp
  have hterm3 : ‖(p (max s s') - p (min s s')) z_min‖ ≤ (ε / 4) * |s' - s| := by
    have hp_diff : ‖p (max s s') - p (min s s')‖ ≤ 2 * (ε / (4 * D_p)) := by
      calc ‖p (max s s') - p (min s s')‖
          = ‖(p (max s s') - p s) - (p (min s s') - p s)‖ := by congr 1; abel
        _ ≤ ‖p (max s s') - p s‖ + ‖p (min s s') - p s‖ := norm_sub_le _ _
        _ ≤ ε / (4 * D_p) + ε / (4 * D_p) := add_le_add hp_max_bd hp_min_bd
        _ = 2 * (ε / (4 * D_p)) := by ring
    have hcz_le : 2 * C_Z ≤ D_p := by
      dsimp [D_p]
      linarith [norm_nonneg ΔF]
    calc ‖(p (max s s') - p (min s s')) z_min‖
        ≤ ‖p (max s s') - p (min s s')‖ * ‖z_min‖ := (p (max s s') - p (min s s')).le_opNorm _
      _ ≤ (2 * (ε / (4 * D_p))) * (C_Z * |s' - s|) :=
          mul_le_mul hp_diff hz_min_bd (norm_nonneg _) (by positivity)
      _ = (ε / (4 * D_p)) * ((2 * C_Z) * |s' - s|) := by ring
      _ ≤ (ε / (4 * D_p)) * (D_p * |s' - s|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcz_le (abs_nonneg _)) (by positivity)
      _ = ((ε / (4 * D_p)) * D_p) * |s' - s| := by ring
      _ = (ε / 4) * |s' - s| := by rw [halg_Dp]
  have hterm4 : ‖(s' - s) * (p (max s s') - p s) ΔF‖ ≤ (ε / 4) * |s' - s| := by
    have hΔF_le : ‖ΔF‖ ≤ D_p := by
      dsimp [D_p]
      linarith [hCZ_nn]
    rw [norm_mul, Real.norm_eq_abs]
    calc |s' - s| * ‖(p (max s s') - p s) ΔF‖
        ≤ |s' - s| * (‖p (max s s') - p s‖ * ‖ΔF‖) :=
          mul_le_mul_of_nonneg_left ((p (max s s') - p s).le_opNorm ΔF) (abs_nonneg _)
      _ ≤ |s' - s| * ((ε / (4 * D_p)) * D_p) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp_max_bd hΔF_le (norm_nonneg _) (by positivity)) (abs_nonneg _)
      _ = ((ε / (4 * D_p)) * D_p) * |s' - s| := by ring
      _ = (ε / 4) * |s' - s| := by rw [halg_Dp]
  rw [Real.norm_eq_abs (s' - s)]
  have htri4 : ∀ u₁ u₂ u₃ u₄ : ℝ,
      ‖u₁ + u₂ + u₃ + u₄‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ := fun u₁ u₂ u₃ u₄ ↦
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  calc ‖(C (xs s' T) - C (x T) - fderiv ℝ C (x T) (xs s' T - x T)) +
          p T (xs s' T - x T - z_T) +
          (p (max s s') - p (min s s')) z_min +
          (s' - s) * (p (max s s') - p s) ΔF‖
      ≤ ‖C (xs s' T) - C (x T) - fderiv ℝ C (x T) (xs s' T - x T)‖ +
          ‖p T (xs s' T - x T - z_T)‖ +
          ‖(p (max s s') - p (min s s')) z_min‖ +
          ‖(s' - s) * (p (max s s') - p s) ΔF‖ := htri4 _ _ _ _
    _ ≤ (ε / 4) * |s' - s| + (ε / 4) * |s' - s| + (ε / 4) * |s' - s| + (ε / 4) * |s' - s| :=
        add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
    _ = ε * |s' - s| := by ring

/-- If `x` solves `IsSwitchedBVPSol`, `DynamicsSmoothness` holds, `C` is continuously
differentiable (`ContDiff ℝ 1 C`), and both `Φ_{EJ}(T)` and `Ψ_{FI}(T)` are invertible, then there
exist a unique costate trajectory `p` (`IsCostateSol`) on `[0, T]` and a locally unique family
`s' ↦ xs s'` of perturbed-switch BVP solutions on a neighborhood `ball s δ_s ⊆ (0, T)` (with
`xs s = x` on `[0, T]`) such that `s' ↦ C (xs s' T)` is differentiable at `s` with derivative equal
to the Hamiltonian jump `H₀(x(s), p(s), s) - H₁(x(s), p(s), s)`. Moreover, the same derivative
holds for every tube-localized branch of perturbed-switch solutions passing through `x`. -/
theorem theorem_switch_point_derivative
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {C : V → ℝ} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hC : ContDiff ℝ 1 C)
    (hinvΦ : (coordBlock b E Iᶜ
      (stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T)).IsInvertible)
    (hinvΨ : (dualCoordBlock b Eᶜ I
      (costateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T)).IsInvertible) :
    ∃ (δ_s ρ_u : ℝ) (xs : ℝ → ℝ → V) (p : ℝ → StrongDual ℝ V),
      0 < δ_s ∧ 0 < ρ_u ∧ ρ_u < ρ ∧
      ball s δ_s ⊆ Ioo 0 T ∧
      IsCostateSol b F₀ F₁ C x s T I E p ∧
      (∀ q : ℝ → StrongDual ℝ V, IsCostateSol b F₀ F₁ C x s T I E q → EqOn q p (Icc 0 T)) ∧
      EqOn (xs s) x (Icc 0 T) ∧
      (∀ s' ∈ ball s δ_s,
        IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E (xs s') ∧
        ∀ y : ℝ → V, IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E y →
          (∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ_u) → EqOn y (xs s') (Icc 0 T)) ∧
      HasDerivAt (fun s' ↦ C (xs s' T))
        (modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s) s ∧
      ∀ (ys : ℝ → ℝ → V),
        (∀ᶠ s' in 𝓝 s,
          IsSwitchedBVPSol b F₀ F₁ s' T I E b_I b_E (ys s') ∧
          ∀ t ∈ Icc 0 T, ys s' t ∈ ball (x t) ρ_u) →
        HasDerivAt (fun s' ↦ C (ys s' T))
          (modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s) s := by
  obtain ⟨p, hp_sol, hp_uniq⟩ := existsUnique_isCostateSol b hds hinvΨ
  obtain ⟨δ_s, _, c_x, ρ_u, xs, hδ_s, _, hcx_nn, hρu_pos, hρu_lt, hball_sub, hxs_s, hxs_prop⟩ :=
    lemma_s_stability b hx hds hinvΦ
  have hderiv_xs : HasDerivAt (fun s' ↦ C (xs s' T))
      (modeHamiltonian F₀ (x s) (p s) s - modeHamiltonian F₁ (x s) (p s) s) s :=
    hasDerivAt_objective_of_localized_branch b hx hds hC hp_sol hδ_s hcx_nn hxs_s
      fun s' hs' ↦ ⟨(hxs_prop s' hs').1, (hxs_prop s' hs').2.2.1⟩
  refine ⟨δ_s, ρ_u, xs, p, hδ_s, hρu_pos, hρu_lt, hball_sub, hp_sol, hp_uniq, hxs_s,
    fun s' hs' ↦ ⟨(hxs_prop s' hs').1, (hxs_prop s' hs').2.2.2⟩, hderiv_xs,
    fun ys hys_ev ↦ ?_⟩
  refine hderiv_xs.congr_of_eventuallyEq ?_
  filter_upwards [hys_ev, Metric.ball_mem_nhds s hδ_s] with s' ⟨hys_sol, hys_ball⟩ hs'_ball
  have heq : EqOn (ys s') (xs s') (Icc 0 T) :=
    (hxs_prop s' hs'_ball).2.2.2 (ys s') hys_sol hys_ball
  rw [heq ⟨hds.hs_mem.1.le.trans hds.hs_mem.2.le, le_rfl⟩]

end SwitchPointDerivative

end Papers.arxiv_2307_09722
