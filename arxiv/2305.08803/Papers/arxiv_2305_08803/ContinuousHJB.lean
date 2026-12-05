module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Kirsten, Luca Saluzzi, "A
   multilinear HJB-POD method for the optimal control of PDEs", arXiv:2305.08803 (v1),
   https://arxiv.org/abs/2305.08803. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2305_08803.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Continuous Dynamic Programming Principle and HJB Verification (Section 2)

This module formalizes the continuous-time finite-horizon optimal control foundations of Section 2
of Gerhard Kirsten and Luca Saluzzi, *A multilinear HJB-POD method for the optimal control of PDEs*
(`arXiv:2305.08803v1`): Carathéodory trajectory well-posedness and state-perturbation bounds,
Bolza cost and value-function Lipschitz bounds, Bellman's Dynamic Programming Principle
`\eqref{dpp}`, and the classical Hamilton-Jacobi-Bellman verification theorem for `\eqref{HJB}`
and `\eqref{feedback}`.

## Main declarations

- `norm_sub_stateTrajectory_le`, `abs_costFunctional_le`, `bddBelow_achievableCosts`: trajectory
  growth and uniform Bolza cost bounds from `\eqref{Mf}`.
- `isCaratheodoryLipschitzOn_control`, `existsUnique_stateTrajectoryOn`, `abs_valueFunction_le`,
  `valueFunction_terminal`, `norm_stateTrajectory_sub_le`, `abs_valueFunction_sub_le`:
  Carathéodory existence, uniqueness, terminal identity, and global state Lipschitzness of
  `valueFunction`.
- `spliceControl`, `spliceControl_mem_admissibleControls`, `valueFunction_dpp_le`,
  `le_valueFunction_dpp`, `valueFunction_dpp`: control concatenation and Bellman's Dynamic
  Programming Principle `\eqref{dpp}`.
- `isClassicalHJBSolution_le_costFunctional`, `isClassicalHJBSolution_le_valueFunction`,
  `isClassicalHJBSolution_eq_costFunctional_of_optimal`, `isClassicalHJBSolution_eq_valueFunction`,
  `isClassicalHJBSolution_eq_valueFunction_finiteDimensional`,
  `classicalHJB_verification_joint_witness`: verification theorem connecting
  `IsClassicalHJBSolution` and `IsOptimalFeedbackControl` to `valueFunction`, together with a
  non-degenerate 2D joint-hypotheses witness for verification and Bellman's DPP.

## Source correspondence

- `KS_JSC.tex` lines 274–360 (Section 2: `\eqref{eq}`,
  `\eqref{cost}`, `\eqref{Mf}`–`\eqref{Lg}`, `\eqref{value_fun}`, `\eqref{dpp}`, `\eqref{HJB}`,
  `\eqref{feedback}`).
-/

public section

namespace Papers.arxiv_2305_08803

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Trajectory Well-Posedness, Cost Bounds, and Value-Function Regularity -/

section TrajectoryAndCostBounds

private lemma ae_of_forall_mem_Icc {P : ℝ → Prop} {t T : ℝ} (htT : t ≤ T)
    (h : ∀ s ∈ Icc t T, P s) :
    ∀ᵐ s ∂volume, s ∈ uIoc t T → P s := by
  refine Eventually.of_forall fun s hs ↦ h s ?_
  rw [← uIcc_of_le htT]
  exact uIoc_subset_uIcc hs

private lemma intervalIntegrable_subIcc {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    {t a b T : ℝ} (hInt : IntegrableOn F (Icc t T)) (hta : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    IntervalIntegrable F volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hInt.mono_set (Icc_subset_Icc hta hbT))

/-- State displacement bound along a Carathéodory trajectory under `\eqref{Mf}` (`KS_JSC.tex`
lines 292–296). -/
theorem norm_sub_stateTrajectory_le {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U_sp] {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ}
    {U : Set U_sp} {t T M_f M_L M_g : ℝ}
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    {x : E} {u : ℝ → U_sp} {y : ℝ → E} (hu : u ∈ admissibleControls t T U)
    (hy : IsStateTrajectoryOn f t T x u y) {s : ℝ} (hs : s ∈ Icc t T) :
    ‖y s - x‖ ≤ (s - t) * M_f := by
  obtain ⟨_, _, _, hf_bdd, _, _⟩ := isBoundedControlProblem_iff.mp hbdd
  obtain ⟨_, _, hf_int, hsol⟩ := isStateTrajectoryOn_iff.mp hy
  have hu_mem := (mem_admissibleControls_iff.mp hu).2
  rw [hsol s hs, add_sub_cancel_left]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
    (f := fun τ ↦ f (y τ) (u τ) τ) (C := M_f) fun τ hτ ↦ by
      rw [uIoc_of_le hs.1] at hτ
      have hτ_mem : τ ∈ Icc t T := ⟨hτ.1.le, hτ.2.trans hs.2⟩
      exact hf_bdd (y τ) (u τ) (hu_mem τ hτ_mem) τ hτ_mem
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1), mul_comm] at hnorm
  exact hnorm

/-- Uniform upper bound `|J_{x,t}(u)| ≤ (T - t) * M_L + M_g` on `costFunctional` from
`\eqref{Mf}` (`KS_JSC.tex` lines 288, 293). -/
theorem abs_costFunctional_le {E U_sp : Type*} [NormedAddCommGroup E] [MeasurableSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g : ℝ} (htT : t ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    {u : ℝ → U_sp} (hu : u ∈ admissibleControls t T U) (y : ℝ → E) :
    |costFunctional L g t T y u| ≤ (T - t) * M_L + M_g := by
  obtain ⟨_, _, _, _, hL_bdd, hg_bdd⟩ := isBoundedControlProblem_iff.mp hbdd
  have hu_mem := (mem_admissibleControls_iff.mp hu).2
  rw [costFunctional_apply]
  have hint_le : |∫ s in t..T, L (y s) (u s) s| ≤ M_L * (T - t) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := T)
      (f := fun s ↦ L (y s) (u s) s) (C := M_L) fun s hs ↦ by
        rw [uIoc_of_le htT] at hs
        have hs_mem : s ∈ Icc t T := ⟨hs.1.le, hs.2⟩
        exact hL_bdd (y s) (u s) (hu_mem s hs_mem) s hs_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htT)] at h
    exact h
  calc |((∫ s in t..T, L (y s) (u s) s) + g (y T))|
      ≤ |∫ s in t..T, L (y s) (u s) s| + |g (y T)| := abs_add_le _ _
    _ ≤ M_L * (T - t) + M_g := add_le_add hint_le (hg_bdd (y T))
    _ = (T - t) * M_L + M_g := by ring

/-- Under `IsBoundedControlProblem`, `achievableCosts` is bounded below by
`-((T - t) * M_L + M_g)` (`KS_JSC.tex` lines 293, 341). -/
theorem bddBelow_achievableCosts {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace U_sp] {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ}
    {U : Set U_sp} {t T M_f M_L M_g : ℝ} (htT : t ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g) (x : E) :
    BddBelow (achievableCosts f L g U T x t) := by
  refine ⟨-((T - t) * M_L + M_g), ?_⟩
  rintro J hJ
  obtain ⟨u, hu, y, _, _, rfl⟩ := mem_achievableCosts_iff.mp hJ
  exact neg_le_of_abs_le (abs_costFunctional_le htT hbdd hu y)

private lemma aestronglyMeasurable_comp_control {E U_sp : Type*} [NormedAddCommGroup E]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {φ : U_sp → ℝ → E} (hφ : Continuous fun p : U_sp × ℝ ↦ φ p.1 p.2)
    {u : ℝ → U_sp} (hu : Measurable u) (t T : ℝ) :
    AEStronglyMeasurable (fun s ↦ φ (u s) s) (volume.restrict (Icc t T)) :=
  hφ.comp_aestronglyMeasurable (hu.prodMk measurable_id).aestronglyMeasurable

/-- Under `IsBoundedControlProblem`, `IsStateLipschitzControlProblem`, and continuity of
`(u, s) ↦ f z u s`, the controlled vector field `(s, z) ↦ f z (u s) s` is
`L¹`-Carathéodory-Lipschitz on `[t, T]` (`KS_JSC.tex` lines 292–315). -/
theorem isCaratheodoryLipschitzOn_control {E U_sp : Type*} [NormedAddCommGroup E]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g L_f L_L L_g : ℝ} (htT : t ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    {u : ℝ → U_sp} (hu : u ∈ admissibleControls t T U) :
    ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (u s) s) t T (fun _ ↦ L_f) := by
  obtain ⟨_, _, _, hf_bdd, _, _⟩ := isBoundedControlProblem_iff.mp hbdd
  obtain ⟨hLf_nn, _, _, hf_lip, _, _⟩ := isStateLipschitzControlProblem_iff.mp hlip
  obtain ⟨hu_meas, hu_mem⟩ := mem_admissibleControls_iff.mp hu
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨htT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall (fun _ ↦ hLf_nn),
    fun z ↦ aestronglyMeasurable_comp_control (hf_cont z) hu_meas t T, ?_, ?_⟩
  · refine IntegrableOn.of_bound measure_Icc_lt_top
      (aestronglyMeasurable_comp_control (hf_cont 0) hu_meas t T) M_f ?_
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun s hs ↦ hf_bdd 0 (u s) (hu_mem s hs) s hs)
  · exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun s hs x y ↦ hf_lip x y (u s) (hu_mem s hs) s hs)

/-- Carathéodory existence, uniqueness, and running-cost integrability for any admissible control
`u ∈ admissibleControls t T U` (`KS_JSC.tex` lines 276–315). -/
theorem existsUnique_stateTrajectoryOn {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g L_f L_L L_g : ℝ} (htT : t ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2)
    (x : E) {u : ℝ → U_sp} (hu : u ∈ admissibleControls t T U) :
    let hf := isCaratheodoryLipschitzOn_control htT hbdd hlip hf_cont hu
    let y := hf.forwardSol x
    IsStateTrajectoryOn f t T x u y ∧
      IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
      ∀ y' : ℝ → E, IsStateTrajectoryOn f t T x u y' → EqOn y' y (Icc t T) := by
  intro hf y
  have hy_cont := hf.continuousOn_forwardSol x
  have hy_traj : IsStateTrajectoryOn f t T x u y :=
    isStateTrajectoryOn_iff.mpr
      ⟨htT, hy_cont, hf.integrableOn_comp hy_cont, hf.forwardSol_eq_add_intervalIntegral x⟩
  let G : ℝ → E × ℝ → E × ℝ := fun s p ↦ (0, L p.1 (u s) s)
  have hG_car : ODE.IsCaratheodoryLipschitzOn G t T (fun _ ↦ L_L) := by
    obtain ⟨_, hML_nn, _, _, hL_bdd, _⟩ := isBoundedControlProblem_iff.mp hbdd
    obtain ⟨_, hLL_nn, _, _, hL_lip, _⟩ := isStateLipschitzControlProblem_iff.mp hlip
    obtain ⟨hu_meas, hu_mem⟩ := mem_admissibleControls_iff.mp hu
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨htT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall (fun _ ↦ hLL_nn), fun p ↦ ?_, ?_, ?_⟩
    · refine aestronglyMeasurable_comp_control (E := E × ℝ)
        (φ := fun v s ↦ ((0 : E), L p.1 v s)) ?_ hu_meas t T
      exact continuous_const.prodMk (hL_cont p.1)
    · refine IntegrableOn.of_bound measure_Icc_lt_top
        (aestronglyMeasurable_comp_control (E := E × ℝ)
          (φ := fun v s ↦ ((0 : E), L 0 v s)) (continuous_const.prodMk (hL_cont 0))
          hu_meas t T) M_L ?_
      exact (ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun s hs ↦ by
          rw [show G s 0 = ((0 : E), L 0 (u s) s) from rfl, Prod.norm_def, norm_zero,
            Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
          exact hL_bdd 0 (u s) (hu_mem s hs) s hs)
    · exact (ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun s hs p₁ p₂ ↦ by
          have h1 : ‖p₁.1 - p₂.1‖ ≤ ‖p₁ - p₂‖ := le_max_left _ _
          have h2 : |L p₁.1 (u s) s - L p₂.1 (u s) s| ≤ L_L * ‖p₁.1 - p₂.1‖ :=
            hL_lip p₁.1 p₂.1 (u s) (hu_mem s hs) s hs
          simpa [G, Prod.norm_def, Real.norm_eq_abs] using
            h2.trans (mul_le_mul_of_nonneg_left h1 hLL_nn))
  have hG_int : IntegrableOn (fun s ↦ G s (y s, (0 : ℝ))) (Icc t T) :=
    hG_car.integrableOn_comp (hy_cont.prodMk continuousOn_const)
  have hL_int : IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) :=
    (ContinuousLinearMap.snd ℝ E ℝ).integrable_comp hG_int
  refine ⟨hy_traj, hL_int, fun y' hy' ↦ ?_⟩
  obtain ⟨_, hy'_cont, _, hsol'⟩ := isStateTrajectoryOn_iff.mp hy'
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral hy'_cont hsol'

private theorem costFunctional_mem_achievableCosts {E U_sp : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace U_sp]
    [TopologicalSpace.PseudoMetrizableSpace U_sp] [SecondCountableTopology U_sp]
    [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g L_f L_L L_g : ℝ} (htT : t ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2)
    (x : E) {u : ℝ → U_sp} (hu : u ∈ admissibleControls t T U) :
    let y := (isCaratheodoryLipschitzOn_control htT hbdd hlip hf_cont hu).forwardSol x
    costFunctional L g t T y u ∈ achievableCosts f L g U T x t := by
  obtain ⟨hy_traj, hL_int, _⟩ :=
    existsUnique_stateTrajectoryOn htT hbdd hlip hf_cont hL_cont x hu
  exact mem_achievableCosts_iff.mpr ⟨u, hu, _, hy_traj, hL_int, rfl⟩

/-- Uniform bound `|v(x, t)| ≤ (T - t) * M_L + M_g` on the continuous value function (`KS_JSC.tex`
lines 293, 341). -/
theorem abs_valueFunction_le {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp} (hU : U.Nonempty)
    {t T M_f M_L M_g L_f L_L L_g : ℝ} (htT : t ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : E) :
    |valueFunction f L g U T x t| ≤ (T - t) * M_L + M_g := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hu : (fun _ : ℝ ↦ u₀) ∈ admissibleControls t T U :=
    mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hu₀⟩
  have hmem := costFunctional_mem_achievableCosts htT hbdd hlip hf_cont hL_cont x hu
  have hne : (achievableCosts f L g U T x t).Nonempty := ⟨_, hmem⟩
  have hbd : BddBelow (achievableCosts f L g U T x t) := bddBelow_achievableCosts htT hbdd x
  rw [valueFunction_def]
  refine abs_le.mpr ⟨le_csInf hne fun J hJ ↦ ?_, (csInf_le hbd hmem).trans ?_⟩
  · obtain ⟨u', hu', y', _, _, rfl⟩ := mem_achievableCosts_iff.mp hJ
    exact (abs_le.mp (abs_costFunctional_le htT hbdd hu' y')).1
  · exact (abs_le.mp (abs_costFunctional_le htT hbdd hu _)).2

/-- Terminal boundary value `v(x, T) = g(x)` of `valueFunction` (`KS_JSC.tex` lines 288, 341,
353). -/
theorem valueFunction_terminal {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp} (hU : U.Nonempty)
    {T M_f M_L M_g L_f L_L L_g : ℝ}
    (hbdd : IsBoundedControlProblem f L g U T T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U T T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : E) :
    valueFunction f L g U T x T = g x := by
  have heq : ∀ J ∈ achievableCosts f L g U T x T, J = g x := by
    intro J hJ
    obtain ⟨u, _, y, hy_traj, _, rfl⟩ := mem_achievableCosts_iff.mp hJ
    have hyT : y T = x := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        (isStateTrajectoryOn_iff.mp hy_traj).2.2.2 T (right_mem_Icc.mpr le_rfl)
    simp only [costFunctional_apply, intervalIntegral.integral_same, zero_add, hyT]
  obtain ⟨u₀, hu₀⟩ := hU
  have hu : (fun _ : ℝ ↦ u₀) ∈ admissibleControls T T U :=
    mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hu₀⟩
  have hmem := costFunctional_mem_achievableCosts le_rfl hbdd hlip hf_cont hL_cont x hu
  rw [valueFunction_def]
  exact le_antisymm
    ((csInf_le ⟨g x, fun J hJ ↦ (heq J hJ).ge⟩ hmem).trans (heq _ hmem).le)
    (le_csInf ⟨_, hmem⟩ fun J hJ ↦ (heq J hJ).ge)

/-- Grönwall stability of controlled trajectories with respect to initial state `x`. -/
theorem norm_stateTrajectory_sub_le {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g L_f L_L L_g : ℝ} (htT : t ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    {x₁ x₂ : E} {u : ℝ → U_sp} (hu : u ∈ admissibleControls t T U) {y₁ y₂ : ℝ → E}
    (hy₁ : IsStateTrajectoryOn f t T x₁ u y₁) (hy₂ : IsStateTrajectoryOn f t T x₂ u y₂)
    {s : ℝ} (hs : s ∈ Icc t T) :
    ‖y₁ s - y₂ s‖ ≤ ‖x₁ - x₂‖ * Real.exp (L_f * (s - t)) := by
  have hf_car := isCaratheodoryLipschitzOn_control htT hbdd hlip hf_cont hu
  obtain ⟨_, hy₁_cont, _, hsol₁⟩ := isStateTrajectoryOn_iff.mp hy₁
  obtain ⟨_, hy₂_cont, hy₂_int, hsol₂⟩ := isStateTrajectoryOn_iff.mp hy₂
  have hy₁t : y₁ t = x₁ := by
    simpa [intervalIntegral.integral_same] using hsol₁ t (left_mem_Icc.mpr htT)
  have hy₂t : y₂ t = x₂ := by
    simpa [intervalIntegral.integral_same] using hsol₂ t (left_mem_Icc.mpr htT)
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s z ↦ f z (u s) s) (f₂ := fun s z ↦ f z (u s) s) hf_car hy₁_cont hy₂_cont hy₂_int
    (fun r hr ↦ by rw [hy₁t]; exact hsol₁ r hr) (fun r hr ↦ by rw [hy₂t]; exact hsol₂ r hr) s hs
  simpa [hy₁t, hy₂t, sub_self, norm_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (s - t) L_f] using hbound

/-- Global spatial Lipschitz continuity of `valueFunction` (`KS_JSC.tex` lines 299–313, 341). -/
theorem abs_valueFunction_sub_le {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp} (hU : U.Nonempty)
    {t T M_f M_L M_g L_f L_L L_g : ℝ} (htT : t ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x₁ x₂ : E) :
    |valueFunction f L g U T x₁ t - valueFunction f L g U T x₂ t| ≤
      ((T - t) * L_L + L_g) * Real.exp (L_f * (T - t)) * ‖x₁ - x₂‖ := by
  obtain ⟨hLf_nn, hLL_nn, hLg_nn, _, hL_lip, hg_lip⟩ := isStateLipschitzControlProblem_iff.mp hlip
  have hhalf : ∀ z₁ z₂ : E,
      valueFunction f L g U T z₁ t - valueFunction f L g U T z₂ t ≤
        ((T - t) * L_L + L_g) * Real.exp (L_f * (T - t)) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    obtain ⟨u₀, hu₀⟩ := hU
    have hu₀_adm : (fun _ : ℝ ↦ u₀) ∈ admissibleControls t T U :=
      mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hu₀⟩
    have hne : (achievableCosts f L g U T z₂ t).Nonempty :=
      ⟨_, costFunctional_mem_achievableCosts htT hbdd hlip hf_cont hL_cont z₂ hu₀_adm⟩
    have hbd : BddBelow (achievableCosts f L g U T z₁ t) := bddBelow_achievableCosts htT hbdd z₁
    let K₁ : ℝ := ((T - t) * L_L + L_g) * Real.exp (L_f * (T - t)) * ‖z₁ - z₂‖
    suffices hle : valueFunction f L g U T z₁ t - K₁ ≤ valueFunction f L g U T z₂ t by linarith
    rw [valueFunction_def, valueFunction_def]
    refine le_csInf hne fun J hJ ↦ ?_
    rw [sub_le_iff_le_add]
    obtain ⟨u, hu, y₂, hy₂_traj, hL₂_int, rfl⟩ := mem_achievableCosts_iff.mp hJ
    obtain ⟨hy₁_traj, hL₁_int, _⟩ :=
      existsUnique_stateTrajectoryOn htT hbdd hlip hf_cont hL_cont z₁ hu
    set y₁ := (isCaratheodoryLipschitzOn_control htT hbdd hlip hf_cont hu).forwardSol z₁
    have hmem₁ : costFunctional L g t T y₁ u ∈ achievableCosts f L g U T z₁ t :=
      mem_achievableCosts_iff.mpr ⟨u, hu, y₁, hy₁_traj, hL₁_int, rfl⟩
    have hinf₁ : sInf (achievableCosts f L g U T z₁ t) ≤ costFunctional L g t T y₁ u :=
      csInf_le hbd hmem₁
    have hdiff : costFunctional L g t T y₁ u - costFunctional L g t T y₂ u ≤
        ((T - t) * L_L + L_g) * Real.exp (L_f * (T - t)) * ‖z₁ - z₂‖ := by
      have hu_mem := (mem_admissibleControls_iff.mp hu).2
      have hL₁_ii := intervalIntegrable_subIcc hL₁_int le_rfl htT le_rfl
      have hL₂_ii := intervalIntegrable_subIcc hL₂_int le_rfl htT le_rfl
      have hint_sub : |∫ s in t..T, (L (y₁ s) (u s) s - L (y₂ s) (u s) s)| ≤
          (L_L * (‖z₁ - z₂‖ * Real.exp (L_f * (T - t)))) * (T - t) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := T)
          (f := fun s ↦ L (y₁ s) (u s) s - L (y₂ s) (u s) s)
          (C := L_L * (‖z₁ - z₂‖ * Real.exp (L_f * (T - t)))) fun s hs ↦ by
            rw [uIoc_of_le htT] at hs
            have hs_mem : s ∈ Icc t T := ⟨hs.1.le, hs.2⟩
            rw [Real.norm_eq_abs]
            refine (hL_lip (y₁ s) (y₂ s) (u s) (hu_mem s hs_mem) s hs_mem).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ hLL_nn
            refine (norm_stateTrajectory_sub_le htT hbdd hlip hf_cont hu hy₁_traj hy₂_traj
              hs_mem).trans ?_
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs_mem.2 t)
                hLf_nn)) (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htT)] at h
        exact h
      have hg_sub : |g (y₁ T) - g (y₂ T)| ≤ L_g * (‖z₁ - z₂‖ * Real.exp (L_f * (T - t))) :=
        (hg_lip (y₁ T) (y₂ T)).trans (mul_le_mul_of_nonneg_left
          (norm_stateTrajectory_sub_le htT hbdd hlip hf_cont hu hy₁_traj hy₂_traj
            (right_mem_Icc.mpr htT)) hLg_nn)
      rw [costFunctional_apply, costFunctional_apply]
      have hsub_eq : ((∫ s in t..T, L (y₁ s) (u s) s) + g (y₁ T)) -
          ((∫ s in t..T, L (y₂ s) (u s) s) + g (y₂ T)) =
          (∫ s in t..T, (L (y₁ s) (u s) s - L (y₂ s) (u s) s)) + (g (y₁ T) - g (y₂ T)) := by
        rw [intervalIntegral.integral_sub hL₁_ii hL₂_ii]; ring
      rw [hsub_eq]
      exact (le_abs_self _).trans ((abs_add_le _ _).trans
        ((add_le_add hint_sub hg_sub).trans_eq (by ring)))
    linarith
  exact abs_le.mpr ⟨by have h := hhalf x₂ x₁; rw [norm_sub_rev] at h; linarith, hhalf x₁ x₂⟩

end TrajectoryAndCostBounds

/-! ### 2. Continuous Dynamic Programming Principle (Section 2, `\eqref{dpp}`) -/

section DynamicProgrammingPrinciple

/-- Piecewise concatenation of two controls `u₁` (used for `s ≤ τ`) and `u₂` (used for `s > τ`).
-/
noncomputable def spliceControl {U_sp : Type*} (τ : ℝ) (u₁ u₂ : ℝ → U_sp) : ℝ → U_sp :=
  Set.piecewise (Iic τ) u₁ u₂

/-- Definitional expansion of `spliceControl`. -/
theorem spliceControl_def {U_sp : Type*} (τ : ℝ) (u₁ u₂ : ℝ → U_sp) :
    spliceControl τ u₁ u₂ = Set.piecewise (Iic τ) u₁ u₂ := by rfl

@[simp, grind =]
theorem spliceControl_apply {U_sp : Type*} (τ : ℝ) (u₁ u₂ : ℝ → U_sp) (s : ℝ) :
    spliceControl τ u₁ u₂ s = if s ≤ τ then u₁ s else u₂ s := by rfl

/-- Concatenating `u₁ ∈ admissibleControls t τ U` and `u₂ ∈ admissibleControls τ T U` yields
`spliceControl τ u₁ u₂ ∈ admissibleControls t T U`. -/
theorem spliceControl_mem_admissibleControls {U_sp : Type*} [MeasurableSpace U_sp]
    {t τ T : ℝ} {U : Set U_sp} {u₁ u₂ : ℝ → U_sp}
    (hu₁ : u₁ ∈ admissibleControls t τ U) (hu₂ : u₂ ∈ admissibleControls τ T U) :
    spliceControl τ u₁ u₂ ∈ admissibleControls t T U := by
  classical
  obtain ⟨hm₁, hmem₁⟩ := mem_admissibleControls_iff.mp hu₁
  obtain ⟨hm₂, hmem₂⟩ := mem_admissibleControls_iff.mp hu₂
  refine mem_admissibleControls_iff.mpr ⟨hm₁.piecewise measurableSet_Iic hm₂, fun s hs ↦ ?_⟩
  rw [spliceControl_apply]
  split_ifs with hle
  · exact hmem₁ s ⟨hs.1, hle⟩
  · exact hmem₂ s ⟨(not_le.mp hle).le, hs.2⟩

private lemma bdd_subinterval {E U_sp : Type*} [NormedAddCommGroup E]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t a b T M_f M_L M_g : ℝ} (hta : t ≤ a) (hbT : b ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g) :
    IsBoundedControlProblem f L g U a b M_f M_L M_g := by
  obtain ⟨hMf, hML, hMg, hfb, hLb, hgb⟩ := isBoundedControlProblem_iff.mp hbdd
  exact isBoundedControlProblem_iff.mpr ⟨hMf, hML, hMg,
    fun z v hv s hs ↦ hfb z v hv s ⟨hta.trans hs.1, hs.2.trans hbT⟩,
    fun z v hv s hs ↦ hLb z v hv s ⟨hta.trans hs.1, hs.2.trans hbT⟩, hgb⟩

private lemma lip_subinterval {E U_sp : Type*} [NormedAddCommGroup E]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t a b T L_f L_L L_g : ℝ} (hta : t ≤ a) (hbT : b ≤ T)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g) :
    IsStateLipschitzControlProblem f L g U a b L_f L_L L_g := by
  obtain ⟨hLf, hLL, hLg, hfl, hLl, hgl⟩ := isStateLipschitzControlProblem_iff.mp hlip
  exact isStateLipschitzControlProblem_iff.mpr ⟨hLf, hLL, hLg,
    fun z₁ z₂ v hv s hs ↦ hfl z₁ z₂ v hv s ⟨hta.trans hs.1, hs.2.trans hbT⟩,
    fun z₁ z₂ v hv s hs ↦ hLl z₁ z₂ v hv s ⟨hta.trans hs.1, hs.2.trans hbT⟩, hgl⟩

private lemma dpp_rhs_bddBelow {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp} (hU : U.Nonempty)
    {t τ T M_f M_L M_g L_f L_L L_g : ℝ} (htτ : t ≤ τ) (hτT : τ ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : E) :
    BddBelow {c : ℝ | ∃ u ∈ admissibleControls t T U, ∃ y,
      IsStateTrajectoryOn f t T x u y ∧ IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
      c = (∫ s in t..τ, L (y s) (u s) s) + valueFunction f L g U T (y τ) τ} := by
  refine ⟨-((τ - t) * M_L + ((T - τ) * M_L + M_g)), ?_⟩
  rintro c ⟨u, hu, y, _, _, rfl⟩
  obtain ⟨_, _, _, _, hL_bdd, _⟩ := isBoundedControlProblem_iff.mp hbdd
  have hu_mem := (mem_admissibleControls_iff.mp hu).2
  have hint_le : |∫ s in t..τ, L (y s) (u s) s| ≤ M_L * (τ - t) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := τ)
      (f := fun s ↦ L (y s) (u s) s) (C := M_L) fun s hs ↦ by
        rw [uIoc_of_le htτ] at hs
        have hs_mem : s ∈ Icc t T := ⟨hs.1.le, hs.2.trans hτT⟩
        exact hL_bdd (y s) (u s) (hu_mem s hs_mem) s hs_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htτ)] at h
    exact h
  have hv_le := abs_valueFunction_le hU hτT (bdd_subinterval htτ le_rfl hbdd)
    (lip_subinterval htτ le_rfl hlip) hf_cont hL_cont (y τ)
  linarith [(abs_le.mp hint_le).1, (abs_le.mp hv_le).1]

/-- First inequality of Bellman's Dynamic Programming Principle `\eqref{dpp}` (`KS_JSC.tex`
line 346): `valueFunction ... x t ≤ sInf { ∫_t^τ L + v(y(τ), τ) }`. -/
theorem valueFunction_dpp_le {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp} (hU : U.Nonempty)
    {t τ T M_f M_L M_g L_f L_L L_g : ℝ} (htτ : t ≤ τ) (hτT : τ ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : E) :
    valueFunction f L g U T x t ≤
      sInf {c : ℝ | ∃ u ∈ admissibleControls t T U, ∃ y,
        IsStateTrajectoryOn f t T x u y ∧ IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
        c = (∫ s in t..τ, L (y s) (u s) s) + valueFunction f L g U T (y τ) τ} := by
  have htT : t ≤ T := htτ.trans hτT
  obtain ⟨u₀, hu₀⟩ := hU
  have hu₀_adm : (fun _ : ℝ ↦ u₀) ∈ admissibleControls t T U :=
    mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hu₀⟩
  obtain ⟨hy₀_traj, hL₀_int, _⟩ :=
    existsUnique_stateTrajectoryOn htT hbdd hlip hf_cont hL_cont x hu₀_adm
  have hne_rhs : {c : ℝ | ∃ u ∈ admissibleControls t T U, ∃ y,
      IsStateTrajectoryOn f t T x u y ∧ IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
      c = (∫ s in t..τ, L (y s) (u s) s) + valueFunction f L g U T (y τ) τ}.Nonempty :=
    ⟨_, fun _ ↦ u₀, hu₀_adm, _, hy₀_traj, hL₀_int, rfl⟩
  refine le_csInf hne_rhs ?_
  rintro c ⟨u₁, hu₁, y₁, hy₁_traj, _, rfl⟩
  have hu₁_sub : u₁ ∈ admissibleControls t τ U :=
    mem_admissibleControls_iff.mpr
      ⟨(mem_admissibleControls_iff.mp hu₁).1,
        fun s hs ↦ (mem_admissibleControls_iff.mp hu₁).2 s ⟨hs.1, hs.2.trans hτT⟩⟩
  have hbdd_head := bdd_subinterval le_rfl hτT hbdd
  have hlip_head := lip_subinterval le_rfl hτT hlip
  have hbdd_tail := bdd_subinterval htτ le_rfl hbdd
  have hlip_tail := lip_subinterval htτ le_rfl hlip
  have hne_tail : (achievableCosts f L g U T (y₁ τ) τ).Nonempty := by
    have hu₀_tail : (fun _ : ℝ ↦ u₀) ∈ admissibleControls τ T U :=
      mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hu₀⟩
    exact ⟨_, costFunctional_mem_achievableCosts hτT hbdd_tail hlip_tail hf_cont hL_cont (y₁ τ)
      hu₀_tail⟩
  rw [← sub_le_iff_le_add', valueFunction_def, valueFunction_def]
  refine le_csInf hne_tail ?_
  rintro J₂ hJ₂
  obtain ⟨u₂, hu₂, y₂, hy₂_traj, _, rfl⟩ := mem_achievableCosts_iff.mp hJ₂
  have huc := spliceControl_mem_admissibleControls hu₁_sub hu₂
  obtain ⟨hyc_traj, hLc_int, _⟩ :=
    existsUnique_stateTrajectoryOn htT hbdd hlip hf_cont hL_cont x huc
  set yc := (isCaratheodoryLipschitzOn_control htT hbdd hlip hf_cont huc).forwardSol x
  have hyc_eq₁ : EqOn yc y₁ (Icc t τ) := by
    have hf₁ := isCaratheodoryLipschitzOn_control htτ hbdd_head hlip_head hf_cont hu₁_sub
    have hyc_sol₁ : ∀ s ∈ Icc t τ, yc s = x + ∫ r in t..s, f (yc r) (u₁ r) r := by
      intro s hs
      have hsol_s := (isStateTrajectoryOn_iff.mp hyc_traj).2.2.2 s ⟨hs.1, hs.2.trans hτT⟩
      have hcongr : ∫ r in t..s, f (yc r) (spliceControl τ u₁ u₂ r) r =
          ∫ r in t..s, f (yc r) (u₁ r) r :=
        intervalIntegral.integral_congr_ae (ae_of_forall_mem_Icc hs.1 fun r hr ↦ by
          rw [spliceControl_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hr.2.trans hs.2) h])
      rwa [hcongr] at hsol_s
    have huniq₁ := hf₁.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((isStateTrajectoryOn_iff.mp hyc_traj).2.1.mono (Icc_subset_Icc_right hτT)) hyc_sol₁
    have hy₁_uniq := hf₁.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((isStateTrajectoryOn_iff.mp hy₁_traj).2.1.mono (Icc_subset_Icc_right hτT)) fun s hs ↦
      (isStateTrajectoryOn_iff.mp hy₁_traj).2.2.2 s ⟨hs.1, hs.2.trans hτT⟩
    intro s hs; rw [huniq₁ hs, hy₁_uniq hs]
  have hyc_τ : yc τ = y₁ τ := hyc_eq₁ ⟨htτ, le_rfl⟩
  have hyc_eq₂ : EqOn yc y₂ (Icc τ T) := by
    have hf₂ := isCaratheodoryLipschitzOn_control hτT hbdd_tail hlip_tail hf_cont hu₂
    have hyc_sol₂ : ∀ s ∈ Icc τ T, yc s = y₁ τ + ∫ r in τ..s, f (yc r) (u₂ r) r := by
      intro s hs
      have hs_tT : s ∈ Icc t T := ⟨htτ.trans hs.1, hs.2⟩
      have hτ_tT : τ ∈ Icc t T := ⟨htτ, hτT⟩
      have hfc_int := (isStateTrajectoryOn_iff.mp hyc_traj).2.2.1
      have hyc_s := (isStateTrajectoryOn_iff.mp hyc_traj).2.2.2 s hs_tT
      have hyc_τ_sol := (isStateTrajectoryOn_iff.mp hyc_traj).2.2.2 τ hτ_tT
      have h12 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_subIcc hfc_int le_rfl htτ hτT)
        (intervalIntegrable_subIcc hfc_int htτ hs.1 hs.2)
      have hsub_int : yc s = yc τ + ∫ r in τ..s, f (yc r) (spliceControl τ u₁ u₂ r) r := by
        rw [hyc_s, hyc_τ_sol, ← h12]; abel
      have hcongr : ∫ r in τ..s, f (yc r) (spliceControl τ u₁ u₂ r) r =
          ∫ r in τ..s, f (yc r) (u₂ r) r := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ τ} = 0)] with r _ hr_mem
        rw [uIoc_of_le hs.1] at hr_mem
        rw [spliceControl_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr_mem.1)]
      rw [hcongr] at hsub_int
      rwa [hyc_τ] at hsub_int
    have huniq₂ := hf₂.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((isStateTrajectoryOn_iff.mp hyc_traj).2.1.mono (Icc_subset_Icc_left htτ)) hyc_sol₂
    have hy₂_uniq := hf₂.eqOn_forwardSol_of_eq_add_intervalIntegral
      (isStateTrajectoryOn_iff.mp hy₂_traj).2.1 (isStateTrajectoryOn_iff.mp hy₂_traj).2.2.2
    intro s hs; rw [huniq₂ hs, hy₂_uniq hs]
  have hcost_eq : costFunctional L g t T yc (spliceControl τ u₁ u₂) =
      (∫ s in t..τ, L (y₁ s) (u₁ s) s) + costFunctional L g τ T y₂ u₂ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subIcc hLc_int le_rfl htτ hτT)
      (intervalIntegrable_subIcc hLc_int htτ hτT le_rfl)
    have h1 : ∫ s in t..τ, L (yc s) (spliceControl τ u₁ u₂ s) s =
        ∫ s in t..τ, L (y₁ s) (u₁ s) s :=
      intervalIntegral.integral_congr_ae (ae_of_forall_mem_Icc htτ fun s hs ↦ by
        rw [hyc_eq₁ hs, spliceControl_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h])
    have h2 : ∫ s in τ..T, L (yc s) (spliceControl τ u₁ u₂ s) s =
        ∫ s in τ..T, L (y₂ s) (u₂ s) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ τ} = 0)] with s _ hs_mem
      rw [uIoc_of_le hτT] at hs_mem
      rw [hyc_eq₂ ⟨hs_mem.1.le, hs_mem.2⟩, spliceControl_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_mem.1)]
    have hg_eq : g (yc T) = g (y₂ T) := by rw [hyc_eq₂ (right_mem_Icc.mpr hτT)]
    rw [costFunctional_apply, costFunctional_apply, ← hsplit, h1, h2, hg_eq]; ring
  have hmem_c : costFunctional L g t T yc (spliceControl τ u₁ u₂) ∈ achievableCosts f L g U T x t :=
    mem_achievableCosts_iff.mpr ⟨_, huc, yc, hyc_traj, hLc_int, rfl⟩
  have hinf := csInf_le (bddBelow_achievableCosts htT hbdd x) hmem_c
  rw [hcost_eq] at hinf; linarith

/-- Second inequality of Bellman's Dynamic Programming Principle `\eqref{dpp}` (`KS_JSC.tex`
line 346): `sInf { ∫_t^τ L + v(y(τ), τ) } ≤ valueFunction ... x t`. -/
theorem le_valueFunction_dpp {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp} (hU : U.Nonempty)
    {t τ T M_f M_L M_g L_f L_L L_g : ℝ} (htτ : t ≤ τ) (hτT : τ ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : E) :
    sInf {c : ℝ | ∃ u ∈ admissibleControls t T U, ∃ y,
        IsStateTrajectoryOn f t T x u y ∧ IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
        c = (∫ s in t..τ, L (y s) (u s) s) + valueFunction f L g U T (y τ) τ} ≤
      valueFunction f L g U T x t := by
  have htT : t ≤ T := htτ.trans hτT
  have ⟨u₀, hu₀⟩ := hU
  have hu₀_adm : (fun _ : ℝ ↦ u₀) ∈ admissibleControls t T U :=
    mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hu₀⟩
  have hne : (achievableCosts f L g U T x t).Nonempty :=
    ⟨_, costFunctional_mem_achievableCosts htT hbdd hlip hf_cont hL_cont x hu₀_adm⟩
  have hbd := dpp_rhs_bddBelow hU htτ hτT hbdd hlip hf_cont hL_cont x
  rw [valueFunction_def]
  refine le_csInf hne ?_
  rintro J hJ
  obtain ⟨u, hu, y, hy_traj, hL_int, rfl⟩ := mem_achievableCosts_iff.mp hJ
  have hmem_rhs : (∫ s in t..τ, L (y s) (u s) s) + valueFunction f L g U T (y τ) τ ∈
      {c : ℝ | ∃ u' ∈ admissibleControls t T U, ∃ y',
        IsStateTrajectoryOn f t T x u' y' ∧ IntegrableOn (fun s ↦ L (y' s) (u' s) s) (Icc t T) ∧
        c = (∫ s in t..τ, L (y' s) (u' s) s) + valueFunction f L g U T (y' τ) τ} :=
    ⟨u, hu, y, hy_traj, hL_int, rfl⟩
  have hu_tail : u ∈ admissibleControls τ T U :=
    mem_admissibleControls_iff.mpr
      ⟨(mem_admissibleControls_iff.mp hu).1,
        fun s hs ↦ (mem_admissibleControls_iff.mp hu).2 s ⟨htτ.trans hs.1, hs.2⟩⟩
  have hy_tail : IsStateTrajectoryOn f τ T (y τ) u y := by
    obtain ⟨_, hy_cont, hf_int, hsol⟩ := isStateTrajectoryOn_iff.mp hy_traj
    refine isStateTrajectoryOn_iff.mpr ⟨hτT, hy_cont.mono (Icc_subset_Icc_left htτ),
      hf_int.mono_set (Icc_subset_Icc_left htτ), fun s hs ↦ ?_⟩
    have hs_tT : s ∈ Icc t T := ⟨htτ.trans hs.1, hs.2⟩
    have hτ_tT : τ ∈ Icc t T := ⟨htτ, hτT⟩
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subIcc hf_int le_rfl htτ hτT)
      (intervalIntegrable_subIcc hf_int htτ hs.1 hs.2)
    rw [hsol s hs_tT, hsol τ hτ_tT, ← h12]; abel
  have hbdd_tail := bdd_subinterval htτ le_rfl hbdd
  have hv_le : valueFunction f L g U T (y τ) τ ≤ costFunctional L g τ T y u := by
    rw [valueFunction_def]
    exact csInf_le (bddBelow_achievableCosts hτT hbdd_tail (y τ))
      (mem_achievableCosts_iff.mpr ⟨u, hu_tail, y, hy_tail,
        hL_int.mono_set (Icc_subset_Icc_left htτ), rfl⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_subIcc hL_int le_rfl htτ hτT)
    (intervalIntegrable_subIcc hL_int htτ hτT le_rfl)
  have hcost_split : costFunctional L g t T y u =
      (∫ s in t..τ, L (y s) (u s) s) + costFunctional L g τ T y u := by
    rw [costFunctional_apply, costFunctional_apply, ← hsplit]; ring
  exact (csInf_le hbd hmem_rhs).trans (by rw [hcost_split]; gcongr)

/-- **Bellman's Dynamic Programming Principle** (`\eqref{dpp}`, `KS_JSC.tex` line 346): for every
intermediate time `τ ∈ [t, T]`, `v(x, t) = inf_{u ∈ \mathcal{U}} { ∫_t^τ L + v(y(τ), τ) }`. -/
theorem valueFunction_dpp {E U_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp} (hU : U.Nonempty)
    {t τ T M_f M_L M_g L_f L_L L_g : ℝ} (htτ : t ≤ τ) (hτT : τ ≤ T)
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (hlip : IsStateLipschitzControlProblem f L g U t T L_f L_L L_g)
    (hf_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ f z p.1 p.2)
    (hL_cont : ∀ z, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : E) :
    valueFunction f L g U T x t =
      sInf {c : ℝ | ∃ u ∈ admissibleControls t T U, ∃ y,
        IsStateTrajectoryOn f t T x u y ∧ IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
        c = (∫ s in t..τ, L (y s) (u s) s) + valueFunction f L g U T (y τ) τ} :=
  le_antisymm (valueFunction_dpp_le hU htτ hτT hbdd hlip hf_cont hL_cont x)
    (le_valueFunction_dpp hU htτ hτT hbdd hlip hf_cont hL_cont x)

end DynamicProgrammingPrinciple

/-! ### 3. Hamilton-Jacobi-Bellman Verification Theorem (Section 2,
`\eqref{HJB}`–`\eqref{feedback}`) -/

section HJBVerification

private lemma norm_hjbFDeriv_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H) (d : ℝ) :
    ‖(innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ H ℝ) +
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
        (ContinuousLinearMap.snd ℝ H ℝ)‖ ≤ ‖g‖ + |d| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hfst : ‖ContinuousLinearMap.fst ℝ H ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        simp only [ContinuousLinearMap.coe_fst', one_mul]; exact norm_fst_le p
    have hgin : ‖innerSL ℝ g‖ ≤ ‖g‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g)
      fun y ↦ by simpa [innerSL_apply_apply] using abs_real_inner_le_norm g y
    simpa using mul_le_mul hgin hfst (norm_nonneg _) (norm_nonneg g)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hsnd : ‖ContinuousLinearMap.snd ℝ H ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        simp only [ContinuousLinearMap.coe_snd', one_mul]; exact norm_snd_le p
    have hd : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d‖ ≤ |d| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg d) fun r ↦ ?_
      simp [mul_comm]
    simpa using mul_le_mul hd hsnd (norm_nonneg _) (abs_nonneg d)

private lemma intervalIntegral_v_sub_eq {H U_sp : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → U_sp → ℝ → H} {L : H → U_sp → ℝ → ℝ} {g : H → ℝ} {U : Set U_sp}
    {t T : ℝ} {v : H × ℝ → ℝ} {grad_v : H → ℝ → H} {dt_v : H → ℝ → ℝ}
    (hv : IsClassicalHJBSolution f L g U t T v grad_v dt_v)
    (hgrad_cont : Continuous fun p : H × ℝ ↦ grad_v p.1 p.2)
    (hdt_cont : Continuous fun p : H × ℝ ↦ dt_v p.1 p.2)
    (hv_bdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ x : H, ∀ s : ℝ, ‖x‖ ≤ R → |s| ≤ R →
      ‖grad_v x s‖ ≤ M ∧ |dt_v x s| ≤ M)
    {x : H} {u : ℝ → U_sp} {y : ℝ → H} (hy : IsStateTrajectoryOn f t T x u y) :
    IntegrableOn (fun s ↦ ⟪grad_v (y s) s, f (y s) (u s) s⟫_ℝ + dt_v (y s) s) (Icc t T) ∧
      g (y T) - v (x, t) =
        ∫ s in t..T, (⟪grad_v (y s) s, f (y s) (u s) s⟫_ℝ + dt_v (y s) s) := by
  obtain ⟨htT, hvT, hv_der, _⟩ := (isClassicalHJBSolution_def f L g U t T v grad_v dt_v).mp hv
  obtain ⟨_, hy_cont, hf_int, hsol⟩ := isStateTrajectoryOn_iff.mp hy
  have hyt : y t = x := by
    simpa [intervalIntegral.integral_same] using hsol t (left_mem_Icc.mpr htT)
  have hy_ac_deriv : AbsolutelyContinuousOnInterval y t T ∧
      ∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt y (f (y s) (u s) s) s :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      htT hf_int).mpr
      fun s hs ↦ by rw [hyt]; exact hsol s hs
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let R : ℝ := max (max Ry 0) (max |t| |T|)
  have hR0 : 0 ≤ R := (le_max_right Ry 0).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hv_bdd R hR0
  let K : ℝ := 2 * max M 0
  have hK0 : 0 ≤ K := by positivity
  let S : Set (H × ℝ) := Metric.closedBall (0 : H) (max Ry 0) ×ˢ Icc t T
  have hS_conv : Convex ℝ S := (convex_closedBall (0 : H) (max Ry 0)).prod (convex_Icc t T)
  let D : H × ℝ → (H × ℝ) →L[ℝ] ℝ := fun p ↦
    (innerSL ℝ (grad_v p.1 p.2)).comp (ContinuousLinearMap.fst ℝ H ℝ) +
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dt_v p.1 p.2)).comp
        (ContinuousLinearMap.snd ℝ H ℝ)
  have hv_lip : LipschitzOnWith K.toNNReal v S := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun p hp ↦ (hv_der p.1 p.2 hp.2).hasFDerivWithinAt) (fun p hp ↦ ?_) hS_conv
    have hp1 : ‖p.1‖ ≤ R := by
      have hmem : ‖p.1‖ ≤ max Ry 0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
      exact hmem.trans (le_max_left _ _)
    have hp2 : |p.2| ≤ R := by
      have h1 : |p.2| ≤ max |t| |T| :=
        abs_le.mpr ⟨by linarith [neg_abs_le t, hp.2.1, le_max_left |t| |T|],
          by linarith [le_abs_self T, hp.2.2, le_max_right |t| |T|]⟩
      exact h1.trans (le_max_right _ _)
    obtain ⟨hgM, hdM⟩ := hM p.1 p.2 hp1 hp2
    have hnorm_le : ‖D p‖ ≤ K := (norm_hjbFDeriv_le (grad_v p.1 p.2) (dt_v p.1 p.2)).trans
      (by dsimp [K]; linarith [le_max_left M 0])
    exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal K hK0] using hnorm_le)
  have hmaps : MapsTo (fun s : ℝ ↦ (y s, s)) (uIcc t T) S := by
    intro s hs
    rw [uIcc_of_le htT] at hs
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using
      (hRy s hs).trans (le_max_left Ry 0), hs⟩
  have hid_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) t T :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun s ↦ v (y s, s)) t T :=
    hv_lip.comp_absolutelyContinuousOnInterval hmaps
      (AbsolutelyContinuousOnInterval.prodMk hy_ac_deriv.1 hid_ac)
  have hcomp_deriv : ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt (fun τ ↦ v (y τ, τ)) (⟪grad_v (y s) s, f (y s) (u s) s⟫_ℝ + dt_v (y s) s) s := by
    filter_upwards [hy_ac_deriv.2, ae_restrict_mem measurableSet_Icc] with s hy_s hs
    have hpair : HasFDerivAt (fun τ ↦ (y τ, τ))
        ((ContinuousLinearMap.toSpanSingleton ℝ (f (y s) (u s) s)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) s :=
      hy_s.hasFDerivAt.prodMk (hasDerivAt_id s).hasFDerivAt
    have hcomp := ((hv_der (y s) s hs).comp (f := fun τ ↦ (y τ, τ)) s hpair).hasDerivAt
    simpa [D, innerSL_apply_apply, Function.comp_def] using hcomp
  have hdt_cont_on : ContinuousOn (fun s ↦ dt_v (y s) s) (Icc t T) :=
    hdt_cont.comp_continuousOn (hy_cont.prodMk continuousOn_id)
  have hgrad_cont_on : ContinuousOn (fun s ↦ grad_v (y s) s) (Icc t T) :=
    hgrad_cont.comp_continuousOn (hy_cont.prodMk continuousOn_id)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgrad_cont_on
  have hinner_int : IntegrableOn (fun s ↦ ⟪grad_v (y s) s, f (y s) (u s) s⟫_ℝ) (Icc t T) := by
    have haes : AEStronglyMeasurable (fun s ↦ ⟪grad_v (y s) s, f (y s) (u s) s⟫_ℝ)
        (volume.restrict (Icc t T)) :=
      continuous_inner.comp_aestronglyMeasurable
        ((hgrad_cont_on.aestronglyMeasurable measurableSet_Icc).prodMk hf_int.aestronglyMeasurable)
    refine (hf_int.norm.const_mul (max Mg 0)).mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hMg s hs).trans (le_max_left Mg 0)) (norm_nonneg _))
  have hφ'_int : IntegrableOn
      (fun s ↦ ⟪grad_v (y s) s, f (y s) (u s) s⟫_ℝ + dt_v (y s) s) (Icc t T) :=
    hinner_int.add hdt_cont_on.integrableOn_Icc
  have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htT hφ'_int).mp ⟨hcomp_ac, hcomp_deriv⟩ T (right_mem_Icc.mpr htT)
  refine ⟨hφ'_int, ?_⟩
  rw [hvT (y T), hyt] at hiff
  linarith

private lemma hjbHamiltonian_bddAbove {H U_sp : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → U_sp → ℝ → H} {L : H → U_sp → ℝ → ℝ} {g : H → ℝ}
    {U : Set U_sp} {t T M_f M_L M_g : ℝ}
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (z : H) {s : ℝ} (hs : s ∈ Icc t T) (p : H) :
    BddAbove ((fun u ↦ -L z u s - ⟪p, f z u s⟫_ℝ) '' U) := by
  obtain ⟨_, _, _, hf_bdd, hL_bdd, _⟩ := isBoundedControlProblem_iff.mp hbdd
  refine ⟨M_L + ‖p‖ * M_f, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hL : -L z u s ≤ M_L := neg_le.mpr (abs_le.mp (hL_bdd z u hu s hs)).1
  have hf : -⟪p, f z u s⟫_ℝ ≤ ‖p‖ * M_f :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm p _).trans
      (mul_le_mul_of_nonneg_left (hf_bdd z u hu s hs) (norm_nonneg p)))
  linarith

/-- **HJB Verification Subsolution Inequality** (`\eqref{HJB}`, `KS_JSC.tex` lines 349–356):
any classical solution `v` of `\eqref{HJB}` with continuous, locally bounded derivatives satisfies
`v(x, t) ≤ J_{x,t}(u)` for every admissible trajectory `(u, y)`. -/
theorem isClassicalHJBSolution_le_costFunctional {H U_sp : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace U_sp]
    {f : H → U_sp → ℝ → H} {L : H → U_sp → ℝ → ℝ} {g : H → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g : ℝ} (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    {v : H × ℝ → ℝ} {grad_v : H → ℝ → H} {dt_v : H → ℝ → ℝ}
    (hv : IsClassicalHJBSolution f L g U t T v grad_v dt_v)
    (hgrad_cont : Continuous fun p : H × ℝ ↦ grad_v p.1 p.2)
    (hdt_cont : Continuous fun p : H × ℝ ↦ dt_v p.1 p.2)
    (hv_bdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ x : H, ∀ s : ℝ, ‖x‖ ≤ R → |s| ≤ R →
      ‖grad_v x s‖ ≤ M ∧ |dt_v x s| ≤ M)
    {x : H} {u : ℝ → U_sp} {y : ℝ → H} (hu : u ∈ admissibleControls t T U)
    (hy : IsStateTrajectoryOn f t T x u y)
    (hL_int : IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T)) :
    v (x, t) ≤ costFunctional L g t T y u := by
  obtain ⟨htT, _, _, hv_pde⟩ := (isClassicalHJBSolution_def f L g U t T v grad_v dt_v).mp hv
  obtain ⟨hφ'_int, hftc⟩ := intervalIntegral_v_sub_eq hv hgrad_cont hdt_cont hv_bdd hy
  have hu_mem := (mem_admissibleControls_iff.mp hu).2
  have hne_T : ∀ᵐ s ∂volume, s ≠ T := ae_iff.mpr (by simp)
  have hmono_ae : ∀ᵐ s ∂volume.restrict (Icc t T),
      -L (y s) (u s) s ≤ ⟪grad_v (y s) s, f (y s) (u s) s⟫_ℝ + dt_v (y s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hne_T] with s hs_Icc hs_ne
    have hs_Ico : s ∈ Ico t T := ⟨hs_Icc.1, lt_of_le_of_ne hs_Icc.2 hs_ne⟩
    have hpde := hv_pde (y s) s hs_Ico
    have hsup := le_csSup (hjbHamiltonian_bddAbove hbdd (y s) hs_Icc (grad_v (y s) s))
      ⟨u s, hu_mem s hs_Icc, rfl⟩
    rw [← hjbHamiltonian_def] at hsup
    linarith
  have hint_le : ∫ s in t..T, (-L (y s) (u s) s) ≤
      ∫ s in t..T, (⟪grad_v (y s) s, f (y s) (u s) s⟫_ℝ + dt_v (y s) s) :=
    intervalIntegral.integral_mono_ae_restrict htT
      (intervalIntegrable_subIcc hL_int.neg le_rfl htT le_rfl)
      (intervalIntegrable_subIcc hφ'_int le_rfl htT le_rfl) hmono_ae
  rw [intervalIntegral.integral_neg, ← hftc] at hint_le
  rw [costFunctional_apply]
  linarith

/-- Lower-bound half of the HJB Verification Theorem: `v(x, t) ≤ valueFunction f L g U T x t`. -/
theorem isClassicalHJBSolution_le_valueFunction {H U_sp : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace U_sp]
    {f : H → U_sp → ℝ → H} {L : H → U_sp → ℝ → ℝ} {g : H → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g : ℝ} (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    {v : H × ℝ → ℝ} {grad_v : H → ℝ → H} {dt_v : H → ℝ → ℝ}
    (hv : IsClassicalHJBSolution f L g U t T v grad_v dt_v)
    (hgrad_cont : Continuous fun p : H × ℝ ↦ grad_v p.1 p.2)
    (hdt_cont : Continuous fun p : H × ℝ ↦ dt_v p.1 p.2)
    (hv_bdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ x : H, ∀ s : ℝ, ‖x‖ ≤ R → |s| ≤ R →
      ‖grad_v x s‖ ≤ M ∧ |dt_v x s| ≤ M)
    {x : H} (hne : (achievableCosts f L g U T x t).Nonempty) :
    v (x, t) ≤ valueFunction f L g U T x t := by
  rw [valueFunction_def]
  refine le_csInf hne fun J hJ ↦ ?_
  obtain ⟨u, hu, y, hy_traj, hL_int, rfl⟩ := mem_achievableCosts_iff.mp hJ
  exact isClassicalHJBSolution_le_costFunctional hbdd hv hgrad_cont hdt_cont hv_bdd hu hy_traj
    hL_int

/-- Along an admissible feedback trajectory satisfying `IsOptimalFeedbackControl` a.e. on
`[t, T)`, a classical HJB solution matches the realized cost: `v(x, t) = J_{x,t}(u^*)`
(`\eqref{feedback}`, `KS_JSC.tex` lines 357–360). -/
theorem isClassicalHJBSolution_eq_costFunctional_of_optimal {H U_sp : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → U_sp → ℝ → H} {L : H → U_sp → ℝ → ℝ} {g : H → ℝ} {U : Set U_sp}
    {t T : ℝ} {v : H × ℝ → ℝ} {grad_v : H → ℝ → H} {dt_v : H → ℝ → ℝ}
    (hv : IsClassicalHJBSolution f L g U t T v grad_v dt_v)
    (hgrad_cont : Continuous fun p : H × ℝ ↦ grad_v p.1 p.2)
    (hdt_cont : Continuous fun p : H × ℝ ↦ dt_v p.1 p.2)
    (hv_bdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ x : H, ∀ s : ℝ, ‖x‖ ≤ R → |s| ≤ R →
      ‖grad_v x s‖ ≤ M ∧ |dt_v x s| ≤ M)
    {x : H} {u_star : ℝ → U_sp} {y_star : ℝ → H}
    (hy_star : IsStateTrajectoryOn f t T x u_star y_star)
    (hopt : ∀ᵐ s ∂volume.restrict (Ico t T),
      IsOptimalFeedbackControl f L U (y_star s) s (grad_v (y_star s) s) (u_star s)) :
    v (x, t) = costFunctional L g t T y_star u_star := by
  obtain ⟨htT, _, _, hv_pde⟩ := (isClassicalHJBSolution_def f L g U t T v grad_v dt_v).mp hv
  obtain ⟨_, hftc⟩ := intervalIntegral_v_sub_eq hv hgrad_cont hdt_cont hv_bdd hy_star
  have heq_ae : ∀ᵐ s ∂volume, s ∈ uIoc t T →
      -L (y_star s) (u_star s) s = ⟪grad_v (y_star s) s, f (y_star s) (u_star s) s⟫_ℝ +
        dt_v (y_star s) s := by
    have hopt_ae := (ae_restrict_iff' measurableSet_Ico).mp hopt
    have hne_T : ∀ᵐ s ∂volume, s ≠ T := ae_iff.mpr (by simp)
    filter_upwards [hopt_ae, hne_T] with s hs_opt hs_ne hs_mem
    rw [uIoc_of_le htT] at hs_mem
    have hs_Ico : s ∈ Ico t T := ⟨hs_mem.1.le, lt_of_le_of_ne hs_mem.2 hs_ne⟩
    obtain ⟨hu_mem, hmax⟩ := isOptimalFeedbackControl_iff.mp (hs_opt hs_Ico)
    have hham_eq : hjbHamiltonian f L U (y_star s) s (grad_v (y_star s) s) =
        -L (y_star s) (u_star s) s - ⟪grad_v (y_star s) s, f (y_star s) (u_star s) s⟫_ℝ := by
      have hbdd_up : BddAbove ((fun u ↦ -L (y_star s) u s -
          ⟪grad_v (y_star s) s, f (y_star s) u s⟫_ℝ) '' U) :=
        ⟨-L (y_star s) (u_star s) s - ⟪grad_v (y_star s) s, f (y_star s) (u_star s) s⟫_ℝ, by
          rintro _ ⟨u', hu', rfl⟩; exact hmax u' hu'⟩
      rw [hjbHamiltonian_def]
      refine le_antisymm (csSup_le ⟨_, ⟨u_star s, hu_mem, rfl⟩⟩ ?_)
        (le_csSup hbdd_up ⟨u_star s, hu_mem, rfl⟩)
      rintro _ ⟨u', hu', rfl⟩
      exact hmax u' hu'
    have hpde := hv_pde (y_star s) s hs_Ico
    rw [hham_eq] at hpde
    linarith
  have hint_eq := intervalIntegral.integral_congr_ae heq_ae
  rw [intervalIntegral.integral_neg, ← hftc] at hint_eq
  rw [costFunctional_apply]
  linarith

/-- **HJB Verification Theorem** (`\eqref{HJB}`–`\eqref{feedback}`, `KS_JSC.tex` lines 349–360):
if `v` is a classical HJB solution with continuous, locally bounded derivatives and admits an
optimal feedback trajectory `(u_star, y_star)` on `[t, T]`, then
`v(x, t) = valueFunction f L g U T x t` and `(u_star, y_star)` attains the infimum. -/
theorem isClassicalHJBSolution_eq_valueFunction {H U_sp : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace U_sp]
    {f : H → U_sp → ℝ → H} {L : H → U_sp → ℝ → ℝ} {g : H → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g : ℝ} (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    {v : H × ℝ → ℝ} {grad_v : H → ℝ → H} {dt_v : H → ℝ → ℝ}
    (hv : IsClassicalHJBSolution f L g U t T v grad_v dt_v)
    (hgrad_cont : Continuous fun p : H × ℝ ↦ grad_v p.1 p.2)
    (hdt_cont : Continuous fun p : H × ℝ ↦ dt_v p.1 p.2)
    (hv_bdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ x : H, ∀ s : ℝ, ‖x‖ ≤ R → |s| ≤ R →
      ‖grad_v x s‖ ≤ M ∧ |dt_v x s| ≤ M)
    {x : H} {u_star : ℝ → U_sp} {y_star : ℝ → H}
    (hu_star : u_star ∈ admissibleControls t T U)
    (hy_star : IsStateTrajectoryOn f t T x u_star y_star)
    (hL_int : IntegrableOn (fun s ↦ L (y_star s) (u_star s) s) (Icc t T))
    (hopt : ∀ᵐ s ∂volume.restrict (Ico t T),
      IsOptimalFeedbackControl f L U (y_star s) s (grad_v (y_star s) s) (u_star s)) :
    v (x, t) = valueFunction f L g U T x t ∧
      valueFunction f L g U T x t = costFunctional L g t T y_star u_star := by
  have htT := (isClassicalHJBSolution_def f L g U t T v grad_v dt_v).mp hv |>.1
  have hmem : costFunctional L g t T y_star u_star ∈ achievableCosts f L g U T x t :=
    mem_achievableCosts_iff.mpr ⟨u_star, hu_star, y_star, hy_star, hL_int, rfl⟩
  have hle_v : v (x, t) ≤ valueFunction f L g U T x t :=
    isClassicalHJBSolution_le_valueFunction hbdd hv hgrad_cont hdt_cont hv_bdd ⟨_, hmem⟩
  have hv_le_cost : valueFunction f L g U T x t ≤ costFunctional L g t T y_star u_star := by
    rw [valueFunction_def]
    exact csInf_le (bddBelow_achievableCosts htT hbdd x) hmem
  have heq := isClassicalHJBSolution_eq_costFunctional_of_optimal hv hgrad_cont hdt_cont hv_bdd
    hy_star hopt
  exact ⟨by linarith, by linarith⟩

/-- Finite-dimensional specialization of the HJB Verification Theorem where local boundedness of
`grad_v` and `dt_v` follows automatically from continuity (`KS_JSC.tex` lines 279, 349–360). -/
theorem isClassicalHJBSolution_eq_valueFunction_finiteDimensional {H U_sp : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace U_sp]
    {f : H → U_sp → ℝ → H} {L : H → U_sp → ℝ → ℝ} {g : H → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g : ℝ} (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    {v : H × ℝ → ℝ} {grad_v : H → ℝ → H} {dt_v : H → ℝ → ℝ}
    (hv : IsClassicalHJBSolution f L g U t T v grad_v dt_v)
    (hgrad_cont : Continuous fun p : H × ℝ ↦ grad_v p.1 p.2)
    (hdt_cont : Continuous fun p : H × ℝ ↦ dt_v p.1 p.2)
    {x : H} {u_star : ℝ → U_sp} {y_star : ℝ → H}
    (hu_star : u_star ∈ admissibleControls t T U)
    (hy_star : IsStateTrajectoryOn f t T x u_star y_star)
    (hL_int : IntegrableOn (fun s ↦ L (y_star s) (u_star s) s) (Icc t T))
    (hopt : ∀ᵐ s ∂volume.restrict (Ico t T),
      IsOptimalFeedbackControl f L U (y_star s) s (grad_v (y_star s) s) (u_star s)) :
    v (x, t) = valueFunction f L g U T x t ∧
      valueFunction f L g U T x t = costFunctional L g t T y_star u_star := by
  have hv_bdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ z : H, ∀ s : ℝ, ‖z‖ ≤ R → |s| ≤ R →
      ‖grad_v z s‖ ≤ M ∧ |dt_v z s| ≤ M := by
    intro R _
    have hcomp : IsCompact (Metric.closedBall (0 : H × ℝ) R) := isCompact_closedBall _ _
    obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hgrad_cont.continuousOn
    obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn hdt_cont.continuousOn
    refine ⟨max M₁ M₂, fun z s hz hs ↦ ?_⟩
    have hmem : (z, s) ∈ Metric.closedBall (0 : H × ℝ) R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using ⟨hz, hs⟩
    have h2 : |dt_v z s| ≤ M₂ := by simpa [Real.norm_eq_abs] using hM₂ (z, s) hmem
    exact ⟨(hM₁ (z, s) hmem).trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  exact isClassicalHJBSolution_eq_valueFunction hbdd hv hgrad_cont hdt_cont hv_bdd hu_star
    hy_star hL_int hopt

private lemma inner_fin2_toLp (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 ![a, b], y⟫_ℝ = a * y 0 + b * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma hasFDerivAt_sin_cos_sub_linear (T : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.sin (p.1 0) + Real.cos (p.1 1) - (T - p.2))
      ((innerSL ℝ (WithLp.toLp 2 ![Real.cos (z 0), -Real.sin (z 1)])).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))
      (z, s) := by
  let H := EuclideanSpace ℝ (Fin 2)
  have hp0 : HasFDerivAt (fun p : H × ℝ ↦ p.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ H ℝ)) (z, s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp (z, s)
      (ContinuousLinearMap.fst ℝ H ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun p : H × ℝ ↦ p.1 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ H ℝ)) (z, s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp (z, s)
      (ContinuousLinearMap.fst ℝ H ℝ).hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (z 0)).comp_hasFDerivAt (z, s) hp0
  have hcos := (Real.hasDerivAt_cos (z 1)).comp_hasFDerivAt (z, s) hp1
  have htime_d : HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub T
  have htime := htime_d.comp_hasFDerivAt (z, s) (ContinuousLinearMap.snd ℝ H ℝ).hasFDerivAt
  refine ((hsin.add hcos).sub htime).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨h, r⟩
  simp [innerSL_apply_apply, inner_fin2_toLp]

/-- Non-degenerate 2D joint-hypotheses witness for `isClassicalHJBSolution_eq_valueFunction`
(`isClassicalHJBSolution_eq_valueFunction_finiteDimensional`) and `valueFunction_dpp`: on
`H := EuclideanSpace ℝ (Fin 2)`, `U := [-1, 1]`, `t = 0`, `τ = 1 / 2`, `T = 1`, the classical HJB
solution `v(z, s) = sin (z 0) + cos (z 1) - (1 - s)` and constant feedback control `u_star = 1`
satisfy every hypothesis of both theorems with `grad_v x 0 ≠ 0` and `valueFunction = 0`. -/
theorem classicalHJB_verification_joint_witness :
    let U : Set ℝ := Set.Icc (-1 : ℝ) 1
    let t : ℝ := 0
    let τ : ℝ := 1 / 2
    let T : ℝ := 1
    let v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun p ↦ Real.sin (p.1 0) + Real.cos (p.1 1) - (T - p.2)
    let grad_v : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun z _ ↦ WithLp.toLp 2 ![Real.cos (z 0), -Real.sin (z 1)]
    let dt_v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ u _ ↦ WithLp.toLp 2 ![u, u / 2]
    let L : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ :=
      fun z u _ ↦ -(Real.cos (z 0) * u - Real.sin (z 1) * (u / 2)) + (u - 1) ^ 2 / 2 - 1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.sin (z 0) + Real.cos (z 1)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let u_star : ℝ → ℝ := fun _ ↦ 1
    let y_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, s / 2]
    U.Nonempty ∧
      IsBoundedControlProblem f L g U t T 2 5 2 ∧
      IsStateLipschitzControlProblem f L g U t T 0 2 2 ∧
      IsClassicalHJBSolution f L g U t T v grad_v dt_v ∧
      (Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ grad_v p.1 p.2) ∧
      (Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ dt_v p.1 p.2) ∧
      (∀ z, Continuous fun p : ℝ × ℝ ↦ f z p.1 p.2) ∧
      (∀ z, Continuous fun p : ℝ × ℝ ↦ L z p.1 p.2) ∧
      u_star ∈ admissibleControls t T U ∧
      IsStateTrajectoryOn f t T x u_star y_star ∧
      IntegrableOn (fun s ↦ L (y_star s) (u_star s) s) (Icc t T) ∧
      (∀ᵐ s ∂volume.restrict (Ico t T),
        IsOptimalFeedbackControl f L U (y_star s) s (grad_v (y_star s) s) (u_star s)) ∧
      v (x, t) = valueFunction f L g U T x t ∧
      valueFunction f L g U T x t = costFunctional L g t T y_star u_star ∧
      valueFunction f L g U T x t = 0 ∧
      grad_v x t ≠ 0 ∧
      valueFunction f L g U T x t =
        sInf {c : ℝ | ∃ u ∈ admissibleControls t T U, ∃ y,
          IsStateTrajectoryOn f t T x u y ∧ IntegrableOn (fun s ↦ L (y s) (u s) s) (Icc t T) ∧
          c = (∫ s in t..τ, L (y s) (u s) s) + valueFunction f L g U T (y τ) τ} := by
  intro U t τ T v grad_v dt_v f L g x u_star y_star
  have hU : U.Nonempty := ⟨1, by norm_num [U]⟩
  have hbdd : IsBoundedControlProblem f L g U t T 2 5 2 := by
    rw [isBoundedControlProblem_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ u hu _ _ ↦ ?_, fun z u hu _ _ ↦ ?_,
      fun z ↦ ?_⟩
    · refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [hu.1, hu.2]
    · have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
      have h1 : |Real.cos (z 0) * u| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) hu_abs (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have h2 : |Real.sin (z 1) * (u / 2)| ≤ 1 / 2 := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hhalf : |u| / 2 ≤ 1 / 2 := by linarith
        exact (mul_le_mul (Real.abs_sin_le_one _) hhalf (by positivity) zero_le_one).trans_eq
          (one_mul _)
      have h3 : (u - 1) ^ 2 / 2 ≤ 2 := by nlinarith [hu.1, hu.2]
      have h3_nn : 0 ≤ (u - 1) ^ 2 / 2 := by positivity
      rw [abs_le]
      dsimp only [L]
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1,
        (abs_le.mp h2).2]
    · exact (abs_add_le _ _).trans
        (by linarith [Real.abs_sin_le_one (z 0), Real.abs_cos_le_one (z 1)])
  have hlip : IsStateLipschitzControlProblem f L g U t T 0 2 2 := by
    rw [isStateLipschitzControlProblem_iff]
    refine ⟨le_rfl, by norm_num, by norm_num, fun z₁ z₂ u _ _ _ ↦ by simp [f],
      fun z₁ z₂ u hu _ _ ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have hu1 : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
      have hu2 : |u / 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have h0 : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 0
      have h1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 1
      dsimp only [L]
      rw [show -(Real.cos (z₁ 0) * u - Real.sin (z₁ 1) * (u / 2)) + (u - 1) ^ 2 / 2 - 1 -
          (-(Real.cos (z₂ 0) * u - Real.sin (z₂ 1) * (u / 2)) + (u - 1) ^ 2 / 2 - 1) =
          -(Real.cos (z₁ 0) - Real.cos (z₂ 0)) * u +
            (Real.sin (z₁ 1) - Real.sin (z₂ 1)) * (u / 2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul]
      have ha := mul_le_mul (Real.abs_cos_sub_cos_le (z₁ 0) (z₂ 0)) hu1 (abs_nonneg _)
        (abs_nonneg _)
      have hb := mul_le_mul (Real.abs_sin_sub_sin_le (z₁ 1) (z₂ 1)) hu2 (abs_nonneg _)
        (abs_nonneg _)
      linarith
    · have h0 : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 0
      have h1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 1
      dsimp only [g]
      rw [show Real.sin (z₁ 0) + Real.cos (z₁ 1) - (Real.sin (z₂ 0) + Real.cos (z₂ 1)) =
          (Real.sin (z₁ 0) - Real.sin (z₂ 0)) + (Real.cos (z₁ 1) - Real.cos (z₂ 1)) by ring]
      exact (abs_add_le _ _).trans (by
        linarith [Real.abs_sin_sub_sin_le (z₁ 0) (z₂ 0), Real.abs_cos_sub_cos_le (z₁ 1) (z₂ 1)])
  have hham_val : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ s u : ℝ,
      -L z u s - ⟪grad_v z s, f z u s⟫_ℝ = 1 - (u - 1) ^ 2 / 2 := fun z s u ↦ by
    dsimp only [L, grad_v, f]
    rw [inner_fin2_toLp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hham_eq : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ s : ℝ,
      hjbHamiltonian f L U z s (grad_v z s) = 1 := fun z s ↦ by
    rw [hjbHamiltonian_def]
    have h1_mem : (1 : ℝ) ∈ (fun u ↦ -L z u s - ⟪grad_v z s, f z u s⟫_ℝ) '' U :=
      ⟨1, ⟨by norm_num [U], by norm_num [U]⟩, by dsimp only; rw [hham_val z s 1]; norm_num⟩
    refine le_antisymm (csSup_le ⟨1, h1_mem⟩ ?_) (le_csSup ⟨1, ?_⟩ h1_mem)
    · rintro _ ⟨u, _, rfl⟩; dsimp only; rw [hham_val z s u]; linarith [sq_nonneg (u - 1)]
    · rintro _ ⟨u, _, rfl⟩; dsimp only; rw [hham_val z s u]; linarith [sq_nonneg (u - 1)]
  have hv : IsClassicalHJBSolution f L g U t T v grad_v dt_v := by
    rw [isClassicalHJBSolution_def]
    refine ⟨by norm_num [t, T], fun z ↦ by simp [v, g, T],
      fun z s _ ↦ hasFDerivAt_sin_cos_sub_linear T z s, fun z s _ ↦ ?_⟩
    rw [hham_eq]; simp [dt_v]
  have hgrad_cont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ grad_v p.1 p.2 := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Real.continuous_cos.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)
    · exact (Real.continuous_sin.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst)).neg
  have hdt_cont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ dt_v p.1 p.2 :=
    continuous_const
  have hf_cont : ∀ z, Continuous fun p : ℝ × ℝ ↦ f z p.1 p.2 := fun _ ↦ by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.div_const 2
  have hL_cont : ∀ z, Continuous fun p : ℝ × ℝ ↦ L z p.1 p.2 := fun z ↦ by
    dsimp only [L]
    fun_prop
  have hu_star : u_star ∈ admissibleControls t T U :=
    mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ by norm_num [u_star, U]⟩
  have hy_cont : Continuous y_star :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_id; exact continuous_id.div_const 2])
  have hy_star : IsStateTrajectoryOn f t T x u_star y_star := by
    refine isStateTrajectoryOn_iff.mpr ⟨by norm_num [t, T], hy_cont.continuousOn, ?_, fun s _ ↦ ?_⟩
    · exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ WithLp.toLp 2 ![(1 : ℝ), 1 / 2])
        (Icc t T)).integrableOn_Icc
    · have hconst : (fun τ : ℝ ↦ f (y_star τ) (u_star τ) τ) =
          fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 1 / 2] := rfl
      rw [hconst, intervalIntegral.integral_const, show t = (0 : ℝ) from rfl, sub_zero]
      ext i; fin_cases i <;> simp [y_star, x]; ring
  have hL_int : IntegrableOn (fun s ↦ L (y_star s) (u_star s) s) (Icc t T) := by
    have hcont : Continuous fun s ↦ L (y_star s) (u_star s) s := by
      dsimp only [L, u_star]
      have h0 : Continuous fun s ↦ y_star s 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hy_cont
      have h1 : Continuous fun s ↦ y_star s 1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hy_cont
      fun_prop
    exact hcont.integrableOn_Icc
  have hopt : ∀ᵐ s ∂volume.restrict (Ico t T),
      IsOptimalFeedbackControl f L U (y_star s) s (grad_v (y_star s) s) (u_star s) :=
    Eventually.of_forall fun s ↦ isOptimalFeedbackControl_iff.mpr
      ⟨by norm_num [u_star, U], fun u _ ↦ by
        rw [hham_val (y_star s) s u, hham_val (y_star s) s (u_star s)]
        dsimp only [u_star]; linarith [sq_nonneg (u - 1)]⟩
  obtain ⟨hv_eq, hval_eq⟩ := isClassicalHJBSolution_eq_valueFunction_finiteDimensional hbdd hv
    hgrad_cont hdt_cont hu_star hy_star hL_int hopt
  have hv0 : v (x, t) = 0 := by
    simp [v, x, t, T]
  have hgrad0 : grad_v x t ≠ 0 := by
    intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [grad_v, x] at h0
  have hdpp := valueFunction_dpp hU (by norm_num [t, τ] : t ≤ τ) (by norm_num [τ, T] : τ ≤ T)
    hbdd hlip hf_cont hL_cont x
  exact ⟨hU, hbdd, hlip, hv, hgrad_cont, hdt_cont, hf_cont, hL_cont, hu_star, hy_star, hL_int,
    hopt, hv_eq, hval_eq, hv_eq.symm.trans hv0, hgrad0, hdpp⟩

end HJBVerification

end Papers.arxiv_2305_08803
