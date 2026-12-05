/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Moehle, "Optimal Racing of an
   Energy-Limited Vehicle", arXiv:2306.06419, https://arxiv.org/abs/2306.06419v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06419.Convexity

import PaperLib.Analysis.SqrtRegularity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Tightness of Convex Relaxation and Trajectory Recovery (`arXiv:2306.06419`, Section 3.2)

This module formalizes Section 3.2 of Nicholas Moehle, *"Optimal Racing of
an Energy-Limited Vehicle"* (`arXiv:2306.06419`, `opt_racing.tex`,
lines 424–518) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Recovery map**: Given any relaxed trajectory `z = (x, v, K, P^{drv}, E)`,
   `recoverTrajectory p z` constructs
   `z̃ = (x̃, ṽ, K, P̃^{drv}, P̃^{brk}, E)` with corrected displacement
   `x̃ t = p.xInit + ∫ s in 0..t, √(2 K s / m)`, `ṽ t = √(2 K t / m)`,
   `P̃^{drv}_t = (f^{eng})⁻¹(-Ė_t)`, and
   `P̃^{brk}_t = P̃^{drv}_t - drag(K_t) - rr(K_t) - K̇_t`.
2. **Feasibility of `z̃` in the absolutely continuous regime**:
   - `recoverTrajectory_isFeasible_of_zero_aMax`: `IsFeasible p (recoverTrajectory p z)` whenever
     `z.K t = 0 → 0 ≤ p.aMax t` a.e. on `[0, T]`.
   - `recoverTrajectory_isFeasible`: corollary when `0 ≤ p.aMax t` a.e. on `[0, T]`.
   - `recoverTrajectory_isFeasible_of_K_pos` and `recoverTrajectory_isFeasible_of_vMin_pos`:
     sign-free corollaries requiring no sign assumption on `p.aMax` whenever `0 < z.K t` or
     `0 < p.vMin t` on `[0, T]`.
3. **Pointwise-differentiable positive-`K` specialization and non-vacuity**:
   - `recoverTrajectory_smooth_v_deriv` and `recoverTrajectory_smooth_isFeasible`: full
     `IsSmoothFeasible p (recoverTrajectory p z)` recovery when `IsSmoothRelaxedFeasible p z`,
     `0 < z.K t` on `[0, T]`, and `z.K` is a.e. strongly measurable on a neighborhood of `[0, T]`.
   - `smooth_positive_K_witness`: explicit joint non-vacuity witness for the smooth positive-`K`
     hypotheses.
4. **Optimality equivalence between `(10)` and `(14)`**:
   - `optimal_equivalence_of_relaxed` and `optimal_equivalence_iff_of_relaxed`: full bidirectional
     equivalence of feasibility and global optimality between `(10)` and `(14)`.
5. **Erratum counterexample and sharpness**:
   - `section32_omitted_xInit_disproof`: compiling counterexample showing that omitting `+ xInit`
     in `x̃_t = ∫₀ᵗ ṽ_τ dτ` fails `x̃ 0 = xInit` and `xEnd ≤ x̃ T`.
   - `gap_of_neg_aMax_at_zero_K`: sharpness counterexample showing that when `aMax ≡ -1` and
     `vInit = 0`, `(14)` is feasible (`K ≡ 0`) while `(10)` has no feasible trajectory.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2306_06419

/-! ### 1. Pointwise algebraic and measure helpers -/

private lemma ae_mem_Ioo_of_restrict_Icc {a b : ℝ} :
    ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_)
    (Set.Countable.measure_zero (by simp : ({a, b} : Set ℝ).Countable) _)
  simp only [Set.mem_ofPred_eq, not_imp, mem_Icc, mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ⟨⟨hat, htb⟩, ha | hb⟩
  · exact Or.inl (le_antisymm ha hat)
  · exact Or.inr (le_antisymm htb hb)

private lemma v_le_sqrt_kinetic (p : VehicleParams) {v K : ℝ} (hv : 0 ≤ v)
    (hK : p.kineticEnergyVel v ≤ K) : v ≤ Real.sqrt (2 * K / p.m) := by
  rw [p.kineticEnergyVel_def] at hK
  have hle : v ^ 2 ≤ 2 * K / p.m := by
    rw [le_div_iff₀ p.hm]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq hv] at hsqrt

private lemma sqrt_kinetic_le_vMax (p : VehicleParams) {K vMax : ℝ} (hvMax : 0 ≤ vMax)
    (hK : K ≤ p.kineticEnergyVel vMax) : Real.sqrt (2 * K / p.m) ≤ vMax := by
  rw [p.kineticEnergyVel_def] at hK
  have hle : 2 * K / p.m ≤ vMax ^ 2 := by
    rw [div_le_iff₀ p.hm]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq hvMax] at hsqrt

private lemma kineticEnergyVel_sqrt (p : VehicleParams) {K : ℝ} (hK : 0 ≤ K) :
    p.kineticEnergyVel (Real.sqrt (2 * K / p.m)) = K := by
  rw [p.kineticEnergyVel_def]
  have h2Km : 0 ≤ 2 * K / p.m := div_nonneg (mul_nonneg zero_le_two hK) p.hm.le
  rw [Real.sq_sqrt h2Km]
  field_simp [p.hm.ne']

private lemma sqrt_kinetic_init (p : VehicleParams) :
    Real.sqrt (2 * p.kineticEnergyVel p.vInit / p.m) = p.vInit := by
  rw [p.kineticEnergyVel_def]
  have hinner : 2 * ((1 / 2) * p.m * p.vInit ^ 2) / p.m = p.vInit ^ 2 := by
    field_simp [p.hm.ne']
  rw [hinner, Real.sqrt_sq p.hvInit_nonneg]

/-! ### 2. Recovery map `z ↦ z̃` (Section 3.2) -/

/-- The canonical recovered trajectory `z̃ = (x̃, ṽ, K, P̃^{drv}, P̃^{brk}, E)` constructed from a
relaxed trajectory `z = (x, v, K, P^{drv}, E)`, with corrected displacement
`x̃ t = p.xInit + ∫ s in 0..t, √(2 K s / m)`. -/
@[expose]
noncomputable def recoverTrajectory (p : VehicleParams) (z : RelaxedTrajectory) : Trajectory :=
  let vTilde : ℝ → ℝ := fun t ↦ Real.sqrt (2 * z.K t / p.m)
  let PDrvTilde : ℝ → ℝ := fun t ↦ p.fEngInv (-deriv z.E t)
  { x := fun t ↦ p.xInit + ∫ s in 0..t, vTilde s
    v := vTilde
    K := z.K
    PDrv := PDrvTilde
    PBrk := fun t ↦ PDrvTilde t - p.dragPowerEnergy (z.K t) - p.rrPowerEnergy (z.K t) -
      deriv z.K t
    E := z.E }

/-- Definitional equation for `recoverTrajectory`. -/
theorem recoverTrajectory_def (p : VehicleParams) (z : RelaxedTrajectory) :
    recoverTrajectory p z =
      { x := fun t ↦ p.xInit + ∫ s in 0..t, Real.sqrt (2 * z.K s / p.m)
        v := fun t ↦ Real.sqrt (2 * z.K t / p.m)
        K := z.K
        PDrv := fun t ↦ p.fEngInv (-deriv z.E t)
        PBrk := fun t ↦ p.fEngInv (-deriv z.E t) - p.dragPowerEnergy (z.K t) -
          p.rrPowerEnergy (z.K t) - deriv z.K t
        E := z.E } := rfl

@[simp]
theorem recoverTrajectory_E (p : VehicleParams) (z : RelaxedTrajectory) :
    (recoverTrajectory p z).E = z.E := rfl

@[simp]
theorem recoverTrajectory_K (p : VehicleParams) (z : RelaxedTrajectory) :
    (recoverTrajectory p z).K = z.K := rfl

@[simp]
theorem recoverTrajectory_x (p : VehicleParams) (z : RelaxedTrajectory) :
    (recoverTrajectory p z).x = fun t ↦ p.xInit + ∫ s in 0..t, Real.sqrt (2 * z.K s / p.m) :=
  rfl

@[simp]
theorem recoverTrajectory_v (p : VehicleParams) (z : RelaxedTrajectory) :
    (recoverTrajectory p z).v = fun t ↦ Real.sqrt (2 * z.K t / p.m) := rfl

@[simp]
theorem recoverTrajectory_PDrv (p : VehicleParams) (z : RelaxedTrajectory) :
    (recoverTrajectory p z).PDrv = fun t ↦ p.fEngInv (-deriv z.E t) := rfl

@[simp]
theorem recoverTrajectory_PBrk (p : VehicleParams) (z : RelaxedTrajectory) :
    (recoverTrajectory p z).PBrk = fun t ↦
      p.fEngInv (-deriv z.E t) - p.dragPowerEnergy (z.K t) - p.rrPowerEnergy (z.K t) -
        deriv z.K t := rfl

/-! ### 3. Feasibility of the recovered trajectory in the AC regime -/

/-- Tightness of the convex relaxation (Section 3.2) under `z.K t = 0 → 0 ≤ p.aMax t` a.e. on
`[0, T]`: for every feasible trajectory `z` of `(14)`, `recoverTrajectory p z` is feasible for the
unrelaxed problem `(10)` with identical objective `E T`. -/
theorem recoverTrajectory_isFeasible_of_zero_aMax {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsRelaxedFeasible p z)
    (ha_zero : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), z.K t = 0 → 0 ≤ p.aMax t) :
    IsFeasible p (recoverTrajectory p z) := by
  have hK_nn : ∀ t ∈ Icc 0 p.T, 0 ≤ z.K t := fun t ht ↦ hz.K_nonneg ht
  have hv_sqrt_reg :=
    AbsolutelyContinuousOnInterval.sqrt_div_of_ae_deriv_le_of_eq_zero p.hT p.hm hz.hK_ac hK_nn
      p.haMax_int ha_zero hz.hK_accel
  have hvTilde_ac : AbsolutelyContinuousOnInterval (recoverTrajectory p z).v 0 p.T :=
    hv_sqrt_reg.1
  have hvTilde_cont : ContinuousOn (recoverTrajectory p z).v (Icc 0 p.T) :=
    uIcc_of_le p.hT ▸ hvTilde_ac.continuousOn
  have hvTilde_int : IntervalIntegrable (recoverTrajectory p z).v volume 0 p.T :=
    hvTilde_cont.intervalIntegrable_of_Icc p.hT
  have hxTilde_ac : AbsolutelyContinuousOnInterval (recoverTrajectory p z).x 0 p.T := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ p.xInit) 0 p.T :=
      (LipschitzWith.const p.xInit).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hconst.add (hvTilde_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hxTilde_dyn : ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
      deriv (recoverTrajectory p z).x t = (recoverTrajectory p z).v t := by
    filter_upwards [ae_mem_Ioo_of_restrict_Icc] with t htIoo
    have hsub : uIcc 0 t ⊆ uIcc 0 p.T := by
      rw [uIcc_of_le htIoo.1.le, uIcc_of_le p.hT]
      exact Icc_subset_Icc_right htIoo.2.le
    have hv_saf : StronglyMeasurableAtFilter (recoverTrajectory p z).v (𝓝 t) volume :=
      ⟨Icc 0 p.T, Icc_mem_nhds htIoo.1 htIoo.2,
        hvTilde_cont.aestronglyMeasurable measurableSet_Icc⟩
    have hv_cat : ContinuousAt (recoverTrajectory p z).v t :=
      hvTilde_cont.continuousAt (Icc_mem_nhds htIoo.1 htIoo.2)
    exact ((intervalIntegral.integral_hasDerivAt_right (hvTilde_int.mono_set hsub)
      hv_saf hv_cat).const_add p.xInit).deriv
  have hv_ge_v : ∀ t ∈ Icc 0 p.T, z.v t ≤ (recoverTrajectory p z).v t := fun t ht ↦
    v_le_sqrt_kinetic p (hz.v_nonneg ht) (hz.hK_rel t ht)
  have hx_ge : ∀ t ∈ Icc 0 p.T, z.x t ≤ (recoverTrajectory p z).x t := by
    intro t ht
    have hv_z_cont : ContinuousOn z.v (Icc 0 p.T) :=
      uIcc_of_le p.hT ▸ hz.hv_ac.continuousOn
    have hx_sub : uIcc 0 t ⊆ uIcc 0 p.T := by
      rw [uIcc_of_le ht.1, uIcc_of_le p.hT]
      exact Icc_subset_Icc_right ht.2
    have hv_z_int : IntervalIntegrable z.v volume 0 t :=
      (hv_z_cont.intervalIntegrable_of_Icc p.hT).mono_set hx_sub
    have hv_tilde_int : IntervalIntegrable (recoverTrajectory p z).v volume 0 t :=
      hvTilde_int.mono_set hx_sub
    have hx_ftc : ∫ s in 0..t, deriv z.x s = z.x t - z.x 0 :=
      (hz.hx_ac.mono hx_sub).integral_deriv_eq_sub
    have hx_eq_v : ∫ s in 0..t, deriv z.x s = ∫ s in 0..t, z.v s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Icc).mp hz.hx_dyn
      filter_upwards [hae] with s hs hs_mem
      rw [uIoc_of_le ht.1] at hs_mem
      exact hs ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
    have hint_le : ∫ s in 0..t, z.v s ≤ ∫ s in 0..t, (recoverTrajectory p z).v s :=
      intervalIntegral.integral_mono_on ht.1 hv_z_int hv_tilde_int fun s hs ↦
        hv_ge_v s ⟨hs.1, hs.2.trans ht.2⟩
    simp only [recoverTrajectory_x]
    simp only [recoverTrajectory_v] at hint_le
    linarith [hz.hx_init, hx_ftc, hx_eq_v]
  have hPDrv_le : ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
      z.PDrv t ≤ (recoverTrajectory p z).PDrv t := by
    filter_upwards [hz.hPDrv_bounds, hz.hE_dyn, hz.hEdot_bounds] with t hp_mem hedyn he_range
    exact p.le_fEngInv_of_fEng_le hp_mem he_range (by linarith)
  refine
    { hx_ac := hxTilde_ac
      hv_ac := hvTilde_ac
      hK_ac := hz.hK_ac
      hE_ac := hz.hE_ac
      hx_init := by simp
      hv_init := by
        simp only [recoverTrajectory_v, hz.hK_init]
        exact sqrt_kinetic_init p
      hE_init := hz.hE_init
      hx_end := hz.hx_end.trans (hx_ge p.T (right_mem_Icc.mpr p.hT))
      hx_dyn := hxTilde_dyn
      hv_bounds := fun t ht ↦
        ⟨(hz.hv_min t ht).trans (hv_ge_v t ht),
          sqrt_kinetic_le_vMax p (p.hvMax_nonneg t ht) (hz.hK_max t ht)⟩
      hv_accel := hv_sqrt_reg.2
      hK_def := fun t ht ↦ (kineticEnergyVel_sqrt p (hz.K_nonneg ht)).symm
      hPDrv_bounds := by
        filter_upwards [hz.hEdot_bounds] with t he_range
        exact p.fEngInv_mem_powerDomain he_range
      hPBrk_nonneg := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hz.hK_dyn, hPDrv_le] with t _ hkd hple
        simp only [recoverTrajectory_PBrk, recoverTrajectory_PDrv] at hple ⊢
        linarith
      hK_dyn := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp only [recoverTrajectory_K, recoverTrajectory_PDrv, recoverTrajectory_v,
          recoverTrajectory_PBrk]
        rw [← p.dragPowerEnergy_eq_dragPowerVel_sqrt (hz.K_nonneg ht),
          ← p.rrPowerEnergy_eq_rrPowerVel_sqrt (hz.K_nonneg ht)]
        ring
      hE_dyn := by
        filter_upwards [hz.hEdot_bounds] with t he_range
        simp only [recoverTrajectory_E, recoverTrajectory_PDrv]
        rw [p.fEng_fEngInv he_range]
        ring
      hE_bounds := hz.hE_bounds }

/-- Tightness of the convex relaxation when `0 ≤ p.aMax t` a.e. on `[0, T]`. -/
theorem recoverTrajectory_isFeasible {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsRelaxedFeasible p z)
    (ha_nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), 0 ≤ p.aMax t) :
    IsFeasible p (recoverTrajectory p z) :=
  recoverTrajectory_isFeasible_of_zero_aMax hz (ha_nonneg.mono fun _ h _ ↦ h)

/-- Sign-free tightness when `0 < z.K t` everywhere on `[0, T]`: requires no sign assumption on
`p.aMax`. -/
theorem recoverTrajectory_isFeasible_of_K_pos {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsRelaxedFeasible p z) (hK_pos : ∀ t ∈ Icc 0 p.T, 0 < z.K t) :
    IsFeasible p (recoverTrajectory p z) := by
  refine recoverTrajectory_isFeasible_of_zero_aMax hz ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht hK0
  exact False.elim ((hK_pos t ht).ne' hK0)

/-- Sign-free tightness when `0 < p.vMin t` everywhere on `[0, T]` (since
`0 < (1 / 2) * p.m * (p.vMin t) ^ 2 ≤ z.K t`): requires no sign assumption on `p.aMax`. -/
theorem recoverTrajectory_isFeasible_of_vMin_pos {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsRelaxedFeasible p z) (hv_pos : ∀ t ∈ Icc 0 p.T, 0 < p.vMin t) :
    IsFeasible p (recoverTrajectory p z) := by
  refine recoverTrajectory_isFeasible_of_K_pos hz fun t ht ↦ ?_
  have hv_t : 0 < z.v t := (hv_pos t ht).trans_le (hz.hv_min t ht)
  have hrel := hz.hK_rel t ht
  rw [p.kineticEnergyVel_def] at hrel
  have hm := p.hm
  exact lt_of_lt_of_le (by positivity) hrel

/-! ### 4. Pointwise-differentiable positive-`K` specialization & non-vacuity -/

/-- Pointwise velocity differentiability and acceleration bound for `recoverTrajectory p z` when
`z` is `IsSmoothRelaxedFeasible` with `0 < z.K t` on `[0, T]`. -/
theorem recoverTrajectory_smooth_v_deriv {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsSmoothRelaxedFeasible p z) (hK_pos : ∀ t ∈ Icc 0 p.T, 0 < z.K t) :
    ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ (recoverTrajectory p z).v t ∧
      deriv (recoverTrajectory p z).v t ≤ p.aMax t := by
  intro t ht
  simp only [recoverTrajectory_v]
  have hpos : 0 < 2 * z.K t / p.m := div_pos (mul_pos two_pos (hK_pos t ht)) p.hm
  have hd_inner : HasDerivAt (fun s ↦ 2 * z.K s / p.m) (2 * deriv z.K t / p.m) t := by
    have h := (hz.hK_diff t ht).hasDerivAt.const_mul (2 / p.m)
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hd_sqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * z.K s / p.m))
      (1 / (2 * Real.sqrt (2 * z.K t / p.m)) * (2 * deriv z.K t / p.m)) t :=
    (Real.hasDerivAt_sqrt hpos.ne').comp t hd_inner
  refine ⟨hd_sqrt.differentiableAt, ?_⟩
  rw [hd_sqrt.deriv]
  have hacc := hz.hK_accel t ht
  have hsq_pos : 0 < Real.sqrt (2 * p.m * z.K t) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos p.hm) (hK_pos t ht))
  have hden_eq : 2 * Real.sqrt (2 * z.K t / p.m) = (2 / p.m) * Real.sqrt (2 * p.m * z.K t) := by
    have hK_nn : 0 ≤ z.K t := (hK_pos t ht).le
    have hm_nn : 0 ≤ p.m := p.hm.le
    have h1 : 2 * z.K t / p.m = (2 * p.m * z.K t) * (p.m⁻¹) ^ 2 := by field_simp [p.hm.ne']
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [p.hm.ne']
  have hquot : 1 / (2 * Real.sqrt (2 * z.K t / p.m)) * (2 * deriv z.K t / p.m) =
      deriv z.K t / Real.sqrt (2 * p.m * z.K t) := by
    rw [hden_eq]
    field_simp [hsq_pos.ne', p.hm.ne']
  rw [hquot]
  exact (div_le_iff₀ hsq_pos).mpr (by linarith)

/-- Full pointwise-differentiable recovery theorem (Section 3.2): when `z` is
`IsSmoothRelaxedFeasible`, `0 < z.K t` on `[0, T]`, and `z.K` is a.e. strongly measurable on an
open neighborhood `(-δ, T + δ)` of `[0, T]`, `recoverTrajectory p z` satisfies all 17 constraints
of `IsSmoothFeasible p`. -/
theorem recoverTrajectory_smooth_isFeasible {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsSmoothRelaxedFeasible p z) (hK_pos : ∀ t ∈ Icc 0 p.T, 0 < z.K t)
    (hK_meas : ∃ δ > 0, AEStronglyMeasurable z.K (volume.restrict (Ioo (-δ) (p.T + δ)))) :
    IsSmoothFeasible p (recoverTrajectory p z) := by
  have hv_reg := recoverTrajectory_smooth_v_deriv hz hK_pos
  have hv_cont_on : ContinuousOn (recoverTrajectory p z).v (Icc 0 p.T) :=
    fun t ht ↦ (hv_reg t ht).1.continuousAt.continuousWithinAt
  have hv_int_T : IntervalIntegrable (recoverTrajectory p z).v volume 0 p.T :=
    hv_cont_on.intervalIntegrable_of_Icc p.hT
  obtain ⟨δ, hδ_pos, hK_aem⟩ := hK_meas
  have hv_aem : AEStronglyMeasurable (recoverTrajectory p z).v
      (volume.restrict (Ioo (-δ) (p.T + δ))) := by
    have hφ : Continuous (fun x : ℝ ↦ Real.sqrt (2 * x / p.m)) := by fun_prop
    exact hφ.comp_aestronglyMeasurable hK_aem
  have hx_hasDeriv : ∀ t ∈ Icc 0 p.T,
      HasDerivAt (recoverTrajectory p z).x ((recoverTrajectory p z).v t) t := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 p.T := by
      rw [uIcc_of_le ht.1, uIcc_of_le p.hT]
      exact Icc_subset_Icc_right ht.2
    have hv_int_t : IntervalIntegrable (recoverTrajectory p z).v volume 0 t :=
      hv_int_T.mono_set hsub
    have hv_saf : StronglyMeasurableAtFilter (recoverTrajectory p z).v (𝓝 t) volume :=
      ⟨Ioo (-δ) (p.T + δ), Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]), hv_aem⟩
    have hint_deriv := intervalIntegral.integral_hasDerivAt_right hv_int_t hv_saf
      (hv_reg t ht).1.continuousAt
    exact hint_deriv.const_add p.xInit
  have hv_ge : ∀ t ∈ Icc 0 p.T, z.v t ≤ (recoverTrajectory p z).v t := fun t ht ↦
    v_le_sqrt_kinetic p ((p.hvMin_nonneg t ht).trans (hz.hv_min t ht)) (hz.hK_rel t ht)
  have hz_v_cont : ContinuousOn z.v (Icc 0 p.T) :=
    fun t ht ↦ (hz.hv_diff t ht).continuousAt.continuousWithinAt
  have hz_v_int : IntervalIntegrable z.v volume 0 p.T :=
    hz_v_cont.intervalIntegrable_of_Icc p.hT
  have hz_ftc : ∫ s in (0 : ℝ)..p.T, z.v s = z.x p.T - z.x 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hz_v_int
    have hs' : s ∈ Icc 0 p.T := uIcc_of_le p.hT ▸ hs
    exact (hz.hx_diff s hs').hasDerivAt.congr_deriv (hz.hx_dyn s hs')
  have hint_le : ∫ s in (0 : ℝ)..p.T, z.v s ≤
      ∫ s in (0 : ℝ)..p.T, (recoverTrajectory p z).v s :=
    intervalIntegral.integral_mono_on p.hT hz_v_int hv_int_T hv_ge
  refine
    { hx_diff := fun t ht ↦ (hx_hasDeriv t ht).differentiableAt
      hv_diff := fun t ht ↦ (hv_reg t ht).1
      hK_diff := hz.hK_diff
      hE_diff := hz.hE_diff
      hx_init := by simp
      hv_init := by
        simp only [recoverTrajectory_v, hz.hK_init]
        exact sqrt_kinetic_init p
      hE_init := hz.hE_init
      hx_end := by
        simp only [recoverTrajectory_x]
        simp only [recoverTrajectory_v] at hint_le
        linarith [hz.hx_end, hz.hx_init, hz_ftc, hint_le]
      hx_dyn := fun t ht ↦ (hx_hasDeriv t ht).deriv
      hv_bounds := fun t ht ↦
        ⟨(hz.hv_min t ht).trans (hv_ge t ht),
          sqrt_kinetic_le_vMax p (p.hvMax_nonneg t ht) (hz.hK_max t ht)⟩
      hv_accel := fun t ht ↦ (hv_reg t ht).2
      hK_def := fun t ht ↦ (kineticEnergyVel_sqrt p (hK_pos t ht).le).symm
      hPDrv_bounds := fun t ht ↦ p.fEngInv_mem_powerDomain (hz.hEdot_bounds t ht)
      hPBrk_nonneg := fun t ht ↦ by
        simp only [recoverTrajectory_PBrk]
        have hp_le : z.PDrv t ≤ p.fEngInv (-deriv z.E t) :=
          p.le_fEngInv_of_fEng_le (hz.hPDrv_bounds t ht) (hz.hEdot_bounds t ht)
            (by linarith [hz.hE_dyn t ht])
        linarith [hz.hK_dyn t ht]
      hK_dyn := fun t ht ↦ by
        simp only [recoverTrajectory_K, recoverTrajectory_PDrv, recoverTrajectory_v,
          recoverTrajectory_PBrk]
        rw [← p.dragPowerEnergy_eq_dragPowerVel_sqrt (hK_pos t ht).le,
          ← p.rrPowerEnergy_eq_rrPowerVel_sqrt (hK_pos t ht).le]
        ring
      hE_dyn := fun t ht ↦ by
        simp only [recoverTrajectory_E, recoverTrajectory_PDrv]
        rw [p.fEng_fEngInv (hz.hEdot_bounds t ht)]
        ring
      hE_bounds := hz.hE_bounds }

private def mkUnitVehicleParams
    (T xInit vInit EInit xEnd EMin EMax PMin PMax vMinVal vMaxVal aMaxVal : ℝ)
    (hT : 0 ≤ T) (hvMin : 0 ≤ vMinVal) (hvMax : 0 ≤ vMaxVal) (hvInit : 0 ≤ vInit)
    (hP : PMin ≤ PMax) : VehicleParams where
  T := T
  xInit := xInit
  vInit := vInit
  EInit := EInit
  xEnd := xEnd
  m := 2
  rho := 1
  A := 1
  CD := 1
  Crr := 1
  EMin := EMin
  EMax := EMax
  PMin := PMin
  PMax := PMax
  vMin := fun _ ↦ vMinVal
  vMax := fun _ ↦ vMaxVal
  aMax := fun _ ↦ aMaxVal
  fEng := id
  hT := hT
  hm := two_pos
  hrho := one_pos
  hA := one_pos
  hCD := one_pos
  hCrr := one_pos
  hvMin_nonneg := fun _ _ ↦ hvMin
  hvMax_nonneg := fun _ _ ↦ hvMax
  hvInit_nonneg := hvInit
  hP_le := hP
  hfEng_cont := continuous_id.continuousOn
  hfEng_strictMono := fun _ _ _ _ h ↦ h
  hfEng_convex := convexOn_id (convex_Icc _ _)
  haMax_int := intervalIntegrable_const

private lemma stationary_isRelaxedFeasible (p : VehicleParams)
    (hvInit : p.vInit = 0) (hxEnd : p.xEnd ≤ p.xInit)
    (hvMin : ∀ t ∈ Icc 0 p.T, p.vMin t ≤ 0)
    (hPMin : p.PMin ≤ 0) (hPMax : 0 ≤ p.PMax)
    (hEMin : p.EMin ≤ p.EInit) (hEMax : p.EInit ≤ p.EMax)
    (hfEng_zero : p.fEng 0 = 0) :
    IsRelaxedFeasible p
      { x := fun _ ↦ p.xInit
        v := fun _ ↦ 0
        K := fun _ ↦ 0
        PDrv := fun _ ↦ 0
        E := fun _ ↦ p.EInit } := by
  have h0_mem : (0 : ℝ) ∈ p.powerDomain := ⟨hPMin, hPMax⟩
  have hPMin_mem : p.PMin ∈ p.powerDomain := ⟨le_rfl, hPMin.trans hPMax⟩
  have hPMax_mem : p.PMax ∈ p.powerDomain := ⟨hPMin.trans hPMax, le_rfl⟩
  have hmono := p.hfEng_strictMono.monotoneOn
  refine
    { hx_ac := (LipschitzWith.const p.xInit).lipschitzOnWith.absolutelyContinuousOnInterval
      hv_ac := (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
      hK_ac := (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
      hE_ac := (LipschitzWith.const p.EInit).lipschitzOnWith.absolutelyContinuousOnInterval
      hx_init := rfl
      hK_init := by simp [hvInit]
      hE_init := rfl
      hx_end := hxEnd
      hx_dyn := Eventually.of_forall fun _ ↦ by simp
      hv_min := hvMin
      hK_max := fun t _ ↦ by
        rw [p.kineticEnergyVel_def]
        have hm := p.hm
        positivity
      hK_accel := Eventually.of_forall fun _ ↦ by simp
      hK_rel := fun _ _ ↦ by simp
      hPDrv_bounds := Eventually.of_forall fun _ ↦ ⟨hPMin, hPMax⟩
      hK_dyn := Eventually.of_forall fun _ ↦ by simp
      hE_dyn := Eventually.of_forall fun _ ↦ by simp [hfEng_zero]
      hE_bounds := fun _ _ ↦ ⟨hEMin, hEMax⟩
      hEdot_bounds := Eventually.of_forall fun _ ↦ ?_ }
  rw [p.mem_engineRange_iff]
  simp only [deriv_const', neg_zero]
  exact ⟨hfEng_zero ▸ hmono hPMin_mem h0_mem hPMin, hfEng_zero ▸ hmono h0_mem hPMax_mem hPMax⟩

/-- Joint non-vacuity witness for `recoverTrajectory_smooth_isFeasible`: a cruising trajectory on
`[0, 10]` with `v ≡ 10`, `K ≡ 100`, `PDrv ≡ 600`, `PBrk ≡ 0`, and `E(t) = 10000 - 600 t` satisfies
both `IsSmoothFeasible` and `IsSmoothRelaxedFeasible` with strictly positive `K` and measurable
extension to `(-1, 11)`. -/
theorem smooth_positive_K_witness :
    ∃ (p : VehicleParams) (z : Trajectory),
      0 < p.T ∧ IsSmoothFeasible p z ∧ IsSmoothRelaxedFeasible p z.toRelaxed ∧
        (∃ δ > 0, AEStronglyMeasurable z.K (volume.restrict (Ioo (-δ) (p.T + δ)))) ∧
        ∀ t ∈ Icc 0 p.T, 0 < z.K t := by
  let p := mkUnitVehicleParams 10 0 10 10000 100 0 10000 0 1000 5 20 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z : Trajectory :=
    { x := fun t ↦ 10 * t
      v := fun _ ↦ 10
      K := fun _ ↦ 100
      PDrv := fun _ ↦ 600
      PBrk := fun _ ↦ 0
      E := fun t ↦ 10000 - 600 * t }
  have hz : IsSmoothFeasible p z :=
    { hx_diff := fun t _ ↦ ((hasDerivAt_id t).const_mul (10 : ℝ)).differentiableAt
      hv_diff := fun t _ ↦ differentiableAt_const (10 : ℝ)
      hK_diff := fun t _ ↦ differentiableAt_const (100 : ℝ)
      hE_diff := fun t _ ↦
        (((hasDerivAt_id t).const_mul (600 : ℝ)).const_sub (10000 : ℝ)).differentiableAt
      hx_init := by norm_num [z, p, mkUnitVehicleParams]
      hv_init := rfl
      hE_init := by norm_num [z, p, mkUnitVehicleParams]
      hx_end := by norm_num [z, p, mkUnitVehicleParams]
      hx_dyn := fun t _ ↦ by
        have h := (hasDerivAt_id t).const_mul (10 : ℝ)
        exact (h.congr_deriv (by simp [z])).deriv
      hv_bounds := fun _ _ ↦
        ⟨by norm_num [p, z, mkUnitVehicleParams], by norm_num [p, z, mkUnitVehicleParams]⟩
      hv_accel := fun _ _ ↦ by simp [p, z, mkUnitVehicleParams]
      hK_def := fun _ _ ↦ by
        simp [p, z, mkUnitVehicleParams]
        norm_num
      hPDrv_bounds := fun _ _ ↦
        ⟨by norm_num [p, z, mkUnitVehicleParams], by norm_num [p, z, mkUnitVehicleParams]⟩
      hPBrk_nonneg := fun _ _ ↦ le_rfl
      hK_dyn := fun _ _ ↦ by
        simp [p, z, mkUnitVehicleParams]
        norm_num
      hE_dyn := fun t _ ↦ by
        have h := ((hasDerivAt_id t).const_mul (600 : ℝ)).const_sub (10000 : ℝ)
        exact (h.congr_deriv (by simp [p, z, mkUnitVehicleParams])).deriv
      hE_bounds := fun t ht ↦ by
        have ht' : 0 ≤ t ∧ t ≤ 10 := by simpa [p, mkUnitVehicleParams] using ht
        dsimp [p, z, mkUnitVehicleParams]
        exact ⟨by linarith [ht'.1, ht'.2], by linarith [ht'.1, ht'.2]⟩ }
  exact ⟨p, z, by norm_num [p, mkUnitVehicleParams], hz,
    hz.toIsSmoothRelaxedFeasible (by norm_num [p, mkUnitVehicleParams]),
    ⟨1, zero_lt_one, continuous_const.aestronglyMeasurable⟩, fun _ _ ↦ by norm_num [z]⟩

/-! ### 5. Optimality equivalence between `(10)` and `(14)` -/

/-- Under `0 ≤ p.aMax t` a.e. on `[0, T]`:
1. The unrelaxed problem `(10)` and relaxed problem `(14)` have identical feasible objective values
   `E T`;
2. Every relaxed feasible trajectory `zR` recovers a feasible trajectory `recoverTrajectory p zR`
   with the same objective;
3. Any optimal solution `zStar` of `(14)` yields an optimal solution `recoverTrajectory p zStar`
   of `(10)`. -/
theorem optimal_equivalence_of_relaxed {p : VehicleParams}
    (ha_nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), 0 ≤ p.aMax t) :
    (∀ z : Trajectory, IsFeasible p z →
        ∃ zR : RelaxedTrajectory, IsRelaxedFeasible p zR ∧ zR.E p.T = z.E p.T) ∧
      (∀ zR : RelaxedTrajectory, IsRelaxedFeasible p zR →
        IsFeasible p (recoverTrajectory p zR) ∧ (recoverTrajectory p zR).E p.T = zR.E p.T) ∧
      (∀ zStar : RelaxedTrajectory, IsRelaxedFeasible p zStar →
        (∀ zR : RelaxedTrajectory, IsRelaxedFeasible p zR → zR.E p.T ≤ zStar.E p.T) →
        IsFeasible p (recoverTrajectory p zStar) ∧
          ∀ z : Trajectory, IsFeasible p z → z.E p.T ≤ (recoverTrajectory p zStar).E p.T) := by
  refine ⟨fun z hz ↦ ⟨z.toRelaxed, hz.toRelaxedFeasible, rfl⟩,
    fun zR hzR ↦ ⟨recoverTrajectory_isFeasible hzR ha_nonneg, rfl⟩, ?_⟩
  intro zStar hzStar hopt
  refine ⟨recoverTrajectory_isFeasible hzStar ha_nonneg, fun z hz ↦ ?_⟩
  exact hopt z.toRelaxed hz.toRelaxedFeasible

/-- Full bidirectional equivalence of feasibility and global optimality between `(10)` and `(14)`
under `0 ≤ p.aMax t` a.e. on `[0, T]`. -/
theorem optimal_equivalence_iff_of_relaxed {p : VehicleParams}
    (ha_nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), 0 ≤ p.aMax t) :
    ((∃ z : Trajectory, IsFeasible p z) ↔ (∃ zR : RelaxedTrajectory, IsRelaxedFeasible p zR)) ∧
      (∀ zStar : RelaxedTrajectory, IsRelaxedFeasible p zStar →
        ((∀ zR : RelaxedTrajectory, IsRelaxedFeasible p zR → zR.E p.T ≤ zStar.E p.T) ↔
          (IsFeasible p (recoverTrajectory p zStar) ∧
            ∀ z : Trajectory, IsFeasible p z → z.E p.T ≤ (recoverTrajectory p zStar).E p.T))) ∧
      (∀ zStar : Trajectory, IsFeasible p zStar →
        ((∀ z : Trajectory, IsFeasible p z → z.E p.T ≤ zStar.E p.T) ↔
          (∀ zR : RelaxedTrajectory, IsRelaxedFeasible p zR → zR.E p.T ≤ zStar.E p.T))) := by
  refine ⟨⟨fun ⟨z, hz⟩ ↦ ⟨z.toRelaxed, hz.toRelaxedFeasible⟩,
      fun ⟨zR, hzR⟩ ↦ ⟨recoverTrajectory p zR, recoverTrajectory_isFeasible hzR ha_nonneg⟩⟩,
    fun zStar hzStar ↦ ⟨fun hopt ↦ ⟨recoverTrajectory_isFeasible hzStar ha_nonneg,
        fun z hz ↦ hopt z.toRelaxed hz.toRelaxedFeasible⟩,
      fun ⟨_, hopt_unrel⟩ zR hzR ↦
        hopt_unrel (recoverTrajectory p zR) (recoverTrajectory_isFeasible hzR ha_nonneg)⟩,
    fun zStar _ ↦ ⟨fun hopt zR hzR ↦
        hopt (recoverTrajectory p zR) (recoverTrajectory_isFeasible hzR ha_nonneg),
      fun hopt z hz ↦ hopt z.toRelaxed hz.toRelaxedFeasible⟩⟩

/-! ### 6. Section 3.2 Erratum counterexample & sharpness -/

/-- Counterexample to the literal Section 3.2 recovery formula `x̃_t = ∫₀ᵗ ṽ_τ dτ` without
`+ xInit` (`opt_racing.tex`, lines 435, 443, and 488–492 in
`arXiv:2306.06419v1`): for `xInit = 1`, `xEnd = 1`, `vInit = 0`, `T = 1`, `vMin = 0`,
`EInit = 10`, `EMin = 0`, `fEng = id`:
- The stationary trajectory `z` with `x ≡ 1`, `v ≡ 0`, `K ≡ 0`, `PDrv ≡ 0`, `E ≡ 10` is optimal
  for `(14)` (reaching the upper energy bound `E T = 10 = EMax`);
- The literal formula `xBad t = ∫ s in 0..t, √(2 K s / m) = 0` violates `xBad 0 = xInit` (`0 ≠ 1`)
  and violates `xEnd ≤ xBad T` (`0 < 1`);
- Meanwhile `recoverTrajectory p z` with `x̃ t = xInit + ∫ s in 0..t, ṽ s ≡ 1` satisfies all
  constraints of `(10)` and is optimal with `E T = 10`. -/
theorem section32_omitted_xInit_disproof :
    ∃ (p : VehicleParams) (zStar : RelaxedTrajectory),
      IsRelaxedFeasible p zStar ∧
        (∀ zR : RelaxedTrajectory, IsRelaxedFeasible p zR → zR.E p.T ≤ zStar.E p.T) ∧
        (let xBad : ℝ → ℝ := fun t ↦ ∫ s in 0..t, Real.sqrt (2 * zStar.K s / p.m)
         xBad 0 ≠ p.xInit ∧ ¬ (p.xEnd ≤ xBad p.T)) ∧
        IsFeasible p (recoverTrajectory p zStar) ∧
        (∀ z : Trajectory, IsFeasible p z → z.E p.T ≤ (recoverTrajectory p zStar).E p.T) := by
  let p := mkUnitVehicleParams 1 1 0 10 1 0 10 0 10 0 5 1
    zero_le_one le_rfl (by norm_num) le_rfl (by norm_num)
  let zStar : RelaxedTrajectory :=
    { x := fun _ ↦ p.xInit
      v := fun _ ↦ 0
      K := fun _ ↦ 0
      PDrv := fun _ ↦ 0
      E := fun _ ↦ p.EInit }
  have hzStar : IsRelaxedFeasible p zStar :=
    stationary_isRelaxedFeasible p rfl le_rfl (fun _ _ ↦ le_rfl) le_rfl
      (by norm_num [p, mkUnitVehicleParams]) (by norm_num [p, mkUnitVehicleParams]) le_rfl rfl
  have hopt : ∀ zR : RelaxedTrajectory, IsRelaxedFeasible p zR → zR.E p.T ≤ zStar.E p.T := by
    intro zR hzR
    exact (hzR.hE_bounds p.T (right_mem_Icc.mpr p.hT)).2
  have ha_nn : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), 0 ≤ p.aMax t :=
    Eventually.of_forall fun _ ↦ zero_le_one
  refine ⟨p, zStar, hzStar, hopt, ?_, recoverTrajectory_isFeasible hzStar ha_nn,
    fun z hz ↦ hopt z.toRelaxed hz.toRelaxedFeasible⟩
  dsimp only
  have hx0 : (∫ s in (0 : ℝ)..0, Real.sqrt (2 * zStar.K s / p.m)) = 0 := by simp
  have hx1 : (∫ s in (0 : ℝ)..p.T, Real.sqrt (2 * zStar.K s / p.m)) = 0 := by
    simp [zStar]
  refine ⟨?_, ?_⟩
  · rw [hx0]
    dsimp [p, mkUnitVehicleParams]
    norm_num
  · rw [hx1]
    dsimp [p, mkUnitVehicleParams]
    norm_num

/-- Sharpness counterexample for the zero-locus acceleration sign hypothesis `ha_zero` in
`recoverTrajectory_isFeasible_of_zero_aMax`: when `p.aMax ≡ -1` and `p.vInit = 0` over `[0, 1]`,
the stationary trajectory `zStar = (x ≡ 0, v ≡ 0, K ≡ 0, PDrv ≡ 0, E ≡ 10)` is feasible (and
optimal) for `(14)`, whereas `(10)` has no feasible trajectory at all
(`∀ z : Trajectory, ¬ IsFeasible p z`). -/
theorem gap_of_neg_aMax_at_zero_K :
    ∃ (p : VehicleParams) (zStar : RelaxedTrajectory),
      0 < p.T ∧
        p.vInit = 0 ∧
        (∀ t, p.aMax t = -1) ∧
        (∀ t, zStar.K t = 0) ∧
        IsRelaxedFeasible p zStar ∧
        (∀ zR : RelaxedTrajectory, IsRelaxedFeasible p zR → zR.E p.T ≤ zStar.E p.T) ∧
        (∀ z : Trajectory, ¬ IsFeasible p z) := by
  let p := mkUnitVehicleParams 1 0 0 10 0 0 10 0 10 0 5 (-1)
    zero_le_one le_rfl (by norm_num) le_rfl (by norm_num)
  let zStar : RelaxedTrajectory :=
    { x := fun _ ↦ p.xInit
      v := fun _ ↦ 0
      K := fun _ ↦ 0
      PDrv := fun _ ↦ 0
      E := fun _ ↦ p.EInit }
  have hzStar : IsRelaxedFeasible p zStar :=
    stationary_isRelaxedFeasible p rfl le_rfl (fun _ _ ↦ le_rfl) le_rfl
      (by norm_num [p, mkUnitVehicleParams]) (by norm_num [p, mkUnitVehicleParams]) le_rfl rfl
  refine ⟨p, zStar, zero_lt_one, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hzStar,
    fun zR hzR ↦ (hzR.hE_bounds p.T (right_mem_Icc.mpr p.hT)).2, fun z hz ↦ ?_⟩
  have hv_ftc : ∫ t in (0 : ℝ)..p.T, deriv z.v t = z.v p.T - z.v 0 :=
    hz.hv_ac.integral_deriv_eq_sub
  have hint_le : ∫ t in (0 : ℝ)..p.T, deriv z.v t ≤ ∫ t in (0 : ℝ)..p.T, p.aMax t :=
    intervalIntegral.integral_mono_ae_restrict p.hT hz.hv_ac.intervalIntegrable_deriv
      p.haMax_int hz.hv_accel
  have ha_val : ∫ _t in (0 : ℝ)..p.T, p.aMax _t = -1 := by
    dsimp [p, mkUnitVehicleParams]
    simp
  have hv0 : z.v 0 = 0 := hz.hv_init
  have hv1_nn : 0 ≤ z.v p.T := (hz.hv_bounds p.T (right_mem_Icc.mpr p.hT)).1
  linarith

end Papers.arxiv_2306_06419
