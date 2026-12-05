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

public import Papers.arxiv_2306_06419.Defs

import PaperLib.Analysis.SqrtRegularity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Convex Relaxation and Nonconvexity (`arXiv:2306.06419`, Section 3.1)

This module formalizes Section 3.1 of Nicholas Moehle, *"Optimal Racing of an Energy-Limited
Vehicle"* (`arXiv:2306.06419`, `opt_racing.tex`, lines 323–422):

1. **Convexity and concavity of constraint functions**:
   - `convexOn_kineticEnergy`: `(1 / 2) m v^2` is convex on `ℝ`.
   - `convexOn_dragPower`: `dragPowerEnergy p K = (1 / 2) ρ A C_D (2 K / m)^(3/2)` is convex on
     `[0, ∞)`.
   - `convexOn_rrPower`: `rrPowerEnergy p K = 2 C^{rr} K / m` is convex on `ℝ`.
   - `concaveOn_accelKineticBound`: `K ↦ √(2 m K) a^{max}_t` is concave on `[0, ∞)` whenever
     `0 ≤ a^{max}_t`.
2. **Relaxation embedding and convexity of `(14)`**:
   - `IsFeasible.toRelaxedFeasible`: every feasible trajectory `z` of `(10)` projects via
     `z.toRelaxed` to a feasible trajectory of `(14)` with the same objective `E T`.
   - `convexCombRelaxed`: convex combination `(1 - θ) z₁ + θ z₂` of relaxed trajectories.
   - `convex_isRelaxedFeasible`: the relaxed feasible set is convex whenever `0 ≤ a^{max}_t` a.e.
     on `[0, T]`.
3. **Nonconvexity of `(10)` and sharpness of `0 ≤ a^{max}_t`**:
   - `exists_nonconvex_isFeasible`: explicit nonconvexity witness for `(10)`.
   - `nonconvex_isRelaxedFeasible_of_neg_aMax`: sharpness counterexample showing that when
     `a^{max}_t < 0` on `[0, T]`, the relaxed feasible set can fail to be convex.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2306_06419

/-! ### 1. Convexity and concavity of relaxed constraint functions -/

/-- `(1 / 2) m v^2` is convex on `Set.univ` for `m > 0`. -/
theorem convexOn_kineticEnergy (p : VehicleParams) :
    ConvexOn ℝ Set.univ (fun v ↦ p.kineticEnergyVel v) := by
  have hsq : ConvexOn ℝ Set.univ (fun v : ℝ ↦ v ^ 2) := Even.convexOn_pow (by decide)
  have hm : 0 ≤ (1 / 2) * p.m := mul_nonneg (by norm_num) p.hm.le
  simpa only [VehicleParams.kineticEnergyVel_apply, smul_eq_mul, Pi.smul_def] using hsq.smul hm

/-- `dragPowerEnergy p` is convex on `[0, ∞)`. -/
theorem convexOn_dragPower (p : VehicleParams) :
    ConvexOn ℝ (Ici 0) p.dragPowerEnergy := by
  have hpow : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) :=
    convexOn_rpow (by norm_num)
  have hcomp := hpow.comp_linearMap ((2 / p.m) • LinearMap.id)
  have hm : 0 < p.m := p.hm
  have hinner : ConvexOn ℝ (Ici 0) (fun K : ℝ ↦ (2 * K / p.m) ^ ((3 : ℝ) / 2)) := by
    refine (hcomp.subset ?_ (convex_Ici 0)).congr ?_
    · intro K hK
      simp only [mem_preimage, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mem_Ici]
      exact mul_nonneg (by positivity) hK
    · intro K _
      simp only [Function.comp_def, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      congr 1
      ring
  have hc : 0 ≤ (1 / 2) * p.rho * p.A * p.CD := by
    have hr := p.hrho
    have ha := p.hA
    have hcd := p.hCD
    positivity
  refine (hinner.smul hc).congr fun K _ ↦ ?_
  simp only [VehicleParams.dragPowerEnergy_apply, smul_eq_mul, mul_assoc]

/-- `rrPowerEnergy p` is linear (hence convex) on `Set.univ`. -/
theorem convexOn_rrPower (p : VehicleParams) : ConvexOn ℝ Set.univ p.rrPowerEnergy := by
  have hc : 0 ≤ 2 * p.Crr / p.m := by
    have hcrr := p.hCrr
    have hm := p.hm
    positivity
  have hlin : ConvexOn ℝ Set.univ (fun K : ℝ ↦ (2 * p.Crr / p.m) * K) :=
    (convexOn_id convex_univ).smul hc
  refine hlin.congr fun K _ ↦ ?_
  rw [VehicleParams.rrPowerEnergy_apply]
  ring

/-- `K ↦ √(2 m K) a^{max}_t` is concave on `[0, ∞)` whenever `0 ≤ a^{max}_t`. -/
theorem concaveOn_accelKineticBound (p : VehicleParams) {t : ℝ} (ha : 0 ≤ p.aMax t) :
    ConcaveOn ℝ (Ici 0) (fun K ↦ Real.sqrt (2 * p.m * K) * p.aMax t) := by
  have hsq : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ Real.sqrt x) :=
    Real.strictConcaveOn_sqrt.concaveOn
  have hcomp := hsq.comp_linearMap ((2 * p.m) • LinearMap.id)
  have hm : 0 < p.m := p.hm
  have hsub : ConcaveOn ℝ (Ici 0) (fun K : ℝ ↦ Real.sqrt (2 * p.m * K)) := by
    refine (hcomp.subset ?_ (convex_Ici 0)).congr ?_
    · intro K hK
      simp only [mem_preimage, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mem_Ici]
      exact mul_nonneg (by positivity) hK
    · intro K _
      simp only [Function.comp_def, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  refine (hsub.smul ha).congr fun K _ ↦ ?_
  simp only [smul_eq_mul]
  exact mul_comm _ _

/-! ### 2. Relaxation embedding (`(10)` implies `(14)`) -/

/-- Every feasible trajectory `z` of the unrelaxed problem `(10)` projects via `z.toRelaxed`
to a feasible trajectory of the relaxed problem `(14)` with the same objective `E T`. -/
theorem IsFeasible.toRelaxedFeasible {p : VehicleParams} {z : Trajectory} (hz : IsFeasible p z) :
    IsRelaxedFeasible p z.toRelaxed := by
  have hv_nn : ∀ t ∈ Icc 0 p.T, 0 ≤ z.v t := fun t ht ↦ hz.v_nonneg ht
  have hK_ac_deriv :=
    AbsolutelyContinuousOnInterval.half_mul_sq_of_ae_deriv_le p.hT p.hm.le hz.hv_ac hv_nn
      hz.hv_accel
  have hK_deriv_congr : deriv z.K =ᵐ[volume.restrict (Icc 0 p.T)]
      deriv (fun t ↦ (1 / 2) * p.m * (z.v t) ^ 2) := by
    have hIoo : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), t ∈ Ioo 0 p.T := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_)
        (Set.Countable.measure_zero (by simp : ({(0 : ℝ), p.T} : Set ℝ).Countable) _)
      simp only [Set.mem_ofPred_eq, not_imp, mem_Icc, mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with ⟨⟨h0, hT⟩, h0' | hT'⟩
      · exact Or.inl (le_antisymm h0' h0)
      · exact Or.inr (le_antisymm hT hT')
    filter_upwards [hIoo] with t htIoo
    have hev : z.K =ᶠ[nhds t] fun s ↦ (1 / 2) * p.m * (z.v s) ^ 2 := by
      filter_upwards [Icc_mem_nhds htIoo.1 htIoo.2] with s hs
      exact hz.hK_def s hs
    exact hev.deriv_eq
  refine
    { hx_ac := hz.hx_ac
      hv_ac := hz.hv_ac
      hK_ac := hz.hK_ac
      hE_ac := hz.hE_ac
      hx_init := hz.hx_init
      hK_init := by
        simp only [Trajectory.toRelaxed_K]
        rw [hz.hK_def 0 (left_mem_Icc.mpr p.hT), hz.hv_init]
      hE_init := hz.hE_init
      hx_end := hz.hx_end
      hx_dyn := hz.hx_dyn
      hv_min := fun t ht ↦ (hz.hv_bounds t ht).1
      hK_max := fun t ht ↦ by
        simp only [Trajectory.toRelaxed_K]
        rw [hz.hK_def t ht, p.kineticEnergyVel_def, p.kineticEnergyVel_def]
        have hv_hi := (hz.hv_bounds t ht).2
        have hv_nn_t := hv_nn t ht
        have hsq : z.v t ^ 2 ≤ p.vMax t ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) p.hm.le)
      hK_accel := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hK_deriv_congr, hK_ac_deriv.2] with
          t ht hdeq hle
        simp only [Trajectory.toRelaxed_K]
        rw [hdeq, hz.hK_def t ht]
        exact hle
      hK_rel := fun t ht ↦ (hz.hK_def t ht).ge
      hPDrv_bounds := hz.hPDrv_bounds
      hK_dyn := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hz.hK_dyn, hz.hPBrk_nonneg] with
          t ht hdyn hbrk
        simp only [Trajectory.toRelaxed_K, Trajectory.toRelaxed_PDrv]
        rw [hdyn, hz.hK_def t ht, p.kineticEnergyVel_def]
        rw [← p.dragPowerVel_eq_dragPowerEnergy (hv_nn t ht),
          ← p.rrPowerVel_eq_rrPowerEnergy (z.v t)]
        linarith
      hE_dyn := by
        filter_upwards [hz.hE_dyn] with t ht
        exact ht.le
      hE_bounds := hz.hE_bounds
      hEdot_bounds := by
        filter_upwards [hz.hE_dyn, hz.hPDrv_bounds] with t hd hp_mem
        simp only [Trajectory.toRelaxed_E]
        have himg : p.fEng (z.PDrv t) ∈ p.engineRange := by
          rw [← p.image_powerDomain]
          exact ⟨z.PDrv t, hp_mem, rfl⟩
        simpa [hd] using himg }

/-! ### 3. Convex combinations and convexity of the relaxed feasible set -/

/-- Convex combination of two `RelaxedTrajectory` points `(1 - θ) • z₁ + θ • z₂`. -/
@[expose]
def convexCombRelaxed (θ : ℝ) (z₁ z₂ : RelaxedTrajectory) : RelaxedTrajectory :=
  { x := fun t ↦ (1 - θ) * z₁.x t + θ * z₂.x t
    v := fun t ↦ (1 - θ) * z₁.v t + θ * z₂.v t
    K := fun t ↦ (1 - θ) * z₁.K t + θ * z₂.K t
    PDrv := fun t ↦ (1 - θ) * z₁.PDrv t + θ * z₂.PDrv t
    E := fun t ↦ (1 - θ) * z₁.E t + θ * z₂.E t }

/-- Definitional equation for `convexCombRelaxed`. -/
theorem convexCombRelaxed_def (θ : ℝ) (z₁ z₂ : RelaxedTrajectory) :
    convexCombRelaxed θ z₁ z₂ =
      { x := fun t ↦ (1 - θ) * z₁.x t + θ * z₂.x t
        v := fun t ↦ (1 - θ) * z₁.v t + θ * z₂.v t
        K := fun t ↦ (1 - θ) * z₁.K t + θ * z₂.K t
        PDrv := fun t ↦ (1 - θ) * z₁.PDrv t + θ * z₂.PDrv t
        E := fun t ↦ (1 - θ) * z₁.E t + θ * z₂.E t } := rfl

@[simp]
theorem convexCombRelaxed_x (θ : ℝ) (z₁ z₂ : RelaxedTrajectory) :
    (convexCombRelaxed θ z₁ z₂).x = fun t ↦ (1 - θ) * z₁.x t + θ * z₂.x t := rfl

@[simp]
theorem convexCombRelaxed_v (θ : ℝ) (z₁ z₂ : RelaxedTrajectory) :
    (convexCombRelaxed θ z₁ z₂).v = fun t ↦ (1 - θ) * z₁.v t + θ * z₂.v t := rfl

@[simp]
theorem convexCombRelaxed_K (θ : ℝ) (z₁ z₂ : RelaxedTrajectory) :
    (convexCombRelaxed θ z₁ z₂).K = fun t ↦ (1 - θ) * z₁.K t + θ * z₂.K t := rfl

@[simp]
theorem convexCombRelaxed_PDrv (θ : ℝ) (z₁ z₂ : RelaxedTrajectory) :
    (convexCombRelaxed θ z₁ z₂).PDrv = fun t ↦ (1 - θ) * z₁.PDrv t + θ * z₂.PDrv t := rfl

@[simp]
theorem convexCombRelaxed_E (θ : ℝ) (z₁ z₂ : RelaxedTrajectory) :
    (convexCombRelaxed θ z₁ z₂).E = fun t ↦ (1 - θ) * z₁.E t + θ * z₂.E t := rfl

/-- Linearity of the terminal energy objective `E T` under `convexCombRelaxed`. -/
theorem convexCombRelaxed_obj_eq (θ : ℝ) (z₁ z₂ : RelaxedTrajectory) (T : ℝ) :
    (convexCombRelaxed θ z₁ z₂).E T = (1 - θ) * z₁.E T + θ * z₂.E T := rfl

/-- Convexity of the relaxed feasible set `{z | IsRelaxedFeasible p z}` under `0 ≤ aMax t` a.e.
on `[0, T]`. Note: `aMax ≥ 0` ensures `K ↦ √(2 m K) aMax t` is concave on `[0, ∞)` (when
`aMax t < 0`, that inequality becomes nonconvex). -/
theorem convex_isRelaxedFeasible {p : VehicleParams}
    (ha_nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), 0 ≤ p.aMax t) :
    ∀ {z₁ z₂ : RelaxedTrajectory} {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
      IsRelaxedFeasible p z₁ → IsRelaxedFeasible p z₂ →
      IsRelaxedFeasible p (convexCombRelaxed θ z₁ z₂) := by
  intro z₁ z₂ θ hθ0 hθ1 hz₁ hz₂
  let a : ℝ := 1 - θ
  have ha0 : 0 ≤ a := sub_nonneg.mpr hθ1
  have haθ : a + θ = 1 := by ring
  have comb_ac : ∀ {f₁ f₂ : ℝ → ℝ}, AbsolutelyContinuousOnInterval f₁ 0 p.T →
      AbsolutelyContinuousOnInterval f₂ 0 p.T →
      AbsolutelyContinuousOnInterval (fun t ↦ a * f₁ t + θ * f₂ t) 0 p.T :=
    fun hf₁ hf₂ ↦ (hf₁.const_mul a).add (hf₂.const_mul θ)
  have comb_diff_ae : ∀ {f₁ f₂ : ℝ → ℝ}, AbsolutelyContinuousOnInterval f₁ 0 p.T →
      AbsolutelyContinuousOnInterval f₂ 0 p.T →
      ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
        deriv (fun s ↦ a * f₁ s + θ * f₂ s) t = a * deriv f₁ t + θ * deriv f₂ t := by
    intro f₁ f₂ hf₁ hf₂
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf₁.ae_differentiableAt, hf₂.ae_differentiableAt] with t h1 h2 hmem
    have d1 : DifferentiableAt ℝ f₁ t := h1 (uIcc_of_le p.hT ▸ hmem)
    have d2 : DifferentiableAt ℝ f₂ t := h2 (uIcc_of_le p.hT ▸ hmem)
    exact ((d1.hasDerivAt.const_mul a).add (d2.hasDerivAt.const_mul θ)).deriv
  have hx_deq := comb_diff_ae hz₁.hx_ac hz₂.hx_ac
  have hK_deq := comb_diff_ae hz₁.hK_ac hz₂.hK_ac
  have hE_deq := comb_diff_ae hz₁.hE_ac hz₂.hE_ac
  have hdrag := convexOn_dragPower p
  have hkin := convexOn_kineticEnergy p
  refine
    { hx_ac := comb_ac hz₁.hx_ac hz₂.hx_ac
      hv_ac := comb_ac hz₁.hv_ac hz₂.hv_ac
      hK_ac := comb_ac hz₁.hK_ac hz₂.hK_ac
      hE_ac := comb_ac hz₁.hE_ac hz₂.hE_ac
      hx_init := by simp only [convexCombRelaxed_x]; rw [hz₁.hx_init, hz₂.hx_init]; ring
      hK_init := by simp only [convexCombRelaxed_K]; rw [hz₁.hK_init, hz₂.hK_init]; ring
      hE_init := by simp only [convexCombRelaxed_E]; rw [hz₁.hE_init, hz₂.hE_init]; ring
      hx_end := by
        simp only [convexCombRelaxed_x]
        nlinarith [hz₁.hx_end, hz₂.hx_end]
      hx_dyn := by
        filter_upwards [hx_deq, hz₁.hx_dyn, hz₂.hx_dyn] with t hd h1 h2
        simp only [convexCombRelaxed_x, convexCombRelaxed_v] at hd ⊢
        rw [hd, h1, h2]
      hv_min := fun t ht ↦ by
        simp only [convexCombRelaxed_v]
        nlinarith [hz₁.hv_min t ht, hz₂.hv_min t ht]
      hK_max := fun t ht ↦ by
        simp only [convexCombRelaxed_K]
        nlinarith [hz₁.hK_max t ht, hz₂.hK_max t ht]
      hK_accel := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ha_nonneg, hK_deq, hz₁.hK_accel,
          hz₂.hK_accel] with t ht ha_t hd h1 h2
        simp only [convexCombRelaxed_K] at hd ⊢
        rw [hd]
        have hconc := concaveOn_accelKineticBound p ha_t
        have hK1_nn : z₁.K t ∈ Ici 0 := hz₁.K_nonneg ht
        have hK2_nn : z₂.K t ∈ Ici 0 := hz₂.K_nonneg ht
        have hcomb := hconc.2 hK1_nn hK2_nn ha0 hθ0 haθ
        simp only [smul_eq_mul] at hcomb
        calc a * deriv z₁.K t + θ * deriv z₂.K t
            ≤ a * (Real.sqrt (2 * p.m * z₁.K t) * p.aMax t) +
                θ * (Real.sqrt (2 * p.m * z₂.K t) * p.aMax t) := by
              exact add_le_add (mul_le_mul_of_nonneg_left h1 ha0)
                (mul_le_mul_of_nonneg_left h2 hθ0)
          _ ≤ Real.sqrt (2 * p.m * (a * z₁.K t + θ * z₂.K t)) * p.aMax t := hcomb
      hK_rel := fun t ht ↦ by
        simp only [convexCombRelaxed_v, convexCombRelaxed_K]
        have hcomb := hkin.2 (mem_univ (z₁.v t)) (mem_univ (z₂.v t)) ha0 hθ0 haθ
        simp only [smul_eq_mul] at hcomb
        calc p.kineticEnergyVel (a * z₁.v t + θ * z₂.v t)
            ≤ a * p.kineticEnergyVel (z₁.v t) + θ * p.kineticEnergyVel (z₂.v t) := hcomb
          _ ≤ a * z₁.K t + θ * z₂.K t :=
              add_le_add (mul_le_mul_of_nonneg_left (hz₁.hK_rel t ht) ha0)
                (mul_le_mul_of_nonneg_left (hz₂.hK_rel t ht) hθ0)
      hPDrv_bounds := by
        filter_upwards [hz₁.hPDrv_bounds, hz₂.hPDrv_bounds] with t h1 h2
        simp only [convexCombRelaxed_PDrv]
        exact (convex_Icc p.PMin p.PMax) h1 h2 ha0 hθ0 haθ
      hK_dyn := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hK_deq, hz₁.hK_dyn, hz₂.hK_dyn] with
          t ht hd h1 h2
        simp only [convexCombRelaxed_K, convexCombRelaxed_PDrv] at hd ⊢
        rw [hd]
        have hdrag_le := hdrag.2 (hz₁.K_nonneg ht) (hz₂.K_nonneg ht) ha0 hθ0 haθ
        simp only [smul_eq_mul] at hdrag_le
        have hrr_eq : p.rrPowerEnergy (a * z₁.K t + θ * z₂.K t) =
            a * p.rrPowerEnergy (z₁.K t) + θ * p.rrPowerEnergy (z₂.K t) := by
          rw [p.rrPowerEnergy_def, p.rrPowerEnergy_def, p.rrPowerEnergy_def]
          ring
        nlinarith [mul_le_mul_of_nonneg_left h1 ha0, mul_le_mul_of_nonneg_left h2 hθ0]
      hE_dyn := by
        filter_upwards [hE_deq, hz₁.hE_dyn, hz₂.hE_dyn, hz₁.hPDrv_bounds, hz₂.hPDrv_bounds] with
          t hd h1 h2 hp1 hp2
        simp only [convexCombRelaxed_E, convexCombRelaxed_PDrv] at hd ⊢
        rw [hd]
        have hf := p.hfEng_convex.2 hp1 hp2 ha0 hθ0 haθ
        simp only [smul_eq_mul] at hf
        nlinarith [mul_le_mul_of_nonneg_left h1 ha0, mul_le_mul_of_nonneg_left h2 hθ0]
      hE_bounds := fun t ht ↦ by
        simp only [convexCombRelaxed_E]
        exact ⟨by nlinarith [(hz₁.hE_bounds t ht).1, (hz₂.hE_bounds t ht).1],
          by nlinarith [(hz₁.hE_bounds t ht).2, (hz₂.hE_bounds t ht).2]⟩
      hEdot_bounds := by
        filter_upwards [hE_deq, hz₁.hEdot_bounds, hz₂.hEdot_bounds] with t hd h1 h2
        simp only [convexCombRelaxed_E] at hd ⊢
        rw [hd]
        have hneg : -(a * deriv z₁.E t + θ * deriv z₂.E t) =
            a * (-deriv z₁.E t) + θ * (-deriv z₂.E t) := by ring
        rw [hneg]
        exact (convex_Icc (p.fEng p.PMin) (p.fEng p.PMax)) h1 h2 ha0 hθ0 haθ }

/-! ### 4. Nonconvexity of `(10)` and sharpness of `0 ≤ aMax` -/

/-- Explicit nonconvexity witness for the unrelaxed problem `(10)` (paper Abstract and
Section 3.1): two feasible trajectories `z₁` (`v₁ ≡ 0`) and `z₂` (`v₂ t = t`) on `[0, 1]` with
`m = 2`, `EInit = 100`, `EMin = 0`, `fEng = id` have midpoint `vMid 1 = 1 / 2` and
`KMid 1 = 1 / 2`, violating `K_t = (1 / 2) m v_t^2 = 1 / 4`. -/
theorem exists_nonconvex_isFeasible :
    ∃ (p : VehicleParams) (z₁ z₂ : Trajectory),
      IsFeasible p z₁ ∧ IsFeasible p z₂ ∧
        ∀ zMid : Trajectory,
          (∀ t ∈ Icc 0 p.T, zMid.v t = (1 / 2) * z₁.v t + (1 / 2) * z₂.v t ∧
            zMid.K t = (1 / 2) * z₁.K t + (1 / 2) * z₂.K t) →
          ¬ IsFeasible p zMid := by
  let z₁ : Trajectory :=
    { x := fun _ ↦ 0
      v := fun _ ↦ 0
      K := fun _ ↦ 0
      PDrv := fun _ ↦ 0
      PBrk := fun _ ↦ 0
      E := fun _ ↦ 100 }
  let z₂ : Trajectory :=
    { x := fun t ↦ (1 / 2) * t ^ 2
      v := fun t ↦ t
      K := fun t ↦ t ^ 2
      PDrv := fun t ↦ 2 * t + (1 / 2) * t ^ 3 + t ^ 2
      PBrk := fun _ ↦ 0
      E := fun t ↦ 100 - (t ^ 2 + (1 / 8) * t ^ 4 + (1 / 3) * t ^ 3) }
  let p0 : VehicleParams :=
    { T := 1
      xInit := 0
      vInit := 0
      EInit := 100
      xEnd := 0
      m := 2
      rho := 1
      A := 1
      CD := 1
      Crr := 1
      EMin := 0
      EMax := 100
      PMin := 0
      PMax := 30
      vMin := fun _ ↦ 0
      vMax := fun _ ↦ 5
      aMax := fun _ ↦ 1
      fEng := id
      hT := zero_le_one
      hm := two_pos
      hrho := one_pos
      hA := one_pos
      hCD := one_pos
      hCrr := one_pos
      hvMin_nonneg := fun _ _ ↦ le_rfl
      hvMax_nonneg := fun _ _ ↦ by norm_num
      hvInit_nonneg := le_rfl
      hP_le := by norm_num
      hfEng_cont := continuous_id.continuousOn
      hfEng_strictMono := fun _ _ _ _ h ↦ h
      hfEng_convex := convexOn_id (convex_Icc _ _)
      haMax_int := intervalIntegrable_const }
  have hz₁ : IsFeasible p0 z₁ :=
    { hx_ac := (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
      hv_ac := (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
      hK_ac := (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
      hE_ac := (LipschitzWith.const 100).lipschitzOnWith.absolutelyContinuousOnInterval
      hx_init := rfl
      hv_init := rfl
      hE_init := rfl
      hx_end := le_rfl
      hx_dyn := Eventually.of_forall fun _ ↦ by simp [z₁]
      hv_bounds := fun _ _ ↦ ⟨le_rfl, by norm_num [p0, z₁]⟩
      hv_accel := Eventually.of_forall fun _ ↦ by simp [p0, z₁]
      hK_def := fun _ _ ↦ by simp [p0, z₁]
      hPDrv_bounds := Eventually.of_forall fun _ ↦ ⟨le_rfl, by norm_num [p0]⟩
      hPBrk_nonneg := Eventually.of_forall fun _ ↦ le_rfl
      hK_dyn := Eventually.of_forall fun _ ↦ by simp [p0, z₁]
      hE_dyn := Eventually.of_forall fun _ ↦ by simp [p0, z₁]
      hE_bounds := fun _ _ ↦ ⟨by norm_num [p0, z₁], by norm_num [p0, z₁]⟩ }
  have hz₂ : IsFeasible p0 z₂ :=
    { hx_ac :=
        (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn.absolutelyContinuousOnInterval
      hv_ac := contDiff_id.contDiffOn.absolutelyContinuousOnInterval
      hK_ac := (contDiff_id.pow 2).contDiffOn.absolutelyContinuousOnInterval
      hE_ac := by
        have hpol : ContDiff ℝ 1 z₂.E := by
          dsimp [z₂]
          fun_prop
        exact hpol.contDiffOn.absolutelyContinuousOnInterval
      hx_init := by norm_num [z₂, p0]
      hv_init := rfl
      hE_init := by norm_num [z₂, p0]
      hx_end := by norm_num [z₂, p0]
      hx_dyn := Eventually.of_forall fun t ↦ by
        have hd : HasDerivAt z₂.x (z₂.v t) t := by
          have h := ((hasDerivAt_pow 2 t).const_mul ((1 : ℝ) / 2))
          exact h.congr_deriv (by ring)
        exact hd.deriv
      hv_bounds := fun t ht ↦ ⟨ht.1, ht.2.trans (by norm_num [p0])⟩
      hv_accel := Eventually.of_forall fun t ↦ by
        have hd : HasDerivAt z₂.v 1 t := hasDerivAt_id t
        simp [hd.deriv, p0]
      hK_def := fun t _ ↦ by simp [p0, z₂]
      hPDrv_bounds := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        refine ⟨by dsimp [z₂]; nlinarith [ht.1], by dsimp [z₂, p0]; nlinarith [ht.1, ht.2]⟩
      hPBrk_nonneg := Eventually.of_forall fun _ ↦ le_rfl
      hK_dyn := Eventually.of_forall fun t ↦ by
        have hd : HasDerivAt z₂.K (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        rw [hd.deriv, VehicleParams.dragPowerVel_def, VehicleParams.rrPowerVel_def]
        dsimp [p0, z₂]
        ring
      hE_dyn := Eventually.of_forall fun t ↦ by
        have hd : HasDerivAt z₂.E (-z₂.PDrv t) t := by
          have h1 := hasDerivAt_pow 2 t
          have h2 := (hasDerivAt_pow 4 t).const_mul ((1 : ℝ) / 8)
          have h3 := (hasDerivAt_pow 3 t).const_mul ((1 : ℝ) / 3)
          have hsum := ((h1.add h2).add h3).const_sub (100 : ℝ)
          exact hsum.congr_deriv (by dsimp [z₂]; ring)
        exact hd.deriv
      hE_bounds := fun t ht ↦ by
        dsimp [p0, z₂]
        have h0 : 0 ≤ t := ht.1
        have h1 : t ≤ 1 := ht.2
        have hsq : t ^ 2 ≤ 1 := by nlinarith
        have hcb : t ^ 3 ≤ 1 := by nlinarith
        have hqt : t ^ 4 ≤ 1 := by nlinarith
        constructor <;> nlinarith [sq_nonneg t] }
  refine ⟨p0, z₁, z₂, hz₁, hz₂, fun zMid hmid hfeas ↦ ?_⟩
  obtain ⟨hv1, hK1⟩ := hmid 1 (right_mem_Icc.mpr p0.hT)
  have hdef := hfeas.hK_def 1 (right_mem_Icc.mpr p0.hT)
  rw [VehicleParams.kineticEnergyVel_def] at hdef
  dsimp [p0, z₁, z₂] at hdef hv1 hK1
  rw [hv1, hK1] at hdef
  norm_num at hdef

/-- Sharpness of the nonnegativity hypothesis `0 ≤ p.aMax t` in `convex_isRelaxedFeasible`:
when `p.aMax t < 0` on `[0, T]` (`aMax ≡ -1` on `[0, 1]`), the relaxed feasible set of `(14)` is
not convex. Specifically, `z₁` (`x₁(t) = t - t^2/2`, `v₁(t) = 1 - t`, `K₁(t) = (1 - t)^2`) and
`z₂` (`x₂ ≡ 0`, `v₂ ≡ 0`, `K₂(t) = (max 0 (1 - 2 t))^2`) are both `IsRelaxedFeasible`, yet their
midpoint `zMid = convexCombRelaxed (1 / 2) z₁ z₂` violates `deriv K t ≤ √(2 m K t) * aMax t`
strictly on `(1 / 2, 1)`, where `deriv zMid.K t = -1 + t > -√2 * (1 - t)`. -/
theorem nonconvex_isRelaxedFeasible_of_neg_aMax :
    ∃ (p : VehicleParams) (z₁ z₂ : RelaxedTrajectory),
      (∀ t ∈ Icc 0 p.T, p.aMax t < 0) ∧
        IsRelaxedFeasible p z₁ ∧ IsRelaxedFeasible p z₂ ∧
        ¬ IsRelaxedFeasible p (convexCombRelaxed (1 / 2) z₁ z₂) := by
  let p : VehicleParams :=
    { T := 1
      xInit := 0
      vInit := 1
      EInit := 100
      xEnd := 0
      m := 2
      rho := 1
      A := 1
      CD := 1
      Crr := 1
      EMin := 0
      EMax := 100
      PMin := 0
      PMax := 100
      vMin := fun _ ↦ 0
      vMax := fun _ ↦ 10
      aMax := fun _ ↦ -1
      fEng := id
      hT := zero_le_one
      hm := two_pos
      hrho := one_pos
      hA := one_pos
      hCD := one_pos
      hCrr := one_pos
      hvMin_nonneg := fun _ _ ↦ le_rfl
      hvMax_nonneg := fun _ _ ↦ by norm_num
      hvInit_nonneg := zero_le_one
      hP_le := by norm_num
      hfEng_cont := continuous_id.continuousOn
      hfEng_strictMono := fun _ _ _ _ h ↦ h
      hfEng_convex := convexOn_id (convex_Icc _ _)
      haMax_int := intervalIntegrable_const }
  let z₁ : RelaxedTrajectory :=
    { x := fun t ↦ t - t ^ 2 / 2
      v := fun t ↦ 1 - t
      K := fun t ↦ (1 - t) ^ 2
      PDrv := fun _ ↦ 100
      E := fun t ↦ 100 - 100 * t }
  let z₂ : RelaxedTrajectory :=
    { x := fun _ ↦ 0
      v := fun _ ↦ 0
      K := fun t ↦ (max 0 (1 - 2 * t)) ^ 2
      PDrv := fun _ ↦ 100
      E := fun t ↦ 100 - 100 * t }
  have hz₁_ac_x : AbsolutelyContinuousOnInterval z₁.x 0 1 := by
    have hpol : ContDiff ℝ 1 z₁.x := by dsimp [z₁]; fun_prop
    exact hpol.contDiffOn.absolutelyContinuousOnInterval
  have hz₁_ac_v : AbsolutelyContinuousOnInterval z₁.v 0 1 := by
    have hpol : ContDiff ℝ 1 z₁.v := by dsimp [z₁]; fun_prop
    exact hpol.contDiffOn.absolutelyContinuousOnInterval
  have hz₁_ac_K : AbsolutelyContinuousOnInterval z₁.K 0 1 := by
    have hpol : ContDiff ℝ 1 z₁.K := by dsimp [z₁]; fun_prop
    exact hpol.contDiffOn.absolutelyContinuousOnInterval
  have hz₁_ac_E : AbsolutelyContinuousOnInterval z₁.E 0 1 := by
    have hpol : ContDiff ℝ 1 z₁.E := by dsimp [z₁]; fun_prop
    exact hpol.contDiffOn.absolutelyContinuousOnInterval
  have hE_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 100 - 100 * s) (-100) t := fun t ↦ by
    have h := ((hasDerivAt_id' t).const_mul (100 : ℝ)).const_sub (100 : ℝ)
    exact h.congr_deriv (by ring)
  have hz₁ : IsRelaxedFeasible p z₁ :=
    { hx_ac := hz₁_ac_x
      hv_ac := hz₁_ac_v
      hK_ac := hz₁_ac_K
      hE_ac := hz₁_ac_E
      hx_init := by norm_num [z₁, p]
      hK_init := by simp [z₁, p]
      hE_init := by norm_num [z₁, p]
      hx_end := by norm_num [z₁, p]
      hx_dyn := Eventually.of_forall fun t ↦ by
        have hd : HasDerivAt z₁.x (z₁.v t) t := by
          have h1 := hasDerivAt_id' t
          have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
          exact (h1.sub h2).congr_deriv (by dsimp [z₁]; ring)
        exact hd.deriv
      hv_min := fun t ht ↦ by dsimp [p, z₁]; linarith [ht.2]
      hK_max := fun t ht ↦ by
        rw [VehicleParams.kineticEnergyVel_def]
        dsimp [p, z₁]
        have h0 : 0 ≤ 1 - t := by linarith [ht.2]
        have h1 : 1 - t ≤ 1 := by linarith [ht.1]
        nlinarith
      hK_accel := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hd : HasDerivAt z₁.K (-2 * (1 - t)) t := by
          have h := (((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 2)
          exact h.congr_deriv (by ring)
        rw [hd.deriv]
        dsimp [p, z₁]
        have h0 : 0 ≤ 1 - t := by linarith [ht.2]
        have hsq : 2 * 2 * (1 - t) ^ 2 = (2 * (1 - t)) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (by linarith)]
        linarith
      hK_rel := fun t _ ↦ by
        rw [VehicleParams.kineticEnergyVel_def]
        dsimp [p, z₁]
        linarith
      hPDrv_bounds := Eventually.of_forall fun _ ↦ ⟨by norm_num [p], by norm_num [p, z₁]⟩
      hK_dyn := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hd : HasDerivAt z₁.K (-2 * (1 - t)) t := by
          have h := (((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 2)
          exact h.congr_deriv (by ring)
        rw [hd.deriv]
        have hK_nn : 0 ≤ z₁.K t := sq_nonneg _
        have hK_le1 : z₁.K t ≤ 1 := by
          dsimp [z₁]
          have h0 : 0 ≤ 1 - t := by linarith [ht.2]
          have h1 : 1 - t ≤ 1 := by linarith [ht.1]
          nlinarith
        have hdrag_le : p.dragPowerEnergy (z₁.K t) ≤ 1 / 2 := by
          rw [VehicleParams.dragPowerEnergy_def]
          dsimp [p]
          have h2K : 2 * z₁.K t / 2 = z₁.K t := by ring
          rw [h2K]
          have hrp : z₁.K t ^ ((3 : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one hK_nn hK_le1 (by norm_num)
          linarith
        have hrr_le : p.rrPowerEnergy (z₁.K t) ≤ 1 := by
          rw [VehicleParams.rrPowerEnergy_def]
          dsimp [p]
          linarith
        dsimp [p, z₁] at hdrag_le hrr_le ⊢
        linarith [ht.2]
      hE_dyn := Eventually.of_forall fun t ↦ by
        rw [(hE_deriv t).deriv]
        simp [p, z₁]
      hE_bounds := fun t ht ↦ ⟨by dsimp [p, z₁]; linarith [ht.2], by dsimp [p, z₁]; linarith [ht.1]⟩
      hEdot_bounds := Eventually.of_forall fun t ↦ by
        rw [(hE_deriv t).deriv, p.mem_engineRange_iff]
        norm_num [p] }
  have hK₂_left : ∀ t : ℝ, t < 1 / 2 → HasDerivAt z₂.K (-4 * (1 - 2 * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - 2 * s) ^ 2) (-4 * (1 - 2 * t)) t := by
      have h := (((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (1 : ℝ)).pow 2
      exact h.congr_deriv (by ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hlt : s < 1 / 2 := hs
    have hpos : 0 ≤ 1 - 2 * s := by linarith
    simp [z₂, max_eq_right hpos]
  have hK₂_right : ∀ t : ℝ, 1 / 2 < t → HasDerivAt z₂.K 0 t := by
    intro t ht
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hgt : 1 / 2 < s := hs
    have hneg : 1 - 2 * s ≤ 0 := by linarith
    simp [z₂, max_eq_left hneg]
  have hK₂_ac : AbsolutelyContinuousOnInterval z₂.K 0 1 := by
    let dK₂ : ℝ → ℝ := fun t ↦ if t < 1 / 2 then -4 * (1 - 2 * t) else 0
    have hcont : ContinuousOn z₂.K (uIcc 0 1) := by
      have hc : Continuous z₂.K := by dsimp [z₂]; fun_prop
      exact hc.continuousOn
    have hderiv_off : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) \ {(1 / 2 : ℝ)},
        HasDerivAt z₂.K (dK₂ t) t := by
      intro t ⟨_, hne⟩
      rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
      · simp only [dK₂, hlt, ↓reduceIte]
        exact hK₂_left t hlt
      · exact False.elim (hne rfl)
      · have hnlt : ¬ (t < 1 / 2) := not_lt.mpr hgt.le
        simp only [dK₂, hnlt, ↓reduceIte]
        exact hK₂_right t hgt
    have hd_int : IntervalIntegrable dK₂ volume 0 1 := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ -4 * (1 - 2 * t)) volume 0 (1 / 2) := by
        have hc : Continuous (fun t : ℝ ↦ -4 * (1 - 2 * t)) := by fun_prop
        exact hc.intervalIntegrable 0 (1 / 2)
      have h2 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume (1 / 2) 1 :=
        intervalIntegrable_const
      have h1' : IntervalIntegrable dK₂ volume 0 (1 / 2) := by
        refine h1.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [uIoc_of_le (by norm_num)] at ht
        dsimp [dK₂]
        split_ifs <;> linarith [ht.2]
      have h2' : IntervalIntegrable dK₂ volume (1 / 2) 1 := by
        refine h2.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [uIoc_of_le (by norm_num)] at ht
        dsimp [dK₂]
        split_ifs <;> linarith [ht.1]
      exact h1'.trans h2'
    exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (countable_singleton (1 / 2 : ℝ)) hderiv_off hd_int
  have hae_ne_half : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ≠ 1 / 2 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton (1 / 2 : ℝ))
    simp only [Set.mem_ofPred_eq, not_imp, not_not] at ht
    exact ht.2
  have hz₂ : IsRelaxedFeasible p z₂ :=
    { hx_ac := (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
      hv_ac := (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
      hK_ac := hK₂_ac
      hE_ac := hz₁_ac_E
      hx_init := rfl
      hK_init := by simp [z₂, p]
      hE_init := by norm_num [z₂, p]
      hx_end := le_rfl
      hx_dyn := Eventually.of_forall fun _ ↦ by simp [z₂]
      hv_min := fun _ _ ↦ le_rfl
      hK_max := fun t ht ↦ by
        rw [VehicleParams.kineticEnergyVel_def]
        dsimp [p, z₂]
        have hm0 : 0 ≤ max 0 (1 - 2 * t) := le_max_left _ _
        have hm1 : max 0 (1 - 2 * t) ≤ 1 := max_le zero_le_one (by linarith [ht.1])
        nlinarith
      hK_accel := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne_half] with t _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [(hK₂_left t hlt).deriv]
          dsimp [p, z₂]
          have hpos : 0 ≤ 1 - 2 * t := by linarith
          rw [max_eq_right hpos]
          have hsq : 2 * 2 * (1 - 2 * t) ^ 2 = (2 * (1 - 2 * t)) ^ 2 := by ring
          rw [hsq, Real.sqrt_sq (by linarith)]
          linarith
        · rw [(hK₂_right t hgt).deriv]
          dsimp [p, z₂]
          have hneg : 1 - 2 * t ≤ 0 := by linarith
          rw [max_eq_left hneg]
          simp
      hK_rel := fun t _ ↦ by
        rw [VehicleParams.kineticEnergyVel_def]
        dsimp [p, z₂]
        simp
      hPDrv_bounds := Eventually.of_forall fun _ ↦ ⟨by norm_num [p], by norm_num [p, z₂]⟩
      hK_dyn := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne_half] with t ht hne
        have hderiv_le : deriv z₂.K t ≤ 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [(hK₂_left t hlt).deriv]
            linarith [ht.1]
          · rw [(hK₂_right t hgt).deriv]
        have hK_nn : 0 ≤ z₂.K t := sq_nonneg _
        have hK_le1 : z₂.K t ≤ 1 := by
          dsimp [z₂]
          have hm0 : 0 ≤ max 0 (1 - 2 * t) := le_max_left _ _
          have hm1 : max 0 (1 - 2 * t) ≤ 1 := max_le zero_le_one (by linarith [ht.1])
          nlinarith
        have hdrag_le : p.dragPowerEnergy (z₂.K t) ≤ 1 / 2 := by
          rw [VehicleParams.dragPowerEnergy_def]
          dsimp [p]
          have h2K : 2 * z₂.K t / 2 = z₂.K t := by ring
          rw [h2K]
          have hrp : z₂.K t ^ ((3 : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one hK_nn hK_le1 (by norm_num)
          linarith
        have hrr_le : p.rrPowerEnergy (z₂.K t) ≤ 1 := by
          rw [VehicleParams.rrPowerEnergy_def]
          dsimp [p]
          linarith
        dsimp [p, z₂] at hdrag_le hrr_le ⊢
        linarith
      hE_dyn := Eventually.of_forall fun t ↦ by
        rw [(hE_deriv t).deriv]
        simp [p, z₂]
      hE_bounds := fun t ht ↦ ⟨by dsimp [p, z₂]; linarith [ht.2], by dsimp [p, z₂]; linarith [ht.1]⟩
      hEdot_bounds := Eventually.of_forall fun t ↦ by
        rw [(hE_deriv t).deriv, p.mem_engineRange_iff]
        norm_num [p] }
  refine ⟨p, z₁, z₂, fun _ _ ↦ by norm_num [p], hz₁, hz₂, fun hfeas ↦ ?_⟩
  let zMid := convexCombRelaxed (1 / 2) z₁ z₂
  have h_strict : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      Real.sqrt (2 * p.m * zMid.K t) * p.aMax t < deriv zMid.K t := by
    intro t ht
    have hev : zMid.K =ᶠ[nhds t] fun s : ℝ ↦ (1 / 2) * (1 - s) ^ 2 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hneg : 1 - 2 * s ≤ 0 := by linarith [hs.1]
      simp only [zMid, convexCombRelaxed_K, z₁, z₂, max_eq_left hneg]
      ring
    have hd_quad : HasDerivAt (fun s : ℝ ↦ (1 / 2) * (1 - s) ^ 2) (-1 + t) t := by
      have h := (((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 2).const_mul ((1 : ℝ) / 2)
      exact h.congr_deriv (by ring)
    have hderiv_mid : deriv zMid.K t = -1 + t := (hd_quad.congr_of_eventuallyEq hev).deriv
    have hK_mid : zMid.K t = (1 / 2) * (1 - t) ^ 2 := hev.eq_of_nhds
    rw [hderiv_mid, hK_mid]
    dsimp [p]
    have hprod : 2 * 2 * ((1 / 2) * (1 - t) ^ 2) = 2 * (1 - t) ^ 2 := by ring
    rw [hprod, Real.sqrt_mul zero_le_two, Real.sqrt_sq (by linarith [ht.2])]
    have h12 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hpos : 0 < 1 - t := by linarith [ht.2]
    nlinarith
  have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
  have hae_ioo : ∀ᵐ t ∂volume.restrict (Ioo (1 / 2 : ℝ) 1),
      deriv zMid.K t ≤ Real.sqrt (2 * p.m * zMid.K t) * p.aMax t :=
    ae_restrict_of_ae_restrict_of_subset hsub hfeas.hK_accel
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioo (1 / 2 : ℝ) 1), False := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ioo] with t ht hle
    exact (h_strict t ht).not_ge hle
  have hzero : volume (Ioo (1 / 2 : ℝ) 1) = 0 := by
    simpa using ae_iff.mp hfalse
  rw [Real.volume_Ioo] at hzero
  norm_num at hzero

end Papers.arxiv_2306_06419
