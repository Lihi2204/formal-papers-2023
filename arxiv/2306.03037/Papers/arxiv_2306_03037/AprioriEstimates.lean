module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, Onur Baysal, Alexandre
   Kawano, "Reconstruction of shear force in Atomic Force Microscopy from measured displacement
   of the cone-shaped cantilever tip", arXiv:2306.03037 (v1), https://arxiv.org/abs/2306.03037.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Papers.arxiv_2306_03037.WeakSolution

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integral Inequality and Grönwall–Bellman Bending Estimate

Formalizes the energy integration by parts, the weighted `ε`-energy bound, the main integral
inequality, and the Grönwall–Bellman exponential bending estimate
in Section 3 of Hasanov, Baysal, and Kawano (`arXiv:2306.03037v1`).

## Main declarations

* `Papers.arxiv_2306_03037.WeakBeamSolution.boundary_power_le`: boundary integration by parts
  and weighted `ε`-inequality (Section 3, lines 238–241).
* `Papers.arxiv_2306_03037.WeakBeamSolution.energy_eps_bound`: weighted `ε`-energy bound
  for any `ε > 0` (Section 3, lines 253–257).
* `Papers.arxiv_2306_03037.WeakBeamSolution.main_integral_inequality`: main integral
  inequality.
* `Papers.arxiv_2306_03037.WeakBeamSolution.gronwall_bending_bound`: Grönwall–Bellman
  exponential bending bound.

## Source correspondence

* `AH-OB-AK-AFM2023.tex` (`arXiv:2306.03037v1`, Section 3):
  * Lines 238–241: `boundary_power_le`.
  * Lines 253–257: `energy_eps_bound`.
  * Equation `\label{14}`: `main_integral_inequality`.
  * Equation `\label{15}`: `gronwall_bending_bound`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_03037

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Real Topology

/-! ### 1. Integration by Parts and Weighted `ε`-Energy Inequality -/

section EnergyInequality

private lemma two_mul_le_eps_sq {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    2 * (a * b) ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := by
  have h : 0 ≤ (Real.sqrt ε * a - (Real.sqrt ε)⁻¹ * b) ^ 2 := sq_nonneg _
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hinv : (Real.sqrt ε)⁻¹ ^ 2 = ε⁻¹ := by rw [inv_pow, hsq]
  have hprod : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hε)
  have hexp : (Real.sqrt ε * a - (Real.sqrt ε)⁻¹ * b) ^ 2 =
      Real.sqrt ε ^ 2 * a ^ 2 - 2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (a * b) +
        (Real.sqrt ε)⁻¹ ^ 2 * b ^ 2 := by ring
  rw [hsq, hinv, hprod] at hexp
  linarith

private lemma integrableOn_lp_sq_interval {a b : ℝ}
    (f : MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun x ↦ f x ^ 2) (Ioo a b) volume := by
  have h : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma intervalIntegrable_deriv_sq_sub {T : ℝ} {hT : 0 < T} (g : H1ZeroTime T hT)
    (t : Icc 0 T) :
    IntervalIntegrable (fun τ : ℝ ↦ g.deriv τ ^ 2) volume 0 t.1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1]
  exact (integrableOn_lp_sq_interval g.deriv).mono_set (Ioo_subset_Ioo_right t.2.2)

private lemma intervalIntegrable_eval_sq_sub {T : ℝ} {hT : 0 < T} (w : H1ZeroTime T hT)
    (s : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ w.eval (projIcc 0 T hT.le τ) ^ 2) volume 0 s :=
  (((TauCeti.W1p.intervalRepresentativeL (p := 2) hT (w : H1Time T)).continuous.comp
    continuous_projIcc).pow 2).intervalIntegrable 0 s

private lemma h1ZeroTime_ibp_sub {T : ℝ} {hT : 0 < T} (g w : H1ZeroTime T hT) (t : Icc 0 T) :
    ∫ τ in (0 : ℝ)..t.1, g.eval (projIcc 0 T hT.le τ) * w.deriv τ =
      g.eval t * w.eval t - ∫ τ in (0 : ℝ)..t.1, g.deriv τ * w.eval (projIcc 0 T hT.le τ) := by
  have ht_uIcc : t.1 ∈ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le hT.le]
    exact t.2
  have hg_ac : AbsolutelyContinuousOnInterval
      (fun τ ↦ g.eval (projIcc 0 T hT.le τ)) 0 t.1 :=
    ((TauCeti.absolutelyContinuousOnInterval_iff_and ht_uIcc).1
      (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL (p := 2) hT
        (g : H1Time T))).1
  have hw_ac : AbsolutelyContinuousOnInterval
      (fun τ ↦ w.eval (projIcc 0 T hT.le τ)) 0 t.1 :=
    ((TauCeti.absolutelyContinuousOnInterval_iff_and ht_uIcc).1
      (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL (p := 2) hT
        (w : H1Time T))).1
  have hg_der : ∀ᵐ τ, τ ∈ uIoc (0 : ℝ) t.1 →
      HasDerivAt (fun s ↦ g.eval (projIcc 0 T hT.le s)) (g.deriv τ) τ := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL (p := 2) hT (g : H1Time T)]
      with τ hτ hmem
    apply hτ
    rw [uIoc_of_le hT.le]
    rw [uIoc_of_le t.2.1] at hmem
    exact Ioc_subset_Ioc_right t.2.2 hmem
  have hw_der : ∀ᵐ τ, τ ∈ uIoc (0 : ℝ) t.1 →
      HasDerivAt (fun s ↦ w.eval (projIcc 0 T hT.le s)) (w.deriv τ) τ := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL (p := 2) hT (w : H1Time T)]
      with τ hτ hmem
    apply hτ
    rw [uIoc_of_le hT.le]
    rw [uIoc_of_le t.2.1] at hmem
    exact Ioc_subset_Ioc_right t.2.2 hmem
  have hibp := hg_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hw_ac hg_der hw_der
  simp only [projIcc_of_mem hT.le t.2, projIcc_of_mem hT.le (left_mem_Icc.2 hT.le),
    g.eval_zero, w.eval_zero, zero_mul, sub_zero] at hibp
  exact hibp

/-- Boundary integration-by-parts and `ε`-inequality (Section 3, lines 238–241):
for any `ε > 0` and `t ∈ [0, T]`,
`2 ∫_0^t (C_θ g(τ)) u_{xτ}(ℓ, τ) dτ + 2 ∫_0^t g(τ) u_τ(ℓ, τ) dτ ≤
 ε (u_x²(ℓ, t) + u²(ℓ, t) + ∫_0^t u_x²(ℓ, τ) dτ + ∫_0^t u²(ℓ, τ) dτ) +
 ε⁻¹ (1 + C_θ²) (g²(t) + ∫_0^t (g'(τ))² dτ)`. -/
theorem WeakBeamSolution.boundary_power_le {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T)
    {ε : ℝ} (hε : 0 < ε) :
    2 * (∫ τ in (0 : ℝ)..t.1,
        (beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) * u.tipSlope.deriv τ) +
      2 * (∫ τ in (0 : ℝ)..t.1,
        g.eval (projIcc 0 beam.T beam.hT.le τ) * u.tipDisp.deriv τ) ≤
    ε * (u.tipSlope.eval t ^ 2 + u.tipDisp.eval t ^ 2 +
        (∫ τ in (0 : ℝ)..t.1, u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2) +
        (∫ τ in (0 : ℝ)..t.1, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2)) +
      ε⁻¹ * (1 + beam.tipMomentCoeffSq) *
        (g.eval t ^ 2 + ∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2) := by
  have hibp_disp := h1ZeroTime_ibp_sub g u.tipDisp t
  have hibp_slope := h1ZeroTime_ibp_sub g u.tipSlope t
  have hslope_eq : ∫ τ in (0 : ℝ)..t.1,
      (beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) * u.tipSlope.deriv τ =
      beam.tipMomentCoeff * (g.eval t * u.tipSlope.eval t) -
        ∫ τ in (0 : ℝ)..t.1,
          (beam.tipMomentCoeff * g.deriv τ) *
            u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) := by
    have hfac : (fun τ ↦
        (beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) * u.tipSlope.deriv τ) =
        fun τ ↦ beam.tipMomentCoeff *
          (g.eval (projIcc 0 beam.T beam.hT.le τ) * u.tipSlope.deriv τ) := by
      ext τ
      ring
    have hfac2 : (fun τ ↦
        (beam.tipMomentCoeff * g.deriv τ) *
          u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ)) =
        fun τ ↦ beam.tipMomentCoeff *
          (g.deriv τ * u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ)) := by
      ext τ
      ring
    rw [hfac, intervalIntegral.integral_const_mul, hibp_slope, hfac2,
      intervalIntegral.integral_const_mul]
    ring
  have h1 : 2 * (g.eval t * u.tipDisp.eval t) ≤
      ε * u.tipDisp.eval t ^ 2 + ε⁻¹ * g.eval t ^ 2 := by
    simpa [mul_comm] using two_mul_le_eps_sq hε (u.tipDisp.eval t) (g.eval t)
  have h2 : 2 * (beam.tipMomentCoeff * (g.eval t * u.tipSlope.eval t)) ≤
      ε * u.tipSlope.eval t ^ 2 + ε⁻¹ * beam.tipMomentCoeffSq * g.eval t ^ 2 := by
    have hb := two_mul_le_eps_sq hε (u.tipSlope.eval t) (beam.tipMomentCoeff * g.eval t)
    rw [CantileverBeam.tipMomentCoeffSq_def]
    linarith [show (beam.tipMomentCoeff * g.eval t) ^ 2 =
      beam.tipMomentCoeff ^ 2 * g.eval t ^ 2 by ring,
      show 2 * (u.tipSlope.eval t * (beam.tipMomentCoeff * g.eval t)) =
        2 * (beam.tipMomentCoeff * (g.eval t * u.tipSlope.eval t)) by ring]
  have hint_disp : IntervalIntegrable
      (fun τ ↦ g.deriv τ * u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ)) volume 0 t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1]
    have hcont : ContinuousOn
        (fun τ ↦ u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ)) (Icc 0 beam.T) :=
      ((TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
        (u.tipDisp : H1Time beam.T)).continuous.comp continuous_projIcc).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hm : IntegrableOn (fun τ ↦ g.deriv τ) (Ioo 0 beam.T) volume :=
      (Lp.memLp g.deriv).integrable one_le_two
    have hcont_repr : Continuous fun τ ↦
        u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) :=
      (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
        (u.tipDisp : H1Time beam.T)).continuous.comp continuous_projIcc
    refine ((hm.mono_set (Ioo_subset_Ioo_right t.2.2)).bdd_mul
      (f := fun τ ↦ u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ)) (c := C)
      hcont_repr.aestronglyMeasurable ?_).congr (Eventually.of_forall fun τ ↦ mul_comm _ _)
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_
    exact hC τ ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩
  have hint_slope : IntervalIntegrable
      (fun τ ↦ (beam.tipMomentCoeff * g.deriv τ) *
        u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ)) volume 0 t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1]
    have hcont : ContinuousOn
        (fun τ ↦ u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ)) (Icc 0 beam.T) :=
      ((TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
        (u.tipSlope : H1Time beam.T)).continuous.comp continuous_projIcc).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hm0 : IntegrableOn (fun τ ↦ g.deriv τ) (Ioo 0 beam.T) volume :=
      (Lp.memLp g.deriv).integrable one_le_two
    have hm : IntegrableOn (fun τ ↦ beam.tipMomentCoeff * g.deriv τ) (Ioo 0 t.1) volume :=
      (hm0.mono_set (Ioo_subset_Ioo_right t.2.2)).const_mul beam.tipMomentCoeff
    have hcont_repr : Continuous fun τ ↦
        u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) :=
      (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
        (u.tipSlope : H1Time beam.T)).continuous.comp continuous_projIcc
    refine (hm.bdd_mul
      (f := fun τ ↦ u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ)) (c := C)
      hcont_repr.aestronglyMeasurable ?_).congr (Eventually.of_forall fun τ ↦ mul_comm _ _)
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_
    exact hC τ ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩
  have h3 : -(2 * (∫ τ in (0 : ℝ)..t.1,
      g.deriv τ * u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ))) ≤
      (ε * (∫ τ in (0 : ℝ)..t.1, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2)) +
        (ε⁻¹ * (∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2)) := by
    have hneg : -(2 * (∫ τ in (0 : ℝ)..t.1,
        g.deriv τ * u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ))) =
        ∫ τ in (0 : ℝ)..t.1,
          2 * (u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) * (-g.deriv τ)) := by
      have hfn : (fun τ ↦ 2 * (u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) * (-g.deriv τ))) =
          fun τ ↦ (-2) * (g.deriv τ * u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ)) := by
        ext τ
        ring
      rw [hfn, intervalIntegral.integral_const_mul]
      ring
    rw [hneg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_eval_sq_sub u.tipDisp t.1).const_mul ε)
        ((intervalIntegrable_deriv_sq_sub g t).const_mul ε⁻¹)]
    refine intervalIntegral.integral_mono_on t.2.1
      ((hint_disp.neg.const_mul 2).congr fun τ _ ↦ by simp only [Pi.neg_apply]; ring)
      (((intervalIntegrable_eval_sq_sub u.tipDisp t.1).const_mul ε).add
        ((intervalIntegrable_deriv_sq_sub g t).const_mul ε⁻¹))
      fun τ _ ↦ ?_
    simpa [neg_sq] using
      two_mul_le_eps_sq hε (u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ)) (-g.deriv τ)
  have h4 : -(2 * (∫ τ in (0 : ℝ)..t.1,
      (beam.tipMomentCoeff * g.deriv τ) *
        u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ))) ≤
      (ε * (∫ τ in (0 : ℝ)..t.1, u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2)) +
        (ε⁻¹ * beam.tipMomentCoeffSq * (∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2)) := by
    have hneg : -(2 * (∫ τ in (0 : ℝ)..t.1,
        (beam.tipMomentCoeff * g.deriv τ) *
          u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ))) =
        ∫ τ in (0 : ℝ)..t.1,
          2 * (u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) *
            (-(beam.tipMomentCoeff * g.deriv τ))) := by
      have hfn : (fun τ ↦ 2 * (u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) *
            (-(beam.tipMomentCoeff * g.deriv τ)))) =
          fun τ ↦ (-2) * ((beam.tipMomentCoeff * g.deriv τ) *
            u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ)) := by
        ext τ
        ring
      rw [hfn, intervalIntegral.integral_const_mul]
      ring
    have hfn : (fun τ ↦ ε⁻¹ * (-(beam.tipMomentCoeff * g.deriv τ)) ^ 2) =
        fun τ ↦ (ε⁻¹ * beam.tipMomentCoeffSq) * g.deriv τ ^ 2 := by
      ext τ
      rw [CantileverBeam.tipMomentCoeffSq_def]
      ring
    have hfn_int : IntervalIntegrable
        (fun τ ↦ ε⁻¹ * (-(beam.tipMomentCoeff * g.deriv τ)) ^ 2) volume 0 t.1 := by
      rw [hfn]
      exact (intervalIntegrable_deriv_sq_sub g t).const_mul _
    have hrhs_eq : (ε * (∫ τ in (0 : ℝ)..t.1,
        u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2)) +
        (ε⁻¹ * beam.tipMomentCoeffSq * (∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2)) =
        ∫ τ in (0 : ℝ)..t.1,
          (ε * u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2 +
            ε⁻¹ * (-(beam.tipMomentCoeff * g.deriv τ)) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← hfn,
        ← intervalIntegral.integral_add
          ((intervalIntegrable_eval_sq_sub u.tipSlope t.1).const_mul ε) hfn_int]
    rw [hneg, hrhs_eq]
    refine intervalIntegral.integral_mono_on t.2.1
      ((hint_slope.neg.const_mul 2).congr fun τ _ ↦ by simp only [Pi.neg_apply]; ring)
      (((intervalIntegrable_eval_sq_sub u.tipSlope t.1).const_mul ε).add hfn_int)
      fun τ _ ↦ two_mul_le_eps_sq hε _ _
  rw [hslope_eq, hibp_disp]
  linarith

private lemma lower_bound_mechEnergy {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T) :
    beam.ρ₀ * (∫ x in (0 : ℝ)..beam.ℓ, u.vel t x ^ 2) +
      beam.r₀ * (∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) ≤
    ∫ x in (0 : ℝ)..beam.ℓ,
      (beam.ρA x * u.vel t x ^ 2 + beam.r x * (u.disp t).curvature x ^ 2) := by
  have hint_vel : IntervalIntegrable (fun x : ℝ ↦ u.vel t x ^ 2) volume 0 beam.ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).2
      (integrableOn_lp_sq_interval (u.vel t))
  have hint_curv : IntervalIntegrable (fun x : ℝ ↦ (u.disp t).curvature x ^ 2) volume 0 beam.ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).2
      (integrableOn_lp_sq_interval (u.disp t).curvature)
  have hint_ρA : IntervalIntegrable (fun x : ℝ ↦ beam.ρA x * u.vel t x ^ 2) volume 0 beam.ℓ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
    refine ((integrableOn_lp_sq_interval (u.vel t)).bdd_mul (c := beam.ρ₁) beam.hρA_meas ?_)
    filter_upwards [beam.hρA_bounds] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (beam.hρ₀.le.trans hx.1)]
    exact hx.2
  have hint_r : IntervalIntegrable
      (fun x : ℝ ↦ beam.r x * (u.disp t).curvature x ^ 2) volume 0 beam.ℓ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
    refine ((integrableOn_lp_sq_interval (u.disp t).curvature).bdd_mul (c := beam.r₁)
      beam.hr_meas ?_)
    filter_upwards [beam.hr_bounds] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (beam.hr₀.le.trans hx.1)]
    exact hx.2
  rw [intervalIntegral.integral_add hint_ρA hint_r, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have h1 : ∫ x in (0 : ℝ)..beam.ℓ, beam.ρ₀ * u.vel t x ^ 2 ≤
      ∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * u.vel t x ^ 2 := by
    rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).1 (hint_vel.const_mul beam.ρ₀))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).1 hint_ρA) ?_
    filter_upwards [beam.hρA_bounds] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
  have h2 : ∫ x in (0 : ℝ)..beam.ℓ, beam.r₀ * (u.disp t).curvature x ^ 2 ≤
      ∫ x in (0 : ℝ)..beam.ℓ, beam.r x * (u.disp t).curvature x ^ 2 := by
    rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).1 (hint_curv.const_mul beam.r₀))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).1 hint_r) ?_
    filter_upwards [beam.hr_bounds] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
  linarith

/-- Weighted `ε`-energy inequality (Section 3, lines 253–257) for any `ε > 0`. -/
theorem WeakBeamSolution.energy_eps_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T)
    {ε : ℝ} (hε : 0 < ε) :
    beam.ρ₀ * (∫ x in (0 : ℝ)..beam.ℓ, u.vel t x ^ 2) +
      (beam.r₀ - beam.effectiveLength * ε) *
        (∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) +
      2 * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.μ x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2) +
      2 * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le τ) x ^ 2) ≤
    (beam.effectiveLength * ε) * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) +
      ((1 + beam.T) / ε) * (1 + beam.tipMomentCoeffSq) *
        (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) := by
  have heid := u.energy_identity t
  have hmech := lower_bound_mechEnergy u t
  have hbd := u.boundary_power_le t hε
  have htip_t : u.tipSlope.eval t ^ 2 + u.tipDisp.eval t ^ 2 ≤
      beam.effectiveLength * ∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2 := by
    rw [u.tipSlope_eq t, u.tipDisp_eq t]
    have hcomb := (u.disp t).tipDisp_sq_add_tipSlope_sq_le
    rw [CantileverBeam.effectiveLength_def]
    linarith
  have htip_int :
      (∫ τ in (0 : ℝ)..t.1, u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2) +
        (∫ τ in (0 : ℝ)..t.1, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2) ≤
      beam.effectiveLength * ∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2 := by
    have hint_bend : IntervalIntegrable
        (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) volume 0 t.1 :=
      (u.continuous_bendingEnergy.comp continuous_projIcc).intervalIntegrable 0 t.1
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_eval_sq_sub u.tipSlope t.1)
      (intervalIntegrable_eval_sq_sub u.tipDisp t.1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on t.2.1
      ((intervalIntegrable_eval_sq_sub u.tipSlope t.1).add
        (intervalIntegrable_eval_sq_sub u.tipDisp t.1))
      (hint_bend.const_mul beam.effectiveLength)
      fun τ _ ↦ ?_
    let s : Icc 0 beam.T := projIcc 0 beam.T beam.hT.le τ
    change u.tipSlope.eval s ^ 2 + u.tipDisp.eval s ^ 2 ≤ _
    rw [u.tipSlope_eq s, u.tipDisp_eq s]
    have hcomb := (u.disp s).tipDisp_sq_add_tipSlope_sq_le
    rw [CantileverBeam.effectiveLength_def]
    linarith
  have hg_t : g.eval t ^ 2 ≤ beam.T * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := g.eval_sq_le t
  have hg_int : ∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2 ≤ ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le beam.hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set (integrableOn_lp_sq_interval g.deriv)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hmem ↦ Ioo_subset_Ioo_right t.2.2 hmem)
  have hθ_nn : 0 ≤ 1 + beam.tipMomentCoeffSq := by
    have := beam.tipMomentCoeffSq_nonneg
    linarith
  have hg_sum : ε⁻¹ * (1 + beam.tipMomentCoeffSq) *
      (g.eval t ^ 2 + ∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2) ≤
      ((1 + beam.T) / ε) * (1 + beam.tipMomentCoeffSq) *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
    have h1 : g.eval t ^ 2 + ∫ τ in (0 : ℝ)..t.1, g.deriv τ ^ 2 ≤
        (1 + beam.T) * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.2 hε.le) hθ_nn)
    have hrw : ε⁻¹ * (1 + beam.tipMomentCoeffSq) *
        ((1 + beam.T) * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) =
        ((1 + beam.T) / ε) * (1 + beam.tipMomentCoeffSq) *
          ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
      rw [div_eq_inv_mul]
      ring
    linarith
  have h_eps_pos : 0 ≤ ε := hε.le
  have h_eps_step : ε * (u.tipSlope.eval t ^ 2 + u.tipDisp.eval t ^ 2 +
      (∫ τ in (0 : ℝ)..t.1, u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2) +
      (∫ τ in (0 : ℝ)..t.1, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2)) ≤
      (beam.effectiveLength * ε) * (∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) +
      (beam.effectiveLength * ε) * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) := by
    calc
      ε * (u.tipSlope.eval t ^ 2 + u.tipDisp.eval t ^ 2 +
          (∫ τ in (0 : ℝ)..t.1, u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2) +
          (∫ τ in (0 : ℝ)..t.1, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2)) =
        ε * (u.tipSlope.eval t ^ 2 + u.tipDisp.eval t ^ 2) +
          ε * ((∫ τ in (0 : ℝ)..t.1, u.tipSlope.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2) +
            (∫ τ in (0 : ℝ)..t.1, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) ^ 2)) := by
        ring
      _ ≤ ε * (beam.effectiveLength * ∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) +
          ε * (beam.effectiveLength * ∫ τ in (0 : ℝ)..t.1,
            ∫ x in (0 : ℝ)..beam.ℓ,
              (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) := by
        gcongr
      _ = (beam.effectiveLength * ε) *
            (∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) +
          (beam.effectiveLength * ε) * (∫ τ in (0 : ℝ)..t.1,
            ∫ x in (0 : ℝ)..beam.ℓ,
              (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) := by
        ring
  have h_split : (beam.r₀ - beam.effectiveLength * ε) *
      (∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) =
      beam.r₀ * (∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) -
        (beam.effectiveLength * ε) *
          (∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) :=
    sub_mul _ _ _
  linarith [h_split]

/-- Main integral inequality (`\label{14}`, Section 3, lines 260–264), obtained by setting
`ε = r_0 / (2 ℓ̂)`. -/
theorem WeakBeamSolution.main_integral_inequality {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T) :
    beam.ρ₀ * (∫ x in (0 : ℝ)..beam.ℓ, u.vel t x ^ 2) +
      (beam.r₀ / 2) * (∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2) +
      2 * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.μ x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2) +
      2 * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le τ) x ^ 2) ≤
    (beam.r₀ / 2) * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) +
      (beam.r₀ / 2) * beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
        (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) := by
  have hℓ_eff := beam.effectiveLength_pos
  have hr₀ := beam.hr₀
  have hε : 0 < beam.r₀ / (2 * beam.effectiveLength) := by positivity
  have hbound := u.energy_eps_bound t hε
  have h1 : beam.effectiveLength * (beam.r₀ / (2 * beam.effectiveLength)) = beam.r₀ / 2 := by
    field_simp
  have h2 : beam.r₀ - beam.effectiveLength * (beam.r₀ / (2 * beam.effectiveLength)) =
      beam.r₀ / 2 := by
    rw [h1]
    ring
  have h3 : (1 + beam.T) / (beam.r₀ / (2 * beam.effectiveLength)) =
      (beam.r₀ / 2) * beam.constC0Sq := by
    rw [CantileverBeam.constC0Sq_def]
    field_simp
    norm_num
  rw [h2, h1, h3] at hbound
  exact hbound

end EnergyInequality

/-! ### 2. Grönwall–Bellman Bending Bound -/

section GronwallEstimate

private lemma viscousRate_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    0 ≤ ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * u.vel s x ^ 2 := by
  rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
  refine integral_nonneg_of_ae ?_
  filter_upwards [beam.hμ_bounds] with x hx
  exact mul_nonneg (beam.hμ₀.trans hx.1) (sq_nonneg _)

private lemma kelvinVoigtRate_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    0 ≤ ∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * u.bendRate s x ^ 2 := by
  rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
  refine integral_nonneg_of_ae ?_
  filter_upwards [beam.hκ_bounds] with x hx
  exact mul_nonneg (beam.hκ₀.le.trans hx.1) (sq_nonneg _)

private lemma integral_viscousRate_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    0 ≤ ∫ τ in (0 : ℝ)..s.1,
      ∫ x in (0 : ℝ)..beam.ℓ,
        beam.μ x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2 :=
  intervalIntegral.integral_nonneg s.2.1 fun _ _ ↦ viscousRate_nonneg u _

private lemma integral_kelvinVoigtRate_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    0 ≤ ∫ τ in (0 : ℝ)..s.1,
      ∫ x in (0 : ℝ)..beam.ℓ,
        beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le τ) x ^ 2 :=
  intervalIntegral.integral_nonneg s.2.1 fun _ _ ↦ kelvinVoigtRate_nonneg u _

/-- Integral Grönwall–Bellman inequality (`\label{15}`, Section 3, line 273):
`∫_0^ℓ u_{xx}²(x, t) dx ≤ C_0² (1 + C_θ²) ‖g'‖²_{L²(0, T)} exp(t)` for all `t ∈ [0, T]`. -/
theorem WeakBeamSolution.gronwall_bending_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T) :
    ∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2 ≤
      beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
        (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) * Real.exp t.1 := by
  set A : ℝ := beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
    ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2
  set y : ℝ → ℝ := fun τ ↦
    ∫ x in (0 : ℝ)..beam.ℓ, (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2
  set F : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, y τ
  have hy_cont : Continuous y := u.continuous_bendingEnergy.comp continuous_projIcc
  have hy_nonneg : ∀ τ : ℝ, 0 ≤ y τ := fun τ ↦
    intervalIntegral.integral_nonneg beam.hℓ.le fun _ _ ↦ sq_nonneg _
  have hA_nonneg : 0 ≤ A := by
    have h0 := beam.constC0Sq_pos
    have hθ := beam.tipMomentCoeffSq_nonneg
    have hg : 0 ≤ ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 :=
      intervalIntegral.integral_nonneg beam.hT.le fun _ _ ↦ sq_nonneg _
    positivity
  have hy_le_F : ∀ s : Icc 0 beam.T, y s.1 ≤ F s.1 + A := by
    intro s
    have hmain := u.main_integral_inequality s
    have hvel_nn : 0 ≤ beam.ρ₀ * ∫ x in (0 : ℝ)..beam.ℓ, u.vel s x ^ 2 :=
      mul_nonneg beam.hρ₀.le (intervalIntegral.integral_nonneg beam.hℓ.le fun _ _ ↦ sq_nonneg _)
    have hμ_nn := integral_viscousRate_nonneg u s
    have hκ_nn := integral_kelvinVoigtRate_nonneg u s
    have hhalf_pos : 0 < beam.r₀ / 2 := half_pos beam.hr₀
    have hys : y s.1 = ∫ x in (0 : ℝ)..beam.ℓ, (u.disp s).curvature x ^ 2 := by
      dsimp only [y]
      rw [projIcc_of_mem beam.hT.le s.2]
    have hmul : (beam.r₀ / 2) * y s.1 ≤ (beam.r₀ / 2) * (F s.1 + A) := by
      rw [hys]
      dsimp only [F, y, A]
      linarith
    exact le_of_mul_le_mul_left hmul hhalf_pos
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (y s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right
      (hy_cont.intervalIntegrable 0 s)
      (hy_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hy_cont.continuousAt
  have hF_cont : ContinuousOn F (Icc 0 beam.T) :=
    (continuous_iff_continuousAt.2 fun s ↦ (hF_deriv s).continuousAt).continuousOn
  have hF_nonneg : ∀ s ∈ Icc (0 : ℝ) beam.T, 0 ≤ F s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ hy_nonneg τ
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := y) (δ := 0) (K := 1) (ε := A) (a := 0) (b := beam.T)
    hF_cont
    (fun s _ ↦ (hF_deriv s).hasDerivWithinAt)
    (by simp [F])
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hy_nonneg s), Real.norm_eq_abs,
        abs_of_nonneg (hF_nonneg s (Ico_subset_Icc_self hs)), one_mul]
      exact hy_le_F ⟨s, Ico_subset_Icc_self hs⟩)
    t.1 t.2
  have hFt : F t.1 ≤ A * (Real.exp t.1 - 1) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg t.1 t.2), sub_zero,
      gronwallBound_of_K_ne_0 one_ne_zero] at hgron
    simpa only [zero_mul, zero_add, div_one, one_mul] using hgron
  have hyt := hy_le_F t
  have hyt_eq : y t.1 = ∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2 := by
    dsimp only [y]
    rw [projIcc_of_mem beam.hT.le t.2]
  rw [hyt_eq] at hyt
  linarith

end GronwallEstimate

end Papers.arxiv_2306_03037
