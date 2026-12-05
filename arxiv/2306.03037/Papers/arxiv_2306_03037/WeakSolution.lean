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

public import Papers.arxiv_2306_03037.Model

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak Variational Formulation, Energy Identity, and Benchmark Instantiation

Formalizes the weak variational formulation of the damped Euler-Bernoulli cantilever beam
initial-boundary value problem on a spatial test subspace `V ≤ 𝒱²(0, ℓ)`
(including both the full infinite-dimensional space `V = ⊤` in Sections 2–5 and the semi-discrete
Galerkin subspace `V = V_h` in Section 6.1 `\label{semidisc}`), proves the tip velocity trace
inequality and energy balance identity (Section 3, lines 232–235) directly from the
weak variational equation, and provides the Section 6.3 benchmark parameters `afmBenchmarkBeam` and
`unitRampShearForce`.

## Main declarations

* `Papers.arxiv_2306_03037.WeakBeamSolution`: weak trajectory `u(·, t; g)` satisfying the
  clamped-free boundary conditions, initial conditions `u(·, 0) = u_t(·, 0) = 0`, and the weak
  variational PDE tested against `v ∈ V`.
* `Papers.arxiv_2306_03037.WeakBeamSolution.tipVel_sq_ae_le`: tip velocity trace bound derived
  from `u_t(·, t) ∈ 𝒱²(0, ℓ)`.
* `Papers.arxiv_2306_03037.WeakBeamSolution.energy_identity`: energy balance identity proved by
  testing the weak variational PDE with `v = u_t(·, t)` and integrating over `[0, t]`.
* `Papers.arxiv_2306_03037.ForwardBeamSolver`: linear forward operator `g ↦ u(·, ·; g)`.
* `Papers.arxiv_2306_03037.zeroWeakBeamSolution`: trivial weak solution for `g = 0`.
* `Papers.arxiv_2306_03037.afmBenchmarkBeam`,
  `Papers.arxiv_2306_03037.unitRampShearForce`: concrete non-degenerate instantiation from
  Section 6.3.

## Source correspondence

* `AH-OB-AK-AFM2023.tex` (`arXiv:2306.03037v1`):
  * Equation `\label{1-1}` (Section 2) & energy identity (Section 3, lines 232–235):
    `WeakBeamSolution`, `WeakBeamSolution.energy_identity`, `ForwardBeamSolver`.
  * Section 6.3: `afmBenchmarkBeam`, `unitRampShearForce`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_03037

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Real Topology

/-! ### 1. Weak Variational Formulation and Derived Energy Balance -/

section WeakSolution

/-- Weak solution trajectory `u(·, t; g)` of the damped Euler-Bernoulli cantilever beam
initial-boundary value problem on a spatial test subspace `V ≤ 𝒱²(0, ℓ)`
driven by a causal shear force `g ∈ H¹_{{0}}(0, T)` and bending moment `M(t) = C_θ g(t)`. -/
structure WeakBeamSolution (beam : CantileverBeam)
    (V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ))
    (g : H1ZeroTime beam.T beam.hT) where
  /-- Spatial deflection `u(·, t) ∈ V ≤ 𝒱²(0, ℓ)` for `t ∈ [0, T]`. -/
  disp : Icc 0 beam.T → V2Beam beam.ℓ beam.hℓ
  /-- Spatial velocity `u_t(·, t) ∈ L²(0, ℓ)` for `t ∈ [0, T]`. -/
  vel : Icc 0 beam.T → L2Space beam.ℓ
  /-- Spatial velocity in `V ≤ 𝒱²(0, ℓ)` (encoding `u_t(0, t) = u_{xt}(0, t) = 0` and
  Kelvin-Voigt curvature velocity `u_{xxt}(·, t) ∈ L²(0, ℓ)`). -/
  velBeam : Icc 0 beam.T → V2Beam beam.ℓ beam.hℓ
  /-- Spatial acceleration `u_{tt}(·, t) ∈ L²(0, ℓ)` for `t ∈ [0, T]`. -/
  acc : Icc 0 beam.T → L2Space beam.ℓ
  /-- Free-end displacement trajectory `t ↦ u(ℓ, t) ∈ H¹_{{0}}(0, T)`. -/
  tipDisp : H1ZeroTime beam.T beam.hT
  /-- Free-end slope trajectory `t ↦ u_x(ℓ, t) ∈ H¹_{{0}}(0, T)`. -/
  tipSlope : H1ZeroTime beam.T beam.hT
  /-- `disp t` belongs to the spatial test subspace `V`. -/
  disp_mem : ∀ t : Icc 0 beam.T, disp t ∈ V
  /-- `velBeam t` belongs to the spatial test subspace `V`. -/
  velBeam_mem : ∀ t : Icc 0 beam.T, velBeam t ∈ V
  /-- Initial displacement `u(·, 0) = 0` (`\label{1-1}`, line 138). -/
  disp_init : disp ⟨0, left_mem_Icc.2 beam.hT.le⟩ = 0
  /-- Initial velocity `u_t(·, 0) = 0` (`\label{1-1}`, line 138). -/
  vel_init : vel ⟨0, left_mem_Icc.2 beam.hT.le⟩ = 0
  /-- Compatibility of `velBeam` and `vel` almost everywhere on `(0, ℓ)`. -/
  velBeam_ae : ∀ t : Icc 0 beam.T,
    (fun x : ℝ ↦ (velBeam t).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =ᵐ[
      volume.restrict (Ioo 0 beam.ℓ)] vel t
  /-- Compatibility of `tipDisp` with spatial evaluation `(u(·, t))(ℓ)`. -/
  tipDisp_eq : ∀ t : Icc 0 beam.T, tipDisp.eval t = (disp t).tipDisp
  /-- Compatibility of `tipSlope` with spatial slope `(u_x(·, t))(ℓ)`. -/
  tipSlope_eq : ∀ t : Icc 0 beam.T, tipSlope.eval t = (disp t).tipSlope
  /-- Compatibility of `tipDisp.deriv` with `u_t(ℓ, t)` almost everywhere on `(0, T)`. -/
  tipDisp_deriv_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 beam.T),
    tipDisp.deriv t = (velBeam (projIcc 0 beam.T beam.hT.le t)).tipDisp
  /-- Compatibility of `tipSlope.deriv` with `u_{xt}(ℓ, t)` almost everywhere on `(0, T)`. -/
  tipSlope_deriv_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 beam.T),
    tipSlope.deriv t = (velBeam (projIcc 0 beam.T beam.hT.le t)).tipSlope
  /-- Weak variational formulation of the damped Euler-Bernoulli PDE:
  for every `t ∈ [0, T]` and every test function `v ∈ V`,
  `∫_0^ℓ ρ_A u_{tt} v dx + ∫_0^ℓ μ u_t v dx + ∫_0^ℓ (r u_{xx} + κ u_{xxt}) v_{xx} dx =
   (C_θ g(t)) v_x(ℓ) + g(t) v(ℓ)`. -/
  weak_pde : ∀ (t : Icc 0 beam.T) (v : V2Beam beam.ℓ beam.hℓ), v ∈ V →
    (∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * acc t x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
      (∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * vel t x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
      (∫ x in (0 : ℝ)..beam.ℓ,
        (beam.r x * (disp t).curvature x + beam.κ x * (velBeam t).curvature x) *
          v.curvature x) =
      (beam.tipMomentCoeff * g.eval t) * v.tipSlope + g.eval t * v.tipDisp
  /-- Time derivative of the mass-weighted displacement pairing against test functions `v ∈ V`:
  `d/dt ∫_0^ℓ ρ_A(x) u(x, t) v(x) dx = ∫_0^ℓ ρ_A(x) u_t(x, t) v(x) dx`. -/
  disp_vel_hasDerivAt : ∀ (v : V2Beam beam.ℓ beam.hℓ), v ∈ V → ∀ t : Icc 0 beam.T,
    HasDerivWithinAt
      (fun τ : ℝ ↦
        let s := projIcc 0 beam.T beam.hT.le τ
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x * (disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) *
            v.eval (projIcc 0 beam.ℓ beam.hℓ.le x))
      (∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * vel t x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x))
      (Icc 0 beam.T) t.1
  /-- Time derivative of the mass-weighted velocity pairing against test functions `v ∈ V`:
  `d/dt ∫_0^ℓ ρ_A(x) u_t(x, t) v(x) dx = ∫_0^ℓ ρ_A(x) u_{tt}(x, t) v(x) dx`. -/
  vel_acc_hasDerivAt : ∀ (v : V2Beam beam.ℓ beam.hℓ), v ∈ V → ∀ t : Icc 0 beam.T,
    HasDerivWithinAt
      (fun τ : ℝ ↦
        let s := projIcc 0 beam.T beam.hT.le τ
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x * vel s x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x))
      (∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * acc t x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x))
      (Icc 0 beam.T) t.1
  /-- Time derivative of kinetic energy:
  `d/dt ∫_0^ℓ ρ_A(x) u_t(x, t)² dx = 2 ∫_0^ℓ ρ_A(x) u_{tt}(x, t) u_t(x, t) dx`. -/
  kinetic_energy_hasDerivAt : ∀ t : Icc 0 beam.T,
    HasDerivWithinAt
      (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2)
      (2 * ∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * acc t x * vel t x)
      (Icc 0 beam.T) t.1
  /-- Time derivative of elastic bending energy:
  `d/dt ∫_0^ℓ r(x) u_{xx}(x, t)² dx = 2 ∫_0^ℓ r(x) u_{xx}(x, t) u_{xxt}(x, t) dx`. -/
  bending_energy_hasDerivAt : ∀ t : Icc 0 beam.T,
    HasDerivWithinAt
      (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.r x * (disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2)
      (2 * ∫ x in (0 : ℝ)..beam.ℓ,
        beam.r x * (disp t).curvature x * (velBeam t).curvature x)
      (Icc 0 beam.T) t.1
  /-- Continuity in time of the spatial bending energy `t ↦ ∫_0^ℓ u_{xx}²(x, t) dx`. -/
  continuous_bendingEnergy :
    Continuous fun t : Icc 0 beam.T ↦ ∫ x in (0 : ℝ)..beam.ℓ, (disp t).curvature x ^ 2
  /-- Continuity in time of the spatial kinetic energy `t ↦ ∫_0^ℓ u_t²(x, t) dx`. -/
  continuous_velEnergy :
    Continuous fun t : Icc 0 beam.T ↦ ∫ x in (0 : ℝ)..beam.ℓ, vel t x ^ 2
  /-- Continuity in time of the Kelvin-Voigt dissipation `t ↦ ∫_0^ℓ u_{xxt}²(x, t) dx`. -/
  continuous_bendRateEnergy :
    Continuous fun t : Icc 0 beam.T ↦ ∫ x in (0 : ℝ)..beam.ℓ, (velBeam t).curvature x ^ 2
  /-- Continuity in time of the viscous dissipation rate `t ↦ ∫_0^ℓ μ(x) u_t² dx`. -/
  continuous_viscousRate :
    Continuous fun t : Icc 0 beam.T ↦ ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * vel t x ^ 2
  /-- Continuity in time of the Kelvin-Voigt rate `t ↦ ∫_0^ℓ κ(x) u_{xxt}² dx`. -/
  continuous_kelvinVoigtRate :
    Continuous fun t : Icc 0 beam.T ↦
      ∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (velBeam t).curvature x ^ 2

private lemma integrableOn_lp_sq_Ioo {a b : ℝ}
    (f : MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun x ↦ f x ^ 2) (Ioo a b) volume := by
  have h : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

/-- Kelvin-Voigt bending velocity `u_{xxt}(·, t) ∈ L²(0, ℓ)`. -/
abbrev WeakBeamSolution.bendRate {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g)
    (t : Icc 0 beam.T) : L2Space beam.ℓ :=
  (u.velBeam t).curvature

/-- Continuity in time of the weighted mechanical energy
`t ↦ ∫_0^ℓ (ρ_A(x) u_t² + r(x) u_{xx}²) dx`, derived from differentiability on `[0, T]`. -/
theorem WeakBeamSolution.continuous_mechEnergy {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    Continuous fun t : Icc 0 beam.T ↦
      ∫ x in (0 : ℝ)..beam.ℓ,
        (beam.ρA x * u.vel t x ^ 2 + beam.r x * (u.disp t).curvature x ^ 2) := by
  have hkin_on : ContinuousOn
      (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2) (Icc 0 beam.T) :=
    fun τ hτ ↦ (u.kinetic_energy_hasDerivAt ⟨τ, hτ⟩).continuousWithinAt
  have hkin_cont : Continuous fun t : Icc 0 beam.T ↦
      ∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * u.vel t x ^ 2 := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc : ContinuousAt
        (fun s : Icc 0 beam.T ↦ ∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x * u.vel (projIcc 0 beam.T beam.hT.le s.1) x ^ 2) t :=
      (hkin_on.domRestrict).continuousAt
    simpa only [projIcc_val] using hc
  have hbend_on : ContinuousOn
      (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.r x * (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) (Icc 0 beam.T) :=
    fun τ hτ ↦ (u.bending_energy_hasDerivAt ⟨τ, hτ⟩).continuousWithinAt
  have hbend_cont : Continuous fun t : Icc 0 beam.T ↦
      ∫ x in (0 : ℝ)..beam.ℓ, beam.r x * (u.disp t).curvature x ^ 2 := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc : ContinuousAt
        (fun s : Icc 0 beam.T ↦ ∫ x in (0 : ℝ)..beam.ℓ,
          beam.r x * (u.disp (projIcc 0 beam.T beam.hT.le s.1)).curvature x ^ 2) t :=
      (hbend_on.domRestrict).continuousAt
    simpa only [projIcc_val] using hc
  have heq : (fun t : Icc 0 beam.T ↦
      ∫ x in (0 : ℝ)..beam.ℓ,
        (beam.ρA x * u.vel t x ^ 2 + beam.r x * (u.disp t).curvature x ^ 2)) =
      fun t : Icc 0 beam.T ↦
        (∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * u.vel t x ^ 2) +
          (∫ x in (0 : ℝ)..beam.ℓ, beam.r x * (u.disp t).curvature x ^ 2) := by
    ext t
    refine intervalIntegral.integral_add ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
      refine (integrableOn_lp_sq_Ioo (u.vel t)).bdd_mul (c := beam.ρ₁) beam.hρA_meas ?_
      filter_upwards [beam.hρA_bounds] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (beam.hρ₀.le.trans hx.1)]
      exact hx.2
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
      refine (integrableOn_lp_sq_Ioo (u.disp t).curvature).bdd_mul (c := beam.r₁)
        beam.hr_meas ?_
      filter_upwards [beam.hr_bounds] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (beam.hr₀.le.trans hx.1)]
      exact hx.2
  rw [heq]
  exact hkin_cont.add hbend_cont

/-- Spatial trace inequality `u_t²(ℓ, t) ≤ (ℓ³ / 3) ∫_0^ℓ u_{xxt}²(x, t) dx` almost
everywhere on `(0, T)`, derived from `u_t(·, t) ∈ 𝒱²(0, ℓ)`. -/
theorem WeakBeamSolution.tipVel_sq_ae_le {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 beam.T),
      u.tipDisp.deriv t ^ 2 ≤
        (beam.ℓ ^ 3 / 3) * ∫ x in (0 : ℝ)..beam.ℓ,
          u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2 := by
  filter_upwards [u.tipDisp_deriv_ae] with t ht
  rw [ht]
  exact (u.velBeam (projIcc 0 beam.T beam.hT.le t)).tipDisp_sq_le

private lemma integral_mul_l2_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..ℓ, f x * ((0 : L2Space ℓ) x) ^ 2 = 0 := by
  rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
  have hsq : (fun x ↦ f x * ((0 : L2Space ℓ) x) ^ 2) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ))] with x hx
    rw [hx]
    simp
  rw [integral_congr_ae hsq, integral_zero]

private lemma zero_curvature_ae_eq_zero {ℓ : ℝ} {hℓ : 0 < ℓ} :
    ((0 : V2Beam ℓ hℓ).curvature : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] 0 := by
  rw [V2Beam.curvature_def, ZeroMemClass.coe_zero, map_zero, ← TauCeti.W1p.gradientL_apply,
    map_zero]
  exact Lp.coeFn_zero ℝ 2 _

private lemma integral_zero_curvature_sq {ℓ : ℝ} {hℓ : 0 < ℓ} (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..ℓ, f x * ((0 : V2Beam ℓ hℓ).curvature x) ^ 2 = 0 := by
  rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
  have hsq : (fun x ↦ f x * ((0 : V2Beam ℓ hℓ).curvature x) ^ 2) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [zero_curvature_ae_eq_zero (hℓ := hℓ)] with x hx
    rw [hx]
    simp
  rw [integral_congr_ae hsq, integral_zero]

private lemma integral_zero_mechEnergy (beam : CantileverBeam) :
    ∫ x in (0 : ℝ)..beam.ℓ,
      (beam.ρA x * ((0 : L2Space beam.ℓ) x) ^ 2 +
        beam.r x * ((0 : V2Beam beam.ℓ beam.hℓ).curvature x) ^ 2) = 0 := by
  rw [intervalIntegral.integral_add, integral_mul_l2_zero beam.hℓ beam.ρA,
    integral_zero_curvature_sq beam.r, add_zero]
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
    exact (integrable_zero _ _ _).congr
      (by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ))] with x hx
        rw [hx]
        simp)
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
    exact (integrable_zero _ _ _).congr
      (by
        filter_upwards [zero_curvature_ae_eq_zero (hℓ := beam.hℓ)] with x hx
        rw [hx]
        simp)

private lemma weak_pde_energy_rate {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    2 * (∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * u.acc s x * u.vel s x) +
      2 * (∫ x in (0 : ℝ)..beam.ℓ,
        beam.r x * (u.disp s).curvature x * (u.velBeam s).curvature x) +
      2 * (∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * u.vel s x ^ 2) +
      2 * (∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (u.velBeam s).curvature x ^ 2) =
    2 * ((beam.tipMomentCoeff * g.eval s) * (u.velBeam s).tipSlope) +
      2 * (g.eval s * (u.velBeam s).tipDisp) := by
  have hpde := u.weak_pde s (u.velBeam s) (u.velBeam_mem s)
  have h1 : ∫ x in (0 : ℝ)..beam.ℓ,
      beam.ρA x * u.acc s x * (u.velBeam s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) =
      ∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * u.acc s x * u.vel s x := by
    rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [u.velBeam_ae s] with x hx
    rw [hx]
  have h2 : ∫ x in (0 : ℝ)..beam.ℓ,
      beam.μ x * u.vel s x * (u.velBeam s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) =
      ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * u.vel s x ^ 2 := by
    rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [u.velBeam_ae s] with x hx
    rw [hx]
    ring
  have h3 : ∫ x in (0 : ℝ)..beam.ℓ,
      (beam.r x * (u.disp s).curvature x + beam.κ x * (u.velBeam s).curvature x) *
        (u.velBeam s).curvature x =
      (∫ x in (0 : ℝ)..beam.ℓ, beam.r x * (u.disp s).curvature x * (u.velBeam s).curvature x) +
        (∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (u.velBeam s).curvature x ^ 2) := by
    have hfn : (fun x ↦
        (beam.r x * (u.disp s).curvature x + beam.κ x * (u.velBeam s).curvature x) *
          (u.velBeam s).curvature x) =
        fun x ↦ beam.r x * (u.disp s).curvature x * (u.velBeam s).curvature x +
          beam.κ x * (u.velBeam s).curvature x ^ 2 := by
      ext x
      ring
    rw [hfn]
    refine intervalIntegral.integral_add ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
      have hmul := (Lp.memLp (u.disp s).curvature).integrable_mul
        (Lp.memLp (u.velBeam s).curvature)
      refine (hmul.bdd_mul (c := beam.r₁) beam.hr_meas ?_).congr
        (Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
      filter_upwards [beam.hr_bounds] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (beam.hr₀.le.trans hx.1)]
      exact hx.2
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
      refine (integrableOn_lp_sq_Ioo (u.velBeam s).curvature).bdd_mul (c := beam.κ₁)
        beam.hκ_meas ?_
      filter_upwards [beam.hκ_bounds] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (beam.hκ₀.le.trans hx.1)]
      exact hx.2
  rw [h1, h2, h3] at hpde
  linarith

/-- **Energy balance identity** for the damped Euler-Bernoulli beam (Section 3, lines 232–235),
derived from the weak variational formulation tested with `v = u_t(·, τ)` and
integrated over `[0, t]`:
`∫_0^ℓ (ρ_A u_t² + r u_{xx}²) dx + 2 ∫_0^t ∫_0^ℓ (μ u_τ² + κ u_{xxτ}²) dx dτ =
 2 ∫_0^t (C_θ g(τ)) u_{xτ}(ℓ, τ) dτ + 2 ∫_0^t g(τ) u_τ(ℓ, τ) dτ`. -/
theorem WeakBeamSolution.energy_identity {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T) :
    (∫ x in (0 : ℝ)..beam.ℓ,
      (beam.ρA x * u.vel t x ^ 2 + beam.r x * (u.disp t).curvature x ^ 2)) +
      2 * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.μ x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2) +
      2 * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le τ) x ^ 2) =
    2 * (∫ τ in (0 : ℝ)..t.1,
        (beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) * u.tipSlope.deriv τ) +
      2 * (∫ τ in (0 : ℝ)..t.1, g.eval (projIcc 0 beam.T beam.hT.le τ) * u.tipDisp.deriv τ) := by
  let Ekin : ℝ → ℝ := fun τ ↦
    ∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2
  let Ebend : ℝ → ℝ := fun τ ↦
    ∫ x in (0 : ℝ)..beam.ℓ,
      beam.r x * (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2
  let dEkin : ℝ → ℝ := fun τ ↦
    2 * ∫ x in (0 : ℝ)..beam.ℓ,
      beam.ρA x * u.acc (projIcc 0 beam.T beam.hT.le τ) x *
        u.vel (projIcc 0 beam.T beam.hT.le τ) x
  let dEbend : ℝ → ℝ := fun τ ↦
    2 * ∫ x in (0 : ℝ)..beam.ℓ,
      beam.r x * (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x *
        (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).curvature x
  let Dvisc : ℝ → ℝ := fun τ ↦
    2 * ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2
  let Dkv : ℝ → ℝ := fun τ ↦
    2 * ∫ x in (0 : ℝ)..beam.ℓ,
      beam.κ x * (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2
  let Ptip : ℝ → ℝ := fun τ ↦
    2 * ((beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) *
      (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).tipSlope) +
      2 * (g.eval (projIcc 0 beam.T beam.hT.le τ) *
        (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).tipDisp)
  have hsub : Icc (0 : ℝ) t.1 ⊆ Icc 0 beam.T := Icc_subset_Icc_right t.2.2
  have hd_sum : ∀ τ ∈ Icc (0 : ℝ) t.1,
      HasDerivWithinAt (fun s ↦ Ekin s + Ebend s) (dEkin τ + dEbend τ) (Icc (0 : ℝ) t.1) τ := by
    intro τ hτ
    have hτT : τ ∈ Icc 0 beam.T := hsub hτ
    have hproj : projIcc 0 beam.T beam.hT.le τ = ⟨τ, hτT⟩ :=
      projIcc_of_mem beam.hT.le hτT
    have h1 : HasDerivWithinAt Ekin (dEkin τ) (Icc (0 : ℝ) t.1) τ := by
      have h1' := (u.kinetic_energy_hasDerivAt ⟨τ, hτT⟩).mono hsub
      simpa only [Ekin, dEkin, hproj] using h1'
    have h2 : HasDerivWithinAt Ebend (dEbend τ) (Icc (0 : ℝ) t.1) τ := by
      have h2' := (u.bending_energy_hasDerivAt ⟨τ, hτT⟩).mono hsub
      simpa only [Ebend, dEbend, hproj] using h2'
    exact h1.add h2
  have hg_cont : Continuous fun τ : ℝ ↦ g.eval (projIcc 0 beam.T beam.hT.le τ) :=
    (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT (g : H1Time beam.T)).continuous.comp
      continuous_projIcc
  have hint_ptip1_Ioo : IntegrableOn
      (fun τ ↦ 2 * ((beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) *
        (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).tipSlope)) (Ioo 0 t.1) volume := by
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    have hae : (fun τ ↦ 2 * ((beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) *
        (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).tipSlope)) =ᵐ[volume.restrict (Ioo 0 t.1)]
        fun τ ↦ (2 * beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) *
          u.tipSlope.deriv τ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        u.tipSlope_deriv_ae] with τ hτ
      rw [hτ]
      ring
    have hint_base : IntegrableOn (fun τ ↦ u.tipSlope.deriv τ) (Ioo 0 t.1) volume :=
      IntegrableOn.mono_set ((Lp.memLp u.tipSlope.deriv).integrable one_le_two)
        (Ioo_subset_Ioo_right t.2.2)
    have hmeas : AEStronglyMeasurable
        (fun τ ↦ 2 * beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ))
        (volume.restrict (Ioo 0 t.1)) :=
      (continuous_const.mul hg_cont).aestronglyMeasurable
    have hbnd : ∀ᵐ τ ∂volume.restrict (Ioo 0 t.1),
        ‖2 * beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)‖ ≤
          2 * |beam.tipMomentCoeff| * Cg := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hCg τ ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩) (by positivity)
    exact (hint_base.bdd_mul
      (f := fun τ ↦ 2 * beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ))
      (c := 2 * |beam.tipMomentCoeff| * Cg) hmeas hbnd).congr
      (hae.mono fun τ hτ ↦ by rw [hτ])
  have hint_ptip2_Ioo : IntegrableOn
      (fun τ ↦ 2 * (g.eval (projIcc 0 beam.T beam.hT.le τ) *
        (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).tipDisp)) (Ioo 0 t.1) volume := by
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    have hae : (fun τ ↦ 2 * (g.eval (projIcc 0 beam.T beam.hT.le τ) *
        (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).tipDisp)) =ᵐ[volume.restrict (Ioo 0 t.1)]
        fun τ ↦ (2 * g.eval (projIcc 0 beam.T beam.hT.le τ)) * u.tipDisp.deriv τ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        u.tipDisp_deriv_ae] with τ hτ
      rw [hτ]
      ring
    have hint_base : IntegrableOn (fun τ ↦ u.tipDisp.deriv τ) (Ioo 0 t.1) volume :=
      IntegrableOn.mono_set ((Lp.memLp u.tipDisp.deriv).integrable one_le_two)
        (Ioo_subset_Ioo_right t.2.2)
    have hmeas : AEStronglyMeasurable
        (fun τ ↦ 2 * g.eval (projIcc 0 beam.T beam.hT.le τ))
        (volume.restrict (Ioo 0 t.1)) :=
      (continuous_const.mul hg_cont).aestronglyMeasurable
    have hbnd : ∀ᵐ τ ∂volume.restrict (Ioo 0 t.1),
        ‖2 * g.eval (projIcc 0 beam.T beam.hT.le τ)‖ ≤ 2 * Cg := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hCg τ ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩) (by positivity)
    exact (hint_base.bdd_mul
      (f := fun τ ↦ 2 * g.eval (projIcc 0 beam.T beam.hT.le τ))
      (c := 2 * Cg) hmeas hbnd).congr
      (hae.mono fun τ hτ ↦ by rw [hτ])
  have hint_visc : IntervalIntegrable Dvisc volume 0 t.1 :=
    ((u.continuous_viscousRate.comp continuous_projIcc).const_mul 2).intervalIntegrable 0 t.1
  have hint_kv : IntervalIntegrable Dkv volume 0 t.1 :=
    ((u.continuous_kelvinVoigtRate.comp continuous_projIcc).const_mul 2).intervalIntegrable 0 t.1
  have hint_ptip : IntervalIntegrable Ptip volume 0 t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1]
    exact hint_ptip1_Ioo.add hint_ptip2_Ioo
  have hd_eq : ∀ τ ∈ Icc (0 : ℝ) t.1, dEkin τ + dEbend τ = Ptip τ - Dvisc τ - Dkv τ := by
    intro τ _
    have hpde := weak_pde_energy_rate u (projIcc 0 beam.T beam.hT.le τ)
    dsimp only [dEkin, dEbend, Dvisc, Dkv, Ptip]
    linarith
  have hint_deriv : IntervalIntegrable (fun τ ↦ dEkin τ + dEbend τ) volume 0 t.1 := by
    refine ((hint_ptip.sub hint_visc).sub hint_kv).congr fun τ hτ ↦ ?_
    rw [uIoc_of_le t.2.1] at hτ
    exact (hd_eq τ ⟨hτ.1.le, hτ.2⟩).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
    (fun τ hτ ↦ (hd_sum τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hd_sum τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    hint_deriv
  have hinit0 : Ekin 0 + Ebend 0 = 0 := by
    have hp0 : projIcc 0 beam.T beam.hT.le 0 = ⟨0, left_mem_Icc.2 beam.hT.le⟩ :=
      projIcc_of_le_left beam.hT.le le_rfl
    simp only [Ekin, Ebend, hp0, u.vel_init, u.disp_init]
    rw [integral_mul_l2_zero beam.hℓ beam.ρA, integral_zero_curvature_sq beam.r, add_zero]
  have hval_t : Ekin t.1 + Ebend t.1 =
      ∫ x in (0 : ℝ)..beam.ℓ,
        (beam.ρA x * u.vel t x ^ 2 + beam.r x * (u.disp t).curvature x ^ 2) := by
    simp only [Ekin, Ebend, projIcc_val]
    refine (intervalIntegral.integral_add ?_ ?_).symm
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
      refine (integrableOn_lp_sq_Ioo (u.vel t)).bdd_mul (c := beam.ρ₁) beam.hρA_meas ?_
      filter_upwards [beam.hρA_bounds] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (beam.hρ₀.le.trans hx.1)]
      exact hx.2
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
      refine (integrableOn_lp_sq_Ioo (u.disp t).curvature).bdd_mul (c := beam.r₁)
        beam.hr_meas ?_
      filter_upwards [beam.hr_bounds] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (beam.hr₀.le.trans hx.1)]
      exact hx.2
  have hint_eq_ptip : ∫ τ in (0 : ℝ)..t.1, Ptip τ =
      2 * (∫ τ in (0 : ℝ)..t.1,
          (beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) * u.tipSlope.deriv τ) +
        2 * (∫ τ in (0 : ℝ)..t.1, g.eval (projIcc 0 beam.T beam.hT.le τ) * u.tipDisp.deriv τ) := by
    have hsplit : ∫ τ in (0 : ℝ)..t.1, Ptip τ =
        (∫ τ in (0 : ℝ)..t.1,
          2 * ((beam.tipMomentCoeff * g.eval (projIcc 0 beam.T beam.hT.le τ)) *
            (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).tipSlope)) +
          (∫ τ in (0 : ℝ)..t.1,
            2 * (g.eval (projIcc 0 beam.T beam.hT.le τ) *
              (u.velBeam (projIcc 0 beam.T beam.hT.le τ)).tipDisp)) :=
      intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).2 hint_ptip1_Ioo)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).2 hint_ptip2_Ioo)
    rw [hsplit, intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_const_mul]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        u.tipSlope_deriv_ae] with τ h1
      rw [h1]
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        u.tipDisp_deriv_ae] with τ h2
      rw [h2]
  have hint_lhs : ∫ τ in (0 : ℝ)..t.1, (dEkin τ + dEbend τ) =
      (∫ τ in (0 : ℝ)..t.1, Ptip τ) - (∫ τ in (0 : ℝ)..t.1, Dvisc τ) -
        (∫ τ in (0 : ℝ)..t.1, Dkv τ) := by
    rw [← intervalIntegral.integral_sub hint_ptip hint_visc,
      ← intervalIntegral.integral_sub (hint_ptip.sub hint_visc) hint_kv]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le t.2.1] at hτ
    exact hd_eq τ hτ
  have hvisc_mul : ∫ τ in (0 : ℝ)..t.1, Dvisc τ =
      2 * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2) :=
    intervalIntegral.integral_const_mul 2 _
  have hkv_mul : ∫ τ in (0 : ℝ)..t.1, Dkv τ =
      2 * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le τ) x ^ 2) :=
    intervalIntegral.integral_const_mul 2 _
  linarith

/-- Linear forward solution operator assigning to each causal shear force
`g ∈ H¹_{{0}}(0, T)` its weak solution trajectory `u(·, ·; g)` of on a spatial
test subspace `V ≤ 𝒱²(0, ℓ)`. -/
structure ForwardBeamSolver (beam : CantileverBeam)
    (V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)) where
  /-- Weak solution trajectory `u(·, ·; g)` for each input `g ∈ H¹_{{0}}(0, T)`. -/
  solve : (g : H1ZeroTime beam.T beam.hT) → WeakBeamSolution beam V g
  /-- Additivity of the tip displacement response `u(ℓ, ·; g₁ + g₂) = u(ℓ, ·; g₁) + u(ℓ, ·; g₂)`. -/
  tipDisp_add : ∀ g₁ g₂ : H1ZeroTime beam.T beam.hT,
    (solve (g₁ + g₂)).tipDisp = (solve g₁).tipDisp + (solve g₂).tipDisp
  /-- Homogeneity of the tip displacement response `u(ℓ, ·; c • g) = c • u(ℓ, ·; g)`. -/
  tipDisp_smul : ∀ (c : ℝ) (g : H1ZeroTime beam.T beam.hT),
    (solve (c • g)).tipDisp = c • (solve g).tipDisp

/-- The zero weak solution trajectory driven by zero shear force `g = 0` on any test subspace
`V`. -/
def zeroWeakBeamSolution (beam : CantileverBeam)
    (V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)) :
    WeakBeamSolution beam V (0 : H1ZeroTime beam.T beam.hT) where
  disp _ := 0
  vel _ := 0
  velBeam _ := 0
  acc _ := 0
  tipDisp := 0
  tipSlope := 0
  disp_mem _ := V.zero_mem
  velBeam_mem _ := V.zero_mem
  disp_init := rfl
  vel_init := rfl
  velBeam_ae _ := by
    have h0 : ∀ x : ℝ,
        (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) = 0 := by
      intro x
      change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hℓ
        (TauCeti.Wkp.firstOrderL 1 (0 : H2Space beam.ℓ)) _ = 0
      simp
    simp only [h0]
    exact (Lp.coeFn_zero ℝ 2 _).symm
  tipDisp_eq _ := by
    change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT (0 : H1Time beam.T) _ = _
    simp
  tipSlope_eq _ := by
    change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT (0 : H1Time beam.T) _ = _
    simp
  tipDisp_deriv_ae := by
    have hz : ((0 : H1ZeroTime beam.T beam.hT).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 beam.T)]
        0 := by
      rw [H1ZeroTime.deriv_def, ZeroMemClass.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [hz] with t ht
    rw [ht, Pi.zero_apply]
    simp
  tipSlope_deriv_ae := by
    have hz : ((0 : H1ZeroTime beam.T beam.hT).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 beam.T)]
        0 := by
      rw [H1ZeroTime.deriv_def, ZeroMemClass.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [hz] with t ht
    rw [ht, Pi.zero_apply]
    simp
  weak_pde t v _ := by
    have h1 : ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * (0 : L2Space beam.ℓ) x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x) = 0 := by
      rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
      have hsq : (fun x ↦ beam.ρA x * (0 : L2Space beam.ℓ) x *
          v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =ᵐ[
          volume.restrict (Ioo 0 beam.ℓ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ))] with x hx
        rw [hx]
        simp
      rw [integral_congr_ae hsq, integral_zero]
    have h2 : ∫ x in (0 : ℝ)..beam.ℓ,
        beam.μ x * (0 : L2Space beam.ℓ) x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x) = 0 := by
      rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
      have hsq : (fun x ↦ beam.μ x * (0 : L2Space beam.ℓ) x *
          v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =ᵐ[
          volume.restrict (Ioo 0 beam.ℓ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ))] with x hx
        rw [hx]
        simp
      rw [integral_congr_ae hsq, integral_zero]
    have h3 : ∫ x in (0 : ℝ)..beam.ℓ,
        (beam.r x * (0 : V2Beam beam.ℓ beam.hℓ).curvature x +
          beam.κ x * (0 : V2Beam beam.ℓ beam.hℓ).curvature x) * v.curvature x = 0 := by
      rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
      have hsq : (fun x ↦
          (beam.r x * (0 : V2Beam beam.ℓ beam.hℓ).curvature x +
            beam.κ x * (0 : V2Beam beam.ℓ beam.hℓ).curvature x) * v.curvature x) =ᵐ[
          volume.restrict (Ioo 0 beam.ℓ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [zero_curvature_ae_eq_zero (hℓ := beam.hℓ)] with x hx
        rw [hx]
        simp
      rw [integral_congr_ae hsq, integral_zero]
    have hg0 : (0 : H1ZeroTime beam.T beam.hT).eval t = 0 := by
      change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT (0 : H1Time beam.T) t = 0
      simp
    rw [h1, h2, h3, hg0]
    ring
  disp_vel_hasDerivAt v _ t := by
    have h0 : (fun _ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) *
          v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext _
      have hev : ∀ x : ℝ, (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) = 0 := by
        intro x
        simp
      simp [hev]
    have hrhs : ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * (0 : L2Space beam.ℓ) x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x) = 0 := by
      rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
      have hsq : (fun x ↦ beam.ρA x * (0 : L2Space beam.ℓ) x *
          v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =ᵐ[
          volume.restrict (Ioo 0 beam.ℓ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ))] with x hx
        rw [hx]
        simp
      rw [integral_congr_ae hsq, integral_zero]
    rw [h0, hrhs]
    exact hasDerivWithinAt_const t.1 (Icc 0 beam.T) (0 : ℝ)
  vel_acc_hasDerivAt v _ t := by
    have h0 : (fun _ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * (0 : L2Space beam.ℓ) x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =
        fun _ : ℝ ↦ (0 : ℝ) := by
      ext _
      rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
      have hsq : (fun x ↦ beam.ρA x * (0 : L2Space beam.ℓ) x *
          v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =ᵐ[
          volume.restrict (Ioo 0 beam.ℓ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ))] with x hx
        rw [hx]
        simp
      rw [integral_congr_ae hsq, integral_zero]
    have hrhs : ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * (0 : L2Space beam.ℓ) x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x) = 0 := by
      rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
      have hsq : (fun x ↦ beam.ρA x * (0 : L2Space beam.ℓ) x *
          v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =ᵐ[
          volume.restrict (Ioo 0 beam.ℓ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ))] with x hx
        rw [hx]
        simp
      rw [integral_congr_ae hsq, integral_zero]
    rw [h0, hrhs]
    exact hasDerivWithinAt_const t.1 (Icc 0 beam.T) (0 : ℝ)
  kinetic_energy_hasDerivAt t := by
    have h0 : (fun _ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * (0 : L2Space beam.ℓ) x ^ 2) =
        fun _ : ℝ ↦ (0 : ℝ) :=
      funext fun _ ↦ integral_mul_l2_zero beam.hℓ beam.ρA
    have hrhs : (2 * ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * (0 : L2Space beam.ℓ) x * (0 : L2Space beam.ℓ) x) = 0 := by
      rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
      have hsq : (fun x ↦ beam.ρA x * (0 : L2Space beam.ℓ) x * (0 : L2Space beam.ℓ) x) =ᵐ[
          volume.restrict (Ioo 0 beam.ℓ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ))] with x hx
        rw [hx]
        simp
      rw [integral_congr_ae hsq, integral_zero, mul_zero]
    rw [h0, hrhs]
    exact hasDerivWithinAt_const t.1 (Icc 0 beam.T) (0 : ℝ)
  bending_energy_hasDerivAt t := by
    have h0 : (fun _ : ℝ ↦
        ∫ x in (0 : ℝ)..beam.ℓ, beam.r x * ((0 : V2Beam beam.ℓ beam.hℓ).curvature x) ^ 2) =
        fun _ : ℝ ↦ (0 : ℝ) :=
      funext fun _ ↦ integral_zero_curvature_sq beam.r
    have hrhs : (2 * ∫ x in (0 : ℝ)..beam.ℓ,
        beam.r x * (0 : V2Beam beam.ℓ beam.hℓ).curvature x *
          (0 : V2Beam beam.ℓ beam.hℓ).curvature x) = 0 := by
      rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
      have hsq : (fun x ↦ beam.r x * (0 : V2Beam beam.ℓ beam.hℓ).curvature x *
          (0 : V2Beam beam.ℓ beam.hℓ).curvature x) =ᵐ[volume.restrict (Ioo 0 beam.ℓ)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [zero_curvature_ae_eq_zero (hℓ := beam.hℓ)] with x hx
        rw [hx]
        simp
      rw [integral_congr_ae hsq, integral_zero, mul_zero]
    rw [h0, hrhs]
    exact hasDerivWithinAt_const t.1 (Icc 0 beam.T) (0 : ℝ)
  continuous_bendingEnergy := by
    have h0 : ∀ t : Icc 0 beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ, ((0 : V2Beam beam.ℓ beam.hℓ).curvature x) ^ 2 = 0 := by
      intro _
      simpa using integral_zero_curvature_sq (hℓ := beam.hℓ) (fun _ ↦ 1)
    simpa [h0] using continuous_const
  continuous_velEnergy := by
    have h0 : ∀ t : Icc 0 beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ, ((0 : L2Space beam.ℓ) x) ^ 2 = 0 := by
      intro _
      simpa using integral_mul_l2_zero beam.hℓ (fun _ ↦ 1)
    simpa [h0] using continuous_const
  continuous_bendRateEnergy := by
    have h0 : ∀ t : Icc 0 beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ, ((0 : V2Beam beam.ℓ beam.hℓ).curvature x) ^ 2 = 0 := by
      intro _
      simpa using integral_zero_curvature_sq (hℓ := beam.hℓ) (fun _ ↦ 1)
    simpa [h0] using continuous_const
  continuous_viscousRate := by
    have h0 : ∀ t : Icc 0 beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * ((0 : L2Space beam.ℓ) x) ^ 2 = 0 :=
      fun _ ↦ integral_mul_l2_zero beam.hℓ beam.μ
    simpa [h0] using continuous_const
  continuous_kelvinVoigtRate := by
    have h0 : ∀ t : Icc 0 beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * ((0 : V2Beam beam.ℓ beam.hℓ).curvature x) ^ 2 = 0 :=
      fun _ ↦ integral_zero_curvature_sq beam.κ
    simpa [h0] using continuous_const

end WeakSolution

/-! ### 2. Non-Degenerate Benchmark Instantiation (Section 6.3) -/

section BenchmarkWitness

/-- Concrete non-degenerate AFM cantilever beam using the physical parameters from
Section 6.3 (`ℓ = 1`, `T = 1`, `h = 0.2`, `θ = π / 36`, `ρ_A = 1.864e-7`,
`μ = 8.16e-6`, `r = 2.265e-3`, `κ = 3.5875e-5`). -/
def afmBenchmarkBeam : CantileverBeam where
  ℓ := 1
  hℓ := zero_lt_one
  T := 1
  hT := zero_lt_one
  h := 1 / 5
  hh := by norm_num
  θ := Real.pi / 36
  ρ₀ := 1864 / 10 ^ 10
  ρ₁ := 1864 / 10 ^ 10
  hρ₀ := by norm_num
  hρ₀₁ := le_rfl
  μ₀ := 816 / 10 ^ 8
  μ₁ := 816 / 10 ^ 8
  hμ₀ := by norm_num
  hμ₀₁ := le_rfl
  r₀ := 2265 / 10 ^ 6
  r₁ := 2265 / 10 ^ 6
  hr₀ := by norm_num
  hr₀₁ := le_rfl
  κ₀ := 35875 / 10 ^ 9
  κ₁ := 35875 / 10 ^ 9
  hκ₀ := by norm_num
  hκ₀₁ := le_rfl
  ρA _ := 1864 / 10 ^ 10
  hρA_meas := aestronglyMeasurable_const
  hρA_bounds := Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩
  μ _ := 816 / 10 ^ 8
  hμ_meas := aestronglyMeasurable_const
  hμ_bounds := Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩
  r _ := 2265 / 10 ^ 6
  hr_meas := aestronglyMeasurable_const
  hr_bounds := Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩
  κ _ := 35875 / 10 ^ 9
  hκ_meas := aestronglyMeasurable_const
  hκ_bounds := Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- `afmBenchmarkBeam.ℓ = 1`. -/
theorem afmBenchmarkBeam_ℓ : afmBenchmarkBeam.ℓ = 1 := rfl

/-- `afmBenchmarkBeam.h = 1 / 5`. -/
theorem afmBenchmarkBeam_h : afmBenchmarkBeam.h = 1 / 5 := rfl

/-- `afmBenchmarkBeam.θ = π / 36`. -/
theorem afmBenchmarkBeam_θ : afmBenchmarkBeam.θ = Real.pi / 36 := rfl

/-- `afmBenchmarkBeam.ρ₁ = 1864 / 10 ^ 10`. -/
theorem afmBenchmarkBeam_ρ₁ : afmBenchmarkBeam.ρ₁ = 1864 / 10 ^ 10 := rfl

/-- `afmBenchmarkBeam.μ₁ = 816 / 10 ^ 8`. -/
theorem afmBenchmarkBeam_μ₁ : afmBenchmarkBeam.μ₁ = 816 / 10 ^ 8 := rfl

/-- `afmBenchmarkBeam.ρA = fun _ ↦ 1864 / 10 ^ 10`. -/
theorem afmBenchmarkBeam_ρA : afmBenchmarkBeam.ρA = fun _ ↦ 1864 / 10 ^ 10 := rfl

/-- `afmBenchmarkBeam.μ = fun _ ↦ 816 / 10 ^ 8`. -/
theorem afmBenchmarkBeam_μ : afmBenchmarkBeam.μ = fun _ ↦ 816 / 10 ^ 8 := rfl

/-- `afmBenchmarkBeam.r = fun _ ↦ 2265 / 10 ^ 6`. -/
theorem afmBenchmarkBeam_r : afmBenchmarkBeam.r = fun _ ↦ 2265 / 10 ^ 6 := rfl

/-- `afmBenchmarkBeam.κ = fun _ ↦ 35875 / 10 ^ 9`. -/
theorem afmBenchmarkBeam_κ : afmBenchmarkBeam.κ = fun _ ↦ 35875 / 10 ^ 9 := rfl

/-- Non-trivial causal shear force `g(t) = t` on `(0, 1)` belonging to `H¹_{{0}}(0, 1)`. -/
def unitRampShearForce : H1ZeroTime 1 zero_lt_one :=
  ⟨TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2), by
    change intervalEvalL zero_lt_one ⟨0, left_mem_Icc.2 zero_le_one⟩
      (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)) ∈ (⊥ : Submodule ℝ ℝ)
    rw [Submodule.mem_bot, intervalEvalL_apply, TauCeti.W1p.intervalRepresentativeL_intervalCoord]⟩

/-- The benchmark shear force `g(t) = t` is nonzero and satisfies `‖g‖_{H¹(0, 1)} ≤ 2`. -/
theorem unitRampShearForce_ne_zero_and_mem_admissible :
    unitRampShearForce ≠ 0 ∧
      unitRampShearForce ∈ admissibleForces 1 zero_lt_one 2 := by
  have hval1 : unitRampShearForce.eval ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1 := by
    change TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
      (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)) ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1
    rw [TauCeti.W1p.intervalRepresentativeL_intervalCoord]
  have hne : unitRampShearForce ≠ 0 := by
    intro h0
    have hev := congrArg (fun g : H1ZeroTime 1 zero_lt_one ↦
      g.eval ⟨1, right_mem_Icc.2 zero_le_one⟩) h0
    rw [hval1] at hev
    change (1 : ℝ) = TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one (0 : H1Time 1)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ at hev
    simp at hev
  have hnorm_sq : ‖unitRampShearForce‖ ^ 2 ≤ 2 ^ 2 := by
    change ‖(TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2))‖ ^ 2 ≤ 2 ^ 2
    rw [TauCeti.W1p.norm_sq_eq_setIntegral_Ioo]
    have hval := TauCeti.W1p.value_intervalCoord (a := 0) (b := 1) (p := 2)
    have hgrad := TauCeti.W1p.gradient_intervalCoord (a := 0) (b := 1) (p := 2)
    have hint : ∫ t in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.value (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)) t ^ 2 +
          TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)) t ^ 2) =
        ∫ t in Ioo (0 : ℝ) 1, (t ^ 2 + 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hval, hgrad] with t ht hgt
      rw [ht, hgt, one_pow]
    rw [hint, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 + s) (t ^ 2 + 1) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (3 * t ^ 2 / 3) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      exact (hd1.add (hasDerivAt_id t)).congr_deriv (by ring)
    have hint_poly : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 + 1) volume 0 1 :=
      (Continuous.add (continuous_pow 2) continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_poly]
    norm_num
  refine ⟨hne, ?_⟩
  rw [mem_admissibleForces_iff]
  nlinarith [norm_nonneg unitRampShearForce]

end BenchmarkWitness

end Papers.arxiv_2306_03037
