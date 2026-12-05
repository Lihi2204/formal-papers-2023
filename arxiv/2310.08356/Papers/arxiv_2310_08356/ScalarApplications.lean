module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/

public import Papers.arxiv_2310_08356.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Fourier.ExpCos
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Scalar Applications: Diffusion, Advection-Diffusion, and Viscous Burgers (`arXiv:2310.08356v1`)

Formalization of Section 5 (`sec:application_scalars`) of Wissocq and Abgrall's paper
(`arXiv:2310.08356v1`), under standard Lean axioms:

- **Section 5.1 (Two-wave scalar model)**: Relaxation parameter `scalarTwoWaveTau`, scalar
  Knudsen number `scalarKnudsen`, collision relation `ε ω Ωtilde⁻¹ = α / (a^2 - f'(u)^2)` with
  `ω = ℓ / a` and `Ωtilde = 1 - (f'(u) / a)^2`, and conservation/flux moments and monotonicity of
  `twoWaveScalarMaxwellian` under the sub-characteristic condition `|f'(u)| < a`.
- **Section 5.2 (Diffusion equation)**: Exact Gaussian solution `diffusionExact` solving
  `∂ₜ u = α ∂ₓₓ u` with initial profile `u₀ + A exp(-(x - x₀)^2 / δ^2)`, and the `α = 0.01`,
  `δ = 0.1` specialization.
- **Section 5.3 (Advection-diffusion equation)**: Sub-characteristic Knudsen bound
  `scalarKnudsen α a δ < α / (|c| * δ)` (and `< 0.01` for `c = 10`, `α = 0.01`, `δ = 0.1`),
  kinetic-vs-convective CFL relation and Table 4 (`a = 12, 100`) values, and advected Gaussian
  `adeExact` solving `∂ₜ u + c ∂ₓ u = α ∂ₓₓ u`.
- **Section 5.4.1 (Viscous Burgers steady shock)**: `burgersSteadyShock` solving
  `u ∂ₓ u = α ∂ₓₓ u` and boundary behavior on `[0, 1]` for `α = 0.001, δ = 0.01`.
- **Section 5.4.2 (Cole–Hopf & Benton–Platzman sinusoidal solution)**: General Cole–Hopf
  reduction `coleHopf_solves_viscousBurgers` on open sets, Fourier identity at `t = 0` giving
  `bentonPlatzmanSol α x 0 = 0.5 + sin(2π x)`, Gaussian heat-kernel representation proving strict
  positivity `0 < bentonPlatzmanTheta α x t`, `C^3` smoothness and ADE verification for `t > 0`,
  viscous Burgers verification for `bentonPlatzmanSol`, match with the explicit Fourier–Bessel
  series `bentonPlatzmanSeriesSol`, and invariance under exponential scaling of `Real.besselI`.

## Main declarations
- `scalarTwoWaveTau`, `scalarKnudsen`, `scalarTwoWaveTau_pos`,
  `scalarTwoWaveTau_collision_relation`, `twoWaveScalarMaxwellian_sum`,
  `twoWaveScalarMaxwellian_flux_sum`, `twoWaveScalarMaxwellian_strictMono`.
- `diffusionExact`, `adeExact`, `adeExact_solves_ade`, `diffusionExact_solves_diffusion`,
  `diffusion_paper_testcase`, `scalarKnudsen_lt_of_subcharacteristic`, `ade_paper_knudsen_bound`,
  `ade_paper_cfl_table`.
- `burgersSteadyShock`, `burgersSteadyShock_solves_ode`, `burgersSteadyShock_paper_boundary`.
- `coleHopfTransform`, `coleHopf_solves_viscousBurgers`, `bentonPlatzmanCoeff`,
  `bentonPlatzmanTheta`, `bentonPlatzmanSol`, `bentonPlatzmanSeriesSol`, `bentonPlatzmanSol_zero`,
  `bentonPlatzmanTheta_eq_gaussianIntegral`, `bentonPlatzmanTheta_pos`,
  `contDiffOn_bentonPlatzmanTheta`, `bentonPlatzmanTheta_solves_ade`,
  `bentonPlatzmanSol_solves_viscousBurgers`, `bentonPlatzmanSol_eq_seriesSol`,
  `bentonPlatzmanSol_expScaled_eq`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, lines 1113–1506).
-/

public section

namespace Papers.arxiv_2310_08356

open Filter MeasureTheory Set
open scoped Nat Real Topology

/-! ### Section 5.1: Scalar Two-Wave Model and Knudsen Number -/

section TwoWaveScalar

/-- Scalar two-wave relaxation parameter `τ = α / (a^2 - (f'(u))^2)`. -/
noncomputable def scalarTwoWaveTau (α a fp : ℝ) : ℝ := α / (a ^ 2 - fp ^ 2)

lemma scalarTwoWaveTau_def (α a fp : ℝ) : scalarTwoWaveTau α a fp = α / (a ^ 2 - fp ^ 2) := by rfl

@[simp, grind =]
lemma scalarTwoWaveTau_apply (α a fp : ℝ) : scalarTwoWaveTau α a fp = α / (a ^ 2 - fp ^ 2) := by
  rfl

/-- Scalar Knudsen number `ε = α / (a * ℓ)`. -/
noncomputable def scalarKnudsen (α a ℓ : ℝ) : ℝ := α / (a * ℓ)

lemma scalarKnudsen_def (α a ℓ : ℝ) : scalarKnudsen α a ℓ = α / (a * ℓ) := by rfl

@[simp, grind =]
lemma scalarKnudsen_apply (α a ℓ : ℝ) : scalarKnudsen α a ℓ = α / (a * ℓ) := by rfl

/-- Under `0 < α` and `|fp| < a`, the relaxation time `scalarTwoWaveTau α a fp` is positive. -/
theorem scalarTwoWaveTau_pos {α a fp : ℝ} (hα : 0 < α) (hsub : |fp| < a) :
    0 < scalarTwoWaveTau α a fp := by
  rw [scalarTwoWaveTau_apply]
  have ha : 0 ≤ a := (abs_nonneg fp).trans hsub.le
  have hsq : fp ^ 2 < a ^ 2 := by rw [← sq_abs fp]; nlinarith [abs_nonneg fp]
  exact div_pos hα (sub_pos.mpr hsq)

/-- Relation `ε * ω * Ωtilde⁻¹ = τ` connecting `scalarKnudsen α a ℓ`, characteristic time
`ω = ℓ / a`, scalar collision factor `Ωtilde = 1 - (fp / a)^2`, and `scalarTwoWaveTau α a fp`,
together with `Ωtilde ∈ (0, 1]` under `|fp| < a`. -/
theorem scalarTwoWaveTau_collision_relation (α : ℝ) {a fp ℓ : ℝ} (hsub : |fp| < a) (hℓ : ℓ ≠ 0) :
    let ω := ℓ / a
    let Ωtilde := 1 - (fp / a) ^ 2
    scalarKnudsen α a ℓ * ω * Ωtilde⁻¹ = scalarTwoWaveTau α a fp ∧
      0 < Ωtilde ∧ Ωtilde ≤ 1 := by
  have ha : 0 < a := (abs_nonneg fp).trans_lt hsub
  have hsq : fp ^ 2 < a ^ 2 := by rw [← sq_abs fp]; nlinarith [abs_nonneg fp]
  have hΩ_eq : 1 - (fp / a) ^ 2 = (a ^ 2 - fp ^ 2) / a ^ 2 := by field_simp [ha.ne']
  refine ⟨?_, by rw [hΩ_eq]; exact div_pos (sub_pos.mpr hsq) (sq_pos_of_pos ha),
    by nlinarith [sq_nonneg (fp / a)]⟩
  rw [scalarKnudsen_apply, scalarTwoWaveTau_apply, hΩ_eq, inv_div]
  field_simp [ha.ne', hℓ, (sub_pos.mpr hsq).ne']

/-- The two-wave scalar Maxwellian components sum to `u`. -/
theorem twoWaveScalarMaxwellian_sum (f : ℝ → ℝ) (a u : ℝ) :
    twoWaveScalarMaxwellian f a u 0 + twoWaveScalarMaxwellian f a u 1 = u := by
  rw [twoWaveScalarMaxwellian_zero, twoWaveScalarMaxwellian_one]; ring

/-- For `a ≠ 0`, the kinetic flux moment of `twoWaveScalarMaxwellian f a u` equals `f u`. -/
theorem twoWaveScalarMaxwellian_flux_sum (f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    (-a) * twoWaveScalarMaxwellian f a u 0 + a * twoWaveScalarMaxwellian f a u 1 = f u := by
  rw [twoWaveScalarMaxwellian_zero, twoWaveScalarMaxwellian_one]; field_simp; ring

/-- Under `|fp| < a`, both Maxwellian derivative factors `(1 ∓ fp / a) / 2` are positive. -/
theorem twoWaveScalarMaxwellian_deriv_pos {a fp : ℝ} (hsub : |fp| < a) :
    0 < (1 - fp / a) / 2 ∧ 0 < (1 + fp / a) / 2 := by
  have ha : 0 < a := (abs_nonneg fp).trans_lt hsub
  obtain ⟨h1, h2⟩ := abs_lt.mp hsub
  exact ⟨by have : fp / a < 1 := (div_lt_one ha).mpr h2; linarith,
    by have : -1 < fp / a := (lt_div_iff₀ ha).mpr (by linarith); linarith⟩

/-- If `HasDerivAt f fp u` and `|fp| < a`, both `twoWaveScalarMaxwellian` components have
strictly positive derivatives at `u`. -/
theorem hasDerivAt_twoWaveScalarMaxwellian {f : ℝ → ℝ} {a fp u : ℝ}
    (hf : HasDerivAt f fp u) (hsub : |fp| < a) :
    HasDerivAt (fun v ↦ twoWaveScalarMaxwellian f a v 0) ((1 - fp / a) / 2) u ∧
      HasDerivAt (fun v ↦ twoWaveScalarMaxwellian f a v 1) ((1 + fp / a) / 2) u ∧
      0 < (1 - fp / a) / 2 ∧ 0 < (1 + fp / a) / 2 := by
  refine ⟨?_, ?_, twoWaveScalarMaxwellian_deriv_pos hsub⟩
  · rw [show (fun v ↦ twoWaveScalarMaxwellian f a v 0) = fun v ↦ (v - f v / a) / 2 from
      funext fun v ↦ twoWaveScalarMaxwellian_zero f a v]
    exact ((hasDerivAt_id u).sub (hf.div_const a)).div_const 2
  · rw [show (fun v ↦ twoWaveScalarMaxwellian f a v 1) = fun v ↦ (v + f v / a) / 2 from
      funext fun v ↦ twoWaveScalarMaxwellian_one f a v]
    exact ((hasDerivAt_id u).add (hf.div_const a)).div_const 2

/-- Global strict monotonicity of both two-wave Maxwellian components when `|f'(u)| < a`. -/
theorem twoWaveScalarMaxwellian_strictMono {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hsub : ∀ u, |f' u| < a) :
    StrictMono (fun u ↦ twoWaveScalarMaxwellian f a u 0) ∧
      StrictMono (fun u ↦ twoWaveScalarMaxwellian f a u 1) :=
  ⟨strictMono_of_hasDerivAt_pos (fun u ↦ (hasDerivAt_twoWaveScalarMaxwellian (hf u) (hsub u)).1)
      fun u ↦ (twoWaveScalarMaxwellian_deriv_pos (hsub u)).1,
   strictMono_of_hasDerivAt_pos (fun u ↦ (hasDerivAt_twoWaveScalarMaxwellian (hf u) (hsub u)).2.1)
      fun u ↦ (twoWaveScalarMaxwellian_deriv_pos (hsub u)).2⟩

end TwoWaveScalar

/-! ### Section 5.2 & Section 5.3: Diffusion and Advection-Diffusion Equations -/

section DiffusionAndADE

/-- Exact Gaussian solution of `∂ₜ u = α ∂ₓₓ u` with initial data
`u₀ + A exp(-(x - x₀)^2 / δ^2)`. -/
noncomputable def diffusionExact (u₀ A x₀ α δ x t : ℝ) : ℝ :=
  u₀ + A * Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) *
    Real.exp (-(x - x₀) ^ 2 / (δ ^ 2 + 4 * α * t))

lemma diffusionExact_def (u₀ A x₀ α δ x t : ℝ) :
    diffusionExact u₀ A x₀ α δ x t = u₀ + A * Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) *
      Real.exp (-(x - x₀) ^ 2 / (δ ^ 2 + 4 * α * t)) := by rfl

@[simp, grind =]
lemma diffusionExact_apply (u₀ A x₀ α δ x t : ℝ) :
    diffusionExact u₀ A x₀ α δ x t = u₀ + A * Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) *
      Real.exp (-(x - x₀) ^ 2 / (δ ^ 2 + 4 * α * t)) := by rfl

/-- Equivalent `rpow` form `A * (1 + 4 * α * t / δ^2)^(-1/2)` of `diffusionExact`. -/
theorem diffusionExact_eq_rpow {u₀ A x₀ α δ x t : ℝ} (h : 0 ≤ 1 + 4 * α * t / δ ^ 2) :
    diffusionExact u₀ A x₀ α δ x t = u₀ + A * (1 + 4 * α * t / δ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(x - x₀) ^ 2 / (δ ^ 2 + 4 * α * t)) := by
  rw [diffusionExact_apply, Real.rpow_neg h, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]

/-- Initial value of `diffusionExact` at `t = 0`. -/
theorem diffusionExact_zero (u₀ A x₀ α δ x : ℝ) :
    diffusionExact u₀ A x₀ α δ x 0 = u₀ + A * Real.exp (-(x - x₀) ^ 2 / δ ^ 2) := by
  simp [diffusionExact_apply]

/-- Exact Gaussian solution of `∂ₜ u + c ∂ₓ u = α ∂ₓₓ u`. -/
noncomputable def adeExact (u₀ A x₀ c α δ x t : ℝ) : ℝ :=
  diffusionExact u₀ A x₀ α δ (x - c * t) t

lemma adeExact_def (u₀ A x₀ c α δ x t : ℝ) :
    adeExact u₀ A x₀ c α δ x t = diffusionExact u₀ A x₀ α δ (x - c * t) t := by rfl

@[simp, grind =]
lemma adeExact_apply (u₀ A x₀ c α δ x t : ℝ) :
    adeExact u₀ A x₀ c α δ x t = diffusionExact u₀ A x₀ α δ (x - c * t) t := by rfl

/-- Initial value of `adeExact` at `t = 0`. -/
theorem adeExact_zero (u₀ A x₀ c α δ x : ℝ) :
    adeExact u₀ A x₀ c α δ x 0 = u₀ + A * Real.exp (-(x - x₀) ^ 2 / δ ^ 2) := by
  simp [adeExact_apply]

private lemma hasDerivAt_diffusionExact_x (u₀ A x₀ α δ t x : ℝ) :
    HasDerivAt (fun z ↦ diffusionExact u₀ A x₀ α δ z t)
      (A * Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) *
        (Real.exp (-(x - x₀) ^ 2 / (δ ^ 2 + 4 * α * t)) *
          (-(2 * (x - x₀)) / (δ ^ 2 + 4 * α * t)))) x := by
  simp_rw [diffusionExact_apply]
  have hpow : HasDerivAt (fun z ↦ -(z - x₀) ^ 2 / (δ ^ 2 + 4 * α * t))
      (-(2 * (x - x₀)) / (δ ^ 2 + 4 * α * t)) x :=
    ((((hasDerivAt_id' x).sub_const x₀).pow 2).neg.div_const _).congr_deriv (by ring)
  exact ((hpow.exp.const_mul (A * Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)))).const_add u₀
    ).congr_deriv (by ring)

private lemma hasDerivAt_diffusionExact_xx (u₀ A x₀ α δ t x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ diffusionExact u₀ A x₀ α δ z t) y)
      (A * Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) *
        Real.exp (-(x - x₀) ^ 2 / (δ ^ 2 + 4 * α * t)) *
          (4 * (x - x₀) ^ 2 / (δ ^ 2 + 4 * α * t) ^ 2 - 2 / (δ ^ 2 + 4 * α * t))) x := by
  rw [show (fun y ↦ deriv (fun z ↦ diffusionExact u₀ A x₀ α δ z t) y) = fun y ↦
    A * Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) *
      (Real.exp (-(y - x₀) ^ 2 / (δ ^ 2 + 4 * α * t)) *
        (-(2 * (y - x₀)) / (δ ^ 2 + 4 * α * t))) from
    funext fun y ↦ (hasDerivAt_diffusionExact_x u₀ A x₀ α δ t y).deriv]
  have hpow : HasDerivAt (fun y ↦ -(y - x₀) ^ 2 / (δ ^ 2 + 4 * α * t))
      (-(2 * (x - x₀)) / (δ ^ 2 + 4 * α * t)) x :=
    ((((hasDerivAt_id' x).sub_const x₀).pow 2).neg.div_const _).congr_deriv (by ring)
  have hlin : HasDerivAt (fun y ↦ -(2 * (y - x₀)) / (δ ^ 2 + 4 * α * t))
      (-2 / (δ ^ 2 + 4 * α * t)) x :=
    ((((hasDerivAt_id' x).sub_const x₀).const_mul 2).neg.div_const _).congr_deriv (by ring)
  exact ((hpow.exp.mul hlin).const_mul _).congr_deriv
    (by simp only [div_eq_mul_inv, ← inv_pow]; ring)

/-- `adeExact` solves the 1D advection-diffusion equation `∂ₜ u + c ∂ₓ u = α ∂ₓₓ u`. -/
theorem adeExact_solves_ade (u₀ A x₀ c α : ℝ) {δ x t : ℝ}
    (hδ : δ ≠ 0) (hw : 0 < δ ^ 2 + 4 * α * t) :
    deriv (fun s ↦ adeExact u₀ A x₀ c α δ x s) t +
        c * deriv (fun y ↦ adeExact u₀ A x₀ c α δ y t) x =
      α * deriv (fun y ↦ deriv (fun z ↦ adeExact u₀ A x₀ c α δ z t) y) x := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have hden_eq : 1 + 4 * α * t / δ ^ 2 = (δ ^ 2 + 4 * α * t) / δ ^ 2 := by field_simp
  have hq : 0 < 1 / (1 + 4 * α * t / δ ^ 2) := by rw [hden_eq, one_div_div]; exact div_pos hδ2 hw
  have hden : 1 + 4 * α * t / δ ^ 2 ≠ 0 := by rw [hden_eq]; exact div_ne_zero hw.ne' hδ2.ne'
  have hs_ne : Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have h1 : HasDerivAt (fun s ↦ 1 + 4 * α * s / δ ^ 2) (4 * α / δ ^ 2) t :=
    ((((hasDerivAt_id t).const_mul (4 * α)).div_const (δ ^ 2)).const_add 1).congr_deriv (by ring)
  have hq_d : HasDerivAt (fun s ↦ Real.sqrt (1 / (1 + 4 * α * s / δ ^ 2)))
      (-(4 * α / δ ^ 2) / (1 + 4 * α * t / δ ^ 2) ^ 2 /
        (2 * Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)))) t := by
    simpa only [Pi.inv_apply, one_div] using (h1.inv hden).sqrt (by simp [hden])
  have hnum : HasDerivAt (fun s ↦ -(x - c * s - x₀) ^ 2) (2 * c * (x - c * t - x₀)) t := by
    have hlin : HasDerivAt (fun s ↦ x - c * s - x₀) (-c) t :=
      ((((hasDerivAt_id' t).const_mul c).const_sub x).sub_const x₀).congr_deriv (by ring)
    exact (hlin.pow 2).neg.congr_deriv (by ring)
  have hden_d : HasDerivAt (fun s ↦ δ ^ 2 + 4 * α * s) (4 * α) t :=
    (((hasDerivAt_id t).const_mul (4 * α)).const_add (δ ^ 2)).congr_deriv (by ring)
  have ht := (((hq_d.const_mul A).mul (hnum.div hden_d hw.ne').exp).const_add u₀
    ).congr_of_eventuallyEq (f₁ := fun s ↦ adeExact u₀ A x₀ c α δ x s)
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [adeExact_apply, diffusionExact_apply]; rfl)
  have hx : ∀ y, deriv (fun z ↦ adeExact u₀ A x₀ c α δ z t) y =
      deriv (fun z ↦ diffusionExact u₀ A x₀ α δ z t) (y - c * t) := fun y ↦ by
    have h := (hasDerivAt_diffusionExact_x u₀ A x₀ α δ t (y - c * t)).comp y
      ((hasDerivAt_id' y).sub_const (c * t))
    rw [show (fun z ↦ adeExact u₀ A x₀ c α δ z t) =
        (fun z ↦ diffusionExact u₀ A x₀ α δ z t) ∘ (fun z ↦ z - c * t) from
      funext fun z ↦ adeExact_apply .., h.deriv,
      (hasDerivAt_diffusionExact_x u₀ A x₀ α δ t (y - c * t)).deriv, mul_one]
  have hxx : deriv (fun y ↦ deriv (fun z ↦ adeExact u₀ A x₀ c α δ z t) y) x =
      deriv (fun y ↦ deriv (fun z ↦ diffusionExact u₀ A x₀ α δ z t) y) (x - c * t) := by
    rw [show (fun y ↦ deriv (fun z ↦ adeExact u₀ A x₀ c α δ z t) y) = fun y ↦
      deriv (fun z ↦ diffusionExact u₀ A x₀ α δ z t) (y - c * t) from funext hx]
    have h := ((hasDerivAt_diffusionExact_xx u₀ A x₀ α δ t (x - c * t)).comp x
      ((hasDerivAt_id' x).sub_const (c * t))).congr_deriv (mul_one _)
    simpa [Function.comp_def] using
      h.deriv.trans (hasDerivAt_diffusionExact_xx u₀ A x₀ α δ t (x - c * t)).deriv.symm
  rw [ht.deriv, hx x, hxx, (hasDerivAt_diffusionExact_x u₀ A x₀ α δ t (x - c * t)).deriv,
    (hasDerivAt_diffusionExact_xx u₀ A x₀ α δ t (x - c * t)).deriv]
  simp only [Pi.div_apply]
  have hS2 : Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) ^ 2 = δ ^ 2 / (δ ^ 2 + 4 * α * t) := by
    rw [Real.sq_sqrt hq.le, hden_eq, one_div_div]
  generalize Real.sqrt (1 / (1 + 4 * α * t / δ ^ 2)) = S at hs_ne hS2 ⊢
  generalize Real.exp (-(x - c * t - x₀) ^ 2 / (δ ^ 2 + 4 * α * t)) = E
  field_simp [hs_ne, hden, hw.ne', hδ2.ne']
  rw [hS2]; field_simp [hw.ne', hδ2.ne']; ring

/-- `diffusionExact` solves the 1D diffusion equation `∂ₜ u = α ∂ₓₓ u`. -/
theorem diffusionExact_solves_diffusion (u₀ A x₀ α : ℝ) {δ x t : ℝ}
    (hδ : δ ≠ 0) (hw : 0 < δ ^ 2 + 4 * α * t) :
    deriv (fun s ↦ diffusionExact u₀ A x₀ α δ x s) t =
      α * deriv (fun y ↦ deriv (fun z ↦ diffusionExact u₀ A x₀ α δ z t) y) x := by
  simpa [adeExact_apply] using adeExact_solves_ade u₀ A x₀ 0 α hδ hw

/-- Nonnegative-time corollary for `0 < α` and `δ ≠ 0`. -/
theorem diffusionExact_solves_diffusion_of_nonneg (u₀ A x₀ : ℝ) {α δ x t : ℝ}
    (hα : 0 < α) (hδ : δ ≠ 0) (ht : 0 ≤ t) :
    deriv (fun s ↦ diffusionExact u₀ A x₀ α δ x s) t =
      α * deriv (fun y ↦ deriv (fun z ↦ diffusionExact u₀ A x₀ α δ z t) y) x :=
  diffusionExact_solves_diffusion u₀ A x₀ α hδ
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (by positivity))

/-- Gaussian diffusion test case (`u₀ = 1, A = 0.01, x₀ = 0.5, δ = 0.1, α = 0.01`), including
initial data, PDE satisfaction, and Knudsen numbers for `a = 0.5, 2`. -/
theorem diffusion_paper_testcase (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    diffusionExact 1 0.01 0.5 0.01 0.1 x 0 =
        1 + 0.01 * Real.exp (-(x - 0.5) ^ 2 / 0.1 ^ 2) ∧
      deriv (fun s ↦ diffusionExact 1 0.01 0.5 0.01 0.1 x s) t =
        0.01 * deriv (fun y ↦ deriv (fun z ↦ diffusionExact 1 0.01 0.5 0.01 0.1 z t) y) x ∧
      scalarKnudsen 0.01 0.5 0.1 = 0.2 ∧ scalarKnudsen 0.01 2 0.1 = 0.05 := by
  refine ⟨diffusionExact_zero _ _ _ _ _ x,
    diffusionExact_solves_diffusion_of_nonneg 1 0.01 0.5 (by norm_num) (by norm_num) ht,
    by rw [scalarKnudsen_apply]; norm_num, by rw [scalarKnudsen_apply]; norm_num⟩

/-- Under `c ≠ 0`, `|c| < a`, `0 < α`, and `0 < δ`, `scalarKnudsen α a δ < α / (|c| * δ)`. -/
theorem scalarKnudsen_lt_of_subcharacteristic {c a α δ : ℝ}
    (hc : c ≠ 0) (hsub : |c| < a) (hα : 0 < α) (hδ : 0 < δ) :
    scalarKnudsen α a δ < α / (|c| * δ) := by
  rw [scalarKnudsen_apply]
  exact div_lt_div_of_pos_left hα (mul_pos (abs_pos.mpr hc) hδ) (mul_lt_mul_of_pos_right hsub hδ)

/-- Subcharacteristic Knudsen bound `|10| < a → scalarKnudsen 0.01 a 0.1 < 0.01`. -/
theorem ade_paper_knudsen_bound {a : ℝ} (hsub : |(10 : ℝ)| < a) :
    scalarKnudsen 0.01 a 0.1 < 0.01 := by
  have h := scalarKnudsen_lt_of_subcharacteristic (by norm_num : (10 : ℝ) ≠ 0) hsub
    (by norm_num : (0 : ℝ) < 0.01) (by norm_num : (0 : ℝ) < 0.1)
  rw [scalarKnudsen_apply]; norm_num at h ⊢; exact h

/-- Relation `c * dt / dx = (c / a) * (a * dt / dx)` between convective and kinetic CFL numbers,
and exact Knudsen and convective CFL values (`λ = 1, 0.8, 2`) for `c = 10, α = 0.01, δ = 0.1`
at `a = 12` and `a = 100`. -/
theorem ade_paper_cfl_table (c dt dx : ℝ) {a : ℝ} (ha : a ≠ 0) :
    c * dt / dx = (c / a) * (a * dt / dx) ∧
      (scalarKnudsen 0.01 12 0.1 = 1 / 120 ∧ ((10 : ℝ) / 12) * 1 = 5 / 6 ∧
        ((10 : ℝ) / 12) * 0.8 = 2 / 3 ∧ ((10 : ℝ) / 12) * 2 = 5 / 3) ∧
      (scalarKnudsen 0.01 100 0.1 = 0.001 ∧ ((10 : ℝ) / 100) * 1 = 0.1 ∧
        ((10 : ℝ) / 100) * 0.8 = 0.08 ∧ ((10 : ℝ) / 100) * 2 = 0.2) := by
  refine ⟨by field_simp [ha], ?_⟩; simp only [scalarKnudsen_apply]; norm_num

end DiffusionAndADE

/-! ### Section 5.4.1: Viscous Burgers Steady Shock -/

section ViscousBurgersSteadyShock

/-- Steady shock solution `u(x) = -(2 * α / δ) * tanh((x - L / 2) / δ)` of `u ∂ₓ u = α ∂ₓₓ u`. -/
noncomputable def burgersSteadyShock (α δ L x : ℝ) : ℝ :=
  -(2 * α / δ) * Real.tanh ((x - L / 2) / δ)

lemma burgersSteadyShock_def (α δ L x : ℝ) :
    burgersSteadyShock α δ L x = -(2 * α / δ) * Real.tanh ((x - L / 2) / δ) := by rfl

@[simp, grind =]
lemma burgersSteadyShock_apply (α δ L x : ℝ) :
    burgersSteadyShock α δ L x = -(2 * α / δ) * Real.tanh ((x - L / 2) / δ) := by rfl

private lemma hasDerivAt_burgersSteadyShock (α δ L x : ℝ) :
    HasDerivAt (burgersSteadyShock α δ L)
      (-(2 * α / δ) * ((1 - Real.tanh ((x - L / 2) / δ) ^ 2) * (1 / δ))) x := by
  simp_rw [show burgersSteadyShock α δ L = fun y ↦ -(2 * α / δ) * Real.tanh ((y - L / 2) / δ)
    from funext fun y ↦ burgersSteadyShock_apply α δ L y]
  have hz : HasDerivAt (fun y ↦ (y - L / 2) / δ) (1 / δ) x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const (L / 2)).div_const δ
  have ht := (Real.hasDerivAt_tanh ((x - L / 2) / δ)).comp x hz
  rw [← Real.one_sub_tanh_sq] at ht
  exact ht.const_mul (-(2 * α / δ))

/-- `burgersSteadyShock α δ L` satisfies `u ∂ₓ u = α ∂ₓₓ u` and `∂ₓ (u^2 / 2) = α ∂ₓₓ u`. -/
theorem burgersSteadyShock_solves_ode (α : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (L x : ℝ) :
    let u := burgersSteadyShock α δ L
    u x * deriv u x = α * deriv (deriv u) x ∧
      deriv (fun y ↦ u y ^ 2 / 2) x = α * deriv (deriv u) x := by
  intro u
  have hd1 : ∀ y, deriv u y = -(2 * α / δ ^ 2) * (1 - Real.tanh ((y - L / 2) / δ) ^ 2) := by
    intro y; rw [(hasDerivAt_burgersSteadyShock α δ L y).deriv]; field_simp [hδ]
  have hd2 : HasDerivAt (deriv u)
      (-(2 * α / δ ^ 2) * (-(2 * Real.tanh ((x - L / 2) / δ) *
        (1 - Real.tanh ((x - L / 2) / δ) ^ 2) * (1 / δ)))) x := by
    rw [show deriv u = fun y ↦ -(2 * α / δ ^ 2) * (1 - Real.tanh ((y - L / 2) / δ) ^ 2)
      from funext hd1]
    have hz : HasDerivAt (fun y ↦ (y - L / 2) / δ) (1 / δ) x := by
      simpa [one_div] using ((hasDerivAt_id x).sub_const (L / 2)).div_const δ
    have ht := (Real.hasDerivAt_tanh ((x - L / 2) / δ)).comp x hz
    rw [← Real.one_sub_tanh_sq] at ht
    exact ((ht.pow 2).const_sub 1).const_mul (-(2 * α / δ ^ 2))
      |>.congr_deriv (by simp only [Function.comp_apply]; ring)
  have hode : u x * deriv u x = α * deriv (deriv u) x := by
    rw [hd1 x, hd2.deriv]; simp only [u, burgersSteadyShock_apply]; field_simp [hδ]
  have hu := hasDerivAt_burgersSteadyShock α δ L x
  have hflux : HasDerivAt (fun y ↦ u y ^ 2 / 2) (u x * deriv u x) x :=
    ((hu.pow 2).div_const 2).congr_deriv (by rw [hu.deriv]; ring)
  exact ⟨hode, hflux.deriv.trans hode⟩

/-- Boundary values and `0.2` closeness (`tanh 50`) for `burgersSteadyShock` at
`α = 0.001, δ = 0.01, L = 1`. -/
theorem burgersSteadyShock_paper_boundary :
    burgersSteadyShock 0.001 0.01 1 0 = 0.2 * Real.tanh 50 ∧
      burgersSteadyShock 0.001 0.01 1 1 = -(0.2 * Real.tanh 50) ∧
      |burgersSteadyShock 0.001 0.01 1 0 - 0.2| ≤ 0.4 * Real.exp (-100) ∧
      |burgersSteadyShock 0.001 0.01 1 1 - (-0.2)| ≤ 0.4 * Real.exp (-100) := by
  have h0 : burgersSteadyShock 0.001 0.01 1 0 = 0.2 * Real.tanh 50 := by
    rw [burgersSteadyShock_apply, show ((0 - 1 / 2) / 0.01 : ℝ) = -50 by norm_num, Real.tanh_neg]
    norm_num
  have h1 : burgersSteadyShock 0.001 0.01 1 1 = -(0.2 * Real.tanh 50) := by
    rw [burgersSteadyShock_apply, show ((1 - 1 / 2) / 0.01 : ℝ) = 50 by norm_num]; norm_num
  have hbound : 0.2 * (1 - Real.tanh 50) ≤ 0.4 * Real.exp (-100) := by
    have hle := Real.one_sub_tanh_le 50; norm_num at hle; linarith
  have hlt1 : Real.tanh 50 < 1 := Real.tanh_lt_one 50
  exact ⟨h0, h1, by rw [h0, abs_of_nonpos (by linarith)]; linarith,
    by rw [h1, abs_of_nonneg (by linarith)]; linarith⟩

end ViscousBurgersSteadyShock

/-! ### Section 5.4.2: General Cole–Hopf Theorem and Benton–Platzman Solution -/

section ColeHopfAndBentonPlatzman

/-- Cole–Hopf transformation `u(x, t) = c - 2 * α * ∂ₓ θ(x, t) / θ(x, t)`. -/
noncomputable def coleHopfTransform (c α : ℝ) (θ : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  c - 2 * α * deriv (fun y ↦ θ (y, t)) x / θ (x, t)

lemma coleHopfTransform_def (c α : ℝ) (θ : ℝ × ℝ → ℝ) (x t : ℝ) :
    coleHopfTransform c α θ x t = c - 2 * α * deriv (fun y ↦ θ (y, t)) x / θ (x, t) := by rfl

@[simp, grind =]
lemma coleHopfTransform_apply (c α : ℝ) (θ : ℝ × ℝ → ℝ) (x t : ℝ) :
    coleHopfTransform c α θ x t = c - 2 * α * deriv (fun y ↦ θ (y, t)) x / θ (x, t) := by rfl

private lemma coleHopf_algebra (c α θ θx θt θxx θxt θxxx : ℝ) (hθ : θ ≠ 0)
    (hADE : θt + c * θx = α * θxx) (hADEx : θxt + c * θxx - α * θxxx = 0) :
    -2 * α * (θxt * θ - θx * θt) / θ ^ 2 +
        (c - 2 * α * θx / θ) * (-2 * α * (θxx * θ - θx ^ 2) / θ ^ 2) =
      α * (-2 * α * ((θxxx * θ - θxx * θx) * θ ^ 2 -
        (θxx * θ - θx ^ 2) * (2 * θ * θx)) / (θ ^ 2) ^ 2) := by
  have ht : θt = α * θxx - c * θx := by linarith
  have hxt : θxt = α * θxxx - c * θxx := by linarith
  rw [ht, hxt]; field_simp [hθ]; ring

/-- **General Cole–Hopf theorem**: if `θ : ℝ × ℝ → ℝ` is `C^3` and strictly positive on an open
set `U ⊆ ℝ × ℝ` and solves `∂ₜ θ + c ∂ₓ θ = α ∂ₓₓ θ` on `U`, then `u = coleHopfTransform c α θ`
solves the viscous Burgers equation `∂ₜ u + u ∂ₓ u = α ∂ₓₓ u` on `U`. -/
theorem coleHopf_solves_viscousBurgers (c α : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {θ : ℝ × ℝ → ℝ} (hθ : ContDiffOn ℝ 3 θ U) (hθpos : ∀ p ∈ U, 0 < θ p)
    (hADE : ∀ p ∈ U, deriv (fun s ↦ θ (p.1, s)) p.2 + c * deriv (fun y ↦ θ (y, p.2)) p.1 =
      α * deriv (fun y ↦ deriv (fun z ↦ θ (z, p.2)) y) p.1)
    {x t : ℝ} (hxt : (x, t) ∈ U) :
    let u := coleHopfTransform c α θ
    deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x =
      α * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
  intro u
  set Dθ := fderiv ℝ θ
  set DDθ := fderiv ℝ Dθ
  set e₁ : ℝ × ℝ := (1, 0)
  set e₂ : ℝ × ℝ := (0, 1)
  have hθ_at : ∀ q ∈ U, ContDiffAt ℝ 3 θ q := fun q hq ↦ hθ.contDiffAt (hU.mem_nhds hq)
  have hDθ_at : ∀ q ∈ U, ContDiffAt ℝ 2 Dθ q := fun q hq ↦
    (hθ_at q hq).fderiv_right (by norm_num)
  have hDDθ_at : ∀ q ∈ U, ContDiffAt ℝ 1 DDθ q := fun q hq ↦
    (hDθ_at q hq).fderiv_right (by norm_num)
  have hline_x : ∀ y s : ℝ, HasDerivAt (fun z : ℝ ↦ (z, s)) e₁ y := fun y s ↦
    (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
  have hline_t : ∀ y s : ℝ, HasDerivAt (fun r : ℝ ↦ (y, r)) e₂ s := fun y s ↦
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have hslice_x : ∀ q ∈ U, HasDerivAt (fun y ↦ θ (y, q.2)) (Dθ q e₁) q.1 := fun q hq ↦ by
    simpa [Function.comp_def] using
      ((hθ_at q hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 (hline_x q.1 q.2)
  have hslice_t : ∀ q ∈ U, HasDerivAt (fun s ↦ θ (q.1, s)) (Dθ q e₂) q.2 := fun q hq ↦ by
    simpa [Function.comp_def] using
      ((hθ_at q hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2 (hline_t q.1 q.2)
  have hD_eval : ∀ q ∈ U, ∀ v : ℝ × ℝ, HasFDerivAt (fun p ↦ Dθ p v) ((DDθ q).flip v) q :=
    fun q hq v ↦ by
      simpa using ((hDθ_at q hq).differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hasFDerivAt_const v q)
  have hD_slice_x : ∀ y s, (y, s) ∈ U → ∀ v : ℝ × ℝ,
      HasDerivAt (fun z ↦ Dθ (z, s) v) (DDθ (y, s) e₁ v) y := fun y s hys v ↦ by
    simpa [Function.comp_def] using (hD_eval (y, s) hys v).comp_hasDerivAt y (hline_x y s)
  have hD_slice_t : ∀ y s, (y, s) ∈ U → ∀ v : ℝ × ℝ,
      HasDerivAt (fun r ↦ Dθ (y, r) v) (DDθ (y, s) e₂ v) s := fun y s hys v ↦ by
    simpa [Function.comp_def] using (hD_eval (y, s) hys v).comp_hasDerivAt s (hline_t y s)
  have hisOpen_x : IsOpen {y : ℝ | (y, t) ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  have hisOpen_t : IsOpen {s : ℝ | (x, s) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hθx_ev : ∀ᶠ y in 𝓝 x, deriv (fun z ↦ θ (z, t)) y = Dθ (y, t) e₁ :=
    Filter.Eventually.mono (hisOpen_x.mem_nhds hxt) fun y hy ↦ (hslice_x (y, t) hy).deriv
  have hθt_ev : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ θ (y, s)) t = Dθ (y, t) e₂ :=
    Filter.Eventually.mono (hisOpen_x.mem_nhds hxt) fun y hy ↦ (hslice_t (y, t) hy).deriv
  have hθx_t_ev : ∀ᶠ s in 𝓝 t, deriv (fun z ↦ θ (z, s)) x = Dθ (x, s) e₁ :=
    Filter.Eventually.mono (hisOpen_t.mem_nhds hxt) fun s hs ↦ (hslice_x (x, s) hs).deriv
  have hθxx_ev : ∀ᶠ y in 𝓝 x,
      deriv (fun z ↦ deriv (fun w ↦ θ (w, t)) z) y = DDθ (y, t) e₁ e₁ := by
    filter_upwards [hisOpen_x.mem_nhds hxt] with y hy
    have hev : (fun z ↦ deriv (fun w ↦ θ (w, t)) z) =ᶠ[𝓝 y] fun z ↦ Dθ (z, t) e₁ :=
      Filter.Eventually.mono (hisOpen_x.mem_nhds hy) fun z hz ↦ (hslice_x (z, t) hz).deriv
    exact ((hD_slice_x y t hy e₁).congr_of_eventuallyEq hev).deriv
  have hD1_x : HasDerivAt (fun y ↦ Dθ (y, t) e₁) (DDθ (x, t) e₁ e₁) x :=
    hD_slice_x x t hxt e₁
  have hD1_t : HasDerivAt (fun s ↦ Dθ (x, s) e₁) (DDθ (x, t) e₂ e₁) t :=
    hD_slice_t x t hxt e₁
  have hD2_x : HasDerivAt (fun y ↦ Dθ (y, t) e₂) (DDθ (x, t) e₁ e₂) x :=
    hD_slice_x x t hxt e₂
  have hsymm : DDθ (x, t) e₂ e₁ = DDθ (x, t) e₁ e₂ :=
    (hθ_at (x, t) hxt).isSymmSndFDerivAt (by norm_num) e₂ e₁
  have hDD_diff : DifferentiableAt ℝ (fun p ↦ DDθ p e₁ e₁) (x, t) :=
    ((((hDDθ_at (x, t) hxt).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const e₁ (x, t))).clm_apply (hasFDerivAt_const e₁ (x, t))).differentiableAt
  set θₓₓₓ : ℝ := fderiv ℝ (fun p ↦ DDθ p e₁ e₁) (x, t) e₁
  have hDD_x : HasDerivAt (fun y ↦ DDθ (y, t) e₁ e₁) θₓₓₓ x := by
    simpa [Function.comp_def, θₓₓₓ] using hDD_diff.hasFDerivAt.comp_hasDerivAt x (hline_x x t)
  have hADE_pt := hADE (x, t) hxt
  rw [hθt_ev.self_of_nhds, hθx_ev.self_of_nhds, hθxx_ev.self_of_nhds] at hADE_pt
  have hADE_ev : (fun y ↦ Dθ (y, t) e₂ + c * Dθ (y, t) e₁ - α * DDθ (y, t) e₁ e₁) =ᶠ[𝓝 x]
      fun _ ↦ 0 := by
    filter_upwards [hisOpen_x.mem_nhds hxt, hθx_ev, hθt_ev, hθxx_ev] with y hy hx' ht' hxx'
    have hy0 := hADE (y, t) hy; rw [ht', hx', hxx'] at hy0; linarith
  have hADE_x : DDθ (x, t) e₁ e₂ + c * DDθ (x, t) e₁ e₁ - α * θₓₓₓ = 0 :=
    (((hD2_x.add (hD1_x.const_mul c)).sub (hDD_x.const_mul α)).congr_of_eventuallyEq
      hADE_ev.symm).deriv.symm.trans (by simp)
  have hθ_x := hslice_x (x, t) hxt
  have hθ_t := hslice_t (x, t) hxt
  have hu_t : HasDerivAt (fun s ↦ u x s)
      (-2 * α * (DDθ (x, t) e₂ e₁ * θ (x, t) - Dθ (x, t) e₁ * Dθ (x, t) e₂) /
        θ (x, t) ^ 2) t := by
    have hev : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ c - 2 * α * Dθ (x, s) e₁ / θ (x, s) :=
      hθx_t_ev.mono fun s hs ↦ by simp [u, coleHopfTransform_apply, hs]
    exact (((hD1_t.const_mul (2 * α)).div hθ_t (hθpos (x, t) hxt).ne').const_sub c
      |>.congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hu_x_fun : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ u z t)
      (-2 * α * (DDθ (y, t) e₁ e₁ * θ (y, t) - Dθ (y, t) e₁ ^ 2) / θ (y, t) ^ 2) y := by
    filter_upwards [hisOpen_x.mem_nhds hxt] with y hy
    have hev : (fun z ↦ u z t) =ᶠ[𝓝 y] fun z ↦ c - 2 * α * Dθ (z, t) e₁ / θ (z, t) :=
      Filter.Eventually.mono (hisOpen_x.mem_nhds hy) fun z hz ↦ by
        simp [u, coleHopfTransform_apply, (hslice_x (z, t) hz).deriv]
    have hD1_y : HasDerivAt (fun z ↦ Dθ (z, t) e₁) (DDθ (y, t) e₁ e₁) y :=
      hD_slice_x y t hy e₁
    exact (((hD1_y.const_mul (2 * α)).div (hslice_x (y, t) hy) (hθpos (y, t) hy).ne').const_sub c
      |>.congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hu_xx : HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y)
      (-2 * α * ((θₓₓₓ * θ (x, t) - DDθ (x, t) e₁ e₁ * Dθ (x, t) e₁) * θ (x, t) ^ 2 -
        (DDθ (x, t) e₁ e₁ * θ (x, t) - Dθ (x, t) e₁ ^ 2) *
          (2 * θ (x, t) * Dθ (x, t) e₁)) / (θ (x, t) ^ 2) ^ 2) x := by
    have hnum : HasDerivAt (fun y ↦ DDθ (y, t) e₁ e₁ * θ (y, t) - Dθ (y, t) e₁ ^ 2)
        (θₓₓₓ * θ (x, t) - DDθ (x, t) e₁ e₁ * Dθ (x, t) e₁) x :=
      ((hDD_x.mul hθ_x).sub (hD1_x.pow 2)).congr_deriv (by ring)
    have hden : HasDerivAt (fun y ↦ θ (y, t) ^ 2) (2 * θ (x, t) * Dθ (x, t) e₁) x :=
      (hθ_x.pow 2).congr_deriv (by ring)
    exact (((hnum.const_mul (-2 * α)).div hden (pow_ne_zero 2 (hθpos (x, t) hxt).ne')
      ).congr_of_eventuallyEq (hu_x_fun.mono fun y hy ↦ hy.deriv)).congr_deriv (by ring)
  rw [hu_t.deriv, hu_x_fun.self_of_nhds.deriv, hu_xx.deriv]
  simp only [u, coleHopfTransform_apply, hθx_ev.self_of_nhds]
  rw [hsymm]
  exact coleHopf_algebra c α (θ (x, t)) (Dθ (x, t) e₁) (Dθ (x, t) e₂) (DDθ (x, t) e₁ e₁)
    (DDθ (x, t) e₁ e₂) θₓₓₓ (hθpos (x, t) hxt).ne' hADE_pt hADE_x

/-- Benton–Platzman series coefficient `a_n = (-1)^n I_n(-1 / (4 π α))`. -/
noncomputable def bentonPlatzmanCoeff (α : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Real.besselI n (-1 / (4 * π * α))

lemma bentonPlatzmanCoeff_def (α : ℝ) (n : ℕ) :
    bentonPlatzmanCoeff α n = (-1 : ℝ) ^ n * Real.besselI n (-1 / (4 * π * α)) := by rfl

@[simp, grind =]
lemma bentonPlatzmanCoeff_apply (α : ℝ) (n : ℕ) :
    bentonPlatzmanCoeff α n = (-1 : ℝ) ^ n * Real.besselI n (-1 / (4 * π * α)) := by rfl

/-- Parity identity `(-1)^n I_n(-κ) = I_n(κ)` for natural orders `n`. -/
theorem neg_one_pow_mul_besselI_neg (n : ℕ) (κ : ℝ) :
    (-1 : ℝ) ^ n * Real.besselI n (-κ) = Real.besselI n κ := by
  refine ((Real.hasSum_besselI_natCast n (-κ)).mul_left ((-1 : ℝ) ^ n)).unique ?_
  convert Real.hasSum_besselI_natCast n κ using 2 with j
  rw [neg_div, neg_eq_neg_one_mul (κ / 2), mul_pow]
  have hp : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (2 * j + n) = 1 := by
    rw [← pow_add, show n + (2 * j + n) = 2 * (j + n) by ring, pow_mul]; norm_num
  calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (2 * j + n) * (κ / 2) ^ (2 * j + n) / (j ! * (j + n)!))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (2 * j + n)) * ((κ / 2) ^ (2 * j + n) / (j ! * (j + n)!)) :=
        by ring
    _ = (κ / 2) ^ (2 * j + n) / (j ! * (j + n)!) := by rw [hp, one_mul]

/-- Simplified form `bentonPlatzmanCoeff α n = I_n(1 / (4 π α))`. -/
theorem bentonPlatzmanCoeff_eq_besselI (α : ℝ) (n : ℕ) :
    bentonPlatzmanCoeff α n = Real.besselI n (1 / (4 * π * α)) := by
  rw [bentonPlatzmanCoeff_apply, show (-1 / (4 * π * α) : ℝ) = -(1 / (4 * π * α)) by ring]
  exact neg_one_pow_mul_besselI_neg n (1 / (4 * π * α))

/-- Uniform exponential bound `|I_n(κ)| ≤ exp |κ|` via `integral_exp_mul_cos_mul_cos`. -/
theorem abs_besselI_natCast_le_exp (n : ℕ) (κ : ℝ) : |Real.besselI n κ| ≤ Real.exp |κ| := by
  have hint : 2 * π * Real.besselI n κ =
      ∫ θ in -π..π, Real.exp (κ * Real.cos θ) * Real.cos (n * θ) :=
    (Real.integral_exp_mul_cos_mul_cos κ n).symm
  have hnorm : ‖∫ θ in -π..π, Real.exp (κ * Real.cos θ) * Real.cos (n * θ)‖ ≤
      Real.exp |κ| * |π - -π| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (κ * Real.cos θ) * |Real.cos (n * θ)|
        ≤ Real.exp (κ * Real.cos θ) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ ≤ Real.exp |κ| := by
          rw [mul_one]; exact Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_cos_le_one θ)
  rw [← hint, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos,
    show |π - -π| = 2 * π by rw [abs_of_pos (by linarith [Real.pi_pos])]; ring,
    mul_comm (Real.exp |κ|)] at hnorm
  exact le_of_mul_le_mul_left hnorm Real.two_pi_pos

/-- Power-series factorial bound `|I_n(κ)| ≤ (|κ| / 2)^n / n! * exp((|κ| / 2)^2)`. -/
theorem abs_besselI_natCast_le_pow_div_factorial (n : ℕ) (κ : ℝ) :
    |Real.besselI n κ| ≤ (|κ| / 2) ^ n / (n !) * Real.exp ((|κ| / 2) ^ 2) := by
  have hseries := Real.hasSum_besselI_natCast n κ
  have hbound : ∀ j : ℕ, ‖(κ / 2) ^ (2 * j + n) / (j ! * (j + n)!)‖ ≤
      ((|κ| / 2) ^ n / (n !)) * (((|κ| / 2) ^ 2) ^ j / (j !)) := fun j ↦ by
    have hjpos : (0 : ℝ) < j ! := by exact_mod_cast j.factorial_pos
    have hnpos : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    have hpos : (0 : ℝ) < (j ! : ℝ) * ((j + n)! : ℝ) := by
      exact_mod_cast Nat.mul_pos j.factorial_pos (j + n).factorial_pos
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hpos]
    have hfac : (n ! : ℝ) * (j ! : ℝ) ≤ ((j + n)! : ℝ) := by
      have h1 : 1 * (j ! * n !) ≤ (j + n).choose n * (j ! * n !) :=
        Nat.mul_le_mul_right _ (Nat.choose_pos (Nat.le_add_left n j))
      rw [one_mul, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial, mul_comm j !] at h1
      exact_mod_cast h1
    rw [pow_add, pow_mul]
    calc ((|κ| / 2) ^ 2) ^ j * (|κ| / 2) ^ n / (j ! * (j + n)!)
        ≤ ((|κ| / 2) ^ 2) ^ j * (|κ| / 2) ^ n / (j ! * (n ! * j !)) := by gcongr
      _ ≤ ((|κ| / 2) ^ 2) ^ j * (|κ| / 2) ^ n / (j ! * (n ! * 1)) := by
          gcongr; exact_mod_cast Nat.factorial_pos j
      _ = ((|κ| / 2) ^ n / (n !)) * (((|κ| / 2) ^ 2) ^ j / (j !)) := by ring
  have hsum_exp : HasSum (fun j : ℕ ↦ ((|κ| / 2) ^ n / (n !)) * (((|κ| / 2) ^ 2) ^ j / (j !)))
      (((|κ| / 2) ^ n / (n !)) * Real.exp ((|κ| / 2) ^ 2)) :=
    (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((|κ| / 2) ^ 2)).mul_left _
  have hsum_abs : Summable fun j : ℕ ↦ ‖(κ / 2) ^ (2 * j + n) / (j ! * (j + n)!)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_exp.summable
  calc |Real.besselI n κ| = ‖∑' j : ℕ, (κ / 2) ^ (2 * j + n) / (j ! * (j + n)!)‖ := by
        rw [Real.norm_eq_abs, hseries.tsum_eq]
    _ ≤ ∑' j : ℕ, ‖(κ / 2) ^ (2 * j + n) / (j ! * (j + n)!)‖ := norm_tsum_le_tsum_norm hsum_abs
    _ ≤ ∑' j : ℕ, ((|κ| / 2) ^ n / (n !)) * (((|κ| / 2) ^ 2) ^ j / (j !)) :=
        hsum_abs.tsum_le_tsum hbound hsum_exp.summable
    _ = (|κ| / 2) ^ n / (n !) * Real.exp ((|κ| / 2) ^ 2) := hsum_exp.tsum_eq

/-- Summability of `n ↦ |I_n(κ)|` over `ℕ`. -/
theorem summable_abs_besselI_natCast (κ : ℝ) : Summable fun n : ℕ ↦ |Real.besselI n κ| :=
  .of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ abs_besselI_natCast_le_pow_div_factorial n κ)
    ((Real.summable_pow_div_factorial (|κ| / 2)).mul_right (Real.exp ((|κ| / 2) ^ 2)))

private lemma summable_abs_besselI_int (κ : ℝ) : Summable fun n : ℤ ↦ |Real.besselI n.natAbs κ| :=
  summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simp only [Int.natAbs_natCast]; exact summable_abs_besselI_natCast κ,
     by simp only [Int.natAbs_neg, Int.natAbs_natCast]; exact summable_abs_besselI_natCast κ⟩

/-- Cole–Hopf potential `θ(x, t)` for the Benton–Platzman sinusoidal viscous Burgers solution. -/
noncomputable def bentonPlatzmanTheta (α x t : ℝ) : ℝ :=
  bentonPlatzmanCoeff α 0 + 2 * ∑' n : ℕ, bentonPlatzmanCoeff α (n + 1) *
    Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
      Real.cos (2 * π * (n + 1 : ℝ) * (x - 0.5 * t))

lemma bentonPlatzmanTheta_def (α x t : ℝ) :
    bentonPlatzmanTheta α x t = bentonPlatzmanCoeff α 0 + 2 * ∑' n : ℕ,
      bentonPlatzmanCoeff α (n + 1) * Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
        Real.cos (2 * π * (n + 1 : ℝ) * (x - 0.5 * t)) := by rfl

@[simp, grind =]
lemma bentonPlatzmanTheta_apply (α x t : ℝ) :
    bentonPlatzmanTheta α x t = bentonPlatzmanCoeff α 0 + 2 * ∑' n : ℕ,
      bentonPlatzmanCoeff α (n + 1) * Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
        Real.cos (2 * π * (n + 1 : ℝ) * (x - 0.5 * t)) := by rfl

/-- Benton–Platzman exact solution of the viscous Burgers equation via Cole–Hopf transform. -/
noncomputable def bentonPlatzmanSol (α x t : ℝ) : ℝ :=
  0.5 - 2 * α * deriv (fun y ↦ bentonPlatzmanTheta α y t) x / bentonPlatzmanTheta α x t

lemma bentonPlatzmanSol_def (α x t : ℝ) : bentonPlatzmanSol α x t =
    0.5 - 2 * α * deriv (fun y ↦ bentonPlatzmanTheta α y t) x /
      bentonPlatzmanTheta α x t := by rfl

@[simp, grind =]
lemma bentonPlatzmanSol_apply (α x t : ℝ) : bentonPlatzmanSol α x t =
    0.5 - 2 * α * deriv (fun y ↦ bentonPlatzmanTheta α y t) x /
      bentonPlatzmanTheta α x t := by rfl

/-- Explicit Fourier–Bessel series formula for the Benton–Platzman viscous Burgers solution. -/
noncomputable def bentonPlatzmanSeriesSol (α x t : ℝ) : ℝ :=
  0.5 + 2 * α * π * (4 * ∑' n : ℕ, (n + 1 : ℝ) * bentonPlatzmanCoeff α (n + 1) *
    Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
      Real.sin (2 * π * (n + 1 : ℝ) * (x - 0.5 * t))) /
    bentonPlatzmanTheta α x t

lemma bentonPlatzmanSeriesSol_def (α x t : ℝ) :
    bentonPlatzmanSeriesSol α x t = 0.5 + 2 * α * π * (4 * ∑' n : ℕ, (n + 1 : ℝ) *
      bentonPlatzmanCoeff α (n + 1) * Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
        Real.sin (2 * π * (n + 1 : ℝ) * (x - 0.5 * t))) / bentonPlatzmanTheta α x t := by rfl

@[simp, grind =]
lemma bentonPlatzmanSeriesSol_apply (α x t : ℝ) :
    bentonPlatzmanSeriesSol α x t = 0.5 + 2 * α * π * (4 * ∑' n : ℕ, (n + 1 : ℝ) *
      bentonPlatzmanCoeff α (n + 1) * Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
        Real.sin (2 * π * (n + 1 : ℝ) * (x - 0.5 * t))) / bentonPlatzmanTheta α x t := by rfl

private lemma hasSum_besselI_fourier_exp_cos (κ y : ℝ) :
    HasSum (fun n : ℤ ↦ (Real.besselI n.natAbs κ : ℂ) *
      Complex.exp (n * y * Complex.I)) (Real.exp (κ * Real.cos y) : ℂ) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let g : C(AddCircle (2 * π), ℂ) :=
    ⟨fun θ ↦ (Real.exp (κ * Real.cos_periodic.lift θ) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (Real.continuous_cos.quotient_liftOn' _)))⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff g n = (Real.besselI n.natAbs κ : ℂ) := fun n ↦ by
    have hI := Real.integral_exp_mul_cos_sub_mul_fourier (0 : AddCircle (2 * π)) κ (-n)
    simp only [sub_zero, fourier_eval_zero, one_mul, Int.natAbs_neg] at hI
    rw [← hI]; simp only [fourierCoeff, smul_eq_mul, g, ContinuousMap.coe_mk]
    congr 1; ext θ; ring
  have hsum : Summable (fourierCoeff g) :=
    .of_norm_bounded (summable_abs_besselI_int κ) fun n ↦ by
      rw [hcoeff n, Complex.norm_real, Real.norm_eq_abs]
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (y : AddCircle (2 * π))
  simp_rw [hcoeff, smul_eq_mul, fourier_coe_apply] at hpt
  simp only [g, ContinuousMap.coe_mk, Function.Periodic.lift_coe] at hpt
  refine hpt.congr_fun fun n ↦ ?_; congr 2
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

private lemma tsum_int_besselI_cos_eq (κ z : ℝ) (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1)
    (hw0 : w 0 = 1) :
    (∑' n : ℤ, Real.besselI n.natAbs κ * w n.natAbs * Real.cos (2 * π * n * z)) =
      Real.besselI 0 κ + 2 * ∑' n : ℕ, Real.besselI (n + 1) κ * w (n + 1) *
        Real.cos (2 * π * (n + 1 : ℝ) * z) := by
  let F : ℤ → ℝ := fun n ↦ Real.besselI n.natAbs κ * w n.natAbs * Real.cos (2 * π * n * z)
  have hsum : Summable F := .of_norm_bounded (summable_abs_besselI_int κ) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |Real.besselI n.natAbs κ| * |w n.natAbs| * |Real.cos (2 * π * n * z)|
        ≤ |Real.besselI n.natAbs κ| * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hw _) (abs_nonneg _))
            (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = |Real.besselI n.natAbs κ| := by ring
  have hpos : Summable (fun n : ℕ ↦ F (n + 1)) :=
    hsum.comp_injective fun a b h ↦ by omega
  have hneg : Summable (fun n : ℕ ↦ F (-(n + 1))) :=
    hsum.comp_injective fun a b h ↦ by omega
  change ∑' n : ℤ, F n = _
  rw [tsum_of_add_one_of_neg_add_one hpos hneg]
  have h1 : (∑' n : ℕ, F (n + 1)) = ∑' n : ℕ,
      Real.besselI (n + 1) κ * w (n + 1) * Real.cos (2 * π * (n + 1 : ℝ) * z) := by
    congr 1; ext n
    have hn : (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
    simp only [F, hn, Int.natAbs_natCast, Int.cast_natCast, Nat.cast_add (R := ℝ),
      Nat.cast_one (R := ℝ)]
  have h2 : (∑' n : ℕ, F (-(n + 1))) = ∑' n : ℕ,
      Real.besselI (n + 1) κ * w (n + 1) * Real.cos (2 * π * (n + 1 : ℝ) * z) := by
    congr 1; ext n
    have hn : (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
    simp only [F, hn, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast,
      Nat.cast_add (R := ℝ), Nat.cast_one (R := ℝ), mul_neg, neg_mul, Real.cos_neg]
  have h0 : F 0 = Real.besselI 0 κ := by simp [F, hw0]
  rw [h1, h2, h0]
  ring

/-- At `t = 0`, `bentonPlatzmanTheta α x 0 = exp((1 / (4 π α)) * cos(2π x))` via Fourier
convergence on `AddCircle (2π)`. -/
theorem bentonPlatzmanTheta_zero (α x : ℝ) :
    bentonPlatzmanTheta α x 0 = Real.exp ((1 / (4 * π * α)) * Real.cos (2 * π * x)) := by
  set κ := 1 / (4 * π * α)
  have hsum := Complex.reCLM.hasSum (hasSum_besselI_fourier_exp_cos κ (2 * π * x))
  have hre : HasSum (fun n : ℤ ↦ Real.besselI n.natAbs κ * (1 : ℝ) * Real.cos (2 * π * n * x))
      (Real.exp (κ * Real.cos (2 * π * x))) := by
    refine hsum.congr_fun fun n ↦ ?_
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, mul_one]
    rw [show (n : ℂ) * ((2 * π * x : ℝ) : ℂ) * Complex.I =
        ((2 * π * n * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [← hre.tsum_eq, tsum_int_besselI_cos_eq κ x (fun _ ↦ 1) (fun _ ↦ by norm_num) rfl]
  simp only [bentonPlatzmanTheta_apply, bentonPlatzmanCoeff_eq_besselI, Nat.cast_zero,
    Nat.cast_add, Nat.cast_one, mul_zero, Real.exp_zero, mul_one, sub_zero, κ]

/-- Initial condition at `t = 0`: `bentonPlatzmanSol α x 0 = 0.5 + sin(2π x)` for `α ≠ 0`. -/
theorem bentonPlatzmanSol_zero {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    bentonPlatzmanSol α x 0 = 0.5 + Real.sin (2 * π * x) := by
  rw [bentonPlatzmanSol_apply, bentonPlatzmanTheta_zero,
    show (fun y ↦ bentonPlatzmanTheta α y 0) =
      fun y ↦ Real.exp ((1 / (4 * π * α)) * Real.cos (2 * π * y)) from
      funext fun y ↦ bentonPlatzmanTheta_zero α y]
  have hd : HasDerivAt (fun y ↦ Real.exp ((1 / (4 * π * α)) * Real.cos (2 * π * y)))
      (Real.exp ((1 / (4 * π * α)) * Real.cos (2 * π * x)) *
        ((1 / (4 * π * α)) * (-Real.sin (2 * π * x) * (2 * π)))) x := by
    simpa [mul_assoc] using (((hasDerivAt_id x).const_mul (2 * π)).cos.const_mul
      (1 / (4 * π * α))).exp
  rw [hd.deriv]
  have hexp_ne : Real.exp ((1 / (4 * π * α)) * Real.cos (2 * π * x)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp_ne, Real.pi_ne_zero, hα]; ring

/-- Gaussian heat-kernel integral representation of `bentonPlatzmanTheta` for `0 < α`, `0 < t`. -/
theorem bentonPlatzmanTheta_eq_gaussianIntegral {α x t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    bentonPlatzmanTheta α x t = (Real.sqrt (4 * π * α * t))⁻¹ *
      ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * α * t)) *
        Real.exp ((1 / (4 * π * α)) * Real.cos (2 * π * (x - 0.5 * t - y))) := by
  set κ := 1 / (4 * π * α)
  set z := x - 0.5 * t
  set b := 1 / (4 * α * t)
  have hb : 0 < b := by positivity
  have hbre : 0 < (b : ℂ).re := by simpa [Complex.ofReal_re] using hb
  have hsqrt_pos : 0 < Real.sqrt (4 * π * α * t) := Real.sqrt_pos.mpr (by positivity)
  let F : ℤ → ℝ → ℂ := fun n y ↦
    (Real.besselI n.natAbs κ : ℂ) * Complex.exp (2 * π * Complex.I * n * z) *
      (Complex.exp (Complex.I * (-2 * π * n) * y) * Complex.exp (-b * (y : ℂ) ^ 2))
  have hF_sum : ∀ y : ℝ, HasSum (fun n : ℤ ↦ F n y)
      ((Real.exp (-y ^ 2 / (4 * α * t)) * Real.exp (κ * Real.cos (2 * π * (z - y))) : ℝ) : ℂ) :=
    fun y ↦ by
      have hs := (hasSum_besselI_fourier_exp_cos κ (2 * π * (z - y))).mul_right
        (Real.exp (-y ^ 2 / (4 * α * t)) : ℂ)
      rw [← Complex.ofReal_mul, mul_comm (Real.exp (κ * _))] at hs
      refine hs.congr_fun fun n ↦ ?_
      have hexp_eq : Complex.exp (-b * (y : ℂ) ^ 2) =
          (Real.exp (-y ^ 2 / (4 * α * t)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1
        simp only [b]; push_cast; ring
      have hexp_c : Complex.exp (2 * π * Complex.I * n * z) *
          Complex.exp (Complex.I * (-2 * π * n) * y) =
          Complex.exp (n * (2 * π * (z - y) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [F, hexp_eq]
      calc (Real.besselI n.natAbs κ : ℂ) * Complex.exp (2 * π * Complex.I * n * z) *
            (Complex.exp (Complex.I * (-2 * π * n) * y) * (Real.exp (-y ^ 2 / (4 * α * t)) : ℂ))
          = (Real.besselI n.natAbs κ : ℂ) *
              (Complex.exp (2 * π * Complex.I * n * z) *
                Complex.exp (Complex.I * (-2 * π * n) * y)) *
              (Real.exp (-y ^ 2 / (4 * α * t)) : ℂ) := by ring
        _ = (Real.besselI n.natAbs κ : ℂ) *
              Complex.exp (n * (2 * π * (z - y) : ℝ) * Complex.I) *
              (Real.exp (-y ^ 2 / (4 * α * t)) : ℂ) := by rw [hexp_c]
  have hF_int : ∀ n : ℤ, Integrable (F n) := fun n ↦ by
    refine ((integrable_exp_neg_mul_sq hb).mono'
      ((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable ?_).const_mul _
    filter_upwards with y
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [norm_mul, show Complex.I * (-2 * π * n) * y = (((-2 * π * n * y : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, norm_cexp_neg_mul_sq,
      Complex.ofReal_re]
  have hF_norm_sum : Summable fun n : ℤ ↦ ∫ y : ℝ, ‖F n y‖ := by
    have hnorm : ∀ n : ℤ, ∫ y : ℝ, ‖F n y‖ = |Real.besselI n.natAbs κ| * Real.sqrt (π / b) :=
      fun n ↦ by
        rw [show (fun y : ℝ ↦ ‖F n y‖) = fun y ↦ |Real.besselI n.natAbs κ| * Real.exp (-b * y ^ 2)
            from funext fun y ↦ by
              simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              rw [show 2 * π * Complex.I * n * z = (((2 * π * n * z : ℝ) : ℂ) * Complex.I)
                  by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
                show Complex.I * (-2 * π * n) * y = (((-2 * π * n * y : ℝ) : ℂ) * Complex.I)
                  by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
                norm_cexp_neg_mul_sq, Complex.ofReal_re], integral_const_mul, integral_gaussian]
    simp_rw [hnorm]; exact (summable_abs_besselI_int κ).mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  rw [show (fun y : ℝ ↦ ∑' n : ℤ, F n y) = fun y : ℝ ↦
      ((Real.exp (-y ^ 2 / (4 * α * t)) * Real.exp (κ * Real.cos (2 * π * (z - y))) : ℝ) : ℂ)
      from funext fun y ↦ (hF_sum y).tsum_eq, integral_complex_ofReal] at hswap
  have hterm : ∀ n : ℤ, ∫ y : ℝ, F n y = (Real.besselI n.natAbs κ : ℂ) *
      Complex.exp (2 * π * Complex.I * n * z) *
        (Real.sqrt (4 * π * α * t) * Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t)) := fun n ↦ by
    simp only [F, integral_const_mul, fourierIntegral_gaussian hbre (-2 * π * n)]
    congr 2
    · rw [show (π : ℂ) / (b : ℂ) = ((π / b : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
        ← Real.sqrt_eq_rpow, show π / b = 4 * π * α * t by simp only [b]; field_simp]
    · rw [Complex.ofReal_exp]; congr 1
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      simp only [b]; push_cast; field_simp [hαc, htc]; ring
  simp_rw [hterm] at hswap
  have hre : Complex.reCLM (∑' n : ℤ, (Real.besselI n.natAbs κ : ℂ) *
      Complex.exp (2 * π * Complex.I * n * z) *
        (Real.sqrt (4 * π * α * t) * Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t))) =
      ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * α * t)) * Real.exp (κ * Real.cos (2 * π * (z - y))) := by
    rw [hswap]; simp
  have hre_sum : Summable fun n : ℤ ↦ (Real.besselI n.natAbs κ : ℂ) *
      Complex.exp (2 * π * Complex.I * n * z) *
        (Real.sqrt (4 * π * α * t) * Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t)) := by
    refine .of_norm_bounded ((summable_abs_besselI_int κ).mul_left (Real.sqrt (4 * π * α * t)))
      fun n ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 2 * π * Complex.I * n * z = (((2 * π * n * z : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_le : Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t) ≤ 1 := by
      have hnonneg : 0 ≤ 4 * π ^ 2 * α * (n : ℝ) ^ 2 * t := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    calc |Real.besselI n.natAbs κ| *
          (Real.sqrt (4 * π * α * t) * Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t))
        ≤ |Real.besselI n.natAbs κ| * (Real.sqrt (4 * π * α * t) * 1) := by gcongr
      _ = Real.sqrt (4 * π * α * t) * |Real.besselI n.natAbs κ| := by ring
  rw [Complex.reCLM.map_tsum hre_sum] at hre
  have hre_term : ∀ n : ℤ, Complex.reCLM ((Real.besselI n.natAbs κ : ℂ) *
      Complex.exp (2 * π * Complex.I * n * z) *
        (Real.sqrt (4 * π * α * t) * Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t))) =
      Real.sqrt (4 * π * α * t) * (Real.besselI n.natAbs κ *
        Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t) * Real.cos (2 * π * n * z)) := fun n ↦ by
    simp only [Complex.reCLM_apply]
    rw [mul_right_comm, show (Real.besselI n.natAbs κ : ℂ) *
        ((Real.sqrt (4 * π * α * t) : ℂ) * Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t)) =
        ((Real.besselI n.natAbs κ * Real.sqrt (4 * π * α * t) *
          Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul,
      show 2 * π * Complex.I * n * z = (((2 * π * n * z : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    ring
  simp_rw [hre_term, tsum_mul_left] at hre
  have hsplit := tsum_int_besselI_cos_eq κ z
    (fun k : ℕ ↦ Real.exp (-4 * π ^ 2 * α * (k : ℝ) ^ 2 * t))
    (fun k ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      have h0 : 0 ≤ 4 * π ^ 2 * α * (k : ℝ) ^ 2 * t := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith))
    (by simp)
  have hmul : Real.sqrt (4 * π * α * t) * bentonPlatzmanTheta α x t =
      ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * α * t)) * Real.exp (κ * Real.cos (2 * π * (z - y))) := by
    rw [← hre]
    congr 1
    rw [show (fun n : ℤ ↦ Real.besselI n.natAbs κ *
        Real.exp (-4 * π ^ 2 * α * (n : ℝ) ^ 2 * t) * Real.cos (2 * π * n * z)) = fun n : ℤ ↦
        Real.besselI n.natAbs κ * Real.exp (-4 * π ^ 2 * α * (n.natAbs : ℝ) ^ 2 * t) *
          Real.cos (2 * π * n * z) from
      funext fun n ↦ by rcases n.natAbs_eq with h | h <;> rw [h] <;> simp, hsplit]
    simp only [bentonPlatzmanTheta_apply, bentonPlatzmanCoeff_eq_besselI, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, κ, z]
  rw [← hmul, inv_mul_cancel_left₀ hsqrt_pos.ne']

/-- Minimum-principle strict positivity `0 < bentonPlatzmanTheta α x t` for `0 < α` and
`0 ≤ t`. -/
theorem bentonPlatzmanTheta_pos {α : ℝ} (hα : 0 < α) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < bentonPlatzmanTheta α x t := by
  set κ := 1 / (4 * π * α)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bentonPlatzmanTheta_zero]; exact Real.exp_pos _
  · rw [bentonPlatzmanTheta_eq_gaussianIntegral hα ht_pos]
    have hsqrt_pos : 0 < Real.sqrt (4 * π * α * t) := Real.sqrt_pos.mpr (by positivity)
    refine mul_pos (inv_pos.mpr hsqrt_pos) ?_
    have hlow : ∀ y : ℝ, Real.exp (-|κ|) * Real.exp (-(1 / (4 * α * t)) * y ^ 2) ≤
        Real.exp (-y ^ 2 / (4 * α * t)) *
          Real.exp (κ * Real.cos (2 * π * (x - 0.5 * t - y))) := fun y ↦ by
      rw [show -(1 / (4 * α * t)) * y ^ 2 = -y ^ 2 / (4 * α * t) by ring,
        mul_comm (Real.exp (-|κ|))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hneg := neg_abs_le (κ * Real.cos (2 * π * (x - 0.5 * t - y)))
      rw [abs_mul] at hneg
      exact (neg_le_neg
        (mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_cos_le_one _))).trans hneg
    have hi_low :
        Integrable fun y : ℝ ↦ Real.exp (-|κ|) * Real.exp (-(1 / (4 * α * t)) * y ^ 2) :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    have hi_rhs : Integrable fun y : ℝ ↦
        Real.exp (-y ^ 2 / (4 * α * t)) *
          Real.exp (κ * Real.cos (2 * π * (x - 0.5 * t - y))) := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * α * t))).const_mul
        (Real.exp |κ|)).mono' ((Real.continuous_exp.comp (by fun_prop)).mul
        (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (by positivity), mul_comm (Real.exp |κ|),
        show -(1 / (4 * α * t)) * y ^ 2 = -y ^ 2 / (4 * α * t) by ring]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      exact (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_cos_le_one _)
    have hint_pos : 0 < ∫ y : ℝ, Real.exp (-|κ|) * Real.exp (-(1 / (4 * α * t)) * y ^ 2) := by
      rw [integral_const_mul, integral_gaussian]; positivity
    exact hint_pos.trans_le (integral_mono hi_low hi_rhs hlow)

/-! #### Smoothness, ADE Verification, and Burgers PDE for `bentonPlatzmanSol` -/

private noncomputable def trigTerm (α : ℝ) (A B : ℕ → ℝ) (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * q.2) *
    (A n * Real.cos (2 * π * (n + 1 : ℝ) * (q.1 - 0.5 * q.2)) +
      B n * Real.sin (2 * π * (n + 1 : ℝ) * (q.1 - 0.5 * q.2)))

private noncomputable def trigHeatSeries (α : ℝ) (A B : ℕ → ℝ) (x t : ℝ) : ℝ :=
  ∑' n : ℕ, trigTerm α A B n (x, t)

private def PolyBound (A B : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, ∀ n : ℕ, |A n| ≤ C * (n + 1 : ℝ) ^ k ∧ |B n| ≤ C * (n + 1 : ℝ) ^ k

private lemma summable_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (C : ℝ) (M : ℕ) :
    Summable fun n : ℕ ↦ C * (n + 1 : ℝ) ^ M * Real.exp (-c * (n + 1 : ℝ) ^ 2) := by
  have hbd : ∀ n : ℕ, ‖C * (n + 1 : ℝ) ^ M * Real.exp (-c * (n + 1 : ℝ) ^ 2)‖ ≤
      |C| * (((M + 2)!) : ℝ) / c ^ (M + 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := fun n ↦ by
    have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by norm_cast; omega
    have hexp := Real.pow_div_factorial_le_exp (c * (n + 1 : ℝ) ^ 2) (by positivity) (M + 2)
    have hfac_pos : (0 : ℝ) < ((M + 2)!) := by exact_mod_cast (M + 2).factorial_pos
    have hre : Real.exp (-c * (n + 1 : ℝ) ^ 2) ≤
        (((M + 2)!) : ℝ) / (c * (n + 1 : ℝ) ^ 2) ^ (M + 2) := by
      rw [show -c * (n + 1 : ℝ) ^ 2 = -(c * (n + 1 : ℝ) ^ 2) by ring, Real.exp_neg,
        le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
      exact (div_le_iff₀ hfac_pos).mp hexp
    have hpow : (n + 1 : ℝ) ^ M * (n + 1 : ℝ) ^ 2 ≤ ((n + 1 : ℝ) ^ 2) ^ (M + 2) := by
      rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hn (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) ^ M),
      abs_of_pos (Real.exp_pos _)]
    calc |C| * (n + 1 : ℝ) ^ M * Real.exp (-c * (n + 1 : ℝ) ^ 2)
        ≤ |C| * (n + 1 : ℝ) ^ M * ((((M + 2)!) : ℝ) / (c * (n + 1 : ℝ) ^ 2) ^ (M + 2)) := by
          gcongr
      _ = |C| * (((M + 2)!) : ℝ) / c ^ (M + 2) *
            ((n + 1 : ℝ) ^ M / ((n + 1 : ℝ) ^ 2) ^ (M + 2)) := by
          rw [mul_pow]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ |C| * (((M + 2)!) : ℝ) / c ^ (M + 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
          gcongr; rw [div_le_iff₀ (by positivity)]
          calc (n + 1 : ℝ) ^ M = ((n + 1 : ℝ) ^ M * (n + 1 : ℝ) ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
                field_simp
            _ ≤ ((n + 1 : ℝ) ^ 2) ^ (M + 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by gcongr
            _ = ((n + 1 : ℝ) ^ 2)⁻¹ * ((n + 1 : ℝ) ^ 2) ^ (M + 2) := by ring
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  exact .of_norm_bounded (hs.mul_left _) hbd

private lemma polyBound_dx {A B : ℕ → ℝ} (h : PolyBound A B) :
    PolyBound (fun n ↦ 2 * π * (n + 1 : ℝ) * B n) (fun n ↦ -(2 * π * (n + 1 : ℝ) * A n)) := by
  rcases h with ⟨C, k, hAB⟩
  refine ⟨2 * π * max C 0, k + 1, fun n ↦ ?_⟩
  have hA : |A n| ≤ max C 0 * (n + 1 : ℝ) ^ k :=
    (hAB n).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hB : |B n| ≤ max C 0 * (n + 1 : ℝ) ^ k :=
    (hAB n).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact ⟨by rw [abs_mul, abs_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring),
         by rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq (by ring)⟩

private lemma polyBound_dt (α : ℝ) {A B : ℕ → ℝ} (h : PolyBound A B) :
    PolyBound (fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * A n - π * (n + 1 : ℝ) * B n)
      (fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * B n + π * (n + 1 : ℝ) * A n) := by
  rcases h with ⟨C, k, hAB⟩
  refine ⟨(4 * π ^ 2 * |α| + π) * max C 0, k + 2, fun n ↦ ?_⟩
  have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by norm_cast; omega
  have hA : |A n| ≤ max C 0 * (n + 1 : ℝ) ^ k :=
    (hAB n).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hB : |B n| ≤ max C 0 * (n + 1 : ℝ) ^ k :=
    (hAB n).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h12 : (n + 1 : ℝ) * (n + 1 : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 2) := by
    rw [show (n + 1 : ℝ) ^ (k + 2) = (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ k by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hcomb : ∀ x y : ℝ, |x| ≤ max C 0 * (n + 1 : ℝ) ^ k → |y| ≤ max C 0 * (n + 1 : ℝ) ^ k →
      4 * π ^ 2 * |α| * (n + 1 : ℝ) ^ 2 * |x| + π * (n + 1 : ℝ) * |y| ≤
        (4 * π ^ 2 * |α| + π) * max C 0 * (n + 1 : ℝ) ^ (k + 2) := fun x y hx hy ↦ by
    have h1 : 4 * π ^ 2 * |α| * (n + 1 : ℝ) ^ 2 * |x| ≤
        4 * π ^ 2 * |α| * max C 0 * (n + 1 : ℝ) ^ (k + 2) :=
      (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)
    have h2 : π * (n + 1 : ℝ) * |y| ≤ π * max C 0 * (n + 1 : ℝ) ^ (k + 2) :=
      (mul_le_mul_of_nonneg_left hy (by positivity)).trans
        ((mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq' (by ring))
    linarith
  have hn_pos : 0 < (n + 1 : ℝ) := by positivity
  constructor
  · calc |-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * A n - π * (n + 1 : ℝ) * B n|
        ≤ |-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * A n| + |π * (n + 1 : ℝ) * B n| := abs_sub _ _
      _ = 4 * π ^ 2 * |α| * (n + 1 : ℝ) ^ 2 * |A n| + π * (n + 1 : ℝ) * |B n| := by
          simp [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
      _ ≤ _ := hcomb (A n) (B n) hA hB
  · calc |-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * B n + π * (n + 1 : ℝ) * A n|
        ≤ |-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * B n| + |π * (n + 1 : ℝ) * A n| := abs_add_le _ _
      _ = 4 * π ^ 2 * |α| * (n + 1 : ℝ) ^ 2 * |B n| + π * (n + 1 : ℝ) * |A n| := by
          simp [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
      _ ≤ _ := hcomb (B n) (A n) hB hA

private lemma abs_trig_comb_le (a b θ : ℝ) : |a * Real.cos θ + b * Real.sin θ| ≤ |a| + |b| := by
  calc |a * Real.cos θ + b * Real.sin θ|
      ≤ |a * Real.cos θ| + |b * Real.sin θ| := abs_add_le _ _
    _ = |a| * |Real.cos θ| + |b| * |Real.sin θ| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * 1 + |b| * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = |a| + |b| := by ring

private lemma summable_trigHeatSeries {α : ℝ} (hα : 0 < α) {A B : ℕ → ℝ} (hAB : PolyBound A B)
    (x : ℝ) {t : ℝ} (ht : 0 < t) : Summable fun n : ℕ ↦ trigTerm α A B n (x, t) := by
  rcases hAB with ⟨C, k, hbd⟩
  refine .of_norm_bounded (summable_pow_mul_exp_neg_sq (by positivity : 0 < 4 * π ^ 2 * α * t)
      (2 * max C 0) k) fun n ↦ ?_
  have hA : |A n| ≤ max C 0 * (n + 1 : ℝ) ^ k :=
    (hbd n).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hB : |B n| ≤ max C 0 * (n + 1 : ℝ) ^ k :=
    (hbd n).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  simp only [trigTerm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
        |A n * Real.cos _ + B n * Real.sin _|
      ≤ Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) * (2 * max C 0 * (n + 1 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ((abs_trig_comb_le ..).trans (by linarith)) (Real.exp_pos _).le
    _ = 2 * max C 0 * (n + 1 : ℝ) ^ k * Real.exp (-(4 * π ^ 2 * α * t) * (n + 1 : ℝ) ^ 2) := by
        ring_nf

private lemma opNorm_smul_fst_add_smul_snd_le (a b : ℝ) :
    ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Real.norm_eq_abs]
  calc |a * v.1 + b * v.2| ≤ |a| * |v.1| + |b| * |v.2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |a| * ‖v‖ + |b| * ‖v‖ := add_le_add
        (mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _))
    _ = (|a| + |b|) * ‖v‖ := by ring

private lemma hasFDerivAt_trigTerm (α : ℝ) (A B : ℕ → ℝ) (n : ℕ) (q : ℝ × ℝ) :
    HasFDerivAt (trigTerm α A B n)
      (trigTerm α (fun m ↦ 2 * π * (m + 1 : ℝ) * B m)
          (fun m ↦ -(2 * π * (m + 1 : ℝ) * A m)) n q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        trigTerm α (fun m ↦ -4 * π ^ 2 * α * (m + 1 : ℝ) ^ 2 * A m - π * (m + 1 : ℝ) * B m)
          (fun m ↦ -4 * π ^ 2 * α * (m + 1 : ℝ) ^ 2 * B m + π * (m + 1 : ℝ) * A m) n q •
          ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hsnd : HasFDerivAt (fun r : ℝ × ℝ ↦ r.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have hphi : HasFDerivAt (fun r : ℝ × ℝ ↦ 2 * π * (n + 1 : ℝ) * (r.1 - 0.5 * r.2))
      ((2 * π * (n + 1 : ℝ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ -
        (0.5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    refine ((hasFDerivAt_fst.sub (hsnd.const_mul (0.5 : ℝ))).const_mul
      (2 * π * (n + 1 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
  have hexp : HasFDerivAt (fun r : ℝ × ℝ ↦ Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * r.2))
      ((Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * q.2) *
        (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hsnd.const_mul (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2)).exp).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring)
  refine (hexp.mul ((hphi.cos.const_mul (A n)).add (hphi.sin.const_mul (B n)))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [trigTerm, add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.add_apply]
  ring

private lemma hasFDerivAt_trigHeatSeries {α : ℝ} (hα : 0 < α) {A B : ℕ → ℝ} (hAB : PolyBound A B)
    {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) (hp : p ∈ (Set.univ ×ˢ Set.Ioi δ : Set (ℝ × ℝ))) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ trigHeatSeries α A B q.1 q.2)
      (trigHeatSeries α (fun n ↦ 2 * π * (n + 1 : ℝ) * B n)
        (fun n ↦ -(2 * π * (n + 1 : ℝ) * A n)) p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        trigHeatSeries α (fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * A n - π * (n + 1 : ℝ) * B n)
          (fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * B n + π * (n + 1 : ℝ) * A n) p.1 p.2 •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let Ax : ℕ → ℝ := fun n ↦ 2 * π * (n + 1 : ℝ) * B n
  let Bx : ℕ → ℝ := fun n ↦ -(2 * π * (n + 1 : ℝ) * A n)
  let At : ℕ → ℝ := fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * A n - π * (n + 1 : ℝ) * B n
  let Bt : ℕ → ℝ := fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * B n + π * (n + 1 : ℝ) * A n
  let dterm : ℕ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun n q ↦
    trigTerm α Ax Bx n q • ContinuousLinearMap.fst ℝ ℝ ℝ +
      trigTerm α At Bt n q • ContinuousLinearMap.snd ℝ ℝ ℝ
  rcases polyBound_dx hAB with ⟨Cx, kx, hbdx⟩
  rcases polyBound_dt α hAB with ⟨Ct, kt, hbdt⟩
  let M := max kx kt
  let Ctot := 2 * max Cx 0 + 2 * max Ct 0
  let u : ℕ → ℝ := fun n ↦
    Ctot * (n + 1 : ℝ) ^ M * Real.exp (-(4 * π ^ 2 * α * δ) * (n + 1 : ℝ) ^ 2)
  have hu_sum : Summable u :=
    summable_pow_mul_exp_neg_sq (by positivity : 0 < 4 * π ^ 2 * α * δ) Ctot M
  have hbd : ∀ n q, q ∈ (Set.univ ×ˢ Set.Ioi δ : Set (ℝ × ℝ)) → ‖dterm n q‖ ≤ u n := by
    intro n q hq
    have hq2 : δ < q.2 := hq.2
    have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by norm_cast; omega
    have hexp_le : Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * q.2) ≤
        Real.exp (-(4 * π ^ 2 * α * δ) * (n + 1 : ℝ) ^ 2) := by
      have hc0 : 0 ≤ 4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 := by positivity
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hb_term : ∀ (f g : ℕ → ℝ) (Cf : ℝ) (kf : ℕ), kf ≤ M →
        (|f n| ≤ Cf * (n + 1 : ℝ) ^ kf ∧ |g n| ≤ Cf * (n + 1 : ℝ) ^ kf) →
        |trigTerm α f g n q| ≤
          2 * max Cf 0 * (n + 1 : ℝ) ^ M * Real.exp (-(4 * π ^ 2 * α * δ) * (n + 1 : ℝ) ^ 2) := by
      intro f g Cf kf hkf hfg
      have h1 : |f n| ≤ max Cf 0 * (n + 1 : ℝ) ^ M :=
        hfg.1.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hn hkf)
          (by positivity) (by positivity))
      have h2 : |g n| ≤ max Cf 0 * (n + 1 : ℝ) ^ M :=
        hfg.2.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hn hkf)
          (by positivity) (by positivity))
      simp only [trigTerm, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * q.2) *
            |f n * Real.cos _ + g n * Real.sin _|
          ≤ Real.exp (-(4 * π ^ 2 * α * δ) * (n + 1 : ℝ) ^ 2) *
              (2 * max Cf 0 * (n + 1 : ℝ) ^ M) :=
            mul_le_mul hexp_le ((abs_trig_comb_le ..).trans (by linarith)) (abs_nonneg _)
              (Real.exp_pos _).le
        _ = 2 * max Cf 0 * (n + 1 : ℝ) ^ M * Real.exp (-(4 * π ^ 2 * α * δ) * (n + 1 : ℝ) ^ 2) :=
            by ring
    calc ‖dterm n q‖ ≤ |trigTerm α Ax Bx n q| + |trigTerm α At Bt n q| :=
          opNorm_smul_fst_add_smul_snd_le _ _
      _ ≤ u n := by
          simp only [u, Ctot, add_mul]
          exact add_le_add (hb_term Ax Bx Cx kx (le_max_left _ _) (hbdx n))
            (hb_term At Bt Ct kt (le_max_right _ _) (hbdt n))
  have hmem0 : ((0 : ℝ), δ + 1) ∈ (Set.univ ×ˢ Set.Ioi δ : Set (ℝ × ℝ)) :=
    ⟨Set.mem_univ 0, show δ < δ + 1 by linarith⟩
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu_sum (isOpen_univ.prod isOpen_Ioi)
    (convex_univ.prod (convex_Ioi δ)).isPreconnected (fun n q _ ↦ hasFDerivAt_trigTerm α A B n q)
    hbd hmem0 (summable_trigHeatSeries hα hAB 0 (by linarith)) hp
  have hp2 : 0 < p.2 := hδ.trans hp.2
  have hsumX := summable_trigHeatSeries hα (polyBound_dx hAB) p.1 hp2
  have hsumT := summable_trigHeatSeries hα (polyBound_dt α hAB) p.1 hp2
  have htsum_eq : ∑' n : ℕ, dterm n p =
      trigHeatSeries α Ax Bx p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        trigHeatSeries α At Bt p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp only [dterm, trigHeatSeries]
    rw [(hsumX.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).tsum_add
        (hsumT.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)),
      hsumX.tsum_smul_const, hsumT.tsum_smul_const]
  simpa only [trigHeatSeries] using htsum_eq ▸ htsum

private lemma contDiffAt_trigHeatSeries (N : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ (A B : ℕ → ℝ), PolyBound A B → ∀ p : ℝ × ℝ, 0 < p.2 →
      ContDiffAt ℝ N (fun q : ℝ × ℝ ↦ trigHeatSeries α A B q.1 q.2) p := by
  induction N with
  | zero =>
    intro A B hAB p hp
    refine contDiffAt_zero.mpr ⟨Set.univ ×ˢ Set.Ioi (p.2 / 2),
      (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨Set.mem_univ p.1, half_lt_self hp⟩, fun q hq ↦ ?_⟩
    exact (hasFDerivAt_trigHeatSeries hα hAB (half_pos hp) q hq).continuousAt.continuousWithinAt
  | succ N ih =>
    intro A B hAB p hp
    push_cast
    rw [contDiffAt_succ_iff_hasFDerivAt]
    let Ax : ℕ → ℝ := fun n ↦ 2 * π * (n + 1 : ℝ) * B n
    let Bx : ℕ → ℝ := fun n ↦ -(2 * π * (n + 1 : ℝ) * A n)
    let At : ℕ → ℝ := fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * A n - π * (n + 1 : ℝ) * B n
    let Bt : ℕ → ℝ := fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * B n + π * (n + 1 : ℝ) * A n
    let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q ↦
      trigHeatSeries α Ax Bx q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        trigHeatSeries α At Bt q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    refine ⟨f', ⟨Set.univ ×ˢ Set.Ioi (p.2 / 2),
      (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨Set.mem_univ p.1, half_lt_self hp⟩,
      fun q hq ↦ hasFDerivAt_trigHeatSeries hα hAB (half_pos hp) q hq⟩, ?_⟩
    exact ((ih Ax Bx (polyBound_dx hAB) p hp).smul contDiffAt_const).add
      ((ih At Bt (polyBound_dt α hAB) p hp).smul contDiffAt_const)

private lemma polyBound_bentonPlatzman (α : ℝ) :
    PolyBound (fun n ↦ bentonPlatzmanCoeff α (n + 1)) 0 := by
  refine ⟨Real.exp |1 / (4 * π * α)|, 0, fun n ↦ ?_⟩
  simp only [pow_zero, mul_one, Pi.zero_apply, abs_zero, Real.exp_pos, le_of_lt, and_true]
  rw [bentonPlatzmanCoeff_eq_besselI]
  exact abs_besselI_natCast_le_exp (n + 1) (1 / (4 * π * α))

private lemma bentonPlatzmanTheta_eq_trigHeatSeries (α : ℝ) :
    (fun q : ℝ × ℝ ↦ bentonPlatzmanTheta α q.1 q.2) = fun q : ℝ × ℝ ↦
      bentonPlatzmanCoeff α 0 +
        2 * trigHeatSeries α (fun n ↦ bentonPlatzmanCoeff α (n + 1)) 0 q.1 q.2 := by
  ext q
  simp only [bentonPlatzmanTheta_apply, trigHeatSeries, trigTerm, Pi.zero_apply, zero_mul,
    add_zero]
  congr 2
  exact tsum_congr fun n ↦ by ring

/-- `bentonPlatzmanTheta α` is `C^3` on the open upper half-plane `Set.univ ×ˢ Set.Ioi 0`. -/
theorem contDiffOn_bentonPlatzmanTheta {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ bentonPlatzmanTheta α p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  intro p hp
  rw [bentonPlatzmanTheta_eq_trigHeatSeries α]
  exact (contDiffAt_const.add
    (contDiffAt_const.mul (contDiffAt_trigHeatSeries 3 hα _ 0 (polyBound_bentonPlatzman α) p
      hp.2))).contDiffWithinAt

/-- `bentonPlatzmanTheta α` solves `∂ₜ θ + 0.5 ∂ₓ θ = α ∂ₓₓ θ` for `0 < α` and `0 < t`. -/
theorem bentonPlatzmanTheta_solves_ade {α : ℝ} (hα : 0 < α) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ bentonPlatzmanTheta α x s) t +
        (0.5 : ℝ) * deriv (fun y ↦ bentonPlatzmanTheta α y t) x =
      α * deriv (fun y ↦ deriv (fun z ↦ bentonPlatzmanTheta α z t) y) x := by
  let A : ℕ → ℝ := fun n ↦ bentonPlatzmanCoeff α (n + 1)
  have hAB : PolyBound A 0 := polyBound_bentonPlatzman α
  let Ax : ℕ → ℝ := fun _ ↦ 0
  let Bx : ℕ → ℝ := fun n ↦ -(2 * π * (n + 1 : ℝ) * A n)
  let At : ℕ → ℝ := fun n ↦ -4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * A n
  let Bt : ℕ → ℝ := fun n ↦ π * (n + 1 : ℝ) * A n
  let Axx : ℕ → ℝ := fun n ↦ 2 * π * (n + 1 : ℝ) * Bx n
  let Bxx : ℕ → ℝ := fun _ ↦ 0
  have hABx : PolyBound Ax Bx := by simpa [Ax, Bx] using polyBound_dx hAB
  have hABt : PolyBound At Bt := by simpa [At, Bt] using polyBound_dt α hAB
  have hline_x : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ (z, t)) (1, 0) y := fun y ↦
    (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
  have hline_t : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hF0 : ∀ y : ℝ, HasFDerivAt (fun q : ℝ × ℝ ↦ bentonPlatzmanTheta α q.1 q.2)
      ((2 * trigHeatSeries α Ax Bx y t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * trigHeatSeries α At Bt y t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (y, t) := fun y ↦ by
    have hf := ((hasFDerivAt_trigHeatSeries hα hAB (half_pos ht) (y, t)
      ⟨Set.mem_univ y, half_lt_self ht⟩).const_mul 2).const_add (bentonPlatzmanCoeff α 0)
    rw [← bentonPlatzmanTheta_eq_trigHeatSeries α] at hf
    refine hf.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Ax, Bx, At, Bt, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.zero_apply, mul_zero, sub_zero]
    ring_nf
  have hx_eq : (fun y ↦ deriv (fun z ↦ bentonPlatzmanTheta α z t) y) =
      fun y ↦ 2 * trigHeatSeries α Ax Bx y t :=
    funext fun y ↦ by
      simpa [Function.comp_def] using ((hF0 y).comp_hasDerivAt y (hline_x y)).deriv
  have ht_deriv :
      deriv (fun s ↦ bentonPlatzmanTheta α x s) t = 2 * trigHeatSeries α At Bt x t := by
    simpa [Function.comp_def] using ((hF0 x).comp_hasDerivAt t hline_t).deriv
  have hxx_deriv : deriv (fun y ↦ deriv (fun z ↦ bentonPlatzmanTheta α z t) y) x =
      2 * trigHeatSeries α Axx Bxx x t := by
    rw [hx_eq]
    have hf := (hasFDerivAt_trigHeatSeries hα hABx (half_pos ht) (x, t)
      ⟨Set.mem_univ x, half_lt_self ht⟩).const_mul 2
    simpa [Function.comp_def, Axx, Bxx, Ax] using (hf.comp_hasDerivAt x (hline_x x)).deriv
  rw [ht_deriv, hxx_deriv, congrFun hx_eq x]
  have hs_t := summable_trigHeatSeries hα hABt x ht
  have hs_x := summable_trigHeatSeries hα hABx x ht
  simp only [trigHeatSeries]
  rw [show (0.5 : ℝ) * (2 * ∑' n : ℕ, trigTerm α Ax Bx n (x, t)) =
      ∑' n : ℕ, (0.5 * 2) * trigTerm α Ax Bx n (x, t) by rw [← mul_assoc, ← tsum_mul_left],
    ← tsum_mul_left, ← tsum_mul_left, ← (hs_t.mul_left 2).tsum_add (hs_x.mul_left _)]
  rw [show (∑' n : ℕ, (2 * trigTerm α At Bt n (x, t) + (0.5 * 2) * trigTerm α Ax Bx n (x, t))) =
      ∑' n : ℕ, (α * 2) * trigTerm α Axx Bxx n (x, t) from
    by congr 1; ext n; simp only [trigTerm, Ax, Bx, At, Bt, Axx, Bxx]; ring,
    tsum_mul_left, tsum_mul_left]
  ring

/-- `bentonPlatzmanSol` solves `∂ₜ u + u ∂ₓ u = α ∂ₓₓ u` for all `0 < α` and `0 < t`. -/
theorem bentonPlatzmanSol_solves_viscousBurgers {α : ℝ} (hα : 0 < α) (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let u := bentonPlatzmanSol α
    deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x =
      α * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
  rw [show bentonPlatzmanSol α = coleHopfTransform 0.5 α (fun p ↦ bentonPlatzmanTheta α p.1 p.2)
    from funext fun y ↦ funext fun s ↦ by simp [bentonPlatzmanSol_apply, coleHopfTransform_apply]]
  exact coleHopf_solves_viscousBurgers 0.5 α (isOpen_univ.prod isOpen_Ioi)
    (contDiffOn_bentonPlatzmanTheta hα) (fun p hp ↦ bentonPlatzmanTheta_pos hα p.1 hp.2.le)
    (fun p hp ↦ bentonPlatzmanTheta_solves_ade hα p.1 hp.2) ⟨Set.mem_univ x, ht⟩

/-- For `0 < α` and `0 < t`, `bentonPlatzmanSol α x t = bentonPlatzmanSeriesSol α x t`. -/
theorem bentonPlatzmanSol_eq_seriesSol {α : ℝ} (hα : 0 < α) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    bentonPlatzmanSol α x t = bentonPlatzmanSeriesSol α x t := by
  let A : ℕ → ℝ := fun n ↦ bentonPlatzmanCoeff α (n + 1)
  have hAB : PolyBound A 0 := polyBound_bentonPlatzman α
  have hf := ((hasFDerivAt_trigHeatSeries hα hAB (half_pos ht) (x, t)
    ⟨Set.mem_univ x, half_lt_self ht⟩).const_mul 2).const_add (bentonPlatzmanCoeff α 0)
  rw [← bentonPlatzmanTheta_eq_trigHeatSeries α] at hf
  have hdx := (hf.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
  have hd : deriv (fun y ↦ bentonPlatzmanTheta α y t) x =
      2 * trigHeatSeries α (fun _ ↦ 0) (fun n ↦ -(2 * π * (n + 1 : ℝ) * A n)) x t := by
    refine hdx.trans ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Pi.zero_apply, mul_zero, mul_one, add_zero]
  rw [bentonPlatzmanSol_apply, bentonPlatzmanSeriesSol_apply, hd]
  simp only [trigHeatSeries, trigTerm, zero_mul, zero_add]
  rw [show (∑' n : ℕ, Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
      (-(2 * π * (n + 1 : ℝ) * A n) * Real.sin (2 * π * (n + 1 : ℝ) * (x - 0.5 * t)))) =
    -(2 * π) * ∑' n : ℕ, (n + 1 : ℝ) * A n * Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
      Real.sin (2 * π * (n + 1 : ℝ) * (x - 0.5 * t)) from by
    rw [← tsum_mul_left]; congr 1; ext n; ring]
  ring

/-- Scaled Benton–Platzman potential using `s * bentonPlatzmanCoeff α n`. -/
noncomputable def bentonPlatzmanThetaScaled (s α x t : ℝ) : ℝ :=
  s * bentonPlatzmanCoeff α 0 + 2 * ∑' n : ℕ, s * bentonPlatzmanCoeff α (n + 1) *
    Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
      Real.cos (2 * π * (n + 1 : ℝ) * (x - 0.5 * t))

lemma bentonPlatzmanThetaScaled_def (s α x t : ℝ) : bentonPlatzmanThetaScaled s α x t =
    s * bentonPlatzmanCoeff α 0 + 2 * ∑' n : ℕ, s * bentonPlatzmanCoeff α (n + 1) *
      Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
        Real.cos (2 * π * (n + 1 : ℝ) * (x - 0.5 * t)) := by rfl

@[simp, grind =]
lemma bentonPlatzmanThetaScaled_apply (s α x t : ℝ) : bentonPlatzmanThetaScaled s α x t =
    s * bentonPlatzmanCoeff α 0 + 2 * ∑' n : ℕ, s * bentonPlatzmanCoeff α (n + 1) *
      Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
        Real.cos (2 * π * (n + 1 : ℝ) * (x - 0.5 * t)) := by rfl

/-- Invariance of `bentonPlatzmanSol` under nonzero scalar rescaling `s * bentonPlatzmanCoeff`. -/
theorem bentonPlatzmanSol_scaled_eq {s : ℝ} (hs : s ≠ 0) (α x t : ℝ) :
    0.5 - 2 * α * deriv (fun y ↦ bentonPlatzmanThetaScaled s α y t) x /
        bentonPlatzmanThetaScaled s α x t = bentonPlatzmanSol α x t := by
  have hθ : ∀ y : ℝ, bentonPlatzmanThetaScaled s α y t = s * bentonPlatzmanTheta α y t :=
    fun y ↦ by
      rw [bentonPlatzmanThetaScaled_apply, bentonPlatzmanTheta_apply, show (∑' n : ℕ,
        s * bentonPlatzmanCoeff α (n + 1) * Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
          Real.cos (2 * π * (n + 1 : ℝ) * (y - 0.5 * t))) = s * ∑' n : ℕ,
        bentonPlatzmanCoeff α (n + 1) * Real.exp (-4 * π ^ 2 * α * (n + 1 : ℝ) ^ 2 * t) *
          Real.cos (2 * π * (n + 1 : ℝ) * (y - 0.5 * t)) from by
        rw [← tsum_mul_left]; congr 1; ext n; ring]
      ring
  rw [show (fun y ↦ bentonPlatzmanThetaScaled s α y t) =
      fun y ↦ s * bentonPlatzmanTheta α y t from funext hθ,
    hθ x, deriv_const_mul_field s, bentonPlatzmanSol_apply]
  field_simp [hs]

/-- Invariance under exponential scaling `Real.exp (-|-1 / (4 * π * α)|)` of `Real.besselI`. -/
theorem bentonPlatzmanSol_expScaled_eq (α x t : ℝ) :
    let s := Real.exp (-|-1 / (4 * π * α)|)
    0.5 - 2 * α * deriv (fun y ↦ bentonPlatzmanThetaScaled s α y t) x /
        bentonPlatzmanThetaScaled s α x t = bentonPlatzmanSol α x t :=
  bentonPlatzmanSol_scaled_eq (Real.exp_pos _).ne' α x t

end ColeHopfAndBentonPlatzman

end Papers.arxiv_2310_08356
