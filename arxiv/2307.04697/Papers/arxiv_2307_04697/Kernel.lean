module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04697.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Memory Kernel Analysis, Half-Line Fourier Transform, and Parameter Witnesses

Analytic consequences of the Gurtin–Pipkin memory kernel hypotheses `(h1)`–`(h4)`, bridge to
`WeightedHistory`, half-line Fourier transform $\widehat{\kappa}(\lambda)$ properties, Section 1
constitutive and spatial-mean harmonic oscillator identities, and concrete non-degenerate witnesses
for the porous thermoelastic system of Ahmima and Fareh (`arXiv:2307.04697`), formalized under
standard Lean axioms.

## Main declarations

* Section 1 constitutive and spatial-mean lemmas: `constitutive_stress_deriv`,
  `constitutive_porosity_force`, `constitutive_entropy_rate`, `spatialMeanModeDeriv`,
  `hasDerivAt_spatialMeanMode`, `deriv_spatialMeanMode_zero`, `spatialMeanMode_ode`,
  `integral_sub_spatialMeanMode_zero`, `integral_sub_spatialMeanMode_eq_zero`.
* Memory kernel analysis (`(h1)`–`(h4)`): `MemoryKernel.κ'_neg`, `MemoryKernel.κ'_nonpos`,
  `MemoryKernel.κ_strictAntiOn`, `MemoryKernel.κ_antitoneOn`, `MemoryKernel.κ_le_mul_exp`,
  `MemoryKernel.tendsto_κ_atTop`, `MemoryKernel.gZero_pos`, `MemoryKernel.integrableOn_κ'`,
  `MemoryKernel.integral_κ'_interval`, `MemoryKernel.integral_κ'_Ioi`,
  `MemoryKernel.integral_neg_κ'_Ioi`, `MemoryKernel.cKappa_pos`, `MemoryKernel.cKappa_le_gZero`.
* Bridge to `WeightedHistory`: `MemoryKernel.toIsWeightedHistoryKernel`,
  `MemoryKernel.toIsExponentialDampingKernel`, `instIsFiniteMeasureWeightedHistoryMeasure`,
  `MemoryKernel.integral_Ioi_κ_eq_gZero`, `MemoryKernel.integral_Ioi_κ_mul_one_sub_exp_eq_cKappa`.
* Half-line Fourier transform: `MemoryKernel.integrableOn_fourierKappa_integrand`,
  `MemoryKernel.fourierKappa_re`, `MemoryKernel.fourierKappa_im`,
  `MemoryKernel.im_fourierKappa_neg`, `MemoryKernel.fourierKappa_ne_zero_of_pos`,
  `MemoryKernel.norm_fourierKappa_le`, `MemoryKernel.tendsto_fourierKappa_atTop`,
  `gammaG_add_mul_fourierKappa_ne_zero`.
* Concrete non-degenerate witnesses: `expMemoryKernel`, `stableMedium`, `gammaZeroMedium`,
  `chiNeZeroMedium`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 1 (`\eqref{aa}`, `\eqref{bb}`, `\eqref{A2}`, `(h1)`–`(h4)`):
  `constitutive_stress_deriv`, `constitutive_porosity_force`, `constitutive_entropy_rate`,
  `spatialMeanMode_ode`, `integral_sub_spatialMeanMode_zero`, `MemoryKernel.gZero_pos`.
* Section 3 ($c_\kappa$): `MemoryKernel.cKappa_pos`, `MemoryKernel.cKappa_le_gZero`.
* Section 4 ($\gamma_g$, $\chi_g$): `stableMedium`, `gammaG_stableMedium`, `chiG_stableMedium`.
* Section 5 ($\widehat{\kappa}(\lambda)$): `MemoryKernel.im_fourierKappa_neg`,
  `MemoryKernel.norm_fourierKappa_le`, `MemoryKernel.tendsto_fourierKappa_atTop`,
  `gammaG_add_mul_fourierKappa_ne_zero`, `gammaZeroMedium`, `chiNeZeroMedium`.

## Formalization Notes

* In Section 1 (`\eqref{A2}` and preceding display), subtracting the spatially constant harmonic
  mode from $\phi(x, t)$ on $(0, \pi)$ requires dividing $I_0 = \int_0^\pi \phi_0(x)\,dx$ and
  $I_1 = \int_0^\pi \phi_1(x)\,dx$ by $\pi$ and scaling the $\sin(\sqrt{\xi / J}\,t)$ coefficient
  by $\sqrt{J / \xi}$ so that $J m''(t) + \xi m(t) = 0$, $m(0) = I_0 / \pi$, $m'(0) = I_1 / \pi$,
  and $\int_0^\pi (\phi_0(x) - m(0))\,dx = 0$ (`spatialMeanMode_ode`, `deriv_spatialMeanMode_zero`,
  `integral_sub_spatialMeanMode_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set WeightedHistory
open scoped ENNReal Topology

/-! ### Section 1: Constitutive Substitution (`\eqref{aa}`–`\eqref{bb}`) and Spatial-Mean Mode -/

/-- Spatial differentiation of the constitutive stress $T = \mu u_x + b \varphi$ yields
$T_x = \mu u_{xx} + b \varphi_x$ (`\eqref{aa}`₁ + `\eqref{bb}`₁ → `\eqref{A1}`₁). -/
theorem constitutive_stress_deriv (P : PorousMedium) {u_x φ : ℝ → ℝ} {u_xx φ_x x : ℝ}
    (hu : HasDerivAt u_x u_xx x) (hφ : HasDerivAt φ φ_x x) :
    HasDerivAt (fun y ↦ stressTensor P (u_x y) (φ y)) (P.μ * u_xx + P.b * φ_x) x := by
  simpa only [stressTensor_apply] using (hu.const_mul P.μ).fun_add (hφ.const_mul P.b)

/-- Substituting $H = \alpha \varphi_x - \beta \theta$ and $G = b u_x + \xi \varphi$ into
$H_x - G$ yields $\alpha \varphi_{xx} - b u_x - \xi \varphi - \beta \theta_x$
(`\eqref{aa}`₂ + `\eqref{bb}`₂,₃ → `\eqref{A1}`₂). -/
theorem constitutive_porosity_force (P : PorousMedium) {φ_x θ u_x φ : ℝ → ℝ} {φ_xx θ_x x : ℝ}
    (hφ : HasDerivAt φ_x φ_xx x) (hθ : HasDerivAt θ θ_x x) :
    deriv (fun y ↦ equilibratedStress P (φ_x y) (θ y)) x -
        equilibratedBodyForce P (u_x x) (φ x) =
      P.α * φ_xx - P.b * u_x x - P.ξ * φ x - P.β * θ_x := by
  have hd : HasDerivAt (fun y ↦ equilibratedStress P (φ_x y) (θ y))
      (P.α * φ_xx - P.β * θ_x) x := by
    simpa only [equilibratedStress_apply] using (hφ.const_mul P.α).fun_sub (hθ.const_mul P.β)
  rw [hd.deriv, equilibratedBodyForce_apply]
  ring

/-- Time differentiation of the volumetric entropy $\rho \eta = -c \theta - \beta \varphi_x$
yields $(\rho \eta)_t = -c \theta_t - \beta \varphi_{xt}$, so $(\rho \eta)_t = q_x$ is equivalent
to $c \theta_t = -q_x - \beta \varphi_{xt}$ (`\eqref{aa}`₃ + `\eqref{bb}`₄ → `\eqref{A1}`₃). -/
theorem constitutive_entropy_rate (P : PorousMedium) {θ φ_x : ℝ → ℝ} {θ_t φ_xt t : ℝ}
    (hθ : HasDerivAt θ θ_t t) (hφ : HasDerivAt φ_x φ_xt t) :
    HasDerivAt (fun s ↦ entropyDensity P (θ s) (φ_x s)) (-P.c * θ_t - P.β * φ_xt) t := by
  simpa only [entropyDensity_apply] using (hθ.const_mul (-P.c)).fun_sub (hφ.const_mul P.β)

/-- Time derivative of `spatialMeanMode`:
$m'(t) = -(I_0 / \pi) \sqrt{\xi / J} \sin(\sqrt{\xi / J}\,t) + (I_1 / \pi) \cos(\sqrt{\xi / J}\,t)$.
-/
def spatialMeanModeDeriv (P : PorousMedium) (I₀ I₁ t : ℝ) : ℝ :=
  -(I₀ / Real.pi) * Real.sqrt (P.ξ / P.J) * Real.sin (Real.sqrt (P.ξ / P.J) * t) +
    (I₁ / Real.pi) * Real.cos (Real.sqrt (P.ξ / P.J) * t)

/-- Definitional formula for `spatialMeanModeDeriv`. -/
theorem spatialMeanModeDeriv_def (P : PorousMedium) (I₀ I₁ t : ℝ) :
    spatialMeanModeDeriv P I₀ I₁ t =
      -(I₀ / Real.pi) * Real.sqrt (P.ξ / P.J) * Real.sin (Real.sqrt (P.ξ / P.J) * t) +
        (I₁ / Real.pi) * Real.cos (Real.sqrt (P.ξ / P.J) * t) := by
  rfl

@[simp]
theorem spatialMeanModeDeriv_zero (P : PorousMedium) (I₀ I₁ : ℝ) :
    spatialMeanModeDeriv P I₀ I₁ 0 = I₁ / Real.pi := by
  simp [spatialMeanModeDeriv_def]

/-- Pointwise time derivative of `spatialMeanMode`. -/
theorem hasDerivAt_spatialMeanMode (P : PorousMedium) (I₀ I₁ t : ℝ) :
    HasDerivAt (spatialMeanMode P I₀ I₁) (spatialMeanModeDeriv P I₀ I₁ t) t := by
  let ω := Real.sqrt (P.ξ / P.J)
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s ↦ (I₀ / Real.pi) * Real.cos (ω * s))
      ((I₀ / Real.pi) * (-Real.sin (ω * t) * ω)) t :=
    hlin.cos.const_mul (I₀ / Real.pi)
  have hsin : HasDerivAt (fun s ↦ (I₁ / Real.pi) * Real.sqrt (P.J / P.ξ) * Real.sin (ω * s))
      ((I₁ / Real.pi) * Real.sqrt (P.J / P.ξ) * (Real.cos (ω * t) * ω)) t :=
    hlin.sin.const_mul ((I₁ / Real.pi) * Real.sqrt (P.J / P.ξ))
  have hprod : Real.sqrt (P.J / P.ξ) * ω = 1 := by
    dsimp [ω]
    rw [← Real.sqrt_mul (div_pos P.hJ P.hξ).le]
    have hmul : P.J / P.ξ * (P.ξ / P.J) = 1 := by field_simp [P.hJ.ne', P.hξ.ne']
    rw [hmul, Real.sqrt_one]
  have hsum := hcos.fun_add hsin
  have hfun : (fun s ↦ (I₀ / Real.pi) * Real.cos (ω * s) +
      (I₁ / Real.pi) * Real.sqrt (P.J / P.ξ) * Real.sin (ω * s)) =
      spatialMeanMode P I₀ I₁ := by
    ext s; rw [spatialMeanMode_def]
  rw [hfun] at hsum
  convert hsum using 1
  rw [spatialMeanModeDeriv_def]
  change -(I₀ / Real.pi) * ω * Real.sin (ω * t) + (I₁ / Real.pi) * Real.cos (ω * t) = _
  calc -(I₀ / Real.pi) * ω * Real.sin (ω * t) + (I₁ / Real.pi) * Real.cos (ω * t)
      = (I₀ / Real.pi) * (-Real.sin (ω * t) * ω) +
          (I₁ / Real.pi) * Real.cos (ω * t) * (Real.sqrt (P.J / P.ξ) * ω) := by
          rw [hprod]; ring
    _ = (I₀ / Real.pi) * (-Real.sin (ω * t) * ω) +
          (I₁ / Real.pi) * Real.sqrt (P.J / P.ξ) * (Real.cos (ω * t) * ω) := by
          ring

/-- Classical derivative formula for `spatialMeanMode`. -/
theorem deriv_spatialMeanMode (P : PorousMedium) (I₀ I₁ t : ℝ) :
    deriv (spatialMeanMode P I₀ I₁) t = spatialMeanModeDeriv P I₀ I₁ t :=
  (hasDerivAt_spatialMeanMode P I₀ I₁ t).deriv

/-- Initial velocity $m'(0) = I_1 / \pi$ of `spatialMeanMode`. -/
@[simp]
theorem deriv_spatialMeanMode_zero (P : PorousMedium) (I₀ I₁ : ℝ) :
    deriv (spatialMeanMode P I₀ I₁) 0 = I₁ / Real.pi := by
  rw [deriv_spatialMeanMode, spatialMeanModeDeriv_zero]

/-- Pointwise second derivative of `spatialMeanMode`: $m''(t) = -(\xi / J) m(t)$. -/
theorem hasDerivAt_spatialMeanModeDeriv (P : PorousMedium) (I₀ I₁ t : ℝ) :
    HasDerivAt (spatialMeanModeDeriv P I₀ I₁) (-(P.ξ / P.J) * spatialMeanMode P I₀ I₁ t) t := by
  let ω := Real.sqrt (P.ξ / P.J)
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hsin : HasDerivAt (fun s ↦ -(I₀ / Real.pi) * ω * Real.sin (ω * s))
      (-(I₀ / Real.pi) * ω * (Real.cos (ω * t) * ω)) t :=
    hlin.sin.const_mul (-(I₀ / Real.pi) * ω)
  have hcos : HasDerivAt (fun s ↦ (I₁ / Real.pi) * Real.cos (ω * s))
      ((I₁ / Real.pi) * (-Real.sin (ω * t) * ω)) t :=
    hlin.cos.const_mul (I₁ / Real.pi)
  have hω_sq : ω * ω = P.ξ / P.J := Real.mul_self_sqrt (div_pos P.hξ P.hJ).le
  have hω_prod : (P.ξ / P.J) * Real.sqrt (P.J / P.ξ) = ω := by
    dsimp [ω]
    have h1 : P.ξ / P.J = Real.sqrt (P.ξ / P.J) * Real.sqrt (P.ξ / P.J) :=
      (Real.mul_self_sqrt (div_pos P.hξ P.hJ).le).symm
    have h2 : Real.sqrt (P.ξ / P.J) * Real.sqrt (P.J / P.ξ) = 1 := by
      rw [← Real.sqrt_mul (div_pos P.hξ P.hJ).le]
      have hmul : P.ξ / P.J * (P.J / P.ξ) = 1 := by field_simp [P.hξ.ne', P.hJ.ne']
      rw [hmul, Real.sqrt_one]
    calc (P.ξ / P.J) * Real.sqrt (P.J / P.ξ)
        = Real.sqrt (P.ξ / P.J) * (Real.sqrt (P.ξ / P.J) * Real.sqrt (P.J / P.ξ)) := by
            rw [← mul_assoc, ← h1]
      _ = Real.sqrt (P.ξ / P.J) := by rw [h2, mul_one]
  have hsum := hsin.fun_add hcos
  have hfun : (fun s ↦ -(I₀ / Real.pi) * ω * Real.sin (ω * s) +
      (I₁ / Real.pi) * Real.cos (ω * s)) = spatialMeanModeDeriv P I₀ I₁ := by
    ext s; rw [spatialMeanModeDeriv_def]
  rw [hfun] at hsum
  convert hsum using 1
  rw [spatialMeanMode_def]
  change -(P.ξ / P.J) *
      ((I₀ / Real.pi) * Real.cos (ω * t) +
        (I₁ / Real.pi) * Real.sqrt (P.J / P.ξ) * Real.sin (ω * t)) = _
  calc -(P.ξ / P.J) *
        ((I₀ / Real.pi) * Real.cos (ω * t) +
          (I₁ / Real.pi) * Real.sqrt (P.J / P.ξ) * Real.sin (ω * t))
      = -(I₀ / Real.pi) * (P.ξ / P.J) * Real.cos (ω * t) -
          (I₁ / Real.pi) * ((P.ξ / P.J) * Real.sqrt (P.J / P.ξ)) * Real.sin (ω * t) := by ring
    _ = -(I₀ / Real.pi) * (ω * ω) * Real.cos (ω * t) -
          (I₁ / Real.pi) * ω * Real.sin (ω * t) := by rw [hω_sq, hω_prod]
    _ = -(I₀ / Real.pi) * ω * (Real.cos (ω * t) * ω) +
          (I₁ / Real.pi) * (-Real.sin (ω * t) * ω) := by ring

/-- Harmonic oscillator equation $J m''(t) + \xi m(t) = 0$ satisfied by `spatialMeanMode`. -/
theorem spatialMeanMode_ode (P : PorousMedium) (I₀ I₁ t : ℝ) :
    P.J * deriv (deriv (spatialMeanMode P I₀ I₁)) t + P.ξ * spatialMeanMode P I₀ I₁ t = 0 := by
  have hd1 : deriv (spatialMeanMode P I₀ I₁) = spatialMeanModeDeriv P I₀ I₁ :=
    funext (deriv_spatialMeanMode P I₀ I₁)
  rw [hd1, (hasDerivAt_spatialMeanModeDeriv P I₀ I₁ t).deriv]
  field_simp [P.hJ.ne']
  ring

/-- Subtracting `spatialMeanMode P I₀ I₁ 0` from an integrable initial porosity profile $\phi_0$
with $I_0 = \int_0^\pi \phi_0(x)\,dx$ produces zero spatial mean on $(0, \pi)$ (`\eqref{A2}`). -/
theorem integral_sub_spatialMeanMode_zero (P : PorousMedium) {φ₀ : ℝ → ℝ}
    (hφ₀ : IntegrableOn φ₀ (Ioo 0 Real.pi) volume) (I₁ : ℝ) :
    ∫ x in Ioo 0 Real.pi,
      (φ₀ x - spatialMeanMode P (∫ y in Ioo 0 Real.pi, φ₀ y) I₁ 0) = 0 := by
  have hfin : volume (Ioo 0 Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  rw [integral_sub hφ₀ (integrableOn_const hfin), setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
    sub_zero, spatialMeanMode_zero, mul_div_cancel₀ _ Real.pi_pos.ne', sub_self]

/-- Subtracting `spatialMeanMode P I₀ I₁ t` from an integrable profile $\phi(\cdot, t)$ whose
spatial integral equals $I_0 \cos(\sqrt{\xi / J}\,t) + I_1 \sqrt{J / \xi} \sin(\sqrt{\xi / J}\,t)$
produces zero spatial mean on $(0, \pi)$. -/
theorem integral_sub_spatialMeanMode_eq_zero (P : PorousMedium) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioo 0 Real.pi) volume) {I₀ I₁ t : ℝ}
    (hm : ∫ x in Ioo 0 Real.pi, φ x =
      I₀ * Real.cos (Real.sqrt (P.ξ / P.J) * t) +
        I₁ * Real.sqrt (P.J / P.ξ) * Real.sin (Real.sqrt (P.ξ / P.J) * t)) :
    ∫ x in Ioo 0 Real.pi, (φ x - spatialMeanMode P I₀ I₁ t) = 0 := by
  have hfin : volume (Ioo 0 Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  rw [integral_sub hφ (integrableOn_const hfin), setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
    sub_zero, hm, spatialMeanMode_def]
  field_simp [Real.pi_pos.ne']
  ring

/-! ### Section 2: Memory Kernel `(h1)`–`(h4)` Analysis and Bridge to `WeightedHistory` -/

namespace MemoryKernel

/-- Strict negativity of $\kappa'$ on $[0, \infty)$. -/
theorem κ'_neg (K : MemoryKernel) {s : ℝ} (hs : 0 ≤ s) : K.κ' s < 0 := by
  have h1 : K.κ' s ≤ -K.δ * K.κ s := K.hderiv_le s hs
  have h2 : 0 < K.δ * K.κ s := mul_pos K.hδ (K.hpos s hs)
  linarith

/-- Nonpositivity of $\kappa'$ on $[0, \infty)$. -/
theorem κ'_nonpos (K : MemoryKernel) {s : ℝ} (hs : 0 ≤ s) : K.κ' s ≤ 0 :=
  (K.κ'_neg hs).le

/-- Strict antitonicity of $\kappa$ on $[0, \infty)$. -/
theorem κ_strictAntiOn (K : MemoryKernel) : StrictAntiOn K.κ (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) K.hcont
  intro x hx
  have hx' : 0 < x := by simpa [interior_Ici] using hx
  rw [(K.hderiv x hx').deriv]
  exact K.κ'_neg hx'.le

/-- Antitonicity of $\kappa$ on $[0, \infty)$. -/
theorem κ_antitoneOn (K : MemoryKernel) : AntitoneOn K.κ (Ici 0) :=
  K.κ_strictAntiOn.antitoneOn

/-- Every `MemoryKernel` satisfies `WeightedHistory.IsWeightedHistoryKernel`. -/
theorem toIsWeightedHistoryKernel (K : MemoryKernel) :
    IsWeightedHistoryKernel K.κ := by
  rw [isWeightedHistoryKernel_iff]
  exact ⟨K.hcont, K.hint, K.hpos, K.κ_antitoneOn⟩

/-- Every `MemoryKernel` satisfies `WeightedHistory.IsExponentialDampingKernel`. -/
theorem toIsExponentialDampingKernel (K : MemoryKernel) :
    IsExponentialDampingKernel K.κ K.κ' K.δ := by
  rw [isExponentialDampingKernel_iff]
  exact ⟨K.toIsWeightedHistoryKernel, K.hδ, K.hderiv, K.hderiv_le⟩

/-- Exponential upper bound $\kappa(s) \le \kappa(0) e^{-\delta s}$ for $s \ge 0$. -/
theorem κ_le_mul_exp (K : MemoryKernel) {s : ℝ} (hs : 0 ≤ s) :
    K.κ s ≤ K.κ 0 * Real.exp (-K.δ * s) :=
  K.toIsExponentialDampingKernel.le_mul_exp hs

/-- Vanishing at infinity: $\lim_{s \to \infty} \kappa(s) = 0$. -/
theorem tendsto_κ_atTop (K : MemoryKernel) : Tendsto K.κ atTop (𝓝 0) :=
  K.toIsExponentialDampingKernel.tendsto_atTop

/-- Strict positivity of $g(0) = \int_0^\infty \kappa(s)\,ds$. -/
theorem gZero_pos (K : MemoryKernel) : 0 < K.gZero := by
  rw [gZero_def]
  exact K.toIsWeightedHistoryKernel.integral_Ioi_pos

/-- Integrability of $\kappa'$ on $(0, \infty)$. -/
theorem integrableOn_κ' (K : MemoryKernel) : IntegrableOn K.κ' (Ioi 0) volume :=
  K.toIsExponentialDampingKernel.integrableOn_κ'

/-- Fundamental theorem of calculus for $\kappa'$ on $[a, b] \subseteq [0, \infty)$. -/
theorem integral_κ'_interval (K : MemoryKernel) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, K.κ' s = K.κ b - K.κ a :=
  K.toIsExponentialDampingKernel.integral_κ'_interval ha hab

/-- Improper integral identity $\int_0^\infty \kappa'(s)\,ds = -\kappa(0)$. -/
theorem integral_κ'_Ioi (K : MemoryKernel) : ∫ s in Ioi 0, K.κ' s = -K.κ 0 :=
  K.toIsExponentialDampingKernel.integral_κ'_Ioi

/-- Improper integral identity $\int_0^\infty (-\kappa'(s))\,ds = \kappa(0)$. -/
theorem integral_neg_κ'_Ioi (K : MemoryKernel) : ∫ s in Ioi 0, (-K.κ' s) = K.κ 0 :=
  K.toIsExponentialDampingKernel.integral_neg_κ'_Ioi

/-- Identification of $\int_0^\infty \kappa(s)\,ds$ with `MemoryKernel.gZero`. -/
theorem integral_Ioi_κ_eq_gZero (K : MemoryKernel) :
    ∫ s in Ioi 0, K.κ s = K.gZero :=
  K.gZero_def.symm

/-- Integrability of $s \mapsto \kappa(s)(1 - e^{-s})$ on $(0, \infty)$. -/
theorem integrableOn_κ_mul_one_sub_exp (K : MemoryKernel) :
    IntegrableOn (fun s ↦ K.κ s * (1 - Real.exp (-s))) (Ioi 0) volume := by
  refine K.hint.mono' ?_ ?_
  · exact K.hint.aestronglyMeasurable.mul
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hs.le
    have hκ0 : 0 ≤ K.κ s := (K.hpos s hs0).le
    have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hκ0 (sub_nonneg.2 hexp_le))]
    exact mul_le_of_le_one_right hκ0 (by linarith)

/-- Identification of $\int_0^\infty \kappa(s)(1 - e^{-s})\,ds$ with `MemoryKernel.cKappa`. -/
theorem integral_Ioi_κ_mul_one_sub_exp_eq_cKappa (K : MemoryKernel) :
    ∫ s in Ioi 0, K.κ s * (1 - Real.exp (-s)) = K.cKappa :=
  K.cKappa_def.symm

/-- Strict positivity of $c_\kappa = \int_0^\infty \kappa(s)(1 - e^{-s})\,ds$. -/
theorem cKappa_pos (K : MemoryKernel) : 0 < K.cKappa := by
  rw [cKappa_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆
        Function.support (fun s ↦ K.κ s * (1 - Real.exp (-s))) ∩ Ioi 0 := by
      intro s hs
      have hκ : 0 < K.κ s := K.hpos s hs.le
      have hexp : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs)
      exact ⟨(mul_pos hκ (sub_pos.2 hexp)).ne', hs⟩
    have hpos_meas : (0 : ENNReal) < volume (Ioi (0 : ℝ)) := by simp
    exact lt_of_lt_of_le hpos_meas (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hκ : 0 ≤ K.κ s := (K.hpos s hs.le).le
    have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hs.le)
    exact mul_nonneg hκ (sub_nonneg.2 hexp)
  · exact K.integrableOn_κ_mul_one_sub_exp

/-- Upper bound $c_\kappa \le g(0)$. -/
theorem cKappa_le_gZero (K : MemoryKernel) : K.cKappa ≤ K.gZero := by
  rw [cKappa_def, gZero_def]
  refine setIntegral_mono_on K.integrableOn_κ_mul_one_sub_exp K.hint measurableSet_Ioi ?_
  intro s hs
  have hκ : 0 ≤ K.κ s := (K.hpos s hs.le).le
  have hexp : 0 < Real.exp (-s) := Real.exp_pos _
  exact mul_le_of_le_one_right hκ (by linarith)

/-! ### Section 3: Half-Line Fourier Transform $\widehat{\kappa}(\lambda)$ -/

private theorem norm_exp_neg_mul_I_mul (lam s : ℝ) :
    ‖Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ)))‖ = 1 := by
  have harg : -((lam : ℂ) * Complex.I * (s : ℂ)) = ((-(lam * s) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem exp_neg_mul_I_mul_eq (lam s : ℝ) :
    Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ))) =
      (Real.cos (lam * s) : ℂ) - (Real.sin (lam * s) : ℂ) * Complex.I := by
  have harg : -((lam : ℂ) * Complex.I * (s : ℂ)) = ((-(lam * s) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]

/-- Integrability of the half-line Fourier transform integrand $s \mapsto \kappa(s) e^{-i\lambda s}$
on $(0, \infty)$. -/
theorem integrableOn_fourierKappa_integrand (K : MemoryKernel) (lam : ℝ) :
    IntegrableOn (fun s ↦ (K.κ s : ℂ) * Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ))))
      (Ioi 0) volume := by
  refine K.hint.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun s ↦ (K.κ s : ℂ)) (volume.restrict (Ioi 0)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable K.hint.aestronglyMeasurable
    have hm2 : Continuous (fun s : ℝ ↦ Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    exact hm1.mul hm2.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, norm_exp_neg_mul_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (K.hpos s hs.le)]

/-- Real part of $\widehat{\kappa}(\lambda)$ as a cosine transform. -/
theorem fourierKappa_re (K : MemoryKernel) (lam : ℝ) :
    (K.fourierKappa lam).re = ∫ s in Ioi 0, K.κ s * Real.cos (lam * s) := by
  rw [fourierKappa_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (K.integrableOn_fourierKappa_integrand lam)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [Complex.reCLM_apply, exp_neg_mul_I_mul_eq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part of $\widehat{\kappa}(\lambda)$ as a negative sine transform. -/
theorem fourierKappa_im (K : MemoryKernel) (lam : ℝ) :
    (K.fourierKappa lam).im = -∫ s in Ioi 0, K.κ s * Real.sin (lam * s) := by
  rw [fourierKappa_def, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (K.integrableOn_fourierKappa_integrand lam),
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [Complex.imCLM_apply, exp_neg_mul_I_mul_eq]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

private theorem integrableOn_κ_mul_sin (K : MemoryKernel) (lam : ℝ) :
    IntegrableOn (fun s ↦ K.κ s * Real.sin (lam * s)) (Ioi 0) volume := by
  refine K.hint.mono' ?_ ?_
  · exact K.hint.aestronglyMeasurable.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K.hpos s hs.le)]
    exact mul_le_of_le_one_right (K.hpos s hs.le).le (Real.abs_sin_le_one _)

private theorem Ioi_zero_eq_iUnion_period {lam : ℝ} (hlam : 0 < lam) :
    Ioi (0 : ℝ) =
      ⋃ k : ℕ, Ioc ((2 * (k : ℝ)) * Real.pi / lam) ((2 * (k : ℝ) + 2) * Real.pi / lam) := by
  ext s
  simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  constructor
  · intro hs
    have hP : 0 < 2 * Real.pi / lam := div_pos (mul_pos two_pos Real.pi_pos) hlam
    have hq_pos : 0 < s / (2 * Real.pi / lam) := div_pos hs hP
    let k : ℕ := Nat.ceil (s / (2 * Real.pi / lam)) - 1
    refine ⟨k, ?_, ?_⟩
    · have hceil_pos : 1 ≤ Nat.ceil (s / (2 * Real.pi / lam)) :=
        Nat.succ_le_of_lt (Nat.ceil_pos.2 hq_pos)
      have hk_lt : (k : ℝ) < s / (2 * Real.pi / lam) :=
        Nat.lt_ceil.1 (Nat.sub_lt hceil_pos one_pos)
      have hmul := (lt_div_iff₀ hP).1 hk_lt
      calc 2 * (k : ℝ) * Real.pi / lam = (k : ℝ) * (2 * Real.pi / lam) := by ring
        _ < s := hmul
    · have hceil_pos : 1 ≤ Nat.ceil (s / (2 * Real.pi / lam)) :=
        Nat.succ_le_of_lt (Nat.ceil_pos.2 hq_pos)
      have hk1 : ((k : ℝ) + 1) = (Nat.ceil (s / (2 * Real.pi / lam)) : ℝ) := by
        dsimp [k]; rw [Nat.cast_sub hceil_pos]; simp
      have hle : s / (2 * Real.pi / lam) ≤ (k : ℝ) + 1 := by
        rw [hk1]; exact Nat.le_ceil _
      have hmul := (div_le_iff₀ hP).1 hle
      calc s ≤ ((k : ℝ) + 1) * (2 * Real.pi / lam) := hmul
        _ = (2 * (k : ℝ) + 2) * Real.pi / lam := by ring
  · rintro ⟨k, h1, _⟩
    have h0 : 0 ≤ 2 * (k : ℝ) * Real.pi / lam := by positivity
    exact lt_of_le_of_lt h0 h1

private theorem period_piece_pos (K : MemoryKernel) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < ∫ s in Ioc ((2 * (k : ℝ)) * Real.pi / lam) ((2 * (k : ℝ) + 2) * Real.pi / lam),
      K.κ s * Real.sin (lam * s) := by
  let a : ℝ := (2 * (k : ℝ)) * Real.pi / lam
  let m : ℝ := (2 * (k : ℝ) + 1) * Real.pi / lam
  let b : ℝ := (2 * (k : ℝ) + 2) * Real.pi / lam
  let p : ℝ := Real.pi / lam
  have hp : 0 < p := div_pos Real.pi_pos hlam
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ham : a ≤ m := by
    dsimp [a, m]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hlam.le
  have hmb : m ≤ b := by
    dsimp [m, b]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hlam.le
  have hab : a ≤ b := ham.trans hmb
  have hm_eq : m = a + p := by dsimp [a, m, p]; ring
  have hb_eq : b = m + p := by dsimp [m, b, p]; ring
  have hint_all := K.integrableOn_κ_mul_sin lam
  have hint_am : IntegrableOn (fun s ↦ K.κ s * Real.sin (lam * s)) (Ioc a m) volume :=
    hint_all.mono_set fun _ hs ↦ ha0.trans_lt hs.1
  have hint_mb : IntegrableOn (fun s ↦ K.κ s * Real.sin (lam * s)) (Ioc m b) volume :=
    hint_all.mono_set fun _ hs ↦ (ha0.trans ham).trans_lt hs.1
  have hsplit : ∫ s in Ioc a b, K.κ s * Real.sin (lam * s) =
      (∫ s in Ioc a m, K.κ s * Real.sin (lam * s)) +
        (∫ s in Ioc m b, K.κ s * Real.sin (lam * s)) := by
    rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le ham,
      ← intervalIntegral.integral_of_le hmb]
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ham).2 hint_am)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmb).2 hint_mb)
  have h1 : ∫ s in Ioc a m, K.κ s * Real.sin (lam * s) =
      ∫ t in (0 : ℝ)..p, K.κ (a + t) * Real.sin (lam * t) := by
    rw [← intervalIntegral.integral_of_le ham, hm_eq]
    have hshift := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := p)
      (f := fun s ↦ K.κ s * Real.sin (lam * s)) a
    rw [add_zero] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have harg : lam * (a + t) = lam * t + (k : ℝ) * (2 * Real.pi) := by
      dsimp [a]; field_simp [hlam.ne']; ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have h2 : ∫ s in Ioc m b, K.κ s * Real.sin (lam * s) =
      ∫ t in (0 : ℝ)..p, -(K.κ (m + t) * Real.sin (lam * t)) := by
    rw [← intervalIntegral.integral_of_le hmb, hb_eq]
    have hshift := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := p)
      (f := fun s ↦ K.κ s * Real.sin (lam * s)) m
    rw [add_zero] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have harg : lam * (m + t) = (lam * t + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      dsimp [m]; field_simp [hlam.ne']; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
    ring
  have hcomb : ∫ s in Ioc a b, K.κ s * Real.sin (lam * s) =
      ∫ t in Ioc 0 p, (K.κ (a + t) - K.κ (m + t)) * Real.sin (lam * t) := by
    rw [hsplit, h1, h2]
    have hcont1 : ContinuousOn (fun t ↦ K.κ (a + t) * Real.sin (lam * t)) (uIcc 0 p) := by
      refine (K.hcont.comp (continuous_const.add continuous_id).continuousOn ?_).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      intro t ht; rw [uIcc_of_le hp.le] at ht; exact add_nonneg ha0 ht.1
    have hcont2 : ContinuousOn (fun t ↦ -(K.κ (m + t) * Real.sin (lam * t))) (uIcc 0 p) := by
      refine ((K.hcont.comp (continuous_const.add continuous_id).continuousOn ?_).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).neg
      intro t ht; rw [uIcc_of_le hp.le] at ht; exact add_nonneg (ha0.trans ham) ht.1
    rw [← intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_of_le hp.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [hcomb, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioo 0 p ⊆
        Function.support (fun t ↦ (K.κ (a + t) - K.κ (m + t)) * Real.sin (lam * t)) ∩ Ioc 0 p := by
      intro t ht
      refine ⟨?_, ⟨ht.1, ht.2.le⟩⟩
      have hlt : a + t < m + t := by linarith [hm_eq, hp]
      have hκ_pos : 0 < K.κ (a + t) - K.κ (m + t) :=
        sub_pos.2 (K.κ_strictAntiOn (add_nonneg ha0 ht.1.le)
          (add_nonneg (ha0.trans ham) ht.1.le) hlt)
      have hlt_pi : lam * t < Real.pi := by linarith [(lt_div_iff₀' hlam).1 ht.2]
      have hsin_pos : 0 < Real.sin (lam * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hlam ht.1) hlt_pi
      exact (mul_pos hκ_pos hsin_pos).ne'
    have hmeas_pos : (0 : ENNReal) < volume (Ioo 0 p) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hp)
    exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hκ_nn : 0 ≤ K.κ (a + t) - K.κ (m + t) :=
      sub_nonneg.2 (K.κ_antitoneOn (add_nonneg ha0 ht.1.le)
        (add_nonneg (ha0.trans ham) ht.1.le) (by linarith [ham]))
    have hle_pi : lam * t ≤ Real.pi := by linarith [(le_div_iff₀' hlam).1 ht.2]
    have hsin_nn : 0 ≤ Real.sin (lam * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hlam.le ht.1.le) hle_pi
    exact mul_nonneg hκ_nn hsin_nn
  · have hcont : ContinuousOn (fun t ↦ (K.κ (a + t) - K.κ (m + t)) * Real.sin (lam * t))
        (Icc 0 p) := by
      refine ((K.hcont.comp (continuous_const.add continuous_id).continuousOn ?_).sub
        (K.hcont.comp (continuous_const.add continuous_id).continuousOn ?_)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      · intro t ht; exact add_nonneg ha0 ht.1
      · intro t ht; exact add_nonneg (ha0.trans ham) ht.1
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Strict negativity of the imaginary part of $\widehat{\kappa}(\lambda)$ for $\lambda > 0$. -/
theorem im_fourierKappa_neg (K : MemoryKernel) {lam : ℝ} (hlam : 0 < lam) :
    (K.fourierKappa lam).im < 0 := by
  rw [K.fourierKappa_im lam, neg_lt_zero]
  let S : ℕ → Set ℝ := fun k ↦
    Ioc ((2 * (k : ℝ)) * Real.pi / lam) ((2 * (k : ℝ) + 2) * Real.pi / lam)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    have hij_real : (2 * (i : ℝ) + 2) ≤ 2 * (j : ℝ) := by
      have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    have hbound : (2 * (i : ℝ) + 2) * Real.pi / lam ≤ 2 * (j : ℝ) * Real.pi / lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij_real Real.pi_pos.le) hlam.le
    exact not_lt_of_ge (hxi.2.trans hbound) hxj.1
  have hmeas : ∀ k, MeasurableSet (S k) := fun _ ↦ measurableSet_Ioc
  have hunion : Ioi (0 : ℝ) = ⋃ k : ℕ, S k := Ioi_zero_eq_iUnion_period hlam
  have hint : IntegrableOn (fun s ↦ K.κ s * Real.sin (lam * s)) (⋃ k : ℕ, S k) volume := by
    rw [← hunion]; exact K.integrableOn_κ_mul_sin lam
  have hsum := hasSum_integral_iUnion hmeas hdisj hint
  rw [hunion, ← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (fun k ↦ (K.period_piece_pos hlam k).le) 0
    (K.period_piece_pos hlam 0)

/-- Nonvanishing of $\widehat{\kappa}(\lambda)$ for $\lambda > 0$. -/
theorem fourierKappa_ne_zero_of_pos (K : MemoryKernel) {lam : ℝ} (hlam : 0 < lam) :
    K.fourierKappa lam ≠ 0 := by
  intro hzero
  have him := K.im_fourierKappa_neg hlam
  rw [hzero] at him
  simp at him

private theorem integrableOn_κ'_mul_exp (K : MemoryKernel) (lam : ℝ) :
    IntegrableOn (fun s ↦ (K.κ' s : ℂ) * Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ))))
      (Ioi 0) volume := by
  refine K.integrableOn_κ'.norm.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun s ↦ (K.κ' s : ℂ)) (volume.restrict (Ioi 0)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable K.integrableOn_κ'.aestronglyMeasurable
    have hm2 : Continuous (fun s : ℝ ↦ Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    exact hm1.mul hm2.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [norm_mul, norm_exp_neg_mul_I_mul, mul_one, Complex.norm_real]

/-- Integration-by-parts $O(1/\lambda)$ decay bound for $\widehat{\kappa}(\lambda)$. -/
theorem norm_fourierKappa_le (K : MemoryKernel) {lam : ℝ} (hlam : 0 < lam) :
    ‖K.fourierKappa lam‖ ≤ 2 * K.κ 0 / lam := by
  let c : ℂ := -((lam : ℂ) * Complex.I)
  let F : ℝ → ℂ := fun s ↦ (K.κ s : ℂ) * Complex.exp (c * (s : ℂ))
  let F' : ℝ → ℂ := fun s ↦
    (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ)) + (K.κ s : ℂ) * (Complex.exp (c * (s : ℂ)) * c)
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    have h1 : ContinuousWithinAt (fun s : ℝ ↦ (K.κ s : ℂ)) (Ici 0) 0 :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (K.hcont 0 self_mem_Ici)
    have h2 : Continuous (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact h1.mul h2.continuousWithinAt
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (F' s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun t : ℝ ↦ (K.κ t : ℂ)) (K.κ' s : ℂ) s :=
      (K.hderiv s hs).ofReal_comp
    have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (s : ℂ)) * c) s := by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
      exact hlin.cexp
    exact hd1.mul hd2
  have h_int_κ' : IntegrableOn (fun s ↦ (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ)))
      (Ioi 0) volume := by
    have heq : (fun s : ℝ ↦ (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ))) =
        fun s : ℝ ↦ (K.κ' s : ℂ) * Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ))) := by
      ext s; dsimp [c]; ring_nf
    rw [heq]; exact K.integrableOn_κ'_mul_exp lam
  have h_int_κ : IntegrableOn (fun s ↦ (K.κ s : ℂ) * Complex.exp (c * (s : ℂ)))
      (Ioi 0) volume := by
    have heq : (fun s : ℝ ↦ (K.κ s : ℂ) * Complex.exp (c * (s : ℂ))) =
        fun s : ℝ ↦ (K.κ s : ℂ) * Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ))) := by
      ext s; dsimp [c]; ring_nf
    rw [heq]; exact K.integrableOn_fourierKappa_integrand lam
  have h_int_F' : IntegrableOn F' (Ioi 0) volume := by
    have h2 : IntegrableOn (fun s ↦ (K.κ s : ℂ) * (Complex.exp (c * (s : ℂ)) * c))
        (Ioi 0) volume := by
      have : (fun s : ℝ ↦ (K.κ s : ℂ) * (Complex.exp (c * (s : ℂ)) * c)) =
          fun s : ℝ ↦ ((K.κ s : ℂ) * Complex.exp (c * (s : ℂ))) * c := by ext s; ring
      rw [this]; exact h_int_κ.mul_const c
    exact h_int_κ'.add h2
  have hlim : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun s ↦ ‖F s‖) = fun s ↦ |K.κ s| := by
      ext s
      have heq : c * (s : ℂ) = -((lam : ℂ) * Complex.I * (s : ℂ)) := by dsimp [c]; ring
      simp [F, heq, norm_exp_neg_mul_I_mul]
    rw [hnorm]; simpa using K.tendsto_κ_atTop.abs
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv h_int_F' hlim
  have hsplit : ∫ s in Ioi (0 : ℝ), F' s =
      (∫ s in Ioi (0 : ℝ), (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ))) +
        (∫ s in Ioi (0 : ℝ), (K.κ s : ℂ) * Complex.exp (c * (s : ℂ))) * c := by
    have h2 : IntegrableOn (fun s ↦ ((K.κ s : ℂ) * Complex.exp (c * (s : ℂ))) * c)
        (Ioi 0) volume := h_int_κ.mul_const c
    have hfeq : F' = fun s ↦ (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ)) +
        ((K.κ s : ℂ) * Complex.exp (c * (s : ℂ))) * c := by ext s; dsimp [F']; ring
    rw [hfeq, integral_add h_int_κ' h2, integral_mul_const]
  have hF0 : F 0 = (K.κ 0 : ℂ) := by simp [F]
  have hfourier_eq : ∫ s in Ioi (0 : ℝ), (K.κ s : ℂ) * Complex.exp (c * (s : ℂ)) =
      K.fourierKappa lam := by
    rw [fourierKappa_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp [c]; ring_nf
  have hmul_eq : K.fourierKappa lam * c =
      -(K.κ 0 : ℂ) - ∫ s in Ioi (0 : ℝ), (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ)) := by
    rw [hsplit, hF0, hfourier_eq] at hftc
    linear_combination hftc
  have hnorm_c : ‖c‖ = lam := by
    dsimp [c]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
      Complex.norm_I, mul_one]
  have hnorm_int :
      ‖∫ s in Ioi (0 : ℝ), (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ))‖ ≤ K.κ 0 := by
    calc ‖∫ s in Ioi (0 : ℝ), (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ))‖
        ≤ ∫ s in Ioi (0 : ℝ), ‖(K.κ' s : ℂ) * Complex.exp (c * (s : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ s in Ioi (0 : ℝ), (-K.κ' s) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          have heq : c * (s : ℂ) = -((lam : ℂ) * Complex.I * (s : ℂ)) := by dsimp [c]; ring
          rw [heq, norm_mul, norm_exp_neg_mul_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (K.κ'_nonpos hs.le)]
      _ = K.κ 0 := K.integral_neg_κ'_Ioi
  have hnorm_prod : ‖K.fourierKappa lam‖ * lam ≤ 2 * K.κ 0 := by
    calc ‖K.fourierKappa lam‖ * lam = ‖K.fourierKappa lam * c‖ := by rw [norm_mul, hnorm_c]
      _ = ‖-(K.κ 0 : ℂ) - ∫ s in Ioi (0 : ℝ), (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ))‖ := by
          rw [hmul_eq]
      _ ≤ ‖-(K.κ 0 : ℂ)‖ + ‖∫ s in Ioi (0 : ℝ), (K.κ' s : ℂ) * Complex.exp (c * (s : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ K.κ 0 + K.κ 0 := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (K.hpos 0 le_rfl)]
          linarith
      _ = 2 * K.κ 0 := by ring
  exact (le_div_iff₀ hlam).2 hnorm_prod

/-- Riemann–Lebesgue decay $\lim_{\lambda \to \infty} \widehat{\kappa}(\lambda) = 0$. -/
theorem tendsto_fourierKappa_atTop (K : MemoryKernel) :
    Tendsto K.fourierKappa atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
    (h := fun lam : ℝ ↦ 2 * K.κ 0 / lam) tendsto_const_nhds ?_ ?_ ?_
  · exact tendsto_const_nhds.div_atTop tendsto_id
  · filter_upwards with _; exact norm_nonneg _
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with _ hlam; exact K.norm_fourierKappa_le hlam

end MemoryKernel

/-- Scoped finite-measure instance for `weightedHistoryMeasure K.κ`. -/
scoped instance instIsFiniteMeasureWeightedHistoryMeasure (K : MemoryKernel) :
    IsFiniteMeasure (weightedHistoryMeasure K.κ) :=
  K.toIsWeightedHistoryKernel.isFiniteMeasure

/-- Nonvanishing of $\gamma_g + \rho \widehat{\kappa}(\lambda)$ for every $\lambda > 0$. -/
theorem gammaG_add_mul_fourierKappa_ne_zero (P : PorousMedium) (K : MemoryKernel)
    {lam : ℝ} (hlam : 0 < lam) :
    (gammaG P K : ℂ) + (P.ρ : ℂ) * K.fourierKappa lam ≠ 0 := by
  intro hzero
  have him := congrArg Complex.im hzero
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero, zero_add, Complex.zero_im] at him
  linarith [mul_neg_of_pos_of_neg P.hρ (K.im_fourierKappa_neg hlam)]

/-! ### Section 4: Concrete Non-Degenerate Kernel and Medium Witnesses -/

/-- Concrete exponential memory kernel $\kappa(s) = e^{-s}$ with decay rate $\delta = 1$. -/
def expMemoryKernel : MemoryKernel where
  κ s := Real.exp (-s)
  κ' s := -Real.exp (-s)
  δ := 1
  hδ := one_pos
  hcont := (Real.continuous_exp.comp continuous_neg).continuousOn
  hint := integrableOn_exp_neg_Ioi 0
  hpos s _ := Real.exp_pos (-s)
  hderiv s _ := by simpa using (hasDerivAt_neg s).exp
  hderiv_le s _ := by simp

@[simp] theorem expMemoryKernel_κ (s : ℝ) : expMemoryKernel.κ s = Real.exp (-s) := by rfl
@[simp] theorem expMemoryKernel_κ' (s : ℝ) : expMemoryKernel.κ' s = -Real.exp (-s) := by rfl
@[simp] theorem expMemoryKernel_δ : expMemoryKernel.δ = 1 := by rfl

/-- Exact total mass $g(0) = 1$ for `expMemoryKernel`. -/
@[simp]
theorem expMemoryKernel_gZero : expMemoryKernel.gZero = 1 := by
  rw [MemoryKernel.gZero_def]
  simp only [expMemoryKernel_κ]
  exact integral_exp_neg_Ioi_zero

/-- Non-degenerate porous thermoelastic medium realizing the exponential stability regime
$\gamma_g = 1 \neq 0$ and $\chi_g = 0$ with `expMemoryKernel`. -/
def stableMedium : PorousMedium where
  ρ := 1
  J := 2
  c := 2
  μ := 1
  b := 1
  α := 1
  ξ := 2
  β := 1
  hρ := by norm_num
  hJ := by norm_num
  hc := by norm_num
  hμ := by norm_num
  hb := by norm_num
  hα := by norm_num
  hξ := by norm_num
  hβ := by norm_num
  hμξ := by norm_num

@[simp] theorem stableMedium_ρ : stableMedium.ρ = 1 := by rfl
@[simp] theorem stableMedium_J : stableMedium.J = 2 := by rfl
@[simp] theorem stableMedium_c : stableMedium.c = 2 := by rfl
@[simp] theorem stableMedium_μ : stableMedium.μ = 1 := by rfl
@[simp] theorem stableMedium_b : stableMedium.b = 1 := by rfl
@[simp] theorem stableMedium_α : stableMedium.α = 1 := by rfl
@[simp] theorem stableMedium_ξ : stableMedium.ξ = 2 := by rfl
@[simp] theorem stableMedium_β : stableMedium.β = 1 := by rfl

/-- Verification that $\gamma_g = 1$ for `stableMedium` and `expMemoryKernel`. -/
@[simp]
theorem gammaG_stableMedium : gammaG stableMedium expMemoryKernel = 1 := by
  rw [gammaG_def, stableMedium_c, stableMedium_μ, stableMedium_ρ, expMemoryKernel_gZero]
  norm_num

/-- Verification that $\chi_g = 0$ for `stableMedium` and `expMemoryKernel`. -/
@[simp]
theorem chiG_stableMedium : chiG stableMedium expMemoryKernel = 0 := by
  rw [chiG_def, gammaG_stableMedium, stableMedium_ρ, stableMedium_μ, stableMedium_J,
    stableMedium_α, stableMedium_β]
  norm_num

/-- Non-degenerate porous thermoelastic medium realizing the critical regime $\gamma_g = 0$ with
`expMemoryKernel`. -/
def gammaZeroMedium : PorousMedium where
  ρ := 1
  J := 1
  c := 1
  μ := 1
  b := 1
  α := 1
  ξ := 2
  β := 1
  hρ := by norm_num
  hJ := by norm_num
  hc := by norm_num
  hμ := by norm_num
  hb := by norm_num
  hα := by norm_num
  hξ := by norm_num
  hβ := by norm_num
  hμξ := by norm_num

@[simp] theorem gammaZeroMedium_ρ : gammaZeroMedium.ρ = 1 := by rfl
@[simp] theorem gammaZeroMedium_J : gammaZeroMedium.J = 1 := by rfl
@[simp] theorem gammaZeroMedium_c : gammaZeroMedium.c = 1 := by rfl
@[simp] theorem gammaZeroMedium_μ : gammaZeroMedium.μ = 1 := by rfl
@[simp] theorem gammaZeroMedium_b : gammaZeroMedium.b = 1 := by rfl
@[simp] theorem gammaZeroMedium_α : gammaZeroMedium.α = 1 := by rfl
@[simp] theorem gammaZeroMedium_ξ : gammaZeroMedium.ξ = 2 := by rfl
@[simp] theorem gammaZeroMedium_β : gammaZeroMedium.β = 1 := by rfl

/-- Verification that $\gamma_g = 0$ for `gammaZeroMedium` and `expMemoryKernel`. -/
@[simp]
theorem gammaG_gammaZeroMedium : gammaG gammaZeroMedium expMemoryKernel = 0 := by
  rw [gammaG_def, gammaZeroMedium_c, gammaZeroMedium_μ, gammaZeroMedium_ρ, expMemoryKernel_gZero]
  norm_num

/-- Non-degenerate porous thermoelastic medium realizing the non-exponential-stability regime
$\gamma_g = 1 \neq 0$ and $\chi_g = 1 \neq 0$ with `expMemoryKernel`. -/
def chiNeZeroMedium : PorousMedium where
  ρ := 1
  J := 1
  c := 2
  μ := 1
  b := 1
  α := 1
  ξ := 2
  β := 1
  hρ := by norm_num
  hJ := by norm_num
  hc := by norm_num
  hμ := by norm_num
  hb := by norm_num
  hα := by norm_num
  hξ := by norm_num
  hβ := by norm_num
  hμξ := by norm_num

@[simp] theorem chiNeZeroMedium_ρ : chiNeZeroMedium.ρ = 1 := by rfl
@[simp] theorem chiNeZeroMedium_J : chiNeZeroMedium.J = 1 := by rfl
@[simp] theorem chiNeZeroMedium_c : chiNeZeroMedium.c = 2 := by rfl
@[simp] theorem chiNeZeroMedium_μ : chiNeZeroMedium.μ = 1 := by rfl
@[simp] theorem chiNeZeroMedium_b : chiNeZeroMedium.b = 1 := by rfl
@[simp] theorem chiNeZeroMedium_α : chiNeZeroMedium.α = 1 := by rfl
@[simp] theorem chiNeZeroMedium_ξ : chiNeZeroMedium.ξ = 2 := by rfl
@[simp] theorem chiNeZeroMedium_β : chiNeZeroMedium.β = 1 := by rfl

/-- Verification that $\gamma_g = 1$ for `chiNeZeroMedium` and `expMemoryKernel`. -/
@[simp]
theorem gammaG_chiNeZeroMedium : gammaG chiNeZeroMedium expMemoryKernel = 1 := by
  rw [gammaG_def, chiNeZeroMedium_c, chiNeZeroMedium_μ, chiNeZeroMedium_ρ, expMemoryKernel_gZero]
  norm_num

/-- Verification that $\chi_g = 1$ for `chiNeZeroMedium` and `expMemoryKernel`. -/
@[simp]
theorem chiG_chiNeZeroMedium : chiG chiNeZeroMedium expMemoryKernel = 1 := by
  rw [chiG_def, gammaG_chiNeZeroMedium, chiNeZeroMedium_ρ, chiNeZeroMedium_μ, chiNeZeroMedium_J,
    chiNeZeroMedium_α, chiNeZeroMedium_β]
  norm_num

end Papers.arxiv_2307_04697

end
