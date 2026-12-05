module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2312_03183.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Far-Field Radial Asymptotics via the Lambert $W$ Function

This module formalizes Section 5 (`\label{sec:ND}`, Footnote 4, and Figure 1) of Shigeru Takata and
Aoto Takahashi, *Note on the summational invariant and corresponding local Maxwellian for the
Enskog equation* (`arXiv:2312.03183`, `Note20231128.tex`), covering the normalized molecular volume
fraction, the two-term radial Taylor expansion and spherical surface integral leading to the
far-field differential equation, the exact Navier--Stokes--Fourier hydrostatic balance with the
Boltzmann--Enskog equation of state, the closed-form Lambert $W$ radial density
profile (`\eqref{eq:LW}`) and its general-solution uniqueness, the sub-Boltzmann growth comparison
against the classical Boltzmann centrifugal Gaussian profile, and the sharp quadratic far-field
asymptotic law as $P \to \infty$.

## Main declarations

* `normalizedDensity`, `closePackingFraction`: normalized molecular volume fraction
  $\hat{\rho} = \frac{\pi}{6}\frac{\sigma^3}{m}\rho$ and hard-sphere close-packing threshold
  $\frac{\sqrt{2}\pi}{6}$.
* `shiftedRadialDist`, `shiftedRadialDist_taylor_zero`: shifted cylindrical radius
  $P'(r) = \sqrt{P^2 + 2 P r \alpha_P + r^2 (\alpha_P^2 + \alpha_\phi^2)}$ and its zeroth, first,
  and second derivatives at $r = 0$.
* `farField_taylor_spherical_integral`: evaluation of the two-term Taylor spherical surface
  integral $-\frac{\sigma^2}{m} \int_{S^2} \alpha_P [\rho(P) + (\sigma \alpha_P +
  \frac{\sigma^2}{2 P} \alpha_\phi^2)\rho'(P)]\,d\Omega(\bm{\alpha}) =
  -\frac{4\pi}{3}\frac{\sigma^3}{m}\rho'(P)$.
* `boltzmannEnskogPressure`, `hydrostatic_balance_iff_farField_ode`: Boltzmann--Enskog equation of
  state $p = \rho R T [1 + \frac{2\pi}{3}\frac{\sigma^3}{m}\rho]$ and equivalence between radial
  centrifugal hydrostatic balance $\frac{dp}{dP} = \rho P \omega^2$ and the far-field ODE.
* `lambertWRadialProfile`, `lambertWRadialProfile_eq_mul_lambertW`, `lambertWRadialProfile_pos`:
  exact Lambert $W$ radial density profile (`\eqref{eq:LW}`), simplification via $W_0$, and strict
  positivity.
* `hasDerivAt_lambertWRadialProfile_log_add_linear`, `eq_lambertWRadialProfile_of_ode`: forward ODE
  verification and converse uniqueness showing every positive solution equals
  `lambertWRadialProfile` with $C = \rho(0)\exp(\frac{4\pi}{3}\frac{\sigma^3}{m}\rho(0))$.
* `boltzmannRadialProfile`, `boltzmannRadialProfile_zero_omega`,
  `hasDerivAt_boltzmannRadialProfile_log_ode`, `lambertWRadialProfile_zero_eq`,
  `lambertWRadialProfile_lt_boltzmannRadialProfile`: classical Boltzmann radial profile
  $\rho_0 \exp(\frac{\omega^2 P^2}{2 R T})$ and strict sub-Boltzmann growth of the
  Boltzmann--Enskog profile for $\omega \ne 0$, $P \ne 0$.
* `tendsto_lambertWRadialProfile_div_sq`, `strictMonoOn_lambertWRadialProfile_Ici`,
  `tendsto_lambertWRadialProfile_atTop`: sharp quadratic far-field limit
  $\lim_{P \to \infty} \rho_{\mathrm{LW}}(P) / P^2 = \frac{3 m \omega^2}{8 \pi \sigma^3 R T}$,
  strict radial monotonicity on $[0, \infty)$, and unbounded growth as $P \to \infty$.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{sec:ND}` (lines 959–963): `shiftedRadialDist`, `shiftedRadialDist_taylor_zero`,
    `farField_taylor_spherical_integral`.
  - `\label{fn:4}` (line 963): `boltzmannEnskogPressure`, `hydrostatic_balance_iff_farField_ode`,
    `eq_lambertWRadialProfile_of_ode`.
  - `\label{eq:LW}` (lines 965–967): `lambertWRadialProfile`,
    `lambertWRadialProfile_eq_mul_lambertW`, `hasDerivAt_lambertWRadialProfile_log_add_linear`.
  - `\label{sec:ND}` (lines 954–981): `strictMonoOn_lambertWRadialProfile_Ici`,
    `tendsto_lambertWRadialProfile_atTop`, `tendsto_lambertWRadialProfile_div_sq`.
  - `\label{fig:1}` (lines 992–997): `normalizedDensity`, `closePackingFraction`,
    `boltzmannRadialProfile`, `boltzmannRadialProfile_zero_omega`,
    `hasDerivAt_boltzmannRadialProfile_log_ode`, `lambertWRadialProfile_zero_eq`,
    `lambertWRadialProfile_lt_boltzmannRadialProfile`.

## Formalization Notes

* In `Note20231128.tex` (`arXiv:2312.03183`, line 980), the far-field quadratic asymptotic of
  `\eqref{eq:LW}` as $P \to \infty$ is stated with coefficient $C \omega^2 / (2 R T)$; the
  factor $C$ cancels against the prefactor $\frac{4\pi}{3}\frac{\sigma^3}{m} C$ inside $W_0$,
  yielding the sharp limit $\frac{3 m \omega^2}{8 \pi \sigma^3 R T}$ proved in
  `tendsto_lambertWRadialProfile_div_sq`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Asymptotics RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03183

/-! ### Normalized volume fraction and close-packing threshold -/

/-- Normalized mass density (local volume fraction of hard spheres of diameter $\sigma$ and mass
$m$): $\hat{\rho} = (\pi / 6)(\sigma^3 / m)\rho$. -/
def normalizedDensity (σ m ρ : ℝ) : ℝ :=
  (Real.pi / 6) * (σ ^ 3 / m) * ρ

/-- Definitional unfolding of `normalizedDensity`. -/
theorem normalizedDensity_def (σ m ρ : ℝ) :
    normalizedDensity σ m ρ = (Real.pi / 6) * (σ ^ 3 / m) * ρ := by rfl

/-- Close-packing volume fraction $\sqrt{2}\pi / 6$ of equal spheres in three dimensions. -/
def closePackingFraction : ℝ :=
  Real.sqrt 2 * Real.pi / 6

/-- Definitional unfolding of `closePackingFraction`. -/
theorem closePackingFraction_def :
    closePackingFraction = Real.sqrt 2 * Real.pi / 6 := by rfl

/-! ### Two-term radial Taylor expansion and spherical integral -/

/-- Shifted cylindrical radial distance
$P'(r) = \sqrt{P^2 + 2 P r \alpha_P + r^2 (\alpha_P^2 + \alpha_\phi^2)}$ at molecular separation
$r$ (`Note20231128.tex`, lines 645, 962). -/
def shiftedRadialDist (P α_P α_Phi r : ℝ) : ℝ :=
  Real.sqrt (P ^ 2 + 2 * P * r * α_P + r ^ 2 * (α_P ^ 2 + α_Phi ^ 2))

/-- Definitional unfolding of `shiftedRadialDist`. -/
theorem shiftedRadialDist_def (P α_P α_Phi r : ℝ) :
    shiftedRadialDist P α_P α_Phi r =
      Real.sqrt (P ^ 2 + 2 * P * r * α_P + r ^ 2 * (α_P ^ 2 + α_Phi ^ 2)) := by rfl

/-- Sum-of-squares form $P'(r) = \sqrt{(P + r \alpha_P)^2 + (r \alpha_\phi)^2}$ of the shifted
cylindrical radius. -/
theorem shiftedRadialDist_eq_sqrt_sq_add_sq (P α_P α_Phi r : ℝ) :
    shiftedRadialDist P α_P α_Phi r = Real.sqrt ((P + r * α_P) ^ 2 + (r * α_Phi) ^ 2) := by
  rw [shiftedRadialDist_def]
  congr 1
  ring

/-- Second-order Taylor derivatives of `shiftedRadialDist` at $r = 0$ for $P > 0$:
$P'(0) = P$, $(P')'(0) = \alpha_P$, and $(P')''(0) = \alpha_\phi^2 / P$, matching the two-term
expansion $P'(\sigma) - P = \sigma \alpha_P + \frac{\sigma^2}{2 P}\alpha_\phi^2 + O(\sigma^3)$
(`Note20231128.tex`, line 962). -/
theorem shiftedRadialDist_taylor_zero {P : ℝ} (hP : 0 < P) (α_P α_Phi : ℝ) :
    shiftedRadialDist P α_P α_Phi 0 = P ∧
    HasDerivAt (shiftedRadialDist P α_P α_Phi) α_P 0 ∧
    HasDerivAt (deriv (shiftedRadialDist P α_P α_Phi)) (α_Phi ^ 2 / P) 0 := by
  set q : ℝ → ℝ := fun r ↦ P ^ 2 + 2 * P * r * α_P + r ^ 2 * (α_P ^ 2 + α_Phi ^ 2)
  have hq0 : q 0 = P ^ 2 := by dsimp [q]; ring
  have hf_eq : shiftedRadialDist P α_P α_Phi = fun r ↦ Real.sqrt (q r) := by
    ext r
    rfl
  have hf0 : shiftedRadialDist P α_P α_Phi 0 = P := by
    rw [hf_eq]
    dsimp only
    rw [hq0, Real.sqrt_sq hP.le]
  have hq_deriv : ∀ r : ℝ, HasDerivAt q (2 * P * α_P + 2 * r * (α_P ^ 2 + α_Phi ^ 2)) r := by
    intro r
    have h1 : HasDerivAt (fun s : ℝ ↦ P ^ 2 + (2 * P * α_P) * s) (2 * P * α_P) r := by
      convert (hasDerivAt_const r (P ^ 2)).add
        ((hasDerivAt_id' r).const_mul (2 * P * α_P)) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (α_P ^ 2 + α_Phi ^ 2) * s ^ 2)
        (2 * r * (α_P ^ 2 + α_Phi ^ 2)) r := by
      convert (hasDerivAt_pow 2 r).const_mul (α_P ^ 2 + α_Phi ^ 2) using 1
      ring
    have hsum := h1.add h2
    have hfun : (fun s : ℝ ↦ P ^ 2 + (2 * P * α_P) * s) +
        (fun s : ℝ ↦ (α_P ^ 2 + α_Phi ^ 2) * s ^ 2) = q := by
      ext s
      dsimp [q]
      ring
    rwa [hfun] at hsum
  have hf_deriv : ∀ {r : ℝ}, q r ≠ 0 →
      HasDerivAt (shiftedRadialDist P α_P α_Phi)
        ((P * α_P + r * (α_P ^ 2 + α_Phi ^ 2)) / shiftedRadialDist P α_P α_Phi r) r := by
    intro r hqr
    have hs := (hq_deriv r).sqrt hqr
    rw [← hf_eq] at hs
    convert hs using 1
    rw [hf_eq]
    dsimp only
    ring
  have hq0_pos : 0 < q 0 := by
    rw [hq0]
    exact sq_pos_of_pos hP
  have hf1 : HasDerivAt (shiftedRadialDist P α_P α_Phi) α_P 0 := by
    convert hf_deriv hq0_pos.ne' using 1
    rw [hf0]
    field_simp [hP.ne']
    ring
  refine ⟨hf0, hf1, ?_⟩
  have hq_cont : Continuous q := by dsimp [q]; fun_prop
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < q r :=
    (hq_cont.tendsto 0).eventually (eventually_gt_nhds hq0_pos)
  have hderiv_ev : deriv (shiftedRadialDist P α_P α_Phi) =ᶠ[𝓝 0]
      fun r ↦ (P * α_P + r * (α_P ^ 2 + α_Phi ^ 2)) / shiftedRadialDist P α_P α_Phi r := by
    filter_upwards [hev] with r hr
    exact (hf_deriv hr.ne').deriv
  have hnum : HasDerivAt (fun r : ℝ ↦ P * α_P + r * (α_P ^ 2 + α_Phi ^ 2))
      (α_P ^ 2 + α_Phi ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (P * α_P)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (α_P ^ 2 + α_Phi ^ 2)) using 1
    ring
  have hquot := hnum.div hf1 (by rw [hf0]; exact hP.ne')
  have hquot' : HasDerivAt
      (fun r ↦ (P * α_P + r * (α_P ^ 2 + α_Phi ^ 2)) / shiftedRadialDist P α_P α_Phi r)
      (α_Phi ^ 2 / P) 0 := by
    convert hquot using 1
    rw [hf0]
    field_simp [hP.ne']
    ring
  exact hquot'.congr_of_eventuallyEq hderiv_ev

private lemma continuous_inner_sphere (v : Vec3) :
    Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ ⟪(α.1 : Vec3), v⟫) := by
  simp_rw [inner_vec3_eq]
  fun_prop

private lemma integral_sphereMeasure_of_odd (g : Vec3 → ℝ) (hodd : ∀ x : Vec3, g (-x) = -g x) :
    ∫ α : Metric.sphere (0 : Vec3) 1, g α.1 ∂sphereMeasure = 0 := by
  have h1 := integral_sphereMeasure_neg g
  simp_rw [hodd] at h1
  rw [integral_neg] at h1
  linarith

/-- Evaluation of the two-term Taylor spherical integral in `\eqref{eq:ubd_tube}`
(`Note20231128.tex`, lines 960–966): for any unit radial basis vector $\bm{e}_P \in \mathbb{R}^3$
and azimuthal vector $\bm{e}_\phi \in \mathbb{R}^3$,
$$-\frac{\sigma^2}{m} \int_{S^2} (\bm{\alpha}\cdot\bm{e}_P)
\Big(\rho_P + \Big(\sigma (\bm{\alpha}\cdot\bm{e}_P) +
\frac{\sigma^2}{2 P}(\bm{\alpha}\cdot\bm{e}_\phi)^2\Big)\rho_P'\Big)\,d\Omega(\bm{\alpha})
= -\frac{4\pi}{3}\frac{\sigma^3}{m}\rho_P'.$$ -/
theorem farField_taylor_spherical_integral {e_P : Vec3} (he_P : ‖e_P‖ = 1) (e_Phi : Vec3)
    (σ m P ρP ρP' : ℝ) :
    -(σ ^ 2 / m) * ∫ α : Metric.sphere (0 : Vec3) 1,
        ⟪(α.1 : Vec3), e_P⟫ *
          (ρP + (σ * ⟪(α.1 : Vec3), e_P⟫ +
            (σ ^ 2 / (2 * P)) * ⟪(α.1 : Vec3), e_Phi⟫ ^ 2) * ρP')
        ∂sphereMeasure =
      -(4 * Real.pi / 3) * (σ ^ 3 / m) * ρP' := by
  have hcP : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ ⟪(α.1 : Vec3), e_P⟫) :=
    continuous_inner_sphere e_P
  have hcPhi : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ ⟪(α.1 : Vec3), e_Phi⟫) :=
    continuous_inner_sphere e_Phi
  let f₁ : Metric.sphere (0 : Vec3) 1 → ℝ := fun α ↦ ρP * ⟪(α.1 : Vec3), e_P⟫
  let f₂ : Metric.sphere (0 : Vec3) 1 → ℝ := fun α ↦ (σ * ρP') * ⟪(α.1 : Vec3), e_P⟫ ^ 2
  let f₃ : Metric.sphere (0 : Vec3) 1 → ℝ := fun α ↦
    ((σ ^ 2 / (2 * P)) * ρP') * (⟪(α.1 : Vec3), e_P⟫ * ⟪(α.1 : Vec3), e_Phi⟫ ^ 2)
  have hi₁ : Integrable f₁ sphereMeasure :=
    (continuous_const.mul hcP).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable f₂ sphereMeasure :=
    (continuous_const.mul (hcP.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₃ : Integrable f₃ sphereMeasure :=
    (continuous_const.mul (hcP.mul (hcPhi.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : (fun α : Metric.sphere (0 : Vec3) 1 ↦
      ⟪(α.1 : Vec3), e_P⟫ *
        (ρP + (σ * ⟪(α.1 : Vec3), e_P⟫ +
          (σ ^ 2 / (2 * P)) * ⟪(α.1 : Vec3), e_Phi⟫ ^ 2) * ρP')) =
      fun α ↦ (f₁ α + f₂ α) + f₃ α := by
    ext α
    dsimp [f₁, f₂, f₃]
    ring
  have hint₁ : ∫ α : Metric.sphere (0 : Vec3) 1, f₁ α ∂sphereMeasure = 0 := by
    dsimp [f₁]
    rw [integral_const_mul,
      integral_sphereMeasure_of_odd (fun x ↦ ⟪x, e_P⟫) (fun x ↦ by rw [inner_neg_left]),
      mul_zero]
  have hint₂ : ∫ α : Metric.sphere (0 : Vec3) 1, f₂ α ∂sphereMeasure =
      (σ * ρP') * (4 * Real.pi / 3) := by
    dsimp [f₂]
    rw [integral_const_mul, integral_sphereMeasure_inner_sq he_P]
  have hint₃ : ∫ α : Metric.sphere (0 : Vec3) 1, f₃ α ∂sphereMeasure = 0 := by
    dsimp [f₃]
    rw [integral_const_mul,
      integral_sphereMeasure_of_odd (fun x ↦ ⟪x, e_P⟫ * ⟪x, e_Phi⟫ ^ 2)
        (fun x ↦ by rw [inner_neg_left, inner_neg_left, neg_sq, neg_mul]),
      mul_zero]
  rw [hsplit, integral_add (f := fun α ↦ f₁ α + f₂ α) (g := f₃) (hi₁.add hi₂) hi₃,
    integral_add hi₁ hi₂, hint₁, hint₂, hint₃]
  ring

/-! ### Footnote 4: Boltzmann--Enskog equation of state and hydrostatic balance -/

/-- Boltzmann--Enskog equation of state
$p(\rho) = \rho R T \big(1 + \frac{2\pi}{3}\frac{\sigma^3}{m}\rho\big)$
(`Note20231128.tex`, Footnote 4, line 963). -/
def boltzmannEnskogPressure (σ m R T ρ : ℝ) : ℝ :=
  ρ * R * T * (1 + (2 * Real.pi / 3) * (σ ^ 3 / m) * ρ)

/-- Definitional unfolding of `boltzmannEnskogPressure`. -/
theorem boltzmannEnskogPressure_def (σ m R T ρ : ℝ) :
    boltzmannEnskogPressure σ m R T ρ =
      ρ * R * T * (1 + (2 * Real.pi / 3) * (σ ^ 3 / m) * ρ) := by rfl

/-- Footnote 4 (`Note20231128.tex`, line 963): under the Boltzmann--Enskog equation of state,
isothermal compressible Navier--Stokes--Fourier radial centrifugal hydrostatic balance
$\frac{dp}{dP} = \rho P \omega^2$ is equivalent (without Taylor approximation) to the far-field
differential equation $-P\frac{\omega^2}{R T} + \frac{\rho'}{\rho} =
-\frac{4\pi}{3}\frac{\sigma^3}{m}\rho'$. -/
theorem hydrostatic_balance_iff_farField_ode {R T P ρ' : ℝ} {ρ : ℝ → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hρP : 0 < ρ P) (hρ' : HasDerivAt ρ ρ' P)
    (σ m ω : ℝ) :
    HasDerivAt (fun r ↦ boltzmannEnskogPressure σ m R T (ρ r))
      (R * T * (1 + (4 * Real.pi / 3) * (σ ^ 3 / m) * ρ P) * ρ') P ∧
    (R * T * (1 + (4 * Real.pi / 3) * (σ ^ 3 / m) * ρ P) * ρ' = ρ P * P * ω ^ 2 ↔
      -P * (ω ^ 2 / (R * T)) + ρ' / ρ P = -(4 * Real.pi / 3) * (σ ^ 3 / m) * ρ') := by
  refine ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun r ↦ (R * T) * ρ r) ((R * T) * ρ') P :=
      hρ'.const_mul (R * T)
    have hquad : HasDerivAt
        (fun r ↦ (R * T * (2 * Real.pi / 3) * (σ ^ 3 / m)) * (ρ r * ρ r))
        ((R * T * (2 * Real.pi / 3) * (σ ^ 3 / m)) * (ρ' * ρ P + ρ P * ρ')) P :=
      (hρ'.mul hρ').const_mul (R * T * (2 * Real.pi / 3) * (σ ^ 3 / m))
    have hsum := hlin.add hquad
    have hfun : (fun r ↦ (R * T) * ρ r) +
        (fun r ↦ (R * T * (2 * Real.pi / 3) * (σ ^ 3 / m)) * (ρ r * ρ r)) =
        fun r ↦ boltzmannEnskogPressure σ m R T (ρ r) := by
      ext r
      dsimp only [Pi.add_apply, boltzmannEnskogPressure]
      ring
    rw [hfun] at hsum
    convert hsum using 1
    ring
  · have hRTρ_ne : R * T * ρ P ≠ 0 := by positivity
    have hid : (R * T * ρ P) *
        ((-P * (ω ^ 2 / (R * T)) + ρ' / ρ P) - (-(4 * Real.pi / 3) * (σ ^ 3 / m) * ρ')) =
        R * T * (1 + (4 * Real.pi / 3) * (σ ^ 3 / m) * ρ P) * ρ' - ρ P * P * ω ^ 2 := by
      field_simp [hR.ne', hT.ne', hρP.ne']
      ring
    constructor <;> intro h
    · have h0 : (R * T * ρ P) *
          ((-P * (ω ^ 2 / (R * T)) + ρ' / ρ P) - (-(4 * Real.pi / 3) * (σ ^ 3 / m) * ρ')) = 0 := by
        rw [hid, h, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hRTρ_ne)
    · have h0 : R * T * (1 + (4 * Real.pi / 3) * (σ ^ 3 / m) * ρ P) * ρ' - ρ P * P * ω ^ 2 =
          0 := by
        rw [← hid, h, sub_self, mul_zero]
      exact sub_eq_zero.mp h0

/-! ### Lambert $W$ radial density profile and ODE uniqueness (`\eqref{eq:LW}`) -/

/-- Exact Lambert $W$ radial density profile for the two-term Taylor approximation (and exact
Navier--Stokes--Fourier hydrostatic balance) of the Boltzmann--Enskog rigid-body rotation equation:
$$\rho_{\mathrm{LW}}(P) = C \exp\Big(-W_0\Big(\frac{4\pi}{3}\frac{\sigma^3}{m} C
\exp\Big(\frac{\omega^2 P^2}{2 R T}\Big)\Big) + \frac{\omega^2 P^2}{2 R T}\Big).$$ -/
def lambertWRadialProfile (σ m R T ω C P : ℝ) : ℝ :=
  C * Real.exp (-Real.lambertW ((4 * Real.pi / 3) * (σ ^ 3 / m) * C *
    Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T))) + ω ^ 2 * P ^ 2 / (2 * R * T))

/-- Definitional unfolding of `lambertWRadialProfile`. -/
theorem lambertWRadialProfile_def (σ m R T ω C P : ℝ) :
    lambertWRadialProfile σ m R T ω C P =
      C * Real.exp (-Real.lambertW ((4 * Real.pi / 3) * (σ ^ 3 / m) * C *
        Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T))) + ω ^ 2 * P ^ 2 / (2 * R * T)) := by rfl

private lemma arg_pos {σ m R T ω C : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hC : 0 < C) (P : ℝ) :
    0 < (4 * Real.pi / 3) * (σ ^ 3 / m) * C * Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T)) := by
  positivity

private lemma neg_exp_neg_one_le_arg {σ m R T ω C : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hC : 0 < C) (P : ℝ) :
    -Real.exp (-1) ≤ (4 * Real.pi / 3) * (σ ^ 3 / m) * C *
      Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T)) := by
  have h1 : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos (-1))
  exact h1.le.trans (arg_pos hσ hm hC P).le

/-- Using $W_0(x) e^{W_0(x)} = x$, the Lambert $W$ profile simplifies to
$\rho_{\mathrm{LW}}(P) = \frac{3 m}{4\pi \sigma^3}
W_0\big(\frac{4\pi}{3}\frac{\sigma^3}{m} C \exp(\frac{\omega^2 P^2}{2 R T})\big)$,
exhibiting cancellation of $C$ outside the argument of $W_0$. -/
theorem lambertWRadialProfile_eq_mul_lambertW {σ m R T ω C : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hC : 0 < C) (P : ℝ) :
    lambertWRadialProfile σ m R T ω C P =
      (3 * m / (4 * Real.pi * σ ^ 3)) *
        Real.lambertW ((4 * Real.pi / 3) * (σ ^ 3 / m) * C *
          Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T))) := by
  set x : ℝ := (4 * Real.pi / 3) * (σ ^ 3 / m) * C * Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T))
  have hx_pos : 0 < x := arg_pos hσ hm hC P
  have hx_ge : -Real.exp (-1) ≤ x := neg_exp_neg_one_le_arg hσ hm hC P
  have hW_ne : Real.lambertW x ≠ 0 := (Real.lambertW_pos hx_pos).ne'
  have hexpW : Real.exp (Real.lambertW x) = x / Real.lambertW x :=
    Real.exp_lambertW hx_ge hW_ne
  rw [lambertWRadialProfile_def]
  change C * Real.exp (-Real.lambertW x + ω ^ 2 * P ^ 2 / (2 * R * T)) =
    (3 * m / (4 * Real.pi * σ ^ 3)) * Real.lambertW x
  rw [Real.exp_add, Real.exp_neg, hexpW, inv_div]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [x]
  field_simp [hσ.ne', hm.ne', hC.ne', hpi]

/-- Strict positivity of the Lambert $W$ radial density profile for positive parameters. -/
theorem lambertWRadialProfile_pos {σ m R T ω C : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hC : 0 < C) (P : ℝ) :
    0 < lambertWRadialProfile σ m R T ω C P := by
  rw [lambertWRadialProfile_eq_mul_lambertW hσ hm hC P]
  have hW : 0 < Real.lambertW ((4 * Real.pi / 3) * (σ ^ 3 / m) * C *
      Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T))) :=
    Real.lambertW_pos (arg_pos hσ hm hC P)
  positivity

/-- At zero angular velocity ($\omega = 0$), the Lambert $W$ profile is radially constant. -/
theorem lambertWRadialProfile_zero_omega (σ m R T C P : ℝ) :
    lambertWRadialProfile σ m R T 0 C P = lambertWRadialProfile σ m R T 0 C 0 := by
  simp [lambertWRadialProfile_def]

private lemma hasDerivAt_quadArg {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (ω P : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ω ^ 2 * r ^ 2 / (2 * R * T)) (ω ^ 2 * P / (R * T)) P := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * P) P := by
    convert hasDerivAt_pow 2 P using 1
    ring
  have h2 : HasDerivAt (fun r : ℝ ↦ (ω ^ 2 / (2 * R * T)) * r ^ 2)
      ((ω ^ 2 / (2 * R * T)) * (2 * P)) P := h1.const_mul (ω ^ 2 / (2 * R * T))
  have hfun : (fun r : ℝ ↦ (ω ^ 2 / (2 * R * T)) * r ^ 2) =
      fun r : ℝ ↦ ω ^ 2 * r ^ 2 / (2 * R * T) := by
    ext r
    ring
  rw [hfun] at h2
  convert h2 using 1
  field_simp [hR.ne', hT.ne']

/-- Exact differential equation satisfied by `lambertWRadialProfile`:
$-P \frac{\omega^2}{R T} + \frac{d \ln \rho_{\mathrm{LW}}}{d P} =
-\frac{4\pi}{3}\frac{\sigma^3}{m} \frac{d \rho_{\mathrm{LW}}}{d P}$. -/
theorem hasDerivAt_lambertWRadialProfile_log_add_linear {σ m R T ω C : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hR : 0 < R) (hT : 0 < T) (hC : 0 < C) (P : ℝ) :
    ∃ ρ' : ℝ,
      HasDerivAt (lambertWRadialProfile σ m R T ω C) ρ' P ∧
      HasDerivAt (fun r ↦ Real.log (lambertWRadialProfile σ m R T ω C r))
        (ρ' / lambertWRadialProfile σ m R T ω C P) P ∧
      -P * (ω ^ 2 / (R * T)) + ρ' / lambertWRadialProfile σ m R T ω C P =
        -(4 * Real.pi / 3) * (σ ^ 3 / m) * ρ' := by
  set a : ℝ := (4 * Real.pi / 3) * (σ ^ 3 / m)
  set c : ℝ := 3 * m / (4 * Real.pi * σ ^ 3)
  set q : ℝ → ℝ := fun r ↦ ω ^ 2 * r ^ 2 / (2 * R * T)
  set x : ℝ → ℝ := fun r ↦ a * C * Real.exp (q r)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hac : a * c = 1 := by
    dsimp [a, c]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hσ.ne', hm.ne', hpi]
  have hq : HasDerivAt q (ω ^ 2 * P / (R * T)) P := hasDerivAt_quadArg hR hT ω P
  have hx : HasDerivAt x (a * C * (Real.exp (q P) * (ω ^ 2 * P / (R * T)))) P :=
    (hq.exp).const_mul (a * C)
  have hxP_pos : 0 < x P := by
    dsimp [x, a]
    exact arg_pos hσ hm hC P
  have hxP_gt : -Real.exp (-1) < x P :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).trans hxP_pos
  have hW : HasDerivAt Real.lambertW
      (Real.lambertW (x P) / (x P * (1 + Real.lambertW (x P)))) (x P) :=
    Real.hasDerivAt_lambertW_of_ne_zero hxP_gt hxP_pos.ne'
  set ρ' : ℝ := c * (Real.lambertW (x P) / (x P * (1 + Real.lambertW (x P))) *
    (a * C * (Real.exp (q P) * (ω ^ 2 * P / (R * T)))))
  have hρ_eq : lambertWRadialProfile σ m R T ω C = fun r ↦ c * Real.lambertW (x r) := by
    ext r
    exact lambertWRadialProfile_eq_mul_lambertW hσ hm hC r
  have hρ_deriv : HasDerivAt (lambertWRadialProfile σ m R T ω C) ρ' P := by
    rw [hρ_eq]
    exact (hW.comp P hx).const_mul c
  have hρP_pos : 0 < lambertWRadialProfile σ m R T ω C P :=
    lambertWRadialProfile_pos hσ hm hC P
  have hlog_deriv : HasDerivAt (fun r ↦ Real.log (lambertWRadialProfile σ m R T ω C r))
      (ρ' / lambertWRadialProfile σ m R T ω C P) P :=
    hρ_deriv.log hρP_pos.ne'
  refine ⟨ρ', hρ_deriv, hlog_deriv, ?_⟩
  have hρP_val : lambertWRadialProfile σ m R T ω C P = c * Real.lambertW (x P) := by
    rw [hρ_eq]
  have hW_pos : 0 < Real.lambertW (x P) := Real.lambertW_pos hxP_pos
  have h1W_ne : 1 + Real.lambertW (x P) ≠ 0 := by linarith
  have hρ'_simp : ρ' = (c * Real.lambertW (x P) / (1 + Real.lambertW (x P))) *
      (ω ^ 2 * P / (R * T)) := by
    dsimp only [ρ', x]
    have hexp_ne : Real.exp (q P) ≠ 0 := Real.exp_ne_zero _
    field_simp [ha_pos.ne', hC.ne', hexp_ne, h1W_ne]
  rw [hρP_val, hρ'_simp]
  have hcancel : ((c * Real.lambertW (x P) / (1 + Real.lambertW (x P))) * (ω ^ 2 * P / (R * T))) /
      (c * Real.lambertW (x P)) = (ω ^ 2 * P / (R * T)) / (1 + Real.lambertW (x P)) := by
    field_simp [hc_pos.ne', hW_pos.ne', h1W_ne]
  rw [hcancel]
  have hright : -(4 * Real.pi / 3) * (σ ^ 3 / m) *
      ((c * Real.lambertW (x P) / (1 + Real.lambertW (x P))) * (ω ^ 2 * P / (R * T))) =
      -((a * c) * Real.lambertW (x P) / (1 + Real.lambertW (x P))) * (ω ^ 2 * P / (R * T)) := by
    dsimp only [a]
    ring
  rw [hright, hac]
  field_simp [hR.ne', hT.ne', h1W_ne]
  ring

/-- Converse general-solution uniqueness for `\eqref{eq:LW}` (`Note20231128.tex`, lines 963–967):
every strictly positive differentiable solution $\rho : \mathbb{R} \to \mathbb{R}$ of
$-P\frac{\omega^2}{R T} + \frac{\rho'(P)}{\rho(P)} = -\frac{4\pi}{3}\frac{\sigma^3}{m}\rho'(P)$
coincides with `lambertWRadialProfile σ m R T ω C` for
$C = \rho(0)\exp\big(\frac{4\pi}{3}\frac{\sigma^3}{m}\rho(0)\big) > 0$. -/
theorem eq_lambertWRadialProfile_of_ode {σ m R T ω : ℝ} {ρ : ℝ → ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hR : 0 < R) (hT : 0 < T)
    (hρ_pos : ∀ P : ℝ, 0 < ρ P)
    (hode : ∀ P : ℝ, ∃ ρ' : ℝ, HasDerivAt ρ ρ' P ∧
      -P * (ω ^ 2 / (R * T)) + ρ' / ρ P = -(4 * Real.pi / 3) * (σ ^ 3 / m) * ρ') :
    0 < ρ 0 * Real.exp ((4 * Real.pi / 3) * (σ ^ 3 / m) * ρ 0) ∧
    ∀ P : ℝ, ρ P = lambertWRadialProfile σ m R T ω
      (ρ 0 * Real.exp ((4 * Real.pi / 3) * (σ ^ 3 / m) * ρ 0)) P := by
  set a : ℝ := (4 * Real.pi / 3) * (σ ^ 3 / m)
  set C : ℝ := ρ 0 * Real.exp (a * ρ 0)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < C := mul_pos (hρ_pos 0) (Real.exp_pos _)
  refine ⟨hC, fun P ↦ ?_⟩
  let G : ℝ → ℝ := fun r ↦ Real.log (ρ r) + a * ρ r - ω ^ 2 * r ^ 2 / (2 * R * T)
  have hG_deriv : ∀ r : ℝ, HasDerivAt G 0 r := by
    intro r
    obtain ⟨ρ', hρ', hr_ode⟩ := hode r
    have hlog : HasDerivAt (fun s ↦ Real.log (ρ s)) (ρ' / ρ r) r :=
      hρ'.log (hρ_pos r).ne'
    have hlin : HasDerivAt (fun s ↦ a * ρ s) (a * ρ') r := hρ'.const_mul a
    have hq : HasDerivAt (fun s ↦ ω ^ 2 * s ^ 2 / (2 * R * T)) (ω ^ 2 * r / (R * T)) r :=
      hasDerivAt_quadArg hR hT ω r
    have hcomb := (hlog.add hlin).sub hq
    have hfun : ((fun s ↦ Real.log (ρ s)) + (fun s ↦ a * ρ s)) -
        (fun s ↦ ω ^ 2 * s ^ 2 / (2 * R * T)) = G := rfl
    rw [hfun] at hcomb
    convert hcomb using 1
    have hrew : -r * (ω ^ 2 / (R * T)) = -(ω ^ 2 * r / (R * T)) := by ring
    have ha_ode : -(4 * Real.pi / 3) * (σ ^ 3 / m) * ρ' = -(a * ρ') := by
      dsimp [a]
      ring
    linarith [hr_ode, hrew, ha_ode]
  have hG_eq : G P = G 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hG_deriv r).differentiableAt)
      (fun r ↦ (hG_deriv r).deriv) P 0
  have hG0 : G 0 = Real.log C := by
    dsimp [G, C]
    rw [Real.log_mul (hρ_pos 0).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hlog_eq : a * ρ P + 1 * Real.log (ρ P) =
      Real.log C + ω ^ 2 * P ^ 2 / (2 * R * T) := by
    rw [hG0] at hG_eq
    dsimp [G] at hG_eq
    linarith [hG_eq]
  have hW := Real.eq_lambertW_of_add_log ha zero_lt_one (hρ_pos P) hlog_eq
  rw [hW, lambertWRadialProfile_eq_mul_lambertW hσ hm hC P]
  have harg : (a / 1) * Real.exp ((Real.log C + ω ^ 2 * P ^ 2 / (2 * R * T)) / 1) =
      a * C * Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T)) := by
    rw [div_one, div_one, Real.exp_add, Real.exp_log hC]
    ring
  rw [harg]
  congr 1
  dsimp [a]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hσ.ne', hm.ne', hpi]

/-! ### Boltzmann centrifugal profile and sub-Boltzmann growth comparison -/

/-- Classical Boltzmann centrifugal radial density profile
$\rho_{\mathrm{B}}(P) = \rho_0 \exp\big(\frac{\omega^2 P^2}{2 R T}\big)$ obtained when the Enskog
collision-transfer integral is omitted (`Note20231128.tex`, lines 954, 958, 995–996). -/
def boltzmannRadialProfile (R T ω ρ₀ P : ℝ) : ℝ :=
  ρ₀ * Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T))

/-- Definitional unfolding of `boltzmannRadialProfile`. -/
theorem boltzmannRadialProfile_def (R T ω ρ₀ P : ℝ) :
    boltzmannRadialProfile R T ω ρ₀ P = ρ₀ * Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T)) := by rfl

/-- At zero angular velocity ($\omega = 0$), the Boltzmann radial profile is identically constant
$\rho_0$ (`Note20231128.tex`, line 954). -/
theorem boltzmannRadialProfile_zero_omega (R T ρ₀ P : ℝ) :
    boltzmannRadialProfile R T 0 ρ₀ P = ρ₀ := by
  simp [boltzmannRadialProfile_def]

/-- Exact differential equation satisfied by `boltzmannRadialProfile` (corresponding to
`\eqref{eq:ubd_tube}` with the right-hand side omitted, `Note20231128.tex`, lines 995–996):
$-P \frac{\omega^2}{R T} + \frac{d \ln \rho_{\mathrm{B}}}{d P} = 0$. -/
theorem hasDerivAt_boltzmannRadialProfile_log_ode {R T ρ₀ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hρ₀ : 0 < ρ₀) (ω P : ℝ) :
    ∃ ρ' : ℝ,
      HasDerivAt (boltzmannRadialProfile R T ω ρ₀) ρ' P ∧
      HasDerivAt (fun r ↦ Real.log (boltzmannRadialProfile R T ω ρ₀ r))
        (ρ' / boltzmannRadialProfile R T ω ρ₀ P) P ∧
      -P * (ω ^ 2 / (R * T)) + ρ' / boltzmannRadialProfile R T ω ρ₀ P = 0 := by
  have hq : HasDerivAt (fun r : ℝ ↦ ω ^ 2 * r ^ 2 / (2 * R * T)) (ω ^ 2 * P / (R * T)) P :=
    hasDerivAt_quadArg hR hT ω P
  set ρ' : ℝ := ρ₀ * (Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T)) * (ω ^ 2 * P / (R * T)))
  have hρ_deriv : HasDerivAt (boltzmannRadialProfile R T ω ρ₀) ρ' P := by
    have hfun : boltzmannRadialProfile R T ω ρ₀ =
        fun r ↦ ρ₀ * Real.exp (ω ^ 2 * r ^ 2 / (2 * R * T)) := by
      ext r
      exact boltzmannRadialProfile_def R T ω ρ₀ r
    rw [hfun]
    exact hq.exp.const_mul ρ₀
  have hρP_pos : 0 < boltzmannRadialProfile R T ω ρ₀ P := by
    rw [boltzmannRadialProfile_def]
    positivity
  refine ⟨ρ', hρ_deriv, hρ_deriv.log hρP_pos.ne', ?_⟩
  rw [boltzmannRadialProfile_def]
  dsimp only [ρ']
  have hexp_ne : Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hR.ne', hT.ne', hρ₀.ne', hexp_ne]
  ring

/-- With $C = \rho_0 \exp\big(\frac{4\pi}{3}\frac{\sigma^3}{m}\rho_0\big)$, the Lambert $W$ radial
profile takes the axis value $\rho_{\mathrm{LW}}(0) = \rho_0$. -/
theorem lambertWRadialProfile_zero_eq {σ m ρ₀ : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hρ₀ : 0 < ρ₀) (R T ω : ℝ) :
    lambertWRadialProfile σ m R T ω
      (ρ₀ * Real.exp ((4 * Real.pi / 3) * (σ ^ 3 / m) * ρ₀)) 0 = ρ₀ := by
  set a : ℝ := (4 * Real.pi / 3) * (σ ^ 3 / m)
  set C : ℝ := ρ₀ * Real.exp (a * ρ₀)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < C := mul_pos hρ₀ (Real.exp_pos _)
  rw [lambertWRadialProfile_eq_mul_lambertW hσ hm hC 0]
  have harg : a * C * Real.exp (ω ^ 2 * 0 ^ 2 / (2 * R * T)) =
      (a * ρ₀) * Real.exp (a * ρ₀) := by
    dsimp [C]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, mul_one]
    ring
  change (3 * m / (4 * Real.pi * σ ^ 3)) *
      Real.lambertW (a * C * Real.exp (ω ^ 2 * 0 ^ 2 / (2 * R * T))) = ρ₀
  have hw_ge : -1 ≤ a * ρ₀ := by linarith [mul_pos ha hρ₀]
  rw [harg, Real.lambertW_mul_exp_self hw_ge]
  dsimp [a]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hσ.ne', hm.ne', hpi]

/-- Sub-Boltzmann growth (`Note20231128.tex`, lines 958, 995–996): for common axis density
$\rho_0 > 0$, nonzero angular velocity $\omega \ne 0$, and $P \ne 0$, the Boltzmann--Enskog
Lambert $W$ profile is strictly smaller than the classical Boltzmann profile:
$\rho_{\mathrm{LW}}(P) < \rho_{\mathrm{B}}(P)$. -/
theorem lambertWRadialProfile_lt_boltzmannRadialProfile {σ m R T ω ρ₀ P : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hR : 0 < R) (hT : 0 < T) (hρ₀ : 0 < ρ₀)
    (hω : ω ≠ 0) (hP : P ≠ 0) :
    lambertWRadialProfile σ m R T ω
      (ρ₀ * Real.exp ((4 * Real.pi / 3) * (σ ^ 3 / m) * ρ₀)) P <
      boltzmannRadialProfile R T ω ρ₀ P := by
  set a : ℝ := (4 * Real.pi / 3) * (σ ^ 3 / m)
  set q : ℝ := ω ^ 2 * P ^ 2 / (2 * R * T)
  set C : ℝ := ρ₀ * Real.exp (a * ρ₀)
  set w : ℝ := a * ρ₀ * Real.exp q
  have ha : 0 < a := by dsimp [a]; positivity
  have hq : 0 < q := div_pos (mul_pos (sq_pos_of_ne_zero hω) (sq_pos_of_ne_zero hP))
    (by positivity)
  have hC : 0 < C := mul_pos hρ₀ (Real.exp_pos _)
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_ge : -1 ≤ w := by linarith
  have haρ_lt_w : a * ρ₀ < w := by
    dsimp [w]
    exact lt_mul_of_one_lt_right (mul_pos ha hρ₀) (Real.one_lt_exp_iff.mpr hq)
  have harg_lt : a * C * Real.exp q < w * Real.exp w := by
    have heq : a * C * Real.exp q = w * Real.exp (a * ρ₀) := by
      dsimp [C, w]
      ring
    rw [heq]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr haρ_lt_w) hw_pos
  have hneg : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos (-1))
  have harg_pos : 0 < a * C * Real.exp q := by positivity
  have hW_lt : Real.lambertW (a * C * Real.exp q) < w := by
    calc Real.lambertW (a * C * Real.exp q)
        < Real.lambertW (w * Real.exp w) :=
          Real.lambertW_strictMonoOn (hneg.le.trans harg_pos.le)
            (hneg.le.trans (mul_pos hw_pos (Real.exp_pos _)).le) harg_lt
      _ = w := Real.lambertW_mul_exp_self hw_ge
  rw [lambertWRadialProfile_eq_mul_lambertW hσ hm hC P, boltzmannRadialProfile_def]
  change (3 * m / (4 * Real.pi * σ ^ 3)) * Real.lambertW (a * C * Real.exp q) <
    ρ₀ * Real.exp q
  have hc_pos : 0 < 3 * m / (4 * Real.pi * σ ^ 3) := by positivity
  have hcw : (3 * m / (4 * Real.pi * σ ^ 3)) * w = ρ₀ * Real.exp q := by
    dsimp [w, a]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hσ.ne', hm.ne', hpi]
  rw [← hcw]
  exact mul_lt_mul_of_pos_left hW_lt hc_pos

/-! ### Far-field quadratic asymptotic, monotonicity, and unbounded growth -/

/-- Sharp quadratic far-field asymptotic law for the Lambert $W$ radial profile:
$$\lim_{P \to \infty} \frac{\rho_{\mathrm{LW}}(P)}{P^2} =
\frac{3 m \omega^2}{8 \pi \sigma^3 R T}.$$ -/
theorem tendsto_lambertWRadialProfile_div_sq {σ m R T ω C : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hR : 0 < R) (hT : 0 < T) (hω : ω ≠ 0) (hC : 0 < C) :
    Tendsto (fun P : ℝ ↦ lambertWRadialProfile σ m R T ω C P / P ^ 2)
      atTop (𝓝 (3 * m * ω ^ 2 / (8 * Real.pi * σ ^ 3 * R * T))) := by
  set a : ℝ := (4 * Real.pi / 3) * (σ ^ 3 / m)
  set c : ℝ := 3 * m / (4 * Real.pi * σ ^ 3)
  set k : ℝ := ω ^ 2 / (2 * R * T)
  set x : ℝ → ℝ := fun P ↦ a * C * Real.exp (k * P ^ 2)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hk_pos : 0 < k := by
    dsimp [k]
    exact div_pos (sq_pos_of_ne_zero hω) (by positivity)
  have hx_atTop : Tendsto x atTop atTop := by
    have hp2 : Tendsto (fun P : ℝ ↦ P ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have hkp2 : Tendsto (fun P : ℝ ↦ k * P ^ 2) atTop atTop := hp2.const_mul_atTop hk_pos
    have hexp : Tendsto (fun P : ℝ ↦ Real.exp (k * P ^ 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hkp2
    exact hexp.const_mul_atTop (mul_pos ha_pos hC)
  have hW_div_log : Tendsto (fun P : ℝ ↦ Real.lambertW (x P) / Real.log (x P)) atTop (𝓝 1) :=
    Real.tendsto_lambertW_div_log_atTop.comp hx_atTop
  have hlog_div : Tendsto (fun P : ℝ ↦ Real.log (x P) / (k * P ^ 2)) atTop (𝓝 1) := by
    have hconst_div : Tendsto (fun P : ℝ ↦ Real.log (a * C) / (k * P ^ 2)) atTop (𝓝 0) := by
      have hp2 : Tendsto (fun P : ℝ ↦ P ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
      have hkp2 : Tendsto (fun P : ℝ ↦ k * P ^ 2) atTop atTop := hp2.const_mul_atTop hk_pos
      exact tendsto_const_nhds.div_atTop hkp2
    have hsum : Tendsto (fun P : ℝ ↦ Real.log (a * C) / (k * P ^ 2) + 1) atTop (𝓝 1) := by
      simpa using hconst_div.add (tendsto_const_nhds (x := (1 : ℝ)))
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    have haC_ne : a * C ≠ 0 := (mul_pos ha_pos hC).ne'
    have hkp2_ne : k * P ^ 2 ≠ 0 := (mul_pos hk_pos (sq_pos_of_pos hP)).ne'
    dsimp only [x]
    rw [Real.log_mul haC_ne (Real.exp_ne_zero _), Real.log_exp]
    field_simp [hkp2_ne]
  have hprod : Tendsto
      (fun P : ℝ ↦ (c * k) * ((Real.lambertW (x P) / Real.log (x P)) *
        (Real.log (x P) / (k * P ^ 2))))
      atTop (𝓝 ((c * k) * (1 * 1))) :=
    tendsto_const_nhds.mul (hW_div_log.mul hlog_div)
  have hlim_eq : (c * k) * (1 * 1) = 3 * m * ω ^ 2 / (8 * Real.pi * σ ^ 3 * R * T) := by
    dsimp [c, k]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hσ.ne', hm.ne', hR.ne', hT.ne', hpi]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hx_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
    with P hP hxP
  have hlogx_ne : Real.log (x P) ≠ 0 := (Real.log_pos hxP).ne'
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hP_ne : P ≠ 0 := hP.ne'
  have hρ_eq : lambertWRadialProfile σ m R T ω C P = c * Real.lambertW (x P) := by
    have h1 := lambertWRadialProfile_eq_mul_lambertW (R := R) (T := T) (ω := ω) hσ hm hC P
    have harg : (4 * Real.pi / 3) * (σ ^ 3 / m) * C * Real.exp (ω ^ 2 * P ^ 2 / (2 * R * T)) =
        x P := by
      dsimp only [x, a, k]
      ring_nf
    rwa [harg] at h1
  rw [hρ_eq]
  field_simp [hlogx_ne, hk_ne, hP_ne]

/-- For nonzero angular velocity $\omega \ne 0$, the Lambert $W$ radial profile is strictly
increasing in $P \in [0, \infty)$. -/
theorem strictMonoOn_lambertWRadialProfile_Ici {σ m R T ω C : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hR : 0 < R) (hT : 0 < T) (hω : ω ≠ 0) (hC : 0 < C) :
    StrictMonoOn (lambertWRadialProfile σ m R T ω C) (Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  rw [lambertWRadialProfile_eq_mul_lambertW hσ hm hC P₁,
    lambertWRadialProfile_eq_mul_lambertW hσ hm hC P₂]
  have hc_pos : 0 < 3 * m / (4 * Real.pi * σ ^ 3) := by positivity
  refine mul_lt_mul_of_pos_left (Real.lambertW_strictMonoOn ?_ ?_ ?_) hc_pos
  · exact neg_exp_neg_one_le_arg hσ hm hC P₁
  · exact neg_exp_neg_one_le_arg hσ hm hC P₂
  · have haC_pos : 0 < (4 * Real.pi / 3) * (σ ^ 3 / m) * C := by positivity
    have hk_pos : 0 < ω ^ 2 / (2 * R * T) :=
      div_pos (sq_pos_of_ne_zero hω) (by positivity)
    have hsq : P₁ ^ 2 < P₂ ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg hP₁, abs_of_nonneg (hP₁.trans hlt.le)]
      exact hlt)
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) haC_pos
    have h1 : ω ^ 2 * P₁ ^ 2 / (2 * R * T) = (ω ^ 2 / (2 * R * T)) * P₁ ^ 2 := by ring
    have h2 : ω ^ 2 * P₂ ^ 2 / (2 * R * T) = (ω ^ 2 / (2 * R * T)) * P₂ ^ 2 := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hsq hk_pos

/-- Unbounded radial growth of the Lambert $W$ density profile as $P \to \infty$
for $\omega \ne 0$. -/
theorem tendsto_lambertWRadialProfile_atTop {σ m R T ω C : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hR : 0 < R) (hT : 0 < T) (hω : ω ≠ 0) (hC : 0 < C) :
    Tendsto (lambertWRadialProfile σ m R T ω C) atTop atTop := by
  have h1 := tendsto_lambertWRadialProfile_div_sq hσ hm hR hT hω hC
  have hlim_pos : 0 < 3 * m * ω ^ 2 / (8 * Real.pi * σ ^ 3 * R * T) :=
    div_pos (mul_pos (mul_pos (by norm_num) hm) (sq_pos_of_ne_zero hω)) (by positivity)
  have hp2 : Tendsto (fun P : ℝ ↦ P ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hmul : Tendsto (fun P : ℝ ↦ (lambertWRadialProfile σ m R T ω C P / P ^ 2) * P ^ 2)
      atTop atTop := h1.pos_mul_atTop hlim_pos hp2
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  exact div_mul_cancel₀ _ (sq_pos_of_pos hP).ne'

end Papers.arxiv_2312_03183
