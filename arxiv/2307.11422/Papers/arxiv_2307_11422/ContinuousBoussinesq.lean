module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishan Chand, Henrik Rosenberger, Benjamin
   Sanderse, "A pressure-free long-time stable reduced-order model for two-dimensional
   Rayleigh-B\'enard convection", arXiv:2307.11422 (v2), https://arxiv.org/abs/2307.11422v2, DOI:
   https://doi.org/10.1063/5.0168857. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous 2D Rayleigh–Bénard Boussinesq Equations and Diagnostics

Formalizes the continuous dimensionless Rayleigh–Bénard convection (RBC) setup, boundary conditions,
energy-neutrality identities, and global transport/statistical diagnostics from Sections 2 and 4 of
K. Chand, H. Rosenberger, and B. Sanderse, *A pressure-free long-time stable reduced-order model
for two-dimensional Rayleigh-Bénard convection* (`arXiv:2307.11422v2`, *Chaos* 34, 2024).

## Main declarations

- `RbcParameters`, `RbcParameters.viscCoeff`, `RbcParameters.diffCoeff`: dimensionless Rayleigh
  ($\mathrm{Ra}$) and Prandtl ($\mathrm{Pr}$) numbers together with the momentum viscosity
  coefficient $\sqrt{\mathrm{Pr}/\mathrm{Ra}}$ and thermal diffusivity coefficient
  $1/\sqrt{\mathrm{Pr}\,\mathrm{Ra}}$.
- `CavityDomain`, `CavityDomain.unitSquare`: rectangular cavity $(0, L) \times (0, H)$ and the
  unit-aspect-ratio square cavity.
- `IsPeriodicX`, `IsNoSlipTopBottom`, `IsIsothermalTopBottom`, `IsDivFree2D`,
  `linearConductionProfile`: lateral periodicity, top/bottom no-slip velocity and isothermal
  temperature boundary conditions, continuous incompressibility, and initial linear conduction
  profile $\theta(x, y) = 1 - y / H$.
- `continuous_pressure_gradient_orthogonal`, `continuous_momentum_convection_energy_neutral`,
  `continuous_temp_convection_energy_neutral`: continuous kinetic-energy and thermal-variance
  neutrality of pressure gradient, momentum convection, and temperature convection (Section 2.3).
- `nusseltNumber`, `reynoldsNumber`, `timeMeanField`, `horizontalTimeMean`,
  `horizontalTimeVariance`, `relVarianceError`, and horizontal shift-invariance theorems
  (`horizontalTimeMean_horizontalShift`, `horizontalTimeVariance_horizontalShift`,
  `nusseltNumber_horizontalShift`, `reynoldsNumber_horizontalShift`) from Sections 2.2 and 4.

## Source correspondence

- `main_revision2_onefile.tex`:
  - Section 2.1: dimensionless Boussinesq equations and boundary/initial conditions.
  - Section 2.2: simulation regimes and bottom
    Nusselt number $\mathrm{Nu}$.
  - Section 2.3 (`\label{sec:FOM_stability}`, Eqs. 8, 10, 12): continuous energy-conservation
    identities for pressure gradient, momentum convection, and temperature convection.
  - Section 4 (`\label{Eq:mean_variance}`, Eq. 24, Eq. 27): vertical profiles of
    horizontal-and-time mean and variance of temperature, global Reynolds number $\mathrm{Re}(t)$,
    relative variance error $S$, and horizontal-averaging shift invariance.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_11422

open MeasureTheory intervalIntegral

/-- Dimensionless control parameters $(\mathrm{Ra}, \mathrm{Pr})$ for Rayleigh–Bénard
convection (`main_revision2_onefile.tex`, Section 1–2.1). -/
@[ext]
structure RbcParameters where
  /-- Rayleigh number $\mathrm{Ra} = g \beta \Delta T H^3 / (\nu \alpha) > 0$. -/
  ra : ℝ
  /-- Prandtl number $\mathrm{Pr} = \nu / \alpha > 0$. -/
  pr : ℝ
  /-- Positivity of the Rayleigh number. -/
  ra_pos : 0 < ra
  /-- Positivity of the Prandtl number. -/
  pr_pos : 0 < pr

namespace RbcParameters

/-- Dimensionless viscous diffusion coefficient $\sqrt{\mathrm{Pr} / \mathrm{Ra}}$ in the
momentum equation. -/
noncomputable def viscCoeff (p : RbcParameters) : ℝ :=
  Real.sqrt (p.pr / p.ra)

theorem viscCoeff_def (p : RbcParameters) :
    p.viscCoeff = Real.sqrt (p.pr / p.ra) := rfl

theorem viscCoeff_pos (p : RbcParameters) : 0 < p.viscCoeff :=
  Real.sqrt_pos.mpr (div_pos p.pr_pos p.ra_pos)

theorem viscCoeff_nonneg (p : RbcParameters) : 0 ≤ p.viscCoeff :=
  le_of_lt p.viscCoeff_pos

/-- Dimensionless thermal diffusion coefficient $1 / \sqrt{\mathrm{Pr}\,\mathrm{Ra}}$ in the
energy equation. -/
noncomputable def diffCoeff (p : RbcParameters) : ℝ :=
  1 / Real.sqrt (p.pr * p.ra)

theorem diffCoeff_def (p : RbcParameters) :
    p.diffCoeff = 1 / Real.sqrt (p.pr * p.ra) := rfl

theorem diffCoeff_pos (p : RbcParameters) : 0 < p.diffCoeff :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos p.pr_pos p.ra_pos))

theorem diffCoeff_nonneg (p : RbcParameters) : 0 ≤ p.diffCoeff :=
  le_of_lt p.diffCoeff_pos

/-- Steady-flow parameter regime $\mathrm{Ra} = 10^4, \mathrm{Pr} = 0.71$. -/
noncomputable def steadyRegime : RbcParameters where
  ra := 10000
  pr := 71 / 100
  ra_pos := by norm_num
  pr_pos := by norm_num

/-- Periodic-flow parameter regime $\mathrm{Ra} = 3 \times 10^5, \mathrm{Pr} = 0.71$. -/
noncomputable def periodicRegime : RbcParameters where
  ra := 300000
  pr := 71 / 100
  ra_pos := by norm_num
  pr_pos := by norm_num

/-- Chaotic-flow parameter regime $\mathrm{Ra} = 6 \times 10^6, \mathrm{Pr} = 0.71$. -/
noncomputable def chaoticRegime : RbcParameters where
  ra := 6000000
  pr := 71 / 100
  ra_pos := by norm_num
  pr_pos := by norm_num

end RbcParameters

/-- Rectangular two-dimensional cavity $(0, L) \times (0, H)$. -/
@[ext]
structure CavityDomain where
  /-- Horizontal domain width $L > 0$. -/
  length : ℝ
  /-- Vertical plate separation height $H > 0$. -/
  height : ℝ
  /-- Positivity of horizontal width. -/
  length_pos : 0 < length
  /-- Positivity of vertical height. -/
  height_pos : 0 < height

namespace CavityDomain

/-- Unit-aspect-ratio square cavity $(0, 1) \times (0, 1)$ used throughout Section 2–4. -/
def unitSquare : CavityDomain where
  length := 1
  height := 1
  length_pos := zero_lt_one
  height_pos := zero_lt_one

/-- Area $|\Omega| = L H$ of the rectangular cavity. -/
def area (D : CavityDomain) : ℝ :=
  D.length * D.height

theorem area_def (D : CavityDomain) : D.area = D.length * D.height := rfl

theorem area_pos (D : CavityDomain) : 0 < D.area :=
  mul_pos D.length_pos D.height_pos

end CavityDomain

/-- Lateral $L$-periodicity in the horizontal coordinate $x$: $f(x + L, y) = f(x, y)$. -/
def IsPeriodicX (L : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, f (x + L) y = f x y

theorem isPeriodicX_def (L : ℝ) (f : ℝ → ℝ → ℝ) :
    IsPeriodicX L f ↔ ∀ x y, f (x + L) y = f x y := Iff.rfl

/-- No-slip velocity boundary condition $\mathbf{u} = (u_1, u_2) = 0$ on the bottom ($y = 0$) and
top ($y = H$) plates. -/
def IsNoSlipTopBottom (H : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, u₁ x 0 = 0 ∧ u₂ x 0 = 0) ∧ (∀ x, u₁ x H = 0 ∧ u₂ x H = 0)

theorem isNoSlipTopBottom_def (H : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) :
    IsNoSlipTopBottom H u₁ u₂ ↔
      (∀ x, u₁ x 0 = 0 ∧ u₂ x 0 = 0) ∧ (∀ x, u₁ x H = 0 ∧ u₂ x H = 0) := Iff.rfl

/-- Isothermal wall boundary conditions $\theta(x, 0) = 1$ and $\theta(x, H) = 0$. -/
def IsIsothermalTopBottom (H : ℝ) (θ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, θ x 0 = 1) ∧ (∀ x, θ x H = 0)

theorem isIsothermalTopBottom_def (H : ℝ) (θ : ℝ → ℝ → ℝ) :
    IsIsothermalTopBottom H θ ↔ (∀ x, θ x 0 = 1) ∧ (∀ x, θ x H = 0) := Iff.rfl

/-- Continuous two-dimensional incompressibility $\nabla \cdot \mathbf{u} = \partial_x u_1 +
\partial_y u_2 = 0$. -/
def IsDivFree2D (ux₁ vy₂ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, ux₁ x y + vy₂ x y = 0

theorem isDivFree2D_def (ux₁ vy₂ : ℝ → ℝ → ℝ) :
    IsDivFree2D ux₁ vy₂ ↔ ∀ x y, ux₁ x y + vy₂ x y = 0 := Iff.rfl

/-- Initial linear conduction temperature profile $\theta(x, y) = 1 - y / H$ (Section 2.1). -/
noncomputable def linearConductionProfile (H : ℝ) (_x y : ℝ) : ℝ :=
  1 - y / H

theorem linearConductionProfile_def (H x y : ℝ) :
    linearConductionProfile H x y = 1 - y / H := rfl

theorem isPeriodicX_linearConductionProfile (L H : ℝ) :
    IsPeriodicX L (linearConductionProfile H) := fun _ _ ↦ rfl

theorem isIsothermalTopBottom_linearConductionProfile {H : ℝ} (hH : H ≠ 0) :
    IsIsothermalTopBottom H (linearConductionProfile H) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [linearConductionProfile]
  · simp [linearConductionProfile, div_self hH]

private lemma intervalIntegral_eq_zero_of_periodic {L : ℝ} {g g' : ℝ → ℝ}
    (hper : g L = g 0)
    (hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt g (g' x) x)
    (hint : IntervalIntegrable g' volume 0 L) :
    ∫ x in (0 : ℝ)..L, g' x = 0 := by
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, hper, sub_self]

private lemma intervalIntegral_eq_zero_of_vanish_endpoints {H : ℝ} {g g' : ℝ → ℝ}
    (h0 : g 0 = 0) (hH : g H = 0)
    (hderiv : ∀ y ∈ Set.uIcc 0 H, HasDerivAt g (g' y) y)
    (hint : IntervalIntegrable g' volume 0 H) :
    ∫ y in (0 : ℝ)..H, g' y = 0 := by
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, hH, h0, sub_self]

private lemma double_integral_zero_of_divergence {L H : ℝ} {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hFx : ∀ y, ∫ x in (0 : ℝ)..L, F x y = 0)
    (hGy : ∀ x, ∫ y in (0 : ℝ)..H, G x y = 0) :
    (∫ y in (0 : ℝ)..H, ∫ x in (0 : ℝ)..L, (F x y + G x y)) = 0 := by
  have h_add_x : ∀ y,
      (∫ x in (0 : ℝ)..L, (F x y + G x y)) =
        (∫ x in (0 : ℝ)..L, F x y) + (∫ x in (0 : ℝ)..L, G x y) := by
    intro y
    have hFy : Continuous (fun x ↦ F x y) := hF.comp (continuous_id.prodMk continuous_const)
    have hGy' : Continuous (fun x ↦ G x y) := hG.comp (continuous_id.prodMk continuous_const)
    exact integral_add (hFy.intervalIntegrable 0 L) (hGy'.intervalIntegrable 0 L)
  have h_swap :
      (∫ y in (0 : ℝ)..H, ∫ x in (0 : ℝ)..L, G x y) =
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..H, G x y := by
    have hG_swap : Continuous (Function.uncurry (fun y x ↦ G x y)) :=
      hG.comp continuous_swap
    have hG_int : IntegrableOn (Function.uncurry (fun y x ↦ G x y))
        (Set.uIoc 0 H ×ˢ Set.uIoc 0 L) := by
      have h_sub : Set.uIoc 0 H ×ˢ Set.uIoc 0 L ⊆
          Set.Icc (min 0 H, min 0 L) (max 0 H, max 0 L) := by
        rintro ⟨y, x⟩ ⟨hy, hx⟩
        have hy' := Set.uIoc_subset_uIcc hy
        have hx' := Set.uIoc_subset_uIcc hx
        exact ⟨⟨hy'.1, hx'.1⟩, ⟨hy'.2, hx'.2⟩⟩
      exact (hG_swap.integrableOn_Icc (a := (min 0 H, min 0 L)) (b := (max 0 H, max 0 L))).mono_set
        h_sub
    exact intervalIntegral_intervalIntegral_swap hG_int
  simp_rw [h_add_x, hFx, zero_add]
  rw [h_swap]
  simp [hGy]

/-- Continuous pressure-gradient power $\int_0^H \int_0^L \nabla p \cdot \mathbf{u}\,dx\,dy$
(Section 2.3, Eq. 8). -/
noncomputable def continuousPressureWork (L H : ℝ) (px py u₁ u₂ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..H, ∫ x in (0 : ℝ)..L, (px x y * u₁ x y + py x y * u₂ x y)

theorem continuousPressureWork_def (L H : ℝ) (px py u₁ u₂ : ℝ → ℝ → ℝ) :
    continuousPressureWork L H px py u₁ u₂ =
      ∫ y in (0 : ℝ)..H, ∫ x in (0 : ℝ)..L, (px x y * u₁ x y + py x y * u₂ x y) := rfl

/-- Continuous pressure-gradient orthogonality (`\label{sec:FOM_stability}`, Eq. 8): on
$(0, L) \times (0, H)$ with $L$-periodicity in $x$, no-slip walls at $y \in \{0, H\}$, and
$\partial_x u_1 + \partial_y u_2 = 0$, the pressure gradient performs zero net kinetic-energy work:
$\int_0^H \int_0^L \nabla p \cdot \mathbf{u}\,dx\,dy = 0$. -/
theorem continuous_pressure_gradient_orthogonal {L H : ℝ}
    {p px py u₁ u₂ ux₁ vy₂ : ℝ → ℝ → ℝ}
    (hp_per : IsPeriodicX L p) (hu₁_per : IsPeriodicX L u₁)
    (hu_bc : IsNoSlipTopBottom H u₁ u₂) (hdiv : IsDivFree2D ux₁ vy₂)
    (hpx : ∀ x y, HasDerivAt (fun ξ ↦ p ξ y) (px x y) x)
    (hux : ∀ x y, HasDerivAt (fun ξ ↦ u₁ ξ y) (ux₁ x y) x)
    (hpy : ∀ x y, HasDerivAt (fun η ↦ p x η) (py x y) y)
    (hvy : ∀ x y, HasDerivAt (fun η ↦ u₂ x η) (vy₂ x y) y)
    (hcont_x : Continuous (Function.uncurry fun x y ↦ px x y * u₁ x y + p x y * ux₁ x y))
    (hcont_y : Continuous (Function.uncurry fun x y ↦ py x y * u₂ x y + p x y * vy₂ x y)) :
    continuousPressureWork L H px py u₁ u₂ = 0 := by
  have h_inner_x : ∀ y,
      ∫ x in (0 : ℝ)..L, (px x y * u₁ x y + p x y * ux₁ x y) = 0 := by
    intro y
    refine intervalIntegral_eq_zero_of_periodic ?_
      (fun x _ ↦ (hpx x y).mul (hux x y))
      ((hcont_x.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
    have hp0 := hp_per 0 y
    have hu0 := hu₁_per 0 y
    simpa [zero_add] using congrArg₂ (· * ·) hp0 hu0
  have h_inner_y : ∀ x,
      ∫ y in (0 : ℝ)..H, (py x y * u₂ x y + p x y * vy₂ x y) = 0 := by
    intro x
    refine intervalIntegral_eq_zero_of_vanish_endpoints ?_ ?_
      (fun y _ ↦ (hpy x y).mul (hvy x y))
      ((hcont_y.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 H)
    · simp [(hu_bc.1 x).2]
    · simp [(hu_bc.2 x).2]
  have h_sum := double_integral_zero_of_divergence hcont_x hcont_y h_inner_x h_inner_y
  have h_pointwise : ∀ x y,
      (px x y * u₁ x y + p x y * ux₁ x y) + (py x y * u₂ x y + p x y * vy₂ x y) =
        px x y * u₁ x y + py x y * u₂ x y := by
    intro x y
    have hd := hdiv x y
    calc
      (px x y * u₁ x y + p x y * ux₁ x y) + (py x y * u₂ x y + p x y * vy₂ x y)
          = (px x y * u₁ x y + py x y * u₂ x y) + p x y * (ux₁ x y + vy₂ x y) := by ring
      _ = px x y * u₁ x y + py x y * u₂ x y := by rw [hd, mul_zero, add_zero]
  rw [continuousPressureWork_def]
  refine (intervalIntegral.integral_congr fun y _ ↦
    intervalIntegral.integral_congr fun x _ ↦ (h_pointwise x y).symm).trans h_sum

private lemma hasDerivAt_half_sq_mul {g u : ℝ → ℝ} {g' u' z : ℝ}
    (hg : HasDerivAt g g' z) (hu : HasDerivAt u u' z) :
    HasDerivAt (fun ζ ↦ (1 / 2 : ℝ) * g ζ * u ζ)
      ((1 / 2 : ℝ) * g' * u z + (1 / 2 : ℝ) * g z * u') z := by
  have h1 : HasDerivAt (fun ζ ↦ (1 / 2 : ℝ) * g ζ) ((1 / 2 : ℝ) * g') z :=
    hg.const_mul (1 / 2 : ℝ)
  have h2 := h1.mul hu
  convert h2 using 1

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' z : ℝ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun ζ ↦ f ζ ^ 2) (2 * f z * f') z := by
  have hm := hf.mul hf
  have h_eq : (fun ζ ↦ f ζ ^ 2) = f * f := funext fun ζ ↦ sq (f ζ)
  rw [h_eq]
  convert hm using 1
  ring

private lemma hasDerivAt_sq_sum {f₁ f₂ : ℝ → ℝ} {f₁' f₂' z : ℝ}
    (hf₁ : HasDerivAt f₁ f₁' z) (hf₂ : HasDerivAt f₂ f₂' z) :
    HasDerivAt (fun ζ ↦ f₁ ζ ^ 2 + f₂ ζ ^ 2) (2 * f₁ z * f₁' + 2 * f₂ z * f₂') z :=
  (hasDerivAt_sq hf₁).add (hasDerivAt_sq hf₂)

/-- Continuous momentum-convection kinetic-energy power
$\int_0^H \int_0^L (\nabla \cdot (\mathbf{u} \otimes \mathbf{u})) \cdot \mathbf{u}\,dx\,dy$
for divergence-free velocity fields (Section 2.3, Eq. 10). -/
noncomputable def continuousMomentumConvectionPower
    (L H : ℝ) (u₁ u₂ ux₁ uy₁ vx₂ vy₂ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..H, ∫ x in (0 : ℝ)..L,
    ((u₁ x y * ux₁ x y + u₂ x y * uy₁ x y) * u₁ x y +
      (u₁ x y * vx₂ x y + u₂ x y * vy₂ x y) * u₂ x y)

theorem continuousMomentumConvectionPower_def
    (L H : ℝ) (u₁ u₂ ux₁ uy₁ vx₂ vy₂ : ℝ → ℝ → ℝ) :
    continuousMomentumConvectionPower L H u₁ u₂ ux₁ uy₁ vx₂ vy₂ =
      ∫ y in (0 : ℝ)..H, ∫ x in (0 : ℝ)..L,
        ((u₁ x y * ux₁ x y + u₂ x y * uy₁ x y) * u₁ x y +
          (u₁ x y * vx₂ x y + u₂ x y * vy₂ x y) * u₂ x y) := rfl

/-- Continuous kinetic-energy neutrality of momentum convection (`\label{sec:FOM_stability}`,
Eq. 10): for a divergence-free velocity field $\mathbf{u} = (u_1, u_2)$ periodic in $x$ and
no-slip at $y \in \{0, H\}$,
$\int_0^H \int_0^L (\nabla \cdot (\mathbf{u} \otimes \mathbf{u})) \cdot \mathbf{u}\,dx\,dy = 0$. -/
theorem continuous_momentum_convection_energy_neutral {L H : ℝ}
    {u₁ u₂ ux₁ uy₁ vx₂ vy₂ : ℝ → ℝ → ℝ}
    (hu₁_per : IsPeriodicX L u₁) (hu₂_per : IsPeriodicX L u₂)
    (hu_bc : IsNoSlipTopBottom H u₁ u₂) (hdiv : IsDivFree2D ux₁ vy₂)
    (hux₁ : ∀ x y, HasDerivAt (fun ξ ↦ u₁ ξ y) (ux₁ x y) x)
    (hvx₂ : ∀ x y, HasDerivAt (fun ξ ↦ u₂ ξ y) (vx₂ x y) x)
    (huy₁ : ∀ x y, HasDerivAt (fun η ↦ u₁ x η) (uy₁ x y) y)
    (hvy₂ : ∀ x y, HasDerivAt (fun η ↦ u₂ x η) (vy₂ x y) y)
    (hcont_x : Continuous (Function.uncurry fun x y ↦
      (1 / 2 : ℝ) * (2 * u₁ x y * ux₁ x y + 2 * u₂ x y * vx₂ x y) * u₁ x y +
        (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * ux₁ x y))
    (hcont_y : Continuous (Function.uncurry fun x y ↦
      (1 / 2 : ℝ) * (2 * u₁ x y * uy₁ x y + 2 * u₂ x y * vy₂ x y) * u₂ x y +
        (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * vy₂ x y)) :
    continuousMomentumConvectionPower L H u₁ u₂ ux₁ uy₁ vx₂ vy₂ = 0 := by
  have h_inner_x : ∀ y,
      ∫ x in (0 : ℝ)..L,
        ((1 / 2 : ℝ) * (2 * u₁ x y * ux₁ x y + 2 * u₂ x y * vx₂ x y) * u₁ x y +
          (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * ux₁ x y) = 0 := by
    intro y
    refine intervalIntegral_eq_zero_of_periodic ?_
      (fun x _ ↦ hasDerivAt_half_sq_mul (hasDerivAt_sq_sum (hux₁ x y) (hvx₂ x y)) (hux₁ x y))
      ((hcont_x.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
    have h1 := hu₁_per 0 y
    have h2 := hu₂_per 0 y
    simp only [zero_add] at h1 h2
    rw [h1, h2]
  have h_inner_y : ∀ x,
      ∫ y in (0 : ℝ)..H,
        ((1 / 2 : ℝ) * (2 * u₁ x y * uy₁ x y + 2 * u₂ x y * vy₂ x y) * u₂ x y +
          (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * vy₂ x y) = 0 := by
    intro x
    refine intervalIntegral_eq_zero_of_vanish_endpoints ?_ ?_
      (fun y _ ↦ hasDerivAt_half_sq_mul (hasDerivAt_sq_sum (huy₁ x y) (hvy₂ x y)) (hvy₂ x y))
      ((hcont_y.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 H)
    · simp [(hu_bc.1 x).2]
    · simp [(hu_bc.2 x).2]
  have h_sum := double_integral_zero_of_divergence hcont_x hcont_y h_inner_x h_inner_y
  have h_pointwise : ∀ x y,
      ((1 / 2 : ℝ) * (2 * u₁ x y * ux₁ x y + 2 * u₂ x y * vx₂ x y) * u₁ x y +
        (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * ux₁ x y) +
      ((1 / 2 : ℝ) * (2 * u₁ x y * uy₁ x y + 2 * u₂ x y * vy₂ x y) * u₂ x y +
        (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * vy₂ x y) =
      (u₁ x y * ux₁ x y + u₂ x y * uy₁ x y) * u₁ x y +
        (u₁ x y * vx₂ x y + u₂ x y * vy₂ x y) * u₂ x y := by
    intro x y
    have hd := hdiv x y
    calc
      ((1 / 2 : ℝ) * (2 * u₁ x y * ux₁ x y + 2 * u₂ x y * vx₂ x y) * u₁ x y +
          (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * ux₁ x y) +
        ((1 / 2 : ℝ) * (2 * u₁ x y * uy₁ x y + 2 * u₂ x y * vy₂ x y) * u₂ x y +
          (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * vy₂ x y)
          = ((u₁ x y * ux₁ x y + u₂ x y * uy₁ x y) * u₁ x y +
              (u₁ x y * vx₂ x y + u₂ x y * vy₂ x y) * u₂ x y) +
            (1 / 2 : ℝ) * (u₁ x y ^ 2 + u₂ x y ^ 2) * (ux₁ x y + vy₂ x y) := by ring
      _ = (u₁ x y * ux₁ x y + u₂ x y * uy₁ x y) * u₁ x y +
            (u₁ x y * vx₂ x y + u₂ x y * vy₂ x y) * u₂ x y := by rw [hd, mul_zero, add_zero]
  rw [continuousMomentumConvectionPower_def]
  refine (intervalIntegral.integral_congr fun y _ ↦
    intervalIntegral.integral_congr fun x _ ↦ (h_pointwise x y).symm).trans h_sum

/-- Continuous temperature-convection $\theta^2$-power
$\int_0^H \int_0^L (\nabla \cdot (\mathbf{u} \theta)) \theta\,dx\,dy$ for divergence-free velocity
fields (Section 2.3, Eq. 12). -/
noncomputable def continuousTempConvectionPower
    (L H : ℝ) (u₁ u₂ θ θx θy : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..H, ∫ x in (0 : ℝ)..L,
    (u₁ x y * θx x y + u₂ x y * θy x y) * θ x y

theorem continuousTempConvectionPower_def
    (L H : ℝ) (u₁ u₂ θ θx θy : ℝ → ℝ → ℝ) :
    continuousTempConvectionPower L H u₁ u₂ θ θx θy =
      ∫ y in (0 : ℝ)..H, ∫ x in (0 : ℝ)..L,
        (u₁ x y * θx x y + u₂ x y * θy x y) * θ x y := rfl

/-- Continuous $\theta^2$-neutrality of temperature convection (`\label{sec:FOM_stability}`,
Eq. 12): for a divergence-free velocity field $\mathbf{u} = (u_1, u_2)$ periodic in $x$ and
no-slip at $y \in \{0, H\}$ and an $x$-periodic temperature field $\theta$,
$\int_0^H \int_0^L (\nabla \cdot (\mathbf{u} \theta)) \theta\,dx\,dy = 0$. -/
theorem continuous_temp_convection_energy_neutral {L H : ℝ}
    {u₁ u₂ ux₁ vy₂ θ θx θy : ℝ → ℝ → ℝ}
    (hu₁_per : IsPeriodicX L u₁) (hθ_per : IsPeriodicX L θ)
    (hu_bc : IsNoSlipTopBottom H u₁ u₂) (hdiv : IsDivFree2D ux₁ vy₂)
    (hux₁ : ∀ x y, HasDerivAt (fun ξ ↦ u₁ ξ y) (ux₁ x y) x)
    (hvy₂ : ∀ x y, HasDerivAt (fun η ↦ u₂ x η) (vy₂ x y) y)
    (hθx : ∀ x y, HasDerivAt (fun ξ ↦ θ ξ y) (θx x y) x)
    (hθy : ∀ x y, HasDerivAt (fun η ↦ θ x η) (θy x y) y)
    (hcont_x : Continuous (Function.uncurry fun x y ↦
      (1 / 2 : ℝ) * (2 * θ x y * θx x y) * u₁ x y +
        (1 / 2 : ℝ) * θ x y ^ 2 * ux₁ x y))
    (hcont_y : Continuous (Function.uncurry fun x y ↦
      (1 / 2 : ℝ) * (2 * θ x y * θy x y) * u₂ x y +
        (1 / 2 : ℝ) * θ x y ^ 2 * vy₂ x y)) :
    continuousTempConvectionPower L H u₁ u₂ θ θx θy = 0 := by
  have h_inner_x : ∀ y,
      ∫ x in (0 : ℝ)..L,
        ((1 / 2 : ℝ) * (2 * θ x y * θx x y) * u₁ x y +
          (1 / 2 : ℝ) * θ x y ^ 2 * ux₁ x y) = 0 := by
    intro y
    refine intervalIntegral_eq_zero_of_periodic ?_
      (fun x _ ↦ hasDerivAt_half_sq_mul (hasDerivAt_sq (hθx x y)) (hux₁ x y))
      ((hcont_x.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
    have h1 := hθ_per 0 y
    have h2 := hu₁_per 0 y
    simp only [zero_add] at h1 h2
    rw [h1, h2]
  have h_inner_y : ∀ x,
      ∫ y in (0 : ℝ)..H,
        ((1 / 2 : ℝ) * (2 * θ x y * θy x y) * u₂ x y +
          (1 / 2 : ℝ) * θ x y ^ 2 * vy₂ x y) = 0 := by
    intro x
    refine intervalIntegral_eq_zero_of_vanish_endpoints ?_ ?_
      (fun y _ ↦ hasDerivAt_half_sq_mul (hasDerivAt_sq (hθy x y)) (hvy₂ x y))
      ((hcont_y.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 H)
    · simp [(hu_bc.1 x).2]
    · simp [(hu_bc.2 x).2]
  have h_sum := double_integral_zero_of_divergence hcont_x hcont_y h_inner_x h_inner_y
  have h_pointwise : ∀ x y,
      ((1 / 2 : ℝ) * (2 * θ x y * θx x y) * u₁ x y +
        (1 / 2 : ℝ) * θ x y ^ 2 * ux₁ x y) +
      ((1 / 2 : ℝ) * (2 * θ x y * θy x y) * u₂ x y +
        (1 / 2 : ℝ) * θ x y ^ 2 * vy₂ x y) =
      (u₁ x y * θx x y + u₂ x y * θy x y) * θ x y := by
    intro x y
    have hd := hdiv x y
    calc
      ((1 / 2 : ℝ) * (2 * θ x y * θx x y) * u₁ x y +
          (1 / 2 : ℝ) * θ x y ^ 2 * ux₁ x y) +
        ((1 / 2 : ℝ) * (2 * θ x y * θy x y) * u₂ x y +
          (1 / 2 : ℝ) * θ x y ^ 2 * vy₂ x y)
          = (u₁ x y * θx x y + u₂ x y * θy x y) * θ x y +
            (1 / 2 : ℝ) * θ x y ^ 2 * (ux₁ x y + vy₂ x y) := by ring
      _ = (u₁ x y * θx x y + u₂ x y * θy x y) * θ x y := by rw [hd, mul_zero, add_zero]
  rw [continuousTempConvectionPower_def]
  refine (intervalIntegral.integral_congr fun y _ ↦
    intervalIntegral.integral_congr fun x _ ↦ (h_pointwise x y).symm).trans h_sum

/-- Bottom-plate Nusselt number $\mathrm{Nu} = -\int_0^L \frac{\partial \theta}{\partial y}
\big|_{y=0}\,dx$. -/
noncomputable def nusseltNumber (L : ℝ) (θy₀ : ℝ → ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..L, θy₀ x

theorem nusseltNumber_def (L : ℝ) (θy₀ : ℝ → ℝ) :
    nusseltNumber L θy₀ = -∫ x in (0 : ℝ)..L, θy₀ x := rfl

/-- For the pure conduction profile $\theta(x, y) = 1 - y / H$ ($\partial_y \theta|_{y=0} = -1/H$),
the bottom Nusselt number equals $L / H$ (and $1$ on the unit square $L = H = 1$). -/
theorem nusseltNumber_linearConduction (L H : ℝ) :
    nusseltNumber L (fun _ ↦ -(1 / H)) = L / H := by
  simp [nusseltNumber, div_eq_mul_inv]

/-- Global instantaneous Reynolds number
$\mathrm{Re}(t) = \sqrt{\frac{\mathrm{Ra}}{\mathrm{Pr}} \langle \mathbf{u} \cdot \mathbf{u}
\rangle_V}$ (Section 4, Eq. 24). -/
noncomputable def reynoldsNumber (p : RbcParameters) (D : CavityDomain)
    (u₁ u₂ : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt ((p.ra / p.pr) * ((1 / D.area) *
    ∫ y in (0 : ℝ)..D.height, ∫ x in (0 : ℝ)..D.length, (u₁ x y ^ 2 + u₂ x y ^ 2)))

theorem reynoldsNumber_def (p : RbcParameters) (D : CavityDomain) (u₁ u₂ : ℝ → ℝ → ℝ) :
    reynoldsNumber p D u₁ u₂ =
      Real.sqrt ((p.ra / p.pr) * ((1 / D.area) *
        ∫ y in (0 : ℝ)..D.height, ∫ x in (0 : ℝ)..D.length, (u₁ x y ^ 2 + u₂ x y ^ 2))) := rfl

theorem reynoldsNumber_nonneg (p : RbcParameters) (D : CavityDomain) (u₁ u₂ : ℝ → ℝ → ℝ) :
    0 ≤ reynoldsNumber p D u₁ u₂ :=
  Real.sqrt_nonneg _

theorem reynoldsNumber_zero (p : RbcParameters) (D : CavityDomain) :
    reynoldsNumber p D (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 0 := by
  simp [reynoldsNumber]

/-- Time-averaged temperature field $\langle \theta \rangle_t(x, y) = \frac{1}{T}
\int_0^T \theta(t, x, y)\,dt$. -/
noncomputable def timeMeanField (T : ℝ) (θ : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, θ t x y

theorem timeMeanField_def (T : ℝ) (θ : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    timeMeanField T θ x y = (1 / T) * ∫ t in (0 : ℝ)..T, θ t x y := rfl

/-- Horizontal-and-time averaged vertical temperature profile $\langle \theta \rangle(y) =
\langle \theta \rangle_{A, t}$. -/
noncomputable def horizontalTimeMean (L T : ℝ) (θ : ℝ → ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / (T * L)) * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, θ t x y

theorem horizontalTimeMean_def (L T : ℝ) (θ : ℝ → ℝ → ℝ → ℝ) (y : ℝ) :
    horizontalTimeMean L T θ y =
      (1 / (T * L)) * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, θ t x y := rfl

/-- Horizontal-and-time temperature variance profile $\sigma_\theta(y) =
\langle (\theta - \langle \theta \rangle_t)^2 \rangle_{A, t}$. -/
noncomputable def horizontalTimeVariance (L T : ℝ) (θ : ℝ → ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / (T * L)) * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    (θ t x y - timeMeanField T θ x y) ^ 2

theorem horizontalTimeVariance_def (L T : ℝ) (θ : ℝ → ℝ → ℝ → ℝ) (y : ℝ) :
    horizontalTimeVariance L T θ y =
      (1 / (T * L)) * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (θ t x y - timeMeanField T θ x y) ^ 2 := rfl

theorem horizontalTimeVariance_nonneg {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (θ : ℝ → ℝ → ℝ → ℝ) (y : ℝ) :
    0 ≤ horizontalTimeVariance L T θ y := by
  rw [horizontalTimeVariance_def]
  refine mul_nonneg (one_div_nonneg.mpr (mul_nonneg hT.le hL.le)) ?_
  refine intervalIntegral.integral_nonneg hT.le fun t _ ↦ ?_
  exact intervalIntegral.integral_nonneg hL.le fun x _ ↦ sq_nonneg _

/-- Percentage relative error $S = |\sigma_{\theta_{\mathrm{FOM}}} -
\sigma_{\theta_{\mathrm{ROM}}}| / |\sigma_{\theta_{\mathrm{FOM}}}| \times 100$
(Section 4.1, Eq. 27). -/
noncomputable def relVarianceError (σ_fom σ_rom : ℝ) : ℝ :=
  |σ_fom - σ_rom| / |σ_fom| * 100

theorem relVarianceError_def (σ_fom σ_rom : ℝ) :
    relVarianceError σ_fom σ_rom = |σ_fom - σ_rom| / |σ_fom| * 100 := rfl

theorem relVarianceError_nonneg (σ_fom σ_rom : ℝ) :
    0 ≤ relVarianceError σ_fom σ_rom :=
  mul_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)

theorem relVarianceError_self (σ_fom : ℝ) :
    relVarianceError σ_fom σ_fom = 0 := by
  simp [relVarianceError]

/-- Horizontal translation $x \mapsto x + x_0$ of a field on $(0, L) \times (0, H)$. -/
def horizontalShift (x₀ : ℝ) (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y ↦ f (x + x₀) y

theorem horizontalShift_apply (x₀ : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    horizontalShift x₀ f x y = f (x + x₀) y := rfl

theorem timeMeanField_horizontalShift (T : ℝ) (θ : ℝ → ℝ → ℝ → ℝ) (x₀ x y : ℝ) :
    timeMeanField T (fun t x' y' ↦ horizontalShift x₀ (θ t) x' y') x y =
      timeMeanField T θ (x + x₀) y := by
  simp [timeMeanField_def, horizontalShift_apply]

private lemma intervalIntegral_shift_periodic {L : ℝ} {g : ℝ → ℝ}
    (hper : Function.Periodic g L) (x₀ : ℝ) :
    ∫ x in (0 : ℝ)..L, g (x + x₀) = ∫ x in (0 : ℝ)..L, g x := by
  have h1 := intervalIntegral.integral_comp_add_right g x₀ (a := (0 : ℝ)) (b := L)
  have h2 := hper.intervalIntegral_add_eq x₀ 0
  simp only [zero_add] at h1 h2
  rw [h1, add_comm L x₀, h2]

/-- Horizontal shift invariance of the Nusselt number (Section 4.1): translating an
$L$-periodic bottom heat-flux profile by any $x_0 \in \mathbb{R}$ leaves $\mathrm{Nu}$ unchanged. -/
theorem nusseltNumber_horizontalShift {L : ℝ} {θy₀ : ℝ → ℝ}
    (hper : Function.Periodic θy₀ L) (x₀ : ℝ) :
    nusseltNumber L (fun x ↦ θy₀ (x + x₀)) = nusseltNumber L θy₀ := by
  simp only [nusseltNumber_def, intervalIntegral_shift_periodic hper x₀]

/-- Horizontal shift invariance of the global Reynolds number (Section 4.1): translating an
$L$-periodic velocity field by any $x_0 \in \mathbb{R}$ leaves $\mathrm{Re}(t)$ unchanged. -/
theorem reynoldsNumber_horizontalShift (p : RbcParameters) (D : CavityDomain)
    {u₁ u₂ : ℝ → ℝ → ℝ} (hu₁ : IsPeriodicX D.length u₁) (hu₂ : IsPeriodicX D.length u₂)
    (x₀ : ℝ) :
    reynoldsNumber p D (horizontalShift x₀ u₁) (horizontalShift x₀ u₂) =
      reynoldsNumber p D u₁ u₂ := by
  simp only [reynoldsNumber_def, horizontalShift_apply]
  congr 3
  refine integral_congr fun y _ ↦ ?_
  have hper_y : Function.Periodic (fun x ↦ u₁ x y ^ 2 + u₂ x y ^ 2) D.length := by
    intro x
    simp [hu₁ x y, hu₂ x y]
  exact intervalIntegral_shift_periodic hper_y x₀

/-- Horizontal shift invariance of the horizontal-and-time mean temperature profile
$\langle \theta \rangle(y)$ (Section 4.1, Fig. 8): horizontal offsets caused by slight shifts
in the onset of convection do not alter $\langle \theta \rangle(y)$. -/
theorem horizontalTimeMean_horizontalShift {L T : ℝ} {θ : ℝ → ℝ → ℝ → ℝ}
    (hper : ∀ t, IsPeriodicX L (θ t)) (x₀ : ℝ) (y : ℝ) :
    horizontalTimeMean L T (fun t x y' ↦ horizontalShift x₀ (θ t) x y') y =
      horizontalTimeMean L T θ y := by
  simp only [horizontalTimeMean_def, horizontalShift_apply]
  congr 1
  refine integral_congr fun t _ ↦ ?_
  have hper_ty : Function.Periodic (fun x ↦ θ t x y) L := fun x ↦ hper t x y
  exact intervalIntegral_shift_periodic hper_ty x₀

/-- Horizontal shift invariance of the horizontal-and-time temperature variance profile
$\sigma_\theta(y)$ (Section 4.1, Fig. 8): translating an $L$-periodic temperature field by
$x_0 \in \mathbb{R}$ leaves $\sigma_\theta(y)$ invariant. -/
theorem horizontalTimeVariance_horizontalShift {L T : ℝ} {θ : ℝ → ℝ → ℝ → ℝ}
    (hper : ∀ t, IsPeriodicX L (θ t)) (x₀ : ℝ) (y : ℝ) :
    horizontalTimeVariance L T (fun t x y' ↦ horizontalShift x₀ (θ t) x y') y =
      horizontalTimeVariance L T θ y := by
  rw [horizontalTimeVariance_def, horizontalTimeVariance_def]
  congr 1
  refine integral_congr fun t _ ↦ ?_
  have hshift_fn : (fun x ↦ (horizontalShift x₀ (θ t) x y -
      timeMeanField T (fun s x' y' ↦ horizontalShift x₀ (θ s) x' y') x y) ^ 2) =
      fun x ↦ (θ t (x + x₀) y - timeMeanField T θ (x + x₀) y) ^ 2 := by
    ext x
    rw [horizontalShift_apply, timeMeanField_horizontalShift]
  rw [hshift_fn]
  have hper_ty : Function.Periodic
      (fun x ↦ (θ t x y - timeMeanField T θ x y) ^ 2) L := fun x ↦ by
    have htm : timeMeanField T θ (x + L) y = timeMeanField T θ x y := by
      rw [timeMeanField_def, timeMeanField_def]
      congr 1
      refine integral_congr fun s _ ↦ hper s x y
    change (θ t (x + L) y - timeMeanField T θ (x + L) y) ^ 2 =
      (θ t x y - timeMeanField T θ x y) ^ 2
    rw [hper t x y, htm]
  exact intervalIntegral_shift_periodic hper_ty x₀

end Papers.arxiv_2307_11422
