module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PipeFlow.Momentum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt

/-!
# Binary Gas Mixture Pipelines: Parameters, Thermodynamics, and Single-Pipe PDEs

Formalization of pipe geometric and hydraulic parameters, binary mixture thermodynamics,
isothermal Euler equations, mass-fraction convection PDEs, and exact equivalence between
partial-density and total-density/mass-fraction pipe PDEs from Section 2.1 (`arXiv:2303.17692`).

## Main declarations

- `GasPipe`, `GasPipe.crossSectionArea`, `GasPipe.hydraulicFactor`, `GasMixtureWaveSpeeds`:
  positive geometric, friction, and constituent wave-speed parameters for circular gas pipelines.
- `massFraction`, `mixtureWaveSpeedSq`, `daltonPressure`, `volumetricConcentration`,
  `dalton_pressure_and_volumetric_identities`, `darcyWeisbachGrad_div_density`: binary mixture
  mass fractions, Dalton pressure law, volumetric concentration identities, and Darcy–Weisbach
  flux gradient bridge.
- `IsEulerPipePDE`, `IsMixtureConvectionPDE`, `eta_one_solves_convection_iff_eta_two`,
  `IsMixtureTotalPDE`, `IsPartialDensityPipePDE`,
  `isPartialDensityPipePDE_iff_isMixtureTotalPDE`, `isMixtureTotalPDE_iff_isPartialDensityPipePDE`:
  isothermal Euler PDEs, friction-dominated mixture PDEs, mass-fraction convection equivalence,
  and exact partial-density to total-density PDE equivalence.

## Source correspondence

- `main.tex`:
  - : `GasPipe`, `GasMixtureWaveSpeeds`, `IsEulerPipePDE`.
  - , : `IsMixtureConvectionPDE`,
    `IsMixtureTotalPDE`, `eta_one_solves_convection_iff_eta_two`, `massFraction`,
    `mixtureWaveSpeedSq`, `daltonPressure`, `volumetricConcentration`,
    `dalton_pressure_and_volumetric_identities`.
  - , : `IsPartialDensityPipePDE`,
    `isPartialDensityPipePDE_iff_isMixtureTotalPDE`,
    `isMixtureTotalPDE_iff_isPartialDensityPipePDE`.

## Formalization Notes

None.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology

namespace Papers.arxiv_2303_17692

/-! ### 1. Pipe Parameters and Gas Mixture Thermodynamics -/

section ParametersAndThermodynamics

/-- Circular pipeline parameters: positive length $\ell > 0$, diameter $D > 0$, and
Darcy–Weisbach friction factor $\lambda > 0$. -/
@[ext]
structure GasPipe where
  /-- Pipe axial length $\ell$. -/
  length : ℝ
  /-- Pipe inner diameter $D$. -/
  diameter : ℝ
  /-- Dimensionless Darcy–Weisbach friction factor $\lambda$. -/
  friction : ℝ
  /-- Positivity of pipe length. -/
  length_pos : 0 < length
  /-- Positivity of pipe diameter. -/
  diameter_pos : 0 < diameter
  /-- Positivity of Darcy–Weisbach friction factor. -/
  friction_pos : 0 < friction

namespace GasPipe

/-- Circular cross-sectional area $\chi = \pi D^2 / 4$ of a gas pipe. -/
noncomputable def crossSectionArea (p : GasPipe) : ℝ := PipeFlow.crossSectionArea p.diameter

/-- Unfolding formula for `GasPipe.crossSectionArea`. -/
theorem crossSectionArea_def (p : GasPipe) :
    p.crossSectionArea = PipeFlow.crossSectionArea p.diameter := rfl

/-- The cross-sectional area of a `GasPipe` is strictly positive. -/
theorem crossSectionArea_pos (p : GasPipe) : 0 < p.crossSectionArea :=
  PipeFlow.crossSectionArea_pos p.diameter_pos

/-- The cross-sectional area of a `GasPipe` is nonzero. -/
theorem crossSectionArea_ne_zero (p : GasPipe) : p.crossSectionArea ≠ 0 :=
  PipeFlow.crossSectionArea_ne_zero p.diameter_pos.ne'

/-- Hydraulic factor $\Lambda = \sqrt{2 D / (\lambda \ell)}$ of a gas pipe. -/
noncomputable def hydraulicFactor (p : GasPipe) : ℝ :=
  Real.sqrt (2 * p.diameter / (p.friction * p.length))

/-- Unfolding formula for `GasPipe.hydraulicFactor`. -/
theorem hydraulicFactor_def (p : GasPipe) :
    p.hydraulicFactor = Real.sqrt (2 * p.diameter / (p.friction * p.length)) := rfl

/-- The hydraulic factor of a `GasPipe` is strictly positive. -/
theorem hydraulicFactor_pos (p : GasPipe) : 0 < p.hydraulicFactor := by
  rw [hydraulicFactor_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos two_pos p.diameter_pos)
    (mul_pos p.friction_pos p.length_pos))

/-- Squaring the hydraulic factor yields $2 D / (\lambda \ell)$. -/
theorem hydraulicFactor_sq (p : GasPipe) :
    p.hydraulicFactor ^ 2 = 2 * p.diameter / (p.friction * p.length) := by
  rw [hydraulicFactor_def]
  exact Real.sq_sqrt (div_nonneg (mul_pos two_pos p.diameter_pos).le
    (mul_pos p.friction_pos p.length_pos).le)

end GasPipe

/-- Wave (sound) speeds $\sigma_1 > 0$ and $\sigma_2 > 0$ of two constituent ideal gases in a
mixture. -/
@[ext]
structure GasMixtureWaveSpeeds where
  /-- Acoustic wave speed $\sigma_1$ of the first gas constituent. -/
  sigma1 : ℝ
  /-- Acoustic wave speed $\sigma_2$ of the second gas constituent. -/
  sigma2 : ℝ
  /-- Positivity of the first constituent wave speed. -/
  sigma1_pos : 0 < sigma1
  /-- Positivity of the second constituent wave speed. -/
  sigma2_pos : 0 < sigma2

/-- Mass fraction $\eta^{(m)} = \rho^{(m)} / (\rho^{(1)} + \rho^{(2)})$ of constituent `m : Fin 2`
(`0` for constituent $1$, `1` for constituent $2$). -/
noncomputable def massFraction (ρ₁ ρ₂ : ℝ) (m : Fin 2) : ℝ :=
  if m = 0 then ρ₁ / (ρ₁ + ρ₂) else ρ₂ / (ρ₁ + ρ₂)

/-- Unfolding formula for `massFraction`. -/
theorem massFraction_def (ρ₁ ρ₂ : ℝ) (m : Fin 2) :
    massFraction ρ₁ ρ₂ m = if m = 0 then ρ₁ / (ρ₁ + ρ₂) else ρ₂ / (ρ₁ + ρ₂) := rfl

@[simp, grind =]
theorem massFraction_zero (ρ₁ ρ₂ : ℝ) : massFraction ρ₁ ρ₂ 0 = ρ₁ / (ρ₁ + ρ₂) := rfl

@[simp, grind =]
theorem massFraction_one (ρ₁ ρ₂ : ℝ) : massFraction ρ₁ ρ₂ 1 = ρ₂ / (ρ₁ + ρ₂) := rfl

/-- When the total density $\rho_1 + \rho_2$ is nonzero, the two mass fractions sum to $1$. -/
theorem massFraction_add_eq_one {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ + ρ₂ ≠ 0) :
    massFraction ρ₁ ρ₂ 0 + massFraction ρ₁ ρ₂ 1 = 1 := by
  simp only [massFraction_zero, massFraction_one]; field_simp [hρ]

/-- Nonnegativity of `massFraction` for nonnegative partial densities. -/
theorem massFraction_nonneg {ρ₁ ρ₂ : ℝ} (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (m : Fin 2) :
    0 ≤ massFraction ρ₁ ρ₂ m := by
  fin_cases m
  · exact div_nonneg h₁ (add_nonneg h₁ h₂)
  · exact div_nonneg h₂ (add_nonneg h₁ h₂)

/-- Upper bound `massFraction ≤ 1` for nonnegative partial densities with positive sum. -/
theorem massFraction_le_one {ρ₁ ρ₂ : ℝ} (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (hpos : 0 < ρ₁ + ρ₂)
    (m : Fin 2) : massFraction ρ₁ ρ₂ m ≤ 1 := by
  fin_cases m
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right h₂)
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_left h₁)

/-- Local squared wave speed $\sigma^2 = \sigma_1^2 \eta_1 + \sigma_2^2 \eta_2$ of a binary gas
mixture. -/
def mixtureWaveSpeedSq (σ₁ σ₂ η₁ η₂ : ℝ) : ℝ := σ₁ ^ 2 * η₁ + σ₂ ^ 2 * η₂

/-- Unfolding formula for `mixtureWaveSpeedSq`. -/
theorem mixtureWaveSpeedSq_def (σ₁ σ₂ η₁ η₂ : ℝ) :
    mixtureWaveSpeedSq σ₁ σ₂ η₁ η₂ = σ₁ ^ 2 * η₁ + σ₂ ^ 2 * η₂ := rfl

/-- The local squared wave speed is strictly positive when $\sigma_1 > 0$, $\sigma_2 > 0$, and
$0 \le \eta_2 \le 1$. -/
theorem mixtureWaveSpeedSq_pos {σ₁ σ₂ η₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (h0 : 0 ≤ η₂) (h1 : η₂ ≤ 1) : 0 < mixtureWaveSpeedSq σ₁ σ₂ (1 - η₂) η₂ := by
  rw [mixtureWaveSpeedSq_def]
  have hsq₁ : 0 < σ₁ ^ 2 := sq_pos_of_pos hσ₁
  have hsq₂ : 0 < σ₂ ^ 2 := sq_pos_of_pos hσ₂
  have hsub : 0 ≤ 1 - η₂ := sub_nonneg.mpr h1
  by_cases hhalf : η₂ ≤ 1 / 2
  · have hge : 1 / 2 ≤ 1 - η₂ := by linarith
    nlinarith only [hsq₁, hsq₂, h0, hge]
  · push Not at hhalf
    nlinarith only [hsq₁, hsq₂, hsub, hhalf]

/-- Dalton total pressure $p = \sigma_1^2 \rho_1 + \sigma_2^2 \rho_2$ of a binary ideal gas
mixture. -/
def daltonPressure (σ₁ σ₂ ρ₁ ρ₂ : ℝ) : ℝ := σ₁ ^ 2 * ρ₁ + σ₂ ^ 2 * ρ₂

/-- Unfolding formula for `daltonPressure`. -/
theorem daltonPressure_def (σ₁ σ₂ ρ₁ ρ₂ : ℝ) :
    daltonPressure σ₁ σ₂ ρ₁ ρ₂ = σ₁ ^ 2 * ρ₁ + σ₂ ^ 2 * ρ₂ := rfl

/-- Dalton total pressure is strictly positive for positive wave speeds and nonnegative partial
densities with strictly positive total density. -/
theorem daltonPressure_pos {σ₁ σ₂ ρ₁ ρ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (hsum : 0 < ρ₁ + ρ₂) :
    0 < daltonPressure σ₁ σ₂ ρ₁ ρ₂ := by
  rw [daltonPressure_def]
  have hsq₁ : 0 < σ₁ ^ 2 := sq_pos_of_pos hσ₁
  have hsq₂ : 0 < σ₂ ^ 2 := sq_pos_of_pos hσ₂
  by_cases hpos₁ : 0 < ρ₁
  · nlinarith only [hsq₁, hsq₂, hpos₁, h₂]
  · have hρ₁0 : ρ₁ = 0 := le_antisymm (not_lt.mp hpos₁) h₁
    have hpos₂ : 0 < ρ₂ := by linarith
    nlinarith only [hsq₁, hsq₂, hρ₁0, hpos₂]

/-- Volumetric concentration $\nu^{(m)} = \sigma_m^2 \rho^{(m)} / (\sigma_1^2 \rho^{(1)} +
\sigma_2^2 \rho^{(2)})$ of constituent `m : Fin 2`. -/
noncomputable def volumetricConcentration (σ₁ σ₂ ρ₁ ρ₂ : ℝ) (m : Fin 2) : ℝ :=
  if m = 0 then σ₁ ^ 2 * ρ₁ / (σ₁ ^ 2 * ρ₁ + σ₂ ^ 2 * ρ₂)
  else σ₂ ^ 2 * ρ₂ / (σ₁ ^ 2 * ρ₁ + σ₂ ^ 2 * ρ₂)

/-- Unfolding formula for `volumetricConcentration`. -/
theorem volumetricConcentration_def (σ₁ σ₂ ρ₁ ρ₂ : ℝ) (m : Fin 2) :
    volumetricConcentration σ₁ σ₂ ρ₁ ρ₂ m =
      if m = 0 then σ₁ ^ 2 * ρ₁ / (σ₁ ^ 2 * ρ₁ + σ₂ ^ 2 * ρ₂)
      else σ₂ ^ 2 * ρ₂ / (σ₁ ^ 2 * ρ₁ + σ₂ ^ 2 * ρ₂) := rfl

@[simp, grind =]
theorem volumetricConcentration_zero (σ₁ σ₂ ρ₁ ρ₂ : ℝ) :
    volumetricConcentration σ₁ σ₂ ρ₁ ρ₂ 0 = σ₁ ^ 2 * ρ₁ / (σ₁ ^ 2 * ρ₁ + σ₂ ^ 2 * ρ₂) := rfl

@[simp, grind =]
theorem volumetricConcentration_one (σ₁ σ₂ ρ₁ ρ₂ : ℝ) :
    volumetricConcentration σ₁ σ₂ ρ₁ ρ₂ 1 = σ₂ ^ 2 * ρ₂ / (σ₁ ^ 2 * ρ₁ + σ₂ ^ 2 * ρ₂) := rfl

/-- Dalton's pressure and volumetric concentration identities for a binary mixture:
when total density $\rho_1 + \rho_2 \neq 0$, total pressure equals
$\sigma_{\mathrm{mix}}^2 (\rho_1 + \rho_2)$; when total pressure is nonzero, each partial pressure
satisfies $p^{(m)} = \nu^{(m)} p$ and the volumetric concentrations sum to $1$. -/
theorem dalton_pressure_and_volumetric_identities (σ₁ σ₂ ρ₁ ρ₂ : ℝ)
    (hρ : ρ₁ + ρ₂ ≠ 0) (hp : daltonPressure σ₁ σ₂ ρ₁ ρ₂ ≠ 0) :
    daltonPressure σ₁ σ₂ ρ₁ ρ₂ =
        mixtureWaveSpeedSq σ₁ σ₂ (massFraction ρ₁ ρ₂ 0) (massFraction ρ₁ ρ₂ 1) * (ρ₁ + ρ₂) ∧
      σ₁ ^ 2 * ρ₁ =
        volumetricConcentration σ₁ σ₂ ρ₁ ρ₂ 0 * daltonPressure σ₁ σ₂ ρ₁ ρ₂ ∧
      σ₂ ^ 2 * ρ₂ =
        volumetricConcentration σ₁ σ₂ ρ₁ ρ₂ 1 * daltonPressure σ₁ σ₂ ρ₁ ρ₂ ∧
      volumetricConcentration σ₁ σ₂ ρ₁ ρ₂ 0 +
        volumetricConcentration σ₁ σ₂ ρ₁ ρ₂ 1 = 1 := by
  rw [daltonPressure_def, mixtureWaveSpeedSq_def]
  simp only [massFraction_zero, massFraction_one, volumetricConcentration_zero,
    volumetricConcentration_one]
  rw [daltonPressure_def] at hp
  refine ⟨by field_simp [hρ], by field_simp [hp], by field_simp [hp], by field_simp [hp]⟩

/-- For $\rho > 0$, `PipeFlow.darcyWeisbachGrad` at velocity $u = \varphi / \rho$ equals
$-(\lambda / (2 D)) (\varphi |\varphi| / \rho)$. -/
theorem darcyWeisbachGrad_div_density {lam D ρ φ : ℝ} (hρ : 0 < ρ) :
    darcyWeisbachGrad lam D ρ (φ / ρ) = -(lam / (2 * D)) * (φ * |φ| / ρ) := by
  rw [darcyWeisbachGrad_def, abs_div, abs_of_pos hρ]; field_simp [hρ.ne']

end ParametersAndThermodynamics

/-! ### 2. Single-Pipe PDEs and Mass-Fraction / Partial-Density Equivalences -/

section SinglePipePDEs

/-- One-dimensional isothermal Euler equations for a homogeneous ideal gas on `[0, T] × [0, ℓ]`:
mass conservation, Darcy–Weisbach and hydrostatic momentum conservation, and $p = \sigma^2 \rho$. -/
def IsEulerPipePDE (pipe : GasPipe) (T σ g : ℝ) (h : ℝ → ℝ)
    (ρ u press : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length,
      press t x = σ ^ 2 * ρ t x ∧
      ∃ dρt dMomx dMomt dFluxx dhx : ℝ,
        HasDerivAt (fun τ ↦ ρ τ x) dρt t ∧
        HasDerivAt (fun ξ ↦ ρ t ξ * u t ξ) dMomx x ∧
        dρt + dMomx = 0 ∧
        HasDerivAt (fun τ ↦ ρ τ x * u τ x) dMomt t ∧
        HasDerivAt (fun ξ ↦ press t ξ + ρ t ξ * u t ξ ^ 2) dFluxx x ∧
        HasDerivAt h dhx x ∧
        dMomt + dFluxx =
          darcyWeisbachGrad pipe.friction pipe.diameter (ρ t x) (u t x) -
            ρ t x * g * dhx

/-- Mass-fraction convection PDE $\partial_t \eta + (\varphi / \rho) \partial_x \eta = 0$ on
`[0, T] × [0, ℓ]`. -/
def IsMixtureConvectionPDE (T ℓ : ℝ) (ρ φ η : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < ℓ ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      ∃ dηt dηx : ℝ,
        HasDerivAt (fun τ ↦ η τ x) dηt t ∧
        HasDerivAt (fun ξ ↦ η t ξ) dηx x ∧
        dηt + (φ t x / ρ t x) * dηx = 0

/-- When $\eta_1(t, x) + \eta_2(t, x) = 1$ everywhere, $\eta_1$ solves the mass-fraction
convection PDE if and only if $\eta_2$ does. -/
theorem eta_one_solves_convection_iff_eta_two (T ℓ : ℝ) (ρ φ η₁ η₂ : ℝ → ℝ → ℝ)
    (hsum : ∀ t x : ℝ, η₁ t x + η₂ t x = 1) :
    IsMixtureConvectionPDE T ℓ ρ φ η₁ ↔ IsMixtureConvectionPDE T ℓ ρ φ η₂ := by
  have hswap : ∀ (f g : ℝ → ℝ → ℝ), (∀ t x, f t x + g t x = 1) →
      IsMixtureConvectionPDE T ℓ ρ φ f → IsMixtureConvectionPDE T ℓ ρ φ g := by
    intro f g hfg ⟨hT, hℓ, hf⟩
    refine ⟨hT, hℓ, fun t ht x hx ↦ ?_⟩
    obtain ⟨dft, dfx, hft, hfx, heq⟩ := hf t ht x hx
    refine ⟨-dft, -dfx, ?_, ?_, by linarith⟩
    · have hfun : (fun τ ↦ g τ x) = fun τ ↦ 1 - f τ x := by ext τ; linarith [hfg τ x]
      rw [hfun]; exact hft.const_sub 1
    · have hfun : (fun ξ ↦ g t ξ) = fun ξ ↦ 1 - f t ξ := by ext ξ; linarith [hfg t ξ]
      rw [hfun]; exact hfx.const_sub 1
  exact ⟨hswap η₁ η₂ hsum, hswap η₂ η₁ (fun t x ↦ by linarith [hsum t x])⟩

/-- Friction-dominated mixture PDE in total density $\rho > 0$, total flux $\varphi$, and
mass fraction $\eta_2$ ($\eta_1 = 1 - \eta_2$) on `[0, T] × [0, ℓ]`. -/
def IsMixtureTotalPDE (pipe : GasPipe) (w : GasMixtureWaveSpeeds) (T : ℝ)
    (ρ φ η₂ : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, 0 < ρ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length,
      ∃ dρt dφx dPx dη₂t dη₂x : ℝ,
        HasDerivAt (fun τ ↦ ρ τ x) dρt t ∧
        HasDerivAt (fun ξ ↦ φ t ξ) dφx x ∧
        dρt + dφx = 0 ∧
        HasDerivAt
          (fun ξ ↦ mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - η₂ t ξ) (η₂ t ξ) * ρ t ξ)
          dPx x ∧
        dPx = -(pipe.friction / (2 * pipe.diameter)) * (φ t x * |φ t x| / ρ t x) ∧
        HasDerivAt (fun τ ↦ η₂ τ x) dη₂t t ∧
        HasDerivAt (fun ξ ↦ η₂ t ξ) dη₂x x ∧
        dη₂t + (φ t x / ρ t x) * dη₂x = 0)

/-- Any solution of `IsMixtureTotalPDE` solves `IsMixtureConvectionPDE` for $\eta_2$. -/
theorem IsMixtureTotalPDE.isMixtureConvectionPDE {pipe : GasPipe} {w : GasMixtureWaveSpeeds}
    {T : ℝ} {ρ φ η₂ : ℝ → ℝ → ℝ} (h : IsMixtureTotalPDE pipe w T ρ φ η₂) :
    IsMixtureConvectionPDE T pipe.length ρ φ η₂ := by
  obtain ⟨hT, _, hpde⟩ := h
  refine ⟨hT, pipe.length_pos, fun t ht x hx ↦ ?_⟩
  obtain ⟨_, _, _, dη₂t, dη₂x, _, _, _, _, _, hηt, hηx, hconv⟩ := hpde t ht x hx
  exact ⟨dη₂t, dη₂x, hηt, hηx, hconv⟩

/-- Friction-dominated mixture PDE in partial densities $(\rho_1, \rho_2)$ ($\rho_1 + \rho_2 > 0$)
and total per-area mass flux $\varphi$ on `[0, T] × [0, ℓ]`. -/
def IsPartialDensityPipePDE (pipe : GasPipe) (w : GasMixtureWaveSpeeds) (T : ℝ)
    (ρ₁ ρ₂ φ : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, 0 < ρ₁ t x + ρ₂ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length,
      ∃ dρ₁t dF₁x dρ₂t dF₂x dPx : ℝ,
        HasDerivAt (fun τ ↦ ρ₁ τ x) dρ₁t t ∧
        HasDerivAt (fun ξ ↦ (ρ₁ t ξ / (ρ₁ t ξ + ρ₂ t ξ)) * φ t ξ) dF₁x x ∧
        dρ₁t + dF₁x = 0 ∧
        HasDerivAt (fun τ ↦ ρ₂ τ x) dρ₂t t ∧
        HasDerivAt (fun ξ ↦ (ρ₂ t ξ / (ρ₁ t ξ + ρ₂ t ξ)) * φ t ξ) dF₂x x ∧
        dρ₂t + dF₂x = 0 ∧
        HasDerivAt (fun ξ ↦ w.sigma1 ^ 2 * ρ₁ t ξ + w.sigma2 ^ 2 * ρ₂ t ξ) dPx x ∧
        dPx = -(pipe.friction / (2 * pipe.diameter)) *
          (φ t x * |φ t x| / (ρ₁ t x + ρ₂ t x)))

private lemma mixtureWaveSpeedSq_mul_sum_eq {σ₁ σ₂ r₁ r₂ : ℝ} (hr : r₁ + r₂ ≠ 0) :
    mixtureWaveSpeedSq σ₁ σ₂ (1 - r₂ / (r₁ + r₂)) (r₂ / (r₁ + r₂)) * (r₁ + r₂) =
      σ₁ ^ 2 * r₁ + σ₂ ^ 2 * r₂ := by
  rw [mixtureWaveSpeedSq_def]; field_simp [hr]; ring

/-- Exact equivalence between the partial-density pipe PDE `(ρ₁, ρ₂, φ)` and the total-density /
mass-fraction pipe PDE `(ρ₁ + ρ₂, φ, ρ₂ / (ρ₁ + ρ₂))` under strict positivity of total density
and spatial differentiability of `ρ₁, ρ₂`. -/
theorem isPartialDensityPipePDE_iff_isMixtureTotalPDE
    (pipe : GasPipe) (w : GasMixtureWaveSpeeds) (T : ℝ) (ρ₁ ρ₂ φ : ℝ → ℝ → ℝ)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, 0 < ρ₁ t x + ρ₂ t x)
    (hd₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, DifferentiableAt ℝ (fun ξ ↦ ρ₁ t ξ) x)
    (hd₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, DifferentiableAt ℝ (fun ξ ↦ ρ₂ t ξ) x) :
    IsPartialDensityPipePDE pipe w T ρ₁ ρ₂ φ ↔
      IsMixtureTotalPDE pipe w T (fun t x ↦ ρ₁ t x + ρ₂ t x) φ
        (fun t x ↦ ρ₂ t x / (ρ₁ t x + ρ₂ t x)) := by
  constructor
  · rintro ⟨hT, _, hpde⟩
    refine ⟨hT, hpos, fun t ht x hx ↦ ?_⟩
    obtain ⟨dρ₁t, dF₁x, dρ₂t, dF₂x, dPx, hρ₁t, hF₁x, hcons₁, hρ₂t, hF₂x, hcons₂, hPx, hmom⟩ :=
      hpde t ht x hx
    have hρne : ρ₁ t x + ρ₂ t x ≠ 0 := (hpos t ht x hx).ne'
    have hρ₁x := (hd₁ t ht x hx).hasDerivAt
    have hρ₂x := (hd₂ t ht x hx).hasDerivAt
    have hsumx := hρ₁x.fun_add hρ₂x
    have hsumt := hρ₁t.fun_add hρ₂t
    have hev_x : ∀ᶠ ξ in 𝓝 x, ρ₁ t ξ + ρ₂ t ξ ≠ 0 := hsumx.continuousAt.eventually_ne hρne
    have hφx : HasDerivAt (fun ξ ↦ φ t ξ) (dF₁x + dF₂x) x := by
      refine (hF₁x.fun_add hF₂x).congr_of_eventuallyEq (hev_x.mono fun ξ hξ ↦ ?_)
      field_simp [hξ]
    have hPx_mix :
        HasDerivAt (fun ξ ↦ mixtureWaveSpeedSq w.sigma1 w.sigma2
          (1 - ρ₂ t ξ / (ρ₁ t ξ + ρ₂ t ξ)) (ρ₂ t ξ / (ρ₁ t ξ + ρ₂ t ξ)) *
          (ρ₁ t ξ + ρ₂ t ξ)) dPx x :=
      hPx.congr_of_eventuallyEq (hev_x.mono fun _ hξ ↦ mixtureWaveSpeedSq_mul_sum_eq hξ)
    have hη₂t := hρ₂t.fun_div hsumt hρne
    have hη₂x := hρ₂x.fun_div hsumx hρne
    have hdF₂_eq := hF₂x.unique (hη₂x.fun_mul hφx)
    refine ⟨dρ₁t + dρ₂t, dF₁x + dF₂x, dPx, _, _,
      hsumt, hφx, by linarith, hPx_mix, hmom, hη₂t, hη₂x, ?_⟩
    have hd₁ : dρ₁t = -dF₁x := by linarith
    have hd₂ : dρ₂t = -dF₂x := by linarith
    have hnum_eq :
        dρ₂t * (ρ₁ t x + ρ₂ t x) - ρ₂ t x * (dρ₁t + dρ₂t) =
          -(dF₂x * (ρ₁ t x + ρ₂ t x) - ρ₂ t x * (dF₁x + dF₂x)) := by
      rw [hd₁, hd₂]; ring
    have hdF₂_diff :
        dF₂x * (ρ₁ t x + ρ₂ t x) - ρ₂ t x * (dF₁x + dF₂x) =
          (deriv (fun ξ ↦ ρ₂ t ξ) x * (ρ₁ t x + ρ₂ t x) -
            ρ₂ t x * (deriv (fun ξ ↦ ρ₁ t ξ) x + deriv (fun ξ ↦ ρ₂ t ξ) x)) /
            (ρ₁ t x + ρ₂ t x) * φ t x := by
      have hmul := congrArg (· * (ρ₁ t x + ρ₂ t x)) hdF₂_eq
      have hmul' :
          dF₂x * (ρ₁ t x + ρ₂ t x) =
            (deriv (fun ξ ↦ ρ₂ t ξ) x * (ρ₁ t x + ρ₂ t x) -
              ρ₂ t x * (deriv (fun ξ ↦ ρ₁ t ξ) x + deriv (fun ξ ↦ ρ₂ t ξ) x)) /
              (ρ₁ t x + ρ₂ t x) * φ t x + ρ₂ t x * (dF₁x + dF₂x) := by
        rw [hmul]; field_simp [hρne]
      linarith
    rw [hnum_eq, hdF₂_diff]
    field_simp [hρne]; ring
  · rintro ⟨hT, _, hpde⟩
    refine ⟨hT, hpos, fun t ht x hx ↦ ?_⟩
    obtain ⟨dρt, dφx, dPx, dη₂t, dη₂x, hρt, hφx, hmass, hPx, hmom, hη₂t, hη₂x, hconv⟩ :=
      hpde t ht x hx
    have hρne : ρ₁ t x + ρ₂ t x ≠ 0 := (hpos t ht x hx).ne'
    have hsumx := (hd₁ t ht x hx).hasDerivAt.fun_add (hd₂ t ht x hx).hasDerivAt
    have hev_t : ∀ᶠ τ in 𝓝 t, ρ₁ τ x + ρ₂ τ x ≠ 0 := hρt.continuousAt.eventually_ne hρne
    have hev_x : ∀ᶠ ξ in 𝓝 x, ρ₁ t ξ + ρ₂ t ξ ≠ 0 := hsumx.continuousAt.eventually_ne hρne
    have hρ₂t :
        HasDerivAt (fun τ ↦ ρ₂ τ x)
          (dη₂t * (ρ₁ t x + ρ₂ t x) + (ρ₂ t x / (ρ₁ t x + ρ₂ t x)) * dρt) t :=
      (hη₂t.fun_mul hρt).congr_of_eventuallyEq (hev_t.mono fun _ hτ ↦ (div_mul_cancel₀ _ hτ).symm)
    have hρ₁t :
        HasDerivAt (fun τ ↦ ρ₁ τ x)
          ((-dη₂t) * (ρ₁ t x + ρ₂ t x) + (1 - ρ₂ t x / (ρ₁ t x + ρ₂ t x)) * dρt) t := by
      refine ((hη₂t.const_sub 1).fun_mul hρt).congr_of_eventuallyEq (hev_t.mono fun τ hτ ↦ ?_)
      field_simp [hτ]; ring
    have hF₂x := hη₂x.fun_mul hφx
    have hF₁x :
        HasDerivAt (fun ξ ↦ (ρ₁ t ξ / (ρ₁ t ξ + ρ₂ t ξ)) * φ t ξ)
          ((-dη₂x) * φ t x + (1 - ρ₂ t x / (ρ₁ t x + ρ₂ t x)) * dφx) x := by
      refine ((hη₂x.const_sub 1).fun_mul hφx).congr_of_eventuallyEq (hev_x.mono fun ξ hξ ↦ ?_)
      field_simp [hξ]; ring
    have hPx_pd :
        HasDerivAt (fun ξ ↦ w.sigma1 ^ 2 * ρ₁ t ξ + w.sigma2 ^ 2 * ρ₂ t ξ) dPx x :=
      hPx.congr_of_eventuallyEq (hev_x.mono fun _ hξ ↦ (mixtureWaveSpeedSq_mul_sum_eq hξ).symm)
    have h1 : dρt = -dφx := by linarith
    have h2 : dη₂t = -(φ t x / (ρ₁ t x + ρ₂ t x)) * dη₂x := by linarith
    refine ⟨_, _, _, _, dPx, hρ₁t, hF₁x, ?_, hρ₂t, hF₂x, ?_, hPx_pd, hmom⟩
    · rw [h1, h2]; field_simp [hρne]; ring
    · rw [h1, h2]; field_simp [hρne]; ring

private lemma isMixtureTotalPDE_congr_eta (pipe : GasPipe) (w : GasMixtureWaveSpeeds)
    (T : ℝ) (ρ φ η₂ : ℝ → ℝ → ℝ)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, 0 < ρ t x)
    (hdρ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, DifferentiableAt ℝ (fun ξ ↦ ρ t ξ) x) :
    IsMixtureTotalPDE pipe w T ρ φ (fun t x ↦ η₂ t x * ρ t x / ρ t x) ↔
      IsMixtureTotalPDE pipe w T ρ φ η₂ := by
  have hstep : ∀ (dir : Bool),
      (if dir then IsMixtureTotalPDE pipe w T ρ φ (fun t x ↦ η₂ t x * ρ t x / ρ t x)
        else IsMixtureTotalPDE pipe w T ρ φ η₂) →
      (if dir then IsMixtureTotalPDE pipe w T ρ φ η₂
        else IsMixtureTotalPDE pipe w T ρ φ (fun t x ↦ η₂ t x * ρ t x / ρ t x)) := by
    rintro (_ | _) ⟨hT, hρ, h⟩ <;> refine ⟨hT, hρ, fun t ht x hx ↦ ?_⟩ <;>
    · obtain ⟨dρt, dφx, dPx, dηt, dηx, hρt, hφx, hmass, hPx, hmom, hηt, hηx, hconv⟩ := h t ht x hx
      have hρne : ρ t x ≠ 0 := (hpos t ht x hx).ne'
      have htev : ∀ᶠ τ in 𝓝 t, η₂ τ x * ρ τ x / ρ τ x = η₂ τ x :=
        (hρt.continuousAt.eventually_ne hρne).mono fun _ hτ ↦ mul_div_cancel_right₀ _ hτ
      have hxev : ∀ᶠ ξ in 𝓝 x, η₂ t ξ * ρ t ξ / ρ t ξ = η₂ t ξ :=
        ((hdρ t ht x hx).continuousAt.eventually_ne hρne).mono fun _ hξ ↦
          mul_div_cancel_right₀ _ hξ
      first
      | exact ⟨dρt, dφx, dPx, dηt, dηx, hρt, hφx, hmass,
          hPx.congr_of_eventuallyEq (hxev.mono fun _ hξ ↦ by dsimp only; rw [hξ]), hmom,
          hηt.congr_of_eventuallyEq htev, hηx.congr_of_eventuallyEq hxev, hconv⟩
      | exact ⟨dρt, dφx, dPx, dηt, dηx, hρt, hφx, hmass,
          hPx.congr_of_eventuallyEq (hxev.mono fun _ hξ ↦ by dsimp only; rw [hξ]), hmom,
          hηt.congr_of_eventuallyEq (htev.mono fun _ hτ ↦ hτ.symm),
          hηx.congr_of_eventuallyEq (hxev.mono fun _ hξ ↦ hξ.symm), hconv⟩
  exact ⟨hstep true, hstep false⟩

/-- Dual form of the pipe PDE equivalence starting from `(ρ, φ, η₂)` under strict positivity
`0 < ρ t x` and spatial differentiability of `ρ` and `η₂`. -/
theorem isMixtureTotalPDE_iff_isPartialDensityPipePDE
    (pipe : GasPipe) (w : GasMixtureWaveSpeeds) (T : ℝ) (ρ φ η₂ : ℝ → ℝ → ℝ)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, 0 < ρ t x)
    (hdρ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, DifferentiableAt ℝ (fun ξ ↦ ρ t ξ) x)
    (hdη : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 pipe.length, DifferentiableAt ℝ (fun ξ ↦ η₂ t ξ) x) :
    IsMixtureTotalPDE pipe w T ρ φ η₂ ↔
      IsPartialDensityPipePDE pipe w T
        (fun t x ↦ (1 - η₂ t x) * ρ t x) (fun t x ↦ η₂ t x * ρ t x) φ := by
  have hsum : ∀ t x : ℝ, (1 - η₂ t x) * ρ t x + η₂ t x * ρ t x = ρ t x := fun t x ↦ by ring
  have heqv := isPartialDensityPipePDE_iff_isMixtureTotalPDE pipe w T
    (fun t x ↦ (1 - η₂ t x) * ρ t x) (fun t x ↦ η₂ t x * ρ t x) φ
    (fun t ht x hx ↦ by rw [hsum]; exact hpos t ht x hx)
    (fun t ht x hx ↦ ((differentiableAt_const (1 : ℝ)).fun_sub (hdη t ht x hx)).fun_mul
      (hdρ t ht x hx))
    (fun t ht x hx ↦ (hdη t ht x hx).fun_mul (hdρ t ht x hx))
  have hfunρ : (fun t x ↦ (1 - η₂ t x) * ρ t x + η₂ t x * ρ t x) = ρ :=
    funext fun t ↦ funext fun x ↦ hsum t x
  have hfunη :
      (fun t x ↦ η₂ t x * ρ t x / ((1 - η₂ t x) * ρ t x + η₂ t x * ρ t x)) =
        fun t x ↦ η₂ t x * ρ t x / ρ t x :=
    funext fun t ↦ funext fun x ↦ by rw [hsum]
  rw [hfunρ, hfunη] at heqv
  exact (isMixtureTotalPDE_congr_eta pipe w T ρ φ η₂ hpos hdρ).symm.trans heqv.symm

end SinglePipePDEs

end Papers.arxiv_2303_17692
