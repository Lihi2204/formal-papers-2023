module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Ruggeri, Shigeru Taniguchi, "Effect
   of the dynamic pressure on the shock structure and sub-shocks formation in a mixture of
   polyatomic gases", arXiv:2305.10802 (v1), https://arxiv.org/abs/2305.10802v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10802.Model
public import Papers.arxiv_2305_10802.Equilibrium
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary RET6 Field Equations, Global Equivalence, and Equilibrium Subsystem

Formalizes Sections 2.1 and 2.2 of Ruggeri–Taniguchi (`arXiv:2305.10802v1`): the constituent
8-equation RET$_6$ system `\eqref{finale1}`, the repaired global 8-equation system
`\eqref{finale}`, their pointwise equivalence via rigorous `HasDerivAt` / `deriv` conservation-law
identities, the reduction of the four conserved Euler equations to the equilibrium subsystem
`\eqref{subsystem:finale}`, and the counterexample refuting the literal line-210 `\rho v_1^2`
flux in Eq. 7 of `\eqref{finale}`.

## Main declarations

- `globalMomentumFlux`, `globalTotalEnergy`, `globalTotalEnergyFlux`, `globalMomFluxDensity`,
  `globalMomFluxTotalFlux`: composite global conserved densities and fluxes.
- `momentum_sum_eq`, `momentumFlux_sum_eq`, `energyDensity_sum_eq`, `energyFlux_sum_eq`,
  `momFluxDensity_sum_eq`, `momFluxFlux_sum_eq`: algebraic conserved-density and flux identities.
- `FieldDifferentiableAt`, `hasDerivAt_globalMass`, `hasDerivAt_globalMomentum`,
  `hasDerivAt_globalEnergy`, `hasDerivAt_globalMomFlux`: pointwise partial differentiability
  and `HasDerivAt` / `deriv` conservation-law identities.
- `IsRet6ConstituentSolution`, `IsRet6GlobalSolution`, `IsEquilibriumEulerSolution`:
  unguarded PDE solution predicates with positivity and differentiability requirements.
- `isRet6ConstituentSolution_iff_isRet6GlobalSolution`: equivalence between `\eqref{finale1}`
  and repaired `\eqref{finale}`.
- `isRet6GlobalSolution_equilibrium_iff_eulerSubsystem`: equivalence between the equilibrium
  restriction of the first three global equations plus species-1 mass balance and
  `\eqref{subsystem:finale}`.
- `literalFinaleEq7`, `literal_finale_eq7_not_equivalent`: smooth positive solution of
  `\eqref{finale1}` failing the literal line-210 Eq. 7 of `\eqref{finale}`.

## Source correspondence

- `arXiv_shock_binary_ET6.tex` (`arXiv:2305.10802v1`):
  - Section 2 (`\eqref{finale1}`, lines 145–164): `IsRet6ConstituentSolution`.
  - Section 2.1 (`\eqref{finale}`, lines 198–215): `IsRet6GlobalSolution`,
    `isRet6ConstituentSolution_iff_isRet6GlobalSolution`, `literalFinaleEq7`,
    `literal_finale_eq7_not_equivalent`.
  - Section 2.2 (`\eqref{subsystem:finale}`, lines 258–266): `IsEquilibriumEulerSolution`,
    `isRet6GlobalSolution_equilibrium_iff_eulerSubsystem`.

## Formalization Notes

- Section 2.1 (line 210, Eq. 7 of `\eqref{finale}`) writes `\rho v_1^2` in place of
  `\rho_1 v_1^2` inside the species-1 energy flux. `IsRet6GlobalSolution` formalizes the
  repaired flux `\rho_1 v_1^2`, while `literal_finale_eq7_not_equivalent` proves that the
  literal line-210 equation fails on a globally smooth positive solution of `\eqref{finale1}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10802

section PointwiseAlgebra

/-- Global momentum flux $\rho v^2 + p + \Pi - \sigma$. -/
def globalMomentumFlux (kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ) : ℝ :=
  let v := globalVelocity ρ₁ v₁ ρ₂ v₂
  globalDensity ρ₁ ρ₂ * v ^ 2 +
    globalPressure (speciesPressure kB m₁ ρ₁ T₁) (speciesPressure kB m₂ ρ₂ T₂) +
    globalDynPressure ρ₁ dynP₁ (v₁ - v) ρ₂ dynP₂ (v₂ - v) -
    globalShearStress ρ₁ (v₁ - v) ρ₂ (v₂ - v)

/-- Defining equation of `globalMomentumFlux`. -/
theorem globalMomentumFlux_def (kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ) :
    globalMomentumFlux kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ =
      let v := globalVelocity ρ₁ v₁ ρ₂ v₂
      globalDensity ρ₁ ρ₂ * v ^ 2 +
        globalPressure (speciesPressure kB m₁ ρ₁ T₁) (speciesPressure kB m₂ ρ₂ T₂) +
        globalDynPressure ρ₁ dynP₁ (v₁ - v) ρ₂ dynP₂ (v₂ - v) -
        globalShearStress ρ₁ (v₁ - v) ρ₂ (v₂ - v) := by rfl

/-- Global total energy density $\frac{1}{2} \rho v^2 + \rho \varepsilon$. -/
def globalTotalEnergy (kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ ρ₂ v₂ T₂ : ℝ) : ℝ :=
  let v := globalVelocity ρ₁ v₁ ρ₂ v₂
  (1 / 2 : ℝ) * globalDensity ρ₁ ρ₂ * v ^ 2 + globalDensity ρ₁ ρ₂ *
    globalEnergy ρ₁ (speciesInternalEnergy kB m₁ γ₁ T₁) (v₁ - v)
      ρ₂ (speciesInternalEnergy kB m₂ γ₂ T₂) (v₂ - v)

/-- Defining equation of `globalTotalEnergy`. -/
theorem globalTotalEnergy_def (kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ ρ₂ v₂ T₂ : ℝ) :
    globalTotalEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ ρ₂ v₂ T₂ =
      let v := globalVelocity ρ₁ v₁ ρ₂ v₂
      (1 / 2 : ℝ) * globalDensity ρ₁ ρ₂ * v ^ 2 + globalDensity ρ₁ ρ₂ *
        globalEnergy ρ₁ (speciesInternalEnergy kB m₁ γ₁ T₁) (v₁ - v)
          ρ₂ (speciesInternalEnergy kB m₂ γ₂ T₂) (v₂ - v) := by rfl

/-- Global total energy flux
$(\frac{1}{2} \rho v^2 + \rho \varepsilon + p + \Pi - \sigma) v + q$. -/
def globalTotalEnergyFlux (kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ) : ℝ :=
  let v := globalVelocity ρ₁ v₁ ρ₂ v₂
  let p₁ := speciesPressure kB m₁ ρ₁ T₁; let p₂ := speciesPressure kB m₂ ρ₂ T₂
  let ε₁ := speciesInternalEnergy kB m₁ γ₁ T₁; let ε₂ := speciesInternalEnergy kB m₂ γ₂ T₂
  (globalTotalEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ ρ₂ v₂ T₂ + globalPressure p₁ p₂ +
      globalDynPressure ρ₁ dynP₁ (v₁ - v) ρ₂ dynP₂ (v₂ - v) -
      globalShearStress ρ₁ (v₁ - v) ρ₂ (v₂ - v)) * v +
    globalHeatFlux ρ₁ ε₁ p₁ dynP₁ (v₁ - v) ρ₂ ε₂ p₂ dynP₂ (v₂ - v)

/-- Defining equation of `globalTotalEnergyFlux`. -/
theorem globalTotalEnergyFlux_def (kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ) :
    globalTotalEnergyFlux kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ =
      let v := globalVelocity ρ₁ v₁ ρ₂ v₂
      let p₁ := speciesPressure kB m₁ ρ₁ T₁; let p₂ := speciesPressure kB m₂ ρ₂ T₂
      let ε₁ := speciesInternalEnergy kB m₁ γ₁ T₁; let ε₂ := speciesInternalEnergy kB m₂ γ₂ T₂
      (globalTotalEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ ρ₂ v₂ T₂ + globalPressure p₁ p₂ +
          globalDynPressure ρ₁ dynP₁ (v₁ - v) ρ₂ dynP₂ (v₂ - v) -
          globalShearStress ρ₁ (v₁ - v) ρ₂ (v₂ - v)) * v +
        globalHeatFlux ρ₁ ε₁ p₁ dynP₁ (v₁ - v) ρ₂ ε₂ p₂ dynP₂ (v₂ - v) := by rfl

/-- Global momentum-flux density $\rho v^2 + 3(p + \Pi)$. -/
def globalMomFluxDensity (kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ) : ℝ :=
  let v := globalVelocity ρ₁ v₁ ρ₂ v₂
  globalDensity ρ₁ ρ₂ * v ^ 2 + 3 * (globalPressure (speciesPressure kB m₁ ρ₁ T₁)
    (speciesPressure kB m₂ ρ₂ T₂) + globalDynPressure ρ₁ dynP₁ (v₁ - v) ρ₂ dynP₂ (v₂ - v))

/-- Defining equation of `globalMomFluxDensity`. -/
theorem globalMomFluxDensity_def (kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ) :
    globalMomFluxDensity kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ =
      let v := globalVelocity ρ₁ v₁ ρ₂ v₂
      globalDensity ρ₁ ρ₂ * v ^ 2 + 3 * (globalPressure (speciesPressure kB m₁ ρ₁ T₁)
        (speciesPressure kB m₂ ρ₂ T₂) + globalDynPressure ρ₁ dynP₁ (v₁ - v) ρ₂ dynP₂ (v₂ - v)) :=
  by rfl

/-- Global momentum-flux flux $[\rho v^2 + 5(p + \Pi) - 2\sigma] v + 2Q$. -/
def globalMomFluxTotalFlux (kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ) : ℝ :=
  let v := globalVelocity ρ₁ v₁ ρ₂ v₂
  let p₁ := speciesPressure kB m₁ ρ₁ T₁; let p₂ := speciesPressure kB m₂ ρ₂ T₂
  (globalDensity ρ₁ ρ₂ * v ^ 2 + 5 * (globalPressure p₁ p₂ +
      globalDynPressure ρ₁ dynP₁ (v₁ - v) ρ₂ dynP₂ (v₂ - v)) -
      2 * globalShearStress ρ₁ (v₁ - v) ρ₂ (v₂ - v)) * v +
    2 * globalExtraFlux p₁ dynP₁ ρ₁ (v₁ - v) p₂ dynP₂ ρ₂ (v₂ - v)

/-- Defining equation of `globalMomFluxTotalFlux`. -/
theorem globalMomFluxTotalFlux_def (kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ) :
    globalMomFluxTotalFlux kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ =
      let v := globalVelocity ρ₁ v₁ ρ₂ v₂
      let p₁ := speciesPressure kB m₁ ρ₁ T₁; let p₂ := speciesPressure kB m₂ ρ₂ T₂
      (globalDensity ρ₁ ρ₂ * v ^ 2 + 5 * (globalPressure p₁ p₂ +
          globalDynPressure ρ₁ dynP₁ (v₁ - v) ρ₂ dynP₂ (v₂ - v)) -
          2 * globalShearStress ρ₁ (v₁ - v) ρ₂ (v₂ - v)) * v +
        2 * globalExtraFlux p₁ dynP₁ ρ₁ (v₁ - v) p₂ dynP₂ ρ₂ (v₂ - v) := by rfl

/-- Total momentum density identity $\rho_1 v_1 + \rho_2 v_2 = \rho v$ when
$\rho_1 + \rho_2 \ne 0$. -/
theorem momentum_sum_eq {ρ₁ v₁ ρ₂ v₂ : ℝ} (hρ : ρ₁ + ρ₂ ≠ 0) :
    ρ₁ * v₁ + ρ₂ * v₂ = globalDensity ρ₁ ρ₂ * globalVelocity ρ₁ v₁ ρ₂ v₂ := by
  rw [globalDensity_def, globalVelocity_def]; field_simp [hρ]

/-- Total momentum flux identity: the sum of constituent momentum fluxes equals
$\rho v^2 + p + \Pi - \sigma$. -/
theorem momentumFlux_sum_eq {kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ}
    (_hm₁ : m₁ ≠ 0) (_hm₂ : m₂ ≠ 0) (hρ : ρ₁ + ρ₂ ≠ 0) :
    (ρ₁ * v₁ ^ 2 + speciesPressure kB m₁ ρ₁ T₁ + dynP₁) +
        (ρ₂ * v₂ ^ 2 + speciesPressure kB m₂ ρ₂ T₂ + dynP₂) =
      globalMomentumFlux kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ := by
  rw [globalMomentumFlux_def]; dsimp only
  rw [globalDensity_def, globalVelocity_def, globalPressure_def,
    globalDynPressure_def, globalShearStress_def]
  field_simp [hρ]; ring

/-- Twice the total global energy density equals the sum of the constituent energy densities
$\sum_\alpha (\rho_\alpha v_\alpha^2 + 2 \rho_\alpha \varepsilon_\alpha)$. -/
theorem energyDensity_sum_eq {kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ ρ₂ v₂ T₂ : ℝ}
    (_hm₁ : m₁ ≠ 0) (_hm₂ : m₂ ≠ 0) (_hγ₁ : γ₁ ≠ 1) (_hγ₂ : γ₂ ≠ 1) (hρ : ρ₁ + ρ₂ ≠ 0) :
    (ρ₁ * v₁ ^ 2 + 2 * (ρ₁ * speciesInternalEnergy kB m₁ γ₁ T₁)) +
        (ρ₂ * v₂ ^ 2 + 2 * (ρ₂ * speciesInternalEnergy kB m₂ γ₂ T₂)) =
      2 * globalTotalEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ ρ₂ v₂ T₂ := by
  rw [globalTotalEnergy_def]; dsimp only
  rw [globalDensity_def, globalVelocity_def, globalEnergy_def]; field_simp [hρ]; ring

/-- Sum of the constituent energy fluxes equals twice the global energy flux. -/
theorem energyFlux_sum_eq {kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ}
    (_hm₁ : m₁ ≠ 0) (_hm₂ : m₂ ≠ 0) (_hγ₁ : γ₁ ≠ 1) (_hγ₂ : γ₂ ≠ 1) (hρ : ρ₁ + ρ₂ ≠ 0) :
    (ρ₁ * v₁ ^ 2 + 2 * (ρ₁ * speciesInternalEnergy kB m₁ γ₁ T₁) +
          2 * speciesPressure kB m₁ ρ₁ T₁ + 2 * dynP₁) * v₁ +
        (ρ₂ * v₂ ^ 2 + 2 * (ρ₂ * speciesInternalEnergy kB m₂ γ₂ T₂) +
          2 * speciesPressure kB m₂ ρ₂ T₂ + 2 * dynP₂) * v₂ =
      2 * globalTotalEnergyFlux kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ := by
  rw [globalTotalEnergyFlux_def, globalTotalEnergy_def]; dsimp only
  rw [globalDensity_def, globalVelocity_def, globalEnergy_def,
    globalPressure_def, globalDynPressure_def, globalShearStress_def, globalHeatFlux_def]
  field_simp [hρ]; ring

/-- Sum of the constituent momentum-flux densities equals $\rho v^2 + 3(p + \Pi)$. -/
theorem momFluxDensity_sum_eq {kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ}
    (_hm₁ : m₁ ≠ 0) (_hm₂ : m₂ ≠ 0) (hρ : ρ₁ + ρ₂ ≠ 0) :
    (ρ₁ * v₁ ^ 2 + 3 * (speciesPressure kB m₁ ρ₁ T₁ + dynP₁)) +
        (ρ₂ * v₂ ^ 2 + 3 * (speciesPressure kB m₂ ρ₂ T₂ + dynP₂)) =
      globalMomFluxDensity kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ := by
  rw [globalMomFluxDensity_def]; dsimp only
  rw [globalDensity_def, globalVelocity_def, globalPressure_def, globalDynPressure_def]
  field_simp [hρ]; ring

/-- Sum of the constituent momentum-flux fluxes equals
$(\rho v^2 + 5(p + \Pi) - 2\sigma) v + 2 Q$. -/
theorem momFluxFlux_sum_eq {kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ}
    (_hm₁ : m₁ ≠ 0) (_hm₂ : m₂ ≠ 0) (hρ : ρ₁ + ρ₂ ≠ 0) :
    (ρ₁ * v₁ ^ 2 + 5 * (speciesPressure kB m₁ ρ₁ T₁ + dynP₁)) * v₁ +
        (ρ₂ * v₂ ^ 2 + 5 * (speciesPressure kB m₂ ρ₂ T₂ + dynP₂)) * v₂ =
      globalMomFluxTotalFlux kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ := by
  rw [globalMomFluxTotalFlux_def]; dsimp only
  rw [globalDensity_def, globalVelocity_def, globalPressure_def,
    globalDynPressure_def, globalShearStress_def, globalExtraFlux_def]
  field_simp [hρ]; ring

end PointwiseAlgebra

section DerivHelpers

/-- Pointwise partial differentiability of a field $f(t, x)$ in both variables $t$ and $x$. -/
def FieldDifferentiableAt (f : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ f s x) t ∧ DifferentiableAt ℝ (f t) x

/-- Characterization of `FieldDifferentiableAt`. -/
theorem fieldDifferentiableAt_iff (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    FieldDifferentiableAt f t x ↔
      DifferentiableAt ℝ (fun s ↦ f s x) t ∧ DifferentiableAt ℝ (f t) x := by rfl

private theorem eventually_pos_of_diffAt {f : ℝ → ℝ} {z : ℝ}
    (hf : DifferentiableAt ℝ f z) (hpos : 0 < f z) : ∀ᶠ w in nhds z, 0 < f w :=
  hf.continuousAt.eventually (lt_mem_nhds hpos)

private theorem eventually_sum_pos_t {ρ₁ ρ₂ : ℝ → ℝ → ℝ} {t x : ℝ} (hρ₁ : 0 < ρ₁ t x)
    (hρ₂ : 0 < ρ₂ t x) (hd₁ : DifferentiableAt ℝ (fun s ↦ ρ₁ s x) t)
    (hd₂ : DifferentiableAt ℝ (fun s ↦ ρ₂ s x) t) : ∀ᶠ s in nhds t, 0 < ρ₁ s x + ρ₂ s x :=
  (eventually_pos_of_diffAt hd₁ hρ₁).and (eventually_pos_of_diffAt hd₂ hρ₂) |>.mono
    fun _ hs ↦ add_pos hs.1 hs.2

private theorem eventually_sum_pos_x {ρ₁ ρ₂ : ℝ → ℝ → ℝ} {t x : ℝ} (hρ₁ : 0 < ρ₁ t x)
    (hρ₂ : 0 < ρ₂ t x) (hd₁ : DifferentiableAt ℝ (ρ₁ t) x) (hd₂ : DifferentiableAt ℝ (ρ₂ t) x) :
    ∀ᶠ y in nhds x, 0 < ρ₁ t y + ρ₂ t y :=
  (eventually_pos_of_diffAt hd₁ hρ₁).and (eventually_pos_of_diffAt hd₂ hρ₂) |>.mono
    fun _ hy ↦ add_pos hy.1 hy.2

private theorem hasDerivAt_add_ev {a₁ a₂ g : ℝ → ℝ} {z : ℝ} (h₁ : DifferentiableAt ℝ a₁ z)
    (h₂ : DifferentiableAt ℝ a₂ z) (heq : g =ᶠ[nhds z] fun w ↦ a₁ w + a₂ w) :
    HasDerivAt g (deriv a₁ z + deriv a₂ z) z :=
  (h₁.hasDerivAt.add h₂.hasDerivAt).congr_of_eventuallyEq heq

private theorem hasDerivAt_half_add_ev {a₁ a₂ g : ℝ → ℝ} {z : ℝ} (h₁ : DifferentiableAt ℝ a₁ z)
    (h₂ : DifferentiableAt ℝ a₂ z) (heq : g =ᶠ[nhds z] fun w ↦ (1 / 2 : ℝ) * (a₁ w + a₂ w)) :
    HasDerivAt g ((1 / 2 : ℝ) * (deriv a₁ z + deriv a₂ z)) z :=
  ((h₁.hasDerivAt.add h₂.hasDerivAt).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq heq

private theorem species_pressure_diffAt {kB m : ℝ} {fρ fT : ℝ → ℝ} {z : ℝ}
    (hρ : DifferentiableAt ℝ fρ z) (hT : DifferentiableAt ℝ fT z) :
    DifferentiableAt ℝ (fun w ↦ speciesPressure kB m (fρ w) (fT w)) z := by
  have hfn : (fun w ↦ speciesPressure kB m (fρ w) (fT w)) = fun w ↦ kB / m * fρ w * fT w := by
    ext w; rw [speciesPressure_def]
  rw [hfn]; exact ((hρ.hasDerivAt.const_mul (kB / m)).mul hT.hasDerivAt).differentiableAt

private theorem species_energy_diffAt {kB m γ : ℝ} {fρ fT : ℝ → ℝ} {z : ℝ}
    (hρ : DifferentiableAt ℝ fρ z) (hT : DifferentiableAt ℝ fT z) :
    DifferentiableAt ℝ (fun w ↦ fρ w * speciesInternalEnergy kB m γ (fT w)) z := by
  have hfn : (fun w ↦ fρ w * speciesInternalEnergy kB m γ (fT w)) =
      fun w ↦ fρ w * (kB / (m * (γ - 1)) * fT w) := by ext w; rw [speciesInternalEnergy_def]
  rw [hfn]
  exact (hρ.hasDerivAt.mul (hT.hasDerivAt.const_mul (kB / (m * (γ - 1))))).differentiableAt

private theorem species_momFlux_diffAt {kB m : ℝ} {fρ fv fT fdynP : ℝ → ℝ} {z : ℝ}
    (hρ : DifferentiableAt ℝ fρ z) (hv : DifferentiableAt ℝ fv z)
    (hT : DifferentiableAt ℝ fT z) (hdynP : DifferentiableAt ℝ fdynP z) :
    DifferentiableAt ℝ
      (fun w ↦ fρ w * fv w ^ 2 + speciesPressure kB m (fρ w) (fT w) + fdynP w) z :=
  (((hρ.hasDerivAt.mul (hv.hasDerivAt.pow 2)).add
    (species_pressure_diffAt (kB := kB) (m := m) hρ hT).hasDerivAt).add
    hdynP.hasDerivAt).differentiableAt

private theorem species_energyDensity_diffAt {kB m γ : ℝ} {fρ fv fT : ℝ → ℝ} {z : ℝ}
    (hρ : DifferentiableAt ℝ fρ z) (hv : DifferentiableAt ℝ fv z)
    (hT : DifferentiableAt ℝ fT z) :
    DifferentiableAt ℝ
      (fun w ↦ fρ w * fv w ^ 2 + 2 * (fρ w * speciesInternalEnergy kB m γ (fT w))) z :=
  ((hρ.hasDerivAt.mul (hv.hasDerivAt.pow 2)).add
    ((species_energy_diffAt (kB := kB) (m := m) (γ := γ) hρ hT).hasDerivAt.const_mul
      2)).differentiableAt

private theorem species_energyFlux_diffAt {kB m γ : ℝ} {fρ fv fT fdynP : ℝ → ℝ} {z : ℝ}
    (hρ : DifferentiableAt ℝ fρ z) (hv : DifferentiableAt ℝ fv z)
    (hT : DifferentiableAt ℝ fT z) (hdynP : DifferentiableAt ℝ fdynP z) :
    DifferentiableAt ℝ
      (fun w ↦ (fρ w * fv w ^ 2 + 2 * (fρ w * speciesInternalEnergy kB m γ (fT w)) +
        2 * speciesPressure kB m (fρ w) (fT w) + 2 * fdynP w) * fv w) z :=
  ((((species_energyDensity_diffAt (kB := kB) (m := m) (γ := γ) hρ hv hT).hasDerivAt.add
    ((species_pressure_diffAt (kB := kB) (m := m) hρ hT).hasDerivAt.const_mul 2)).add
    (hdynP.hasDerivAt.const_mul 2)).mul hv.hasDerivAt).differentiableAt

private theorem species_momFluxDensity_diffAt {kB m : ℝ} {fρ fv fT fdynP : ℝ → ℝ} {z : ℝ}
    (hρ : DifferentiableAt ℝ fρ z) (hv : DifferentiableAt ℝ fv z)
    (hT : DifferentiableAt ℝ fT z) (hdynP : DifferentiableAt ℝ fdynP z) :
    DifferentiableAt ℝ
      (fun w ↦ fρ w * fv w ^ 2 + 3 * (speciesPressure kB m (fρ w) (fT w) + fdynP w)) z :=
  ((hρ.hasDerivAt.mul (hv.hasDerivAt.pow 2)).add
    (((species_pressure_diffAt (kB := kB) (m := m) hρ hT).hasDerivAt.add
      hdynP.hasDerivAt).const_mul 3)).differentiableAt

private theorem species_momFluxFlux_diffAt {kB m : ℝ} {fρ fv fT fdynP : ℝ → ℝ} {z : ℝ}
    (hρ : DifferentiableAt ℝ fρ z) (hv : DifferentiableAt ℝ fv z)
    (hT : DifferentiableAt ℝ fT z) (hdynP : DifferentiableAt ℝ fdynP z) :
    DifferentiableAt ℝ
      (fun w ↦ (fρ w * fv w ^ 2 + 5 * (speciesPressure kB m (fρ w) (fT w) + fdynP w)) * fv w) z :=
  (((hρ.hasDerivAt.mul (hv.hasDerivAt.pow 2)).add
    (((species_pressure_diffAt (kB := kB) (m := m) hρ hT).hasDerivAt.add
      hdynP.hasDerivAt).const_mul 5)).mul hv.hasDerivAt).differentiableAt

/-- Pointwise `HasDerivAt` and `deriv` identities for the global mass conservation law. -/
theorem hasDerivAt_globalMass {ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hρ₁ : 0 < ρ₁ t x) (hρ₂ : 0 < ρ₂ t x)
    (hdρ₁ : FieldDifferentiableAt ρ₁ t x) (hdv₁ : FieldDifferentiableAt v₁ t x)
    (hdρ₂ : FieldDifferentiableAt ρ₂ t x) (hdv₂ : FieldDifferentiableAt v₂ t x) :
    HasDerivAt (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x))
      (deriv (fun s ↦ ρ₁ s x) t + deriv (fun s ↦ ρ₂ s x) t) t ∧
    HasDerivAt (fun y ↦ globalDensity (ρ₁ t y) (ρ₂ t y) *
        globalVelocity (ρ₁ t y) (v₁ t y) (ρ₂ t y) (v₂ t y))
      (deriv (fun y ↦ ρ₁ t y * v₁ t y) x + deriv (fun y ↦ ρ₂ t y * v₂ t y) x) x := by
  have hx_pos := eventually_sum_pos_x hρ₁ hρ₂ hdρ₁.2 hdρ₂.2
  refine ⟨hasDerivAt_add_ev hdρ₁.1 hdρ₂.1
      (Filter.Eventually.of_forall fun s ↦ globalDensity_def (ρ₁ s x) (ρ₂ s x)), ?_⟩
  exact hasDerivAt_add_ev (hdρ₁.2.hasDerivAt.mul hdv₁.2.hasDerivAt).differentiableAt
    (hdρ₂.2.hasDerivAt.mul hdv₂.2.hasDerivAt).differentiableAt
    (hx_pos.mono fun y hy ↦ (momentum_sum_eq hy.ne').symm)

/-- Pointwise `HasDerivAt` and `deriv` identities for the global momentum conservation law. -/
theorem hasDerivAt_globalMomentum {kB m₁ m₂ : ℝ} {ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ → ℝ → ℝ}
    {t x : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hρ₁ : 0 < ρ₁ t x) (hρ₂ : 0 < ρ₂ t x)
    (hdρ₁ : FieldDifferentiableAt ρ₁ t x) (hdv₁ : FieldDifferentiableAt v₁ t x)
    (hdT₁ : FieldDifferentiableAt T₁ t x) (hddynP₁ : FieldDifferentiableAt dynP₁ t x)
    (hdρ₂ : FieldDifferentiableAt ρ₂ t x) (hdv₂ : FieldDifferentiableAt v₂ t x)
    (hdT₂ : FieldDifferentiableAt T₂ t x) (hddynP₂ : FieldDifferentiableAt dynP₂ t x) :
    HasDerivAt (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x) *
        globalVelocity (ρ₁ s x) (v₁ s x) (ρ₂ s x) (v₂ s x))
      (deriv (fun s ↦ ρ₁ s x * v₁ s x) t + deriv (fun s ↦ ρ₂ s x * v₂ s x) t) t ∧
    HasDerivAt (fun y ↦ globalMomentumFlux kB m₁ m₂
        (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y))
      (deriv (fun y ↦ ρ₁ t y * v₁ t y ^ 2 +
          speciesPressure kB m₁ (ρ₁ t y) (T₁ t y) + dynP₁ t y) x +
        deriv (fun y ↦ ρ₂ t y * v₂ t y ^ 2 +
          speciesPressure kB m₂ (ρ₂ t y) (T₂ t y) + dynP₂ t y) x) x := by
  have ht_pos := eventually_sum_pos_t hρ₁ hρ₂ hdρ₁.1 hdρ₂.1
  have hx_pos := eventually_sum_pos_x hρ₁ hρ₂ hdρ₁.2 hdρ₂.2
  refine ⟨hasDerivAt_add_ev (hdρ₁.1.hasDerivAt.mul hdv₁.1.hasDerivAt).differentiableAt
      (hdρ₂.1.hasDerivAt.mul hdv₂.1.hasDerivAt).differentiableAt
      (ht_pos.mono fun s hs ↦ (momentum_sum_eq hs.ne').symm), ?_⟩
  exact hasDerivAt_add_ev
    (species_momFlux_diffAt (kB := kB) (m := m₁) hdρ₁.2 hdv₁.2 hdT₁.2 hddynP₁.2)
    (species_momFlux_diffAt (kB := kB) (m := m₂) hdρ₂.2 hdv₂.2 hdT₂.2 hddynP₂.2)
    (hx_pos.mono fun y hy ↦ (momentumFlux_sum_eq hm₁.ne' hm₂.ne' hy.ne').symm)

/-- Pointwise `HasDerivAt` and `deriv` identities for the global energy conservation law. -/
theorem hasDerivAt_globalEnergy {kB m₁ m₂ γ₁ γ₂ : ℝ}
    {ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hρ₁ : 0 < ρ₁ t x) (hρ₂ : 0 < ρ₂ t x)
    (hdρ₁ : FieldDifferentiableAt ρ₁ t x) (hdv₁ : FieldDifferentiableAt v₁ t x)
    (hdT₁ : FieldDifferentiableAt T₁ t x) (hddynP₁ : FieldDifferentiableAt dynP₁ t x)
    (hdρ₂ : FieldDifferentiableAt ρ₂ t x) (hdv₂ : FieldDifferentiableAt v₂ t x)
    (hdT₂ : FieldDifferentiableAt T₂ t x) (hddynP₂ : FieldDifferentiableAt dynP₂ t x) :
    HasDerivAt (fun s ↦ globalTotalEnergy kB m₁ m₂ γ₁ γ₂
        (ρ₁ s x) (v₁ s x) (T₁ s x) (ρ₂ s x) (v₂ s x) (T₂ s x))
      ((1 / 2 : ℝ) *
        (deriv (fun s ↦ ρ₁ s x * v₁ s x ^ 2 +
            2 * (ρ₁ s x * speciesInternalEnergy kB m₁ γ₁ (T₁ s x))) t +
          deriv (fun s ↦ ρ₂ s x * v₂ s x ^ 2 +
            2 * (ρ₂ s x * speciesInternalEnergy kB m₂ γ₂ (T₂ s x))) t)) t ∧
    HasDerivAt (fun y ↦ globalTotalEnergyFlux kB m₁ m₂ γ₁ γ₂
        (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y))
      ((1 / 2 : ℝ) *
        (deriv (fun y ↦ (ρ₁ t y * v₁ t y ^ 2 +
            2 * (ρ₁ t y * speciesInternalEnergy kB m₁ γ₁ (T₁ t y)) +
            2 * speciesPressure kB m₁ (ρ₁ t y) (T₁ t y) + 2 * dynP₁ t y) * v₁ t y) x +
          deriv (fun y ↦ (ρ₂ t y * v₂ t y ^ 2 +
            2 * (ρ₂ t y * speciesInternalEnergy kB m₂ γ₂ (T₂ t y)) +
            2 * speciesPressure kB m₂ (ρ₂ t y) (T₂ t y) + 2 * dynP₂ t y) * v₂ t y) x)) x := by
  have ht_pos := eventually_sum_pos_t hρ₁ hρ₂ hdρ₁.1 hdρ₂.1
  have hx_pos := eventually_sum_pos_x hρ₁ hρ₂ hdρ₁.2 hdρ₂.2
  refine ⟨?_, ?_⟩
  · refine hasDerivAt_half_add_ev
      (species_energyDensity_diffAt (kB := kB) (m := m₁) (γ := γ₁) hdρ₁.1 hdv₁.1 hdT₁.1)
      (species_energyDensity_diffAt (kB := kB) (m := m₂) (γ := γ₂) hdρ₂.1 hdv₂.1 hdT₂.1)
      (ht_pos.mono fun s hs ↦ ?_)
    dsimp only; linarith [energyDensity_sum_eq (kB := kB) (v₁ := v₁ s x) (T₁ := T₁ s x)
      (v₂ := v₂ s x) (T₂ := T₂ s x) hm₁.ne' hm₂.ne' hγ₁.ne' hγ₂.ne' hs.ne']
  · refine hasDerivAt_half_add_ev
      (species_energyFlux_diffAt (kB := kB) (m := m₁) (γ := γ₁)
        hdρ₁.2 hdv₁.2 hdT₁.2 hddynP₁.2)
      (species_energyFlux_diffAt (kB := kB) (m := m₂) (γ := γ₂)
        hdρ₂.2 hdv₂.2 hdT₂.2 hddynP₂.2) (hx_pos.mono fun y hy ↦ ?_)
    dsimp only; linarith [energyFlux_sum_eq (kB := kB) (v₁ := v₁ t y) (T₁ := T₁ t y)
      (dynP₁ := dynP₁ t y) (v₂ := v₂ t y) (T₂ := T₂ t y) (dynP₂ := dynP₂ t y)
      hm₁.ne' hm₂.ne' hγ₁.ne' hγ₂.ne' hy.ne']

/-- Pointwise `HasDerivAt` and `deriv` identities for the global momentum-flux balance law. -/
theorem hasDerivAt_globalMomFlux {kB m₁ m₂ : ℝ} {ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ → ℝ → ℝ}
    {t x : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hρ₁ : 0 < ρ₁ t x) (hρ₂ : 0 < ρ₂ t x)
    (hdρ₁ : FieldDifferentiableAt ρ₁ t x) (hdv₁ : FieldDifferentiableAt v₁ t x)
    (hdT₁ : FieldDifferentiableAt T₁ t x) (hddynP₁ : FieldDifferentiableAt dynP₁ t x)
    (hdρ₂ : FieldDifferentiableAt ρ₂ t x) (hdv₂ : FieldDifferentiableAt v₂ t x)
    (hdT₂ : FieldDifferentiableAt T₂ t x) (hddynP₂ : FieldDifferentiableAt dynP₂ t x) :
    HasDerivAt (fun s ↦ globalMomFluxDensity kB m₁ m₂
        (ρ₁ s x) (v₁ s x) (T₁ s x) (dynP₁ s x) (ρ₂ s x) (v₂ s x) (T₂ s x) (dynP₂ s x))
      (deriv (fun s ↦ ρ₁ s x * v₁ s x ^ 2 +
          3 * (speciesPressure kB m₁ (ρ₁ s x) (T₁ s x) + dynP₁ s x)) t +
        deriv (fun s ↦ ρ₂ s x * v₂ s x ^ 2 +
          3 * (speciesPressure kB m₂ (ρ₂ s x) (T₂ s x) + dynP₂ s x)) t) t ∧
    HasDerivAt (fun y ↦ globalMomFluxTotalFlux kB m₁ m₂
        (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y))
      (deriv (fun y ↦ (ρ₁ t y * v₁ t y ^ 2 +
          5 * (speciesPressure kB m₁ (ρ₁ t y) (T₁ t y) + dynP₁ t y)) * v₁ t y) x +
        deriv (fun y ↦ (ρ₂ t y * v₂ t y ^ 2 +
          5 * (speciesPressure kB m₂ (ρ₂ t y) (T₂ t y) + dynP₂ t y)) * v₂ t y) x) x := by
  have ht_pos := eventually_sum_pos_t hρ₁ hρ₂ hdρ₁.1 hdρ₂.1
  have hx_pos := eventually_sum_pos_x hρ₁ hρ₂ hdρ₁.2 hdρ₂.2
  refine ⟨hasDerivAt_add_ev
      (species_momFluxDensity_diffAt (kB := kB) (m := m₁) hdρ₁.1 hdv₁.1 hdT₁.1 hddynP₁.1)
      (species_momFluxDensity_diffAt (kB := kB) (m := m₂) hdρ₂.1 hdv₂.1 hdT₂.1 hddynP₂.1)
      (ht_pos.mono fun s hs ↦ (momFluxDensity_sum_eq hm₁.ne' hm₂.ne' hs.ne').symm),
    hasDerivAt_add_ev
      (species_momFluxFlux_diffAt (kB := kB) (m := m₁) hdρ₁.2 hdv₁.2 hdT₁.2 hddynP₁.2)
      (species_momFluxFlux_diffAt (kB := kB) (m := m₂) hdρ₂.2 hdv₂.2 hdT₂.2 hddynP₂.2)
      (hx_pos.mono fun y hy ↦ (momFluxFlux_sum_eq hm₁.ne' hm₂.ne' hy.ne').symm)⟩

end DerivHelpers

section FieldEquations

/-- Species-1 momentum interchange source term $\hat{m}_1$ evaluated at $(t, x)$. -/
def ret6ProdMomentum (kB m₁ m₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  let v := globalVelocity (ρ₁ t x) (v₁ t x) (ρ₂ t x) (v₂ t x)
  prodMomentum (ψ₁₁ t x) (prodLambda (v₁ t x - v) (v₂ t x - v) (T₁ t x) (T₂ t x)
    (speciesPressure kB m₁ (ρ₁ t x) (T₁ t x))
    (speciesPressure kB m₂ (ρ₂ t x) (T₂ t x)) (dynP₁ t x) (dynP₂ t x))

/-- Defining equation of `ret6ProdMomentum`. -/
theorem ret6ProdMomentum_def (kB m₁ m₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) :
    ret6ProdMomentum kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ t x =
      let v := globalVelocity (ρ₁ t x) (v₁ t x) (ρ₂ t x) (v₂ t x)
      prodMomentum (ψ₁₁ t x) (prodLambda (v₁ t x - v) (v₂ t x - v) (T₁ t x) (T₂ t x)
        (speciesPressure kB m₁ (ρ₁ t x) (T₁ t x))
        (speciesPressure kB m₂ (ρ₂ t x) (T₂ t x)) (dynP₁ t x) (dynP₂ t x)) := by rfl

/-- Species-1 energy interchange source term $\hat{e}_1$ evaluated at $(t, x)$. -/
def ret6ProdEnergy (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  let p₁ := speciesPressure kB m₁ (ρ₁ t x) (T₁ t x)
  let p₂ := speciesPressure kB m₂ (ρ₂ t x) (T₂ t x)
  prodEnergy (θ₁₁ t x) (κ₁₁ t x) (prodEta (T₁ t x) (T₂ t x) p₁ p₂ (dynP₁ t x) (dynP₂ t x))
    (prodZeta γ₁ γ₂ (T₁ t x) (T₂ t x) p₁ p₂ (dynP₁ t x) (dynP₂ t x))

/-- Defining equation of `ret6ProdEnergy`. -/
theorem ret6ProdEnergy_def (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) :
    ret6ProdEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ t x =
      let p₁ := speciesPressure kB m₁ (ρ₁ t x) (T₁ t x)
      let p₂ := speciesPressure kB m₂ (ρ₂ t x) (T₂ t x)
      prodEnergy (θ₁₁ t x) (κ₁₁ t x) (prodEta (T₁ t x) (T₂ t x) p₁ p₂ (dynP₁ t x) (dynP₂ t x))
        (prodZeta γ₁ γ₂ (T₁ t x) (T₂ t x) p₁ p₂ (dynP₁ t x) (dynP₂ t x)) := by rfl

/-- Species-1 momentum-flux interchange source term $\hat{\omega}_1$ evaluated at $(t, x)$. -/
def ret6ProdMomFlux (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  let p₁ := speciesPressure kB m₁ (ρ₁ t x) (T₁ t x)
  let p₂ := speciesPressure kB m₂ (ρ₂ t x) (T₂ t x)
  prodMomFlux (κ₁₁ t x) (φ₁₁ t x) (prodEta (T₁ t x) (T₂ t x) p₁ p₂ (dynP₁ t x) (dynP₂ t x))
    (prodZeta γ₁ γ₂ (T₁ t x) (T₂ t x) p₁ p₂ (dynP₁ t x) (dynP₂ t x))

/-- Defining equation of `ret6ProdMomFlux`. -/
theorem ret6ProdMomFlux_def (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) :
    ret6ProdMomFlux kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ κ₁₁ φ₁₁ t x =
      let p₁ := speciesPressure kB m₁ (ρ₁ t x) (T₁ t x)
      let p₂ := speciesPressure kB m₂ (ρ₂ t x) (T₂ t x)
      prodMomFlux (κ₁₁ t x) (φ₁₁ t x) (prodEta (T₁ t x) (T₂ t x) p₁ p₂ (dynP₁ t x) (dynP₂ t x))
        (prodZeta γ₁ γ₂ (T₁ t x) (T₂ t x) p₁ p₂ (dynP₁ t x) (dynP₂ t x)) := by rfl

/-- Single-constituent mass conservation PDE at $(t, x)$. -/
def speciesMassEq (ρ v : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * v t y) x = 0

/-- Characterization of `speciesMassEq`. -/
theorem speciesMassEq_iff (ρ v : ℝ → ℝ → ℝ) (t x : ℝ) :
    speciesMassEq ρ v t x ↔
      deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * v t y) x = 0 := by rfl

/-- Single-constituent momentum balance PDE at $(t, x)$ with source `rhs`. -/
def speciesMomEq (kB m : ℝ) (ρ v T dynP : ℝ → ℝ → ℝ) (t x rhs : ℝ) : Prop :=
  deriv (fun s ↦ ρ s x * v s x) t +
    deriv (fun y ↦ ρ t y * v t y ^ 2 + speciesPressure kB m (ρ t y) (T t y) + dynP t y) x = rhs

/-- Characterization of `speciesMomEq`. -/
theorem speciesMomEq_iff (kB m : ℝ) (ρ v T dynP : ℝ → ℝ → ℝ) (t x rhs : ℝ) :
    speciesMomEq kB m ρ v T dynP t x rhs ↔ deriv (fun s ↦ ρ s x * v s x) t +
      deriv (fun y ↦ ρ t y * v t y ^ 2 +
        speciesPressure kB m (ρ t y) (T t y) + dynP t y) x = rhs := by rfl

/-- Single-constituent energy balance PDE at $(t, x)$ with source `rhs`. -/
def speciesEnergyEq (kB m γ : ℝ) (ρ v T dynP : ℝ → ℝ → ℝ) (t x rhs : ℝ) : Prop :=
  deriv (fun s ↦ ρ s x * v s x ^ 2 + 2 * (ρ s x * speciesInternalEnergy kB m γ (T s x))) t +
    deriv (fun y ↦ (ρ t y * v t y ^ 2 + 2 * (ρ t y * speciesInternalEnergy kB m γ (T t y)) +
      2 * speciesPressure kB m (ρ t y) (T t y) + 2 * dynP t y) * v t y) x = rhs

/-- Characterization of `speciesEnergyEq`. -/
theorem speciesEnergyEq_iff (kB m γ : ℝ) (ρ v T dynP : ℝ → ℝ → ℝ) (t x rhs : ℝ) :
    speciesEnergyEq kB m γ ρ v T dynP t x rhs ↔
      deriv (fun s ↦ ρ s x * v s x ^ 2 + 2 * (ρ s x * speciesInternalEnergy kB m γ (T s x))) t +
        deriv (fun y ↦ (ρ t y * v t y ^ 2 + 2 * (ρ t y * speciesInternalEnergy kB m γ (T t y)) +
          2 * speciesPressure kB m (ρ t y) (T t y) + 2 * dynP t y) * v t y) x = rhs := by rfl

/-- Single-constituent momentum-flux balance PDE at $(t, x)$ with source `rhs`. -/
def speciesMomFluxEq (kB m : ℝ) (ρ v T dynP : ℝ → ℝ → ℝ) (t x rhs : ℝ) : Prop :=
  deriv (fun s ↦ ρ s x * v s x ^ 2 + 3 * (speciesPressure kB m (ρ s x) (T s x) + dynP s x)) t +
    deriv (fun y ↦ (ρ t y * v t y ^ 2 +
      5 * (speciesPressure kB m (ρ t y) (T t y) + dynP t y)) * v t y) x = rhs

/-- Characterization of `speciesMomFluxEq`. -/
theorem speciesMomFluxEq_iff (kB m : ℝ) (ρ v T dynP : ℝ → ℝ → ℝ) (t x rhs : ℝ) :
    speciesMomFluxEq kB m ρ v T dynP t x rhs ↔
      deriv (fun s ↦ ρ s x * v s x ^ 2 +
          3 * (speciesPressure kB m (ρ s x) (T s x) + dynP s x)) t +
        deriv (fun y ↦ (ρ t y * v t y ^ 2 +
          5 * (speciesPressure kB m (ρ t y) (T t y) + dynP t y)) * v t y) x = rhs := by rfl

/-- Global mixture mass conservation PDE $\partial_t \rho + \partial_x (\rho v) = 0$. -/
def globalMassEq (ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x)) t +
    deriv (fun y ↦ globalDensity (ρ₁ t y) (ρ₂ t y) *
      globalVelocity (ρ₁ t y) (v₁ t y) (ρ₂ t y) (v₂ t y)) x = 0

/-- Characterization of `globalMassEq`. -/
theorem globalMassEq_iff (ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ → ℝ) (t x : ℝ) :
    globalMassEq ρ₁ v₁ ρ₂ v₂ t x ↔ deriv (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x)) t +
      deriv (fun y ↦ globalDensity (ρ₁ t y) (ρ₂ t y) *
        globalVelocity (ρ₁ t y) (v₁ t y) (ρ₂ t y) (v₂ t y)) x = 0 := by rfl

/-- Global mixture momentum conservation PDE. -/
def globalMomentumEq (kB m₁ m₂ : ℝ) (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ → ℝ → ℝ)
    (t x : ℝ) : Prop :=
  deriv (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x) *
      globalVelocity (ρ₁ s x) (v₁ s x) (ρ₂ s x) (v₂ s x)) t +
    deriv (fun y ↦ globalMomentumFlux kB m₁ m₂
      (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y)) x = 0

/-- Characterization of `globalMomentumEq`. -/
theorem globalMomentumEq_iff (kB m₁ m₂ : ℝ) (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ → ℝ → ℝ)
    (t x : ℝ) :
    globalMomentumEq kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ t x ↔
      deriv (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x) *
          globalVelocity (ρ₁ s x) (v₁ s x) (ρ₂ s x) (v₂ s x)) t +
        deriv (fun y ↦ globalMomentumFlux kB m₁ m₂ (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y)
          (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y)) x = 0 := by rfl

/-- Global mixture energy conservation PDE. -/
def globalEnergyEq (kB m₁ m₂ γ₁ γ₂ : ℝ) (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ → ℝ → ℝ)
    (t x : ℝ) : Prop :=
  deriv (fun s ↦ globalTotalEnergy kB m₁ m₂ γ₁ γ₂
      (ρ₁ s x) (v₁ s x) (T₁ s x) (ρ₂ s x) (v₂ s x) (T₂ s x)) t +
    deriv (fun y ↦ globalTotalEnergyFlux kB m₁ m₂ γ₁ γ₂
      (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y)) x = 0

/-- Characterization of `globalEnergyEq`. -/
theorem globalEnergyEq_iff (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ → ℝ → ℝ) (t x : ℝ) :
    globalEnergyEq kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ t x ↔
      deriv (fun s ↦ globalTotalEnergy kB m₁ m₂ γ₁ γ₂
          (ρ₁ s x) (v₁ s x) (T₁ s x) (ρ₂ s x) (v₂ s x) (T₂ s x)) t +
        deriv (fun y ↦ globalTotalEnergyFlux kB m₁ m₂ γ₁ γ₂ (ρ₁ t y) (v₁ t y) (T₁ t y)
          (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y)) x = 0 := by rfl

/-- Global mixture momentum-flux balance PDE. -/
def globalMomFluxEq (kB m₁ m₂ : ℝ) (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ : ℝ → ℝ → ℝ)
    (t x : ℝ) : Prop :=
  deriv (fun s ↦ globalMomFluxDensity kB m₁ m₂
      (ρ₁ s x) (v₁ s x) (T₁ s x) (dynP₁ s x) (ρ₂ s x) (v₂ s x) (T₂ s x) (dynP₂ s x)) t +
    deriv (fun y ↦ globalMomFluxTotalFlux kB m₁ m₂
      (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y)) x =
    -3 * (dynP₁ t x / τ₁ t x + dynP₂ t x / τ₂ t x)

/-- Characterization of `globalMomFluxEq`. -/
theorem globalMomFluxEq_iff (kB m₁ m₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ : ℝ → ℝ → ℝ) (t x : ℝ) :
    globalMomFluxEq kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ t x ↔
      deriv (fun s ↦ globalMomFluxDensity kB m₁ m₂
          (ρ₁ s x) (v₁ s x) (T₁ s x) (dynP₁ s x) (ρ₂ s x) (v₂ s x) (T₂ s x) (dynP₂ s x)) t +
        deriv (fun y ↦ globalMomFluxTotalFlux kB m₁ m₂ (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y)
          (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y)) x =
        -3 * (dynP₁ t x / τ₁ t x + dynP₂ t x / τ₂ t x) := by rfl

/-- Pointwise solution predicate for the constituent 8-equation RET$_6$ mixture system at
$(t, x)$, including positivity and partial differentiability requirements. -/
def IsRet6ConstituentSolution (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  let v := globalVelocity (ρ₁ t x) (v₁ t x) (ρ₂ t x) (v₂ t x)
  let mHat := ret6ProdMomentum kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ t x
  let eHat := ret6ProdEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ t x
  let ωHat := ret6ProdMomFlux kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ κ₁₁ φ₁₁ t x
  (0 < kB ∧ 0 < m₁ ∧ 0 < m₂ ∧ 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
    0 < ρ₁ t x ∧ 0 < ρ₂ t x ∧ 0 < T₁ t x ∧ 0 < T₂ t x ∧ 0 < τ₁ t x ∧ 0 < τ₂ t x) ∧
  (FieldDifferentiableAt ρ₁ t x ∧ FieldDifferentiableAt v₁ t x ∧
    FieldDifferentiableAt T₁ t x ∧ FieldDifferentiableAt dynP₁ t x ∧
    FieldDifferentiableAt ρ₂ t x ∧ FieldDifferentiableAt v₂ t x ∧
    FieldDifferentiableAt T₂ t x ∧ FieldDifferentiableAt dynP₂ t x) ∧
  speciesMassEq ρ₁ v₁ t x ∧ speciesMomEq kB m₁ ρ₁ v₁ T₁ dynP₁ t x mHat ∧
  speciesEnergyEq kB m₁ γ₁ ρ₁ v₁ T₁ dynP₁ t x (2 * (eHat + mHat * v)) ∧
  speciesMomFluxEq kB m₁ ρ₁ v₁ T₁ dynP₁ t x (-3 * dynP₁ t x / τ₁ t x + 2 * (ωHat + mHat * v)) ∧
  speciesMassEq ρ₂ v₂ t x ∧ speciesMomEq kB m₂ ρ₂ v₂ T₂ dynP₂ t x (-mHat) ∧
  speciesEnergyEq kB m₂ γ₂ ρ₂ v₂ T₂ dynP₂ t x (-2 * (eHat + mHat * v)) ∧
  speciesMomFluxEq kB m₂ ρ₂ v₂ T₂ dynP₂ t x (-3 * dynP₂ t x / τ₂ t x - 2 * (ωHat + mHat * v))

/-- Characterization of `IsRet6ConstituentSolution`. -/
theorem isRet6ConstituentSolution_iff (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsRet6ConstituentSolution kB m₁ m₂ γ₁ γ₂
        ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ t x ↔
      let v := globalVelocity (ρ₁ t x) (v₁ t x) (ρ₂ t x) (v₂ t x)
      let mHat := ret6ProdMomentum kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ t x
      let eHat := ret6ProdEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ t x
      let ωHat := ret6ProdMomFlux kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ κ₁₁ φ₁₁ t x
      (0 < kB ∧ 0 < m₁ ∧ 0 < m₂ ∧ 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
        0 < ρ₁ t x ∧ 0 < ρ₂ t x ∧ 0 < T₁ t x ∧ 0 < T₂ t x ∧ 0 < τ₁ t x ∧ 0 < τ₂ t x) ∧
      (FieldDifferentiableAt ρ₁ t x ∧ FieldDifferentiableAt v₁ t x ∧
        FieldDifferentiableAt T₁ t x ∧ FieldDifferentiableAt dynP₁ t x ∧
        FieldDifferentiableAt ρ₂ t x ∧ FieldDifferentiableAt v₂ t x ∧
        FieldDifferentiableAt T₂ t x ∧ FieldDifferentiableAt dynP₂ t x) ∧
      speciesMassEq ρ₁ v₁ t x ∧ speciesMomEq kB m₁ ρ₁ v₁ T₁ dynP₁ t x mHat ∧
      speciesEnergyEq kB m₁ γ₁ ρ₁ v₁ T₁ dynP₁ t x (2 * (eHat + mHat * v)) ∧
      speciesMomFluxEq kB m₁ ρ₁ v₁ T₁ dynP₁ t x
        (-3 * dynP₁ t x / τ₁ t x + 2 * (ωHat + mHat * v)) ∧
      speciesMassEq ρ₂ v₂ t x ∧ speciesMomEq kB m₂ ρ₂ v₂ T₂ dynP₂ t x (-mHat) ∧
      speciesEnergyEq kB m₂ γ₂ ρ₂ v₂ T₂ dynP₂ t x (-2 * (eHat + mHat * v)) ∧
      speciesMomFluxEq kB m₂ ρ₂ v₂ T₂ dynP₂ t x
        (-3 * dynP₂ t x / τ₂ t x - 2 * (ωHat + mHat * v)) := by rfl

/-- Pointwise solution predicate for the repaired global 8-equation RET$_6$ system at $(t, x)$,
with the species-1 energy flux repaired from $\rho v_1^2$ to $\rho_1 v_1^2$. -/
def IsRet6GlobalSolution (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  let v := globalVelocity (ρ₁ t x) (v₁ t x) (ρ₂ t x) (v₂ t x)
  let mHat := ret6ProdMomentum kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ t x
  let eHat := ret6ProdEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ t x
  let ωHat := ret6ProdMomFlux kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ κ₁₁ φ₁₁ t x
  (0 < kB ∧ 0 < m₁ ∧ 0 < m₂ ∧ 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
    0 < ρ₁ t x ∧ 0 < ρ₂ t x ∧ 0 < T₁ t x ∧ 0 < T₂ t x ∧ 0 < τ₁ t x ∧ 0 < τ₂ t x) ∧
  (FieldDifferentiableAt ρ₁ t x ∧ FieldDifferentiableAt v₁ t x ∧
    FieldDifferentiableAt T₁ t x ∧ FieldDifferentiableAt dynP₁ t x ∧
    FieldDifferentiableAt ρ₂ t x ∧ FieldDifferentiableAt v₂ t x ∧
    FieldDifferentiableAt T₂ t x ∧ FieldDifferentiableAt dynP₂ t x) ∧
  globalMassEq ρ₁ v₁ ρ₂ v₂ t x ∧
  globalMomentumEq kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ t x ∧
  globalEnergyEq kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ t x ∧
  globalMomFluxEq kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ t x ∧
  speciesMassEq ρ₁ v₁ t x ∧ speciesMomEq kB m₁ ρ₁ v₁ T₁ dynP₁ t x mHat ∧
  speciesEnergyEq kB m₁ γ₁ ρ₁ v₁ T₁ dynP₁ t x (2 * (eHat + mHat * v)) ∧
  speciesMomFluxEq kB m₁ ρ₁ v₁ T₁ dynP₁ t x (-3 * dynP₁ t x / τ₁ t x + 2 * (ωHat + mHat * v))

/-- Characterization of `IsRet6GlobalSolution`. -/
theorem isRet6GlobalSolution_iff (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsRet6GlobalSolution kB m₁ m₂ γ₁ γ₂
        ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ t x ↔
      let v := globalVelocity (ρ₁ t x) (v₁ t x) (ρ₂ t x) (v₂ t x)
      let mHat := ret6ProdMomentum kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ t x
      let eHat := ret6ProdEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ t x
      let ωHat := ret6ProdMomFlux kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ κ₁₁ φ₁₁ t x
      (0 < kB ∧ 0 < m₁ ∧ 0 < m₂ ∧ 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
        0 < ρ₁ t x ∧ 0 < ρ₂ t x ∧ 0 < T₁ t x ∧ 0 < T₂ t x ∧ 0 < τ₁ t x ∧ 0 < τ₂ t x) ∧
      (FieldDifferentiableAt ρ₁ t x ∧ FieldDifferentiableAt v₁ t x ∧
        FieldDifferentiableAt T₁ t x ∧ FieldDifferentiableAt dynP₁ t x ∧
        FieldDifferentiableAt ρ₂ t x ∧ FieldDifferentiableAt v₂ t x ∧
        FieldDifferentiableAt T₂ t x ∧ FieldDifferentiableAt dynP₂ t x) ∧
      globalMassEq ρ₁ v₁ ρ₂ v₂ t x ∧
      globalMomentumEq kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ t x ∧
      globalEnergyEq kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ t x ∧
      globalMomFluxEq kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ t x ∧
      speciesMassEq ρ₁ v₁ t x ∧ speciesMomEq kB m₁ ρ₁ v₁ T₁ dynP₁ t x mHat ∧
      speciesEnergyEq kB m₁ γ₁ ρ₁ v₁ T₁ dynP₁ t x (2 * (eHat + mHat * v)) ∧
      speciesMomFluxEq kB m₁ ρ₁ v₁ T₁ dynP₁ t x
        (-3 * dynP₁ t x / τ₁ t x + 2 * (ωHat + mHat * v)) := by rfl

/-- Pointwise solution predicate for the four-equation equilibrium Euler subsystem at $(t, x)$,
including positivity and partial differentiability requirements. -/
def IsEquilibriumEulerSolution (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ ρ₂ v T : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  (0 < kB ∧ 0 < m₁ ∧ 0 < m₂ ∧ 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
    0 < ρ₁ t x ∧ 0 < ρ₂ t x ∧ 0 < T t x) ∧
  (FieldDifferentiableAt ρ₁ t x ∧ FieldDifferentiableAt ρ₂ t x ∧
    FieldDifferentiableAt v t x ∧ FieldDifferentiableAt T t x) ∧
  (deriv (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x)) t +
    deriv (fun y ↦ globalDensity (ρ₁ t y) (ρ₂ t y) * v t y) x = 0) ∧
  (deriv (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x) * v s x) t +
    deriv (fun y ↦ let ρ := globalDensity (ρ₁ t y) (ρ₂ t y)
      ρ * v t y ^ 2 + speciesPressure kB (avgMass m₁ m₂ (ρ₁ t y / ρ)) ρ (T t y)) x = 0) ∧
  (deriv (fun s ↦ let ρ := globalDensity (ρ₁ s x) (ρ₂ s x); let c := ρ₁ s x / ρ
      (1 / 2 : ℝ) * ρ * v s x ^ 2 +
        ρ * speciesInternalEnergy kB (avgMass m₁ m₂ c) (avgGamma m₁ m₂ γ₁ γ₂ c) (T s x)) t +
    deriv (fun y ↦ let ρ := globalDensity (ρ₁ t y) (ρ₂ t y); let c := ρ₁ t y / ρ
      let m := avgMass m₁ m₂ c; let γ := avgGamma m₁ m₂ γ₁ γ₂ c
      ((1 / 2 : ℝ) * ρ * v t y ^ 2 + ρ * speciesInternalEnergy kB m γ (T t y) +
        speciesPressure kB m ρ (T t y)) * v t y) x = 0) ∧
  (deriv (fun s ↦ ρ₁ s x) t + deriv (fun y ↦ ρ₁ t y * v t y) x = 0)

/-- Characterization of `IsEquilibriumEulerSolution`. -/
theorem isEquilibriumEulerSolution_iff (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ ρ₂ v T : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsEquilibriumEulerSolution kB m₁ m₂ γ₁ γ₂ ρ₁ ρ₂ v T t x ↔
      (0 < kB ∧ 0 < m₁ ∧ 0 < m₂ ∧ 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
        0 < ρ₁ t x ∧ 0 < ρ₂ t x ∧ 0 < T t x) ∧
      (FieldDifferentiableAt ρ₁ t x ∧ FieldDifferentiableAt ρ₂ t x ∧
        FieldDifferentiableAt v t x ∧ FieldDifferentiableAt T t x) ∧
      (deriv (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x)) t +
        deriv (fun y ↦ globalDensity (ρ₁ t y) (ρ₂ t y) * v t y) x = 0) ∧
      (deriv (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x) * v s x) t +
        deriv (fun y ↦ let ρ := globalDensity (ρ₁ t y) (ρ₂ t y)
          ρ * v t y ^ 2 + speciesPressure kB (avgMass m₁ m₂ (ρ₁ t y / ρ)) ρ (T t y)) x = 0) ∧
      (deriv (fun s ↦ let ρ := globalDensity (ρ₁ s x) (ρ₂ s x); let c := ρ₁ s x / ρ
          (1 / 2 : ℝ) * ρ * v s x ^ 2 + ρ * speciesInternalEnergy kB
            (avgMass m₁ m₂ c) (avgGamma m₁ m₂ γ₁ γ₂ c) (T s x)) t +
        deriv (fun y ↦ let ρ := globalDensity (ρ₁ t y) (ρ₂ t y); let c := ρ₁ t y / ρ
          let m := avgMass m₁ m₂ c; let γ := avgGamma m₁ m₂ γ₁ γ₂ c
          ((1 / 2 : ℝ) * ρ * v t y ^ 2 + ρ * speciesInternalEnergy kB m γ (T t y) +
            speciesPressure kB m ρ (T t y)) * v t y) x = 0) ∧
      (deriv (fun s ↦ ρ₁ s x) t + deriv (fun y ↦ ρ₁ t y * v t y) x = 0) := by rfl

/-- Pointwise equivalence between the constituent RET$_6$ system and the repaired global
RET$_6$ system. -/
theorem isRet6ConstituentSolution_iff_isRet6GlobalSolution (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsRet6ConstituentSolution kB m₁ m₂ γ₁ γ₂
        ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ t x ↔
      IsRet6GlobalSolution kB m₁ m₂ γ₁ γ₂
        ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ t x := by
  rw [isRet6ConstituentSolution_iff, isRet6GlobalSolution_iff]
  refine and_congr_right fun hpos ↦ and_congr_right fun hdiff ↦ ?_
  rcases hpos with ⟨_, hm₁, hm₂, hγ₁, _, hγ₂, _, hρ₁, hρ₂, _, _, _, _⟩
  rcases hdiff with ⟨hdρ₁, hdv₁, hdT₁, hddynP₁, hdρ₂, hdv₂, hdT₂, hddynP₂⟩
  have hm := hasDerivAt_globalMass hρ₁ hρ₂ hdρ₁ hdv₁ hdρ₂ hdv₂
  have hp := hasDerivAt_globalMomentum (kB := kB) hm₁ hm₂
    hρ₁ hρ₂ hdρ₁ hdv₁ hdT₁ hddynP₁ hdρ₂ hdv₂ hdT₂ hddynP₂
  have he := hasDerivAt_globalEnergy (kB := kB) hm₁ hm₂ hγ₁ hγ₂
    hρ₁ hρ₂ hdρ₁ hdv₁ hdT₁ hddynP₁ hdρ₂ hdv₂ hdT₂ hddynP₂
  have hmf := hasDerivAt_globalMomFlux (kB := kB) hm₁ hm₂
    hρ₁ hρ₂ hdρ₁ hdv₁ hdT₁ hddynP₁ hdρ₂ hdv₂ hdT₂ hddynP₂
  have hdiv1 : -3 * dynP₁ t x / τ₁ t x = -3 * (dynP₁ t x / τ₁ t x) := by ring
  have hdiv2 : -3 * dynP₂ t x / τ₂ t x = -3 * (dynP₂ t x / τ₂ t x) := by ring
  rw [globalMassEq_iff, globalMomentumEq_iff, globalEnergyEq_iff, globalMomFluxEq_iff,
    speciesMassEq_iff, speciesMassEq_iff, speciesMomEq_iff, speciesMomEq_iff,
    speciesEnergyEq_iff, speciesEnergyEq_iff, speciesMomFluxEq_iff, speciesMomFluxEq_iff,
    hm.1.deriv, hm.2.deriv, hp.1.deriv, hp.2.deriv, he.1.deriv, he.2.deriv,
    hmf.1.deriv, hmf.2.deriv, hdiv1, hdiv2]
  constructor
  · rintro ⟨heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq8⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, heq1, heq2, heq3, heq4⟩
  · rintro ⟨hg1, hg2, hg3, hg4, heq1, heq2, heq3, heq4⟩
    exact ⟨heq1, heq2, heq3, heq4, by linarith, by linarith, by linarith, by linarith⟩

/-- Equilibrium reduction: when $v_1 = v_2$, $T_1 = T_2$, and $\Pi_1 = \Pi_2 = 0$ identically,
the first three global equations together with the species-1 mass equation hold at $(t, x)$ if
and only if `IsEquilibriumEulerSolution` holds at $(t, x)$. -/
theorem isRet6GlobalSolution_equilibrium_iff_eulerSubsystem {kB m₁ m₂ γ₁ γ₂ : ℝ}
    {ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hkB : 0 < kB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hρ₁ : 0 < ρ₁ t x) (hρ₂ : 0 < ρ₂ t x) (hT₁ : 0 < T₁ t x)
    (hdρ₁ : FieldDifferentiableAt ρ₁ t x) (hdρ₂ : FieldDifferentiableAt ρ₂ t x)
    (hdv₁ : FieldDifferentiableAt v₁ t x) (hdT₁ : FieldDifferentiableAt T₁ t x)
    (heq : ∀ s y, v₁ s y = v₂ s y ∧ T₁ s y = T₂ s y ∧ dynP₁ s y = 0 ∧ dynP₂ s y = 0) :
    (globalMassEq ρ₁ v₁ ρ₂ v₂ t x ∧
      globalMomentumEq kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ t x ∧
      globalEnergyEq kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ t x ∧
      speciesMassEq ρ₁ v₁ t x) ↔
      IsEquilibriumEulerSolution kB m₁ m₂ γ₁ γ₂ ρ₁ ρ₂ v₁ T₁ t x := by
  have ht_pos := eventually_sum_pos_t hρ₁ hρ₂ hdρ₁.1 hdρ₂.1
  have hx_pos := eventually_sum_pos_x hρ₁ hρ₂ hdρ₁.2 hdρ₂.2
  have hv_eq : ∀ s y, ρ₁ s y + ρ₂ s y ≠ 0 →
      globalVelocity (ρ₁ s y) (v₁ s y) (ρ₂ s y) (v₂ s y) = v₁ s y := by
    intro s y hρ; obtain ⟨hv, _⟩ := heq s y; rw [globalVelocity_def, ← hv]; field_simp [hρ]
  have h1t : (fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x) *
        globalVelocity (ρ₁ s x) (v₁ s x) (ρ₂ s x) (v₂ s x)) =ᶠ[nhds t]
      fun s ↦ globalDensity (ρ₁ s x) (ρ₂ s x) * v₁ s x :=
    ht_pos.mono fun s hs ↦ by dsimp only; rw [hv_eq s x hs.ne']
  have h1x : (fun y ↦ globalDensity (ρ₁ t y) (ρ₂ t y) *
        globalVelocity (ρ₁ t y) (v₁ t y) (ρ₂ t y) (v₂ t y)) =ᶠ[nhds x]
      fun y ↦ globalDensity (ρ₁ t y) (ρ₂ t y) * v₁ t y :=
    hx_pos.mono fun y hy ↦ by dsimp only; rw [hv_eq t y hy.ne']
  have h2x : (fun y ↦ globalMomentumFlux kB m₁ m₂
        (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y)) =ᶠ[nhds x]
      fun y ↦ let ρ := globalDensity (ρ₁ t y) (ρ₂ t y)
        ρ * v₁ t y ^ 2 + speciesPressure kB (avgMass m₁ m₂ (ρ₁ t y / ρ)) ρ (T₁ t y) := by
    refine hx_pos.mono fun y hy ↦ ?_
    obtain ⟨hv, hT, hd1, hd2⟩ := heq t y
    dsimp only; rw [globalMomentumFlux_def]; dsimp only
    rw [hv_eq t y hy.ne', ← hv, hd1, hd2, ← hT, globalPressure_def, globalDynPressure_def,
      globalShearStress_def, ← avgPressure_eq_sum hm₁.ne' hm₂.ne' hy.ne', globalDensity_def]; ring
  have ht_pair := (eventually_pos_of_diffAt hdρ₁.1 hρ₁).and (eventually_pos_of_diffAt hdρ₂.1 hρ₂)
  have hx_pair := (eventually_pos_of_diffAt hdρ₁.2 hρ₁).and (eventually_pos_of_diffAt hdρ₂.2 hρ₂)
  have h3t : (fun s ↦ globalTotalEnergy kB m₁ m₂ γ₁ γ₂
        (ρ₁ s x) (v₁ s x) (T₁ s x) (ρ₂ s x) (v₂ s x) (T₂ s x)) =ᶠ[nhds t]
      fun s ↦ let ρ := globalDensity (ρ₁ s x) (ρ₂ s x); let c := ρ₁ s x / ρ
        (1 / 2 : ℝ) * ρ * v₁ s x ^ 2 +
          ρ * speciesInternalEnergy kB (avgMass m₁ m₂ c) (avgGamma m₁ m₂ γ₁ γ₂ c) (T₁ s x) := by
    refine ht_pair.mono fun s hs ↦ ?_
    obtain ⟨hv, hT, _⟩ := heq s x
    have hρne : ρ₁ s x + ρ₂ s x ≠ 0 := (add_pos hs.1 hs.2).ne'
    dsimp only; rw [globalTotalEnergy_def]; dsimp only
    rw [hv_eq s x hρne, ← hv, sub_self, globalEnergy_def, ← hT,
      ← avgInternalEnergy_eq_sum hm₁ hm₂ hγ₁ hγ₂ hs.1 hs.2, globalDensity_def]
    field_simp [hρne]; ring
  have h3x : (fun y ↦ globalTotalEnergyFlux kB m₁ m₂ γ₁ γ₂
        (ρ₁ t y) (v₁ t y) (T₁ t y) (dynP₁ t y) (ρ₂ t y) (v₂ t y) (T₂ t y) (dynP₂ t y)) =ᶠ[nhds x]
      fun y ↦ let ρ := globalDensity (ρ₁ t y) (ρ₂ t y); let c := ρ₁ t y / ρ
        let m := avgMass m₁ m₂ c; let γ := avgGamma m₁ m₂ γ₁ γ₂ c
        ((1 / 2 : ℝ) * ρ * v₁ t y ^ 2 + ρ * speciesInternalEnergy kB m γ (T₁ t y) +
          speciesPressure kB m ρ (T₁ t y)) * v₁ t y := by
    refine hx_pair.mono fun y hy ↦ ?_
    obtain ⟨hv, hT, hd1, hd2⟩ := heq t y
    have hρne : ρ₁ t y + ρ₂ t y ≠ 0 := (add_pos hy.1 hy.2).ne'
    dsimp only; rw [globalTotalEnergyFlux_def, globalTotalEnergy_def]; dsimp only
    rw [hv_eq t y hρne, ← hv, sub_self, hd1, hd2, globalEnergy_def, globalPressure_def,
      globalDynPressure_def, globalShearStress_def, globalHeatFlux_def, ← hT,
      ← avgInternalEnergy_eq_sum hm₁ hm₂ hγ₁ hγ₂ hy.1 hy.2,
      ← avgPressure_eq_sum hm₁.ne' hm₂.ne' hρne, globalDensity_def]
    field_simp [hρne]; ring
  rw [globalMassEq_iff, globalMomentumEq_iff, globalEnergyEq_iff, speciesMassEq_iff,
    isEquilibriumEulerSolution_iff, h1x.deriv_eq, h1t.deriv_eq, h2x.deriv_eq,
    h3t.deriv_eq, h3x.deriv_eq]
  have hpos : 0 < kB ∧ 0 < m₁ ∧ 0 < m₂ ∧ 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
      0 < ρ₁ t x ∧ 0 < ρ₂ t x ∧ 0 < T₁ t x :=
    ⟨hkB, hm₁, hm₂, hγ₁, hγ₁', hγ₂, hγ₂', hρ₁, hρ₂, hT₁⟩
  have hdiff : FieldDifferentiableAt ρ₁ t x ∧ FieldDifferentiableAt ρ₂ t x ∧
      FieldDifferentiableAt v₁ t x ∧ FieldDifferentiableAt T₁ t x := ⟨hdρ₁, hdρ₂, hdv₁, hdT₁⟩
  tauto

/-- Corollary: any global RET$_6$ solution satisfying equilibrium identities everywhere reduces
at $(t, x)$ to `IsEquilibriumEulerSolution`. -/
theorem isEquilibriumEulerSolution_of_isRet6GlobalSolution {kB m₁ m₂ γ₁ γ₂ : ℝ}
    {ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hsol : IsRet6GlobalSolution kB m₁ m₂ γ₁ γ₂
      ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ t x)
    (heq : ∀ s y, v₁ s y = v₂ s y ∧ T₁ s y = T₂ s y ∧ dynP₁ s y = 0 ∧ dynP₂ s y = 0) :
    IsEquilibriumEulerSolution kB m₁ m₂ γ₁ γ₂ ρ₁ ρ₂ v₁ T₁ t x := by
  rw [isRet6GlobalSolution_iff] at hsol
  rcases hsol with ⟨⟨hkB, hm₁, hm₂, hγ₁, hγ₁', hγ₂, hγ₂', hρ₁, hρ₂, hT₁, _, _, _⟩,
    ⟨hdρ₁, hdv₁, hdT₁, _, hdρ₂, _, _, _⟩, hg1, hg2, hg3, _, heq1, _⟩
  exact (isRet6GlobalSolution_equilibrium_iff_eulerSubsystem
    hkB hm₁ hm₂ hγ₁ hγ₁' hγ₂ hγ₂' hρ₁ hρ₂ hT₁ hdρ₁ hdρ₂ hdv₁ hdT₁ heq).mp
    ⟨hg1, hg2, hg3, heq1⟩

/-- Literal species-1 energy equation from the global mixture system using total density
$\rho v_1^2$ instead of $\rho_1 v_1^2$ inside the spatial flux. -/
def literalFinaleEq7 (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ θ₁₁ κ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  let v := globalVelocity (ρ₁ t x) (v₁ t x) (ρ₂ t x) (v₂ t x)
  let mHat := ret6ProdMomentum kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ t x
  let eHat := ret6ProdEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ t x
  deriv (fun s ↦ ρ₁ s x * v₁ s x ^ 2 +
      2 * (ρ₁ s x * speciesInternalEnergy kB m₁ γ₁ (T₁ s x))) t +
    deriv (fun y ↦ (globalDensity (ρ₁ t y) (ρ₂ t y) * v₁ t y ^ 2 +
      2 * (ρ₁ t y * speciesInternalEnergy kB m₁ γ₁ (T₁ t y)) +
      2 * speciesPressure kB m₁ (ρ₁ t y) (T₁ t y) + 2 * dynP₁ t y) * v₁ t y) x =
    2 * (eHat + mHat * v)

/-- Characterization of `literalFinaleEq7`. -/
theorem literalFinaleEq7_iff (kB m₁ m₂ γ₁ γ₂ : ℝ)
    (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ θ₁₁ κ₁₁ : ℝ → ℝ → ℝ) (t x : ℝ) :
    literalFinaleEq7 kB m₁ m₂ γ₁ γ₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ θ₁₁ κ₁₁ t x ↔
      let v := globalVelocity (ρ₁ t x) (v₁ t x) (ρ₂ t x) (v₂ t x)
      let mHat := ret6ProdMomentum kB m₁ m₂ ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ t x
      let eHat := ret6ProdEnergy kB m₁ m₂ γ₁ γ₂ ρ₁ T₁ dynP₁ ρ₂ T₂ dynP₂ θ₁₁ κ₁₁ t x
      deriv (fun s ↦ ρ₁ s x * v₁ s x ^ 2 +
          2 * (ρ₁ s x * speciesInternalEnergy kB m₁ γ₁ (T₁ s x))) t +
        deriv (fun y ↦ (globalDensity (ρ₁ t y) (ρ₂ t y) * v₁ t y ^ 2 +
          2 * (ρ₁ t y * speciesInternalEnergy kB m₁ γ₁ (T₁ t y)) +
          2 * speciesPressure kB m₁ (ρ₁ t y) (T₁ t y) + 2 * dynP₁ t y) * v₁ t y) x =
        2 * (eHat + mHat * v) := by rfl

/-- Counterexample refuting equivalence for the literal global species-1 energy flux
$\rho v_1^2$: there exists a globally smooth, strictly positive binary mixture solution of
the constituent RET$_6$ system (with positive stability parameters) whose literal $\rho v_1^2$
flux equation fails at $(0, 1)$. -/
theorem literal_finale_eq7_not_equivalent :
    ∃ (kB m₁ m₂ γ₁ γ₂ : ℝ)
      (ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ : ℝ → ℝ → ℝ),
      (∀ t x, 0 < ψ₁₁ t x ∧ (stabilityMatrix (θ₁₁ t x) (κ₁₁ t x) (φ₁₁ t x)).PosDef) ∧
      (∀ t x, IsRet6ConstituentSolution kB m₁ m₂ γ₁ γ₂
        ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ τ₁ τ₂ ψ₁₁ θ₁₁ κ₁₁ φ₁₁ t x) ∧
      ¬ literalFinaleEq7 kB m₁ m₂ γ₁ γ₂
        ρ₁ v₁ T₁ dynP₁ ρ₂ v₂ T₂ dynP₂ ψ₁₁ θ₁₁ κ₁₁ 0 1 := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ 2 + (x - t) ^ 2
  let v₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let T : ℝ → ℝ → ℝ := fun t x ↦ (w t x)⁻¹
  let z0 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let c1 : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hw_pos : ∀ t x : ℝ, 0 < w t x := fun t x ↦ by dsimp only [w]; linarith [sq_nonneg (x - t)]
  have hw_dt : ∀ t x : ℝ, HasDerivAt (fun s ↦ w s x) (-2 * (x - t)) t := fun t x ↦ by
    convert (((hasDerivAt_id t).const_sub x).pow 2).const_add 2 using 1
    · ext s; dsimp only [w]; simp only [Pi.pow_apply, id_eq]
    · simp
  have hw_dx : ∀ t x : ℝ, HasDerivAt (fun y ↦ w t y) (2 * (x - t)) x := fun t x ↦ by
    convert (((hasDerivAt_id x).sub_const t).pow 2).const_add 2 using 1
    · ext y; dsimp only [w]; simp only [Pi.pow_apply, id_eq]
    · simp
  have hT_diff : ∀ t x : ℝ, FieldDifferentiableAt T t x := fun t x ↦
    ⟨((hw_dt t x).inv (hw_pos t x).ne').differentiableAt,
      ((hw_dx t x).inv (hw_pos t x).ne').differentiableAt⟩
  have hp_eq : ∀ s y : ℝ, speciesPressure 1 1 (w s y) (w s y)⁻¹ = 1 := fun s y ↦ by
    rw [speciesPressure_def]; field_simp [(hw_pos s y).ne']
  have he1_eq : ∀ s y : ℝ, w s y * speciesInternalEnergy 1 1 (7 / 5) (w s y)⁻¹ = 5 / 2 :=
    fun s y ↦ by rw [speciesInternalEnergy_def]; field_simp [(hw_pos s y).ne']; norm_num
  have he2_eq : ∀ s y : ℝ, w s y * speciesInternalEnergy 1 1 (9 / 7) (w s y)⁻¹ = 7 / 2 :=
    fun s y ↦ by rw [speciesInternalEnergy_def]; field_simp [(hw_pos s y).ne']; norm_num
  have hv_eq : ∀ t x : ℝ, globalVelocity (w t x) (v₁ t x) (w t x) (v₁ t x) = 1 := fun t x ↦ by
    rw [globalVelocity_def]; dsimp only [v₁]
    simp only [mul_one, div_self (add_pos (hw_pos t x) (hw_pos t x)).ne']
  have hm_zero : ∀ t x : ℝ, ret6ProdMomentum 1 1 1 w v₁ T z0 w v₁ T z0 c1 t x = 0 := fun t x ↦ by
    rw [ret6ProdMomentum_def, hv_eq, prodMomentum_def, prodLambda_def]
    dsimp only [v₁, z0]; norm_num
  have he_zero : ∀ t x : ℝ,
      ret6ProdEnergy 1 1 1 (7 / 5) (9 / 7) w T z0 w T z0 c1 z0 t x = 0 := fun t x ↦ by
    rw [ret6ProdEnergy_def, prodEnergy_def, prodEta_def, prodZeta_def]
    dsimp only [T, z0, c1]; simp
  have hω_zero : ∀ t x : ℝ,
      ret6ProdMomFlux 1 1 1 (7 / 5) (9 / 7) w T z0 w T z0 z0 c1 t x = 0 := fun t x ↦ by
    rw [ret6ProdMomFlux_def, prodMomFlux_def, prodEta_def, prodZeta_def]
    dsimp only [T, z0, c1]; simp
  have hdt_add : ∀ t x (c : ℝ), deriv (fun s ↦ w s x + c) t = -2 * (x - t) :=
    fun t x c ↦ ((hw_dt t x).add_const c).deriv
  have hdx_add : ∀ t x (c : ℝ), deriv (fun y ↦ w t y + c) x = 2 * (x - t) :=
    fun t x c ↦ ((hw_dx t x).add_const c).deriv
  have h_species : ∀ (γ c : ℝ),
      (∀ s y : ℝ, w s y * speciesInternalEnergy 1 1 γ (w s y)⁻¹ = c) →
      ∀ t x : ℝ, speciesMassEq w v₁ t x ∧ speciesMomEq 1 1 w v₁ T z0 t x 0 ∧
        speciesEnergyEq 1 1 γ w v₁ T z0 t x 0 ∧ speciesMomFluxEq 1 1 w v₁ T z0 t x 0 := by
    intro γ c hc t x; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [speciesMassEq_iff]; simp only [v₁, mul_one, (hw_dt t x).deriv, (hw_dx t x).deriv]; ring
    · rw [speciesMomEq_iff]
      have hf1 : (fun s ↦ w s x * v₁ s x) = fun s ↦ w s x := by ext s; simp [v₁]
      have hf2 : (fun y ↦ w t y * v₁ t y ^ 2 + speciesPressure 1 1 (w t y) (T t y) + z0 t y) =
          fun y ↦ w t y + 1 := by ext y; simp only [v₁, T, z0, hp_eq]; ring
      rw [hf1, hf2, (hw_dt t x).deriv, hdx_add]; ring
    · rw [speciesEnergyEq_iff]
      have hf1 : (fun s ↦ w s x * v₁ s x ^ 2 +
          2 * (w s x * speciesInternalEnergy 1 1 γ (T s x))) = fun s ↦ w s x + 2 * c := by
        ext s; simp only [v₁, T, hc]; ring
      have hf2 : (fun y ↦ (w t y * v₁ t y ^ 2 +
          2 * (w t y * speciesInternalEnergy 1 1 γ (T t y)) +
          2 * speciesPressure 1 1 (w t y) (T t y) + 2 * z0 t y) * v₁ t y) =
          fun y ↦ w t y + (2 * c + 2) := by ext y; simp only [v₁, T, z0, hp_eq, hc]; ring
      rw [hf1, hf2, hdt_add, hdx_add]; ring
    · rw [speciesMomFluxEq_iff]
      have hf1 : (fun s ↦ w s x * v₁ s x ^ 2 +
          3 * (speciesPressure 1 1 (w s x) (T s x) + z0 s x)) = fun s ↦ w s x + 3 := by
        ext s; simp only [v₁, T, z0, hp_eq]; ring
      have hf2 : (fun y ↦ (w t y * v₁ t y ^ 2 +
          5 * (speciesPressure 1 1 (w t y) (T t y) + z0 t y)) * v₁ t y) =
          fun y ↦ w t y + 5 := by ext y; simp only [v₁, T, z0, hp_eq]; ring
      rw [hf1, hf2, hdt_add, hdx_add]; ring
  refine ⟨1, 1, 1, 7 / 5, 9 / 7, w, v₁, T, z0, w, v₁, T, z0, c1, c1, c1, c1, z0, c1, ?_, ?_, ?_⟩
  · intro _ _; refine ⟨by norm_num, ?_⟩; rw [stabilityMatrix_posDef_iff]; norm_num
  · intro t x
    rw [isRet6ConstituentSolution_iff, hm_zero, he_zero, hω_zero]
    have hw_diff : FieldDifferentiableAt w t x :=
      ⟨(hw_dt t x).differentiableAt, (hw_dx t x).differentiableAt⟩
    have hc1_diff : FieldDifferentiableAt c1 t x :=
      ⟨differentiableAt_const _, differentiableAt_const _⟩
    have hz0_diff : FieldDifferentiableAt z0 t x :=
      ⟨differentiableAt_const _, differentiableAt_const _⟩
    obtain ⟨h1a, h1b, h1c, h1d⟩ := h_species (7 / 5) (5 / 2) he1_eq t x
    obtain ⟨h2a, h2b, h2c, h2d⟩ := h_species (9 / 7) (7 / 2) he2_eq t x
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, hw_pos t x, hw_pos t x, inv_pos.mpr (hw_pos t x),
        inv_pos.mpr (hw_pos t x), by norm_num, by norm_num⟩,
      ⟨hw_diff, hc1_diff, hT_diff t x, hz0_diff, hw_diff, hc1_diff, hT_diff t x, hz0_diff⟩,
      h1a, h1b, ?_, ?_, h2a, ?_, ?_, ?_⟩
    · simpa only [zero_mul, add_zero, mul_zero] using h1c
    · convert h1d using 2; dsimp only [z0, c1]; ring
    · simpa only [neg_zero] using h2b
    · simpa only [zero_mul, add_zero, mul_zero] using h2c
    · convert h2d using 2; dsimp only [z0, c1]; ring
  · rw [literalFinaleEq7_iff, hm_zero, he_zero]
    have hdt : deriv (fun s ↦ w s 1 * v₁ s 1 ^ 2 +
        2 * (w s 1 * speciesInternalEnergy 1 1 (7 / 5) (T s 1))) 0 = -2 := by
      have hfn : (fun s ↦ w s 1 * v₁ s 1 ^ 2 +
          2 * (w s 1 * speciesInternalEnergy 1 1 (7 / 5) (T s 1))) = fun s ↦ w s 1 + 5 := by
        ext s; dsimp only [v₁, T]; rw [he1_eq s 1]; ring
      rw [hfn, hdt_add]; norm_num
    have hdx : deriv (fun y ↦ (globalDensity (w 0 y) (w 0 y) * v₁ 0 y ^ 2 +
        2 * (w 0 y * speciesInternalEnergy 1 1 (7 / 5) (T 0 y)) +
        2 * speciesPressure 1 1 (w 0 y) (T 0 y) + 2 * z0 0 y) * v₁ 0 y) 1 = 4 := by
      have hfn : (fun y ↦ (globalDensity (w 0 y) (w 0 y) * v₁ 0 y ^ 2 +
          2 * (w 0 y * speciesInternalEnergy 1 1 (7 / 5) (T 0 y)) +
          2 * speciesPressure 1 1 (w 0 y) (T 0 y) + 2 * z0 0 y) * v₁ 0 y) =
          fun y ↦ 2 * w 0 y + 7 := by
        ext y; dsimp only [v₁, z0, T]; rw [globalDensity_def, he1_eq 0 y, hp_eq 0 y]; ring
      rw [hfn, (((hw_dx 0 1).const_mul 2).add_const 7).deriv]; norm_num
    rw [hdt, hdx]; norm_num

end FieldEquations

end Papers.arxiv_2305_10802
