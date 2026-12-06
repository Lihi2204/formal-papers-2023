module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Determinants of
   successful mitigation in coupled social-climate dynamics", arXiv:2309.08026 (v1),
   https://arxiv.org/abs/2309.08026v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic

/-!
# Model Definitions for Coupled Social-Climate Dynamics

Defines all parameters, model functions, equilibria predicates, and delay-differential
trajectory predicates for the coupled forest-dieback and evolutionary-replicator model of
Shu and Fu (2023), `arXiv:2309.08026v1`.

## Main declarations

- Model parameters: `gammaParam`, `g0Param`, `betaParam`, `tOptParam`, `bareDiffParam`,
  `alphaParam`, `deltaParam`, `fMaxParam`, `wParam`, `tPastParam`, `tForecastParam`,
  `mitigationFactor`, `tCritDefault`.
- Uncoupled forest model: `forestGrowth`, `forestRhs`, `ambientTemp`, `uncoupledRhs`,
  `uncoupledReduced`, `phiUncoupled`.
- Human mitigation model: `warmingCost`, `payoffMitigator`, `payoffNonmitigator`,
  `meanPayoff`, `perceivedTempRise`, `replicatorRhs`, `steadyMitigatorEq`.
- Coupled system: `coupledForestFactor`, `coupledVegetationRhs`, `coupledMitigationRhs`,
  `coupledSteadyField`, `mitigationThreshold`, `IsCoupledEquilibrium`,
  `IsCoupledTrajectory`.
- Asymptotic outcomes: `IsBarrenOutcome`, `IsBrownOutcome`, `IsGreenOutcome`,
  `IsNonMitigatorSurvivalOutcome`.

## Source correspondence

- `elsarticle-template-num.tex:109-166`: Forest dieback ODE Eq. `(forest)`, growth rate
  Eq. `(growth)`, actual temperature Eq. `(ambient)`, and fixed-point Eq. `(fixed-points)`.
- `elsarticle-template-num.tex:177-208`: Replicator payoffs, warming cost Eq. `(warming)`,
  perceived temperature rise Eq. `(perception)`, and mitigation equation Eq. `(mitigator)`.
- `elsarticle-template-num.tex:210-240`: Mitigation modifier `\eta(x) = 0.2 + 0.4 x`, coupled
  DDE system Eq. `(social-couple)`, and nullcline factor `h(v,x,T_v)` Eq. `(root)`.
- `elsarticle-template-num.tex:300-344`: Steady-state mitigation equilibrium `x^*(T_c)`
  Eq. `(x)` and phase-plane equilibria.
- `elsarticle-template-num.tex:345-408`: Two-phase delay evolution over `[0, 10]` and
  `[10, \infty)` and qualitative asymptotic regimes ("Barren", "Brown", "Green").

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set

/-! ### Physical and Social Parameters -/

/-- Disturbance rate `\gamma = 0.2` in the forest dieback model. -/
noncomputable def gammaParam : ℝ := 1 / 5

/-- Maximum uncoupled growth rate `g_0 = 2`. -/
noncomputable def g0Param : ℝ := 2

/-- Half-width `\beta = 10` of the growth-vs-temperature curve. -/
noncomputable def betaParam : ℝ := 10

/-- Optimal plant growth temperature `T_{opt} = 28^\circ\mathrm{C}`. -/
noncomputable def tOptParam : ℝ := 28

/-- Surface temperature difference `a = 5^\circ\mathrm{C}` between bare soil and forest. -/
noncomputable def bareDiffParam : ℝ := 5

/-- Mitigation cost `\alpha = 1`. -/
noncomputable def alphaParam : ℝ := 1

/-- Strength of social norms `\delta = 1`. -/
noncomputable def deltaParam : ℝ := 1

/-- Maximum warming cost `f_{max} = 5`. -/
noncomputable def fMaxParam : ℝ := 5

/-- Non-linearity parameter `w = 3` of the warming cost function. -/
noncomputable def wParam : ℝ := 3

/-- Past observation window `t_p = 10` years. -/
noncomputable def tPastParam : ℝ := 10

/-- Forward projection horizon `t_f = 15` years. -/
noncomputable def tForecastParam : ℝ := 15

/-- Default critical warming temperature `T_c = 2.5^\circ\mathrm{C}`. -/
noncomputable def tCritDefault : ℝ := 5 / 2

/-- Mitigation growth-modifier `\eta(x) = 0.2 + 0.4 x`. -/
noncomputable def mitigationFactor (x : ℝ) : ℝ := 1 / 5 + (2 / 5) * x

theorem gammaParam_def : gammaParam = (1 / 5 : ℝ) := by rfl
theorem g0Param_def : g0Param = (2 : ℝ) := by rfl
theorem betaParam_def : betaParam = (10 : ℝ) := by rfl
theorem tOptParam_def : tOptParam = (28 : ℝ) := by rfl
theorem bareDiffParam_def : bareDiffParam = (5 : ℝ) := by rfl
theorem alphaParam_def : alphaParam = (1 : ℝ) := by rfl
theorem deltaParam_def : deltaParam = (1 : ℝ) := by rfl
theorem fMaxParam_def : fMaxParam = (5 : ℝ) := by rfl
theorem wParam_def : wParam = (3 : ℝ) := by rfl
theorem tPastParam_def : tPastParam = (10 : ℝ) := by rfl
theorem tForecastParam_def : tForecastParam = (15 : ℝ) := by rfl
theorem tCritDefault_def : tCritDefault = (5 / 2 : ℝ) := by rfl

theorem mitigationFactor_def : mitigationFactor = fun x : ℝ ↦ (1 / 5 : ℝ) + (2 / 5) * x := by rfl

@[simp]
theorem mitigationFactor_apply (x : ℝ) :
    mitigationFactor x = (1 / 5 : ℝ) + (2 / 5) * x := by rfl

/-! ### Uncoupled Forest Dieback Model -/

/-- Actual temperature `T = T_v + (1 - v) a` as a function of ambient temperature `T_v` and
vegetation coverage `v`. -/
noncomputable def ambientTemp (Tv v : ℝ) : ℝ := Tv + (1 - v) * bareDiffParam

theorem ambientTemp_def : ambientTemp = fun Tv v : ℝ ↦ Tv + (1 - v) * bareDiffParam := by rfl

@[simp]
theorem ambientTemp_apply (Tv v : ℝ) :
    ambientTemp Tv v = Tv + (1 - v) * bareDiffParam := by rfl

/-- Temperature-dependent forest growth rate `g(T) = g_0 [1 - ((T - T_{opt}) / \beta)^2]`. -/
noncomputable def forestGrowth (T : ℝ) : ℝ :=
  g0Param * (1 - ((T - tOptParam) / betaParam) ^ 2)

theorem forestGrowth_def :
    forestGrowth = fun T : ℝ ↦ g0Param * (1 - ((T - tOptParam) / betaParam) ^ 2) := by rfl

@[simp]
theorem forestGrowth_apply (T : ℝ) :
    forestGrowth T = g0Param * (1 - ((T - tOptParam) / betaParam) ^ 2) := by rfl

/-- Generic forest dieback vector field `g v (1 - v) - \gamma v` at growth rate `g` and
disturbance rate `\gamma`. -/
noncomputable def forestRhs (g gamma v : ℝ) : ℝ := g * v * (1 - v) - gamma * v

theorem forestRhs_def :
    forestRhs = fun g gamma v : ℝ ↦ g * v * (1 - v) - gamma * v := by rfl

@[simp]
theorem forestRhs_apply (g gamma v : ℝ) :
    forestRhs g gamma v = g * v * (1 - v) - gamma * v := by rfl

/-- Temperature-coupled uncoupled-mitigation forest RHS
`2 v (1 - v) [1 - ((T_v + 5(1 - v) - 28) / 10)^2] - 0.2 v`. -/
noncomputable def uncoupledRhs (Tv v : ℝ) : ℝ :=
  forestRhs (forestGrowth (ambientTemp Tv v)) gammaParam v

theorem uncoupledRhs_def :
    uncoupledRhs = fun Tv v : ℝ ↦
      forestRhs (forestGrowth (ambientTemp Tv v)) gammaParam v := by rfl

@[simp]
theorem uncoupledRhs_apply (Tv v : ℝ) :
    uncoupledRhs Tv v = forestRhs (forestGrowth (ambientTemp Tv v)) gammaParam v := by rfl

/-- Normalized cubic polynomial `\phi(v, T_v) = (1 - v)(1 - 0.01 (T_v - 23 - 5 v)^2)`. -/
noncomputable def phiUncoupled (Tv v : ℝ) : ℝ :=
  (1 - v) * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2)

theorem phiUncoupled_def :
    phiUncoupled = fun Tv v : ℝ ↦
      (1 - v) * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) := by rfl

@[simp]
theorem phiUncoupled_apply (Tv v : ℝ) :
    phiUncoupled Tv v = (1 - v) * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) := by rfl

/-- Reduced positive-branch equilibrium residual for the uncoupled forest model,
`\phi(v, T_v) - 0.1`. -/
noncomputable def uncoupledReduced (Tv v : ℝ) : ℝ := phiUncoupled Tv v - 1 / 10

theorem uncoupledReduced_def :
    uncoupledReduced = fun Tv v : ℝ ↦ phiUncoupled Tv v - 1 / 10 := by rfl

@[simp]
theorem uncoupledReduced_apply (Tv v : ℝ) :
    uncoupledReduced Tv v = phiUncoupled Tv v - 1 / 10 := by rfl

/-! ### Human Actions and Replicator Equation -/

/-- Warming cost function `f(T_f) = f_{max} / (1 + \exp(-w (T_f - T_c)))`. -/
noncomputable def warmingCost (Tc Tf : ℝ) : ℝ :=
  fMaxParam / (1 + Real.exp (-wParam * (Tf - Tc)))

theorem warmingCost_def :
    warmingCost = fun Tc Tf : ℝ ↦ fMaxParam / (1 + Real.exp (-wParam * (Tf - Tc))) := by rfl

@[simp]
theorem warmingCost_apply (Tc Tf : ℝ) :
    warmingCost Tc Tf = fMaxParam / (1 + Real.exp (-wParam * (Tf - Tc))) := by rfl

/-- Payoff `E_M = -\alpha + \frac{1}{2} f(T_f) + \delta x` of mitigators. -/
noncomputable def payoffMitigator (Tc Tf x : ℝ) : ℝ :=
  -alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam * x

theorem payoffMitigator_def :
    payoffMitigator = fun Tc Tf x : ℝ ↦
      -alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam * x := by rfl

@[simp]
theorem payoffMitigator_apply (Tc Tf x : ℝ) :
    payoffMitigator Tc Tf x =
      -alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam * x := by rfl

/-- Payoff `E_N = -\frac{1}{2} f(T_f) + \delta y` of non-mitigators. -/
noncomputable def payoffNonmitigator (Tc Tf y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam * y

theorem payoffNonmitigator_def :
    payoffNonmitigator = fun Tc Tf y : ℝ ↦
      -(1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam * y := by rfl

@[simp]
theorem payoffNonmitigator_apply (Tc Tf y : ℝ) :
    payoffNonmitigator Tc Tf y =
      -(1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam * y := by rfl

/-- Mean population payoff `\bar{E} = x E_M + y E_N` with `y = 1 - x`. -/
noncomputable def meanPayoff (Tc Tf x : ℝ) : ℝ :=
  x * payoffMitigator Tc Tf x + (1 - x) * payoffNonmitigator Tc Tf (1 - x)

theorem meanPayoff_def :
    meanPayoff = fun Tc Tf x : ℝ ↦
      x * payoffMitigator Tc Tf x + (1 - x) * payoffNonmitigator Tc Tf (1 - x) := by rfl

@[simp]
theorem meanPayoff_apply (Tc Tf x : ℝ) :
    meanPayoff Tc Tf x =
      x * payoffMitigator Tc Tf x + (1 - x) * payoffNonmitigator Tc Tf (1 - x) := by rfl

/-- Perceived temperature rise `T_f(t) = \frac{t_f}{t_p} [T(t) - T(t - t_p)]`. -/
noncomputable def perceivedTempRise (T : ℝ → ℝ) (t : ℝ) : ℝ :=
  (tForecastParam / tPastParam) * (T t - T (t - tPastParam))

theorem perceivedTempRise_def :
    perceivedTempRise = fun (T : ℝ → ℝ) (t : ℝ) ↦
      (tForecastParam / tPastParam) * (T t - T (t - tPastParam)) := by rfl

@[simp]
theorem perceivedTempRise_apply (T : ℝ → ℝ) (t : ℝ) :
    perceivedTempRise T t = (tForecastParam / tPastParam) * (T t - T (t - tPastParam)) := by rfl

/-- Replicator dynamics RHS `x (E_M - \bar{E})`. -/
noncomputable def replicatorRhs (Tc Tf x : ℝ) : ℝ :=
  x * (payoffMitigator Tc Tf x - meanPayoff Tc Tf x)

theorem replicatorRhs_def :
    replicatorRhs = fun Tc Tf x : ℝ ↦
      x * (payoffMitigator Tc Tf x - meanPayoff Tc Tf x) := by rfl

@[simp]
theorem replicatorRhs_apply (Tc Tf x : ℝ) :
    replicatorRhs Tc Tf x = x * (payoffMitigator Tc Tf x - meanPayoff Tc Tf x) := by rfl

/-- Interior steady-state mitigation equilibrium `x^*(T_c) = 1 - 2.5 / (1 + \exp(3 T_c))`. -/
noncomputable def steadyMitigatorEq (Tc : ℝ) : ℝ :=
  1 - (5 / 2 : ℝ) / (1 + Real.exp (3 * Tc))

theorem steadyMitigatorEq_def :
    steadyMitigatorEq = fun Tc : ℝ ↦ 1 - (5 / 2 : ℝ) / (1 + Real.exp (3 * Tc)) := by rfl

@[simp]
theorem steadyMitigatorEq_apply (Tc : ℝ) :
    steadyMitigatorEq Tc = 1 - (5 / 2 : ℝ) / (1 + Real.exp (3 * Tc)) := by rfl

/-! ### Coupled Social-Climate System -/

/-- Nullcline factor
`h(v, x, T_v) = 2 (1 - v) (0.2 + 0.4 x) [1 - 0.01 (T_v - 23 - 5 v)^2] - 0.2`. -/
noncomputable def coupledForestFactor (Tv v x : ℝ) : ℝ :=
  2 * (1 - v) * mitigationFactor x * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) - 1 / 5

theorem coupledForestFactor_def :
    coupledForestFactor = fun Tv v x : ℝ ↦
      2 * (1 - v) * mitigationFactor x * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) -
        1 / 5 := by rfl

@[simp]
theorem coupledForestFactor_apply (Tv v x : ℝ) :
    coupledForestFactor Tv v x =
      2 * (1 - v) * mitigationFactor x * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) -
        1 / 5 := by rfl

/-- Coupled vegetation RHS `dv/dt = v \cdot h(v, x, T_v)`. -/
noncomputable def coupledVegetationRhs (Tv v x : ℝ) : ℝ :=
  v * coupledForestFactor Tv v x

theorem coupledVegetationRhs_def :
    coupledVegetationRhs = fun Tv v x : ℝ ↦ v * coupledForestFactor Tv v x := by rfl

@[simp]
theorem coupledVegetationRhs_apply (Tv v x : ℝ) :
    coupledVegetationRhs Tv v x = v * coupledForestFactor Tv v x := by rfl

/-- Coupled mitigation RHS with current vegetation `v` and delayed vegetation `v_del`:
`dx/dt = x (1 - x) [2 x - 2 + 5 / (1 + \exp(-3 (-7.5 v + 7.5 v_{del} - T_c)))]`. -/
noncomputable def coupledMitigationRhs (Tc x v v_del : ℝ) : ℝ :=
  x * (1 - x) *
    (2 * x - 2 + 5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * v_del - Tc))))

theorem coupledMitigationRhs_def :
    coupledMitigationRhs = fun Tc x v v_del : ℝ ↦
      x * (1 - x) *
        (2 * x - 2 +
          5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * v_del - Tc)))) := by rfl

@[simp]
theorem coupledMitigationRhs_apply (Tc x v v_del : ℝ) :
    coupledMitigationRhs Tc x v v_del =
      x * (1 - x) *
        (2 * x - 2 +
          5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * v_del - Tc)))) := by rfl

/-- Steady-state coupled vector field `(v, x) \mapsto (v \cdot h(v,x,T_v), dx/dt|_{v_{del}=v})`. -/
noncomputable def coupledSteadyField (Tv Tc : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (coupledVegetationRhs Tv p.1 p.2, coupledMitigationRhs Tc p.2 p.1 p.1)

theorem coupledSteadyField_def :
    coupledSteadyField = fun Tv Tc : ℝ ↦ fun p : ℝ × ℝ ↦
      (coupledVegetationRhs Tv p.1 p.2, coupledMitigationRhs Tc p.2 p.1 p.1) := by rfl

@[simp]
theorem coupledSteadyField_apply (Tv Tc : ℝ) (p : ℝ × ℝ) :
    coupledSteadyField Tv Tc p =
      (coupledVegetationRhs Tv p.1 p.2, coupledMitigationRhs Tc p.2 p.1 p.1) := by rfl

/-- Effective level `1 / (2 + 4 x)` such that `h(v, x, T_v) = 0 \iff \phi(v, T_v) = 1 / (2 + 4 x)`
for `x \in [0, 1]`. -/
noncomputable def mitigationThreshold (x : ℝ) : ℝ := 1 / (2 + 4 * x)

theorem mitigationThreshold_def :
    mitigationThreshold = fun x : ℝ ↦ (1 : ℝ) / (2 + 4 * x) := by rfl

@[simp]
theorem mitigationThreshold_apply (x : ℝ) :
    mitigationThreshold x = (1 : ℝ) / (2 + 4 * x) := by rfl

/-- Equilibrium predicate in `[0, 1] \times [0, 1]` for `(x, v)` (or `(v, x)`): we store `(v, x)`
as `(v, x) \in [0, 1]^2` with `coupledSteadyField Tv Tc (v, x) = (0, 0)`. -/
def IsCoupledEquilibrium (Tv Tc v x : ℝ) : Prop :=
  v ∈ Icc (0 : ℝ) 1 ∧ x ∈ Icc (0 : ℝ) 1 ∧ coupledSteadyField Tv Tc (v, x) = (0, 0)

theorem isCoupledEquilibrium_def (Tv Tc v x : ℝ) :
    IsCoupledEquilibrium Tv Tc v x =
      (v ∈ Icc (0 : ℝ) 1 ∧ x ∈ Icc (0 : ℝ) 1 ∧ coupledSteadyField Tv Tc (v, x) = (0, 0)) := by rfl

@[simp]
theorem isCoupledEquilibrium_iff {Tv Tc v x : ℝ} :
    IsCoupledEquilibrium Tv Tc v x ↔
      v ∈ Icc (0 : ℝ) 1 ∧ x ∈ Icc (0 : ℝ) 1 ∧ coupledSteadyField Tv Tc (v, x) = (0, 0) := by
  exact Iff.rfl

/-! ### Coupled Delay-Differential Trajectory and Asymptotic Regimes -/

/-- Coupled trajectory `(v, x) : ℝ → ℝ × ℝ` starting from `(v₀, x₀)`:
- On the pre-history interval `[0, 10]`, `v` solves the uncoupled forest dieback ODE
  `dv/dt = uncoupledRhs T_v v` and `x(t) = x₀` is held constant (`[0, 10]` computes the
  temperature history for the first 10 years, `elsarticle-template-num.tex:347`).
- On `[10, \infty)`, `(v, x)` solves the autonomous nonlinear DDE system
  `(dv/dt, dx/dt) = (coupledVegetationRhs T_v (v t) (x t),
                     coupledMitigationRhs T_c (x t) (v t) (v (t - 10)))`. -/
def IsCoupledTrajectory (Tv Tc v₀ x₀ : ℝ) (v x : ℝ → ℝ) : Prop :=
  v 0 = v₀ ∧
  x 0 = x₀ ∧
  ContinuousOn v (Ici 0) ∧
  ContinuousOn x (Ici 0) ∧
  (∀ t ∈ Icc (0 : ℝ) 10, HasDerivWithinAt v (uncoupledRhs Tv (v t)) (Icc 0 10) t ∧ x t = x₀) ∧
  (∀ t ∈ Ici (10 : ℝ),
    HasDerivWithinAt v (coupledVegetationRhs Tv (v t) (x t)) (Ici 10) t ∧
    HasDerivWithinAt x (coupledMitigationRhs Tc (x t) (v t) (v (t - 10))) (Ici 10) t)

theorem isCoupledTrajectory_def (Tv Tc v₀ x₀ : ℝ) (v x : ℝ → ℝ) :
    IsCoupledTrajectory Tv Tc v₀ x₀ v x =
      (v 0 = v₀ ∧
       x 0 = x₀ ∧
       ContinuousOn v (Ici 0) ∧
       ContinuousOn x (Ici 0) ∧
       (∀ t ∈ Icc (0 : ℝ) 10,
         HasDerivWithinAt v (uncoupledRhs Tv (v t)) (Icc 0 10) t ∧ x t = x₀) ∧
       (∀ t ∈ Ici (10 : ℝ),
         HasDerivWithinAt v (coupledVegetationRhs Tv (v t) (x t)) (Ici 10) t ∧
         HasDerivWithinAt x (coupledMitigationRhs Tc (x t) (v t) (v (t - 10))) (Ici 10) t)) := by
  rfl

@[simp]
theorem isCoupledTrajectory_iff {Tv Tc v₀ x₀ : ℝ} {v x : ℝ → ℝ} :
    IsCoupledTrajectory Tv Tc v₀ x₀ v x ↔
      v 0 = v₀ ∧
      x 0 = x₀ ∧
      ContinuousOn v (Ici 0) ∧
      ContinuousOn x (Ici 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 10,
        HasDerivWithinAt v (uncoupledRhs Tv (v t)) (Icc 0 10) t ∧ x t = x₀) ∧
      (∀ t ∈ Ici (10 : ℝ),
        HasDerivWithinAt v (coupledVegetationRhs Tv (v t) (x t)) (Ici 10) t ∧
        HasDerivWithinAt x (coupledMitigationRhs Tc (x t) (v t) (v (t - 10))) (Ici 10) t) := by
  exact Iff.rfl

/-- Asymptotic "Barren" outcome: `v(t) \to 0` and `x(t) \to 0` as `t \to \infty`. -/
def IsBarrenOutcome (v x : ℝ → ℝ) : Prop :=
  Filter.Tendsto v Filter.atTop (nhds 0) ∧ Filter.Tendsto x Filter.atTop (nhds 0)

theorem isBarrenOutcome_def (v x : ℝ → ℝ) :
    IsBarrenOutcome v x =
      (Filter.Tendsto v Filter.atTop (nhds 0) ∧ Filter.Tendsto x Filter.atTop (nhds 0)) := by rfl

@[simp]
theorem isBarrenOutcome_iff {v x : ℝ → ℝ} :
    IsBarrenOutcome v x ↔
      Filter.Tendsto v Filter.atTop (nhds 0) ∧ Filter.Tendsto x Filter.atTop (nhds 0) := by
  exact Iff.rfl

/-- Asymptotic "Brown" outcome: `v(t) \to 0` and `x(t) \to 1` as `t \to \infty`. -/
def IsBrownOutcome (v x : ℝ → ℝ) : Prop :=
  Filter.Tendsto v Filter.atTop (nhds 0) ∧ Filter.Tendsto x Filter.atTop (nhds 1)

theorem isBrownOutcome_def (v x : ℝ → ℝ) :
    IsBrownOutcome v x =
      (Filter.Tendsto v Filter.atTop (nhds 0) ∧ Filter.Tendsto x Filter.atTop (nhds 1)) := by rfl

@[simp]
theorem isBrownOutcome_iff {v x : ℝ → ℝ} :
    IsBrownOutcome v x ↔
      Filter.Tendsto v Filter.atTop (nhds 0) ∧ Filter.Tendsto x Filter.atTop (nhds 1) := by
  exact Iff.rfl

/-- Asymptotic "Green" outcome: `v(t) \to v_* > 0` and `x(t) \to 1` as `t \to \infty`. -/
def IsGreenOutcome (v x : ℝ → ℝ) : Prop :=
  (∃ v_star : ℝ, 0 < v_star ∧ Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
    Filter.Tendsto x Filter.atTop (nhds 1)

theorem isGreenOutcome_def (v x : ℝ → ℝ) :
    IsGreenOutcome v x =
      ((∃ v_star : ℝ, 0 < v_star ∧ Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
        Filter.Tendsto x Filter.atTop (nhds 1)) := by rfl

@[simp]
theorem isGreenOutcome_iff {v x : ℝ → ℝ} :
    IsGreenOutcome v x ↔
      (∃ v_star : ℝ, 0 < v_star ∧ Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
        Filter.Tendsto x Filter.atTop (nhds 1) := by
  exact Iff.rfl

/-- Asymptotic non-mitigator survival ("light violet") outcome: `v(t) \to v_* > 0` and
`x(t) \to 0` as `t \to \infty`. -/
def IsNonMitigatorSurvivalOutcome (v x : ℝ → ℝ) : Prop :=
  (∃ v_star : ℝ, 0 < v_star ∧ Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
    Filter.Tendsto x Filter.atTop (nhds 0)

theorem isNonMitigatorSurvivalOutcome_def (v x : ℝ → ℝ) :
    IsNonMitigatorSurvivalOutcome v x =
      ((∃ v_star : ℝ, 0 < v_star ∧ Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
        Filter.Tendsto x Filter.atTop (nhds 0)) := by rfl

@[simp]
theorem isNonMitigatorSurvivalOutcome_iff {v x : ℝ → ℝ} :
    IsNonMitigatorSurvivalOutcome v x ↔
      (∃ v_star : ℝ, 0 < v_star ∧ Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
        Filter.Tendsto x Filter.atTop (nhds 0) := by
  exact Iff.rfl

end Papers.arxiv_2309_08026

end
