module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.ODE.TravelingWaveWedge.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for the Diffusive Prey–Predator Model with Reproductive Allee Effect

This module defines the reaction kinetics, equilibria, Jacobians, bifurcation thresholds,
spatio-temporal Neumann reaction–diffusion solution predicates, stationary spectral quantities,
and four-dimensional traveling-wave objects studied in Subrata Dey, S Ghorai, and Malay Banerjee,
*Analytical detection of stationary and dynamic patterns in a prey-predator model with
reproductive Allee effect in prey growth* (`arXiv:2302.02582v1`).

All declarations live inside `namespace Papers.arxiv_2302_02582` under a plain `public section`
with explicit `_def` unfolding theorems and `@[simp]` evaluation/characterization lemmas so
downstream proof modules remain insulated from kernel-unfolding cascades.

## Main declarations

* Kinetics & scaling (§1–§2.1): `multiplicativeAlleeGrowth`, `multiplicativeAlleeGrowth_def`,
  `reproductiveAlleeGrowth`, `reproductiveAlleeGrowth_def`, `twoSexAlleeGrowth`,
  `beddingtonDeAngelisResponse`, `dimensionalField`, `reactionF₁`, `reactionF₁_def`,
  `reactionF₂`, `reactionF₂_def`, `temporalField`, `temporalField_def`.
* Nullclines, equilibria, Jacobians & thresholds (§2.1–§2.2): `preyNullcline`,
  `predatorNullcline`, `axialPoly`, `axialPoly_def`, `axialRoot₁`, `axialRoot₁_def`,
  `axialRoot₂`, `axialRoot₂_def`, `trivialEquilibrium`, `axialEquilibrium₁`,
  `axialEquilibrium₂`, `interiorCubic`, `interiorCubic_def`, `predatorEquilibriumCoord`,
  `IsTemporalEquilibrium`, `IsInteriorEquilibrium`, `equilibriumJacobian`,
  `equilibriumJacobian_def`, `coexistenceJacA10`, `coexistenceJacA01`, `coexistenceJacB10`,
  `coexistenceJacB01`, `coexistenceJacobian`, `coexistenceJacobian_def`, `coexistenceTrace`,
  `coexistenceDet`, `saddleNodeThreshold`, `saddleNodeEquilibrium`, `transcriticalThreshold`,
  `transcriticalPreyCoord`, `transcriticalPreyCoord_def`, `transcriticalEquilibrium`,
  `hopfThresholdExpr`, `spatialStabilityThreshold`.
* Spatio-temporal PDE, steady states & spectral operators (§3–§4):
  `IsClassicalNeumannPDESolution`, `IsNeumannSteadyState`, `IsScalarAlleeSteadyState`,
  `steadyStatePredatorBound`, `neumannEigenvalue`, `modalLinearMatrix`, `modalLinearMatrix_def`,
  `nonexistenceConstA`, `nonexistenceConstB`, `nonexistenceThresholdDStar`,
  `nonexistenceThresholdDStar_def`, `leraySchauderMatrixA`, `leraySchauderMatrixA_def`,
  `dispersionH`, `dispersionRootMinus`, `dispersionRootMinus_def`, `dispersionRootPlus`,
  `dispersionRootPlus_def`, `stationaryLinearMatrixB`, `stationaryLinearMatrixB_def`,
  `stationaryDispersionPoly`.
* Four-dimensional traveling-wave system (§5.1): `travWaveField`, `travWaveField_def`,
  `travWaveEquilibrium₁`, `travWaveEquilibriumCoexist`, `travWaveGrowthRateM`, `minWaveSpeed`,
  `travWaveJacobianE₁`, `travWaveJacobianE₁_def`, `travWaveJacobianCoexist`,
  `travWaveJacobianCoexist_def`.
-/

public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 1. Dimensional and Dimensionless Reaction Kinetics (§1–§2.1) -/

/-- Multiplicative single-species Allee growth rate `r N (1 - N / K) (N / K - θ / K)`
(`main.tex`, equation `(1)` / `\label{sAllee}`). -/
def multiplicativeAlleeGrowth (r K θ N : ℝ) : ℝ :=
  r * N * (1 - N / K) * (N / K - θ / K)

/-- Function-level unfolding of `multiplicativeAlleeGrowth`. -/
theorem multiplicativeAlleeGrowth_def (r K θ : ℝ) :
    multiplicativeAlleeGrowth r K θ = fun N ↦ r * N * (1 - N / K) * (N / K - θ / K) := by rfl

/-- Pointwise evaluation of `multiplicativeAlleeGrowth`. -/
@[simp]
theorem multiplicativeAlleeGrowth_apply (r K θ N : ℝ) :
    multiplicativeAlleeGrowth r K θ N = r * N * (1 - N / K) * (N / K - θ / K) := by rfl

/-- Reproductive Allee single-species growth rate `a N² (b - N) - c N`
(`main.tex`, equation `(3)` / `\label{Allee2}`). -/
def reproductiveAlleeGrowth (a b c N : ℝ) : ℝ :=
  a * N ^ 2 * (b - N) - c * N

/-- Function-level unfolding of `reproductiveAlleeGrowth`. -/
theorem reproductiveAlleeGrowth_def (a b c : ℝ) :
    reproductiveAlleeGrowth a b c = fun N ↦ a * N ^ 2 * (b - N) - c * N := by rfl

/-- Pointwise evaluation of `reproductiveAlleeGrowth`. -/
@[simp]
theorem reproductiveAlleeGrowth_apply (a b c N : ℝ) :
    reproductiveAlleeGrowth a b c N = a * N ^ 2 * (b - N) - c * N := by rfl

/-- Two-sex equal-sex-ratio growth parameterization `R₁ N² (1 - N / K₁) - c N`
(`main.tex`, equation `(4)` / `\label{Bz2}`). -/
def twoSexAlleeGrowth (R₁ K₁ c N : ℝ) : ℝ :=
  R₁ * N ^ 2 * (1 - N / K₁) - c * N

/-- Pointwise evaluation of `twoSexAlleeGrowth`. -/
@[simp]
theorem twoSexAlleeGrowth_apply (R₁ K₁ c N : ℝ) :
    twoSexAlleeGrowth R₁ K₁ c N = R₁ * N ^ 2 * (1 - N / K₁) - c * N := by rfl

/-- Beddington–DeAngelis functional response `m N / (p + N + q P)`
(`main.tex`, equation `(5)` / `\label{Beddington}`). -/
def beddingtonDeAngelisResponse (m p q N P : ℝ) : ℝ :=
  m * N / (p + N + q * P)

/-- Pointwise evaluation of `beddingtonDeAngelisResponse`. -/
@[simp]
theorem beddingtonDeAngelisResponse_apply (m p q N P : ℝ) :
    beddingtonDeAngelisResponse m p q N P = m * N / (p + N + q * P) := by rfl

/-- Dimensional prey–predator vector field `(dN/dT, dP/dT)` (`main.tex`, equation `(6)`). -/
def dimensionalField (a b c d e m p q : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (a * z.1 ^ 2 * (b - z.1) - c * z.1 - m * z.1 * z.2 / (p + z.1 + q * z.2),
   e * m * z.1 * z.2 / (p + z.1 + q * z.2) - d * z.2)

/-- Pointwise evaluation of `dimensionalField`. -/
@[simp]
theorem dimensionalField_apply (a b c d e m p q : ℝ) (z : ℝ × ℝ) :
    dimensionalField a b c d e m p q z =
      (a * z.1 ^ 2 * (b - z.1) - c * z.1 - m * z.1 * z.2 / (p + z.1 + q * z.2),
       e * m * z.1 * z.2 / (p + z.1 + q * z.2) - d * z.2) := by rfl

/-- Dimensionless prey reaction function `F₁(u, v) = (σ u² (1 - u) - η u) - u v / (α + u + β v)`
(`main.tex`, equation `(7a)`). -/
def reactionF₁ (σ η α β u v : ℝ) : ℝ :=
  (σ * u ^ 2 * (1 - u) - η * u) - u * v / (α + u + β * v)

/-- Function-level unfolding of `reactionF₁`. -/
theorem reactionF₁_def (σ η α β : ℝ) :
    reactionF₁ σ η α β =
      fun u v ↦ (σ * u ^ 2 * (1 - u) - η * u) - u * v / (α + u + β * v) := by rfl

/-- Pointwise evaluation of `reactionF₁`. -/
@[simp]
theorem reactionF₁_apply (σ η α β u v : ℝ) :
    reactionF₁ σ η α β u v =
      (σ * u ^ 2 * (1 - u) - η * u) - u * v / (α + u + β * v) := by rfl

/-- Dimensionless predator reaction function `F₂(u, v) = γ u v / (α + u + β v) - v`
(`main.tex`, equation `(7b)`). -/
def reactionF₂ (α β γ u v : ℝ) : ℝ :=
  γ * u * v / (α + u + β * v) - v

/-- Function-level unfolding of `reactionF₂`. -/
theorem reactionF₂_def (α β γ : ℝ) :
    reactionF₂ α β γ = fun u v ↦ γ * u * v / (α + u + β * v) - v := by rfl

/-- Pointwise evaluation of `reactionF₂`. -/
@[simp]
theorem reactionF₂_apply (α β γ u v : ℝ) :
    reactionF₂ α β γ u v = γ * u * v / (α + u + β * v) - v := by rfl

/-- Dimensionless planar ODE vector field `F(u, v) = (F₁(u, v), F₂(u, v))`
(`main.tex`, system `(7)` / `\label{ode}`). -/
def temporalField (σ η α β γ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (reactionF₁ σ η α β z.1 z.2, reactionF₂ α β γ z.1 z.2)

/-- Function-level unfolding of `temporalField`. -/
theorem temporalField_def (σ η α β γ : ℝ) :
    temporalField σ η α β γ =
      fun z ↦ (reactionF₁ σ η α β z.1 z.2, reactionF₂ α β γ z.1 z.2) := by rfl

/-- Pointwise evaluation of `temporalField`. -/
@[simp]
theorem temporalField_apply (σ η α β γ : ℝ) (z : ℝ × ℝ) :
    temporalField σ η α β γ z =
      (reactionF₁ σ η α β z.1 z.2, reactionF₂ α β γ z.1 z.2) := by rfl

/-! ### 2. Nullclines, Equilibria, Jacobians, and Bifurcation Thresholds (§2.1–§2.2) -/

/-- Nontrivial prey nullcline function `f₁(u, v) = σ u (1 - u) - η - v / (α + u + β v)`
(`main.tex`, equation `(9)` / `\label{predator nullcline}`). -/
def preyNullcline (σ η α β u v : ℝ) : ℝ :=
  σ * u * (1 - u) - η - v / (α + u + β * v)

/-- Pointwise evaluation of `preyNullcline`. -/
@[simp]
theorem preyNullcline_apply (σ η α β u v : ℝ) :
    preyNullcline σ η α β u v = σ * u * (1 - u) - η - v / (α + u + β * v) := by rfl

/-- Nontrivial predator nullcline function `f₂(u, v) = γ u / (α + u + β v) - 1`
(`main.tex`, equation `(9)` / `\label{predator nullcline}`). -/
def predatorNullcline (α β γ u v : ℝ) : ℝ :=
  γ * u / (α + u + β * v) - 1

/-- Pointwise evaluation of `predatorNullcline`. -/
@[simp]
theorem predatorNullcline_apply (α β γ u v : ℝ) :
    predatorNullcline α β γ u v = γ * u / (α + u + β * v) - 1 := by rfl

/-- Axial quadratic polynomial `P(u) = σ u (1 - u) - η` (`main.tex`, line 170). -/
def axialPoly (σ η u : ℝ) : ℝ :=
  σ * u * (1 - u) - η

/-- Function-level unfolding of `axialPoly`. -/
theorem axialPoly_def (σ η : ℝ) :
    axialPoly σ η = fun u ↦ σ * u * (1 - u) - η := by rfl

/-- Pointwise evaluation of `axialPoly`. -/
@[simp]
theorem axialPoly_apply (σ η u : ℝ) :
    axialPoly σ η u = σ * u * (1 - u) - η := by rfl

/-- Upper axial prey equilibrium coordinate `u₁ = (σ + √(σ² - 4 σ η)) / (2 σ)`
(`main.tex`, equation `(8)` / `\label{axialexpre}`). -/
def axialRoot₁ (σ η : ℝ) : ℝ :=
  (σ + Real.sqrt (σ ^ 2 - 4 * σ * η)) / (2 * σ)

/-- Definitional unfolding of `axialRoot₁`. -/
theorem axialRoot₁_def (σ η : ℝ) :
    axialRoot₁ σ η = (σ + Real.sqrt (σ ^ 2 - 4 * σ * η)) / (2 * σ) := by rfl

/-- Lower axial prey equilibrium coordinate (Allee threshold)
`u₂ = (σ - √(σ² - 4 σ η)) / (2 σ)` (`main.tex`, equation `(8)` / `\label{axialexpre}`). -/
def axialRoot₂ (σ η : ℝ) : ℝ :=
  (σ - Real.sqrt (σ ^ 2 - 4 * σ * η)) / (2 * σ)

/-- Definitional unfolding of `axialRoot₂`. -/
theorem axialRoot₂_def (σ η : ℝ) :
    axialRoot₂ σ η = (σ - Real.sqrt (σ ^ 2 - 4 * σ * η)) / (2 * σ) := by rfl

/-- Trivial extinction equilibrium `E₀ = (0, 0)`. -/
def trivialEquilibrium : ℝ × ℝ := (0, 0)

/-- Evaluation of `trivialEquilibrium`. -/
@[simp]
theorem trivialEquilibrium_eq : trivialEquilibrium = (0, 0) := by rfl

/-- Upper axial equilibrium `E₁ = (u₁, 0)`. -/
def axialEquilibrium₁ (σ η : ℝ) : ℝ × ℝ := (axialRoot₁ σ η, 0)

/-- Evaluation of `axialEquilibrium₁`. -/
@[simp]
theorem axialEquilibrium₁_eq (σ η : ℝ) : axialEquilibrium₁ σ η = (axialRoot₁ σ η, 0) := by rfl

/-- Lower axial equilibrium `E₂ = (u₂, 0)`. -/
def axialEquilibrium₂ (σ η : ℝ) : ℝ × ℝ := (axialRoot₂ σ η, 0)

/-- Evaluation of `axialEquilibrium₂`. -/
@[simp]
theorem axialEquilibrium₂_eq (σ η : ℝ) : axialEquilibrium₂ σ η = (axialRoot₂ σ η, 0) := by rfl

/-- Interior-equilibrium cubic `Q(u) = σ γ β u³ - σ γ β u² + (β η γ + γ - 1) u - α`
(`main.tex`, line 187). -/
def interiorCubic (α β γ σ η u : ℝ) : ℝ :=
  σ * γ * β * u ^ 3 - σ * γ * β * u ^ 2 + (β * η * γ + γ - 1) * u - α

/-- Function-level unfolding of `interiorCubic`. -/
theorem interiorCubic_def (α β γ σ η : ℝ) :
    interiorCubic α β γ σ η =
      fun u ↦ σ * γ * β * u ^ 3 - σ * γ * β * u ^ 2 + (β * η * γ + γ - 1) * u - α := by rfl

/-- Pointwise evaluation of `interiorCubic`. -/
@[simp]
theorem interiorCubic_apply (α β γ σ η u : ℝ) :
    interiorCubic α β γ σ η u =
      σ * γ * β * u ^ 3 - σ * γ * β * u ^ 2 + (β * η * γ + γ - 1) * u - α := by rfl

/-- Predator coordinate `v_* = (γ u_* - α - u_*) / β` along the nontrivial predator nullcline
(`main.tex`, line 192). -/
def predatorEquilibriumCoord (α β γ u : ℝ) : ℝ :=
  (γ * u - α - u) / β

/-- Pointwise evaluation of `predatorEquilibriumCoord`. -/
@[simp]
theorem predatorEquilibriumCoord_apply (α β γ u : ℝ) :
    predatorEquilibriumCoord α β γ u = (γ * u - α - u) / β := by rfl

/-- Predicate that `E = (u, v)` is a nonnegative equilibrium of `temporalField`. -/
def IsTemporalEquilibrium (σ η α β γ : ℝ) (E : ℝ × ℝ) : Prop :=
  0 ≤ E.1 ∧ 0 ≤ E.2 ∧ temporalField σ η α β γ E = (0, 0)

/-- Characterization of `IsTemporalEquilibrium`. -/
@[simp]
theorem isTemporalEquilibrium_iff (σ η α β γ : ℝ) (E : ℝ × ℝ) :
    IsTemporalEquilibrium σ η α β γ E ↔
      0 ≤ E.1 ∧ 0 ≤ E.2 ∧ temporalField σ η α β γ E = (0, 0) := by rfl

/-- Predicate that `E = (u_*, v_*)` is a strictly positive coexistence equilibrium (`E_*`). -/
def IsInteriorEquilibrium (σ η α β γ : ℝ) (E : ℝ × ℝ) : Prop :=
  0 < E.1 ∧ 0 < E.2 ∧ temporalField σ η α β γ E = (0, 0)

/-- Characterization of `IsInteriorEquilibrium`. -/
@[simp]
theorem isInteriorEquilibrium_iff (σ η α β γ : ℝ) (E : ℝ × ℝ) :
    IsInteriorEquilibrium σ η α β γ E ↔
      0 < E.1 ∧ 0 < E.2 ∧ temporalField σ η α β γ E = (0, 0) := by rfl

/-- General Jacobian matrix `J(E)` of the temporal system at `(u, v)`
(`main.tex`, equation `(10)` / `\label{jaco}`). -/
def equilibriumJacobian (σ η α β γ u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ * u * (2 - 3 * u) - η - v / (α + u + β * v) + u * v / (α + u + β * v) ^ 2,
     -(u * (α + u) / (α + u + β * v) ^ 2);
     γ * v * (α + β * v) / (α + u + β * v) ^ 2,
     γ * u / (α + u + β * v) - γ * u * v * β / (α + u + β * v) ^ 2 - 1]

/-- Unfolding of `equilibriumJacobian`. -/
theorem equilibriumJacobian_def (σ η α β γ u v : ℝ) :
    equilibriumJacobian σ η α β γ u v =
      !![σ * u * (2 - 3 * u) - η - v / (α + u + β * v) + u * v / (α + u + β * v) ^ 2,
         -(u * (α + u) / (α + u + β * v) ^ 2);
         γ * v * (α + β * v) / (α + u + β * v) ^ 2,
         γ * u / (α + u + β * v) - γ * u * v * β / (α + u + β * v) ^ 2 - 1] := by rfl

/-- Entry `a₁₀` of the coexistence Jacobian `J(E_*)` (`main.tex`, equation `(11)`). -/
def coexistenceJacA10 (σ α β uStar vStar : ℝ) : ℝ :=
  -uStar * (2 * uStar - 1) * σ + vStar / (β * vStar + α + uStar) ^ 2

/-- Entry `a₁₀` evaluation (`-u_* (2 u_* - 1) σ + v_* / (β v_* + α + u_*)²`). -/
@[simp]
theorem coexistenceJacA10_apply (σ α β uStar vStar : ℝ) :
    coexistenceJacA10 σ α β uStar vStar =
      -uStar * (2 * uStar - 1) * σ + vStar / (β * vStar + α + uStar) ^ 2 := by rfl

/-- Entry `a₀₁` of the coexistence Jacobian `J(E_*)` (`main.tex`, equation `(11)`). -/
def coexistenceJacA01 (α β uStar vStar : ℝ) : ℝ :=
  -(uStar * (α + uStar) / (β * vStar + α + uStar) ^ 2)

/-- Pointwise evaluation of `coexistenceJacA01`. -/
@[simp]
theorem coexistenceJacA01_apply (α β uStar vStar : ℝ) :
    coexistenceJacA01 α β uStar vStar =
      -(uStar * (α + uStar) / (β * vStar + α + uStar) ^ 2) := by rfl

/-- Entry `b₁₀` of the coexistence Jacobian `J(E_*)` (`main.tex`, equation `(11)`). -/
def coexistenceJacB10 (α β γ uStar vStar : ℝ) : ℝ :=
  γ * vStar * (β * vStar + α) / (β * vStar + α + uStar) ^ 2

/-- Pointwise evaluation of `coexistenceJacB10`. -/
@[simp]
theorem coexistenceJacB10_apply (α β γ uStar vStar : ℝ) :
    coexistenceJacB10 α β γ uStar vStar =
      γ * vStar * (β * vStar + α) / (β * vStar + α + uStar) ^ 2 := by rfl

/-- Entry `b₀₁` of the coexistence Jacobian `J(E_*)` (`main.tex`, equation `(11)`). -/
def coexistenceJacB01 (α β uStar vStar : ℝ) : ℝ :=
  -(β * vStar / (β * vStar + α + uStar))

/-- Pointwise evaluation of `coexistenceJacB01`. -/
@[simp]
theorem coexistenceJacB01_apply (α β uStar vStar : ℝ) :
    coexistenceJacB01 α β uStar vStar = -(β * vStar / (β * vStar + α + uStar)) := by rfl

/-- Reduced coexistence Jacobian matrix `J(E_*)` (`main.tex`, equation `(11)` / `\label{jacoh}`). -/
def coexistenceJacobian (σ α β γ uStar vStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![coexistenceJacA10 σ α β uStar vStar, coexistenceJacA01 α β uStar vStar;
     coexistenceJacB10 α β γ uStar vStar, coexistenceJacB01 α β uStar vStar]

/-- Unfolding of `coexistenceJacobian`. -/
theorem coexistenceJacobian_def (σ α β γ uStar vStar : ℝ) :
    coexistenceJacobian σ α β γ uStar vStar =
      !![coexistenceJacA10 σ α β uStar vStar, coexistenceJacA01 α β uStar vStar;
         coexistenceJacB10 α β γ uStar vStar, coexistenceJacB01 α β uStar vStar] := by rfl

/-- Trace `T = tr(J(E_*))` of the coexistence Jacobian (`main.tex`, line 229). -/
def coexistenceTrace (σ α β uStar vStar : ℝ) : ℝ :=
  coexistenceJacA10 σ α β uStar vStar + coexistenceJacB01 α β uStar vStar

/-- Pointwise evaluation of `coexistenceTrace`. -/
@[simp]
theorem coexistenceTrace_apply (σ α β uStar vStar : ℝ) :
    coexistenceTrace σ α β uStar vStar =
      coexistenceJacA10 σ α β uStar vStar + coexistenceJacB01 α β uStar vStar := by rfl

/-- Determinant `D = det(J(E_*))` of the coexistence Jacobian (`main.tex`, line 229). -/
def coexistenceDet (σ α β γ uStar vStar : ℝ) : ℝ :=
  coexistenceJacA10 σ α β uStar vStar * coexistenceJacB01 α β uStar vStar -
    coexistenceJacA01 α β uStar vStar * coexistenceJacB10 α β γ uStar vStar

/-- Pointwise evaluation of `coexistenceDet`. -/
@[simp]
theorem coexistenceDet_apply (σ α β γ uStar vStar : ℝ) :
    coexistenceDet σ α β γ uStar vStar =
      coexistenceJacA10 σ α β uStar vStar * coexistenceJacB01 α β uStar vStar -
        coexistenceJacA01 α β uStar vStar * coexistenceJacB10 α β γ uStar vStar := by rfl

/-- Saddle-node bifurcation threshold `σ_SN = 4 η` (`main.tex`, §2.2.1, line 238). -/
def saddleNodeThreshold (η : ℝ) : ℝ := 4 * η

/-- Pointwise evaluation of `saddleNodeThreshold`. -/
@[simp]
theorem saddleNodeThreshold_apply (η : ℝ) : saddleNodeThreshold η = 4 * η := by rfl

/-- Degenerate axial saddle-node equilibrium `E_SN = (1 / 2, 0)` (`main.tex`, line 239). -/
def saddleNodeEquilibrium : ℝ × ℝ := (1 / 2, 0)

/-- Evaluation of `saddleNodeEquilibrium`. -/
@[simp]
theorem saddleNodeEquilibrium_eq : saddleNodeEquilibrium = (1 / 2, 0) := by rfl

/-- Transcritical bifurcation threshold `σ_TC = η (γ - 1)² / (α (γ - α - 1))`
(`main.tex`, §2.2.2, line 260). -/
def transcriticalThreshold (α γ η : ℝ) : ℝ :=
  η * (γ - 1) ^ 2 / (α * (γ - α - 1))

/-- Pointwise evaluation of `transcriticalThreshold`. -/
@[simp]
theorem transcriticalThreshold_apply (α γ η : ℝ) :
    transcriticalThreshold α γ η = η * (γ - 1) ^ 2 / (α * (γ - α - 1)) := by rfl

/-- Transcritical axial prey coordinate `u_TC = axialRoot₂ σ_TC η` (`main.tex`, line 262). -/
def transcriticalPreyCoord (α γ η : ℝ) : ℝ :=
  axialRoot₂ (transcriticalThreshold α γ η) η

/-- Unfolding of `transcriticalPreyCoord`. -/
theorem transcriticalPreyCoord_def (α γ η : ℝ) :
    transcriticalPreyCoord α γ η = axialRoot₂ (transcriticalThreshold α γ η) η := by rfl

/-- Transcritical axial equilibrium `E_TC = (u_TC, 0)` (`main.tex`, line 260). -/
def transcriticalEquilibrium (α γ η : ℝ) : ℝ × ℝ :=
  (transcriticalPreyCoord α γ η, 0)

/-- Evaluation of `transcriticalEquilibrium`. -/
@[simp]
theorem transcriticalEquilibrium_eq (α γ η : ℝ) :
    transcriticalEquilibrium α γ η = (transcriticalPreyCoord α γ η, 0) := by rfl

/-- Implicit Hopf threshold expression
`σ_H = (1 - v_* β² - (α + u_*) β) v_* / (γ² u_*³ (2 u_* - 1))` (`main.tex`, §2.2.3, line 315). -/
def hopfThresholdExpr (α β γ uStar vStar : ℝ) : ℝ :=
  (1 - vStar * β ^ 2 - (α + uStar) * β) * vStar / (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1))

/-- Pointwise evaluation of `hopfThresholdExpr`. -/
@[simp]
theorem hopfThresholdExpr_apply (α β γ uStar vStar : ℝ) :
    hopfThresholdExpr α β γ uStar vStar =
      (1 - vStar * β ^ 2 - (α + uStar) * β) * vStar /
        (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1)) := by rfl

/-- Homogeneous reaction–diffusion stability threshold
`σ_S = v_* / (γ² u_*³ (2 u_* - 1))` (`main.tex`, Theorem 4(c), line 449). -/
def spatialStabilityThreshold (γ uStar vStar : ℝ) : ℝ :=
  vStar / (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1))

/-- Pointwise evaluation of `spatialStabilityThreshold`. -/
@[simp]
theorem spatialStabilityThreshold_apply (γ uStar vStar : ℝ) :
    spatialStabilityThreshold γ uStar vStar =
      vStar / (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1)) := by rfl

/-! ### 3. Spatio-Temporal PDE, Steady States, and Spectral Operators (§3–§4) -/

/-- Classical `C^{2,1}` global solution `(u, v)` of the one-dimensional Neumann reaction–diffusion
system `u_t = u_{xx} + F₁(u, v)`, `v_t = d v_{xx} + F₂(u, v)` on `[0, L] × [0, ∞)` with no-flux
boundary conditions (`main.tex`, system `(12)` / `\label{pde}`; correcting the display typo `u_{xx}`
in `(12b)` to `v_{xx}`). -/
structure IsClassicalNeumannPDESolution (σ η α β γ d L : ℝ) (u v : ℝ → ℝ → ℝ) : Prop where
  u_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0)
  v_cont : ContinuousOn (Function.uncurry v) (Icc 0 L ×ˢ Ici 0)
  u_time_diff : ∀ t > 0, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun s ↦ u x s) t
  v_time_diff : ∀ t > 0, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun s ↦ v x s) t
  u_space_c2 : ∀ t > 0, ContDiffOn ℝ 2 (fun y ↦ u y t) (Icc 0 L)
  v_space_c2 : ∀ t > 0, ContDiffOn ℝ 2 (fun y ↦ v y t) (Icc 0 L)
  u_pde : ∀ t > 0, ∀ x ∈ Ioo 0 L,
    deriv (fun s ↦ u x s) t =
      deriv (deriv (fun y ↦ u y t)) x + reactionF₁ σ η α β (u x t) (v x t)
  v_pde : ∀ t > 0, ∀ x ∈ Ioo 0 L,
    deriv (fun s ↦ v x s) t =
      d * deriv (deriv (fun y ↦ v y t)) x + reactionF₂ α β γ (u x t) (v x t)
  u_neumann : ∀ t > 0,
    derivWithin (fun y ↦ u y t) (Icc 0 L) 0 = 0 ∧
      derivWithin (fun y ↦ u y t) (Icc 0 L) L = 0
  v_neumann : ∀ t > 0,
    derivWithin (fun y ↦ v y t) (Icc 0 L) 0 = 0 ∧
      derivWithin (fun y ↦ v y t) (Icc 0 L) L = 0

/-- Classical `C²` solution `(u, v)` of the stationary Neumann system
`u'' + F₁(u, v) = 0`, `d v'' + F₂(u, v) = 0` on `[0, L]` (`main.tex`, equation `(14)` /
`\label{PSS}`). -/
structure IsNeumannSteadyState (σ η α β γ d L : ℝ) (u v : ℝ → ℝ) : Prop where
  u_c2 : ContDiffOn ℝ 2 u (Icc 0 L)
  v_c2 : ContDiffOn ℝ 2 v (Icc 0 L)
  u_eq : ∀ x ∈ Ioo 0 L, deriv (deriv u) x + reactionF₁ σ η α β (u x) (v x) = 0
  v_eq : ∀ x ∈ Ioo 0 L, d * deriv (deriv v) x + reactionF₂ α β γ (u x) (v x) = 0
  u_neumann : derivWithin u (Icc 0 L) 0 = 0 ∧ derivWithin u (Icc 0 L) L = 0
  v_neumann : derivWithin v (Icc 0 L) 0 = 0 ∧ derivWithin v (Icc 0 L) L = 0

/-- Classical `C²` scalar Allee Neumann steady state solving
`u'' + (σ u² (1 - u) - η u) = 0` on `(0, L)` with `u'(0) = u'(L) = 0` (`main.tex`, line 355). -/
structure IsScalarAlleeSteadyState (σ η L : ℝ) (u : ℝ → ℝ) : Prop where
  u_c2 : ContDiffOn ℝ 2 u (Icc 0 L)
  u_eq : ∀ x ∈ Ioo 0 L, deriv (deriv u) x + (σ * u x ^ 2 * (1 - u x) - η * u x) = 0
  u_neumann : derivWithin u (Icc 0 L) 0 = 0 ∧ derivWithin u (Icc 0 L) L = 0

/-- Claimed steady-state predator constant `M^* = γ u₁ (σ / 4 - η)` (`main.tex`, Proposition 1,
line 516). -/
def steadyStatePredatorBound (σ η γ : ℝ) : ℝ :=
  γ * axialRoot₁ σ η * (σ / 4 - η)

/-- Pointwise evaluation of `steadyStatePredatorBound`. -/
@[simp]
theorem steadyStatePredatorBound_apply (σ η γ : ℝ) :
    steadyStatePredatorBound σ η γ = γ * axialRoot₁ σ η * (σ / 4 - η) := by rfl

/-- One-dimensional Neumann Laplacian eigenvalue `k_j = (j π / L)²` (`main.tex`, line 462). -/
def neumannEigenvalue (L : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) * Real.pi / L) ^ 2

/-- Pointwise evaluation of `neumannEigenvalue`. -/
@[simp]
theorem neumannEigenvalue_apply (L : ℝ) (j : ℕ) :
    neumannEigenvalue L j = ((j : ℝ) * Real.pi / L) ^ 2 := by rfl

/-- Modal linearization matrix `-k_j diag(1, d) + J(E)` on the `j`-th Neumann eigenmode
(`main.tex`, §3.2, line 456). -/
def modalLinearMatrix (σ η α β γ d L u v : ℝ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  equilibriumJacobian σ η α β γ u v -
    !![neumannEigenvalue L j, 0; 0, d * neumannEigenvalue L j]

/-- Unfolding of `modalLinearMatrix`. -/
theorem modalLinearMatrix_def (σ η α β γ d L u v : ℝ) (j : ℕ) :
    modalLinearMatrix σ η α β γ d L u v j =
      equilibriumJacobian σ η α β γ u v -
        !![neumannEigenvalue L j, 0; 0, d * neumannEigenvalue L j] := by rfl

/-- Exact energy constant `A = γ / (2 β) + u₁ / (2 α) + σ u₁ (2 - u₂)` for the Poincaré
nonexistence proof (`main.tex`, line 582 and Appendix A with the leading factor `σ` restored). -/
def nonexistenceConstA (σ η α β γ : ℝ) : ℝ :=
  γ / (2 * β) + axialRoot₁ σ η / (2 * α) +
    σ * axialRoot₁ σ η * (2 - axialRoot₂ σ η)

/-- Pointwise evaluation of `nonexistenceConstA`. -/
@[simp]
theorem nonexistenceConstA_apply (σ η α β γ : ℝ) :
    nonexistenceConstA σ η α β γ =
      γ / (2 * β) + axialRoot₁ σ η / (2 * α) +
        σ * axialRoot₁ σ η * (2 - axialRoot₂ σ η) := by rfl

/-- Energy constant `B = γ / (2 β) + (γ - 1) + u₁ / (2 α)` (`main.tex`, line 582). -/
def nonexistenceConstB (σ η α β γ : ℝ) : ℝ :=
  γ / (2 * β) + (γ - 1) + axialRoot₁ σ η / (2 * α)

/-- Pointwise evaluation of `nonexistenceConstB`. -/
@[simp]
theorem nonexistenceConstB_apply (σ η α β γ : ℝ) :
    nonexistenceConstB σ η α β γ =
      γ / (2 * β) + (γ - 1) + axialRoot₁ σ η / (2 * α) := by rfl

/-- Nonexistence threshold `d^* = max(A, B) / k₁` (`main.tex`, Theorem 5, line 583). -/
def nonexistenceThresholdDStar (σ η α β γ L : ℝ) : ℝ :=
  max (nonexistenceConstA σ η α β γ) (nonexistenceConstB σ η α β γ) /
    neumannEigenvalue L 1

/-- Unfolding of `nonexistenceThresholdDStar`. -/
theorem nonexistenceThresholdDStar_def (σ η α β γ L : ℝ) :
    nonexistenceThresholdDStar σ η α β γ L =
      max (nonexistenceConstA σ η α β γ) (nonexistenceConstB σ η α β γ) /
        neumannEigenvalue L 1 := by rfl

/-- Rescaled steady-state linearization matrix `𝒜 = diag(1, d⁻¹) J(E_*)` (`main.tex`, line 606). -/
def leraySchauderMatrixA (σ α β γ d uStar vStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![coexistenceJacA10 σ α β uStar vStar, coexistenceJacA01 α β uStar vStar;
     d⁻¹ * coexistenceJacB10 α β γ uStar vStar, d⁻¹ * coexistenceJacB01 α β uStar vStar]

/-- Unfolding of `leraySchauderMatrixA`. -/
theorem leraySchauderMatrixA_def (σ α β γ d uStar vStar : ℝ) :
    leraySchauderMatrixA σ α β γ d uStar vStar =
      !![coexistenceJacA10 σ α β uStar vStar, coexistenceJacA01 α β uStar vStar;
         d⁻¹ * coexistenceJacB10 α β γ uStar vStar,
         d⁻¹ * coexistenceJacB01 α β uStar vStar] := by rfl

/-- Modal determinant function `ℋ(k, d) = d⁻¹ (d k² - k (d a₁₀ + b₀₁) + D)` (`main.tex`,
line 607). -/
def dispersionH (a10 a01 b10 b01 k d : ℝ) : ℝ :=
  d⁻¹ * (d * k ^ 2 - k * (d * a10 + b01) + (a10 * b01 - a01 * b10))

/-- Pointwise evaluation of `dispersionH`. -/
@[simp]
theorem dispersionH_apply (a10 a01 b10 b01 k d : ℝ) :
    dispersionH a10 a01 b10 b01 k d =
      d⁻¹ * (d * k ^ 2 - k * (d * a10 + b01) + (a10 * b01 - a01 * b10)) := by rfl

/-- Lower wavenumber root `k_-` of `ℋ(k, d) = 0` (`main.tex`, line 620). -/
def dispersionRootMinus (a10 a01 b10 b01 d : ℝ) : ℝ :=
  ((d * a10 + b01) - Real.sqrt ((d * a10 + b01) ^ 2 - 4 * d * (a10 * b01 - a01 * b10))) /
    (2 * d)

/-- Unfolding of `dispersionRootMinus`. -/
theorem dispersionRootMinus_def (a10 a01 b10 b01 d : ℝ) :
    dispersionRootMinus a10 a01 b10 b01 d =
      ((d * a10 + b01) -
          Real.sqrt ((d * a10 + b01) ^ 2 - 4 * d * (a10 * b01 - a01 * b10))) /
        (2 * d) := by rfl

/-- Upper wavenumber root `k_+` of `ℋ(k, d) = 0` (`main.tex`, line 620). -/
def dispersionRootPlus (a10 a01 b10 b01 d : ℝ) : ℝ :=
  ((d * a10 + b01) + Real.sqrt ((d * a10 + b01) ^ 2 - 4 * d * (a10 * b01 - a01 * b10))) /
    (2 * d)

/-- Unfolding of `dispersionRootPlus`. -/
theorem dispersionRootPlus_def (a10 a01 b10 b01 d : ℝ) :
    dispersionRootPlus a10 a01 b10 b01 d =
      ((d * a10 + b01) +
          Real.sqrt ((d * a10 + b01) ^ 2 - 4 * d * (a10 * b01 - a01 * b10))) /
        (2 * d) := by rfl

/-- Four-dimensional spatial linearization matrix `B` at `(u_*, v_*, 0, 0)` for stationary
continuation (`main.tex`, §4, line 692). -/
def stationaryLinearMatrixB (a10 a01 b10 b01 d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     -a10, -a01, 0, 0;
     -(b10 / d), -(b01 / d), 0, 0]

/-- Unfolding of `stationaryLinearMatrixB`. -/
theorem stationaryLinearMatrixB_def (a10 a01 b10 b01 d : ℝ) :
    stationaryLinearMatrixB a10 a01 b10 b01 d =
      !![0, 0, 1, 0;
         0, 0, 0, 1;
         -a10, -a01, 0, 0;
         -(b10 / d), -(b01 / d), 0, 0] := by rfl

/-- Stationary characteristic quadratic `H(μ) = d μ² + (d a₁₀ + b₀₁) μ + D` in `μ = λ²`
(`main.tex`, equation `(22)` / `\label{nonconsev}`). -/
def stationaryDispersionPoly (a10 a01 b10 b01 d μ : ℝ) : ℝ :=
  d * μ ^ 2 + (d * a10 + b01) * μ + (a10 * b01 - a01 * b10)

/-- Pointwise evaluation of `stationaryDispersionPoly`. -/
@[simp]
theorem stationaryDispersionPoly_apply (a10 a01 b10 b01 d μ : ℝ) :
    stationaryDispersionPoly a10 a01 b10 b01 d μ =
      d * μ ^ 2 + (d * a10 + b01) * μ + (a10 * b01 - a01 * b10) := by rfl

/-! ### 4. Four-Dimensional Traveling-Wave System and Speed Threshold (§5.1) -/

/-- Four-dimensional traveling-wave vector field `(X', Y', W', Z')` (`main.tex`, equation `(25)` /
`\label{TRA}`). -/
def travWaveField (σ η α β γ c d : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ODE.travWave4DField (reactionF₁ σ η α β) (reactionF₂ α β γ) c d p

/-- Function-level unfolding of `travWaveField`. -/
theorem travWaveField_def (σ η α β γ c d : ℝ) :
    travWaveField σ η α β γ c d =
      ODE.travWave4DField (reactionF₁ σ η α β) (reactionF₂ α β γ) c d := by rfl

/-- Pointwise evaluation of `travWaveField`. -/
@[simp]
theorem travWaveField_apply (σ η α β γ c d : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    travWaveField σ η α β γ c d p =
      (c ^ 2 * (p.1 - p.2.1), reactionF₁ σ η α β p.1 p.2.2.1,
       (c ^ 2 / d) * (p.2.2.1 - p.2.2.2), reactionF₂ α β γ p.1 p.2.2.1) := by rfl

/-- Predator-free 4D steady state `ℰ₁ = (u₁, u₁, 0, 0)` (`main.tex`, line 820). -/
def travWaveEquilibrium₁ (σ η : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (axialRoot₁ σ η, axialRoot₁ σ η, 0, 0)

/-- Evaluation of `travWaveEquilibrium₁`. -/
@[simp]
theorem travWaveEquilibrium₁_eq (σ η : ℝ) :
    travWaveEquilibrium₁ σ η = (axialRoot₁ σ η, axialRoot₁ σ η, 0, 0) := by rfl

/-- Coexistence 4D steady state `ℰ_* = (u_*, u_*, v_*, v_*)` (`main.tex`, line 820). -/
def travWaveEquilibriumCoexist (uStar vStar : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (uStar, uStar, vStar, vStar)

/-- Evaluation of `travWaveEquilibriumCoexist`. -/
@[simp]
theorem travWaveEquilibriumCoexist_eq (uStar vStar : ℝ) :
    travWaveEquilibriumCoexist uStar vStar = (uStar, uStar, vStar, vStar) := by rfl

/-- Scaled predator invasion parameter `M = d⁻¹ (γ u₁ / (α + u₁) - 1)` (`main.tex`, line 856). -/
def travWaveGrowthRateM (σ η α γ d : ℝ) : ℝ :=
  d⁻¹ * (γ * axialRoot₁ σ η / (α + axialRoot₁ σ η) - 1)

/-- Pointwise evaluation of `travWaveGrowthRateM`. -/
@[simp]
theorem travWaveGrowthRateM_apply (σ η α γ d : ℝ) :
    travWaveGrowthRateM σ η α γ d =
      d⁻¹ * (γ * axialRoot₁ σ η / (α + axialRoot₁ σ η) - 1) := by rfl

/-- Minimum traveling-wave propagation speed `c_min = 2 d √M` (`main.tex`, Proposition 3 &
line 879). -/
def minWaveSpeed (σ η α γ d : ℝ) : ℝ :=
  2 * d * Real.sqrt (travWaveGrowthRateM σ η α γ d)

/-- Pointwise evaluation of `minWaveSpeed`. -/
@[simp]
theorem minWaveSpeed_apply (σ η α γ d : ℝ) :
    minWaveSpeed σ η α γ d = 2 * d * Real.sqrt (travWaveGrowthRateM σ η α γ d) := by rfl

/-- Four-dimensional traveling-wave Jacobian `J(ℰ₁)` at `(u₁, u₁, 0, 0)` (`main.tex`, line 868;
note `Z' = F₂(X, W)` gives `(3, 2)` entry `γ u₁ / (α + u₁) - 1 = d j₃`). -/
def travWaveJacobianE₁ (j₁ j₂ b₃ c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c ^ 2, -c ^ 2, 0, 0;
     j₁, 0, j₂, 0;
     0, 0, c ^ 2 / d, -(c ^ 2 / d);
     0, 0, b₃, 0]

/-- Unfolding of `travWaveJacobianE₁`. -/
theorem travWaveJacobianE₁_def (j₁ j₂ b₃ c d : ℝ) :
    travWaveJacobianE₁ j₁ j₂ b₃ c d =
      !![c ^ 2, -c ^ 2, 0, 0;
         j₁, 0, j₂, 0;
         0, 0, c ^ 2 / d, -(c ^ 2 / d);
         0, 0, b₃, 0] := by rfl

/-- Four-dimensional traveling-wave Jacobian `J(ℰ_*)` at `(u_*, u_*, v_*, v_*)` (`main.tex`,
line 881). -/
def travWaveJacobianCoexist (a10 a01 b10 b01 c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c ^ 2, -c ^ 2, 0, 0;
     a10, 0, a01, 0;
     0, 0, c ^ 2 / d, -(c ^ 2 / d);
     b10, 0, b01, 0]

/-- Unfolding of `travWaveJacobianCoexist`. -/
theorem travWaveJacobianCoexist_def (a10 a01 b10 b01 c d : ℝ) :
    travWaveJacobianCoexist a10 a01 b10 b01 c d =
      !![c ^ 2, -c ^ 2, 0, 0;
         a10, 0, a01, 0;
         0, 0, c ^ 2 / d, -(c ^ 2 / d);
         b10, 0, b01, 0] := by rfl

end Papers.arxiv_2302_02582
