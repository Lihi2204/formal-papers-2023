module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01288.StatLin

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2303_01288.Controllability

/-!
# Powered Descent Framework, Direct Statistical Linearization, and Partial Feedback Model

This module formalizes under standard Lean axioms the 5-dimensional planar powered-descent
control model, Problem 4 (direct statistical linearization), the polar partial-feedback law, the
regularized closed-loop cost functional, the Table 1 physical benchmark parameters, and a
non-degenerate feasible trajectory witness for Problem 4 from Section 4 (`\label{se:launcher}`)
of `arXiv:2303.01288v1`:

1. **Planar powered-descent framework (`Application.tex`, Section 4.1)**:
   State projections `posVec` ($r = (y, z)$), `velVec` ($v = (v_y, v_z)$), `posVelVec`
   ($\overline{x} = (r, v) \in \mathbb{R}^4$), `massCoord` ($\mu \in \mathbb{R}$), and top-left
   $4 \times 4$ covariance block `posVelCov` ($\overline{P}$); unperturbed rocket dynamics
   `poweredDescentDrift` (`\label{eq:dynVL}`); thrust norm annulus `thrustAnnulus`
   (`\label{eq:ctenorm}`); pinpoint landing target `landingTargetSet`; terminal fuel cost
   `fuelTerminalCost` (proved quadratic under Assumption `(H)`); and dispersion matrices
   `poweredDescentDispersion` (`\label{eq:trueSDE1}`) and `poweredDescentMassDispersion`.
2. **Direct statistical linearization (`Application.tex`, Section 4.2, Problem 4)**:
   Cost functional `poweredDescentDirectCost`, free-horizon feasibility
   `IsPoweredDescentDirectFeasible`, and joint `(u, tf)` optimality
   `IsPoweredDescentDirectOptimal` (`\label{pb:mpSV}`).
3. **Partial feedback & Table 1 benchmark (`Application.tex`, Sections 4.3.1 & 4.4)**:
   Polar unit thrust direction `polarUnitVec` (`\label{eq:urt}`), 10-dimensional feedback parameter
   projections and constructor `mkFeedbackParam`, partial feedback law `feedbackLaw`
   (`\label{eq:uFB}`), closed-loop drift `poweredDescentFeedbackDrift` (`\label{eq:dynFB}`),
   gain-regularized closed-loop cost `regularizedFeedbackCost` (`\label{eq:costCL}`), Table 1
   (`plots/params.tex`, `\label{ta:params}`) physical parameters (including `tableOneSigmaY`,
   `tableOneSigmaZ`, `tableOneDispersionDiag`, `tableOneMassDispersion`) with verified positivity
   and positive-semidefiniteness, and the non-degenerate Problem 4 trajectory witness
   `exists_poweredDescentDirectFeasible_witness`.

## Main declarations

* `Papers.«arxiv-2303.01288».posVec`, `Papers.«arxiv-2303.01288».velVec`,
  `Papers.«arxiv-2303.01288».posVelVec`, `Papers.«arxiv-2303.01288».massCoord`,
  `Papers.«arxiv-2303.01288».posVelCov`
* `Papers.«arxiv-2303.01288».poweredDescentDrift`, `Papers.«arxiv-2303.01288».thrustAnnulus`,
  `Papers.«arxiv-2303.01288».landingTargetSet`, `Papers.«arxiv-2303.01288».fuelTerminalCost`,
  `Papers.«arxiv-2303.01288».poweredDescentDispersion`
* `Papers.«arxiv-2303.01288».poweredDescentDirectCost`,
  `Papers.«arxiv-2303.01288».IsPoweredDescentDirectFeasible`,
  `Papers.«arxiv-2303.01288».IsPoweredDescentDirectOptimal`
* `Papers.«arxiv-2303.01288».polarUnitVec`, `Papers.«arxiv-2303.01288».mkFeedbackParam`,
  `Papers.«arxiv-2303.01288».feedbackLaw`, `Papers.«arxiv-2303.01288».poweredDescentFeedbackDrift`,
  `Papers.«arxiv-2303.01288».regularizedFeedbackCost`,
  `Papers.«arxiv-2303.01288».tableOneDispersionDiag`,
  `Papers.«arxiv-2303.01288».tableOneMassDispersion`,
  `Papers.«arxiv-2303.01288».exists_poweredDescentDirectFeasible_witness`

## Source correspondence

`arXiv:2303.01288v1`, Section 4 (`Application.tex` and
`plots/params.tex`):
* Equations `\label{eq:dynVL}`, `\label{eq:ctenorm}`, `\label{eq:trueSDE1}`:
  `poweredDescentDrift`, `thrustAnnulus`, `landingTargetSet`, `fuelTerminalCost`,
  `poweredDescentDispersion`.
* Problem 4 (`\label{pb:mpSV}`): `poweredDescentDirectCost`, `IsPoweredDescentDirectFeasible`,
  `IsPoweredDescentDirectOptimal`, `exists_poweredDescentDirectFeasible_witness`.
* Equations `\label{eq:urt}`, `\label{eq:uFB}`, `\label{eq:dynFB}`, `\label{eq:trueSDE2}`,
  `\label{eq:syslinFB}`, `\label{eq:costCL}`, and Table 1 (`\label{ta:params}`):
  `polarUnitVec`, `feedbackLaw`, `poweredDescentFeedbackDrift`, `regularizedFeedbackCost`,
  `tableOneInitMean`, `tableOneInitCov`, `tableOneRunningQ`, `tableOneTerminalQf`,
  `tableOneDispersionDiag`, `tableOneMassDispersion`.

## Formalization notes

None in this module (see `Papers.«arxiv-2303.01288».ActuatorLimits` for the signed-versus-norm and
joint-versus-marginal chance-constraint analysis in Eq. `\label{eq:ctenormPb}`).
-/

public section

noncomputable section

open MeasureTheory Set Finset Matrix
open scoped Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2303_01288

/-! ### 1. State Projections and Sub-Blocks on `ℝ⁵` -/

/-- Planar position projection $r = (y, z) \in \mathbb{R}^2$ of $x = (y, z, v_y, v_z, \mu) \in
\mathbb{R}^5$. -/
def posVec (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ x.ofLp ⟨i.1, by omega⟩

/-- Definitional unfolding of `posVec`. -/
theorem posVec_def (x : EuclideanSpace ℝ (Fin 5)) :
    posVec x = WithLp.toLp 2 fun i : Fin 2 ↦ x.ofLp ⟨i.1, by omega⟩ := by rfl

/-- Coordinatewise evaluation of `posVec`. -/
@[simp, grind =]
theorem ofLp_posVec (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 2) :
    (posVec x).ofLp i = x.ofLp ⟨i.1, by omega⟩ := by rfl

/-- Planar velocity projection $v = (v_y, v_z) \in \mathbb{R}^2$ of $x = (y, z, v_y, v_z, \mu) \in
\mathbb{R}^5$. -/
def velVec (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ x.ofLp ⟨i.1 + 2, by omega⟩

/-- Definitional unfolding of `velVec`. -/
theorem velVec_def (x : EuclideanSpace ℝ (Fin 5)) :
    velVec x = WithLp.toLp 2 fun i : Fin 2 ↦ x.ofLp ⟨i.1 + 2, by omega⟩ := by rfl

/-- Coordinatewise evaluation of `velVec`. -/
@[simp, grind =]
theorem ofLp_velVec (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 2) :
    (velVec x).ofLp i = x.ofLp ⟨i.1 + 2, by omega⟩ := by rfl

/-- Measured position-velocity projection $\overline{x} = (r, v) \in \mathbb{R}^4$ of
$x \in \mathbb{R}^5$. -/
def posVelVec (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ x.ofLp i.castSucc

/-- Definitional unfolding of `posVelVec`. -/
theorem posVelVec_def (x : EuclideanSpace ℝ (Fin 5)) :
    posVelVec x = WithLp.toLp 2 fun i : Fin 4 ↦ x.ofLp i.castSucc := by rfl

/-- Coordinatewise evaluation of `posVelVec`. -/
@[simp, grind =]
theorem ofLp_posVelVec (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 4) :
    (posVelVec x).ofLp i = x.ofLp i.castSucc := by rfl

/-- Vehicle mass coordinate $\mu = x_4 \in \mathbb{R}$ of $x = (y, z, v_y, v_z, \mu) \in
\mathbb{R}^5$. -/
def massCoord (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  x.ofLp 4

/-- Definitional unfolding of `massCoord`. -/
theorem massCoord_def (x : EuclideanSpace ℝ (Fin 5)) : massCoord x = x.ofLp 4 := by rfl

/-- Evaluation of `massCoord`. -/
@[simp, grind =]
theorem massCoord_apply (x : EuclideanSpace ℝ (Fin 5)) : massCoord x = x.ofLp 4 := by rfl

/-- Top-left $4 \times 4$ position-velocity covariance block $\overline{P}$ formed by the first
four rows and columns of $P \in \mathbb{R}^{5 \times 5}$. -/
def posVelCov (P : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ P i.castSucc j.castSucc

/-- Definitional unfolding of `posVelCov`. -/
theorem posVelCov_def (P : Matrix (Fin 5) (Fin 5) ℝ) :
    posVelCov P = Matrix.of fun i j ↦ P i.castSucc j.castSucc := by rfl

/-- Entrywise evaluation of `posVelCov`. -/
@[simp, grind =]
theorem posVelCov_apply (P : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 4) :
    posVelCov P i j = P i.castSucc j.castSucc := by rfl

/-- Symmetry of `posVelCov P` whenever `P` is symmetric. -/
theorem isSymm_posVelCov {P : Matrix (Fin 5) (Fin 5) ℝ} (hP : P.IsSymm) :
    (posVelCov P).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ hP.apply i.castSucc j.castSucc

/-- Positive semidefiniteness of `posVelCov P` whenever `P` is positive semidefinite. -/
theorem posSemidef_posVelCov {P : Matrix (Fin 5) (Fin 5) ℝ} (hP : P.PosSemidef) :
    (posVelCov P).PosSemidef := by
  have hsub : posVelCov P = P.submatrix Fin.castSucc Fin.castSucc := rfl
  rw [hsub]
  exact hP.submatrix Fin.castSucc

/-! ### 2. Unperturbed Powered-Descent Dynamics, Target, Cost, and Dispersion -/

/-- **Equation (`\label{eq:dynVL}`)**: unperturbed 2D powered-descent vector field
$f(x, u) = (v_y, v_z, \frac{T}{\mu} u_y, \frac{T}{\mu} u_z - g_0, -q \|u\|)^\top$ on
$\mathbb{R}^5 \times \mathbb{R}^2$ (evaluated on the physical positive-mass domain $\mu \ne 0$). -/
def poweredDescentDrift (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 5) :=
  !₂[x.ofLp 2, x.ofLp 3, (T / x.ofLp 4) * u.ofLp 0, (T / x.ofLp 4) * u.ofLp 1 - g₀, -q * ‖u‖]

/-- Definitional unfolding of `poweredDescentDrift`. -/
theorem poweredDescentDrift_def (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) :
    poweredDescentDrift T q g₀ x u =
      !₂[x.ofLp 2, x.ofLp 3, (T / x.ofLp 4) * u.ofLp 0,
        (T / x.ofLp 4) * u.ofLp 1 - g₀, -q * ‖u‖] := by rfl

/-- Coordinatewise formulas for `poweredDescentDrift`. -/
@[simp, grind =]
theorem ofLp_poweredDescentDrift_zero (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (poweredDescentDrift T q g₀ x u).ofLp 0 = x.ofLp 2 := by rfl

@[simp, grind =]
theorem ofLp_poweredDescentDrift_one (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (poweredDescentDrift T q g₀ x u).ofLp 1 = x.ofLp 3 := by rfl

@[simp, grind =]
theorem ofLp_poweredDescentDrift_two (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (poweredDescentDrift T q g₀ x u).ofLp 2 = (T / x.ofLp 4) * u.ofLp 0 := by rfl

@[simp, grind =]
theorem ofLp_poweredDescentDrift_three (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (poweredDescentDrift T q g₀ x u).ofLp 3 = (T / x.ofLp 4) * u.ofLp 1 - g₀ := by rfl

@[simp, grind =]
theorem ofLp_poweredDescentDrift_four (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (poweredDescentDrift T q g₀ x u).ofLp 4 = -q * ‖u‖ := by rfl

/-- **Equation (`\label{eq:ctenorm}`)**: annular actuator thrust constraint set
$\mathcal{U} = \{u \in \mathbb{R}^2 \mid u_{\min} \le \|u\| \le u_{\max}\}$. -/
def thrustAnnulus (uMin uMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | uMin ≤ ‖u‖ ∧ ‖u‖ ≤ uMax}

/-- Definitional unfolding of `thrustAnnulus`. -/
theorem thrustAnnulus_def (uMin uMax : ℝ) :
    thrustAnnulus uMin uMax = {u | uMin ≤ ‖u‖ ∧ ‖u‖ ≤ uMax} := by rfl

/-- Membership characterization of `thrustAnnulus`. -/
@[simp, grind =]
theorem mem_thrustAnnulus_iff {uMin uMax : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ thrustAnnulus uMin uMax ↔ uMin ≤ ‖u‖ ∧ ‖u‖ ≤ uMax := by rfl

/-- Boundedness of `thrustAnnulus uMin uMax` in `ℝ²`. -/
theorem isBounded_thrustAnnulus (uMin uMax : ℝ) :
    Bornology.IsBounded (thrustAnnulus uMin uMax) := by
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := max uMax 0)
    |>.subset fun u hu ↦ ?_
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hu.2.trans (le_max_left _ _)

/-- Pinpoint soft-landing target set $\mathcal{S} = \{x \in \mathbb{R}^5 \mid r = 0,\; v = 0\}$. -/
def landingTargetSet : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | posVec x = 0 ∧ velVec x = 0}

/-- Definitional unfolding of `landingTargetSet`. -/
theorem landingTargetSet_def :
    landingTargetSet = {x | posVec x = 0 ∧ velVec x = 0} := by rfl

/-- Membership characterization of `landingTargetSet`. -/
@[simp, grind =]
theorem mem_landingTargetSet_iff {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ landingTargetSet ↔ posVec x = 0 ∧ velVec x = 0 := by rfl

/-- Equivalence between `x ∈ landingTargetSet` and `posVelVec x = 0`. -/
theorem mem_landingTargetSet_iff_posVelVec {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ landingTargetSet ↔ posVelVec x = 0 := by
  rw [mem_landingTargetSet_iff]
  constructor
  · rintro ⟨hr, hv⟩
    ext i
    fin_cases i
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hr
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hr
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hv
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hv
  · intro hrv
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 0) hrv
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 1) hrv
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 2) hrv
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 3) hrv

/-- Minimal-fuel terminal cost $\psi(x) = -\mu = -x_4$ maximizing final vehicle mass. -/
def fuelTerminalCost (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -massCoord x

/-- Definitional unfolding of `fuelTerminalCost`. -/
theorem fuelTerminalCost_def (x : EuclideanSpace ℝ (Fin 5)) :
    fuelTerminalCost x = -massCoord x := by rfl

/-- Evaluation of `fuelTerminalCost`. -/
@[simp, grind =]
theorem fuelTerminalCost_apply (x : EuclideanSpace ℝ (Fin 5)) :
    fuelTerminalCost x = -x.ofLp 4 := by rfl

/-- `fuelTerminalCost` satisfies Assumption `(H)` (`IsQuadraticStateCost`) with homogeneous
quadratic matrix `Qψ = 0`. -/
theorem isQuadraticStateCost_fuelTerminalCost :
    IsQuadraticStateCost fuelTerminalCost 0 := by
  refine ⟨Matrix.isSymm_zero, -EuclideanSpace.single 4 1, 0, fun x ↦ ?_⟩
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.ofLp_single, Pi.single_apply]

/-- **Equation (`\label{eq:trueSDE1}`)**: constant $5 \times 1$ aerodynamic acceleration dispersion
vector $g = (0, 0, \sigma_y, \sigma_z, 0)^\top$ for a 1D Brownian motion. -/
def poweredDescentDispersion {k : ℕ} (σy σz : ℝ)
    (_x : EuclideanSpace ℝ (Fin 5)) (_u : EuclideanSpace ℝ (Fin k)) : Matrix (Fin 5) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ![(0 : ℝ), 0, σy, σz, 0] i

/-- Definitional unfolding of `poweredDescentDispersion`. -/
theorem poweredDescentDispersion_def {k : ℕ} (σy σz : ℝ) :
    poweredDescentDispersion (k := k) σy σz =
      fun _ _ ↦ Matrix.of fun i _ ↦ ![(0 : ℝ), 0, σy, σz, 0] i := by rfl

/-- Entrywise evaluation of `poweredDescentDispersion`. -/
@[simp, grind =]
theorem poweredDescentDispersion_apply {k : ℕ} (σy σz : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin k)) (i : Fin 5) (j : Fin 1) :
    poweredDescentDispersion σy σz x u i j = ![(0 : ℝ), 0, σy, σz, 0] i := by rfl

/-- Mass-divided aerodynamic dispersion $g(x) = \sigma / \mu$ from Section 4.4 (`Application.tex`,
line 317). -/
def poweredDescentMassDispersion {k : ℕ} (σy σz : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (_u : EuclideanSpace ℝ (Fin k)) : Matrix (Fin 5) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ![(0 : ℝ), 0, σy / x.ofLp 4, σz / x.ofLp 4, 0] i

/-- Entrywise evaluation of `poweredDescentMassDispersion`. -/
@[simp, grind =]
theorem poweredDescentMassDispersion_apply {k : ℕ} (σy σz : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin k)) (i : Fin 5) (j : Fin 1) :
    poweredDescentMassDispersion σy σz x u i j =
      ![(0 : ℝ), 0, σy / x.ofLp 4, σz / x.ofLp 4, 0] i := by rfl

/-! ### 3. Problem 4: Direct Statistical Linearization (`\label{pb:mpSV}`) -/

/-- Objective functional $J_{\mathit{lin}}(u, t_f) = -m_\mu(t_f) + \mathrm{tr}(Q_f P(t_f))
+ \int_0^{t_f} \mathrm{tr}(Q P(t))\,dt$ shared by Problems 4, 5, and 6. -/
def poweredDescentDirectCost (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  -massCoord (m tf) + (Qf * P tf).trace + ∫ t in (0 : ℝ)..tf, (Q * P t).trace

/-- Definitional unfolding of `poweredDescentDirectCost`. -/
theorem poweredDescentDirectCost_def (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) :
    poweredDescentDirectCost Qf Q tf m P =
      -massCoord (m tf) + (Qf * P tf).trace + ∫ t in (0 : ℝ)..tf, (Q * P t).trace := by rfl

/-- Evaluation of `poweredDescentDirectCost`. -/
@[simp, grind =]
theorem poweredDescentDirectCost_apply (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) :
    poweredDescentDirectCost Qf Q tf m P =
      -(m tf).ofLp 4 + (Qf * P tf).trace + ∫ t in (0 : ℝ)..tf, (Q * P t).trace := by rfl

/-- `poweredDescentDirectCost` is the exact specialization of `statLinCost` with
`ψ = fuelTerminalCost`, `L = 0`, and constant running covariance weight `Q`. -/
theorem poweredDescentDirectCost_eq_statLinCost {k : ℕ}
    (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    poweredDescentDirectCost Qf Q tf m P =
      statLinCost fuelTerminalCost (fun _ _ ↦ 0) Qf (fun _ ↦ Q) tf m P u := by
  simp

/-- **Problem 4 (`\label{pb:mpSV}`) feasibility**: positive parameters `(T, q, g₀)`, ordered thrust
bounds `0 ≤ uMin ≤ uMax`, nonnegative dispersion `(σy, σz)`, `IsStatLinFeasible` for
`poweredDescentDrift T q g₀`, `poweredDescentDispersion σy σz`, `thrustAnnulus uMin uMax`, and
`landingTargetSet`, and strictly positive vehicle mass `(m t).ofLp 4 > 0` on `[0, tf]`. -/
def IsPoweredDescentDirectFeasible (T q g₀ uMin uMax σy σz : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin 5)) (P₀ : Matrix (Fin 5) (Fin 5) ℝ)
    (tf : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  0 < T ∧ 0 < q ∧ 0 < g₀ ∧ 0 ≤ uMin ∧ uMin ≤ uMax ∧ 0 ≤ σy ∧ 0 ≤ σz ∧
    IsStatLinFeasible (poweredDescentDrift T q g₀) (poweredDescentDispersion σy σz)
      (fun _ _ ↦ 0) (fun _ ↦ 0) (thrustAnnulus uMin uMax) landingTargetSet tf m₀ P₀ u m P ∧
    ∀ t ∈ Set.Icc 0 tf, 0 < (m t).ofLp 4

/-- Characterization of `IsPoweredDescentDirectFeasible`. -/
@[simp, grind =]
theorem isPoweredDescentDirectFeasible_iff {T q g₀ uMin uMax σy σz : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin 5)} {P₀ : Matrix (Fin 5) (Fin 5) ℝ}
    {tf : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    IsPoweredDescentDirectFeasible T q g₀ uMin uMax σy σz m₀ P₀ tf u m P ↔
      0 < T ∧ 0 < q ∧ 0 < g₀ ∧ 0 ≤ uMin ∧ uMin ≤ uMax ∧ 0 ≤ σy ∧ 0 ≤ σz ∧
        IsStatLinFeasible (poweredDescentDrift T q g₀) (poweredDescentDispersion σy σz)
          (fun _ _ ↦ 0) (fun _ ↦ 0) (thrustAnnulus uMin uMax) landingTargetSet tf m₀ P₀ u m P ∧
        ∀ t ∈ Set.Icc 0 tf, 0 < (m t).ofLp 4 := by rfl

/-- Any `IsPoweredDescentDirectFeasible` trajectory is `IsStatLinFeasible` for every constant
running covariance penalty `Q`. -/
theorem IsPoweredDescentDirectFeasible.isStatLinFeasible {T q g₀ uMin uMax σy σz : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin 5)} {P₀ : Matrix (Fin 5) (Fin 5) ℝ}
    {tf : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (h : IsPoweredDescentDirectFeasible T q g₀ uMin uMax σy σz m₀ P₀ tf u m P)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) :
    IsStatLinFeasible (poweredDescentDrift T q g₀) (poweredDescentDispersion σy σz)
      (fun _ _ ↦ 0) (fun _ ↦ Q) (thrustAnnulus uMin uMax) landingTargetSet tf m₀ P₀ u m P := by
  have hSL := h.2.2.2.2.2.2.2.1
  have hcont : ContinuousOn (fun t ↦ (0 : ℝ) + (Q * P t).trace) (Set.Icc 0 tf) := by
    have hcP : ContinuousOn P (Set.Icc 0 tf) := hSL.2.2.1.continuousOn_cov
    have htr : Continuous fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ (Q * M).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      fun_prop
    have hcomp : ContinuousOn (fun t ↦ (Q * P t).trace) (Set.Icc 0 tf) :=
      htr.comp_continuousOn hcP
    simpa only [zero_add] using hcomp
  exact hSL.mono_cost (hcont.intervalIntegrable_of_Icc hSL.2.1.1)

/-- **Problem 4 (`\label{pb:mpSV}`) optimality**: positive-semidefinite penalty weights `(Qf, Q)`
and joint minimization of `poweredDescentDirectCost` over `(u, tf, m, P)` satisfying
`IsPoweredDescentDirectFeasible`. -/
def IsPoweredDescentDirectOptimal (T q g₀ uMin uMax σy σz : ℝ)
    (Qf Q : Matrix (Fin 5) (Fin 5) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin 5)) (P₀ : Matrix (Fin 5) (Fin 5) ℝ)
    (tf : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  Qf.PosSemidef ∧ Q.PosSemidef ∧
    IsPoweredDescentDirectFeasible T q g₀ uMin uMax σy σz m₀ P₀ tf u m P ∧
    ∀ tf' u' m' P',
      IsPoweredDescentDirectFeasible T q g₀ uMin uMax σy σz m₀ P₀ tf' u' m' P' →
      poweredDescentDirectCost Qf Q tf m P ≤ poweredDescentDirectCost Qf Q tf' m' P'

/-- Characterization of `IsPoweredDescentDirectOptimal`. -/
@[simp, grind =]
theorem isPoweredDescentDirectOptimal_iff {T q g₀ uMin uMax σy σz : ℝ}
    {Qf Q : Matrix (Fin 5) (Fin 5) ℝ}
    {m₀ : EuclideanSpace ℝ (Fin 5)} {P₀ : Matrix (Fin 5) (Fin 5) ℝ}
    {tf : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m : ℝ → EuclideanSpace ℝ (Fin 5)} {P : ℝ → Matrix (Fin 5) (Fin 5) ℝ} :
    IsPoweredDescentDirectOptimal T q g₀ uMin uMax σy σz Qf Q m₀ P₀ tf u m P ↔
      Qf.PosSemidef ∧ Q.PosSemidef ∧
        IsPoweredDescentDirectFeasible T q g₀ uMin uMax σy σz m₀ P₀ tf u m P ∧
        ∀ tf' u' m' P',
          IsPoweredDescentDirectFeasible T q g₀ uMin uMax σy σz m₀ P₀ tf' u' m' P' →
          poweredDescentDirectCost Qf Q tf m P ≤ poweredDescentDirectCost Qf Q tf' m' P' := by
  rfl

/-! ### 4. Partial Feedback Control Law (`\label{eq:uFB}`) and Closed-Loop Dynamics -/

/-- **Equation (`\label{eq:urt}`)**: unit thrust direction vector $(\cos \theta, \sin \theta)^\top
\in \mathbb{R}^2$. -/
def polarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `polarUnitVec`. -/
theorem polarUnitVec_def (θ : ℝ) : polarUnitVec θ = !₂[Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =]
theorem ofLp_polarUnitVec_zero (θ : ℝ) : (polarUnitVec θ).ofLp 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem ofLp_polarUnitVec_one (θ : ℝ) : (polarUnitVec θ).ofLp 1 = Real.sin θ := by rfl

/-- Unit Euclidean norm `‖polarUnitVec θ‖ = 1` for every angle `θ : ℝ`. -/
@[simp, grind =]
theorem norm_polarUnitVec (θ : ℝ) : ‖polarUnitVec θ‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, polarUnitVec_def, Real.cos_sq_add_sin_sq]

/-- Reference thrust magnitude $\rho = \nu_0$ of $\nu = (\rho, \theta, K_n, K_d) \in
\mathbb{R}^{10}$. -/
def feedbackRho (ν : EuclideanSpace ℝ (Fin 10)) : ℝ := ν.ofLp 0

/-- Reference thrust angle $\theta = \nu_1$ of $\nu = (\rho, \theta, K_n, K_d) \in
\mathbb{R}^{10}$. -/
def feedbackTheta (ν : EuclideanSpace ℝ (Fin 10)) : ℝ := ν.ofLp 1

/-- Norm feedback gain $K_n \in \mathbb{R}^4$ (entries `2..5` of $\nu \in \mathbb{R}^{10}$). -/
def feedbackGainNorm (ν : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ ν.ofLp ⟨i.1 + 2, by omega⟩

/-- Direction feedback gain $K_d \in \mathbb{R}^4$ (entries `6..9` of $\nu \in \mathbb{R}^{10}$). -/
def feedbackGainDir (ν : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ ν.ofLp ⟨i.1 + 6, by omega⟩

/-- Assemble $\nu = (\rho, \theta, K_n, K_d) \in \mathbb{R}^{10}$ from $(\rho, \theta) \in
\mathbb{R}^2$ and $(K_n, K_d) \in \mathbb{R}^4 \times \mathbb{R}^4$. -/
def mkFeedbackParam (ρ θ : ℝ) (Kn Kd : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 fun i : Fin 10 ↦
    if h0 : i.1 = 0 then ρ
    else if h1 : i.1 = 1 then θ
    else if h2 : i.1 < 6 then Kn.ofLp ⟨i.1 - 2, by omega⟩
    else Kd.ofLp ⟨i.1 - 6, by omega⟩

/-- Definitional unfolding of `feedbackRho`. -/
theorem feedbackRho_def (ν : EuclideanSpace ℝ (Fin 10)) : feedbackRho ν = ν.ofLp 0 := by rfl

/-- Definitional unfolding of `feedbackTheta`. -/
theorem feedbackTheta_def (ν : EuclideanSpace ℝ (Fin 10)) : feedbackTheta ν = ν.ofLp 1 := by rfl

@[simp, grind =]
theorem ofLp_feedbackGainNorm (ν : EuclideanSpace ℝ (Fin 10)) (i : Fin 4) :
    (feedbackGainNorm ν).ofLp i = ν.ofLp ⟨i.1 + 2, by omega⟩ := by rfl

@[simp, grind =]
theorem ofLp_feedbackGainDir (ν : EuclideanSpace ℝ (Fin 10)) (i : Fin 4) :
    (feedbackGainDir ν).ofLp i = ν.ofLp ⟨i.1 + 6, by omega⟩ := by rfl

@[simp, grind =]
theorem ofLp_mkFeedbackParam_zero (ρ θ : ℝ) (Kn Kd : EuclideanSpace ℝ (Fin 4)) :
    (mkFeedbackParam ρ θ Kn Kd).ofLp 0 = ρ := by rfl

@[simp, grind =]
theorem ofLp_mkFeedbackParam_one (ρ θ : ℝ) (Kn Kd : EuclideanSpace ℝ (Fin 4)) :
    (mkFeedbackParam ρ θ Kn Kd).ofLp 1 = θ := by rfl

@[simp, grind =]
theorem feedbackRho_mkFeedbackParam (ρ θ : ℝ) (Kn Kd : EuclideanSpace ℝ (Fin 4)) :
    feedbackRho (mkFeedbackParam ρ θ Kn Kd) = ρ := by rfl

@[simp, grind =]
theorem feedbackTheta_mkFeedbackParam (ρ θ : ℝ) (Kn Kd : EuclideanSpace ℝ (Fin 4)) :
    feedbackTheta (mkFeedbackParam ρ θ Kn Kd) = θ := by rfl

@[simp, grind =]
theorem feedbackGainNorm_mkFeedbackParam (ρ θ : ℝ) (Kn Kd : EuclideanSpace ℝ (Fin 4)) :
    feedbackGainNorm (mkFeedbackParam ρ θ Kn Kd) = Kn := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem feedbackGainDir_mkFeedbackParam (ρ θ : ℝ) (Kn Kd : EuclideanSpace ℝ (Fin 4)) :
    feedbackGainDir (mkFeedbackParam ρ θ Kn Kd) = Kd := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem mkFeedbackParam_eta (ν : EuclideanSpace ℝ (Fin 10)) :
    mkFeedbackParam (feedbackRho ν) (feedbackTheta ν) (feedbackGainNorm ν) (feedbackGainDir ν) =
      ν := by
  ext i; fin_cases i <;> rfl

/-- Signed radial thrust command $\rho + K_n \overline{x}$ in `feedbackLaw`. -/
def feedbackRadialAmp (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  feedbackRho ν + inner ℝ (feedbackGainNorm ν) (posVelVec x)

/-- Thrust angle command $\theta + K_d \overline{x}$ in `feedbackLaw`. -/
def feedbackAngleCmd (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  feedbackTheta ν + inner ℝ (feedbackGainDir ν) (posVelVec x)

@[simp, grind =]
theorem feedbackRadialAmp_apply (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    feedbackRadialAmp x ν = feedbackRho ν + inner ℝ (feedbackGainNorm ν) (posVelVec x) := by rfl

@[simp, grind =]
theorem feedbackAngleCmd_apply (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    feedbackAngleCmd x ν = feedbackTheta ν + inner ℝ (feedbackGainDir ν) (posVelVec x) := by rfl

/-- **Equation (`\label{eq:uFB}`)**: partial feedback thrust law
$u_{FB}(x, \nu) = (\rho + K_n \overline{x}) (\cos(\theta + K_d \overline{x}),
\sin(\theta + K_d \overline{x}))^\top$. -/
def feedbackLaw (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    EuclideanSpace ℝ (Fin 2) :=
  feedbackRadialAmp x ν • polarUnitVec (feedbackAngleCmd x ν)

/-- Definitional unfolding of `feedbackLaw`. -/
theorem feedbackLaw_def (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    feedbackLaw x ν = feedbackRadialAmp x ν • polarUnitVec (feedbackAngleCmd x ν) := by rfl

/-- Euclidean norm of `feedbackLaw`: `‖u_{FB}(x, ν)‖ = |ρ + K_n x̄|`. -/
@[simp, grind =]
theorem norm_feedbackLaw (x : EuclideanSpace ℝ (Fin 5)) (ν : EuclideanSpace ℝ (Fin 10)) :
    ‖feedbackLaw x ν‖ = |feedbackRadialAmp x ν| := by
  rw [feedbackLaw_def, norm_smul, Real.norm_eq_abs, norm_polarUnitVec, mul_one]

/-- **Equation (`\label{eq:dynFB}`)**: partial-feedback powered-descent drift
$f_{FB}(x, \nu) = f(x, u_{FB}(\overline{x}, \nu))$. -/
def poweredDescentFeedbackDrift (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (ν : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 5) :=
  poweredDescentDrift T q g₀ x (feedbackLaw x ν)

/-- Definitional unfolding of `poweredDescentFeedbackDrift`. -/
theorem poweredDescentFeedbackDrift_def (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (ν : EuclideanSpace ℝ (Fin 10)) :
    poweredDescentFeedbackDrift T q g₀ x ν = poweredDescentDrift T q g₀ x (feedbackLaw x ν) := by
  rfl

@[simp, grind =]
theorem poweredDescentFeedbackDrift_apply (T q g₀ : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (ν : EuclideanSpace ℝ (Fin 10)) :
    poweredDescentFeedbackDrift T q g₀ x ν = poweredDescentDrift T q g₀ x (feedbackLaw x ν) := by
  rfl

/-- **Equation (`\label{eq:costCL}`)**: gain-regularized closed-loop objective functional
$-m_\mu(t_f) + \mathrm{tr}(Q_f P(t_f)) + \int_0^{t_f} \bigl(\mathrm{tr}(Q P(t))
+ 2 \|K_n(t)\|^2 + \|K_d(t)\|^2\bigr)\,dt$. -/
def regularizedFeedbackCost (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 10)) : ℝ :=
  -massCoord (m tf) + (Qf * P tf).trace +
    ∫ t in (0 : ℝ)..tf,
      ((Q * P t).trace + 2 * ‖feedbackGainNorm (ν t)‖ ^ 2 + ‖feedbackGainDir (ν t)‖ ^ 2)

/-- Definitional unfolding of `regularizedFeedbackCost`. -/
theorem regularizedFeedbackCost_def (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 10)) :
    regularizedFeedbackCost Qf Q tf m P ν =
      -massCoord (m tf) + (Qf * P tf).trace +
        ∫ t in (0 : ℝ)..tf,
          ((Q * P t).trace + 2 * ‖feedbackGainNorm (ν t)‖ ^ 2 +
            ‖feedbackGainDir (ν t)‖ ^ 2) := by rfl

/-- `regularizedFeedbackCost` is a specialization of `statLinCost` satisfying Assumption `(H)`. -/
theorem regularizedFeedbackCost_eq_statLinCost (Qf Q : Matrix (Fin 5) (Fin 5) ℝ) (tf : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin 5)) (P : ℝ → Matrix (Fin 5) (Fin 5) ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 10)) :
    regularizedFeedbackCost Qf Q tf m P ν =
      statLinCost fuelTerminalCost
        (fun _ v ↦ 2 * ‖feedbackGainNorm v‖ ^ 2 + ‖feedbackGainDir v‖ ^ 2)
        Qf (fun _ ↦ Q) tf m P ν := by
  simp only [regularizedFeedbackCost_def, statLinCost_apply, fuelTerminalCost_apply,
    massCoord_apply]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-! ### 5. Table 1 (`\label{ta:params}`) Simulation Benchmark Parameters -/

/-- Table 1 maximal thrust $T = 10^6\,\mathrm{N}$. -/
def tableOneThrust : ℝ := 1000000

/-- Table 1 minimum normalized thrust $u_{\min} = 0.2$. -/
def tableOneUMin : ℝ := 1 / 5

/-- Table 1 maximum normalized thrust $u_{\max} = 0.8$. -/
def tableOneUMax : ℝ := 4 / 5

/-- Table 1 engine mass flow rate $q = 300\,\mathrm{kg\,s^{-1}}$. -/
def tableOneMassFlow : ℝ := 300

/-- Table 1 Earth gravitational acceleration $g_0 = 9.81\,\mathrm{m\,s^{-2}}$. -/
def tableOneGravity : ℝ := 981 / 100

/-- Table 1 lateral aerodynamic force standard deviation $\sigma_y = 100\,\mathrm{N}$. -/
def tableOneSigmaY : ℝ := 100

/-- Table 1 vertical aerodynamic force standard deviation $\sigma_z = 10\,\mathrm{N}$. -/
def tableOneSigmaZ : ℝ := 10

/-- Table 1 diagonal dispersion parameter $\mathrm{diag}(0, 0, 100, 10, 0)\,\mathrm{N}$
(`plots/params.tex`, line 20). -/
def tableOneDispersionDiag : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![(0 : ℝ), 0, tableOneSigmaY, tableOneSigmaZ, 0]

/-- Table 1 mass-divided dispersion $g(x) = \sigma / \mu$ (`Application.tex`, line 317)
instantiating `poweredDescentMassDispersion` with `tableOneSigmaY = 100` and
`tableOneSigmaZ = 10`. -/
def tableOneMassDispersion {k : ℕ}
    (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin k)) : Matrix (Fin 5) (Fin 1) ℝ :=
  poweredDescentMassDispersion tableOneSigmaY tableOneSigmaZ x u

/-- Definitional unfolding of `tableOneMassDispersion`. -/
theorem tableOneMassDispersion_def {k : ℕ} :
    (tableOneMassDispersion :
      EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin k) → Matrix (Fin 5) (Fin 1) ℝ) =
      poweredDescentMassDispersion tableOneSigmaY tableOneSigmaZ := by rfl

/-- Entrywise evaluation of `tableOneMassDispersion`. -/
@[simp, grind =]
theorem tableOneMassDispersion_apply {k : ℕ}
    (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin k)) (i : Fin 5) (j : Fin 1) :
    tableOneMassDispersion x u i j =
      ![(0 : ℝ), 0, tableOneSigmaY / x.ofLp 4, tableOneSigmaZ / x.ofLp 4, 0] i := by rfl

/-- Table 1 initial mean state $m^0 = (1000, 4000, -75, -200, 40000)^\top$. -/
def tableOneInitMean : EuclideanSpace ℝ (Fin 5) :=
  !₂[(1000 : ℝ), 4000, -75, -200, 40000]

/-- Table 1 initial state covariance $P^0 = \mathrm{diag}(100, 100, 1, 1, 1600)$. -/
def tableOneInitCov : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![(100 : ℝ), 100, 1, 1, 1600]

/-- Table 1 running covariance weight $Q = \mathrm{diag}(10000, 50000, 1000, 10000, 0)$. -/
def tableOneRunningQ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![(10000 : ℝ), 50000, 1000, 10000, 0]

/-- Table 1 terminal covariance weight $Q_f = \mathrm{diag}(14000, 20000, 200, 4000, 0)$. -/
def tableOneTerminalQf : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![(14000 : ℝ), 20000, 200, 4000, 0]

/-- Physical parameter positivity and ordering for Table 1 (`plots/params.tex`). -/
theorem tableOne_params_valid :
    0 < tableOneThrust ∧ 0 < tableOneMassFlow ∧ 0 < tableOneGravity ∧
      0 ≤ tableOneUMin ∧ tableOneUMin < tableOneUMax ∧ 0 < massCoord tableOneInitMean ∧
      0 ≤ tableOneSigmaY ∧ 0 ≤ tableOneSigmaZ := by
  norm_num [tableOneThrust, tableOneMassFlow, tableOneGravity, tableOneUMin, tableOneUMax,
    tableOneInitMean, massCoord, tableOneSigmaY, tableOneSigmaZ]

/-- Symmetry and positive semidefiniteness of `tableOneInitCov`, `tableOneRunningQ`,
`tableOneTerminalQf`, and `tableOneDispersionDiag`. -/
theorem tableOne_matrices_posSemidef :
    tableOneInitCov.PosSemidef ∧ tableOneRunningQ.PosSemidef ∧
      tableOneTerminalQf.PosSemidef ∧ tableOneDispersionDiag.PosSemidef := by
  refine ⟨Matrix.PosSemidef.diagonal fun i ↦ ?_, Matrix.PosSemidef.diagonal fun i ↦ ?_,
    Matrix.PosSemidef.diagonal fun i ↦ ?_, Matrix.PosSemidef.diagonal fun i ↦ ?_⟩ <;>
    fin_cases i <;> norm_num [tableOneSigmaY, tableOneSigmaZ]

/-- Table 1 initial mass-divided dispersion evaluation `(0, 0, 1 / 400, 1 / 4000, 0)` at
`tableOneInitMean`. -/
theorem tableOneMassDispersion_initMean {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    (fun i ↦ tableOneMassDispersion tableOneInitMean u i 0) =
      ![(0 : ℝ), 0, 1 / 400, 1 / 4000, 0] := by
  ext i; fin_cases i <;>
    norm_num [tableOneMassDispersion_apply, tableOneInitMean, tableOneSigmaY, tableOneSigmaZ]

/-! ### 6. Non-Degenerate Reference Trajectory and Problem 4 Feasibility Witness -/

/-- Constant vertical reference thrust `u_ref(t) = (0, 1 / 2)` inside
`thrustAnnulus (1 / 5) (4 / 5)`. -/
def poweredDescentRefControl (_t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 2]

@[simp, grind =]
theorem poweredDescentRefControl_apply (t : ℝ) :
    poweredDescentRefControl t = !₂[0, 1 / 2] := by rfl

/-- Closed-form vertical velocity profile `v_z(t) = log(3/4) + 1 - log(1 - t/4) - t` for the
constant-thrust reference trajectory (`T = 1, q = 1, g₀ = 1, μ(0) = 2`). -/
def poweredDescentRefVz (t : ℝ) : ℝ :=
  Real.log (3 / 4) + 1 - Real.log (1 - t / 4) - t

/-- Closed-form vertical altitude profile `r_z(t)` satisfying `r_z'(t) = v_z(t)` and
`r_z(1) = 0`. -/
def poweredDescentRefZ (t : ℝ) : ℝ :=
  -(4 * Real.log (3 / 4) + 3 / 2) + (Real.log (3 / 4) + 1) * t +
    (4 - t) * Real.log (1 - t / 4) + t - t ^ 2 / 2

/-- Analytic vertical landing reference mean trajectory
`m_ref(t) = (0, r_z(t), 0, v_z(t), 2 - t / 2)` on `[0, 1]`. -/
def poweredDescentRefMean (t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  !₂[0, poweredDescentRefZ t, 0, poweredDescentRefVz t, 2 - t / 2]

@[simp, grind =]
theorem ofLp_poweredDescentRefMean_zero (t : ℝ) : (poweredDescentRefMean t).ofLp 0 = 0 := by rfl

@[simp, grind =]
theorem ofLp_poweredDescentRefMean_two (t : ℝ) : (poweredDescentRefMean t).ofLp 2 = 0 := by rfl

@[simp, grind =]
theorem ofLp_poweredDescentRefMean_four (t : ℝ) :
    (poweredDescentRefMean t).ofLp 4 = 2 - t / 2 := by rfl

/-- On `[0, 1]`, the reference mass `(poweredDescentRefMean t).ofLp 4` stays bounded below by
`3 / 2 > 0`. -/
theorem poweredDescentRefMean_mass_ge {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    3 / 2 ≤ (poweredDescentRefMean t).ofLp 4 := by
  rw [ofLp_poweredDescentRefMean_four]; linarith [ht.2]

/-- At `t = 1`, `poweredDescentRefMean 1` lands at zero position and velocity in
`landingTargetSet`. -/
theorem poweredDescentRefMean_one_mem_landingTargetSet :
    poweredDescentRefMean 1 ∈ landingTargetSet := by
  rw [mem_landingTargetSet_iff]
  have h1 : poweredDescentRefZ 1 = 0 := by
    simp only [poweredDescentRefZ]; norm_num; ring
  have h3 : poweredDescentRefVz 1 = 0 := by
    simp only [poweredDescentRefVz]; norm_num
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [poweredDescentRefMean, h1, h3]

/-- Euclidean norm of the constant reference thrust `poweredDescentRefControl t`. -/
theorem norm_poweredDescentRefControl (t : ℝ) : ‖poweredDescentRefControl t‖ = 1 / 2 := by
  have h0 : (poweredDescentRefControl t).ofLp 0 = 0 := rfl
  have h1 : (poweredDescentRefControl t).ofLp 1 = 1 / 2 := rfl
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]
  simp only [norm_zero, Real.norm_eq_abs, zero_pow two_ne_zero, zero_add]
  rw [abs_of_nonneg (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Admissibility of `poweredDescentRefControl` in `L²([0, 1], thrustAnnulus (1 / 5) (4 / 5))`. -/
theorem isAdmissibleControl_poweredDescentRefControl :
    IsAdmissibleControl (thrustAnnulus (1 / 5) (4 / 5)) 1 poweredDescentRefControl := by
  refine ⟨by norm_num, memLp_const _, .of_forall fun t ↦ ?_⟩
  rw [mem_thrustAnnulus_iff, norm_poweredDescentRefControl]; norm_num

private lemma hasDerivAt_poweredDescentRefZ {t : ℝ} (ht : t < 4) :
    HasDerivAt poweredDescentRefZ (poweredDescentRefVz t) t := by
  have harg : 0 < 1 - t / 4 := by linarith
  have hlin1 : HasDerivAt (fun s : ℝ ↦ 4 - s) (0 - 1) t :=
    (hasDerivAt_const t (4 : ℝ)).fun_sub (hasDerivAt_id t)
  have hlin2 : HasDerivAt (fun s : ℝ ↦ 1 - s / 4) (0 - 1 / 4) t :=
    (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const 4)
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s / 4)) ((0 - 1 / 4) / (1 - t / 4)) t :=
    hlin2.log harg.ne'
  have hprod := hlin1.fun_mul hlog
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((↑(2 : ℕ) * t ^ (2 - 1)) / 2) t :=
    (hasDerivAt_pow 2 t).div_const 2
  have hlin0 := ((hasDerivAt_const t (-(4 * Real.log (3 / 4) + 3 / 2))).fun_add
    ((hasDerivAt_id t).const_mul (Real.log (3 / 4) + 1)))
  have hterm : HasDerivAt (fun s : ℝ ↦ -(4 * Real.log (3 / 4) + 3 / 2) +
      (Real.log (3 / 4) + 1) * s + (4 - s) * Real.log (1 - s / 4) + s - s ^ 2 / 2)
      ((0 + (Real.log (3 / 4) + 1) * 1) +
        ((0 - 1) * Real.log (1 - t / 4) + (4 - t) * ((0 - 1 / 4) / (1 - t / 4))) +
        1 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2) t :=
    ((hlin0.fun_add hprod).fun_add (hasDerivAt_id t)).fun_sub hpow
  refine hterm.congr_deriv ?_
  have hne : 4 - t ≠ 0 := by linarith
  simp only [poweredDescentRefVz, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [show 1 - t / 4 = (4 - t) / 4 by ring]
  field_simp [hne]; ring

private lemma hasDerivAt_poweredDescentRefVz {t : ℝ} (ht : t < 4) :
    HasDerivAt poweredDescentRefVz (1 / (2 - t / 2) * (1 / 2) - 1) t := by
  have harg : 0 < 1 - t / 4 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s / 4) (0 - 1 / 4) t :=
    (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const 4)
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s / 4)) ((0 - 1 / 4) / (1 - t / 4)) t :=
    hlin.log harg.ne'
  have hterm : HasDerivAt (fun s : ℝ ↦ Real.log (3 / 4) + 1 - Real.log (1 - s / 4) - s)
      (0 - (0 - 1 / 4) / (1 - t / 4) - 1) t :=
    ((hasDerivAt_const t _).fun_sub hlog).fun_sub (hasDerivAt_id t)
  refine hterm.congr_deriv ?_
  have hne : 4 - t ≠ 0 := by linarith
  rw [show 1 - t / 4 = (4 - t) / 4 by ring, show 2 - t / 2 = (4 - t) / 2 by ring]
  field_simp [hne]; ring

/-- `poweredDescentRefMean` is an exact deterministic solution of `poweredDescentDrift 1 1 1`
under `poweredDescentRefControl` on `[0, 1]`. -/
theorem isDetTrajectory_poweredDescentRefMean :
    IsDetTrajectory (poweredDescentDrift 1 1 1) poweredDescentRefControl 1
      (poweredDescentRefMean 0) poweredDescentRefMean := by
  have hm_eq : poweredDescentRefMean = fun t ↦
      poweredDescentRefZ t • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 5)) +
      poweredDescentRefVz t • (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 5)) +
      (2 - t / 2) • (EuclideanSpace.single 4 1 : EuclideanSpace ℝ (Fin 5)) := by
    ext t i; fin_cases i <;> simp [poweredDescentRefMean]
  have hd_eq : (fun t ↦ poweredDescentDrift 1 1 1 (poweredDescentRefMean t)
        (poweredDescentRefControl t)) = fun t ↦
      poweredDescentRefVz t • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 5)) +
      (1 / (2 - t / 2) * (1 / 2) - 1) •
        (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 5)) +
      (-(1 / 2 : ℝ)) • (EuclideanSpace.single 4 1 : EuclideanSpace ℝ (Fin 5)) := by
    ext t i
    have hnorm := norm_poweredDescentRefControl t
    fin_cases i <;> simp [poweredDescentRefMean, poweredDescentRefControl_apply]
    simpa [poweredDescentRefControl_apply] using hnorm
  have hlog : ContinuousOn (fun s : ℝ ↦ Real.log (1 - s / 4)) (Set.Icc 0 1) :=
    Real.continuousOn_log.comp (continuous_const.sub (continuous_id.div_const 4)).continuousOn
      fun s hs ↦ Set.mem_compl_singleton_iff.mpr (by linarith [hs.2])
  have hz_cont : ContinuousOn poweredDescentRefZ (Set.Icc 0 1) :=
    (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      ((continuousOn_const.sub continuousOn_id).mul hlog)).add continuousOn_id).sub
      ((continuousOn_pow 2).div_const 2)
  have hvz_cont : ContinuousOn poweredDescentRefVz (Set.Icc 0 1) :=
    (continuousOn_const.sub hlog).sub continuousOn_id
  have hm_cont : ContinuousOn poweredDescentRefMean (Set.Icc 0 1) := by
    rw [hm_eq]
    exact ((hz_cont.smul continuousOn_const).add (hvz_cont.smul continuousOn_const)).add
      ((continuousOn_const.sub (continuousOn_id.div_const 2)).smul continuousOn_const)
  have hd_cont : ContinuousOn
      (fun s ↦ poweredDescentDrift 1 1 1 (poweredDescentRefMean s) (poweredDescentRefControl s))
      (Set.Icc 0 1) := by
    have hdiv : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) / (2 - s / 2) * (1 / 2) - 1) (Set.Icc 0 1) :=
      ((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.div_const 2))
        fun s hs ↦ ne_of_gt (by dsimp; linarith [hs.2])).mul continuousOn_const).sub
        continuousOn_const
    rw [hd_eq]
    exact ((hvz_cont.smul continuousOn_const).add (hdiv.smul continuousOn_const)).add
      continuousOn_const
  refine isDetTrajectory_of_hasDerivAt zero_le_one hm_cont rfl hd_cont.integrableOn_Icc
    fun t ht ↦ ?_
  have ht4 : t < 4 := by linarith [ht.2]
  have hm4 : HasDerivAt (fun s : ℝ ↦ 2 - s / 2) (0 - 1 / 2) t :=
    (hasDerivAt_const t (2 : ℝ)).fun_sub ((hasDerivAt_id t).div_const 2)
  have hm4' : HasDerivAt (fun s : ℝ ↦ 2 - s / 2) (-(1 / 2 : ℝ)) t :=
    hm4.congr_deriv (by ring)
  have hder := (((hasDerivAt_poweredDescentRefZ ht4).smul_const
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 5))).add
    ((hasDerivAt_poweredDescentRefVz ht4).smul_const
      (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)))).add
    (hm4'.smul_const (EuclideanSpace.single 4 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)))
  have hder' : HasDerivAt poweredDescentRefMean
      (poweredDescentRefVz t • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 5)) +
        (1 / (2 - t / 2) * (1 / 2) - 1) •
          (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 5)) +
        (-(1 / 2 : ℝ)) • (EuclideanSpace.single 4 1 : EuclideanSpace ℝ (Fin 5))) t :=
    hder.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ congrFun hm_eq y)
  exact hder'.congr_deriv (congrFun hd_eq t).symm

private def coordCLM5 (i : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (EuclideanSpace.equiv (Fin 5) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma coordCLM5_apply (i : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    coordCLM5 i x = x.ofLp i := rfl

private lemma hasFDerivAt_poweredDescentDrift (T q g₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x.ofLp 4 ≠ 0) :
    HasFDerivAt (fun y ↦ poweredDescentDrift T q g₀ y u)
      ((coordCLM5 2).smulRight (EuclideanSpace.single 0 1) +
        (coordCLM5 3).smulRight (EuclideanSpace.single 1 1) +
        (((-T * u.ofLp 0 / (x.ofLp 4) ^ 2) • coordCLM5 4).smulRight
          (EuclideanSpace.single 2 1)) +
        (((-T * u.ofLp 1 / (x.ofLp 4) ^ 2) • coordCLM5 4).smulRight
          (EuclideanSpace.single 3 1))) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 5) ↦ poweredDescentDrift T q g₀ y u) =
      fun y ↦
        ((y.ofLp 2 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 5)) +
            y.ofLp 3 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 5))) +
          ((T * u.ofLp 0) * (y.ofLp 4)⁻¹) •
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 5))) +
          ((T * u.ofLp 1) * (y.ofLp 4)⁻¹ - g₀) •
            (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 5)) +
        ((-q * ‖u‖) • (EuclideanSpace.single 4 1 : EuclideanSpace ℝ (Fin 5))) := by
    ext y i; fin_cases i <;> simp [poweredDescentDrift_def] <;> ring
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (y.ofLp 4)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(x.ofLp 4 ^ 2)⁻¹)).comp (coordCLM5 4)) x :=
    (hasFDerivAt_inv hx).comp x (coordCLM5 4).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (T * u.ofLp 0) * (y.ofLp 4)⁻¹)
      ((-T * u.ofLp 0 / (x.ofLp 4) ^ 2) • coordCLM5 4) x := by
    refine (hinv.const_smul (T * u.ofLp 0)).congr_fderiv ?_
    ext y; simp [coordCLM5_apply, div_eq_mul_inv]; ring
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (T * u.ofLp 1) * (y.ofLp 4)⁻¹ - g₀)
      ((-T * u.ofLp 1 / (x.ofLp 4) ^ 2) • coordCLM5 4) x := by
    refine ((hinv.const_smul (T * u.ofLp 1)).sub_const g₀).congr_fderiv ?_
    ext y; simp [coordCLM5_apply, div_eq_mul_inv]; ring
  have hsum := (((((coordCLM5 2).hasFDerivAt (x := x)).smul_const
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 5))).add
    (((coordCLM5 3).hasFDerivAt (x := x)).smul_const
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)))).add
    (h2.smul_const (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)))).add
    (h3.smul_const (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 5))) |>.add
    (hasFDerivAt_const ((-q * ‖u‖) •
      (EuclideanSpace.single 4 (1 : ℝ) : EuclideanSpace ℝ (Fin 5))) x)
  rw [add_zero] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simpa [coordCLM5_apply] using congrFun heq y)

/-- Integrability of the spatial Jacobian of `poweredDescentDrift 1 1 1` along
`(poweredDescentRefMean, poweredDescentRefControl)` on `[0, 1]`. -/
theorem integrableOn_spatialJacobian_poweredDescentRefMean :
    IntegrableOn
      (fun s ↦ spatialJacobian (poweredDescentDrift 1 1 1)
        (poweredDescentRefMean s) (poweredDescentRefControl s))
      (Set.Icc 0 1) volume := by
  have heq : Set.EqOn
      (fun s ↦ spatialJacobian (poweredDescentDrift 1 1 1)
        (poweredDescentRefMean s) (poweredDescentRefControl s))
      (fun s ↦ Matrix.of fun i j : Fin 5 ↦
        if i = 0 ∧ j = 2 then (1 : ℝ)
        else if i = 1 ∧ j = 3 then 1
        else if i = 3 ∧ j = 4 then -(1 / 2 : ℝ) / (2 - s / 2) ^ 2
        else 0)
      (Set.Icc 0 1) := by
    intro s hs
    have hμ : (poweredDescentRefMean s).ofLp 4 ≠ 0 := by
      have hge := poweredDescentRefMean_mass_ge hs; linarith
    have hfd := (hasFDerivAt_poweredDescentDrift 1 1 1 (poweredDescentRefControl s) hμ).fderiv
    dsimp only
    ext i j
    rw [spatialJacobian_apply, hfd]
    fin_cases i <;> fin_cases j <;>
      simp [coordCLM5_apply, poweredDescentRefControl_apply, ofLp_poweredDescentRefMean_four]
  refine IntegrableOn.congr_fun (ContinuousOn.integrableOn_Icc ?_) heq.symm measurableSet_Icc
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  all_goals
    first
    | exact continuousOn_const
    | exact continuousOn_const.div
        ((continuousOn_const.sub (continuousOn_id.div_const 2)).pow 2)
        fun s hs ↦ by
          have hpos : (0 : ℝ) < 2 - s / 2 := by linarith [hs.2]
          exact pow_ne_zero 2 hpos.ne'

/-- **Non-degenerate Problem 4 feasibility witness**: for `T = 1`, `q = 1`, `g₀ = 1`,
`uMin = 1 / 5`, `uMax = 4 / 5`, `σy = 1`, `σz = 1`, `P₀ = 1` (`P₀ ≠ 0`), and `tf = 1`, the
constant vertical thrust `(0, 1 / 2)` and `(poweredDescentRefMean, P)` satisfy
`IsPoweredDescentDirectFeasible` with positive-semidefinite covariance `P t` and `m 1 ∈ S`. -/
theorem exists_poweredDescentDirectFeasible_witness :
    ∃ P : ℝ → Matrix (Fin 5) (Fin 5) ℝ,
      IsPoweredDescentDirectFeasible 1 1 1 (1 / 5) (4 / 5) 1 1
        (poweredDescentRefMean 0) 1 1 poweredDescentRefControl poweredDescentRefMean P ∧
      P 0 = 1 ∧ P 0 ≠ 0 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).PosSemidef) := by
  have hG_int : IntegrableOn
      (fun s ↦ poweredDescentDispersion 1 1 (poweredDescentRefMean s) (poweredDescentRefControl s) *
        (poweredDescentDispersion 1 1 (poweredDescentRefMean s) (poweredDescentRefControl s))ᵀ)
      (Set.Icc 0 1) volume := by
    have heq : (fun s ↦ poweredDescentDispersion 1 1 (poweredDescentRefMean s)
          (poweredDescentRefControl s) *
          (poweredDescentDispersion 1 1 (poweredDescentRefMean s)
            (poweredDescentRefControl s))ᵀ) =
        fun _ ↦ poweredDescentDispersion (k := 2) 1 1 0 0 *
          (poweredDescentDispersion (k := 2) 1 1 0 0)ᵀ := rfl
    rw [heq]; exact continuousOn_const.integrableOn_Icc
  obtain ⟨P, hP⟩ := exists_cov_isStatLinTrajectory zero_le_one (1 : Matrix (Fin 5) (Fin 5) ℝ)
    isDetTrajectory_poweredDescentRefMean integrableOn_spatialJacobian_poweredDescentRefMean hG_int
  have hP0 : P 0 = 1 := by simpa using hP.cov_eq ⟨le_rfl, zero_le_one⟩
  refine ⟨P, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num,
      ⟨Matrix.PosSemidef.one, isAdmissibleControl_poweredDescentRefControl, hP,
        poweredDescentRefMean_one_mem_landingTargetSet, by simp⟩,
      fun t ht ↦ lt_of_lt_of_le (by norm_num) (poweredDescentRefMean_mass_ge ht)⟩,
    hP0, by rw [hP0]; exact one_ne_zero, fun t ht ↦
      hP.posSemidef_cov zero_le_one Matrix.PosSemidef.one
        integrableOn_spatialJacobian_poweredDescentRefMean hG_int ht⟩

end arxiv_2303_01288

end Papers
