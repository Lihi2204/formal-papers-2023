module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rylan C. Paye, Dmitriy Y. Anistratov, Jim
   E. Morel, James S. Warsa, "Reduced-Memory Methods for Linear Discontinuous Discretization of
   the Time-Dependent Boltzmann Transport Equation", arXiv:2305.08983 (arXiv:2305.08983v1),
   https://arxiv.org/abs/2305.08983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Continuous 1D Slab BTE, LOSM Closure, LD Spatial Moments, and Double Gauss–Legendre Quadrature

Foundational continuous and discrete moment infrastructure under standard Lean axioms for the
one-group time-dependent linear Boltzmann transport equation (BTE) in one-dimensional slab
geometry, its Low-Order Second Moment (LOSM) PDE closure, the Linear-Discontinuous (LD) spatial
basis and modal calculus, discrete-ordinates angular quadrature instantiated via double
Gauss–Legendre rules, and the factor-of-two angular-flux state-space dimension reduction.

## Main declarations

* `Papers.arxiv_2305_08983.partialT`, `Papers.arxiv_2305_08983.partialX`,
  `Papers.arxiv_2305_08983.scalarFlux`, `Papers.arxiv_2305_08983.angularCurrent`,
  `Papers.arxiv_2305_08983.secondMomentFactor`, `Papers.arxiv_2305_08983.p1Angular`:
  continuous derivatives, zeroth/first/second angular moments on `[-1, 1]`, and exact $P_1$
  moment identities (`scalarFlux_p1Angular`, `angularCurrent_p1Angular`,
  `secondMomentFactor_p1Angular`).
* `Papers.arxiv_2305_08983.SlabTransportProblem`,
  `Papers.arxiv_2305_08983.IsSlabBTESolution`,
  `Papers.arxiv_2305_08983.IsLOSMSolution`,
  `Papers.arxiv_2305_08983.losm_of_isSlabBTESolution`:
  the initial-boundary value problem for the 1D slab BTE, classical uniform-decay solution
  witness (`uniformDecayProblem`, `uniformDecayFlux`, `isSlabBTESolution_uniformDecayFlux`), and
  exact derivation of the continuous LOSM system via differentiation under the angular integral.
* `Papers.arxiv_2305_08983.SlabMesh`, `Papers.arxiv_2305_08983.uniformSlabMesh`,
  `Papers.arxiv_2305_08983.cellAvg`, `Papers.arxiv_2305_08983.cellFSM`,
  `Papers.arxiv_2305_08983.ldCellApprox`, `Papers.arxiv_2305_08983.ldCellProject`:
  slab spatial meshes, cell-average and first spatial moment (FSM) functionals, corner-modal
  duality, exact affine moment formulas, and $L^2$-orthogonality / Pythagorean optimality of the
  LD cell projection.
* `Papers.arxiv_2305_08983.AngularQuadrature`,
  `Papers.arxiv_2305_08983.doubleGaussLegendre`,
  `Papers.arxiv_2305_08983.doubleS4Quadrature`:
  discrete-ordinates angular quadratures, discrete $P_1$ moment and anisotropy identities, and
  double Gauss–Legendre quadratures on `[-1, 0] ∪ [0, 1]` including the 8-angle double-$S_4$ set.
* `Papers.arxiv_2305_08983.FullAngularState`, `Papers.arxiv_2305_08983.ReducedAngularState`,
  `Papers.arxiv_2305_08983.finrank_fullAngularState_eq_two_mul`:
  vector-space dimension comparison showing the factor-of-two memory reduction when discarding
  between-step angular FSM storage.

## Source correspondence

* Section 1, Eqs. `\label{bte}`, `\label{t-ic}` (lines 178–199):
  `SlabTransportProblem`, `bteLHS`, `bteRHS`, `IsSlabBTESolution`.
* Section 1 (lines 209–218): `FullAngularState`, `ReducedAngularState`,
  `finrank_reducedAngularState`, `finrank_fullAngularState`, `finrank_fullAngularState_eq_two_mul`.
* Section 2, Eqs. (5)–(9) and `\label{psi-L&R}` (lines 231–290):
  `SlabMesh`, `uniformSlabMesh`, `cellAvg`, `cellFSM`, `cornerRight`, `cornerLeft`,
  `ldBasisLeft`, `ldBasisRight`, `ldCellApprox`, `ldCellProject`.
* Section 3, Eqs. `\label{losm}`, and (12)
  (lines 298–321): `scalarFlux`, `angularCurrent`, `secondMomentFactor`, `IsLOSMSolution`,
  `losm_of_isSlabBTESolution`.
* Section 4.1, Eq. (16) (lines 385–392) and Section 5 (lines 545, 607):
  `p1Angular`, `AngularQuadrature`, `discScalarMoment`, `discCurrentMoment`,
  `discSecondMomentFactor`, `doubleGaussLegendre`, `doubleS4Quadrature`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08983

/-! ### Continuous partial derivatives, angular moments, and $P_1$ expansion -/

private theorem cint {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b

private theorem integral_neg_one_one_const (c : ℝ) : ∫ _ in (-1 : ℝ)..1, c = 2 * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem integral_neg_one_one_id : ∫ μ in (-1 : ℝ)..1, μ = 0 := by simp

private theorem integral_neg_one_one_sq : ∫ μ in (-1 : ℝ)..1, μ ^ 2 = 2 / 3 := by
  rw [integral_pow]; norm_num

private theorem integral_neg_one_one_cube : ∫ μ in (-1 : ℝ)..1, μ ^ 3 = 0 := by
  rw [integral_pow]; norm_num

/-- Time partial derivative $\partial_t \psi(x, \mu, t)$ of a phase-space angular flux. -/
noncomputable def partialT (ψ : ℝ → ℝ → ℝ → ℝ) (x μ t : ℝ) : ℝ := deriv (fun τ ↦ ψ x μ τ) t
theorem partialT_def (ψ : ℝ → ℝ → ℝ → ℝ) :
    partialT ψ = fun x μ t ↦ deriv (fun τ ↦ ψ x μ τ) t := rfl
@[simp, grind =] theorem partialT_apply (ψ : ℝ → ℝ → ℝ → ℝ) (x μ t : ℝ) :
    partialT ψ x μ t = deriv (fun τ ↦ ψ x μ τ) t := rfl

/-- Spatial partial derivative $\partial_x \psi(x, \mu, t)$ of a phase-space angular flux. -/
noncomputable def partialX (ψ : ℝ → ℝ → ℝ → ℝ) (x μ t : ℝ) : ℝ := deriv (fun ξ ↦ ψ ξ μ t) x
theorem partialX_def (ψ : ℝ → ℝ → ℝ → ℝ) :
    partialX ψ = fun x μ t ↦ deriv (fun ξ ↦ ψ ξ μ t) x := rfl
@[simp, grind =] theorem partialX_apply (ψ : ℝ → ℝ → ℝ → ℝ) (x μ t : ℝ) :
    partialX ψ x μ t = deriv (fun ξ ↦ ψ ξ μ t) x := rfl

/-- Time partial derivative $\partial_t u(x, t)$ of a space-time field. -/
noncomputable def partialT2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun τ ↦ u x τ) t
theorem partialT2_def (u : ℝ → ℝ → ℝ) : partialT2 u = fun x t ↦ deriv (fun τ ↦ u x τ) t := rfl
@[simp, grind =] theorem partialT2_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT2 u x t = deriv (fun τ ↦ u x τ) t := rfl

/-- Spatial partial derivative $\partial_x u(x, t)$ of a space-time field. -/
noncomputable def partialX2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun ξ ↦ u ξ t) x
theorem partialX2_def (u : ℝ → ℝ → ℝ) : partialX2 u = fun x t ↦ deriv (fun ξ ↦ u ξ t) x := rfl
@[simp, grind =] theorem partialX2_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX2 u x t = deriv (fun ξ ↦ u ξ t) x := rfl

/-- Zeroth angular moment (scalar flux) $\phi(x, t) = \int_{-1}^1 \psi(x, \mu, t)\,d\mu$. -/
noncomputable def scalarFlux (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, ψ x μ t
theorem scalarFlux_def (ψ : ℝ → ℝ → ℝ → ℝ) :
    scalarFlux ψ = fun x t ↦ ∫ μ in (-1 : ℝ)..1, ψ x μ t := rfl
@[simp, grind =] theorem scalarFlux_apply (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    scalarFlux ψ x t = ∫ μ in (-1 : ℝ)..1, ψ x μ t := rfl

/-- First angular moment (current) $J(x, t) = \int_{-1}^1 \mu\,\psi(x, \mu, t)\,d\mu$. -/
noncomputable def angularCurrent (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, μ * ψ x μ t
theorem angularCurrent_def (ψ : ℝ → ℝ → ℝ → ℝ) :
    angularCurrent ψ = fun x t ↦ ∫ μ in (-1 : ℝ)..1, μ * ψ x μ t := rfl
@[simp, grind =] theorem angularCurrent_apply (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    angularCurrent ψ x t = ∫ μ in (-1 : ℝ)..1, μ * ψ x μ t := rfl

/-- Second-moment closure factor
$F(x, t) = \int_{-1}^1 \left(\frac{1}{3} - \mu^2\right) \psi(x, \mu, t)\,d\mu$. -/
noncomputable def secondMomentFactor (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, (1 / 3 - μ ^ 2) * ψ x μ t
theorem secondMomentFactor_def (ψ : ℝ → ℝ → ℝ → ℝ) :
    secondMomentFactor ψ = fun x t ↦ ∫ μ in (-1 : ℝ)..1, (1 / 3 - μ ^ 2) * ψ x μ t := rfl
@[simp, grind =] theorem secondMomentFactor_apply (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    secondMomentFactor ψ x t = ∫ μ in (-1 : ℝ)..1, (1 / 3 - μ ^ 2) * ψ x μ t := rfl

/-- Absorption cross section $\sigma_a(x, t) = \sigma_t(x, t) - \sigma_s(x, t)$. -/
def sigmaAbs (sigmaT sigmaS : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := sigmaT x t - sigmaS x t
theorem sigmaAbs_def (sigmaT sigmaS : ℝ → ℝ → ℝ) :
    sigmaAbs sigmaT sigmaS = fun x t ↦ sigmaT x t - sigmaS x t := rfl
@[simp, grind =] theorem sigmaAbs_apply (sigmaT sigmaS : ℝ → ℝ → ℝ) (x t : ℝ) :
    sigmaAbs sigmaT sigmaS x t = sigmaT x t - sigmaS x t := rfl

/-- Linearly anisotropic $P_1$ angular expansion
$\psi_{P_1}(x, \mu, t) = \frac{1}{2}(\phi(x, t) + 3\mu\,J(x, t))$. -/
noncomputable def p1Angular (phi J : ℝ → ℝ → ℝ) (x μ t : ℝ) : ℝ :=
  (1 / 2) * (phi x t + 3 * μ * J x t)
theorem p1Angular_def (phi J : ℝ → ℝ → ℝ) :
    p1Angular phi J = fun x μ t ↦ (1 / 2) * (phi x t + 3 * μ * J x t) := rfl
@[simp, grind =] theorem p1Angular_apply (phi J : ℝ → ℝ → ℝ) (x μ t : ℝ) :
    p1Angular phi J x μ t = (1 / 2) * (phi x t + 3 * μ * J x t) := rfl

/-- Linearity of `scalarFlux` under scalar multiplication. -/
theorem scalarFlux_const_mul (c : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    scalarFlux (fun x' μ' t' ↦ c * ψ x' μ' t') x t = c * scalarFlux ψ x t :=
  intervalIntegral.integral_const_mul c _

/-- Linearity of `scalarFlux` under addition of integrable angular profiles. -/
theorem scalarFlux_add {ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x t : ℝ}
    (h₁ : IntervalIntegrable (fun μ ↦ ψ₁ x μ t) MeasureTheory.volume (-1) 1)
    (h₂ : IntervalIntegrable (fun μ ↦ ψ₂ x μ t) MeasureTheory.volume (-1) 1) :
    scalarFlux (fun x' μ' t' ↦ ψ₁ x' μ' t' + ψ₂ x' μ' t') x t =
      scalarFlux ψ₁ x t + scalarFlux ψ₂ x t :=
  intervalIntegral.integral_add h₁ h₂

/-- Linearity of `angularCurrent` under scalar multiplication. -/
theorem angularCurrent_const_mul (c : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    angularCurrent (fun x' μ' t' ↦ c * ψ x' μ' t') x t = c * angularCurrent ψ x t := by
  simp only [angularCurrent_apply]
  rw [show (fun μ ↦ μ * (c * ψ x μ t)) = fun μ ↦ c * (μ * ψ x μ t) by ext μ; ring,
    intervalIntegral.integral_const_mul]

/-- Linearity of `angularCurrent` under addition of integrable angular profiles. -/
theorem angularCurrent_add {ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x t : ℝ}
    (h₁ : IntervalIntegrable (fun μ ↦ μ * ψ₁ x μ t) MeasureTheory.volume (-1) 1)
    (h₂ : IntervalIntegrable (fun μ ↦ μ * ψ₂ x μ t) MeasureTheory.volume (-1) 1) :
    angularCurrent (fun x' μ' t' ↦ ψ₁ x' μ' t' + ψ₂ x' μ' t') x t =
      angularCurrent ψ₁ x t + angularCurrent ψ₂ x t := by
  simp only [angularCurrent_apply, mul_add]; exact intervalIntegral.integral_add h₁ h₂

/-- Linearity of `secondMomentFactor` under scalar multiplication. -/
theorem secondMomentFactor_const_mul (c : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    secondMomentFactor (fun x' μ' t' ↦ c * ψ x' μ' t') x t = c * secondMomentFactor ψ x t := by
  simp only [secondMomentFactor_apply]
  rw [show (fun μ ↦ (1 / 3 - μ ^ 2) * (c * ψ x μ t)) =
      fun μ ↦ c * ((1 / 3 - μ ^ 2) * ψ x μ t) by ext μ; ring,
    intervalIntegral.integral_const_mul]

/-- Linearity of `secondMomentFactor` under addition of integrable angular profiles. -/
theorem secondMomentFactor_add {ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x t : ℝ}
    (h₁ : IntervalIntegrable (fun μ ↦ (1 / 3 - μ ^ 2) * ψ₁ x μ t) MeasureTheory.volume (-1) 1)
    (h₂ : IntervalIntegrable (fun μ ↦ (1 / 3 - μ ^ 2) * ψ₂ x μ t) MeasureTheory.volume (-1) 1) :
    secondMomentFactor (fun x' μ' t' ↦ ψ₁ x' μ' t' + ψ₂ x' μ' t') x t =
      secondMomentFactor ψ₁ x t + secondMomentFactor ψ₂ x t := by
  simp only [secondMomentFactor_apply, mul_add]; exact intervalIntegral.integral_add h₁ h₂

/-- The zeroth moment of the $P_1$ angular expansion recovers $\phi(x, t)$. -/
theorem scalarFlux_p1Angular (phi J : ℝ → ℝ → ℝ) (x t : ℝ) :
    scalarFlux (p1Angular phi J) x t = phi x t := by
  simp only [scalarFlux_apply, p1Angular_apply]
  rw [show (fun μ : ℝ ↦ (1 / 2) * (phi x t + 3 * μ * J x t)) =
      fun μ ↦ (1 / 2 * phi x t) + (3 / 2 * J x t) * μ by ext μ; ring,
    intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    integral_neg_one_one_const, intervalIntegral.integral_const_mul, integral_neg_one_one_id]
  ring

/-- The first angular moment of the $P_1$ angular expansion recovers $J(x, t)$. -/
theorem angularCurrent_p1Angular (phi J : ℝ → ℝ → ℝ) (x t : ℝ) :
    angularCurrent (p1Angular phi J) x t = J x t := by
  simp only [angularCurrent_apply, p1Angular_apply]
  rw [show (fun μ : ℝ ↦ μ * ((1 / 2) * (phi x t + 3 * μ * J x t))) =
      fun μ ↦ (1 / 2 * phi x t) * μ + (3 / 2 * J x t) * μ ^ 2 by ext μ; ring,
    intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_neg_one_one_id, integral_neg_one_one_sq]
  ring

/-- The second-moment closure factor vanishes identically on every $P_1$ angular expansion. -/
theorem secondMomentFactor_p1Angular (phi J : ℝ → ℝ → ℝ) (x t : ℝ) :
    secondMomentFactor (p1Angular phi J) x t = 0 := by
  simp only [secondMomentFactor_apply, p1Angular_apply]
  rw [show (fun μ : ℝ ↦ (1 / 3 - μ ^ 2) * ((1 / 2) * (phi x t + 3 * μ * J x t))) =
      fun μ ↦ ((1 / 6 * phi x t) - (1 / 2 * phi x t) * μ ^ 2) +
        ((1 / 2 * J x t) * μ - (3 / 2 * J x t) * μ ^ 3) by ext μ; ring,
    intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_sub (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_sub (cint (by fun_prop)) (cint (by fun_prop)),
    integral_neg_one_one_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_neg_one_one_sq, integral_neg_one_one_id, integral_neg_one_one_cube]
  ring

/-! ### Continuous 1D slab BTE and exact LOSM closure derivation -/

/-- Physical parameters and boundary/initial conditions for a one-group 1D slab transport
problem on $x \in [0, X]$, $\mu \in [-1, 1]$, $t \ge 0$. -/
@[ext]
structure SlabTransportProblem where
  /-- Particle speed $v > 0$. -/
  speed : ℝ
  /-- Slab thickness $X > 0$. -/
  length : ℝ
  /-- Total cross section $\sigma_t(x, t)$. -/
  sigmaT : ℝ → ℝ → ℝ
  /-- Isotropic scattering cross section $\sigma_s(x, t)$. -/
  sigmaS : ℝ → ℝ → ℝ
  /-- Isotropic external source $q(x, t)$. -/
  source : ℝ → ℝ → ℝ
  /-- Left incoming boundary flux $\psi_{\mathrm{in}}^+(\mu, t)$ for $\mu > 0$. -/
  inflowLeft : ℝ → ℝ → ℝ
  /-- Right incoming boundary flux $\psi_{\mathrm{in}}^-(\mu, t)$ for $\mu < 0$. -/
  inflowRight : ℝ → ℝ → ℝ
  /-- Initial angular flux $\psi_0(x, \mu)$ at $t = 0$. -/
  initFlux : ℝ → ℝ → ℝ
  /-- Strict positivity of particle speed. -/
  speed_pos : 0 < speed
  /-- Strict positivity of slab thickness. -/
  length_pos : 0 < length
  /-- Nonnegativity of scattering cross section. -/
  sigmaS_nonneg : ∀ x t, 0 ≤ sigmaS x t
  /-- Scattering cross section does not exceed total cross section. -/
  sigmaS_le_sigmaT : ∀ x t, sigmaS x t ≤ sigmaT x t

/-- Absorption cross section $\sigma_a = \sigma_t - \sigma_s$ of a `SlabTransportProblem`. -/
def SlabTransportProblem.sigmaA (P : SlabTransportProblem) : ℝ → ℝ → ℝ := sigmaAbs P.sigmaT P.sigmaS
theorem SlabTransportProblem.sigmaA_def (P : SlabTransportProblem) :
    P.sigmaA = sigmaAbs P.sigmaT P.sigmaS := rfl
@[simp, grind =] theorem SlabTransportProblem.sigmaA_apply (P : SlabTransportProblem) (x t : ℝ) :
    P.sigmaA x t = P.sigmaT x t - P.sigmaS x t := rfl

/-- Nonnegativity of the absorption cross section $\sigma_a(x, t) \ge 0$. -/
theorem SlabTransportProblem.sigmaA_nonneg (P : SlabTransportProblem) (x t : ℝ) :
    0 ≤ P.sigmaA x t := sub_nonneg.mpr (P.sigmaS_le_sigmaT x t)

/-- Nonnegativity of the total cross section $\sigma_t(x, t) \ge 0$. -/
theorem SlabTransportProblem.sigmaT_nonneg (P : SlabTransportProblem) (x t : ℝ) :
    0 ≤ P.sigmaT x t := (P.sigmaS_nonneg x t).trans (P.sigmaS_le_sigmaT x t)

/-- Left-hand streaming-plus-collision operator of the 1D slab BTE:
$\frac{1}{v}\partial_t \psi + \mu\,\partial_x \psi + \sigma_t \psi$. -/
noncomputable def bteLHS (v : ℝ) (sigmaT : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x μ t : ℝ) : ℝ :=
  (1 / v) * partialT ψ x μ t + μ * partialX ψ x μ t + sigmaT x t * ψ x μ t
theorem bteLHS_def (v : ℝ) (sigmaT : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) :
    bteLHS v sigmaT ψ = fun x μ t ↦
      (1 / v) * partialT ψ x μ t + μ * partialX ψ x μ t + sigmaT x t * ψ x μ t := rfl
@[simp, grind =]
theorem bteLHS_apply (v : ℝ) (sigmaT : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x μ t : ℝ) :
    bteLHS v sigmaT ψ x μ t =
      (1 / v) * partialT ψ x μ t + μ * partialX ψ x μ t + sigmaT x t * ψ x μ t := rfl

/-- Right-hand isotropic scattering-plus-source operator of the 1D slab BTE:
$\frac{1}{2}\sigma_s \phi + \frac{1}{2} q$. -/
noncomputable def bteRHS (sigmaS q : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2) * sigmaS x t * scalarFlux ψ x t + (1 / 2) * q x t
theorem bteRHS_def (sigmaS q : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) :
    bteRHS sigmaS q ψ = fun x t ↦
      (1 / 2) * sigmaS x t * scalarFlux ψ x t + (1 / 2) * q x t := rfl
@[simp, grind =] theorem bteRHS_apply (sigmaS q : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    bteRHS sigmaS q ψ x t = (1 / 2) * sigmaS x t * scalarFlux ψ x t + (1 / 2) * q x t := rfl

/-- Classical solution predicate for the initial-boundary value problem of the 1D slab BTE on
$x \in [0, X]$, $\mu \in [-1, 1]$, $t \ge 0$, including differentiability and angular
integrability guards, the transport PDE, incoming boundary conditions, and initial condition. -/
def IsSlabBTESolution (P : SlabTransportProblem) (ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 P.length, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableAt ℝ (fun τ ↦ ψ x μ τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ ψ ξ μ t) x ∧
    IntervalIntegrable (fun μ' ↦ ψ x μ' t) MeasureTheory.volume (-1) 1 ∧
    bteLHS P.speed P.sigmaT ψ x μ t = bteRHS P.sigmaS P.source ψ x t) ∧
  (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → ψ 0 μ t = P.inflowLeft μ t) ∧
  (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ∀ t : ℝ, 0 ≤ t → ψ P.length μ t = P.inflowRight μ t) ∧
  (∀ x ∈ Set.Icc 0 P.length, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ψ x μ 0 = P.initFlux x μ)

theorem isSlabBTESolution_def (P : SlabTransportProblem) (ψ : ℝ → ℝ → ℝ → ℝ) :
    IsSlabBTESolution P ψ =
      ((∀ x ∈ Set.Icc 0 P.length, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
        DifferentiableAt ℝ (fun τ ↦ ψ x μ τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ ψ ξ μ t) x ∧
        IntervalIntegrable (fun μ' ↦ ψ x μ' t) MeasureTheory.volume (-1) 1 ∧
        bteLHS P.speed P.sigmaT ψ x μ t = bteRHS P.sigmaS P.source ψ x t) ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → ψ 0 μ t = P.inflowLeft μ t) ∧
      (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ∀ t : ℝ, 0 ≤ t → ψ P.length μ t = P.inflowRight μ t) ∧
      (∀ x ∈ Set.Icc 0 P.length, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ψ x μ 0 = P.initFlux x μ)) := rfl

@[simp, grind =] theorem isSlabBTESolution_iff (P : SlabTransportProblem) (ψ : ℝ → ℝ → ℝ → ℝ) :
    IsSlabBTESolution P ψ ↔
      (∀ x ∈ Set.Icc 0 P.length, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
        DifferentiableAt ℝ (fun τ ↦ ψ x μ τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ ψ ξ μ t) x ∧
        IntervalIntegrable (fun μ' ↦ ψ x μ' t) MeasureTheory.volume (-1) 1 ∧
        bteLHS P.speed P.sigmaT ψ x μ t = bteRHS P.sigmaS P.source ψ x t) ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → ψ 0 μ t = P.inflowLeft μ t) ∧
      (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ∀ t : ℝ, 0 ≤ t → ψ P.length μ t = P.inflowRight μ t) ∧
      (∀ x ∈ Set.Icc 0 P.length, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ψ x μ 0 = P.initFlux x μ) := Iff.rfl

/-- Spatially uniform, source-free slab transport benchmark problem with constant cross sections
$\sigma_t, \sigma_s$ and exponentially decaying boundary inflow matching pure absorption decay. -/
noncomputable def uniformDecayProblem (v X sigmaT₀ sigmaS₀ psi₀ : ℝ)
    (hv : 0 < v) (hX : 0 < X) (hs0 : 0 ≤ sigmaS₀) (hst : sigmaS₀ ≤ sigmaT₀) :
    SlabTransportProblem where
  speed := v
  length := X
  sigmaT _ _ := sigmaT₀
  sigmaS _ _ := sigmaS₀
  source _ _ := 0
  inflowLeft _ t := psi₀ * Real.exp (-v * (sigmaT₀ - sigmaS₀) * t)
  inflowRight _ t := psi₀ * Real.exp (-v * (sigmaT₀ - sigmaS₀) * t)
  initFlux _ _ := psi₀
  speed_pos := by exact hv
  length_pos := by exact hX
  sigmaS_nonneg := by intro _ _; exact hs0
  sigmaS_le_sigmaT := by intro _ _; exact hst

/-- Spatially uniform classical angular flux
$\psi(x, \mu, t) = \psi_0 e^{-v(\sigma_t - \sigma_s)t}$. -/
noncomputable def uniformDecayFlux (v sigmaT₀ sigmaS₀ psi₀ : ℝ) (_x _μ t : ℝ) : ℝ :=
  psi₀ * Real.exp (-v * (sigmaT₀ - sigmaS₀) * t)
theorem uniformDecayFlux_def (v sigmaT₀ sigmaS₀ psi₀ : ℝ) :
    uniformDecayFlux v sigmaT₀ sigmaS₀ psi₀ =
      fun _x _μ t ↦ psi₀ * Real.exp (-v * (sigmaT₀ - sigmaS₀) * t) := rfl
@[simp, grind =] theorem uniformDecayFlux_apply (v sigmaT₀ sigmaS₀ psi₀ x μ t : ℝ) :
    uniformDecayFlux v sigmaT₀ sigmaS₀ psi₀ x μ t =
      psi₀ * Real.exp (-v * (sigmaT₀ - sigmaS₀) * t) := rfl

/-- Smoothness of `uniformDecayFlux` on phase-time space $\mathbb{R}^3$. -/
theorem contDiff_uniformDecayFlux (v sigmaT₀ sigmaS₀ psi₀ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦
      uniformDecayFlux v sigmaT₀ sigmaS₀ psi₀ p.1 p.2.1 p.2.2) := by
  simp only [uniformDecayFlux_apply]; fun_prop

/-- Non-vacuity witness: `uniformDecayFlux` is an exact classical solution of
`uniformDecayProblem` for any positive speed $v$, positive thickness $X$, cross sections
$0 \le \sigma_s \le \sigma_t$, and initial amplitude $\psi_0$. -/
theorem isSlabBTESolution_uniformDecayFlux (v X sigmaT₀ sigmaS₀ psi₀ : ℝ)
    (hv : 0 < v) (hX : 0 < X) (hs0 : 0 ≤ sigmaS₀) (hst : sigmaS₀ ≤ sigmaT₀) :
    IsSlabBTESolution (uniformDecayProblem v X sigmaT₀ sigmaS₀ psi₀ hv hX hs0 hst)
      (uniformDecayFlux v sigmaT₀ sigmaS₀ psi₀) := by
  refine ⟨?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ ?_⟩
  · intro x _ μ _ t _
    have hdt : HasDerivAt (fun τ ↦ uniformDecayFlux v sigmaT₀ sigmaS₀ psi₀ x μ τ)
        (psi₀ * (Real.exp (-v * (sigmaT₀ - sigmaS₀) * t) * (-v * (sigmaT₀ - sigmaS₀)))) t := by
      simp only [uniformDecayFlux_apply]
      have hlin : HasDerivAt (fun τ : ℝ ↦ -v * (sigmaT₀ - sigmaS₀) * τ)
          (-v * (sigmaT₀ - sigmaS₀)) t := by
        simpa using (hasDerivAt_id t).const_mul (-v * (sigmaT₀ - sigmaS₀))
      exact hlin.exp.const_mul psi₀
    have hdx : HasDerivAt (fun ξ ↦ uniformDecayFlux v sigmaT₀ sigmaS₀ psi₀ ξ μ t) 0 x :=
      hasDerivAt_const x _
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, intervalIntegrable_const, ?_⟩
    rw [bteLHS_apply, bteRHS_apply, partialT_apply, partialX_apply, hdt.deriv, hdx.deriv]
    simp only [scalarFlux_apply, uniformDecayProblem, uniformDecayFlux_apply,
      integral_neg_one_one_const]
    have hv0 : v ≠ 0 := hv.ne'
    field_simp [hv0]; ring
  · simp [uniformDecayFlux_apply, uniformDecayProblem]

/-- Solution predicate for the continuous Low-Order Second Moment (LOSM) PDE system
$\frac{1}{v}\partial_t \phi + \partial_x J + \sigma_a \phi = q$ and
$\frac{1}{v}\partial_t J + \frac{1}{3}\partial_x \phi + \sigma_t J = \partial_x F$
on $x \in [0, X]$, $t \ge 0$, with differentiability guards on $\phi$, $J$, and $F$. -/
def IsLOSMSolution (v length : ℝ) (sigmaA sigmaT q F phi J : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 length, ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableAt ℝ (fun τ ↦ phi x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ phi ξ t) x ∧
    DifferentiableAt ℝ (fun τ ↦ J x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ J ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ F ξ t) x ∧
    (1 / v) * partialT2 phi x t + partialX2 J x t + sigmaA x t * phi x t = q x t ∧
    (1 / v) * partialT2 J x t + (1 / 3) * partialX2 phi x t + sigmaT x t * J x t = partialX2 F x t

theorem isLOSMSolution_def (v length : ℝ) (sigmaA sigmaT q F phi J : ℝ → ℝ → ℝ) :
    IsLOSMSolution v length sigmaA sigmaT q F phi J =
      (∀ x ∈ Set.Icc 0 length, ∀ t ∈ Set.Ici (0 : ℝ),
        DifferentiableAt ℝ (fun τ ↦ phi x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ phi ξ t) x ∧
        DifferentiableAt ℝ (fun τ ↦ J x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ J ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ F ξ t) x ∧
        (1 / v) * partialT2 phi x t + partialX2 J x t + sigmaA x t * phi x t = q x t ∧
        (1 / v) * partialT2 J x t + (1 / 3) * partialX2 phi x t + sigmaT x t * J x t =
          partialX2 F x t) := rfl

@[simp, grind =] theorem isLOSMSolution_iff (v length : ℝ) (sigmaA sigmaT q F phi J : ℝ → ℝ → ℝ) :
    IsLOSMSolution v length sigmaA sigmaT q F phi J ↔
      ∀ x ∈ Set.Icc 0 length, ∀ t ∈ Set.Ici (0 : ℝ),
        DifferentiableAt ℝ (fun τ ↦ phi x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ phi ξ t) x ∧
        DifferentiableAt ℝ (fun τ ↦ J x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ J ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ F ξ t) x ∧
        (1 / v) * partialT2 phi x t + partialX2 J x t + sigmaA x t * phi x t = q x t ∧
        (1 / v) * partialT2 J x t + (1 / 3) * partialX2 phi x t + sigmaT x t * J x t =
          partialX2 F x t := Iff.rfl

private theorem hasDerivAt_fst_of_contDiff {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (z μ : ℝ) :
    HasDerivAt (fun y ↦ g y μ) (fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (z, μ) (1, 0)) z := by
  have hf := (hg.differentiable one_ne_zero (z, μ)).hasFDerivAt
  have hp : HasDerivAt (fun y : ℝ ↦ (y, μ)) (1, 0) z :=
    (hasDerivAt_id' z).prodMk (hasDerivAt_const z μ)
  exact hf.comp_hasDerivAt z hp

private theorem continuous_deriv_fst_of_contDiff {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (z : ℝ) :
    Continuous (fun μ ↦ deriv (fun y ↦ g y μ) z) := by
  have hEq : (fun μ ↦ deriv (fun y ↦ g y μ) z) =
      fun μ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (z, μ) (1, 0) :=
    funext fun μ ↦ (hasDerivAt_fst_of_contDiff hg z μ).deriv
  rw [hEq]
  exact ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
    (continuous_const.prodMk continuous_id)

private theorem hasDerivAt_integral_neg_one_one_of_contDiff {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (z₀ : ℝ) :
    HasDerivAt (fun z ↦ ∫ μ in (-1 : ℝ)..1, g z μ)
      (∫ μ in (-1 : ℝ)..1, deriv (fun z ↦ g z μ) z₀) z₀ := by
  let g' : ℝ → ℝ → ℝ := fun z μ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (z, μ) (1, 0)
  have hg'_cont : Continuous (fun p : ℝ × ℝ ↦ g' p.1 p.2) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
    hg'_cont.continuousOn
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := MeasureTheory.volume) (a := -1) (b := 1)
    (F := g) (F' := g') (x₀ := z₀) (s := Metric.closedBall z₀ 1) (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (cint (hg.continuous.comp (continuous_const.prodMk continuous_id)))
    ((hg'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun μ hμ z hz ↦ hC (z, μ) ⟨hz, Set.uIoc_subset_uIcc hμ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun μ _ z _ ↦ hasDerivAt_fst_of_contDiff hg z μ)
  have hg'_eq : ∀ μ, g' z₀ μ = deriv (fun y ↦ g y μ) z₀ :=
    fun μ ↦ (hasDerivAt_fst_of_contDiff hg z₀ μ).deriv.symm
  simpa only [hg'_eq] using hdom.2

/-- **Exact continuous LOSM closure derivation**: for every $C^1$ classical solution $\psi$ of a
1D slab BTE problem `P`, the scalar flux $\phi = \mathrm{scalarFlux}\,\psi$, angular current
$J = \mathrm{angularCurrent}\,\psi$, and second-moment closure factor
$F = \mathrm{secondMomentFactor}\,\psi$ satisfy the continuous LOSM system `IsLOSMSolution`. -/
theorem losm_of_isSlabBTESolution {P : SlabTransportProblem} {ψ : ℝ → ℝ → ℝ → ℝ}
    (hSol : IsSlabBTESolution P ψ)
    (hSmooth : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2)) :
    IsLOSMSolution P.speed P.length P.sigmaA P.sigmaT P.source
      (secondMomentFactor ψ) (scalarFlux ψ) (angularCurrent ψ) := by
  intro x hx t ht
  have hψ_t : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ x p.2 p.1) :=
    hSmooth.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
  have hψ_x : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.1 p.2 t) :=
    hSmooth.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hd_phi_t := hasDerivAt_integral_neg_one_one_of_contDiff (g := fun τ μ ↦ ψ x μ τ) hψ_t t
  have hd_phi_x := hasDerivAt_integral_neg_one_one_of_contDiff (g := fun ξ μ ↦ ψ ξ μ t) hψ_x x
  have hd_J_t := hasDerivAt_integral_neg_one_one_of_contDiff
    (g := fun τ μ ↦ μ * ψ x μ τ) (contDiff_snd.mul hψ_t) t
  have hd_J_x := hasDerivAt_integral_neg_one_one_of_contDiff
    (g := fun ξ μ ↦ μ * ψ ξ μ t) (contDiff_snd.mul hψ_x) x
  have hd_F_x := hasDerivAt_integral_neg_one_one_of_contDiff
    (g := fun ξ μ ↦ (1 / 3 - μ ^ 2) * ψ ξ μ t)
    ((contDiff_const.sub (contDiff_snd.pow 2)).mul hψ_x) x
  have hPt_cont : Continuous (fun μ ↦ partialT ψ x μ t) :=
    continuous_deriv_fst_of_contDiff (g := fun τ μ ↦ ψ x μ τ) hψ_t t
  have hPx_cont : Continuous (fun μ ↦ partialX ψ x μ t) :=
    continuous_deriv_fst_of_contDiff (g := fun ξ μ ↦ ψ ξ μ t) hψ_x x
  have hψ_cont : Continuous (fun μ ↦ ψ x μ t) :=
    hψ_x.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨hd_phi_t.differentiableAt, hd_phi_x.differentiableAt,
    hd_J_t.differentiableAt, hd_J_x.differentiableAt, hd_F_x.differentiableAt, ?_, ?_⟩
  · have hbte0 : ∫ μ in (-1 : ℝ)..1, bteLHS P.speed P.sigmaT ψ x μ t =
        ∫ μ in (-1 : ℝ)..1, bteRHS P.sigmaS P.source ψ x t :=
      intervalIntegral.integral_congr fun μ hμ ↦
        (hSol.1 x hx μ (by rwa [Set.uIcc_of_le (by norm_num)] at hμ) t ht).2.2.2
    have hrhs0 : ∫ μ in (-1 : ℝ)..1, bteRHS P.sigmaS P.source ψ x t =
        P.sigmaS x t * scalarFlux ψ x t + P.source x t := by
      rw [bteRHS_def, integral_neg_one_one_const]; ring
    have hlhs0 : ∫ μ in (-1 : ℝ)..1, bteLHS P.speed P.sigmaT ψ x μ t =
        (1 / P.speed) * partialT2 (scalarFlux ψ) x t +
          partialX2 (angularCurrent ψ) x t + P.sigmaT x t * scalarFlux ψ x t := by
      simp only [bteLHS_apply, partialT2_apply, partialX2_apply, scalarFlux_apply,
        angularCurrent_apply, hd_phi_t.deriv, hd_J_x.deriv]
      rw [show (fun μ ↦ deriv (fun ξ ↦ μ * ψ ξ μ t) x) = fun μ ↦ μ * partialX ψ x μ t from
        funext fun μ ↦ deriv_const_mul μ
          (hasDerivAt_fst_of_contDiff (g := fun ξ μ ↦ ψ ξ μ t) hψ_x x μ).differentiableAt]
      have hi1 : IntervalIntegrable (fun μ ↦ 1 / P.speed * partialT ψ x μ t)
          MeasureTheory.volume (-1) 1 := cint (by fun_prop)
      have hi2 : IntervalIntegrable (fun μ ↦ μ * partialX ψ x μ t)
          MeasureTheory.volume (-1) 1 := cint (by fun_prop)
      have hi3 : IntervalIntegrable (fun μ ↦ P.sigmaT x t * ψ x μ t)
          MeasureTheory.volume (-1) 1 := cint (by fun_prop)
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
    rw [hlhs0, hrhs0] at hbte0
    simp only [SlabTransportProblem.sigmaA_apply]; linarith
  · have hbte1 : ∫ μ in (-1 : ℝ)..1, μ * bteLHS P.speed P.sigmaT ψ x μ t =
        ∫ μ in (-1 : ℝ)..1, μ * bteRHS P.sigmaS P.source ψ x t :=
      intervalIntegral.integral_congr fun μ hμ ↦ by
        rw [(hSol.1 x hx μ (by rwa [Set.uIcc_of_le (by norm_num)] at hμ) t ht).2.2.2]
    have hrhs1 : ∫ μ in (-1 : ℝ)..1, μ * bteRHS P.sigmaS P.source ψ x t = 0 := by
      rw [show (fun μ : ℝ ↦ μ * bteRHS P.sigmaS P.source ψ x t) =
          fun μ ↦ bteRHS P.sigmaS P.source ψ x t * μ by ext μ; ring,
        intervalIntegral.integral_const_mul, integral_neg_one_one_id, mul_zero]
    have hlhs1 : ∫ μ in (-1 : ℝ)..1, μ * bteLHS P.speed P.sigmaT ψ x μ t =
        (1 / P.speed) * partialT2 (angularCurrent ψ) x t +
          ((1 / 3) * partialX2 (scalarFlux ψ) x t - partialX2 (secondMomentFactor ψ) x t) +
          P.sigmaT x t * angularCurrent ψ x t := by
      simp only [bteLHS_apply, partialT2_apply, partialX2_apply, scalarFlux_apply,
        angularCurrent_apply, secondMomentFactor_apply,
        hd_J_t.deriv, hd_phi_x.deriv, hd_F_x.deriv]
      rw [show (fun μ ↦ deriv (fun τ ↦ μ * ψ x μ τ) t) = fun μ ↦ μ * partialT ψ x μ t from
          funext fun μ ↦ deriv_const_mul μ
            (hasDerivAt_fst_of_contDiff (g := fun τ μ ↦ ψ x μ τ) hψ_t t μ).differentiableAt,
        show (fun μ ↦ deriv (fun ξ ↦ (1 / 3 - μ ^ 2) * ψ ξ μ t) x) =
          fun μ ↦ (1 / 3 - μ ^ 2) * partialX ψ x μ t from funext fun μ ↦
          deriv_const_mul (1 / 3 - μ ^ 2)
            (hasDerivAt_fst_of_contDiff (g := fun ξ μ ↦ ψ ξ μ t) hψ_x x μ).differentiableAt,
        show (fun μ : ℝ ↦ μ * ((1 / P.speed) * partialT ψ x μ t + μ * partialX ψ x μ t +
          P.sigmaT x t * ψ x μ t)) =
          fun μ ↦ (1 / P.speed) * (μ * partialT ψ x μ t) +
            ((1 / 3) * partialX ψ x μ t - (1 / 3 - μ ^ 2) * partialX ψ x μ t) +
            P.sigmaT x t * (μ * ψ x μ t) by ext μ; ring]
      have hi1 : IntervalIntegrable (fun μ ↦ 1 / P.speed * (μ * partialT ψ x μ t))
          MeasureTheory.volume (-1) 1 := cint (by fun_prop)
      have hi2a : IntervalIntegrable (fun μ ↦ (1 / 3 : ℝ) * partialX ψ x μ t)
          MeasureTheory.volume (-1) 1 := cint (by fun_prop)
      have hi2b : IntervalIntegrable (fun μ ↦ (1 / 3 - μ ^ 2) * partialX ψ x μ t)
          MeasureTheory.volume (-1) 1 := cint (by fun_prop)
      have hi3 : IntervalIntegrable (fun μ ↦ P.sigmaT x t * (μ * ψ x μ t))
          MeasureTheory.volume (-1) 1 := cint (by fun_prop)
      rw [intervalIntegral.integral_add (hi1.add (hi2a.sub hi2b)) hi3,
        intervalIntegral.integral_add hi1 (hi2a.sub hi2b),
        intervalIntegral.integral_sub hi2a hi2b,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      rfl
    rw [hlhs1, hrhs1] at hbte1; linarith

/-- Non-vacuity witness for `losm_of_isSlabBTESolution`: the moments of `uniformDecayFlux`
solve the continuous LOSM system of `uniformDecayProblem`. -/
theorem isLOSMSolution_uniformDecayFlux (v X sigmaT₀ sigmaS₀ psi₀ : ℝ)
    (hv : 0 < v) (hX : 0 < X) (hs0 : 0 ≤ sigmaS₀) (hst : sigmaS₀ ≤ sigmaT₀) :
    let P := uniformDecayProblem v X sigmaT₀ sigmaS₀ psi₀ hv hX hs0 hst
    let ψ := uniformDecayFlux v sigmaT₀ sigmaS₀ psi₀
    IsLOSMSolution P.speed P.length P.sigmaA P.sigmaT P.source
      (secondMomentFactor ψ) (scalarFlux ψ) (angularCurrent ψ) :=
  losm_of_isSlabBTESolution
    (isSlabBTESolution_uniformDecayFlux v X sigmaT₀ sigmaS₀ psi₀ hv hX hs0 hst)
    (contDiff_uniformDecayFlux v sigmaT₀ sigmaS₀ psi₀ 1)

/-! ### Spatial slab mesh and Linear-Discontinuous (LD) basis / spatial moments -/

/-- One-dimensional slab spatial mesh $0 = x_0 < x_1 < \dots < x_I$ with $I$ cells. -/
@[ext]
structure SlabMesh (I : ℕ) where
  /-- Ordered cell-edge coordinates $\{x_k\}_{k=0}^I$. -/
  nodes : Fin (I + 1) → ℝ
  /-- Strict monotonicity of mesh node coordinates. -/
  strictMono_nodes : StrictMono nodes
  /-- Left slab boundary fixed at $x_0 = 0$. -/
  nodes_zero : nodes 0 = 0

/-- Total slab length $X = x_I$ of a spatial mesh. -/
def SlabMesh.slabLength {I : ℕ} (mesh : SlabMesh I) : ℝ := mesh.nodes (Fin.last I)
theorem SlabMesh.slabLength_def {I : ℕ} (mesh : SlabMesh I) :
    mesh.slabLength = mesh.nodes (Fin.last I) := rfl
@[simp, grind =] theorem SlabMesh.slabLength_apply {I : ℕ} (mesh : SlabMesh I) :
    mesh.slabLength = mesh.nodes (Fin.last I) := rfl

/-- Left endpoint $x_i$ of cell $i$. -/
def SlabMesh.cellLeft {I : ℕ} (mesh : SlabMesh I) (i : Fin I) : ℝ := mesh.nodes i.castSucc
theorem SlabMesh.cellLeft_def {I : ℕ} (mesh : SlabMesh I) :
    mesh.cellLeft = fun i ↦ mesh.nodes i.castSucc := rfl
@[simp, grind =] theorem SlabMesh.cellLeft_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    mesh.cellLeft i = mesh.nodes i.castSucc := rfl

/-- Right endpoint $x_{i+1}$ of cell $i$. -/
def SlabMesh.cellRight {I : ℕ} (mesh : SlabMesh I) (i : Fin I) : ℝ := mesh.nodes i.succ
theorem SlabMesh.cellRight_def {I : ℕ} (mesh : SlabMesh I) :
    mesh.cellRight = fun i ↦ mesh.nodes i.succ := rfl
@[simp, grind =] theorem SlabMesh.cellRight_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    mesh.cellRight i = mesh.nodes i.succ := rfl

/-- Width $\Delta x_i = x_{i+1} - x_i$ of cell $i$. -/
def SlabMesh.cellWidth {I : ℕ} (mesh : SlabMesh I) (i : Fin I) : ℝ :=
  mesh.cellRight i - mesh.cellLeft i
theorem SlabMesh.cellWidth_def {I : ℕ} (mesh : SlabMesh I) :
    mesh.cellWidth = fun i ↦ mesh.cellRight i - mesh.cellLeft i := rfl
@[simp, grind =] theorem SlabMesh.cellWidth_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    mesh.cellWidth i = mesh.cellRight i - mesh.cellLeft i := rfl

/-- Every cell has left endpoint strictly less than right endpoint. -/
theorem SlabMesh.cellLeft_lt_cellRight {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    mesh.cellLeft i < mesh.cellRight i := mesh.strictMono_nodes Fin.castSucc_lt_succ

/-- Every cell width $\Delta x_i$ is strictly positive. -/
theorem SlabMesh.cellWidth_pos {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    0 < mesh.cellWidth i := sub_pos.mpr (mesh.cellLeft_lt_cellRight i)

/-- Midpoint $\bar{x}_i = \frac{1}{2}(x_{i+1} + x_i)$ of cell $i$. -/
noncomputable def SlabMesh.cellMid {I : ℕ} (mesh : SlabMesh I) (i : Fin I) : ℝ :=
  (mesh.cellRight i + mesh.cellLeft i) / 2
theorem SlabMesh.cellMid_def {I : ℕ} (mesh : SlabMesh I) :
    mesh.cellMid = fun i ↦ (mesh.cellRight i + mesh.cellLeft i) / 2 := rfl
@[simp, grind =] theorem SlabMesh.cellMid_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    mesh.cellMid i = (mesh.cellRight i + mesh.cellLeft i) / 2 := rfl

/-- Predicate stating that every cell in `mesh` has uniform width `h`. -/
def SlabMesh.IsUniform {I : ℕ} (mesh : SlabMesh I) (h : ℝ) : Prop :=
  ∀ i : Fin I, mesh.cellWidth i = h
theorem SlabMesh.isUniform_def {I : ℕ} (mesh : SlabMesh I) (h : ℝ) :
    mesh.IsUniform h = (∀ i : Fin I, mesh.cellWidth i = h) := rfl
@[simp, grind =] theorem SlabMesh.isUniform_iff {I : ℕ} (mesh : SlabMesh I) (h : ℝ) :
    mesh.IsUniform h ↔ ∀ i : Fin I, mesh.cellWidth i = h := Iff.rfl

/-- Uniform slab mesh on $[0, X]$ with $I > 0$ equal-width cells $\Delta x = X / I$. -/
noncomputable def uniformSlabMesh (I : ℕ) (hI : 0 < I) (X : ℝ) (hX : 0 < X) : SlabMesh I where
  nodes k := (k : ℝ) * (X / I)
  strictMono_nodes := by
    intro a b hab
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (div_pos hX (Nat.cast_pos.mpr hI))
  nodes_zero := by simp

/-- The total length of `uniformSlabMesh I hI X hX` equals `X`. -/
theorem uniformSlabMesh_slabLength (I : ℕ) (hI : 0 < I) (X : ℝ) (hX : 0 < X) :
    (uniformSlabMesh I hI X hX).slabLength = X := by
  simp only [SlabMesh.slabLength_apply, uniformSlabMesh, Fin.val_last]
  exact mul_div_cancel₀ X (Nat.cast_ne_zero.mpr hI.ne')

/-- Every cell of `uniformSlabMesh I hI X hX` has width `X / I`. -/
theorem uniformSlabMesh_cellWidth (I : ℕ) (hI : 0 < I) (X : ℝ) (hX : 0 < X) (i : Fin I) :
    (uniformSlabMesh I hI X hX).cellWidth i = X / I := by
  simp only [SlabMesh.cellWidth_apply, SlabMesh.cellRight_apply, SlabMesh.cellLeft_apply,
    uniformSlabMesh, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- `uniformSlabMesh I hI X hX` is uniform of step size `X / I`. -/
theorem uniformSlabMesh_isUniform (I : ℕ) (hI : 0 < I) (X : ℝ) (hX : 0 < X) :
    (uniformSlabMesh I hI X hX).IsUniform (X / I) := uniformSlabMesh_cellWidth I hI X hX

/-- Cell-average functional $\bar{f}_i = \frac{1}{\Delta x_i}\int_{x_i}^{x_{i+1}} f(x)\,dx$. -/
noncomputable def cellAvg {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (f : ℝ → ℝ) : ℝ :=
  (1 / mesh.cellWidth i) * ∫ x in mesh.cellLeft i..mesh.cellRight i, f x
theorem cellAvg_def {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    cellAvg mesh i =
      fun f ↦ (1 / mesh.cellWidth i) * ∫ x in mesh.cellLeft i..mesh.cellRight i, f x := rfl
@[simp, grind =] theorem cellAvg_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (f : ℝ → ℝ) :
    cellAvg mesh i f =
      (1 / mesh.cellWidth i) * ∫ x in mesh.cellLeft i..mesh.cellRight i, f x := rfl

/-- First spatial moment (FSM) functional
$\hat{f}_i = \frac{6}{\Delta x_i^2}\int_{x_i}^{x_{i+1}} (x - \bar{x}_i)\,f(x)\,dx$. -/
noncomputable def cellFSM {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (f : ℝ → ℝ) : ℝ :=
  (6 / (mesh.cellWidth i) ^ 2) *
    ∫ x in mesh.cellLeft i..mesh.cellRight i, (x - mesh.cellMid i) * f x
theorem cellFSM_def {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    cellFSM mesh i = fun f ↦ (6 / (mesh.cellWidth i) ^ 2) *
      ∫ x in mesh.cellLeft i..mesh.cellRight i, (x - mesh.cellMid i) * f x := rfl
@[simp, grind =] theorem cellFSM_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (f : ℝ → ℝ) :
    cellFSM mesh i f = (6 / (mesh.cellWidth i) ^ 2) *
      ∫ x in mesh.cellLeft i..mesh.cellRight i, (x - mesh.cellMid i) * f x := rfl

/-- Discontinuous right-edge corner value $u_R = \bar{u} + \hat{u}$ in the LD representation. -/
def cornerRight (uBar uHat : ℝ) : ℝ := uBar + uHat
theorem cornerRight_def : cornerRight = fun uBar uHat ↦ uBar + uHat := rfl
theorem cornerRight_apply (uBar uHat : ℝ) : cornerRight uBar uHat = uBar + uHat := rfl

/-- Discontinuous left-edge corner value $u_L = \bar{u} - \hat{u}$ in the LD representation. -/
def cornerLeft (uBar uHat : ℝ) : ℝ := uBar - uHat
theorem cornerLeft_def : cornerLeft = fun uBar uHat ↦ uBar - uHat := rfl
theorem cornerLeft_apply (uBar uHat : ℝ) : cornerLeft uBar uHat = uBar - uHat := rfl

/-- Sum of right and left LD corner values equals twice the cell average. -/
@[simp, grind =] theorem cornerRight_add_cornerLeft (uBar uHat : ℝ) :
    cornerRight uBar uHat + cornerLeft uBar uHat = 2 * uBar := by
  rw [cornerRight_apply, cornerLeft_apply]; ring

/-- Difference of right and left LD corner values equals twice the first spatial moment. -/
@[simp, grind =] theorem cornerRight_sub_cornerLeft (uBar uHat : ℝ) :
    cornerRight uBar uHat - cornerLeft uBar uHat = 2 * uHat := by
  rw [cornerRight_apply, cornerLeft_apply]; ring

/-- Arithmetic mean of right and left LD corner values recovers the cell average. -/
@[grind =] theorem cornerRight_add_cornerLeft_div_two (uBar uHat : ℝ) :
    (cornerRight uBar uHat + cornerLeft uBar uHat) / 2 = uBar := by simp

/-- Half-difference of right and left LD corner values recovers the first spatial moment. -/
@[grind =] theorem cornerRight_sub_cornerLeft_div_two (uBar uHat : ℝ) :
    (cornerRight uBar uHat - cornerLeft uBar uHat) / 2 = uHat := by simp

/-- Left linear-discontinuous basis function $B_{L,i}(x) = (x_{i+1} - x) / \Delta x_i$. -/
noncomputable def ldBasisLeft {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (x : ℝ) : ℝ :=
  (mesh.cellRight i - x) / mesh.cellWidth i
theorem ldBasisLeft_def {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    ldBasisLeft mesh i = fun x ↦ (mesh.cellRight i - x) / mesh.cellWidth i := rfl
@[simp, grind =] theorem ldBasisLeft_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (x : ℝ) :
    ldBasisLeft mesh i x = (mesh.cellRight i - x) / mesh.cellWidth i := rfl

/-- Right linear-discontinuous basis function $B_{R,i}(x) = (x - x_i) / \Delta x_i$. -/
noncomputable def ldBasisRight {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (x : ℝ) : ℝ :=
  (x - mesh.cellLeft i) / mesh.cellWidth i
theorem ldBasisRight_def {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    ldBasisRight mesh i = fun x ↦ (x - mesh.cellLeft i) / mesh.cellWidth i := rfl
@[simp, grind =] theorem ldBasisRight_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (x : ℝ) :
    ldBasisRight mesh i x = (x - mesh.cellLeft i) / mesh.cellWidth i := rfl

/-- Linear-discontinuous cell representation $u_L B_{L,i}(x) + u_R B_{R,i}(x)$ from corners. -/
noncomputable def ldCellApprox {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (uL uR x : ℝ) : ℝ :=
  uL * ldBasisLeft mesh i x + uR * ldBasisRight mesh i x
theorem ldCellApprox_def {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (uL uR : ℝ) :
    ldCellApprox mesh i uL uR =
      fun x ↦ uL * ldBasisLeft mesh i x + uR * ldBasisRight mesh i x := rfl
@[simp, grind =]
theorem ldCellApprox_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (uL uR x : ℝ) :
    ldCellApprox mesh i uL uR x = uL * ldBasisLeft mesh i x + uR * ldBasisRight mesh i x := rfl

/-- Partition of unity for the LD cell basis functions: $B_{L,i}(x) + B_{R,i}(x) = 1$. -/
theorem ldBasisLeft_add_ldBasisRight {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (x : ℝ) :
    ldBasisLeft mesh i x + ldBasisRight mesh i x = 1 := by
  have hw : mesh.cellWidth i ≠ 0 := (mesh.cellWidth_pos i).ne'
  simp only [ldBasisLeft_apply, ldBasisRight_apply]
  rw [← add_div, show (mesh.cellRight i - x) + (x - mesh.cellLeft i) = mesh.cellWidth i by
    rw [SlabMesh.cellWidth_apply]; ring, div_self hw]

/-- Linear mode identity: $B_{R,i}(x) - B_{L,i}(x) = \frac{2}{\Delta x_i}(x - \bar{x}_i)$. -/
theorem ldBasisRight_sub_ldBasisLeft {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (x : ℝ) :
    ldBasisRight mesh i x - ldBasisLeft mesh i x =
      (2 / mesh.cellWidth i) * (x - mesh.cellMid i) := by
  have hw : mesh.cellWidth i ≠ 0 := (mesh.cellWidth_pos i).ne'
  simp only [ldBasisLeft_apply, ldBasisRight_apply, SlabMesh.cellMid_apply]
  field_simp [hw]; ring

/-- `ldCellApprox` evaluates to `uL` at the left cell boundary. -/
theorem ldCellApprox_cellLeft {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (uL uR : ℝ) :
    ldCellApprox mesh i uL uR (mesh.cellLeft i) = uL := by
  have hw : mesh.cellWidth i ≠ 0 := (mesh.cellWidth_pos i).ne'
  simp only [ldCellApprox_apply, ldBasisLeft_apply, ldBasisRight_apply, sub_self, zero_div,
    mul_zero, add_zero, ← SlabMesh.cellWidth_apply, div_self hw, mul_one]

/-- `ldCellApprox` evaluates to `uR` at the right cell boundary. -/
theorem ldCellApprox_cellRight {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (uL uR : ℝ) :
    ldCellApprox mesh i uL uR (mesh.cellRight i) = uR := by
  have hw : mesh.cellWidth i ≠ 0 := (mesh.cellWidth_pos i).ne'
  simp only [ldCellApprox_apply, ldBasisLeft_apply, ldBasisRight_apply, sub_self, zero_div,
    mul_zero, zero_add, ← SlabMesh.cellWidth_apply, div_self hw, mul_one]

/-- Equivalence of nodal corner and modal Legendre representations of an LD cell function:
$(u_L B_{L,i} + u_R B_{R,i})(x) = \bar{u} + \frac{2}{\Delta x_i}(x - \bar{x}_i)\hat{u}$. -/
theorem ldCellApprox_corners_eq_modal {I : ℕ} (mesh : SlabMesh I) (i : Fin I)
    (uBar uHat x : ℝ) :
    ldCellApprox mesh i (cornerLeft uBar uHat) (cornerRight uBar uHat) x =
      uBar + (2 / mesh.cellWidth i) * (x - mesh.cellMid i) * uHat := by
  rw [ldCellApprox_apply, cornerLeft_apply, cornerRight_apply]
  have hsum := ldBasisLeft_add_ldBasisRight mesh i x
  have hdiff := ldBasisRight_sub_ldBasisLeft mesh i x
  calc (uBar - uHat) * ldBasisLeft mesh i x + (uBar + uHat) * ldBasisRight mesh i x
      = uBar * (ldBasisLeft mesh i x + ldBasisRight mesh i x) +
          (ldBasisRight mesh i x - ldBasisLeft mesh i x) * uHat := by ring
    _ = uBar + (2 / mesh.cellWidth i) * (x - mesh.cellMid i) * uHat := by rw [hsum, hdiff]; ring

/-- $L^2$-orthogonality of constant and linear Legendre modes on cell $i$:
$\int_{x_i}^{x_{i+1}} (x - \bar{x}_i)\,dx = 0$. -/
theorem integral_sub_cellMid_eq_zero {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    ∫ x in mesh.cellLeft i..mesh.cellRight i, (x - mesh.cellMid i) = 0 := by
  have hx : ∫ x in mesh.cellLeft i..mesh.cellRight i, x =
      ((mesh.cellRight i) ^ 2 - (mesh.cellLeft i) ^ 2) / 2 := by simp
  rw [intervalIntegral.integral_sub (cint (by fun_prop)) (cint (by fun_prop)), hx,
    intervalIntegral.integral_const, smul_eq_mul, SlabMesh.cellMid_apply]; ring

/-- Quadratic moment of the centered linear mode on cell $i$:
$\int_{x_i}^{x_{i+1}} (x - \bar{x}_i)^2\,dx = \Delta x_i^3 / 12$. -/
theorem integral_sub_cellMid_sq {I : ℕ} (mesh : SlabMesh I) (i : Fin I) :
    ∫ x in mesh.cellLeft i..mesh.cellRight i, (x - mesh.cellMid i) ^ 2 =
      (mesh.cellWidth i) ^ 3 / 12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 2) (mesh.cellMid i), integral_pow]
  simp only [SlabMesh.cellMid_apply, SlabMesh.cellWidth_apply]; ring

/-- Cell average of a constant function equals that constant. -/
theorem cellAvg_const {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (c : ℝ) :
    cellAvg mesh i (fun _ ↦ c) = c := by
  have hw : mesh.cellWidth i ≠ 0 := (mesh.cellWidth_pos i).ne'
  simp only [cellAvg_apply, intervalIntegral.integral_const, smul_eq_mul,
    ← SlabMesh.cellWidth_apply]
  field_simp [hw]

/-- First spatial moment of a constant function vanishes. -/
theorem cellFSM_const {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (c : ℝ) :
    cellFSM mesh i (fun _ ↦ c) = 0 := by
  simp only [cellFSM_apply, intervalIntegral.integral_mul_const, integral_sub_cellMid_eq_zero,
    zero_mul, mul_zero]

/-- Cell average of an affine function $a + b x$ equals its midpoint value $a + b\bar{x}_i$. -/
theorem cellAvg_affine {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (a b : ℝ) :
    cellAvg mesh i (fun x ↦ a + b * x) = a + b * mesh.cellMid i := by
  have hw : mesh.cellWidth i ≠ 0 := (mesh.cellWidth_pos i).ne'
  rw [cellAvg_apply, show (fun x : ℝ ↦ a + b * x) =
      fun x ↦ (a + b * mesh.cellMid i) + b * (x - mesh.cellMid i) by ext x; ring,
    intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_sub_cellMid_eq_zero, mul_zero, add_zero, ← SlabMesh.cellWidth_apply]
  field_simp [hw]

/-- First spatial moment of an affine function $a + b x$ equals $b\,\Delta x_i / 2$. -/
theorem cellFSM_affine {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (a b : ℝ) :
    cellFSM mesh i (fun x ↦ a + b * x) = b * mesh.cellWidth i / 2 := by
  have hw : mesh.cellWidth i ≠ 0 := (mesh.cellWidth_pos i).ne'
  rw [cellFSM_apply, show (fun x : ℝ ↦ (x - mesh.cellMid i) * (a + b * x)) =
      fun x ↦ (a + b * mesh.cellMid i) * (x - mesh.cellMid i) +
        b * (x - mesh.cellMid i) ^ 2 by ext x; ring,
    intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sub_cellMid_eq_zero, integral_sub_cellMid_sq, mul_zero, zero_add]
  field_simp [hw]; ring

/-- The cell average of an LD corner reconstruction recovers `uBar`. -/
theorem cellAvg_ldCellApprox_corners {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (uBar uHat : ℝ) :
    cellAvg mesh i (ldCellApprox mesh i (cornerLeft uBar uHat) (cornerRight uBar uHat)) = uBar := by
  rw [show ldCellApprox mesh i (cornerLeft uBar uHat) (cornerRight uBar uHat) =
      fun x ↦ (uBar - (2 / mesh.cellWidth i) * mesh.cellMid i * uHat) +
        ((2 / mesh.cellWidth i) * uHat) * x by ext x; rw [ldCellApprox_corners_eq_modal]; ring,
    cellAvg_affine]; ring

/-- The first spatial moment of an LD corner reconstruction recovers `uHat`. -/
theorem cellFSM_ldCellApprox_corners {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (uBar uHat : ℝ) :
    cellFSM mesh i (ldCellApprox mesh i (cornerLeft uBar uHat) (cornerRight uBar uHat)) = uHat := by
  have hw : mesh.cellWidth i ≠ 0 := (mesh.cellWidth_pos i).ne'
  rw [show ldCellApprox mesh i (cornerLeft uBar uHat) (cornerRight uBar uHat) =
      fun x ↦ (uBar - (2 / mesh.cellWidth i) * mesh.cellMid i * uHat) +
        ((2 / mesh.cellWidth i) * uHat) * x by ext x; rw [ldCellApprox_corners_eq_modal]; ring,
    cellFSM_affine]
  field_simp [hw]

/-- Canonical LD $L^2$-projection of `f` onto affine functions on cell `i`, determined by
`cellAvg mesh i f` and `cellFSM mesh i f`. -/
noncomputable def ldCellProject {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ldCellApprox mesh i (cornerLeft (cellAvg mesh i f) (cellFSM mesh i f))
    (cornerRight (cellAvg mesh i f) (cellFSM mesh i f)) x
theorem ldCellProject_def {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (f : ℝ → ℝ) :
    ldCellProject mesh i f = ldCellApprox mesh i
      (cornerLeft (cellAvg mesh i f) (cellFSM mesh i f))
      (cornerRight (cellAvg mesh i f) (cellFSM mesh i f)) := rfl
@[simp, grind =]
theorem ldCellProject_apply {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (f : ℝ → ℝ) (x : ℝ) :
    ldCellProject mesh i f x = ldCellApprox mesh i
      (cornerLeft (cellAvg mesh i f) (cellFSM mesh i f))
      (cornerRight (cellAvg mesh i f) (cellFSM mesh i f)) x := rfl

private theorem continuous_ldCellApprox {I : ℕ} (mesh : SlabMesh I) (i : Fin I) (vL vR : ℝ) :
    Continuous (ldCellApprox mesh i vL vR) := by
  simp only [ldCellApprox_def, ldBasisLeft_def, ldBasisRight_def]; fun_prop

private theorem intervalIntegrable_mul_ldCellApprox {I : ℕ} (mesh : SlabMesh I) (i : Fin I)
    {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume (mesh.cellLeft i) (mesh.cellRight i))
    (hxg : IntervalIntegrable (fun x ↦ x * g x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (vL vR : ℝ) :
    IntervalIntegrable (fun x ↦ g x * ldCellApprox mesh i vL vR x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i) := by
  rw [show (fun x ↦ g x * ldCellApprox mesh i vL vR x) = fun x ↦
      ((vL * mesh.cellRight i - vR * mesh.cellLeft i) / mesh.cellWidth i) * g x +
        ((vR - vL) / mesh.cellWidth i) * (x * g x) by
    ext x; simp only [ldCellApprox_apply, ldBasisLeft_apply, ldBasisRight_apply]; ring]
  exact (hg.const_mul _).add (hxg.const_mul _)

/-- **Galerkin $L^2$-orthogonality of the LD cell projection**: the residual `f - ldCellProject`
is $L^2$-orthogonal on `[cellLeft i, cellRight i]` to every LD trial function `ldCellApprox`. -/
theorem integral_sub_ldCellProject_mul_ldCellApprox_eq_zero {I : ℕ} (mesh : SlabMesh I)
    (i : Fin I) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume (mesh.cellLeft i) (mesh.cellRight i))
    (hxf : IntervalIntegrable (fun x ↦ x * f x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (vL vR : ℝ) :
    ∫ x in mesh.cellLeft i..mesh.cellRight i,
      (f x - ldCellProject mesh i f x) * ldCellApprox mesh i vL vR x = 0 := by
  set a := mesh.cellLeft i; set b := mesh.cellRight i
  set h := mesh.cellWidth i; set m := mesh.cellMid i
  have hh : h ≠ 0 := (mesh.cellWidth_pos i).ne'
  have hp_cont : Continuous (ldCellProject mesh i f) := continuous_ldCellApprox mesh i _ _
  have hp_int : IntervalIntegrable (ldCellProject mesh i f) MeasureTheory.volume a b := cint hp_cont
  have hxp_int : IntervalIntegrable (fun x ↦ x * ldCellProject mesh i f x)
      MeasureTheory.volume a b := cint (continuous_id.mul hp_cont)
  have hr : IntervalIntegrable (fun x ↦ f x - ldCellProject mesh i f x) MeasureTheory.volume a b :=
    hf.sub hp_int
  have hmr : IntervalIntegrable (fun x ↦ (x - m) * (f x - ldCellProject mesh i f x))
      MeasureTheory.volume a b := by
    rw [show (fun x ↦ (x - m) * (f x - ldCellProject mesh i f x)) =
      fun x ↦ (x * f x - x * ldCellProject mesh i f x) - m * (f x - ldCellProject mesh i f x) by
        ext x; ring]
    exact (hxf.sub hxp_int).sub (hr.const_mul m)
  have hint_avg : ∫ x in a..b, (f x - ldCellProject mesh i f x) = 0 := by
    rw [intervalIntegral.integral_sub hf hp_int]
    have hp_avg := cellAvg_ldCellApprox_corners mesh i (cellAvg mesh i f) (cellFSM mesh i f)
    rw [← ldCellProject_def, cellAvg_apply, cellAvg_apply] at hp_avg
    linarith [mul_left_cancel₀ (one_div_ne_zero hh) hp_avg]
  have hint_fsm : ∫ x in a..b, (x - m) * (f x - ldCellProject mesh i f x) = 0 := by
    have hmf : IntervalIntegrable (fun x ↦ (x - m) * f x) MeasureTheory.volume a b := by
      rw [show (fun x ↦ (x - m) * f x) = fun x ↦ x * f x - m * f x by ext x; ring]
      exact hxf.sub (hf.const_mul m)
    have hmp : IntervalIntegrable (fun x ↦ (x - m) * ldCellProject mesh i f x)
        MeasureTheory.volume a b :=
      cint ((continuous_id.sub (continuous_const (y := m))).mul hp_cont)
    rw [show (fun x ↦ (x - m) * (f x - ldCellProject mesh i f x)) =
        fun x ↦ (x - m) * f x - (x - m) * ldCellProject mesh i f x by ext x; ring,
      intervalIntegral.integral_sub hmf hmp]
    have hp_fsm := cellFSM_ldCellApprox_corners mesh i (cellAvg mesh i f) (cellFSM mesh i f)
    rw [← ldCellProject_def, cellFSM_apply, cellFSM_apply] at hp_fsm
    linarith [mul_left_cancel₀ (div_ne_zero (by norm_num) (pow_ne_zero 2 hh)) hp_fsm]
  set vBar := (vR + vL) / 2; set vHat := (vR - vL) / 2
  have htrial : ∀ x, ldCellApprox mesh i vL vR x = vBar + (2 / h) * (x - m) * vHat := fun x ↦ by
    rw [show vL = cornerLeft vBar vHat by rw [cornerLeft_apply]; ring,
      show vR = cornerRight vBar vHat by rw [cornerRight_apply]; ring]
    exact ldCellApprox_corners_eq_modal mesh i vBar vHat x
  rw [show (fun x ↦ (f x - ldCellProject mesh i f x) * ldCellApprox mesh i vL vR x) =
      fun x ↦ vBar * (f x - ldCellProject mesh i f x) +
        ((2 / h) * vHat) * ((x - m) * (f x - ldCellProject mesh i f x)) by
        ext x; rw [htrial x]; ring,
    intervalIntegral.integral_add (hr.const_mul _) (hmr.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint_avg, hint_fsm, mul_zero, mul_zero, add_zero]

/-- **Pythagorean $L^2$-optimality identity** for `ldCellProject` on cell `i`. -/
theorem integral_sq_sub_ldCellApprox_eq {I : ℕ} (mesh : SlabMesh I) (i : Fin I) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume (mesh.cellLeft i) (mesh.cellRight i))
    (hxf : IntervalIntegrable (fun x ↦ x * f x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (vL vR : ℝ) :
    ∫ x in mesh.cellLeft i..mesh.cellRight i, (f x - ldCellApprox mesh i vL vR x) ^ 2 =
      (∫ x in mesh.cellLeft i..mesh.cellRight i, (f x - ldCellProject mesh i f x) ^ 2) +
        ∫ x in mesh.cellLeft i..mesh.cellRight i,
          (ldCellProject mesh i f x - ldCellApprox mesh i vL vR x) ^ 2 := by
  set a := mesh.cellLeft i; set b := mesh.cellRight i
  let p := ldCellProject mesh i f; let q := ldCellApprox mesh i vL vR
  let dL := p a - vL; let dR := p b - vR
  have hp_cont : Continuous p := continuous_ldCellApprox mesh i _ _
  have hq_cont : Continuous q := continuous_ldCellApprox mesh i vL vR
  have hdiff_eq : ∀ x, p x - q x = ldCellApprox mesh i dL dR x := fun x ↦ by
    have hpL : p a = cornerLeft (cellAvg mesh i f) (cellFSM mesh i f) :=
      ldCellApprox_cellLeft mesh i _ _
    have hpR : p b = cornerRight (cellAvg mesh i f) (cellFSM mesh i f) :=
      ldCellApprox_cellRight mesh i _ _
    simp only [p, q, dL, dR, hpL, hpR, ldCellProject_apply, ldCellApprox_apply]; ring
  have hortho : ∫ x in a..b, 2 * ((f x - p x) * (p x - q x)) = 0 := by
    simp_rw [hdiff_eq]
    rw [intervalIntegral.integral_const_mul,
      integral_sub_ldCellProject_mul_ldCellApprox_eq_zero mesh i hf hxf dL dR, mul_zero]
  have hfp2 : IntervalIntegrable (fun x ↦ (f x - p x) ^ 2) MeasureTheory.volume a b := by
    rw [show (fun x ↦ (f x - p x) ^ 2) = fun x ↦ (f x) ^ 2 - 2 * (f x * p x) + (p x) ^ 2 by
      ext x; ring]
    exact (hf2.sub ((intervalIntegrable_mul_ldCellApprox mesh i hf hxf _ _).const_mul 2)).add
      (cint (hp_cont.pow 2))
  have hcross : IntervalIntegrable (fun x ↦ 2 * ((f x - p x) * (p x - q x)))
      MeasureTheory.volume a b := by
    have hr := hf.sub (cint hp_cont)
    have hxr : IntervalIntegrable (fun x ↦ x * (f x - p x)) MeasureTheory.volume a b := by
      rw [show (fun x ↦ x * (f x - p x)) = fun x ↦ x * f x - x * p x by ext x; ring]
      exact hxf.sub (cint (continuous_id.mul hp_cont))
    simp_rw [hdiff_eq]
    exact (intervalIntegrable_mul_ldCellApprox mesh i hr hxr dL dR).const_mul 2
  have hpq2 : IntervalIntegrable (fun x ↦ (p x - q x) ^ 2) MeasureTheory.volume a b :=
    cint ((hp_cont.sub hq_cont).pow 2)
  rw [show (fun x ↦ (f x - ldCellApprox mesh i vL vR x) ^ 2) =
      fun x ↦ ((f x - p x) ^ 2 + 2 * ((f x - p x) * (p x - q x))) + (p x - q x) ^ 2 by
        ext x; change (f x - q x) ^ 2 = _; ring,
    intervalIntegral.integral_add (hfp2.add hcross) hpq2,
    intervalIntegral.integral_add hfp2 hcross, hortho, add_zero]

/-! ### Discrete-ordinates angular quadrature and double $S_4$ Gauss–Legendre (`M = 8`) -/

/-- Discrete-ordinates angular quadrature rule $\{\mu_m, w_m\}_{m=1}^M$ on $[-1, 1]$ with nonzero
ordinates, strictly positive weights, and exactness on the polynomial moments $1, \mu, \mu^2,
\mu^3$ required by the discrete BTE and Second Moment closure. -/
@[ext]
structure AngularQuadrature (M : ℕ) where
  /-- Discrete directional cosines $\mu_m \in [-1, 1]$. -/
  ordinate : Fin M → ℝ
  /-- Strictly positive quadrature weights $w_m > 0$. -/
  weight : Fin M → ℝ
  /-- Every ordinate belongs to $[-1, 1]$. -/
  ordinate_mem_Icc : ∀ m, ordinate m ∈ Set.Icc (-1 : ℝ) 1
  /-- Zero grazing angle $\mu_m = 0$ is excluded for well-posed upwind sweeps. -/
  ordinate_ne_zero : ∀ m, ordinate m ≠ 0
  /-- Strict positivity of quadrature weights. -/
  weight_pos : ∀ m, 0 < weight m
  /-- Exact integration of $1$ over $[-1, 1]$: $\sum_m w_m = 2$. -/
  sum_weight : ∑ m : Fin M, weight m = 2
  /-- Exact integration of $\mu$ over $[-1, 1]$: $\sum_m w_m \mu_m = 0$. -/
  sum_weight_mul_ordinate : ∑ m : Fin M, weight m * ordinate m = 0
  /-- Exact integration of $\mu^2$ over $[-1, 1]$: $\sum_m w_m \mu_m^2 = 2/3$. -/
  sum_weight_mul_ordinate_sq : ∑ m : Fin M, weight m * (ordinate m) ^ 2 = 2 / 3
  /-- Exact integration of $\mu^3$ over $[-1, 1]$: $\sum_m w_m \mu_m^3 = 0$. -/
  sum_weight_mul_ordinate_cube : ∑ m : Fin M, weight m * (ordinate m) ^ 3 = 0

/-- Discrete zeroth angular moment $\sum_{m=1}^M w_m u_m$. -/
def discScalarMoment {M : ℕ} (quad : AngularQuadrature M) (u : Fin M → ℝ) : ℝ :=
  ∑ m, quad.weight m * u m
theorem discScalarMoment_def {M : ℕ} (quad : AngularQuadrature M) :
    discScalarMoment quad = fun u ↦ ∑ m, quad.weight m * u m := rfl
@[simp, grind =] theorem discScalarMoment_apply {M : ℕ} (quad : AngularQuadrature M)
    (u : Fin M → ℝ) : discScalarMoment quad u = ∑ m, quad.weight m * u m := rfl

/-- Discrete first angular moment $\sum_{m=1}^M w_m \mu_m u_m$. -/
def discCurrentMoment {M : ℕ} (quad : AngularQuadrature M) (u : Fin M → ℝ) : ℝ :=
  ∑ m, quad.weight m * quad.ordinate m * u m
theorem discCurrentMoment_def {M : ℕ} (quad : AngularQuadrature M) :
    discCurrentMoment quad = fun u ↦ ∑ m, quad.weight m * quad.ordinate m * u m := rfl
@[simp, grind =] theorem discCurrentMoment_apply {M : ℕ} (quad : AngularQuadrature M)
    (u : Fin M → ℝ) : discCurrentMoment quad u = ∑ m, quad.weight m * quad.ordinate m * u m := rfl

/-- Discrete second-moment closure factor
$\sum_{m=1}^M w_m \left(\frac{1}{3} - \mu_m^2\right) u_m$. -/
noncomputable def discSecondMomentFactor {M : ℕ} (quad : AngularQuadrature M)
    (u : Fin M → ℝ) : ℝ := ∑ m, quad.weight m * (1 / 3 - (quad.ordinate m) ^ 2) * u m
theorem discSecondMomentFactor_def {M : ℕ} (quad : AngularQuadrature M) :
    discSecondMomentFactor quad =
      fun u ↦ ∑ m, quad.weight m * (1 / 3 - (quad.ordinate m) ^ 2) * u m := rfl
@[simp, grind =] theorem discSecondMomentFactor_apply {M : ℕ} (quad : AngularQuadrature M)
    (u : Fin M → ℝ) :
    discSecondMomentFactor quad u =
      ∑ m, quad.weight m * (1 / 3 - (quad.ordinate m) ^ 2) * u m := rfl

/-- Exact discrete zeroth moment of a $P_1$ angular vector $\frac{1}{2}(\phi + 3\mu_m J)$. -/
theorem discScalarMoment_p1 {M : ℕ} (quad : AngularQuadrature M) (phi J : ℝ) :
    discScalarMoment quad (fun m ↦ (1 / 2) * (phi + 3 * quad.ordinate m * J)) = phi := by
  simp only [discScalarMoment_apply]
  have hexp : ∀ m : Fin M, quad.weight m * ((1 / 2) * (phi + 3 * quad.ordinate m * J)) =
      (1 / 2 * phi) * quad.weight m + (3 / 2 * J) * (quad.weight m * quad.ordinate m) :=
    fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    quad.sum_weight, quad.sum_weight_mul_ordinate]; ring

/-- Exact discrete first moment of a $P_1$ angular vector $\frac{1}{2}(\phi + 3\mu_m J)$. -/
theorem discCurrentMoment_p1 {M : ℕ} (quad : AngularQuadrature M) (phi J : ℝ) :
    discCurrentMoment quad (fun m ↦ (1 / 2) * (phi + 3 * quad.ordinate m * J)) = J := by
  simp only [discCurrentMoment_apply]
  have hexp : ∀ m : Fin M,
      quad.weight m * quad.ordinate m * ((1 / 2) * (phi + 3 * quad.ordinate m * J)) =
        (1 / 2 * phi) * (quad.weight m * quad.ordinate m) +
          (3 / 2 * J) * (quad.weight m * (quad.ordinate m) ^ 2) := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    quad.sum_weight_mul_ordinate, quad.sum_weight_mul_ordinate_sq]; ring

/-- Exact vanishing of the discrete second-moment factor on any $P_1$ angular vector. -/
theorem discSecondMomentFactor_p1 {M : ℕ} (quad : AngularQuadrature M) (phi J : ℝ) :
    discSecondMomentFactor quad (fun m ↦ (1 / 2) * (phi + 3 * quad.ordinate m * J)) = 0 := by
  simp only [discSecondMomentFactor_apply]
  have hexp : ∀ m : Fin M,
      quad.weight m * (1 / 3 - (quad.ordinate m) ^ 2) *
          ((1 / 2) * (phi + 3 * quad.ordinate m * J)) =
        ((1 / 6 * phi) * quad.weight m - (1 / 2 * phi) * (quad.weight m * (quad.ordinate m) ^ 2)) +
        ((1 / 2 * J) * (quad.weight m * quad.ordinate m) -
          (3 / 2 * J) * (quad.weight m * (quad.ordinate m) ^ 3)) := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    quad.sum_weight, quad.sum_weight_mul_ordinate_sq,
    quad.sum_weight_mul_ordinate, quad.sum_weight_mul_ordinate_cube]; ring

/-- Discrete angular anisotropy sum-of-squares identity:
$\sum_m w_m \left(u_m - \frac{1}{2}\phi\right)^2 = \sum_m w_m u_m^2 - \frac{1}{2}\phi^2$. -/
theorem sum_weight_mul_sub_half_discScalarMoment_sq {M : ℕ} (quad : AngularQuadrature M)
    (u : Fin M → ℝ) :
    ∑ m, quad.weight m * (u m - (1 / 2) * discScalarMoment quad u) ^ 2 =
      (∑ m, quad.weight m * (u m) ^ 2) - (1 / 2) * (discScalarMoment quad u) ^ 2 := by
  set S := discScalarMoment quad u
  have hexp : ∀ m : Fin M, quad.weight m * (u m - (1 / 2) * S) ^ 2 =
      (quad.weight m * (u m) ^ 2 - S * (quad.weight m * u m)) +
        ((1 / 4) * S ^ 2) * quad.weight m := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, quad.sum_weight]
  change (∑ x, quad.weight x * (u x) ^ 2) - S * S + 1 / 4 * S ^ 2 * 2 =
    (∑ m, quad.weight m * (u m) ^ 2) - 1 / 2 * S ^ 2
  ring

/-- Weighted Cauchy–Schwarz bound $\frac{1}{2}\phi^2 \le \sum_m w_m u_m^2$. -/
theorem half_discScalarMoment_sq_le_sum_weight_mul_sq {M : ℕ} (quad : AngularQuadrature M)
    (u : Fin M → ℝ) :
    (1 / 2) * (discScalarMoment quad u) ^ 2 ≤ ∑ m, quad.weight m * (u m) ^ 2 := by
  have hnonneg : 0 ≤ ∑ m, quad.weight m * (u m - (1 / 2) * discScalarMoment quad u) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (quad.weight_pos m).le (sq_nonneg _)
  rw [sum_weight_mul_sub_half_discScalarMoment_sq] at hnonneg; linarith

private theorem sum_doubleSplit {K : ℕ} (w node : Fin (K + 1) → ℝ) (f : ℝ → ℝ) :
    (∑ m : Fin (2 * (K + 1)),
      (if hm : m.val < K + 1 then w ⟨m.val, hm⟩ else w ⟨m.val - (K + 1), by omega⟩) *
      f (if hm : m.val < K + 1 then node ⟨m.val, hm⟩ - 1
         else node ⟨m.val - (K + 1), by omega⟩)) =
    (∑ j : Fin (K + 1), w j * f (node j - 1)) + ∑ j : Fin (K + 1), w j * f (node j) := by
  let e : Fin (K + 1) ⊕ Fin (K + 1) ≃ Fin (2 * (K + 1)) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : (e (Sum.inl j)).val = j.val := rfl
    simp [hval, j.isLt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : (e (Sum.inr j)).val = (K + 1) + j.val := rfl
    have hnot : ¬ ((K + 1) + j.val < K + 1) := by omega
    simp [hval, hnot]

private theorem gaussLegendreUnit_moment_pow {K : ℕ} (k : ℕ) (hk : k ≤ 2 * K + 1) :
    ∑ j : Fin (K + 1), (Quadrature.gaussLegendreUnitRule K).weights j *
      ((Quadrature.gaussLegendreUnitRule K).nodes j) ^ k = ((k : ℝ) + 1)⁻¹ := by
  simpa [Quadrature.UnitRule.eval_apply, smul_eq_mul] using
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule K).eval_pow hk

/-- Double $(K + 1)$-point Gauss–Legendre angular quadrature on $[-1, 0] \cup [0, 1]$ with
$M = 2(K + 1)$ angles (`1 ≤ K` ensures degree $2K + 1 \ge 3$ exactness on each half-range). -/
noncomputable def doubleGaussLegendre (K : ℕ) (hK : 1 ≤ K) : AngularQuadrature (2 * (K + 1)) where
  ordinate m :=
    if hm : m.val < K + 1 then (Quadrature.gaussLegendreUnitRule K).nodes ⟨m.val, hm⟩ - 1
    else (Quadrature.gaussLegendreUnitRule K).nodes ⟨m.val - (K + 1), by omega⟩
  weight m :=
    if hm : m.val < K + 1 then (Quadrature.gaussLegendreUnitRule K).weights ⟨m.val, hm⟩
    else (Quadrature.gaussLegendreUnitRule K).weights ⟨m.val - (K + 1), by omega⟩
  ordinate_mem_Icc := by
    intro m; split_ifs with hm
    · have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo K ⟨m.val, hm⟩
      rw [Quadrature.gaussLegendreUnitRule_nodes]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo K ⟨m.val - (K + 1), by omega⟩
      rw [Quadrature.gaussLegendreUnitRule_nodes]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  ordinate_ne_zero := by
    intro m; split_ifs with hm
    · have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo K ⟨m.val, hm⟩
      rw [Quadrature.gaussLegendreUnitRule_nodes]; linarith [hmem.2]
    · have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo K ⟨m.val - (K + 1), by omega⟩
      rw [Quadrature.gaussLegendreUnitRule_nodes]; linarith [hmem.1]
  weight_pos := by
    intro m; split_ifs with hm
    · exact Quadrature.isPositive_gaussLegendreUnitRule K ⟨m.val, hm⟩
    · exact Quadrature.isPositive_gaussLegendreUnitRule K ⟨m.val - (K + 1), by omega⟩
  sum_weight := by
    have h := sum_doubleSplit (Quadrature.gaussLegendreUnitRule K).weights
      (Quadrature.gaussLegendreUnitRule K).nodes (fun _ ↦ 1)
    simp only [mul_one] at h
    rw [h, (Quadrature.isExactOfDegree_gaussLegendreUnitRule K).sum_weights]; norm_num
  sum_weight_mul_ordinate := by
    have h := sum_doubleSplit (Quadrature.gaussLegendreUnitRule K).weights
      (Quadrature.gaussLegendreUnitRule K).nodes (fun x ↦ x)
    rw [h]
    have h0 := (Quadrature.isExactOfDegree_gaussLegendreUnitRule K).sum_weights
    have h1 := gaussLegendreUnit_moment_pow (K := K) 1 (by omega)
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, pow_one] at h1 ⊢
    rw [h0, h1]; norm_num
  sum_weight_mul_ordinate_sq := by
    let Q := Quadrature.gaussLegendreUnitRule K
    rw [sum_doubleSplit Q.weights Q.nodes (fun x ↦ x ^ 2)]
    have h0 := (Quadrature.isExactOfDegree_gaussLegendreUnitRule K).sum_weights
    have h1 := gaussLegendreUnit_moment_pow (K := K) 1 (by omega)
    have h2 := gaussLegendreUnit_moment_pow (K := K) 2 (by omega)
    simp only [pow_one] at h1
    have hL : ∀ j : Fin (K + 1), Q.weights j * (Q.nodes j - 1) ^ 2 =
        Q.weights j * (Q.nodes j) ^ 2 - 2 * (Q.weights j * Q.nodes j) + Q.weights j :=
      fun _ ↦ by ring
    simp_rw [hL, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [Q]; rw [h0, h1, h2]; norm_num
  sum_weight_mul_ordinate_cube := by
    let Q := Quadrature.gaussLegendreUnitRule K
    rw [sum_doubleSplit Q.weights Q.nodes (fun x ↦ x ^ 3)]
    have h0 := (Quadrature.isExactOfDegree_gaussLegendreUnitRule K).sum_weights
    have h1 := gaussLegendreUnit_moment_pow (K := K) 1 (by omega)
    have h2 := gaussLegendreUnit_moment_pow (K := K) 2 (by omega)
    have h3 := gaussLegendreUnit_moment_pow (K := K) 3 (by omega)
    simp only [pow_one] at h1
    have hL : ∀ j : Fin (K + 1), Q.weights j * (Q.nodes j - 1) ^ 3 =
        Q.weights j * (Q.nodes j) ^ 3 - 3 * (Q.weights j * (Q.nodes j) ^ 2) +
          3 * (Q.weights j * Q.nodes j) - Q.weights j := fun _ ↦ by ring
    simp_rw [hL, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    dsimp only [Q]; rw [h0, h1, h2, h3]; norm_num

/-- Explicit ordinate formula for `doubleGaussLegendre K hK`. -/
theorem doubleGaussLegendre_ordinate (K : ℕ) (hK : 1 ≤ K) (m : Fin (2 * (K + 1))) :
    (doubleGaussLegendre K hK).ordinate m =
      if hm : m.val < K + 1 then (Quadrature.gaussLegendreUnitRule K).nodes ⟨m.val, hm⟩ - 1
      else (Quadrature.gaussLegendreUnitRule K).nodes ⟨m.val - (K + 1), by omega⟩ := rfl

/-- Explicit weight formula for `doubleGaussLegendre K hK`. -/
theorem doubleGaussLegendre_weight (K : ℕ) (hK : 1 ≤ K) (m : Fin (2 * (K + 1))) :
    (doubleGaussLegendre K hK).weight m =
      if hm : m.val < K + 1 then (Quadrature.gaussLegendreUnitRule K).weights ⟨m.val, hm⟩
      else (Quadrature.gaussLegendreUnitRule K).weights ⟨m.val - (K + 1), by omega⟩ := rfl

/-- Strict monotonicity of the ordinates of `doubleGaussLegendre K hK`. -/
theorem strictMono_ordinate_doubleGaussLegendre (K : ℕ) (hK : 1 ≤ K) :
    StrictMono (doubleGaussLegendre K hK).ordinate := by
  intro a b hab
  dsimp only [doubleGaussLegendre]; simp only [Quadrature.gaussLegendreUnitRule_nodes]
  split_ifs with ha hb hb
  · have hlt : (⟨a.val, ha⟩ : Fin (K + 1)) < ⟨b.val, hb⟩ := hab
    linarith [Quadrature.strictMono_gaussLegendreUnitNodes K hlt]
  · have ha_mem := Quadrature.gaussLegendreUnitNodes_mem_Ioo K ⟨a.val, ha⟩
    have hb_mem := Quadrature.gaussLegendreUnitNodes_mem_Ioo K ⟨b.val - (K + 1), by omega⟩
    linarith [ha_mem.2, hb_mem.1]
  · omega
  · have hlt : (⟨a.val - (K + 1), by omega⟩ : Fin (K + 1)) <
        ⟨b.val - (K + 1), by omega⟩ := by simp [Fin.lt_def]; omega
    exact Quadrature.strictMono_gaussLegendreUnitNodes K hlt

/-- Double-$S_4$ Gauss–Legendre angular quadrature rule with $M = 8$ discrete ordinates ($4$ per
half-range $[-1, 0]$ and $[0, 1]$). -/
noncomputable def doubleS4Quadrature : AngularQuadrature 8 := doubleGaussLegendre 3 (by omega)
theorem doubleS4Quadrature_def : doubleS4Quadrature = doubleGaussLegendre 3 (by omega) := rfl

/-! ### Factor-of-two between-step angular-flux memory reduction -/

/-- Full LD angular-flux phase-space state storing both cell averages $\bar{\psi}_{m,i}$ and first
spatial moments $\hat{\psi}_{m,i}$ across $M$ directions and $I$ cells. -/
abbrev FullAngularState (M I : ℕ) := (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ)

/-- Reduced-memory angular-flux phase-space state storing only cell averages $\bar{\psi}_{m,i}$
between time steps across $M$ directions and $I$ cells. -/
abbrev ReducedAngularState (M I : ℕ) := Fin M → Fin I → ℝ

/-- Vector-space dimension of `ReducedAngularState M I` over `ℝ` equals `M * I`. -/
theorem finrank_reducedAngularState (M I : ℕ) :
    Module.finrank ℝ (ReducedAngularState M I) = M * I := by
  rw [Module.finrank_pi_fintype]; simp

/-- Vector-space dimension of `FullAngularState M I` over `ℝ` equals `2 * (M * I)`. -/
theorem finrank_fullAngularState (M I : ℕ) :
    Module.finrank ℝ (FullAngularState M I) = 2 * (M * I) := by
  rw [Module.finrank_prod, finrank_reducedAngularState, two_mul]

/-- Storing only cell-average angular fluxes reduces the angular-flux state dimension by an exact
factor of `2`. -/
theorem finrank_fullAngularState_eq_two_mul (M I : ℕ) :
    Module.finrank ℝ (FullAngularState M I) =
      2 * Module.finrank ℝ (ReducedAngularState M I) := by
  rw [finrank_fullAngularState, finrank_reducedAngularState]

end Papers.arxiv_2305_08983
