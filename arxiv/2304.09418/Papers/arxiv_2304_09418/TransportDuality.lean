module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_09418.HeatDuality

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.OrderClosed

/-!
# Dual Variational Formulation, Degenerate Ellipticity, and Uniqueness of Linear Transport

This module formalizes the dual variational formulation, degenerate ellipticity, backward
characteristic dual construction, and two-stage formal uniqueness theory for the one-dimensional
linear transport equation in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.09418».IsPrimalTransportSolution`,
  `Papers.«arxiv-2304.09418».transportPotential`,
  `Papers.«arxiv-2304.09418».transportPreDualIntegrand`,
  `Papers.«arxiv-2304.09418».transportDtP`,
  `Papers.«arxiv-2304.09418».transportPreDual_stationary_iff_dtp`,
  `Papers.«arxiv-2304.09418».transportPreDualIntegrand_dtp_eq`,
  `Papers.«arxiv-2304.09418».dualTransportFunctional`,
  `Papers.«arxiv-2304.09418».IsDualTransportSolution`,
  `Papers.«arxiv-2304.09418».isDualTransportSolution_iff_isPrimalTransportSolution`:
  primal transport PDE, quadratic potential, pre-dual integrand, dual-to-primal (DtP) mapping,
  dual action functional, dual second-order PDE, and primal-dual equivalence.
- `Papers.«arxiv-2304.09418».dualTransportQuadForm`,
  `Papers.«arxiv-2304.09418».dualTransportMatrix`,
  `Papers.«arxiv-2304.09418».transpose_dualTransportMatrix`,
  `Papers.«arxiv-2304.09418».dotProduct_dualTransportMatrix_mulVec`,
  `Papers.«arxiv-2304.09418».dualTransportMatrix_degenerate_dir`,
  `Papers.«arxiv-2304.09418».div_dualTransportMatrix_grad_eq`:
  principal quadratic form, symmetric $2 \times 2$ flux matrix, rank-one degeneracy along
  $a(1, -c)$, and divergence-form identity.
- `Papers.«arxiv-2304.09418».characteristicDualTransport`,
  `Papers.«arxiv-2304.09418».characteristicDualTransport_terminal`,
  `Papers.«arxiv-2304.09418».characteristicDualTransport_outflow`,
  `Papers.«arxiv-2304.09418».continuous_uncurry_characteristicDualTransport`,
  `Papers.«arxiv-2304.09418».transportDtP_characteristicDualTransport_top`,
  `Papers.«arxiv-2304.09418».transportDtP_characteristicDualTransport_right`:
  explicit backward method-of-characteristics dual construction, terminal/outflow traces, global
  continuity under corner compatibility $\lambda_T(L) = \lambda_r(T)$, and DtP recovery.
- `Papers.«arxiv-2304.09418».transport_bulk_ibp`,
  `Papers.«arxiv-2304.09418».dualTransportUnconstrainedWeakIdentity`,
  `Papers.«arxiv-2304.09418».dualTransportDiff_dtp_eq_zero`,
  `Papers.«arxiv-2304.09418».dualTransportSliceEnergy`,
  `Papers.«arxiv-2304.09418».hasDerivAt_dualTransportSliceEnergy`,
  `Papers.«arxiv-2304.09418».dualTransportSolution_unique`:
  unconstrained space-time weak identity and two-stage energy uniqueness on $[0, L] \times [0, T]$.

## Source correspondence

- Section 3 (`\label{eq:primal_wave}`, `\label{eq:wave_dual}`, `\label{eq:dual_wave_EL}`,
  `\label{eq:DtP_wave}`, lines 191–253): primal and dual transport equations, degenerate
  ellipticity of the flux matrix, and backward characteristic dual construction.
- Subsection 3.1 (lines 255–270): formal uniqueness of dual solutions via two-stage energy
  integration by parts.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

open scoped Matrix

/-! ### Section 3: Primal & Dual Linear Transport PDE, Flux Matrix, and Characteristic Dual -/

/-- Classical primal linear transport equation $\partial_t u + c \partial_x u = 0$ on the open
space-time rectangle `(0, L) × (0, T)`. -/
def IsPrimalTransportSolution (c L T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, partialT u x t + c * partialX u x t = 0

/-- Definitional unfolding of `IsPrimalTransportSolution`. -/
theorem isPrimalTransportSolution_def (c L T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsPrimalTransportSolution c L T u =
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, partialT u x t + c * partialX u x t = 0) := by rfl

/-- Equivalence characterization of `IsPrimalTransportSolution`. -/
@[simp, grind =]
theorem isPrimalTransportSolution_iff (c L T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsPrimalTransportSolution c L T u ↔
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, partialT u x t + c * partialX u x t = 0 := by rfl

/-- Quadratic auxiliary potential $H(u) = \frac{1}{2} u^2$ for the linear transport equation. -/
def transportPotential (u : ℝ) : ℝ := (1 / 2 : ℝ) * u ^ 2

/-- Definitional unfolding of `transportPotential`. -/
theorem transportPotential_def : transportPotential = fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 := by rfl

/-- Pointwise evaluation of `transportPotential`. -/
@[simp, grind =]
theorem transportPotential_apply (u : ℝ) : transportPotential u = (1 / 2 : ℝ) * u ^ 2 := by rfl

/-- Pointwise pre-dual integrand $-u (\partial_t \lambda + c \partial_x \lambda) + H(u)$ for the
linear transport equation with multiplier field $\lambda$ and scalar potential $H$. -/
def transportPreDualIntegrand (c : ℝ) (H : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -u x t * (partialT lam x t + c * partialX lam x t) + H (u x t)

/-- Definitional unfolding of `transportPreDualIntegrand`. -/
theorem transportPreDualIntegrand_def (c : ℝ) (H : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) :
    transportPreDualIntegrand c H u lam =
      fun x t ↦ -u x t * (partialT lam x t + c * partialX lam x t) + H (u x t) := by rfl

/-- Pointwise evaluation of `transportPreDualIntegrand`. -/
@[simp, grind =]
theorem transportPreDualIntegrand_apply (c : ℝ) (H : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) (x t : ℝ) :
    transportPreDualIntegrand c H u lam x t =
      -u x t * (partialT lam x t + c * partialX lam x t) + H (u x t) := by rfl

/-- Dual-to-primal (DtP) mapping $u = \partial_t \lambda + c \partial_x \lambda$ for the linear
transport equation. -/
def transportDtP (c : ℝ) (lam : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT lam x t + c * partialX lam x t

/-- Definitional unfolding of `transportDtP`. -/
theorem transportDtP_def (c : ℝ) (lam : ℝ → ℝ → ℝ) :
    transportDtP c lam = fun x t ↦ partialT lam x t + c * partialX lam x t := by rfl

/-- Pointwise evaluation of `transportDtP`. -/
@[simp, grind =]
theorem transportDtP_apply (c : ℝ) (lam : ℝ → ℝ → ℝ) (x t : ℝ) :
    transportDtP c lam x t = partialT lam x t + c * partialX lam x t := by rfl

/-- Continuity of `Function.uncurry (transportDtP c lam)` for any $C^1$ field `lam`. -/
theorem continuous_uncurry_transportDtP (c : ℝ) {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 1 (Function.uncurry lam)) :
    Continuous (Function.uncurry (transportDtP c lam)) := by
  change Continuous fun q : ℝ × ℝ ↦
    Function.uncurry (partialT lam) q + c * Function.uncurry (partialX lam) q
  exact (continuous_uncurry_partialT hlam).add
    (continuous_const.mul (continuous_uncurry_partialX hlam))

/-- Exact derivative of the pointwise pre-dual integrand with quadratic potential
`transportPotential` with respect to the primal state $u \in \mathbb{R}$. -/
theorem hasDerivAt_transportPreDualState (c : ℝ) (lam : ℝ → ℝ → ℝ) (x t u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ -v * (partialT lam x t + c * partialX lam x t) + transportPotential v)
      (u - transportDtP c lam x t) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ -v * (partialT lam x t + c * partialX lam x t))
      (-(1 : ℝ) * (partialT lam x t + c * partialX lam x t)) u :=
    (hasDerivAt_id u).neg.mul_const (partialT lam x t + c * partialX lam x t)
  have h2 : HasDerivAt transportPotential ((1 / 2 : ℝ) * ((2 : ℕ) * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
  exact (h1.add h2).congr_deriv (by simp [transportDtP_apply]; ring)

/-- Stationarity of the pointwise pre-dual integrand with respect to $u$ holds if and only if
$u = \partial_t \lambda + c \partial_x \lambda$ (`transportDtP c lam x t`). -/
theorem transportPreDual_stationary_iff_dtp (c : ℝ) (lam : ℝ → ℝ → ℝ) (x t u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ -v * (partialT lam x t + c * partialX lam x t) + transportPotential v) 0 u ↔
      u = transportDtP c lam x t := by
  have hd := hasDerivAt_transportPreDualState c lam x t u
  exact ⟨fun h0 ↦ sub_eq_zero.mp (hd.unique h0),
    fun hu ↦ by subst hu; simpa using hd⟩

/-- Substituting `transportDtP c lam` into `transportPreDualIntegrand` with `transportPotential`
yields the concave quadratic density $-\frac{1}{2}(\partial_t \lambda + c \partial_x \lambda)^2$. -/
theorem transportPreDualIntegrand_dtp_eq (c : ℝ) (lam : ℝ → ℝ → ℝ) (x t : ℝ) :
    transportPreDualIntegrand c transportPotential (transportDtP c lam) lam x t =
      -(1 / 2 : ℝ) * (partialT lam x t + c * partialX lam x t) ^ 2 := by
  simp only [transportPreDualIntegrand_apply, transportDtP_apply, transportPotential_apply]
  ring

/-- Dual action functional
$S[\lambda] = -\frac{1}{2} \int_0^T \int_0^L (\partial_t \lambda + c \partial_x \lambda)^2\,dx\,dt
- \int_0^L u_0(x) \lambda(x, 0)\,dx - \int_0^T c u_l(t) \lambda(0, t)\,dt$
for the linear transport equation with initial datum $u_0$ and inflow datum $u_l$. -/
def dualTransportFunctional (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam : ℝ → ℝ → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (partialT lam x t + c * partialX lam x t) ^ 2) -
    (∫ x in (0 : ℝ)..L, u₀ x * lam x 0) -
    (∫ t in (0 : ℝ)..T, c * u_l t * lam 0 t)

/-- Definitional unfolding of `dualTransportFunctional`. -/
theorem dualTransportFunctional_def (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam : ℝ → ℝ → ℝ) :
    dualTransportFunctional c L T u₀ u_l lam =
      -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (partialT lam x t + c * partialX lam x t) ^ 2) -
        (∫ x in (0 : ℝ)..L, u₀ x * lam x 0) -
        (∫ t in (0 : ℝ)..T, c * u_l t * lam 0 t) := by rfl

/-- Pointwise evaluation of `dualTransportFunctional`. -/
@[simp, grind =]
theorem dualTransportFunctional_apply (c L T : ℝ) (u₀ u_l : ℝ → ℝ) (lam : ℝ → ℝ → ℝ) :
    dualTransportFunctional c L T u₀ u_l lam =
      -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (partialT lam x t + c * partialX lam x t) ^ 2) -
        (∫ x in (0 : ℝ)..L, u₀ x * lam x 0) -
        (∫ t in (0 : ℝ)..T, c * u_l t * lam 0 t) := by rfl

/-- Classical second-order dual linear transport Euler-Lagrange equation
$\partial_{tt} \lambda + 2 c \partial_{tx} \lambda + c^2 \partial_{xx} \lambda = 0$ on
`(0, L) × (0, T)`. -/
def IsDualTransportSolution (c L T : ℝ) (lam : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t = 0

/-- Definitional unfolding of `IsDualTransportSolution`. -/
theorem isDualTransportSolution_def (c L T : ℝ) (lam : ℝ → ℝ → ℝ) :
    IsDualTransportSolution c L T lam =
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t = 0) := by rfl

/-- Equivalence characterization of `IsDualTransportSolution`. -/
@[simp, grind =]
theorem isDualTransportSolution_iff (c L T : ℝ) (lam : ℝ → ℝ → ℝ) :
    IsDualTransportSolution c L T lam ↔
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t = 0 := by rfl

/-- Spatial derivative of `transportDtP c lam` for a $C^2$ dual field `lam`. -/
theorem partialX_transportDtP (c : ℝ) {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam)) (x t : ℝ) :
    partialX (transportDtP c lam) x t = partialXT lam x t + c * partialXX lam x t := by
  have hd1 := differentiableAt_partialX_arg (contDiff_one_uncurry_partialT hlam) x t
  have hd2 := (differentiableAt_partialX_arg (contDiff_one_uncurry_partialX hlam) x t).const_mul c
  rw [transportDtP_def, partialX_add hd1 hd2, partialX_const_mul, partialXT_apply, partialXX_apply]

/-- Temporal derivative of `transportDtP c lam` for a $C^2$ dual field `lam`. -/
theorem partialT_transportDtP (c : ℝ) {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam)) (x t : ℝ) :
    partialT (transportDtP c lam) x t = partialTT lam x t + c * partialTX lam x t := by
  have hd1 := differentiableAt_partialT_arg (contDiff_one_uncurry_partialT hlam) x t
  have hd2 := (differentiableAt_partialT_arg (contDiff_one_uncurry_partialX hlam) x t).const_mul c
  rw [transportDtP_def, partialT_add hd1 hd2, partialT_const_mul, partialTT_apply, partialTX_apply]

/-- Directional derivative identity
$(\partial_t + c \partial_x)(\partial_t \lambda + c \partial_x \lambda) =
\partial_{tt} \lambda + 2 c \partial_{tx} \lambda + c^2 \partial_{xx} \lambda$ for $C^2$ `lam`. -/
theorem directional_transportDtP_eq (c : ℝ) {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam)) (x t : ℝ) :
    partialT (transportDtP c lam) x t + c * partialX (transportDtP c lam) x t =
      partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t := by
  rw [partialT_transportDtP c hlam x t, partialX_transportDtP c hlam x t,
    partialXT_eq_partialTX hlam x t]
  ring

/-- Dual-to-primal PDE equivalence: for any $C^2$ field `lam`, `lam` solves
`IsDualTransportSolution c L T lam` if and only if `transportDtP c lam` solves
`IsPrimalTransportSolution c L T (transportDtP c lam)`. -/
theorem isDualTransportSolution_iff_isPrimalTransportSolution (c L T : ℝ) {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam)) :
    IsDualTransportSolution c L T lam ↔
      IsPrimalTransportSolution c L T (transportDtP c lam) := by
  simp only [isDualTransportSolution_iff, isPrimalTransportSolution_iff]
  refine ⟨fun h x hx t ht ↦ ?_, fun h x hx t ht ↦ ?_⟩
  · rw [directional_transportDtP_eq c hlam x t]; exact h x hx t ht
  · rw [← directional_transportDtP_eq c hlam x t]; exact h x hx t ht

/-- Principal quadratic form $Q_{\mathrm{dual\text{-}wave}}(g) = (g_1 + c g_0)^2$ on space-time
gradient vectors $g = (g_0, g_1) = (\partial_x \lambda, \partial_t \lambda)$. -/
def dualTransportQuadForm (c : ℝ) (g : Fin 2 → ℝ) : ℝ := (g 1 + c * g 0) ^ 2

/-- Definitional unfolding of `dualTransportQuadForm`. -/
theorem dualTransportQuadForm_def (c : ℝ) :
    dualTransportQuadForm c = fun g : Fin 2 → ℝ ↦ (g 1 + c * g 0) ^ 2 := by rfl

/-- Pointwise evaluation of `dualTransportQuadForm`. -/
@[simp, grind =]
theorem dualTransportQuadForm_apply (c : ℝ) (g : Fin 2 → ℝ) :
    dualTransportQuadForm c g = (g 1 + c * g 0) ^ 2 := by rfl

/-- Symmetric $2 \times 2$ acoustic/transport flux matrix
$A = \begin{pmatrix} c^2 & c \\ c & 1 \end{pmatrix}$ representing the dual transport operator in
divergence form $\mathrm{div}(A \nabla \lambda) = 0$. -/
def dualTransportMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c ^ 2
    | 0, 1 => c
    | 1, 0 => c
    | 1, 1 => 1

/-- Definitional unfolding of `dualTransportMatrix`. -/
theorem dualTransportMatrix_def (c : ℝ) :
    dualTransportMatrix c =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => c ^ 2
        | 0, 1 => c
        | 1, 0 => c
        | 1, 1 => 1 := by rfl

/-- Entry `(0, 0)` of `dualTransportMatrix c` is `c ^ 2`. -/
@[simp, grind =]
theorem dualTransportMatrix_zero_zero (c : ℝ) : dualTransportMatrix c 0 0 = c ^ 2 := by rfl

/-- Entry `(0, 1)` of `dualTransportMatrix c` is `c`. -/
@[simp, grind =]
theorem dualTransportMatrix_zero_one (c : ℝ) : dualTransportMatrix c 0 1 = c := by rfl

/-- Entry `(1, 0)` of `dualTransportMatrix c` is `c`. -/
@[simp, grind =]
theorem dualTransportMatrix_one_zero (c : ℝ) : dualTransportMatrix c 1 0 = c := by rfl

/-- Entry `(1, 1)` of `dualTransportMatrix c` is `1`. -/
@[simp, grind =]
theorem dualTransportMatrix_one_one (c : ℝ) : dualTransportMatrix c 1 1 = 1 := by rfl

/-- Symmetry of `dualTransportMatrix c`: $A^{\mathsf{T}} = A$. -/
theorem transpose_dualTransportMatrix (c : ℝ) :
    (dualTransportMatrix c).transpose = dualTransportMatrix c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Quadratic-form identity and positive semidefiniteness for `dualTransportMatrix c`:
$n \cdot (A n) = (c n_0 + n_1)^2 = Q_{\mathrm{dual\text{-}wave}}(n) \ge 0$. -/
theorem dotProduct_dualTransportMatrix_mulVec (c : ℝ) (n : Fin 2 → ℝ) :
    dotProduct n (Matrix.mulVec (dualTransportMatrix c) n) = (c * n 0 + n 1) ^ 2 ∧
      dotProduct n (Matrix.mulVec (dualTransportMatrix c) n) = dualTransportQuadForm c n ∧
      0 ≤ dotProduct n (Matrix.mulVec (dualTransportMatrix c) n) := by
  have hquad : dotProduct n (Matrix.mulVec (dualTransportMatrix c) n) = (c * n 0 + n 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  refine ⟨hquad, hquad.trans ?_, by rw [hquad]; positivity⟩
  rw [dualTransportQuadForm_apply]; ring

/-- Degenerate ellipticity of `dualTransportMatrix c` along characteristic normal directions: for
every $a \in \mathbb{R}$, the vector $n = a (1, -c)$ annihilates $n \cdot (A n) = 0$ while
$a \ne 0 \implies a (1, -c) \ne 0$. -/
theorem dualTransportMatrix_degenerate_dir (c a : ℝ) :
    dotProduct (a • ![1, -c]) (Matrix.mulVec (dualTransportMatrix c) (a • ![1, -c])) = 0 ∧
      (a ≠ 0 → (a • ![1, -c] : Fin 2 → ℝ) ≠ 0) := by
  refine ⟨?_, fun ha hzero ↦ ha ?_⟩
  · rw [(dotProduct_dualTransportMatrix_mulVec c (a • ![1, -c])).1]
    simp; ring
  · have h0 := congr_fun hzero 0
    simpa using h0

/-- Space-time divergence identity $\mathrm{div}(A \nabla \lambda) =
\partial_{tt} \lambda + 2 c \partial_{tx} \lambda + c^2 \partial_{xx} \lambda$ for any $C^2$ field
`lam`. -/
theorem div_dualTransportMatrix_grad_eq (c : ℝ) {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam)) (x t : ℝ) :
    partialX (fun y s ↦
        Matrix.mulVec (dualTransportMatrix c) ![partialX lam y s, partialT lam y s] 0) x t +
      partialT (fun y s ↦
        Matrix.mulVec (dualTransportMatrix c) ![partialX lam y s, partialT lam y s] 1) x t =
      partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t := by
  have hf0 : (fun y s ↦
      Matrix.mulVec (dualTransportMatrix c) ![partialX lam y s, partialT lam y s] 0) =
      fun y s ↦ c * transportDtP c lam y s := by
    ext y s
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transportDtP_apply]
    ring
  have hf1 : (fun y s ↦
      Matrix.mulVec (dualTransportMatrix c) ![partialX lam y s, partialT lam y s] 1) =
      transportDtP c lam := by
    ext y s
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transportDtP_apply]
    ring
  rw [hf0, hf1, partialX_const_mul, add_comm, directional_transportDtP_eq c hlam x t]

/-- Explicit backward method-of-characteristics dual field $\lambda(x, t)$ solving
$\partial_t \lambda + c \partial_x \lambda = w(x - c t)$ with terminal trace $\lambda(x, T) =
\lambda_T(x)$ on $x \le L$ and outflow trace $\lambda(L, t) = \lambda_r(t)$ on $t \le T$. -/
def characteristicDualTransport (c L T : ℝ) (w lamT lamR : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x + c * (T - t) ≤ L then
    lamT (x + c * (T - t)) - (T - t) * w (x - c * t)
  else
    lamR (t + (L - x) / c) - ((L - x) / c) * w (x - c * t)

/-- Definitional unfolding of `characteristicDualTransport`. -/
theorem characteristicDualTransport_def (c L T : ℝ) (w lamT lamR : ℝ → ℝ) (x t : ℝ) :
    characteristicDualTransport c L T w lamT lamR x t =
      if x + c * (T - t) ≤ L then
        lamT (x + c * (T - t)) - (T - t) * w (x - c * t)
      else
        lamR (t + (L - x) / c) - ((L - x) / c) * w (x - c * t) := by rfl

/-- Terminal trace of `characteristicDualTransport` at $t = T$: for $x \le L$ (in particular for
all $x \in [0, L]$), $\lambda(x, T) = \lambda_T(x)$. -/
@[simp, grind =]
theorem characteristicDualTransport_terminal (c L T : ℝ) (w lamT lamR : ℝ → ℝ) {x : ℝ}
    (hx : x ≤ L) :
    characteristicDualTransport c L T w lamT lamR x T = lamT x := by
  rw [characteristicDualTransport_def, sub_self, mul_zero, add_zero, zero_mul, sub_zero,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Outflow trace of `characteristicDualTransport` at $x = L$: for $0 < c$, corner-compatible
boundary data $\lambda_T(L) = \lambda_r(T)$, and $t \le T$, $\lambda(L, t) = \lambda_r(t)$. -/
theorem characteristicDualTransport_outflow {c L T : ℝ} (hc : 0 < c) {w lamT lamR : ℝ → ℝ}
    (hcompat : lamT L = lamR T) {t : ℝ} (ht : t ≤ T) :
    characteristicDualTransport c L T w lamT lamR L t = lamR t := by
  rw [characteristicDualTransport_def]
  by_cases htT : t = T
  · subst htT
    simp [hcompat]
  · have hlt : t < T := lt_of_le_of_ne ht htT
    have hgt : L < L + c * (T - t) := by linarith [mul_pos hc (sub_pos.mpr hlt)]
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)]
    simp

/-- Global continuity of `Function.uncurry (characteristicDualTransport c L T w lamT lamR)` on
$\mathbb{R} \times \mathbb{R}$ when $c \ne 0$, $w, \lambda_T, \lambda_r$ are continuous, and the
top-right corner compatibility condition $\lambda_T(L) = \lambda_r(T)$ holds. -/
theorem continuous_uncurry_characteristicDualTransport {c L T : ℝ} (hc : c ≠ 0)
    {w lamT lamR : ℝ → ℝ} (hw : Continuous w) (hlamT : Continuous lamT) (hlamR : Continuous lamR)
    (hcompat : lamT L = lamR T) :
    Continuous (Function.uncurry (characteristicDualTransport c L T w lamT lamR)) := by
  have heq : Function.uncurry (characteristicDualTransport c L T w lamT lamR) =
      fun p : ℝ × ℝ ↦
        if p.1 + c * (T - p.2) ≤ L then
          lamT (p.1 + c * (T - p.2)) - (T - p.2) * w (p.1 - c * p.2)
        else
          lamR (p.2 + (L - p.1) / c) - ((L - p.1) / c) * w (p.1 - c * p.2) := by
    ext ⟨x, t⟩; rfl
  rw [heq]
  have hf1 : Continuous fun p : ℝ × ℝ ↦
      lamT (p.1 + c * (T - p.2)) - (T - p.2) * w (p.1 - c * p.2) :=
    (hlamT.comp
      (continuous_fst.add (continuous_const.mul (continuous_const.sub continuous_snd)))).sub
      ((continuous_const.sub continuous_snd).mul
        (hw.comp (continuous_fst.sub (continuous_const.mul continuous_snd))))
  have hf2 : Continuous fun p : ℝ × ℝ ↦
      lamR (p.2 + (L - p.1) / c) - ((L - p.1) / c) * w (p.1 - c * p.2) :=
    (hlamR.comp (continuous_snd.add ((continuous_const.sub continuous_fst).div_const c))).sub
      (((continuous_const.sub continuous_fst).div_const c).mul
        (hw.comp (continuous_fst.sub (continuous_const.mul continuous_snd))))
  refine hf1.if_le hf2
    (continuous_fst.add (continuous_const.mul (continuous_const.sub continuous_snd)))
    continuous_const fun ⟨x, t⟩ hfront ↦ ?_
  dsimp only at hfront ⊢
  have hdiv : (L - x) / c = T - t := by
    have hLx : L - x = c * (T - t) := by linarith
    rw [hLx, mul_div_cancel_left₀ _ hc]
  rw [hfront, hdiv, add_sub_cancel, hcompat]

/-- Exact DtP recovery in the open terminal-characteristic subregion $x + c(T - t) < L$:
$\partial_t \lambda + c \partial_x \lambda = w(x - c t)$ whenever $w$ and $\lambda_T$ are
differentiable at the foot points. -/
theorem transportDtP_characteristicDualTransport_top {c L T : ℝ} {w lamT lamR : ℝ → ℝ} {x t : ℝ}
    (hreg : x + c * (T - t) < L)
    (hw : DifferentiableAt ℝ w (x - c * t))
    (hlamT : DifferentiableAt ℝ lamT (x + c * (T - t))) :
    transportDtP c (characteristicDualTransport c L T w lamT lamR) x t = w (x - c * t) := by
  have hev_x : (fun x' ↦ characteristicDualTransport c L T w lamT lamR x' t) =ᶠ[nhds x]
      fun x' ↦ lamT (x' + c * (T - t)) - (T - t) * w (x' - c * t) := by
    have hopen : IsOpen {x' : ℝ | x' + c * (T - t) < L} :=
      isOpen_lt (continuous_id.add continuous_const) continuous_const
    filter_upwards [hopen.mem_nhds hreg] with x' hx'
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx'.le h
  have hev_t : (fun t' ↦ characteristicDualTransport c L T w lamT lamR x t') =ᶠ[nhds t]
      fun t' ↦ lamT (x + c * (T - t')) - (T - t') * w (x - c * t') := by
    have hopen : IsOpen {t' : ℝ | x + c * (T - t') < L} :=
      isOpen_lt (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))
        continuous_const
    filter_upwards [hopen.mem_nhds hreg] with t' ht'
    exact ite_eq_left_iff.mpr fun h ↦ absurd ht'.le h
  have hdx_T : HasDerivAt (fun x' ↦ lamT (x' + c * (T - t)))
      (deriv lamT (x + c * (T - t)) * 1) x :=
    hlamT.hasDerivAt.comp x ((hasDerivAt_id x).add_const (c * (T - t)))
  have hdx_w : HasDerivAt (fun x' ↦ (T - t) * w (x' - c * t))
      ((T - t) * (deriv w (x - c * t) * 1)) x :=
    (hw.hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))).const_mul (T - t)
  have hdx := (hdx_T.sub hdx_w).congr_of_eventuallyEq hev_x
  have hdt_in1 : HasDerivAt (fun t' ↦ x + c * (T - t')) (0 + c * (0 - 1)) t :=
    (hasDerivAt_const t x).add (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul c)
  have hdt_T : HasDerivAt (fun t' ↦ lamT (x + c * (T - t')))
      (deriv lamT (x + c * (T - t)) * (0 + c * (0 - 1))) t :=
    hlamT.hasDerivAt.comp t hdt_in1
  have hdt_w : HasDerivAt (fun t' ↦ (T - t') * w (x - c * t'))
      ((0 - 1) * w (x - c * t) + (T - t) * (deriv w (x - c * t) * (0 - c * 1))) t :=
    ((hasDerivAt_const t T).sub (hasDerivAt_id t)).mul
      (hw.hasDerivAt.comp t ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)))
  have hdt := (hdt_T.sub hdt_w).congr_of_eventuallyEq hev_t
  rw [transportDtP_apply, partialT_eq_of_hasDerivAt hdt, partialX_eq_of_hasDerivAt hdx]
  ring

/-- Exact DtP recovery in the open outflow-characteristic subregion $L < x + c(T - t)$ when
$c \ne 0$: $\partial_t \lambda + c \partial_x \lambda = w(x - c t)$ whenever $w$ and $\lambda_r$
are differentiable at the foot points. -/
theorem transportDtP_characteristicDualTransport_right {c L T : ℝ} (hc : c ≠ 0)
    {w lamT lamR : ℝ → ℝ} {x t : ℝ} (hreg : L < x + c * (T - t))
    (hw : DifferentiableAt ℝ w (x - c * t))
    (hlamR : DifferentiableAt ℝ lamR (t + (L - x) / c)) :
    transportDtP c (characteristicDualTransport c L T w lamT lamR) x t = w (x - c * t) := by
  have hev_x : (fun x' ↦ characteristicDualTransport c L T w lamT lamR x' t) =ᶠ[nhds x]
      fun x' ↦ lamR (t + (L - x') / c) - ((L - x') / c) * w (x' - c * t) := by
    have hopen : IsOpen {x' : ℝ | L < x' + c * (T - t)} :=
      isOpen_lt continuous_const (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds hreg] with x' hx'
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx')
  have hev_t : (fun t' ↦ characteristicDualTransport c L T w lamT lamR x t') =ᶠ[nhds t]
      fun t' ↦ lamR (t' + (L - x) / c) - ((L - x) / c) * w (x - c * t') := by
    have hopen : IsOpen {t' : ℝ | L < x + c * (T - t')} :=
      isOpen_lt continuous_const
        (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))
    filter_upwards [hopen.mem_nhds hreg] with t' ht'
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht')
  have hdx_in1 : HasDerivAt (fun x' ↦ t + (L - x') / c) (0 + (0 - 1) / c) x :=
    (hasDerivAt_const x t).add (((hasDerivAt_const x L).sub (hasDerivAt_id x)).div_const c)
  have hdx_R : HasDerivAt (fun x' ↦ lamR (t + (L - x') / c))
      (deriv lamR (t + (L - x) / c) * (0 + (0 - 1) / c)) x :=
    hlamR.hasDerivAt.comp x hdx_in1
  have hdx_w : HasDerivAt (fun x' ↦ ((L - x') / c) * w (x' - c * t))
      (((0 - 1) / c) * w (x - c * t) + ((L - x) / c) * (deriv w (x - c * t) * 1)) x :=
    (((hasDerivAt_const x L).sub (hasDerivAt_id x)).div_const c).mul
      (hw.hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t)))
  have hdx := (hdx_R.sub hdx_w).congr_of_eventuallyEq hev_x
  have hdt_R : HasDerivAt (fun t' ↦ lamR (t' + (L - x) / c))
      (deriv lamR (t + (L - x) / c) * 1) t :=
    hlamR.hasDerivAt.comp t ((hasDerivAt_id t).add_const ((L - x) / c))
  have hdt_w : HasDerivAt (fun t' ↦ ((L - x) / c) * w (x - c * t'))
      (((L - x) / c) * (deriv w (x - c * t) * (0 - c * 1))) t :=
    (hw.hasDerivAt.comp t ((hasDerivAt_const t x).sub
      ((hasDerivAt_id t).const_mul c))).const_mul ((L - x) / c)
  have hdt := (hdt_R.sub hdt_w).congr_of_eventuallyEq hev_t
  rw [transportDtP_apply, partialT_eq_of_hasDerivAt hdt, partialX_eq_of_hasDerivAt hdx]
  field_simp [hc]
  ring

/-! ### Subsection 3.1: Formal Uniqueness via Two-Stage Energy Method -/

/-- Exact space-time integration-by-parts identity for the transport weak bulk form against any
$C^1$ test field `δlam` and $C^2$ trial field `lam`. -/
theorem transport_bulk_ibp (c L T : ℝ) {lam δlam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam))
    (hδ : ContDiff ℝ 1 (Function.uncurry δlam)) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT δlam x t + c * partialX δlam x t) * transportDtP c lam x t) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t) * δlam x t) -
      (∫ x in (0 : ℝ)..L,
        (δlam x T * transportDtP c lam x T - δlam x 0 * transportDtP c lam x 0)) -
      (∫ t in (0 : ℝ)..T,
        (δlam L t * (c * transportDtP c lam L t) - δlam 0 t * (c * transportDtP c lam 0 t))) := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry (transportDtP c lam)) := by
    have heq : Function.uncurry (transportDtP c lam) =
        fun q : ℝ × ℝ ↦
          Function.uncurry (partialT lam) q + c * Function.uncurry (partialX lam) q := by
      ext ⟨x, t⟩; simp [transportDtP_apply]
    rw [heq]
    exact (contDiff_one_uncurry_partialT hlam).add
      (contDiff_const.mul (contDiff_one_uncurry_partialX hlam))
  have hcu1 : ContDiff ℝ 1 (Function.uncurry fun x t ↦ c * transportDtP c lam x t) :=
    contDiff_const.mul hu1
  have hibp_t := double_temporal_ibp L T hδ hu1
  have hibp_x := double_spatial_ibp L T hδ hcu1
  have hcT1 : Continuous (Function.uncurry fun x t ↦
      partialT δlam x t * transportDtP c lam x t) :=
    (continuous_uncurry_partialT hδ).mul hu1.continuous
  have hcX1 : Continuous (Function.uncurry fun x t ↦
      partialX δlam x t * (c * transportDtP c lam x t)) :=
    (continuous_uncurry_partialX hδ).mul hcu1.continuous
  have hsplit_lhs : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (partialT δlam x t + c * partialX δlam x t) * transportDtP c lam x t) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialT δlam x t * transportDtP c lam x t) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX δlam x t * (c * transportDtP c lam x t)) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_intX L 0 T hcT1)
      (intervalIntegrable_intX L 0 T hcX1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_add (intervalIntegrable_sliceX 0 L t hcT1)
      (intervalIntegrable_sliceX 0 L t hcX1)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hcT2 : Continuous (Function.uncurry fun x t ↦
      δlam x t * partialT (transportDtP c lam) x t) :=
    hδ.continuous.mul (continuous_uncurry_partialT hu1)
  have hcX2 : Continuous (Function.uncurry fun x t ↦
      δlam x t * partialX (fun y s ↦ c * transportDtP c lam y s) x t) :=
    hδ.continuous.mul (continuous_uncurry_partialX hcu1)
  have hcomb_pde : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      δlam x t * partialT (transportDtP c lam) x t) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        δlam x t * partialX (fun y s ↦ c * transportDtP c lam y s) x t) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t) *
          δlam x t := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_intX L 0 T hcT2)
      (intervalIntegrable_intX L 0 T hcX2)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_add (intervalIntegrable_sliceX 0 L t hcT2)
      (intervalIntegrable_sliceX 0 L t hcX2)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [partialX_const_mul, ← directional_transportDtP_eq c hlam x t]
    ring
  linarith [hibp_t, hibp_x, hsplit_lhs, hcomb_pde]

/-- Unconstrained space-time weak identity for $C^2$ solutions of
`IsDualTransportSolution c L T lam` tested against an arbitrary $C^1$ variation `δlam`. -/
theorem dualTransportUnconstrainedWeakIdentity {c L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {lam δlam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 2 (Function.uncurry lam))
    (hsol : IsDualTransportSolution c L T lam)
    (hδ : ContDiff ℝ 1 (Function.uncurry δlam)) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT δlam x t + c * partialX δlam x t) * (partialT lam x t + c * partialX lam x t)) +
      (∫ x in (0 : ℝ)..L,
        (δlam x T * transportDtP c lam x T - δlam x 0 * transportDtP c lam x 0)) +
      (∫ t in (0 : ℝ)..T,
        (δlam L t * (c * transportDtP c lam L t) -
          δlam 0 t * (c * transportDtP c lam 0 t))) = 0 := by
  have hpde_cont : Continuous (Function.uncurry fun x t ↦
      partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t) :=
    ((continuous_uncurry_partialTT hlam).add
      (continuous_const.mul (continuous_uncurry_partialTX hlam))).add
      (continuous_const.mul (continuous_uncurry_partialXX hlam))
  have hpde_Icc := eq_zero_on_Icc_of_eq_zero_on_Ioo hL hT hpde_cont.continuousOn hsol
  have hibp := transport_bulk_ibp c L T hlam hδ
  have hbulk0 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (partialTT lam x t + 2 * c * partialTX lam x t + c ^ 2 * partialXX lam x t) *
        δlam x t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hT.le] at ht
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hL.le] at hx
    rw [hpde_Icc x hx t ht, zero_mul]
  simp only [transportDtP_apply] at hibp ⊢
  linarith [hibp, hbulk0]

/-- Linearity of `IsDualTransportSolution` under difference of two $C^2$ solutions. -/
theorem isDualTransportSolution_sub {c L T : ℝ} {lam₁ lam₂ : ℝ → ℝ → ℝ}
    (h₁ : ContDiff ℝ 2 (Function.uncurry lam₁)) (h₂ : ContDiff ℝ 2 (Function.uncurry lam₂))
    (hsol₁ : IsDualTransportSolution c L T lam₁) (hsol₂ : IsDualTransportSolution c L T lam₂) :
    IsDualTransportSolution c L T (fun x t ↦ lam₁ x t - lam₂ x t) := by
  have hsub : ContDiff ℝ 2 (Function.uncurry fun x t ↦ lam₁ x t - lam₂ x t) := h₁.sub h₂
  rw [isDualTransportSolution_iff_isPrimalTransportSolution c L T hsub]
  have hp₁ := (isDualTransportSolution_iff_isPrimalTransportSolution c L T h₁).mp hsol₁
  have hp₂ := (isDualTransportSolution_iff_isPrimalTransportSolution c L T h₂).mp hsol₂
  have hdtp_sub : transportDtP c (fun x t ↦ lam₁ x t - lam₂ x t) =
      fun x t ↦ transportDtP c lam₁ x t - transportDtP c lam₂ x t := by
    ext x t
    simp only [transportDtP_apply]
    rw [partialT_sub (hasDerivAt_partialT_of_contDiff_two h₁ x t).differentiableAt
      (hasDerivAt_partialT_of_contDiff_two h₂ x t).differentiableAt,
      partialX_sub (hasDerivAt_partialX_of_contDiff_two h₁ x t).differentiableAt
      (hasDerivAt_partialX_of_contDiff_two h₂ x t).differentiableAt]
    ring
  rw [hdtp_sub, isPrimalTransportSolution_iff]
  intro x hx t ht
  have hu₁ : ContDiff ℝ 1 (Function.uncurry (transportDtP c lam₁)) := by
    have heq : Function.uncurry (transportDtP c lam₁) =
        fun q : ℝ × ℝ ↦
          Function.uncurry (partialT lam₁) q + c * Function.uncurry (partialX lam₁) q := by
      ext ⟨x', t'⟩; simp [transportDtP_apply]
    rw [heq]
    exact (contDiff_one_uncurry_partialT h₁).add
      (contDiff_const.mul (contDiff_one_uncurry_partialX h₁))
  have hu₂ : ContDiff ℝ 1 (Function.uncurry (transportDtP c lam₂)) := by
    have heq : Function.uncurry (transportDtP c lam₂) =
        fun q : ℝ × ℝ ↦
          Function.uncurry (partialT lam₂) q + c * Function.uncurry (partialX lam₂) q := by
      ext ⟨x', t'⟩; simp [transportDtP_apply]
    rw [heq]
    exact (contDiff_one_uncurry_partialT h₂).add
      (contDiff_const.mul (contDiff_one_uncurry_partialX h₂))
  rw [partialT_sub (differentiableAt_partialT_arg hu₁ x t) (differentiableAt_partialT_arg hu₂ x t),
    partialX_sub (differentiableAt_partialX_arg hu₁ x t) (differentiableAt_partialX_arg hu₂ x t)]
  linarith [hp₁ x hx t ht, hp₂ x hx t ht]

/-- Stage 1 of the formal uniqueness proof: if two $C^2$ dual solutions `lam₁, lam₂` on
`[0, L] × [0, T]` (`0 < L`, `0 < T`) have matching DtP traces on the initial boundary $t = 0$ and
inflow boundary $x = 0$, and matching values on the terminal boundary $t = T$ and outflow boundary
$x = L$, then $\partial_t (\lambda_1 - \lambda_2) + c \partial_x (\lambda_1 - \lambda_2) = 0$
everywhere on `[0, L] × [0, T]`. -/
theorem dualTransportDiff_dtp_eq_zero {c L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {lam₁ lam₂ : ℝ → ℝ → ℝ}
    (h₁ : ContDiff ℝ 2 (Function.uncurry lam₁)) (h₂ : ContDiff ℝ 2 (Function.uncurry lam₂))
    (hsol₁ : IsDualTransportSolution c L T lam₁) (hsol₂ : IsDualTransportSolution c L T lam₂)
    (hu₀ : ∀ x ∈ Set.Icc 0 L, transportDtP c lam₁ x 0 = transportDtP c lam₂ x 0)
    (hul : ∀ t ∈ Set.Icc 0 T, transportDtP c lam₁ 0 t = transportDtP c lam₂ 0 t)
    (htop : ∀ x ∈ Set.Icc 0 L, lam₁ x T = lam₂ x T)
    (hright : ∀ t ∈ Set.Icc 0 T, lam₁ L t = lam₂ L t) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      partialT (fun y s ↦ lam₁ y s - lam₂ y s) x t +
        c * partialX (fun y s ↦ lam₁ y s - lam₂ y s) x t = 0 := by
  let d := fun x t ↦ lam₁ x t - lam₂ x t
  have hd2 : ContDiff ℝ 2 (Function.uncurry d) := h₁.sub h₂
  have hd1 : ContDiff ℝ 1 (Function.uncurry d) := hd2.of_le (by norm_num)
  have hsol_d := isDualTransportSolution_sub h₁ h₂ hsol₁ hsol₂
  have hweak := dualTransportUnconstrainedWeakIdentity hL hT hd2 hsol_d hd1
  have hdtp_d : ∀ x t, transportDtP c d x t = transportDtP c lam₁ x t - transportDtP c lam₂ x t :=
    fun x t ↦ by
      simp only [d, transportDtP_apply]
      rw [partialT_sub (hasDerivAt_partialT_of_contDiff_two h₁ x t).differentiableAt
        (hasDerivAt_partialT_of_contDiff_two h₂ x t).differentiableAt,
        partialX_sub (hasDerivAt_partialX_of_contDiff_two h₁ x t).differentiableAt
        (hasDerivAt_partialX_of_contDiff_two h₂ x t).differentiableAt]
      ring
  have hb_tb : (∫ x in (0 : ℝ)..L,
      (d x T * transportDtP c d x T - d x 0 * transportDtP c d x 0)) = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hL.le] at hx
    rw [hdtp_d x 0, hu₀ x hx, sub_self, mul_zero, sub_zero]
    simp [d, htop x hx]
  have hb_lr : (∫ t in (0 : ℝ)..T,
      (d L t * (c * transportDtP c d L t) - d 0 t * (c * transportDtP c d 0 t))) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hT.le] at ht
    rw [hdtp_d 0 t, hul t ht, sub_self, mul_zero, mul_zero, sub_zero]
    simp [d, hright t ht]
  have hbulk_sq : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (partialT d x t + c * partialX d x t) ^ 2) = 0 := by
    have hmul_eq : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialT d x t + c * partialX d x t) ^ 2) =
        ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (partialT d x t + c * partialX d x t) * (partialT d x t + c * partialX d x t) :=
      intervalIntegral.integral_congr fun _ _ ↦
        intervalIntegral.integral_congr fun _ _ ↦ sq _
    rw [hmul_eq]
    linarith [hweak, hb_tb, hb_lr]
  let G : ℝ → ℝ → ℝ := fun x t ↦ (partialT d x t + c * partialX d x t) ^ 2
  have hG_cont : Continuous (Function.uncurry G) :=
    (continuous_uncurry_transportDtP c hd1).pow 2
  have houter_cont : Continuous fun t ↦ ∫ x in (0 : ℝ)..L, G x t :=
    (contDiff_zero.mpr (hG_cont.comp continuous_swap)).parametric_intervalIntegral.continuous
  have houter_zero := eq_zero_on_Icc_of_intervalIntegral_eq_zero hT houter_cont.continuousOn
    (fun t _ ↦ intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _) hbulk_sq
  intro x hx t ht
  have hGx := eq_zero_on_Icc_of_intervalIntegral_eq_zero hL
    (hG_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ _ ↦ sq_nonneg _) (houter_zero t ht) x hx
  exact sq_eq_zero_iff.mp hGx

/-- Slice energy functional $\Lambda(t) = \frac{1}{2} \int_0^L \lambda(x, t)^2\,dx$ for the dual
transport multiplier field $\lambda$. -/
def dualTransportSliceEnergy (L : ℝ) (lam : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (lam x t) ^ 2

/-- Definitional unfolding of `dualTransportSliceEnergy`. -/
theorem dualTransportSliceEnergy_def (L : ℝ) (lam : ℝ → ℝ → ℝ) :
    dualTransportSliceEnergy L lam = fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (lam x t) ^ 2 := by
  rfl

/-- Pointwise evaluation of `dualTransportSliceEnergy`. -/
@[simp, grind =]
theorem dualTransportSliceEnergy_apply (L : ℝ) (lam : ℝ → ℝ → ℝ) (t : ℝ) :
    dualTransportSliceEnergy L lam t = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (lam x t) ^ 2 := by rfl

/-- Nonnegativity of `dualTransportSliceEnergy L lam t` when `0 ≤ L`. -/
theorem dualTransportSliceEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (lam : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ dualTransportSliceEnergy L lam t := by
  rw [dualTransportSliceEnergy_apply]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _)

/-- Exact time derivative $\Lambda'(t) = -\frac{c}{2}(\lambda(L, t)^2 - \lambda(0, t)^2)$ of the
slice energy for any $C^1$ field `lam` satisfying $\partial_t \lambda + c \partial_x \lambda = 0$
on `[0, L]` (`0 ≤ L`). -/
theorem hasDerivAt_dualTransportSliceEnergy {c L : ℝ} (hL : 0 ≤ L) {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 1 (Function.uncurry lam)) {t : ℝ}
    (htrans : ∀ x ∈ Set.Icc 0 L, partialT lam x t + c * partialX lam x t = 0) :
    HasDerivAt (dualTransportSliceEnergy L lam)
      (-(c / 2) * (lam L t ^ 2 - lam 0 t ^ 2)) t := by
  have heq : dualTransportSliceEnergy L lam = dualHeatSliceEnergy L lam := by
    rw [dualTransportSliceEnergy_def, dualHeatSliceEnergy_def]
  have hraw : HasDerivAt (dualTransportSliceEnergy L lam)
      (∫ x in (0 : ℝ)..L, lam x t * partialT lam x t) t := by
    rw [heq]; exact hasDerivAt_dualHeatSliceEnergy_raw L hlam t
  have hibp := spatial_ibp L t hlam hlam
  have hcongr : (∫ x in (0 : ℝ)..L, lam x t * partialT lam x t) =
      -(c / 2) * ∫ x in (0 : ℝ)..L,
        (partialX lam x t * lam x t + lam x t * partialX lam x t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL] at hx
    rw [show partialT lam x t = -c * partialX lam x t by linarith [htrans x hx]]
    ring
  rw [hcongr, hibp] at hraw
  exact hraw.congr_deriv (by ring)

/-- Stage 2 formal uniqueness theorem for smooth solutions of the dual linear transport equation on
`[0, L] × [0, T]` (`0 < c`, `0 < L`, `0 < T`): any two $C^2$ solutions with matching initial and
inflow DtP traces and matching terminal and outflow Dirichlet traces coincide everywhere on
`[0, L] × [0, T]`. -/
theorem dualTransportSolution_unique {c L T : ℝ} (hc : 0 < c) (hL : 0 < L) (hT : 0 < T)
    {lam₁ lam₂ : ℝ → ℝ → ℝ}
    (h₁ : ContDiff ℝ 2 (Function.uncurry lam₁)) (h₂ : ContDiff ℝ 2 (Function.uncurry lam₂))
    (hsol₁ : IsDualTransportSolution c L T lam₁) (hsol₂ : IsDualTransportSolution c L T lam₂)
    (hu₀ : ∀ x ∈ Set.Icc 0 L, transportDtP c lam₁ x 0 = transportDtP c lam₂ x 0)
    (hul : ∀ t ∈ Set.Icc 0 T, transportDtP c lam₁ 0 t = transportDtP c lam₂ 0 t)
    (htop : ∀ x ∈ Set.Icc 0 L, lam₁ x T = lam₂ x T)
    (hright : ∀ t ∈ Set.Icc 0 T, lam₁ L t = lam₂ L t) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, lam₁ x t = lam₂ x t := by
  let d := fun x t ↦ lam₁ x t - lam₂ x t
  have hd2 : ContDiff ℝ 2 (Function.uncurry d) := h₁.sub h₂
  have hd1 : ContDiff ℝ 1 (Function.uncurry d) := hd2.of_le (by norm_num)
  have hdtp0 := dualTransportDiff_dtp_eq_zero hL hT h₁ h₂ hsol₁ hsol₂ hu₀ hul htop hright
  have htop_E : dualTransportSliceEnergy L d T = 0 := by
    rw [dualTransportSliceEnergy_apply]
    have hint0 : (∫ x in (0 : ℝ)..L, (d x T) ^ 2) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hL.le] at hx; simp [d, htop x hx]
    simp [hint0]
  intro x hx t ht
  have hderiv : ∀ s ∈ Set.uIcc t T,
      HasDerivAt (dualTransportSliceEnergy L d) ((c / 2) * d 0 s ^ 2) s := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.2] at hs
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
    have hdL : d L s = 0 := sub_eq_zero.mpr (hright s hs_Icc)
    exact (hasDerivAt_dualTransportSliceEnergy hL.le hd1 fun y hy ↦ hdtp0 y hy s hs_Icc).congr_deriv
      (by rw [hdL]; ring)
  have hd0_cont : Continuous fun s ↦ (c / 2) * d 0 s ^ 2 :=
    continuous_const.mul ((hd1.continuous.comp (continuous_const.prodMk continuous_id)).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hd0_cont.intervalIntegrable (μ := MeasureTheory.volume) t T)
  have hint_nn : 0 ≤ ∫ s in t..T, (c / 2) * d 0 s ^ 2 :=
    intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hEt_nn := dualTransportSliceEnergy_nonneg hL.le d t
  have hEt_zero : dualTransportSliceEnergy L d t = 0 := by linarith [htop_E, hftc, hint_nn, hEt_nn]
  rw [dualTransportSliceEnergy_apply] at hEt_zero
  have hint_x0 : (∫ y in (0 : ℝ)..L, (d y t) ^ 2) = 0 := by linarith
  have hslice_cont : Continuous fun y ↦ (d y t) ^ 2 :=
    (hd1.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
  have hdx0 := sq_eq_zero_iff.mp (eq_zero_on_Icc_of_intervalIntegral_eq_zero hL
    hslice_cont.continuousOn (fun _ _ ↦ sq_nonneg _) hint_x0 x hx)
  exact sub_eq_zero.mp hdx0

end Papers.arxiv_2304_09418
