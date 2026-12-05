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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_09418.EulerRigidBodyMechanics

import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Dual Variational Principle and Base-State DtP Theory for Euler's Rigid-Body System

Formalization in Lean under standard Lean axioms of the dual variational principle, dual Hessian
matrix, base-state dual-to-primal (DtP) discrepancy counterexamples, repaired DtP stationarity and
partial-derivative formulas, Gâteaux first-variation identity, consistent zero-dual initialization,
and weak-to-strong primal recovery for Euler's rigid-body equations with and without Rayleigh
damping from Uditnarayan Kouskiya and Amit Acharya, *"Hidden convexity in the heat, linear
transport, and Euler's rigid body equations: A computational approach"*, `arXiv:2304.09418v1`
(`https://arxiv.org/abs/2304.09418`).

## Main declarations

- **Dual Hessian matrix, pre-dual integrand, and weak residual**:
  `eulerDualMatrix`, `eulerDualMatrix_def`, `eulerDualMatrix_apply`, `transpose_eulerDualMatrix`,
  `eulerDualMatrix_zero`, `eulerDualMatrix_eq_smul_one_add`, `det_eulerDualMatrix`,
  `det_eulerDualMatrix_zero`, `eulerAuxPotential`, `eulerAuxPotential_def`,
  `eulerAuxPotential_apply`, `eulerPreDualIntegrand`, `eulerPreDualIntegrand_def`,
  `eulerPreDualIntegrand_apply`, `eulerPreDualFunctional`, `eulerPreDualFunctional_def`,
  `eulerPreDualFunctional_apply`, `eulerWeakResidual`, `eulerWeakResidual_def`,
  `eulerWeakResidual_apply`.
- **Literal base-state DtP formula and erratum counterexamples**:
  `paperEulerDtP`, `paperEulerDtP_def`, `paperEulerDtP_apply`, `eulerDerivVecF`,
  `eulerDerivVecF_zero`, `eulerDerivVecF_one`, `eulerDerivVecF_two`, `eulerDerivVecG`,
  `eulerDerivVecG_def`, `eulerDerivVecG_apply`,
  `eulerDualMatrix_single_mulVec_add_eq_neg_eulerDerivVecF`,
  `paperEulerDtP_deriv_ne_eulerDerivVecF`, `paperEulerDtP_gateaux_ne_eulerWeakResidual`.
- **Repaired DtP mapping, directional derivatives, Gâteaux variation, and primal recovery**:
  `eulerDtP`, `eulerDtP_def`, `eulerDtP_apply`, `eulerDualFunctional`, `eulerDualFunctional_def`,
  `eulerDualFunctional_apply`, `eulerDualMatrix_mulVec_eulerDtP`, `eulerDtP_eq_add_inv_mulVec`,
  `eulerDtP_zero_base_eq_paperEulerDtP`, `eulerDtP_zero_lam_eq_paperEulerDtP`,
  `eulerDtP_zero_zero`, `eulerPreDualIntegrand_sub_at_eulerDtP`,
  `hasFDerivAt_eulerPreDualIntegrand_omega`, `fderiv_eulerPreDualIntegrand_eq_zero_iff`,
  `existsUnique_critical_eulerPreDualIntegrand`, `eulerDtPVar`, `eulerDtPVar_def`,
  `eulerDtPVar_apply`, `hasDerivAt_eulerDtP_joint`, `hasDerivAt_eulerDtP_lam_single`,
  `hasDerivAt_eulerDtP_lamDeriv_single`, `hasDerivAt_eulerDualFunctional`,
  `zero_dual_solves_weak_of_isDampedEulerSolution`, `primal_recovery_of_eulerWeakResidual_eq_zero`.

## Source correspondence

Read against `dual_heat_wave_ERB.tex` (`arXiv:2304.09418v1`):
- Section 4 (`\label{sec:euler_formulation}`, `\eqref{eq:Euler}`–`\eqref{eq:weak_euler}`,
  lines 294–353): primal damped Euler system, quadratic auxiliary potential $H(\omega, t)$, dual
  Hessian matrix $\mathbb{K}$, pre-dual and dual functionals, consistent $\lambda = 0$ solution
  when $\tilde{\omega}$ solves the primal initial-value problem, weak form, first-variation
  identity, and weak-to-strong Euler–Lagrange recovery.
- Section 5.3 (`\label{sec:euler_algorithm}`, lines 918–954): partial derivatives
  $\partial\hat{\omega}/\partial\lambda_k = \mathbb{K}^{-1}\mathbf{f}_k$ and
  $\partial\hat{\omega}/\partial\dot{\lambda}_k = \mathbb{K}^{-1}\mathbf{g}_k$ of the DtP mapping.

-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

open Matrix Set Filter
open scoped Interval Matrix Topology

section DualFormulationAndErratum

/-- Symmetric $3 \times 3$ dual Hessian matrix
$\mathbb{K}(I, a, \lambda) = a I_3 + \mathbb{K}_0(I, \lambda)$ with diagonal entries $a$ and
off-diagonal entries $\mathbb{K}_{ij} = c_k \lambda_k$ for the remaining principal index $k$. -/
def eulerDualMatrix (I : Fin 3 → ℝ) (a : ℝ) (lam : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => a
    | 0, 1 | 1, 0 => lam 2 * eulerCoeff I 2
    | 0, 2 | 2, 0 => lam 1 * eulerCoeff I 1
    | 1, 2 | 2, 1 => lam 0 * eulerCoeff I 0

/-- Definitional expansion of `eulerDualMatrix`. -/
theorem eulerDualMatrix_def (I : Fin 3 → ℝ) (a : ℝ) (lam : Fin 3 → ℝ) :
    eulerDualMatrix I a lam =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 => a
        | 0, 1 | 1, 0 => lam 2 * eulerCoeff I 2
        | 0, 2 | 2, 0 => lam 1 * eulerCoeff I 1
        | 1, 2 | 2, 1 => lam 0 * eulerCoeff I 0 := by rfl

/-- Entrywise evaluation of `eulerDualMatrix`. -/
@[simp, grind =]
theorem eulerDualMatrix_apply (I : Fin 3 → ℝ) (a : ℝ) (lam : Fin 3 → ℝ) (i j : Fin 3) :
    eulerDualMatrix I a lam i j =
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => a
      | 0, 1 | 1, 0 => lam 2 * eulerCoeff I 2
      | 0, 2 | 2, 0 => lam 1 * eulerCoeff I 1
      | 1, 2 | 2, 1 => lam 0 * eulerCoeff I 0 := by rfl

/-- Symmetry $\mathbb{K}(I, a, \lambda)^\top = \mathbb{K}(I, a, \lambda)$ of `eulerDualMatrix`. -/
@[simp]
theorem transpose_eulerDualMatrix (I : Fin 3 → ℝ) (a : ℝ) (lam : Fin 3 → ℝ) :
    (eulerDualMatrix I a lam)ᵀ = eulerDualMatrix I a lam := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- At zero dual multiplier $\lambda = 0$, $\mathbb{K}(I, a, 0) = a I_3$. -/
@[simp]
theorem eulerDualMatrix_zero (I : Fin 3 → ℝ) (a : ℝ) :
    eulerDualMatrix I a 0 = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Additive decomposition $\mathbb{K}(I, a, \lambda) = a I_3 + \mathbb{K}(I, 0, \lambda)$ into
scalar identity plus linear off-diagonal coupling. -/
theorem eulerDualMatrix_eq_smul_one_add (I : Fin 3 → ℝ) (a : ℝ) (lam : Fin 3 → ℝ) :
    eulerDualMatrix I a lam = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + eulerDualMatrix I 0 lam := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact cubic determinant formula for `eulerDualMatrix`:
$\det \mathbb{K}(I, a, \lambda) = a^3 - a \sum_i (\lambda_i c_i)^2 + 2 \prod_i (\lambda_i c_i)$. -/
theorem det_eulerDualMatrix (I : Fin 3 → ℝ) (a : ℝ) (lam : Fin 3 → ℝ) :
    (eulerDualMatrix I a lam).det =
      a ^ 3 - a * ((lam 0 * eulerCoeff I 0) ^ 2 + (lam 1 * eulerCoeff I 1) ^ 2 +
          (lam 2 * eulerCoeff I 2) ^ 2) +
        2 * (lam 0 * eulerCoeff I 0) * (lam 1 * eulerCoeff I 1) * (lam 2 * eulerCoeff I 2) := by
  rw [Matrix.det_fin_three]
  simp only [eulerDualMatrix_apply]
  ring

/-- At zero dual multiplier $\lambda = 0$, $\det \mathbb{K}(I, a, 0) = a^3$. -/
theorem det_eulerDualMatrix_zero (I : Fin 3 → ℝ) (a : ℝ) :
    (eulerDualMatrix I a 0).det = a ^ 3 := by
  rw [det_eulerDualMatrix]
  simp

/-- Shifted quadratic auxiliary potential $H(\omega) = \frac{1}{2} a \sum_i (\omega_i -
\tilde{\omega}_i)^2$ around a base state $\tilde{\omega}$. -/
def eulerAuxPotential (a : ℝ) (ωBase v : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * ∑ i : Fin 3, (v i - ωBase i) ^ 2

/-- Definitional expansion of `eulerAuxPotential`. -/
theorem eulerAuxPotential_def (a : ℝ) (ωBase v : Fin 3 → ℝ) :
    eulerAuxPotential a ωBase v = (1 / 2 : ℝ) * a * ∑ i : Fin 3, (v i - ωBase i) ^ 2 := by rfl

/-- Evaluation of `eulerAuxPotential`. -/
@[simp, grind =]
theorem eulerAuxPotential_apply (a : ℝ) (ωBase v : Fin 3 → ℝ) :
    eulerAuxPotential a ωBase v = (1 / 2 : ℝ) * a * ∑ i : Fin 3, (v i - ωBase i) ^ 2 := by rfl

/-- Pointwise pre-dual integrand
$\widehat{\mathcal{L}}(\omega, \lambda, \dot{\lambda}) =
\sum_i (-I_i \omega_i \dot{\lambda}_i + \lambda_i c_i \omega_{i+1}\omega_{i+2} +
\nu I_i \lambda_i \omega_i) + H(\omega)$. -/
def eulerPreDualIntegrand (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase v lam lam' : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3,
      (-I i * v i * lam' i + lam i * eulerCoeff I i * (v (i + 1) * v (i + 2)) +
        ν * I i * lam i * v i)) +
    eulerAuxPotential a ωBase v

/-- Definitional expansion of `eulerPreDualIntegrand`. -/
theorem eulerPreDualIntegrand_def (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase v lam lam' : Fin 3 → ℝ) :
    eulerPreDualIntegrand I ν a ωBase v lam lam' =
      (∑ i : Fin 3,
          (-I i * v i * lam' i + lam i * eulerCoeff I i * (v (i + 1) * v (i + 2)) +
            ν * I i * lam i * v i)) +
        eulerAuxPotential a ωBase v := by rfl

/-- Evaluation of `eulerPreDualIntegrand`. -/
@[simp, grind =]
theorem eulerPreDualIntegrand_apply (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase v lam lam' : Fin 3 → ℝ) :
    eulerPreDualIntegrand I ν a ωBase v lam lam' =
      (∑ i : Fin 3,
          (-I i * v i * lam' i + lam i * eulerCoeff I i * (v (i + 1) * v (i + 2)) +
            ν * I i * lam i * v i)) +
        eulerAuxPotential a ωBase v := by rfl

private lemma eulerPreDualIntegrand_quadratic_form (I : Fin 3 → ℝ) (ν a : ℝ)
    (ωBase v lam lam' : Fin 3 → ℝ) :
    eulerPreDualIntegrand I ν a ωBase v lam lam' =
      (1 / 2 : ℝ) * (v ⬝ᵥ (eulerDualMatrix I a lam *ᵥ v)) -
        (∑ i : Fin 3, (a * ωBase i + I i * lam' i - ν * I i * lam i) * v i) +
        (1 / 2 : ℝ) * a * ∑ i : Fin 3, ωBase i ^ 2 := by
  rw [eulerPreDualIntegrand_def, eulerAuxPotential_def]
  simp only [Fin.sum_univ_three, dotProduct, Matrix.mulVec, eulerDualMatrix_apply,
    eulerCoeff_zero, eulerCoeff_one, eulerCoeff_two]
  change (-I 0 * v 0 * lam' 0 + lam 0 * (I 2 - I 1) * (v 1 * v 2) + ν * I 0 * lam 0 * v 0 +
      (-I 1 * v 1 * lam' 1 + lam 1 * (I 0 - I 2) * (v 2 * v 0) + ν * I 1 * lam 1 * v 1) +
      (-I 2 * v 2 * lam' 2 + lam 2 * (I 1 - I 0) * (v 0 * v 1) + ν * I 2 * lam 2 * v 2)) +
      1 / 2 * a * ((v 0 - ωBase 0) ^ 2 + (v 1 - ωBase 1) ^ 2 + (v 2 - ωBase 2) ^ 2) = _
  ring

/-- Integrated pre-dual action functional
$\widehat{S}[\omega, \lambda] = \int_0^T \widehat{\mathcal{L}}(\omega(t), \lambda(t),
\dot{\lambda}(t))\,\mathrm{d}t - \sum_i I_i \omega^0_i \lambda_i(0)$. -/
def eulerPreDualFunctional (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase ω lam : ℝ → Fin 3 → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, eulerPreDualIntegrand I ν a (ωBase t) (ω t) (lam t) (deriv lam t)) -
    ∑ i : Fin 3, I i * ω₀ i * lam 0 i

/-- Definitional expansion of `eulerPreDualFunctional`. -/
theorem eulerPreDualFunctional_def (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase ω lam : ℝ → Fin 3 → ℝ) :
    eulerPreDualFunctional I ν a T ω₀ ωBase ω lam =
      (∫ t in (0 : ℝ)..T, eulerPreDualIntegrand I ν a (ωBase t) (ω t) (lam t) (deriv lam t)) -
        ∑ i : Fin 3, I i * ω₀ i * lam 0 i := by rfl

/-- Evaluation of `eulerPreDualFunctional`. -/
@[simp, grind =]
theorem eulerPreDualFunctional_apply (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase ω lam : ℝ → Fin 3 → ℝ) :
    eulerPreDualFunctional I ν a T ω₀ ωBase ω lam =
      (∫ t in (0 : ℝ)..T, eulerPreDualIntegrand I ν a (ωBase t) (ω t) (lam t) (deriv lam t)) -
        ∑ i : Fin 3, I i * ω₀ i * lam 0 i := by rfl

/-- Continuum weak residual functional
$R[\omega; \delta\lambda] = \int_0^T \sum_i (-I_i \omega_i \delta\dot{\lambda}_i +
\delta\lambda_i c_i \omega_{i+1}\omega_{i+2} + \nu I_i \delta\lambda_i \omega_i)\,\mathrm{d}t -
\sum_i I_i \omega^0_i \delta\lambda_i(0)$. -/
def eulerWeakResidual (I : Fin 3 → ℝ) (ν T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ω δlam : ℝ → Fin 3 → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
      (-I i * ω t i * deriv δlam t i + δlam t i * eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) +
        ν * I i * δlam t i * ω t i)) -
    ∑ i : Fin 3, I i * ω₀ i * δlam 0 i

/-- Definitional expansion of `eulerWeakResidual`. -/
theorem eulerWeakResidual_def (I : Fin 3 → ℝ) (ν T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ω δlam : ℝ → Fin 3 → ℝ) :
    eulerWeakResidual I ν T ω₀ ω δlam =
      (∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
          (-I i * ω t i * deriv δlam t i +
            δlam t i * eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) +
            ν * I i * δlam t i * ω t i)) -
        ∑ i : Fin 3, I i * ω₀ i * δlam 0 i := by rfl

/-- Evaluation of `eulerWeakResidual`. -/
@[simp, grind =]
theorem eulerWeakResidual_apply (I : Fin 3 → ℝ) (ν T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ω δlam : ℝ → Fin 3 → ℝ) :
    eulerWeakResidual I ν T ω₀ ω δlam =
      (∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
          (-I i * ω t i * deriv δlam t i +
            δlam t i * eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) +
            ν * I i * δlam t i * ω t i)) -
        ∑ i : Fin 3, I i * ω₀ i * δlam 0 i := by rfl

/-- Literal base-state DtP formula printed in the source paper:
$\omega_{\mathrm{lit}} = \tilde{\omega} + \mathbb{K}^{-1}(I \dot{\lambda} - \nu I \lambda)$. -/
def paperEulerDtP (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase lam lam' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ωBase + (eulerDualMatrix I a lam)⁻¹ *ᵥ fun j ↦ I j * lam' j - ν * I j * lam j

/-- Definitional expansion of `paperEulerDtP`. -/
theorem paperEulerDtP_def (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase lam lam' : Fin 3 → ℝ) :
    paperEulerDtP I ν a ωBase lam lam' =
      ωBase + (eulerDualMatrix I a lam)⁻¹ *ᵥ fun j ↦ I j * lam' j - ν * I j * lam j := by rfl

/-- Coordinate evaluation of `paperEulerDtP`. -/
@[simp, grind =]
theorem paperEulerDtP_apply (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase lam lam' : Fin 3 → ℝ) (i : Fin 3) :
    paperEulerDtP I ν a ωBase lam lam' i =
      ωBase i + ((eulerDualMatrix I a lam)⁻¹ *ᵥ
        fun j ↦ I j * lam' j - ν * I j * lam j) i := by rfl

/-- Auxiliary Jacobian vector $\mathbf{f}_k(I, \nu, \omega)$ governing the partial derivative of
the DtP mapping with respect to $\lambda_k$:
$(\mathbf{f}_k)_j = -\nu I_k \delta_{jk} - (1 - \delta_{jk})\,c_k\,\omega_{3-j-k}$. -/
def eulerDerivVecF (I : Fin 3 → ℝ) (ν : ℝ) (ω : Fin 3 → ℝ) (k : Fin 3) : Fin 3 → ℝ :=
  match k with
  | 0 => ![-ν * I 0, -eulerCoeff I 0 * ω 2, -eulerCoeff I 0 * ω 1]
  | 1 => ![-eulerCoeff I 1 * ω 2, -ν * I 1, -eulerCoeff I 1 * ω 0]
  | 2 => ![-eulerCoeff I 2 * ω 1, -eulerCoeff I 2 * ω 0, -ν * I 2]

/-- Definitional expansion of `eulerDerivVecF` at `k = 0`. -/
@[simp]
theorem eulerDerivVecF_zero (I : Fin 3 → ℝ) (ν : ℝ) (ω : Fin 3 → ℝ) :
    eulerDerivVecF I ν ω 0 = ![-ν * I 0, -eulerCoeff I 0 * ω 2, -eulerCoeff I 0 * ω 1] := by rfl

/-- Definitional expansion of `eulerDerivVecF` at `k = 1`. -/
@[simp]
theorem eulerDerivVecF_one (I : Fin 3 → ℝ) (ν : ℝ) (ω : Fin 3 → ℝ) :
    eulerDerivVecF I ν ω 1 = ![-eulerCoeff I 1 * ω 2, -ν * I 1, -eulerCoeff I 1 * ω 0] := by rfl

/-- Definitional expansion of `eulerDerivVecF` at `k = 2`. -/
@[simp]
theorem eulerDerivVecF_two (I : Fin 3 → ℝ) (ν : ℝ) (ω : Fin 3 → ℝ) :
    eulerDerivVecF I ν ω 2 = ![-eulerCoeff I 2 * ω 1, -eulerCoeff I 2 * ω 0, -ν * I 2] := by rfl

/-- Auxiliary Jacobian vector $\mathbf{g}_k(I)$ governing the partial derivative of the DtP
mapping with respect to $\dot{\lambda}_k$: $(\mathbf{g}_k)_j = I_k \delta_{jk}$. -/
def eulerDerivVecG (I : Fin 3 → ℝ) (k : Fin 3) : Fin 3 → ℝ :=
  Pi.single k (I k)

/-- Definitional expansion of `eulerDerivVecG`. -/
theorem eulerDerivVecG_def (I : Fin 3 → ℝ) (k : Fin 3) :
    eulerDerivVecG I k = Pi.single k (I k) := by rfl

/-- Evaluation of `eulerDerivVecG`. -/
@[simp, grind =]
theorem eulerDerivVecG_apply (I : Fin 3 → ℝ) (k j : Fin 3) :
    eulerDerivVecG I k j = (Pi.single k (I k) : Fin 3 → ℝ) j := by rfl

/-- Bilinear identity connecting `eulerDerivVecF` to the directional derivative of
`eulerDualMatrix`:
$\mathbb{K}(I, 0, e_k)\omega + (\nu I_k) e_k = -\mathbf{f}_k(I, \nu, \omega)$. -/
theorem eulerDualMatrix_single_mulVec_add_eq_neg_eulerDerivVecF
    (I : Fin 3 → ℝ) (ν : ℝ) (ω : Fin 3 → ℝ) (k : Fin 3) :
    eulerDualMatrix I 0 (Pi.single k 1) *ᵥ ω + Pi.single k (ν * I k) =
      -eulerDerivVecF I ν ω k := by
  ext j
  fin_cases k <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, eulerDualMatrix_apply,
      eulerDerivVecF_zero, eulerDerivVecF_one, eulerDerivVecF_two] <;>
    ring

/-- **Base-state DtP derivative counterexample:** on the free-rotation benchmark parameters
$a = 1, \nu = 0, I = [1, 2, 3], \tilde{\omega} = [1, 0, 3]$ at $\lambda = 0, \dot{\lambda} = 0$
(where $\det \mathbb{K} = 1 > 0$), `paperEulerDtP` is identically constant in $\lambda$ (so its
partial derivative with respect to $\lambda_0$ vanishes), whereas
$\mathbb{K}^{-1}\mathbf{f}_0(\tilde{\omega}) = (0, -3, 0)^\top \neq 0$. -/
theorem paperEulerDtP_deriv_ne_eulerDerivVecF :
    (eulerDualMatrix example1Inertia 1 0).det = 1 ∧
      HasDerivAt
        (fun s : ℝ ↦ paperEulerDtP example1Inertia 0 1 example1Init (Pi.single 0 s) 0) 0 0 ∧
      (eulerDualMatrix example1Inertia 1 0)⁻¹ *ᵥ
          eulerDerivVecF example1Inertia 0
            (paperEulerDtP example1Inertia 0 1 example1Init 0 0) 0 ≠ 0 := by
  have hdet : (eulerDualMatrix example1Inertia 1 0).det = 1 := by simp
  have hconst : ∀ s : ℝ,
      paperEulerDtP example1Inertia 0 1 example1Init (Pi.single 0 s) 0 = example1Init := fun s ↦ by
    rw [paperEulerDtP_def]
    have h0 : (fun j : Fin 3 ↦ example1Inertia j * (0 : Fin 3 → ℝ) j -
        0 * example1Inertia j * (Pi.single 0 s : Fin 3 → ℝ) j) = 0 := by ext j; simp
    rw [h0, Matrix.mulVec_zero, add_zero]
  have hd : HasDerivAt
      (fun s : ℝ ↦ paperEulerDtP example1Inertia 0 1 example1Init (Pi.single 0 s) 0) 0 0 := by
    simpa only [funext hconst] using hasDerivAt_const (0 : ℝ) example1Init
  refine ⟨hdet, hd, fun hzero ↦ ?_⟩
  have h1 := congrFun hzero 1
  have h00 : paperEulerDtP example1Inertia 0 1 example1Init 0 0 = example1Init := by
    simpa [Pi.single_zero] using hconst 0
  rw [h00, eulerDualMatrix_zero, one_smul, inv_one, Matrix.one_mulVec] at h1
  norm_num [eulerDerivVecF_zero, eulerCoeff_zero, example1Inertia_def, example1Init_def] at h1

/-- **Base-state Gâteaux-variation counterexample:** substituting `paperEulerDtP` into
`eulerPreDualFunctional` on $I = [1, 2, 3]$, $a = 1$, $\nu = 0$, $\tilde{\omega}(t) = [1, 0, 3]$,
$T = 1$ along the smooth path $\lambda(t) = (0, \frac{1}{4}(1 - t), 0)^\top$ and perturbation
$\delta\lambda(t) = (1 - t, 0, 0)^\top$ (satisfying $\lambda(1) = \delta\lambda(1) = 0$ and
$\det \mathbb{K}(t) = 1 - \frac{1}{4}(1 - t)^2 \ge \frac{3}{4} > 0$ on $[0, 1]$) yields
$S_{\mathrm{lit}}(\varepsilon) = -\frac{7}{8} - \frac{1}{2}\varepsilon^2$ for $|\varepsilon| <
\frac{1}{2}$, so $S'_{\mathrm{lit}}(0) = 0$, whereas `eulerWeakResidual` evaluates to
$-\frac{3}{4} \neq 0$. -/
theorem paperEulerDtP_gateaux_ne_eulerWeakResidual :
    let lam : ℝ → Fin 3 → ℝ := fun t ↦ ![0, (1 / 4 : ℝ) * (1 - t), 0]
    let δlam : ℝ → Fin 3 → ℝ := fun t ↦ ![1 - t, 0, 0]
    let ωLit : ℝ → Fin 3 → ℝ := fun t ↦
      paperEulerDtP example1Inertia 0 1 example1Init (lam t) (deriv lam t)
    let S_lit : ℝ → ℝ := fun ε ↦
      eulerPreDualFunctional example1Inertia 0 1 1 example1Init (fun _ ↦ example1Init)
        (fun t ↦ paperEulerDtP example1Inertia 0 1 example1Init
          (lam t + ε • δlam t) (deriv (fun r ↦ lam r + ε • δlam r) t))
        (fun t ↦ lam t + ε • δlam t)
    lam 1 = 0 ∧ δlam 1 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 3 / 4 ≤ (eulerDualMatrix example1Inertia 1 (lam t)).det) ∧
      HasDerivAt S_lit 0 0 ∧
      eulerWeakResidual example1Inertia 0 1 example1Init ωLit δlam = -(3 / 4 : ℝ) ∧
      (0 : ℝ) ≠ eulerWeakResidual example1Inertia 0 1 example1Init ωLit δlam := by
  intro lam δlam ωLit S_lit
  have hlam1 : lam 1 = 0 := by ext i; fin_cases i <;> simp [lam]
  have hδlam1 : δlam 1 = 0 := by ext i; fin_cases i <;> simp [δlam]
  have hdet_pert : ∀ (ε t : ℝ),
      (eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t)).det =
        1 - ε ^ 2 * (1 - t) ^ 2 - (1 / 4 : ℝ) * (1 - t) ^ 2 := fun ε t ↦ by
    rw [det_eulerDualMatrix]
    simp [lam, δlam, example1Inertia_def]
    ring
  have hdet_lb : ∀ t ∈ Icc (0 : ℝ) 1,
      3 / 4 ≤ (eulerDualMatrix example1Inertia 1 (lam t)).det := fun t ht ↦ by
    have h0 := hdet_pert 0 t
    simp only [zero_smul, add_zero] at h0
    rw [h0]
    nlinarith [ht.1, ht.2, sq_nonneg t]
  have hsub_deriv : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hd_pert : ∀ (ε t : ℝ),
      deriv (fun r : ℝ ↦ lam r + ε • δlam r) t = ![-ε, -(1 / 4 : ℝ), 0] := fun ε t ↦ by
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · exact (((hsub_deriv t).const_mul ε).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [lam, δlam])).congr_deriv (by simp)
    · exact (((hsub_deriv t).const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [lam, δlam])).congr_deriv (by simp)
    · exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [lam, δlam])
  have hd_δlam : ∀ t : ℝ, deriv δlam t = ![-1, 0, 0] := fun t ↦ by
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · exact hsub_deriv t
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
  have hK_fix : ∀ (ε t : ℝ),
      eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t) *ᵥ ![-ε, -(1 / 2 : ℝ), 0] =
        ![-ε, -(1 / 2 : ℝ), 0] := fun ε t ↦ by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, eulerDualMatrix_apply, lam, δlam,
        example1Inertia_def];
      ring
  have hw_pert : ∀ (ε t : ℝ), |ε| < 1 / 2 → t ∈ Icc (0 : ℝ) 1 →
      paperEulerDtP example1Inertia 0 1 example1Init
        (lam t + ε • δlam t) (deriv (fun r ↦ lam r + ε • δlam r) t) =
      ![1 - ε, -(1 / 2 : ℝ), 3] := by
    intro ε t hε ht
    have hεb := abs_lt.mp hε
    have hε2 : ε ^ 2 < 1 / 4 := by nlinarith [hεb.1, hεb.2]
    have h1mt : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hdet_pos : 0 < (eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t)).det := by
      rw [hdet_pert]; nlinarith [sq_nonneg (1 - t), sq_nonneg ε]
    have hU : IsUnit (eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t)).det :=
      isUnit_iff_ne_zero.mpr hdet_pos.ne'
    have hrhs : (fun j : Fin 3 ↦ example1Inertia j * (![-ε, -(1 / 4 : ℝ), 0] : Fin 3 → ℝ) j -
        0 * example1Inertia j * (lam t + ε • δlam t) j) = ![-ε, -(1 / 2 : ℝ), 0] := by
      ext j; fin_cases j <;> simp [example1Inertia_def]; ring
    have hinv_fix : (eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t))⁻¹ *ᵥ
        ![-ε, -(1 / 2 : ℝ), 0] = ![-ε, -(1 / 2 : ℝ), 0] := by
      calc (eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t))⁻¹ *ᵥ ![-ε, -(1 / 2 : ℝ), 0]
          = (eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t))⁻¹ *ᵥ
              (eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t) *ᵥ
                ![-ε, -(1 / 2 : ℝ), 0]) := by rw [hK_fix]
        _ = ((eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t))⁻¹ *
              eulerDualMatrix example1Inertia 1 (lam t + ε • δlam t)) *ᵥ
              ![-ε, -(1 / 2 : ℝ), 0] := Matrix.mulVec_mulVec _ _ _
        _ = ![-ε, -(1 / 2 : ℝ), 0] := by rw [Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
    rw [paperEulerDtP_def, hd_pert, hrhs, hinv_fix]
    ext i; fin_cases i <;> simp [example1Init_def]; ring
  have hS_eq : ∀ ε : ℝ, |ε| < 1 / 2 → S_lit ε = -(7 / 8 : ℝ) - (1 / 2 : ℝ) * ε ^ 2 := by
    intro ε hε
    dsimp only [S_lit]
    rw [eulerPreDualFunctional_def]
    let c₀ : ℝ := -(1 / 8 : ℝ) + ε - (1 / 2 : ℝ) * ε ^ 2
    have h_congr : ∀ t ∈ uIcc (0 : ℝ) 1,
        eulerPreDualIntegrand example1Inertia 0 1 example1Init
          (paperEulerDtP example1Inertia 0 1 example1Init
            (lam t + ε • δlam t) (deriv (fun r ↦ lam r + ε • δlam r) t))
          (lam t + ε • δlam t) (deriv (fun r ↦ lam r + ε • δlam r) t) =
        c₀ - (3 / 2 : ℝ) * (1 - t) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      rw [hw_pert ε t hε ht, hd_pert, eulerPreDualIntegrand_def, eulerAuxPotential_def]
      simp [c₀, Fin.sum_univ_three, lam, δlam, example1Inertia_def, example1Init_def]
      ring
    rw [intervalIntegral.integral_congr h_congr]
    have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ c₀ * s + (3 / 4 : ℝ) * (1 - s) ^ 2)
          (c₀ - (3 / 2 : ℝ) * (1 - t)) t := fun t _ ↦ by
      refine (((hasDerivAt_id t).const_mul c₀).add
        (((hsub_deriv t).pow 2).const_mul (3 / 4 : ℝ))).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ c₀ - (3 / 2 : ℝ) * (1 - t))
        MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by continuity) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
    simp [c₀, Fin.sum_univ_three, lam, δlam, example1Inertia_def, example1Init_def]
    ring
  have hS_loc : S_lit =ᶠ[nhds 0] fun ε : ℝ ↦ -(7 / 8 : ℝ) - (1 / 2 : ℝ) * ε ^ 2 :=
    Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun ε hε ↦ by
      rw [dist_zero_right, Real.norm_eq_abs] at hε; exact hS_eq ε hε⟩
  have hS_deriv : HasDerivAt S_lit 0 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hS_loc
    exact ((hasDerivAt_const (0 : ℝ) (-(7 / 8 : ℝ))).sub
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ))).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat]; ring)
  have hR_eq : eulerWeakResidual example1Inertia 0 1 example1Init ωLit δlam = -(3 / 4 : ℝ) := by
    rw [eulerWeakResidual_def]
    have hres_congr : ∀ t ∈ uIcc (0 : ℝ) 1,
        (∑ i : Fin 3,
          (-example1Inertia i * ωLit t i * deriv δlam t i +
            δlam t i * eulerCoeff example1Inertia i * (ωLit t (i + 1) * ωLit t (i + 2)) +
            0 * example1Inertia i * δlam t i * ωLit t i)) =
        1 - (3 / 2 : ℝ) * (1 - t) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hω0 : ωLit t = ![1, -(1 / 2 : ℝ), 3] := by
        have hw0 := hw_pert 0 t (by norm_num) ht
        have hfun : (fun r : ℝ ↦ lam r + (0 : ℝ) • δlam r) = lam := by ext r i; simp
        simpa [ωLit, hfun] using hw0
      rw [hω0, hd_δlam t]
      simp [Fin.sum_univ_three, δlam, example1Inertia_def]
      ring
    rw [intervalIntegral.integral_congr hres_congr]
    have hprimR : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s + (3 / 4 : ℝ) * (1 - s) ^ 2)
          (1 - (3 / 2 : ℝ) * (1 - t)) t := fun t _ ↦ by
      refine ((hasDerivAt_id t).add (((hsub_deriv t).pow 2).const_mul (3 / 4 : ℝ))).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hintR : IntervalIntegrable (fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * (1 - t))
        MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by continuity) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprimR hintR]
    simp [Fin.sum_univ_three, δlam, example1Inertia_def, example1Init_def]
  exact ⟨hlam1, hδlam1, hdet_lb, hS_deriv, hR_eq, by rw [hR_eq]; norm_num⟩

/-- Exact dual-to-primal (DtP) mapping solving $\partial_\omega \widehat{\mathcal{L}}(\omega,
\lambda, \dot{\lambda}) = 0$:
$\hat{\omega}(I, \nu, a, \tilde{\omega}, \lambda, \dot{\lambda}) =
\mathbb{K}(I, a, \lambda)^{-1}(a\tilde{\omega} + I\dot{\lambda} - \nu I\lambda)$. -/
def eulerDtP (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase lam lam' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (eulerDualMatrix I a lam)⁻¹ *ᵥ fun j ↦ a * ωBase j + I j * lam' j - ν * I j * lam j

/-- Definitional expansion of `eulerDtP`. -/
theorem eulerDtP_def (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase lam lam' : Fin 3 → ℝ) :
    eulerDtP I ν a ωBase lam lam' =
      (eulerDualMatrix I a lam)⁻¹ *ᵥ fun j ↦ a * ωBase j + I j * lam' j - ν * I j * lam j :=
  by rfl

/-- Evaluation of `eulerDtP`. -/
@[simp, grind =]
theorem eulerDtP_apply (I : Fin 3 → ℝ) (ν a : ℝ) (ωBase lam lam' : Fin 3 → ℝ) (i : Fin 3) :
    eulerDtP I ν a ωBase lam lam' i =
      ((eulerDualMatrix I a lam)⁻¹ *ᵥ
        fun j ↦ a * ωBase j + I j * lam' j - ν * I j * lam j) i := by rfl

/-- Dual action functional $S[\lambda] = \widehat{S}[\hat{\omega}(\lambda, \dot{\lambda}),
\lambda]$ obtained by substituting `eulerDtP` into `eulerPreDualFunctional`. -/
def eulerDualFunctional (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase lam : ℝ → Fin 3 → ℝ) : ℝ :=
  eulerPreDualFunctional I ν a T ω₀ ωBase
    (fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) lam

/-- Definitional expansion of `eulerDualFunctional`. -/
theorem eulerDualFunctional_def (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase lam : ℝ → Fin 3 → ℝ) :
    eulerDualFunctional I ν a T ω₀ ωBase lam =
      eulerPreDualFunctional I ν a T ω₀ ωBase
        (fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) lam := by rfl

/-- Evaluation of `eulerDualFunctional`. -/
@[simp, grind =]
theorem eulerDualFunctional_apply (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase lam : ℝ → Fin 3 → ℝ) :
    eulerDualFunctional I ν a T ω₀ ωBase lam =
      eulerPreDualFunctional I ν a T ω₀ ωBase
        (fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) lam := by rfl

/-- Whenever $\det \mathbb{K}(I, a, \lambda) \neq 0$, the DtP mapping satisfies the linear
stationarity system
$\mathbb{K}(I, a, \lambda)\,\hat{\omega} = a\tilde{\omega} + I\dot{\lambda} - \nu I\lambda$. -/
theorem eulerDualMatrix_mulVec_eulerDtP {I : Fin 3 → ℝ} {ν a : ℝ} {ωBase lam lam' : Fin 3 → ℝ}
    (hK : IsUnit (eulerDualMatrix I a lam).det) :
    eulerDualMatrix I a lam *ᵥ eulerDtP I ν a ωBase lam lam' =
      fun j ↦ a * ωBase j + I j * lam' j - ν * I j * lam j := by
  rw [eulerDtP_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec]

/-- Perturbation-from-base-state decomposition of `eulerDtP` when $\det \mathbb{K} \neq 0$:
$\hat{\omega} = \tilde{\omega} + \mathbb{K}^{-1}(I\dot{\lambda} - \nu I\lambda -
\mathbb{K}(I, 0, \lambda)\tilde{\omega})$. -/
theorem eulerDtP_eq_add_inv_mulVec {I : Fin 3 → ℝ} {ν a : ℝ} {ωBase lam lam' : Fin 3 → ℝ}
    (hK : IsUnit (eulerDualMatrix I a lam).det) :
    eulerDtP I ν a ωBase lam lam' =
      ωBase + (eulerDualMatrix I a lam)⁻¹ *ᵥ
        (fun j ↦ I j * lam' j - ν * I j * lam j - (eulerDualMatrix I 0 lam *ᵥ ωBase) j) := by
  have hsplit : (fun j ↦ a * ωBase j + I j * lam' j - ν * I j * lam j) =
      eulerDualMatrix I a lam *ᵥ ωBase +
        fun j ↦ I j * lam' j - ν * I j * lam j - (eulerDualMatrix I 0 lam *ᵥ ωBase) j := by
    rw [eulerDualMatrix_eq_smul_one_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eulerDtP_def, hsplit, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]

/-- Agreement of `eulerDtP` with `paperEulerDtP` when the base state vanishes
($\tilde{\omega} = 0$). -/
@[simp]
theorem eulerDtP_zero_base_eq_paperEulerDtP (I : Fin 3 → ℝ) (ν a : ℝ) (lam lam' : Fin 3 → ℝ) :
    eulerDtP I ν a 0 lam lam' = paperEulerDtP I ν a 0 lam lam' := by
  simp [eulerDtP_def, paperEulerDtP_def]

/-- Agreement of `eulerDtP` with `paperEulerDtP` at zero dual multiplier ($\lambda = 0$) whenever
$a \neq 0$. -/
theorem eulerDtP_zero_lam_eq_paperEulerDtP {I : Fin 3 → ℝ} {ν a : ℝ} (ha : a ≠ 0)
    (ωBase lam' : Fin 3 → ℝ) :
    eulerDtP I ν a ωBase 0 lam' = paperEulerDtP I ν a ωBase 0 lam' := by
  have hK : IsUnit (eulerDualMatrix I a 0).det := by
    rw [det_eulerDualMatrix_zero]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 3 ha)
  rw [eulerDtP_eq_add_inv_mulVec hK, paperEulerDtP_def, eulerDualMatrix_zero I 0, zero_smul,
    Matrix.zero_mulVec]
  simp

/-- At zero dual state $\lambda = 0, \dot{\lambda} = 0$ with $a \neq 0$, the DtP mapping recovers
the base state identically: $\hat{\omega}(I, \nu, a, \tilde{\omega}, 0, 0) = \tilde{\omega}$. -/
@[simp]
theorem eulerDtP_zero_zero {I : Fin 3 → ℝ} {ν a : ℝ} (ha : a ≠ 0) (ωBase : Fin 3 → ℝ) :
    eulerDtP I ν a ωBase 0 0 = ωBase := by
  rw [eulerDtP_zero_lam_eq_paperEulerDtP ha, paperEulerDtP_def]
  have h0 : (fun j : Fin 3 ↦ I j * (0 : Fin 3 → ℝ) j - ν * I j * (0 : Fin 3 → ℝ) j) = 0 := by
    ext j; simp
  rw [h0, Matrix.mulVec_zero, add_zero]

/-- Exact quadratic Taylor completion of `eulerPreDualIntegrand` around $\hat{\omega} =
\mathrm{eulerDtP}$ whenever $\det \mathbb{K}(I, a, \lambda) \neq 0$:
$\widehat{\mathcal{L}}(v, \lambda, \dot{\lambda}) -
\widehat{\mathcal{L}}(\hat{\omega}, \lambda, \dot{\lambda}) =
\frac{1}{2}(v - \hat{\omega})^\top \mathbb{K}(I, a, \lambda)(v - \hat{\omega})$. -/
theorem eulerPreDualIntegrand_sub_at_eulerDtP {I : Fin 3 → ℝ} {ν a : ℝ}
    {ωBase v lam lam' : Fin 3 → ℝ} (hK : IsUnit (eulerDualMatrix I a lam).det) :
    eulerPreDualIntegrand I ν a ωBase v lam lam' -
        eulerPreDualIntegrand I ν a ωBase (eulerDtP I ν a ωBase lam lam') lam lam' =
      (1 / 2 : ℝ) * ((v - eulerDtP I ν a ωBase lam lam') ⬝ᵥ
        (eulerDualMatrix I a lam *ᵥ (v - eulerDtP I ν a ωBase lam lam'))) := by
  let w := eulerDtP I ν a ωBase lam lam'
  let K := eulerDualMatrix I a lam
  have hKw : K *ᵥ w = fun j ↦ a * ωBase j + I j * lam' j - ν * I j * lam j :=
    eulerDualMatrix_mulVec_eulerDtP hK
  have hlin_v : (∑ i : Fin 3, (a * ωBase i + I i * lam' i - ν * I i * lam i) * v i) =
      (K *ᵥ w) ⬝ᵥ v := by
    change _ = (fun j ↦ (K *ᵥ w) j) ⬝ᵥ v
    rw [hKw, dotProduct]
  have hlin_w : (∑ i : Fin 3, (a * ωBase i + I i * lam' i - ν * I i * lam i) * w i) =
      (K *ᵥ w) ⬝ᵥ w := by
    change _ = (fun j ↦ (K *ᵥ w) j) ⬝ᵥ w
    rw [hKw, dotProduct]
  have hsym : w ⬝ᵥ (K *ᵥ v) = (K *ᵥ w) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Kᵀ = K from transpose_eulerDualMatrix I a lam, dotProduct_comm]
  rw [eulerPreDualIntegrand_quadratic_form I ν a ωBase v lam lam',
    eulerPreDualIntegrand_quadratic_form I ν a ωBase w lam lam']
  change (1 / 2 : ℝ) * (v ⬝ᵥ (K *ᵥ v)) -
        (∑ i : Fin 3, (a * ωBase i + I i * lam' i - ν * I i * lam i) * v i) +
        (1 / 2 : ℝ) * a * (∑ i : Fin 3, ωBase i ^ 2) -
      ((1 / 2 : ℝ) * (w ⬝ᵥ (K *ᵥ w)) -
        (∑ i : Fin 3, (a * ωBase i + I i * lam' i - ν * I i * lam i) * w i) +
        (1 / 2 : ℝ) * a * (∑ i : Fin 3, ωBase i ^ 2)) =
    (1 / 2 : ℝ) * ((v - w) ⬝ᵥ (K *ᵥ (v - w)))
  rw [hlin_v, hlin_w, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym,
    dotProduct_comm w (K *ᵥ w), dotProduct_comm v (K *ᵥ w)]
  ring

/-- Fréchet derivative of `v ↦ eulerPreDualIntegrand I ν a ωBase v lam lam'` with respect to the
primal vector `v`:
$D_\omega \widehat{\mathcal{L}}(v)(\delta v) = (\mathbb{K}v - (a\tilde{\omega} + I\dot{\lambda} -
\nu I\lambda)) \cdot \delta v$. -/
theorem hasFDerivAt_eulerPreDualIntegrand_omega (I : Fin 3 → ℝ) (ν a : ℝ)
    (ωBase v lam lam' : Fin 3 → ℝ) :
    HasFDerivAt (fun u : Fin 3 → ℝ ↦ eulerPreDualIntegrand I ν a ωBase u lam lam')
      (∑ i : Fin 3,
        ((eulerDualMatrix I a lam *ᵥ v) i -
          (a * ωBase i + I i * lam' i - ν * I i * lam i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) v := by
  let b : Fin 3 → ℝ := fun i ↦ a * ωBase i + I i * lam' i - ν * I i * lam i
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin 3, ((eulerDualMatrix I a lam *ᵥ v) i - b i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hquad : ∀ u : Fin 3 → ℝ,
      eulerPreDualIntegrand I ν a ωBase u lam lam' -
        eulerPreDualIntegrand I ν a ωBase v lam lam' - L (u - v) =
      (1 / 2 : ℝ) * ((u - v) ⬝ᵥ (eulerDualMatrix I a lam *ᵥ (u - v))) := fun u ↦ by
    rw [eulerPreDualIntegrand_quadratic_form I ν a ωBase u lam lam',
      eulerPreDualIntegrand_quadratic_form I ν a ωBase v lam lam']
    have hL : L (u - v) = ∑ i : Fin 3, ((eulerDualMatrix I a lam *ᵥ v) i - b i) * (u i - v i) := by
      simp [L]
    rw [hL]
    simp only [b, Pi.sub_apply, Fin.sum_univ_three, dotProduct, Matrix.mulVec,
      eulerDualMatrix_apply]
    ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |eulerDualMatrix I a lam i j|
  have hbound : ∀ h : Fin 3 → ℝ,
      ‖eulerPreDualIntegrand I ν a ωBase (v + h) lam lam' -
        eulerPreDualIntegrand I ν a ωBase v lam lam' - L h‖ ≤
      ((1 / 2 : ℝ) * C) * ‖h‖ ^ 2 := fun h ↦ by
    have hq := hquad (v + h)
    rw [add_sub_cancel_left] at hq
    rw [hq, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
    gcongr
    rw [dotProduct]
    calc |∑ i : Fin 3, h i * (eulerDualMatrix I a lam *ᵥ h) i|
        ≤ ∑ i : Fin 3, |h i * (eulerDualMatrix I a lam *ᵥ h) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 3, |h i| * |∑ j : Fin 3, eulerDualMatrix I a lam i j * h j| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin 3, ‖h‖ * ∑ j : Fin 3, |eulerDualMatrix I a lam i j| * ‖h‖ := by
          gcongr with i
          · exact norm_le_pi_norm h i
          · calc |∑ j : Fin 3, eulerDualMatrix I a lam i j * h j|
                ≤ ∑ j : Fin 3, |eulerDualMatrix I a lam i j * h j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin 3, |eulerDualMatrix I a lam i j| * ‖h‖ := by
                  gcongr with j
                  rw [abs_mul]
                  gcongr
                  exact norm_le_pi_norm h j
      _ = C * ‖h‖ ^ 2 := by
          simp only [C, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hC_nn : 0 ≤ (1 / 2 : ℝ) * C := by
    dsimp only [C]
    positivity
  refine Metric.eventually_nhds_iff.mpr ⟨ε / ((1 / 2 : ℝ) * C + 1),
    div_pos hε (by linarith), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  calc ‖eulerPreDualIntegrand I ν a ωBase (v + h) lam lam' -
          eulerPreDualIntegrand I ν a ωBase v lam lam' - L h‖
      ≤ ((1 / 2 : ℝ) * C) * ‖h‖ ^ 2 := hbound h
    _ ≤ (((1 / 2 : ℝ) * C + 1) * ‖h‖) * ‖h‖ := by
        have hle : ((1 / 2 : ℝ) * C) * ‖h‖ ≤ ((1 / 2 : ℝ) * C + 1) * ‖h‖ := by
          nlinarith [norm_nonneg h]
        nlinarith [norm_nonneg h]
    _ ≤ ε * ‖h‖ := by
        gcongr
        exact ((lt_div_iff₀' (by linarith)).mp hh).le

/-- Whenever $\det \mathbb{K}(I, a, \lambda) \neq 0$, a primal state `v` is a critical point of
`u ↦ eulerPreDualIntegrand I ν a ωBase u lam lam'` if and only if
`v = eulerDtP I ν a ωBase lam lam'`. -/
theorem fderiv_eulerPreDualIntegrand_eq_zero_iff {I : Fin 3 → ℝ} {ν a : ℝ}
    {ωBase v lam lam' : Fin 3 → ℝ} (hK : IsUnit (eulerDualMatrix I a lam).det) :
    fderiv ℝ (fun u : Fin 3 → ℝ ↦ eulerPreDualIntegrand I ν a ωBase u lam lam') v = 0 ↔
      v = eulerDtP I ν a ωBase lam lam' := by
  rw [(hasFDerivAt_eulerPreDualIntegrand_omega I ν a ωBase v lam lam').fderiv]
  constructor
  · intro h0
    have hKv : eulerDualMatrix I a lam *ᵥ v =
        fun i ↦ a * ωBase i + I i * lam' i - ν * I i * lam i := by
      ext j
      have hj := ContinuousLinearMap.ext_iff.mp h0 (Pi.single j 1)
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hj
      linarith
    calc v = (eulerDualMatrix I a lam)⁻¹ *ᵥ (eulerDualMatrix I a lam *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]
      _ = eulerDtP I ν a ωBase lam lam' := by rw [hKv, eulerDtP_def]
  · rintro rfl
    ext u
    rw [eulerDualMatrix_mulVec_eulerDtP hK]
    simp

/-- Unique pointwise stationarity of `eulerPreDualIntegrand` at `eulerDtP` whenever
$\det \mathbb{K}(I, a, \lambda) \neq 0$. -/
theorem existsUnique_critical_eulerPreDualIntegrand {I : Fin 3 → ℝ} {ν a : ℝ}
    {ωBase lam lam' : Fin 3 → ℝ} (hK : IsUnit (eulerDualMatrix I a lam).det) :
    ∃! v : Fin 3 → ℝ,
      fderiv ℝ (fun u : Fin 3 → ℝ ↦ eulerPreDualIntegrand I ν a ωBase u lam lam') v = 0 :=
  ⟨eulerDtP I ν a ωBase lam lam',
    (fderiv_eulerPreDualIntegrand_eq_zero_iff hK).mpr rfl,
    fun _ hv ↦ (fderiv_eulerPreDualIntegrand_eq_zero_iff hK).mp hv⟩

private lemma continuous_eulerDualMatrix (I : Fin 3 → ℝ) (a : ℝ) :
    Continuous (eulerDualMatrix I a) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [eulerDualMatrix_apply] <;> fun_prop

private lemma continuousAt_inv_eulerDualMatrix {I : Fin 3 → ℝ} {a : ℝ} {lam : Fin 3 → ℝ}
    (hK : IsUnit (eulerDualMatrix I a lam).det) :
    ContinuousAt (fun μ ↦ (eulerDualMatrix I a μ)⁻¹) lam := by
  have hinv : ContinuousAt Ring.inverse (eulerDualMatrix I a lam).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hK.ne_zero
  exact (continuousAt_matrix_inv _ hinv).comp (continuous_eulerDualMatrix I a).continuousAt

private lemma hasDerivAt_mulVec_of_eq_zero {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {g : ℝ → Fin 3 → ℝ} {g' : Fin 3 → ℝ} {s₀ : ℝ}
    (hM : ContinuousAt M s₀) (hg0 : g s₀ = 0) (hg : HasDerivAt g g' s₀) :
    HasDerivAt (fun s ↦ M s *ᵥ g s) (M s₀ *ᵥ g') s₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : slope (fun s ↦ M s *ᵥ g s) s₀ = fun s ↦ M s *ᵥ slope g s₀ s := by
    ext s i
    simp only [slope_def_module, hg0, Matrix.mulVec_zero, sub_zero, Matrix.mulVec_smul]
  rw [hslope]
  have hcont : Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hcont.continuousAt.tendsto.comp
    ((hM.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hg.tendsto_slope)

private lemma eulerDualMatrix_sub_eq (I : Fin 3 → ℝ) (a : ℝ) (μ₁ μ₂ : Fin 3 → ℝ) :
    eulerDualMatrix I a μ₁ - eulerDualMatrix I a μ₂ = eulerDualMatrix I 0 (μ₁ - μ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eulerDualMatrix_apply] <;> ring

private lemma rhs_sub_eulerDualMatrix_mulVec_eq_sum (I : Fin 3 → ℝ) (ν : ℝ)
    (ω dlam dlam' : Fin 3 → ℝ) :
    (fun j ↦ I j * dlam' j - ν * I j * dlam j) - eulerDualMatrix I 0 dlam *ᵥ ω =
      ∑ k : Fin 3, dlam k • eulerDerivVecF I ν ω k +
        ∑ k : Fin 3, dlam' k • eulerDerivVecG I k := by
  ext j
  fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct, eulerDualMatrix_apply,
      eulerDerivVecF_zero, eulerDerivVecF_one, eulerDerivVecF_two, eulerDerivVecG_def] <;>
    ring

/-- Directional variation of `eulerDtP` at primal value `ω` and dual multiplier `lam` along
perturbations `(dlam, dlam')` of $(\lambda, \dot{\lambda})$:
$\delta\hat{\omega} = \mathbb{K}(I, a, \lambda)^{-1}\bigl(\sum_k \delta\lambda_k
\mathbf{f}_k(I, \nu, \omega) + \sum_k \delta\dot{\lambda}_k \mathbf{g}_k(I)\bigr)$. -/
def eulerDtPVar (I : Fin 3 → ℝ) (ν a : ℝ) (ω lam dlam dlam' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (eulerDualMatrix I a lam)⁻¹ *ᵥ
    (∑ k : Fin 3, dlam k • eulerDerivVecF I ν ω k +
      ∑ k : Fin 3, dlam' k • eulerDerivVecG I k)

/-- Definitional expansion of `eulerDtPVar`. -/
theorem eulerDtPVar_def (I : Fin 3 → ℝ) (ν a : ℝ) (ω lam dlam dlam' : Fin 3 → ℝ) :
    eulerDtPVar I ν a ω lam dlam dlam' =
      (eulerDualMatrix I a lam)⁻¹ *ᵥ
        (∑ k : Fin 3, dlam k • eulerDerivVecF I ν ω k +
          ∑ k : Fin 3, dlam' k • eulerDerivVecG I k) := by rfl

/-- Coordinate evaluation of `eulerDtPVar`. -/
@[simp, grind =]
theorem eulerDtPVar_apply (I : Fin 3 → ℝ) (ν a : ℝ) (ω lam dlam dlam' : Fin 3 → ℝ) (i : Fin 3) :
    eulerDtPVar I ν a ω lam dlam dlam' i =
      ((eulerDualMatrix I a lam)⁻¹ *ᵥ
        (∑ k : Fin 3, dlam k • eulerDerivVecF I ν ω k +
          ∑ k : Fin 3, dlam' k • eulerDerivVecG I k)) i := by rfl

/-- Joint directional derivative of `eulerDtP` along differentiable curves `γ` and `γ'` at `s₀`
whenever $\det \mathbb{K}(I, a, \gamma(s_0)) \neq 0$. -/
theorem hasDerivAt_eulerDtP_joint {I : Fin 3 → ℝ} {ν a : ℝ} {ωBase : Fin 3 → ℝ}
    {γ γ' : ℝ → Fin 3 → ℝ} {dlam dlam' : Fin 3 → ℝ} {s₀ : ℝ}
    (hγ : HasDerivAt γ dlam s₀) (hγ' : HasDerivAt γ' dlam' s₀)
    (hK : IsUnit (eulerDualMatrix I a (γ s₀)).det) :
    HasDerivAt (fun s ↦ eulerDtP I ν a ωBase (γ s) (γ' s))
      (eulerDtPVar I ν a (eulerDtP I ν a ωBase (γ s₀) (γ' s₀)) (γ s₀) dlam dlam') s₀ := by
  let w₀ : Fin 3 → ℝ := eulerDtP I ν a ωBase (γ s₀) (γ' s₀)
  let g : ℝ → Fin 3 → ℝ := fun s ↦
    ∑ k : Fin 3, (γ s k - γ s₀ k) • eulerDerivVecF I ν w₀ k +
      ∑ k : Fin 3, (γ' s k - γ' s₀ k) • eulerDerivVecG I k
  have hg0 : g s₀ = 0 := by simp [g]
  have hγc := hasDerivAt_pi.mp hγ
  have hγ'c := hasDerivAt_pi.mp hγ'
  have hg_deriv : HasDerivAt g
      (∑ k : Fin 3, dlam k • eulerDerivVecF I ν w₀ k +
        ∑ k : Fin 3, dlam' k • eulerDerivVecG I k) s₀ :=
    (HasDerivAt.fun_sum fun k _ ↦
      ((hγc k).sub_const (γ s₀ k)).smul_const (eulerDerivVecF I ν w₀ k)).add
      (HasDerivAt.fun_sum fun k _ ↦
        ((hγ'c k).sub_const (γ' s₀ k)).smul_const (eulerDerivVecG I k))
  have hdet_cont : ContinuousAt (fun s ↦ (eulerDualMatrix I a (γ s)).det) s₀ :=
    ((continuous_eulerDualMatrix I a).matrix_det).continuousAt.comp hγ.continuousAt
  have hU_ev : ∀ᶠ s in nhds s₀, IsUnit (eulerDualMatrix I a (γ s)).det :=
    (hdet_cont.eventually_ne hK.ne_zero).mono fun _ hs ↦ isUnit_iff_ne_zero.mpr hs
  have heq_ev : (fun s ↦ eulerDtP I ν a ωBase (γ s) (γ' s)) =ᶠ[nhds s₀]
      fun s ↦ w₀ + (eulerDualMatrix I a (γ s))⁻¹ *ᵥ g s := by
    refine hU_ev.mono fun s hUs ↦ ?_
    have hKw₀ := eulerDualMatrix_mulVec_eulerDtP (ν := ν) (ωBase := ωBase) (lam' := γ' s₀) hK
    have hKws := eulerDualMatrix_mulVec_eulerDtP (ν := ν) (ωBase := ωBase) (lam' := γ' s) hUs
    have hdiff : eulerDualMatrix I a (γ s) *ᵥ (eulerDtP I ν a ωBase (γ s) (γ' s) - w₀) = g s := by
      have h1 : eulerDualMatrix I a (γ s) *ᵥ (eulerDtP I ν a ωBase (γ s) (γ' s) - w₀) =
          (eulerDualMatrix I a (γ s) *ᵥ eulerDtP I ν a ωBase (γ s) (γ' s) -
            eulerDualMatrix I a (γ s₀) *ᵥ w₀) -
          (eulerDualMatrix I a (γ s) - eulerDualMatrix I a (γ s₀)) *ᵥ w₀ := by
        rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
        abel
      rw [h1, hKws, hKw₀, eulerDualMatrix_sub_eq]
      have hsub : (fun j ↦ a * ωBase j + I j * γ' s j - ν * I j * γ s j) -
          (fun j ↦ a * ωBase j + I j * γ' s₀ j - ν * I j * γ s₀ j) =
          fun j ↦ I j * (γ' s - γ' s₀) j - ν * I j * (γ s - γ s₀) j := by
        ext j; simp only [Pi.sub_apply]; ring
      rw [hsub, rhs_sub_eulerDualMatrix_mulVec_eq_sum]
      rfl
    have hinv_diff : eulerDtP I ν a ωBase (γ s) (γ' s) - w₀ =
        (eulerDualMatrix I a (γ s))⁻¹ *ᵥ g s := by
      rw [← hdiff, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUs, Matrix.one_mulVec]
    exact eq_add_of_sub_eq' hinv_diff
  have hKinv_cont : ContinuousAt (fun s ↦ (eulerDualMatrix I a (γ s))⁻¹) s₀ :=
    (continuousAt_inv_eulerDualMatrix hK).comp hγ.continuousAt
  have hmul_deriv := hasDerivAt_mulVec_of_eq_zero hKinv_cont hg0 hg_deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq_ev
  exact ((hasDerivAt_const s₀ w₀).add hmul_deriv).congr_deriv (by rw [zero_add, eulerDtPVar_def])

/-- Partial derivative of `eulerDtP` with respect to the $k$-th dual multiplier coordinate
$\lambda_k$ whenever $\det \mathbb{K}(I, a, \lambda) \neq 0$:
$\partial_{\lambda_k} \hat{\omega} = \mathbb{K}(I, a, \lambda)^{-1}\mathbf{f}_k(I, \nu,
\hat{\omega})$. -/
theorem hasDerivAt_eulerDtP_lam_single {I : Fin 3 → ℝ} {ν a : ℝ} {ωBase lam lam' : Fin 3 → ℝ}
    (hK : IsUnit (eulerDualMatrix I a lam).det) (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ eulerDtP I ν a ωBase (lam + s • Pi.single k 1) lam')
      ((eulerDualMatrix I a lam)⁻¹ *ᵥ
        eulerDerivVecF I ν (eulerDtP I ν a ωBase lam lam') k) 0 := by
  let ek : Fin 3 → ℝ := Pi.single k 1
  have hγ : HasDerivAt (fun s : ℝ ↦ lam + s • ek) ek 0 := by
    refine (hasDerivAt_pi.mpr fun j ↦ ?_)
    exact ((hasDerivAt_const (0 : ℝ) (lam j)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (ek j))).congr_deriv (by simp)
  have hγ' : HasDerivAt (fun _ : ℝ ↦ lam') 0 0 := hasDerivAt_const (0 : ℝ) lam'
  have hK0 : IsUnit (eulerDualMatrix I a (lam + (0 : ℝ) • ek)).det := by simpa [ek] using hK
  have hjoint := hasDerivAt_eulerDtP_joint (ν := ν) (ωBase := ωBase) hγ hγ' hK0
  refine hjoint.congr_deriv ?_
  simp [ek, eulerDtPVar_def, Pi.single_apply]

/-- Partial derivative of `eulerDtP` with respect to the $k$-th dual time-derivative coordinate
$\dot{\lambda}_k$:
$\partial_{\dot{\lambda}_k} \hat{\omega} = \mathbb{K}(I, a, \lambda)^{-1}\mathbf{g}_k(I)$. -/
theorem hasDerivAt_eulerDtP_lamDeriv_single (I : Fin 3 → ℝ) (ν a : ℝ)
    (ωBase lam lam' : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ eulerDtP I ν a ωBase lam (lam' + s • Pi.single k 1))
      ((eulerDualMatrix I a lam)⁻¹ *ᵥ eulerDerivVecG I k) 0 := by
  let ek : Fin 3 → ℝ := Pi.single k 1
  have hlin : (fun s : ℝ ↦ eulerDtP I ν a ωBase lam (lam' + s • ek)) =
      fun s : ℝ ↦ eulerDtP I ν a ωBase lam lam' +
        s • ((eulerDualMatrix I a lam)⁻¹ *ᵥ eulerDerivVecG I k) := by
    ext s i
    have hrhs : (fun j : Fin 3 ↦ a * ωBase j + I j * (lam' + s • ek) j - ν * I j * lam j) =
        (fun j : Fin 3 ↦ a * ωBase j + I j * lam' j - ν * I j * lam j) +
          s • eulerDerivVecG I k := by
      ext j
      simp only [ek, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eulerDerivVecG_def, Pi.single_apply]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    rw [eulerDtP_def, hrhs, Matrix.mulVec_add, Matrix.mulVec_smul, ← eulerDtP_def]
  change HasDerivAt (fun s : ℝ ↦ eulerDtP I ν a ωBase lam (lam' + s • ek)) _ 0
  rw [hlin]
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  exact ((hasDerivAt_const (0 : ℝ) (eulerDtP I ν a ωBase lam lam' i)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const
      (((eulerDualMatrix I a lam)⁻¹ *ᵥ eulerDerivVecG I k) i))).congr_deriv (by simp)

private lemma continuous_deriv_of_contDiff_one {f : ℝ → Fin 3 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by
  rw [continuous_pi_iff]
  intro i
  have hproj : ContDiff ℝ 1 (fun t ↦ f t i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hf
  have heq : (fun t ↦ deriv f t i) = deriv (fun t ↦ f t i) := by
    ext t
    exact ((hasDerivAt_pi.mp ((hf.differentiable one_ne_zero t).hasDerivAt)) i).deriv.symm
  rw [heq]
  exact hproj.continuous_deriv le_rfl

private lemma hasDerivAt_eulerPreDualIntegrand_affine (I : Fin 3 → ℝ) (ν a : ℝ)
    (ωB w₀ μ₀ μ₀' δμ δμ' : Fin 3 → ℝ) (ε₀ : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ eulerPreDualIntegrand I ν a ωB w₀ (μ₀ + ε • δμ) (μ₀' + ε • δμ'))
      (∑ i : Fin 3,
        (-I i * w₀ i * δμ' i + δμ i * eulerCoeff I i * (w₀ (i + 1) * w₀ (i + 2)) +
          ν * I i * δμ i * w₀ i)) ε₀ := by
  let R₀ : ℝ := ∑ i : Fin 3,
    (-I i * w₀ i * δμ' i + δμ i * eulerCoeff I i * (w₀ (i + 1) * w₀ (i + 2)) +
      ν * I i * δμ i * w₀ i)
  have haff : (fun ε : ℝ ↦ eulerPreDualIntegrand I ν a ωB w₀ (μ₀ + ε • δμ) (μ₀' + ε • δμ')) =
      fun ε : ℝ ↦ eulerPreDualIntegrand I ν a ωB w₀ μ₀ μ₀' + ε * R₀ := by
    ext ε
    simp only [R₀, eulerPreDualIntegrand_def, eulerAuxPotential_def, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [haff]
  exact ((hasDerivAt_const ε₀ (eulerPreDualIntegrand I ν a ωB w₀ μ₀ μ₀')).add
    ((hasDerivAt_id ε₀).mul_const R₀)).congr_deriv (by ring)

private lemma hasDerivAt_half_dotProduct_of_eq_zero {u v : ℝ → Fin 3 → ℝ}
    {u' v' : Fin 3 → ℝ} {ε₀ : ℝ} (hu0 : u ε₀ = 0) (hv0 : v ε₀ = 0)
    (hu : HasDerivAt u u' ε₀) (hv : HasDerivAt v v' ε₀) :
    HasDerivAt (fun ε ↦ (1 / 2 : ℝ) * (u ε ⬝ᵥ v ε)) 0 ε₀ := by
  have huc := hasDerivAt_pi.mp hu
  have hvc := hasDerivAt_pi.mp hv
  have hsum : HasDerivAt (fun ε ↦ ∑ i : Fin 3, u ε i * v ε i) 0 ε₀ := by
    refine (HasDerivAt.fun_sum fun i _ ↦ (huc i).mul (hvc i)).congr_deriv ?_
    rw [Finset.sum_eq_zero]
    intro i _
    rw [hu0, hv0]
    simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
  exact (hsum.const_mul (1 / 2 : ℝ)).congr_deriv (mul_zero _)

private lemma hasDerivAt_eulerPreDualIntegrand_comp_eulerDtP {I : Fin 3 → ℝ} {ν a : ℝ}
    {ωB μ₀ μ₀' δμ δμ' : Fin 3 → ℝ} {ε₀ : ℝ}
    (hK : IsUnit (eulerDualMatrix I a (μ₀ + ε₀ • δμ)).det) :
    HasDerivAt
      (fun ε ↦ eulerPreDualIntegrand I ν a ωB
        (eulerDtP I ν a ωB (μ₀ + ε • δμ) (μ₀' + ε • δμ'))
        (μ₀ + ε • δμ) (μ₀' + ε • δμ'))
      (∑ i : Fin 3,
        (-I i * eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ') i * δμ' i +
          δμ i * eulerCoeff I i *
            (eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ') (i + 1) *
              eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ') (i + 2)) +
          ν * I i * δμ i *
            eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ') i)) ε₀ := by
  have hμ : HasDerivAt (fun ε ↦ μ₀ + ε • δμ) δμ ε₀ := hasDerivAt_pi.mpr fun j ↦
    ((hasDerivAt_const ε₀ (μ₀ j)).add ((hasDerivAt_id ε₀).mul_const (δμ j))).congr_deriv (by simp)
  have hμ' : HasDerivAt (fun ε ↦ μ₀' + ε • δμ') δμ' ε₀ := hasDerivAt_pi.mpr fun j ↦
    ((hasDerivAt_const ε₀ (μ₀' j)).add ((hasDerivAt_id ε₀).mul_const (δμ' j))).congr_deriv (by simp)
  have hw := hasDerivAt_eulerDtP_joint (ν := ν) (ωBase := ωB) hμ hμ' hK
  have hdet_cont : ContinuousAt (fun ε ↦ (eulerDualMatrix I a (μ₀ + ε • δμ)).det) ε₀ :=
    ((continuous_eulerDualMatrix I a).matrix_det).continuousAt.comp hμ.continuousAt
  have hU_ev : ∀ᶠ ε in nhds ε₀, IsUnit (eulerDualMatrix I a (μ₀ + ε • δμ)).det :=
    (hdet_cont.eventually_ne hK.ne_zero).mono fun _ hε ↦ isUnit_iff_ne_zero.mpr hε
  have hterm1 := hasDerivAt_eulerPreDualIntegrand_affine I ν a ωB
    (eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ')) μ₀ μ₀' δμ δμ' ε₀
  have hu0 : (fun ε ↦ eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ') -
      eulerDtP I ν a ωB (μ₀ + ε • δμ) (μ₀' + ε • δμ')) ε₀ = 0 := sub_self _
  have hu := ((hasDerivAt_const ε₀
    (eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ'))).fun_sub hw).congr_deriv (zero_sub _)
  have hv0 : (fun ε ↦ eulerDualMatrix I a (μ₀ + ε • δμ) *ᵥ
      (eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ') -
        eulerDtP I ν a ωB (μ₀ + ε • δμ) (μ₀' + ε • δμ'))) ε₀ = 0 := by
    dsimp only; rw [sub_self, mulVec_zero]
  have hv := hasDerivAt_mulVec_of_eq_zero
    ((continuous_eulerDualMatrix I a).continuousAt.comp hμ.continuousAt) hu0 hu
  have hterm2 := hasDerivAt_half_dotProduct_of_eq_zero hu0 hv0 hu hv
  refine HasDerivAt.congr_of_eventuallyEq ((hterm1.fun_sub hterm2).congr_deriv (sub_zero _)) ?_
  refine hU_ev.mono fun ε hUε ↦ ?_
  have hsub := eulerPreDualIntegrand_sub_at_eulerDtP
    (ν := ν) (ωBase := ωB)
    (v := eulerDtP I ν a ωB (μ₀ + ε₀ • δμ) (μ₀' + ε₀ • δμ'))
    (lam' := μ₀' + ε • δμ') hUε
  have hrearr : ∀ {x y z : ℝ}, x - y = z → y = x - z := fun h ↦ by linarith
  exact hrearr hsub

private lemma exists_radius_of_continuous_isUnit {f : ℝ × ℝ → ℝ} (hf : Continuous f) (T : ℝ)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (f (0, t))) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε ∈ Icc (-r) r, ∀ t ∈ uIcc 0 T, IsUnit (f (ε, t)) := by
  let U_det : Set (ℝ × ℝ) := {p : ℝ × ℝ | f p ≠ 0}
  have hU_open : IsOpen U_det := IsOpen.preimage (f := f) hf (isOpen_ne (x := (0 : ℝ)))
  have h0_sub : ({0} : Set ℝ) ×ˢ uIcc 0 T ⊆ U_det := by
    rintro ⟨ε, t⟩ ⟨hε, ht⟩
    dsimp only at hε ht
    rw [mem_singleton_iff.mp hε]
    exact (hK t ht).ne_zero
  obtain ⟨u, v, hu_open, _, h0u, htv, hu_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hU_open h0_sub
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hu_open 0 (h0u (mem_singleton 0))
  refine ⟨δ / 2, half_pos hδ_pos, fun ε hε t ht ↦ isUnit_iff_ne_zero.mpr (hu_sub ⟨?_, htv ht⟩)⟩
  refine hball ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hε.1], by linarith [hε.2]⟩

private lemma exists_radius_isUnit_eulerDualMatrix {I : Fin 3 → ℝ} {a T : ℝ}
    {lam δlam : ℝ → Fin 3 → ℝ} (hlam : Continuous lam) (hδlam : Continuous δlam)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε ∈ Icc (-r) r, ∀ t ∈ uIcc 0 T,
      IsUnit (eulerDualMatrix I a (lam t + ε • δlam t)).det := by
  have hc : ∀ i : Fin 3, Continuous fun p : ℝ × ℝ ↦
      (lam p.2 i + p.1 * δlam p.2 i) * eulerCoeff I i := fun i ↦
    ((((continuous_apply i).comp (hlam.comp continuous_snd)).fun_add
      (continuous_fst.fun_mul ((continuous_apply i).comp (hδlam.comp continuous_snd)))).fun_mul
      continuous_const)
  have hdet_cont : Continuous fun p : ℝ × ℝ ↦
      (eulerDualMatrix I a (lam p.2 + p.1 • δlam p.2)).det := by
    have heq : (fun p : ℝ × ℝ ↦ (eulerDualMatrix I a (lam p.2 + p.1 • δlam p.2)).det) =
        fun p : ℝ × ℝ ↦
          a ^ 3 + 2 * ((lam p.2 0 + p.1 * δlam p.2 0) * eulerCoeff I 0) *
              ((lam p.2 1 + p.1 * δlam p.2 1) * eulerCoeff I 1) *
              ((lam p.2 2 + p.1 * δlam p.2 2) * eulerCoeff I 2) -
            a * (((lam p.2 0 + p.1 * δlam p.2 0) * eulerCoeff I 0) ^ 2 +
              ((lam p.2 1 + p.1 * δlam p.2 1) * eulerCoeff I 1) ^ 2 +
              ((lam p.2 2 + p.1 * δlam p.2 2) * eulerCoeff I 2) ^ 2) := by
      ext p
      rw [det_eulerDualMatrix]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (continuous_const.fun_add
      (((continuous_const.fun_mul (hc 0)).fun_mul (hc 1)).fun_mul (hc 2))).fun_sub
      (continuous_const.fun_mul ((((hc 0).pow 2).fun_add ((hc 1).pow 2)).fun_add ((hc 2).pow 2)))
  refine exists_radius_of_continuous_isUnit hdet_cont T fun t ht ↦ ?_
  dsimp only
  rw [zero_smul, add_zero]
  exact hK t ht

private lemma continuousOn_eulerDtP_pert {I : Fin 3 → ℝ} {ν a : ℝ} {K_prod : Set (ℝ × ℝ)}
    {ωBase lam lam' δlam δlam' : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : Continuous lam) (hlam' : Continuous lam')
    (hδlam : Continuous δlam) (hδlam' : Continuous δlam')
    (hunit : ∀ p ∈ K_prod, IsUnit (eulerDualMatrix I a (lam p.2 + p.1 • δlam p.2)).det) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ eulerDtP I ν a (ωBase p.2)
        (lam p.2 + p.1 • δlam p.2) (lam' p.2 + p.1 • δlam' p.2)) K_prod := by
  let μP : ℝ × ℝ → Fin 3 → ℝ := fun p ↦ lam p.2 + p.1 • δlam p.2
  let μP' : ℝ × ℝ → Fin 3 → ℝ := fun p ↦ lam' p.2 + p.1 • δlam' p.2
  have hμP_cont : Continuous μP :=
    continuous_pi fun i ↦ by dsimp only [μP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hμP'_cont : Continuous μP' :=
    continuous_pi fun i ↦ by dsimp only [μP', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hKinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (eulerDualMatrix I a (μP p))⁻¹) K_prod :=
    fun p hp ↦ (ContinuousAt.comp (f := μP)
      (continuousAt_inv_eulerDualMatrix (hunit p hp))
      (hμP_cont.continuousAt (x := p))).continuousWithinAt
  have hrhs_cont : Continuous fun p : ℝ × ℝ ↦
      fun j : Fin 3 ↦ a * ωBase p.2 j + I j * μP' p j - ν * I j * μP p j :=
    continuous_pi fun j ↦ by fun_prop
  have hmv : Continuous fun q : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact Continuous.comp_continuousOn
    (f := fun p : ℝ × ℝ ↦ ((eulerDualMatrix I a (μP p))⁻¹,
      fun j : Fin 3 ↦ a * ωBase p.2 j + I j * μP' p j - ν * I j * μP p j))
    hmv (hKinv_cont.prodMk hrhs_cont.continuousOn)

private lemma continuousOn_eulerDualIntegrands {I : Fin 3 → ℝ} {ν a : ℝ} {K_prod : Set (ℝ × ℝ)}
    {ωBase lam lam' δlam δlam' : ℝ → Fin 3 → ℝ} {w : ℝ → ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : Continuous lam) (hlam' : Continuous lam')
    (hδlam : Continuous δlam) (hδlam' : Continuous δlam')
    (hw : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) K_prod) :
    ContinuousOn (fun p : ℝ × ℝ ↦ eulerPreDualIntegrand I ν a (ωBase p.2) (w p.1 p.2)
        (lam p.2 + p.1 • δlam p.2) (lam' p.2 + p.1 • δlam' p.2)) K_prod ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ∑ i : Fin 3,
        (-I i * w p.1 p.2 i * δlam' p.2 i +
          δlam p.2 i * eulerCoeff I i * (w p.1 p.2 (i + 1) * w p.1 p.2 (i + 2)) +
          ν * I i * δlam p.2 i * w p.1 p.2 i)) K_prod := by
  have hwi : ∀ j : Fin 3, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 j) K_prod := fun j ↦
    Continuous.comp_continuousOn (f := fun p : ℝ × ℝ ↦ w p.1 p.2) (continuous_apply j) hw
  have hμi : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ ↦ (lam p.2 + p.1 • δlam p.2) i) K_prod :=
    fun i ↦ (by dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ (lam p.2 + p.1 • δlam p.2) i).continuousOn
  have hμ'i : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ ↦ (lam' p.2 + p.1 • δlam' p.2) i) K_prod :=
    fun i ↦ (by dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ (lam' p.2 + p.1 • δlam' p.2) i).continuousOn
  refine ⟨?_, ?_⟩
  · have hsum : ContinuousOn (fun p : ℝ × ℝ ↦ ∑ i : Fin 3,
        (-I i * w p.1 p.2 i * (lam' p.2 + p.1 • δlam' p.2) i +
          (lam p.2 + p.1 • δlam p.2) i * eulerCoeff I i *
            (w p.1 p.2 (i + 1) * w p.1 p.2 (i + 2)) +
          ν * I i * (lam p.2 + p.1 • δlam p.2) i * w p.1 p.2 i)) K_prod :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        (((continuousOn_const.fun_mul (hwi i)).fun_mul (hμ'i i)).fun_add
          (((hμi i).fun_mul continuousOn_const).fun_mul
            ((hwi (i + 1)).fun_mul (hwi (i + 2))))).fun_add
          ((continuousOn_const.fun_mul (hμi i)).fun_mul (hwi i))
    have haux : ContinuousOn (fun p : ℝ × ℝ ↦ eulerAuxPotential a (ωBase p.2) (w p.1 p.2))
        K_prod := by
      simp only [eulerAuxPotential_def]
      refine continuousOn_const.fun_mul (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)
      have hωi : ContinuousOn (fun p : ℝ × ℝ ↦ ωBase p.2 i) K_prod :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ωBase p.2 i).continuousOn
      exact ((hwi i).fun_sub hωi).pow 2
    exact hsum.fun_add haux
  · refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hδi : ContinuousOn (fun p : ℝ × ℝ ↦ δlam p.2 i) K_prod :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ δlam p.2 i).continuousOn
    have hδ'i : ContinuousOn (fun p : ℝ × ℝ ↦ δlam' p.2 i) K_prod :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ δlam' p.2 i).continuousOn
    exact (((continuousOn_const.fun_mul (hwi i)).fun_mul hδ'i).fun_add
      ((hδi.fun_mul continuousOn_const).fun_mul
        ((hwi (i + 1)).fun_mul (hwi (i + 2))))).fun_add
      ((continuousOn_const.fun_mul hδi).fun_mul (hwi i))

/-- **Gâteaux first variation of the dual action functional:** for a continuous base state
`ωBase` and $C^1$ curves `lam, δlam : ℝ → Fin 3 → ℝ` satisfying $\det \mathbb{K}(I, a, \lambda(t))
\neq 0$ for all $t \in \mathrm{uIcc}(0, T)$, the directional derivative of `eulerDualFunctional`
at `lam` along `δlam` equals `eulerWeakResidual` evaluated at $\hat{\omega}(t) =
\mathrm{eulerDtP}(I, \nu, a, \tilde{\omega}(t), \lambda(t), \dot{\lambda}(t))$. -/
theorem hasDerivAt_eulerDualFunctional {I : Fin 3 → ℝ} {ν a T : ℝ} {ω₀ : Fin 3 → ℝ}
    {ωBase lam δlam : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam) (hδlam : ContDiff ℝ 1 δlam)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    HasDerivAt
      (fun ε : ℝ ↦ eulerDualFunctional I ν a T ω₀ ωBase (fun t ↦ lam t + ε • δlam t))
      (eulerWeakResidual I ν T ω₀
        (fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) δlam) 0 := by
  have hd_lam : ∀ t : ℝ, HasDerivAt lam (deriv lam t) t := fun t ↦
    (hlam.differentiable one_ne_zero t).hasDerivAt
  have hd_δlam : ∀ t : ℝ, HasDerivAt δlam (deriv δlam t) t := fun t ↦
    (hδlam.differentiable one_ne_zero t).hasDerivAt
  have hd_pert : ∀ (ε t : ℝ),
      deriv (fun r ↦ lam r + ε • δlam r) t = deriv lam t + ε • deriv δlam t := fun ε t ↦
    (hasDerivAt_pi.mpr fun i ↦
      (hasDerivAt_pi.mp (hd_lam t) i).fun_add ((hasDerivAt_pi.mp (hd_δlam t) i).const_mul ε)).deriv
  obtain ⟨r, hr_pos, hs_unit⟩ :=
    exists_radius_isUnit_eulerDualMatrix hlam.continuous hδlam.continuous hK
  let s : Set ℝ := Icc (-r) r
  have hs_nhds : s ∈ nhds (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos
  have h0s : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr hr_pos.le, hr_pos.le⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ → ℝ → Fin 3 → ℝ, ∀ (ε t : ℝ),
      w ε t = eulerDtP I ν a (ωBase t)
        (lam t + ε • δlam t) (deriv lam t + ε • deriv δlam t) := ⟨_, fun _ _ ↦ rfl⟩
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (s ×ˢ uIcc 0 T) := by
    have hweq : (fun p : ℝ × ℝ ↦ w p.1 p.2) = fun p : ℝ × ℝ ↦ eulerDtP I ν a (ωBase p.2)
        (lam p.2 + p.1 • δlam p.2) (deriv lam p.2 + p.1 • deriv δlam p.2) := by
      ext ⟨ε, t⟩ i; rw [hw_def]
    rw [hweq]
    exact continuousOn_eulerDtP_pert hωBase hlam.continuous
      (continuous_deriv_of_contDiff_one hlam) hδlam.continuous
      (continuous_deriv_of_contDiff_one hδlam) fun p hp ↦ hs_unit p.1 hp.1 p.2 hp.2
  let F : ℝ → ℝ → ℝ := fun ε t ↦ eulerPreDualIntegrand I ν a (ωBase t) (w ε t)
    (lam t + ε • δlam t) (deriv lam t + ε • deriv δlam t)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦ ∑ i : Fin 3,
    (-I i * w ε t i * deriv δlam t i +
      δlam t i * eulerCoeff I i * (w ε t (i + 1) * w ε t (i + 2)) +
      ν * I i * δlam t i * w ε t i)
  have hFF' := continuousOn_eulerDualIntegrands (I := I) (ν := ν)
    (a := a) hωBase hlam.continuous (continuous_deriv_of_contDiff_one hlam) hδlam.continuous
    (continuous_deriv_of_contDiff_one hδlam) hw_cont
  have hF_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (s ×ˢ uIcc 0 T) := hFF'.1
  have hF'_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (s ×ˢ uIcc 0 T) := hFF'.2
  have hF_slice : ∀ ε ∈ s, ContinuousOn (F ε) (uIcc 0 T) := fun ε hε ↦
    ContinuousOn.comp (f := fun t : ℝ ↦ (ε, t)) hF_cont_prod
      (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hε, ht⟩
  have hF'_0_cont : ContinuousOn (F' 0) (uIcc 0 T) :=
    ContinuousOn.comp (f := fun t : ℝ ↦ ((0 : ℝ), t)) hF'_cont_prod
      (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨h0s, ht⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hF'_cont_prod
  have hF_meas : ∀ᶠ ε in nhds (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable (F ε) (MeasureTheory.volume.restrict (Ι 0 T)) :=
    (Filter.eventually_of_mem hs_nhds hF_slice).mono fun _ hcont ↦
      hcont.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  have hF0_int : IntervalIntegrable (F 0) MeasureTheory.volume 0 T :=
    (hF_slice 0 h0s).intervalIntegrable
  have hF'0_meas : MeasureTheory.AEStronglyMeasurable (F' 0)
      (MeasureTheory.volume.restrict (Ι 0 T)) :=
    hF'_0_cont.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι 0 T → ∀ ε ∈ s, ‖F' ε t‖ ≤ M :=
    Filter.Eventually.of_forall fun t ht ε hε ↦ hM (ε, t) ⟨hε, uIoc_subset_uIcc ht⟩
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι 0 T → ∀ ε ∈ s,
      HasDerivAt (fun x ↦ F x t) (F' ε t) ε :=
    Filter.Eventually.of_forall fun t ht ε hε ↦ by
      have hFeq : (fun x ↦ F x t) = fun x ↦ eulerPreDualIntegrand I ν a (ωBase t)
          (eulerDtP I ν a (ωBase t) (lam t + x • δlam t) (deriv lam t + x • deriv δlam t))
          (lam t + x • δlam t) (deriv lam t + x • deriv δlam t) := by
        ext x; dsimp only [F]; rw [hw_def]
      rw [hFeq]
      refine (hasDerivAt_eulerPreDualIntegrand_comp_eulerDtP
        (hs_unit ε hε t (uIoc_subset_uIcc ht))).congr_deriv ?_
      dsimp only [F']
      rw [← hw_def ε t]
  have hint_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF0_int hF'0_meas h_bound intervalIntegrable_const h_diff).2
  have hbd_deriv : HasDerivAt
      (fun ε : ℝ ↦ ∑ i : Fin 3, I i * ω₀ i * (lam 0 + ε • δlam 0) i)
      (∑ i : Fin 3, I i * ω₀ i * δlam 0 i) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : (fun ε : ℝ ↦ I i * ω₀ i * (lam 0 + ε • δlam 0) i) =
        fun ε : ℝ ↦ I i * ω₀ i * lam 0 i + ε * (I i * ω₀ i * δlam 0 i) := by
      ext ε; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin]
    exact ((hasDerivAt_const (0 : ℝ) (I i * ω₀ i * lam 0 i)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (I i * ω₀ i * δlam 0 i))).congr_deriv (by ring)
  have hfun_eq : (fun ε : ℝ ↦ eulerDualFunctional I ν a T ω₀ ωBase (fun t ↦ lam t + ε • δlam t)) =
      fun ε : ℝ ↦ (∫ t in (0 : ℝ)..T, F ε t) -
        ∑ i : Fin 3, I i * ω₀ i * (lam 0 + ε • δlam 0) i := by
    ext ε
    rw [eulerDualFunctional_def, eulerPreDualFunctional_def]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [F]
    rw [hw_def, hd_pert]
  have hres_eq : (∫ t in (0 : ℝ)..T, F' 0 t) - ∑ i : Fin 3, I i * ω₀ i * δlam 0 i =
      eulerWeakResidual I ν T ω₀
        (fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) δlam := by
    have hw0 : ∀ t : ℝ, w 0 t = eulerDtP I ν a (ωBase t) (lam t) (deriv lam t) := fun t ↦ by
      rw [hw_def, zero_smul, add_zero, zero_smul, add_zero]
    rw [eulerWeakResidual_def]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [F']
    rw [hw0 t]
  rw [hfun_eq, ← hres_eq]
  exact hint_deriv.fun_sub hbd_deriv

/-- **Consistent base-state zero-dual theorem:** if the base state $\tilde{\omega}$ solves
`IsDampedEulerSolution I ν ωBase` with initial condition $\tilde{\omega}(0) = \omega_0$ and
$a \neq 0$, then the zero dual multiplier $\lambda \equiv 0$ maps via `eulerDtP` to
$\tilde{\omega}$ and satisfies the weak form `eulerWeakResidual = 0` for every $C^1$ test field
$\delta\lambda$ vanishing at $t = T$. -/
theorem zero_dual_solves_weak_of_isDampedEulerSolution {I : Fin 3 → ℝ} {ν a T : ℝ}
    {ω₀ : Fin 3 → ℝ} {ωBase : ℝ → Fin 3 → ℝ} (ha : a ≠ 0)
    (hsol : IsDampedEulerSolution I ν ωBase) (hinit : ωBase 0 = ω₀) :
    (∀ t : ℝ, eulerDtP I ν a (ωBase t) ((0 : ℝ → Fin 3 → ℝ) t)
        (deriv (0 : ℝ → Fin 3 → ℝ) t) = ωBase t) ∧
      ∀ δlam : ℝ → Fin 3 → ℝ, ContDiff ℝ 1 δlam → δlam T = 0 →
        eulerWeakResidual I ν T ω₀
          (fun t ↦ eulerDtP I ν a (ωBase t) ((0 : ℝ → Fin 3 → ℝ) t)
            (deriv (0 : ℝ → Fin 3 → ℝ) t)) δlam = 0 := by
  have h0_deriv : deriv (0 : ℝ → Fin 3 → ℝ) = 0 := by
    ext t i
    have hd0 : HasDerivAt (0 : ℝ → Fin 3 → ℝ) 0 t := hasDerivAt_const t (0 : Fin 3 → ℝ)
    rw [hd0.deriv]
    rfl
  have hDtP0 : ∀ t : ℝ, eulerDtP I ν a (ωBase t) ((0 : ℝ → Fin 3 → ℝ) t)
      (deriv (0 : ℝ → Fin 3 → ℝ) t) = ωBase t := fun t ↦ by
    rw [h0_deriv]
    exact eulerDtP_zero_zero ha (ωBase t)
  refine ⟨hDtP0, fun δlam hδ hδT ↦ ?_⟩
  simp only [hDtP0]
  obtain ⟨ω', hω', heq⟩ := isDampedEulerSolution_iff.mp hsol
  have hω_cont : Continuous ωBase :=
    continuous_iff_continuousAt.mpr fun t ↦ (hω' t).continuousAt
  have hδ' : ∀ t : ℝ, HasDerivAt δlam (deriv δlam t) t := fun t ↦
    (hδ.differentiable one_ne_zero t).hasDerivAt
  let Φ : ℝ → ℝ := fun t ↦ -∑ i : Fin 3, I i * ωBase t i * δlam t i
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (∑ i : Fin 3,
        (-I i * ωBase t i * deriv δlam t i +
          δlam t i * eulerCoeff I i * (ωBase t (i + 1) * ωBase t (i + 2)) +
          ν * I i * δlam t i * ωBase t i)) t := fun t ↦ by
    have hωc := hasDerivAt_pi.mp (hω' t)
    have hδc := hasDerivAt_pi.mp (hδ' t)
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin 3, I i * ωBase s i * δlam s i)
        (∑ i : Fin 3, (I i * ω' t i * δlam t i + I i * ωBase t i * deriv δlam t i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ ((hωc i).const_mul (I i)).mul (hδc i)
    refine hsum.neg.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrArg (fun x ↦ δlam t i * x) (heq t i)
    simp only [mul_zero] at hi
    linarith
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ ∑ i : Fin 3,
        (-I i * ωBase t i * deriv δlam t i +
          δlam t i * eulerCoeff I i * (ωBase t (i + 1) * ωBase t (i + 2)) +
          ν * I i * δlam t i * ωBase t i))
      MeasureTheory.volume 0 T := by
    have hδ_cont := hδ.continuous
    have hδ'_cont := continuous_deriv_of_contDiff_one hδ
    exact Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [eulerWeakResidual_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ_deriv t) hint]
  dsimp only [Φ]
  rw [hδT, hinit]
  simp

/-- **Weak-to-strong primal recovery theorem:** if a $C^1$ angular-velocity curve `ω` on $[0, T]$
($0 < T$, with nonzero moments $I_i \neq 0$) satisfies `eulerWeakResidual I ν T ω₀ ω δlam = 0` for
every smooth compactly supported test field $\delta\lambda \in C_c^\infty(\mathbb{R}, \mathbb{R}^3)$
vanishing at $t = T$, then `ω` satisfies the damped Euler ODE pointwise on $[0, T]$ and the initial
condition $\omega(0) = \omega_0$. -/
theorem primal_recovery_of_eulerWeakResidual_eq_zero {I : Fin 3 → ℝ} {ν T : ℝ} {ω₀ : Fin 3 → ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hT : 0 < T) (hI : ∀ i : Fin 3, I i ≠ 0)
    (hω : ContDiffOn ℝ 1 ω (Icc 0 T))
    (hweak : ∀ δlam : ℝ → Fin 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) δlam →
      HasCompactSupport δlam → δlam T = 0 → eulerWeakResidual I ν T ω₀ ω δlam = 0) :
    (∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      I i * derivWithin ω (Icc 0 T) t i + eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) +
        ν * I i * ω t i = 0) ∧
      ω 0 = ω₀ := by
  have hu := uniqueDiffOn_Icc hT
  have hω_coord : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t ↦ ω t i) (Icc 0 T) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn hω
  have hderiv_coord : ∀ i : Fin 3, ∀ t ∈ Icc 0 T,
      derivWithin (fun s ↦ ω s i) (Icc 0 T) t = derivWithin ω (Icc 0 T) t i := fun i t ht ↦ by
    have hd := (hω.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hdc : HasDerivWithinAt (fun s ↦ ω s i) (derivWithin ω (Icc 0 T) t i) (Icc 0 T) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
        |>.comp_hasDerivWithinAt t hd
    exact hdc.derivWithin (hu t ht)
  let g : Fin 3 → ℝ → ℝ := fun i t ↦
    I i * derivWithin (fun s ↦ ω s i) (Icc 0 T) t +
      eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) + ν * I i * ω t i
  have hg_cont : ∀ i : Fin 3, ContinuousOn (g i) (Icc 0 T) := fun i ↦ by
    dsimp only [g]
    have hd_cont := (hω_coord i).continuousOn_derivWithin hu le_rfl
    exact ((continuousOn_const.mul hd_cont).add
      (continuousOn_const.mul (((hω_coord (i + 1)).continuousOn).mul
        (hω_coord (i + 2)).continuousOn))).add
      (continuousOn_const.mul (hω_coord i).continuousOn)
  have h1D_id : ∀ (i : Fin 3) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → φ T = 0 →
      (∫ t in (0 : ℝ)..T, g i t * φ t) + I i * (ω 0 i - ω₀ i) * φ 0 = 0 := by
    intro i φ hφ hsupp hφT
    let δlam : ℝ → Fin 3 → ℝ := fun t ↦ Pi.single i (φ t)
    have hδ_smooth : ContDiff ℝ (⊤ : ℕ∞) δlam := contDiff_pi.mpr fun j ↦ by
      by_cases hij : j = i
      · subst hij; simpa [δlam] using hφ
      · simpa [δlam, Pi.single_eq_of_ne hij] using contDiff_const
    have hδ_supp : HasCompactSupport δlam :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun t ht ↦
        subset_tsupport φ fun hφ0 ↦ ht (by simp [δlam, hφ0])
    have hδT : δlam T = 0 := by simp [δlam, hφT]
    have hδ_deriv : ∀ t : ℝ, deriv δlam t = Pi.single i (deriv φ t) := fun t ↦
      (hasDerivAt_pi.mpr fun j ↦ by
        by_cases hij : j = i
        · subst hij; simpa [δlam] using (hφ.differentiable (by decide) t).hasDerivAt
        · simpa [δlam, Pi.single_eq_of_ne hij] using hasDerivAt_const t (0 : ℝ)).deriv
    have hw := hweak δlam hδ_smooth hδ_supp hδT
    rw [eulerWeakResidual_def] at hw
    let wInt : ℝ → ℝ := fun t ↦ -I i * ω t i * deriv φ t +
      (eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) + ν * I i * ω t i) * φ t
    have hsum_simp : ∀ t : ℝ, (∑ j : Fin 3,
        (-I j * ω t j * deriv δlam t j +
          δlam t j * eulerCoeff I j * (ω t (j + 1) * ω t (j + 2)) +
          ν * I j * δlam t j * ω t j)) = wInt t := fun t ↦ by
      rw [hδ_deriv t]; simp only [δlam, wInt, Pi.single_apply]
      fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
    have hbd_simp : (∑ j : Fin 3, I j * ω₀ j * δlam 0 j) = I i * ω₀ i * φ 0 := by
      simp only [δlam, Pi.single_apply]; fin_cases i <;> simp
    rw [intervalIntegral.integral_congr (fun t _ ↦ hsum_simp t), hbd_simp] at hw
    have hint_g : IntervalIntegrable (fun t ↦ g i t * φ t) MeasureTheory.volume 0 T :=
      ((hg_cont i).mul hφ.continuous.continuousOn).intervalIntegrable_of_Icc hT.le
    have hint_w : IntervalIntegrable wInt MeasureTheory.volume 0 T :=
      (((continuousOn_const.mul (hω_coord i).continuousOn).mul
        (hφ.continuous_deriv (by decide)).continuousOn).add
        (((continuousOn_const.mul (((hω_coord (i + 1)).continuousOn).mul
          (hω_coord (i + 2)).continuousOn)).add
          (continuousOn_const.mul (hω_coord i).continuousOn)).mul
          hφ.continuous.continuousOn)).intervalIntegrable_of_Icc hT.le
    have hibp : (∫ t in (0 : ℝ)..T, (g i t * φ t - wInt t)) =
        I i * ω T i * φ T - I i * ω 0 i * φ 0 := by
      have hcont_prod : ContinuousOn (fun t ↦ I i * ω t i * φ t) (Icc 0 T) :=
        (continuousOn_const.mul (hω_coord i).continuousOn).mul hφ.continuous.continuousOn
      have hderiv_prod : ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ I i * ω s i * φ s) (g i t * φ t - wInt t) t := fun t ht ↦ by
        have hω_at : HasDerivAt (fun s ↦ ω s i)
            (derivWithin (fun s ↦ ω s i) (Icc 0 T) t) t :=
          (((hω_coord i).differentiableOn one_ne_zero t
            (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        have hφ_at := (hφ.differentiable (by decide) t).hasDerivAt
        exact ((hω_at.const_mul (I i)).mul hφ_at).congr_deriv (by dsimp only [g, wInt]; ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont_prod hderiv_prod
        (hint_g.sub hint_w)
    rw [intervalIntegral.integral_sub hint_g hint_w, hφT, mul_zero, zero_sub] at hibp
    linarith
  have hg_zero : ∀ (i : Fin 3), ∀ t ∈ Icc 0 T, g i t = 0 := fun i ↦ by
    refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hT (hg_cont i)
      fun φ hφ hsupp htsupp ↦ ?_
    have hφ0 : φ 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (0 : ℝ) (htsupp hm).1
    have hφT : φ T = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (htsupp hm).2
    have hid := h1D_id i φ hφ hsupp hφT
    simpa [hφ0] using hid
  refine ⟨fun t ht i ↦ ?_, ?_⟩
  · have hi := hg_zero i t ht
    dsimp only [g] at hi
    rwa [hderiv_coord i t ht] at hi
  · ext i
    let φ₀ : ℝ → ℝ := TauCeti.smoothEndpointCutoff T 2
    have hφ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₀ := TauCeti.contDiff_smoothEndpointCutoff T 2
    have hφ₀_supp : HasCompactSupport φ₀ := TauCeti.hasCompactSupport_smoothEndpointCutoff T 2
    have hφ₀_T : φ₀ T = 0 :=
      TauCeti.smoothEndpointCutoff_eq_zero_of_le_abs (by linarith)
        (by rw [abs_of_pos hT]; linarith)
    have hid := h1D_id i φ₀ hφ₀_smooth hφ₀_supp hφ₀_T
    have hint0 : (∫ t in (0 : ℝ)..T, g i t * φ₀ t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht
        simp [hg_zero i t ht], intervalIntegral.integral_zero]
    have hφ₀_0 : φ₀ 0 = 1 := TauCeti.smoothEndpointCutoff_zero T 2
    rw [hint0, hφ₀_0, zero_add, mul_one, mul_eq_zero] at hid
    exact sub_eq_zero.mp (hid.resolve_left (hI i))

end DualFormulationAndErratum

end Papers.arxiv_2304_09418
