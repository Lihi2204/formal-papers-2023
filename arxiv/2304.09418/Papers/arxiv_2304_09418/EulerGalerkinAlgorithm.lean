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
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_09418.EulerNewtonRaphson

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Discrete Finite Element Galerkin System and Stage-Wise Algorithm for Euler's System

Formalization in Lean under standard Lean axioms of the finite element Galerkin discretization,
discrete nodal residual and Newton-Raphson Jacobian, increment update and max-norm stopping
criterion, and Algorithm 1 stage-wise constant base-state initialization for Euler's rigid-body
system with and without Rayleigh damping from Uditnarayan Kouskiya and Amit Acharya, *"Hidden
convexity in the heat, linear transport, and Euler's rigid body equations: A computational
approach"*, `arXiv:2304.09418v1` (`https://arxiv.org/abs/2304.09418`).

## Main declarations

- **Discrete Galerkin residual, Jacobian, and Newton update**: `eulerGalerkinField`,
  `eulerGalerkinField_def`, `eulerGalerkinField_apply`, `eulerGalerkinField_zero`,
  `eulerGalerkinField_add`, `eulerGalerkinField_smul`, `eulerGalerkinField_single`,
  `contDiff_eulerGalerkinField`, `deriv_eulerGalerkinField`,
  `paperEulerDiscreteResOneIdx`, `paperEulerDiscreteResOneIdx_def`,
  `paperEulerDiscreteResOneIdx_apply`, `paperEulerDiscreteResZeroIdx`,
  `paperEulerDiscreteResZeroIdx_def`, `paperEulerDiscreteResZeroIdx_apply`,
  `eulerDiscreteRes`, `eulerDiscreteRes_def`, `eulerDiscreteRes_apply`,
  `eulerDiscreteRes_of_nodal_zero`, `eulerDiscreteJac`, `eulerDiscreteJac_def`,
  `eulerDiscreteJac_apply`, `eulerDiscreteJac_eq_integral`,
  `eulerWeakResidual_galerkin_eq_sum_eulerDiscreteRes`,
  `eulerJacobian_galerkin_eq_sum_eulerDiscreteJac`,
  `hasDerivAt_eulerDiscreteRes_eq_eulerDiscreteJac`, `eulerNewtonUpdate`, `eulerNewtonUpdate_def`,
  `eulerNewtonUpdate_apply`, `eulerIncrementMaxNorm`, `eulerIncrementMaxNorm_def`,
  `eulerIncrementMaxNorm_apply`, `eulerIncrementMaxNorm_nonneg`,
  `abs_sub_le_eulerIncrementMaxNorm`, `eulerIncrementMaxNorm_newtonUpdate`,
  `eulerIncrementMaxNorm_eq_zero_iff`, `eulerIncrementMaxNorm_lt_iff`,
  `eulerNewtonStep_iff_galerkin_linearized_zero`, `eulerNewtonStep_dirichletTerminal_iff`.
- **Algorithm 1 stage-wise initialization and benchmark counterexample**:
  `isUnit_det_eulerDualMatrix_zero`, `eulerDtP_stage_init`, `eulerDtP_galerkin_zero`,
  `stage_init_weakResidual_eq`, `stage_init_dtp_weakResidual_eq`,
  `isDampedEulerSolution_const_iff`, `stage_init_weakResidual_eq_zero_iff`,
  `stage_init_dtp_weakResidual_eq_zero_iff`, `example1_stage_init_nontrivial_and_linear_fe_mesh`,
  `paperEulerDiscreteRes_galerkin_counterexample`.

## Source correspondence

Read against `dual_heat_wave_ERB.tex` (`arXiv:2304.09418v1`,
Section 5.3 `\label{sec:euler_algorithm}`, lines 861–988): Galerkin expansion
$\lambda_i(t) = \lambda_i^A N^A(t)$, nodal residual $R_i^A$ with Kronecker specialization at
$t = 0$ (lines 861–882), Algorithm `\ref{algo:euler_algorithm}` (Table 1, lines 883–910),
terminal Dirichlet reduction $R_i^N = 0$ and discrete Jacobian $J_{ij}^{AB}$ (lines 912–961),
Newton update `\eqref{eq:increment_vector}` and max-norm stopping criterion (lines 897–899,
962–971), and stage-wise constant base-state initialization $\tilde{\omega}^{(s)} =
\omega_0^{(s)}$ with $\lambda^{(s)(-1)} = 0$ (lines 891, 974–988).

-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

open Matrix Set Filter
open scoped Interval Matrix Topology

private lemma deriv_zero_fun : deriv (0 : ℝ → Fin 3 → ℝ) = 0 := by
  ext t i; exact congrFun (hasDerivAt_const t (0 : Fin 3 → ℝ)).deriv i

private lemma continuous_deriv_of_contDiff_one' {f : ℝ → Fin 3 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by
  rw [continuous_pi_iff]; intro i
  have hproj : ContDiff ℝ 1 (fun t ↦ f t i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hf
  have heq : (fun t ↦ deriv f t i) = deriv (fun t ↦ f t i) := by
    ext t; exact ((hasDerivAt_pi.mp ((hf.differentiable one_ne_zero t).hasDerivAt)) i).deriv.symm
  rw [heq]; exact hproj.continuous_deriv le_rfl

/-! ### 2. Discrete Finite Element Galerkin Residual, Jacobian, and Newton Iteration -/

section DiscreteGalerkinNewton

/-- Discrete finite element Galerkin dual field
$\lambda_i(t) = \sum_{A=0}^{n-1} d^A_i N^A(t)$ on $n$ temporal nodes. -/
def eulerGalerkinField {n : ℕ} (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (t : ℝ) (i : Fin 3) : ℝ := ∑ A : Fin n, d A i * N A t

/-- Definitional expansion of `eulerGalerkinField`. -/
theorem eulerGalerkinField_def {n : ℕ} (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (t : ℝ) (i : Fin 3) : eulerGalerkinField N d t i = ∑ A : Fin n, d A i * N A t := by rfl

/-- Evaluation of `eulerGalerkinField`. -/
@[simp, grind =]
theorem eulerGalerkinField_apply {n : ℕ} (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (t : ℝ) (i : Fin 3) : eulerGalerkinField N d t i = ∑ A : Fin n, d A i * N A t := by rfl

/-- Vanishing of `eulerGalerkinField` at zero nodal array `d = 0`. -/
@[simp]
theorem eulerGalerkinField_zero {n : ℕ} (N : Fin n → ℝ → ℝ) :
    eulerGalerkinField N (0 : Fin n → Fin 3 → ℝ) = 0 := by ext t i; simp

/-- Additivity of `eulerGalerkinField` in the nodal coefficient array. -/
@[simp]
theorem eulerGalerkinField_add {n : ℕ} (N : Fin n → ℝ → ℝ) (d₁ d₂ : Fin n → Fin 3 → ℝ) (t : ℝ) :
    eulerGalerkinField N (d₁ + d₂) t = eulerGalerkinField N d₁ t + eulerGalerkinField N d₂ t := by
  ext i; simp [add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `eulerGalerkinField` in the nodal coefficient array. -/
@[simp]
theorem eulerGalerkinField_smul {n : ℕ} (N : Fin n → ℝ → ℝ) (c : ℝ) (d : Fin n → Fin 3 → ℝ)
    (t : ℝ) : eulerGalerkinField N (c • d) t = c • eulerGalerkinField N d t := by
  ext i; simp [mul_assoc, Finset.mul_sum]

/-- Evaluation of `eulerGalerkinField` on a unit single-DOF basis array. -/
theorem eulerGalerkinField_single {n : ℕ} (N : Fin n → ℝ → ℝ) (A : Fin n) (i : Fin 3) (t : ℝ) :
    eulerGalerkinField N (fun A' i' ↦ if A' = A ∧ i' = i then 1 else 0) t =
      Pi.single i (N A t) := by
  ext i'; rw [eulerGalerkinField_apply]; by_cases hi : i' = i <;> simp [hi]

/-- $C^1$ regularity of `eulerGalerkinField` for $C^1$ shape functions `N`. -/
theorem contDiff_eulerGalerkinField {n : ℕ} {N : Fin n → ℝ → ℝ}
    (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A)) (d : Fin n → Fin 3 → ℝ) :
    ContDiff ℝ 1 (eulerGalerkinField N d) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ 1 (fun t ↦ ∑ A : Fin n, d A i * N A t)
  exact ContDiff.sum fun A _ ↦ contDiff_const.mul (hN A)

/-- Time derivative of `eulerGalerkinField` for $C^1$ shape functions `N`. -/
theorem deriv_eulerGalerkinField {n : ℕ} {N : Fin n → ℝ → ℝ}
    (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A)) (d : Fin n → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    deriv (eulerGalerkinField N d) t i = ∑ A : Fin n, d A i * deriv (N A) t := by
  have hd : HasDerivAt (eulerGalerkinField N d) (fun j ↦ ∑ A : Fin n, d A j * deriv (N A) t) t :=
    hasDerivAt_pi.mpr fun j ↦ HasDerivAt.fun_sum fun A _ ↦
      ((hN A).differentiable one_ne_zero t).hasDerivAt.const_mul (d A j)
  rw [hd.deriv]

/-- Literal 1-indexed reading ($i \in \{1, 2, 3\} \implies \delta_{i0} = 0$) of the discrete nodal
residual printed in Subsection 5.3 `\label{eq:euler_resi_discrete}` (line 880). -/
def paperEulerDiscreteResOneIdx {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) : ℝ :=
  let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
    (deriv (eulerGalerkinField N d) t)
  ∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
    eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
    ν * I i * ωhat t i * N A t)

/-- Definitional expansion of `paperEulerDiscreteResOneIdx`. -/
theorem paperEulerDiscreteResOneIdx_def {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) :
    paperEulerDiscreteResOneIdx I ν a T ωBase N d A i =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
        (deriv (eulerGalerkinField N d) t)
      ∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
        eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
        ν * I i * ωhat t i * N A t) := by rfl

/-- Evaluation of `paperEulerDiscreteResOneIdx`. -/
@[simp, grind =]
theorem paperEulerDiscreteResOneIdx_apply {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) :
    paperEulerDiscreteResOneIdx I ν a T ωBase N d A i =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
        (deriv (eulerGalerkinField N d) t)
      ∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
        eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
        ν * I i * ωhat t i * N A t) := by rfl

/-- Literal 0-indexed reading ($i \in \{0, 1, 2\} \implies \delta_{i0} = [i = 0]$) of the discrete
nodal residual printed in Subsection 5.3 `\label{eq:euler_resi_discrete}` (line 880). -/
def paperEulerDiscreteResZeroIdx {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) : ℝ :=
  let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
    (deriv (eulerGalerkinField N d) t)
  (∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
    eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
    ν * I i * ωhat t i * N A t)) - I i * ω₀ i * (if i = 0 then 1 else 0)

/-- Definitional expansion of `paperEulerDiscreteResZeroIdx`. -/
theorem paperEulerDiscreteResZeroIdx_def {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) :
    paperEulerDiscreteResZeroIdx I ν a T ω₀ ωBase N d A i =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
        (deriv (eulerGalerkinField N d) t)
      (∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
        eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
        ν * I i * ωhat t i * N A t)) - I i * ω₀ i * (if i = 0 then 1 else 0) := by rfl

/-- Evaluation of `paperEulerDiscreteResZeroIdx`. -/
@[simp, grind =]
theorem paperEulerDiscreteResZeroIdx_apply {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) :
    paperEulerDiscreteResZeroIdx I ν a T ω₀ ωBase N d A i =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
        (deriv (eulerGalerkinField N d) t)
      (∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
        eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
        ν * I i * ωhat t i * N A t)) - I i * ω₀ i * (if i = 0 then 1 else 0) := by rfl

/-- Repaired discrete finite element residual $R_i^A$ at node `A` and component `i`, carrying the
temporal initial-node evaluation $-I_i \omega_i^0 N^A(0)$. -/
def eulerDiscreteRes {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) : ℝ :=
  let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
    (deriv (eulerGalerkinField N d) t)
  (∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
    eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
    ν * I i * ωhat t i * N A t)) - I i * ω₀ i * N A 0

/-- Definitional expansion of `eulerDiscreteRes`. -/
theorem eulerDiscreteRes_def {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) :
    eulerDiscreteRes I ν a T ω₀ ωBase N d A i =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
        (deriv (eulerGalerkinField N d) t)
      (∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
        eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
        ν * I i * ωhat t i * N A t)) - I i * ω₀ i * N A 0 := by rfl

/-- Evaluation of `eulerDiscreteRes`. -/
@[simp, grind =]
theorem eulerDiscreteRes_apply {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ω₀ : Fin 3 → ℝ)
    (ωBase : ℝ → Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ)
    (A : Fin n) (i : Fin 3) :
    eulerDiscreteRes I ν a T ω₀ ωBase N d A i =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
        (deriv (eulerGalerkinField N d) t)
      (∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
        eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
        ν * I i * ωhat t i * N A t)) - I i * ω₀ i * N A 0 := by rfl

/-- Nodal Lagrange specialization of `eulerDiscreteRes` at $t = 0$. -/
theorem eulerDiscreteRes_of_nodal_zero {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ)
    (ω₀ : Fin 3 → ℝ) (ωBase : ℝ → Fin 3 → ℝ) {N : Fin n → ℝ → ℝ}
    {A₀ : Fin n} (hN0 : ∀ A : Fin n, N A 0 = if A = A₀ then 1 else 0)
    (d : Fin n → Fin 3 → ℝ) (A : Fin n) (i : Fin 3) :
    eulerDiscreteRes I ν a T ω₀ ωBase N d A i =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
        (deriv (eulerGalerkinField N d) t)
      (∫ t in (0 : ℝ)..T, (-I i * ωhat t i * deriv (N A) t +
        eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t +
        ν * I i * ωhat t i * N A t)) - I i * ω₀ i * (if A = A₀ then 1 else 0) := by
  rw [eulerDiscreteRes_def, hN0 A]

/-- Discrete finite element Newton-Raphson Jacobian matrix entry $J_{ij}^{AB}$. -/
def eulerDiscreteJac {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ωBase : ℝ → Fin 3 → ℝ)
    (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ) (A : Fin n) (i : Fin 3)
    (B : Fin n) (j : Fin 3) : ℝ :=
  let lam := eulerGalerkinField N d
  let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
  let dω_lam := fun t ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecF I ν (ωhat t) j
  let dω_lam' := fun t ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecG I j
  (∫ t in (0 : ℝ)..T, (-I i * deriv (N A) t + ν * I i * N A t) *
    (dω_lam t i * N B t + dω_lam' t i * deriv (N B) t)) +
  (∫ t in (0 : ℝ)..T, eulerCoeff I i * N A t * ωhat t (i + 2) *
    (dω_lam t (i + 1) * N B t + dω_lam' t (i + 1) * deriv (N B) t)) +
  (∫ t in (0 : ℝ)..T, eulerCoeff I i * N A t * ωhat t (i + 1) *
    (dω_lam t (i + 2) * N B t + dω_lam' t (i + 2) * deriv (N B) t))

/-- Definitional expansion of `eulerDiscreteJac`. -/
theorem eulerDiscreteJac_def {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ωBase : ℝ → Fin 3 → ℝ)
    (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ) (A : Fin n) (i : Fin 3)
    (B : Fin n) (j : Fin 3) :
    eulerDiscreteJac I ν a T ωBase N d A i B j =
      let lam := eulerGalerkinField N d
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
      let dω_lam := fun t ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecF I ν (ωhat t) j
      let dω_lam' := fun t ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecG I j
      (∫ t in (0 : ℝ)..T, (-I i * deriv (N A) t + ν * I i * N A t) *
        (dω_lam t i * N B t + dω_lam' t i * deriv (N B) t)) +
      (∫ t in (0 : ℝ)..T, eulerCoeff I i * N A t * ωhat t (i + 2) *
        (dω_lam t (i + 1) * N B t + dω_lam' t (i + 1) * deriv (N B) t)) +
      (∫ t in (0 : ℝ)..T, eulerCoeff I i * N A t * ωhat t (i + 1) *
        (dω_lam t (i + 2) * N B t + dω_lam' t (i + 2) * deriv (N B) t)) := by rfl

/-- Evaluation of `eulerDiscreteJac`. -/
@[simp, grind =]
theorem eulerDiscreteJac_apply {n : ℕ} (I : Fin 3 → ℝ) (ν a T : ℝ) (ωBase : ℝ → Fin 3 → ℝ)
    (N : Fin n → ℝ → ℝ) (d : Fin n → Fin 3 → ℝ) (A : Fin n) (i : Fin 3)
    (B : Fin n) (j : Fin 3) :
    eulerDiscreteJac I ν a T ωBase N d A i B j =
      let lam := eulerGalerkinField N d
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
      let dω_lam := fun t ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecF I ν (ωhat t) j
      let dω_lam' := fun t ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecG I j
      (∫ t in (0 : ℝ)..T, (-I i * deriv (N A) t + ν * I i * N A t) *
        (dω_lam t i * N B t + dω_lam' t i * deriv (N B) t)) +
      (∫ t in (0 : ℝ)..T, eulerCoeff I i * N A t * ωhat t (i + 2) *
        (dω_lam t (i + 1) * N B t + dω_lam' t (i + 1) * deriv (N B) t)) +
      (∫ t in (0 : ℝ)..T, eulerCoeff I i * N A t * ωhat t (i + 1) *
        (dω_lam t (i + 2) * N B t + dω_lam' t (i + 2) * deriv (N B) t)) := by rfl

private lemma continuousOn_discreteJac_partials {n : ℕ} {I : Fin 3 → ℝ} (ν : ℝ) {a T : ℝ}
    {ωBase : ℝ → Fin 3 → ℝ} {N : Fin n → ℝ → ℝ} {d : Fin n → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A))
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (eulerGalerkinField N d t)).det)
    (j k : Fin 3) :
    ContinuousOn (fun t ↦ ((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ
        eulerDerivVecF I ν (eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
          (deriv (eulerGalerkinField N d) t)) j) k) (uIcc 0 T) ∧
      ContinuousOn (fun t ↦ ((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ
        eulerDerivVecG I j) k) (uIcc 0 T) := by
  have hlam : ContDiff ℝ 1 (eulerGalerkinField N d) := contDiff_eulerGalerkinField hN d
  have hKinv := continuousOn_inv_eulerDualMatrix_base hlam.continuous hK
  have hF_cont := continuousOn_eulerDerivVecF_comp I ν
    (continuousOn_eulerDtP_base ν hωBase hlam hK) j
  have hmv : Continuous fun q : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  refine ⟨(continuous_apply k).comp_continuousOn (hmv.comp_continuousOn (hKinv.prodMk hF_cont)),
    (continuous_apply k).comp_continuousOn
      (hmv.comp_continuousOn (hKinv.prodMk continuousOn_const))⟩

private lemma continuousOn_discreteJac_pieces {n : ℕ} {I : Fin 3 → ℝ} (ν : ℝ) {a T : ℝ}
    {ωBase : ℝ → Fin 3 → ℝ} {N : Fin n → ℝ → ℝ} {d : Fin n → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A))
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (eulerGalerkinField N d t)).det)
    (A : Fin n) (i : Fin 3) (B : Fin n) (j : Fin 3) :
    ContinuousOn (fun t ↦ (-I i * deriv (N A) t + ν * I i * N A t) *
        (((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ
            eulerDerivVecF I ν (eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
              (deriv (eulerGalerkinField N d) t)) j) i * N B t +
          ((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ eulerDerivVecG I j) i *
            deriv (N B) t)) (uIcc 0 T) ∧
      ContinuousOn (fun t ↦ eulerCoeff I i * N A t *
          eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
            (deriv (eulerGalerkinField N d) t) (i + 2) *
          (((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ
              eulerDerivVecF I ν (eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
                (deriv (eulerGalerkinField N d) t)) j) (i + 1) * N B t +
            ((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ eulerDerivVecG I j) (i + 1) *
              deriv (N B) t)) (uIcc 0 T) ∧
      ContinuousOn (fun t ↦ eulerCoeff I i * N A t *
          eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
            (deriv (eulerGalerkinField N d) t) (i + 1) *
          (((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ
              eulerDerivVecF I ν (eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
                (deriv (eulerGalerkinField N d) t)) j) (i + 2) * N B t +
            ((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ eulerDerivVecG I j) (i + 2) *
              deriv (N B) t)) (uIcc 0 T) := by
  have hω_cont := continuousOn_eulerDtP_base ν hωBase (contDiff_eulerGalerkinField hN d) hK
  have hNA : ContinuousOn (N A) (uIcc 0 T) := (hN A).continuous.continuousOn
  have hNA' : ContinuousOn (deriv (N A)) (uIcc 0 T) :=
    ((hN A).continuous_deriv le_rfl).continuousOn
  have hNB : ContinuousOn (N B) (uIcc 0 T) := (hN B).continuous.continuousOn
  have hNB' : ContinuousOn (deriv (N B)) (uIcc 0 T) :=
    ((hN B).continuous_deriv le_rfl).continuousOn
  have hp : ∀ k : Fin 3, ContinuousOn (fun t ↦ ((eulerDualMatrix I a
      (eulerGalerkinField N d t))⁻¹ *ᵥ eulerDerivVecF I ν (eulerDtP I ν a (ωBase t)
        (eulerGalerkinField N d t) (deriv (eulerGalerkinField N d) t)) j) k * N B t +
      ((eulerDualMatrix I a (eulerGalerkinField N d t))⁻¹ *ᵥ eulerDerivVecG I j) k *
        deriv (N B) t) (uIcc 0 T) := fun k ↦ by
    obtain ⟨hf, hg⟩ := continuousOn_discreteJac_partials ν hωBase hN hK j k
    exact (hf.fun_mul hNB).fun_add (hg.fun_mul hNB')
  exact ⟨((continuousOn_const.fun_mul hNA').fun_add
      (continuousOn_const.fun_mul hNA)).fun_mul (hp i),
    ((continuousOn_const.fun_mul hNA).fun_mul
      ((continuous_apply (i + 2)).comp_continuousOn hω_cont)).fun_mul (hp (i + 1)),
    ((continuousOn_const.fun_mul hNA).fun_mul
      ((continuous_apply (i + 1)).comp_continuousOn hω_cont)).fun_mul (hp (i + 2))⟩

/-- Combined single-integral representation of `eulerDiscreteJac`. -/
theorem eulerDiscreteJac_eq_integral {n : ℕ} {I : Fin 3 → ℝ} {ν a T : ℝ}
    {ωBase : ℝ → Fin 3 → ℝ} {N : Fin n → ℝ → ℝ} {d : Fin n → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A))
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (eulerGalerkinField N d t)).det)
    (A : Fin n) (i : Fin 3) (B : Fin n) (j : Fin 3) :
    let lam := eulerGalerkinField N d
    let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
    let dω_lam := fun t ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecF I ν (ωhat t) j
    let dω_lam' := fun t ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecG I j
    eulerDiscreteJac I ν a T ωBase N d A i B j =
      ∫ t in (0 : ℝ)..T,
        ((-I i * deriv (N A) t + ν * I i * N A t) *
            (dω_lam t i * N B t + dω_lam' t i * deriv (N B) t) +
          eulerCoeff I i * N A t * ωhat t (i + 2) *
            (dω_lam t (i + 1) * N B t + dω_lam' t (i + 1) * deriv (N B) t) +
          eulerCoeff I i * N A t * ωhat t (i + 1) *
            (dω_lam t (i + 2) * N B t + dω_lam' t (i + 2) * deriv (N B) t)) := by
  obtain ⟨c1, c2, c3⟩ := continuousOn_discreteJac_pieces ν hωBase hN hK A i B j
  rw [eulerDiscreteJac_def]
  dsimp only
  rw [← intervalIntegral.integral_add c1.intervalIntegrable c2.intervalIntegrable,
    ← intervalIntegral.integral_add (c1.intervalIntegrable.add c2.intervalIntegrable)
      c3.intervalIntegrable]

/-- **Galerkin weak-residual equivalence:** testing `eulerWeakResidual` against a Galerkin test
field `eulerGalerkinField N δd` equals the nodal inner product $\sum_{A, i} \delta d^A_i R^A_i$. -/
theorem eulerWeakResidual_galerkin_eq_sum_eulerDiscreteRes
    {n : ℕ} {I : Fin 3 → ℝ} {ν a T : ℝ} {ω₀ : Fin 3 → ℝ}
    {ωBase : ℝ → Fin 3 → ℝ} {N : Fin n → ℝ → ℝ} {d δd : Fin n → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A))
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (eulerGalerkinField N d t)).det) :
    eulerWeakResidual I ν T ω₀
        (fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
          (deriv (eulerGalerkinField N d) t))
        (eulerGalerkinField N δd) =
      ∑ A : Fin n, ∑ i : Fin 3, δd A i * eulerDiscreteRes I ν a T ω₀ ωBase N d A i := by
  let ωhat : ℝ → Fin 3 → ℝ := fun t ↦
    eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t) (deriv (eulerGalerkinField N d) t)
  have hω_i : ∀ k : Fin 3, ContinuousOn (fun t ↦ ωhat t k) (uIcc 0 T) := fun k ↦
    (continuous_apply k).comp_continuousOn
      (continuousOn_eulerDtP_base ν hωBase (contDiff_eulerGalerkinField hN d) hK)
  let f : Fin n → Fin 3 → ℝ → ℝ := fun A i t ↦
    -I i * ωhat t i * deriv (N A) t +
      eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t + ν * I i * ωhat t i * N A t
  have hf_int : ∀ A i, IntervalIntegrable (fun t ↦ δd A i * f A i t) MeasureTheory.volume 0 T :=
    fun A i ↦ (continuousOn_const.fun_mul
      ((((continuousOn_const.fun_mul (hω_i i)).fun_mul
          (((hN A).continuous_deriv le_rfl).continuousOn)).fun_add
        (((continuousOn_const.fun_mul (hω_i (i + 1))).fun_mul (hω_i (i + 2))).fun_mul
          (hN A).continuous.continuousOn)).fun_add
        ((continuousOn_const.fun_mul (hω_i i)).fun_mul
          (hN A).continuous.continuousOn))).intervalIntegrable
  rw [eulerWeakResidual_def]
  have hint_eq : ∀ t ∈ uIcc 0 T,
      (∑ i : Fin 3, (-I i * ωhat t i * deriv (eulerGalerkinField N δd) t i +
        eulerGalerkinField N δd t i * eulerCoeff I i * (ωhat t (i + 1) * ωhat t (i + 2)) +
        ν * I i * eulerGalerkinField N δd t i * ωhat t i)) =
      ∑ A : Fin n, ∑ i : Fin 3, δd A i * f A i t := fun t _ ↦ by
    have h1 : ∀ i : Fin 3, -I i * ωhat t i * deriv (eulerGalerkinField N δd) t i =
        ∑ A : Fin n, δd A i * (-I i * ωhat t i * deriv (N A) t) := fun i ↦ by
      rw [deriv_eulerGalerkinField hN δd t i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
    have h2 : ∀ i : Fin 3,
        eulerGalerkinField N δd t i * eulerCoeff I i * (ωhat t (i + 1) * ωhat t (i + 2)) =
          ∑ A : Fin n, δd A i * (eulerCoeff I i * ωhat t (i + 1) * ωhat t (i + 2) * N A t) :=
      fun i ↦ by
        rw [eulerGalerkinField_apply, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun A _ ↦ by ring
    have h3 : ∀ i : Fin 3, ν * I i * eulerGalerkinField N δd t i * ωhat t i =
        ∑ A : Fin n, δd A i * (ν * I i * ωhat t i * N A t) := fun i ↦ by
      rw [eulerGalerkinField_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
    simp only [h1, h2, h3, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun i _ ↦ by dsimp only [f]; ring
  have hbd_eq : (∑ i : Fin 3, I i * ω₀ i * eulerGalerkinField N δd 0 i) =
      ∑ A : Fin n, ∑ i : Fin 3, δd A i * (I i * ω₀ i * N A 0) := by
    have hterm : ∀ i : Fin 3, I i * ω₀ i * eulerGalerkinField N δd 0 i =
        ∑ A : Fin n, δd A i * (I i * ω₀ i * N A 0) := fun i ↦ by
      rw [eulerGalerkinField_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    simp only [hterm]; exact Finset.sum_comm
  rw [intervalIntegral.integral_congr hint_eq, hbd_eq,
    intervalIntegral.integral_finsetSum (f := fun A t ↦ ∑ i : Fin 3, δd A i * f A i t)
      fun A _ ↦ (intervalIntegrable_congr fun t _ ↦ by
        simp only [Finset.sum_apply]).mp (IntervalIntegrable.sum Finset.univ fun i _ ↦ hf_int A i)]
  have hsum_int :
      (∑ A : Fin n, ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, δd A i * f A i t) =
        ∑ A : Fin n, ∑ i : Fin 3, δd A i * ∫ t in (0 : ℝ)..T, f A i t :=
    Finset.sum_congr rfl fun A _ ↦ by
      rw [intervalIntegral.integral_finsetSum (f := fun i t ↦ δd A i * f A i t)
        fun i _ ↦ hf_int A i]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hsum_int, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eulerDiscreteRes_def]
  change δd A i * (∫ t in (0 : ℝ)..T, f A i t) - δd A i * (I i * ω₀ i * N A 0) =
    δd A i * ((∫ t in (0 : ℝ)..T, f A i t) - I i * ω₀ i * N A 0)
  ring

/-- **Galerkin Jacobian bilinear equivalence:** evaluating `eulerJacobian` on Galerkin fields
`d`, `dd`, and `δd` equals the quadratic contraction $\sum_{A,i,B,j} \delta d^A_i\,J_{ij}^{AB}\,
dd^B_j$. -/
theorem eulerJacobian_galerkin_eq_sum_eulerDiscreteJac
    {n : ℕ} {I : Fin 3 → ℝ} {ν a T : ℝ}
    {ωBase : ℝ → Fin 3 → ℝ} {N : Fin n → ℝ → ℝ} {d dd δd : Fin n → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A))
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (eulerGalerkinField N d t)).det) :
    eulerJacobian I ν a T ωBase
        (eulerGalerkinField N d) (eulerGalerkinField N dd) (eulerGalerkinField N δd) =
      ∑ A : Fin n, ∑ i : Fin 3, ∑ B : Fin n, ∑ j : Fin 3,
        δd A i * eulerDiscreteJac I ν a T ωBase N d A i B j * dd B j := by
  let lam := eulerGalerkinField N d
  let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
  let dω_lam : Fin 3 → ℝ → Fin 3 → ℝ := fun j t ↦
    (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecF I ν (ωhat t) j
  let dω_lam' : Fin 3 → ℝ → Fin 3 → ℝ := fun j t ↦
    (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecG I j
  let g : Fin n → Fin 3 → Fin n → Fin 3 → ℝ → ℝ := fun A i B j t ↦
    (-I i * deriv (N A) t + ν * I i * N A t) *
        (dω_lam j t i * N B t + dω_lam' j t i * deriv (N B) t) +
      eulerCoeff I i * N A t * ωhat t (i + 2) *
        (dω_lam j t (i + 1) * N B t + dω_lam' j t (i + 1) * deriv (N B) t) +
      eulerCoeff I i * N A t * ωhat t (i + 1) *
        (dω_lam j t (i + 2) * N B t + dω_lam' j t (i + 2) * deriv (N B) t)
  have hg_cont : ∀ A i B j, ContinuousOn (fun t ↦ δd A i * dd B j * g A i B j t) (uIcc 0 T) :=
    fun A i B j ↦ by
      obtain ⟨c1, c2, c3⟩ := continuousOn_discreteJac_pieces ν hωBase hN hK A i B j
      exact continuousOn_const.fun_mul ((c1.fun_add c2).fun_add c3)
  have hdω_gal : ∀ t k, eulerDtPVar I ν a (ωhat t) (lam t) (eulerGalerkinField N dd t)
      (deriv (eulerGalerkinField N dd) t) k =
      ∑ B : Fin n, ∑ j : Fin 3, dd B j * (dω_lam j t k * N B t + dω_lam' j t k * deriv (N B) t) :=
    fun t k ↦ by
      rw [eulerDtPVar_apply_eq_sum_partial]
      have hpair : ∀ j : Fin 3, dω_lam j t k * eulerGalerkinField N dd t j +
            dω_lam' j t k * deriv (eulerGalerkinField N dd) t j =
          ∑ B : Fin n, dd B j * (dω_lam j t k * N B t + dω_lam' j t k * deriv (N B) t) :=
        fun j ↦ by
          rw [eulerGalerkinField_apply, deriv_eulerGalerkinField hN dd t j, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun B _ ↦ by ring
      simp only [dω_lam, dω_lam', hpair]; exact Finset.sum_comm
  rw [eulerJacobian_def]
  have hint_eq : ∀ t ∈ uIcc 0 T,
      (∑ i : Fin 3,
        ((-I i * deriv (eulerGalerkinField N δd) t i + ν * I i * eulerGalerkinField N δd t i) *
            eulerDtPVar I ν a (ωhat t) (lam t) (eulerGalerkinField N dd t)
              (deriv (eulerGalerkinField N dd) t) i +
          eulerCoeff I i * eulerGalerkinField N δd t i * ωhat t (i + 2) *
            eulerDtPVar I ν a (ωhat t) (lam t) (eulerGalerkinField N dd t)
              (deriv (eulerGalerkinField N dd) t) (i + 1) +
          eulerCoeff I i * eulerGalerkinField N δd t i * ωhat t (i + 1) *
            eulerDtPVar I ν a (ωhat t) (lam t) (eulerGalerkinField N dd t)
              (deriv (eulerGalerkinField N dd) t) (i + 2))) =
      ∑ A : Fin n, ∑ i : Fin 3, ∑ B : Fin n, ∑ j : Fin 3,
        δd A i * dd B j * g A i B j t := fun t _ ↦ by
    have hcoef₁ : ∀ i : Fin 3,
        -I i * deriv (eulerGalerkinField N δd) t i + ν * I i * eulerGalerkinField N δd t i =
          ∑ A : Fin n, δd A i * (-I i * deriv (N A) t + ν * I i * N A t) := fun i ↦ by
      rw [deriv_eulerGalerkinField hN δd t i, eulerGalerkinField_apply, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
    have hcoef₂ : ∀ (i k : Fin 3), eulerCoeff I i * eulerGalerkinField N δd t i * ωhat t k =
        ∑ A : Fin n, δd A i * (eulerCoeff I i * N A t * ωhat t k) := fun i k ↦ by
      rw [eulerGalerkinField_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
    have hterm : ∀ i : Fin 3,
        (-I i * deriv (eulerGalerkinField N δd) t i + ν * I i * eulerGalerkinField N δd t i) *
            eulerDtPVar I ν a (ωhat t) (lam t) (eulerGalerkinField N dd t)
              (deriv (eulerGalerkinField N dd) t) i +
          eulerCoeff I i * eulerGalerkinField N δd t i * ωhat t (i + 2) *
            eulerDtPVar I ν a (ωhat t) (lam t) (eulerGalerkinField N dd t)
              (deriv (eulerGalerkinField N dd) t) (i + 1) +
          eulerCoeff I i * eulerGalerkinField N δd t i * ωhat t (i + 1) *
            eulerDtPVar I ν a (ωhat t) (lam t) (eulerGalerkinField N dd t)
              (deriv (eulerGalerkinField N dd) t) (i + 2) =
        ∑ A : Fin n, ∑ B : Fin n, ∑ j : Fin 3, δd A i * dd B j * g A i B j t := fun i ↦ by
      rw [hcoef₁ i, hcoef₂ i (i + 2), hcoef₂ i (i + 1), hdω_gal t i, hdω_gal t (i + 1),
        hdω_gal t (i + 2), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; ring
    simp only [hterm]; rw [Finset.sum_comm]
  rw [intervalIntegral.integral_congr hint_eq,
    intervalIntegral.integral_finsetSum
      (f := fun A t ↦ ∑ i : Fin 3, ∑ B : Fin n, ∑ j : Fin 3, δd A i * dd B j * g A i B j t)
      fun A _ ↦ (continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_finsetSum Finset.univ fun B _ ↦
          continuousOn_finsetSum Finset.univ fun j _ ↦ hg_cont A i B j).intervalIntegrable]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t ↦ ∑ B : Fin n, ∑ j : Fin 3, δd A i * dd B j * g A i B j t)
    fun i _ ↦ (continuousOn_finsetSum Finset.univ fun B _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ hg_cont A i B j).intervalIntegrable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum
    (f := fun B t ↦ ∑ j : Fin 3, δd A i * dd B j * g A i B j t)
    fun B _ ↦ (continuousOn_finsetSum Finset.univ fun j _ ↦ hg_cont A i B j).intervalIntegrable]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := fun j t ↦ δd A i * dd B j * g A i B j t)
    fun j _ ↦ (hg_cont A i B j).intervalIntegrable]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, eulerDiscreteJac_eq_integral hωBase hN hK A i B j]
  change δd A i * dd B j * ∫ t in (0 : ℝ)..T, g A i B j t =
    δd A i * (∫ t in (0 : ℝ)..T, g A i B j t) * dd B j
  ring

/-- **Exact discrete Newton-Raphson linearization:** directional derivative of `eulerDiscreteRes`
along `dd` equals the Jacobian-vector product $\sum_{B,j} J_{ij}^{AB} dd^B_j$. -/
theorem hasDerivAt_eulerDiscreteRes_eq_eulerDiscreteJac
    {n : ℕ} {I : Fin 3 → ℝ} {ν a T : ℝ} {ω₀ : Fin 3 → ℝ}
    {ωBase : ℝ → Fin 3 → ℝ} {N : Fin n → ℝ → ℝ} {d dd : Fin n → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A))
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (eulerGalerkinField N d t)).det)
    (A : Fin n) (i : Fin 3) :
    HasDerivAt
      (fun ε : ℝ ↦ eulerDiscreteRes I ν a T ω₀ ωBase N (d + ε • dd) A i)
      (∑ B : Fin n, ∑ j : Fin 3, eulerDiscreteJac I ν a T ωBase N d A i B j * dd B j) 0 := by
  let δd : Fin n → Fin 3 → ℝ := fun A' i' ↦ if A' = A ∧ i' = i then 1 else 0
  have hcont := hasDerivAt_eulerWeakResidual_eq_eulerJacobian
    (I := I) (ν := ν) (a := a) (T := T) (ω₀ := ω₀) hωBase
    (contDiff_eulerGalerkinField hN d) (contDiff_eulerGalerkinField hN dd)
    (contDiff_eulerGalerkinField hN δd) hK
  have hfun_eq : (fun ε : ℝ ↦ eulerDiscreteRes I ν a T ω₀ ωBase N (d + ε • dd) A i) =
      fun ε : ℝ ↦ eulerWeakResidual I ν T ω₀
        (fun t ↦ eulerDtP I ν a (ωBase t)
          (eulerGalerkinField N d t + ε • eulerGalerkinField N dd t)
          (deriv (fun r ↦ eulerGalerkinField N d r + ε • eulerGalerkinField N dd r) t))
        (eulerGalerkinField N δd) := by
    ext ε
    have hgal_pert : (fun r ↦ eulerGalerkinField N (d + ε • dd) r) =
        fun r ↦ eulerGalerkinField N d r + ε • eulerGalerkinField N dd r := by
      ext r k
      simp only [eulerGalerkinField_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun A' _ ↦ by ring
    rw [eulerDiscreteRes_def, eulerWeakResidual_def]
    simp only [hgal_pert]
    have hδ_val : ∀ t : ℝ, eulerGalerkinField N δd t = Pi.single i (N A t) :=
      eulerGalerkinField_single N A i
    have hδ_der : ∀ t : ℝ, deriv (eulerGalerkinField N δd) t = Pi.single i (deriv (N A) t) :=
      fun t ↦ by
        ext k; rw [deriv_eulerGalerkinField hN δd t k]
        by_cases hk : k = i
        · subst hk; simp [δd]
        · simp [δd, hk]
    have hbd : (∑ k : Fin 3, I k * ω₀ k * eulerGalerkinField N δd 0 k) = I i * ω₀ i * N A 0 := by
      rw [hδ_val 0]; fin_cases i <;> simp [Fin.sum_univ_three]
    rw [hbd]; congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hδ_val t, hδ_der t]; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  have hjac_eq : eulerJacobian I ν a T ωBase
      (eulerGalerkinField N d) (eulerGalerkinField N dd) (eulerGalerkinField N δd) =
      ∑ B : Fin n, ∑ j : Fin 3, eulerDiscreteJac I ν a T ωBase N d A i B j * dd B j := by
    rw [eulerJacobian_galerkin_eq_sum_eulerDiscreteJac hωBase hN hK, Finset.sum_eq_single A]
    · rw [Finset.sum_eq_single i]
      · simp [δd]
      · intro i' _ hi'; simp [δd, hi']
      · simp
    · intro A' _ hA'; simp [δd, hA']
    · simp
  rw [hfun_eq, ← hjac_eq]; exact hcont

/-- Discrete Newton-Raphson iterate update $\lambda^{(n+1)} = \lambda^{(n)} + d\lambda^{(n)}$.
-/
def eulerNewtonUpdate {n : ℕ} (d dd : Fin n → Fin 3 → ℝ) : Fin n → Fin 3 → ℝ := d + dd

/-- Definitional expansion of `eulerNewtonUpdate`. -/
theorem eulerNewtonUpdate_def {n : ℕ} (d dd : Fin n → Fin 3 → ℝ) :
    eulerNewtonUpdate d dd = d + dd := by rfl

/-- Coordinate evaluation of `eulerNewtonUpdate`. -/
@[simp, grind =]
theorem eulerNewtonUpdate_apply {n : ℕ} (d dd : Fin n → Fin 3 → ℝ) (A : Fin n) (i : Fin 3) :
    eulerNewtonUpdate d dd A i = d A i + dd A i := by rfl

/-- Infinity-norm stopping criterion for Newton-Raphson convergence. -/
def eulerIncrementMaxNorm {n : ℕ} [NeZero n] (dNext dCurr : Fin n → Fin 3 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin 3 ↦ |dNext p.1 p.2 - dCurr p.1 p.2|)

/-- Definitional expansion of `eulerIncrementMaxNorm`. -/
theorem eulerIncrementMaxNorm_def {n : ℕ} [NeZero n] (dNext dCurr : Fin n → Fin 3 → ℝ) :
    eulerIncrementMaxNorm dNext dCurr = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin n × Fin 3 ↦ |dNext p.1 p.2 - dCurr p.1 p.2|) := by rfl

/-- Evaluation of `eulerIncrementMaxNorm`. -/
@[simp, grind =]
theorem eulerIncrementMaxNorm_apply {n : ℕ} [NeZero n] (dNext dCurr : Fin n → Fin 3 → ℝ) :
    eulerIncrementMaxNorm dNext dCurr = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin n × Fin 3 ↦ |dNext p.1 p.2 - dCurr p.1 p.2|) := by rfl

/-- Coordinatewise bound by `eulerIncrementMaxNorm`. -/
theorem abs_sub_le_eulerIncrementMaxNorm {n : ℕ} [NeZero n]
    (dNext dCurr : Fin n → Fin 3 → ℝ) (A : Fin n) (j : Fin 3) :
    |dNext A j - dCurr A j| ≤ eulerIncrementMaxNorm dNext dCurr := by
  rw [eulerIncrementMaxNorm_def]
  exact Finset.le_sup' (fun p : Fin n × Fin 3 ↦ |dNext p.1 p.2 - dCurr p.1 p.2|)
    (Finset.mem_univ (A, j))

/-- Nonnegativity of `eulerIncrementMaxNorm`. -/
theorem eulerIncrementMaxNorm_nonneg {n : ℕ} [NeZero n] (dNext dCurr : Fin n → Fin 3 → ℝ) :
    0 ≤ eulerIncrementMaxNorm dNext dCurr :=
  (abs_nonneg (dNext 0 0 - dCurr 0 0)).trans (abs_sub_le_eulerIncrementMaxNorm dNext dCurr 0 0)

/-- Stopping-criterion norm of one Newton update `eulerNewtonUpdate d dd`. -/
theorem eulerIncrementMaxNorm_newtonUpdate {n : ℕ} [NeZero n] (d dd : Fin n → Fin 3 → ℝ) :
    eulerIncrementMaxNorm (eulerNewtonUpdate d dd) d = eulerIncrementMaxNorm dd 0 := by
  simp [eulerNewtonUpdate_def]

/-- Characterization of vanishing increment norm `eulerIncrementMaxNorm dNext dCurr = 0`. -/
theorem eulerIncrementMaxNorm_eq_zero_iff {n : ℕ} [NeZero n]
    {dNext dCurr : Fin n → Fin 3 → ℝ} :
    eulerIncrementMaxNorm dNext dCurr = 0 ↔ dNext = dCurr := by
  constructor
  · intro h0; ext A j
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      (h0 ▸ abs_sub_le_eulerIncrementMaxNorm dNext dCurr A j))
  · rintro rfl
    refine le_antisymm ?_ (eulerIncrementMaxNorm_nonneg dNext dNext)
    rw [eulerIncrementMaxNorm_def]; exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ by simp

/-- Characterization of the tolerance stopping condition `eulerIncrementMaxNorm dNext dCurr < tol`.
-/
theorem eulerIncrementMaxNorm_lt_iff {n : ℕ} [NeZero n]
    {dNext dCurr : Fin n → Fin 3 → ℝ} {tol : ℝ} :
    eulerIncrementMaxNorm dNext dCurr < tol ↔ ∀ A j, |dNext A j - dCurr A j| < tol := by
  rw [eulerIncrementMaxNorm_def, Finset.sup'_lt_iff]
  exact ⟨fun h A j ↦ h (A, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- **Constrained Galerkin Newton-step equivalence:** solving $J_{ij}^{AB}\,dd^B_j = -R_i^A$ on
`free : Set (Fin n × Fin 3)` is equivalent to vanishing of the linearized Galerkin weak residual
$R[\lambda; \delta\lambda] + J[d\lambda; \delta\lambda] = 0$ for all $\delta d$ supported on
`free`. -/
theorem eulerNewtonStep_iff_galerkin_linearized_zero
    {n : ℕ} {I : Fin 3 → ℝ} {ν a T : ℝ} {ω₀ : Fin 3 → ℝ}
    {ωBase : ℝ → Fin 3 → ℝ} {N : Fin n → ℝ → ℝ} {d dd : Fin n → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A))
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (eulerGalerkinField N d t)).det)
    (free : Set (Fin n × Fin 3)) :
    (∀ p ∈ free,
      ∑ B : Fin n, ∑ j : Fin 3, eulerDiscreteJac I ν a T ωBase N d p.1 p.2 B j * dd B j =
        -eulerDiscreteRes I ν a T ω₀ ωBase N d p.1 p.2) ↔
      ∀ δd : Fin n → Fin 3 → ℝ, (∀ A i, (A, i) ∉ free → δd A i = 0) →
        eulerWeakResidual I ν T ω₀
          (fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
            (deriv (eulerGalerkinField N d) t))
          (eulerGalerkinField N δd) +
        eulerJacobian I ν a T ωBase
          (eulerGalerkinField N d) (eulerGalerkinField N dd)
          (eulerGalerkinField N δd) = 0 := by
  classical
  have hsum : ∀ δd : Fin n → Fin 3 → ℝ,
      eulerWeakResidual I ν T ω₀
          (fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
            (deriv (eulerGalerkinField N d) t))
          (eulerGalerkinField N δd) +
        eulerJacobian I ν a T ωBase
          (eulerGalerkinField N d) (eulerGalerkinField N dd)
          (eulerGalerkinField N δd) =
        ∑ A : Fin n, ∑ i : Fin 3,
          δd A i * (eulerDiscreteRes I ν a T ω₀ ωBase N d A i +
            ∑ B : Fin n, ∑ j : Fin 3,
              eulerDiscreteJac I ν a T ωBase N d A i B j * dd B j) := fun δd ↦ by
    rw [eulerWeakResidual_galerkin_eq_sum_eulerDiscreteRes hωBase hN hK,
      eulerJacobian_galerkin_eq_sum_eulerDiscreteJac hωBase hN hK, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]; ring
  constructor
  · intro hsolve δd hzero; rw [hsum δd]
    refine Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hmem : (A, i) ∈ free
    · rw [hsolve (A, i) hmem, add_neg_cancel, mul_zero]
    · rw [hzero A i hmem, zero_mul]
  · intro hweak p hp
    let δd : Fin n → Fin 3 → ℝ := fun A i ↦ if (A, i) = p then 1 else 0
    have hzero : ∀ A i, (A, i) ∉ free → δd A i = 0 := fun A i hnot ↦ by
      simp only [δd, ite_eq_right_iff]; rintro rfl; exact False.elim (hnot hp)
    have hval := hweak δd hzero
    rw [hsum δd, Finset.sum_eq_single p.1] at hval
    · rw [Finset.sum_eq_single p.2] at hval
      · simp only [δd, Prod.mk.eta, ↓reduceIte, one_mul] at hval; linarith
      · intro i _ hi; simp [δd, Prod.ext_iff, hi]
      · simp
    · intro A _ hA; exact Finset.sum_eq_zero fun i _ ↦ by simp [δd, Prod.ext_iff, hA]
    · simp

/-- Terminal-node Dirichlet specialization of `eulerNewtonStep_iff_galerkin_linearized_zero`. -/
theorem eulerNewtonStep_dirichletTerminal_iff
    {n : ℕ} {I : Fin 3 → ℝ} {ν a T : ℝ} {ω₀ : Fin 3 → ℝ}
    {ωBase : ℝ → Fin 3 → ℝ} {N : Fin n → ℝ → ℝ} {d dd : Fin n → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hN : ∀ A : Fin n, ContDiff ℝ 1 (N A))
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (eulerGalerkinField N d t)).det)
    (A_T : Fin n) (hNT : ∀ A : Fin n, N A T = if A = A_T then 1 else 0) :
    (∀ A : Fin n, A ≠ A_T → ∀ i : Fin 3,
      ∑ B : Fin n, ∑ j : Fin 3, eulerDiscreteJac I ν a T ωBase N d A i B j * dd B j =
        -eulerDiscreteRes I ν a T ω₀ ωBase N d A i) ↔
      ∀ δd : Fin n → Fin 3 → ℝ, (∀ i : Fin 3, δd A_T i = 0) →
        eulerGalerkinField N δd T = 0 ∧
          eulerWeakResidual I ν T ω₀
            (fun t ↦ eulerDtP I ν a (ωBase t) (eulerGalerkinField N d t)
              (deriv (eulerGalerkinField N d) t))
            (eulerGalerkinField N δd) +
          eulerJacobian I ν a T ωBase
            (eulerGalerkinField N d) (eulerGalerkinField N dd)
            (eulerGalerkinField N δd) = 0 := by
  have heq := eulerNewtonStep_iff_galerkin_linearized_zero
    (I := I) (ν := ν) (a := a) (T := T) (ω₀ := ω₀) (dd := dd) hωBase hN hK
    {p : Fin n × Fin 3 | p.1 ≠ A_T}
  have hvanish : ∀ δd : Fin n → Fin 3 → ℝ, (∀ i : Fin 3, δd A_T i = 0) →
      eulerGalerkinField N δd T = 0 := fun δd hδ ↦ by
    ext i; rw [eulerGalerkinField_apply]
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    rw [hNT A]; split_ifs with hA
    · subst hA; simp [hδ i]
    · simp
  constructor
  · intro hsolve δd hδ
    refine ⟨hvanish δd hδ, heq.mp ?_ δd fun A i hnot ↦ ?_⟩
    · rintro ⟨A, i⟩ hA; exact hsolve A hA i
    · simp only [Set.mem_ofPred_eq, not_not] at hnot; subst hnot; exact hδ i
  · intro hweak A hA i
    refine heq.mpr (fun δd hzero ↦ ?_) (A, i) hA
    exact (hweak δd fun k ↦ hzero A_T k (by simp)).2

end DiscreteGalerkinNewton

/-! ### 3. Algorithm 1 Stage-Wise Constant Base-State Initialization -/

section StageWiseInitialization

private lemma intervalIntegral_sub_right (T : ℝ) : (∫ t in (0 : ℝ)..T, (T - t)) = T ^ 2 / 2 := by
  have hprim : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s : ℝ ↦ -(T - s) ^ 2 / 2) (T - t) t := fun t _ ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
      ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
    refine (((hsub.pow 2).neg).div_const (2 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]; ring

/-- Invertibility of $\mathbb{K}(I, a, 0) = a I_3$ whenever $a \neq 0$. -/
theorem isUnit_det_eulerDualMatrix_zero {I : Fin 3 → ℝ} {a : ℝ} (ha : a ≠ 0) :
    IsUnit (eulerDualMatrix I a 0).det := by
  rw [det_eulerDualMatrix_zero]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero 3 ha)

/-- Stage initialization consistency at $\lambda \equiv 0$ and
$\tilde{\omega} \equiv \omega_0^{(s)}$. -/
theorem eulerDtP_stage_init {I : Fin 3 → ℝ} {ν a : ℝ} (ha : a ≠ 0)
    (ω₀_stage : Fin 3 → ℝ) (t : ℝ) :
    eulerDtP I ν a ((fun _ : ℝ ↦ ω₀_stage) t) ((0 : ℝ → Fin 3 → ℝ) t)
      (deriv (0 : ℝ → Fin 3 → ℝ) t) = ω₀_stage := by
  rw [deriv_zero_fun]; exact eulerDtP_zero_zero ha ω₀_stage

/-- Discrete Galerkin stage initialization consistency at $d = 0$ and $a \neq 0$. -/
theorem eulerDtP_galerkin_zero {n : ℕ} {I : Fin 3 → ℝ} {ν a : ℝ} (ha : a ≠ 0)
    (ω₀_stage : Fin 3 → ℝ) (N : Fin n → ℝ → ℝ) (t : ℝ) :
    eulerDtP I ν a ((fun _ : ℝ ↦ ω₀_stage) t)
      (eulerGalerkinField N 0 t) (deriv (eulerGalerkinField N 0) t) = ω₀_stage := by
  rw [eulerGalerkinField_zero]; exact eulerDtP_stage_init ha ω₀_stage t

/-- Integration-by-parts reduction of the stage-initial continuum weak residual. -/
theorem stage_init_weakResidual_eq {I : Fin 3 → ℝ} {ν T : ℝ}
    (ω₀_stage : Fin 3 → ℝ) {δlam : ℝ → Fin 3 → ℝ}
    (hδ : ContDiff ℝ 1 δlam) (hδT : δlam T = 0) :
    eulerWeakResidual I ν T ω₀_stage (fun _ ↦ ω₀_stage) δlam =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
        δlam t i *
          (eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) +
            ν * I i * ω₀_stage i) := by
  have hδ' : ∀ t : ℝ, HasDerivAt δlam (deriv δlam t) t := fun t ↦
    (hδ.differentiable one_ne_zero t).hasDerivAt
  have hδ'_cont := continuous_deriv_of_contDiff_one' hδ
  have h1_int : IntervalIntegrable
      (fun t ↦ ∑ i : Fin 3, -I i * ω₀_stage i * deriv δlam t i) MeasureTheory.volume 0 T :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp hδ'_cont)).intervalIntegrable 0 T
  have h2_int : IntervalIntegrable
      (fun t ↦ ∑ i : Fin 3, δlam t i *
        (eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) + ν * I i * ω₀_stage i))
      MeasureTheory.volume 0 T :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp hδ.continuous).mul continuous_const).intervalIntegrable 0 T
  let F : ℝ → ℝ := fun t ↦ -∑ i : Fin 3, I i * ω₀_stage i * δlam t i
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (∑ i : Fin 3, -I i * ω₀_stage i * deriv δlam t i) t := fun t ↦ by
    have hδc := hasDerivAt_pi.mp (hδ' t)
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin 3, I i * ω₀_stage i * δlam s i)
        (∑ i : Fin 3, I i * ω₀_stage i * deriv δlam t i) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hδc i).const_mul (I i * ω₀_stage i)
    refine hsum.neg.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hibp : (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, -I i * ω₀_stage i * deriv δlam t i) =
      ∑ i : Fin 3, I i * ω₀_stage i * δlam 0 i := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t) h1_int]
    dsimp only [F]; rw [hδT]; simp
  rw [eulerWeakResidual_def]
  have hsplit : (∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
      (-I i * ω₀_stage i * deriv δlam t i +
        δlam t i * eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) +
        ν * I i * δlam t i * ω₀_stage i)) =
      (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, -I i * ω₀_stage i * deriv δlam t i) +
      (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, δlam t i *
        (eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) + ν * I i * ω₀_stage i)) := by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hibp]; ring

/-- DtP version of `stage_init_weakResidual_eq` at zero dual field $\lambda \equiv 0$ ($a \neq 0$).
-/
theorem stage_init_dtp_weakResidual_eq {I : Fin 3 → ℝ} {ν a T : ℝ} (ha : a ≠ 0)
    (ω₀_stage : Fin 3 → ℝ) {δlam : ℝ → Fin 3 → ℝ}
    (hδ : ContDiff ℝ 1 δlam) (hδT : δlam T = 0) :
    eulerWeakResidual I ν T ω₀_stage
        (fun t ↦ eulerDtP I ν a ((fun _ : ℝ ↦ ω₀_stage) t)
          ((0 : ℝ → Fin 3 → ℝ) t) (deriv (0 : ℝ → Fin 3 → ℝ) t)) δlam =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
        δlam t i *
          (eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) +
            ν * I i * ω₀_stage i) := by
  have hω : (fun t ↦ eulerDtP I ν a ((fun _ : ℝ ↦ ω₀_stage) t)
      ((0 : ℝ → Fin 3 → ℝ) t) (deriv (0 : ℝ → Fin 3 → ℝ) t)) = fun _ ↦ ω₀_stage :=
    funext (eulerDtP_stage_init ha ω₀_stage)
  rw [hω]; exact stage_init_weakResidual_eq ω₀_stage hδ hδT

/-- Equilibrium characterization of constant solutions to `IsDampedEulerSolution`. -/
theorem isDampedEulerSolution_const_iff (I : Fin 3 → ℝ) (ν : ℝ) (ω₀_stage : Fin 3 → ℝ) :
    IsDampedEulerSolution I ν (fun _ : ℝ ↦ ω₀_stage) ↔
      ∀ i : Fin 3,
        eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) + ν * I i * ω₀_stage i = 0 := by
  rw [isDampedEulerSolution_iff]
  constructor
  · rintro ⟨ω', hω', heq⟩ i
    have hzero : ω' 0 = 0 := (hω' 0).unique (hasDerivAt_const (0 : ℝ) ω₀_stage)
    simpa [hzero] using heq 0 i
  · intro heq; exact ⟨0, fun t ↦ hasDerivAt_const t ω₀_stage, fun _ i ↦ by simpa using heq i⟩

/-- **Stage-initial equilibrium equivalence:** for $0 < T$, the initial stage weak residual at
$\hat{\omega} \equiv \omega_0^{(s)}$ vanishes for all $C^1$ test fields with $\delta\lambda(T) = 0$
iff $\omega_0^{(s)}$ is a stationary equilibrium of the damped Euler ODE. -/
theorem stage_init_weakResidual_eq_zero_iff {I : Fin 3 → ℝ} {ν T : ℝ}
    (hT : 0 < T) (ω₀_stage : Fin 3 → ℝ) :
    (∀ δlam : ℝ → Fin 3 → ℝ, ContDiff ℝ 1 δlam → δlam T = 0 →
        eulerWeakResidual I ν T ω₀_stage (fun _ ↦ ω₀_stage) δlam = 0) ↔
      ∀ i : Fin 3,
        eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) + ν * I i * ω₀_stage i = 0 := by
  constructor
  · intro hweak i
    let δlam : ℝ → Fin 3 → ℝ := fun t ↦ Pi.single i (T - t)
    have hδ_smooth : ContDiff ℝ 1 δlam := contDiff_pi.mpr fun j ↦ by
      by_cases hij : j = i
      · subst hij; simpa [δlam] using (contDiff_const.sub contDiff_id)
      · simpa [δlam, Pi.single_eq_of_ne hij] using contDiff_const
    have hδT : δlam T = 0 := by simp [δlam]
    have hw := hweak δlam hδ_smooth hδT
    rw [stage_init_weakResidual_eq ω₀_stage hδ_smooth hδT] at hw
    let r : ℝ :=
      eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) + ν * I i * ω₀_stage i
    have hterm : ∀ t : ℝ, (∑ j : Fin 3,
        δlam t j * (eulerCoeff I j * (ω₀_stage (j + 1) * ω₀_stage (j + 2)) +
          ν * I j * ω₀_stage j)) = r * (T - t) := fun t ↦ by
      simp only [δlam, r]; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hterm t), intervalIntegral.integral_const_mul,
      intervalIntegral_sub_right T, mul_eq_zero] at hw
    exact hw.resolve_right (by positivity)
  · intro heq δlam hδ hδT
    rw [stage_init_weakResidual_eq ω₀_stage hδ hδT]
    have hint0 : ∀ t : ℝ, (∑ i : Fin 3,
        δlam t i * (eulerCoeff I i * (ω₀_stage (i + 1) * ω₀_stage (i + 2)) +
          ν * I i * ω₀_stage i)) = 0 := fun t ↦
      Finset.sum_eq_zero fun i _ ↦ by rw [heq i, mul_zero]
    rw [intervalIntegral.integral_congr (fun t _ ↦ hint0 t), intervalIntegral.integral_zero]

/-- DtP version of `stage_init_weakResidual_eq_zero_iff` for $a \neq 0$ and $0 < T$. -/
theorem stage_init_dtp_weakResidual_eq_zero_iff {I : Fin 3 → ℝ} {ν a T : ℝ}
    (ha : a ≠ 0) (hT : 0 < T) (ω₀_stage : Fin 3 → ℝ) :
    (∀ δlam : ℝ → Fin 3 → ℝ, ContDiff ℝ 1 δlam → δlam T = 0 →
        eulerWeakResidual I ν T ω₀_stage
          (fun t ↦ eulerDtP I ν a ((fun _ : ℝ ↦ ω₀_stage) t)
            ((0 : ℝ → Fin 3 → ℝ) t) (deriv (0 : ℝ → Fin 3 → ℝ) t)) δlam = 0) ↔
      IsDampedEulerSolution I ν (fun _ : ℝ ↦ ω₀_stage) := by
  have hω : (fun t ↦ eulerDtP I ν a ((fun _ : ℝ ↦ ω₀_stage) t)
      ((0 : ℝ → Fin 3 → ℝ) t) (deriv (0 : ℝ → Fin 3 → ℝ) t)) = fun _ ↦ ω₀_stage :=
    funext (eulerDtP_stage_init ha ω₀_stage)
  rw [hω, stage_init_weakResidual_eq_zero_iff hT ω₀_stage,
    ← isDampedEulerSolution_const_iff I ν ω₀_stage]

/-- Non-vacuity and nontriviality benchmark: on $I = [1, 2, 3]$, $\omega_0 = [1, 0, 3]$, $\nu = 0$,
$a = 1$, and a 2-node linear Lagrange mesh on $[0, T]$ ($0 < T$), all regularity, nodal Kronecker,
and Hessian invertibility hypotheses hold jointly at $\lambda = 0$, while the stage-1 initial
weak residual against $\delta\lambda(t) = (0, T - t, 0)^\top$ equals $-3 T^2 \neq 0$. -/
theorem example1_stage_init_nontrivial_and_linear_fe_mesh {T : ℝ} (hT : 0 < T) :
    let N : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 - t / T, fun t ↦ t / T]
    let δlam : ℝ → Fin 3 → ℝ := fun t ↦ Pi.single 1 (T - t)
    (∀ A : Fin 2, ContDiff ℝ 1 (N A)) ∧
      (∀ A : Fin 2, N A 0 = if A = 0 then 1 else 0) ∧
      (∀ A : Fin 2, N A T = if A = 1 then 1 else 0) ∧
      (∀ t ∈ Set.uIcc 0 T,
        IsUnit (eulerDualMatrix example1Inertia 1 (eulerGalerkinField N 0 t)).det) ∧
      eulerDtP example1Inertia 0 1 example1Init
        (eulerGalerkinField N 0 0) (deriv (eulerGalerkinField N 0) 0) = example1Init ∧
      ContDiff ℝ 1 δlam ∧ δlam T = 0 ∧
      eulerWeakResidual example1Inertia 0 T example1Init
        (fun t ↦ eulerDtP example1Inertia 0 1 example1Init
          (eulerGalerkinField N 0 t) (deriv (eulerGalerkinField N 0) t)) δlam =
        -(3 * T ^ 2) ∧
      -(3 * T ^ 2) ≠ 0 := by
  intro N δlam
  have hN : ∀ A : Fin 2, ContDiff ℝ 1 (N A) := fun A ↦ by
    fin_cases A
    · exact contDiff_const.sub (contDiff_id.div_const T)
    · exact contDiff_id.div_const T
  have hN0 : ∀ A : Fin 2, N A 0 = if A = 0 then 1 else 0 := fun A ↦ by fin_cases A <;> simp [N]
  have hNT : ∀ A : Fin 2, N A T = if A = 1 then 1 else 0 := fun A ↦ by
    fin_cases A <;> simp [N, div_self hT.ne']
  have hK : ∀ t ∈ Set.uIcc 0 T,
      IsUnit (eulerDualMatrix example1Inertia 1 (eulerGalerkinField N 0 t)).det := fun t _ ↦ by
    rw [eulerGalerkinField_zero]; exact isUnit_det_eulerDualMatrix_zero one_ne_zero
  have hdtp : ∀ t : ℝ, eulerDtP example1Inertia 0 1 example1Init
      (eulerGalerkinField N 0 t) (deriv (eulerGalerkinField N 0) t) = example1Init :=
    eulerDtP_galerkin_zero one_ne_zero example1Init N
  have hδ : ContDiff ℝ 1 δlam := contDiff_pi.mpr fun j ↦ by
    fin_cases j
    · simpa [δlam] using contDiff_const
    · simpa [δlam] using contDiff_const.sub contDiff_id
    · simpa [δlam] using contDiff_const
  have hδT : δlam T = 0 := by simp [δlam]
  have hres : eulerWeakResidual example1Inertia 0 T example1Init
      (fun t ↦ eulerDtP example1Inertia 0 1 example1Init
        (eulerGalerkinField N 0 t) (deriv (eulerGalerkinField N 0) t)) δlam =
      -(3 * T ^ 2) := by
    simp only [hdtp]
    rw [stage_init_weakResidual_eq example1Init hδ hδT]
    have hsum : ∀ t : ℝ, (∑ i : Fin 3,
        δlam t i * (eulerCoeff example1Inertia i * (example1Init (i + 1) * example1Init (i + 2)) +
          0 * example1Inertia i * example1Init i)) = -(6 : ℝ) * (T - t) := fun t ↦ by
      simp only [δlam, Fin.sum_univ_three, Pi.single_apply, example1Inertia_def, example1Init_def,
        eulerCoeff_zero, eulerCoeff_one, eulerCoeff_two]
      norm_num; ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hsum t), intervalIntegral.integral_const_mul,
      intervalIntegral_sub_right T]
    ring
  refine ⟨hN, hN0, hNT, hK, hdtp 0, hδ, hδT, hres, neg_ne_zero.mpr (by positivity)⟩

/-- Benchmark counterexample to the printed Kronecker subscript `\delta_{i0}` in Subsection 5.3
`\label{eq:euler_resi_discrete}` (line 880): on Subsection 5.3.1 Example 1 ($I = [1, 2, 3]$,
$\omega_0 = [1, 0, 3]$, $\nu = 0$, $a = 1$, $\tilde{\omega} \equiv \omega_0$, $d = 0$) and the
2-node linear Lagrange mesh $N = [1 - t/T, t/T]$ on $[0, T]$ ($0 < T$), the homogeneous-terminal
test variation $\delta d_{0, 2} = 1$ ($\delta\lambda(T) = 0$) has zero continuum weak residual
`eulerWeakResidual` (and zero repaired `eulerDiscreteRes` contraction), whereas both literal
contractions `paperEulerDiscreteResOneIdx` and `paperEulerDiscreteResZeroIdx` evaluate to
$9 \neq 0$, and `paperEulerDiscreteResZeroIdx` also differs from `eulerDiscreteRes` at terminal
node $(A = 1, i = 0)$. -/
theorem paperEulerDiscreteRes_galerkin_counterexample {T : ℝ} (hT : 0 < T) :
    let N : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 - t / T, fun t ↦ t / T]
    let ωBase : ℝ → Fin 3 → ℝ := fun _ ↦ example1Init
    let δd : Fin 2 → Fin 3 → ℝ := fun A i ↦ if A = 0 ∧ i = 2 then 1 else 0
    eulerGalerkinField N δd T = 0 ∧
      eulerWeakResidual example1Inertia 0 T example1Init
        (fun t ↦ eulerDtP example1Inertia 0 1 (ωBase t)
          (eulerGalerkinField N 0 t) (deriv (eulerGalerkinField N 0) t))
        (eulerGalerkinField N δd) = 0 ∧
      (∑ A : Fin 2, ∑ i : Fin 3,
        δd A i * paperEulerDiscreteResOneIdx example1Inertia 0 1 T ωBase N 0 A i) = 9 ∧
      (∑ A : Fin 2, ∑ i : Fin 3,
        δd A i * paperEulerDiscreteResZeroIdx example1Inertia 0 1 T example1Init ωBase N 0 A i) =
          9 ∧
      paperEulerDiscreteResZeroIdx example1Inertia 0 1 T example1Init ωBase N 0 1 0 ≠
        eulerDiscreteRes example1Inertia 0 1 T example1Init ωBase N 0 1 0 := by
  intro N ωBase δd
  have hN : ∀ A : Fin 2, ContDiff ℝ 1 (N A) := fun A ↦ by
    fin_cases A
    · exact contDiff_const.sub (contDiff_id.div_const T)
    · exact contDiff_id.div_const T
  have hK : ∀ t ∈ Set.uIcc 0 T,
      IsUnit (eulerDualMatrix example1Inertia 1 (eulerGalerkinField N 0 t)).det := fun t _ ↦ by
    rw [eulerGalerkinField_zero]; exact isUnit_det_eulerDualMatrix_zero one_ne_zero
  have hdtp : ∀ t : ℝ, eulerDtP example1Inertia 0 1 (ωBase t)
      (eulerGalerkinField N 0 t) (deriv (eulerGalerkinField N 0) t) = example1Init :=
    eulerDtP_galerkin_zero one_ne_zero example1Init N
  have hδT : eulerGalerkinField N δd T = 0 := by
    ext i
    rw [eulerGalerkinField_single N 0 2 T, Pi.zero_apply]
    by_cases hi : i = 2 <;> simp [N, hi, div_self hT.ne']
  have hweak : eulerWeakResidual example1Inertia 0 T example1Init
      (fun t ↦ eulerDtP example1Inertia 0 1 (ωBase t)
        (eulerGalerkinField N 0 t) (deriv (eulerGalerkinField N 0) t))
      (eulerGalerkinField N δd) = 0 := by
    simp only [hdtp]
    rw [stage_init_weakResidual_eq example1Init (contDiff_eulerGalerkinField hN δd) hδT]
    have hsum : ∀ t : ℝ, (∑ i : Fin 3,
        eulerGalerkinField N δd t i *
          (eulerCoeff example1Inertia i * (example1Init (i + 1) * example1Init (i + 2)) +
            0 * example1Inertia i * example1Init i)) = 0 := fun t ↦ by
      rw [eulerGalerkinField_single N 0 2 t]
      simp [Pi.single_apply, example1Init_def]
    rw [intervalIntegral.integral_congr (fun t _ ↦ hsum t), intervalIntegral.integral_zero]
  have hgal := eulerWeakResidual_galerkin_eq_sum_eulerDiscreteRes
    (I := example1Inertia) (ν := 0) (a := 1) (T := T) (ω₀ := example1Init)
    (ωBase := ωBase) (N := N) (d := 0) (δd := δd) (continuous_const : Continuous ωBase) hN hK
  have hsum_δd : ∀ f : Fin 2 → Fin 3 → ℝ,
      (∑ A : Fin 2, ∑ i : Fin 3, δd A i * f A i) = f 0 2 := fun f ↦ by
    simp [δd, Fin.sum_univ_three]
  have hres02 : eulerDiscreteRes example1Inertia 0 1 T example1Init ωBase N 0 0 2 = 0 := by
    linarith [hweak, hgal, hsum_δd (eulerDiscreteRes example1Inertia 0 1 T example1Init ωBase N 0)]
  have hone02 : paperEulerDiscreteResOneIdx example1Inertia 0 1 T ωBase N 0 0 2 = 9 := by
    have hdiff : eulerDiscreteRes example1Inertia 0 1 T example1Init ωBase N 0 0 2 =
        paperEulerDiscreteResOneIdx example1Inertia 0 1 T ωBase N 0 0 2 - 9 := by
      rw [eulerDiscreteRes_def, paperEulerDiscreteResOneIdx_def]
      simp [N, example1Inertia_def, example1Init_def]
      norm_num
    linarith [hres02, hdiff]
  have hzero02 :
      paperEulerDiscreteResZeroIdx example1Inertia 0 1 T example1Init ωBase N 0 0 2 = 9 := by
    have hdiff0 : paperEulerDiscreteResZeroIdx example1Inertia 0 1 T example1Init ωBase N 0 0 2 =
        paperEulerDiscreteResOneIdx example1Inertia 0 1 T ωBase N 0 0 2 := by
      rw [paperEulerDiscreteResZeroIdx_def, paperEulerDiscreteResOneIdx_def]
      simp
    linarith [hone02, hdiff0]
  have hne10 : paperEulerDiscreteResZeroIdx example1Inertia 0 1 T example1Init ωBase N 0 1 0 ≠
      eulerDiscreteRes example1Inertia 0 1 T example1Init ωBase N 0 1 0 := by
    intro heq
    have hdiff : paperEulerDiscreteResZeroIdx example1Inertia 0 1 T example1Init ωBase N 0 1 0 -
        eulerDiscreteRes example1Inertia 0 1 T example1Init ωBase N 0 1 0 = -1 := by
      rw [paperEulerDiscreteResZeroIdx_def, eulerDiscreteRes_def]
      simp [N, example1Inertia_def, example1Init_def]
    linarith [heq, hdiff]
  exact ⟨hδT, hweak, (hsum_δd _).trans hone02, (hsum_δd _).trans hzero02, hne10⟩

end StageWiseInitialization

end Papers.arxiv_2304_09418
