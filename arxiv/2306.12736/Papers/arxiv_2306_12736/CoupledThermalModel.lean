module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Bünger, Roland Herzog, Andreas
   Naumann, and Martin Stoll, "Uncertainty Propagation of Initial Conditions in Thermal Models",
   arXiv:2306.12736 (v1), https://arxiv.org/abs/2306.12736. Original paper copyright (c) 2023
   Alexandra Bünger, Roland Herzog, Andreas Naumann, and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2306_12736.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Coupled Thermal PDEs, Galerkin Discretization, and Parameter-to-Observable Map

This module formalizes Section 2 (*Coupled Thermal Models*) of `arXiv:2306.12736v1` (*Uncertainty
Propagation of Initial Conditions in Thermal Models* by Alexandra Bünger, Roland Herzog, Andreas
Naumann, and Martin Stoll):

1. **Strong-to-Weak Coupled Heat PDE Derivation and Galerkin Semi-Discretization**:
   For a multi-component one-dimensional spatial thermal system on intervals $[a_i, b_i]$ with
   symmetric interface heat exchange $q_{\mathrm{c}} = \alpha^{(i, j)} (T^{(j)} - T^{(i)})$,
   environmental Robin flux $q_{\mathrm{env}} = \alpha_{\mathrm{env}} (T^{(i)} - T_{\mathrm{env}})$,
   and boundary heat sources $Q_{\mathrm{src}}(t)$, integration by parts derives the coupled
   variational weak formulation with interior conductive diffusion, environmental Robin boundary
   terms, symmetric interface jump bilinear terms, and ambient/source boundary forcing. For any
   `ThermalGalerkin` discretization, testing the discrete weak form against the global basis is
   proved equivalent to the semi-discrete matrix ODE $\mathcal{M}\dot{x}(t) = -\mathcal{K}x(t) +
   N u(t)$.
2. **Discrete-to-Continuous $L^2$ Mass Inner Product**:
   The global mass-weighted inner products `mInner g.massMatrix` and `mInner g.physMassMatrix` equal
   the sum over machine components of the continuous $L^2(\Omega^{(i)})$ inner products (and
   $\rho^{(i)} C_p^{(i)}$-weighted inner products) of the reconstructed finite-element temperature
   fields.
3. **Concrete Three-Component Linear Finite-Element Machine-Tool Model**:
   `coupledThreePartModel` instantiates `ThermalGalerkin` on three coupled components (machine bed,
   column, and spindle sledge) over genuine Lebesgue spaces $L^2((0, 1))$ and $C^1$ trial spaces
   with piecewise-linear nodal basis functions $\varphi_0(x) = 1 - x$, $\varphi_1(x) = x$, distinct
   positive conductivities and heat capacities, environmental Robin cooling, and two internal
   coupling interfaces, with 6 total degrees of freedom, explicit mass matrix entries (`1/3`
   diagonal, `1/6` off-diagonal), and symmetric positive definite mass, physical mass, and coupled
   stiffness matrices.
4. **Semi-Discrete ODE Initial-Value Problem Existence and Uniqueness**:
   When $\mathcal{M}$ is nonsingular and the input $u$ is continuous, the variation-of-constants
   trajectory `forwardTrajectory ℳ 𝒦 N u x0` is everywhere differentiable and is the unique
   differentiable solution of $\mathcal{M}\dot{x}(t) = -\mathcal{K}x(t) + N u(t)$, $x(0) = x_0$.
5. **Parameter-to-Observable Kronecker Sum and $M$-Weighted Hilbert-Space Adjoint**:
   Zero-input linearity, the standard-basis Kronecker-sum representation of `paramToObsMap`, and
   the characterization and uniqueness of $F^\natural = M^{-1} F^{\mathsf{T}}$ as the Hilbert-space
   adjoint of $F : \mathbb{R}_M^{n_x} \to \mathbb{R}^{m_o}$.

## Main declarations

* `Papers.«arxiv-2306.12736».interfaceHeatFlux`, `Papers.«arxiv-2306.12736».robinEnvHeatFlux`,
  `Papers.«arxiv-2306.12736».rodContactPoint`, `Papers.«arxiv-2306.12736».coupledRodBilinear`,
  `Papers.«arxiv-2306.12736».coupledRodForcing`, `Papers.«arxiv-2306.12736».weak_heat_component_1d`,
  `Papers.«arxiv-2306.12736».coupled_heat_strong_to_weak_1d`,
  `Papers.«arxiv-2306.12736».galerkin_variational_iff_ode`: 1D coupled thermal PDE strong-to-weak
  derivation and Galerkin semi-discretization equivalence.
* `Papers.«arxiv-2306.12736».mInner_massMatrix_eq_sum_inner`,
  `Papers.«arxiv-2306.12736».mInner_physMassMatrix_eq_sum_inner`,
  `Papers.«arxiv-2306.12736».mInner_stiffnessMatrix_eq_coupledForm`: discrete-to-continuous $L^2$
  inner product and bilinear form representations.
* `Papers.«arxiv-2306.12736».contDiffOneSubmodule`,
  `Papers.«arxiv-2306.12736».toUnitIntervalL2`, `Papers.«arxiv-2306.12736».p1HatBasis`,
  `Papers.«arxiv-2306.12736».coupledThreePartModel`,
  `Papers.«arxiv-2306.12736».card_dof_coupledThreePartModel`,
  `Papers.«arxiv-2306.12736».comp_massMatrix_diag_coupledThreePartModel`,
  `Papers.«arxiv-2306.12736».comp_massMatrix_offDiag_coupledThreePartModel`,
  `Papers.«arxiv-2306.12736».posDef_massMatrix_coupledThreePartModel`,
  `Papers.«arxiv-2306.12736».posDef_physMassMatrix_coupledThreePartModel`,
  `Papers.«arxiv-2306.12736».posDef_stiffnessMatrix_coupledThreePartModel`: concrete 3-component
  $P_1$ finite-element machine-tool model on $L^2((0, 1))$ and positive definiteness theorems.
* `Papers.«arxiv-2306.12736».hasDerivAt_forwardTrajectory`,
  `Papers.«arxiv-2306.12736».differentiable_forwardTrajectory`,
  `Papers.«arxiv-2306.12736».mulVec_deriv_forwardTrajectory`,
  `Papers.«arxiv-2306.12736».eq_forwardTrajectory_of_ivp`,
  `Papers.«arxiv-2306.12736».existsUnique_semidiscrete_ivp`: semi-discrete ODE IVP existence and
  uniqueness.
* `Papers.«arxiv-2306.12736».forcedObsOffset_zero_input`,
  `Papers.«arxiv-2306.12736».paramToObsMap_zero_input`,
  `Papers.«arxiv-2306.12736».paramToObsMap_eq_sum_single_mul`,
  `Papers.«arxiv-2306.12736».hilbertAdjointParamToObs`,
  `Papers.«arxiv-2306.12736».mInner_hilbertAdjointParamToObs`,
  `Papers.«arxiv-2306.12736».eq_hilbertAdjointParamToObs_of_forall_mInner`: parameter-to-observable
  Kronecker-sum expansion and $M$-weighted Hilbert-space adjoint characterization.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.12736v1`, Section 2):
* `\label{sec:the_thermo_elastic_problem}`, `\label{eq:WLG:ACW}`, `\label{eq:WLG:ACW:volume}`,
  `\label{eq:WLG:ACW:exchange}`, `\label{eq:WLG:ACW:environment}`, `\label{eq:WLG:ACW:source}`:
  `interfaceHeatFlux`, `robinEnvHeatFlux`, `rodContactPoint`, `coupledRodBilinear`,
  `coupledRodForcing`, `weak_heat_component_1d`, `coupled_heat_strong_to_weak_1d`,
  `nonneg_coupledRodBilinear_self`, `coupledThreePartModel`,
  `coupledForm_coupledThreePartModel_eq_coupledRodBilinear`.
* `\label{eq:mass_matrix}`: `mInner_massMatrix_eq_sum_inner`,
  `mInner_physMassMatrix_eq_sum_inner`, `comp_massMatrix_eq_integral_coupledThreePartModel`,
  `comp_massMatrix_diag_coupledThreePartModel`, `comp_massMatrix_offDiag_coupledThreePartModel`,
  `posDef_massMatrix_coupledThreePartModel`, `posDef_physMassMatrix_coupledThreePartModel`.
* `\label{eq:DGL}`, `\label{eq:DGL1}`, `\label{eq:DGL2}`, `\label{eq:DGL3}`:
  `galerkin_variational_iff_ode`, `posDef_stiffnessMatrix_coupledThreePartModel`,
  `hasDerivAt_forwardTrajectory`, `differentiable_forwardTrajectory`,
  `mulVec_deriv_forwardTrajectory`, `eq_forwardTrajectory_of_ivp`,
  `existsUnique_semidiscrete_ivp`, `existsUnique_galerkin_ivp`.
* `\label{eq:parameter_to_observables:continous}`: `forcedObsOffset_zero_input`,
  `paramToObsMap_zero_input`, `paramToObsMap_eq_sum_single_mul`.
* `\label{eq:adjoint_of_linearized_parameter-to-observable_map}`: `hilbertAdjointParamToObs`,
  `mInner_hilbertAdjointParamToObs`, `mInner_hilbertAdjointParamToObs_of_posDef`,
  `eq_hilbertAdjointParamToObs_of_forall_mInner`, `eq_hilbertAdjointParamToObs_of_posDef`.
-/

public section

open Matrix MeasureTheory Filter Topology
open scoped Kronecker RealInnerProductSpace Interval

namespace Papers.arxiv_2306_12736

attribute [local instance] ThermalComponent.instNormedH ThermalComponent.instInnerH
  ThermalComponent.instAddCommGroupV ThermalComponent.instModuleV
  ThermalComponent.instNormedGEnv ThermalComponent.instInnerGEnv
  ThermalInterface.instNormedG ThermalInterface.instInnerG

/-! ### 1. Strong-to-Weak Coupled Heat PDE Derivation and Galerkin Semi-Discretization -/

section StrongToWeakPDE

/-- Inward interface heat flux $q_{\mathrm{c}} = \alpha^{(i, j)} (T^{(j)} - T^{(i)})$ into
component $i$ from neighboring component $j$ across a thermal contact interface. -/
def interfaceHeatFlux (αc Ti Tj : ℝ) : ℝ :=
  αc * (Tj - Ti)

/-- Definitional unfolding of `interfaceHeatFlux`. -/
theorem interfaceHeatFlux_def (αc Ti Tj : ℝ) :
    interfaceHeatFlux αc Ti Tj = αc * (Tj - Ti) := by rfl

@[simp, grind =]
theorem interfaceHeatFlux_self (αc T : ℝ) :
    interfaceHeatFlux αc T T = 0 := by simp [interfaceHeatFlux_def]

/-- Conservation of conductive heat flux across a symmetric thermal interface
($\alpha^{(i, j)} = \alpha^{(j, i)}$): $q_{\mathrm{c}}^{(i, j)} + q_{\mathrm{c}}^{(j, i)} = 0$. -/
theorem interfaceHeatFlux_add_swap {αij αji : ℝ} (hα : αij = αji) (Ti Tj : ℝ) :
    interfaceHeatFlux αij Ti Tj + interfaceHeatFlux αji Tj Ti = 0 := by
  rw [interfaceHeatFlux_def, interfaceHeatFlux_def, hα]; ring

/-- Symmetrized jump identity for paired interface boundary terms under
$\alpha^{(i, j)} = \alpha^{(j, i)}$:
$-(q_{\mathrm{c}}^{(i, j)} v_i + q_{\mathrm{c}}^{(j, i)} v_j) =
\alpha^{(i, j)} (T_i - T_j) (v_i - v_j)$. -/
theorem neg_interfaceHeatFlux_mul_add_swap {αij αji : ℝ} (hα : αij = αji) (Ti Tj vi vj : ℝ) :
    -(interfaceHeatFlux αij Ti Tj * vi + interfaceHeatFlux αji Tj Ti * vj) =
      αij * (Ti - Tj) * (vi - vj) := by
  rw [interfaceHeatFlux_def, interfaceHeatFlux_def, hα]; ring

/-- Outward environmental convective cooling flux
$q_{\mathrm{env}} = \alpha_{\mathrm{env}} (T^{(i)} - T_{\mathrm{env}})$ across
$\Gamma_{\mathrm{env}}$. -/
def robinEnvHeatFlux (αEnv Ti Tenv : ℝ) : ℝ :=
  αEnv * (Ti - Tenv)

/-- Definitional unfolding of `robinEnvHeatFlux`. -/
theorem robinEnvHeatFlux_def (αEnv Ti Tenv : ℝ) :
    robinEnvHeatFlux αEnv Ti Tenv = αEnv * (Ti - Tenv) := by rfl

@[simp, grind =]
theorem robinEnvHeatFlux_self (αEnv T : ℝ) :
    robinEnvHeatFlux αEnv T T = 0 := by simp [robinEnvHeatFlux_def]

/-- Spatial contact coordinate on component `i` (`b i` when `onRight i j = true`, `a i` when
`onRight i j = false`) facing component `j` in a coupled 1D multi-rod geometry. -/
def rodContactPoint {ι : Type*} (a b : ι → ℝ) (onRight : ι → ι → Bool) (i j : ι) : ℝ :=
  if onRight i j then b i else a i

/-- Definitional unfolding of `rodContactPoint`. -/
theorem rodContactPoint_def {ι : Type*} (a b : ι → ℝ) (onRight : ι → ι → Bool) (i j : ι) :
    rodContactPoint a b onRight i j = if onRight i j then b i else a i := by rfl

@[simp, grind =]
theorem rodContactPoint_of_true {ι : Type*} (a b : ι → ℝ) {onRight : ι → ι → Bool} {i j : ι}
    (h : onRight i j = true) :
    rodContactPoint a b onRight i j = b i := by simp [rodContactPoint_def, h]

@[simp, grind =]
theorem rodContactPoint_of_false {ι : Type*} (a b : ι → ℝ) {onRight : ι → ι → Bool} {i j : ι}
    (h : onRight i j = false) :
    rodContactPoint a b onRight i j = a i := by simp [rodContactPoint_def, h]

/-- Coupled 1D spatial variational bilinear form combining per-component conductive diffusion
$\int_{a_i}^{b_i} \lambda^{(i)} \partial_x u^{(i)} \partial_x v^{(i)}\,\mathrm{d}x$, environmental
Robin boundary terms at $a_i$ and $b_i$, and the symmetric interface jump sum
$\frac{1}{2} \sum_{i, j} \alpha^{(i, j)} (u^{(i)} - u^{(j)})(v^{(i)} - v^{(j)})$. -/
noncomputable def coupledRodBilinear {ι : Type*} [Fintype ι]
    (a b lam αEnvLeft αEnvRight : ι → ℝ) (αc : ι → ι → ℝ) (onRight : ι → ι → Bool)
    (u v : ι → ℝ → ℝ) : ℝ :=
  (∑ i : ι,
    ((∫ x in (a i)..(b i), lam i * deriv (u i) x * deriv (v i) x) +
      αEnvLeft i * u i (a i) * v i (a i) +
      αEnvRight i * u i (b i) * v i (b i))) +
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
      αc i j *
        (u i (rodContactPoint a b onRight i j) - u j (rodContactPoint a b onRight j i)) *
        (v i (rodContactPoint a b onRight i j) - v j (rodContactPoint a b onRight j i))

/-- Definitional unfolding of `coupledRodBilinear`. -/
theorem coupledRodBilinear_def {ι : Type*} [Fintype ι]
    (a b lam αEnvLeft αEnvRight : ι → ℝ) (αc : ι → ι → ℝ) (onRight : ι → ι → Bool)
    (u v : ι → ℝ → ℝ) :
    coupledRodBilinear a b lam αEnvLeft αEnvRight αc onRight u v =
      (∑ i : ι,
        ((∫ x in (a i)..(b i), lam i * deriv (u i) x * deriv (v i) x) +
          αEnvLeft i * u i (a i) * v i (a i) +
          αEnvRight i * u i (b i) * v i (b i))) +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          αc i j *
            (u i (rodContactPoint a b onRight i j) - u j (rodContactPoint a b onRight j i)) *
            (v i (rodContactPoint a b onRight i j) - v j (rodContactPoint a b onRight j i)) := by
  rfl

@[simp, grind =]
theorem coupledRodBilinear_zero_right {ι : Type*} [Fintype ι]
    (a b lam αEnvLeft αEnvRight : ι → ℝ) (αc : ι → ι → ℝ) (onRight : ι → ι → Bool)
    (u : ι → ℝ → ℝ) :
    coupledRodBilinear a b lam αEnvLeft αEnvRight αc onRight u 0 = 0 := by
  simp [coupledRodBilinear_def]

/-- Boundary forcing linear functional on test tuples `v` induced by ambient environmental Robin
exchange $\alpha_{\mathrm{env}} T_{\mathrm{env}} v^{(i)}$ and external boundary heat inflow
$Q_{\mathrm{src}}(t) v^{(i)}$. -/
def coupledRodForcing {ι : Type*} [Fintype ι]
    (a b αEnvLeft αEnvRight : ι → ℝ) (Tenv : ℝ) (qSrcLeft qSrcRight : ι → ℝ → ℝ)
    (t : ℝ) (v : ι → ℝ → ℝ) : ℝ :=
  ∑ i : ι,
    ((αEnvLeft i * Tenv + qSrcLeft i t) * v i (a i) +
      (αEnvRight i * Tenv + qSrcRight i t) * v i (b i))

/-- Definitional unfolding of `coupledRodForcing`. -/
theorem coupledRodForcing_def {ι : Type*} [Fintype ι]
    (a b αEnvLeft αEnvRight : ι → ℝ) (Tenv : ℝ) (qSrcLeft qSrcRight : ι → ℝ → ℝ)
    (t : ℝ) (v : ι → ℝ → ℝ) :
    coupledRodForcing a b αEnvLeft αEnvRight Tenv qSrcLeft qSrcRight t v =
      ∑ i : ι,
        ((αEnvLeft i * Tenv + qSrcLeft i t) * v i (a i) +
          (αEnvRight i * Tenv + qSrcRight i t) * v i (b i)) := by rfl

@[simp, grind =]
theorem coupledRodForcing_zero {ι : Type*} [Fintype ι]
    (a b αEnvLeft αEnvRight : ι → ℝ) (Tenv : ℝ) (qSrcLeft qSrcRight : ι → ℝ → ℝ) (t : ℝ) :
    coupledRodForcing a b αEnvLeft αEnvRight Tenv qSrcLeft qSrcRight t 0 = 0 := by
  simp [coupledRodForcing_def]

/-- Nonnegativity of the coupled 1D spatial thermal bilinear form `coupledRodBilinear u u` when
intervals satisfy `a i < b i` and conductivities and exchange coefficients are nonnegative. -/
theorem nonneg_coupledRodBilinear_self {ι : Type*} [Fintype ι]
    {a b lam αEnvLeft αEnvRight : ι → ℝ} {αc : ι → ι → ℝ} (onRight : ι → ι → Bool)
    (hab : ∀ i : ι, a i < b i) (hlam : ∀ i : ι, 0 < lam i)
    (hαLeft : ∀ i : ι, 0 ≤ αEnvLeft i) (hαRight : ∀ i : ι, 0 ≤ αEnvRight i)
    (hαc : ∀ i j : ι, 0 ≤ αc i j) (u : ι → ℝ → ℝ) :
    0 ≤ coupledRodBilinear a b lam αEnvLeft αEnvRight αc onRight u u := by
  rw [coupledRodBilinear_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (mul_nonneg (by norm_num) ?_)
  · refine add_nonneg (add_nonneg ?_ ?_) ?_
    · refine intervalIntegral.integral_nonneg (hab i).le fun x _ ↦ ?_
      nlinarith [hlam i, mul_self_nonneg (deriv (u i) x)]
    · nlinarith [hαLeft i, mul_self_nonneg (u i (a i))]
    · nlinarith [hαRight i, mul_self_nonneg (u i (b i))]
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    nlinarith [hαc i j,
      mul_self_nonneg (u i (rodContactPoint a b onRight i j) -
        u j (rodContactPoint a b onRight j i))]

/-- Single-component 1D strong-to-weak integration-by-parts identity: if a spatially $C^2$
temperature profile $T$ satisfies $\rho C_p \partial_t T(t, x) - \lambda \partial_x^2 T(t, x) = 0$
on $(a, b)$ with $a < b$, then against every $C^1$ test function $v$,
$\int_a^b \rho C_p \partial_t T(t, x) v(x)\,\mathrm{d}x +
\int_a^b \lambda \partial_x T(t, x) \partial_x v(x)\,\mathrm{d}x =
\lambda \partial_x T(t, b) v(b) - \lambda \partial_x T(t, a) v(a)$. -/
theorem weak_heat_component_1d {a b ρ cp lam t : ℝ} (hab : a < b)
    {T : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hT_reg : ContDiff ℝ 2 (T t)) (hv_reg : ContDiff ℝ 1 v)
    (h_pde : ∀ x ∈ Set.Ioo a b,
      ρ * cp * deriv (fun s ↦ T s x) t - lam * deriv (deriv (T t)) x = 0) :
    (∫ x in a..b, ρ * cp * deriv (fun s ↦ T s x) t * v x) +
        (∫ x in a..b, lam * deriv (T t) x * deriv v x) =
      lam * deriv (T t) b * v b - lam * deriv (T t) a * v a := by
  have hT_c1 : ContDiff ℝ 1 (deriv (T t)) := by simpa using hT_reg.deriv' (n := 1)
  have hT'_diff : Differentiable ℝ (deriv (T t)) := (contDiff_one_iff_deriv.mp hT_c1).1
  have hT''_cont : Continuous (deriv (deriv (T t))) := hT_c1.continuous_deriv_one
  have hv_diff : Differentiable ℝ v := (contDiff_one_iff_deriv.mp hv_reg).1
  have hv'_cont : Continuous (deriv v) := hv_reg.continuous_deriv_one
  have h_congr :
      (∫ x in a..b, ρ * cp * deriv (fun s ↦ T s x) t * v x) =
        ∫ x in a..b, lam * deriv (deriv (T t)) x * v x := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp [sub_eq_zero.mp (h_pde x hx)]
  rw [h_congr]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x ↦ lam * deriv (T t) x) (u' := fun x ↦ lam * deriv (deriv (T t)) x)
    (v := v) (v' := deriv v) (a := a) (b := b)
    (fun x _ ↦ (hT'_diff x).hasDerivAt.const_mul lam)
    (fun x _ ↦ (hv_diff x).hasDerivAt)
    ((continuous_const.mul hT''_cont).intervalIntegrable a b)
    (hv'_cont.intervalIntegrable a b)
  linarith

/-- Strong-to-weak variational derivation for a multi-component 1D coupled spatial thermal system:
if $T^{(i)}(t, \cdot) \in C^2(\mathbb{R})$ solves the interior heat equation
$\rho^{(i)} C_p^{(i)} \partial_t T^{(i)}(t, x) - \lambda^{(i)} \partial_x^2 T^{(i)}(t, x) = 0$ on
$(a_i, b_i)$ ($a_i < b_i$) subject to outward-normal boundary fluxes given by symmetric interface
exchange ($\alpha^{(i, j)} = \alpha^{(j, i)}$), environmental Robin cooling, and external heat
sources, then $T$ satisfies the coupled variational weak identity against all $C^1$ test tuples
$v$. -/
theorem coupled_heat_strong_to_weak_1d {ι : Type*} [Fintype ι]
    {a b ρ cp lam αEnvLeft αEnvRight : ι → ℝ} {αc : ι → ι → ℝ}
    {onRight : ι → ι → Bool} {Tenv : ℝ} {qSrcLeft qSrcRight : ι → ℝ → ℝ}
    {T : ι → ℝ → ℝ → ℝ} {v : ι → ℝ → ℝ} {t : ℝ}
    (hab : ∀ i : ι, a i < b i)
    (hαc_symm : ∀ i j : ι, αc i j = αc j i)
    (hT_reg : ∀ i : ι, ContDiff ℝ 2 (T i t))
    (hv_reg : ∀ i : ι, ContDiff ℝ 1 (v i))
    (h_pde : ∀ i : ι, ∀ x ∈ Set.Ioo (a i) (b i),
      ρ i * cp i * deriv (fun s ↦ T i s x) t - lam i * deriv (deriv (T i t)) x = 0)
    (h_bc_left : ∀ i : ι,
      -(lam i * deriv (T i t) (a i)) =
        (∑ j : ι, if onRight i j = false then
            interfaceHeatFlux (αc i j) (T i t (a i)) (T j t (rodContactPoint a b onRight j i))
          else 0) -
          robinEnvHeatFlux (αEnvLeft i) (T i t (a i)) Tenv +
          qSrcLeft i t)
    (h_bc_right : ∀ i : ι,
      lam i * deriv (T i t) (b i) =
        (∑ j : ι, if onRight i j = true then
            interfaceHeatFlux (αc i j) (T i t (b i)) (T j t (rodContactPoint a b onRight j i))
          else 0) -
          robinEnvHeatFlux (αEnvRight i) (T i t (b i)) Tenv +
          qSrcRight i t) :
    (∑ i : ι, ∫ x in (a i)..(b i), ρ i * cp i * deriv (fun s ↦ T i s x) t * v i x) +
        coupledRodBilinear a b lam αEnvLeft αEnvRight αc onRight (fun i ↦ T i t) v =
      coupledRodForcing a b αEnvLeft αEnvRight Tenv qSrcLeft qSrcRight t v := by
  have hsum_ibp :
      (∑ i : ι, ∫ x in (a i)..(b i), ρ i * cp i * deriv (fun s ↦ T i s x) t * v i x) +
          ∑ i : ι, ∫ x in (a i)..(b i), lam i * deriv (T i t) x * deriv (v i) x =
        ∑ i : ι, ((lam i * deriv (T i t) (b i)) * v i (b i) +
          (-(lam i * deriv (T i t) (a i))) * v i (a i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linarith [weak_heat_component_1d (hab i) (hT_reg i) (hv_reg i) (h_pde i)]
  have h_bd_expand :
      ∑ i : ι, ((lam i * deriv (T i t) (b i)) * v i (b i) +
          (-(lam i * deriv (T i t) (a i))) * v i (a i)) =
        coupledRodForcing a b αEnvLeft αEnvRight Tenv qSrcLeft qSrcRight t v -
          (∑ i : ι, (αEnvLeft i * T i t (a i) * v i (a i) +
            αEnvRight i * T i t (b i) * v i (b i))) +
          ∑ i : ι, ∑ j : ι,
            interfaceHeatFlux (αc i j) (T i t (rodContactPoint a b onRight i j))
              (T j t (rodContactPoint a b onRight j i)) *
              v i (rodContactPoint a b onRight i j) := by
    rw [coupledRodForcing_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_bc_right i, h_bc_left i]
    have h_inner :
        (∑ j : ι, if onRight i j = true then
            interfaceHeatFlux (αc i j) (T i t (b i)) (T j t (rodContactPoint a b onRight j i))
          else 0) * v i (b i) +
          (∑ j : ι, if onRight i j = false then
            interfaceHeatFlux (αc i j) (T i t (a i)) (T j t (rodContactPoint a b onRight j i))
          else 0) * v i (a i) =
          ∑ j : ι,
            interfaceHeatFlux (αc i j) (T i t (rodContactPoint a b onRight i j))
              (T j t (rodContactPoint a b onRight j i)) *
              v i (rodContactPoint a b onRight i j) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases hside : onRight i j <;> simp [rodContactPoint_def, hside]
    rw [robinEnvHeatFlux_def, robinEnvHeatFlux_def]
    linarith [h_inner]
  have h_symm_jump :
      -(∑ i : ι, ∑ j : ι,
          interfaceHeatFlux (αc i j) (T i t (rodContactPoint a b onRight i j))
            (T j t (rodContactPoint a b onRight j i)) *
            v i (rodContactPoint a b onRight i j)) =
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          αc i j *
            (T i t (rodContactPoint a b onRight i j) -
              T j t (rodContactPoint a b onRight j i)) *
            (v i (rodContactPoint a b onRight i j) -
              v j (rodContactPoint a b onRight j i)) := by
    set S := ∑ i : ι, ∑ j : ι,
      interfaceHeatFlux (αc i j) (T i t (rodContactPoint a b onRight i j))
        (T j t (rodContactPoint a b onRight j i)) *
        v i (rodContactPoint a b onRight i j)
    have hS_swap : S = ∑ i : ι, ∑ j : ι,
        interfaceHeatFlux (αc j i) (T j t (rodContactPoint a b onRight j i))
          (T i t (rodContactPoint a b onRight i j)) *
          v j (rodContactPoint a b onRight j i) := by
      dsimp [S]; rw [Finset.sum_comm]
    have h2S : -(S + S) =
        ∑ i : ι, ∑ j : ι,
          αc i j *
            (T i t (rodContactPoint a b onRight i j) -
              T j t (rodContactPoint a b onRight j i)) *
            (v i (rodContactPoint a b onRight i j) -
              v j (rodContactPoint a b onRight j i)) := by
      nth_rw 2 [hS_swap]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦
        neg_interfaceHeatFlux_mul_add_swap (hαc_symm i j) _ _ _ _
    linarith
  rw [coupledRodBilinear_def]
  have hsplit :
      (∑ i : ι,
        ((∫ x in (a i)..(b i), lam i * deriv (T i t) x * deriv (v i) x) +
          αEnvLeft i * T i t (a i) * v i (a i) +
          αEnvRight i * T i t (b i) * v i (b i))) =
        (∑ i : ι, ∫ x in (a i)..(b i), lam i * deriv (T i t) x * deriv (v i) x) +
          ∑ i : ι, (αEnvLeft i * T i t (a i) * v i (a i) +
            αEnvRight i * T i t (b i) * v i (b i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hsum_ibp, h_bd_expand, h_symm_jump, hsplit]

/-- Galerkin semi-discretization equivalence: for any multi-component `ThermalGalerkin`
discretization `g`, input matrix `N`, input trajectory `u`, state trajectory `x`, and candidate
time-derivative vector `dxdt`, the discrete variational identity against every global basis function
`g.globalBasis p` holds if and only if the semi-discrete matrix ODE equation
`g.physMassMatrix *ᵥ dxdt = -(g.stiffnessMatrix *ᵥ x t) + N *ᵥ u t` holds. -/
theorem galerkin_variational_iff_ode {nu : Type*} [Fintype nu] (g : ThermalGalerkin)
    (N : Matrix g.Dof nu ℝ) (u : ℝ → nu → ℝ) (x : ℝ → g.Dof → ℝ) (dxdt : g.Dof → ℝ) (t : ℝ) :
    (∀ p : g.Dof,
        (g.physMassMatrix *ᵥ dxdt) p +
          g.coupledForm (∑ q : g.Dof, x t q • g.globalBasis q) (g.globalBasis p) =
        (N *ᵥ u t) p) ↔
      g.physMassMatrix *ᵥ dxdt = -(g.stiffnessMatrix *ᵥ x t) + N *ᵥ u t := by
  have hstiff : ∀ p : g.Dof,
      g.coupledForm (∑ q : g.Dof, x t q • g.globalBasis q) (g.globalBasis p) =
        (g.stiffnessMatrix *ᵥ x t) p := fun p ↦ by
    rw [g.stiffnessMatrix_def, Matrix.mulVec_galerkinStiffness_apply]
  constructor
  · intro h; ext p
    have hp := h p; rw [hstiff p] at hp
    simp only [Pi.add_apply, Pi.neg_apply]; linarith
  · intro h p
    have hp := congrFun h p
    simp only [Pi.add_apply, Pi.neg_apply] at hp
    rw [hstiff p]; linarith

end StrongToWeakPDE

/-! ### 2. Discrete-to-Continuous $L^2$ Mass Inner Product -/

section MassInnerProduct

private lemma dotProduct_mulVec_blockDiagonal'_Dof (g : ThermalGalerkin)
    (A : (i : Fin g.nComp) → Matrix (Fin (g.comp i).dof) (Fin (g.comp i).dof) ℝ)
    (c d : g.Dof → ℝ) :
    c ⬝ᵥ (Matrix.blockDiagonal' A *ᵥ d) =
      ∑ i : Fin g.nComp,
        (fun k ↦ c ⟨i, k⟩) ⬝ᵥ (A i *ᵥ fun l ↦ d ⟨i, l⟩) := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · exact fun j _ hji ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- The block-diagonal mass inner product `mInner g.massMatrix c d` equals the sum over machine
components `i` of the continuous $L^2(\Omega^{(i)})$ inner product of the reconstructed discrete
temperature fields `∑ k, c ⟨i, k⟩ • (g.comp i).Φ k` and `∑ l, d ⟨i, l⟩ • (g.comp i).Φ l`. -/
theorem mInner_massMatrix_eq_sum_inner (g : ThermalGalerkin) (c d : g.Dof → ℝ) :
    mInner g.massMatrix c d =
      ∑ i : Fin g.nComp,
        ⟪(g.comp i).ιL2 (∑ k : Fin (g.comp i).dof, c ⟨i, k⟩ • (g.comp i).Φ k),
          (g.comp i).ιL2 (∑ l : Fin (g.comp i).dof, d ⟨i, l⟩ • (g.comp i).Φ l)⟫ := by
  rw [mInner_def, g.massMatrix_def, dotProduct_mulVec_blockDiagonal'_Dof]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(g.comp i).massMatrix_def, Matrix.dotProduct_mulVec_gramMass, real_inner_comm]

/-- Self-inner-product norm identity: `mInner g.massMatrix c c` equals the sum of squared
$L^2(\Omega^{(i)})$ norms of the component finite-element fields. -/
theorem mInner_massMatrix_self_eq_sum_norm_sq (g : ThermalGalerkin) (c : g.Dof → ℝ) :
    mInner g.massMatrix c c =
      ∑ i : Fin g.nComp,
        ‖(g.comp i).ιL2 (∑ k : Fin (g.comp i).dof, c ⟨i, k⟩ • (g.comp i).Φ k)‖ ^ 2 := by
  rw [mInner_massMatrix_eq_sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _

/-- The block-diagonal physical heat-capacity mass inner product `mInner g.physMassMatrix c d`
equals the $\rho^{(i)} C_p^{(i)}$-weighted sum of component $L^2(\Omega^{(i)})$ inner products of
the reconstructed discrete temperature fields. -/
theorem mInner_physMassMatrix_eq_sum_inner (g : ThermalGalerkin) (c d : g.Dof → ℝ) :
    mInner g.physMassMatrix c d =
      ∑ i : Fin g.nComp,
        (g.comp i).ρ * (g.comp i).cp *
          ⟪(g.comp i).ιL2 (∑ k : Fin (g.comp i).dof, c ⟨i, k⟩ • (g.comp i).Φ k),
            (g.comp i).ιL2 (∑ l : Fin (g.comp i).dof, d ⟨i, l⟩ • (g.comp i).Φ l)⟫ := by
  rw [mInner_def, g.physMassMatrix_def, dotProduct_mulVec_blockDiagonal'_Dof]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(g.comp i).physMassMatrix_def, smul_mulVec, dotProduct_smul, smul_eq_mul,
    (g.comp i).massMatrix_def, Matrix.dotProduct_mulVec_gramMass, real_inner_comm]

/-- The stiffness-matrix bilinear form `mInner g.stiffnessMatrix c d` equals the global coupled
thermal bilinear form evaluated on the reconstructed global finite-element fields. -/
theorem mInner_stiffnessMatrix_eq_coupledForm (g : ThermalGalerkin) (c d : g.Dof → ℝ) :
    mInner g.stiffnessMatrix c d =
      g.coupledForm (∑ p : g.Dof, c p • g.globalBasis p)
        (∑ q : g.Dof, d q • g.globalBasis q) := by
  rw [mInner_def, g.stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
    g.isSymm_coupledForm]

end MassInnerProduct

/-! ### 3. Concrete Three-Component Linear Finite-Element Machine-Tool Model -/

section ConcreteThreePartModel

/-- Real submodule $C^1(\mathbb{R}, \mathbb{R})$ of continuously differentiable trial functions
serving as the concrete spatial function space on $[0, 1]$ for each machine-tool component. -/
def contDiffOneSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := { f : ℝ → ℝ | ContDiff ℝ 1 f }
  add_mem' {f g} hf hg := by
    change ContDiff ℝ 1 (fun x ↦ f x + g x)
    exact ContDiff.add hf hg
  zero_mem' := by
    change ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ))
    exact contDiff_const
  smul_mem' r f hf := by
    change ContDiff ℝ 1 ((fun _ : ℝ ↦ r) • f)
    exact ContDiff.smul contDiff_const hf

/-- Definitional unfolding of membership in `contDiffOneSubmodule`. -/
theorem contDiffOneSubmodule_def (f : ℝ → ℝ) :
    f ∈ contDiffOneSubmodule ↔ ContDiff ℝ 1 f := by
  exact Iff.rfl

@[simp, grind =]
theorem mem_contDiffOneSubmodule_iff (f : ℝ → ℝ) :
    f ∈ contDiffOneSubmodule ↔ ContDiff ℝ 1 f :=
  contDiffOneSubmodule_def f

/-- Every element of `contDiffOneSubmodule` is a $C^1$ real-valued function. -/
theorem contDiff_of_mem_contDiffOneSubmodule (u : contDiffOneSubmodule) :
    ContDiff ℝ 1 (u : ℝ → ℝ) :=
  (mem_contDiffOneSubmodule_iff (u : ℝ → ℝ)).mp u.2

/-- Square-integrability on `(0, 1)` of any continuous function `f : ℝ → ℝ`. -/
theorem memLp_unitInterval_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have _ : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

/-- Canonical linear $L^2((0, 1))$ inclusion mapping every $C^1$ trial function into
`Lp ℝ 2 (volume.restrict (Set.Ioo 0 1))`. -/
noncomputable def toUnitIntervalL2 :
    contDiffOneSubmodule →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) where
  toFun u :=
    (memLp_unitInterval_of_continuous
      (contDiff_of_mem_contDiffOneSubmodule u).continuous).toLp (u : ℝ → ℝ)
  map_add' u v :=
    MemLp.toLp_add
      (memLp_unitInterval_of_continuous (contDiff_of_mem_contDiffOneSubmodule u).continuous)
      (memLp_unitInterval_of_continuous (contDiff_of_mem_contDiffOneSubmodule v).continuous)
  map_smul' c u := by
    simpa using MemLp.toLp_const_smul c
      (memLp_unitInterval_of_continuous (contDiff_of_mem_contDiffOneSubmodule u).continuous)

/-- Definitional unfolding of `toUnitIntervalL2`. -/
theorem toUnitIntervalL2_def (u : contDiffOneSubmodule) :
    toUnitIntervalL2 u =
      (memLp_unitInterval_of_continuous
        (contDiff_of_mem_contDiffOneSubmodule u).continuous).toLp (u : ℝ → ℝ) := by rfl

/-- The $L^2((0, 1))$ inner product of `toUnitIntervalL2 u` and `toUnitIntervalL2 v` equals the
interval integral $\int_0^1 u(x) v(x)\,\mathrm{d}x$. -/
@[simp, grind =]
theorem inner_toUnitIntervalL2 (u v : contDiffOneSubmodule) :
    ⟪toUnitIntervalL2 u, toUnitIntervalL2 v⟫ =
      ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  rw [toUnitIntervalL2_def, toUnitIntervalL2_def, L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hu :=
    (memLp_unitInterval_of_continuous
      (contDiff_of_mem_contDiffOneSubmodule u).continuous).coeFn_toLp
  have hv :=
    (memLp_unitInterval_of_continuous
      (contDiff_of_mem_contDiffOneSubmodule v).continuous).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hxu hxv
  simp [hxu, hxv, mul_comm]

/-- Standard nodal linear ($P_1$) finite-element hat basis on $[0, 1]$:
$\varphi_0(x) = 1 - x$ and $\varphi_1(x) = x$. -/
def p1HatBasis : Fin 2 → contDiffOneSubmodule
  | ⟨0, _⟩ => ⟨fun x ↦ 1 - x, by
      rw [mem_contDiffOneSubmodule_iff]
      exact ContDiff.sub contDiff_const contDiff_id⟩
  | ⟨1, _⟩ => ⟨fun x ↦ x, by
      rw [mem_contDiffOneSubmodule_iff]
      exact contDiff_id⟩

/-- Definitional unfolding of `p1HatBasis`. -/
theorem p1HatBasis_def :
    p1HatBasis = fun
      | ⟨0, _⟩ => ⟨fun x ↦ 1 - x, by
          rw [mem_contDiffOneSubmodule_iff]
          exact ContDiff.sub contDiff_const contDiff_id⟩
      | ⟨1, _⟩ => ⟨fun x ↦ x, by
          rw [mem_contDiffOneSubmodule_iff]
          exact contDiff_id⟩ := by rfl

@[simp, grind =]
theorem p1HatBasis_zero_apply (x : ℝ) :
    (p1HatBasis 0 : ℝ → ℝ) x = 1 - x := by rfl

@[simp, grind =]
theorem p1HatBasis_one_apply (x : ℝ) :
    (p1HatBasis 1 : ℝ → ℝ) x = x := by rfl

private lemma integral_p1_zero_zero :
    ∫ x in (0 : ℝ)..1, (1 - x) * (1 - x) = 1 / 3 := by
  have hderiv : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun y : ℝ ↦ y - y * y + y * y * y / 3) ((1 - x) * (1 - x)) x := by
    intro x _
    have h2 : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    have h3 : HasDerivAt (fun y : ℝ ↦ y * y * y) ((1 * x + x * 1) * x + (x * x) * 1) x :=
      h2.mul (hasDerivAt_id x)
    exact (((hasDerivAt_id x).sub h2).add (h3.div_const 3)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x) * (1 - x)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num

private lemma integral_p1_zero_one :
    ∫ x in (0 : ℝ)..1, (1 - x) * x = 1 / 6 := by
  have hderiv : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun y : ℝ ↦ y * y / 2 - y * y * y / 3) ((1 - x) * x) x := by
    intro x _
    have h2 : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    have h3 : HasDerivAt (fun y : ℝ ↦ y * y * y) ((1 * x + x * 1) * x + (x * x) * 1) x :=
      h2.mul (hasDerivAt_id x)
    exact ((h2.div_const 2).sub (h3.div_const 3)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x) * x) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num

private lemma integral_p1_one_one :
    ∫ x in (0 : ℝ)..1, x * x = 1 / 3 := by
  have hderiv : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun y : ℝ ↦ y * y * y / 3) (x * x) x := by
    intro x _
    have h2 : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    have h3 : HasDerivAt (fun y : ℝ ↦ y * y * y) ((1 * x + x * 1) * x + (x * x) * 1) x :=
      h2.mul (hasDerivAt_id x)
    exact (h3.div_const 3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * x) volume 0 1 :=
    (continuous_id.mul continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num

/-- Linear independence of the $P_1$ nodal basis `p1HatBasis`. -/
theorem linearIndependent_p1HatBasis : LinearIndependent ℝ p1HatBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h0 : ((∑ i : Fin 2, c i • p1HatBasis i : contDiffOneSubmodule) : ℝ → ℝ) 0 = 0 := by
    rw [hc]; rfl
  have h1 : ((∑ i : Fin 2, c i • p1HatBasis i : contDiffOneSubmodule) : ℝ → ℝ) 1 = 0 := by
    rw [hc]; rfl
  rw [Fin.sum_univ_two] at h0 h1
  change c 0 * (p1HatBasis 0 : ℝ → ℝ) 0 + c 1 * (p1HatBasis 1 : ℝ → ℝ) 0 = 0 at h0
  change c 0 * (p1HatBasis 0 : ℝ → ℝ) 1 + c 1 * (p1HatBasis 1 : ℝ → ℝ) 1 = 0 at h1
  rw [p1HatBasis_zero_apply, p1HatBasis_one_apply] at h0 h1
  fin_cases k
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith

/-- Injectivity of `toUnitIntervalL2` restricted to `Submodule.span ℝ (Set.range p1HatBasis)`. -/
theorem injective_toUnitIntervalL2_p1HatBasis :
    Function.Injective
      (toUnitIntervalL2.domRestrict (Submodule.span ℝ (Set.range p1HatBasis))) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨w, hw⟩ hker
  have hw0 : toUnitIntervalL2 w = 0 := by simpa using hker
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  have hinner : ⟪toUnitIntervalL2 (∑ i : Fin 2, c i • p1HatBasis i),
      toUnitIntervalL2 (∑ i : Fin 2, c i • p1HatBasis i)⟫ = 0 := by
    rw [hw0, inner_zero_left]
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, inner_toUnitIntervalL2, inner_toUnitIntervalL2, inner_toUnitIntervalL2,
    inner_toUnitIntervalL2] at hinner
  have h01 :
      (∫ x in (0 : ℝ)..1, (p1HatBasis 0 : ℝ → ℝ) x * (p1HatBasis 1 : ℝ → ℝ) x) = 1 / 6 :=
    integral_p1_zero_one
  have h10 :
      (∫ x in (0 : ℝ)..1, (p1HatBasis 1 : ℝ → ℝ) x * (p1HatBasis 0 : ℝ → ℝ) x) = 1 / 6 := by
    simpa [mul_comm] using integral_p1_zero_one
  have h00 :
      (∫ x in (0 : ℝ)..1, (p1HatBasis 0 : ℝ → ℝ) x * (p1HatBasis 0 : ℝ → ℝ) x) = 1 / 3 :=
    integral_p1_zero_zero
  have h11 :
      (∫ x in (0 : ℝ)..1, (p1HatBasis 1 : ℝ → ℝ) x * (p1HatBasis 1 : ℝ → ℝ) x) = 1 / 3 :=
    integral_p1_one_one
  rw [h00, h01, h10, h11] at hinner
  have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0 + c 1), sq_nonneg (c 0), sq_nonneg (c 1)]
  have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0 + c 1), sq_nonneg (c 0), sq_nonneg (c 1)]
  ext x; simp [Fin.sum_univ_two, hc0, hc1]

/-- One-dimensional conductive diffusion bilinear form
$(u, v) \mapsto \int_0^1 \lambda u'(x) v'(x)\,\mathrm{d}x$ on `contDiffOneSubmodule`. -/
noncomputable def rodDiffForm (lam : ℝ) :
    contDiffOneSubmodule →ₗ[ℝ] contDiffOneSubmodule →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x in (0 : ℝ)..1, lam * deriv (u : ℝ → ℝ) x * deriv (v : ℝ → ℝ) x)
    (fun u₁ u₂ v ↦ by
      have hu₁c := contDiff_of_mem_contDiffOneSubmodule u₁
      have hu₂c := contDiff_of_mem_contDiffOneSubmodule u₂
      have hvc := contDiff_of_mem_contDiffOneSubmodule v
      have hu₁ : Differentiable ℝ (u₁ : ℝ → ℝ) := (contDiff_one_iff_deriv.mp hu₁c).1
      have hu₂ : Differentiable ℝ (u₂ : ℝ → ℝ) := (contDiff_one_iff_deriv.mp hu₂c).1
      have hi₁ : IntervalIntegrable
          (fun x ↦ lam * deriv (u₁ : ℝ → ℝ) x * deriv (v : ℝ → ℝ) x) volume 0 1 :=
        ((continuous_const.mul hu₁c.continuous_deriv_one).mul
          hvc.continuous_deriv_one).intervalIntegrable 0 1
      have hi₂ : IntervalIntegrable
          (fun x ↦ lam * deriv (u₂ : ℝ → ℝ) x * deriv (v : ℝ → ℝ) x) volume 0 1 :=
        ((continuous_const.mul hu₂c.continuous_deriv_one).mul
          hvc.continuous_deriv_one).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_add hi₁ hi₂]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      change lam * deriv ((u₁ : ℝ → ℝ) + (u₂ : ℝ → ℝ)) x * deriv (v : ℝ → ℝ) x = _
      rw [deriv_add (hu₁ x) (hu₂ x)]; ring)
    (fun r u v ↦ by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      change lam * deriv (r • (u : ℝ → ℝ)) x * deriv (v : ℝ → ℝ) x = _
      rw [deriv_const_smul r ((contDiff_one_iff_deriv.mp
        (contDiff_of_mem_contDiffOneSubmodule u)).1 x), smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      have huc := contDiff_of_mem_contDiffOneSubmodule u
      have hv₁c := contDiff_of_mem_contDiffOneSubmodule v₁
      have hv₂c := contDiff_of_mem_contDiffOneSubmodule v₂
      have hv₁ : Differentiable ℝ (v₁ : ℝ → ℝ) := (contDiff_one_iff_deriv.mp hv₁c).1
      have hv₂ : Differentiable ℝ (v₂ : ℝ → ℝ) := (contDiff_one_iff_deriv.mp hv₂c).1
      have hi₁ : IntervalIntegrable
          (fun x ↦ lam * deriv (u : ℝ → ℝ) x * deriv (v₁ : ℝ → ℝ) x) volume 0 1 :=
        ((continuous_const.mul huc.continuous_deriv_one).mul
          hv₁c.continuous_deriv_one).intervalIntegrable 0 1
      have hi₂ : IntervalIntegrable
          (fun x ↦ lam * deriv (u : ℝ → ℝ) x * deriv (v₂ : ℝ → ℝ) x) volume 0 1 :=
        ((continuous_const.mul huc.continuous_deriv_one).mul
          hv₂c.continuous_deriv_one).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_add hi₁ hi₂]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      change lam * deriv (u : ℝ → ℝ) x * deriv ((v₁ : ℝ → ℝ) + (v₂ : ℝ → ℝ)) x = _
      rw [deriv_add (hv₁ x) (hv₂ x)]; ring)
    (fun r u v ↦ by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      change lam * deriv (u : ℝ → ℝ) x * deriv (r • (v : ℝ → ℝ)) x = _
      rw [deriv_const_smul r ((contDiff_one_iff_deriv.mp
        (contDiff_of_mem_contDiffOneSubmodule v)).1 x), smul_eq_mul]
      ring)

/-- Definitional unfolding of `rodDiffForm`. -/
theorem rodDiffForm_def (lam : ℝ) (u v : contDiffOneSubmodule) :
    rodDiffForm lam u v =
      ∫ x in (0 : ℝ)..1, lam * deriv (u : ℝ → ℝ) x * deriv (v : ℝ → ℝ) x := by rfl

@[simp, grind =]
theorem rodDiffForm_apply (lam : ℝ) (u v : contDiffOneSubmodule) :
    rodDiffForm lam u v =
      ∫ x in (0 : ℝ)..1, lam * deriv (u : ℝ → ℝ) x * deriv (v : ℝ → ℝ) x := by rfl

/-- Boundary point-evaluation trace map `u ↦ u(x₀)` on `contDiffOneSubmodule`. -/
def evalTrace (x₀ : ℝ) : contDiffOneSubmodule →ₗ[ℝ] ℝ where
  toFun u := (u : ℝ → ℝ) x₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `evalTrace`. -/
theorem evalTrace_def (x₀ : ℝ) (u : contDiffOneSubmodule) :
    evalTrace x₀ u = (u : ℝ → ℝ) x₀ := by rfl

@[simp, grind =]
theorem evalTrace_apply (x₀ : ℝ) (u : contDiffOneSubmodule) :
    evalTrace x₀ u = (u : ℝ → ℝ) x₀ := by rfl

/-- Single 1D $P_1$ thermal component on $(0, 1)$ with material parameters `ρ`, `cp`, `lam` and
environmental Robin cooling at `x = 0` with coefficient `αEnv`. -/
noncomputable def mkP1RodComponent (ρ cp lam αEnv : ℝ) (hρ : 0 < ρ) (hcp : 0 < cp)
    (hlam : 0 < lam) (hαEnv : 0 ≤ αEnv) : ThermalComponent where
  H := Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))
  V := contDiffOneSubmodule
  ιL2 := toUnitIntervalL2
  dof := 2
  Φ := p1HatBasis
  basisLI := linearIndependent_p1HatBasis
  injOnSpan := injective_toUnitIntervalL2_p1HatBasis
  ρ := ρ
  cp := cp
  ρ_pos := hρ
  cp_pos := hcp
  diffForm := rodDiffForm lam
  diffForm_symm u v := by
    rw [rodDiffForm_def, rodDiffForm_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  diffForm_nonneg u := by
    rw [rodDiffForm_def]
    refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
    nlinarith [mul_self_nonneg (deriv (u : ℝ → ℝ) x)]
  GEnv := ℝ
  traceEnv := evalTrace 0
  αEnv := αEnv
  αEnv_nonneg := hαEnv

/-- Definitional unfolding of `mkP1RodComponent`. -/
theorem mkP1RodComponent_def (ρ cp lam αEnv : ℝ) (hρ : 0 < ρ) (hcp : 0 < cp)
    (hlam : 0 < lam) (hαEnv : 0 ≤ αEnv) :
    (mkP1RodComponent ρ cp lam αEnv hρ hcp hlam hαEnv).dof = 2 := by rfl

/-- Three distinct machine-tool components (0: bed, 1: column, 2: spindle sledge) with distinct
positive densities `1, 2, 3`, heat capacities `2, 3, 4`, and conductivities `1, 2, 3`, and
positive environmental cooling `αEnv = 1` at the outer boundary `x = 0` of component 0. -/
noncomputable def threePartComp : Fin 3 → ThermalComponent
  | ⟨0, _⟩ => mkP1RodComponent 1 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | ⟨1, _⟩ => mkP1RodComponent 2 3 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | ⟨2, _⟩ => mkP1RodComponent 3 4 3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `threePartComp` at component 0. -/
theorem threePartComp_zero_αEnv : (threePartComp 0).αEnv = 1 := by rfl

/-- Two internal thermal interfaces coupling bed↔column (`0 ↔ 1`, `αCoupling = 1`) and
column↔spindle sledge (`1 ↔ 2`, `αCoupling = 2`) by evaluating `u(1)` on the left and `v(0)` on
the right. -/
noncomputable def threePartIface : Fin 2 → ThermalInterface threePartComp
  | ⟨0, _⟩ =>
    { left := 0, right := 1, G := ℝ, traceLeft := evalTrace 1, traceRight := evalTrace 0,
      αCoupling := 1, αCoupling_nonneg := by norm_num }
  | ⟨1, _⟩ =>
    { left := 1, right := 2, G := ℝ, traceLeft := evalTrace 1, traceRight := evalTrace 0,
      αCoupling := 2, αCoupling_nonneg := by norm_num }

/-- Definitional unfolding of `threePartIface` coupling coefficient on interface 0. -/
theorem threePartIface_zero_αCoupling : (threePartIface 0).αCoupling = 1 := by rfl

/-- Concrete 3-component (bed, column, spindle sledge) piecewise-linear finite-element
`ThermalGalerkin` machine-tool model on $L^2((0, 1))$ with 2 internal coupling interfaces and
environmental Robin cooling. -/
noncomputable def coupledThreePartModel : ThermalGalerkin where
  nComp := 3
  nIface := 2
  comp := threePartComp
  iface := threePartIface

/-- Definitional unfolding of `coupledThreePartModel`. -/
theorem coupledThreePartModel_def :
    coupledThreePartModel =
      { nComp := 3, nIface := 2, comp := threePartComp, iface := threePartIface } := by rfl

/-- Total spatial degree-of-freedom count of `coupledThreePartModel` is $3 \times 2 = 6$. -/
theorem card_dof_coupledThreePartModel :
    Fintype.card coupledThreePartModel.Dof = 6 := by
  change Fintype.card (Σ i : Fin 3, Fin (threePartComp i).dof) = 6
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  rfl

/-- Every component mass matrix entry of `coupledThreePartModel` equals the exact $L^2((0, 1))$
integral $\int_0^1 \varphi_k(x) \varphi_l(x)\,\mathrm{d}x$. -/
theorem comp_massMatrix_eq_integral_coupledThreePartModel
    (i : Fin coupledThreePartModel.nComp)
    (k : Fin (coupledThreePartModel.comp i).dof)
    (l : Fin (coupledThreePartModel.comp i).dof) :
    (coupledThreePartModel.comp i).massMatrix k l =
      ∫ x in (0 : ℝ)..1,
        (p1HatBasis (Fin.cast (by fin_cases i <;> rfl) k) : ℝ → ℝ) x *
          (p1HatBasis (Fin.cast (by fin_cases i <;> rfl) l) : ℝ → ℝ) x := by
  fin_cases i <;>
    · rw [ThermalComponent.massMatrix_apply]
      change ⟪toUnitIntervalL2 (p1HatBasis l), toUnitIntervalL2 (p1HatBasis k)⟫ = _
      rw [real_inner_comm, inner_toUnitIntervalL2]
      rfl

/-- Diagonal entries of each component $P_1$ mass matrix in `coupledThreePartModel` equal `1 / 3`.
-/
theorem comp_massMatrix_diag_coupledThreePartModel
    (i : Fin coupledThreePartModel.nComp)
    (k : Fin (coupledThreePartModel.comp i).dof) :
    (coupledThreePartModel.comp i).massMatrix k k = 1 / 3 := by
  rw [comp_massMatrix_eq_integral_coupledThreePartModel]
  generalize Fin.cast _ k = m
  fin_cases m
  · exact integral_p1_zero_zero
  · exact integral_p1_one_one

/-- Off-diagonal entries of each component $P_1$ mass matrix in `coupledThreePartModel` equal
`1 / 6`. -/
theorem comp_massMatrix_offDiag_coupledThreePartModel
    (i : Fin coupledThreePartModel.nComp)
    {k l : Fin (coupledThreePartModel.comp i).dof} (hkl : k ≠ l) :
    (coupledThreePartModel.comp i).massMatrix k l = 1 / 6 := by
  rw [comp_massMatrix_eq_integral_coupledThreePartModel]
  have hcast : ∀ (m n : Fin 2), m ≠ n →
      ∫ x in (0 : ℝ)..1, (p1HatBasis m : ℝ → ℝ) x * (p1HatBasis n : ℝ → ℝ) x = 1 / 6 := by
    intro m n hmn
    fin_cases m <;> fin_cases n
    · exact absurd rfl hmn
    · exact integral_p1_zero_one
    · simpa [mul_comm] using integral_p1_zero_one
    · exact absurd rfl hmn
  exact hcast _ _ fun heq ↦ hkl (Fin.ext (by simpa using congrArg Fin.val heq))

/-- Symmetric positive definiteness of the global $L^2$ mass matrix of `coupledThreePartModel`. -/
theorem posDef_massMatrix_coupledThreePartModel :
    coupledThreePartModel.massMatrix.PosDef :=
  coupledThreePartModel.posDef_massMatrix

/-- Symmetric positive definiteness of the global physical heat-capacity mass matrix of
`coupledThreePartModel`. -/
theorem posDef_physMassMatrix_coupledThreePartModel :
    coupledThreePartModel.physMassMatrix.PosDef :=
  coupledThreePartModel.posDef_physMassMatrix

private lemma rodDiffForm_linear_combo (lam c₀ c₁ : ℝ) :
    rodDiffForm lam (c₀ • p1HatBasis 0 + c₁ • p1HatBasis 1)
        (c₀ • p1HatBasis 0 + c₁ • p1HatBasis 1) =
      lam * (c₁ - c₀) ^ 2 := by
  rw [rodDiffForm_apply]
  have hderiv : ∀ x : ℝ,
      deriv ((c₀ • p1HatBasis 0 + c₁ • p1HatBasis 1 : contDiffOneSubmodule) : ℝ → ℝ) x =
        c₁ - c₀ := by
    intro x
    have hfun : ((c₀ • p1HatBasis 0 + c₁ • p1HatBasis 1 : contDiffOneSubmodule) : ℝ → ℝ) =
        fun y ↦ c₀ * (1 - y) + c₁ * y := by ext y; rfl
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y : ℝ ↦ c₀ * (1 - y) + c₁ * y) (c₀ * (0 - 1) + c₁ * 1) x :=
      (h1.const_mul c₀).add ((hasDerivAt_id x).const_mul c₁)
    exact (h2.congr_deriv (by ring)).deriv
  have hcongr :
      (∫ x in (0 : ℝ)..1,
        lam * deriv ((c₀ • p1HatBasis 0 + c₁ • p1HatBasis 1 : contDiffOneSubmodule) : ℝ → ℝ) x *
          deriv ((c₀ • p1HatBasis 0 + c₁ • p1HatBasis 1 : contDiffOneSubmodule) : ℝ → ℝ) x) =
        ∫ _ in (0 : ℝ)..1, lam * (c₁ - c₀) ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hderiv x]; ring
  rw [hcongr, intervalIntegral.integral_const]; simp

/-- Symmetric positive definiteness of the global coupled thermal stiffness matrix of
`coupledThreePartModel`, combining component interior diffusion, environmental Robin cooling at the
outer bed boundary, and positive heat exchange across both internal interfaces. -/
theorem posDef_stiffnessMatrix_coupledThreePartModel :
    coupledThreePartModel.stiffnessMatrix.PosDef := by
  refine coupledThreePartModel.posDef_stiffnessMatrix_of_pos fun u hu hne ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  let w := ∑ p : coupledThreePartModel.Dof, c p • coupledThreePartModel.globalBasis p
  let i0 : Fin coupledThreePartModel.nComp := ⟨0, by decide⟩
  let i1 : Fin coupledThreePartModel.nComp := ⟨1, by decide⟩
  let i2 : Fin coupledThreePartModel.nComp := ⟨2, by decide⟩
  have hw_comp : ∀ i : Fin coupledThreePartModel.nComp,
      w i = ∑ k : Fin (coupledThreePartModel.comp i).dof,
        c ⟨i, k⟩ • (coupledThreePartModel.comp i).Φ k := by
    intro i
    dsimp [w]
    simp only [Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · simp [ThermalGalerkin.globalBasis_apply_same]
    · exact fun j _ hji ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [ThermalGalerkin.globalBasis_apply_ne _ hji.symm, smul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  let k00 : Fin (coupledThreePartModel.comp i0).dof := ⟨0, by decide⟩
  let k01 : Fin (coupledThreePartModel.comp i0).dof := ⟨1, by decide⟩
  let k10 : Fin (coupledThreePartModel.comp i1).dof := ⟨0, by decide⟩
  let k11 : Fin (coupledThreePartModel.comp i1).dof := ⟨1, by decide⟩
  let k20 : Fin (coupledThreePartModel.comp i2).dof := ⟨0, by decide⟩
  let k21 : Fin (coupledThreePartModel.comp i2).dof := ⟨1, by decide⟩
  set c00 := c ⟨i0, k00⟩
  set c01 := c ⟨i0, k01⟩
  set c10 := c ⟨i1, k10⟩
  set c11 := c ⟨i1, k11⟩
  set c20 := c ⟨i2, k20⟩
  set c21 := c ⟨i2, k21⟩
  have hw0 : w i0 = c00 • p1HatBasis 0 + c01 • p1HatBasis 1 := by
    rw [hw_comp i0]; exact Fin.sum_univ_two _
  have hw1 : w i1 = c10 • p1HatBasis 0 + c11 • p1HatBasis 1 := by
    rw [hw_comp i1]; exact Fin.sum_univ_two _
  have hw2 : w i2 = c20 • p1HatBasis 0 + c21 • p1HatBasis 1 := by
    rw [hw_comp i2]; exact Fin.sum_univ_two _
  have hval : coupledThreePartModel.coupledForm w w =
      1 * (c01 - c00) ^ 2 + c00 ^ 2 + 2 * (c11 - c10) ^ 2 + 3 * (c21 - c20) ^ 2 +
        1 * (c01 - c10) ^ 2 + 2 * (c11 - c20) ^ 2 := by
    rw [ThermalGalerkin.coupledForm_def]
    change (∑ i : Fin 3, _) + (∑ e : Fin 2, _) = _
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    change ((rodDiffForm 1 (w i0) (w i0) + 1 * ⟪evalTrace 0 (w i0), evalTrace 0 (w i0)⟫) +
        (rodDiffForm 2 (w i1) (w i1) + 0 * ⟪evalTrace 0 (w i1), evalTrace 0 (w i1)⟫) +
        (rodDiffForm 3 (w i2) (w i2) + 0 * ⟪evalTrace 0 (w i2), evalTrace 0 (w i2)⟫)) +
      (1 * ⟪evalTrace 1 (w i0) - evalTrace 0 (w i1), evalTrace 1 (w i0) - evalTrace 0 (w i1)⟫ +
        2 * ⟪evalTrace 1 (w i1) - evalTrace 0 (w i2), evalTrace 1 (w i1) - evalTrace 0 (w i2)⟫) = _
    rw [hw0, hw1, hw2, rodDiffForm_linear_combo 1 c00 c01, rodDiffForm_linear_combo 2 c10 c11,
      rodDiffForm_linear_combo 3 c20 c21]
    simp only [map_add, map_smul, evalTrace_apply, p1HatBasis_zero_apply, p1HatBasis_one_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  change 0 < coupledThreePartModel.coupledForm w w
  rw [hval]
  by_contra hle; push Not at hle
  have hsq0 := sq_nonneg (c01 - c00)
  have hsq1 := sq_nonneg c00
  have hsq2 := sq_nonneg (c11 - c10)
  have hsq3 := sq_nonneg (c21 - c20)
  have hsq4 := sq_nonneg (c01 - c10)
  have hsq5 := sq_nonneg (c11 - c20)
  have hc00 : c00 = 0 := by nlinarith
  have hc01 : c01 = 0 := by nlinarith
  have hc10 : c10 = 0 := by nlinarith
  have hc11 : c11 = 0 := by nlinarith
  have hc20 : c20 = 0 := by nlinarith
  have hc21 : c21 = 0 := by nlinarith
  have hc_zero : c = 0 := by
    funext ⟨i, k⟩
    fin_cases i <;> fin_cases k
    · exact hc00
    · exact hc01
    · exact hc10
    · exact hc11
    · exact hc20
    · exact hc21
  exact hne (by simp [hc_zero])

/-- Exact agreement between `coupledThreePartModel.coupledForm` and the 1D integration-by-parts
variational bilinear form `coupledRodBilinear` over `[0, 1]`. -/
theorem coupledForm_coupledThreePartModel_eq_coupledRodBilinear
    (u v : Fin 3 → contDiffOneSubmodule) :
    coupledThreePartModel.coupledForm
        (fun i ↦ (show (coupledThreePartModel.comp i).V = contDiffOneSubmodule by
          rcases i with ⟨k, hk⟩
          simp only [coupledThreePartModel_def] at hk ⊢
          interval_cases k <;> rfl).symm ▸
            u (Fin.cast (congrArg ThermalGalerkin.nComp coupledThreePartModel_def) i))
        (fun i ↦ (show (coupledThreePartModel.comp i).V = contDiffOneSubmodule by
          rcases i with ⟨k, hk⟩
          simp only [coupledThreePartModel_def] at hk ⊢
          interval_cases k <;> rfl).symm ▸
            v (Fin.cast (congrArg ThermalGalerkin.nComp coupledThreePartModel_def) i)) =
      coupledRodBilinear (fun _ : Fin 3 ↦ 0) (fun _ : Fin 3 ↦ 1) ![1, 2, 3] ![1, 0, 0] 0
        (fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
          else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 else 0)
        (fun i j ↦ decide (i.1 < j.1))
        (fun i ↦ ((u i : contDiffOneSubmodule) : ℝ → ℝ))
        (fun i ↦ ((v i : contDiffOneSubmodule) : ℝ → ℝ)) := by
  rw [ThermalGalerkin.coupledForm_def, coupledRodBilinear_def]
  change (∑ i : Fin 3, _) + (∑ e : Fin 2, _) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  change ((rodDiffForm 1 (u 0) (v 0) + 1 * ⟪evalTrace 0 (u 0), evalTrace 0 (v 0)⟫) +
      (rodDiffForm 2 (u 1) (v 1) + 0 * ⟪evalTrace 0 (u 1), evalTrace 0 (v 1)⟫) +
      (rodDiffForm 3 (u 2) (v 2) + 0 * ⟪evalTrace 0 (u 2), evalTrace 0 (v 2)⟫)) +
    (1 * ⟪evalTrace 1 (u 0) - evalTrace 0 (u 1), evalTrace 1 (v 0) - evalTrace 0 (v 1)⟫ +
      2 * ⟪evalTrace 1 (u 1) - evalTrace 0 (u 2), evalTrace 1 (v 1) - evalTrace 0 (v 2)⟫) = _
  simp only [rodDiffForm_apply, evalTrace_apply, rodContactPoint_def, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Pi.zero_apply]
  norm_num; ring

end ConcreteThreePartModel

/-! ### 4. Semi-Discrete ODE Initial-Value Problem Existence and Uniqueness -/

section SemidiscreteODE

section MatrixExpDeriv

open scoped Matrix.Norms.Operator

private lemma exp_smul_comm_left {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (t : ℝ) :
    A * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A :=
  (hasDerivAt_exp_smul_const' A t).unique (hasDerivAt_exp_smul_const A t)

private lemma hasDerivAt_exp_const_mul_smul_entry {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (c t : ℝ) (i j : nx) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * s) • A) i j)
      (c * (A * NormedSpace.exp ((c * t) • A)) i j) t := by
  let projLin : Matrix nx nx ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbound : ∀ M : Matrix nx nx ℝ, ‖projLin M‖ ≤ 1 * ‖M‖ := fun M ↦ by
    rw [one_mul]
    exact Matrix.norm_apply_le_linfty_opNorm M i j
  let proj : Matrix nx nx ℝ →L[ℝ] ℝ := projLin.mkContinuous 1 hbound
  have hexp := (hasDerivAt_exp_smul_const' A (c * t)).scomp t ((hasDerivAt_id t).const_mul c)
  exact proj.hasFDerivAt.comp_hasDerivAt t hexp |>.congr_deriv (by
    change ((c * 1) • (A * NormedSpace.exp ((c * t) • A))) i j = _
    simp)

end MatrixExpDeriv

section MulVecDeriv

private lemma hasDerivAt_mulVec_of_entry {nx : Type*} [Fintype nx]
    {M : ℝ → Matrix nx nx ℝ} {M' : Matrix nx nx ℝ} {g : ℝ → nx → ℝ} {g' : nx → ℝ} {t : ℝ}
    (hM : ∀ i j : nx, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ M s *ᵥ g s) (M' *ᵥ g t + M t *ᵥ g') t := by
  rw [hasDerivAt_pi]
  intro i
  have hgi : ∀ j : nx, HasDerivAt (fun s ↦ g s j) (g' j) t := hasDerivAt_pi.mp hg
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (A := fun (j : nx) (s : ℝ) ↦ M s i j * g s j)
    (A' := fun j : nx ↦ M' i j * g t j + M t i j * g' j) (x := t)
    fun j _ ↦ (hM i j).mul (hgi j)
  have hfun : (∑ j ∈ (Finset.univ : Finset nx), fun s : ℝ ↦ M s i j * g s j) =
      fun s : ℝ ↦ ∑ j : nx, M s i j * g s j := by ext s; simp
  rw [hfun] at hsum
  simpa [mulVec, dotProduct, Finset.sum_add_distrib] using hsum

private lemma continuous_mulVec_const {nx nu : Type*} [Fintype nu] (B : Matrix nx nu ℝ)
    {u : ℝ → nu → ℝ} (hu : Continuous u) :
    Continuous (fun s : ℝ ↦ B *ᵥ u s) := by
  rw [continuous_pi_iff]
  intro i
  simp only [mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hu)

private lemma intervalIntegral_mulVec_comm {nx : Type*} [Fintype nx] (B : Matrix nx nx ℝ)
    {f : ℝ → nx → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    B *ᵥ (∫ s in a..b, f s) = ∫ s in a..b, B *ᵥ f s := by
  let L : (nx → ℝ) →L[ℝ] (nx → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin B)
  exact (L.intervalIntegral_comp_comm hf).symm

end MulVecDeriv

section IVP

variable {nx nu : Type*} [Fintype nx] [DecidableEq nx]

private lemma continuous_exp_smul_mulVec (A : Matrix nx nx ℝ) {g : ℝ → nx → ℝ}
    (hg : Continuous g) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ g s) := by
  rw [continuous_pi_iff]
  intro i
  simp only [mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hexp_ij : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) := by
    have hdiff : Differentiable ℝ (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) := fun s ↦ by
      have hd := hasDerivAt_exp_const_mul_smul_entry A 1 s i j
      simpa using hd.differentiableAt
    exact hdiff.continuous
  exact hexp_ij.mul ((continuous_apply j).comp hg)

variable [Fintype nu]

private lemma forwardTrajectory_eq_homog_mulVec (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (u : ℝ → nu → ℝ) (x0 : nx → ℝ) (hu : Continuous u) (t : ℝ) :
    forwardTrajectory ℳ 𝒦 N u x0 t =
      forwardStateHomog ℳ 𝒦 t *ᵥ
        (x0 + ∫ s in (0 : ℝ)..t,
          NormedSpace.exp (s • (ℳ⁻¹ * 𝒦)) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s))) := by
  let A := ℳ⁻¹ * 𝒦
  let f : ℝ → nx → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s))
  have hf_cont : Continuous f :=
    continuous_exp_smul_mulVec A (continuous_mulVec_const ℳ⁻¹ (continuous_mulVec_const N hu))
  have hcongr :
      (∫ s in (0 : ℝ)..t, forwardStateHomog ℳ 𝒦 (t - s) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s))) =
        ∫ s in (0 : ℝ)..t, forwardStateHomog ℳ 𝒦 t *ᵥ f s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hcomm : Commute ((-t) • A) (s • A) :=
      ((Commute.refl A).smul_left (-t)).smul_right s
    have hadd : (-(t - s)) • A = (-t) • A + s • A := by
      rw [← add_smul]; congr 1; ring
    rw [forwardStateHomog_def, forwardStateHomog_def]
    change (NormedSpace.exp ((-(t - s)) • A)) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s)) =
      NormedSpace.exp ((-t) • A) *ᵥ (NormedSpace.exp (s • A) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s)))
    rw [hadd, Matrix.exp_add_of_commute _ _ hcomm, ← mulVec_mulVec]
  rw [forwardTrajectory_def, hcongr, mulVec_add]
  congr 1
  exact (intervalIntegral_mulVec_comm (forwardStateHomog ℳ 𝒦 t)
    (hf_cont.intervalIntegrable 0 t)).symm

/-- Explicit time derivative of the variation-of-constants trajectory `forwardTrajectory` for any
continuous input `u`:
$\frac{\mathrm{d}}{\mathrm{d}t} x(t; x_0) = -\mathcal{M}^{-1}\mathcal{K} x(t; x_0) +
\mathcal{M}^{-1} N u(t)$. -/
theorem hasDerivAt_forwardTrajectory (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    {u : ℝ → nu → ℝ} (hu : Continuous u) (x0 : nx → ℝ) (t : ℝ) :
    HasDerivAt (forwardTrajectory ℳ 𝒦 N u x0)
      (-(ℳ⁻¹ *ᵥ (𝒦 *ᵥ forwardTrajectory ℳ 𝒦 N u x0 t)) + ℳ⁻¹ *ᵥ (N *ᵥ u t)) t := by
  let A := ℳ⁻¹ * 𝒦
  let f : ℝ → nx → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s))
  have hf_cont : Continuous f :=
    continuous_exp_smul_mulVec A (continuous_mulVec_const ℳ⁻¹ (continuous_mulVec_const N hu))
  have hg_deriv : HasDerivAt (fun s ↦ x0 + ∫ τ in (0 : ℝ)..s, f τ) (f t) t := by
    have hint := intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt
    simpa using hint.const_add x0
  have hM_deriv : ∀ i j : nx,
      HasDerivAt (fun s ↦ forwardStateHomog ℳ 𝒦 s i j)
        ((-(A * forwardStateHomog ℳ 𝒦 t)) i j) t := by
    intro i j
    simpa [forwardStateHomog_def, A] using hasDerivAt_exp_const_mul_smul_entry A (-1) t i j
  have hprod := hasDerivAt_mulVec_of_entry hM_deriv hg_deriv
  have hfun : (fun s ↦ forwardStateHomog ℳ 𝒦 s *ᵥ (x0 + ∫ τ in (0 : ℝ)..s, f τ)) =
      forwardTrajectory ℳ 𝒦 N u x0 :=
    funext fun s ↦ (forwardTrajectory_eq_homog_mulVec ℳ 𝒦 N u x0 hu s).symm
  rw [hfun] at hprod
  have hcancel : forwardStateHomog ℳ 𝒦 t *ᵥ f t = ℳ⁻¹ *ᵥ (N *ᵥ u t) := by
    rw [forwardStateHomog_def]
    change NormedSpace.exp ((-t) • A) *ᵥ (NormedSpace.exp (t • A) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u t))) = _
    rw [mulVec_mulVec,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (-t)).smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mulVec]
  have hfirst : (-(A * forwardStateHomog ℳ 𝒦 t)) *ᵥ (x0 + ∫ τ in (0 : ℝ)..t, f τ) =
      -(ℳ⁻¹ *ᵥ (𝒦 *ᵥ forwardTrajectory ℳ 𝒦 N u x0 t)) := by
    rw [neg_mulVec, ← mulVec_mulVec, ← forwardTrajectory_eq_homog_mulVec ℳ 𝒦 N u x0 hu t,
      ← mulVec_mulVec]
  rwa [hfirst, hcancel] at hprod

/-- Differentiability of `forwardTrajectory ℳ 𝒦 N u x0` on `ℝ` for continuous input `u`. -/
theorem differentiable_forwardTrajectory (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    {u : ℝ → nu → ℝ} (hu : Continuous u) (x0 : nx → ℝ) :
    Differentiable ℝ (forwardTrajectory ℳ 𝒦 N u x0) :=
  fun t ↦ (hasDerivAt_forwardTrajectory ℳ 𝒦 N hu x0 t).differentiableAt

/-- When `IsUnit ℳ.det` and `Continuous u`, `forwardTrajectory ℳ 𝒦 N u x0` satisfies the
semi-discrete state ODE $\mathcal{M}\dot{x}(t) = -\mathcal{K}x(t) + N u(t)$ at every time $t$. -/
theorem mulVec_deriv_forwardTrajectory {ℳ : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det)
    (𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ) {u : ℝ → nu → ℝ} (hu : Continuous u)
    (x0 : nx → ℝ) (t : ℝ) :
    ℳ *ᵥ deriv (forwardTrajectory ℳ 𝒦 N u x0) t =
      -(𝒦 *ᵥ forwardTrajectory ℳ 𝒦 N u x0 t) + N *ᵥ u t := by
  rw [(hasDerivAt_forwardTrajectory ℳ 𝒦 N hu x0 t).deriv, mulVec_add, mulVec_neg,
    mulVec_mulVec, Matrix.mul_nonsing_inv ℳ hℳ, one_mulVec,
    mulVec_mulVec (N *ᵥ u t) ℳ ℳ⁻¹, Matrix.mul_nonsing_inv ℳ hℳ, one_mulVec]

/-- Uniqueness of solutions to the semi-discrete ODE initial-value problem: when `IsUnit ℳ.det` and
`Continuous u`, any differentiable trajectory `x : ℝ → nx → ℝ` solving
`ℳ *ᵥ deriv x t = -(𝒦 *ᵥ x t) + N *ᵥ u t` with `x 0 = x0` equals `forwardTrajectory ℳ 𝒦 N u x0`. -/
theorem eq_forwardTrajectory_of_ivp {ℳ : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det)
    (𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ) {u : ℝ → nu → ℝ} (hu : Continuous u)
    {x0 : nx → ℝ} {x : ℝ → nx → ℝ}
    (hx_diff : Differentiable ℝ x)
    (hx_ode : ∀ t : ℝ, ℳ *ᵥ deriv x t = -(𝒦 *ᵥ x t) + N *ᵥ u t)
    (hx_init : x 0 = x0) :
    x = forwardTrajectory ℳ 𝒦 N u x0 := by
  let A := ℳ⁻¹ * 𝒦
  let e : ℝ → nx → ℝ := fun s ↦ x s - forwardTrajectory ℳ 𝒦 N u x0 s
  let w : ℝ → nx → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ e s
  have he_deriv : ∀ s : ℝ, HasDerivAt e (-(A *ᵥ e s)) s := by
    intro s
    have hd := (hx_diff s).hasDerivAt.sub (hasDerivAt_forwardTrajectory ℳ 𝒦 N hu x0 s)
    have hMx : ℳ⁻¹ *ᵥ (ℳ *ᵥ deriv x s) = deriv x s := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul ℳ hℳ, one_mulVec]
    have hx' : deriv x s = -(ℳ⁻¹ *ᵥ (𝒦 *ᵥ x s)) + ℳ⁻¹ *ᵥ (N *ᵥ u s) := by
      rw [← hMx, hx_ode s, mulVec_add, mulVec_neg]
    have hval : deriv x s -
        (-(ℳ⁻¹ *ᵥ (𝒦 *ᵥ forwardTrajectory ℳ 𝒦 N u x0 s)) + ℳ⁻¹ *ᵥ (N *ᵥ u s)) =
        -(A *ᵥ e s) := by
      rw [hx']
      ext i
      simp only [A, e, mulVec_mulVec, mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    rwa [hval] at hd
  have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := by
    intro s
    have hM : ∀ i j : nx,
        HasDerivAt (fun τ ↦ NormedSpace.exp (τ • A) i j) ((A * NormedSpace.exp (s • A)) i j) s :=
      fun i j ↦ by simpa using hasDerivAt_exp_const_mul_smul_entry A 1 s i j
    have hprod := hasDerivAt_mulVec_of_entry hM (he_deriv s)
    have hzero : (A * NormedSpace.exp (s • A)) *ᵥ e s +
        NormedSpace.exp (s • A) *ᵥ (-(A *ᵥ e s)) = 0 := by
      rw [exp_smul_comm_left A s, mulVec_neg, ← mulVec_mulVec, add_neg_cancel]
    rwa [hzero] at hprod
  have hw_const : ∀ t : ℝ, w t = 0 := by
    intro t; ext i
    have hwi_diff : Differentiable ℝ (fun s ↦ w s i) :=
      fun s ↦ ((hasDerivAt_pi.mp (hw_deriv s)) i).differentiableAt
    have hwi_deriv : ∀ s : ℝ, deriv (fun τ ↦ w τ i) s = 0 :=
      fun s ↦ ((hasDerivAt_pi.mp (hw_deriv s)) i).deriv
    exact (is_const_of_deriv_eq_zero hwi_diff hwi_deriv t 0).trans (by simp [w, e, hx_init])
  funext t
  have het : e t = 0 := by
    calc e t
        = (NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A)) *ᵥ e t := by
            rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (-t)).smul_right t),
              ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mulVec]
      _ = NormedSpace.exp ((-t) • A) *ᵥ w t := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hw_const t, mulVec_zero]
  exact sub_eq_zero.mp het

/-- Existence and uniqueness of a global differentiable solution to the semi-discrete thermal ODE
initial-value problem $\mathcal{M}\dot{x}(t) = -\mathcal{K}x(t) + N u(t)$, $x(0) = x_0$ when
`IsUnit ℳ.det` and `Continuous u`. -/
theorem existsUnique_semidiscrete_ivp {ℳ : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det)
    (𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ) {u : ℝ → nu → ℝ} (hu : Continuous u)
    (x0 : nx → ℝ) :
    ∃! x : ℝ → nx → ℝ,
      Differentiable ℝ x ∧
      (∀ t : ℝ, ℳ *ᵥ deriv x t = -(𝒦 *ᵥ x t) + N *ᵥ u t) ∧
      x 0 = x0 := by
  refine ⟨forwardTrajectory ℳ 𝒦 N u x0,
    ⟨differentiable_forwardTrajectory ℳ 𝒦 N hu x0,
      mulVec_deriv_forwardTrajectory hℳ 𝒦 N hu x0,
      forwardTrajectory_zero ℳ 𝒦 N u x0⟩, ?_⟩
  rintro x ⟨hx_diff, hx_ode, hx_init⟩
  exact eq_forwardTrajectory_of_ivp hℳ 𝒦 N hu hx_diff hx_ode hx_init

/-- Direct well-posedness of the semi-discrete ODE initial-value problem for any assembled
`ThermalGalerkin` system `g`, discharging nonsingularity of `g.physMassMatrix` automatically via its
positive definiteness. -/
theorem existsUnique_galerkin_ivp (g : ThermalGalerkin) (N : Matrix g.Dof nu ℝ)
    {u : ℝ → nu → ℝ} (hu : Continuous u) (x0 : g.Dof → ℝ) :
    ∃! x : ℝ → g.Dof → ℝ,
      Differentiable ℝ x ∧
      (∀ t : ℝ, g.physMassMatrix *ᵥ deriv x t = -(g.stiffnessMatrix *ᵥ x t) + N *ᵥ u t) ∧
      x 0 = x0 :=
  existsUnique_semidiscrete_ivp
    ((Matrix.isUnit_iff_isUnit_det _).mp g.posDef_physMassMatrix.isUnit)
    g.stiffnessMatrix N hu x0

end IVP

end SemidiscreteODE

/-! ### 5. Parameter-to-Observable Kronecker Sum and Hilbert-Space Adjoint -/

section ParamToObsAndAdjoint

section ParamToObs

variable {nx ny nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- With zero external input `u = 0`, the forced observation offset `forcedObsOffset` vanishes. -/
@[simp, grind =]
theorem forcedObsOffset_zero_input {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (tGrid : Fin (nt + 1) → ℝ) :
    forcedObsOffset ℳ 𝒦 N C 0 tGrid = 0 := by
  ext ⟨s, j⟩; simp [forcedObsOffset_apply]

/-- With zero external input `u = 0`, `paramToObsMap` reduces to the linear parameter-to-observable
operator `linearParamToObs ℳ 𝒦 C tGrid *ᵥ x0`. -/
@[simp, grind =]
theorem paramToObsMap_zero_input {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (tGrid : Fin (nt + 1) → ℝ) (x0 : nx → ℝ) :
    paramToObsMap ℳ 𝒦 N C 0 tGrid x0 = linearParamToObs ℳ 𝒦 C tGrid *ᵥ x0 := by
  rw [paramToObsMap_eq_linearParamToObs_mulVec_add_forcedObsOffset, forcedObsOffset_zero_input,
    add_zero]

/-- Kronecker-sum expansion $f(x_0) = \sum_{s = 0}^{n_t} e_s \otimes y(t_s; x_0)$ of the continuous
parameter-to-observable map over the measurement time grid `tGrid`. -/
theorem paramToObsMap_eq_sum_single_mul {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ) (tGrid : Fin (nt + 1) → ℝ) (x0 : nx → ℝ) :
    paramToObsMap ℳ 𝒦 N C u tGrid x0 =
      ∑ s : Fin (nt + 1),
        fun p ↦ (Pi.single s (1 : ℝ) : Fin (nt + 1) → ℝ) p.1 *
          (C *ᵥ forwardTrajectory ℳ 𝒦 N u x0 (tGrid s)) p.2 := by
  ext ⟨s₀, j⟩
  simp only [paramToObsMap_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single s₀]
  · simp
  · exact fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm]
  · exact fun hs₀ ↦ absurd (Finset.mem_univ s₀) hs₀

end ParamToObs

section HilbertAdjoint

variable {nx mo : Type*} [Fintype nx] [DecidableEq nx]

/-- The $M$-weighted Hilbert-space adjoint $F^\natural = M^{-1} F^{\mathsf{T}}$ of a linear
parameter-to-observable operator $F : \mathbb{R}_M^{n_x} \to \mathbb{R}^{m_o}$. -/
noncomputable def hilbertAdjointParamToObs (M : Matrix nx nx ℝ) (F : Matrix mo nx ℝ) :
    Matrix nx mo ℝ :=
  M⁻¹ * Fᵀ

/-- Definitional unfolding of `hilbertAdjointParamToObs`. -/
theorem hilbertAdjointParamToObs_def (M : Matrix nx nx ℝ) (F : Matrix mo nx ℝ) :
    hilbertAdjointParamToObs M F = M⁻¹ * Fᵀ := by rfl

@[simp, grind =]
theorem hilbertAdjointParamToObs_zero (M : Matrix nx nx ℝ) :
    hilbertAdjointParamToObs M (0 : Matrix mo nx ℝ) = 0 := by
  simp [hilbertAdjointParamToObs_def]

@[simp, grind =]
theorem hilbertAdjointParamToObs_add (M : Matrix nx nx ℝ) (F₁ F₂ : Matrix mo nx ℝ) :
    hilbertAdjointParamToObs M (F₁ + F₂) =
      hilbertAdjointParamToObs M F₁ + hilbertAdjointParamToObs M F₂ := by
  rw [hilbertAdjointParamToObs_def, hilbertAdjointParamToObs_def, hilbertAdjointParamToObs_def,
    transpose_add, Matrix.mul_add]

@[simp, grind =]
theorem hilbertAdjointParamToObs_smul (M : Matrix nx nx ℝ) (r : ℝ) (F : Matrix mo nx ℝ) :
    hilbertAdjointParamToObs M (r • F) = r • hilbertAdjointParamToObs M F := by
  rw [hilbertAdjointParamToObs_def, hilbertAdjointParamToObs_def, transpose_smul, Matrix.mul_smul]

variable [Fintype mo]

/-- Hilbert-space adjoint identity for `hilbertAdjointParamToObs`: when `M` is symmetric and
nonsingular, $\langle F^\natural z, p \rangle_M = \langle z, F p \rangle_{\mathbb{R}^{m_o}}$ for
all parameter vectors `p` and observation vectors `z`. -/
theorem mInner_hilbertAdjointParamToObs {M : Matrix nx nx ℝ} (hM_symm : M.IsSymm)
    (hM_unit : IsUnit M.det) (F : Matrix mo nx ℝ) (p : nx → ℝ) (z : mo → ℝ) :
    mInner M (hilbertAdjointParamToObs M F *ᵥ z) p = z ⬝ᵥ (F *ᵥ p) := by
  rw [mInner_symm hM_symm, mInner_def, hilbertAdjointParamToObs_def, mulVec_mulVec,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mul, dotProduct_mulVec,
    vecMul_transpose, dotProduct_comm]

/-- Hilbert-space adjoint identity for `hilbertAdjointParamToObs` when `M` is positive definite. -/
theorem mInner_hilbertAdjointParamToObs_of_posDef {M : Matrix nx nx ℝ} (hM : M.PosDef)
    (F : Matrix mo nx ℝ) (p : nx → ℝ) (z : mo → ℝ) :
    mInner M (hilbertAdjointParamToObs M F *ᵥ z) p = z ⬝ᵥ (F *ᵥ p) :=
  mInner_hilbertAdjointParamToObs hM.isHermitian.isSymm
    ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit) F p z

/-- Uniqueness of the $M$-weighted Hilbert-space adjoint: when `M` is symmetric and nonsingular,
any matrix `A : Matrix nx mo ℝ` satisfying `∀ p z, mInner M (A *ᵥ z) p = z ⬝ᵥ (F *ᵥ p)` equals
`hilbertAdjointParamToObs M F`. -/
theorem eq_hilbertAdjointParamToObs_of_forall_mInner {M : Matrix nx nx ℝ} (hM_symm : M.IsSymm)
    (hM_unit : IsUnit M.det) {F : Matrix mo nx ℝ} {A : Matrix nx mo ℝ}
    (hA : ∀ (p : nx → ℝ) (z : mo → ℝ), mInner M (A *ᵥ z) p = z ⬝ᵥ (F *ᵥ p)) :
    A = hilbertAdjointParamToObs M F := by
  classical
  ext i j
  let z : mo → ℝ := Pi.single j (1 : ℝ)
  let w : nx → ℝ := (A - hilbertAdjointParamToObs M F) *ᵥ z
  have hw_orth : ∀ p : nx → ℝ, mInner M w p = 0 := by
    intro p
    have hdiff : w = A *ᵥ z - hilbertAdjointParamToObs M F *ᵥ z := sub_mulVec A _ z
    rw [hdiff, sub_eq_add_neg, mInner_add_left,
      ← neg_one_smul ℝ (hilbertAdjointParamToObs M F *ᵥ z), mInner_smul_left, hA p z,
      mInner_hilbertAdjointParamToObs hM_symm hM_unit F p z]
    ring
  have hw_self : w ⬝ᵥ w = 0 := by
    have h := hw_orth (M⁻¹ *ᵥ w)
    rwa [mInner_def, mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, one_mulVec] at h
  have hw_zero : w = 0 := dotProduct_self_eq_zero.mp hw_self
  have hwi : w i = 0 := congrFun hw_zero i
  simpa [w, z, mulVec_single_one, sub_eq_zero] using hwi

/-- Uniqueness of `hilbertAdjointParamToObs M F` when `M` is symmetric positive definite. -/
theorem eq_hilbertAdjointParamToObs_of_posDef {M : Matrix nx nx ℝ} (hM : M.PosDef)
    {F : Matrix mo nx ℝ} {A : Matrix nx mo ℝ}
    (hA : ∀ (p : nx → ℝ) (z : mo → ℝ), mInner M (A *ᵥ z) p = z ⬝ᵥ (F *ᵥ p)) :
    A = hilbertAdjointParamToObs M F :=
  eq_hilbertAdjointParamToObs_of_forall_mInner hM.isHermitian.isSymm
    ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit) hA

end HilbertAdjoint

end ParamToObsAndAdjoint

end Papers.arxiv_2306_12736
