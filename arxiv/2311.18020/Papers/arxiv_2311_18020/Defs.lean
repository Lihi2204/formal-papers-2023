module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Chen, Liliaokeawawa Cothren, Jorge
   Cortes, Emiliano Dall'Anese, "Online Regulation of Dynamical Systems to Solutions of
   Constrained Optimization Problems", arXiv:2311.18020 (v2), https://arxiv.org/abs/2311.18020.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Problem Formulation, Assumptions, and Safe Gradient Controller (`arXiv:2311.18020v2`)

Core mathematical structures and definitions from Section II and Section III-A of Chen, Cothren,
Cortés, and Dall'Anese (`arXiv:2311.18020v2`):

1. **Continuous-time nonlinear plant model (`PlantModel`)** and standing regularity on open
   connected sets $\mathcal{X} \subseteq \mathbb{R}^n$, $\mathcal{U} \subseteq \mathbb{R}^{n_u}$,
   $\mathcal{W} \subseteq \mathbb{R}^{n_w}$ with compact admissible input and disturbance sets
   $\mathcal{U}_c \subset \mathcal{U}$, $\mathcal{W}_c \subset \mathcal{W}$.
2. **Steady-state map (`HasSteadyStateMap`, Assumption 1)** $h(u, w) = h_u(u) + h_w(w)$,
   equilibrium set $\mathcal{X}_{\mathrm{eq}} = h(\mathcal{U}_c \times \mathcal{W}_c)$, and
   uniform exponential stability (`IsPlantExpStable`, Assumption 2) on
   $\mathcal{X}_0 = \mathcal{X}_{\mathrm{eq}} + \mathcal{B}_n(0, r_0)$.
3. **Target constrained optimization problem (`ControlProblem`)** bridged to canonical
   `Optimization.NonlinearProgram`, input-set regularity (`HasInputSetRegularity`, Assumption 3),
   and local-minimizer KKT/LICQ/strict-complementarity/Hessian regularity
   (`HasOptimizerRegularity`, Assumption 4).
4. **Approximate projected gradient controller (`safeGradientController`, $F_\beta$)** defined as
   the Euclidean orthogonal projection (`GameTheory.hilbertProjection`) onto the linear barrier
   polyhedron (`cbfConstraintSet`), controller feasibility (`HasControllerFeasibility`,
   Assumption 5), and the interconnected closed-loop dynamical system (`interconnectedField`).

## Main declarations

* `Papers.«arxiv-2311.18020».PlantModel`, `HasSteadyStateMap`, `xeq`, `xeqThickening`,
  `IsPlantExpStable`.
* `Papers.«arxiv-2311.18020».ControlProblem`, `targetNonlinearProgram`, `HasInputSetRegularity`,
  `HasOptimizerRegularity`.
* `Papers.«arxiv-2311.18020».cbfConstraintSet`, `HasControllerFeasibility`,
  `safeGradientController`, `interconnectedField`, `IsInterconnectedSolOn`.

## Source correspondence

* `main_final.tex`:
  - Eq. (1) (`\label{eq:plantModel}`): `PlantModel`, `IsPlantTrajectoryOn`.
  - Assumption 1 (`\label{as:steadyStateMap}`): `HasSteadyStateMap`, `xeq`, `xeqThickening`.
  - Assumption 2 (`\label{as:stabilityPlant}`): `IsPlantExpStable`.
  - Eq. (2) (`\label{eq:optimization-problem-2}`): `ControlProblem`, `targetNonlinearProgram`.
  - Assumption 3 (`\label{as:compactnessofUc}`): `HasInputSetRegularity`.
  - Assumption 4 (`\label{as:openloop}`): `HasOptimizerRegularity`.
  - Eq. (3)–(5) (`\label{eq:controller}`, `\label{eq: F(x,u)}`, `\label{eq:interconnected-system}`):
    `cbfConstraintSet`, `safeGradientController`, `interconnectedField`, `IsInterconnectedSolOn`.
  - Assumption 5 (`\label{as:feasibility}`): `HasControllerFeasibility` (feasibility of
    `cbfConstraintSet`; the MFCQ and constant-rank conditions of `v2` Assumption 5 are factored into
    `HasControllerCQ` and `hmfcq` in `ControllerProperties.lean`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2311_18020

/-- Continuous-time nonlinear plant $\dot{x} = f(x, u, w)$ on open connected domains
$\mathcal{X} \subseteq \mathbb{R}^n$, $\mathcal{U} \subseteq \mathbb{R}^{n_u}$,
$\mathcal{W} \subseteq \mathbb{R}^{n_w}$ with compact admissible input and disturbance sets
$\mathcal{U}_c \subset \mathcal{U}$ and $\mathcal{W}_c \subset \mathcal{W}$. -/
structure PlantModel (n n_u n_w : ℕ) where
  /-- State-space domain $\mathcal{X} \subseteq \mathbb{R}^n$. -/
  X : Set (EuclideanSpace ℝ (Fin n))
  /-- Input-space domain $\mathcal{U} \subseteq \mathbb{R}^{n_u}$. -/
  U : Set (EuclideanSpace ℝ (Fin n_u))
  /-- Disturbance-space domain $\mathcal{W} \subseteq \mathbb{R}^{n_w}$. -/
  W : Set (EuclideanSpace ℝ (Fin n_w))
  /-- Compact admissible input set $\mathcal{U}_c \subset \mathcal{U}$. -/
  Uc : Set (EuclideanSpace ℝ (Fin n_u))
  /-- Compact admissible disturbance set $\mathcal{W}_c \subset \mathcal{W}$. -/
  Wc : Set (EuclideanSpace ℝ (Fin n_w))
  /-- Plant vector field $f(x, u, w)$. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n)
  /-- Openness of $\mathcal{X}$. -/
  isOpen_X : IsOpen X
  /-- Connectedness of $\mathcal{X}$. -/
  isConnected_X : IsConnected X
  /-- Openness of $\mathcal{U}$. -/
  isOpen_U : IsOpen U
  /-- Connectedness of $\mathcal{U}$. -/
  isConnected_U : IsConnected U
  /-- Openness of $\mathcal{W}$. -/
  isOpen_W : IsOpen W
  /-- Connectedness of $\mathcal{W}$. -/
  isConnected_W : IsConnected W
  /-- Inclusion $\mathcal{U}_c \subseteq \mathcal{U}$. -/
  Uc_subset_U : Uc ⊆ U
  /-- Inclusion $\mathcal{W}_c \subseteq \mathcal{W}$. -/
  Wc_subset_W : Wc ⊆ W
  /-- Compactness of $\mathcal{U}_c$. -/
  isCompact_Uc : IsCompact Uc
  /-- Compactness of $\mathcal{W}_c$. -/
  isCompact_Wc : IsCompact Wc
  /-- Nonemptiness of $\mathcal{U}_c$. -/
  Uc_nonempty : Uc.Nonempty
  /-- Nonemptiness of $\mathcal{W}_c$. -/
  Wc_nonempty : Wc.Nonempty
  /-- Continuous differentiability of $f$. -/
  contDiff_f : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_w) ↦ f p.1 p.2.1 p.2.2)
  /-- Global Lipschitz continuity of $f$ with constant $L_f$. -/
  lipschitz_f : ∃ Lf : ℝ≥0, LipschitzWith Lf (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_w) ↦ f p.1 p.2.1 p.2.2)

/-- Classical solution of the open-loop plant $\dot{x}(t) = f(x(t), \bar{u}, \bar{w})$ for fixed
$(\bar{u}, \bar{w})$ on a time interval `I`. -/
def IsPlantTrajectoryOn {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w)
    (uBar : EuclideanSpace ℝ (Fin n_u)) (wBar : EuclideanSpace ℝ (Fin n_w))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, x t ∈ plant.X) ∧ ∀ t ∈ I, HasDerivWithinAt x (plant.f (x t) uBar wBar) I t

/-- **Assumption 1 (`as:steadyStateMap`)**: existence and uniqueness of a $C^1$ steady-state map
$h(u, w) = h_u(u) + h_w(w)$ with locally Lipschitz $h_w$ and Jacobian $J_h(u) = \partial_u h_u(u)$,
together with uniform Lipschitz bounds $\ell_{h_u}, \ell_{h_w} \ge 0$ on $\mathcal{U}_c$ and
$\mathcal{W}_c$. -/
structure HasSteadyStateMap {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w) where
  /-- Full steady-state map $h : \mathcal{U} \times \mathcal{W} \to \mathbb{R}^n$. -/
  h : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n)
  /-- Input-dependent part $h_u$. -/
  hu : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n)
  /-- Disturbance-dependent part $h_w$. -/
  hw : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n)
  /-- Additive decomposition $h(u, w) = h_u(u) + h_w(w)$. -/
  h_eq_add : ∀ u w, h u w = hu u + hw w
  /-- Image of $\mathcal{U} \times \mathcal{W}$ lies in $\mathcal{X}$. -/
  mapsTo_X : ∀ u ∈ plant.U, ∀ w ∈ plant.W, h u w ∈ plant.X
  /-- Continuous differentiability of $h_u$ on $\mathcal{U}$. -/
  contDiffOn_hu : ContDiffOn ℝ 1 hu plant.U
  /-- Continuous differentiability of $h_w$ on $\mathcal{W}$. -/
  contDiffOn_hw : ContDiffOn ℝ 1 hw plant.W
  /-- Equilibrium condition $f(h(\bar{u}, \bar{w}), \bar{u}, \bar{w}) = 0$. -/
  is_equilibrium : ∀ u ∈ plant.U, ∀ w ∈ plant.W, plant.f (h u w) u w = 0
  /-- Uniqueness of the equilibrium in $\mathcal{X}$. -/
  unique_equilibrium : ∀ u ∈ plant.U, ∀ w ∈ plant.W, ∀ x ∈ plant.X,
    plant.f x u w = 0 → x = h u w
  /-- Local Lipschitz continuity of $h_w$ on $\mathcal{W}$. -/
  locallyLipschitzOn_hw : LocallyLipschitzOn plant.W hw
  /-- Local Lipschitz continuity of $J_h(u) = \mathrm{fderiv}\,\mathbb{R}\,h_u\,u$ on
  $\mathcal{U}$. -/
  locallyLipschitzOn_jac : LocallyLipschitzOn plant.U (fun u ↦ fderiv ℝ hu u)
  /-- Uniform bound $\ell_{h_u} \ge 0$ on $\|J_h(u)\|$ over $\mathcal{U}_c$. -/
  l_hu : ℝ
  l_hu_nonneg : 0 ≤ l_hu
  norm_jac_le : ∀ u ∈ plant.Uc, ‖fderiv ℝ hu u‖ ≤ l_hu
  /-- Uniform Lipschitz constant $\ell_{h_w} \ge 0$ of $h_w$ over $\mathcal{W}_c$. -/
  l_hw : ℝ
  l_hw_nonneg : 0 ≤ l_hw
  lipschitz_hw_Wc : ∀ w₁ ∈ plant.Wc, ∀ w₂ ∈ plant.Wc, ‖hw w₁ - hw w₂‖ ≤ l_hw * ‖w₁ - w₂‖

/-- Jacobian $J_h(u) := \frac{\partial h_u}{\partial u}(u)$ of the steady-state map. -/
noncomputable def jacobianH {n n_u n_w : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_u) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ ss.hu u

/-- Compact set of admissible equilibrium points
$\mathcal{X}_{\mathrm{eq}} := h(\mathcal{U}_c \times \mathcal{W}_c)$. -/
def xeq {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ u ∈ plant.Uc, ∃ w ∈ plant.Wc, ss.h u w = x}

/-- Minkowski open ball thickening $\mathcal{X}_{\mathrm{eq}} + \mathcal{B}_n(0, \rho)$ of
radius $\rho > 0$. -/
def xeqThickening {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant)
    (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ x_eq ∈ xeq plant ss, ‖x - x_eq‖ < ρ}

/-- **Assumption 2 (`as:stabilityPlant`)**: uniform exponential stability of $h(\bar{u}, \bar{w})$
for all $(\bar{u}, \bar{w}) \in \mathcal{U}_c \times \mathcal{W}_c$ and initial states in
$\mathcal{X}_0 := \mathcal{X}_{\mathrm{eq}} + \mathcal{B}_n(0, r_0)$ with
$r_0 < r / k - \mathrm{diam}(\mathcal{X}_{\mathrm{eq}})$ and
$\mathcal{X}_r = \mathcal{X}_{\mathrm{eq}} + \mathcal{B}_n(0, r) \subseteq \mathcal{X}$. -/
structure IsPlantExpStable {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) where
  /-- Exponential decay rate $a > 0$. -/
  a : ℝ
  /-- Overshoot constant $k > 0$. -/
  k : ℝ
  /-- Outer ball radius $r > 0$ with $\mathcal{X}_r \subseteq \mathcal{X}$. -/
  r : ℝ
  /-- Initial-set radius $r_0 > 0$. -/
  r0 : ℝ
  a_pos : 0 < a
  k_pos : 0 < k
  r_pos : 0 < r
  r0_pos : 0 < r0
  /-- Radius constraint $r_0 < r / k - \mathrm{diam}(\mathcal{X}_{\mathrm{eq}})$. -/
  r0_lt : r0 < r / k - Metric.diam (xeq plant ss)
  /-- Containment $\mathcal{X}_r \subseteq \mathcal{X}$. -/
  Xr_subset_X : xeqThickening plant ss r ⊆ plant.X
  /-- Uniform exponential stability bound on $\mathcal{X}_0$. -/
  exp_decay : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc, ∀ t0 : ℝ,
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      x t0 ∈ xeqThickening plant ss r0 →
      IsPlantTrajectoryOn plant uBar wBar x (Ici t0) →
      ∀ t ≥ t0, ‖x t - ss.h uBar wBar‖ ≤ k * ‖x t0 - ss.h uBar wBar‖ * Real.exp (-a * (t - t0))

/-- Target steady-state optimization problem (Eq. 2):
$\min_{u} \phi(u) + \psi(h(u, w))$ subject to $\ell(h(u, w)) \le 0$ and $\gamma(u) \le 0$. -/
structure ControlProblem (n n_u p m : ℕ) where
  /-- Input cost $\phi : \mathbb{R}^{n_u} \to \mathbb{R}$. -/
  φ : EuclideanSpace ℝ (Fin n_u) → ℝ
  /-- Steady-state cost $\psi : \mathbb{R}^n \to \mathbb{R}$. -/
  ψ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- State constraint map $\ell : \mathbb{R}^n \to \mathbb{R}^p$. -/
  ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
  /-- Input constraint map $\gamma : \mathbb{R}^{n_u} \to \mathbb{R}^m$. -/
  γ : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin m)
  /-- Continuous differentiability of $\phi$. -/
  contDiff_φ : ContDiff ℝ 1 φ
  /-- Continuous differentiability of $\psi$. -/
  contDiff_ψ : ContDiff ℝ 1 ψ
  /-- Continuous differentiability of $\ell$. -/
  contDiff_ℓ : ContDiff ℝ 1 ℓ
  /-- Continuous differentiability of $\gamma$. -/
  contDiff_γ : ContDiff ℝ 1 γ
  /-- Local Lipschitz continuity of $\nabla \phi$. -/
  locallyLipschitz_grad_φ : LocallyLipschitz (fun u ↦ gradient φ u)
  /-- Local Lipschitz continuity of $\nabla \psi$. -/
  locallyLipschitz_grad_ψ : LocallyLipschitz (fun x ↦ gradient ψ x)
  /-- Local Lipschitz continuity of $J_\ell$. -/
  locallyLipschitz_jac_ℓ : LocallyLipschitz (fun x ↦ fderiv ℝ ℓ x)

/-- Representation of the target optimization problem (Eq. 2) as a canonical
`Optimization.NonlinearProgram` with inequality constraints `0 ≤ ineqCon k u`. -/
noncomputable def targetNonlinearProgram {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n_u)) Empty (Fin p ⊕ Fin m) where
  obj := fun u ↦ prob.φ u + prob.ψ (ss.h u w)
  eqCon := Empty.elim
  ineqCon := Sum.elim (fun j u ↦ -(prob.ℓ (ss.h u w) j)) (fun i u ↦ -(prob.γ u i))

/-- **Assumption 3 (`as:compactnessofUc`)**: $\mathcal{U}_c = \{u \mid \gamma(u) \le 0\}$ and
$\nabla \gamma_i(u) \ne 0$ whenever $u \in \mathcal{U}_c$ and $\gamma_i(u) = 0$. -/
structure HasInputSetRegularity {n n_u n_w p m : ℕ} (plant : PlantModel n n_u n_w)
    (prob : ControlProblem n n_u p m) : Prop where
  /-- Representation $\mathcal{U}_c = \{u \mid \gamma(u) \le 0\}$. -/
  Uc_eq : plant.Uc = {u | ∀ i : Fin m, prob.γ u i ≤ 0}
  /-- Non-vanishing constraint gradients on active input constraints. -/
  grad_ne_zero : ∀ i : Fin m, ∀ u ∈ plant.Uc, prob.γ u i = 0 →
    gradient (fun v ↦ prob.γ v i) u ≠ 0

/-- **Assumption 4 (`as:openloop`)**: regularity of an isolated local minimizer
$u^* \in \mathcal{U}_c$ of Eq. (2) for disturbance $w$, including LICQ, strict complementarity,
$C^2$ smoothness with positive semidefinite Hessians at $u^*$, and positive definiteness of
$\nabla^2 \phi(u^*)$. -/
structure HasOptimizerRegularity {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (w : EuclideanSpace ℝ (Fin n_w)) (uStar : EuclideanSpace ℝ (Fin n_u)) : Prop where
  /-- $u^* \in \mathcal{U}_c$. -/
  uStar_mem_Uc : uStar ∈ plant.Uc
  /-- $u^*$ is an isolated local minimizer of Eq. (2). -/
  isIsolatedLocalMin : Optimization.IsIsolatedLocalMinOn
    (targetNonlinearProgram ss prob w).obj (targetNonlinearProgram ss prob w).feasibleSet uStar
  /-- Existence of KKT multipliers $\lambda^*$ satisfying LICQ and strict complementarity. -/
  exists_kkt_licq_sc : ∃ lam : Fin p ⊕ Fin m → ℝ,
    (targetNonlinearProgram ss prob w).IsKKTPoint uStar Empty.elim lam ∧
    (targetNonlinearProgram ss prob w).HasLICQ uStar ∧
    (targetNonlinearProgram ss prob w).HasStrictComplementarity uStar lam
  /-- Local $C^2$ smoothness of objective and constraint maps on a neighborhood of $u^*$. -/
  contDiffAt_two : ContDiffAt ℝ 2 prob.φ uStar ∧
    ContDiffAt ℝ 2 (fun u ↦ prob.ψ (ss.h u w)) uStar ∧
    (∀ j : Fin p, ContDiffAt ℝ 2 (fun u ↦ prob.ℓ (ss.h u w) j) uStar) ∧
    (∀ i : Fin m, ContDiffAt ℝ 2 (fun u ↦ prob.γ u i) uStar)
  /-- Positive semidefiniteness of the Hessians of $\phi$, $\psi \circ h$, $\ell_j \circ h$,
  and $\gamma_i$ at $u^*$. -/
  hessians_posSemidef :
    (Optimization.hessianMatrix prob.φ uStar).PosSemidef ∧
    (Optimization.hessianMatrix (fun u ↦ prob.ψ (ss.h u w)) uStar).PosSemidef ∧
    (∀ j : Fin p, (Optimization.hessianMatrix (fun u ↦ prob.ℓ (ss.h u w) j) uStar).PosSemidef) ∧
    (∀ i : Fin m, (Optimization.hessianMatrix (fun u ↦ prob.γ u i) uStar).PosSemidef)
  /-- Positive definiteness of $\nabla^2 \phi(u^*)$. -/
  hessian_φ_posDef : (Optimization.hessianMatrix prob.φ uStar).PosDef

/-- Polyhedral feasible direction set of the safe-gradient quadratic program (Eq. 4) at `(x, u)`
for barrier parameter $\beta > 0$:
$$\{\theta \in \mathbb{R}^{n_u} \mid \tfrac{\partial \ell}{\partial x}(x) J_h(u)\theta \le
-\beta \ell(x),\; \tfrac{\partial \gamma}{\partial u}(u)\theta \le -\beta \gamma(u)\}.$$ -/
noncomputable def cbfConstraintSet {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n_u)) :
    Set (EuclideanSpace ℝ (Fin n_u)) :=
  {θ | (∀ j : Fin p, fderiv ℝ prob.ℓ x (jacobianH ss u θ) j ≤ -β * prob.ℓ x j) ∧
       (∀ i : Fin m, fderiv ℝ prob.γ u θ i ≤ -β * prob.γ u i)}

/-- **Assumption 5 (`as:feasibility`)**: nonemptiness of the safe-gradient QP constraint set
`cbfConstraintSet ss prob β x u` for all $x \in \mathcal{X}$ and $u \in \mathcal{U}_c$. -/
def HasControllerFeasibility {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ) : Prop :=
  ∀ x ∈ plant.X, ∀ u ∈ plant.Uc, (cbfConstraintSet ss prob β x u).Nonempty

/-- Unconstrained negative gradient descent direction
$-(\nabla \phi(u) + J_h(u)^\top \nabla \psi(x))$ in Eq. (4). -/
noncomputable def nominalDescentDir {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_u) :=
  -(gradient prob.φ u + (ContinuousLinearMap.adjoint (jacobianH ss u)) (gradient prob.ψ x))

/-- Closedness of `cbfConstraintSet ss prob β x u`. -/
theorem isClosed_cbfConstraintSet {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n_u)) :
    IsClosed (cbfConstraintSet ss prob β x u) := by
  have heq : cbfConstraintSet ss prob β x u =
      (⋂ j : Fin p, {θ | fderiv ℝ prob.ℓ x (jacobianH ss u θ) j ≤ -β * prob.ℓ x j}) ∩
      (⋂ i : Fin m, {θ | fderiv ℝ prob.γ u θ i ≤ -β * prob.γ u i}) := by
    ext θ; simp [cbfConstraintSet]
  rw [heq]
  refine (isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const)
  · exact (EuclideanSpace.proj j).continuous.comp
      ((fderiv ℝ prob.ℓ x).continuous.comp (jacobianH ss u).continuous)
  · exact (EuclideanSpace.proj i).continuous.comp (fderiv ℝ prob.γ u).continuous

/-- Convexity of `cbfConstraintSet ss prob β x u`. -/
theorem convex_cbfConstraintSet {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n_u)) :
    Convex ℝ (cbfConstraintSet ss prob β x u) := by
  intro θ₁ h₁ θ₂ h₂ a₁ a₂ ha₁ ha₂ hab
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hlin : fderiv ℝ prob.ℓ x (jacobianH ss u (a₁ • θ₁ + a₂ • θ₂)) j =
        a₁ * fderiv ℝ prob.ℓ x (jacobianH ss u θ₁) j +
        a₂ * fderiv ℝ prob.ℓ x (jacobianH ss u θ₂) j := by
      simp [map_add, map_smul]
    rw [hlin]
    calc a₁ * fderiv ℝ prob.ℓ x (jacobianH ss u θ₁) j +
          a₂ * fderiv ℝ prob.ℓ x (jacobianH ss u θ₂) j
        ≤ a₁ * (-β * prob.ℓ x j) + a₂ * (-β * prob.ℓ x j) :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.1 j) ha₁)
            (mul_le_mul_of_nonneg_left (h₂.1 j) ha₂)
      _ = -β * prob.ℓ x j := by rw [← add_mul, hab, one_mul]
  · have hlin : fderiv ℝ prob.γ u (a₁ • θ₁ + a₂ • θ₂) i =
        a₁ * fderiv ℝ prob.γ u θ₁ i + a₂ * fderiv ℝ prob.γ u θ₂ i := by
      simp [map_add, map_smul]
    rw [hlin]
    calc a₁ * fderiv ℝ prob.γ u θ₁ i + a₂ * fderiv ℝ prob.γ u θ₂ i
        ≤ a₁ * (-β * prob.γ u i) + a₂ * (-β * prob.γ u i) :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2 i) ha₁)
            (mul_le_mul_of_nonneg_left (h₂.2 i) ha₂)
      _ = -β * prob.γ u i := by rw [← add_mul, hab, one_mul]

/-- Approximate projected gradient controller $F_\beta(x, u)$ (Eq. 4), defined as the unique
Euclidean projection of $-(\nabla \phi(u) + J_h(u)^\top \nabla \psi(x))$ onto
`cbfConstraintSet ss prob β x u` when nonempty (and `0` otherwise). -/
noncomputable def safeGradientController {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_u) := by
  classical
  exact if hne : (cbfConstraintSet ss prob β x u).Nonempty then
    GameTheory.hilbertProjection (cbfConstraintSet ss prob β x u) hne
      (isClosed_cbfConstraintSet ss prob β x u).isComplete
      (convex_cbfConstraintSet ss prob β x u) (nominalDescentDir ss prob x u)
  else 0

/-- Simplification of `safeGradientController` when `cbfConstraintSet` is nonempty. -/
@[simp]
theorem safeGradientController_eq_hilbertProjection {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n_u)}
    (hne : (cbfConstraintSet ss prob β x u).Nonempty) :
    safeGradientController ss prob β x u =
      GameTheory.hilbertProjection (cbfConstraintSet ss prob β x u) hne
        (isClosed_cbfConstraintSet ss prob β x u).isComplete
        (convex_cbfConstraintSet ss prob β x u) (nominalDescentDir ss prob x u) := by
  unfold safeGradientController
  split_ifs
  rfl

/-- Membership of $F_\beta(x, u)$ in `cbfConstraintSet ss prob β x u` whenever nonempty. -/
theorem safeGradientController_mem {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n_u)}
    (hne : (cbfConstraintSet ss prob β x u).Nonempty) :
    safeGradientController ss prob β x u ∈ cbfConstraintSet ss prob β x u := by
  rw [safeGradientController_eq_hilbertProjection ss prob β hne]
  exact GameTheory.hilbertProjection_mem _ hne _ _ _

/-- Interconnected closed-loop vector field $F(z, w) = (f(x, u, w), \eta F_\beta(x, u))$ (Eq. 5). -/
noncomputable def interconnectedField {n n_u n_w p m : ℕ} (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin n_w))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) :=
  (plant.f z.1 z.2 w, η • safeGradientController ss prob β z.1 z.2)

/-- Classical trajectory `(x(t), u(t))` of the interconnected closed-loop system (Eq. 5) on an
interval `I`. -/
def IsInterconnectedSolOn {n n_u n_w p m : ℕ} (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin n_w))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (I : Set ℝ) : Prop :=
  (∀ t ∈ I, x t ∈ plant.X) ∧
  (∀ t ∈ I, HasDerivWithinAt x (plant.f (x t) (u t) w) I t) ∧
  (∀ t ∈ I, HasDerivWithinAt u (η • safeGradientController ss prob β (x t) (u t)) I t)

end Papers.arxiv_2311_18020
