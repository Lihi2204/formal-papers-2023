module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v1), https://arxiv.org/abs/2303.05607v1, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ParametricKKT
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Finite-Horizon MPC and Standard Parametric Nonlinear Programming

Core definitions and first- and second-order optimality interfaces for the discrete-time
finite-horizon model predictive control (MPC) problem and its standard parametric nonlinear
program (NLP) transcription in `arXiv:2303.05607v1`:

1. **Parametric nonlinear program (`ParametricNLP`)**: specialization of
   `Optimization.ParametricNLP` to `EuclideanSpace ℝ (Fin _)`, with uncurried maps, regularity
   predicates `ParametricNLP.HasC2Regularity` and `ParametricNLP.HasC3Regularity`, primal Lagrangian
   gradient `ParametricNLP.lagrangianGrad`, active inequality finset `ParametricNLP.activeFinset`,
   KKT optimality `ParametricNLP.IsKKTPoint`, strict complementarity
   `ParametricNLP.HasStrictComplementarity`, LICQ `ParametricNLP.HasLICQ`, SSOSC
   `ParametricNLP.HasSSOSC`, and strict/isolated local optimality theorems.
2. **Finite-horizon discrete-time MPC (`MPCProblem`)**: rolled-out state trajectories
   `MPCProblem.stateSeq`, path and terminal feasibility `MPCProblem.IsFeasibleInputSeq`,
   finite-horizon cost `MPCProblem.horizonCost`, optimal value function `MPCProblem.optimalValue`,
   implicit optimal feedback policy `MPCProblem.IsOptimalPolicy`, bridges to
   `Dynamics.mpcRollout` / `Dynamics.mpcCost` / `Dynamics.mpcFeasibleControls` /
   `Dynamics.IsMPCOptimalSeq` / `Dynamics.mpcOptimalValue` / `Dynamics.IsMPCFeedbackLaw`, and
   single-shooting NLP transcription `MPCProblem.singleShootingNLP`.

## Source correspondence

Anchored to `main_PredCorrDataAug.tex` (`arXiv:2303.05607v1`,
lines 121–203): `\label{Eq:MPC}` (`MPCProblem` and its rollout/feasibility/cost/value/policy
bridges and `singleShootingNLP`), `\label{asm:UniqueMinima}` (`ParametricNLP` and KKT/LICQ/SSOSC
predicates and local minimizer theorems).

## Formalization notes

See `Papers/arxiv_2303_05607/README.md` (`## Formalization Notes`) for mathematical notes on
statement conditions in `arXiv:2303.05607v1`.
-/

@[expose] public section

namespace Dynamics

open scoped BigOperators

/-- Discrete-time state rollout `x_{k+1} = f k x_k (u k)` from initial state `x₀`. -/
def stateRollout {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | k + 1 => f k (stateRollout f x₀ u k) (u k)

@[simp]
theorem stateRollout_zero {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) :
    stateRollout f x₀ u 0 = x₀ := rfl

@[simp]
theorem stateRollout_succ {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) (k : ℕ) :
    stateRollout f x₀ u (k + 1) = f k (stateRollout f x₀ u k) (u k) := rfl

/-- Finite-horizon time-invariant state rollout under control sequence `u : Fin N → U`. -/
def mpcRollout {X U : Type*} (f : X → U → X) (x₀ : X) {N : ℕ} (u : Fin N → U) : ℕ → X
  | 0 => x₀
  | k + 1 => if hk : k < N then f (mpcRollout f x₀ u k) (u ⟨k, hk⟩) else mpcRollout f x₀ u k

/-- For `k ≤ N`, `mpcRollout` agrees with `stateRollout` on the restricted control prefix. -/
theorem mpcRollout_eq_stateRollout {X U : Type*} (f : X → U → X) (x₀ : X) (N : ℕ)
    (u : ℕ → U) {k : ℕ} (hk : k ≤ N) :
    mpcRollout f x₀ (fun i : Fin N ↦ u i.1) k = stateRollout (fun _ x v ↦ f x v) x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < N := Nat.lt_of_succ_le hk
    simp [mpcRollout, hk', ih (Nat.le_of_lt hk')]

/-- Feasible finite-horizon control sequences satisfying path and terminal constraints. -/
def mpcFeasibleControls {X U : Type*} (f : X → U → X) (Z : Set (X × U)) (Xf : Set X)
    (N : ℕ) (x₀ : X) : Set (Fin N → U) :=
  {u | (∀ k : Fin N, (mpcRollout f x₀ u k.1, u k) ∈ Z) ∧ mpcRollout f x₀ u N ∈ Xf}

theorem mem_mpcFeasibleControls_iff {X U : Type*} (f : X → U → X) (Z : Set (X × U))
    (Xf : Set X) (N : ℕ) (x₀ : X) (u : Fin N → U) :
    u ∈ mpcFeasibleControls f Z Xf N x₀ ↔
      (∀ k : Fin N, (mpcRollout f x₀ u k.1, u k) ∈ Z) ∧ mpcRollout f x₀ u N ∈ Xf :=
  Iff.rfl

/-- Finite-horizon MPC cost `∑_{k=0}^{N-1} ℓ(x_k, u_k) + V_f(x_N)`. -/
def mpcCost {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (N : ℕ) (x₀ : X) (u : Fin N → U) : ℝ :=
  (∑ k : Fin N, ℓ (mpcRollout f x₀ u k.1) (u k)) + Vf (mpcRollout f x₀ u N)

theorem mpcCost_def {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (N : ℕ) (x₀ : X) (u : Fin N → U) :
    mpcCost f ℓ Vf N x₀ u =
      (∑ k : Fin N, ℓ (mpcRollout f x₀ u k.1) (u k)) + Vf (mpcRollout f x₀ u N) := rfl

/-- Global optimality predicate for a finite-horizon MPC control sequence `uStar`. -/
def IsMPCOptimalSeq {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (Z : Set (X × U)) (Xf : Set X) (N : ℕ) (x₀ : X) (uStar : Fin N → U) : Prop :=
  uStar ∈ mpcFeasibleControls f Z Xf N x₀ ∧
    ∀ u, u ∈ mpcFeasibleControls f Z Xf N x₀ →
      mpcCost f ℓ Vf N x₀ uStar ≤ mpcCost f ℓ Vf N x₀ u

theorem isMPCOptimalSeq_iff {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (Z : Set (X × U)) (Xf : Set X) (N : ℕ) (x₀ : X) (uStar : Fin N → U) :
    IsMPCOptimalSeq f ℓ Vf Z Xf N x₀ uStar ↔
      uStar ∈ mpcFeasibleControls f Z Xf N x₀ ∧
        ∀ u, u ∈ mpcFeasibleControls f Z Xf N x₀ →
          mpcCost f ℓ Vf N x₀ uStar ≤ mpcCost f ℓ Vf N x₀ u := Iff.rfl

/-- Optimal finite-horizon MPC value function defined via `sInf` over feasible controls. -/
noncomputable def mpcOptimalValue {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (Z : Set (X × U)) (Xf : Set X) (N : ℕ) (x₀ : X) : ℝ :=
  sInf (mpcCost f ℓ Vf N x₀ '' mpcFeasibleControls f Z Xf N x₀)

theorem mpcOptimalValue_def {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (Z : Set (X × U)) (Xf : Set X) (N : ℕ) (x₀ : X) :
    mpcOptimalValue f ℓ Vf Z Xf N x₀ =
      sInf (mpcCost f ℓ Vf N x₀ '' mpcFeasibleControls f Z Xf N x₀) := rfl

/-- An optimal MPC control sequence achieves `mpcOptimalValue`. -/
theorem IsMPCOptimalSeq.mpcCost_eq_mpcOptimalValue {X U : Type*} {f : X → U → X}
    {ℓ : X → U → ℝ} {Vf : X → ℝ} {Z : Set (X × U)} {Xf : Set X} {N : ℕ} {x₀ : X}
    {uStar : Fin N → U} (h : IsMPCOptimalSeq f ℓ Vf Z Xf N x₀ uStar) :
    mpcCost f ℓ Vf N x₀ uStar = mpcOptimalValue f ℓ Vf Z Xf N x₀ := by
  apply le_antisymm
  · exact le_csInf ⟨_, ⟨uStar, h.1, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact h.2 u hu)
  · exact csInf_le ⟨mpcCost f ℓ Vf N x₀ uStar, by rintro _ ⟨u, hu, rfl⟩; exact h.2 u hu⟩
      ⟨uStar, h.1, rfl⟩

/-- Feasible initial-state region within `X₀` admitting at least one feasible control sequence. -/
def mpcFeasibleRegion {X U : Type*} (f : X → U → X) (X₀ : Set X) (Z : Set (X × U))
    (Xf : Set X) (N : ℕ) : Set X :=
  {x₀ | x₀ ∈ X₀ ∧ (mpcFeasibleControls f Z Xf N x₀).Nonempty}

theorem mem_mpcFeasibleRegion_iff {X U : Type*} (f : X → U → X) (X₀ : Set X)
    (Z : Set (X × U)) (Xf : Set X) (N : ℕ) (x₀ : X) :
    x₀ ∈ mpcFeasibleRegion f X₀ Z Xf N ↔
      x₀ ∈ X₀ ∧ (mpcFeasibleControls f Z Xf N x₀).Nonempty := Iff.rfl

/-- Receding-horizon MPC feedback law selecting the first input of an optimal sequence. -/
def IsMPCFeedbackLaw {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (X₀ : Set X) (Z : Set (X × U)) (Xf : Set X) (N : ℕ) (hN : 1 ≤ N)
    (κ : X → U) : Prop :=
  ∀ x₀ ∈ mpcFeasibleRegion f X₀ Z Xf N,
    ∃ uStar, IsMPCOptimalSeq f ℓ Vf Z Xf N x₀ uStar ∧ κ x₀ = uStar ⟨0, hN⟩

theorem isMPCFeedbackLaw_iff {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (X₀ : Set X) (Z : Set (X × U)) (Xf : Set X) (N : ℕ) (hN : 1 ≤ N)
    (κ : X → U) :
    IsMPCFeedbackLaw f ℓ Vf X₀ Z Xf N hN κ ↔
      ∀ x₀ ∈ mpcFeasibleRegion f X₀ Z Xf N,
        ∃ uStar, IsMPCOptimalSeq f ℓ Vf Z Xf N x₀ uStar ∧ κ x₀ = uStar ⟨0, hN⟩ := Iff.rfl

end Dynamics

namespace Papers.arxiv_2303_05607

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Standard Parametric Nonlinear Program (`Eq:NLP`) and KKT Bridges -/

/-- Standard parametric nonlinear program `Π(p)`:
`min_w J(w, p)` subject to `c(w, p) = 0` and `g(w, p) ≤ 0`. -/
abbrev ParametricNLP (n_w n_p n_c n_g : ℕ) : Type :=
  Optimization.ParametricNLP (EuclideanSpace ℝ (Fin n_w)) (EuclideanSpace ℝ (Fin n_p))
    (Fin n_c) (Fin n_g)

namespace ParametricNLP

section Basic
variable {n_w n_p n_c n_g : ℕ}

/-- Uncurried objective `(w, p) ↦ P.obj w p` on the product space. -/
def objUncurry (P : ParametricNLP n_w n_p n_c n_g) :
    EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ :=
  Function.uncurry P.obj

theorem objUncurry_def (P : ParametricNLP n_w n_p n_c n_g) :
    P.objUncurry = Function.uncurry P.obj := rfl
@[simp, grind =]
theorem objUncurry_apply (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    P.objUncurry (w, p) = P.obj w p := rfl

/-- Uncurried `i`-th equality constraint `(w, p) ↦ P.eqCon i w p`. -/
def eqConUncurry (P : ParametricNLP n_w n_p n_c n_g) (i : Fin n_c) :
    EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ :=
  Function.uncurry (P.eqCon i)

theorem eqConUncurry_def (P : ParametricNLP n_w n_p n_c n_g) (i : Fin n_c) :
    P.eqConUncurry i = Function.uncurry (P.eqCon i) := rfl
@[simp, grind =]
theorem eqConUncurry_apply (P : ParametricNLP n_w n_p n_c n_g) (i : Fin n_c)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    P.eqConUncurry i (w, p) = P.eqCon i w p := rfl

/-- Uncurried `j`-th inequality constraint `(w, p) ↦ P.ineqCon j w p`. -/
def ineqConUncurry (P : ParametricNLP n_w n_p n_c n_g) (j : Fin n_g) :
    EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ :=
  Function.uncurry (P.ineqCon j)

theorem ineqConUncurry_def (P : ParametricNLP n_w n_p n_c n_g) (j : Fin n_g) :
    P.ineqConUncurry j = Function.uncurry (P.ineqCon j) := rfl
@[simp, grind =]
theorem ineqConUncurry_apply (P : ParametricNLP n_w n_p n_c n_g) (j : Fin n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    P.ineqConUncurry j (w, p) = P.ineqCon j w p := rfl

/-- Joint $C^2$ regularity of `P` at `(w, p)`. -/
def HasC2Regularity (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) : Prop :=
  Optimization.ParametricNLP.HasC2Regularity P w p

@[simp, grind =]
theorem hasC2Regularity_iff (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    P.HasC2Regularity w p ↔
      ContDiffAt ℝ 2 (Function.uncurry P.obj) (w, p) ∧
        (∀ i, ContDiffAt ℝ 2 (Function.uncurry (P.eqCon i)) (w, p)) ∧
        (∀ j, ContDiffAt ℝ 2 (Function.uncurry (P.ineqCon j)) (w, p)) := Iff.rfl

/-- Joint $C^3$ regularity of `P` at `(w, p)`. -/
def HasC3Regularity (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) : Prop :=
  ContDiffAt ℝ 3 (Function.uncurry P.obj) (w, p) ∧
    (∀ i, ContDiffAt ℝ 3 (Function.uncurry (P.eqCon i)) (w, p)) ∧
    (∀ j, ContDiffAt ℝ 3 (Function.uncurry (P.ineqCon j)) (w, p))

@[simp, grind =]
theorem hasC3Regularity_iff (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    P.HasC3Regularity w p ↔
      ContDiffAt ℝ 3 (Function.uncurry P.obj) (w, p) ∧
        (∀ i, ContDiffAt ℝ 3 (Function.uncurry (P.eqCon i)) (w, p)) ∧
        (∀ j, ContDiffAt ℝ 3 (Function.uncurry (P.ineqCon j)) (w, p)) := Iff.rfl

/-- Joint $C^3$ regularity implies joint $C^2$ regularity. -/
theorem HasC3Regularity.hasC2Regularity {P : ParametricNLP n_w n_p n_c n_g}
    {w : EuclideanSpace ℝ (Fin n_w)} {p : EuclideanSpace ℝ (Fin n_p)}
    (h : P.HasC3Regularity w p) : P.HasC2Regularity w p :=
  ⟨h.1.of_le (by norm_num), fun i ↦ (h.2.1 i).of_le (by norm_num),
    fun j ↦ (h.2.2 j).of_le (by norm_num)⟩

/-- Primal gradient `∇_w L(w, p, λ, μ)` in `EuclideanSpace ℝ (Fin n_w)`. -/
noncomputable def lagrangianGrad (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) : EuclideanSpace ℝ (Fin n_w) :=
  ∇ (fun x ↦ P.lagrangian x p lam mu) w

theorem lagrangianGrad_def (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    P.lagrangianGrad w lam mu p = ∇ (fun x ↦ P.lagrangian x p lam mu) w := rfl

/-- Gradient decomposition `∇_w L(w, p, λ, μ) = ∇_w J + ∑ λ_i ∇_w c_i + ∑ μ_j ∇_w g_j`. -/
theorem lagrangianGrad_eq_gradient_add (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p))
    (hObj : DifferentiableAt ℝ (fun x ↦ P.obj x p) w)
    (hEq : ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) w)
    (hIneq : ∀ j, DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) w) :
    P.lagrangianGrad w lam mu p =
      ∇ (fun x ↦ P.obj x p) w +
        (∑ i, lam i • ∇ (fun x ↦ P.eqCon i x p) w) +
        (∑ j, mu j • ∇ (fun x ↦ P.ineqCon j x p) w) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_sum, map_sum]
  refine (hObj.hasGradientAt.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦ ?_)).add
    (HasFDerivAt.fun_sum fun j _ ↦ ?_)
  · simpa [map_smul] using (hEq i).hasGradientAt.hasFDerivAt.const_mul (lam i)
  · simpa [map_smul] using (hIneq j).hasGradientAt.hasFDerivAt.const_mul (mu j)

/-- Inner product with `P.lagrangianGrad` equals the Fréchet derivative of `P.lagrangian`. -/
theorem inner_lagrangianGrad_eq_fderiv (P : ParametricNLP n_w n_p n_c n_g)
    (w v : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    ⟪P.lagrangianGrad w lam mu p, v⟫_ℝ =
      fderiv ℝ (fun x ↦ P.lagrangian x p lam mu) w v := by
  rw [lagrangianGrad_def]
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_w))
    (∇ (fun x ↦ P.lagrangian x p lam mu) w) v = _
  simp [gradient]

/-- Active inequality constraint index finset `{j | g_j(w, p) = 0}` at `(w, p)`. -/
noncomputable def activeFinset (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) : Finset (Fin n_g) := by
  classical
  exact Finset.univ.filter fun j ↦ P.ineqCon j w p = 0

theorem activeFinset_def (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    P.activeFinset w p =
      @Finset.filter (Fin n_g) (fun j ↦ P.ineqCon j w p = 0)
        (Classical.decPred _) Finset.univ := rfl
@[simp, grind =]
theorem mem_activeFinset_iff (P : ParametricNLP n_w n_p n_c n_g)
    {w : EuclideanSpace ℝ (Fin n_w)} {p : EuclideanSpace ℝ (Fin n_p)} {j : Fin n_g} :
    j ∈ P.activeFinset w p ↔ P.ineqCon j w p = 0 := by
  classical
  simp [activeFinset]
@[grind =]
theorem mem_activeFinset_iff_mem_activeSet (P : ParametricNLP n_w n_p n_c n_g)
    {w : EuclideanSpace ℝ (Fin n_w)} {p : EuclideanSpace ℝ (Fin n_p)} {j : Fin n_g} :
    j ∈ P.activeFinset w p ↔ j ∈ Optimization.ParametricNLP.activeSet P w p := by
  simp [Optimization.ParametricNLP.mem_activeSet_iff]

/-- Karush–Kuhn–Tucker optimality predicate for `Π(p)` at primal-dual vector `(w, λ, μ)`. -/
def IsKKTPoint (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) : Prop :=
  Optimization.ParametricNLP.IsKKT P w p lam mu

theorem isKKTPoint_def (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    P.IsKKTPoint w lam mu p = Optimization.ParametricNLP.IsKKT P w p lam mu := rfl

/-- Characterization of `P.IsKKTPoint` via feasibility, dual nonnegativity, complementary
slackness, and vanishing `P.lagrangianGrad`. -/
@[simp, grind =]
theorem isKKTPoint_iff (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    P.IsKKTPoint w lam mu p ↔
      P.IsFeasible w p ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * P.ineqCon j w p = 0) ∧
        P.lagrangianGrad w lam mu p = 0 := by
  rw [isKKTPoint_def, Optimization.ParametricNLP.isKKT_iff,
    Optimization.ParametricNLP.isFeasible_iff, lagrangianGrad_def]
  have hgrad : ∇ (fun x ↦ P.lagrangian x p lam mu) w = 0 ↔
      fderiv ℝ (fun x ↦ P.lagrangian x p lam mu) w = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_w))).symm.map_eq_zero_iff
  rw [hgrad]
  tauto

/-- Strict complementarity at `(w, μ)` for `Π(p)`: every active inequality multiplier `μ_j > 0`. -/
def HasStrictComplementarity (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) : Prop :=
  Optimization.ParametricNLP.HasStrictComplementarity P w p mu

@[grind =]
theorem hasStrictComplementarity_iff (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    P.HasStrictComplementarity w mu p ↔ ∀ j ∈ P.activeFinset w p, 0 < mu j := by
  simp [HasStrictComplementarity, Optimization.ParametricNLP.hasStrictComplementarity_iff,
    mem_activeFinset_iff]
@[simp, grind =]
theorem hasStrictComplementarity_iff_ineqCon (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    P.HasStrictComplementarity w mu p ↔ ∀ j, P.ineqCon j w p = 0 → 0 < mu j := Iff.rfl

/-- Linear independence constraint qualification (LICQ) for `Π(p)` at `w`. -/
def HasLICQ (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) : Prop :=
  Optimization.ParametricNLP.HasLICQ P w p

@[simp, grind =]
theorem hasLICQ_iff (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    P.HasLICQ w p ↔ Optimization.ParametricNLP.HasLICQ P w p := Iff.rfl

/-- Strong second-order sufficient condition (SSOSC) for `Π(p)` at `(w, λ, μ)`. -/
def HasSSOSC (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) : Prop :=
  Optimization.ParametricNLP.HasSOSC P w p lam mu

@[simp, grind =]
theorem hasSSOSC_iff (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    P.HasSSOSC w lam mu p ↔ Optimization.ParametricNLP.HasSOSC P w p lam mu := Iff.rfl

/-- Under $C^2$ regularity, KKT optimality, strict complementarity, and SSOSC, `w` is a strict
local minimizer of `Π(p)`. -/
theorem isStrictLocalMinOn_of_hasSSOSC (P : ParametricNLP n_w n_p n_c n_g)
    {w : EuclideanSpace ℝ (Fin n_w)} {lam : Fin n_c → ℝ} {mu : Fin n_g → ℝ}
    {p : EuclideanSpace ℝ (Fin n_p)}
    (hC2 : P.HasC2Regularity w p) (hkkt : P.IsKKTPoint w lam mu p)
    (hsc : P.HasStrictComplementarity w mu p) (hssosc : P.HasSSOSC w lam mu p) :
    Optimization.IsStrictLocalMinOn (fun x ↦ P.obj x p) (P.feasibleSet p) w :=
  Optimization.ParametricNLP.isStrictLocalMinOn_of_hasSOSC hC2 hkkt hsc hssosc

/-- Under $C^2$ regularity, KKT optimality, LICQ, strict complementarity, and SSOSC, `w` is an
isolated local minimizer of `Π(p)`. -/
theorem isIsolatedLocalMinOn_of_hasSSOSC (P : ParametricNLP n_w n_p n_c n_g)
    {w : EuclideanSpace ℝ (Fin n_w)} {lam : Fin n_c → ℝ} {mu : Fin n_g → ℝ}
    {p : EuclideanSpace ℝ (Fin n_p)}
    (hC2 : P.HasC2Regularity w p) (hkkt : P.IsKKTPoint w lam mu p)
    (hlicq : P.HasLICQ w p) (hsc : P.HasStrictComplementarity w mu p)
    (hssosc : P.HasSSOSC w lam mu p) :
    Optimization.IsIsolatedLocalMinOn (fun x ↦ P.obj x p) (P.feasibleSet p) w :=
  Optimization.ParametricNLP.isIsolatedLocalMinOn_of_hasSOSC hC2 hkkt hlicq hsc hssosc

end Basic
end ParametricNLP

/-! ### 2. Finite-Horizon MPC Problem (`Eq:MPC`) and Single-Shooting Transcription -/

/-- Finite-horizon discrete-time nonlinear model predictive control problem with `n_x` states,
`n_u` control inputs, and `n_d` model parameters. -/
@[ext]
structure MPCProblem (n_x n_u n_d : ℕ) where
  /-- Prediction horizon length `N`. -/
  horizon : ℕ
  /-- Stage cost `ℓ_Q(x_k, u_k)`. -/
  stageCost : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ
  /-- Terminal cost `ℓ_P(x_N)`. -/
  terminalCost : EuclideanSpace ℝ (Fin n_x) → ℝ
  /-- Discrete-time dynamics `x_{k+1} = f(x_k, u_k, d)`. -/
  dynamics : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
    EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_x)
  /-- Path constraint set `X ⊆ ℝ^{n_x}` for states. -/
  stateSet : Set (EuclideanSpace ℝ (Fin n_x))
  /-- Path constraint set `U ⊆ ℝ^{n_u}` for control inputs. -/
  inputSet : Set (EuclideanSpace ℝ (Fin n_u))
  /-- Terminal state constraint set `X_f ⊆ ℝ^{n_x}`. -/
  terminalSet : Set (EuclideanSpace ℝ (Fin n_x))

/-- Zero-padded extension of a finite-horizon input sequence `Fin N → E` to `ℕ → E`. -/
def extendHorizonInput {E : Type*} [Zero E] (N : ℕ) (u : Fin N → E) (k : ℕ) : E :=
  if hk : k < N then u ⟨k, hk⟩ else 0

theorem extendHorizonInput_def {E : Type*} [Zero E] (N : ℕ) (u : Fin N → E) :
    extendHorizonInput N u = fun k ↦ if hk : k < N then u ⟨k, hk⟩ else 0 := rfl
@[simp, grind =]
theorem extendHorizonInput_lt {E : Type*} [Zero E] {N : ℕ} (u : Fin N → E) {k : ℕ}
    (hk : k < N) : extendHorizonInput N u k = u ⟨k, hk⟩ :=
  dite_eq_left hk
@[simp, grind =]
theorem extendHorizonInput_ge {E : Type*} [Zero E] {N : ℕ} (u : Fin N → E) {k : ℕ}
    (hk : N ≤ k) : extendHorizonInput N u k = 0 :=
  dite_eq_right fun h ↦ absurd h (not_lt.mpr hk)

/-- Stack `u : Fin N → EuclideanSpace ℝ (Fin n_u)` into `w ∈ EuclideanSpace ℝ (Fin (N * n_u))`. -/
def packInputSeq (N n_u : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin (N * n_u)) :=
  WithLp.toLp 2 fun r ↦ (u (finProdFinEquiv.symm r).1).ofLp (finProdFinEquiv.symm r).2

@[simp, grind =]
theorem packInputSeq_apply (N n_u : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin n_u))
    (k : Fin N) (j : Fin n_u) :
    (packInputSeq N n_u u).ofLp (finProdFinEquiv (k, j)) = (u k).ofLp j := by
  unfold packInputSeq; simp only [Equiv.symm_apply_apply]

/-- Unpack `w ∈ EuclideanSpace ℝ (Fin (N * n_u))` into `Fin N → EuclideanSpace ℝ (Fin n_u)`. -/
def unpackInputSeq (N n_u : ℕ) (w : EuclideanSpace ℝ (Fin (N * n_u))) :
    Fin N → EuclideanSpace ℝ (Fin n_u) :=
  fun k ↦ WithLp.toLp 2 fun j ↦ w.ofLp (finProdFinEquiv (k, j))

@[simp, grind =]
theorem unpackInputSeq_apply (N n_u : ℕ) (w : EuclideanSpace ℝ (Fin (N * n_u)))
    (k : Fin N) (j : Fin n_u) :
    (unpackInputSeq N n_u w k).ofLp j = w.ofLp (finProdFinEquiv (k, j)) := rfl
@[simp, grind =]
theorem unpackInputSeq_packInputSeq (N n_u : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    unpackInputSeq N n_u (packInputSeq N n_u u) = u := by
  ext k j; simp
@[simp, grind =]
theorem packInputSeq_unpackInputSeq (N n_u : ℕ) (w : EuclideanSpace ℝ (Fin (N * n_u))) :
    packInputSeq N n_u (unpackInputSeq N n_u w) = w := by
  ext r; unfold packInputSeq
  change (unpackInputSeq N n_u w (finProdFinEquiv.symm r).1).ofLp (finProdFinEquiv.symm r).2 =
    w.ofLp r
  rw [unpackInputSeq_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

/-- Pack `x₀` and `d` into `p ∈ EuclideanSpace ℝ (Fin (n_x + n_d))`. -/
def packStateParam (n_x n_d : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) : EuclideanSpace ℝ (Fin (n_x + n_d)) :=
  WithLp.toLp 2 (Sum.elim x₀.ofLp d.ofLp ∘ finSumFinEquiv.symm)

@[grind =]
theorem packStateParam_apply_inl (n_x n_d : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (i : Fin n_x) :
    (packStateParam n_x n_d x₀ d).ofLp (finSumFinEquiv (Sum.inl i)) = x₀.ofLp i := by
  unfold packStateParam; simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
@[grind =]
theorem packStateParam_apply_inr (n_x n_d : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (j : Fin n_d) :
    (packStateParam n_x n_d x₀ d).ofLp (finSumFinEquiv (Sum.inr j)) = d.ofLp j := by
  unfold packStateParam; simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

/-- Extract initial state `x₀ ∈ ℝ^{n_x}` from `p ∈ EuclideanSpace ℝ (Fin (n_x + n_d))`. -/
def unpackInitState (n_x n_d : ℕ) (p : EuclideanSpace ℝ (Fin (n_x + n_d))) :
    EuclideanSpace ℝ (Fin n_x) :=
  WithLp.toLp 2 fun i ↦ p.ofLp (finSumFinEquiv (Sum.inl i))

@[simp, grind =]
theorem unpackInitState_apply (n_x n_d : ℕ) (p : EuclideanSpace ℝ (Fin (n_x + n_d))) (i : Fin n_x) :
    (unpackInitState n_x n_d p).ofLp i = p.ofLp (finSumFinEquiv (Sum.inl i)) := rfl

/-- Extract model parameter `d ∈ ℝ^{n_d}` from `p ∈ EuclideanSpace ℝ (Fin (n_x + n_d))`. -/
def unpackModelParam (n_x n_d : ℕ) (p : EuclideanSpace ℝ (Fin (n_x + n_d))) :
    EuclideanSpace ℝ (Fin n_d) :=
  WithLp.toLp 2 fun j ↦ p.ofLp (finSumFinEquiv (Sum.inr j))

@[simp, grind =]
theorem unpackModelParam_apply (n_x n_d : ℕ) (p : EuclideanSpace ℝ (Fin (n_x + n_d)))
    (j : Fin n_d) :
    (unpackModelParam n_x n_d p).ofLp j = p.ofLp (finSumFinEquiv (Sum.inr j)) := rfl
@[simp, grind =]
theorem unpackInitState_packStateParam (n_x n_d : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) :
    unpackInitState n_x n_d (packStateParam n_x n_d x₀ d) = x₀ := by
  ext i; simp only [unpackInitState_apply, packStateParam_apply_inl]
@[simp, grind =]
theorem unpackModelParam_packStateParam (n_x n_d : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) :
    unpackModelParam n_x n_d (packStateParam n_x n_d x₀ d) = d := by
  ext j; simp only [unpackModelParam_apply, packStateParam_apply_inr]

namespace MPCProblem

section Basic
variable {n_x n_u n_d : ℕ}

/-- Rolled-out discrete-time state trajectory from `x₀` under parameter `d` and input `u`. -/
def stateSeq (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u))
    (k : ℕ) : EuclideanSpace ℝ (Fin n_x) :=
  Dynamics.stateRollout (fun _ x v ↦ M.dynamics x v d) x₀ (extendHorizonInput M.horizon u) k

theorem stateSeq_def (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) :
    M.stateSeq x₀ d u =
      Dynamics.stateRollout (fun _ x v ↦ M.dynamics x v d) x₀ (extendHorizonInput M.horizon u) :=
  rfl
@[simp, grind =]
theorem stateSeq_zero (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) :
    M.stateSeq x₀ d u 0 = x₀ := rfl
@[simp, grind =]
theorem stateSeq_succ_lt (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u))
    {k : ℕ} (hk : k < M.horizon) :
    M.stateSeq x₀ d u (k + 1) = M.dynamics (M.stateSeq x₀ d u k) (u ⟨k, hk⟩) d := by
  simp [stateSeq_def, hk]

/-- For `k ≤ M.horizon`, `M.stateSeq x₀ d u k` coincides with `Dynamics.mpcRollout`. -/
theorem stateSeq_eq_mpcRollout (M : MPCProblem n_x n_u n_d)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (d : EuclideanSpace ℝ (Fin n_d))
    (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) {k : ℕ} (hk : k ≤ M.horizon) :
    M.stateSeq x₀ d u k = Dynamics.mpcRollout (fun x v ↦ M.dynamics x v d) x₀ u k := by
  have hu : (fun i : Fin M.horizon ↦ extendHorizonInput M.horizon u i.1) = u :=
    funext fun i ↦ extendHorizonInput_lt u i.2
  rw [stateSeq_def, ← Dynamics.mpcRollout_eq_stateRollout (fun x v ↦ M.dynamics x v d) x₀
    M.horizon (extendHorizonInput M.horizon u) hk, hu]

/-- Feasibility of a finite-horizon input sequence `u` for initial state `x₀` and parameter `d`. -/
def IsFeasibleInputSeq (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  (∀ k : Fin M.horizon, M.stateSeq x₀ d u k.1 ∈ M.stateSet) ∧
    (∀ k : Fin M.horizon, u k ∈ M.inputSet) ∧
    M.stateSeq x₀ d u M.horizon ∈ M.terminalSet

/-- Exact equivalence between `M.IsFeasibleInputSeq x₀ d u` and membership in
`Dynamics.mpcFeasibleControls`. -/
@[grind =]
theorem isFeasibleInputSeq_iff_mem_mpcFeasibleControls (M : MPCProblem n_x n_u n_d)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (d : EuclideanSpace ℝ (Fin n_d))
    (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) :
    M.IsFeasibleInputSeq x₀ d u ↔
      u ∈ Dynamics.mpcFeasibleControls (fun x v ↦ M.dynamics x v d)
        (M.stateSet ×ˢ M.inputSet) M.terminalSet M.horizon x₀ := by
  simp only [IsFeasibleInputSeq, Dynamics.mem_mpcFeasibleControls_iff, Set.mem_prod,
    forall_and, and_assoc]
  refine and_congr (forall_congr' fun k ↦ ?_) (and_congr_right fun _ ↦ ?_)
  · rw [M.stateSeq_eq_mpcRollout x₀ d u (le_of_lt k.2)]
  · rw [M.stateSeq_eq_mpcRollout x₀ d u le_rfl]

/-- Finite-horizon MPC objective cost `∑_{k=0}^{N-1} ℓ_Q(x_k, u_k) + ℓ_P(x_N)`. -/
def horizonCost (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  (∑ k : Fin M.horizon, M.stageCost (M.stateSeq x₀ d u k.1) (u k)) +
    M.terminalCost (M.stateSeq x₀ d u M.horizon)

@[simp, grind =]
theorem horizonCost_apply (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) :
    M.horizonCost x₀ d u =
      (∑ k : Fin M.horizon, M.stageCost (M.stateSeq x₀ d u k.1) (u k)) +
        M.terminalCost (M.stateSeq x₀ d u M.horizon) := rfl

/-- Exact equality between `M.horizonCost x₀ d u` and `Dynamics.mpcCost`. -/
@[grind =]
theorem horizonCost_eq_mpcCost (M : MPCProblem n_x n_u n_d)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (d : EuclideanSpace ℝ (Fin n_d))
    (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) :
    M.horizonCost x₀ d u =
      Dynamics.mpcCost (fun x v ↦ M.dynamics x v d) M.stageCost M.terminalCost
        M.horizon x₀ u := by
  rw [horizonCost_apply, Dynamics.mpcCost_def, M.stateSeq_eq_mpcRollout x₀ d u le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [M.stateSeq_eq_mpcRollout x₀ d u (le_of_lt k.2)]

/-- Global optimality predicate for a finite-horizon input sequence `uStar` at `(x₀, d)`. -/
def IsOptimalInputSeq (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d))
    (uStar : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  M.IsFeasibleInputSeq x₀ d uStar ∧
    ∀ u, M.IsFeasibleInputSeq x₀ d u → M.horizonCost x₀ d uStar ≤ M.horizonCost x₀ d u

/-- Exact equivalence between `M.IsOptimalInputSeq x₀ d uStar` and `Dynamics.IsMPCOptimalSeq`. -/
@[grind =]
theorem isOptimalInputSeq_iff_isMPCOptimalSeq (M : MPCProblem n_x n_u n_d)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (d : EuclideanSpace ℝ (Fin n_d))
    (uStar : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) :
    M.IsOptimalInputSeq x₀ d uStar ↔
      Dynamics.IsMPCOptimalSeq (fun x v ↦ M.dynamics x v d) M.stageCost M.terminalCost
        (M.stateSet ×ˢ M.inputSet) M.terminalSet M.horizon x₀ uStar := by
  simp only [IsOptimalInputSeq, Dynamics.isMPCOptimalSeq_iff,
    isFeasibleInputSeq_iff_mem_mpcFeasibleControls, horizonCost_eq_mpcCost]

/-- Optimal MPC value function `V^*(x₀, d)` defined via `sInf` over feasible input sequences. -/
noncomputable def optimalValue (M : MPCProblem n_x n_u n_d)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (d : EuclideanSpace ℝ (Fin n_d)) : ℝ :=
  sInf (M.horizonCost x₀ d '' {u | M.IsFeasibleInputSeq x₀ d u})

theorem optimalValue_def (M : MPCProblem n_x n_u n_d) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_d)) :
    M.optimalValue x₀ d = sInf (M.horizonCost x₀ d '' {u | M.IsFeasibleInputSeq x₀ d u}) := rfl

/-- Exact equality between `M.optimalValue x₀ d` and `Dynamics.mpcOptimalValue`. -/
@[simp, grind =]
theorem optimalValue_eq_mpcOptimalValue (M : MPCProblem n_x n_u n_d)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (d : EuclideanSpace ℝ (Fin n_d)) :
    M.optimalValue x₀ d =
      Dynamics.mpcOptimalValue (fun x v ↦ M.dynamics x v d) M.stageCost M.terminalCost
        (M.stateSet ×ˢ M.inputSet) M.terminalSet M.horizon x₀ := by
  simp only [optimalValue_def, Dynamics.mpcOptimalValue_def,
    isFeasibleInputSeq_iff_mem_mpcFeasibleControls, horizonCost_eq_mpcCost]
  rfl

/-- Optimal value at `(x₀, d)` equals `M.horizonCost x₀ d uStar` for any optimal `uStar`. -/
theorem optimalValue_eq_of_isOptimalInputSeq (M : MPCProblem n_x n_u n_d)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {d : EuclideanSpace ℝ (Fin n_d)}
    {uStar : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)}
    (hOpt : M.IsOptimalInputSeq x₀ d uStar) :
    M.optimalValue x₀ d = M.horizonCost x₀ d uStar := by
  rw [optimalValue_eq_mpcOptimalValue, horizonCost_eq_mpcCost]
  have h := (M.isOptimalInputSeq_iff_isMPCOptimalSeq x₀ d uStar).1 hOpt
  exact h.mpcCost_eq_mpcOptimalValue.symm

/-- Implicit optimal MPC feedback policy relation `u^* = π^*(x(t), d)`. -/
def IsOptimalPolicy (M : MPCProblem n_x n_u n_d)
    (πStar : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_d) →
      EuclideanSpace ℝ (Fin n_u))
    (hN : 0 < M.horizon) : Prop :=
  ∀ x₀ d, (∃ u, M.IsFeasibleInputSeq x₀ d u) →
    ∃ uStar, M.IsOptimalInputSeq x₀ d uStar ∧ πStar x₀ d = uStar ⟨0, hN⟩

/-- Exact equivalence between `M.IsOptimalPolicy πStar hN` and `Dynamics.IsMPCFeedbackLaw` across
all model parameters `d`. -/
@[grind =]
theorem isOptimalPolicy_iff_isMPCFeedbackLaw (M : MPCProblem n_x n_u n_d)
    (πStar : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_d) →
      EuclideanSpace ℝ (Fin n_u))
    (hN : 1 ≤ M.horizon) :
    M.IsOptimalPolicy πStar hN ↔
      ∀ d, Dynamics.IsMPCFeedbackLaw (fun x v ↦ M.dynamics x v d) M.stageCost M.terminalCost
        Set.univ (M.stateSet ×ˢ M.inputSet) M.terminalSet M.horizon hN
        (fun x₀ ↦ πStar x₀ d) := by
  simp only [IsOptimalPolicy, Dynamics.isMPCFeedbackLaw_iff, Dynamics.mem_mpcFeasibleRegion_iff,
    Set.mem_univ, true_and, Set.Nonempty, isFeasibleInputSeq_iff_mem_mpcFeasibleControls,
    isOptimalInputSeq_iff_isMPCOptimalSeq]
  exact ⟨fun h d x₀ hu ↦ h x₀ d hu, fun h x₀ d hu ↦ h d x₀ hu⟩

/-- Single-shooting parametric NLP transcription of `M` with decision `w ∈ ℝ^{N * n_u}`,
parameter `p = (x₀, d) ∈ ℝ^{n_x + n_d}`, `0` equalities, and inequalities `ineqCon j w p ≤ 0`. -/
def singleShootingNLP (M : MPCProblem n_x n_u n_d) {n_g : ℕ}
    (ineqCon : Fin n_g → EuclideanSpace ℝ (Fin (M.horizon * n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_d)) → ℝ) :
    ParametricNLP (M.horizon * n_u) (n_x + n_d) 0 n_g where
  obj w p :=
    M.horizonCost (unpackInitState n_x n_d p) (unpackModelParam n_x n_d p)
      (unpackInputSeq M.horizon n_u w)
  eqCon := Fin.elim0
  ineqCon := ineqCon

@[simp, grind =]
theorem singleShootingNLP_obj_apply (M : MPCProblem n_x n_u n_d) {n_g : ℕ}
    (ineqCon : Fin n_g → EuclideanSpace ℝ (Fin (M.horizon * n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_d)) → ℝ)
    (w : EuclideanSpace ℝ (Fin (M.horizon * n_u)))
    (p : EuclideanSpace ℝ (Fin (n_x + n_d))) :
    (M.singleShootingNLP ineqCon).obj w p =
      M.horizonCost (unpackInitState n_x n_d p) (unpackModelParam n_x n_d p)
        (unpackInputSeq M.horizon n_u w) := rfl

/-- Evaluating the objective of `M.singleShootingNLP ineqCon` at stacked inputs
`w = packInputSeq M.horizon n_u u` and parameter `p = packStateParam n_x n_d x₀ d`
recovers `M.horizonCost x₀ d u`. -/
@[grind =]
theorem singleShootingNLP_obj_eq_horizonCost (M : MPCProblem n_x n_u n_d) {n_g : ℕ}
    (ineqCon : Fin n_g → EuclideanSpace ℝ (Fin (M.horizon * n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_d)) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (d : EuclideanSpace ℝ (Fin n_d))
    (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) :
    (M.singleShootingNLP ineqCon).obj (packInputSeq M.horizon n_u u)
      (packStateParam n_x n_d x₀ d) = M.horizonCost x₀ d u := by
  simp only [singleShootingNLP_obj_apply, unpackInitState_packStateParam,
    unpackModelParam_packStateParam, unpackInputSeq_packInputSeq]

/-- Evaluating the objective of `M.singleShootingNLP ineqCon` at stacked inputs and parameters
recovers `Dynamics.mpcCost`. -/
theorem singleShootingNLP_obj_eq_mpcCost (M : MPCProblem n_x n_u n_d) {n_g : ℕ}
    (ineqCon : Fin n_g → EuclideanSpace ℝ (Fin (M.horizon * n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_d)) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (d : EuclideanSpace ℝ (Fin n_d))
    (u : Fin M.horizon → EuclideanSpace ℝ (Fin n_u)) :
    (M.singleShootingNLP ineqCon).obj (packInputSeq M.horizon n_u u)
      (packStateParam n_x n_d x₀ d) =
      Dynamics.mpcCost (fun x v ↦ M.dynamics x v d) M.stageCost M.terminalCost
        M.horizon x₀ u := by
  rw [singleShootingNLP_obj_eq_horizonCost, horizonCost_eq_mpcCost]

/-- Feasibility for `M.singleShootingNLP ineqCon` reduces to `ineqCon j w p ≤ 0` for all `j`. -/
theorem singleShootingNLP_isFeasible_iff (M : MPCProblem n_x n_u n_d) {n_g : ℕ}
    (ineqCon : Fin n_g → EuclideanSpace ℝ (Fin (M.horizon * n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_d)) → ℝ)
    (w : EuclideanSpace ℝ (Fin (M.horizon * n_u)))
    (p : EuclideanSpace ℝ (Fin (n_x + n_d))) :
    (M.singleShootingNLP ineqCon).IsFeasible w p ↔ ∀ j, ineqCon j w p ≤ 0 := by
  simp [Optimization.ParametricNLP.isFeasible_iff, singleShootingNLP]

end Basic
end MPCProblem

end Papers.arxiv_2303_05607
