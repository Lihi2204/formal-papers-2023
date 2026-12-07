module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v2, https://arxiv.org/abs/2309.12758v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12758.PolicyGradients

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Newton-Type and Frank-Wolfe Algorithms for DRMPC

Formalization of Section 5.2 (`\eqref{eq:taylor}`–`\eqref{eq:adaptive}`, Algorithm 1
`\label{alg:NT}`) and Appendix D (Frank-Wolfe oracle `\eqref{FW_oracle}`, adaptive and fully
adaptive step-sizes `\eqref{eq:adaptive_fw}`–`\eqref{eq:fadaptive}`) of Robert D. McAllister and
Peyman Mohajerin Esfahani, *Distributionally Robust Model Predictive Control: Closed-loop Guarantees
and Scalable Algorithms*, `arXiv:2309.12758v2`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».expectedCostHessianMul`, `ntQuadraticModel`,
  `ntQuadraticModel_eq_sub`, `ntQuadraticModel_eq_hessian`: exact second-order Taylor model
  `\eqref{eq:taylor}`.
- `Papers.«arxiv-2309.12758».IsNTMinOracle`, `isNTMinOracle_iff_isMinOn_expectedCostL`,
  `exists_isNTMinOracle`, `IsFWMinOracle`, `exists_isFWMinOracle`: NT and FW subproblem oracles.
- `Papers.«arxiv-2309.12758».adaptiveStepSize`, `ntGap`, `HasLipschitzGradOn`,
  `ntGap_nonneg`, `ntGap_eq_zero_iff_mem_optimalPolicySet`, `fwGap_nonneg`,
  `fwGap_eq_zero_iff_mem_optimalPolicySet`: optimality gap characterizations and descent lemma
  `quadratic_upper_bound_of_lipschitzGrad`.
- `Papers.«arxiv-2309.12758».IsBacktrackAccepted`, `exists_backtrackExponent`,
  `exists_ntOracleChoice`, `ntBacktrackStep`, `ntBacktrackStep_mem_feasiblePolicies`,
  `ntBacktrackStep_descent`, `ntBacktrackStep_strict_descent`, `ntBacktrackStep_fixed_of_optimal`,
  `ntAlgorithmIter`, `ntAlgorithmIter_guarantees`, `ntAlgorithmIter_nonvacuity_example`:
  Algorithm 1 (`\label{alg:NT}`) and unconditional $2 \times 2$ non-vacuity witness.

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 5.2 (`984-1024`): `\eqref{eq:taylor}`–`\eqref{eq:adaptive}`,
  Algorithm 1 (`\label{alg:NT}`).
- Appendix D (`1327-1356`): Frank-Wolfe oracle `\eqref{FW_oracle}`, adaptive and fully adaptive
  step-sizes `\eqref{eq:adaptive_fw}`–`\eqref{eq:fadaptive}`.

## Formalization notes

In `alg:NT`, `paper.tex:1015` prints `\eta` for `\eta_t` on the left-hand side of the sufficient
decrease test; this formalization uses `\eta_t(\beta_t)` as clarified in `\eqref{eq:fadaptive}` at
`paper.tex:1351`.
-/

public section

namespace Papers.arxiv_2309_12758

open Matrix
open scoped InnerProductSpace BigOperators MatrixOrder Matrix.Norms.Frobenius Topology

/-! ### 1. Second-Order Taylor Model, Oracles, Step-Sizes, and Algorithm 1 -/

section ExplicitAlgo

variable {n m q N : ℕ}
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
  (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
  (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n)) (W : Set (DistSpace q))

/-- Hessian action $\nabla_{\theta\theta} L_x(\theta, \mathbf{\Sigma}) \cdot d$ along $d$. -/
noncomputable def expectedCostHessianMul (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (d : PolicyParam N m q) : PolicyParam N m q :=
  let Hu := costMatrixHu A B Q R P N
  ((2 : ℝ) • (Huᵀ * Hu * d.1 * bfS), (2 : ℝ) • Huᵀ.toEuclideanLin (Hu.toEuclideanLin d.2))

theorem expectedCostHessianMul_def (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (d : PolicyParam N m q) :
    expectedCostHessianMul A B Q R P bfS d =
      ((2 : ℝ) • ((costMatrixHu A B Q R P N)ᵀ * costMatrixHu A B Q R P N * d.1 * bfS),
        (2 : ℝ) • (costMatrixHu A B Q R P N)ᵀ.toEuclideanLin
          ((costMatrixHu A B Q R P N).toEuclideanLin d.2)) := by rfl

/-- Second-order Taylor model $\tilde{f}(\vartheta, \theta)$ of $L_x(\cdot, \mathbf{\Sigma})$
around $\theta$ (`\eqref{eq:taylor}`, `paper.tex:984-986`). -/
noncomputable def ntQuadraticModel (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (ϑ : PolicyParam N m q) : ℝ :=
  let d := ϑ - θ
  expectedCostDeriv A B G Q R P x θ bfS d +
    (‖(costMatrixHu A B Q R P N).toEuclideanLin d.2‖ ^ 2 +
      (((costMatrixHu A B Q R P N * d.1)ᵀ * (costMatrixHu A B Q R P N * d.1)) * bfS).trace)

theorem ntQuadraticModel_def (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (ϑ : PolicyParam N m q) :
    ntQuadraticModel A B G Q R P x θ bfS ϑ =
      expectedCostDeriv A B G Q R P x θ bfS (ϑ - θ) +
        (‖(costMatrixHu A B Q R P N).toEuclideanLin (ϑ - θ).2‖ ^ 2 +
          (((costMatrixHu A B Q R P N * (ϑ - θ).1)ᵀ *
            (costMatrixHu A B Q R P N * (ϑ - θ).1)) * bfS).trace) := by rfl

@[simp]
theorem ntQuadraticModel_self (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    ntQuadraticModel A B G Q R P x θ bfS θ = 0 := by simp [ntQuadraticModel_def, policyInner_def]

theorem ntQuadraticModel_eq_sub (x : StateSpace n) (θ ϑ : PolicyParam N m q)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} (hbfS : bfSᵀ = bfS) :
    ntQuadraticModel A B G Q R P x θ bfS ϑ =
      expectedCostL A B G Q R P x ϑ bfS - expectedCostL A B G Q R P x θ bfS := by
  rw [ntQuadraticModel_def, ← expectedCostL_taylor_eq A B G Q R P x θ (ϑ - θ) hbfS,
    add_sub_cancel]

theorem ntQuadraticModel_eq_hessian (x : StateSpace n) (θ ϑ : PolicyParam N m q)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} (hbfS : bfSᵀ = bfS) :
    ntQuadraticModel A B G Q R P x θ bfS ϑ =
      expectedCostDeriv A B G Q R P x θ bfS (ϑ - θ) +
        (1 / 2 : ℝ) * policyInner (expectedCostHessianMul A B Q R P bfS (ϑ - θ)) (ϑ - θ) := by
  let Hu := costMatrixHu A B Q R P N; let d := ϑ - θ
  have hm : (((Hu * d.1)ᵀ * (Hu * d.1)) * bfS).trace =
      (1 / 2 : ℝ) * (((2 : ℝ) • (Huᵀ * Hu * d.1 * bfS))ᵀ * d.1).trace := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hbfS]
    rw [Matrix.trace_mul_comm _ bfS]; simp only [Matrix.mul_assoc]
  have hv : ‖Hu.toEuclideanLin d.2‖ ^ 2 =
      (1 / 2 : ℝ) * ⟪(2 : ℝ) • Huᵀ.toEuclideanLin (Hu.toEuclideanLin d.2), d.2⟫_ℝ := by
    rw [real_inner_smul_left, ← inner_toEuclideanLin_eq_transpose, real_inner_self_eq_norm_sq]; ring
  rw [ntQuadraticModel_def, expectedCostHessianMul_def, policyInner_def, mul_add]
  congr 1; rw [add_comm (‖Hu.toEuclideanLin d.2‖ ^ 2)]; exact congrArg₂ (· + ·) hm hv

/-- Second-order Newton-type oracle `\eqref{2-oracle}` (`paper.tex:989-990`). -/
def IsNTMinOracle (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (ϑ_star : PolicyParam N m q) : Prop :=
  ϑ_star ∈ feasiblePolicies A B G Z Xf W N x ∧
    IsMinOn (ntQuadraticModel A B G Q R P x θ bfS) (feasiblePolicies A B G Z Xf W N x) ϑ_star

theorem isNTMinOracle_def (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (ϑ_star : PolicyParam N m q) :
    IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ_star =
      (ϑ_star ∈ feasiblePolicies A B G Z Xf W N x ∧
        IsMinOn (ntQuadraticModel A B G Q R P x θ bfS)
          (feasiblePolicies A B G Z Xf W N x) ϑ_star) := by rfl

/-- First-order Frank-Wolfe linear minimization oracle `\eqref{FW_oracle}` (`paper.tex:1330`). -/
def IsFWMinOracle (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (ϑ_star : PolicyParam N m q) : Prop :=
  ϑ_star ∈ feasiblePolicies A B G Z Xf W N x ∧
    IsMinOn (fun ϑ ↦ expectedCostDeriv A B G Q R P x θ bfS ϑ)
      (feasiblePolicies A B G Z Xf W N x) ϑ_star

theorem isFWMinOracle_def (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (ϑ_star : PolicyParam N m q) :
    IsFWMinOracle A B G Q R P Z Xf W x θ bfS ϑ_star =
      (ϑ_star ∈ feasiblePolicies A B G Z Xf W N x ∧
        IsMinOn (fun ϑ ↦ expectedCostDeriv A B G Q R P x θ bfS ϑ)
          (feasiblePolicies A B G Z Xf W N x) ϑ_star) := by rfl

/-- Adaptive step-size rule `\eqref{eq:adaptive}` / `\eqref{eq:adaptive_fw}` (`paper.tex:999,
1341`): $\eta(\beta) = \min\{1, g / (\beta |d|^2)\}$. -/
noncomputable def adaptiveStepSize (d : PolicyParam N m q) (g β : ℝ) : ℝ :=
  min 1 (g / (β * policyNormSq d))

theorem adaptiveStepSize_def (d : PolicyParam N m q) (g β : ℝ) :
    adaptiveStepSize d g β = min 1 (g / (β * policyNormSq d)) := by rfl

/-- Dual/Frank-Wolfe optimality gap $g(\theta, \vartheta) := -(\vartheta - \theta)'
\nabla L_x(\theta, \mathbf{\Sigma})$ (`alg:NT`, `paper.tex:1013`). -/
noncomputable def ntGap (x : StateSpace n) (θ ϑ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) : ℝ :=
  -(expectedCostDeriv A B G Q R P x θ bfS (ϑ - θ))

theorem ntGap_def (x : StateSpace n) (θ ϑ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    ntGap A B G Q R P x θ ϑ bfS = -(expectedCostDeriv A B G Q R P x θ bfS (ϑ - θ)) := by rfl

/-- Smoothness predicate $|\nabla f(\theta_1) - \nabla f(\theta_2)| \le L |\theta_1 - \theta_2|$
on a policy set $S$ (`paper.tex:1345`). -/
def HasLipschitzGradOn (d : AmbiguityParam q) (x : StateSpace n) (S : Set (PolicyParam N m q))
    (L : ℝ) : Prop :=
  0 < L ∧ ∀ θ₁ ∈ S, ∀ θ₂ ∈ S,
    ∀ bfS₁ ∈ Optimization.activeSupSet (horizonGelbrichSet N d)
      (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ₁,
    ∀ bfS₂ ∈ Optimization.activeSupSet (horizonGelbrichSet N d)
      (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ₂,
    Real.sqrt (policyNormSq (expectedCostGrad A B G Q R P x θ₁ bfS₁ -
      expectedCostGrad A B G Q R P x θ₂ bfS₂)) ≤ L * Real.sqrt (policyNormSq (θ₁ - θ₂))

theorem hasLipschitzGradOn_def (d : AmbiguityParam q) (x : StateSpace n)
    (S : Set (PolicyParam N m q)) (L : ℝ) :
    HasLipschitzGradOn A B G Q R P d x S L =
      (0 < L ∧ ∀ θ₁ ∈ S, ∀ θ₂ ∈ S,
        ∀ bfS₁ ∈ Optimization.activeSupSet (horizonGelbrichSet N d)
          (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ₁,
        ∀ bfS₂ ∈ Optimization.activeSupSet (horizonGelbrichSet N d)
          (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ₂,
        Real.sqrt (policyNormSq (expectedCostGrad A B G Q R P x θ₁ bfS₁ -
          expectedCostGrad A B G Q R P x θ₂ bfS₂)) ≤
          L * Real.sqrt (policyNormSq (θ₁ - θ₂))) := by rfl

/-- Sufficient decrease acceptance condition `\eqref{eq:fadaptive}` (`paper.tex:1015, 1351`). -/
def IsBacktrackAccepted (d : AmbiguityParam q) (x : StateSpace n) (θ ϑ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (β : ℝ) : Prop :=
  let dir := ϑ - θ; let g := ntGap A B G Q R P x θ ϑ bfS
  let η := adaptiveStepSize dir g β
  worstCaseCost A B G Q R P d x (θ + η • dir) ≤
    worstCaseCost A B G Q R P d x θ - η * g + (η ^ 2 * β / 2) * policyNormSq dir

theorem isBacktrackAccepted_def (d : AmbiguityParam q) (x : StateSpace n)
    (θ ϑ : PolicyParam N m q) (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (β : ℝ) :
    IsBacktrackAccepted A B G Q R P d x θ ϑ bfS β =
      (worstCaseCost A B G Q R P d x
          (θ + adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β • (ϑ - θ)) ≤
        worstCaseCost A B G Q R P d x θ -
          adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β *
            ntGap A B G Q R P x θ ϑ bfS +
          (adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β ^ 2 * β / 2) *
            policyNormSq (ϑ - θ)) := by rfl

/-- One backtracking iteration step `(θ_{t+1}, β_t)` of Algorithm 1 (`\label{alg:NT}`,
`paper.tex:1014-1019`) using `Nat.find` on $(\beta_{\mathrm{prev}}/\zeta)\{1, \tau, \dots\}$. -/
noncomputable def ntBacktrackStep (d : AmbiguityParam q) (x : StateSpace n)
    (θ ϑ : PolicyParam N m q) (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (β_prev ζ τ : ℝ) : PolicyParam N m q × ℝ :=
  @dite _ (∃ k : ℕ, IsBacktrackAccepted A B G Q R P d x θ ϑ bfS ((β_prev / ζ) * τ ^ k))
    (Classical.propDecidable _)
    (fun h ↦
      let k := @Nat.find _ (Classical.decPred _) h; let β := (β_prev / ζ) * τ ^ k
      (θ + adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β • (ϑ - θ), β))
    (fun _ ↦ (θ, β_prev / ζ))

theorem ntBacktrackStep_def (d : AmbiguityParam q) (x : StateSpace n) (θ ϑ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (β_prev ζ τ : ℝ) :
    ntBacktrackStep A B G Q R P d x θ ϑ bfS β_prev ζ τ =
      @dite _ (∃ k : ℕ, IsBacktrackAccepted A B G Q R P d x θ ϑ bfS ((β_prev / ζ) * τ ^ k))
        (Classical.propDecidable _)
        (fun h ↦
          let k := @Nat.find _ (Classical.decPred _) h; let β := (β_prev / ζ) * τ ^ k
          (θ + adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β • (ϑ - θ), β))
        (fun _ ↦ (θ, β_prev / ζ)) := by rfl

/-- Sequence of iterates `(θ_t, β_{t-1})` generated by Algorithm 1 (`\label{alg:NT}`,
`paper.tex:1005-1024`) given $\mathbf{\Sigma}^*(\cdot)$ and $F(\cdot)$. -/
noncomputable def ntAlgorithmIter (d : AmbiguityParam q) (x : StateSpace n)
    (bfS_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (F_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ → PolicyParam N m q)
    (θ₀ : PolicyParam N m q) (β₀ ζ τ : ℝ) : ℕ → PolicyParam N m q × ℝ
  | 0 => (θ₀, β₀)
  | t + 1 =>
    let st := ntAlgorithmIter d x bfS_of F_of θ₀ β₀ ζ τ t; let bfS := bfS_of st.1
    ntBacktrackStep A B G Q R P d x st.1 (F_of st.1 bfS) bfS st.2 ζ τ

@[simp]
theorem ntAlgorithmIter_zero (d : AmbiguityParam q) (x : StateSpace n)
    (bfS_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (F_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ → PolicyParam N m q)
    (θ₀ : PolicyParam N m q) (β₀ ζ τ : ℝ) :
    ntAlgorithmIter A B G Q R P d x bfS_of F_of θ₀ β₀ ζ τ 0 = (θ₀, β₀) := by rfl

@[simp]
theorem ntAlgorithmIter_succ (d : AmbiguityParam q) (x : StateSpace n)
    (bfS_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (F_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ → PolicyParam N m q)
    (θ₀ : PolicyParam N m q) (β₀ ζ τ : ℝ) (t : ℕ) :
    ntAlgorithmIter A B G Q R P d x bfS_of F_of θ₀ β₀ ζ τ (t + 1) =
      let st := ntAlgorithmIter A B G Q R P d x bfS_of F_of θ₀ β₀ ζ τ t
      ntBacktrackStep A B G Q R P d x st.1 (F_of st.1 (bfS_of st.1)) (bfS_of st.1) st.2 ζ τ := by
  rfl

end ExplicitAlgo

section ImplicitAlgo

variable {n m q N : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
  {W : Set (DistSpace q)} {U : Set (InputSpace m)}

@[simp, grind =]
theorem isNTMinOracle_iff {x : StateSpace n} {θ : PolicyParam N m q}
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} {ϑ_star : PolicyParam N m q} :
    IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ_star ↔
      ϑ_star ∈ feasiblePolicies A B G Z Xf W N x ∧
        IsMinOn (ntQuadraticModel A B G Q R P x θ bfS)
          (feasiblePolicies A B G Z Xf W N x) ϑ_star := by rfl

@[simp, grind =]
theorem isFWMinOracle_iff {x : StateSpace n} {θ : PolicyParam N m q}
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} {ϑ_star : PolicyParam N m q} :
    IsFWMinOracle A B G Q R P Z Xf W x θ bfS ϑ_star ↔
      ϑ_star ∈ feasiblePolicies A B G Z Xf W N x ∧
        IsMinOn (fun ϑ ↦ expectedCostDeriv A B G Q R P x θ bfS ϑ)
          (feasiblePolicies A B G Z Xf W N x) ϑ_star := by rfl

@[simp, grind =]
theorem hasLipschitzGradOn_iff {d : AmbiguityParam q} {x : StateSpace n}
    {S : Set (PolicyParam N m q)} {L : ℝ} :
    HasLipschitzGradOn A B G Q R P d x S L ↔
      0 < L ∧ ∀ θ₁ ∈ S, ∀ θ₂ ∈ S,
        ∀ bfS₁ ∈ Optimization.activeSupSet (horizonGelbrichSet N d)
          (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ₁,
        ∀ bfS₂ ∈ Optimization.activeSupSet (horizonGelbrichSet N d)
          (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ₂,
        Real.sqrt (policyNormSq (expectedCostGrad A B G Q R P x θ₁ bfS₁ -
          expectedCostGrad A B G Q R P x θ₂ bfS₂)) ≤
          L * Real.sqrt (policyNormSq (θ₁ - θ₂)) := by rfl

@[simp, grind =]
theorem isBacktrackAccepted_iff {d : AmbiguityParam q} {x : StateSpace n}
    {θ ϑ : PolicyParam N m q} {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} {β : ℝ} :
    IsBacktrackAccepted A B G Q R P d x θ ϑ bfS β ↔
      worstCaseCost A B G Q R P d x
          (θ + adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β • (ϑ - θ)) ≤
        worstCaseCost A B G Q R P d x θ -
          adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β *
            ntGap A B G Q R P x θ ϑ bfS +
          (adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β ^ 2 * β / 2) *
            policyNormSq (ϑ - θ) := by rfl

/-- Exact equivalence (`paper.tex:992`): for symmetric $\mathbf{\Sigma}$, the NT subproblem
`\eqref{2-oracle}` minimizes $L_x(\cdot, \mathbf{\Sigma})$ over $\Pi(x)$. -/
theorem isNTMinOracle_iff_isMinOn_expectedCostL {x : StateSpace n} {θ : PolicyParam N m q}
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} (hbfS : bfSᵀ = bfS)
    {ϑ_star : PolicyParam N m q} :
    IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ_star ↔
      ϑ_star ∈ feasiblePolicies A B G Z Xf W N x ∧
        IsMinOn (fun ϑ ↦ expectedCostL A B G Q R P x ϑ bfS)
          (feasiblePolicies A B G Z Xf W N x) ϑ_star := by
  rw [isNTMinOracle_iff]; constructor <;> rintro ⟨hmem, hmin⟩ <;> refine ⟨hmem, fun ϑ hϑ ↦ ?_⟩
  · have hle : ntQuadraticModel A B G Q R P x θ bfS ϑ_star ≤
        ntQuadraticModel A B G Q R P x θ bfS ϑ := hmin hϑ
    rw [ntQuadraticModel_eq_sub A B G Q R P x θ ϑ_star hbfS,
      ntQuadraticModel_eq_sub A B G Q R P x θ ϑ hbfS] at hle
    exact (sub_le_sub_iff_right _).mp hle
  · change ntQuadraticModel A B G Q R P x θ bfS ϑ_star ≤ ntQuadraticModel A B G Q R P x θ bfS ϑ
    rw [ntQuadraticModel_eq_sub A B G Q R P x θ ϑ_star hbfS,
      ntQuadraticModel_eq_sub A B G Q R P x θ ϑ hbfS]
    exact sub_le_sub_right (hmin hϑ) _

theorem exists_isNTMinOracle (hreg : DynamicsRegularities U W Z Xf) {x : StateSpace n}
    (hx : x ∈ feasibleSet A B G Z Xf W N) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    ∃ ϑ_star : PolicyParam N m q, IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ_star := by
  have hcont : Continuous (ntQuadraticModel A B G Q R P x θ bfS) := by
    let Hu := costMatrixHu A B Q R P N
    let mulHu : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ →ₗ[ℝ]
        Matrix (CostOutIdx N n m) (Fin N × Fin q) ℝ :=
      { toFun := fun M ↦ Hu * M, map_add' := fun _ _ ↦ Matrix.mul_add _ _ _,
        map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
    let subθ : PolicyParam N m q → PolicyParam N m q := fun ϑ ↦ ϑ - θ
    have hsub : Continuous subθ := continuous_id'.sub continuous_const
    have h1 := (expectedCostDeriv A B G Q R P x θ bfS).continuous.comp hsub
    have h2 := ((Hu.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_snd.comp hsub)).norm).pow 2
    have hd (i : CostOutIdx N n m) (j : Fin N × Fin q) :
        Continuous (fun ϑ : PolicyParam N m q ↦ (Hu * (ϑ - θ).1) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (mulHu.continuous_of_finiteDimensional.comp (continuous_fst.comp hsub)))
    have h3 : Continuous (fun ϑ : PolicyParam N m q ↦
        (((Hu * (ϑ - θ).1)ᵀ * (Hu * (ϑ - θ).1)) * bfS).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    exact h1.add (h2.add h3)
  exact (isCompact_feasiblePolicies (N := N) A B G hreg x).exists_isMinOn
    ((mem_feasibleSet_iff).mp hx) hcont.continuousOn

theorem exists_isFWMinOracle (hreg : DynamicsRegularities U W Z Xf) {x : StateSpace n}
    (hx : x ∈ feasibleSet A B G Z Xf W N) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    ∃ ϑ_star : PolicyParam N m q, IsFWMinOracle A B G Q R P Z Xf W x θ bfS ϑ_star :=
  (isCompact_feasiblePolicies (N := N) A B G hreg x).exists_isMinOn ((mem_feasibleSet_iff).mp hx)
    (expectedCostDeriv A B G Q R P x θ bfS).continuous.continuousOn

theorem adaptiveStepSize_mem_Icc {d : PolicyParam N m q} {g β : ℝ} (hg : 0 ≤ g) (hβ : 0 < β) :
    adaptiveStepSize d g β ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg hg (mul_nonneg hβ.le (policyNormSq_nonneg d))), min_le_left _ _⟩

theorem adaptiveStepSize_pos {d : PolicyParam N m q} {g β : ℝ} (hd : d ≠ 0) (hg : 0 < g)
    (hβ : 0 < β) : 0 < adaptiveStepSize d g β :=
  lt_min zero_lt_one (div_pos hg (mul_pos hβ (lt_of_le_of_ne (policyNormSq_nonneg d)
    (Ne.symm fun h ↦ hd ((policyNormSq_eq_zero_iff d).mp h)))))

theorem hessianQuad_le_ntGap {x : StateSpace n} {θ ϑ : PolicyParam N m q}
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    (hϑ : IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ) :
    ‖(costMatrixHu A B Q R P N).toEuclideanLin (ϑ - θ).2‖ ^ 2 +
      (((costMatrixHu A B Q R P N * (ϑ - θ).1)ᵀ *
        (costMatrixHu A B Q R P N * (ϑ - θ).1)) * bfS).trace ≤
      ntGap A B G Q R P x θ ϑ bfS := by
  have hle : ntQuadraticModel A B G Q R P x θ bfS ϑ ≤
      ntQuadraticModel A B G Q R P x θ bfS θ := ((isNTMinOracle_iff).mp hϑ).2 hθ
  rw [ntQuadraticModel_self, ntQuadraticModel_def] at hle; rw [ntGap_def]; linarith

theorem ntGap_nonneg {x : StateSpace n} {θ ϑ : PolicyParam N m q}
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} (hbfS : bfS.PosSemidef)
    (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    (hϑ : IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ) :
    0 ≤ ntGap A B G Q R P x θ ϑ bfS :=
  le_trans (add_nonneg (sq_nonneg _)
    (trace_mul_nonneg_of_posSemidef (posSemidef_transpose_mul_self_real _) hbfS))
    (hessianQuad_le_ntGap hθ hϑ)

private lemma mem_optimalPolicySet_iff_forall_deriv_nonneg
    (hreg : DynamicsRegularities U W Z Xf) {ε : ℝ} (hε : 0 ≤ ε)
    {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef) {x : StateSpace n}
    {θ : PolicyParam N m q} (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS : bfS ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') θ) :
    θ ∈ optimalPolicySet A B G Q R P Z Xf W N (ε, S_hat) x ↔
      ∀ ϑ' ∈ feasiblePolicies A B G Z Xf W N x,
        0 ≤ expectedCostDeriv A B G Q R P x θ bfS (ϑ' - θ) := by
  let f : PolicyParam N m q → ℝ := fun ϑ ↦ worstCaseCost A B G Q R P (ε, S_hat) x ϑ
  let L' := expectedCostDeriv A B G Q R P x θ bfS
  have hfderiv := hasFDerivAt_worstCaseCost_of_posDef hε hS_hat hbfS
    (A := A) (B := B) (G := G) (Q := Q) (R := R) (P := P)
  have hPi_conv := convex_feasiblePolicies (N := N) A B G hreg x
  have hleast := isLeast_optimalValue (A := A) (B := B) (G := G) (Q := Q) (R := R) (P := P)
    hreg hε hS_hat.posSemidef ((mem_feasibleSet_iff).mpr ⟨θ, hθ⟩) (d := (ε, S_hat))
  have hf_conv : ConvexOn ℝ Set.univ f := by
    convert (convexOn_worstCaseCost A B G Q R P (d := (ε, S_hat)) hε
        hS_hat.posSemidef).comp_affineMap
      ((LinearMap.inr ℝ (StateSpace n) (PolicyParam N m q)).toAffineMap +
        AffineMap.const ℝ (PolicyParam N m q) (x, 0))
    · exact Set.preimage_univ.symm
    · ext ϑ; simp [f]
  have hslope (ϑ' : PolicyParam N m q) :
      Filter.Tendsto (fun t : ℝ ↦ (f (θ + t • (ϑ' - θ)) - f θ) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (L' (ϑ' - θ))) := by
    let φ : ℝ →L[ℝ] PolicyParam N m q := (ContinuousLinearMap.id ℝ ℝ).smulRight (ϑ' - θ)
    let hγ := (φ.hasFDerivAt (x := (0 : ℝ))).const_add θ
    have hf0 : HasFDerivAt f L' (θ + φ 0) := by
      simpa only [map_zero, add_zero] using hfderiv
    have hline : HasDerivAt (fun t : ℝ ↦ f (θ + t • (ϑ' - θ))) (L' (ϑ' - θ)) 0 := by
      refine ((hf0.comp 0 hγ).hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq ?_
      · dsimp only [L']
        erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_smul ℝ (ϑ' - θ), expectedCostDeriv_apply]
      · exact Filter.Eventually.of_forall fun t ↦ congrArg f (by ext <;> simp [φ])
    have hnh : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.univ \ {0}) :=
      nhdsWithin_mono 0 fun t (ht : (0 : ℝ) < t) ↦ ⟨trivial, ne_of_gt ht⟩
    have hten := (hasDerivWithinAt_iff_tendsto_slope.mp hline.hasDerivWithinAt).mono_left hnh
    simpa only [slope_fun_def_field, zero_smul, add_zero, sub_zero] using hten
  constructor
  · intro hopt ϑ' hϑ'
    have hmin : ∀ ϑ'' ∈ feasiblePolicies A B G Z Xf W N x, f θ ≤ f ϑ'' := fun ϑ'' h_in ↦ by
      have hopt_eq : f θ = optimalValue A B G Q R P Z Xf W N (ε, S_hat) x :=
        (mem_optimalPolicySet_iff.mp hopt).2
      exact hopt_eq.symm ▸ hleast.2 ⟨ϑ'', h_in, rfl⟩
    refine ge_of_tendsto (hslope ϑ') ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hmem : θ + t • (ϑ' - θ) ∈ feasiblePolicies A B G Z Xf W N x := by
      rw [show θ + t • (ϑ' - θ) = (1 - t) • θ + t • ϑ' by module]
      exact hPi_conv hθ hϑ' (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    exact div_nonneg (sub_nonneg.mpr (hmin _ hmem)) ht0.le
  · intro hder
    refine mem_optimalPolicySet_iff.mpr ⟨hθ, le_antisymm ?_ (hleast.2 ⟨θ, hθ, rfl⟩)⟩
    rw [optimalValue_def]
    refine le_csInf ⟨_, ⟨θ, hθ, rfl⟩⟩ ?_; rintro _ ⟨ϑ', hϑ', rfl⟩
    change f θ ≤ f ϑ'
    have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (f (θ + t • (ϑ' - θ)) - f θ) / t ≤ f ϑ' - f θ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hcv := hf_conv.2 (Set.mem_univ θ) (Set.mem_univ ϑ') (sub_nonneg.mpr ht1.le) ht0.le
        (by ring)
      rw [show (1 - t) • θ + t • ϑ' = θ + t • (ϑ' - θ) by module, smul_eq_mul, smul_eq_mul] at hcv
      rw [div_le_iff₀ ht0]; linarith
    linarith [le_of_tendsto (hslope ϑ') hbound, hder ϑ' hϑ']

theorem ntGap_eq_zero_iff_mem_optimalPolicySet (hreg : DynamicsRegularities U W Z Xf)
    {ε : ℝ} (hε : 0 ≤ ε) {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef)
    {x : StateSpace n} {θ ϑ : PolicyParam N m q}
    (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS : bfS ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS' ϑ' ↦ expectedCostL A B G Q R P x ϑ' bfS') θ)
    (hϑ : IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ) :
    ntGap A B G Q R P x θ ϑ bfS = 0 ↔
      θ ∈ optimalPolicySet A B G Q R P Z Xf W N (ε, S_hat) x := by
  have hbfS_psd := posSemidef_of_mem_horizonGelbrichSet hbfS.1
  rw [mem_optimalPolicySet_iff_forall_deriv_nonneg hreg hε hS_hat hθ hbfS]
  constructor
  · intro hgap ϑ' hϑ'; by_contra hlt; push Not at hlt
    let L' := expectedCostDeriv A B G Q R P x θ bfS
    let Qq (d : PolicyParam N m q) : ℝ :=
      ‖(costMatrixHu A B Q R P N).toEuclideanLin d.2‖ ^ 2 +
        (((costMatrixHu A B Q R P N * d.1)ᵀ * (costMatrixHu A B Q R P N * d.1)) * bfS).trace
    have hQq_nn (d : PolicyParam N m q) : 0 ≤ Qq d := add_nonneg (sq_nonneg _)
      (trace_mul_nonneg_of_posSemidef (posSemidef_transpose_mul_self_real _) hbfS_psd)
    let d' := ϑ' - θ; let t : ℝ := min (1 : ℝ) ((-L' d') / (2 * (Qq d' + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by linarith [hQq_nn d']))
    have hϑt_mem : (1 - t) • θ + t • ϑ' ∈ feasiblePolicies A B G Z Xf W N x :=
      convex_feasiblePolicies (N := N) A B G hreg x hθ hϑ'
        (sub_nonneg.mpr (min_le_left _ _)) ht0.le (by ring)
    have hmodel_t : ntQuadraticModel A B G Q R P x θ bfS ((1 - t) • θ + t • ϑ') < 0 := by
      have hquad_t : Qq (t • d') = t ^ 2 * Qq d' := by
        simp only [Qq, Prod.smul_snd, Prod.smul_fst, map_smul, norm_smul,
          Real.norm_of_nonneg ht0.le, mul_pow, Matrix.mul_smul, Matrix.transpose_smul,
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
      have ht_le : t * (Qq d' + 1) ≤ (-L' d') / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) ((-L' d') / (2 * (Qq d' + 1))))
          (show 0 ≤ 2 * (Qq d' + 1) by linarith [hQq_nn d'])
        rw [div_mul_cancel₀ _ (by linarith [hQq_nn d'])] at this; linarith
      rw [ntQuadraticModel_def, show (1 - t) • θ + t • ϑ' - θ = t • d' by dsimp only [d']; module,
        map_smul, smul_eq_mul]
      change t * L' d' + Qq (t • d') < 0; rw [hquad_t]; nlinarith [sq_nonneg t, hQq_nn d']
    have hmodel_ϑ : 0 ≤ ntQuadraticModel A B G Q R P x θ bfS ϑ := by
      rw [ntQuadraticModel_def, show expectedCostDeriv A B G Q R P x θ bfS (ϑ - θ) = 0 by
        rw [ntGap_def] at hgap; linarith, zero_add]
      exact hQq_nn (ϑ - θ)
    exact absurd (((isNTMinOracle_iff).mp hϑ).2 hϑt_mem) (not_le_of_gt (hmodel_t.trans_le hmodel_ϑ))
  · intro hder; have h1 := hder ϑ ((isNTMinOracle_iff).mp hϑ).1
    have h2 := ntGap_nonneg hbfS_psd hθ hϑ; rw [ntGap_def] at h2 ⊢; linarith

theorem fwGap_nonneg {x : StateSpace n} {θ ϑ : PolicyParam N m q}
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    (hϑ : IsFWMinOracle A B G Q R P Z Xf W x θ bfS ϑ) :
    0 ≤ ntGap A B G Q R P x θ ϑ bfS := by
  have hmin : expectedCostDeriv A B G Q R P x θ bfS ϑ ≤
      expectedCostDeriv A B G Q R P x θ bfS θ := ((isFWMinOracle_iff).mp hϑ).2 hθ
  rw [ntGap_def, map_sub]; linarith

theorem fwGap_eq_zero_iff_mem_optimalPolicySet (hreg : DynamicsRegularities U W Z Xf)
    {ε : ℝ} (hε : 0 ≤ ε) {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef)
    {x : StateSpace n} {θ ϑ : PolicyParam N m q}
    (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS : bfS ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS' ϑ' ↦ expectedCostL A B G Q R P x ϑ' bfS') θ)
    (hϑ : IsFWMinOracle A B G Q R P Z Xf W x θ bfS ϑ) :
    ntGap A B G Q R P x θ ϑ bfS = 0 ↔
      θ ∈ optimalPolicySet A B G Q R P Z Xf W N (ε, S_hat) x := by
  rw [mem_optimalPolicySet_iff_forall_deriv_nonneg hreg hε hS_hat hθ hbfS, ntGap_def, map_sub]
  constructor
  · intro h0 ϑ' hϑ'
    have hle : expectedCostDeriv A B G Q R P x θ bfS ϑ ≤
        expectedCostDeriv A B G Q R P x θ bfS ϑ' := ((isFWMinOracle_iff).mp hϑ).2 hϑ'
    rw [map_sub]; linarith
  · intro hder; have h1 := hder ϑ ((isFWMinOracle_iff).mp hϑ).1
    have h2 := fwGap_nonneg hθ hϑ; rw [ntGap_def, map_sub] at h2; rw [map_sub] at h1; linarith

/-- Descent Lemma: $L$-smoothness of $f = V_d(x, \cdot)$ on a convex set $S$ implies the
quadratic upper bound (`paper.tex:1351`). -/
theorem quadratic_upper_bound_of_lipschitzGrad {ε : ℝ} (hε : 0 ≤ ε)
    {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef) {x : StateSpace n}
    {S : Set (PolicyParam N m q)} (hS_conv : Convex ℝ S) {L : ℝ}
    (hLip : HasLipschitzGradOn A B G Q R P (ε, S_hat) x S L) {θ ϑ : PolicyParam N m q}
    (hθ : θ ∈ S) (hϑ : ϑ ∈ S) {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS : bfS ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS' ϑ' ↦ expectedCostL A B G Q R P x ϑ' bfS') θ)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    worstCaseCost A B G Q R P (ε, S_hat) x (θ + η • (ϑ - θ)) ≤
      worstCaseCost A B G Q R P (ε, S_hat) x θ +
        η * expectedCostDeriv A B G Q R P x θ bfS (ϑ - θ) +
        (L / 2) * η ^ 2 * policyNormSq (ϑ - θ) := by
  let d := ϑ - θ
  let f : PolicyParam N m q → ℝ := fun ϑ' ↦ worstCaseCost A B G Q R P (ε, S_hat) x ϑ'
  let γ : ℝ → PolicyParam N m q := fun t ↦ θ + t • d
  let g : ℝ → ℝ := fun t ↦
    f θ + t * expectedCostDeriv A B G Q R P x θ bfS d + (L / 2) * t ^ 2 * policyNormSq d
  let h : ℝ → ℝ := fun t ↦ g t - f (γ t)
  have hcont_bfS (ϑ' : PolicyParam N m q) :
      ContinuousOn (fun bfS' ↦ expectedCostL A B G Q R P x ϑ' bfS')
        (horizonGelbrichSet N (ε, S_hat)) :=
    ((continuous_expectedCostL_joint N A B G Q R P x).comp
      (continuous_const.prodMk continuous_id')).continuousOn
  have hderiv_f (t : ℝ) : ∃ bfS_t ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS' ϑ' ↦ expectedCostL A B G Q R P x ϑ' bfS') (γ t),
      HasDerivAt (fun s ↦ f (γ s)) (expectedCostDeriv A B G Q R P x (γ t) bfS_t d) t := by
    obtain ⟨bfS_t, hbfS_t⟩ := Optimization.nonempty_activeSupSet
      (nonempty_horizonGelbrichSet N hε hS_hat.posSemidef)
      (isCompact_horizonGelbrichSet N hS_hat.posSemidef)
      (Φ := fun bfS' ϑ' ↦ expectedCostL A B G Q R P x ϑ' bfS') (hcont_bfS (γ t))
    refine ⟨bfS_t, hbfS_t, ?_⟩
    let φ : ℝ →L[ℝ] PolicyParam N m q := (ContinuousLinearMap.id ℝ ℝ).smulRight d
    let hγ := (φ.hasFDerivAt (x := t)).const_add θ
    have hf_t0 : HasFDerivAt f (expectedCostDeriv A B G Q R P x (γ t) bfS_t) (γ t) :=
      hasFDerivAt_worstCaseCost_of_posDef hε hS_hat hbfS_t
        (A := A) (B := B) (G := G) (Q := Q) (R := R) (P := P)
    have hf_t : HasFDerivAt f (expectedCostDeriv A B G Q R P x (γ t) bfS_t) (θ + φ t) := by
      rwa [show θ + φ t = γ t by ext <;> simp [γ, φ]]
    refine ((hf_t.comp t hγ).hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq ?_
    · erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, one_smul ℝ d,
        expectedCostDeriv_apply]
    · exact Filter.Eventually.of_forall fun s ↦ congrArg f (by ext <;> simp [γ, φ])
  have hderiv_g (t : ℝ) :
      HasDerivAt g (expectedCostDeriv A B G Q R P x θ bfS d + L * t * policyNormSq d) t := by
    have h1 : HasDerivAt (fun t ↦ f θ + t * expectedCostDeriv A B G Q R P x θ bfS d)
        (expectedCostDeriv A B G Q R P x θ bfS d) t := by
      convert (hasDerivAt_const t (f θ)).add
        ((hasDerivAt_id t).mul_const (expectedCostDeriv A B G Q R P x θ bfS d)) using 1
      · ext s; rfl
      · simp
    have h2 : HasDerivAt (fun t ↦ (L / 2) * t ^ 2 * policyNormSq d) (L * t * policyNormSq d) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (policyNormSq d) using 1; ring
    exact h1.add h2
  have hdiff : Differentiable ℝ h := fun t ↦ by
    obtain ⟨_, _, hf⟩ := hderiv_f t; exact ((hderiv_g t).sub hf).differentiableAt
  have hmono : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht; obtain ⟨bfS_t, hbfS_t, hft⟩ := hderiv_f t
    have hder_eq := ((hderiv_g t).sub hft).deriv
    have hγt_mem : γ t ∈ S := by
      rw [show γ t = (1 - t) • θ + t • ϑ by dsimp only [γ, d]; module]
      exact hS_conv hθ hϑ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hlip := hLip.2 (γ t) hγt_mem θ hθ bfS_t hbfS_t bfS hbfS
    have hcs : expectedCostDeriv A B G Q R P x (γ t) bfS_t d -
        expectedCostDeriv A B G Q R P x θ bfS d ≤ L * t * policyNormSq d := by
      rw [expectedCostDeriv_apply, expectedCostDeriv_apply, ← policyInner_sub_left]
      have h1 := abs_policyInner_le (expectedCostGrad A B G Q R P x (γ t) bfS_t -
        expectedCostGrad A B G Q R P x θ bfS) d
      have hsq : Real.sqrt (policyNormSq (γ t - θ)) = t * Real.sqrt (policyNormSq d) := by
        rw [show γ t - θ = t • d by dsimp only [γ]; abel, policyNormSq_smul,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le]
      rw [hsq] at hlip
      have h2 := mul_le_mul_of_nonneg_right hlip (Real.sqrt_nonneg (policyNormSq d))
      rw [mul_assoc, mul_assoc, Real.mul_self_sqrt (policyNormSq_nonneg d)] at h2
      linarith [(le_abs_self _).trans (h1.trans h2)]
    change 0 ≤ deriv h t; rw [show h = g - fun s ↦ f (γ s) from rfl, hder_eq]; linarith
  have hle := hmono ⟨le_rfl, zero_le_one⟩ hη hη.1
  rw [show h 0 = 0 by simp [h, g, γ]] at hle
  dsimp only [h, g, γ, d] at hle; linarith

/-- Finite termination of Algorithm 1 backtracking (`\label{alg:NT}`, `paper.tex:1014-1018,
1351-1353`). -/
theorem exists_backtrackExponent (hreg : DynamicsRegularities U W Z Xf)
    {ε : ℝ} (hε : 0 ≤ ε) {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef)
    {x : StateSpace n} {L_f : ℝ} (hLip : HasLipschitzGradOn A B G Q R P (ε, S_hat) x
      (feasiblePolicies A B G Z Xf W N x) L_f)
    {θ ϑ : PolicyParam N m q} (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    (hϑ : ϑ ∈ feasiblePolicies A B G Z Xf W N x)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS : bfS ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS' ϑ' ↦ expectedCostL A B G Q R P x ϑ' bfS') θ)
    (hg : 0 ≤ ntGap A B G Q R P x θ ϑ bfS) {β_prev ζ τ : ℝ}
    (hβ : 0 < β_prev) (hζ : 1 < ζ) (hτ : 1 < τ) :
    ∃ k : ℕ, IsBacktrackAccepted A B G Q R P (ε, S_hat) x θ ϑ bfS ((β_prev / ζ) * τ ^ k) := by
  have hratio : 0 < β_prev / ζ := div_pos hβ (zero_lt_one.trans hζ)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (L_f / (β_prev / ζ)) hτ
  have hL_le : L_f ≤ (β_prev / ζ) * τ ^ k := by rw [div_lt_iff₀ hratio] at hk; nlinarith [hk.le]
  have hβk : 0 < (β_prev / ζ) * τ ^ k := mul_pos hratio (pow_pos (zero_lt_one.trans hτ) k)
  refine ⟨k, (isBacktrackAccepted_iff).mpr ?_⟩
  set η := adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) ((β_prev / ζ) * τ ^ k)
  have hq := quadratic_upper_bound_of_lipschitzGrad hε hS_hat
    (convex_feasiblePolicies (N := N) A B G hreg x) hLip hθ hϑ hbfS
    (adaptiveStepSize_mem_Icc (d := ϑ - θ) hg hβk)
  rw [show expectedCostDeriv A B G Q R P x θ bfS (ϑ - θ) = -ntGap A B G Q R P x θ ϑ bfS by
    rw [ntGap_def]; ring] at hq
  have hnn : 0 ≤ η ^ 2 * policyNormSq (ϑ - θ) := mul_nonneg (sq_nonneg η) (policyNormSq_nonneg _)
  have hquad : (L_f / 2) * η ^ 2 * policyNormSq (ϑ - θ) ≤
      (η ^ 2 * ((β_prev / ζ) * τ ^ k) / 2) * policyNormSq (ϑ - θ) := by
    calc (L_f / 2) * η ^ 2 * policyNormSq (ϑ - θ)
        = (L_f / 2) * (η ^ 2 * policyNormSq (ϑ - θ)) := by ring
      _ ≤ (((β_prev / ζ) * τ ^ k) / 2) * (η ^ 2 * policyNormSq (ϑ - θ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (η ^ 2 * ((β_prev / ζ) * τ ^ k) / 2) * policyNormSq (ϑ - θ) := by ring
  dsimp only [η] at hq hquad; linarith

/-- Unconditional existence of valid inner-maximization and NT-subproblem oracle functions on
$\Pi(x)$. -/
theorem exists_ntOracleChoice (hreg : DynamicsRegularities U W Z Xf) {d : AmbiguityParam q}
    (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) {x : StateSpace n}
    (hx : x ∈ feasibleSet A B G Z Xf W N) :
    ∃ (bfS_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
      (F_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ → PolicyParam N m q),
      (∀ θ, bfS_of θ ∈ Optimization.activeSupSet (horizonGelbrichSet N d)
        (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ) ∧
      (∀ θ bfS, IsNTMinOracle A B G Q R P Z Xf W x θ bfS (F_of θ bfS)) := by
  have hcont (θ : PolicyParam N m q) :
      ContinuousOn (fun bfS ↦ expectedCostL A B G Q R P x θ bfS) (horizonGelbrichSet N d) :=
    ((continuous_expectedCostL_joint N A B G Q R P x).comp
      (continuous_const.prodMk continuous_id')).continuousOn
  choose bfS_of hbfS using fun θ ↦ Optimization.nonempty_activeSupSet
    (nonempty_horizonGelbrichSet N hd1 hd2) (isCompact_horizonGelbrichSet N hd2)
    (Φ := fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) (hcont θ)
  choose F_of hF using fun θ bfS ↦ exists_isNTMinOracle (Q := Q) (R := R) (P := P) hreg hx θ bfS
  exact ⟨bfS_of, F_of, hbfS, hF⟩

/-- Feasibility invariance (`paper.tex:1019`): backtracking stays in $\Pi(x)$ with $\beta_t > 0$. -/
theorem ntBacktrackStep_mem_feasiblePolicies (hreg : DynamicsRegularities U W Z Xf)
    (d : AmbiguityParam q) {x : StateSpace n} {θ ϑ : PolicyParam N m q}
    (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x) (hϑ : ϑ ∈ feasiblePolicies A B G Z Xf W N x)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (hg : 0 ≤ ntGap A B G Q R P x θ ϑ bfS)
    {β_prev ζ τ : ℝ} (hβ : 0 < β_prev) (hζ : 1 < ζ) (hτ : 1 < τ) :
    let res := ntBacktrackStep A B G Q R P d x θ ϑ bfS β_prev ζ τ
    res.1 ∈ feasiblePolicies A B G Z Xf W N x ∧ 0 < res.2 := by
  have hζ_pos : 0 < ζ := zero_lt_one.trans hζ; have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  rw [ntBacktrackStep_def]; split_ifs with h
  · dsimp only
    let β := (β_prev / ζ) * τ ^ @Nat.find _ (Classical.decPred _) h
    have hβ_pos : 0 < β := mul_pos (div_pos hβ hζ_pos) (pow_pos hτ_pos _)
    have hη := adaptiveStepSize_mem_Icc (d := ϑ - θ) hg hβ_pos
    refine ⟨?_, hβ_pos⟩
    rw [show θ + adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β • (ϑ - θ) =
      (1 - adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β) • θ +
        adaptiveStepSize (ϑ - θ) (ntGap A B G Q R P x θ ϑ bfS) β • ϑ by module]
    exact convex_feasiblePolicies (N := N) A B G hreg x hθ hϑ (sub_nonneg.mpr hη.2) hη.1 (by ring)
  · exact ⟨hθ, div_pos hβ hζ_pos⟩

private lemma adaptiveStepSize_quad_decrease {dir : PolicyParam N m q} {g β : ℝ}
    (hg : 0 ≤ g) (hβ : 0 < β) :
    -(adaptiveStepSize dir g β) * g + (adaptiveStepSize dir g β ^ 2 * β / 2) * policyNormSq dir ≤
      -(1 / 2) * min g (g ^ 2 / (β * policyNormSq dir)) := by
  by_cases hd0 : policyNormSq dir = 0
  · rw [hd0, show adaptiveStepSize dir g β = 0 by simp [adaptiveStepSize_def, hd0]]
    simp [min_eq_right hg]
  · have hd_pos : 0 < policyNormSq dir := lt_of_le_of_ne (policyNormSq_nonneg dir) (Ne.symm hd0)
    have hβd_pos : 0 < β * policyNormSq dir := mul_pos hβ hd_pos
    by_cases hle : g ≤ β * policyNormSq dir
    · rw [show adaptiveStepSize dir g β = g / (β * policyNormSq dir) from
        min_eq_right ((div_le_one hβd_pos).mpr hle)]
      have hq : -(g / (β * policyNormSq dir)) * g +
            ((g / (β * policyNormSq dir)) ^ 2 * β / 2) * policyNormSq dir =
          -(1 / 2) * (g ^ 2 / (β * policyNormSq dir)) := by field_simp [hβ.ne', hd_pos.ne']; ring
      rw [hq]; linarith [min_le_right g (g ^ 2 / (β * policyNormSq dir))]
    · rw [show adaptiveStepSize dir g β = 1 from
        min_eq_left ((one_le_div hβd_pos).mpr (not_le.mp hle).le)]
      linarith [min_le_left g (g ^ 2 / (β * policyNormSq dir))]

/-- Quantitative objective decrease for a backtracking step whenever finite termination holds. -/
theorem ntBacktrackStep_descent (d : AmbiguityParam q) (x : StateSpace n) (θ ϑ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (hg : 0 ≤ ntGap A B G Q R P x θ ϑ bfS) {β_prev ζ τ : ℝ}
    (hβ : 0 < β_prev) (hζ : 1 < ζ) (hτ : 1 < τ)
    (h_ex : ∃ k : ℕ, IsBacktrackAccepted A B G Q R P d x θ ϑ bfS ((β_prev / ζ) * τ ^ k)) :
    let res := ntBacktrackStep A B G Q R P d x θ ϑ bfS β_prev ζ τ
    worstCaseCost A B G Q R P d x res.1 ≤ worstCaseCost A B G Q R P d x θ -
      (1 / 2 : ℝ) * min (ntGap A B G Q R P x θ ϑ bfS)
        (ntGap A B G Q R P x θ ϑ bfS ^ 2 / (res.2 * policyNormSq (ϑ - θ))) := by
  intro res; dsimp only [res]; rw [ntBacktrackStep_def]; simp only [dite_eq_left h_ex]
  have hβ_pos : 0 < (β_prev / ζ) * τ ^ @Nat.find _ (Classical.decPred _) h_ex :=
    mul_pos (div_pos hβ (zero_lt_one.trans hζ)) (pow_pos (zero_lt_one.trans hτ) _)
  have hacc := (isBacktrackAccepted_iff).mp (@Nat.find_spec _ (Classical.decPred _) h_ex)
  have hquad := adaptiveStepSize_quad_decrease (dir := ϑ - θ) hg hβ_pos
  linarith

/-- Strict descent at any non-optimal feasible iterate under $L_f$-smoothness. -/
theorem ntBacktrackStep_strict_descent (hreg : DynamicsRegularities U W Z Xf)
    {ε : ℝ} (hε : 0 ≤ ε) {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef)
    {x : StateSpace n} {L_f : ℝ} (hLip : HasLipschitzGradOn A B G Q R P (ε, S_hat) x
      (feasiblePolicies A B G Z Xf W N x) L_f)
    {θ ϑ : PolicyParam N m q} (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS : bfS ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS' ϑ' ↦ expectedCostL A B G Q R P x ϑ' bfS') θ)
    (hϑ : IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ)
    (h_not_opt : θ ∉ optimalPolicySet A B G Q R P Z Xf W N (ε, S_hat) x)
    {β_prev ζ τ : ℝ} (hβ : 0 < β_prev) (hζ : 1 < ζ) (hτ : 1 < τ) :
    worstCaseCost A B G Q R P (ε, S_hat) x
        (ntBacktrackStep A B G Q R P (ε, S_hat) x θ ϑ bfS β_prev ζ τ).1 <
      worstCaseCost A B G Q R P (ε, S_hat) x θ := by
  have hg_nn := ntGap_nonneg (posSemidef_of_mem_horizonGelbrichSet hbfS.1) hθ hϑ
  have hg_ne : ntGap A B G Q R P x θ ϑ bfS ≠ 0 :=
    (ntGap_eq_zero_iff_mem_optimalPolicySet hreg hε hS_hat hθ hbfS hϑ).not.mpr h_not_opt
  have hg_pos : 0 < ntGap A B G Q R P x θ ϑ bfS := lt_of_le_of_ne hg_nn (Ne.symm hg_ne)
  have hd_pos : 0 < policyNormSq (ϑ - θ) := lt_of_le_of_ne (policyNormSq_nonneg _)
    (Ne.symm fun h0 ↦ hg_ne (by simp [ntGap_def, (policyNormSq_eq_zero_iff _).mp h0,
      policyInner_def]))
  have h_ex := exists_backtrackExponent hreg hε hS_hat hLip hθ ((isNTMinOracle_iff).mp hϑ).1 hbfS
    hg_nn hβ hζ hτ
  have hβ_res := (ntBacktrackStep_mem_feasiblePolicies hreg (ε, S_hat) hθ
    ((isNTMinOracle_iff).mp hϑ).1 bfS hg_nn hβ hζ hτ).2
  have hdec := ntBacktrackStep_descent (ε, S_hat) x θ ϑ bfS hg_nn hβ hζ hτ h_ex
  have hmin : 0 < min (ntGap A B G Q R P x θ ϑ bfS) (ntGap A B G Q R P x θ ϑ bfS ^ 2 /
      ((ntBacktrackStep A B G Q R P (ε, S_hat) x θ ϑ bfS β_prev ζ τ).2 *
        policyNormSq (ϑ - θ))) :=
    lt_min hg_pos (div_pos (sq_pos_of_pos hg_pos) (mul_pos hβ_res hd_pos))
  linarith

/-- Fixed-point property at an optimal policy: $\theta \in \theta_d^0(x)$ implies
$\theta_{t+1} = \theta_t$. -/
theorem ntBacktrackStep_fixed_of_optimal (hreg : DynamicsRegularities U W Z Xf)
    {ε : ℝ} (hε : 0 ≤ ε) {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef)
    {x : StateSpace n} {θ ϑ : PolicyParam N m q}
    (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS : bfS ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS' ϑ' ↦ expectedCostL A B G Q R P x ϑ' bfS') θ)
    (hϑ : IsNTMinOracle A B G Q R P Z Xf W x θ bfS ϑ)
    (h_opt : θ ∈ optimalPolicySet A B G Q R P Z Xf W N (ε, S_hat) x) (β_prev ζ τ : ℝ) :
    (ntBacktrackStep A B G Q R P (ε, S_hat) x θ ϑ bfS β_prev ζ τ).1 = θ := by
  have hg0 := (ntGap_eq_zero_iff_mem_optimalPolicySet hreg hε hS_hat hθ hbfS hϑ).mpr h_opt
  rw [ntBacktrackStep_def]; split_ifs <;> simp [hg0, adaptiveStepSize_def]

/-- Combined Algorithm 1 (`\label{alg:NT}`, `paper.tex:1005-1024`) guarantees under $L_f$-smoothness
and valid oracles: feasibility, positivity $\beta_t > 0$, monotone descent, strict descent off
$\theta_d^0(x)$, and stationarity on $\theta_d^0(x)$. -/
theorem ntAlgorithmIter_guarantees (hreg : DynamicsRegularities U W Z Xf)
    {ε : ℝ} (hε : 0 ≤ ε) {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef)
    {x : StateSpace n} {L_f : ℝ} (hLip : HasLipschitzGradOn A B G Q R P (ε, S_hat) x
      (feasiblePolicies A B G Z Xf W N x) L_f)
    {θ₀ : PolicyParam N m q} (hθ₀ : θ₀ ∈ feasiblePolicies A B G Z Xf W N x)
    (bfS_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
    (F_of : PolicyParam N m q → Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ → PolicyParam N m q)
    (hbfS_of : ∀ θ, bfS_of θ ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ)
    (hF_of : ∀ θ bfS, IsNTMinOracle A B G Q R P Z Xf W x θ bfS (F_of θ bfS))
    {β₀ ζ τ : ℝ} (hβ₀ : 0 < β₀) (hζ : 1 < ζ) (hτ : 1 < τ) :
    let iter := ntAlgorithmIter A B G Q R P (ε, S_hat) x bfS_of F_of θ₀ β₀ ζ τ
    (∀ t : ℕ, (iter t).1 ∈ feasiblePolicies A B G Z Xf W N x ∧ 0 < (iter t).2) ∧
    (∀ t : ℕ, worstCaseCost A B G Q R P (ε, S_hat) x (iter (t + 1)).1 ≤
      worstCaseCost A B G Q R P (ε, S_hat) x (iter t).1) ∧
    (∀ t : ℕ, (iter t).1 ∉ optimalPolicySet A B G Q R P Z Xf W N (ε, S_hat) x →
      worstCaseCost A B G Q R P (ε, S_hat) x (iter (t + 1)).1 <
      worstCaseCost A B G Q R P (ε, S_hat) x (iter t).1) ∧
    (∀ t : ℕ, (iter t).1 ∈ optimalPolicySet A B G Q R P Z Xf W N (ε, S_hat) x →
      (iter (t + 1)).1 = (iter t).1) := by
  intro iter
  have hinv : ∀ t : ℕ, (iter t).1 ∈ feasiblePolicies A B G Z Xf W N x ∧ 0 < (iter t).2 := by
    intro t; induction t with
    | zero => exact ⟨hθ₀, hβ₀⟩
    | succ t ih =>
      exact ntBacktrackStep_mem_feasiblePolicies hreg (ε, S_hat) ih.1
        ((isNTMinOracle_iff).mp (hF_of (iter t).1 (bfS_of (iter t).1))).1 (bfS_of (iter t).1)
        (ntGap_nonneg (posSemidef_of_mem_horizonGelbrichSet (hbfS_of (iter t).1).1) ih.1
          (hF_of (iter t).1 (bfS_of (iter t).1))) ih.2 hζ hτ
  refine ⟨hinv, fun t ↦ ?_, fun t hnot ↦ ?_, fun t hopt ↦ ?_⟩
  · by_cases hopt : (iter t).1 ∈ optimalPolicySet A B G Q R P Z Xf W N (ε, S_hat) x
    · dsimp only [iter]; rw [ntAlgorithmIter_succ,
        ntBacktrackStep_fixed_of_optimal hreg hε hS_hat (hinv t).1 (hbfS_of (iter t).1)
          (hF_of (iter t).1 (bfS_of (iter t).1)) hopt (iter t).2 ζ τ]
    · exact (ntBacktrackStep_strict_descent hreg hε hS_hat hLip (hinv t).1 (hbfS_of (iter t).1)
        (hF_of (iter t).1 (bfS_of (iter t).1)) hopt (hinv t).2 hζ hτ).le
  · exact ntBacktrackStep_strict_descent hreg hε hS_hat hLip (hinv t).1 (hbfS_of (iter t).1)
      (hF_of (iter t).1 (bfS_of (iter t).1)) hnot (hinv t).2 hζ hτ
  · dsimp only [iter]; rw [ntAlgorithmIter_succ]
    exact ntBacktrackStep_fixed_of_optimal hreg hε hS_hat (hinv t).1 (hbfS_of (iter t).1)
      (hF_of (iter t).1 (bfS_of (iter t).1)) hopt (iter t).2 ζ τ

/-- Unconditional non-degenerate $2 \times 2$ witness for `HasLipschitzGradOn`, `IsNTMinOracle`,
`IsFWMinOracle`, and `ntAlgorithmIter_guarantees` with $\varepsilon = 1/10 > 0$,
$\widehat{\Sigma} = \frac{1}{100} I_2 \succ 0$, and $N = 1$. -/
theorem ntAlgorithmIter_nonvacuity_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (7 / 4 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let U : Set (InputSpace 2) := Metric.closedBall 0 1
    let W : Set (DistSpace 2) := Metric.closedBall 0 1
    let Xf : Set (StateSpace 2) := Metric.closedBall 0 1
    let Z : Set (StateSpace 2 × InputSpace 2) := Xf ×ˢ U
    let ε : ℝ := 1 / 10
    let S_hat : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
    let x : StateSpace 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let θ₀ : PolicyParam 1 2 2 := 0
    let Hu := costMatrixHu A B Q R P 1
    let L_f : ℝ :=
      2 * ‖Huᵀ.toEuclideanLin.toContinuousLinearMap‖ * ‖Hu.toEuclideanLin.toContinuousLinearMap‖ + 1
    DynamicsRegularities U W Z Xf ∧ PosSemidefCost Q R P ∧ 0 < ε ∧ S_hat.PosDef ∧
      x ∈ feasibleSet A B G Z Xf W 1 ∧
      HasLipschitzGradOn A B G Q R P (ε, S_hat) x (feasiblePolicies A B G Z Xf W 1 x) L_f ∧
      θ₀ ∈ feasiblePolicies A B G Z Xf W 1 x ∧
      (∃ bfS_of F_of,
        (∀ θ, bfS_of θ ∈ Optimization.activeSupSet (horizonGelbrichSet 1 (ε, S_hat))
          (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ) ∧
        (∀ θ bfS, IsNTMinOracle A B G Q R P Z Xf W x θ bfS (F_of θ bfS)) ∧
        (∀ (θ : PolicyParam 1 2 2) (bfS : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ),
          ∃ ϑ : PolicyParam 1 2 2, IsFWMinOracle A B G Q R P Z Xf W x θ bfS ϑ) ∧
        let iter := ntAlgorithmIter A B G Q R P (ε, S_hat) x bfS_of F_of θ₀ 1 2 2
        (∀ t : ℕ, (iter t).1 ∈ feasiblePolicies A B G Z Xf W 1 x ∧ 0 < (iter t).2) ∧
        (∀ t : ℕ, worstCaseCost A B G Q R P (ε, S_hat) x (iter (t + 1)).1 ≤
          worstCaseCost A B G Q R P (ε, S_hat) x (iter t).1)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (7 / 4 : ℝ) • 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let U : Set (InputSpace 2) := Metric.closedBall 0 1
  let W : Set (DistSpace 2) := Metric.closedBall 0 1
  let Xf : Set (StateSpace 2) := Metric.closedBall 0 1
  let Z : Set (StateSpace 2 × InputSpace 2) := Xf ×ˢ U
  let ε : ℝ := 1 / 10
  let S_hat : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
  let x : StateSpace 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let θ₀ : PolicyParam 1 2 2 := 0
  let Hu := costMatrixHu A B Q R P 1
  let L_f : ℝ :=
    2 * ‖Huᵀ.toEuclideanLin.toContinuousLinearMap‖ * ‖Hu.toEuclideanLin.toContinuousLinearMap‖ + 1
  have h0_ball : ∀ {d : ℕ}, (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hint_ball : ∀ {d : ℕ}, (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (Metric.closedBall 0 1) :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  have hreg : DynamicsRegularities U W Z Xf := by
    rw [dynamicsRegularities_iff]
    exact ⟨Set.prod_mono (Set.subset_univ _) Set.Subset.rfl, Metric.isClosed_closedBall,
      convex_closedBall 0 1, h0_ball, Metric.isBounded_closedBall, Metric.isClosed_closedBall,
      convex_closedBall 0 1, h0_ball, Metric.isBounded_closedBall, hint_ball,
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall,
      (convex_closedBall 0 1).prod (convex_closedBall 0 1), ⟨h0_ball, h0_ball⟩,
      Metric.isClosed_closedBall, convex_closedBall 0 1, h0_ball⟩
  have hcost : PosSemidefCost Q R P := by
    rw [posSemidefCost_iff]
    exact ⟨(Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 7 / 4)).posSemidef,
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef,
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef⟩
  have hε : 0 < ε := by norm_num
  have hS_hat : S_hat.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100)
  have hx_Xf : x ∈ Xf := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    simp [x, Fin.sum_univ_two]; norm_num
  have hθ₀_feas : θ₀ ∈ feasiblePolicies A B G Z Xf W 1 x := by
    rw [mem_feasiblePolicies_iff]
    refine ⟨by rw [mem_causalPolicySpace_iff]; intro _ _ _ _ _; rfl, fun w hw ↦ ?_⟩
    have hu0 : policyInput θ₀ w 0 = 0 := by
      ext i; simp [θ₀, policyInput_def, policyInputStacked_def]
    have hx1 : openLoopState A B G x (policyInput θ₀ w) w (Fin.last 1) ∈ Xf := by
      rw [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl, openLoopState_castSucc_succ,
        hu0, map_zero, add_zero, show (0 : Fin 1).castSucc = 0 from rfl, openLoopState_zero,
        Metric.mem_closedBall, dist_zero_right]
      have hsm : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
          ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v) = c • v := fun c v ↦ by
        ext i; rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]; simp [Matrix.smul_mulVec]
      rw [hsm, hsm]
      have hx_norm : ‖x‖ ≤ 1 := by simpa [Xf, Metric.mem_closedBall, dist_zero_right] using hx_Xf
      have hw_norm : ‖w 0‖ ≤ 1 := by simpa [W, Metric.mem_closedBall, dist_zero_right] using hw 0
      calc ‖(1 / 2 : ℝ) • x + (1 / 4 : ℝ) • w 0‖
          ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(1 / 4 : ℝ) • w 0‖ := norm_add_le _ _
        _ = (1 / 2) * ‖x‖ + (1 / 4) * ‖w 0‖ := by simp [norm_smul]
        _ ≤ 1 := by linarith
    refine ⟨fun k ↦ ?_, hx1⟩
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0; rw [show (0 : Fin 1).castSucc = 0 from rfl, openLoopState_zero, hu0]
    exact ⟨hx_Xf, h0_ball⟩
  have hx_feas : x ∈ feasibleSet A B G Z Xf W 1 := (mem_feasibleSet_iff).mpr ⟨θ₀, hθ₀_feas⟩
  have hfst_zero : ∀ {θ : PolicyParam 1 2 2},
      θ ∈ feasiblePolicies A B G Z Xf W 1 x → θ.1 = 0 := by
    intro θ hθ; ext ⟨i, r⟩ ⟨j, c⟩
    exact ((mem_causalPolicySpace_iff).mp ((mem_feasiblePolicies_iff).mp hθ).1)
      i j (by fin_cases i; fin_cases j; exact le_rfl) r c
  have hLip : HasLipschitzGradOn A B G Q R P (ε, S_hat) x
      (feasiblePolicies A B G Z Xf W 1 x) L_f := by
    rw [hasLipschitzGradOn_iff]
    refine ⟨by positivity, fun θ₁ hθ₁ θ₂ hθ₂ bfS₁ hbfS₁ bfS₂ hbfS₂ ↦ ?_⟩
    have h10 : θ₁.1 = 0 := hfst_zero hθ₁
    have h20 : θ₂.1 = 0 := hfst_zero hθ₂
    have hact_zero (θ : PolicyParam 1 2 2) (h0 : θ.1 = 0)
        {bfS : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ}
        (hbfS : bfS ∈ Optimization.activeSupSet (horizonGelbrichSet 1 (ε, S_hat))
          (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') θ) :
        bfS ∈ Optimization.activeSupSet (horizonGelbrichSet 1 (ε, S_hat))
          (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') (0 : PolicyParam 1 2 2) := by
      refine ⟨hbfS.1, ?_⟩
      let C := ‖(costMatrixHx (m := 2) A Q P 1).toEuclideanLin x + Hu.toEuclideanLin θ.2‖ ^ 2 -
        ‖(costMatrixHx (m := 2) A Q P 1).toEuclideanLin x‖ ^ 2
      have hL_eq (bfS' : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) :
          expectedCostL A B G Q R P x θ bfS' =
            expectedCostL A B G Q R P x (0 : PolicyParam 1 2 2) bfS' + C := by
        simp only [expectedCostL_def, h0, Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, zero_add,
          map_zero, add_zero, Hu, C]
        ring
      have hB_ne : (horizonGelbrichSet 1 (ε, S_hat)).Nonempty :=
        nonempty_horizonGelbrichSet 1 hε.le hS_hat.posSemidef
      have hB_comp : IsCompact (horizonGelbrichSet 1 (ε, S_hat)) :=
        isCompact_horizonGelbrichSet 1 hS_hat.posSemidef
      have hcont (ϑ : PolicyParam 1 2 2) : ContinuousOn
          (fun bfS' ↦ expectedCostL A B G Q R P x ϑ bfS') (horizonGelbrichSet 1 (ε, S_hat)) :=
        ((continuous_expectedCostL_joint 1 A B G Q R P x).comp
          (continuous_const.prodMk continuous_id')).continuousOn
      have hsup_eq : Optimization.supEnvelope (horizonGelbrichSet 1 (ε, S_hat))
            (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') θ =
          Optimization.supEnvelope (horizonGelbrichSet 1 (ε, S_hat))
            (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') 0 + C := by
        obtain ⟨s₁, hs₁⟩ := Optimization.nonempty_activeSupSet hB_ne hB_comp
          (Φ := fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') (hcont θ)
        obtain ⟨s₀, hs₀⟩ := Optimization.nonempty_activeSupSet hB_ne hB_comp
          (Φ := fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') (hcont 0)
        have hle1 : Optimization.supEnvelope (horizonGelbrichSet 1 (ε, S_hat))
              (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') θ ≤
            Optimization.supEnvelope (horizonGelbrichSet 1 (ε, S_hat))
              (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') 0 + C := by
          rw [← hs₁.2]; change expectedCostL A B G Q R P x θ s₁ ≤ _
          rw [hL_eq s₁]
          linarith [Optimization.le_supEnvelope hB_comp
            (Φ := fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') (hcont 0) hs₁.1]
        have hle2 : Optimization.supEnvelope (horizonGelbrichSet 1 (ε, S_hat))
              (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') 0 + C ≤
            Optimization.supEnvelope (horizonGelbrichSet 1 (ε, S_hat))
              (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') θ := by
          rw [← hs₀.2]; change expectedCostL A B G Q R P x 0 s₀ + C ≤ _
          rw [← hL_eq s₀]
          exact Optimization.le_supEnvelope hB_comp
            (Φ := fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') (hcont θ) hs₀.1
        linarith
      have h2 := hbfS.2
      change expectedCostL A B G Q R P x θ bfS = _ at h2
      rw [hL_eq bfS, hsup_eq] at h2
      change expectedCostL A B G Q R P x 0 bfS = _
      linarith
    have hm_eq : expectedCostGradM A B G Q R P θ₁ bfS₁ =
        expectedCostGradM A B G Q R P θ₂ bfS₂ := by
      have h0_eq : expectedCostGradM A B G Q R P 0 bfS₁ = expectedCostGradM A B G Q R P 0 bfS₂ :=
        expectedCostGradM_eq_of_mem_activeSupSet hε.le hS_hat (hact_zero θ₁ h10 hbfS₁)
          (hact_zero θ₂ h20 hbfS₂)
      simpa only [expectedCostGradM_def, h10, h20, Prod.fst_zero] using h0_eq
    have hv_diff : expectedCostGradV A B Q R P x θ₁ - expectedCostGradV A B Q R P x θ₂ =
        (2 : ℝ) • Huᵀ.toEuclideanLin.toContinuousLinearMap
          (Hu.toEuclideanLin.toContinuousLinearMap (θ₁.2 - θ₂.2)) := by
      simp only [expectedCostGradV_def, Hu]
      rw [← smul_sub, ← map_sub, add_sub_add_left_eq_sub, ← map_sub]; rfl
    have hnorm_g : Real.sqrt (policyNormSq (expectedCostGrad A B G Q R P x θ₁ bfS₁ -
        expectedCostGrad A B G Q R P x θ₂ bfS₂)) ≤ L_f * Real.sqrt (policyNormSq (θ₁ - θ₂)) := by
      rw [policyNormSq_eq_norm_sq, policyNormSq_eq_norm_sq]
      have hfst0 : (expectedCostGrad A B G Q R P x θ₁ bfS₁ -
          expectedCostGrad A B G Q R P x θ₂ bfS₂).1 = 0 := by
        simp [expectedCostGrad_def, hm_eq]
      have hθfst0 : (θ₁ - θ₂).1 = 0 := by simp [h10, h20]
      rw [hfst0, hθfst0, norm_zero, zero_pow two_ne_zero, zero_add, zero_add,
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Prod.snd_sub, Prod.snd_sub, expectedCostGrad_def, expectedCostGrad_def]
      change ‖expectedCostGradV A B Q R P x θ₁ - expectedCostGradV A B Q R P x θ₂‖ ≤
        L_f * ‖θ₁.2 - θ₂.2‖
      rw [hv_diff, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
      calc 2 * ‖Huᵀ.toEuclideanLin.toContinuousLinearMap
              (Hu.toEuclideanLin.toContinuousLinearMap (θ₁.2 - θ₂.2))‖
          ≤ 2 * (‖Huᵀ.toEuclideanLin.toContinuousLinearMap‖ *
              ‖Hu.toEuclideanLin.toContinuousLinearMap (θ₁.2 - θ₂.2)‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * (‖Huᵀ.toEuclideanLin.toContinuousLinearMap‖ *
              (‖Hu.toEuclideanLin.toContinuousLinearMap‖ * ‖θ₁.2 - θ₂.2‖)) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = (L_f - 1) * ‖θ₁.2 - θ₂.2‖ := by dsimp only [L_f]; ring
        _ ≤ L_f * ‖θ₁.2 - θ₂.2‖ := by linarith [norm_nonneg (θ₁.2 - θ₂.2)]
    exact hnorm_g
  obtain ⟨bfS_of, F_of, hbfS_of, hF_of⟩ := exists_ntOracleChoice (Q := Q) (R := R) (P := P)
    hreg (d := (ε, S_hat)) hε.le hS_hat.posSemidef hx_feas
  obtain ⟨hinv, hmono, _, _⟩ := ntAlgorithmIter_guarantees hreg hε.le hS_hat hLip hθ₀_feas
    bfS_of F_of hbfS_of hF_of (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨hreg, hcost, hε, hS_hat, hx_feas, hLip, hθ₀_feas, bfS_of, F_of, hbfS_of, hF_of,
    fun θ bfS ↦ exists_isFWMinOracle hreg hx_feas θ bfS, hinv, hmono⟩

end ImplicitAlgo

end Papers.arxiv_2309_12758
