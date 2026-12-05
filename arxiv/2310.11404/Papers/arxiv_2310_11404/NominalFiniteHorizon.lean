module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11404.MatrixSchurDualization

/-!
# Uncertainty-Free Finite-Horizon Constrained Policy Synthesis

Formalization of Section 2 of `arXiv:2310.11404` (*Synthesis of constrained robust feedback
policies and model predictive control*).

## Main declarations

- `Papers.«arxiv-2310.11404».NominalStepData`: time-varying affine dynamics `x_{k+1} = f_k + A_k x_k
  + B_k^1 u_k`, performance output `y_k`, and quadratic constraint outputs `v_{ki}`.
- `Papers.«arxiv-2310.11404».prop_preliminary_inequalities`: Proposition 1
  (`prop:PreliminaryInequaities`), characterizing quadratic Lyapunov decrease, initial sublevel
  containment, terminal dominance, and constraint satisfaction via LMIs in `(P_k)_{k=0}^N` and `ν`.
- `Papers.«arxiv-2310.11404».nominal_closedLoop_performance_and_feasibility`: upper bound `ν` on
  finite-horizon cost and recursive constraint satisfaction under the synthesized affine policy.
- `Papers.«arxiv-2310.11404».thm_peak_gain_controller_synthesis`: Theorem 2
  (`thm:PeakGainControllerSynthesis`), convexifying the synthesis conditions in
  `(\widetilde{P}_k, \widetilde{K}_k, \tilde{\nu}, Z)`.

## Source correspondence

- Section 2 (`\eqref{eq:DP1}`, `\eqref{eq:LyapConditions1}`, Proposition 1
  `prop:PreliminaryInequaities`, and Theorem 1 `thm:PeakGainControllerSynthesis`) in
  `main.tex` (`arXiv:2310.11404`).
-/

@[expose] public section

namespace Papers.arxiv_2310_11404

open Matrix
open scoped MatrixOrder

/-! ### 1. Uncertainty-Free Time-Varying System and Optimal Control Problem -/

section NominalProblem

/-- Data of the uncertainty-free discrete-time affine system at stage `k`:
state dynamics `x_{k+1} = f_k + A_k x_k + B_k^1 u_k`, performance output
`y_k = g_k^1 + C_k^1 x_k + D_k^{11} u_k`, and `s` quadratic constraint outputs
`v_{ki} = g_{ki}^2 + C_{ki}^2 x_k + D_{ki}^{21} u_k`. -/
structure NominalStepData (n m p r s : ℕ) where
  /-- Affine drift vector `f_k` in state equation. -/
  f : Fin n → ℝ
  /-- State transition matrix `A_k`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix `B_k^1`. -/
  B1 : Matrix (Fin n) (Fin m) ℝ
  /-- Performance output offset `g_k^1`. -/
  g1 : Fin p → ℝ
  /-- Performance output state matrix `C_k^1`. -/
  C1 : Matrix (Fin p) (Fin n) ℝ
  /-- Performance output feedthrough matrix `D_k^{11}`. -/
  D11 : Matrix (Fin p) (Fin m) ℝ
  /-- Constraint output offsets `g_{ki}^2`. -/
  g2 : Fin s → Fin r → ℝ
  /-- Constraint output state matrices `C_{ki}^2`. -/
  C2 : Fin s → Matrix (Fin r) (Fin n) ℝ
  /-- Constraint output feedthrough matrices `D_{ki}^{21}`. -/
  D21 : Fin s → Matrix (Fin r) (Fin m) ℝ

variable {n m p r s : ℕ}

/-- State trajectory `x_k` of the nominal system initialized at `x₀` under input sequence `u`. -/
def nominalState (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 =>
      let xk := nominalState sys x₀ u k
      (sys k).f + (sys k).A *ᵥ xk + (sys k).B1 *ᵥ u k

@[simp]
lemma nominalState_zero (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    nominalState sys x₀ u 0 = x₀ := rfl

@[simp]
lemma nominalState_succ (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    nominalState sys x₀ u (k + 1) =
      (sys k).f + (sys k).A *ᵥ nominalState sys x₀ u k + (sys k).B1 *ᵥ u k := rfl

/-- Performance output `y_k = g_k^1 + C_k^1 x_k + D_k^{11} u_k` at step `k`. -/
def nominalPerfOut (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) : Fin p → ℝ :=
  let xk := nominalState sys x₀ u k
  (sys k).g1 + (sys k).C1 *ᵥ xk + (sys k).D11 *ᵥ u k

theorem nominalPerfOut_def (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    nominalPerfOut sys x₀ u k =
      (sys k).g1 + (sys k).C1 *ᵥ nominalState sys x₀ u k + (sys k).D11 *ᵥ u k := rfl

/-- Constraint output `v_{ki} = g_{ki}^2 + C_{ki}^2 x_k + D_{ki}^{21} u_k` at step `k`,
index `i`. -/
def nominalConstrOut (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) (i : Fin s) : Fin r → ℝ :=
  let xk := nominalState sys x₀ u k
  (sys k).g2 i + (sys k).C2 i *ᵥ xk + (sys k).D21 i *ᵥ u k

theorem nominalConstrOut_def (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) (i : Fin s) :
    nominalConstrOut sys x₀ u k i =
      (sys k).g2 i + (sys k).C2 i *ᵥ nominalState sys x₀ u k + (sys k).D21 i *ᵥ u k := rfl

/-- Finite-horizon objective of `\eqref{eq:DP1}`:
`∑_{k=0}^{N-1} y_kᵀ y_k + (1, x_Nᵀ) P_f (1, x_Nᵀ)ᵀ`. -/
def nominalCost (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) (u : ℕ → Fin m → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, nominalPerfOut sys x₀ u k ⬝ᵥ nominalPerfOut sys x₀ u k) +
    quadForm Pf (augVec (nominalState sys x₀ u N))

theorem nominalCost_def (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) (u : ℕ → Fin m → ℝ) :
    nominalCost sys x₀ Pf N u =
      (∑ k ∈ Finset.range N, nominalPerfOut sys x₀ u k ⬝ᵥ nominalPerfOut sys x₀ u k) +
        quadForm Pf (augVec (nominalState sys x₀ u N)) := rfl

/-- Feasibility of an input sequence `(u_k)_{k=0}^{N-1}` for `\eqref{eq:DP1}`:
`v_{ki}ᵀ v_{ki} ≤ 1` for all `k < N` and `i : Fin s`. -/
def IsNominalFeasible (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℕ → Fin m → ℝ) : Prop :=
  ∀ k < N, ∀ i : Fin s,
    nominalConstrOut sys x₀ u k i ⬝ᵥ nominalConstrOut sys x₀ u k i ≤ 1

/-- Strict feasibility of an input sequence `(u_k)_{k=0}^{N-1}` for `\eqref{eq:DP1}`:
`v_{ki}ᵀ v_{ki} < 1` for all `k < N` and `i : Fin s`. -/
def IsNominalStrictlyFeasible (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℕ → Fin m → ℝ) : Prop :=
  ∀ k < N, ∀ i : Fin s,
    nominalConstrOut sys x₀ u k i ⬝ᵥ nominalConstrOut sys x₀ u k i < 1

end NominalProblem

/-! ### 2. Closed-Loop Matrices and Proposition 1 -/

section Proposition1

variable {n m p r s : ℕ}

/-- Quadratic Lyapunov/value function `V_k(x) = (1, xᵀ) P_k (1, xᵀ)ᵀ`. -/
def lyapEval (P : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  quadForm P (augVec x)

theorem lyapEval_def (P : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) :
    lyapEval P x = quadForm P (augVec x) := rfl

/-- Augmented control matrix `[I_{1+n}; K_k]` mapping `(1, xᵀ)ᵀ` to `(1, xᵀ, uᵀ)ᵀ`. -/
def augPolicyMat (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ Fin m) (Unit ⊕ Fin n) ℝ :=
  fromRows 1 K

theorem augPolicyMat_def (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    augPolicyMat K = fromRows 1 K := rfl

/-- Closed-loop state transition matrix `[f_k^K, A_k^K] = [f_k, A_k, B_k^1] [I; K_k]`. -/
def clStateMat (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : Matrix (Fin n) (Unit ⊕ Fin n) ℝ :=
  fromCols (fromCols (Matrix.replicateCol Unit step.f) step.A) step.B1 * augPolicyMat K

theorem clStateMat_def (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    clStateMat step K =
      fromCols (fromCols (Matrix.replicateCol Unit step.f) step.A) step.B1 * augPolicyMat K := rfl

/-- Lifted closed-loop state matrix `[[1, 0], [f_k^K, A_k^K]]` mapping `(1, xᵀ)ᵀ` to
`(1, (x^+)ᵀ)ᵀ`. -/
def liftClStateMat (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  fromRows (fromCols 1 0) (clStateMat step K)

theorem liftClStateMat_def (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    liftClStateMat step K = fromRows (fromCols 1 0) (clStateMat step K) := rfl

/-- Closed-loop performance matrix `[g_k^{1K}, C_k^{1K}] = [g_k^1, C_k^1, D_k^{11}] [I; K_k]`. -/
def clPerfMat (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : Matrix (Fin p) (Unit ⊕ Fin n) ℝ :=
  fromCols (fromCols (Matrix.replicateCol Unit step.g1) step.C1) step.D11 * augPolicyMat K

theorem clPerfMat_def (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    clPerfMat step K =
      fromCols (fromCols (Matrix.replicateCol Unit step.g1) step.C1) step.D11 *
        augPolicyMat K := rfl

/-- Closed-loop constraint matrix
`[g_{ki}^{2K}, C_{ki}^{2K}] = [g_{ki}^2, C_{ki}^2, D_{ki}^{21}] [I; K_k]`. -/
def clConstrMat (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (i : Fin s) : Matrix (Fin r) (Unit ⊕ Fin n) ℝ :=
  fromCols (fromCols (Matrix.replicateCol Unit (step.g2 i)) (step.C2 i)) (step.D21 i) *
    augPolicyMat K

theorem clConstrMat_def (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (i : Fin s) :
    clConstrMat step K i =
      fromCols (fromCols (Matrix.replicateCol Unit (step.g2 i)) (step.C2 i)) (step.D21 i) *
        augPolicyMat K := rfl

private lemma mulVec_augPolicyMat (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) :
    augPolicyMat K *ᵥ augVec x = Sum.elim (augVec x) (K *ᵥ augVec x) := by
  ext (z | j)
  · simp [augPolicyMat, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [augPolicyMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_fromCols_step {q : Type*}
    (g : q → ℝ) (C : Matrix q (Fin n) ℝ) (D : Matrix q (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    fromCols (fromCols (Matrix.replicateCol Unit g) C) D *ᵥ Sum.elim (augVec x) u =
      g + C *ᵥ x + D *ᵥ u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, augVec_def, add_assoc]

theorem clStateMat_mulVec_augVec (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) :
    clStateMat step K *ᵥ augVec x =
      step.f + step.A *ᵥ x + step.B1 *ᵥ (K *ᵥ augVec x) := by
  rw [clStateMat, ← Matrix.mulVec_mulVec, mulVec_augPolicyMat, mulVec_fromCols_step]

theorem liftClStateMat_mulVec_augVec (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) :
    liftClStateMat step K *ᵥ augVec x = augVec (clStateMat step K *ᵥ augVec x) := by
  ext (u | i)
  · simp [liftClStateMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, augVec_def]
  · simp [liftClStateMat, Matrix.mulVec, dotProduct]

theorem clPerfMat_mulVec_augVec (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) :
    clPerfMat step K *ᵥ augVec x =
      step.g1 + step.C1 *ᵥ x + step.D11 *ᵥ (K *ᵥ augVec x) := by
  rw [clPerfMat, ← Matrix.mulVec_mulVec, mulVec_augPolicyMat, mulVec_fromCols_step]

theorem clConstrMat_mulVec_augVec (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (i : Fin s) (x : Fin n → ℝ) :
    clConstrMat step K i *ᵥ augVec x =
      step.g2 i + step.C2 i *ᵥ x + step.D21 i *ᵥ (K *ᵥ augVec x) := by
  rw [clConstrMat, ← Matrix.mulVec_mulVec, mulVec_augPolicyMat, mulVec_fromCols_step]

/-- Matrix inequality `\eqref{eq:bellmanInequality1}` in Proposition 1:
`(L_k^K)ᵀ P_{k+1} L_k^K + (C_k^{1K})ᵀ C_k^{1K} - P_k ≤ 0`. -/
def bellmanLMI (step : NominalStepData n m p r s)
    (P P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : Prop :=
  (liftClStateMat step K)ᵀ * P_next * liftClStateMat step K +
    (clPerfMat step K)ᵀ * clPerfMat step K - P ≤ 0

theorem bellmanLMI_def (step : NominalStepData n m p r s)
    (P P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    bellmanLMI step P P_next K =
      ((liftClStateMat step K)ᵀ * P_next * liftClStateMat step K +
        (clPerfMat step K)ᵀ * clPerfMat step K - P ≤ 0) := rfl

/-- Initial state inequality `\eqref{eq:initialInequality1}`: `trace(P_0 Σ_0(x₀)) ≤ ν`. -/
def initialLMI (P₀ : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (x₀ : Fin n → ℝ) (ν : ℝ) : Prop :=
  (P₀ * sigmaZero x₀).trace ≤ ν

theorem initialLMI_def (P₀ : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (x₀ : Fin n → ℝ) (ν : ℝ) :
    initialLMI P₀ x₀ ν = ((P₀ * sigmaZero x₀).trace ≤ ν) := rfl

/-- Terminal cost inequality `\eqref{eq:terminalInequality1}`: `P_f ≤ P_N`. -/
def terminalLMI (PN Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) : Prop :=
  Pf ≤ PN

theorem terminalLMI_def (PN Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) :
    terminalLMI PN Pf = (Pf ≤ PN) := rfl

/-- Constraint matrix inequality `\eqref{eq:constraintInequality1}`:
`ν • (C_{ki}^{2K})ᵀ C_{ki}^{2K} ≤ P_k` for all `i : Fin s`. -/
def constraintLMI (step : NominalStepData n m p r s)
    (P : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (ν : ℝ) : Prop :=
  ∀ i : Fin s, ν • ((clConstrMat step K i)ᵀ * clConstrMat step K i) ≤ P

theorem constraintLMI_def (step : NominalStepData n m p r s)
    (P : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (ν : ℝ) :
    constraintLMI step P K ν =
      (∀ i : Fin s, ν • ((clConstrMat step K i)ᵀ * clConstrMat step K i) ≤ P) := rfl

/-- **Proposition 1 (`prop:PreliminaryInequaities`)**:
For symmetric `P`, `P_next`, `PN`, and `Pf`, and `ν > 0`:
1. `bellmanLMI` is equivalent to the pointwise Lyapunov decrease `\eqref{eq:costBound}`.
2. `initialLMI` is equivalent to `V_0(x₀) ≤ ν` (`\eqref{eq:levelSetBound}`).
3. `terminalLMI` is equivalent to `V_N(x) ≥ (1, xᵀ) P_f (1, xᵀ)ᵀ`
   (`\eqref{eq:terminalConstraint1}`).
4. `constraintLMI` implies `V_k(x) ≤ ν → v_{ki}ᵀ v_{ki} ≤ 1` (`\eqref{eq:feasibility}`). -/
theorem prop_preliminary_inequalities (step : NominalStepData n m p r s)
    {P P_next PN Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    (P₀ : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (hP : P.IsSymm) (hPnext : P_next.IsSymm) (hPN : PN.IsSymm) (hPf : Pf.IsSymm)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x₀ : Fin n → ℝ)
    {ν : ℝ} (hν : 0 < ν) :
    (bellmanLMI step P P_next K ↔
      ∀ x : Fin n → ℝ,
        lyapEval P_next (clStateMat step K *ᵥ augVec x) +
          (clPerfMat step K *ᵥ augVec x) ⬝ᵥ (clPerfMat step K *ᵥ augVec x) ≤ lyapEval P x) ∧
    (initialLMI P₀ x₀ ν ↔ lyapEval P₀ x₀ ≤ ν) ∧
    (terminalLMI PN Pf ↔ ∀ x : Fin n → ℝ, quadForm Pf (augVec x) ≤ lyapEval PN x) ∧
    (constraintLMI step P K ν →
      ∀ x : Fin n → ℝ, lyapEval P x ≤ ν →
        ∀ i : Fin s,
          (clConstrMat step K i *ᵥ augVec x) ⬝ᵥ (clConstrMat step K i *ᵥ augVec x) ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsym :
        (P - ((liftClStateMat step K)ᵀ * P_next * liftClStateMat step K +
          (clPerfMat step K)ᵀ * clPerfMat step K)).IsSymm := by
      simp [IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
        hP.eq, hPnext.eq, Matrix.mul_assoc]
    rw [bellmanLMI, Matrix.le_iff, zero_sub, neg_sub,
      posSemidef_iff_forall_quadForm_augVec_nonneg hsym]
    refine forall_congr' fun x ↦ ?_
    rw [quadForm_sub, quadForm_add, quadForm_conjTranspose_mul_mul,
      ← Matrix.mul_one (clPerfMat step K)ᵀ, quadForm_conjTranspose_mul_mul,
      liftClStateMat_mulVec_augVec]
    simp only [lyapEval, sub_nonneg, quadForm_def, Matrix.one_mulVec]
  · rw [initialLMI, trace_mul_sigmaZero, lyapEval]
  · have hsym : (PN - Pf).IsSymm := hPN.sub hPf
    rw [terminalLMI, Matrix.le_iff, posSemidef_iff_forall_quadForm_augVec_nonneg hsym]
    refine forall_congr' fun x ↦ ?_
    simp only [quadForm_sub, sub_nonneg, lyapEval]
  · intro hcon x hVx i
    have hi := hcon i
    rw [Matrix.le_iff] at hi
    have hq : 0 ≤ quadForm (P - ν • ((clConstrMat step K i)ᵀ * clConstrMat step K i)) (augVec x) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hi).2 (augVec x)
    rw [quadForm_sub, quadForm_smul, ← Matrix.mul_one (clConstrMat step K i)ᵀ,
      quadForm_conjTranspose_mul_mul, sub_nonneg] at hq
    have hq' : ν * ((clConstrMat step K i *ᵥ augVec x) ⬝ᵥ (clConstrMat step K i *ᵥ augVec x)) ≤
        lyapEval P x := by
      simpa [lyapEval, quadForm_def, Matrix.one_mulVec] using hq
    nlinarith

/-- Closed-loop state trajectory `x_k` generated by an affine policy sequence `(K_k)`. -/
def closedLoopState (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => clStateMat (sys k) (K k) *ᵥ augVec (closedLoopState sys x₀ K k)

@[simp]
lemma closedLoopState_zero (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    closedLoopState sys x₀ K 0 = x₀ := rfl

@[simp]
lemma closedLoopState_succ (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (k : ℕ) :
    closedLoopState sys x₀ K (k + 1) =
      clStateMat (sys k) (K k) *ᵥ augVec (closedLoopState sys x₀ K k) := rfl

/-- Closed-loop performance bound `nominalCost ≤ ν` and recursive constraint satisfaction
under any sequence `(P_k, K_k, ν)` satisfying Proposition 1 (`main.tex:298-314`). -/
theorem nominal_closedLoop_performance_and_feasibility
    (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.IsSymm)
    (N : ℕ) (P : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (hP : ∀ k ≤ N, (P k).IsSymm)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ) {ν : ℝ} (hν : 0 < ν)
    (hbell : ∀ k < N, bellmanLMI (sys k) (P k) (P (k + 1)) (K k))
    (hinit : initialLMI (P 0) x₀ ν)
    (hterm : terminalLMI (P N) Pf)
    (hconstr : ∀ k < N, constraintLMI (sys k) (P k) (K k) ν) :
    let u : ℕ → Fin m → ℝ := fun k ↦ K k *ᵥ augVec (closedLoopState sys x₀ K k)
    IsNominalFeasible sys x₀ N u ∧ nominalCost sys x₀ Pf N u ≤ ν := by
  let u : ℕ → Fin m → ℝ := fun k ↦ K k *ᵥ augVec (closedLoopState sys x₀ K k)
  have hx_eq : ∀ k, nominalState sys x₀ u k = closedLoopState sys x₀ K k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [nominalState_succ, ih, closedLoopState, clStateMat_mulVec_augVec]
  have hx_step : ∀ k, nominalState sys x₀ u (k + 1) =
      clStateMat (sys k) (K k) *ᵥ augVec (nominalState sys x₀ u k) := by
    intro k
    rw [nominalState_succ, clStateMat_mulVec_augVec]
    dsimp [u]
    rw [hx_eq k]
  have hy_step : ∀ k, nominalPerfOut sys x₀ u k =
      clPerfMat (sys k) (K k) *ᵥ augVec (nominalState sys x₀ u k) := by
    intro k
    rw [nominalPerfOut, clPerfMat_mulVec_augVec]
    dsimp [u]
    rw [hx_eq k]
  have hv_step : ∀ k i, nominalConstrOut sys x₀ u k i =
      clConstrMat (sys k) (K k) i *ᵥ augVec (nominalState sys x₀ u k) := by
    intro k i
    rw [nominalConstrOut, clConstrMat_mulVec_augVec]
    dsimp [u]
    rw [hx_eq k]
  have hdec : ∀ k < N,
      lyapEval (P (k + 1)) (nominalState sys x₀ u (k + 1)) +
        (nominalPerfOut sys x₀ u k ⬝ᵥ nominalPerfOut sys x₀ u k) ≤
      lyapEval (P k) (nominalState sys x₀ u k) := by
    intro k hk
    have hp1 := (prop_preliminary_inequalities (sys k) (P 0) (hP k (Nat.le_of_lt hk))
      (hP (k + 1) (Nat.succ_le_of_lt hk)) (hP N (le_refl N)) hPf (K k) x₀ hν).1.mp (hbell k hk)
    rw [hx_step k, hy_step k]
    exact hp1 (nominalState sys x₀ u k)
  have hV_le_ν : ∀ k ≤ N, lyapEval (P k) (nominalState sys x₀ u k) ≤ ν := by
    intro k hk
    induction k with
    | zero =>
      exact (prop_preliminary_inequalities (sys 0) (P 0) (hP 0 (Nat.zero_le N))
        (hP 0 (Nat.zero_le N)) (hP N (le_refl N)) hPf (K 0) x₀ hν).2.1.mp hinit
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have hstep := hdec k hk_lt
      have hy_nonneg : 0 ≤ nominalPerfOut sys x₀ u k ⬝ᵥ nominalPerfOut sys x₀ u k :=
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
      linarith [ih (Nat.le_of_lt hk_lt)]
  have hfeas : IsNominalFeasible sys x₀ N u := by
    intro k hk i
    have hp4 := (prop_preliminary_inequalities (sys k) (P 0) (hP k (Nat.le_of_lt hk))
      (hP (k + 1) (Nat.succ_le_of_lt hk)) (hP N (le_refl N)) hPf (K k) x₀ hν).2.2.2 (hconstr k hk)
    rw [hv_step k i]
    exact hp4 (nominalState sys x₀ u k) (hV_le_ν k (Nat.le_of_lt hk)) i
  have hsum_bound : ∀ M ≤ N,
      (∑ k ∈ Finset.range M, nominalPerfOut sys x₀ u k ⬝ᵥ nominalPerfOut sys x₀ u k) +
        lyapEval (P M) (nominalState sys x₀ u M) ≤
      lyapEval (P 0) (nominalState sys x₀ u 0) := by
    intro M hM
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hM_lt : M < N := Nat.lt_of_succ_le hM
      linarith [ih (Nat.le_of_lt hM_lt), hdec M hM_lt]
  have hterm_val : quadForm Pf (augVec (nominalState sys x₀ u N)) ≤
      lyapEval (P N) (nominalState sys x₀ u N) :=
    (prop_preliminary_inequalities (sys 0) (P 0) (hP 0 (Nat.zero_le N))
      (hP 0 (Nat.zero_le N)) (hP N (le_refl N)) hPf (K 0) x₀ hν).2.2.1.mp hterm _
  have hcost : nominalCost sys x₀ Pf N u ≤ ν := by
    unfold nominalCost
    linarith [hsum_bound N (le_refl N), hV_le_ν 0 (Nat.zero_le N), hterm_val]
  exact ⟨hfeas, hcost⟩

end Proposition1

/-! ### 3. Convexification and Theorem 2 -/

section Theorem2

variable {n m p r s : ℕ}

/-- Transformed closed-loop state product `[\tilde{f}_k^K, \widetilde{A}_k^K] =
[f_k, A_k, B_k^1] [\widetilde{P}_k; \widetilde{K}_k]`. -/
def tildeClStateMat (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : Matrix (Fin n) (Unit ⊕ Fin n) ℝ :=
  fromCols (fromCols (Matrix.replicateCol Unit step.f) step.A) step.B1 * fromRows P_tilde K_tilde

theorem tildeClStateMat_def (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    tildeClStateMat step P_tilde K_tilde =
      fromCols (fromCols (Matrix.replicateCol Unit step.f) step.A) step.B1 *
        fromRows P_tilde K_tilde := rfl

/-- Transformed closed-loop performance product `[\tilde{g}_k^{1K}, \widetilde{C}_k^{1K}] =
[g_k^1, C_k^1, D_k^{11}] [\widetilde{P}_k; \widetilde{K}_k]`. -/
def tildeClPerfMat (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : Matrix (Fin p) (Unit ⊕ Fin n) ℝ :=
  fromCols (fromCols (Matrix.replicateCol Unit step.g1) step.C1) step.D11 * fromRows P_tilde K_tilde

theorem tildeClPerfMat_def (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    tildeClPerfMat step P_tilde K_tilde =
      fromCols (fromCols (Matrix.replicateCol Unit step.g1) step.C1) step.D11 *
        fromRows P_tilde K_tilde := rfl

/-- Transformed closed-loop constraint product `[\tilde{g}_{ki}^{2K}, \widetilde{C}_{ki}^{2K}] =
[g_{ki}^2, C_{ki}^2, D_{ki}^{21}] [\widetilde{P}_k; \widetilde{K}_k]`. -/
def tildeClConstrMat (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (i : Fin s) : Matrix (Fin r) (Unit ⊕ Fin n) ℝ :=
  fromCols (fromCols (Matrix.replicateCol Unit (step.g2 i)) (step.C2 i)) (step.D21 i) *
    fromRows P_tilde K_tilde

theorem tildeClConstrMat_def (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (i : Fin s) :
    tildeClConstrMat step P_tilde K_tilde i =
      fromCols (fromCols (Matrix.replicateCol Unit (step.g2 i)) (step.C2 i)) (step.D21 i) *
        fromRows P_tilde K_tilde := rfl

private lemma augPolicyMat_mul_P_tilde
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) :
    augPolicyMat K * P_tilde = fromRows P_tilde (K * P_tilde) := by
  ext (z | j) k
  · simp [augPolicyMat, Matrix.mul_apply, Matrix.one_apply]
  · simp [augPolicyMat, Matrix.mul_apply, Fintype.sum_sum_type]

lemma clStateMat_mul_P_tilde (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) :
    clStateMat step K * P_tilde = tildeClStateMat step P_tilde (K * P_tilde) := by
  rw [clStateMat, Matrix.mul_assoc, augPolicyMat_mul_P_tilde, tildeClStateMat]

lemma liftClStateMat_mul_P_tilde (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) :
    liftClStateMat step K * P_tilde =
      fromRows (P_tilde.submatrix Sum.inl id) (tildeClStateMat step P_tilde (K * P_tilde)) := by
  rw [← clStateMat_mul_P_tilde]
  ext (u | i) j
  · simp [liftClStateMat, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftClStateMat, Matrix.mul_apply]

lemma clPerfMat_mul_P_tilde (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) :
    clPerfMat step K * P_tilde = tildeClPerfMat step P_tilde (K * P_tilde) := by
  rw [clPerfMat, Matrix.mul_assoc, augPolicyMat_mul_P_tilde, tildeClPerfMat]

lemma clConstrMat_mul_P_tilde (step : NominalStepData n m p r s)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (i : Fin s) :
    clConstrMat step K i * P_tilde = tildeClConstrMat step P_tilde (K * P_tilde) i := by
  rw [clConstrMat, Matrix.mul_assoc, augPolicyMat_mul_P_tilde, tildeClConstrMat]

/-- Top-right off-diagonal block of `\eqref{eq:linearCostInequality}` stacking
`[\tilde{p}_k^{11}, \tilde{p}_k^{12}]`, `[\tilde{f}_k^K, \widetilde{A}_k^K]`, and
`[\tilde{g}_k^{1K}, \widetilde{C}_k^{1K}]`. -/
def linearCostOffDiag (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ Fin p) (Unit ⊕ Fin n) ℝ :=
  fromRows
    (fromRows (P_tilde.submatrix Sum.inl id) (tildeClStateMat step P_tilde K_tilde))
    (tildeClPerfMat step P_tilde K_tilde)

theorem linearCostOffDiag_def (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    linearCostOffDiag step P_tilde K_tilde =
      fromRows
        (fromRows (P_tilde.submatrix Sum.inl id) (tildeClStateMat step P_tilde K_tilde))
        (tildeClPerfMat step P_tilde K_tilde) := rfl

/-- Symmetric LMI block matrix `\eqref{eq:linearCostInequality}` of Theorem 2. -/
def linearCostMatrix (step : NominalStepData n m p r s)
    (P_tilde P_next_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix (((Unit ⊕ Fin n) ⊕ Fin p) ⊕ (Unit ⊕ Fin n))
      (((Unit ⊕ Fin n) ⊕ Fin p) ⊕ (Unit ⊕ Fin n)) ℝ :=
  fromBlocks
    (fromBlocks P_next_tilde 0 0 (1 : Matrix (Fin p) (Fin p) ℝ))
    (linearCostOffDiag step P_tilde K_tilde)
    (linearCostOffDiag step P_tilde K_tilde)ᵀ
    P_tilde

theorem linearCostMatrix_def (step : NominalStepData n m p r s)
    (P_tilde P_next_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    linearCostMatrix step P_tilde P_next_tilde K_tilde =
      fromBlocks
        (fromBlocks P_next_tilde 0 0 (1 : Matrix (Fin p) (Fin p) ℝ))
        (linearCostOffDiag step P_tilde K_tilde)
        (linearCostOffDiag step P_tilde K_tilde)ᵀ
        P_tilde := rfl

/-- Symmetric LMI block matrix `\eqref{eq:linearInitialInequality}` of Theorem 2. -/
noncomputable def linearInitialMatrix (x₀ : Fin n → ℝ)
    (P0_tilde Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (ν_tilde : ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ (Unit ⊕ Fin n)) ((Unit ⊕ Fin n) ⊕ (Unit ⊕ Fin n)) ℝ :=
  fromBlocks P0_tilde (ν_tilde • sqrtSigmaZero x₀) (ν_tilde • (sqrtSigmaZero x₀)ᵀ) Z

theorem linearInitialMatrix_def (x₀ : Fin n → ℝ)
    (P0_tilde Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (ν_tilde : ℝ) :
    linearInitialMatrix x₀ P0_tilde Z ν_tilde =
      fromBlocks P0_tilde (ν_tilde • sqrtSigmaZero x₀) (ν_tilde • (sqrtSigmaZero x₀)ᵀ) Z := rfl

/-- Symmetric LMI block matrix `\eqref{eq:constraintInequality2}` of Theorem 2. -/
def linearConstraintMatrix (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (ν_tilde : ℝ) (i : Fin s) :
    Matrix ((Unit ⊕ Fin n) ⊕ Fin r) ((Unit ⊕ Fin n) ⊕ Fin r) ℝ :=
  fromBlocks
    P_tilde
    (tildeClConstrMat step P_tilde K_tilde i)ᵀ
    (tildeClConstrMat step P_tilde K_tilde i)
    (ν_tilde • (1 : Matrix (Fin r) (Fin r) ℝ))

theorem linearConstraintMatrix_def (step : NominalStepData n m p r s)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (ν_tilde : ℝ) (i : Fin s) :
    linearConstraintMatrix step P_tilde K_tilde ν_tilde i =
      fromBlocks
        P_tilde
        (tildeClConstrMat step P_tilde K_tilde i)ᵀ
        (tildeClConstrMat step P_tilde K_tilde i)
        (ν_tilde • (1 : Matrix (Fin r) (Fin r) ℝ)) := rfl

/-- **Theorem 2 (`thm:PeakGainControllerSynthesis`)**:
Under the variable change `\widetilde{P}_k = P_k^{-1}`, `\widetilde{K}_k = K_k \widetilde{P}_k`,
`\tilde{\nu} = \nu^{-1}`, and slack variable `Z`:
1. `bellmanLMI` is equivalent to `0 ≤ linearCostMatrix` (`\eqref{eq:linearCostInequality}`).
2. `initialLMI` is equivalent to
   `∃ Z, 0 ≤ linearInitialMatrix x₀ \widetilde{P}_0 Z \tilde{\nu} ∧ Z.trace ≤ \tilde{\nu}`
   (`\eqref{eq:linearInitialInequality}`).
3. `terminalLMI` is equivalent to `\widetilde{P}_N ≤ P_f^{-1}`
   (`\eqref{eq:linearTerminalInequality}`).
4. `constraintLMI` is equivalent to `∀ i, 0 ≤ linearConstraintMatrix ... \tilde{\nu} i`
   (`\eqref{eq:constraintInequality2}`). -/
theorem thm_peak_gain_controller_synthesis (step : NominalStepData n m p r s)
    {P_tilde P_next_tilde PN_tilde Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    (hP_tilde : P_tilde.PosDef) (hPnext_tilde : P_next_tilde.PosDef)
    (hPN_tilde : PN_tilde.PosDef) (hPf : Pf.PosDef)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    {ν_tilde : ℝ} (hν_tilde : 0 < ν_tilde) (x₀ : Fin n → ℝ) :
    let P := P_tilde⁻¹
    let P_next := P_next_tilde⁻¹
    let PN := PN_tilde⁻¹
    let K := K_tilde * P
    let ν := ν_tilde⁻¹
    (bellmanLMI step P P_next K ↔
      0 ≤ linearCostMatrix step P_tilde P_next_tilde K_tilde) ∧
    (initialLMI P x₀ ν ↔
      ∃ Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ,
        0 ≤ linearInitialMatrix x₀ P_tilde Z ν_tilde ∧ Z.trace ≤ ν_tilde) ∧
    (terminalLMI PN Pf ↔ PN_tilde ≤ Pf⁻¹) ∧
    (constraintLMI step P K ν ↔
      ∀ i : Fin s, 0 ≤ linearConstraintMatrix step P_tilde K_tilde ν_tilde i) := by
  intro P P_next PN K ν
  have hP_tilde_symm : P_tildeᵀ = P_tilde := by simpa using hP_tilde.1.eq
  have hPnext_tilde_symm : P_next_tildeᵀ = P_next_tilde := by simpa using hPnext_tilde.1.eq
  have hP_tilde_det : IsUnit P_tilde.det :=
    (Matrix.isUnit_iff_isUnit_det P_tilde).mp hP_tilde.isUnit
  have hKP : K * P_tilde = K_tilde := by
    rw [show K = K_tilde * P_tilde⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hP_tilde_det, Matrix.mul_one]
  have hPP : P_tilde * P * P_tilde = P_tilde := by
    rw [show P = P_tilde⁻¹ from rfl, Matrix.mul_nonsing_inv _ hP_tilde_det, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Bellman LMI ↔ linearCostMatrix ≥ 0 via Schur complement + congruence
    let D : Matrix ((Unit ⊕ Fin n) ⊕ Fin p) ((Unit ⊕ Fin n) ⊕ Fin p) ℝ :=
      fromBlocks P_next_tilde 0 0 (1 : Matrix (Fin p) (Fin p) ℝ)
    have hD_symm : D.IsSymm := by
      simp [D, IsSymm, Matrix.fromBlocks_transpose, hPnext_tilde_symm]
    have hD_posDef : D.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by simpa using hD_symm, fun v hv0 ↦ ?_⟩
      let v1 : Unit ⊕ Fin n → ℝ := fun i ↦ v (Sum.inl i)
      let v2 : Fin p → ℝ := fun j ↦ v (Sum.inr j)
      have h1 : 0 ≤ star v1 ⬝ᵥ (P_next_tilde *ᵥ v1) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPnext_tilde.posSemidef).2 v1
      have h2 : 0 ≤ v2 ⬝ᵥ v2 := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
      have hsplit : star v ⬝ᵥ (D *ᵥ v) = star v1 ⬝ᵥ (P_next_tilde *ᵥ v1) + v2 ⬝ᵥ v2 := by
        simp [D, v1, v2, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [hsplit]
      by_cases hv1 : v1 = 0
      · have hv2 : v2 ≠ 0 := by
          intro hv2
          apply hv0
          ext (i | j)
          · exact congrFun hv1 i
          · exact congrFun hv2 j
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hv2
        have h2_pos : 0 < v2 ⬝ᵥ v2 :=
          Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
        linarith
      · have h1_pos : 0 < star v1 ⬝ᵥ (P_next_tilde *ᵥ v1) :=
          (Matrix.posDef_iff_dotProduct_mulVec.mp hPnext_tilde).2 hv1
        linarith
    let _ : Invertible D := hD_posDef.isUnit.invertible
    have hD_inv : D⁻¹ = fromBlocks P_next 0 0 (1 : Matrix (Fin p) (Fin p) ℝ) := by
      apply Matrix.inv_eq_right_inv
      have hPnext_det : IsUnit P_next_tilde.det :=
        (Matrix.isUnit_iff_isUnit_det P_next_tilde).mp hPnext_tilde.isUnit
      simp [D, P_next, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hPnext_det,
        Matrix.fromBlocks_one]
    have hB_conj : (linearCostOffDiag step P_tilde K_tilde)ᴴ =
        (linearCostOffDiag step P_tilde K_tilde)ᵀ :=
      Matrix.conjTranspose_eq_transpose_of_trivial _
    have hschur : (0 ≤ linearCostMatrix step P_tilde P_next_tilde K_tilde) ↔
        (P_tilde - (linearCostOffDiag step P_tilde K_tilde)ᵀ * D⁻¹ *
          linearCostOffDiag step P_tilde K_tilde).PosSemidef := by
      rw [Matrix.le_iff, sub_zero, linearCostMatrix, ← hB_conj]
      exact Matrix.PosDef.fromBlocks₁₁ (linearCostOffDiag step P_tilde K_tilde) P_tilde hD_posDef
    have hschur_id :
        P_tilde - (linearCostOffDiag step P_tilde K_tilde)ᵀ * D⁻¹ *
          linearCostOffDiag step P_tilde K_tilde =
        P_tildeᵀ * (P - ((liftClStateMat step K)ᵀ * P_next * liftClStateMat step K +
          (clPerfMat step K)ᵀ * clPerfMat step K)) * P_tilde := by
      have hL : liftClStateMat step K * P_tilde =
          fromRows (P_tilde.submatrix Sum.inl id) (tildeClStateMat step P_tilde K_tilde) := by
        rw [liftClStateMat_mul_P_tilde, hKP]
      have hC : clPerfMat step K * P_tilde = tildeClPerfMat step P_tilde K_tilde := by
        rw [clPerfMat_mul_P_tilde, hKP]
      have hblock_mul :
          (linearCostOffDiag step P_tilde K_tilde)ᵀ * D⁻¹ *
            linearCostOffDiag step P_tilde K_tilde =
          (fromRows (P_tilde.submatrix Sum.inl id) (tildeClStateMat step P_tilde K_tilde))ᵀ *
              P_next *
              fromRows (P_tilde.submatrix Sum.inl id) (tildeClStateMat step P_tilde K_tilde) +
            (tildeClPerfMat step P_tilde K_tilde)ᵀ * tildeClPerfMat step P_tilde K_tilde := by
        rw [hD_inv]
        ext i j
        simp only [linearCostOffDiag, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.transpose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.add_apply,
          mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hquad :
          (linearCostOffDiag step P_tilde K_tilde)ᵀ * D⁻¹ *
            linearCostOffDiag step P_tilde K_tilde =
          P_tildeᵀ * ((liftClStateMat step K)ᵀ * P_next * liftClStateMat step K +
            (clPerfMat step K)ᵀ * clPerfMat step K) * P_tilde := by
        rw [hblock_mul, ← hL, ← hC, Matrix.transpose_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [hquad, Matrix.mul_sub, Matrix.sub_mul, hP_tilde_symm, hPP]
    rw [hschur, hschur_id, IsUnit.posSemidef_transpose_mul_self_iff hP_tilde.isUnit,
      bellmanLMI, Matrix.le_iff, zero_sub, neg_sub]
  · -- Part 2: Initial inequality ↔ ∃ Z, linearInitialMatrix ≥ 0 ∧ trace Z ≤ ν_tilde
    let _ : Invertible P_tilde := hP_tilde.isUnit.invertible
    have hB_conj : (ν_tilde • sqrtSigmaZero x₀)ᴴ = ν_tilde • (sqrtSigmaZero x₀)ᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    have hinit_schur : ∀ Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ,
        (0 ≤ linearInitialMatrix x₀ P_tilde Z ν_tilde) ↔
          (Z - (ν_tilde ^ 2) • (sqrtSigmaZero x₀ * P * sqrtSigmaZero x₀)).PosSemidef := by
      intro Z
      rw [Matrix.le_iff, sub_zero, linearInitialMatrix, ← hB_conj,
        Matrix.PosDef.fromBlocks₁₁ (ν_tilde • sqrtSigmaZero x₀) Z hP_tilde]
      have halg : (ν_tilde • sqrtSigmaZero x₀)ᴴ * P_tilde⁻¹ * (ν_tilde • sqrtSigmaZero x₀) =
          (ν_tilde ^ 2) • (sqrtSigmaZero x₀ * P * sqrtSigmaZero x₀) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
          (sqrtSigmaZero_isSymm x₀).eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, sq]
      rw [halg]
    have htrace_sqrt :
        (sqrtSigmaZero x₀ * P * sqrtSigmaZero x₀).trace = (P * sigmaZero x₀).trace := by
      rw [Matrix.trace_mul_cycle, sqrtSigmaZero_mul_self, Matrix.trace_mul_comm]
    refine ⟨fun hinit ↦ ?_, fun ⟨Z, hZ_psd, hZ_tr⟩ ↦ ?_⟩
    · refine ⟨(ν_tilde ^ 2) • (sqrtSigmaZero x₀ * P * sqrtSigmaZero x₀), ?_, ?_⟩
      · rw [hinit_schur, sub_self]
        exact Matrix.PosSemidef.zero
      · rw [Matrix.trace_smul, smul_eq_mul, htrace_sqrt]
        have h1 : ν_tilde ^ 2 * (P * sigmaZero x₀).trace ≤ ν_tilde ^ 2 * ν :=
          mul_le_mul_of_nonneg_left hinit (sq_nonneg _)
        have h2 : ν_tilde ^ 2 * ν = ν_tilde := by
          dsimp [ν]
          field_simp [hν_tilde.ne']
        linarith
    · rw [hinit_schur] at hZ_psd
      have htr_nonneg : 0 ≤ (Z - (ν_tilde ^ 2) • (sqrtSigmaZero x₀ * P * sqrtSigmaZero x₀)).trace :=
        hZ_psd.trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrace_sqrt, sub_nonneg] at htr_nonneg
      have h1 : ν_tilde ^ 2 * (P * sigmaZero x₀).trace ≤ ν_tilde := le_trans htr_nonneg hZ_tr
      have h2 : (P * sigmaZero x₀).trace = ν ^ 2 * (ν_tilde ^ 2 * (P * sigmaZero x₀).trace) := by
        dsimp [ν]
        field_simp [hν_tilde.ne']
      have h3 : ν ^ 2 * (ν_tilde ^ 2 * (P * sigmaZero x₀).trace) ≤ ν ^ 2 * ν_tilde :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have h4 : ν ^ 2 * ν_tilde = ν := by
        dsimp [ν]
        field_simp [hν_tilde.ne']
      unfold initialLMI
      linarith
  · -- Part 3: Terminal inequality Pf ≤ PN ↔ PN_tilde ≤ Pf⁻¹
    have hPN_det : IsUnit PN_tilde.det :=
      (Matrix.isUnit_iff_isUnit_det PN_tilde).mp hPN_tilde.isUnit
    have hPN_eq : PN_tilde = PN⁻¹ :=
      (Matrix.nonsing_inv_nonsing_inv PN_tilde hPN_det).symm
    rw [terminalLMI, hPN_eq]
    exact (posDef_inv_le_inv_iff hPN_tilde.inv hPf).symm
  · -- Part 4: Constraint LMI ↔ linearConstraintMatrix ≥ 0
    refine forall_congr' fun i ↦ ?_
    let R : Matrix (Fin r) (Fin r) ℝ := ν_tilde • (1 : Matrix (Fin r) (Fin r) ℝ)
    have hR_posDef : R.PosDef := Matrix.PosDef.one.smul hν_tilde
    let _ : Invertible R := hR_posDef.isUnit.invertible
    have hR_inv : R⁻¹ = ν • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext a b
      simp [R, ν, Matrix.mul_apply, Matrix.one_apply, mul_inv_cancel₀ hν_tilde.ne']
    have hCTH : (tildeClConstrMat step P_tilde K_tilde i)ᵀᴴ =
        tildeClConstrMat step P_tilde K_tilde i := by
      ext a b
      rfl
    have hschur : (0 ≤ linearConstraintMatrix step P_tilde K_tilde ν_tilde i) ↔
        (P_tilde - ν • ((tildeClConstrMat step P_tilde K_tilde i)ᵀ *
          tildeClConstrMat step P_tilde K_tilde i)).PosSemidef := by
      rw [Matrix.le_iff, sub_zero, linearConstraintMatrix]
      have hb :=
        Matrix.PosDef.fromBlocks₂₂ P_tilde (tildeClConstrMat step P_tilde K_tilde i)ᵀ hR_posDef
      rw [hCTH, hR_inv] at hb
      simpa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using hb
    have hC_rel : tildeClConstrMat step P_tilde K_tilde i = clConstrMat step K i * P_tilde := by
      rw [clConstrMat_mul_P_tilde, hKP]
    have hquad :
        P_tilde - ν • ((tildeClConstrMat step P_tilde K_tilde i)ᵀ *
          tildeClConstrMat step P_tilde K_tilde i) =
        P_tildeᵀ * (P - ν • ((clConstrMat step K i)ᵀ * clConstrMat step K i)) * P_tilde := by
      rw [hC_rel, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_tilde_symm, hPP]
    rw [hschur, hquad, IsUnit.posSemidef_transpose_mul_self_iff hP_tilde.isUnit,
      Matrix.le_iff]

end Theorem2

end Papers.arxiv_2310_11404
