module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Yulong Gao, Siyi Wang, Michael
   M. Zavlanos, Alessandro Abate, Karl H. Johansson, "Policy Evaluation in Distributional LQR",
   arXiv:2303.13657, https://arxiv.org/abs/2303.13657. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Problem Statement and Return Functionals for Distributional LQR

This module formalizes Section 2 (*Problem Statement*) and the core definitions of Section 3
(*Main Results*) of Z. Wang, Y. Gao, S. Wang, M. M. Zavlanos, A. Abate, and K. H. Johansson,
*Policy Evaluation in Distributional LQR* (`arXiv:2303.13657v1`):

1. **Discrete-time linear dynamical system and closed-loop trajectories** (`2_Proble.tex` Eq. (1)):
   - Open-loop state recursion $x_{t+1} = A x_t + B u_t + v_t$ (`lqrStateTrajectory`) and static
     linear feedback $u_t = K x_t$ (`closedLoopMatrix`, `closedLoopTrajectory`), with the explicit
     convolution formula $x_t = A_K^t x_0 + \sum_{\tau=0}^{t-1} A_K^{t-1-\tau} v_\tau$
     (`closedLoopTrajectory_eq_add_sum`).
2. **Quadratic stage cost, discounted Lyapunov equation, and discounted Riccati equation**
   (`2_Proble.tex` Eqs. (2)–(3) and Section 2.1):
   - Stage cost $c(x, u) = x^\top Q x + u^\top R u$ (`stageCost`) and closed-loop cost matrix
     $Q_K = Q + K^\top R K$ (`closedLoopCostMatrix`, `closedLoopStageCost`).
   - Discounted Lyapunov equation $P = Q_K + \gamma A_K^\top P A_K$ (`IsDiscountedLyapunovSol`),
     discounted Riccati equation
     $P = \gamma A^\top P A - \gamma^2 A^\top P B (R + \gamma B^\top P B)^{-1} B^\top P A + Q$
     (`discountedRiccatiRHS`), and optimal feedback gain
     $K^\star = -\gamma (R + \gamma B^\top P B)^{-1} B^\top P A$ (`discountedOptimalGain`), together
     with the discounted Joseph completion-of-squares identity
     (`discountedLyapunov_optimalGain_eq_discountedRiccatiRHS`).
3. **Exact and finite-parameter distributional LQR returns** (`2_Proble.tex` Eqs. (4)–(5),
   `3_Main.tex` Eqs. (6)–(8)):
   - Pathwise and random return functionals $G^K(x)$ (`returnExactPath`, `returnExact`),
     $N$-parameter truncated return $G^K_N(x)$ (`returnApproxPath`, `returnApprox`), and tail
     residual $Y_N = G^K(x) - G^K_N(x)$ (`returnTailPath`, `returnTail`).
   - Finite-horizon Lyapunov telescoping identity
     $\sum_{t=0}^{N-1} \gamma^t x_t^\top Q_K x_t + \gamma^N x_N^\top P x_N = G^K_N(x)$
     (`sum_closedLoopStageCost_add_terminal_eq_returnApproxPath`).
   - Quadratic expected value function
     $V^K(x) = x^\top P x + \frac{\gamma}{1-\gamma}\mathrm{Tr}(P\Sigma)$
     (`quadraticValueFunction`) satisfying the Bellman expectation equation (`2_Proble.tex`
     `\eqref{eq:Bellman expectation}`, `quadraticValueFunction_bellman_expectation`).

## Main declarations

- `Papers.arxiv_2303_13657.closedLoopMatrix`, `Papers.arxiv_2303_13657.closedLoopCostMatrix`,
  `Papers.arxiv_2303_13657.lqrStateTrajectory`, `Papers.arxiv_2303_13657.closedLoopTrajectory`,
  `Papers.arxiv_2303_13657.closedLoopTrajectory_eq_add_sum`.
- `Papers.arxiv_2303_13657.stageCost`, `Papers.arxiv_2303_13657.closedLoopStageCost`,
  `Papers.arxiv_2303_13657.IsDiscountedLyapunovSol`,
  `Papers.arxiv_2303_13657.discountedControlHessian`,
  `Papers.arxiv_2303_13657.discountedOptimalGain`,
  `Papers.arxiv_2303_13657.discountedRiccatiRHS`,
  `Papers.arxiv_2303_13657.discountedLyapunov_optimalGain_eq_discountedRiccatiRHS`.
- `Papers.arxiv_2303_13657.quadNoiseTerm`, `Papers.arxiv_2303_13657.linearStateTerm`,
  `Papers.arxiv_2303_13657.crossNoiseInnerSum`, `Papers.arxiv_2303_13657.crossNoiseTerm`,
  `Papers.arxiv_2303_13657.returnApproxPath`, `Papers.arxiv_2303_13657.returnExactPath`,
  `Papers.arxiv_2303_13657.returnTailPath`, `Papers.arxiv_2303_13657.returnApprox`,
  `Papers.arxiv_2303_13657.returnExact`, `Papers.arxiv_2303_13657.returnTail`.
- `Papers.arxiv_2303_13657.sum_closedLoopStageCost_add_terminal_eq_returnApproxPath`,
  `Papers.arxiv_2303_13657.quadraticValueFunction`,
  `Papers.arxiv_2303_13657.quadraticValueFunction_bellman_expectation`.

## Source correspondence

- `2_Proble.tex`, lines 3–34 (Eqs. (1)–(3)) and lines 49–77 (Eqs. (4)–(5)).
- `3_Main.tex`, lines 3–22 (Eqs. (6)–(7)) and lines 84–90 (Eq. (9)).

## Formalization notes

In `2_Proble.tex` line 33, the prose writes $K^* = -\gamma (R + \gamma B^\top P B)^{-1} P A$,
omitting the factor $B^\top$ needed for matrix dimension compatibility $p \times n$ when $p \ne n$;
`discountedOptimalGain` uses the standard conformable formula
$K^\star = -\gamma (R + \gamma B^\top P B)^{-1} B^\top P A$ matching the Riccati term
$-\gamma^2 A^\top P B (R + \gamma B^\top P B)^{-1} B^\top P A$ in the same sentence (see
`README.md#formalization-notes` Section 2 and `literalOptimalGain_2_Proble_ne_discountedOptimalGain`
in `Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2303_13657

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

/-! ### 1. Closed-Loop System Matrices, Stage Costs, and State Trajectories -/

section DynamicsAndCosts

variable {n p : Type*}

/-- Closed-loop system transition matrix $A_K = A + B K \in \mathbb{R}^{n \times n}$ under static
linear feedback $u_t = K x_t$ (`3_Main.tex` line 12). -/
def closedLoopMatrix [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) : Matrix n n ℝ :=
  A + B * K

/-- Definitional formula for `closedLoopMatrix`. -/
theorem closedLoopMatrix_def [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) :
    closedLoopMatrix A B K = A + B * K := by rfl

@[simp, grind =]
lemma closedLoopMatrix_apply [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (i j : n) :
    closedLoopMatrix A B K i j = (A + B * K) i j := by rfl

/-- Closed-loop state transition $A_K x = A x + B (K x)$. -/
theorem closedLoopMatrix_mulVec [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (x : n → ℝ) :
    closedLoopMatrix A B K *ᵥ x = A *ᵥ x + B *ᵥ (K *ᵥ x) := by
  rw [closedLoopMatrix_def, add_mulVec, mulVec_mulVec]

/-- Closed-loop quadratic cost matrix $Q_K = Q + K^\top R K \in \mathbb{R}^{n \times n}$
(`3_Main.tex` line 12). -/
def closedLoopCostMatrix [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) : Matrix n n ℝ :=
  Q + Kᵀ * R * K

/-- Definitional formula for `closedLoopCostMatrix`. -/
theorem closedLoopCostMatrix_def [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) :
    closedLoopCostMatrix Q R K = Q + Kᵀ * R * K := by rfl

@[simp, grind =]
lemma closedLoopCostMatrix_apply [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) (i j : n) :
    closedLoopCostMatrix Q R K i j = (Q + Kᵀ * R * K) i j := by rfl

/-- Symmetry of $Q_K = Q + K^\top R K$ when $Q$ and $R$ are symmetric. -/
theorem isSymm_closedLoopCostMatrix [Fintype p] {Q : Matrix n n ℝ} {R : Matrix p p ℝ}
    (K : Matrix p n ℝ) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (closedLoopCostMatrix Q R K).IsSymm := by
  rw [closedLoopCostMatrix_def]
  refine hQ.add ?_
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hR.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of $Q_K = Q + K^\top R K$ when $Q \ge 0$ and $R \ge 0$. -/
theorem posSemidef_closedLoopCostMatrix [Finite n] [Fintype p] {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} (K : Matrix p n ℝ) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (closedLoopCostMatrix Q R K).PosSemidef := by
  rw [closedLoopCostMatrix_def]
  refine hQ.add ?_
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hR.conjTranspose_mul_mul_same K

/-- Strict positive definiteness of $Q_K = Q + K^\top R K$ when $Q > 0$ and $R \ge 0$. -/
theorem posDef_closedLoopCostMatrix [Finite n] [Fintype p] {Q : Matrix n n ℝ}
    {R : Matrix p p ℝ} (K : Matrix p n ℝ) (hQ : Q.PosDef) (hR : R.PosSemidef) :
    (closedLoopCostMatrix Q R K).PosDef := by
  rw [closedLoopCostMatrix_def]
  refine hQ.add_posSemidef ?_
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hR.conjTranspose_mul_mul_same K

/-- Open-loop LQR stage cost $c(x, u) = x^\top Q x + u^\top R u$ (`2_Proble.tex` Eq. (2)). -/
def stageCost [Fintype n] [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (x : n → ℝ) (u : p → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)

/-- Definitional formula for `stageCost`. -/
theorem stageCost_def [Fintype n] [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (x : n → ℝ) (u : p → ℝ) :
    stageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := by rfl

/-- Closed-loop stage cost $x^\top Q_K x = x^\top (Q + K^\top R K) x$ under $u = K x$. -/
def closedLoopStageCost [Fintype n] [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (closedLoopCostMatrix Q R K *ᵥ x)

/-- Definitional formula for `closedLoopStageCost`. -/
theorem closedLoopStageCost_def [Fintype n] [Fintype p] (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) (x : n → ℝ) :
    closedLoopStageCost Q R K x = x ⬝ᵥ (closedLoopCostMatrix Q R K *ᵥ x) := by rfl

/-- Evaluating the open-loop stage cost under the static linear policy $u = K x$ yields the
closed-loop quadratic form $x^\top Q_K x$. -/
theorem stageCost_linear_eq_closedLoopStageCost [Fintype n] [Fintype p] (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) (K : Matrix p n ℝ) (x : n → ℝ) :
    stageCost Q R x (K *ᵥ x) = closedLoopStageCost Q R K x := by
  rw [stageCost_def, closedLoopStageCost_def, closedLoopCostMatrix_def, add_mulVec, dotProduct_add]
  congr 1
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Kᵀ (R *ᵥ (K *ᵥ x)), vecMul_transpose]

/-- Open-loop discrete-time state trajectory $x_{t+1} = A x_t + B u_t + v_t$ from $x_0$
(`2_Proble.tex` Eq. (1)). -/
def lqrStateTrajectory [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (u : ℕ → p → ℝ) (v : ℕ → n → ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ lqrStateTrajectory A B u v x₀ t + B *ᵥ u t + v t

@[simp, grind =]
lemma lqrStateTrajectory_zero [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (u : ℕ → p → ℝ) (v : ℕ → n → ℝ) (x₀ : n → ℝ) :
    lqrStateTrajectory A B u v x₀ 0 = x₀ := by rfl

@[simp, grind =]
lemma lqrStateTrajectory_succ [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (u : ℕ → p → ℝ) (v : ℕ → n → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    lqrStateTrajectory A B u v x₀ (t + 1) =
      A *ᵥ lqrStateTrajectory A B u v x₀ t + B *ᵥ u t + v t := by rfl

/-- Closed-loop discrete-time state trajectory $x_{t+1} = A_K x_t + v_t$ from $x_0$. -/
def closedLoopTrajectory [Fintype n] (A_K : Matrix n n ℝ) (v : ℕ → n → ℝ) (x₀ : n → ℝ) :
    ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => A_K *ᵥ closedLoopTrajectory A_K v x₀ t + v t

@[simp, grind =]
lemma closedLoopTrajectory_zero [Fintype n] (A_K : Matrix n n ℝ) (v : ℕ → n → ℝ)
    (x₀ : n → ℝ) :
    closedLoopTrajectory A_K v x₀ 0 = x₀ := by rfl

@[simp, grind =]
lemma closedLoopTrajectory_succ [Fintype n] (A_K : Matrix n n ℝ) (v : ℕ → n → ℝ) (x₀ : n → ℝ)
    (t : ℕ) :
    closedLoopTrajectory A_K v x₀ (t + 1) =
      A_K *ᵥ closedLoopTrajectory A_K v x₀ t + v t := by rfl

/-- Under a static linear feedback gain $K$, the open-loop trajectory with $u_t = K x_t$ coincides
with `closedLoopTrajectory (closedLoopMatrix A B K) v x₀`. -/
theorem closedLoopTrajectory_eq_lqrStateTrajectory [Fintype n] [Fintype p] (A : Matrix n n ℝ)
    (B : Matrix n p ℝ) (K : Matrix p n ℝ) (v : ℕ → n → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    closedLoopTrajectory (closedLoopMatrix A B K) v x₀ t =
      lqrStateTrajectory A B (fun k ↦ K *ᵥ closedLoopTrajectory (closedLoopMatrix A B K) v x₀ k)
        v x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [closedLoopTrajectory_succ, lqrStateTrajectory_succ, ← ih, closedLoopMatrix_mulVec]

/-- One-step shift identity for `closedLoopTrajectory`: the trajectory at time $t + 1$ from $x_0$
driven by $v$ equals the trajectory at time $t$ from $x_1 = A_K x_0 + v_0$ driven by the shifted
disturbance sequence $k \mapsto v_{k+1}$. -/
theorem closedLoopTrajectory_succ_eq_shift [Fintype n] (A_K : Matrix n n ℝ) (v : ℕ → n → ℝ)
    (x₀ : n → ℝ) (t : ℕ) :
    closedLoopTrajectory A_K v x₀ (t + 1) =
      closedLoopTrajectory A_K (fun k ↦ v (k + 1)) (A_K *ᵥ x₀ + v 0) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [closedLoopTrajectory_succ, ih, closedLoopTrajectory_succ]

/-- Explicit variation-of-constants convolution formula for the closed-loop state trajectory:
$x_t = A_K^t x_0 + \sum_{\tau=0}^{t-1} A_K^{t-1-\tau} v_\tau$. -/
theorem closedLoopTrajectory_eq_add_sum [Fintype n] [DecidableEq n] (A_K : Matrix n n ℝ)
    (v : ℕ → n → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    closedLoopTrajectory A_K v x₀ t =
      (A_K ^ t) *ᵥ x₀ + ∑ τ ∈ Finset.range t, (A_K ^ (t - 1 - τ)) *ᵥ v τ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [closedLoopTrajectory_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec]
    have hsum : A_K *ᵥ (∑ τ ∈ Finset.range t, (A_K ^ (t - 1 - τ)) *ᵥ v τ) =
        ∑ τ ∈ Finset.range t, (A_K ^ (t - τ)) *ᵥ v τ := by
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hlt : τ < t := Finset.mem_range.mp hτ
      have hexp : t - 1 - τ + 1 = t - τ := by omega
      rw [mulVec_mulVec, ← pow_succ', hexp]
    rw [hsum, add_assoc]

end DynamicsAndCosts

/-! ### 2. Discounted Lyapunov and Riccati Equations -/

section LyapunovAndRiccati

variable {n p : Type*}

/-- A matrix $P \in \mathbb{R}^{n \times n}$ solves the **discounted Lyapunov equation** for stage
cost matrix $Q_K$, transition matrix $A_K$, and discount factor $\gamma$ if
$P = Q_K + \gamma A_K^\top P A_K$ (`2_Proble.tex` line 33, `3_Main.tex` line 20). -/
def IsDiscountedLyapunovSol [Fintype n] (Q_K A_K : Matrix n n ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) : Prop :=
  P = Q_K + γ • (A_Kᵀ * P * A_K)

/-- Definitional formula for `IsDiscountedLyapunovSol`. -/
theorem isDiscountedLyapunovSol_def [Fintype n] (Q_K A_K : Matrix n n ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) :
    IsDiscountedLyapunovSol Q_K A_K γ P = (P = Q_K + γ • (A_Kᵀ * P * A_K)) := by rfl

@[simp, grind =]
lemma isDiscountedLyapunovSol_iff [Fintype n] {Q_K A_K : Matrix n n ℝ} {γ : ℝ}
    {P : Matrix n n ℝ} :
    IsDiscountedLyapunovSol Q_K A_K γ P ↔ P = Q_K + γ • (A_Kᵀ * P * A_K) := by rfl

/-- Equivalence between `IsDiscountedLyapunovSol Q_K A_K γ P` and Stein's equation
`steinLinearMap (√γ • A_K) P = Q_K` when $\gamma \ge 0$. -/
theorem isDiscountedLyapunovSol_iff_steinLinearMap [Fintype n] {Q_K A_K : Matrix n n ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) {P : Matrix n n ℝ} :
    IsDiscountedLyapunovSol Q_K A_K γ P ↔ steinLinearMap (Real.sqrt γ • A_K) P = Q_K := by
  rw [isDiscountedLyapunovSol_iff, steinLinearMap_apply, transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hγ]
  exact ⟨fun h ↦ sub_eq_of_eq_add h, fun h ↦ eq_add_of_sub_eq h⟩

/-- Quadratic-form identity along a solution of the discounted Lyapunov equation:
$x^\top Q_K x = x^\top P x - \gamma (A_K x)^\top P (A_K x)$. -/
theorem IsDiscountedLyapunovSol.dotProduct_closedLoopCost_eq [Fintype n] {Q_K A_K : Matrix n n ℝ}
    {γ : ℝ} {P : Matrix n n ℝ} (hP : IsDiscountedLyapunovSol Q_K A_K γ P) (x : n → ℝ) :
    x ⬝ᵥ (Q_K *ᵥ x) = x ⬝ᵥ (P *ᵥ x) - γ * ((A_K *ᵥ x) ⬝ᵥ (P *ᵥ (A_K *ᵥ x))) := by
  have hQ : Q_K = P - γ • (A_Kᵀ * P * A_K) := eq_sub_of_add_eq hP.symm
  rw [hQ, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 2
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x A_Kᵀ (P *ᵥ (A_K *ᵥ x)), vecMul_transpose]

/-- Discounted LQR control Hessian $R + \gamma B^\top P B \in \mathbb{R}^{p \times p}$
(`2_Proble.tex` line 33). -/
def discountedControlHessian [Fintype n] (B : Matrix n p ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) : Matrix p p ℝ :=
  R + γ • (Bᵀ * P * B)

/-- Definitional formula for `discountedControlHessian`. -/
theorem discountedControlHessian_def [Fintype n] (B : Matrix n p ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) :
    discountedControlHessian B R γ P = R + γ • (Bᵀ * P * B) := by rfl

/-- When $R > 0$, $P \ge 0$, and $\gamma \ge 0$, `discountedControlHessian B R γ P` equals
`Matrix.lqrControlHessian B R (γ • P)`. -/
theorem discountedControlHessian_eq_lqrControlHessian [Fintype n] (B : Matrix n p ℝ)
    (R : Matrix p p ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    discountedControlHessian B R γ P = lqrControlHessian B R (γ • P) := by
  rw [discountedControlHessian_def, lqrControlHessian_def, Matrix.mul_smul, Matrix.smul_mul]

/-- When $R > 0$, $P \ge 0$, and $\gamma \ge 0$, `discountedControlHessian B R γ P` is strictly
positive definite. -/
theorem posDef_discountedControlHessian [Fintype n] [Finite p] (B : Matrix n p ℝ)
    {R : Matrix p p ℝ} {γ : ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) (hγ : 0 ≤ γ)
    (hP : P.PosSemidef) :
    (discountedControlHessian B R γ P).PosDef := by
  rw [discountedControlHessian_eq_lqrControlHessian]
  exact posDef_lqrControlHessian B hR (hP.smul hγ)

/-- Discounted optimal LQR feedback gain
$K^\star = -\gamma (R + \gamma B^\top P B)^{-1} B^\top P A \in \mathbb{R}^{p \times n}$
(`2_Proble.tex` line 33). -/
noncomputable def discountedOptimalGain [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) : Matrix p n ℝ :=
  (-γ) • ((discountedControlHessian B R γ P)⁻¹ * (Bᵀ * P * A))

/-- Definitional formula for `discountedOptimalGain`. -/
theorem discountedOptimalGain_def [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) :
    discountedOptimalGain A B R γ P =
      (-γ) • ((discountedControlHessian B R γ P)⁻¹ * (Bᵀ * P * A)) := by rfl

/-- Bridge to canonical `Matrix.lqrGain`:
`discountedOptimalGain A B R γ P = - Matrix.lqrGain A B R (γ • P)`. -/
theorem discountedOptimalGain_eq_neg_lqrGain [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) :
    discountedOptimalGain A B R γ P = - lqrGain A B R (γ • P) := by
  rw [discountedOptimalGain_def, lqrGain_def, ← discountedControlHessian_eq_lqrControlHessian,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, neg_smul]

/-- Right-hand side of the discounted algebraic Riccati equation
$\gamma A^\top P A - \gamma^2 A^\top P B (R + \gamma B^\top P B)^{-1} B^\top P A + Q$
(`2_Proble.tex` line 33). -/
noncomputable def discountedRiccatiRHS [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  γ • (Aᵀ * P * A) -
    (γ ^ 2) • (Aᵀ * P * B * (discountedControlHessian B R γ P)⁻¹ * (Bᵀ * P * A)) + Q

/-- Definitional formula for `discountedRiccatiRHS`. -/
theorem discountedRiccatiRHS_def [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) :
    discountedRiccatiRHS A B Q R γ P =
      γ • (Aᵀ * P * A) -
        (γ ^ 2) • (Aᵀ * P * B * (discountedControlHessian B R γ P)⁻¹ * (Bᵀ * P * A)) + Q := by rfl

/-- Bridge to canonical `Matrix.riccatiStep`:
`discountedRiccatiRHS A B Q R γ P = Matrix.riccatiStep A B Q R (γ • P)`. -/
theorem discountedRiccatiRHS_eq_riccatiStep [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) :
    discountedRiccatiRHS A B Q R γ P = riccatiStep A B Q R (γ • P) := by
  rw [discountedRiccatiRHS_def, riccatiStep_def, ← discountedControlHessian_eq_lqrControlHessian]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq, add_sub_assoc]
  rw [add_comm Q]

/-- **Discounted Joseph identity**: when $R$ and $P$ are symmetric and the discounted control
Hessian $S = R + \gamma B^\top P B$ is invertible, the discounted Lyapunov right-hand side evaluated
at the optimal feedback gain $K^\star = \mathrm{discountedOptimalGain}\ A\ B\ R\ \gamma\ P$ equals
`discountedRiccatiRHS A B Q R γ P`. -/
theorem discountedLyapunov_optimalGain_eq_discountedRiccatiRHS [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (Q : Matrix n n ℝ) {R : Matrix p p ℝ}
    (γ : ℝ) {P : Matrix n n ℝ} (hR : R.IsSymm) (hP : P.IsSymm)
    (hS : IsUnit (discountedControlHessian B R γ P)) :
    let K := discountedOptimalGain A B R γ P
    let A_K := closedLoopMatrix A B K
    closedLoopCostMatrix Q R K + γ • (A_Kᵀ * P * A_K) = discountedRiccatiRHS A B Q R γ P := by
  intro K A_K
  set S := discountedControlHessian B R γ P
  set M := Bᵀ * P * A
  have hS_symm : S.IsSymm := by
    dsimp [S]; rw [discountedControlHessian_def]
    refine hR.add ?_
    rw [IsSymm, transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hP.eq,
      Matrix.mul_assoc]
  have hSinv_symm : S⁻¹.IsSymm := hS_symm.inv
  have hM_tr : Mᵀ = Aᵀ * P * B := by
    dsimp [M]
    rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, ← Matrix.mul_assoc]
  have hK_tr : Kᵀ = (-γ) • (Mᵀ * S⁻¹) := by
    dsimp [K]
    rw [discountedOptimalGain_def, transpose_smul, transpose_mul, hSinv_symm.eq]
  have hSK : S * K = (-γ) • M := by
    dsimp [K]
    rw [discountedOptimalGain_def, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), Matrix.one_mul]
  have hquad : Kᵀ * S * K = (γ ^ 2) • (Mᵀ * S⁻¹ * M) := by
    rw [Matrix.mul_assoc, hSK, hK_tr, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc]
    congr 1; ring
  have hAK : A_Kᵀ * P * A_K =
      Aᵀ * P * A + Kᵀ * M + Mᵀ * K + Kᵀ * (Bᵀ * P * B) * K := by
    dsimp [A_K, M]
    rw [closedLoopMatrix_def, transpose_add, transpose_mul, hM_tr,
      Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply]
    abel
  have hKM : Kᵀ * M = (-γ) • (Mᵀ * S⁻¹ * M) := by
    rw [hK_tr, Matrix.smul_mul]
  have hMK : Mᵀ * K = (-γ) • (Mᵀ * S⁻¹ * M) := by
    dsimp [K]
    rw [discountedOptimalGain_def, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hcomb : closedLoopCostMatrix Q R K + γ • (A_Kᵀ * P * A_K) =
      Q + γ • (Aᵀ * P * A) + Kᵀ * S * K + γ • (Kᵀ * M) + γ • (Mᵀ * K) := by
    rw [closedLoopCostMatrix_def, hAK, smul_add, smul_add, smul_add]
    have hRBPB : Kᵀ * R * K + γ • (Kᵀ * (Bᵀ * P * B) * K) = Kᵀ * S * K := by
      dsimp [S]
      rw [discountedControlHessian_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    ext i j
    have h_ij := congrArg (fun X ↦ X i j) hRBPB
    dsimp at h_ij ⊢
    linarith
  rw [hcomb, hquad, hKM, hMK, discountedRiccatiRHS_def, ← hM_tr]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq]
  ring

end LyapunovAndRiccati

/-! ### 3. Exact and Finite-Parameter Return Functionals and Finite-Horizon Telescoping -/

section ReturnFunctionals

variable {n : Type*} [Fintype n]

private lemma dotProduct_symm_mulVec {P : Matrix n n ℝ} (hP : P.IsSymm) (u v : n → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hP.eq, dotProduct_comm]

private lemma quad_expand_symm {P : Matrix n n ℝ} (hP : P.IsSymm) (u v : n → ℝ) :
    (u + v) ⬝ᵥ (P *ᵥ (u + v)) =
      u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v) + 2 * (v ⬝ᵥ (P *ᵥ u)) := by
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_symm_mulVec hP u v]
  ring

/-- $k$-th quadratic disturbance term $\gamma^{k+1} w_k^\top P w_k$ in `3_Main.tex` Eq. (7). -/
def quadNoiseTerm (P : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (k : ℕ) : ℝ :=
  γ ^ (k + 1) * (w k ⬝ᵥ (P *ᵥ w k))

/-- Definitional formula for `quadNoiseTerm`. -/
lemma quadNoiseTerm_def (P : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    quadNoiseTerm P γ w k = γ ^ (k + 1) * (w k ⬝ᵥ (P *ᵥ w k)) := by rfl

variable [DecidableEq n]

/-- $k$-th linear state-disturbance term $\gamma^{k+1} w_k^\top P A_K^{k+1} x$ in `3_Main.tex`
Eq. (7). -/
def linearStateTerm (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (x : n → ℝ) (k : ℕ) : ℝ :=
  γ ^ (k + 1) * (w k ⬝ᵥ (P *ᵥ ((A_K ^ (k + 1)) *ᵥ x)))

/-- Definitional formula for `linearStateTerm`. -/
lemma linearStateTerm_def (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (x : n → ℝ) (k : ℕ) :
    linearStateTerm P A_K γ w x k = γ ^ (k + 1) * (w k ⬝ᵥ (P *ᵥ ((A_K ^ (k + 1)) *ᵥ x))) := by rfl

/-- Inner convolution sum $\sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau$ appearing in the cross-noise
term of `3_Main.tex` Eq. (7). -/
def crossNoiseInnerSum (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ) (k : ℕ) : n → ℝ :=
  ∑ τ ∈ Finset.range k, (A_K ^ (k - τ)) *ᵥ w τ

/-- Definitional formula for `crossNoiseInnerSum`. -/
lemma crossNoiseInnerSum_def (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    crossNoiseInnerSum A_K w k = ∑ τ ∈ Finset.range k, (A_K ^ (k - τ)) *ᵥ w τ := by rfl

@[simp, grind =]
lemma crossNoiseInnerSum_zero (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ) :
    crossNoiseInnerSum A_K w 0 = 0 := by
  simp [crossNoiseInnerSum]

/-- $k$-th cross-disturbance term
$\gamma^{k+1} w_k^\top P \sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau$ in `3_Main.tex` Eq. (7). For
$k = 0$, the inner sum is empty and `crossNoiseTerm` vanishes. -/
def crossNoiseTerm (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (k : ℕ) : ℝ :=
  γ ^ (k + 1) * (w k ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K w k))

/-- Definitional formula for `crossNoiseTerm`. -/
lemma crossNoiseTerm_def (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    crossNoiseTerm P A_K γ w k =
      γ ^ (k + 1) * (w k ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K w k)) := by rfl

@[simp, grind =]
lemma crossNoiseTerm_zero (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) :
    crossNoiseTerm P A_K γ w 0 = 0 := by
  simp [crossNoiseTerm]

/-- Deterministic pathwise $N$-parameter truncated return $G^K_N(x)$ defined in `3_Main.tex`
Eq. (9) (`\eqref{eq:approxreturn}`):
$$G^K_N(x) = x^\top P x + \sum_{k=0}^{N-1} \gamma^{k+1} w_k^\top P w_k
  + 2 \sum_{k=0}^{N-1} \gamma^{k+1} w_k^\top P A_K^{k+1} x
  + 2 \sum_{k=1}^{N-1} \gamma^{k+1} w_k^\top P \sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau.$$
Since the $k = 0$ cross term is identically $0$, the third sum over `Finset.range N` coincides with
the sum over $k \in \{1, \dots, N-1\}$. -/
def returnApproxPath (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → n → ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x) +
    (∑ k ∈ Finset.range N, quadNoiseTerm P γ w k) +
    2 * (∑ k ∈ Finset.range N, linearStateTerm P A_K γ w x k) +
    2 * (∑ k ∈ Finset.range N, crossNoiseTerm P A_K γ w k)

/-- Definitional formula for `returnApproxPath`. -/
theorem returnApproxPath_def (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → n → ℝ)
    (x : n → ℝ) :
    returnApproxPath P A_K γ N w x =
      x ⬝ᵥ (P *ᵥ x) +
        (∑ k ∈ Finset.range N, quadNoiseTerm P γ w k) +
        2 * (∑ k ∈ Finset.range N, linearStateTerm P A_K γ w x k) +
        2 * (∑ k ∈ Finset.range N, crossNoiseTerm P A_K γ w k) := by rfl

@[simp, grind =]
lemma returnApproxPath_zero (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (x : n → ℝ) :
    returnApproxPath P A_K γ 0 w x = x ⬝ᵥ (P *ᵥ x) := by
  simp [returnApproxPath]

/-- Step recursion for `returnApproxPath` from $N$ to $N + 1$. -/
theorem returnApproxPath_succ (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → n → ℝ)
    (x : n → ℝ) :
    returnApproxPath P A_K γ (N + 1) w x =
      returnApproxPath P A_K γ N w x +
        quadNoiseTerm P γ w N +
        2 * linearStateTerm P A_K γ w x N +
        2 * crossNoiseTerm P A_K γ w N := by
  simp only [returnApproxPath_def, Finset.sum_range_succ]
  ring

/-- Deterministic pathwise exact return $G^K(x)$ defined in `3_Main.tex` Eq. (7)
(`\eqref{eq:dist_func}`):
$$G^K(x) = x^\top P x + \sum_{k=0}^\infty \gamma^{k+1} w_k^\top P w_k
  + 2 \sum_{k=0}^\infty \gamma^{k+1} w_k^\top P A_K^{k+1} x
  + 2 \sum_{k=1}^\infty \gamma^{k+1} w_k^\top P \sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau.$$ -/
noncomputable def returnExactPath (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ)
    (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x) +
    (∑' k : ℕ, quadNoiseTerm P γ w k) +
    2 * (∑' k : ℕ, linearStateTerm P A_K γ w x k) +
    2 * (∑' k : ℕ, crossNoiseTerm P A_K γ w k)

/-- Definitional formula for `returnExactPath`. -/
theorem returnExactPath_def (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (x : n → ℝ) :
    returnExactPath P A_K γ w x =
      x ⬝ᵥ (P *ᵥ x) +
        (∑' k : ℕ, quadNoiseTerm P γ w k) +
        2 * (∑' k : ℕ, linearStateTerm P A_K γ w x k) +
        2 * (∑' k : ℕ, crossNoiseTerm P A_K γ w k) := by rfl

/-- Deterministic pathwise tail residual $Y_N = G^K(x) - G^K_N(x)$ (`3_Main.tex` lines 103 and
119–123):
$$Y_N = \sum_{k=N}^\infty \gamma^{k+1} w_k^\top P w_k
  + 2 \sum_{k=N}^\infty \gamma^{k+1} w_k^\top P A_K^{k+1} x
  + 2 \sum_{k=N}^\infty \gamma^{k+1} w_k^\top P \sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau.$$ -/
noncomputable def returnTailPath (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → n → ℝ)
    (x : n → ℝ) : ℝ :=
  (∑' t : ℕ, quadNoiseTerm P γ w (t + N)) +
    2 * (∑' t : ℕ, linearStateTerm P A_K γ w x (t + N)) +
    2 * (∑' t : ℕ, crossNoiseTerm P A_K γ w (t + N))

/-- Definitional formula for `returnTailPath`. -/
theorem returnTailPath_def (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → n → ℝ) (x : n → ℝ) :
    returnTailPath P A_K γ N w x =
      (∑' t : ℕ, quadNoiseTerm P γ w (t + N)) +
        2 * (∑' t : ℕ, linearStateTerm P A_K γ w x (t + N)) +
        2 * (∑' t : ℕ, crossNoiseTerm P A_K γ w (t + N)) := by rfl

/-- Random-variable $N$-parameter truncated return $G^K_N(x) : \Omega \to \mathbb{R}$
(`3_Main.tex` Eq. (9), `\eqref{eq:approxreturn}`). -/
def returnApprox {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → Ω → n → ℝ)
    (x : n → ℝ) (ω : Ω) : ℝ :=
  returnApproxPath P A_K γ N (fun k ↦ w k ω) x

/-- Definitional formula for `returnApprox`. -/
theorem returnApprox_def {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → Ω → n → ℝ)
    (x : n → ℝ) :
    returnApprox P A_K γ N w x = fun ω ↦ returnApproxPath P A_K γ N (fun k ↦ w k ω) x := by rfl

@[simp, grind =]
lemma returnApprox_apply {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → Ω → n → ℝ)
    (x : n → ℝ) (ω : Ω) :
    returnApprox P A_K γ N w x ω = returnApproxPath P A_K γ N (fun k ↦ w k ω) x := by rfl

/-- Random-variable exact return $G^K(x) : \Omega \to \mathbb{R}$ (`3_Main.tex` Eq. (7),
`\eqref{eq:dist_func}`). -/
noncomputable def returnExact {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → Ω → n → ℝ)
    (x : n → ℝ) (ω : Ω) : ℝ :=
  returnExactPath P A_K γ (fun k ↦ w k ω) x

/-- Definitional formula for `returnExact`. -/
theorem returnExact_def {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → Ω → n → ℝ)
    (x : n → ℝ) :
    returnExact P A_K γ w x = fun ω ↦ returnExactPath P A_K γ (fun k ↦ w k ω) x := by rfl

@[simp, grind =]
lemma returnExact_apply {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → Ω → n → ℝ)
    (x : n → ℝ) (ω : Ω) :
    returnExact P A_K γ w x ω = returnExactPath P A_K γ (fun k ↦ w k ω) x := by rfl

/-- Random-variable tail residual $Y_N : \Omega \to \mathbb{R}$ (`3_Main.tex` lines 103 and
119–123). -/
noncomputable def returnTail {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (ω : Ω) : ℝ :=
  returnTailPath P A_K γ N (fun k ↦ w k ω) x

/-- Definitional formula for `returnTail`. -/
theorem returnTail_def {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → Ω → n → ℝ)
    (x : n → ℝ) :
    returnTail P A_K γ N w x = fun ω ↦ returnTailPath P A_K γ N (fun k ↦ w k ω) x := by rfl

@[simp, grind =]
lemma returnTail_apply {Ω : Type*} (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (w : ℕ → Ω → n → ℝ)
    (x : n → ℝ) (ω : Ω) :
    returnTail P A_K γ N w x ω = returnTailPath P A_K γ N (fun k ↦ w k ω) x := by rfl

/-- When the three component series of `returnExactPath` are summable, `returnExactPath` decomposes
as `returnApproxPath P A_K γ N w x + returnTailPath P A_K γ N w x` ($G^K(x) = G^K_N(x) + Y_N$). -/
theorem returnExactPath_eq_returnApproxPath_add_returnTailPath (P A_K : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (w : ℕ → n → ℝ) (x : n → ℝ)
    (h1 : Summable (quadNoiseTerm P γ w))
    (h2 : Summable (linearStateTerm P A_K γ w x))
    (h3 : Summable (crossNoiseTerm P A_K γ w)) :
    returnExactPath P A_K γ w x =
      returnApproxPath P A_K γ N w x + returnTailPath P A_K γ N w x := by
  rw [returnExactPath_def, returnApproxPath_def, returnTailPath_def,
    ← h1.sum_add_tsum_nat_add N, ← h2.sum_add_tsum_nat_add N, ← h3.sum_add_tsum_nat_add N]
  ring

/-- Multiplying the closed-loop trajectory formula
$x_k = A_K^k x + \sum_{\tau=0}^{k-1} A_K^{k-1-\tau} w_\tau$ by $A_K$ gives
$A_K x_k = A_K^{k+1} x + \mathrm{crossNoiseInnerSum}\ A_K\ w\ k$. -/
theorem mulVec_closedLoopTrajectory_eq (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ)
    (x : n → ℝ) (k : ℕ) :
    A_K *ᵥ closedLoopTrajectory A_K w x k =
      (A_K ^ (k + 1)) *ᵥ x + crossNoiseInnerSum A_K w k := by
  rw [closedLoopTrajectory_eq_add_sum, mulVec_add, mulVec_mulVec, ← pow_succ',
    crossNoiseInnerSum, mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hlt : τ < k := Finset.mem_range.mp hτ
  have hexp : k - 1 - τ + 1 = k - τ := by omega
  rw [mulVec_mulVec, ← pow_succ', hexp]

/-- **Finite-horizon Lyapunov telescoping identity**: if $P$ is symmetric and satisfies the
discounted Lyapunov equation $P = Q_K + \gamma A_K^\top P A_K$, then for every $N \in \mathbb{N}$
and every disturbance sequence $w$, the $N$-step discounted stage cost along
$x_t = \mathrm{closedLoopTrajectory}\ A_K\ w\ x\ t$ plus the discounted terminal cost
$\gamma^N x_N^\top P x_N$ equals `returnApproxPath P A_K γ N w x` ($G^K_N(x)$ in `3_Main.tex`
Eq. (9)). -/
theorem sum_closedLoopStageCost_add_terminal_eq_returnApproxPath
    {Q_K A_K P : Matrix n n ℝ} {γ : ℝ} (hPsymm : P.IsSymm)
    (hLyap : IsDiscountedLyapunovSol Q_K A_K γ P) (w : ℕ → n → ℝ) (x : n → ℝ) (N : ℕ) :
    (∑ t ∈ Finset.range N,
        γ ^ t * (closedLoopTrajectory A_K w x t ⬝ᵥ
          (Q_K *ᵥ closedLoopTrajectory A_K w x t))) +
      γ ^ N * (closedLoopTrajectory A_K w x N ⬝ᵥ
        (P *ᵥ closedLoopTrajectory A_K w x N)) =
      returnApproxPath P A_K γ N w x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, returnApproxPath_succ, ← ih]
    set xN := closedLoopTrajectory A_K w x N
    have hstep : closedLoopTrajectory A_K w x (N + 1) = A_K *ᵥ xN + w N := by rfl
    have hQ : xN ⬝ᵥ (Q_K *ᵥ xN) =
        xN ⬝ᵥ (P *ᵥ xN) - γ * ((A_K *ᵥ xN) ⬝ᵥ (P *ᵥ (A_K *ᵥ xN))) :=
      hLyap.dotProduct_closedLoopCost_eq xN
    have hexp : (A_K *ᵥ xN + w N) ⬝ᵥ (P *ᵥ (A_K *ᵥ xN + w N)) =
        (A_K *ᵥ xN) ⬝ᵥ (P *ᵥ (A_K *ᵥ xN)) +
          w N ⬝ᵥ (P *ᵥ w N) +
          2 * (w N ⬝ᵥ (P *ᵥ (A_K *ᵥ xN))) :=
      quad_expand_symm hPsymm (A_K *ᵥ xN) (w N)
    have hAxN : w N ⬝ᵥ (P *ᵥ (A_K *ᵥ xN)) =
        w N ⬝ᵥ (P *ᵥ ((A_K ^ (N + 1)) *ᵥ x)) +
          w N ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K w N) := by
      rw [mulVec_closedLoopTrajectory_eq, mulVec_add, dotProduct_add]
    rw [hstep, hQ, hexp, hAxN, quadNoiseTerm, linearStateTerm, crossNoiseTerm, pow_succ]
    ring

end ReturnFunctionals

/-! ### 4. Quadratic Value Function and Bellman Expectation Equation -/

section ClassicalLQRValueFunction

variable {n : Type*} [Fintype n]

/-- Quadratic LQR value function $V(x) = x^\top P x + q$ with constant offset
$q = \frac{\gamma}{1 - \gamma} \mathrm{Tr}(P \Sigma)$ (`2_Proble.tex` line 33). -/
noncomputable def quadraticValueFunction (P S : Matrix n n ℝ) (γ : ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x) + (γ / (1 - γ)) * (P * S).trace

/-- Definitional formula for `quadraticValueFunction`. -/
theorem quadraticValueFunction_def (P S : Matrix n n ℝ) (γ : ℝ) (x : n → ℝ) :
    quadraticValueFunction P S γ x =
      x ⬝ᵥ (P *ᵥ x) + (γ / (1 - γ)) * (P * S).trace := by rfl

/-- **Bellman expectation equation for the quadratic LQR value function** (`2_Proble.tex` Eq. (3),
`\eqref{eq:Bellman expectation}`): if $P$ is symmetric and solves the discounted Lyapunov equation
$P = Q_K + \gamma A_K^\top P A_K$, $\gamma \ne 1$, and $v_0$ is a zero-mean coordinatewise $L^2$
disturbance on a probability space with second-moment/covariance matrix
$\Sigma = \mathbb{E}[v_0 v_0^\top]$, then
$$V(x) = x^\top Q_K x + \gamma \mathbb{E}[V(A_K x + v_0)].$$ -/
theorem quadraticValueFunction_bellman_expectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q_K A_K P : Matrix n n ℝ} {γ : ℝ}
    (hγ : 1 - γ ≠ 0) (hPsymm : P.IsSymm) (hLyap : IsDiscountedLyapunovSol Q_K A_K γ P)
    {v₀ : Ω → n → ℝ} (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, v₀ ω i ∂μ = 0) (x : n → ℝ) :
    let V := quadraticValueFunction P (vecSecondMoment μ v₀) γ
    V x = x ⬝ᵥ (Q_K *ᵥ x) + γ * ∫ ω, V (A_K *ᵥ x + v₀ ω) ∂μ := by
  intro V
  set u := A_K *ᵥ x
  set S := vecSecondMoment μ v₀
  set q := (γ / (1 - γ)) * (P * S).trace
  have hint_v : ∀ i, Integrable (fun ω ↦ v₀ ω i) μ := fun i ↦ (hv₀ i).integrable one_le_two
  have hint_quad : Integrable (fun ω ↦ v₀ ω ⬝ᵥ (P *ᵥ v₀ ω)) μ := by
    have hpt : (fun ω ↦ v₀ ω ⬝ᵥ (P *ᵥ v₀ ω)) =
        fun ω ↦ ∑ i : n, ∑ j : n, P i j * (v₀ ω i * v₀ ω j) := by
      ext ω; simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (((hv₀ i).integrable_mul (hv₀ j)).const_mul (P i j))
  have hlin_pt : (fun ω ↦ 2 * (v₀ ω ⬝ᵥ (P *ᵥ u))) =
      fun ω ↦ ∑ i : n, (2 * (P *ᵥ u) i) * v₀ ω i := by
    ext ω; simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_lin : Integrable (fun ω ↦ 2 * (v₀ ω ⬝ᵥ (P *ᵥ u))) μ := by
    rw [hlin_pt]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hint_v i).const_mul _
  have hlin_zero : ∫ ω, 2 * (v₀ ω ⬝ᵥ (P *ᵥ u)) ∂μ = 0 := by
    rw [hlin_pt, integral_finsetSum Finset.univ fun i _ ↦ (hint_v i).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean i, mul_zero]
  have hquad_eq : ∫ ω, v₀ ω ⬝ᵥ (P *ᵥ v₀ ω) ∂μ = (P * S).trace :=
    integral_dotProduct_mulVec_eq_trace_vecSecondMoment P hv₀
  have h1 : Integrable (fun _ : Ω ↦ u ⬝ᵥ (P *ᵥ u) + q) μ := integrable_const _
  have h12 : Integrable (fun ω ↦ (u ⬝ᵥ (P *ᵥ u) + q) + v₀ ω ⬝ᵥ (P *ᵥ v₀ ω)) μ := h1.add hint_quad
  have hexpand : (fun ω ↦ V (u + v₀ ω)) =
      fun ω ↦ ((u ⬝ᵥ (P *ᵥ u) + q) + v₀ ω ⬝ᵥ (P *ᵥ v₀ ω)) + 2 * (v₀ ω ⬝ᵥ (P *ᵥ u)) := by
    ext ω; dsimp [V, quadraticValueFunction]
    have hq := quad_expand_symm hPsymm u (v₀ ω); linarith
  have hint_total : ∫ ω, V (u + v₀ ω) ∂μ = (u ⬝ᵥ (P *ᵥ u) + q) + (P * S).trace := by
    rw [hexpand, integral_add h12 hint_lin, integral_add h1 hint_quad,
      integral_const, probReal_univ, one_smul, hquad_eq, hlin_zero, add_zero]
  change x ⬝ᵥ (P *ᵥ x) + q = x ⬝ᵥ (Q_K *ᵥ x) + γ * ∫ ω, V (u + v₀ ω) ∂μ
  rw [hint_total, hLyap.dotProduct_closedLoopCost_eq x]
  dsimp [u, q]
  have hq_alg : γ / (1 - γ) = γ * (γ / (1 - γ) + 1) := by field_simp [hγ]; ring
  linear_combination (P * S).trace * hq_alg

end ClassicalLQRValueFunction

end Papers.arxiv_2303_13657
