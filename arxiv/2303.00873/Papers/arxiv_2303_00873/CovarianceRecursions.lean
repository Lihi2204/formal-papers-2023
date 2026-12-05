module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Ramadan, Robert R. Bitmead, Ke
   Huang, "State estimation for control: an approach for output-feedback stochastic MPC",
   arXiv:2303.00873 (v1), https://arxiv.org/abs/2303.00873. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00873.LinearTrajectories
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Prediction Covariance Recursions and Variance Identities

This module formalizes the closed-loop and open-loop prediction covariance recursions $\Sigma'_k$,
$\Sigma''_k$, the open/closed cross-covariance $C_k$, the exact open-loop covariance
$\Sigma''^{\mathrm{exact}}_k$, the input covariance $K \Sigma'_k K^T$, quadratic-form
nonnegativity, and the scalar projection variance identities from Section 5.2 of Ramadan, Bitmead,
and Huang (`arXiv:2303.00873v1`).

## Main declarations

- `Papers.«arxiv-2303.00873».covClosedLoopState`, `Papers.«arxiv-2303.00873».covOpenLoopState`,
  `Papers.«arxiv-2303.00873».crossCovOpenClosed`, `Papers.«arxiv-2303.00873».covOpenLoopStateExact`,
  `Papers.«arxiv-2303.00873».covClosedLoopInput`: prediction covariance matrices $\Sigma'_k$,
  $\Sigma''_k$, $C_k$, $\Sigma''^{\mathrm{exact}}_k$, and $K \Sigma'_k K^T$.
- `Papers.«arxiv-2303.00873».covClosedLoopState_one`,
  `Papers.«arxiv-2303.00873».covOpenLoopState_one`,
  `Papers.«arxiv-2303.00873».covClosedLoopInput_one`,
  `Papers.«arxiv-2303.00873».covOpenLoopStateExact_eq_of_le_two`: one-step-ahead covariances
  $\Sigma'_1 = \Sigma_w$ and $\Sigma''_1 = F \Sigma_0 F^T + \Sigma_w$, and exact agreement
  $\Sigma''^{\mathrm{exact}}_k = \Sigma''_k$ for $k \le 2$.
- `Papers.«arxiv-2303.00873».quad_covClosedLoopState_nonneg`,
  `Papers.«arxiv-2303.00873».quad_covOpenLoopState_nonneg`,
  `Papers.«arxiv-2303.00873».quad_covOpenLoopStateExact_nonneg`: positive semidefiniteness of the
  covariance quadratic forms.
- `Papers.«arxiv-2303.00873».variance_dotProduct_closedLoopState_eq`,
  `Papers.«arxiv-2303.00873».variance_dotProduct_closedLoopInput_eq`,
  `Papers.«arxiv-2303.00873».variance_dotProduct_openLoopState_eq_exact`,
  `Papers.«arxiv-2303.00873».variance_dotProduct_openLoopState_eq`: scalar projection variance
  identities for $x'_k$, $u'_k = K x'_k$, and $x''_k$.

## Source correspondence

- `SE4MPC.tex`, `\label{Section:LinearPolyhedron}`:
  - `\label{covx'}` (line 463, corrected with transpose $(F + G K)^T$; see
    `README.md#formalization-notes`):
    `covClosedLoopState`, `covClosedLoopInput`, `variance_dotProduct_closedLoopState_eq`,
    `variance_dotProduct_closedLoopInput_eq`.
  - `\label{covx''}` (line 467, corrected with cross-covariance $C_k$ for $k \ge 3$; see
    `README.md#formalization-notes`): `covOpenLoopState`, `crossCovOpenClosed`,
    `covOpenLoopStateExact`,
    `covOpenLoopStateExact_eq_of_le_two`, `variance_dotProduct_openLoopState_eq_exact`,
    `variance_dotProduct_openLoopState_eq`.
  - `\label{eqn:Sigmas}` (lines 551–554): `covClosedLoopState_one`, `covOpenLoopState_one`,
    `covClosedLoopInput_one`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2303_00873

section PrivateHelpers

private lemma vecMul_eq_mulVec_tr {m n : Type*} [Fintype m] (c : m → ℝ) (A : Matrix m n ℝ) :
    c ᵥ* A = Aᵀ *ᵥ c := by
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

private lemma quad_conj_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (M : Matrix n n ℝ) (c : m → ℝ) :
    c ⬝ᵥ ((A * M * Aᵀ) *ᵥ c) = (Aᵀ *ᵥ c) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ c)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    vecMul_eq_mulVec_tr, Matrix.mulVec_mulVec]

private lemma bil_conj_transpose {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] (A : Matrix m n ℝ) (M : Matrix n p ℝ) (B : Matrix q p ℝ)
    (a : m → ℝ) (b : q → ℝ) :
    a ⬝ᵥ ((A * M * Bᵀ) *ᵥ b) = (Aᵀ *ᵥ a) ⬝ᵥ (M *ᵥ (Bᵀ *ᵥ b)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    vecMul_eq_mulVec_tr, Matrix.mulVec_mulVec]

private noncomputable def dotProductCLM'' {nx : Type*} [Fintype nx] (c : nx → ℝ) :
    (nx → ℝ) →L[ℝ] ℝ :=
  ∑ i : nx, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : nx ↦ ℝ) i

private lemma dotProductCLM''_apply {nx : Type*} [Fintype nx] (c x : nx → ℝ) :
    dotProductCLM'' c x = c ⬝ᵥ x := by
  simp [dotProductCLM'', dotProduct]

end PrivateHelpers

section CovarianceRecursions

variable {nx nu : Type*} [Fintype nx] [Fintype nu]

/-- Prediction covariance $\Sigma'_k$ of the $\kappa$-closed-loop state $x'_k$:
$\Sigma'_{k+1} = (F + G K) \Sigma'_k (F + G K)^T + \Sigma_w$ with $\Sigma'_0 = 0$. -/
def covClosedLoopState (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => 0
  | k + 1 =>
      closedLoopMatrix F G K * covClosedLoopState F G K covW k *
        (closedLoopMatrix F G K)ᵀ + covW

/-- Initial closed-loop covariance $\Sigma'_0 = 0$. -/
@[simp, grind =]
lemma covClosedLoopState_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) :
    covClosedLoopState F G K covW 0 = 0 := by
  simp [covClosedLoopState]

/-- One-step recursion for `covClosedLoopState`. -/
@[simp, grind =]
lemma covClosedLoopState_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) (k : ℕ) :
    covClosedLoopState F G K covW (k + 1) =
      closedLoopMatrix F G K * covClosedLoopState F G K covW k *
        (closedLoopMatrix F G K)ᵀ + covW := by
  simp [covClosedLoopState]

/-- One-step-ahead closed-loop covariance $\Sigma'_1 = \Sigma_w$. -/
theorem covClosedLoopState_one (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) :
    covClosedLoopState F G K covW 1 = covW := by
  simp [covClosedLoopState]

/-- Printed prediction covariance $\Sigma''_k$ of $x''_k$: $\Sigma''_0 = \Sigma_0$,
$\Sigma''_{k+1} = F \Sigma''_k F^T + G K \Sigma'_k K^T G^T + \Sigma_w$ (matches exact covariance
only for $k \le 2$; see `covOpenLoopStateExact` for all $k$). -/
def covOpenLoopState (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 covW : Matrix nx nx ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => cov0
  | k + 1 =>
      F * covOpenLoopState F G K cov0 covW k * Fᵀ +
        G * K * covClosedLoopState F G K covW k * Kᵀ * Gᵀ + covW

/-- Initial open-loop-controlled covariance $\Sigma''_0 = \Sigma_0$. -/
@[simp, grind =]
lemma covOpenLoopState_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 covW : Matrix nx nx ℝ) :
    covOpenLoopState F G K cov0 covW 0 = cov0 := by
  simp [covOpenLoopState]

/-- One-step recursion for `covOpenLoopState`. -/
@[simp, grind =]
lemma covOpenLoopState_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 covW : Matrix nx nx ℝ) (k : ℕ) :
    covOpenLoopState F G K cov0 covW (k + 1) =
      F * covOpenLoopState F G K cov0 covW k * Fᵀ +
        G * K * covClosedLoopState F G K covW k * Kᵀ * Gᵀ + covW := by
  simp [covOpenLoopState]

/-- One-step-ahead open-loop-controlled covariance $\Sigma''_1 = F \Sigma_0 F^T + \Sigma_w$. -/
theorem covOpenLoopState_one (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 covW : Matrix nx nx ℝ) :
    covOpenLoopState F G K cov0 covW 1 = F * cov0 * Fᵀ + covW := by
  simp [covOpenLoopState]

/-- Cross-covariance $C_k = \mathbb{E}[\tilde{x}''_k (\tilde{x}'_k)^T]$ between the open-loop and
closed-loop trajectory errors, satisfying $C_0 = 0$ and
$C_{k+1} = F C_k F_K^T + G K \Sigma'_k F_K^T$. -/
def crossCovOpenClosed (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => 0
  | k + 1 =>
      F * crossCovOpenClosed F G K covW k * (closedLoopMatrix F G K)ᵀ +
        G * K * covClosedLoopState F G K covW k * (closedLoopMatrix F G K)ᵀ

/-- Initial cross-covariance $C_0 = 0$. -/
@[simp, grind =]
lemma crossCovOpenClosed_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) :
    crossCovOpenClosed F G K covW 0 = 0 := by
  simp [crossCovOpenClosed]

/-- One-step recursion for `crossCovOpenClosed`. -/
@[simp, grind =]
lemma crossCovOpenClosed_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) (k : ℕ) :
    crossCovOpenClosed F G K covW (k + 1) =
      F * crossCovOpenClosed F G K covW k * (closedLoopMatrix F G K)ᵀ +
        G * K * covClosedLoopState F G K covW k * (closedLoopMatrix F G K)ᵀ := by
  simp [crossCovOpenClosed]

/-- At $k = 1$, $C_1 = 0$ because $\Sigma'_0 = 0$ and $C_0 = 0$. -/
lemma crossCovOpenClosed_one (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) :
    crossCovOpenClosed F G K covW 1 = 0 := by
  simp [crossCovOpenClosed]

/-- Exact prediction covariance $\Sigma''^{\mathrm{exact}}_k$ of $x''_k$ for all $k \ge 0$,
including the cross-covariance terms $F C_k K^T G^T + G K C_k^T F^T$. -/
def covOpenLoopStateExact (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 covW : Matrix nx nx ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => cov0
  | k + 1 =>
      F * covOpenLoopStateExact F G K cov0 covW k * Fᵀ +
        G * K * covClosedLoopState F G K covW k * Kᵀ * Gᵀ +
        F * crossCovOpenClosed F G K covW k * Kᵀ * Gᵀ +
        G * K * (crossCovOpenClosed F G K covW k)ᵀ * Fᵀ + covW

/-- Initial exact open-loop-controlled covariance $\Sigma''^{\mathrm{exact}}_0 = \Sigma_0$. -/
@[simp, grind =]
lemma covOpenLoopStateExact_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 covW : Matrix nx nx ℝ) :
    covOpenLoopStateExact F G K cov0 covW 0 = cov0 := by
  simp [covOpenLoopStateExact]

/-- One-step recursion for `covOpenLoopStateExact`. -/
@[simp, grind =]
lemma covOpenLoopStateExact_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 covW : Matrix nx nx ℝ) (k : ℕ) :
    covOpenLoopStateExact F G K cov0 covW (k + 1) =
      F * covOpenLoopStateExact F G K cov0 covW k * Fᵀ +
        G * K * covClosedLoopState F G K covW k * Kᵀ * Gᵀ +
        F * crossCovOpenClosed F G K covW k * Kᵀ * Gᵀ +
        G * K * (crossCovOpenClosed F G K covW k)ᵀ * Fᵀ + covW := by
  simp [covOpenLoopStateExact]

/-- For $k \le 2$, $C_0 = C_1 = 0$, so `covOpenLoopStateExact` and `covOpenLoopState` coincide. -/
theorem covOpenLoopStateExact_eq_of_le_two (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 covW : Matrix nx nx ℝ) {k : ℕ} (hk : k ≤ 2) :
    covOpenLoopStateExact F G K cov0 covW k = covOpenLoopState F G K cov0 covW k := by
  interval_cases k
  · simp [covOpenLoopStateExact_zero, covOpenLoopState_zero]
  · simp [covOpenLoopStateExact_succ, covOpenLoopState_succ]
  · simp [covOpenLoopStateExact_succ, covOpenLoopState_succ]

/-- Closed-loop input covariance $\mathrm{cov}(u_k) = K \Sigma'_k K^T$. -/
def covClosedLoopInput (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) (k : ℕ) : Matrix nu nu ℝ :=
  K * covClosedLoopState F G K covW k * Kᵀ

/-- Definitional formula for `covClosedLoopInput`. -/
theorem covClosedLoopInput_def (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) (k : ℕ) :
    covClosedLoopInput F G K covW k = K * covClosedLoopState F G K covW k * Kᵀ := by
  simp [covClosedLoopInput]

/-- At $k = 0$, `covClosedLoopInput` vanishes since $\Sigma'_0 = 0$. -/
@[simp, grind =]
lemma covClosedLoopInput_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) :
    covClosedLoopInput F G K covW 0 = 0 := by
  simp [covClosedLoopInput]

/-- One-step-ahead input covariance $K \Sigma'_1 K^T = K \Sigma_w K^T$. -/
theorem covClosedLoopInput_one (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (covW : Matrix nx nx ℝ) :
    covClosedLoopInput F G K covW 1 = K * covW * Kᵀ := by
  simp [covClosedLoopInput]

/-- Quadratic-form nonnegativity of $\Sigma'_k$ when $\Sigma_w$ has nonnegative quadratic form. -/
theorem quad_covClosedLoopState_nonneg (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) {covW : Matrix nx nx ℝ}
    (hcovW : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (covW *ᵥ v)) (k : ℕ) (c : nx → ℝ) :
    0 ≤ c ⬝ᵥ (covClosedLoopState F G K covW k *ᵥ c) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [covClosedLoopState_succ, Matrix.add_mulVec, dotProduct_add, quad_conj_transpose]
    exact add_nonneg (ih _) (hcovW c)

/-- Quadratic-form nonnegativity of the printed covariance $\Sigma''_k$ when $\Sigma_0$ and
$\Sigma_w$ have nonnegative quadratic forms. -/
theorem quad_covOpenLoopState_nonneg (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) {cov0 covW : Matrix nx nx ℝ}
    (hcov0 : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (cov0 *ᵥ v))
    (hcovW : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (covW *ᵥ v)) (k : ℕ) (c : nx → ℝ) :
    0 ≤ c ⬝ᵥ (covOpenLoopState F G K cov0 covW k *ᵥ c) := by
  induction k generalizing c with
  | zero => exact hcov0 c
  | succ k ih =>
    have hmid :
        G * K * covClosedLoopState F G K covW k * Kᵀ * Gᵀ =
          (G * K) * covClosedLoopState F G K covW k * (G * K)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [covOpenLoopState_succ, hmid, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add, quad_conj_transpose, quad_conj_transpose]
    exact add_nonneg
      (add_nonneg (ih _) (quad_covClosedLoopState_nonneg F G K hcovW k _))
      (hcovW c)

/-- Joint block quadratic form
$Q_k(a, b) = a^T \Sigma''^{\mathrm{exact}}_k a + 2 a^T C_k b + b^T \Sigma'_k b$. -/
private def jointCovQuadForm (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (cov0 covW : Matrix nx nx ℝ) (k : ℕ) (a b : nx → ℝ) : ℝ :=
  a ⬝ᵥ (covOpenLoopStateExact F G K cov0 covW k *ᵥ a) +
    2 * (a ⬝ᵥ (crossCovOpenClosed F G K covW k *ᵥ b)) +
    b ⬝ᵥ (covClosedLoopState F G K covW k *ᵥ b)

private lemma covClosedLoopState_isSymm (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) {covW : Matrix nx nx ℝ} (hcovW : covW.IsSymm) (k : ℕ) :
    (covClosedLoopState F G K covW k).IsSymm := by
  induction k with
  | zero => simp [covClosedLoopState_zero, Matrix.IsSymm]
  | succ k ih =>
    change (closedLoopMatrix F G K * covClosedLoopState F G K covW k *
      (closedLoopMatrix F G K)ᵀ + covW)ᵀ = _
    simp [Matrix.transpose_add, Matrix.transpose_mul, ih.eq, hcovW.eq, Matrix.mul_assoc]

private lemma jointCovQuadForm_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (cov0 : Matrix nx nx ℝ) {covW : Matrix nx nx ℝ}
    (hcovW : covW.IsSymm) (k : ℕ) (a b : nx → ℝ) :
    jointCovQuadForm F G K cov0 covW (k + 1) a b =
      jointCovQuadForm F G K cov0 covW k (Fᵀ *ᵥ a)
          ((G * K)ᵀ *ᵥ a + (closedLoopMatrix F G K)ᵀ *ᵥ b) +
        a ⬝ᵥ (covW *ᵥ a) + b ⬝ᵥ (covW *ᵥ b) := by
  set FK := closedLoopMatrix F G K
  set X := covOpenLoopStateExact F G K cov0 covW k
  set C := crossCovOpenClosed F G K covW k
  set P := covClosedLoopState F G K covW k
  have h1 :
      a ⬝ᵥ (covOpenLoopStateExact F G K cov0 covW (k + 1) *ᵥ a) =
        (Fᵀ *ᵥ a) ⬝ᵥ (X *ᵥ (Fᵀ *ᵥ a)) +
          ((G * K)ᵀ *ᵥ a) ⬝ᵥ (P *ᵥ ((G * K)ᵀ *ᵥ a)) +
          (Fᵀ *ᵥ a) ⬝ᵥ (C *ᵥ ((G * K)ᵀ *ᵥ a)) +
          ((G * K)ᵀ *ᵥ a) ⬝ᵥ (Cᵀ *ᵥ (Fᵀ *ᵥ a)) +
          a ⬝ᵥ (covW *ᵥ a) := by
    have hm1 : G * K * P * Kᵀ * Gᵀ = (G * K) * P * (G * K)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have hm2 : F * C * Kᵀ * Gᵀ = F * C * (G * K)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have hm3 : G * K * Cᵀ * Fᵀ = (G * K) * Cᵀ * Fᵀ := by
      rw [Matrix.mul_assoc]
    rw [covOpenLoopStateExact_succ, hm1, hm2, hm3,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add,
      quad_conj_transpose, quad_conj_transpose, bil_conj_transpose, bil_conj_transpose]
  have h2 :
      a ⬝ᵥ (crossCovOpenClosed F G K covW (k + 1) *ᵥ b) =
        (Fᵀ *ᵥ a) ⬝ᵥ (C *ᵥ (FKᵀ *ᵥ b)) +
          ((G * K)ᵀ *ᵥ a) ⬝ᵥ (P *ᵥ (FKᵀ *ᵥ b)) := by
    rw [crossCovOpenClosed_succ, Matrix.add_mulVec, dotProduct_add,
      bil_conj_transpose, bil_conj_transpose]
  have h3 :
      b ⬝ᵥ (covClosedLoopState F G K covW (k + 1) *ᵥ b) =
        (FKᵀ *ᵥ b) ⬝ᵥ (P *ᵥ (FKᵀ *ᵥ b)) + b ⬝ᵥ (covW *ᵥ b) := by
    rw [covClosedLoopState_succ, Matrix.add_mulVec, dotProduct_add, quad_conj_transpose]
  have hC_tr :
      ((G * K)ᵀ *ᵥ a) ⬝ᵥ (Cᵀ *ᵥ (Fᵀ *ᵥ a)) = (Fᵀ *ᵥ a) ⬝ᵥ (C *ᵥ ((G * K)ᵀ *ᵥ a)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hPsymm : P.IsSymm := covClosedLoopState_isSymm F G K hcovW k
  have hP_expand :
      ((G * K)ᵀ *ᵥ a + FKᵀ *ᵥ b) ⬝ᵥ (P *ᵥ ((G * K)ᵀ *ᵥ a + FKᵀ *ᵥ b)) =
        ((G * K)ᵀ *ᵥ a) ⬝ᵥ (P *ᵥ ((G * K)ᵀ *ᵥ a)) +
          2 * (((G * K)ᵀ *ᵥ a) ⬝ᵥ (P *ᵥ (FKᵀ *ᵥ b))) +
          (FKᵀ *ᵥ b) ⬝ᵥ (P *ᵥ (FKᵀ *ᵥ b)) := by
    rw [Matrix.IsSymm.add_dotProduct_mulVec_add hPsymm ((G * K)ᵀ *ᵥ a) (FKᵀ *ᵥ b)]
    ring
  have hC_expand :
      (Fᵀ *ᵥ a) ⬝ᵥ (C *ᵥ ((G * K)ᵀ *ᵥ a + FKᵀ *ᵥ b)) =
        (Fᵀ *ᵥ a) ⬝ᵥ (C *ᵥ ((G * K)ᵀ *ᵥ a)) + (Fᵀ *ᵥ a) ⬝ᵥ (C *ᵥ (FKᵀ *ᵥ b)) := by
    rw [Matrix.mulVec_add, dotProduct_add]
  dsimp only [jointCovQuadForm]
  rw [h1, h2, h3, hC_tr, hP_expand, hC_expand]
  ring

/-- Quadratic-form nonnegativity of the exact covariance $\Sigma''^{\mathrm{exact}}_k$ when
$\Sigma_0$ and $\Sigma_w$ have nonnegative quadratic forms and $\Sigma_w$ is symmetric. -/
theorem quad_covOpenLoopStateExact_nonneg (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) {cov0 covW : Matrix nx nx ℝ}
    (hcov0 : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (cov0 *ᵥ v))
    (hcovW_symm : covW.IsSymm)
    (hcovW : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (covW *ᵥ v)) (k : ℕ) (c : nx → ℝ) :
    0 ≤ c ⬝ᵥ (covOpenLoopStateExact F G K cov0 covW k *ᵥ c) := by
  have hjoint : ∀ (k : ℕ) (a b : nx → ℝ), 0 ≤ jointCovQuadForm F G K cov0 covW k a b := by
    intro k
    induction k with
    | zero =>
      intro a b
      simp [jointCovQuadForm, covOpenLoopStateExact_zero, crossCovOpenClosed_zero,
        covClosedLoopState_zero, hcov0 a]
    | succ k ih =>
      intro a b
      rw [jointCovQuadForm_succ F G K cov0 hcovW_symm]
      exact add_nonneg (add_nonneg (ih _ _) (hcovW a)) (hcovW b)
  have h0 := hjoint k c 0
  simpa [jointCovQuadForm] using h0

section VarianceIdentities

variable [DecidableEq nx] {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Scalar projection second-moment recursion for the closed-loop error $\tilde{x}'_k$:
$\mathbb{E}[(c^T \tilde{x}'_k)^2] = c^T \Sigma'_k c$. -/
theorem integral_dotProduct_errClosedLoopState_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (covW : Matrix nx nx ℝ) (x₀' : nx → ℝ) (w' : Ω → ℕ → nx → ℝ)
    (hw'_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω t) 2 μ)
    (hw'_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w' ω k) ∂μ = 0)
    (k : ℕ) (c : nx → ℝ) :
    MemLp (fun ω ↦ c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) 2 μ ∧
      ∫ ω, (c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) ^ 2 ∂μ =
        c ⬝ᵥ (covClosedLoopState F G K covW k *ᵥ c) := by
  induction k generalizing c with
  | zero =>
    refine ⟨?_, ?_⟩
    · have hzero : (fun ω ↦ c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) 0) = fun _ ↦ 0 := by
        funext ω; simp
      rw [hzero]
      exact memLp_const 0
    · simp
  | succ k ih =>
    set FK := closedLoopMatrix F G K
    obtain ⟨hprev_lp, hprev_eq⟩ := ih (FKᵀ *ᵥ c)
    have hrew (ω : Ω) : c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) (k + 1) =
        (FKᵀ *ᵥ c) ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k + c ⬝ᵥ w' ω k := by
      rw [errClosedLoopState_succ, dotProduct_add, Matrix.dotProduct_mulVec,
        vecMul_eq_mulVec_tr]
    have hrew_fun : (fun ω ↦ c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) (k + 1)) =
        fun ω ↦ (FKᵀ *ᵥ c) ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k + c ⬝ᵥ w' ω k :=
      funext hrew
    refine ⟨?_, ?_⟩
    · rw [hrew_fun]
      exact hprev_lp.add (hw'_mem k c)
    · have hsq_rew :
          (fun ω ↦ (c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) (k + 1)) ^ 2) =
          fun ω ↦
            ((FKᵀ *ᵥ c) ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) ^ 2 +
              ((c ⬝ᵥ w' ω k) ^ 2 +
                2 * (((FKᵀ *ᵥ c) ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (c ⬝ᵥ w' ω k))) := by
        funext ω
        rw [hrew ω]
        ring
      have hcross_int :
          Integrable
            (fun ω ↦
              2 * (((FKᵀ *ᵥ c) ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (c ⬝ᵥ w' ω k)))
            μ :=
        (hprev_lp.integrable_mul (hw'_mem k c)).const_mul 2
      have hrest_int :
          Integrable
            (fun ω ↦
              (c ⬝ᵥ w' ω k) ^ 2 +
                2 * (((FKᵀ *ᵥ c) ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (c ⬝ᵥ w' ω k)))
            μ :=
        (hw'_mem k c).integrable_sq.add hcross_int
      rw [hsq_rew, integral_add hprev_lp.integrable_sq hrest_int,
        integral_add (hw'_mem k c).integrable_sq hcross_int, integral_const_mul,
        hprev_eq, hw'_cov k c, huncorr k (FKᵀ *ᵥ c) c, mul_zero, add_zero,
        covClosedLoopState_succ, Matrix.add_mulVec, dotProduct_add, quad_conj_transpose]

/-- Scalar projection variance identity $\mathrm{Var}(c^T x'_k) = c^T \Sigma'_k c$. -/
theorem variance_dotProduct_closedLoopState_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (covW : Matrix nx nx ℝ) (x₀' : nx → ℝ) (w' : Ω → ℕ → nx → ℝ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw'_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω t) 2 μ)
    (hw'_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w' ω k) ∂μ = 0)
    (k : ℕ) (c : nx → ℝ) :
    variance
        (fun ω ↦ c ⬝ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k) μ =
      c ⬝ᵥ (covClosedLoopState F G K covW k *ᵥ c) := by
  obtain ⟨herr_lp, herr_sq⟩ :=
    integral_dotProduct_errClosedLoopState_sq μ F G K covW x₀' w' hw'_mem hw'_cov huncorr k c
  have hrew :
      (fun ω ↦ c ⬝ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k) =
      fun ω ↦
        (c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) + c ⬝ᵥ meanClosedLoopState F G K x₀' k := by
    funext ω
    rw [closedLoopState_eq_mean_add_err, dotProduct_add, add_comm]
  have herr_mean : ∫ ω, c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k ∂μ = 0 := by
    have hint : Integrable (fun ω ↦ errClosedLoopState F G K x₀' (w' ω) k) μ :=
      integrable_errClosedLoopState μ F G K x₀' hw'_int k
    have hdot : ∫ ω, c ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k ∂μ =
        c ⬝ᵥ ∫ ω, errClosedLoopState F G K x₀' (w' ω) k ∂μ := by
      simp_rw [← dotProductCLM''_apply]
      exact (dotProductCLM'' c).integral_comp_comm hint
    rw [hdot, integral_errClosedLoopState_eq_zero μ F G K x₀' w' hw'_int hw'_mean k,
      dotProduct_zero]
  rw [hrew, variance_add_const herr_lp.aestronglyMeasurable,
    variance_eq_integral herr_lp.aemeasurable, herr_mean]
  simpa using herr_sq

/-- Scalar projection variance identity for the closed-loop control input $u'_k = K x'_k$:
$\mathrm{Var}(d^T (K x'_k)) = d^T (K \Sigma'_k K^T) d$. -/
theorem variance_dotProduct_closedLoopInput_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (covW : Matrix nx nx ℝ) (x₀' : nx → ℝ) (w' : Ω → ℕ → nx → ℝ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw'_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω t) 2 μ)
    (hw'_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w' ω k) ∂μ = 0)
    (k : ℕ) (d : nu → ℝ) :
    variance
        (fun ω ↦
          d ⬝ᵥ (K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k)) μ =
      d ⬝ᵥ (covClosedLoopInput F G K covW k *ᵥ d) := by
  have hrew :
      (fun ω ↦
        d ⬝ᵥ (K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k)) =
      fun ω ↦
        (Kᵀ *ᵥ d) ⬝ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k := by
    funext ω
    rw [Matrix.dotProduct_mulVec, vecMul_eq_mulVec_tr]
  rw [hrew, variance_dotProduct_closedLoopState_eq μ F G K covW x₀' w'
    hw'_int hw'_mean hw'_mem hw'_cov huncorr k (Kᵀ *ᵥ d),
    covClosedLoopInput_def, quad_conj_transpose]

/-- Joint second-moment identity for the pair $(\tilde{x}''_k, \tilde{x}'_k)$:
$\mathbb{E}[(a^T \tilde{x}''_k + b^T \tilde{x}'_k)^2] =
a^T \Sigma''^{\mathrm{exact}}_k a + 2 a^T C_k b + b^T \Sigma'_k b$,
derived solely from one-step noise uncorrelatedness. -/
theorem integral_joint_errOpenClosed_sq (μ : Measure Ω)
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (cov0 : Matrix nx nx ℝ) {covW : Matrix nx nx ℝ} (hcovW_symm : covW.IsSymm)
    (xHat₀ x₀' : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hx₀''_mem : ∀ c : nx → ℝ, MemLp (fun ω ↦ c ⬝ᵥ (x₀'' ω - xHat₀)) 2 μ)
    (hx₀''_cov : ∀ c : nx → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c))
    (hw'_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω t) 2 μ)
    (hw'_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (hw''_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w'' ω t) 2 μ)
    (hw''_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w'' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr_Cw' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w' ω k) ∂μ = 0)
    (huncorr_Xw' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
        (b ⬝ᵥ w' ω k) ∂μ = 0)
    (huncorr_Xw'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
        (b ⬝ᵥ w'' ω k) ∂μ = 0)
    (huncorr_Cw'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w'' ω k) ∂μ = 0)
    (huncorr_w'w'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ w' ω k) * (b ⬝ᵥ w'' ω k) ∂μ = 0)
    (k : ℕ) (a b : nx → ℝ) :
    MemLp (fun ω ↦
      a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k +
        b ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) 2 μ ∧
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k +
          b ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) ^ 2 ∂μ =
        a ⬝ᵥ (covOpenLoopStateExact F G K cov0 covW k *ᵥ a) +
          2 * (a ⬝ᵥ (crossCovOpenClosed F G K covW k *ᵥ b)) +
          b ⬝ᵥ (covClosedLoopState F G K covW k *ᵥ b) := by
  change _ ∧ _ = jointCovQuadForm F G K cov0 covW k a b
  induction k generalizing a b with
  | zero =>
    refine ⟨?_, ?_⟩
    · have hrew :
          (fun ω ↦ a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) 0 +
            b ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) 0) =
          fun ω ↦ a ⬝ᵥ (x₀'' ω - xHat₀) := by
        funext ω; simp
      rw [hrew]
      exact hx₀''_mem a
    · simp only [errOpenLoopState_zero, errClosedLoopState_zero, dotProduct_zero, add_zero,
        jointCovQuadForm, covOpenLoopStateExact_zero, crossCovOpenClosed_zero,
        covClosedLoopState_zero, Matrix.zero_mulVec, mul_zero]
      exact hx₀''_cov a
  | succ k ih =>
    set FK := closedLoopMatrix F G K
    let a' : nx → ℝ := Fᵀ *ᵥ a
    let b' : nx → ℝ := (G * K)ᵀ *ᵥ a + FKᵀ *ᵥ b
    obtain ⟨hprev_lp, hprev_eq⟩ := ih a' b'
    let Z : Ω → ℝ := fun ω ↦
      a' ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k +
        b' ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k
    let W1 : Ω → ℝ := fun ω ↦ b ⬝ᵥ w' ω k
    let W2 : Ω → ℝ := fun ω ↦ a ⬝ᵥ w'' ω k
    have hrew :
        (fun ω ↦ a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) (k + 1) +
          b ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) (k + 1)) =
        fun ω ↦ Z ω + W1 ω + W2 ω := by
      funext ω
      simp only [Z, W1, W2, a', b']
      rw [errOpenLoopState_succ, errClosedLoopState_succ,
        dotProduct_add, dotProduct_add, dotProduct_add, add_dotProduct,
        Matrix.dotProduct_mulVec, vecMul_eq_mulVec_tr,
        Matrix.dotProduct_mulVec, vecMul_eq_mulVec_tr,
        Matrix.dotProduct_mulVec, vecMul_eq_mulVec_tr]
      ring
    refine ⟨?_, ?_⟩
    · rw [hrew]
      exact (hprev_lp.add (hw'_mem k b)).add (hw''_mem k a)
    · have hZW1 : ∫ ω, Z ω * W1 ω ∂μ = 0 := by
        have h1 : Integrable (fun ω ↦
            (a' ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
              (b ⬝ᵥ w' ω k)) μ :=
          ((ih a' 0).1.integrable_mul (hw'_mem k b)).congr (by
            filter_upwards with ω; simp)
        have h2 : Integrable (fun ω ↦
            (b' ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w' ω k)) μ :=
          ((ih 0 b').1.integrable_mul (hw'_mem k b)).congr (by
            filter_upwards with ω; simp)
        have hrewZ : (fun ω ↦ Z ω * W1 ω) = fun ω ↦
            (a' ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
              (b ⬝ᵥ w' ω k) +
            (b' ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w' ω k) := by
          funext ω; simp only [Z, W1]; ring
        rw [hrewZ, integral_add h1 h2, huncorr_Xw' k a' b, huncorr_Cw' k b' b, add_zero]
      have hZW2 : ∫ ω, Z ω * W2 ω ∂μ = 0 := by
        have h1 : Integrable (fun ω ↦
            (a' ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
              (a ⬝ᵥ w'' ω k)) μ :=
          ((ih a' 0).1.integrable_mul (hw''_mem k a)).congr (by
            filter_upwards with ω; simp)
        have h2 : Integrable (fun ω ↦
            (b' ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (a ⬝ᵥ w'' ω k)) μ :=
          ((ih 0 b').1.integrable_mul (hw''_mem k a)).congr (by
            filter_upwards with ω; simp)
        have hrewZ : (fun ω ↦ Z ω * W2 ω) = fun ω ↦
            (a' ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
              (a ⬝ᵥ w'' ω k) +
            (b' ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (a ⬝ᵥ w'' ω k) := by
          funext ω; simp only [Z, W2]; ring
        rw [hrewZ, integral_add h1 h2, huncorr_Xw'' k a' a, huncorr_Cw'' k b' a, add_zero]
      have hsq_rew :
          (fun ω ↦ (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) (k + 1) +
            b ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) (k + 1)) ^ 2) =
          fun ω ↦
            (Z ω ^ 2 + W2 ω ^ 2 + W1 ω ^ 2) +
              (2 * (Z ω * W1 ω) + (2 * (Z ω * W2 ω) + 2 * (W1 ω * W2 ω))) := by
        funext ω
        rw [congrFun hrew ω]
        ring
      have hi1 : Integrable (fun ω ↦ 2 * (Z ω * W1 ω)) μ :=
        (hprev_lp.integrable_mul (hw'_mem k b)).const_mul 2
      have hi2 : Integrable (fun ω ↦ 2 * (Z ω * W2 ω)) μ :=
        (hprev_lp.integrable_mul (hw''_mem k a)).const_mul 2
      have hi3 : Integrable (fun ω ↦ 2 * (W1 ω * W2 ω)) μ :=
        ((hw'_mem k b).integrable_mul (hw''_mem k a)).const_mul 2
      have hhead_int : Integrable (fun ω ↦ Z ω ^ 2 + W2 ω ^ 2 + W1 ω ^ 2) μ :=
        (hprev_lp.integrable_sq.add (hw''_mem k a).integrable_sq).add (hw'_mem k b).integrable_sq
      have htail_int : Integrable
          (fun ω ↦ 2 * (Z ω * W1 ω) + (2 * (Z ω * W2 ω) + 2 * (W1 ω * W2 ω))) μ :=
        hi1.add (hi2.add hi3)
      have hhead_eq :
          ∫ ω, (Z ω ^ 2 + W2 ω ^ 2 + W1 ω ^ 2) ∂μ =
            jointCovQuadForm F G K cov0 covW k a' b' + a ⬝ᵥ (covW *ᵥ a) + b ⬝ᵥ (covW *ᵥ b) := by
        rw [integral_add (f := fun ω ↦ Z ω ^ 2 + W2 ω ^ 2) (g := fun ω ↦ W1 ω ^ 2)
            (hprev_lp.integrable_sq.add (hw''_mem k a).integrable_sq)
            (hw'_mem k b).integrable_sq,
          integral_add (f := fun ω ↦ Z ω ^ 2) (g := fun ω ↦ W2 ω ^ 2)
            hprev_lp.integrable_sq (hw''_mem k a).integrable_sq]
        change ∫ ω, (a' ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k +
            b' ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) ^ 2 ∂μ +
          ∫ ω, (a ⬝ᵥ w'' ω k) ^ 2 ∂μ + ∫ ω, (b ⬝ᵥ w' ω k) ^ 2 ∂μ = _
        rw [hprev_eq, hw''_cov k a, hw'_cov k b]
      have htail_eq :
          ∫ ω, (2 * (Z ω * W1 ω) + (2 * (Z ω * W2 ω) + 2 * (W1 ω * W2 ω))) ∂μ = 0 := by
        rw [integral_add (f := fun ω ↦ 2 * (Z ω * W1 ω))
            (g := fun ω ↦ 2 * (Z ω * W2 ω) + 2 * (W1 ω * W2 ω)) hi1 (hi2.add hi3),
          integral_add (f := fun ω ↦ 2 * (Z ω * W2 ω)) (g := fun ω ↦ 2 * (W1 ω * W2 ω)) hi2 hi3,
          integral_const_mul, integral_const_mul, integral_const_mul,
          hZW1, hZW2, huncorr_w'w'' k b a]
        norm_num
      rw [hsq_rew, integral_add (f := fun ω ↦ Z ω ^ 2 + W2 ω ^ 2 + W1 ω ^ 2)
          (g := fun ω ↦ 2 * (Z ω * W1 ω) + (2 * (Z ω * W2 ω) + 2 * (W1 ω * W2 ω)))
          hhead_int htail_int,
        hhead_eq, htail_eq, add_zero, jointCovQuadForm_succ F G K cov0 hcovW_symm]

/-- **Exact scalar projection variance identity**: for every $k \ge 0$,
$\mathrm{Var}(c^T x''_k) = c^T \Sigma''^{\mathrm{exact}}_k c$. -/
theorem variance_dotProduct_openLoopState_eq_exact (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (cov0 : Matrix nx nx ℝ) {covW : Matrix nx nx ℝ} (hcovW_symm : covW.IsSymm)
    (xHat₀ x₀' : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw''_mean : ∀ t, ∫ ω, w'' ω t ∂μ = 0)
    (hx₀''_mem : ∀ c : nx → ℝ, MemLp (fun ω ↦ c ⬝ᵥ (x₀'' ω - xHat₀)) 2 μ)
    (hx₀''_cov : ∀ c : nx → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c))
    (hw'_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω t) 2 μ)
    (hw'_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (hw''_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w'' ω t) 2 μ)
    (hw''_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w'' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr_Cw' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w' ω k) ∂μ = 0)
    (huncorr_Xw' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
        (b ⬝ᵥ w' ω k) ∂μ = 0)
    (huncorr_Xw'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
        (b ⬝ᵥ w'' ω k) ∂μ = 0)
    (huncorr_Cw'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w'' ω k) ∂μ = 0)
    (huncorr_w'w'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ w' ω k) * (b ⬝ᵥ w'' ω k) ∂μ = 0)
    (k : ℕ) (c : nx → ℝ) :
    variance
        (fun ω ↦ c ⬝ᵥ openLoopState (linearDynamics F G)
          (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
          (x₀'' ω) (w'' ω) k) μ =
      c ⬝ᵥ (covOpenLoopStateExact F G K cov0 covW k *ᵥ c) := by
  obtain ⟨hjoint_lp, hjoint_sq⟩ :=
    integral_joint_errOpenClosed_sq μ F G K cov0 hcovW_symm xHat₀ x₀' x₀'' w' w''
      hx₀''_mem hx₀''_cov hw'_mem hw'_cov hw''_mem hw''_cov
      huncorr_Cw' huncorr_Xw' huncorr_Xw'' huncorr_Cw'' huncorr_w'w'' k c 0
  have herr_lp :
      MemLp (fun ω ↦ c ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) 2 μ := by
    simpa using hjoint_lp
  have herr_sq :
      ∫ ω, (c ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) ^ 2 ∂μ =
        c ⬝ᵥ (covOpenLoopStateExact F G K cov0 covW k *ᵥ c) := by
    simpa using hjoint_sq
  have hrew :
      (fun ω ↦ c ⬝ᵥ openLoopState (linearDynamics F G)
        (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
        (x₀'' ω) (w'' ω) k) =
      fun ω ↦
        (c ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) +
          c ⬝ᵥ meanOpenLoopState F G K xHat₀ x₀' k := by
    funext ω
    rw [openLoopState_eq_mean_add_err F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k,
      dotProduct_add, add_comm]
  have hint_err :
      Integrable (fun ω ↦ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) μ :=
    integrable_errOpenLoopState μ F G K xHat₀ x₀' hx₀''_int hw'_int hw''_int k
  have herr_mean :
      ∫ ω, c ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k ∂μ = 0 := by
    have hdot :
        ∫ ω, c ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k ∂μ =
          c ⬝ᵥ ∫ ω, errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k ∂μ := by
      simp_rw [← dotProductCLM''_apply]
      exact (dotProductCLM'' c).integral_comp_comm hint_err
    rw [hdot, integral_errOpenLoopState_eq_zero μ F G K xHat₀ x₀' x₀'' w' w''
      hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean hw''_mean k, dotProduct_zero]
  rw [hrew, variance_add_const herr_lp.aestronglyMeasurable,
    variance_eq_integral herr_lp.aemeasurable, herr_mean]
  simpa using herr_sq

/-- Scalar projection variance identity for the printed covariance recursion $\Sigma''_k$ on
$k \le 2$: $\mathrm{Var}(c^T x''_k) = c^T \Sigma''_k c$. -/
theorem variance_dotProduct_openLoopState_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (cov0 : Matrix nx nx ℝ) {covW : Matrix nx nx ℝ} (hcovW_symm : covW.IsSymm)
    (xHat₀ x₀' : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw''_mean : ∀ t, ∫ ω, w'' ω t ∂μ = 0)
    (hx₀''_mem : ∀ c : nx → ℝ, MemLp (fun ω ↦ c ⬝ᵥ (x₀'' ω - xHat₀)) 2 μ)
    (hx₀''_cov : ∀ c : nx → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c))
    (hw'_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω t) 2 μ)
    (hw'_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (hw''_mem : ∀ (t : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w'' ω t) 2 μ)
    (hw''_cov : ∀ (t : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w'' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr_Cw' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w' ω k) ∂μ = 0)
    (huncorr_Xw' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
        (b ⬝ᵥ w' ω k) ∂μ = 0)
    (huncorr_Xw'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) *
        (b ⬝ᵥ w'' ω k) ∂μ = 0)
    (huncorr_Cw'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) k) * (b ⬝ᵥ w'' ω k) ∂μ = 0)
    (huncorr_w'w'' : ∀ (k : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ w' ω k) * (b ⬝ᵥ w'' ω k) ∂μ = 0)
    {k : ℕ} (hk : k ≤ 2) (c : nx → ℝ) :
    variance
        (fun ω ↦ c ⬝ᵥ openLoopState (linearDynamics F G)
          (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
          (x₀'' ω) (w'' ω) k) μ =
      c ⬝ᵥ (covOpenLoopState F G K cov0 covW k *ᵥ c) := by
  rw [variance_dotProduct_openLoopState_eq_exact μ F G K cov0 hcovW_symm xHat₀ x₀' x₀'' w' w''
      hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean hw''_mean
      hx₀''_mem hx₀''_cov hw'_mem hw'_cov hw''_mem hw''_cov
      huncorr_Cw' huncorr_Xw' huncorr_Xw'' huncorr_Cw'' huncorr_w'w'' k c,
    covOpenLoopStateExact_eq_of_le_two F G K cov0 covW hk]

end VarianceIdentities

end CovarianceRecursions

end Papers.arxiv_2303_00873
