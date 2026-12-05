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

public import Papers.arxiv_2303_00873.CandidateState
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Linear State-Space Trajectories and Mean-Error Decomposition

This module formalizes the linear state-space dynamics, closed-loop transition matrix
$F_K = F + G K$, impulse-response matrix $\Psi_{k-1}$, explicit trajectory expansions, and the
mean-error decomposition with integrability and expectation identities from Section 5.1 of Ramadan,
Bitmead, and Huang (`arXiv:2303.00873v1`).

## Main declarations

- `Papers.«arxiv-2303.00873».linearDynamics`, `Papers.«arxiv-2303.00873».closedLoopMatrix`,
  `Papers.«arxiv-2303.00873».psiMatrix`, `Papers.«arxiv-2303.00873».psiMatrix_succ`: linear
  state-space dynamics $x_{k+1} = F x_k + G u_k + w_k$, closed-loop transition matrix
  $F_K = F + G K$, and impulse-response matrix $\Psi_{k-1}$.
- `Papers.«arxiv-2303.00873».closedLoopState_linear_eq`,
  `Papers.«arxiv-2303.00873».openLoopState_linear_eq`: explicit affine trajectory expansions of
  $x'_k$ and $x''_k$.
- `Papers.«arxiv-2303.00873».meanClosedLoopState`, `Papers.«arxiv-2303.00873».meanOpenLoopState`,
  `Papers.«arxiv-2303.00873».errClosedLoopState`, `Papers.«arxiv-2303.00873».errOpenLoopState`:
  mean trajectories $\hat{x}'_k, \hat{x}''_k$ and error processes $\tilde{x}'_k, \tilde{x}''_k$.
- `Papers.«arxiv-2303.00873».integrable_closedLoopState`,
  `Papers.«arxiv-2303.00873».integrable_openLoopState`,
  `Papers.«arxiv-2303.00873».integral_closedLoopState_eq_mean`,
  `Papers.«arxiv-2303.00873».integral_openLoopState_eq_mean`: integrability and expectation
  identities $\mathbb{E}[x'_k] = \hat{x}'_k$ and $\mathbb{E}[x''_k] = \hat{x}''_k$.

## Source correspondence

- `SE4MPC.tex`, `\label{Section:LinearPolyhedron}`:
  - `\label{LinSys}`: `linearDynamics`.
  - `\label{x_k'defLinear}`, `\label{x_k''defLinear}`, `\label{linear'}`, `\label{linear''}`:
    `closedLoopMatrix`, `psiMatrix`, `psiMatrix_succ`, `closedLoopState_linear_eq`,
    `openLoopState_linear_eq`.
  - `\label{means}`: `meanClosedLoopState`, `meanOpenLoopState`, `errClosedLoopState`,
    `errOpenLoopState`, `integral_closedLoopState_eq_mean`, `integral_openLoopState_eq_mean`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2303_00873

section PrivateHelpers

private lemma integrable_mulVec_traj {Ω m nx : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype m] [Fintype nx] (M : Matrix m nx ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    Integrable (fun ω ↦ M *ᵥ v ω) μ :=
  M.mulVecLin.toContinuousLinearMap.integrable_comp hv

private lemma integral_mulVec_traj {Ω m nx : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype m] [Fintype nx] (M : Matrix m nx ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    ∫ ω, M *ᵥ v ω ∂μ = M *ᵥ ∫ ω, v ω ∂μ :=
  M.mulVecLin.toContinuousLinearMap.integral_comp_comm hv

end PrivateHelpers

/-! ### Linear dynamics, impulse-response matrix, and trajectory expansions -/

section LinearDynamics

variable {nx nu : Type*}

/-- Discrete-time linear state dynamics $x_{k+1} = F x_k + G u_k + w_k$. -/
def linearDynamics [Fintype nx] [Fintype nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (x : nx → ℝ) (u : nu → ℝ) (w : nx → ℝ) : nx → ℝ :=
  F *ᵥ x + G *ᵥ u + w

/-- Definitional formula for `linearDynamics`. -/
theorem linearDynamics_def [Fintype nx] [Fintype nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (x : nx → ℝ) (u : nu → ℝ) (w : nx → ℝ) :
    linearDynamics F G x u w = F *ᵥ x + G *ᵥ u + w := by
  simp [linearDynamics]

/-- Coordinate evaluation of `linearDynamics`. -/
@[simp, grind =]
lemma linearDynamics_apply [Fintype nx] [Fintype nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (x : nx → ℝ) (u : nu → ℝ) (w : nx → ℝ) (i : nx) :
    linearDynamics F G x u w i = (F *ᵥ x + G *ᵥ u + w) i := by
  simp [linearDynamics]

/-- Closed-loop state transition matrix $F_K = F + G K$ under linear feedback $u_k = K x_k$. -/
def closedLoopMatrix [Fintype nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) :
    Matrix nx nx ℝ :=
  F + G * K

/-- Definitional formula for `closedLoopMatrix`. -/
theorem closedLoopMatrix_def [Fintype nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) :
    closedLoopMatrix F G K = F + G * K := by
  simp [closedLoopMatrix]

/-- Entrywise evaluation of `closedLoopMatrix`. -/
@[simp, grind =]
lemma closedLoopMatrix_apply [Fintype nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (i j : nx) :
    closedLoopMatrix F G K i j = (F + G * K) i j := by
  simp [closedLoopMatrix]

/-- Under linear state feedback $u = K x$, one step of `linearDynamics` equals $F_K x + w$. -/
lemma linearDynamics_mulVec [Fintype nx] [Fintype nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x w : nx → ℝ) :
    linearDynamics F G x (K *ᵥ x) w = closedLoopMatrix F G K *ᵥ x + w := by
  simp [linearDynamics, closedLoopMatrix, Matrix.add_mulVec, Matrix.mulVec_mulVec]

end LinearDynamics

section LinearTrajectories

variable {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- Impulse-response coupling matrix $\Psi_{k-1} = \sum_{h=0}^{k-1} F^h G K F_K^{k-1-h}$
(with $\Psi_{-1} = 0$ at $k = 0$) mapping $x'_0$ to the open-loop-controlled state $x''_k$. -/
def psiMatrix (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) (k : ℕ) :
    Matrix nx nx ℝ :=
  ∑ h ∈ Finset.range k, F ^ h * G * K * (closedLoopMatrix F G K) ^ (k - 1 - h)

/-- Definitional sum formula for `psiMatrix`. -/
theorem psiMatrix_def (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) (k : ℕ) :
    psiMatrix F G K k =
      ∑ h ∈ Finset.range k, F ^ h * G * K * (closedLoopMatrix F G K) ^ (k - 1 - h) := by
  simp [psiMatrix]

/-- At $k = 0$, `psiMatrix` vanishes ($\Psi_{-1} = 0$). -/
@[simp, grind =]
lemma psiMatrix_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) :
    psiMatrix F G K 0 = 0 := by
  simp [psiMatrix]

/-- One-step recursion $\Psi_k = F \Psi_{k-1} + G K F_K^k$ for `psiMatrix`. -/
theorem psiMatrix_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) (k : ℕ) :
    psiMatrix F G K (k + 1) =
      F * psiMatrix F G K k + G * K * (closedLoopMatrix F G K) ^ k := by
  rw [psiMatrix_def, psiMatrix_def, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, Nat.sub_zero, Nat.add_sub_cancel_right, Matrix.one_mul]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hsub : k - (h + 1) = k - 1 - h := by omega
  rw [pow_succ', hsub]
  simp only [Matrix.mul_assoc]

/-- **Explicit closed-loop trajectory expansion**:
$x'_k = F_K^k x'_0 + \sum_{p=0}^{k-1} F_K^p w'_{k-1-p}$. -/
theorem closedLoopState_linear_eq (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) :
    closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' w' k =
      (closedLoopMatrix F G K) ^ k *ᵥ x₀' +
        ∑ p ∈ Finset.range k, (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 1 - p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [closedLoopState_succ, linearDynamics_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_sum,
      Matrix.mulVec_mulVec, ← pow_succ', add_assoc]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Matrix.one_mulVec, Nat.sub_zero, Nat.add_sub_cancel_right]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub : k - 1 - p = k - (p + 1) := by omega
    rw [Matrix.mulVec_mulVec, ← pow_succ', hsub]

/-- **Explicit open-loop-controlled trajectory expansion**:
$x''_k = F^k x''_0 + \sum_{j=0}^{k-1} F^j w''_{k-1-j} + \Psi_{k-1} x'_0 +
\sum_{h=0}^{k-1} F^h G K \sum_{p=0}^{k-h-2} F_K^p w'_{k-h-2-p}$. -/
theorem openLoopState_linear_eq (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) :
    openLoopState (linearDynamics F G)
        (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' w' t)
        x₀'' w'' k =
      F ^ k *ᵥ x₀'' +
        ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' (k - 1 - j) +
        psiMatrix F G K k *ᵥ x₀' +
        ∑ h ∈ Finset.range k,
          F ^ h *ᵥ (G *ᵥ (K *ᵥ
            ∑ p ∈ Finset.range (k - 1 - h),
              (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 2 - h - p))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [openLoopState_succ, linearDynamics_def, ih, closedLoopState_linear_eq]
    simp only [Matrix.mulVec_add]
    have h1 : F *ᵥ (F ^ k *ᵥ x₀'') = F ^ (k + 1) *ᵥ x₀'' := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    have hFsum1 :
        F *ᵥ ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' (k - 1 - j) =
          ∑ j ∈ Finset.range k, (F * F ^ j) *ᵥ w'' (k - 1 - j) := by
      simp only [Matrix.mulVec_sum, Matrix.mulVec_mulVec]
    have hFsum2 :
        F *ᵥ ∑ h ∈ Finset.range k,
            F ^ h *ᵥ (G *ᵥ (K *ᵥ
              ∑ p ∈ Finset.range (k - 1 - h),
                (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 2 - h - p))) =
          ∑ h ∈ Finset.range k,
            (F * F ^ h) *ᵥ (G *ᵥ (K *ᵥ
              ∑ p ∈ Finset.range (k - 1 - h),
                (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 2 - h - p))) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.mulVec_mulVec]
    have h2 :
        (∑ j ∈ Finset.range k, (F * F ^ j) *ᵥ w'' (k - 1 - j)) + w'' k =
          ∑ j ∈ Finset.range (k + 1), F ^ j *ᵥ w'' (k + 1 - 1 - j) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mulVec, Nat.add_sub_cancel_right, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : k - 1 - j = k - (j + 1) := by omega
      rw [← pow_succ', hsub]
    have h3 :
        F *ᵥ (psiMatrix F G K k *ᵥ x₀') +
            G *ᵥ (K *ᵥ ((closedLoopMatrix F G K) ^ k *ᵥ x₀')) =
          psiMatrix F G K (k + 1) *ᵥ x₀' := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.add_mulVec, psiMatrix_succ, Matrix.mul_assoc]
    have h4 :
        (∑ h ∈ Finset.range k,
            (F * F ^ h) *ᵥ (G *ᵥ (K *ᵥ
              ∑ p ∈ Finset.range (k - 1 - h),
                (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 2 - h - p)))) +
          G *ᵥ (K *ᵥ ∑ p ∈ Finset.range k, (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 1 - p)) =
          ∑ h ∈ Finset.range (k + 1),
            F ^ h *ᵥ (G *ᵥ (K *ᵥ
              ∑ p ∈ Finset.range (k + 1 - 1 - h),
                (closedLoopMatrix F G K) ^ p *ᵥ w' (k + 1 - 2 - h - p))) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mulVec, Nat.add_sub_cancel_right, Nat.sub_zero]
      have hsub : k + 1 - 2 = k - 1 := by omega
      rw [hsub]
      congr 1
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hsub1 : k - 1 - h = k - (h + 1) := by omega
      have hsub2 : k - 2 - h = k - 1 - (h + 1) := by omega
      rw [← pow_succ', hsub1, hsub2]
    rw [hFsum1, hFsum2, h1]
    calc
      F ^ (k + 1) *ᵥ x₀'' + (∑ j ∈ Finset.range k, (F * F ^ j) *ᵥ w'' (k - 1 - j)) +
          F *ᵥ (psiMatrix F G K k *ᵥ x₀') +
          (∑ h ∈ Finset.range k,
            (F * F ^ h) *ᵥ (G *ᵥ (K *ᵥ
              ∑ p ∈ Finset.range (k - 1 - h),
                (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 2 - h - p)))) +
          (G *ᵥ (K *ᵥ ((closedLoopMatrix F G K) ^ k *ᵥ x₀')) +
            G *ᵥ (K *ᵥ ∑ p ∈ Finset.range k, (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 1 - p))) +
          w'' k
        = F ^ (k + 1) *ᵥ x₀'' +
            ((∑ j ∈ Finset.range k, (F * F ^ j) *ᵥ w'' (k - 1 - j)) + w'' k) +
            (F *ᵥ (psiMatrix F G K k *ᵥ x₀') +
              G *ᵥ (K *ᵥ ((closedLoopMatrix F G K) ^ k *ᵥ x₀'))) +
            ((∑ h ∈ Finset.range k,
                (F * F ^ h) *ᵥ (G *ᵥ (K *ᵥ
                  ∑ p ∈ Finset.range (k - 1 - h),
                    (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 2 - h - p)))) +
              G *ᵥ (K *ᵥ
                ∑ p ∈ Finset.range k, (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 1 - p))) := by
            abel
      _ = _ := by rw [h2, h3, h4]

end LinearTrajectories

/-! ### Mean trajectories and zero-mean error decomposition -/

section MeanAndErrorDecomposition

variable {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- Mean closed-loop trajectory $\hat{x}'_k = F_K^k x'_0$. -/
def meanClosedLoopState (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (k : ℕ) : nx → ℝ :=
  (closedLoopMatrix F G K) ^ k *ᵥ x₀'

/-- Definitional formula for `meanClosedLoopState`. -/
theorem meanClosedLoopState_def (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (k : ℕ) :
    meanClosedLoopState F G K x₀' k = (closedLoopMatrix F G K) ^ k *ᵥ x₀' := by
  simp [meanClosedLoopState]

/-- At $k = 0$, `meanClosedLoopState` equals $x'_0$. -/
@[simp, grind =]
lemma meanClosedLoopState_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) :
    meanClosedLoopState F G K x₀' 0 = x₀' := by
  simp [meanClosedLoopState]

/-- One-step recursion $\hat{x}'_{k+1} = F_K \hat{x}'_k$ for `meanClosedLoopState`. -/
@[simp, grind =]
lemma meanClosedLoopState_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (k : ℕ) :
    meanClosedLoopState F G K x₀' (k + 1) =
      closedLoopMatrix F G K *ᵥ meanClosedLoopState F G K x₀' k := by
  simp [meanClosedLoopState, pow_succ', Matrix.mulVec_mulVec]

/-- Mean open-loop-controlled trajectory $\hat{x}''_k = F^k \hat{x}''_0 + \Psi_{k-1} x'_0$. -/
def meanOpenLoopState (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ) (k : ℕ) : nx → ℝ :=
  F ^ k *ᵥ xHat₀ + psiMatrix F G K k *ᵥ x₀'

/-- Definitional formula for `meanOpenLoopState`. -/
theorem meanOpenLoopState_def (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ) (k : ℕ) :
    meanOpenLoopState F G K xHat₀ x₀' k = F ^ k *ᵥ xHat₀ + psiMatrix F G K k *ᵥ x₀' := by
  simp [meanOpenLoopState]

/-- At $k = 0$, `meanOpenLoopState` equals $\hat{x}''_0$. -/
@[simp, grind =]
lemma meanOpenLoopState_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ) :
    meanOpenLoopState F G K xHat₀ x₀' 0 = xHat₀ := by
  simp [meanOpenLoopState]

/-- One-step recursion $\hat{x}''_{k+1} = F \hat{x}''_k + G K \hat{x}'_k$ for
`meanOpenLoopState`. -/
@[simp, grind =]
lemma meanOpenLoopState_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ) (k : ℕ) :
    meanOpenLoopState F G K xHat₀ x₀' (k + 1) =
      F *ᵥ meanOpenLoopState F G K xHat₀ x₀' k +
        G *ᵥ (K *ᵥ meanClosedLoopState F G K x₀' k) := by
  simp only [meanOpenLoopState, meanClosedLoopState, psiMatrix_succ, pow_succ',
    Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Closed-loop trajectory error $\tilde{x}'_k = x'_k - \hat{x}'_k$. -/
def errClosedLoopState (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) : nx → ℝ :=
  closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' w' k -
    meanClosedLoopState F G K x₀' k

/-- Definitional formula for `errClosedLoopState`. -/
theorem errClosedLoopState_def (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) :
    errClosedLoopState F G K x₀' w' k =
      closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' w' k -
        meanClosedLoopState F G K x₀' k := by
  simp [errClosedLoopState]

/-- At $k = 0$, the closed-loop error vanishes: $\tilde{x}'_0 = 0$. -/
@[simp, grind =]
lemma errClosedLoopState_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) :
    errClosedLoopState F G K x₀' w' 0 = 0 := by
  simp [errClosedLoopState]

/-- One-step recursion $\tilde{x}'_{k+1} = F_K \tilde{x}'_k + w'_k$ for `errClosedLoopState`. -/
@[simp, grind =]
lemma errClosedLoopState_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) :
    errClosedLoopState F G K x₀' w' (k + 1) =
      closedLoopMatrix F G K *ᵥ errClosedLoopState F G K x₀' w' k + w' k := by
  simp only [errClosedLoopState, closedLoopState_succ, linearDynamics_mulVec,
    meanClosedLoopState_succ, Matrix.mulVec_sub]
  abel

/-- Explicit disturbance-only formula $\tilde{x}'_k = \sum_{p=0}^{k-1} F_K^p w'_{k-1-p}$. -/
theorem errClosedLoopState_eq (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) :
    errClosedLoopState F G K x₀' w' k =
      ∑ p ∈ Finset.range k, (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 1 - p) := by
  rw [errClosedLoopState_def, closedLoopState_linear_eq, meanClosedLoopState_def,
    add_sub_cancel_left]

/-- `errClosedLoopState` is independent of the candidate initial state $x'_0$. -/
theorem errClosedLoopState_congr_x₀ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' y₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) :
    errClosedLoopState F G K x₀' w' k = errClosedLoopState F G K y₀' w' k := by
  rw [errClosedLoopState_eq, errClosedLoopState_eq]

/-- Decomposition $x'_k = \hat{x}'_k + \tilde{x}'_k$. -/
theorem closedLoopState_eq_mean_add_err (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) :
    closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' w' k =
      meanClosedLoopState F G K x₀' k + errClosedLoopState F G K x₀' w' k := by
  rw [errClosedLoopState_def, add_sub_cancel]

/-- Open-loop-controlled trajectory error $\tilde{x}''_k = x''_k - \hat{x}''_k$. -/
def errOpenLoopState (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) : nx → ℝ :=
  openLoopState (linearDynamics F G)
      (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' w' t) x₀'' w'' k -
    meanOpenLoopState F G K xHat₀ x₀' k

/-- Definitional formula for `errOpenLoopState`. -/
theorem errOpenLoopState_def (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) :
    errOpenLoopState F G K xHat₀ x₀' x₀'' w' w'' k =
      openLoopState (linearDynamics F G)
          (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' w' t)
          x₀'' w'' k -
        meanOpenLoopState F G K xHat₀ x₀' k := by
  simp [errOpenLoopState]

/-- Initial open-loop-controlled error $\tilde{x}''_0 = x''_0 - \hat{x}''_0$. -/
@[simp, grind =]
lemma errOpenLoopState_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) :
    errOpenLoopState F G K xHat₀ x₀' x₀'' w' w'' 0 = x₀'' - xHat₀ := by
  simp [errOpenLoopState]

/-- One-step recursion $\tilde{x}''_{k+1} = F \tilde{x}''_k + G K \tilde{x}'_k + w''_k$
for `errOpenLoopState`. -/
@[simp, grind =]
lemma errOpenLoopState_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) :
    errOpenLoopState F G K xHat₀ x₀' x₀'' w' w'' (k + 1) =
      F *ᵥ errOpenLoopState F G K xHat₀ x₀' x₀'' w' w'' k +
        (G * K) *ᵥ errClosedLoopState F G K x₀' w' k + w'' k := by
  simp only [errOpenLoopState, errClosedLoopState, openLoopState_succ, linearDynamics_def,
    meanOpenLoopState_succ, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

/-- Explicit disturbance-and-initial-error formula for $\tilde{x}''_k$. -/
theorem errOpenLoopState_eq (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) :
    errOpenLoopState F G K xHat₀ x₀' x₀'' w' w'' k =
      F ^ k *ᵥ (x₀'' - xHat₀) +
        ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' (k - 1 - j) +
        ∑ h ∈ Finset.range k,
          F ^ h *ᵥ (G *ᵥ (K *ᵥ
            ∑ p ∈ Finset.range (k - 1 - h),
              (closedLoopMatrix F G K) ^ p *ᵥ w' (k - 2 - h - p))) := by
  rw [errOpenLoopState_def, openLoopState_linear_eq, meanOpenLoopState_def, Matrix.mulVec_sub]
  abel

/-- `errOpenLoopState` is independent of the candidate initial state $x'_0$. -/
theorem errOpenLoopState_congr_x₀ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' y₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) :
    errOpenLoopState F G K xHat₀ x₀' x₀'' w' w'' k =
      errOpenLoopState F G K xHat₀ y₀' x₀'' w' w'' k := by
  rw [errOpenLoopState_eq, errOpenLoopState_eq]

/-- Decomposition $x''_k = \hat{x}''_k + \tilde{x}''_k$. -/
theorem openLoopState_eq_mean_add_err (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) :
    openLoopState (linearDynamics F G)
        (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' w' t)
        x₀'' w'' k =
      meanOpenLoopState F G K xHat₀ x₀' k +
        errOpenLoopState F G K xHat₀ x₀' x₀'' w' w'' k := by
  rw [errOpenLoopState_def, add_sub_cancel]

section Expectations

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Integrability of the closed-loop trajectory error $\tilde{x}'_k$ when $\{w'_t\}$ is
integrable. -/
theorem integrable_errClosedLoopState (μ : Measure Ω)
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) (x₀' : nx → ℝ)
    {w' : Ω → ℕ → nx → ℝ} (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ) (k : ℕ) :
    Integrable (fun ω ↦ errClosedLoopState F G K x₀' (w' ω) k) μ := by
  have hrew : (fun ω ↦ errClosedLoopState F G K x₀' (w' ω) k) =
      fun ω ↦ ∑ p ∈ Finset.range k, (closedLoopMatrix F G K) ^ p *ᵥ w' ω (k - 1 - p) := by
    funext ω; exact errClosedLoopState_eq F G K x₀' (w' ω) k
  rw [hrew]
  exact integrable_finsetSum _ fun p _ ↦ integrable_mulVec_traj _ (hw'_int _)

omit [DecidableEq nx] in
/-- Integrability of the closed-loop state trajectory $x'_k$ when $\{w'_t\}$ is integrable. -/
theorem integrable_closedLoopState (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) (x₀' : nx → ℝ)
    {w' : Ω → ℕ → nx → ℝ} (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ) (k : ℕ) :
    Integrable (fun ω ↦ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k)
      μ := by
  classical
  have hrew :
      (fun ω ↦ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k) =
      fun ω ↦ meanClosedLoopState F G K x₀' k + errClosedLoopState F G K x₀' (w' ω) k := by
    funext ω; exact closedLoopState_eq_mean_add_err F G K x₀' (w' ω) k
  rw [hrew]
  exact (integrable_const _).add (integrable_errClosedLoopState μ F G K x₀' hw'_int k)

/-- Integrability of the open-loop-controlled trajectory error $\tilde{x}''_k$ when $x''_0$,
$\{w'_t\}$, and $\{w''_t\}$ are integrable. -/
theorem integrable_errOpenLoopState (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (xHat₀ x₀' : nx → ℝ) {x₀'' : Ω → nx → ℝ} {w' w'' : Ω → ℕ → nx → ℝ}
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ) (k : ℕ) :
    Integrable (fun ω ↦ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) μ := by
  have hrew : (fun ω ↦ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) =
      fun ω ↦
        F ^ k *ᵥ (x₀'' ω - xHat₀) +
          ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' ω (k - 1 - j) +
          ∑ h ∈ Finset.range k,
            F ^ h *ᵥ (G *ᵥ (K *ᵥ
              ∑ p ∈ Finset.range (k - 1 - h),
                (closedLoopMatrix F G K) ^ p *ᵥ w' ω (k - 2 - h - p))) := by
    funext ω; exact errOpenLoopState_eq F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k
  rw [hrew]
  have h1 : Integrable (fun ω ↦ F ^ k *ᵥ (x₀'' ω - xHat₀)) μ :=
    integrable_mulVec_traj _ (hx₀''_int.sub (integrable_const _))
  have h2 : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' ω (k - 1 - j)) μ :=
    integrable_finsetSum _ fun j _ ↦ integrable_mulVec_traj _ (hw''_int _)
  have h12 : Integrable
      (fun ω ↦ F ^ k *ᵥ (x₀'' ω - xHat₀) + ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' ω (k - 1 - j)) μ :=
    h1.add h2
  have h3 : Integrable (fun ω ↦ ∑ h ∈ Finset.range k,
      F ^ h *ᵥ (G *ᵥ (K *ᵥ
        ∑ p ∈ Finset.range (k - 1 - h),
          (closedLoopMatrix F G K) ^ p *ᵥ w' ω (k - 2 - h - p)))) μ :=
    integrable_finsetSum _ fun h _ ↦ integrable_mulVec_traj _ (integrable_mulVec_traj _
      (integrable_mulVec_traj _ (integrable_finsetSum _ fun p _ ↦
        integrable_mulVec_traj _ (hw'_int _))))
  exact h12.add h3

omit [DecidableEq nx] in
/-- Integrability of the open-loop-controlled state trajectory $x''_k$ when $x''_0$, $\{w'_t\}$,
and $\{w''_t\}$ are integrable. -/
theorem integrable_openLoopState (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (x₀' : nx → ℝ) {x₀'' : Ω → nx → ℝ} {w' w'' : Ω → ℕ → nx → ℝ}
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ) (k : ℕ) :
    Integrable (fun ω ↦
      openLoopState (linearDynamics F G)
        (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
        (x₀'' ω) (w'' ω) k) μ := by
  classical
  have hrew :
      (fun ω ↦ openLoopState (linearDynamics F G)
        (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
        (x₀'' ω) (w'' ω) k) =
      fun ω ↦ meanOpenLoopState F G K 0 x₀' k +
        errOpenLoopState F G K 0 x₀' (x₀'' ω) (w' ω) (w'' ω) k := by
    funext ω; exact openLoopState_eq_mean_add_err F G K 0 x₀' (x₀'' ω) (w' ω) (w'' ω) k
  rw [hrew]
  exact (integrable_const _).add
    (integrable_errOpenLoopState μ F G K 0 x₀' hx₀''_int hw'_int hw''_int k)

/-- When $\{w'_k\}$ is zero-mean, $\mathbb{E}[\tilde{x}'_k] = 0$. -/
theorem integral_errClosedLoopState_eq_zero (μ : Measure Ω)
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) (x₀' : nx → ℝ)
    (w' : Ω → ℕ → nx → ℝ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0) (k : ℕ) :
    ∫ ω, errClosedLoopState F G K x₀' (w' ω) k ∂μ = 0 := by
  have hrew : (fun ω ↦ errClosedLoopState F G K x₀' (w' ω) k) =
      fun ω ↦ ∑ p ∈ Finset.range k, (closedLoopMatrix F G K) ^ p *ᵥ w' ω (k - 1 - p) := by
    funext ω; exact errClosedLoopState_eq F G K x₀' (w' ω) k
  rw [hrew, integral_finsetSum _ fun p _ ↦ integrable_mulVec_traj _ (hw'_int _)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_mulVec_traj _ (hw'_int _), hw'_mean, Matrix.mulVec_zero]

/-- When $\{w'_k\}$ is zero-mean, $\mathbb{E}[x'_k] = \hat{x}'_k$. -/
theorem integral_closedLoopState_eq_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) (x₀' : nx → ℝ)
    (w' : Ω → ℕ → nx → ℝ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0) (k : ℕ) :
    ∫ ω, closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k ∂μ =
      meanClosedLoopState F G K x₀' k := by
  have hrew : (fun ω ↦ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k) =
      fun ω ↦ meanClosedLoopState F G K x₀' k + errClosedLoopState F G K x₀' (w' ω) k := by
    funext ω; exact closedLoopState_eq_mean_add_err F G K x₀' (w' ω) k
  rw [hrew, integral_add (integrable_const _) (integrable_errClosedLoopState μ F G K x₀' hw'_int k),
    integral_const, probReal_univ, one_smul,
    integral_errClosedLoopState_eq_zero μ F G K x₀' w' hw'_int hw'_mean k, add_zero]

/-- When $\mathbb{E}[x''_0] = \hat{x}''_0$ and $\{w'_k\}, \{w''_k\}$ are zero-mean,
$\mathbb{E}[\tilde{x}''_k] = 0$. -/
theorem integral_errOpenLoopState_eq_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (xHat₀ x₀' : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw''_mean : ∀ t, ∫ ω, w'' ω t ∂μ = 0) (k : ℕ) :
    ∫ ω, errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k ∂μ = 0 := by
  have hrew : (fun ω ↦ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) =
      fun ω ↦
        F ^ k *ᵥ (x₀'' ω - xHat₀) +
          ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' ω (k - 1 - j) +
          ∑ h ∈ Finset.range k,
            F ^ h *ᵥ (G *ᵥ (K *ᵥ
              ∑ p ∈ Finset.range (k - 1 - h),
                (closedLoopMatrix F G K) ^ p *ᵥ w' ω (k - 2 - h - p))) := by
    funext ω; exact errOpenLoopState_eq F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k
  have hint1 : Integrable (fun ω ↦ F ^ k *ᵥ (x₀'' ω - xHat₀)) μ :=
    integrable_mulVec_traj _ (hx₀''_int.sub (integrable_const _))
  have hint2 : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' ω (k - 1 - j)) μ :=
    integrable_finsetSum _ fun j _ ↦ integrable_mulVec_traj _ (hw''_int _)
  have hint12 : Integrable
      (fun ω ↦ F ^ k *ᵥ (x₀'' ω - xHat₀) + ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' ω (k - 1 - j)) μ :=
    hint1.add hint2
  have hint3 : Integrable (fun ω ↦ ∑ h ∈ Finset.range k,
      F ^ h *ᵥ (G *ᵥ (K *ᵥ
        ∑ p ∈ Finset.range (k - 1 - h),
          (closedLoopMatrix F G K) ^ p *ᵥ w' ω (k - 2 - h - p)))) μ :=
    integrable_finsetSum _ fun h _ ↦ integrable_mulVec_traj _ (integrable_mulVec_traj _
      (integrable_mulVec_traj _ (integrable_finsetSum _ fun p _ ↦
        integrable_mulVec_traj _ (hw'_int _))))
  rw [hrew, integral_add hint12 hint3, integral_add hint1 hint2]
  have ht1 : ∫ ω, F ^ k *ᵥ (x₀'' ω - xHat₀) ∂μ = 0 := by
    have hsub_int : Integrable (fun ω ↦ x₀'' ω - xHat₀) μ := hx₀''_int.sub (integrable_const _)
    rw [integral_mulVec_traj _ hsub_int, integral_sub hx₀''_int (integrable_const _),
      hx₀''_mean, integral_const, probReal_univ, one_smul, sub_self, Matrix.mulVec_zero]
  have ht2 : ∫ ω, ∑ j ∈ Finset.range k, F ^ j *ᵥ w'' ω (k - 1 - j) ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_mulVec_traj _ (hw''_int _)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_mulVec_traj _ (hw''_int _), hw''_mean, Matrix.mulVec_zero]
  have ht3 : ∫ ω, ∑ h ∈ Finset.range k,
      F ^ h *ᵥ (G *ᵥ (K *ᵥ
        ∑ p ∈ Finset.range (k - 1 - h),
          (closedLoopMatrix F G K) ^ p *ᵥ w' ω (k - 2 - h - p))) ∂μ = 0 := by
    rw [integral_finsetSum _ fun h _ ↦ integrable_mulVec_traj _ (integrable_mulVec_traj _
      (integrable_mulVec_traj _ (integrable_finsetSum _ fun p _ ↦
        integrable_mulVec_traj _ (hw'_int _))))]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [integral_mulVec_traj _ (integrable_mulVec_traj _ (integrable_mulVec_traj _
          (integrable_finsetSum _ fun p _ ↦ integrable_mulVec_traj _ (hw'_int _)))),
      integral_mulVec_traj _ (integrable_mulVec_traj _
          (integrable_finsetSum _ fun p _ ↦ integrable_mulVec_traj _ (hw'_int _))),
      integral_mulVec_traj _
          (integrable_finsetSum _ fun p _ ↦ integrable_mulVec_traj _ (hw'_int _)),
      integral_finsetSum _ fun p _ ↦ integrable_mulVec_traj _ (hw'_int _)]
    have hzero : (∑ p ∈ Finset.range (k - 1 - h),
        ∫ ω, (closedLoopMatrix F G K) ^ p *ᵥ w' ω (k - 2 - h - p) ∂μ) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_mulVec_traj _ (hw'_int _), hw'_mean, Matrix.mulVec_zero]
    rw [hzero, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rw [ht1, ht2, ht3, add_zero, add_zero]

/-- When $\mathbb{E}[x''_0] = \hat{x}''_0$ and $\{w'_k\}, \{w''_k\}$ are zero-mean,
$\mathbb{E}[x''_k] = \hat{x}''_k$. -/
theorem integral_openLoopState_eq_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (xHat₀ x₀' : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw''_mean : ∀ t, ∫ ω, w'' ω t ∂μ = 0) (k : ℕ) :
    ∫ ω, openLoopState (linearDynamics F G)
        (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
        (x₀'' ω) (w'' ω) k ∂μ =
      meanOpenLoopState F G K xHat₀ x₀' k := by
  have hrew :
      (fun ω ↦ openLoopState (linearDynamics F G)
        (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
        (x₀'' ω) (w'' ω) k) =
      fun ω ↦ meanOpenLoopState F G K xHat₀ x₀' k +
        errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k := by
    funext ω; exact openLoopState_eq_mean_add_err F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k
  rw [hrew, integral_add (integrable_const _)
      (integrable_errOpenLoopState μ F G K xHat₀ x₀' hx₀''_int hw'_int hw''_int k),
    integral_const, probReal_univ, one_smul,
    integral_errOpenLoopState_eq_zero μ F G K xHat₀ x₀' x₀'' w' w''
      hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean hw''_mean k,
    add_zero]

end Expectations

end MeanAndErrorDecomposition

end Papers.arxiv_2303_00873
