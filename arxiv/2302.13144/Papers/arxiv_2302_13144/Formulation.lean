module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.Optimization.Control.Riccati.Perturbation

/-!
# Section 2.1 Preliminaries: Closed-Loop Dynamics and Infinite-Horizon LQR

Formalization of Section 2.1 (Infinite-Horizon LQR) of Xiangyuan Zhang and Tamer Başar,
*"Revisiting LQR Control from the Perspective of Receding-Horizon Policy Gradient"*
(`arXiv:2302.13144`; the infinite-horizon policy-gradient optimization landscape and vanilla
gradient-descent convergence in Section 2.1 are formalized in
`Papers.arxiv_2302_13144.InfiniteHorizonLandscape` and
`Papers.arxiv_2302_13144.InfiniteHorizonDescent`, and finite-horizon LQR preliminaries are
formalized in `Papers.arxiv_2302_13144.FiniteHorizonFormulation`):
1. **Closed-loop linear dynamics**: time-varying and stationary closed-loop state trajectories and
   equivalence with `Matrix.controlTrajectory`.
2. **Infinite-horizon LQR**: stabilizing policies, closed-loop Lyapunov matrix, deterministic and
   stochastic costs, unique positive-definite stabilizing ARE solution, and global optimality.

## Main declarations

- `Papers.arxiv_2302_13144.closedLoopStateTV`,
  `Papers.arxiv_2302_13144.timeVaryingFeedbackControl`,
  `Papers.arxiv_2302_13144.closedLoopStateTV_memLp`,
  `Papers.arxiv_2302_13144.integrable_quad_closedLoopStateTV`,
  `Papers.arxiv_2302_13144.closedLoopState`, `Papers.arxiv_2302_13144.stabilizingPolicies`,
  `Papers.arxiv_2302_13144.closedLoopLyap`, `Papers.arxiv_2302_13144.infLqrCost`,
  `Papers.arxiv_2302_13144.infLqrStochasticCost`,
  `Papers.arxiv_2302_13144.infLqrStochasticCost_eq_infLqrCost`,
  `Papers.arxiv_2302_13144.existsUnique_infOptRiccati`,
  `Papers.arxiv_2302_13144.infLqrCost_opt_eq`, `Papers.arxiv_2302_13144.infLqrCost_opt_le`,
  `Papers.arxiv_2302_13144.infLqrCost_eq_opt_iff`.

## Source correspondence

In `formulation.tex` (`arXiv:2302.13144`, Section 2.1):
- `\label{eqn:inf_LQR_dynamics}`: `closedLoopStateTV`, `timeVaryingFeedbackControl`,
  `controlTrajectory_timeVaryingFeedbackControl_eq`, `closedLoopState`,
  `closedLoopState_eq_closedLoopStateTV`, `closedLoopState_eq_controlTrajectory`.
- `\label{eqn:ck}`, `\label{eqn:LQR}`: `stabilizingPolicies`,
  `mem_stabilizingPolicies_iff`, `mem_stabilizingPolicies_iff_spectralRadius_lt_one`,
  `closedLoopLyap`, `infLqrCost`, `infLqrCost_eq_trace_closedLoopLyap`, `infLqrStochasticCost`,
  `infLqrStochasticCost_eq_stageCost`, `infLqrStochasticCost_eq_infLqrCost`.
- `\label{eqn:infinite_lqr_gain}`, `\label{eqn:ARE}`: `existsUnique_infOptRiccati`,
  `infLqrCost_opt_eq`, `infLqrCost_opt_le`, `infLqrCost_eq_opt_iff`.

## Formalization Notes

None in Section 2.1 (see `Papers.arxiv_2302_13144.FiniteHorizonFormulation` for Section 2.2
Equation `(2.8)`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_2302_13144

/-! ### Private matrix positivity, trace, and quadratic-form helpers -/

section PrivateHelpers

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma dotProduct_neg_mulVec_self {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (x : n → ℝ) :
    (-(K *ᵥ x)) ⬝ᵥ (R *ᵥ (-(K *ᵥ x))) = x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) := by
  rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Kᵀ,
    Matrix.vecMul_transpose]

private lemma trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) :
    0 ≤ (M₁ * M₂).trace := by
  classical
  set C := CFC.sqrt M₂
  have hCsymm : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M₂)).isHermitian.isSymm.eq
  have hC : C * Cᵀ = M₂ := by rw [hCsymm]; exact CFC.sqrt_mul_sqrt_self M₂ h₂.nonneg
  have htr : (M₁ * M₂).trace = (Cᵀ * M₁ * C).trace := by
    rw [← hC, ← Matrix.mul_assoc M₁ C Cᵀ, Matrix.trace_mul_cycle]
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun i _ ↦ (posSemidef_transpose_mul_mul C h₁).diag_nonneg

private lemma eq_zero_of_posSemidef_of_trace_eq_zero {n : Type*} [Fintype n]
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (htr : N.trace = 0) : N = 0 := by
  classical
  have hdiag : ∀ i : n, N i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hN.diag_nonneg).mp
      (show (∑ k : n, N k k) = 0 from htr) i (Finset.mem_univ i)
  have hsymm : N.IsSymm := hN.isHermitian.isSymm
  ext i j
  let u : n → ℝ := Pi.single i 1
  let w : n → ℝ := Pi.single j 1
  have hquad : 0 ≤ (u + (-N i j) • w) ⬝ᵥ (N *ᵥ (u + (-N i j) • w)) := by
    simpa only [star_trivial] using hN.dotProduct_mulVec_nonneg (u + (-N i j) • w)
  have hquad_val : (u + (-N i j) • w) ⬝ᵥ (N *ᵥ (u + (-N i j) • w)) =
      N i i + (-N i j) * N j i + (-N i j) * (N i j + (-N i j) * N j j) := by
    simp only [u, w, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, Matrix.mulVec_single_one, single_dotProduct,
      Matrix.col_apply, smul_eq_mul, one_mul]
  rw [hquad_val, hdiag i, hdiag j, (hsymm.apply j i).symm] at hquad
  exact mul_self_eq_zero.mp (le_antisymm (by nlinarith) (mul_self_nonneg _))

private lemma eq_zero_of_posSemidef_of_posDef_of_trace_mul_eq_zero {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosDef)
    (htr : (M₁ * M₂).trace = 0) : M₁ = 0 := by
  classical
  set C := CFC.sqrt M₂
  have hCsymm : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M₂)).isHermitian.isSymm.eq
  have hC : C * Cᵀ = M₂ := by rw [hCsymm]; exact CFC.sqrt_mul_sqrt_self M₂ h₂.posSemidef.nonneg
  have hN_tr : (Cᵀ * M₁ * C).trace = 0 := by
    rw [← hC, ← Matrix.mul_assoc M₁ C Cᵀ, Matrix.trace_mul_cycle] at htr; exact htr
  have hN0 := eq_zero_of_posSemidef_of_trace_eq_zero (posSemidef_transpose_mul_mul C h₁) hN_tr
  have hCunit : IsUnit C := h₂.posDef_cfcSqrt.1.isUnit
  have hCtunit : IsUnit Cᵀ := by rwa [hCsymm]
  calc M₁ = 1 * M₁ * 1 := by simp
    _ = ((Cᵀ)⁻¹ * Cᵀ) * M₁ * (C * C⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hCtunit),
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hCunit)]
    _ = (Cᵀ)⁻¹ * (Cᵀ * M₁ * C) * C⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hN0]; simp

private lemma eq_zero_of_transpose_mul_mul_eq_zero {n m : Type*} [Fintype m]
    {Δ : Matrix m n ℝ} {S : Matrix m m ℝ} (hS : S.PosDef) (h : Δᵀ * S * Δ = 0) : Δ = 0 := by
  ext i j
  let col : m → ℝ := fun r ↦ Δ r j
  have hcol_quad : col ⬝ᵥ (S *ᵥ col) = 0 := by
    have hjj := congrFun (congrFun h j) j
    simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply] at hjj
    simp_rw [Finset.sum_mul, mul_assoc] at hjj; rw [Finset.sum_comm] at hjj
    simpa only [col, dotProduct, Matrix.mulVec, Finset.mul_sum] using hjj
  have hScol : S *ᵥ col = S *ᵥ (0 : m → ℝ) := by
    rw [Matrix.mulVec_zero]
    exact hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hcol_quad)
  exact congrFun (hS.mulVec_injective hScol) i

private lemma abs_dotProduct_mulVec_le {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (y : n → ℝ) :
    ‖y ⬝ᵥ (M *ᵥ y)‖ ≤ (∑ i : n, ∑ j : n, |M i j|) * (y ⬝ᵥ y) := by
  rw [Real.norm_eq_abs]
  have hexp : y ⬝ᵥ (M *ᵥ y) = ∑ i : n, ∑ j : n, M i j * (y i * y j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul]
  have h2 : 2 * |y i| * |y j| ≤ |y i| ^ 2 + |y j| ^ 2 := two_mul_le_add_sq _ _
  have hi : |y i| ^ 2 ≤ y ⬝ᵥ y := by
    rw [sq_abs]; simpa [dotProduct, sq] using
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (y k)) (Finset.mem_univ i)
  have hj : |y j| ^ 2 ≤ y ⬝ᵥ y := by
    rw [sq_abs]; simpa [dotProduct, sq] using
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (y k)) (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

end PrivateHelpers

/-! ### Section 1: Closed-Loop Linear Dynamics and Trajectories -/

section ClosedLoopDynamics

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Closed-loop discrete-time linear state trajectory $x_t$ generated by time-varying linear
state-feedback policies $K_t$ from initial state $x_0$: $x_{t+1} = (A - B K_t) x_t$. -/
def closedLoopStateTV (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => (A - B * K t) *ᵥ closedLoopStateTV A B K x₀ t

/-- Structural recursion characterization of `closedLoopStateTV`. -/
theorem closedLoopStateTV_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ)
    (x₀ : n → ℝ) :
    closedLoopStateTV A B K x₀ = Nat.rec x₀ (fun t xt ↦ (A - B * K t) *ᵥ xt) := by
  funext t; induction t with | zero => rfl | succ t ih => simp only [closedLoopStateTV, ih]

/-- Initial condition `closedLoopStateTV A B K x₀ 0 = x₀`. -/
@[simp, grind =] lemma closedLoopStateTV_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) : closedLoopStateTV A B K x₀ 0 = x₀ := rfl

/-- One-step recursion `closedLoopStateTV A B K x₀ (t + 1) = (A - B * K t) *ᵥ x_t`. -/
@[simp, grind =] lemma closedLoopStateTV_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    closedLoopStateTV A B K x₀ (t + 1) = (A - B * K t) *ᵥ closedLoopStateTV A B K x₀ t := rfl

/-- Time-varying linear state-feedback control sequence $u_t = -K_t x_t$. -/
def timeVaryingFeedbackControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) : m → ℝ :=
  -(K t *ᵥ closedLoopStateTV A B K x₀ t)

/-- Function-level definitional identity for `timeVaryingFeedbackControl`. -/
theorem timeVaryingFeedbackControl_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) :
    timeVaryingFeedbackControl A B K x₀ = fun t ↦ -(K t *ᵥ closedLoopStateTV A B K x₀ t) := rfl

/-- Pointwise evaluation of `timeVaryingFeedbackControl`. -/
@[simp, grind =] lemma timeVaryingFeedbackControl_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    timeVaryingFeedbackControl A B K x₀ t = -(K t *ᵥ closedLoopStateTV A B K x₀ t) := rfl

/-- Expanded one-step dynamics $x_{t+1} = A x_t + B u_t$ along `closedLoopStateTV` and
`timeVaryingFeedbackControl`. -/
theorem closedLoopStateTV_succ_eq_add (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    closedLoopStateTV A B K x₀ (t + 1) =
      A *ᵥ closedLoopStateTV A B K x₀ t + B *ᵥ timeVaryingFeedbackControl A B K x₀ t := by
  rw [closedLoopStateTV_succ, timeVaryingFeedbackControl_apply, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]

/-- Equivalence between `Matrix.controlTrajectory` under `timeVaryingFeedbackControl` and
`closedLoopStateTV`. -/
theorem controlTrajectory_timeVaryingFeedbackControl_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    Matrix.controlTrajectory A B x₀ (timeVaryingFeedbackControl A B K x₀) t =
      closedLoopStateTV A B K x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Matrix.controlTrajectory_succ, ih, closedLoopStateTV_succ_eq_add]

/-- Coordinatewise square-integrability (`MemLp 2`) along `closedLoopStateTV` when `x₀` has
coordinatewise finite second moment. -/
theorem closedLoopStateTV_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x₀ : Ω → n → ℝ} (hX : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ) (t : ℕ) (i : n) :
    MemLp (fun ω ↦ closedLoopStateTV A B K (x₀ ω) t i) 2 μ := by
  induction t generalizing i with
  | zero => exact hX i
  | succ t ih =>
    simp only [closedLoopStateTV_succ, Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (ih j).const_mul ((A - B * K t) i j)

/-- Integrability of any quadratic form `x_t ⬝ᵥ (M *ᵥ x_t)` along `closedLoopStateTV` when `x₀` has
coordinatewise finite second moment. -/
theorem integrable_quad_closedLoopStateTV {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x₀ : Ω → n → ℝ} (hX : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ) (t : ℕ)
    (M : Matrix n n ℝ) :
    Integrable (fun ω ↦ closedLoopStateTV A B K (x₀ ω) t ⬝ᵥ
      (M *ᵥ closedLoopStateTV A B K (x₀ ω) t)) μ := by
  have hpt : (fun ω ↦ closedLoopStateTV A B K (x₀ ω) t ⬝ᵥ
      (M *ᵥ closedLoopStateTV A B K (x₀ ω) t)) =
      fun ω ↦ ∑ i : n, ∑ j : n, M i j *
        (closedLoopStateTV A B K (x₀ ω) t j * closedLoopStateTV A B K (x₀ ω) t i) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((closedLoopStateTV_memLp hX A B K t j).integrable_mul
        (closedLoopStateTV_memLp hX A B K t i)).const_mul (M i j)

/-- Stationary closed-loop state trajectory $x_t = (A - B K)^t x_0$. -/
def closedLoopState [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) : n → ℝ := ((A - B * K) ^ t) *ᵥ x₀

/-- Function-level definitional identity for `closedLoopState`. -/
theorem closedLoopState_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    closedLoopState A B K x₀ = fun t ↦ ((A - B * K) ^ t) *ᵥ x₀ := rfl

/-- Pointwise evaluation of `closedLoopState`. -/
@[simp, grind =] lemma closedLoopState_apply [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    closedLoopState A B K x₀ t = ((A - B * K) ^ t) *ᵥ x₀ := rfl

/-- Initial condition `closedLoopState A B K x₀ 0 = x₀`. -/
theorem closedLoopState_zero [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) : closedLoopState A B K x₀ 0 = x₀ := by simp

/-- One-step recursion `closedLoopState A B K x₀ (t + 1) = (A - B * K) *ᵥ x_t`. -/
theorem closedLoopState_succ [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    closedLoopState A B K x₀ (t + 1) = (A - B * K) *ᵥ closedLoopState A B K x₀ t := by
  simp only [closedLoopState_apply, pow_succ', Matrix.mulVec_mulVec]

/-- Agreement of stationary `closedLoopState` with `closedLoopStateTV` on `fun _ ↦ K`. -/
theorem closedLoopState_eq_closedLoopStateTV [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    closedLoopState A B K x₀ t = closedLoopStateTV A B (fun _ ↦ K) x₀ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [closedLoopState_succ, ih, closedLoopStateTV_succ]

/-- Agreement of `closedLoopState` with `Matrix.controlTrajectory` under stationary feedback. -/
theorem closedLoopState_eq_controlTrajectory [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    closedLoopState A B K x₀ t =
      Matrix.controlTrajectory A B x₀ (timeVaryingFeedbackControl A B (fun _ ↦ K) x₀) t := by
  rw [closedLoopState_eq_closedLoopStateTV, controlTrajectory_timeVaryingFeedbackControl_eq]

end ClosedLoopDynamics

/-! ### Section 2: Infinite-Horizon LQR -/

section InfiniteHorizonLQR

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The set $\mathcal{K}$ of stabilizing linear state-feedback policies `K : Matrix m n ℝ` for
`(A, B)`, consisting of all `K` such that `A - B * K` is Schur stable. -/
def stabilizingPolicies (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Set (Matrix m n ℝ) :=
  {K | (A - B * K).IsSchurStable}

/-- Definitional set expression for `stabilizingPolicies`. -/
theorem stabilizingPolicies_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    stabilizingPolicies A B = {K | (A - B * K).IsSchurStable} := rfl

/-- Membership characterization `K ∈ stabilizingPolicies A B ↔ (A - B * K).IsSchurStable`. -/
@[simp, grind =]
lemma mem_stabilizingPolicies_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ} :
    K ∈ stabilizingPolicies A B ↔ (A - B * K).IsSchurStable := Iff.rfl

/-- Spectral-radius characterization of `stabilizingPolicies` on a nonempty state space. -/
theorem mem_stabilizingPolicies_iff_spectralRadius_lt_one [Nonempty n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) :
    K ∈ stabilizingPolicies A B ↔
      spectralRadius ℂ ((A - B * K).map Complex.ofRealHom) < 1 := by
  rw [mem_stabilizingPolicies_iff, Matrix.isSchurStable_iff_spectralRadius_lt_one]

/-- Closed-loop Lyapunov / Stein cost matrix
$P(K) = \sum_{t=0}^\infty ((A - B K)^\top)^t (Q + K^\top R K) (A - B K)^t$. -/
noncomputable def closedLoopLyap (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  Matrix.steinSeries (A - B * K) (Q + Kᵀ * R * K)

/-- Definitional formula for `closedLoopLyap`. -/
theorem closedLoopLyap_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) :
    closedLoopLyap A B Q R K = Matrix.steinSeries (A - B * K) (Q + Kᵀ * R * K) := rfl

/-- For `K ∈ stabilizingPolicies A B`, `closedLoopLyap A B Q R K` solves
`steinLinearMap (A - B * K) P = Q + Kᵀ * R * K`. -/
theorem steinLinearMap_closedLoopLyap {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {K : Matrix m n ℝ}
    (hK : K ∈ stabilizingPolicies A B) :
    Matrix.steinLinearMap (A - B * K) (closedLoopLyap A B Q R K) = Q + Kᵀ * R * K :=
  (mem_stabilizingPolicies_iff.mp hK).steinLinearMap_steinSeries (Q + Kᵀ * R * K)

/-- Symmetry of `closedLoopLyap A B Q R K` when `Q` and `R` are symmetric and
`K ∈ stabilizingPolicies A B`. -/
theorem isSymm_closedLoopLyap {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) {K : Matrix m n ℝ}
    (hK : K ∈ stabilizingPolicies A B) : (closedLoopLyap A B Q R K).IsSymm :=
  (mem_stabilizingPolicies_iff.mp hK).isSymm_steinSeries (hQ.add (isSymm_transpose_mul_mul K hR))

/-- Positive semidefiniteness of `closedLoopLyap A B Q R K` when `Q.PosSemidef`,
`R.PosSemidef`, and `K ∈ stabilizingPolicies A B`. -/
theorem posSemidef_closedLoopLyap {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) {K : Matrix m n ℝ}
    (hK : K ∈ stabilizingPolicies A B) : (closedLoopLyap A B Q R K).PosSemidef :=
  (mem_stabilizingPolicies_iff.mp hK).posSemidef_steinSeries
    (hQ.add (posSemidef_transpose_mul_mul K hR))

/-- Positive definiteness of `closedLoopLyap A B Q R K` when `Q.PosDef`, `R.PosSemidef`, and
`K ∈ stabilizingPolicies A B`. -/
theorem posDef_closedLoopLyap {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef) {K : Matrix m n ℝ}
    (hK : K ∈ stabilizingPolicies A B) : (closedLoopLyap A B Q R K).PosDef :=
  (mem_stabilizingPolicies_iff.mp hK).posDef_steinSeries
    (hQ.add_posSemidef (posSemidef_transpose_mul_mul K hR))

/-- Infinite-horizon LQR objective
$J_\infty(K) = \sum_{t=0}^\infty \mathrm{tr}\big(((A - B K)^t)^\top (Q + K^\top R K)
(A - B K)^t S_0\big)$ parametrized by initial second moment `S₀`. -/
noncomputable def infLqrCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ) (K : Matrix m n ℝ) : ℝ :=
  ∑' t : ℕ, (((A - B * K) ^ t)ᵀ * (Q + Kᵀ * R * K) * ((A - B * K) ^ t) * S₀).trace

/-- Definitional series formula for `infLqrCost`. -/
theorem infLqrCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ) (K : Matrix m n ℝ) :
    infLqrCost A B Q R S₀ K =
      ∑' t : ℕ, (((A - B * K) ^ t)ᵀ * (Q + Kᵀ * R * K) * ((A - B * K) ^ t) * S₀).trace := rfl

/-- Closed-form trace evaluation `infLqrCost A B Q R S₀ K = (closedLoopLyap A B Q R K * S₀).trace`
for `K ∈ stabilizingPolicies A B`. -/
theorem infLqrCost_eq_trace_closedLoopLyap (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ) {K : Matrix m n ℝ}
    (hK : K ∈ stabilizingPolicies A B) :
    infLqrCost A B Q R S₀ K = (closedLoopLyap A B Q R K * S₀).trace := by
  have hsum := (mem_stabilizingPolicies_iff.mp hK).hasSum_steinSeries (Q + Kᵀ * R * K)
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M * S₀).trace
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
  let Lc : Matrix n n ℝ →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  have htsum : (∑' t : ℕ, Lc (((A - B * K)ᵀ ^ t) * (Q + Kᵀ * R * K) * ((A - B * K) ^ t))) =
      (Matrix.steinSeries (A - B * K) (Q + Kᵀ * R * K) * S₀).trace := (Lc.hasSum hsum).tsum_eq
  rw [infLqrCost_def, closedLoopLyap_def, ← htsum]
  refine tsum_congr fun t ↦ ?_
  simp [Lc, L, Matrix.transpose_pow]

/-- Stochastic infinite-horizon LQR objective
$J_\infty(K) = \mathbb{E}_{x_0 \sim \mu}\big[\sum_{t=0}^\infty
x_t^\top (Q + K^\top R K) x_t\big]$. -/
noncomputable def infLqrStochasticCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x₀ : Ω → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : ℝ :=
  ∫ ω, ∑' t : ℕ,
    closedLoopState A B K (x₀ ω) t ⬝ᵥ
      ((Q + Kᵀ * R * K) *ᵥ closedLoopState A B K (x₀ ω) t) ∂μ

/-- Definitional integral-of-series formula for `infLqrStochasticCost`. -/
theorem infLqrStochasticCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x₀ : Ω → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) :
    infLqrStochasticCost μ x₀ A B Q R K =
      ∫ ω, ∑' t : ℕ,
        closedLoopState A B K (x₀ ω) t ⬝ᵥ
          ((Q + Kᵀ * R * K) *ᵥ closedLoopState A B K (x₀ ω) t) ∂μ := rfl

/-- Equivalence between `infLqrStochasticCost` and the expanded state-plus-control stage cost
along `timeVaryingFeedbackControl`. -/
theorem infLqrStochasticCost_eq_stageCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x₀ : Ω → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) :
    infLqrStochasticCost μ x₀ A B Q R K =
      ∫ ω, ∑' t : ℕ,
        (closedLoopState A B K (x₀ ω) t ⬝ᵥ (Q *ᵥ closedLoopState A B K (x₀ ω) t) +
          timeVaryingFeedbackControl A B (fun _ ↦ K) (x₀ ω) t ⬝ᵥ
            (R *ᵥ timeVaryingFeedbackControl A B (fun _ ↦ K) (x₀ ω) t)) ∂μ := by
  rw [infLqrStochasticCost_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ tsum_congr fun t ↦ ?_)
  rw [timeVaryingFeedbackControl_apply, ← closedLoopState_eq_closedLoopStateTV,
    dotProduct_neg_mulVec_self, Matrix.add_mulVec, dotProduct_add]

/-- Interchange of expectation and infinite horizon sum in `infLqrStochasticCost` whenever `x₀` has
coordinatewise finite second moment and `K ∈ stabilizingPolicies A B`. -/
theorem infLqrStochasticCost_eq_tsum_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x₀ : Ω → n → ℝ} (hX : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    infLqrStochasticCost μ x₀ A B Q R K =
      ∑' t : ℕ, ∫ ω,
        closedLoopState A B K (x₀ ω) t ⬝ᵥ
          ((Q + Kᵀ * R * K) *ᵥ closedLoopState A B K (x₀ ω) t) ∂μ := by
  let M : Matrix n n ℝ := Q + Kᵀ * R * K
  let F : ℕ → Ω → ℝ := fun t ω ↦
    closedLoopState A B K (x₀ ω) t ⬝ᵥ (M *ᵥ closedLoopState A B K (x₀ ω) t)
  have hF_int : ∀ t : ℕ, Integrable (F t) μ := fun t ↦ by
    simpa only [F, closedLoopState_eq_closedLoopStateTV] using
      integrable_quad_closedLoopStateTV hX A B (fun _ ↦ K) t M
  obtain ⟨C, _, γ, hγ_mem, hbound⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_sqrt_bound.mp (mem_stabilizingPolicies_iff.mp hK)
  let g : Ω → ℝ := fun ω ↦ x₀ ω ⬝ᵥ x₀ ω
  have hg_int : Integrable g μ := by
    simpa only [g, dotProduct, Pi.mul_apply] using
      integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_mul (hX i)
  let cM : ℝ := ∑ i : n, ∑ j : n, |M i j|
  have hcM_nonneg : 0 ≤ cM :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hF_norm_le : ∀ (t : ℕ) (ω : Ω),
      ‖F t ω‖ ≤ (cM * C ^ 2 * (γ ^ 2) ^ t) * g ω := fun t ω ↦ by
    have hpow2 : √(closedLoopState A B K (x₀ ω) t ⬝ᵥ closedLoopState A B K (x₀ ω) t) ^ 2 ≤
        (C * γ ^ t * √(g ω)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbound t (x₀ ω)) 2
    rw [Real.sq_sqrt (dotProduct_self_nonneg' _), mul_pow, mul_pow,
      Real.sq_sqrt (dotProduct_self_nonneg' (x₀ ω)), ← pow_mul, mul_comm t 2, pow_mul] at hpow2
    calc ‖F t ω‖
        ≤ cM * (closedLoopState A B K (x₀ ω) t ⬝ᵥ closedLoopState A B K (x₀ ω) t) :=
          abs_dotProduct_mulVec_le M (closedLoopState A B K (x₀ ω) t)
      _ ≤ cM * (C ^ 2 * (γ ^ 2) ^ t * g ω) := mul_le_mul_of_nonneg_left hpow2 hcM_nonneg
      _ = (cM * C ^ 2 * (γ ^ 2) ^ t) * g ω := by ring
  have hF_sum : Summable fun t : ℕ ↦ ∫ ω, ‖F t ω‖ ∂μ := by
    have hgeom : Summable fun t : ℕ ↦ (cM * C ^ 2 * ∫ ω, g ω ∂μ) * (γ ^ 2) ^ t :=
      (summable_geometric_of_lt_one (sq_nonneg γ) (by nlinarith [hγ_mem.1, hγ_mem.2])).mul_left _
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun ω ↦ norm_nonneg _)
      (fun t ↦ ?_) hgeom
    calc ∫ ω, ‖F t ω‖ ∂μ
        ≤ ∫ ω, (cM * C ^ 2 * (γ ^ 2) ^ t) * g ω ∂μ :=
          integral_mono (hF_int t).norm (hg_int.const_mul _) (hF_norm_le t)
      _ = (cM * C ^ 2 * ∫ ω, g ω ∂μ) * (γ ^ 2) ^ t := by rw [integral_const_mul]; ring
  exact (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm

/-- Equality of stochastic infinite-horizon LQR cost `infLqrStochasticCost` and deterministic
second-moment cost `infLqrCost` whenever `x₀` has coordinatewise finite second moment with
`ProbabilityTheory.vecSecondMoment μ x₀ = S₀` and `K ∈ stabilizingPolicies A B`. -/
theorem infLqrStochasticCost_eq_infLqrCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x₀ : Ω → n → ℝ} (hX : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    {S₀ : Matrix n n ℝ} (hS₀ : ProbabilityTheory.vecSecondMoment μ x₀ = S₀)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    infLqrStochasticCost μ x₀ A B Q R K = infLqrCost A B Q R S₀ K := by
  rw [infLqrStochasticCost_eq_tsum_integral hX A B Q R hK, infLqrCost_def]
  refine tsum_congr fun t ↦ ?_
  have hX_pow : ∀ i : n, MemLp (fun ω ↦ (((A - B * K) ^ t) *ᵥ x₀ ω) i) 2 μ := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul (((A - B * K) ^ t) i j)
  simp only [closedLoopState_apply]
  rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment
      (Q + Kᵀ * R * K) hX_pow,
    ProbabilityTheory.vecSecondMoment_mulVec ((A - B * K) ^ t) hX, hS₀,
    ← Matrix.mul_assoc _ (((A - B * K) ^ t) * S₀), Matrix.trace_mul_cycle, ← Matrix.mul_assoc]

section InfiniteHorizonOptimality

variable [DecidableEq m]

/-- **Existence and uniqueness of the positive-definite stabilizing ARE solution**: when `(A, B)` is
stabilizable, `Q.PosDef`, and `R.PosDef`, there exists a unique `Pstar : Matrix n n ℝ` such that
`Pstar.PosDef`, `Matrix.riccatiStep A B Q R Pstar = Pstar`, and
`Matrix.lqrGain A B R Pstar ∈ stabilizingPolicies A B`. -/
theorem existsUnique_infOptRiccati {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hstab : Matrix.IsStabilizable A B) (hQ : Q.PosDef) (hR : R.PosDef) :
    ∃! Pstar : Matrix n n ℝ,
      Pstar.PosDef ∧ Matrix.riccatiStep A B Q R Pstar = Pstar ∧
        Matrix.lqrGain A B R Pstar ∈ stabilizingPolicies A B := by
  set C := CFC.sqrt Q
  have hCsymm : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
  have hCTC : Cᵀ * C = Q := by rw [hCsymm]; exact CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hobs : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; exact hQ.posDef_cfcSqrt.1.mulVec_injective (by simpa using hx 0)
  obtain ⟨Pstar, hPstar_dare, hPstar_uniq⟩ :=
    Matrix.existsUnique_isStabilizingDARE hR hstab hobs.isDetectable
  rw [hCTC] at hPstar_dare
  have hiff : ∀ P : Matrix n n ℝ,
      (P.PosDef ∧ Matrix.riccatiStep A B Q R P = P ∧
        Matrix.lqrGain A B R P ∈ stabilizingPolicies A B) ↔
      Matrix.IsStabilizingDARE A B Q R P := fun P ↦ by
    rw [Matrix.isStabilizingDARE_iff, mem_stabilizingPolicies_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.posSemidef, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨Matrix.posDef_of_dare_of_posDef hQ hR h1 h2, h2, h3⟩⟩
  exact ⟨Pstar, (hiff Pstar).mpr hPstar_dare, fun P hP ↦ hPstar_uniq P (hCTC ▸ (hiff P).mp hP)⟩

/-- Any positive-semidefinite DARE solution with `Q.PosDef` and `R.PosDef` yields a stabilizing
LQR gain `Matrix.lqrGain A B R Pstar ∈ stabilizingPolicies A B`. -/
theorem lqrGain_mem_stabilizingPolicies_of_dare {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hPstar : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) :
    Matrix.lqrGain A B R Pstar ∈ stabilizingPolicies A B :=
  Matrix.isSchurStable_closedLoop_of_dare hQ hR hPstar hdare

/-- Along any stabilizing DARE solution `Pstar`, `closedLoopLyap` evaluated at `Kstar` equals
`Pstar`. -/
theorem closedLoopLyap_lqrGain_of_dare {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hPstar : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) :
    closedLoopLyap A B Q R (Matrix.lqrGain A B R Pstar) = Pstar := by
  have hKstar := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar hdare
  have hstein := Matrix.steinLinearMap_of_dare hQ.posSemidef hR hPstar hdare
  exact ((mem_stabilizingPolicies_iff.mp hKstar).eq_steinSeries_of_steinLinearMap_eq hstein).symm

/-- Closed-loop Stein excess equation for `closedLoopLyap A B Q R K - Pstar` at any stabilizing
policy `K ∈ stabilizingPolicies A B`. -/
theorem steinLinearMap_closedLoopLyap_sub_dare {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPstar : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    Matrix.steinLinearMap (A - B * K) (closedLoopLyap A B Q R K - Pstar) =
      (K - Matrix.lqrGain A B R Pstar)ᵀ *
        Matrix.lqrControlHessian B R Pstar *
        (K - Matrix.lqrGain A B R Pstar) := by
  let AK := A - B * K
  rw [map_sub, steinLinearMap_closedLoopLyap Q R hK, Matrix.steinLinearMap_apply]
  have hj := Matrix.lqr_matrix_joseph_completion_of_squares A B hQ hR hPstar K
  rw [hdare] at hj
  have hsub : Q + Kᵀ * R * K - (Pstar - AKᵀ * Pstar * AK) =
      Q + Kᵀ * R * K + AKᵀ * Pstar * AK - Pstar := by abel
  rw [hsub, hj, add_sub_cancel_left]

/-- Exact Stein-series excess identity for `closedLoopLyap A B Q R K - Pstar` at any stabilizing
policy `K ∈ stabilizingPolicies A B`. -/
theorem closedLoopLyap_sub_dare_eq_steinSeries {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPstar : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    closedLoopLyap A B Q R K - Pstar =
      Matrix.steinSeries (A - B * K)
        ((K - Matrix.lqrGain A B R Pstar)ᵀ *
          Matrix.lqrControlHessian B R Pstar *
          (K - Matrix.lqrGain A B R Pstar)) :=
  (mem_stabilizingPolicies_iff.mp hK).eq_steinSeries_of_steinLinearMap_eq
    (steinLinearMap_closedLoopLyap_sub_dare hQ hR hPstar hdare hK)

/-- Value of `infLqrCost` at `Matrix.lqrGain A B R Pstar`: equals `(Pstar * S₀).trace`. -/
theorem infLqrCost_opt_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (S₀ : Matrix n n ℝ) {Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) :
    infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) = (Pstar * S₀).trace := by
  rw [infLqrCost_eq_trace_closedLoopLyap A B Q R S₀
      (lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef hdare),
    closedLoopLyap_lqrGain_of_dare hQ hR hPstar.posSemidef hdare]

/-- Global optimality of `Matrix.lqrGain A B R Pstar` over `stabilizingPolicies A B` for
`infLqrCost`. -/
theorem infLqrCost_opt_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosSemidef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) ≤ infLqrCost A B Q R S₀ K := by
  rw [infLqrCost_opt_eq S₀ hQ hR hPstar hdare, infLqrCost_eq_trace_closedLoopLyap A B Q R S₀ hK,
    ← sub_nonneg, ← Matrix.trace_sub, ← Matrix.sub_mul]
  have hdiff_psd : (closedLoopLyap A B Q R K - Pstar).PosSemidef := by
    rw [closedLoopLyap_sub_dare_eq_steinSeries hQ.posSemidef hR hPstar.posSemidef hdare hK]
    exact (mem_stabilizingPolicies_iff.mp hK).posSemidef_steinSeries
      (posSemidef_transpose_mul_mul _
        (Matrix.posDef_lqrControlHessian B hR hPstar.posSemidef).posSemidef)
  exact trace_mul_nonneg_of_posSemidef hdiff_psd hS₀

/-- Uniqueness of the infinite-horizon optimal LQR policy over `stabilizingPolicies A B` whenever
`S₀.PosDef`: `infLqrCost A B Q R S₀ K` attains the minimum if and only if
`K = Matrix.lqrGain A B R Pstar`. -/
theorem infLqrCost_eq_opt_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    infLqrCost A B Q R S₀ K = infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) ↔
      K = Matrix.lqrGain A B R Pstar := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  set Kstar := Matrix.lqrGain A B R Pstar
  set Sstar := Matrix.lqrControlHessian B R Pstar
  set M₁ := closedLoopLyap A B Q R K - Pstar
  have hM₁_psd : M₁.PosSemidef := by
    dsimp only [M₁]
    rw [closedLoopLyap_sub_dare_eq_steinSeries hQ.posSemidef hR hPstar.posSemidef hdare hK]
    exact (mem_stabilizingPolicies_iff.mp hK).posSemidef_steinSeries
      (posSemidef_transpose_mul_mul _
        (Matrix.posDef_lqrControlHessian B hR hPstar.posSemidef).posSemidef)
  have htr : (M₁ * S₀).trace = 0 := by
    rw [show (M₁ * S₀).trace = infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ Kstar by
      rw [infLqrCost_eq_trace_closedLoopLyap A B Q R S₀ hK,
        infLqrCost_opt_eq S₀ hQ hR hPstar hdare, ← Matrix.trace_sub, ← Matrix.sub_mul],
      heq, sub_self]
  have hM₁_zero : M₁ = 0 := eq_zero_of_posSemidef_of_posDef_of_trace_mul_eq_zero hM₁_psd hS₀ htr
  have hstein := steinLinearMap_closedLoopLyap_sub_dare hQ.posSemidef hR hPstar.posSemidef hdare hK
  change Matrix.steinLinearMap (A - B * K) M₁ = (K - Kstar)ᵀ * Sstar * (K - Kstar) at hstein
  rw [hM₁_zero, map_zero] at hstein
  exact sub_eq_zero.mp (eq_zero_of_transpose_mul_mul_eq_zero
    (Matrix.posDef_lqrControlHessian B hR hPstar.posSemidef) hstein.symm)

end InfiniteHorizonOptimality

end InfiniteHorizonLQR

end Papers.arxiv_2302_13144
