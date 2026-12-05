module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleni Zavrakli, Andrew Parnell, Andrew Dickson, and Subhrakanti Dey, "Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System", arXiv:2307.07039,
https://arxiv.org/abs/2307.07039v1. Original paper copyright (c) 2023 the authors, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_07039/README.md. -/

public import Papers.arxiv_2307_07039.FiniteHorizonModel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Finite-Horizon Linear Quadratic Tracking

Model-based discrete-time finite-horizon linear quadratic tracking (LQT) offline backward Riccati
and tracking sweeps, online optimal feedback rollout, and dynamic-programming completion of squares,
global optimality, and uniqueness over $\mathbb{R}$, building on the state dynamics and cost APIs in
`Papers.arxiv_2307_07039.FiniteHorizonModel`.

## Main declarations

- `Papers.arxiv_2307_07039.lqtRiccatiSeq`, `Papers.arxiv_2307_07039.lqtGainTranspose`,
  `Papers.arxiv_2307_07039.lqtGainMatrix`, `Papers.arxiv_2307_07039.lqtTrackingVec`,
  `Papers.arxiv_2307_07039.lqtOptimalFeedback`, `Papers.arxiv_2307_07039.lqtOptimalTrajectory`,
  `Papers.arxiv_2307_07039.lqtOptimalControl`,
  `Papers.arxiv_2307_07039.lqtStateTrajectory_lqtOptimalControl`: offline backward Riccati and
  tracking sweeps and online optimal feedback rollout.
- `Papers.arxiv_2307_07039.lqtBellmanPotential`, `Papers.arxiv_2307_07039.lqtScalarOffset`,
  `Papers.arxiv_2307_07039.lqt_step_completion_of_squares`,
  `Papers.arxiv_2307_07039.lqtFiniteCost_eq_completion_of_squares`,
  `Papers.arxiv_2307_07039.lqtFiniteCost_lqtOptimalControl_eq`,
  `Papers.arxiv_2307_07039.lqtFiniteCost_lqtOptimalControl_le`,
  `Papers.arxiv_2307_07039.lqtFiniteCost_eq_optimal_iff`,
  `Papers.arxiv_2307_07039.lqtFiniteCost_fin2_benchmark_lt_zero`: completion of squares,
  closed-form optimal value, global optimality, uniqueness, and coupled two-zone `Fin 2` benchmark
  witness.

## Source correspondence

- `\label{section model based}` (Finite Horizon):
  - `\label{lqt}`: `Papers.arxiv_2307_07039.lqtOptimalFeedback`,
    `Papers.arxiv_2307_07039.lqtOptimalControl`,
    `Papers.arxiv_2307_07039.lqtFiniteCost_eq_completion_of_squares`,
    `Papers.arxiv_2307_07039.lqtFiniteCost_lqtOptimalControl_le`,
    `Papers.arxiv_2307_07039.lqtFiniteCost_eq_optimal_iff`,
    `Papers.arxiv_2307_07039.lqtFiniteCost_lqtOptimalControl_eq`.
  - `\label{b_lqt}`: `Papers.arxiv_2307_07039.lqtGainTranspose`,
    `Papers.arxiv_2307_07039.lqtGainMatrix`, `Papers.arxiv_2307_07039.lqtTrackingVec`,
    `Papers.arxiv_2307_07039.lqtTrackingVec_at_horizon`,
    `Papers.arxiv_2307_07039.lqtTrackingVec_of_lt`,
    `Papers.arxiv_2307_07039.transpose_add_lqtGainMatrix_mul_transpose`.
  - `\label{s_lqt}`: `Papers.arxiv_2307_07039.lqtRiccatiSeq`,
    `Papers.arxiv_2307_07039.lqtRiccatiSeq_of_ge`,
    `Papers.arxiv_2307_07039.lqtRiccatiSeq_at_horizon`,
    `Papers.arxiv_2307_07039.lqtRiccatiSeq_of_lt`,
    `Papers.arxiv_2307_07039.isSymm_lqtRiccatiSeq`,
    `Papers.arxiv_2307_07039.posSemidef_lqtRiccatiSeq`.
  - `\label{lqt_alg}`: `Papers.arxiv_2307_07039.lqtOptimalTrajectory`,
    `Papers.arxiv_2307_07039.lqtOptimalControl`,
    `Papers.arxiv_2307_07039.lqtStateTrajectory_lqtOptimalControl`,
    `Papers.arxiv_2307_07039.lqtFiniteCost_fin2_benchmark_lt_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07039

open Matrix
open scoped Matrix

section PrivateHelpers
private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hS.mulVec_injective (by
    simpa using hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩

private lemma hessian_eq_lqrControlHessian {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Bᵀ * P * B + R = lqrControlHessian B R P := by
  rw [lqrControlHessian_def, add_comm]
end PrivateHelpers

/-! ### Offline backward Riccati and tracking sweeps and online optimal control -/

section FiniteHorizonAlgorithm
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ)

/-- Offline backward Riccati matrix sequence $S(t) = P^{(T - t)}$ initialized at $S(T) = Q$. -/
noncomputable def lqtRiccatiSeq (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T t : ℕ) : Matrix n n ℝ :=
  riccatiIter A B Q R Q (T - t)

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtRiccatiSeq` via
`Matrix.riccatiIter`. -/
theorem lqtRiccatiSeq_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T t : ℕ) :
    lqtRiccatiSeq A B Q R T t = riccatiIter A B Q R Q (T - t) := rfl

/-- For $t \ge T$, `Papers.arxiv_2307_07039.lqtRiccatiSeq` equals the terminal weight $Q$. -/
theorem lqtRiccatiSeq_of_ge (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {T t : ℕ} (ht : T ≤ t) :
    lqtRiccatiSeq A B Q R T t = Q := by
  rw [lqtRiccatiSeq_def, Nat.sub_eq_zero_of_le ht, riccatiIter_zero]

/-- Terminal condition $S(T) = Q$ for `Papers.arxiv_2307_07039.lqtRiccatiSeq`. -/
@[simp, grind =]
lemma lqtRiccatiSeq_at_horizon (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T : ℕ) :
    lqtRiccatiSeq A B Q R T T = Q :=
  lqtRiccatiSeq_of_ge A B Q R le_rfl

/-- One-step backward Riccati operator relation $S(t) = \mathcal{T}_{A, B, Q, R}(S(t + 1))$ for
$t < T$. -/
theorem lqtRiccatiSeq_eq_riccatiStep (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {T t : ℕ} (ht : t < T) :
    lqtRiccatiSeq A B Q R T t = riccatiStep A B Q R (lqtRiccatiSeq A B Q R T (t + 1)) := by
  rw [lqtRiccatiSeq_def, lqtRiccatiSeq_def, show T - t = T - (t + 1) + 1 by omega,
    riccatiIter_succ]

/-- Explicit backward Riccati recursion $S(t) = A^\top (S(t + 1) - S(t + 1) B
(B^\top S(t + 1) B + R)^{-1} B^\top S(t + 1)) A + Q$ for $t < T$. -/
theorem lqtRiccatiSeq_of_lt (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {T t : ℕ} (ht : t < T) :
    lqtRiccatiSeq A B Q R T t =
      Aᵀ * (lqtRiccatiSeq A B Q R T (t + 1) -
          lqtRiccatiSeq A B Q R T (t + 1) * B *
            (Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R)⁻¹ *
            Bᵀ * lqtRiccatiSeq A B Q R T (t + 1)) * A + Q := by
  set P := lqtRiccatiSeq A B Q R T (t + 1)
  rw [lqtRiccatiSeq_eq_riccatiStep A B Q R ht, riccatiStep_def, hessian_eq_lqrControlHessian B R P,
    Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]; abel

/-- Symmetry of `Papers.arxiv_2307_07039.lqtRiccatiSeq` when $Q$ and $R$ are symmetric. -/
theorem isSymm_lqtRiccatiSeq {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (T t : ℕ) : (lqtRiccatiSeq A B Q R T t).IsSymm := by
  rw [lqtRiccatiSeq_def]
  induction T - t with
  | zero => exact hQ
  | succ _ ih => exact isSymm_riccatiStep A B hQ hR ih

/-- Positive semidefiniteness of `Papers.arxiv_2307_07039.lqtRiccatiSeq` when $Q \succeq 0$ and
$R \succ 0$. -/
theorem posSemidef_lqtRiccatiSeq {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (T t : ℕ) : (lqtRiccatiSeq A B Q R T t).PosSemidef :=
  posSemidef_riccatiIter A B hQ hR hQ (T - t)

/-- Positive definiteness of $B^\top S(t + 1) B + R$ when $Q \succeq 0$ and $R \succ 0$. -/
theorem posDef_lqtHessian {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (T t : ℕ) : (Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R).PosDef := by
  rw [hessian_eq_lqrControlHessian B R]
  exact posDef_lqrControlHessian B hR (posSemidef_lqtRiccatiSeq A B hQ hR T (t + 1))

/-- Gain transpose $K^\top(t) = -(B^\top S(t + 1) B + R)^{-1} B^\top S(t + 1) A$. -/
noncomputable def lqtGainTranspose (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T t : ℕ) :
    Matrix m n ℝ :=
  -(Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R)⁻¹ * Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * A

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtGainTranspose`. -/
theorem lqtGainTranspose_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T t : ℕ) :
    lqtGainTranspose A B Q R T t =
      -(Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R)⁻¹ *
        Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * A := rfl

/-- Identification $K^\top(t) = -\mathrm{lqrGain}(A, B, R, S(t + 1))$. -/
theorem lqtGainTranspose_eq_neg_lqrGain (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T t : ℕ) :
    lqtGainTranspose A B Q R T t = -lqrGain A B R (lqtRiccatiSeq A B Q R T (t + 1)) := by
  rw [lqtGainTranspose_def, lqrGain_def, hessian_eq_lqrControlHessian B R]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]

/-- Gain matrix $K(t) = (K^\top(t))^\top \in M_{n \times m}(\mathbb{R})$ in the backward tracking
recursion. -/
noncomputable def lqtGainMatrix (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T t : ℕ) : Matrix n m ℝ :=
  (lqtGainTranspose A B Q R T t)ᵀ

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtGainMatrix`. -/
theorem lqtGainMatrix_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T t : ℕ) :
    lqtGainMatrix A B Q R T t = (lqtGainTranspose A B Q R T t)ᵀ := rfl

@[simp, grind =]
lemma transpose_lqtGainMatrix (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T t : ℕ) :
    (lqtGainMatrix A B Q R T t)ᵀ = lqtGainTranspose A B Q R T t := transpose_transpose _

/-- Adjoint closed-loop identity $A^\top + K(t) B^\top = (A - B\,\mathrm{lqrGain}(S(t + 1)))^\top$.
-/
theorem transpose_add_lqtGainMatrix_mul_transpose (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (T t : ℕ) :
    Aᵀ + lqtGainMatrix A B Q R T t * Bᵀ =
      (A - B * lqrGain A B R (lqtRiccatiSeq A B Q R T (t + 1)))ᵀ := by
  rw [lqtGainMatrix_def, lqtGainTranspose_eq_neg_lqrGain, transpose_neg, Matrix.neg_mul,
    transpose_sub, transpose_mul, sub_eq_add_neg]

/-- Offline backward tracking vector $b(t) \in \mathbb{R}^n$ with $b(t) = 0$ for $t \ge T$ and
$b(t) = (A^\top + K(t) B^\top)(b(t + 1) - Q r(t + 1))$ for $t < T$. -/
noncomputable def lqtTrackingVec (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (T t : ℕ) : n → ℝ :=
  if t < T then
    (Aᵀ + lqtGainMatrix A B Q R T t * Bᵀ) *ᵥ
      (lqtTrackingVec Q R r T (t + 1) - Q *ᵥ r (t + 1))
  else 0
termination_by T - t

/-- Piecewise backward-recursion formula for `Papers.arxiv_2307_07039.lqtTrackingVec`. -/
theorem lqtTrackingVec_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ) (T t : ℕ) :
    lqtTrackingVec A B Q R r T t =
      if t < T then
        (Aᵀ + lqtGainMatrix A B Q R T t * Bᵀ) *ᵥ
          (lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1))
      else 0 := by rw [lqtTrackingVec]

/-- For $t \ge T$, `Papers.arxiv_2307_07039.lqtTrackingVec` vanishes. -/
theorem lqtTrackingVec_of_ge (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ) {T t : ℕ}
    (ht : T ≤ t) : lqtTrackingVec A B Q R r T t = 0 := by
  rw [lqtTrackingVec_def]; simp [not_lt_of_ge ht]

/-- Terminal condition $b(T) = 0$ for `Papers.arxiv_2307_07039.lqtTrackingVec`. -/
@[simp, grind =]
lemma lqtTrackingVec_at_horizon (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ) (T : ℕ) :
    lqtTrackingVec A B Q R r T T = 0 :=
  lqtTrackingVec_of_ge A B Q R r le_rfl

/-- Backward tracking step $b(t) = (A^\top + K(t) B^\top)(b(t + 1) - Q r(t + 1))$ for $t < T$. -/
@[simp, grind =]
lemma lqtTrackingVec_of_lt (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ) {T t : ℕ}
    (ht : t < T) :
    lqtTrackingVec A B Q R r T t =
      (Aᵀ + lqtGainMatrix A B Q R T t * Bᵀ) *ᵥ
        (lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1)) := by
  rw [lqtTrackingVec_def]; simp [ht]

/-- Online optimal LQT state-feedback law
$u_{\mathrm{fb}}(t, x) = -(B^\top S(t + 1) B + R)^{-1} B^\top (S(t + 1) A x + b(t + 1) -
Q r(t + 1))$. -/
noncomputable def lqtOptimalFeedback (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (T t : ℕ) (x : n → ℝ) : m → ℝ :=
  -(Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R)⁻¹ *ᵥ
    (Bᵀ *ᵥ (lqtRiccatiSeq A B Q R T (t + 1) *ᵥ (A *ᵥ x) +
      lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1)))

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtOptimalFeedback`. -/
theorem lqtOptimalFeedback_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (T t : ℕ) (x : n → ℝ) :
    lqtOptimalFeedback A B Q R r T t x =
      -(Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R)⁻¹ *ᵥ
        (Bᵀ *ᵥ (lqtRiccatiSeq A B Q R T (t + 1) *ᵥ (A *ᵥ x) +
          lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1))) := rfl

/-- Decomposition of `Papers.arxiv_2307_07039.lqtOptimalFeedback` into linear LQR gain plus
feedforward tracking. -/
theorem lqtOptimalFeedback_eq_neg_lqrGain_sub (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℕ → n → ℝ) (T t : ℕ) (x : n → ℝ) :
    lqtOptimalFeedback A B Q R r T t x =
      -(lqrGain A B R (lqtRiccatiSeq A B Q R T (t + 1)) *ᵥ x) -
        (lqrControlHessian B R (lqtRiccatiSeq A B Q R T (t + 1)))⁻¹ *ᵥ
          (Bᵀ *ᵥ (lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1))) := by
  set P := lqtRiccatiSeq A B Q R T (t + 1)
  set w := lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1)
  rw [lqtOptimalFeedback_def, hessian_eq_lqrControlHessian B R P, lqrGain_def]
  have hw : P *ᵥ (A *ᵥ x) + lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1) =
      P *ᵥ (A *ᵥ x) + w := by dsimp only [w]; abel
  rw [hw, mulVec_add, neg_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    mulVec_mulVec]
  simp only [Matrix.mul_assoc]; abel

/-- Online rolled-out optimal state trajectory $x^\star(t)$ initialized at $x^\star(t_0) = x_0$. -/
noncomputable def lqtOptimalTrajectory (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (t₀ T : ℕ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 =>
      if t < t₀ then x₀
      else
        let xt := lqtOptimalTrajectory Q R r t₀ T x₀ t
        if t < T then A *ᵥ xt + B *ᵥ lqtOptimalFeedback A B Q R r T t xt else A *ᵥ xt

/-- Structural recursion characterization of `Papers.arxiv_2307_07039.lqtOptimalTrajectory`. -/
theorem lqtOptimalTrajectory_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (t₀ T : ℕ) (x₀ : n → ℝ) :
    lqtOptimalTrajectory A B Q R r t₀ T x₀ =
      Nat.rec x₀ (fun t xt ↦
        if t < t₀ then x₀
        else if t < T then A *ᵥ xt + B *ᵥ lqtOptimalFeedback A B Q R r T t xt
        else A *ᵥ xt) := by
  funext t; induction t with
  | zero => rfl
  | succ _ ih => simp only [lqtOptimalTrajectory, ih]

/-- For $t \le t_0$, `Papers.arxiv_2307_07039.lqtOptimalTrajectory` equals $x_0$. -/
theorem lqtOptimalTrajectory_of_le (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    {t₀ : ℕ} (T : ℕ) (x₀ : n → ℝ) {t : ℕ} (ht : t ≤ t₀) :
    lqtOptimalTrajectory A B Q R r t₀ T x₀ t = x₀ := by
  cases t with
  | zero => rfl
  | succ _ => simp [lqtOptimalTrajectory, Nat.lt_of_succ_le ht]

@[simp, grind =]
lemma lqtOptimalTrajectory_at_init (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (t₀ T : ℕ) (x₀ : n → ℝ) : lqtOptimalTrajectory A B Q R r t₀ T x₀ t₀ = x₀ :=
  lqtOptimalTrajectory_of_le A B Q R r T x₀ le_rfl

@[simp, grind =]
lemma lqtOptimalTrajectory_succ_of_lt (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    {t₀ T : ℕ} (x₀ : n → ℝ) {t : ℕ} (ht₀ : t₀ ≤ t) (htT : t < T) :
    lqtOptimalTrajectory A B Q R r t₀ T x₀ (t + 1) =
      A *ᵥ lqtOptimalTrajectory A B Q R r t₀ T x₀ t +
        B *ᵥ lqtOptimalFeedback A B Q R r T t (lqtOptimalTrajectory A B Q R r t₀ T x₀ t) := by
  simp [lqtOptimalTrajectory, not_lt_of_ge ht₀, htT]

/-- For $t \ge t_0$ and $t \ge T$, `Papers.arxiv_2307_07039.lqtOptimalTrajectory` evolves under
$A$. -/
theorem lqtOptimalTrajectory_succ_of_ge (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    {t₀ T : ℕ} (x₀ : n → ℝ) {t : ℕ} (ht₀ : t₀ ≤ t) (htT : T ≤ t) :
    lqtOptimalTrajectory A B Q R r t₀ T x₀ (t + 1) =
      A *ᵥ lqtOptimalTrajectory A B Q R r t₀ T x₀ t := by
  simp [lqtOptimalTrajectory, not_lt_of_ge ht₀, not_lt_of_ge htT]

/-- Online optimal control sequence $u^\star(t)$, equal to
`Papers.arxiv_2307_07039.lqtOptimalFeedback` along
`Papers.arxiv_2307_07039.lqtOptimalTrajectory` on $t_0 \le t < T$ and $0$ outside $[t_0, T)$. -/
noncomputable def lqtOptimalControl (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (t₀ T : ℕ) (x₀ : n → ℝ) (t : ℕ) : m → ℝ :=
  if t₀ ≤ t ∧ t < T then
    lqtOptimalFeedback A B Q R r T t (lqtOptimalTrajectory A B Q R r t₀ T x₀ t)
  else 0

/-- Definitional piecewise formula for `Papers.arxiv_2307_07039.lqtOptimalControl`. -/
theorem lqtOptimalControl_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (t₀ T : ℕ) (x₀ : n → ℝ) (t : ℕ) :
    lqtOptimalControl A B Q R r t₀ T x₀ t =
      if t₀ ≤ t ∧ t < T then
        lqtOptimalFeedback A B Q R r T t (lqtOptimalTrajectory A B Q R r t₀ T x₀ t)
      else 0 := rfl

@[simp, grind =]
lemma lqtOptimalControl_of_mem (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    {t₀ T : ℕ} (x₀ : n → ℝ) {t : ℕ} (ht₀ : t₀ ≤ t) (htT : t < T) :
    lqtOptimalControl A B Q R r t₀ T x₀ t =
      lqtOptimalFeedback A B Q R r T t (lqtOptimalTrajectory A B Q R r t₀ T x₀ t) := by
  simp [lqtOptimalControl_def, ht₀, htT]

/-- For $t \ge T$, `Papers.arxiv_2307_07039.lqtOptimalControl` vanishes. -/
theorem lqtOptimalControl_of_ge_horizon (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (t₀ : ℕ) {T : ℕ} (x₀ : n → ℝ) {t : ℕ} (ht : T ≤ t) :
    lqtOptimalControl A B Q R r t₀ T x₀ t = 0 := by
  simp [lqtOptimalControl_def, not_lt_of_ge ht]

/-- The state trajectory driven by `Papers.arxiv_2307_07039.lqtOptimalControl` agrees identically
with `Papers.arxiv_2307_07039.lqtOptimalTrajectory` at every time $t \in \mathbb{N}$ (in
particular for $t \ge t_0$). -/
@[simp, grind =]
theorem lqtStateTrajectory_lqtOptimalControl (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℕ → n → ℝ) (t₀ T : ℕ) (x₀ : n → ℝ) (t : ℕ) :
    lqtStateTrajectory A B t₀ x₀ (lqtOptimalControl A B Q R r t₀ T x₀) t =
      lqtOptimalTrajectory A B Q R r t₀ T x₀ t := by
  induction t with
  | zero =>
    rw [lqtStateTrajectory_of_le A B x₀ _ (Nat.zero_le t₀),
      lqtOptimalTrajectory_of_le A B Q R r T x₀ (Nat.zero_le t₀)]
  | succ t ih =>
    by_cases ht₀ : t < t₀
    · rw [lqtStateTrajectory_of_le A B x₀ _ ht₀, lqtOptimalTrajectory_of_le A B Q R r T x₀ ht₀]
    · have hge : t₀ ≤ t := le_of_not_gt ht₀
      rw [lqtStateTrajectory_succ_of_ge A B x₀ _ hge, ih]
      by_cases htT : t < T
      · rw [lqtOptimalControl_of_mem A B Q R r x₀ hge htT,
          lqtOptimalTrajectory_succ_of_lt A B Q R r x₀ hge htT]
      · have hgeT : T ≤ t := le_of_not_gt htT
        rw [lqtOptimalControl_of_ge_horizon A B Q R r t₀ x₀ hgeT, mulVec_zero, add_zero,
          lqtOptimalTrajectory_succ_of_ge A B Q R r x₀ hge hgeT]

end FiniteHorizonAlgorithm

/-! ### Dynamic programming completion of squares, global optimality, and uniqueness -/

section DynamicProgramming
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ)

/-- Quadratic-linear Bellman potential $\Phi(k, z) = z^\top (S(k) - Q) z + 2\,b(k)^\top z$. -/
noncomputable def lqtBellmanPotential (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (T k : ℕ) (z : n → ℝ) : ℝ :=
  z ⬝ᵥ ((lqtRiccatiSeq A B Q R T k - Q) *ᵥ z) + 2 * (lqtTrackingVec A B Q R r T k ⬝ᵥ z)

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtBellmanPotential`. -/
theorem lqtBellmanPotential_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (T k : ℕ) (z : n → ℝ) :
    lqtBellmanPotential A B Q R r T k z =
      z ⬝ᵥ ((lqtRiccatiSeq A B Q R T k - Q) *ᵥ z) + 2 * (lqtTrackingVec A B Q R r T k ⬝ᵥ z) := rfl

@[simp, grind =]
lemma lqtBellmanPotential_at_horizon (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (T : ℕ) (z : n → ℝ) : lqtBellmanPotential A B Q R r T T z = 0 := by
  simp [lqtBellmanPotential_def]

/-- Trajectory-independent scalar offset $r(t + 1)^\top Q r(t + 1) - (b(t + 1) - Q r(t + 1))^\top B
(B^\top S(t + 1) B + R)^{-1} B^\top (b(t + 1) - Q r(t + 1))$ in the LQT Bellman identity. -/
noncomputable def lqtScalarOffset (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ)
    (T t : ℕ) : ℝ :=
  let w := lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1)
  r (t + 1) ⬝ᵥ (Q *ᵥ r (t + 1)) -
    w ⬝ᵥ ((B * (Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R)⁻¹ * Bᵀ) *ᵥ w)

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtScalarOffset`. -/
theorem lqtScalarOffset_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℕ → n → ℝ) (T t : ℕ) :
    lqtScalarOffset A B Q R r T t =
      r (t + 1) ⬝ᵥ (Q *ᵥ r (t + 1)) -
        (lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1)) ⬝ᵥ
          ((B * (Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R)⁻¹ * Bᵀ) *ᵥ
            (lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1))) := rfl

/-- **Single-step LQT dynamic-programming completion of squares**: for $Q \succeq 0$, $R \succ 0$,
and $t < T$, the stage cost plus $\Phi(t + 1, A z + B u) - \Phi(t, z)$ equals the quadratic
feedback-deviation penalty around `Papers.arxiv_2307_07039.lqtOptimalFeedback` plus
`Papers.arxiv_2307_07039.lqtScalarOffset`. -/
theorem lqt_step_completion_of_squares {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (r : ℕ → n → ℝ) {T t : ℕ} (ht : t < T)
    (z : n → ℝ) (u : m → ℝ) :
    ((A *ᵥ z + B *ᵥ u - r (t + 1)) ⬝ᵥ (Q *ᵥ (A *ᵥ z + B *ᵥ u - r (t + 1))) + u ⬝ᵥ (R *ᵥ u)) +
      lqtBellmanPotential A B Q R r T (t + 1) (A *ᵥ z + B *ᵥ u) -
      lqtBellmanPotential A B Q R r T t z =
      (u - lqtOptimalFeedback A B Q R r T t z) ⬝ᵥ
        ((Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R) *ᵥ
          (u - lqtOptimalFeedback A B Q R r T t z)) + lqtScalarOffset A B Q R r T t := by
  set P := lqtRiccatiSeq A B Q R T (t + 1)
  set H := lqrControlHessian B R P
  set G := lqrGain A B R P
  set w := lqtTrackingVec A B Q R r T (t + 1) - Q *ᵥ r (t + 1)
  set z' := A *ᵥ z + B *ᵥ u
  set v := u + G *ᵥ z
  set c := H⁻¹ *ᵥ (Bᵀ *ᵥ w)
  have hP : P.PosSemidef := posSemidef_lqtRiccatiSeq A B hQ hR T (t + 1)
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hHpos : H.PosDef := posDef_lqrControlHessian B hR hP
  have hHc : H *ᵥ c = Bᵀ *ᵥ w := by
    dsimp only [c]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hHpos.isUnit),
      one_mulVec]
  have htrack_err : (z' - r (t + 1)) ⬝ᵥ (Q *ᵥ (z' - r (t + 1))) =
      z' ⬝ᵥ (Q *ᵥ z') - 2 * ((Q *ᵥ r (t + 1)) ⬝ᵥ z') + r (t + 1) ⬝ᵥ (Q *ᵥ r (t + 1)) := by
    rw [sub_eq_add_neg, hQsymm.add_dotProduct_mulVec_add, mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg, dotProduct_neg, dotProduct_comm z' (Q *ᵥ r (t + 1))]; ring
  have hricc : z ⬝ᵥ (Q *ᵥ z) + u ⬝ᵥ (R *ᵥ u) + z' ⬝ᵥ (P *ᵥ z') =
      z ⬝ᵥ (lqtRiccatiSeq A B Q R T t *ᵥ z) + v ⬝ᵥ (H *ᵥ v) := by
    rw [lqtRiccatiSeq_eq_riccatiStep A B Q R ht]
    exact lqr_step_completion_of_squares A B Q hR hP z u
  have hbt : lqtTrackingVec A B Q R r T t ⬝ᵥ z = w ⬝ᵥ ((A - B * G) *ᵥ z) := by
    rw [lqtTrackingVec_of_lt A B Q R r ht, transpose_add_lqtGainMatrix_mul_transpose]
    change ((A - B * G)ᵀ *ᵥ w) ⬝ᵥ z = w ⬝ᵥ ((A - B * G) *ᵥ z)
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hlin : w ⬝ᵥ z' - lqtTrackingVec A B Q R r T t ⬝ᵥ z = (Bᵀ *ᵥ w) ⬝ᵥ v := by
    have hz' : z' = (A - B * G) *ᵥ z + B *ᵥ v := by
      dsimp only [z', v]; rw [sub_mulVec, mulVec_add, mulVec_mulVec]; abel
    rw [hbt, hz', dotProduct_add, add_sub_cancel_left, dotProduct_mulVec, ← mulVec_transpose]
  have hdev : u - lqtOptimalFeedback A B Q R r T t z = v + c := by
    rw [lqtOptimalFeedback_eq_neg_lqrGain_sub]; dsimp only [v, c, G, H, P, w]; abel
  have hquad_v : (v + c) ⬝ᵥ (H *ᵥ (v + c)) =
      v ⬝ᵥ (H *ᵥ v) + 2 * ((Bᵀ *ᵥ w) ⬝ᵥ v) + w ⬝ᵥ ((B * H⁻¹ * Bᵀ) *ᵥ w) := by
    rw [hHpos.isHermitian.isSymm.add_dotProduct_mulVec_add, hHc, dotProduct_comm v (Bᵀ *ᵥ w)]
    have hcHc : c ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ ((B * H⁻¹ * Bᵀ) *ᵥ w) := by
      dsimp only [c]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec w B (H⁻¹ *ᵥ (Bᵀ *ᵥ w)), ← mulVec_transpose, dotProduct_comm]
    rw [hcHc]; ring
  rw [lqtBellmanPotential_def, lqtBellmanPotential_def, lqtScalarOffset_def,
    hessian_eq_lqrControlHessian B R P]
  change ((z' - r (t + 1)) ⬝ᵥ (Q *ᵥ (z' - r (t + 1))) + u ⬝ᵥ (R *ᵥ u)) +
      (z' ⬝ᵥ ((P - Q) *ᵥ z') + 2 * (lqtTrackingVec A B Q R r T (t + 1) ⬝ᵥ z')) -
      (z ⬝ᵥ ((lqtRiccatiSeq A B Q R T t - Q) *ᵥ z) +
        2 * (lqtTrackingVec A B Q R r T t ⬝ᵥ z)) =
    (u - lqtOptimalFeedback A B Q R r T t z) ⬝ᵥ (H *ᵥ (u - lqtOptimalFeedback A B Q R r T t z)) +
      (r (t + 1) ⬝ᵥ (Q *ᵥ r (t + 1)) - w ⬝ᵥ ((B * H⁻¹ * Bᵀ) *ᵥ w))
  have hwz' : lqtTrackingVec A B Q R r T (t + 1) ⬝ᵥ z' - (Q *ᵥ r (t + 1)) ⬝ᵥ z' = w ⬝ᵥ z' := by
    dsimp only [w]; rw [sub_dotProduct]
  rw [htrack_err, sub_mulVec P Q z', dotProduct_sub,
    sub_mulVec (lqtRiccatiSeq A B Q R T t) Q z, dotProduct_sub, hdev, hquad_v]
  linarith

private lemma lqtFiniteCost_eq_potential_add_sum_of_le {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (r : ℕ → n → ℝ) {t₀ T : ℕ} (hT : t₀ ≤ T)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R t₀ T x₀ r u =
      lqtBellmanPotential A B Q R r T t₀ x₀ +
        (∑ t ∈ Finset.Ico t₀ T, lqtScalarOffset A B Q R r T t) +
        ∑ t ∈ Finset.Ico t₀ T,
          (u t - lqtOptimalFeedback A B Q R r T t (lqtStateTrajectory A B t₀ x₀ u t)) ⬝ᵥ
            ((Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R) *ᵥ
              (u t - lqtOptimalFeedback A B Q R r T t (lqtStateTrajectory A B t₀ x₀ u t))) := by
  let x := lqtStateTrajectory A B t₀ x₀ u
  let Φ := fun k ↦ lqtBellmanPotential A B Q R r T k (x k)
  have htele : ∀ M, t₀ ≤ M → ∑ t ∈ Finset.Ico t₀ M, (Φ (t + 1) - Φ t) = Φ M - Φ t₀ := by
    intro M hM; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right t₀ k),
        ih (Nat.le_add_right t₀ k)]; ring
  have hsum : lqtFiniteCost A B Q R t₀ T x₀ r u + ∑ t ∈ Finset.Ico t₀ T, (Φ (t + 1) - Φ t) =
      (∑ t ∈ Finset.Ico t₀ T,
          (u t - lqtOptimalFeedback A B Q R r T t (x t)) ⬝ᵥ
            ((Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R) *ᵥ
              (u t - lqtOptimalFeedback A B Q R r T t (x t)))) +
        ∑ t ∈ Finset.Ico t₀ T, lqtScalarOffset A B Q R r T t := by
    rw [lqtFiniteCost_eq_sum_Ico, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht₀, htT⟩ := Finset.mem_Ico.mp ht
    have hstep := lqt_step_completion_of_squares A B hQ hR r htT (x t) (u t)
    have hxsucc : lqtStateTrajectory A B t₀ x₀ u (t + 1) = A *ᵥ x t + B *ᵥ u t :=
      lqtStateTrajectory_succ_of_ge A B x₀ u ht₀
    dsimp only [Φ, x] at hstep ⊢; rw [hxsucc]; linarith
  have hΦT : Φ T = 0 := lqtBellmanPotential_at_horizon A B Q R r T (x T)
  have hΦ0 : Φ t₀ = lqtBellmanPotential A B Q R r T t₀ x₀ := by
    dsimp only [Φ, x]; rw [lqtStateTrajectory_at_init]
  rw [htele T hT, hΦT, hΦ0] at hsum; linarith

/-- **Closed-form optimal finite-horizon LQT cost**: for $Q \succeq 0$, $R \succ 0$, and
$t_0 \le T$, $V_f(x^\star, r, u^\star)$ equals $x_0^\top (S(t_0) - Q) x_0 + 2\,b(t_0)^\top x_0$
plus the sum of `Papers.arxiv_2307_07039.lqtScalarOffset` over $t_0 \le t < T$. -/
theorem lqtFiniteCost_lqtOptimalControl_eq {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (r : ℕ → n → ℝ) {t₀ T : ℕ} (hT : t₀ ≤ T) (x₀ : n → ℝ) :
    lqtFiniteCost A B Q R t₀ T x₀ r (lqtOptimalControl A B Q R r t₀ T x₀) =
      x₀ ⬝ᵥ ((lqtRiccatiSeq A B Q R T t₀ - Q) *ᵥ x₀) +
        2 * (lqtTrackingVec A B Q R r T t₀ ⬝ᵥ x₀) +
        ∑ t ∈ Finset.Ico t₀ T, lqtScalarOffset A B Q R r T t := by
  have hzero : (∑ t ∈ Finset.Ico t₀ T,
      (lqtOptimalControl A B Q R r t₀ T x₀ t -
          lqtOptimalFeedback A B Q R r T t
            (lqtStateTrajectory A B t₀ x₀ (lqtOptimalControl A B Q R r t₀ T x₀) t)) ⬝ᵥ
        ((Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R) *ᵥ
          (lqtOptimalControl A B Q R r t₀ T x₀ t -
            lqtOptimalFeedback A B Q R r T t
              (lqtStateTrajectory A B t₀ x₀ (lqtOptimalControl A B Q R r t₀ T x₀) t)))) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by obtain ⟨ht₀, htT⟩ := Finset.mem_Ico.mp ht; simp [ht₀, htT]
  rw [lqtFiniteCost_eq_potential_add_sum_of_le A B hQ hR r hT x₀
    (lqtOptimalControl A B Q R r t₀ T x₀), lqtBellmanPotential_def, hzero, add_zero]

/-- **Finite-horizon LQT completion-of-squares identity**: for $Q \succeq 0$, $R \succ 0$, and any
control sequence $u$, $V_f(x, r, u)$ equals $V_f(x^\star, r, u^\star)$ plus the sum of quadratic
feedback-deviation penalties over $t_0 \le t < T$. -/
theorem lqtFiniteCost_eq_completion_of_squares {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (t₀ T : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ)
    (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R t₀ T x₀ r u =
      lqtFiniteCost A B Q R t₀ T x₀ r (lqtOptimalControl A B Q R r t₀ T x₀) +
        ∑ t ∈ Finset.Ico t₀ T,
          (u t - lqtOptimalFeedback A B Q R r T t (lqtStateTrajectory A B t₀ x₀ u t)) ⬝ᵥ
            ((Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R) *ᵥ
              (u t - lqtOptimalFeedback A B Q R r T t (lqtStateTrajectory A B t₀ x₀ u t))) := by
  by_cases hT : t₀ ≤ T
  · rw [lqtFiniteCost_eq_potential_add_sum_of_le A B hQ hR r hT x₀ u,
      lqtFiniteCost_lqtOptimalControl_eq A B hQ hR r hT x₀, lqtBellmanPotential_def]
  · have hle : T ≤ t₀ := le_of_not_ge hT
    rw [lqtFiniteCost_of_le A B Q R x₀ r u hle, lqtFiniteCost_of_le A B Q R x₀ r _ hle,
      Finset.Ico_eq_empty_of_le hle, Finset.sum_empty, add_zero]

/-- **Global optimality of the finite-horizon LQT controller**: for $Q \succeq 0$, $R \succ 0$, and
every control sequence $u$, $V_f(x^\star, r, u^\star) \le V_f(x, r, u)$. -/
theorem lqtFiniteCost_lqtOptimalControl_le {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (t₀ T : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ)
    (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R t₀ T x₀ r (lqtOptimalControl A B Q R r t₀ T x₀) ≤
      lqtFiniteCost A B Q R t₀ T x₀ r u := by
  rw [lqtFiniteCost_eq_completion_of_squares A B hQ hR t₀ T x₀ r u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ ↦
    posSemidef_quad_nonneg (posDef_lqtHessian A B hQ hR T t).posSemidef _)

/-- **Uniqueness of the finite-horizon LQT optimal control**: for $Q \succeq 0$ and $R \succ 0$,
$V_f(x, r, u) = V_f(x^\star, r, u^\star)$ if and only if $u(t) = u^\star(t)$ for all
$t_0 \le t < T$. -/
theorem lqtFiniteCost_eq_optimal_iff {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (t₀ T : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ)
    (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R t₀ T x₀ r u =
        lqtFiniteCost A B Q R t₀ T x₀ r (lqtOptimalControl A B Q R r t₀ T x₀) ↔
      ∀ t, t₀ ≤ t → t < T → u t = lqtOptimalControl A B Q R r t₀ T x₀ t := by
  refine ⟨fun heq ↦ ?_, fun huv ↦ lqtFiniteCost_congr fun t ht₀ htT ↦ huv t ht₀ htT⟩
  rw [lqtFiniteCost_eq_completion_of_squares A B hQ hR t₀ T x₀ r u, add_eq_left] at heq
  let δ : ℕ → m → ℝ := fun t ↦
    u t - lqtOptimalFeedback A B Q R r T t (lqtStateTrajectory A B t₀ x₀ u t)
  let H : ℕ → Matrix m m ℝ := fun t ↦ Bᵀ * lqtRiccatiSeq A B Q R T (t + 1) * B + R
  have hH : ∀ t, (H t).PosDef := fun t ↦ posDef_lqtHessian A B hQ hR T t
  change (∑ t ∈ Finset.Ico t₀ T, δ t ⬝ᵥ (H t *ᵥ δ t)) = 0 at heq
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
    posSemidef_quad_nonneg (hH t).posSemidef (δ t)] at heq
  have hδ0 : ∀ t, t₀ ≤ t → t < T →
      u t = lqtOptimalFeedback A B Q R r T t (lqtStateTrajectory A B t₀ x₀ u t) := fun t ht₀ htT ↦
    sub_eq_zero.mp ((posDef_quad_eq_zero_iff (hH t) (δ t)).mp
      (heq t (Finset.mem_Ico.mpr ⟨ht₀, htT⟩)))
  have htraj : ∀ k, t₀ + k ≤ T →
      lqtStateTrajectory A B t₀ x₀ u (t₀ + k) =
        lqtOptimalTrajectory A B Q R r t₀ T x₀ (t₀ + k) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hlt : t₀ + k < T := by omega
      rw [← Nat.add_assoc, lqtStateTrajectory_succ_of_ge A B x₀ u (Nat.le_add_right t₀ k),
        hδ0 (t₀ + k) (Nat.le_add_right t₀ k) hlt, ih (Nat.le_of_lt hlt),
        lqtOptimalTrajectory_succ_of_lt A B Q R r x₀ (Nat.le_add_right t₀ k) hlt]
  intro t ht₀ htT; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht₀
  rw [hδ0 (t₀ + k) (Nat.le_add_right t₀ k) htT, htraj k (Nat.le_of_lt htT),
    lqtOptimalControl_of_mem A B Q R r x₀ (Nat.le_add_right t₀ k) htT]

end DynamicProgramming

/-! ### Non-degenerate coupled two-zone benchmark witness -/

section BenchmarkWitness

/-- Concrete two-zone coupled thermal state-space benchmark on `Fin 2` with non-symmetric state
matrix $A$, $B = Q = R = I_2$, $t_0 = 1$, $T = 3$, initial temperatures $x_0 = (50, 50)$, and
staggered nonzero reference $r(t) = (155, 160)$, proving $V_f(x^\star, r, u^\star) <
V_f(x, r, 0)$. -/
theorem lqtFiniteCost_fin2_benchmark_lt_zero :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then (1 / 2 : ℝ) else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₀ : Fin 2 → ℝ := fun _ ↦ 50
    let r : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 155 else 160
    r 2 ≠ 0 ∧
      lqtFiniteCost A B Q R 1 3 x₀ r (lqtOptimalControl A B Q R r 1 3 x₀) <
        lqtFiniteCost A B Q R 1 3 x₀ r 0 := by
  intro A B Q R x₀ r
  have hQ : Q.PosSemidef := PosDef.one.posSemidef
  have hR : R.PosDef := PosDef.one
  refine ⟨fun hr ↦ by have hr0 := congrFun hr 0; norm_num [r] at hr0,
    lt_of_le_of_ne (lqtFiniteCost_lqtOptimalControl_le A B hQ hR 1 3 x₀ r 0) fun heq ↦ ?_⟩
  have hall := (lqtFiniteCost_eq_optimal_iff A B hQ hR 1 3 x₀ r 0).mp heq.symm
  have hu1 : lqtOptimalControl A B Q R r 1 3 x₀ 1 = 0 := (hall 1 le_rfl (by omega)).symm
  have hu2 : lqtOptimalControl A B Q R r 1 3 x₀ 2 = 0 := (hall 2 (by omega) (by omega)).symm
  have hfb1 : lqtOptimalFeedback A B Q R r 3 1 (lqtOptimalTrajectory A B Q R r 1 3 x₀ 1) = 0 := by
    rwa [lqtOptimalControl_of_mem A B Q R r x₀ le_rfl (by omega)] at hu1
  have hx2 : lqtOptimalTrajectory A B Q R r 1 3 x₀ (1 + 1) = A *ᵥ x₀ := by
    rw [lqtOptimalTrajectory_succ_of_lt A B Q R r x₀ le_rfl (by omega), hfb1, mulVec_zero,
      add_zero, lqtOptimalTrajectory_at_init]
  have hfb2 : lqtOptimalFeedback A B Q R r 3 2 (A *ᵥ x₀) = 0 := by
    rw [lqtOptimalControl_of_mem A B Q R r x₀ (by omega) (by omega)] at hu2; rwa [hx2] at hu2
  set H₂ := Bᵀ * lqtRiccatiSeq A B Q R 3 3 * B + R
  have hH₂ : IsUnit H₂ := (posDef_lqtHessian A B hQ hR 3 2).isUnit
  have hmul : H₂ *ᵥ lqtOptimalFeedback A B Q R r 3 2 (A *ᵥ x₀) = 0 := by rw [hfb2, mulVec_zero]
  change H₂ *ᵥ (-(Bᵀ * lqtRiccatiSeq A B Q R 3 3 * B + R)⁻¹ *ᵥ
    (Bᵀ *ᵥ (lqtRiccatiSeq A B Q R 3 3 *ᵥ (A *ᵥ (A *ᵥ x₀)) +
      lqtTrackingVec A B Q R r 3 3 - Q *ᵥ r 3))) = 0 at hmul
  rw [neg_mulVec, mulVec_neg, neg_eq_zero, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH₂), one_mulVec,
    lqtRiccatiSeq_at_horizon, lqtTrackingVec_at_horizon] at hmul
  have hval1 : (Bᵀ *ᵥ (Q *ᵥ (A *ᵥ (A *ᵥ x₀)) + 0 - Q *ᵥ r 3)) 1 = 0 := congrFun hmul 1
  simp only [B, Q, A, x₀, r, transpose_one, one_mulVec, add_zero, Pi.sub_apply, mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply] at hval1
  norm_num at hval1

end BenchmarkWitness

end Papers.arxiv_2307_07039
