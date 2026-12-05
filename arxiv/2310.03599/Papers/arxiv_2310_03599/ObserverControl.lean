module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Zavrakli, Andrew Parnell, and
   Subhrakanti Dey, "Output Feedback Reinforcement Learning with Parameter Optimisation for
   Temperature Control in a Material Extrusion Additive Manufacturing system",
   arXiv:2310.03599 (v1), https://arxiv.org/abs/2310.03599. Original paper copyright (c) 2023
   Eleni Zavrakli, Andrew Parnell, and Subhrakanti Dey, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2310_03599.TrackingProblem

/-!
# Luenberger State Observer and Model-Based LQT Policy Iteration

This module formalizes Section 3 (`\label{section_model_based}`, `main.tex:117–228`) of Eleni
Zavrakli, Andrew Parnell, and Subhrakanti Dey, *Output Feedback Reinforcement Learning with
Parameter Optimisation for Temperature Control in a Material Extrusion Additive Manufacturing
system* (`arXiv:2310.03599v1`):

1. **Luenberger observer and estimation error convergence** (`\eqref{observer_equations}`,
   `main.tex:122–136`): `luenbergerGain`, strict positive definiteness and invertibility of
   `C * Cᵀ + τ • 1` for `0 < τ`, `observerStateTrajectory`, `observerOutputTrajectory`, the
   error recurrence `x(t + 1) - x̂(t + 1) = (A - L * C) *ᵥ (x(t) - x̂(t))`, closed-form decay
   `((A - L * C) ^ t) *ᵥ (x₀ - x̂₀)`, and asymptotic convergence to `0` when
   `(A - L * C).IsSchurStable`.
2. **Augmented state-space system and quadratic tracking cost** (`\eqref{aug_state}`,
   `\eqref{aug_sys_dynamics}`, `\eqref{perf_index3}`, `\eqref{aug_weighting_q}`,
   `main.tex:148–164`): `augState`, `augTransitionMatrix`, `augInputMatrix`, `augWeightMatrix`,
   trajectory equivalence `augState_trajectory_eq`, stage-cost equivalence
   `lqtStageCost_eq_augQuad`, symmetry `isSymm_augWeightMatrix`, and positive semidefiniteness
   `posSemidef_augWeightMatrix`.
3. **Discounted LQT Lyapunov equation and quadratic value function** (`Lemma 1`,
   `\eqref{quad_form_value_function_obs}`, `\eqref{bellman}`, `\eqref{lyapunov}`,
   `main.tex:165–185`): `IsDiscountedLyapunovSol`, `closedLoopStateTrajectory`, summability and
   exact quadratic evaluation `tsum_discounted_closedLoop_cost_eq` (`= X₀ ⬝ᵥ (P *ᵥ X₀)`), and the
   one-step Bellman equation `discounted_quadratic_bellman_eq`.
4. **Model-based LQT policy iteration** (`Algorithm 1`,
   `main.tex:187–224`): policy evaluation `algorithm1PolicyEval` via `Matrix.steinSeries`
   (existence, uniqueness, symmetry, and positive semidefiniteness), policy improvement
   `algorithm1PolicyImprove` (strict positive definiteness and invertibility of
   `R + γ • (B₁ᵀ * P * B₁)`, completion-of-squares global optimality of `u = -(K' *ᵥ X)`, and
   Loewner policy improvement monotonicity).

## Main declarations

- `Papers.arxiv_2310_03599.luenbergerGain`,
  `Papers.arxiv_2310_03599.posDef_mul_transpose_add_smul_one`,
  `Papers.arxiv_2310_03599.isUnit_mul_transpose_add_smul_one`,
  `Papers.arxiv_2310_03599.observerStateTrajectory`,
  `Papers.arxiv_2310_03599.observerOutputTrajectory`,
  `Papers.arxiv_2310_03599.observerError_succ`,
  `Papers.arxiv_2310_03599.observerError_eq_pow_mulVec`,
  `Papers.arxiv_2310_03599.tendsto_observerError_zero`.
- `Papers.arxiv_2310_03599.augState`, `Papers.arxiv_2310_03599.augTransitionMatrix`,
  `Papers.arxiv_2310_03599.augInputMatrix`, `Papers.arxiv_2310_03599.augWeightMatrix`,
  `Papers.arxiv_2310_03599.augState_trajectory_eq`,
  `Papers.arxiv_2310_03599.lqtStageCost_eq_augQuad`,
  `Papers.arxiv_2310_03599.isSymm_augWeightMatrix`,
  `Papers.arxiv_2310_03599.posSemidef_augWeightMatrix`.
- `Papers.arxiv_2310_03599.IsDiscountedLyapunovSol`,
  `Papers.arxiv_2310_03599.closedLoopStateTrajectory`,
  `Papers.arxiv_2310_03599.summable_discounted_closedLoop_cost`,
  `Papers.arxiv_2310_03599.tsum_discounted_closedLoop_cost_eq`,
  `Papers.arxiv_2310_03599.discounted_quadratic_bellman_eq`.
- `Papers.arxiv_2310_03599.algorithm1PolicyEval`,
  `Papers.arxiv_2310_03599.isDiscountedLyapunovSol_algorithm1PolicyEval`,
  `Papers.arxiv_2310_03599.existsUnique_isDiscountedLyapunovSol`,
  `Papers.arxiv_2310_03599.isSymm_algorithm1PolicyEval`,
  `Papers.arxiv_2310_03599.posSemidef_algorithm1PolicyEval`,
  `Papers.arxiv_2310_03599.algorithm1PolicyImprove`,
  `Papers.arxiv_2310_03599.posDef_discountedControlHessian`,
  `Papers.arxiv_2310_03599.isUnit_discountedControlHessian`,
  `Papers.arxiv_2310_03599.discounted_step_completion_of_squares`,
  `Papers.arxiv_2310_03599.le_discounted_step_cost`,
  `Papers.arxiv_2310_03599.discounted_step_cost_eq_iff`,
  `Papers.arxiv_2310_03599.posSemidef_algorithm1PolicyEval_sub_of_policyImprove`.

## Source correspondence

Corresponds to Section 3 (`\label{section_model_based}`, `main.tex:117–228`) of
`main.tex` (`arXiv:2310.03599v1`):
- `\eqref{observer_equations}` (`main.tex:122–125`): `observerStateTrajectory`,
  `observerOutputTrajectory`, `observerError_succ`, `observerError_eq_pow_mulVec`,
  `tendsto_observerError_zero`.
- `L = A Cᵀ Ψ⁻¹` (`main.tex:134–136`): `luenbergerGain`, `posDef_mul_transpose_add_smul_one`,
  `isUnit_mul_transpose_add_smul_one`.
- `\eqref{aug_state}`–`\eqref{aug_weighting_q}` (`main.tex:148–164`): `augState`,
  `augTransitionMatrix`, `augInputMatrix`, `augWeightMatrix`, `augState_trajectory_eq`,
  `lqtStageCost_eq_augQuad`, `isSymm_augWeightMatrix`, `posSemidef_augWeightMatrix`.
- `Lemma 1`, `\eqref{quad_form_value_function_obs}`, `\eqref{bellman}`, `\eqref{lyapunov}`
  (`main.tex:170–185`): `IsDiscountedLyapunovSol`, `closedLoopStateTrajectory`,
  `summable_discounted_closedLoop_cost`, `tsum_discounted_closedLoop_cost_eq`,
  `discounted_quadratic_bellman_eq`.
- `Algorithm 1` (`\label{observer_algorithm}`, `main.tex:187–224`): `algorithm1PolicyEval`,
  `isDiscountedLyapunovSol_algorithm1PolicyEval`, `existsUnique_isDiscountedLyapunovSol`,
  `isSymm_algorithm1PolicyEval`, `posSemidef_algorithm1PolicyEval`, `algorithm1PolicyImprove`,
  `posDef_discountedControlHessian`, `isUnit_discountedControlHessian`,
  `discounted_step_completion_of_squares`, `le_discounted_step_cost`,
  `discounted_step_cost_eq_iff`, `posSemidef_algorithm1PolicyEval_sub_of_policyImprove`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_03599

open Matrix Filter
open scoped Topology

/-! ### 1. Luenberger state observer and estimation error convergence -/

section LuenbergerGain

/-- Regularized Luenberger observer gain `L = A Cᵀ (C Cᵀ + τ I_p)⁻¹` (`main.tex:134–136`). -/
noncomputable def luenbergerGain {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (τ : ℝ) : Matrix n p ℝ :=
  A * Cᵀ * (C * Cᵀ + τ • 1)⁻¹

/-- Definitional unfolding of `luenbergerGain`. -/
theorem luenbergerGain_def {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (τ : ℝ) :
    luenbergerGain A C τ = A * Cᵀ * (C * Cᵀ + τ • 1)⁻¹ := rfl

/-- For any `τ > 0` and measurement matrix `C : Matrix p n ℝ`, the Gram-regularized matrix
`Ψ = C Cᵀ + τ I_p` is strictly positive definite. -/
theorem posDef_mul_transpose_add_smul_one {n p : Type*} [Fintype n] [Finite p] [DecidableEq p]
    (C : Matrix p n ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (C * Cᵀ + τ • (1 : Matrix p p ℝ)).PosDef := by
  have := Fintype.ofFinite p
  have hCCt : (C * Cᵀ).PosSemidef := by
    have hsymm : (C * Cᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_transpose]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [add_comm]
  exact (PosDef.one.smul hτ).add_posSemidef hCCt

/-- For any `τ > 0` and `C : Matrix p n ℝ`, `Ψ = C Cᵀ + τ I_p` is invertible (`IsUnit`). -/
theorem isUnit_mul_transpose_add_smul_one {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsUnit (C * Cᵀ + τ • (1 : Matrix p p ℝ)) :=
  (posDef_mul_transpose_add_smul_one C hτ).isUnit

/-- Right-multiplication identity `luenbergerGain A C τ * (C Cᵀ + τ I_p) = A Cᵀ` for `τ > 0`. -/
theorem luenbergerGain_mul_transpose_add_smul_one {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) {τ : ℝ} (hτ : 0 < τ) :
    luenbergerGain A C τ * (C * Cᵀ + τ • 1) = A * Cᵀ := by
  rw [luenbergerGain_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul, Matrix.mul_one]
  exact (isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_add_smul_one C hτ)

end LuenbergerGain

section LuenbergerObserver

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Luenberger observer state trajectory `x̂(t)` (`\eqref{observer_equations}`, `main.tex:122–125`)
defined by `x̂(0) = x̂₀` and `x̂(t + 1) = A x̂(t) + B u(t) + L (y(t) - C x̂(t))`. -/
def observerStateTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => xHat₀
  | t + 1 =>
    let xHat := observerStateTrajectory A B C L xHat₀ y u t
    A *ᵥ xHat + B *ᵥ u t + L *ᵥ (y t - C *ᵥ xHat)

/-- Definitional unfolding of `observerStateTrajectory`. -/
theorem observerStateTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    observerStateTrajectory A B C L xHat₀ y u =
      Nat.rec xHat₀ (fun t xHat ↦ A *ᵥ xHat + B *ᵥ u t + L *ᵥ (y t - C *ᵥ xHat)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [observerStateTrajectory, ih]

/-- At time `t = 0`, `observerStateTrajectory A B C L xHat₀ y u 0` equals `xHat₀`. -/
@[simp, grind =]
lemma observerStateTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    observerStateTrajectory A B C L xHat₀ y u 0 = xHat₀ := rfl

/-- One-step Luenberger observer state update (`\eqref{observer_equations}`). -/
@[simp, grind =]
lemma observerStateTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    observerStateTrajectory A B C L xHat₀ y u (t + 1) =
      A *ᵥ observerStateTrajectory A B C L xHat₀ y u t + B *ᵥ u t +
        L *ᵥ (y t - C *ᵥ observerStateTrajectory A B C L xHat₀ y u t) := rfl

/-- Estimated sensor output trajectory `ŷ(t) = C x̂(t)` (`\eqref{observer_equations}`). -/
def observerOutputTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) (t : ℕ) : p → ℝ :=
  C *ᵥ observerStateTrajectory A B C L xHat₀ y u t

/-- Definitional unfolding of `observerOutputTrajectory`. -/
theorem observerOutputTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    observerOutputTrajectory A B C L xHat₀ y u t =
      C *ᵥ observerStateTrajectory A B C L xHat₀ y u t := rfl

/-- Evaluation of `observerOutputTrajectory` at time `t`. -/
@[simp, grind =]
lemma observerOutputTrajectory_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    observerOutputTrajectory A B C L xHat₀ y u t =
      C *ᵥ observerStateTrajectory A B C L xHat₀ y u t := rfl

/-- One-step state estimation error recurrence
`x(t + 1) - x̂(t + 1) = (A - L C) (x(t) - x̂(t))` along the system output `y = C x`. -/
theorem observerError_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (x₀ xHat₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    stateTrajectory A B x₀ u (t + 1) -
        observerStateTrajectory A B C L xHat₀ (outputTrajectory A B C x₀ u) u (t + 1) =
      (A - L * C) *ᵥ
        (stateTrajectory A B x₀ u t -
          observerStateTrajectory A B C L xHat₀ (outputTrajectory A B C x₀ u) u t) := by
  rw [stateTrajectory_succ, observerStateTrajectory_succ, outputTrajectory_apply, sub_mulVec,
    mulVec_sub, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec]
  abel

/-- Closed-form estimation error `x(t) - x̂(t) = (A - L C)^t (x₀ - x̂₀)` at step `t : ℕ`. -/
theorem observerError_eq_pow_mulVec [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (L : Matrix n p ℝ) (x₀ xHat₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    stateTrajectory A B x₀ u t -
        observerStateTrajectory A B C L xHat₀ (outputTrajectory A B C x₀ u) u t =
      ((A - L * C) ^ t) *ᵥ (x₀ - xHat₀) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [observerError_succ, ih, mulVec_mulVec, ← pow_succ']

/-- Exact initialization: if `x̂₀ = x₀`, then `x̂(t) = x(t)` for every `t : ℕ`. -/
theorem observerStateTrajectory_eq_of_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (L : Matrix n p ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    observerStateTrajectory A B C L x₀ (outputTrajectory A B C x₀ u) u t =
      stateTrajectory A B x₀ u t := by
  classical
  have herr := observerError_eq_pow_mulVec A B C L x₀ x₀ u t
  rw [sub_self, mulVec_zero, sub_eq_zero] at herr
  exact herr.symm

/-- Asymptotic state estimation convergence (`main.tex:126–136`): whenever `A - L C` is Schur
stable, the Luenberger observer estimation error `x(t) - x̂(t)` converges to `0` as `t → ∞` for
every initial state `x₀`, initial estimate `x̂₀`, and input sequence `u`. -/
theorem tendsto_observerError_zero [DecidableEq n] {A : Matrix n n ℝ} {L : Matrix n p ℝ}
    {C : Matrix p n ℝ} (hALC : (A - L * C).IsSchurStable)
    (B : Matrix n m ℝ) (x₀ xHat₀ : n → ℝ) (u : ℕ → m → ℝ) :
    Tendsto
      (fun t : ℕ ↦
        stateTrajectory A B x₀ u t -
          observerStateTrajectory A B C L xHat₀ (outputTrajectory A B C x₀ u) u t)
      atTop (𝓝 0) := by
  simp_rw [observerError_eq_pow_mulVec]
  rw [tendsto_pi_nhds]
  intro i
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ (M *ᵥ (x₀ - xHat₀)) i) := by fun_prop
  have hlim := (hcont.tendsto 0).comp (isSchurStable_iff.mp hALC)
  rwa [zero_mulVec, Pi.zero_apply] at hlim

end LuenbergerObserver

/-! ### 2. Augmented state-space system and quadratic tracking cost -/

section AugmentedDefs

/-- Augmented state vector `X(t) = [x(t); r(t)] : n ⊕ p → ℝ` (`\eqref{aug_state}`,
`main.tex:149–152`). -/
def augState {n p : Type*} (x : n → ℝ) (r : p → ℝ) : n ⊕ p → ℝ :=
  Sum.elim x r

/-- Definitional unfolding of `augState`. -/
theorem augState_def {n p : Type*} (x : n → ℝ) (r : p → ℝ) :
    augState x r = Sum.elim x r := rfl

/-- Left block evaluation of `augState x r`. -/
@[simp, grind =]
lemma augState_inl {n p : Type*} (x : n → ℝ) (r : p → ℝ) (i : n) :
    augState x r (Sum.inl i) = x i := rfl

/-- Right block evaluation of `augState x r`. -/
@[simp, grind =]
lemma augState_inr {n p : Type*} (x : n → ℝ) (r : p → ℝ) (j : p) :
    augState x r (Sum.inr j) = r j := rfl

/-- Augmented block-diagonal transition matrix `T = diag(A, F)` (`\eqref{aug_sys_dynamics}`,
`main.tex:154–157`). -/
def augTransitionMatrix {n p : Type*} (A : Matrix n n ℝ) (F : Matrix p p ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  Matrix.fromBlocks A 0 0 F

/-- Definitional unfolding of `augTransitionMatrix`. -/
theorem augTransitionMatrix_def {n p : Type*} (A : Matrix n n ℝ) (F : Matrix p p ℝ) :
    augTransitionMatrix A F = Matrix.fromBlocks A 0 0 F := rfl

/-- Augmented input matrix `B₁ = [B; 0]` (`\eqref{aug_sys_dynamics}`, `main.tex:154–157`). -/
def augInputMatrix {n m p : Type*} (B : Matrix n m ℝ) : Matrix (n ⊕ p) m ℝ :=
  Matrix.fromRows B 0

/-- Definitional unfolding of `augInputMatrix`. -/
theorem augInputMatrix_def {n m p : Type*} (B : Matrix n m ℝ) :
    (augInputMatrix B : Matrix (n ⊕ p) m ℝ) = Matrix.fromRows B 0 := rfl

/-- Action of `augInputMatrix B` on `u : m → ℝ`. -/
@[simp, grind =]
theorem augInputMatrix_mulVec {n m p : Type*} [Fintype m]
    (B : Matrix n m ℝ) (u : m → ℝ) :
    (augInputMatrix B : Matrix (n ⊕ p) m ℝ) *ᵥ u = augState (B *ᵥ u) 0 := by
  rw [augInputMatrix_def, fromRows_mulVec, zero_mulVec, augState_def]

/-- Augmented state weighting matrix `Q₁ = [[Cᵀ Q C, -Cᵀ Q], [-Q C, Q]]`
(`\eqref{aug_weighting_q}`, `main.tex:162–164`). -/
def augWeightMatrix {n p : Type*} [Fintype p] (C : Matrix p n ℝ) (Q : Matrix p p ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  Matrix.fromBlocks (Cᵀ * Q * C) (-Cᵀ * Q) (-Q * C) Q

/-- Definitional unfolding of `augWeightMatrix`. -/
theorem augWeightMatrix_def {n p : Type*} [Fintype p] (C : Matrix p n ℝ) (Q : Matrix p p ℝ) :
    augWeightMatrix C Q = Matrix.fromBlocks (Cᵀ * Q * C) (-Cᵀ * Q) (-Q * C) Q := rfl

/-- `augWeightMatrix C Q` is symmetric whenever `Q` is symmetric. -/
theorem isSymm_augWeightMatrix {n p : Type*} [Fintype p] (C : Matrix p n ℝ) {Q : Matrix p p ℝ}
    (hQ : Q.IsSymm) :
    (augWeightMatrix C Q).IsSymm := by
  simp [IsSymm, augWeightMatrix_def, fromBlocks_transpose, transpose_mul, hQ.eq,
    Matrix.mul_assoc]

end AugmentedDefs

section AugmentedSystem

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Action of `augTransitionMatrix A F` on `augState x r`. -/
@[simp, grind =]
theorem augTransitionMatrix_mulVec (A : Matrix n n ℝ) (F : Matrix p p ℝ)
    (x : n → ℝ) (r : p → ℝ) :
    augTransitionMatrix A F *ᵥ augState x r = augState (A *ᵥ x) (F *ᵥ r) := by
  ext idx
  cases idx with
  | inl i => simp [augTransitionMatrix, augState, mulVec, dotProduct]
  | inr j => simp [augTransitionMatrix, augState, mulVec, dotProduct]

/-- Action of `augWeightMatrix C Q` on `augState x r`. -/
theorem augWeightMatrix_mulVec (C : Matrix p n ℝ) (Q : Matrix p p ℝ)
    (x : n → ℝ) (r : p → ℝ) :
    augWeightMatrix C Q *ᵥ augState x r =
      augState ((Cᵀ * Q * C) *ᵥ x + (-Cᵀ * Q) *ᵥ r) ((-Q * C) *ᵥ x + Q *ᵥ r) := by
  ext idx
  cases idx with
  | inl i => simp [augWeightMatrix, augState, mulVec, dotProduct]
  | inr j => simp [augWeightMatrix, augState, mulVec, dotProduct]

/-- **Augmented state trajectory identity** (`\eqref{aug_sys_dynamics}`, `main.tex:154–156`):
evolving `(augTransitionMatrix A F, augInputMatrix B)` from `augState x₀ r₀` under `u` yields
`augState (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t)` at every time `t : ℕ`. -/
theorem augState_trajectory_eq [DecidableEq p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (F : Matrix p p ℝ) (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    stateTrajectory (augTransitionMatrix A F) (augInputMatrix B) (augState x₀ r₀) u t =
      augState (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [stateTrajectory_succ, ih, augTransitionMatrix_mulVec, augInputMatrix_mulVec,
      stateTrajectory_succ, refTrajectory_succ]
    ext idx
    cases idx <;> simp [augState]

/-- **Augmented stage-cost identity** (`\eqref{perf_index3}`, `main.tex:158–164`): the tracking
stage cost `(C x - r)ᵀ Q (C x - r) + uᵀ R u` equals the augmented quadratic form
`Xᵀ Q₁ X + uᵀ R u` for `X = augState x r`. -/
theorem lqtStageCost_eq_augQuad (C : Matrix p n ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (r : p → ℝ) (u : m → ℝ) :
    lqtStateStageCost C Q R x r u =
      augState x r ⬝ᵥ (augWeightMatrix C Q *ᵥ augState x r) + u ⬝ᵥ (R *ᵥ u) := by
  rw [lqtStateStageCost_def, augWeightMatrix_mulVec]
  congr 1
  have hsum :
      augState x r ⬝ᵥ
        augState ((Cᵀ * Q * C) *ᵥ x + (-Cᵀ * Q) *ᵥ r) ((-Q * C) *ᵥ x + Q *ᵥ r) =
      x ⬝ᵥ ((Cᵀ * Q * C) *ᵥ x + (-Cᵀ * Q) *ᵥ r) +
        r ⬝ᵥ ((-Q * C) *ᵥ x + Q *ᵥ r) := by
    simp [augState, dotProduct]
  rw [hsum, dotProduct_add, dotProduct_add]
  have h1 : x ⬝ᵥ ((Cᵀ * Q * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (Q *ᵥ (C *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x Cᵀ (Q *ᵥ (C *ᵥ x)), vecMul_transpose]
  have h2 : x ⬝ᵥ ((-Cᵀ * Q) *ᵥ r) = -((C *ᵥ x) ⬝ᵥ (Q *ᵥ r)) := by
    rw [Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
      dotProduct_mulVec x Cᵀ (Q *ᵥ r), vecMul_transpose]
  have h3 : r ⬝ᵥ ((-Q * C) *ᵥ x) = -(r ⬝ᵥ (Q *ᵥ (C *ᵥ x))) := by
    rw [Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  rw [h1, h2, h3, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  ring

end AugmentedSystem

/-- `augWeightMatrix C Q` is positive semidefinite whenever `Q` is positive semidefinite. -/
theorem posSemidef_augWeightMatrix {n p : Type*} [Finite n] [Fintype p]
    (C : Matrix p n ℝ) {Q : Matrix p p ℝ} (hQ : Q.PosSemidef) :
    (augWeightMatrix C Q).PosSemidef := by
  have := Fintype.ofFinite n
  have hsymm : (augWeightMatrix C Q).IsSymm :=
    isSymm_augWeightMatrix C (isHermitian_iff_isSymm.mp hQ.isHermitian)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun X ↦ ?_
  have hX : X = augState (X ∘ Sum.inl) (X ∘ Sum.inr) := by
    ext idx
    cases idx <;> rfl
  rw [star_trivial, hX]
  have hquad := lqtStageCost_eq_augQuad C Q (0 : Matrix Unit Unit ℝ) (X ∘ Sum.inl) (X ∘ Sum.inr) 0
  rw [lqtStateStageCost_def, mulVec_zero, dotProduct_zero, add_zero, add_zero] at hquad
  rw [← hquad]
  simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (C *ᵥ (X ∘ Sum.inl) - (X ∘ Sum.inr))

/-! ### 3. Discounted LQT Lyapunov equation and quadratic value function -/

section DiscountedLyapunov

variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- Discounted LQT Lyapunov equation
`P = Q₁ + Kᵀ R K + γ (T - B₁ K)ᵀ P (T - B₁ K)` (`\eqref{lyapunov}` and Algorithm 1 Step 3(ii),
`main.tex:181–205`). -/
def IsDiscountedLyapunovSol (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ) (Q₁ : Matrix ι ι ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K : Matrix m ι ℝ) (P : Matrix ι ι ℝ) : Prop :=
  P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K))

/-- Definitional unfolding of `IsDiscountedLyapunovSol`. -/
theorem isDiscountedLyapunovSol_def (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ) (Q₁ : Matrix ι ι ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K : Matrix m ι ℝ) (P : Matrix ι ι ℝ) :
    IsDiscountedLyapunovSol T B₁ Q₁ R γ K P =
      (P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K))) := rfl

/-- Characterization of `IsDiscountedLyapunovSol`. -/
@[simp, grind =]
lemma isDiscountedLyapunovSol_iff (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ) (Q₁ : Matrix ι ι ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K : Matrix m ι ℝ) (P : Matrix ι ι ℝ) :
    IsDiscountedLyapunovSol T B₁ Q₁ R γ K P ↔
      P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K)) := Iff.rfl

/-- Equivalence between `IsDiscountedLyapunovSol` and Stein's discrete Lyapunov equation for the
discount-scaled closed-loop matrix `√γ • (T - B₁ * K)` when `0 ≤ γ`. -/
theorem isDiscountedLyapunovSol_iff_steinLinearMap (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (Q₁ : Matrix ι ι ℝ) (R : Matrix m m ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (K : Matrix m ι ℝ)
    (P : Matrix ι ι ℝ) :
    IsDiscountedLyapunovSol T B₁ Q₁ R γ K P ↔
      steinLinearMap (√γ • (T - B₁ * K)) P = Q₁ + Kᵀ * R * K := by
  have hsmul :
      (√γ • (T - B₁ * K))ᵀ * P * (√γ • (T - B₁ * K)) =
        γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K)) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Real.mul_self_sqrt hγ]
  rw [isDiscountedLyapunovSol_def, steinLinearMap_apply, hsmul, sub_eq_iff_eq_add, add_comm]

/-- Closed-loop state trajectory `X(t)` under static state feedback `u(t) = -K X(t)`, defined by
`X(0) = X₀` and `X(t + 1) = T X(t) + B₁ (-K X(t))`. -/
def closedLoopStateTrajectory (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ) (K : Matrix m ι ℝ)
    (X₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => X₀
  | t + 1 =>
    let X := closedLoopStateTrajectory T B₁ K X₀ t
    T *ᵥ X + B₁ *ᵥ (-(K *ᵥ X))

/-- At time `t = 0`, `closedLoopStateTrajectory T B₁ K X₀ 0` equals `X₀`. -/
@[simp, grind =]
lemma closedLoopStateTrajectory_zero (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ) (K : Matrix m ι ℝ)
    (X₀ : ι → ℝ) :
    closedLoopStateTrajectory T B₁ K X₀ 0 = X₀ := rfl

/-- One-step update of `closedLoopStateTrajectory`. -/
@[simp, grind =]
lemma closedLoopStateTrajectory_succ (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ) (K : Matrix m ι ℝ)
    (X₀ : ι → ℝ) (t : ℕ) :
    closedLoopStateTrajectory T B₁ K X₀ (t + 1) =
      T *ᵥ closedLoopStateTrajectory T B₁ K X₀ t +
        B₁ *ᵥ (-(K *ᵥ closedLoopStateTrajectory T B₁ K X₀ t)) := rfl

/-- `closedLoopStateTrajectory` equals `stateTrajectory` under the feedback sequence
`t ↦ -(K *ᵥ X(t))`. -/
theorem closedLoopStateTrajectory_eq_stateTrajectory (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (K : Matrix m ι ℝ) (X₀ : ι → ℝ) :
    closedLoopStateTrajectory T B₁ K X₀ =
      stateTrajectory T B₁ X₀ (fun t ↦ -(K *ᵥ closedLoopStateTrajectory T B₁ K X₀ t)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [closedLoopStateTrajectory_succ, stateTrajectory_succ, ih]

/-- Closed-loop one-step transition `X(t + 1) = (T - B₁ K) X(t)`. -/
theorem closedLoopStateTrajectory_succ_eq_sub (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (K : Matrix m ι ℝ) (X₀ : ι → ℝ) (t : ℕ) :
    closedLoopStateTrajectory T B₁ K X₀ (t + 1) =
      (T - B₁ * K) *ᵥ closedLoopStateTrajectory T B₁ K X₀ t := by
  rw [closedLoopStateTrajectory_succ, mulVec_neg, sub_mulVec, mulVec_mulVec, sub_eq_add_neg]

/-- Closed-form closed-loop state `X(t) = (T - B₁ K)^t X₀`. -/
theorem closedLoopStateTrajectory_eq_pow_mulVec [DecidableEq ι] (T : Matrix ι ι ℝ)
    (B₁ : Matrix ι m ℝ) (K : Matrix m ι ℝ) (X₀ : ι → ℝ) (t : ℕ) :
    closedLoopStateTrajectory T B₁ K X₀ t = ((T - B₁ * K) ^ t) *ᵥ X₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [closedLoopStateTrajectory_succ_eq_sub, ih, mulVec_mulVec, ← pow_succ']

private lemma discounted_closedLoop_term_eq [DecidableEq ι] (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (Q₁ : Matrix ι ι ℝ) (R : Matrix m m ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (K : Matrix m ι ℝ)
    (X₀ : ι → ℝ) (t : ℕ) :
    γ ^ t *
        (closedLoopStateTrajectory T B₁ K X₀ t ⬝ᵥ
            (Q₁ *ᵥ closedLoopStateTrajectory T B₁ K X₀ t) +
          (-(K *ᵥ closedLoopStateTrajectory T B₁ K X₀ t)) ⬝ᵥ
            (R *ᵥ (-(K *ᵥ closedLoopStateTrajectory T B₁ K X₀ t)))) =
      X₀ ⬝ᵥ
        ((((√γ • (T - B₁ * K))ᵀ ^ t) * (Q₁ + Kᵀ * R * K) * ((√γ • (T - B₁ * K)) ^ t)) *ᵥ X₀) := by
  set X := closedLoopStateTrajectory T B₁ K X₀ t
  have hX : X = ((T - B₁ * K) ^ t) *ᵥ X₀ := closedLoopStateTrajectory_eq_pow_mulVec T B₁ K X₀ t
  have hstage :
      X ⬝ᵥ (Q₁ *ᵥ X) + (-(K *ᵥ X)) ⬝ᵥ (R *ᵥ (-(K *ᵥ X))) =
        X ⬝ᵥ ((Q₁ + Kᵀ * R * K) *ᵥ X) := by
    rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, add_mulVec, dotProduct_add,
      Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec X Kᵀ (R *ᵥ (K *ᵥ X)), vecMul_transpose]
  have hγt : γ ^ t = √γ ^ t * √γ ^ t := by
    rw [← mul_pow, Real.mul_self_sqrt hγ]
  have hpow : (√γ • (T - B₁ * K)) ^ t *ᵥ X₀ = √γ ^ t • X := by
    rw [smul_pow, smul_mulVec, ← hX]
  have hpowT : ((√γ • (T - B₁ * K))ᵀ ^ t) = (√γ ^ t) • ((T - B₁ * K) ^ t)ᵀ := by
    rw [← transpose_pow, smul_pow, transpose_smul]
  rw [hstage, hγt, hpowT, Matrix.mul_assoc, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    hpow, smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_mulVec X₀ ((T - B₁ * K) ^ t)ᵀ _, vecMul_transpose, ← hX]
  simp only [smul_eq_mul]
  ring

/-- Summability of the infinite-horizon discounted quadratic cost along `closedLoopStateTrajectory`
whenever `0 ≤ γ` and `√γ • (T - B₁ * K)` is Schur stable. -/
theorem summable_discounted_closedLoop_cost [DecidableEq ι] (T : Matrix ι ι ℝ)
    (B₁ : Matrix ι m ℝ) (Q₁ : Matrix ι ι ℝ) (R : Matrix m m ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {K : Matrix m ι ℝ} (hstab : (√γ • (T - B₁ * K)).IsSchurStable) (X₀ : ι → ℝ) :
    Summable fun t : ℕ ↦
      γ ^ t *
        (closedLoopStateTrajectory T B₁ K X₀ t ⬝ᵥ
            (Q₁ *ᵥ closedLoopStateTrajectory T B₁ K X₀ t) +
          (-(K *ᵥ closedLoopStateTrajectory T B₁ K X₀ t)) ⬝ᵥ
            (R *ᵥ (-(K *ᵥ closedLoopStateTrajectory T B₁ K X₀ t)))) := by
  have hlin : Continuous (fun M : Matrix ι ι ℝ ↦ X₀ ⬝ᵥ (M *ᵥ X₀)) := by fun_prop
  let φ : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ X₀ ⬝ᵥ (M *ᵥ X₀)
      map_add' := fun M N ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply]
      cont := hlin }
  refine ((hstab.hasSum_steinSeries (Q₁ + Kᵀ * R * K)).map φ φ.continuous).summable.congr fun t ↦ ?_
  exact (discounted_closedLoop_term_eq T B₁ Q₁ R hγ K X₀ t).symm

/-- **Quadratic value-function evaluation** (`Lemma 1`, `\eqref{quad_form_value_function_obs}`,
`main.tex:170–176`): if `0 ≤ γ`, `√γ • (T - B₁ * K)` is Schur stable, and `P` solves the
discounted LQT Lyapunov equation `IsDiscountedLyapunovSol T B₁ Q₁ R γ K P`, then the discounted
infinite-horizon cost under `u(t) = -K X(t)` equals `X₀ᵀ P X₀`. -/
theorem tsum_discounted_closedLoop_cost_eq [DecidableEq ι] {T : Matrix ι ι ℝ}
    {B₁ : Matrix ι m ℝ} {Q₁ : Matrix ι ι ℝ} {R : Matrix m m ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    {K : Matrix m ι ℝ} {P : Matrix ι ι ℝ}
    (hstab : (√γ • (T - B₁ * K)).IsSchurStable)
    (hlyap : IsDiscountedLyapunovSol T B₁ Q₁ R γ K P) (X₀ : ι → ℝ) :
    (∑' t : ℕ,
        γ ^ t *
          (closedLoopStateTrajectory T B₁ K X₀ t ⬝ᵥ
              (Q₁ *ᵥ closedLoopStateTrajectory T B₁ K X₀ t) +
            (-(K *ᵥ closedLoopStateTrajectory T B₁ K X₀ t)) ⬝ᵥ
              (R *ᵥ (-(K *ᵥ closedLoopStateTrajectory T B₁ K X₀ t))))) =
      X₀ ⬝ᵥ (P *ᵥ X₀) := by
  have hP : P = steinSeries (√γ • (T - B₁ * K)) (Q₁ + Kᵀ * R * K) :=
    hstab.eq_steinSeries_of_steinLinearMap_eq
      ((isDiscountedLyapunovSol_iff_steinLinearMap T B₁ Q₁ R hγ K P).mp hlyap)
  have hlin : Continuous (fun M : Matrix ι ι ℝ ↦ X₀ ⬝ᵥ (M *ᵥ X₀)) := by fun_prop
  let φ : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ X₀ ⬝ᵥ (M *ᵥ X₀)
      map_add' := fun M N ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply]
      cont := hlin }
  have hsum := ((hstab.hasSum_steinSeries (Q₁ + Kᵀ * R * K)).map φ φ.continuous).tsum_eq
  rw [← hP] at hsum
  exact (tsum_congr fun t ↦ discounted_closedLoop_term_eq T B₁ Q₁ R hγ K X₀ t).trans hsum

/-- **Quadratic Bellman functional equation** (`\eqref{bellman}`, `main.tex:178–180`): for any
solution `P` to `IsDiscountedLyapunovSol T B₁ Q₁ R γ K P` and any state `X : ι → ℝ`,
`Xᵀ P X = Xᵀ Q₁ X + (-K X)ᵀ R (-K X) + γ X'ᵀ P X'` where `X' = T X + B₁ (-K X)`. -/
theorem discounted_quadratic_bellman_eq {T : Matrix ι ι ℝ} {B₁ : Matrix ι m ℝ}
    {Q₁ : Matrix ι ι ℝ} {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m ι ℝ} {P : Matrix ι ι ℝ}
    (hlyap : IsDiscountedLyapunovSol T B₁ Q₁ R γ K P) (X : ι → ℝ) :
    X ⬝ᵥ (P *ᵥ X) =
      X ⬝ᵥ (Q₁ *ᵥ X) + (-(K *ᵥ X)) ⬝ᵥ (R *ᵥ (-(K *ᵥ X))) +
        γ * ((T *ᵥ X + B₁ *ᵥ (-(K *ᵥ X))) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ (-(K *ᵥ X))))) := by
  have hstep : T *ᵥ X + B₁ *ᵥ (-(K *ᵥ X)) = (T - B₁ * K) *ᵥ X := by
    rw [mulVec_neg, sub_mulVec, mulVec_mulVec, sub_eq_add_neg]
  rw [hstep]
  calc X ⬝ᵥ (P *ᵥ X)
      = X ⬝ᵥ ((Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K))) *ᵥ X) := by
          nth_rw 1 [hlyap]
    _ = X ⬝ᵥ (Q₁ *ᵥ X) + X ⬝ᵥ ((Kᵀ * R * K) *ᵥ X) +
          γ * (X ⬝ᵥ (((T - B₁ * K)ᵀ * P * (T - B₁ * K)) *ᵥ X)) := by
          rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec,
            dotProduct_smul, smul_eq_mul]
    _ = X ⬝ᵥ (Q₁ *ᵥ X) + (-(K *ᵥ X)) ⬝ᵥ (R *ᵥ (-(K *ᵥ X))) +
          γ * (((T - B₁ * K) *ᵥ X) ⬝ᵥ (P *ᵥ ((T - B₁ * K) *ᵥ X))) := by
          have hK : X ⬝ᵥ ((Kᵀ * R * K) *ᵥ X) = (-(K *ᵥ X)) ⬝ᵥ (R *ᵥ (-(K *ᵥ X))) := by
            rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, Matrix.mul_assoc,
              ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec X Kᵀ (R *ᵥ (K *ᵥ X)),
              vecMul_transpose]
          have hT :
              X ⬝ᵥ (((T - B₁ * K)ᵀ * P * (T - B₁ * K)) *ᵥ X) =
                ((T - B₁ * K) *ᵥ X) ⬝ᵥ (P *ᵥ ((T - B₁ * K) *ᵥ X)) := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
              dotProduct_mulVec X (T - B₁ * K)ᵀ (P *ᵥ ((T - B₁ * K) *ᵥ X)), vecMul_transpose]
          rw [hK, hT]

/-- **Augmented LQT performance index evaluation**: for an augmented state-feedback gain `K`,
the policy `u(t) = -K X(t)` starting from `X₀ = augState x₀ r₀` is summable and achieves
`lqtPerformanceIndex A B C F Q R γ x₀ r₀ u = augState x₀ r₀ ⬝ᵥ (P *ᵥ augState x₀ r₀)`. -/
theorem lqtPerformanceIndex_augFeedback_eq {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {F : Matrix p p ℝ} {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    {K : Matrix m (n ⊕ p) ℝ} {P : Matrix (n ⊕ p) (n ⊕ p) ℝ}
    (hstab : (√γ • (augTransitionMatrix A F - augInputMatrix B * K)).IsSchurStable)
    (hlyap : IsDiscountedLyapunovSol (augTransitionMatrix A F) (augInputMatrix B)
      (augWeightMatrix C Q) R γ K P)
    (x₀ : n → ℝ) (r₀ : p → ℝ) :
    let X := closedLoopStateTrajectory (augTransitionMatrix A F) (augInputMatrix B) K
      (augState x₀ r₀)
    let u : ℕ → m → ℝ := fun t ↦ -(K *ᵥ X t)
    IsSummableLqtPolicy A B C F Q R γ x₀ r₀ u ∧
      lqtPerformanceIndex A B C F Q R γ x₀ r₀ u = augState x₀ r₀ ⬝ᵥ (P *ᵥ augState x₀ r₀) := by
  intro X u
  have htraj : ∀ t : ℕ,
      X t = augState (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) := by
    intro t
    have hcl : X = stateTrajectory (augTransitionMatrix A F) (augInputMatrix B)
        (augState x₀ r₀) u :=
      closedLoopStateTrajectory_eq_stateTrajectory _ _ _ _
    rw [hcl, augState_trajectory_eq]
  have hterm : ∀ t : ℕ,
      γ ^ t *
          lqtStateStageCost C Q R (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) (u t) =
        γ ^ t *
          (X t ⬝ᵥ (augWeightMatrix C Q *ᵥ X t) +
            (-(K *ᵥ X t)) ⬝ᵥ (R *ᵥ (-(K *ᵥ X t)))) := by
    intro t
    rw [lqtStageCost_eq_augQuad, ← htraj t]
  refine ⟨?_, ?_⟩
  · exact (summable_discounted_closedLoop_cost (augTransitionMatrix A F) (augInputMatrix B)
      (augWeightMatrix C Q) R hγ hstab (augState x₀ r₀)).congr fun t ↦ (hterm t).symm
  · rw [lqtPerformanceIndex_def]
    exact (tsum_congr hterm).trans
      (tsum_discounted_closedLoop_cost_eq hγ hstab hlyap (augState x₀ r₀))

end DiscountedLyapunov

/-! ### 4. Model-based LQT policy iteration (Algorithm 1) -/

section PolicyEvaluation

variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- **Algorithm 1 Policy Evaluation** (`\label{observer_algorithm}` Step 3(ii), `main.tex:201`):
closed-form solution `P^{j+1} = steinSeries (√γ • (T - B₁ K^j)) (Q₁ + (K^j)ᵀ R K^j)` to the
discounted LQT Lyapunov equation. -/
noncomputable def algorithm1PolicyEval [DecidableEq ι] (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (Q₁ : Matrix ι ι ℝ) (R : Matrix m m ℝ) (γ : ℝ) (K : Matrix m ι ℝ) : Matrix ι ι ℝ :=
  Matrix.steinSeries (√γ • (T - B₁ * K)) (Q₁ + Kᵀ * R * K)

/-- Definitional unfolding of `algorithm1PolicyEval`. -/
theorem algorithm1PolicyEval_def [DecidableEq ι] (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (Q₁ : Matrix ι ι ℝ) (R : Matrix m m ℝ) (γ : ℝ) (K : Matrix m ι ℝ) :
    algorithm1PolicyEval T B₁ Q₁ R γ K =
      Matrix.steinSeries (√γ • (T - B₁ * K)) (Q₁ + Kᵀ * R * K) := rfl

/-- Existence of a discounted Lyapunov solution via `algorithm1PolicyEval` whenever `0 ≤ γ` and
`√γ • (T - B₁ * K)` is Schur stable. -/
theorem isDiscountedLyapunovSol_algorithm1PolicyEval [DecidableEq ι] {T : Matrix ι ι ℝ}
    {B₁ : Matrix ι m ℝ} (Q₁ : Matrix ι ι ℝ) (R : Matrix m m ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {K : Matrix m ι ℝ} (hstab : (√γ • (T - B₁ * K)).IsSchurStable) :
    IsDiscountedLyapunovSol T B₁ Q₁ R γ K (algorithm1PolicyEval T B₁ Q₁ R γ K) :=
  (isDiscountedLyapunovSol_iff_steinLinearMap T B₁ Q₁ R hγ K _).mpr
    (hstab.steinLinearMap_steinSeries (Q₁ + Kᵀ * R * K))

/-- Uniqueness of solutions to `IsDiscountedLyapunovSol` under Schur stability of
`√γ • (T - B₁ * K)`. -/
theorem eq_algorithm1PolicyEval_of_isDiscountedLyapunovSol [DecidableEq ι] {T : Matrix ι ι ℝ}
    {B₁ : Matrix ι m ℝ} {Q₁ : Matrix ι ι ℝ} {R : Matrix m m ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    {K : Matrix m ι ℝ} {P : Matrix ι ι ℝ}
    (hstab : (√γ • (T - B₁ * K)).IsSchurStable)
    (hlyap : IsDiscountedLyapunovSol T B₁ Q₁ R γ K P) :
    P = algorithm1PolicyEval T B₁ Q₁ R γ K :=
  hstab.eq_steinSeries_of_steinLinearMap_eq
    ((isDiscountedLyapunovSol_iff_steinLinearMap T B₁ Q₁ R hγ K P).mp hlyap)

/-- Existence and uniqueness of the policy evaluation matrix `P^{j+1}` in Algorithm 1 Step 3(ii). -/
theorem existsUnique_isDiscountedLyapunovSol [DecidableEq ι] {T : Matrix ι ι ℝ}
    {B₁ : Matrix ι m ℝ} (Q₁ : Matrix ι ι ℝ) (R : Matrix m m ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {K : Matrix m ι ℝ} (hstab : (√γ • (T - B₁ * K)).IsSchurStable) :
    ∃! P : Matrix ι ι ℝ, IsDiscountedLyapunovSol T B₁ Q₁ R γ K P :=
  ⟨algorithm1PolicyEval T B₁ Q₁ R γ K,
    isDiscountedLyapunovSol_algorithm1PolicyEval Q₁ R hγ hstab,
    fun _ hP ↦ eq_algorithm1PolicyEval_of_isDiscountedLyapunovSol hγ hstab hP⟩

/-- Symmetry of `algorithm1PolicyEval T B₁ Q₁ R γ K` when `Q₁` and `R` are symmetric. -/
theorem isSymm_algorithm1PolicyEval [DecidableEq ι] {T : Matrix ι ι ℝ} {B₁ : Matrix ι m ℝ}
    {Q₁ : Matrix ι ι ℝ} {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m ι ℝ}
    (hstab : (√γ • (T - B₁ * K)).IsSchurStable) (hQ₁ : Q₁.IsSymm) (hR : R.IsSymm) :
    (algorithm1PolicyEval T B₁ Q₁ R γ K).IsSymm := by
  refine hstab.isSymm_steinSeries (hQ₁.add ?_)
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hR.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `algorithm1PolicyEval T B₁ Q₁ R γ K` when `Q₁.PosSemidef` and
`R.PosSemidef`. -/
theorem posSemidef_algorithm1PolicyEval [DecidableEq ι] {T : Matrix ι ι ℝ} {B₁ : Matrix ι m ℝ}
    {Q₁ : Matrix ι ι ℝ} {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m ι ℝ}
    (hstab : (√γ • (T - B₁ * K)).IsSchurStable) (hQ₁ : Q₁.PosSemidef) (hR : R.PosSemidef) :
    (algorithm1PolicyEval T B₁ Q₁ R γ K).PosSemidef := by
  refine hstab.posSemidef_steinSeries (hQ₁.add ?_)
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hR.conjTranspose_mul_mul_same K

end PolicyEvaluation

section PolicyImprovement

private lemma discountedControlHessian_eq_lqrControlHessian {ι m : Type*} [Fintype ι]
    (B₁ : Matrix ι m ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix ι ι ℝ) :
    R + γ • (B₁ᵀ * P * B₁) = lqrControlHessian B₁ R (γ • P) := by
  rw [lqrControlHessian_def, Matrix.mul_smul, Matrix.smul_mul]

/-- When `R.PosDef`, `0 ≤ γ`, and `P.PosSemidef`, the discounted control Hessian
`R + γ • (B₁ᵀ * P * B₁)` is strictly positive definite. -/
theorem posDef_discountedControlHessian {ι m : Type*} [Fintype ι] [Finite m]
    (B₁ : Matrix ι m ℝ) {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix ι ι ℝ}
    (hR : R.PosDef) (hγ : 0 ≤ γ) (hP : P.PosSemidef) :
    (R + γ • (B₁ᵀ * P * B₁)).PosDef := by
  rw [discountedControlHessian_eq_lqrControlHessian]
  exact posDef_lqrControlHessian B₁ hR (hP.smul hγ)

/-- When `R.PosDef`, `0 ≤ γ`, and `P.PosSemidef`, `R + γ • (B₁ᵀ * P * B₁)` is invertible
(`IsUnit`). -/
theorem isUnit_discountedControlHessian {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (B₁ : Matrix ι m ℝ) {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix ι ι ℝ}
    (hR : R.PosDef) (hγ : 0 ≤ γ) (hP : P.PosSemidef) :
    IsUnit (R + γ • (B₁ᵀ * P * B₁)) :=
  (posDef_discountedControlHessian B₁ hR hγ hP).isUnit

variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- **Algorithm 1 Policy Improvement** (`\label{observer_algorithm}` Step 3(iii),
`main.tex:202–203`): greedy control gain update
`K^{j+1} = (R + γ B₁ᵀ P^{j+1} B₁)⁻¹ (γ B₁ᵀ P^{j+1} T)`. -/
noncomputable def algorithm1PolicyImprove [DecidableEq m] (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix ι ι ℝ) : Matrix m ι ℝ :=
  (R + γ • (B₁ᵀ * P * B₁))⁻¹ * (γ • (B₁ᵀ * P * T))

/-- Definitional unfolding of `algorithm1PolicyImprove`. -/
theorem algorithm1PolicyImprove_def [DecidableEq m] (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix ι ι ℝ) :
    algorithm1PolicyImprove T B₁ R γ P =
      (R + γ • (B₁ᵀ * P * B₁))⁻¹ * (γ • (B₁ᵀ * P * T)) := rfl

/-- Identification of `algorithm1PolicyImprove T B₁ R γ P` with `lqrGain T B₁ R (γ • P)`. -/
theorem algorithm1PolicyImprove_eq_lqrGain [DecidableEq m] (T : Matrix ι ι ℝ)
    (B₁ : Matrix ι m ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix ι ι ℝ) :
    algorithm1PolicyImprove T B₁ R γ P = lqrGain T B₁ R (γ • P) := by
  rw [algorithm1PolicyImprove_def, lqrGain_def, discountedControlHessian_eq_lqrControlHessian]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Single-step Bellman completion of squares for Algorithm 1 Policy Improvement**: for any
`R.PosDef`, `0 ≤ γ`, `P.PosSemidef`, state `X : ι → ℝ`, and action `u : m → ℝ`,
`Xᵀ Q₁ X + uᵀ R u + γ (T X + B₁ u)ᵀ P (T X + B₁ u)` decomposes into the minimal value at
`u' = -(algorithm1PolicyImprove T B₁ R γ P *ᵥ X)` plus the strictly convex quadratic penalty
`(u + K' X)ᵀ (R + γ B₁ᵀ P B₁) (u + K' X)`. -/
theorem discounted_step_completion_of_squares [DecidableEq m] (T : Matrix ι ι ℝ)
    (B₁ : Matrix ι m ℝ) (Q₁ : Matrix ι ι ℝ) {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix ι ι ℝ}
    (hR : R.PosDef) (hγ : 0 ≤ γ) (hP : P.PosSemidef) (X : ι → ℝ) (u : m → ℝ) :
    X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) + γ * ((T *ᵥ X + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ u))) =
      X ⬝ᵥ (Q₁ *ᵥ X) +
        (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X)) ⬝ᵥ
          (R *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))) +
        γ * ((T *ᵥ X + B₁ *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))) ⬝ᵥ
          (P *ᵥ (T *ᵥ X + B₁ *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))))) +
        (u + algorithm1PolicyImprove T B₁ R γ P *ᵥ X) ⬝ᵥ
          ((R + γ • (B₁ᵀ * P * B₁)) *ᵥ (u + algorithm1PolicyImprove T B₁ R γ P *ᵥ X)) := by
  have hγP : (γ • P).PosSemidef := hP.smul hγ
  have hcomp_u := lqr_step_completion_of_squares T B₁ Q₁ hR hγP X u
  have hcomp_opt :=
    lqr_step_completion_of_squares T B₁ Q₁ hR hγP X (-(lqrGain T B₁ R (γ • P) *ᵥ X))
  rw [neg_add_cancel, mulVec_zero, dotProduct_zero, add_zero] at hcomp_opt
  have hscaled : ∀ v : m → ℝ,
      γ * ((T *ᵥ X + B₁ *ᵥ v) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ v))) =
        (T *ᵥ X + B₁ *ᵥ v) ⬝ᵥ ((γ • P) *ᵥ (T *ᵥ X + B₁ *ᵥ v)) := by
    intro v
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hscaled u, hcomp_u, ← hcomp_opt, hscaled,
    ← algorithm1PolicyImprove_eq_lqrGain, ← discountedControlHessian_eq_lqrControlHessian]

/-- **Global pointwise optimality of Algorithm 1 Policy Improvement**: for any `R.PosDef`,
`0 ≤ γ`, and `P.PosSemidef`, the greedy action `u' = -(algorithm1PolicyImprove T B₁ R γ P *ᵥ X)`
minimizes `Xᵀ Q₁ X + uᵀ R u + γ (T X + B₁ u)ᵀ P (T X + B₁ u)` over all `u : m → ℝ`. -/
theorem le_discounted_step_cost [DecidableEq m] (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (Q₁ : Matrix ι ι ℝ) {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix ι ι ℝ}
    (hR : R.PosDef) (hγ : 0 ≤ γ) (hP : P.PosSemidef) (X : ι → ℝ) (u : m → ℝ) :
    X ⬝ᵥ (Q₁ *ᵥ X) +
        (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X)) ⬝ᵥ
          (R *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))) +
        γ * ((T *ᵥ X + B₁ *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))) ⬝ᵥ
          (P *ᵥ (T *ᵥ X + B₁ *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))))) ≤
      X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) + γ * ((T *ᵥ X + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ u))) := by
  rw [discounted_step_completion_of_squares T B₁ Q₁ hR hγ hP X u]
  have hS := (posDef_discountedControlHessian B₁ hR hγ hP).posSemidef
  have hnonneg :
      0 ≤ (u + algorithm1PolicyImprove T B₁ R γ P *ᵥ X) ⬝ᵥ
        ((R + γ • (B₁ᵀ * P * B₁)) *ᵥ (u + algorithm1PolicyImprove T B₁ R γ P *ᵥ X)) := by
    simpa only [star_trivial] using
      hS.dotProduct_mulVec_nonneg (u + algorithm1PolicyImprove T B₁ R γ P *ᵥ X)
  exact le_add_of_nonneg_right hnonneg

/-- **Uniqueness of the greedy action in Algorithm 1 Policy Improvement**: equality holds in the
one-step Bellman objective if and only if `u = -(algorithm1PolicyImprove T B₁ R γ P *ᵥ X)`. -/
theorem discounted_step_cost_eq_iff [DecidableEq m] (T : Matrix ι ι ℝ) (B₁ : Matrix ι m ℝ)
    (Q₁ : Matrix ι ι ℝ) {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix ι ι ℝ}
    (hR : R.PosDef) (hγ : 0 ≤ γ) (hP : P.PosSemidef) (X : ι → ℝ) (u : m → ℝ) :
    X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) + γ * ((T *ᵥ X + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ X + B₁ *ᵥ u))) =
      X ⬝ᵥ (Q₁ *ᵥ X) +
        (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X)) ⬝ᵥ
          (R *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))) +
        γ * ((T *ᵥ X + B₁ *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))) ⬝ᵥ
          (P *ᵥ (T *ᵥ X + B₁ *ᵥ (-(algorithm1PolicyImprove T B₁ R γ P *ᵥ X))))) ↔
      u = -(algorithm1PolicyImprove T B₁ R γ P *ᵥ X) := by
  rw [discounted_step_completion_of_squares T B₁ Q₁ hR hγ hP X u, add_eq_left]
  have hS := posDef_discountedControlHessian B₁ hR hγ hP
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv :
      (R + γ • (B₁ᵀ * P * B₁)) *ᵥ (u + algorithm1PolicyImprove T B₁ R γ P *ᵥ X) = 0 :=
    hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using h)
  have hv0 : u + algorithm1PolicyImprove T B₁ R γ P *ᵥ X = 0 :=
    hS.mulVec_injective (by simpa using hSv)
  exact add_eq_zero_iff_eq_neg.mp hv0

/-- **Loewner monotonicity of Algorithm 1 Policy Iteration**: if
`P = algorithm1PolicyEval T B₁ Q₁ R γ K` for a stabilizing gain `K` (`Q₁.PosSemidef`, `R.PosDef`,
`0 ≤ γ`) and the improved gain `K' = algorithm1PolicyImprove T B₁ R γ P` is also stabilizing,
then `P' = algorithm1PolicyEval T B₁ Q₁ R γ K'` satisfies `P' ≤ P` in the Loewner positive
semidefinite order (`(P - P').PosSemidef`). -/
theorem posSemidef_algorithm1PolicyEval_sub_of_policyImprove [DecidableEq ι] [DecidableEq m]
    {T : Matrix ι ι ℝ} {B₁ : Matrix ι m ℝ} {Q₁ : Matrix ι ι ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {K : Matrix m ι ℝ} (hQ₁ : Q₁.PosSemidef) (hR : R.PosDef) (hγ : 0 ≤ γ)
    (hstab : (√γ • (T - B₁ * K)).IsSchurStable)
    (hstab' :
      (√γ • (T - B₁ * algorithm1PolicyImprove T B₁ R γ
        (algorithm1PolicyEval T B₁ Q₁ R γ K))).IsSchurStable) :
    (algorithm1PolicyEval T B₁ Q₁ R γ K -
      algorithm1PolicyEval T B₁ Q₁ R γ
        (algorithm1PolicyImprove T B₁ R γ (algorithm1PolicyEval T B₁ Q₁ R γ K))).PosSemidef := by
  set P := algorithm1PolicyEval T B₁ Q₁ R γ K
  set K' := algorithm1PolicyImprove T B₁ R γ P
  have hP : P.PosSemidef := posSemidef_algorithm1PolicyEval hstab hQ₁ hR.posSemidef
  have hlyap : IsDiscountedLyapunovSol T B₁ Q₁ R γ K P :=
    isDiscountedLyapunovSol_algorithm1PolicyEval Q₁ R hγ hstab
  have hjoseph := lqr_matrix_joseph_completion_of_squares T B₁ hQ₁ hR (hP.smul hγ) K
  have hricc := riccatiStep_eq_joseph T B₁ hQ₁ hR (hP.smul hγ)
  have hP_eq_joseph :
      P = Q₁ + Kᵀ * R * K + (T - B₁ * K)ᵀ * (γ • P) * (T - B₁ * K) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact hlyap
  have hK' : K' = lqrGain T B₁ R (γ • P) := algorithm1PolicyImprove_eq_lqrGain T B₁ R γ P
  have hP_sub :
      P - (Q₁ + K'ᵀ * R * K' + γ • ((T - B₁ * K')ᵀ * P * (T - B₁ * K'))) =
        (K - K')ᵀ * lqrControlHessian B₁ R (γ • P) * (K - K') := by
    calc P - (Q₁ + K'ᵀ * R * K' + γ • ((T - B₁ * K')ᵀ * P * (T - B₁ * K')))
        = (Q₁ + Kᵀ * R * K + (T - B₁ * K)ᵀ * (γ • P) * (T - B₁ * K)) -
            (Q₁ + K'ᵀ * R * K' + (T - B₁ * K')ᵀ * (γ • P) * (T - B₁ * K')) := by
            nth_rw 1 [hP_eq_joseph]
            congr 2
            simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = (riccatiStep T B₁ Q₁ R (γ • P) +
            (K - K')ᵀ * lqrControlHessian B₁ R (γ • P) * (K - K')) -
            riccatiStep T B₁ Q₁ R (γ • P) := by
            rw [hjoseph, ← hK', hricc, ← hK']
      _ = (K - K')ᵀ * lqrControlHessian B₁ R (γ • P) * (K - K') :=
            add_sub_cancel_left _ _
  have hstein_diff :
      steinLinearMap (√γ • (T - B₁ * K')) (P - algorithm1PolicyEval T B₁ Q₁ R γ K') =
        (K - K')ᵀ * lqrControlHessian B₁ R (γ • P) * (K - K') := by
    rw [map_sub, algorithm1PolicyEval_def, hstab'.steinLinearMap_steinSeries,
      steinLinearMap_apply, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hγ, ← hP_sub]
    abel
  have hdiff_eq :
      P - algorithm1PolicyEval T B₁ Q₁ R γ K' =
        steinSeries (√γ • (T - B₁ * K'))
          ((K - K')ᵀ * lqrControlHessian B₁ R (γ • P) * (K - K')) :=
    hstab'.eq_steinSeries_of_steinLinearMap_eq hstein_diff
  rw [hdiff_eq]
  refine hstab'.posSemidef_steinSeries ?_
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (posDef_lqrControlHessian B₁ hR (hP.smul hγ)).posSemidef.conjTranspose_mul_mul_same
    (K - K')

end PolicyImprovement

end Papers.arxiv_2310_03599
