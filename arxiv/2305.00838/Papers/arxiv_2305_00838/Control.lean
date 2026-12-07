module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanny Ramirez, Maaike Odijk, Dario
   Bauso, "Cascading failures: dynamics, stability and control", arXiv:2305.00838,
   https://arxiv.org/abs/2305.00838. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00838.Defs

/-!
# Cascading Failures in Financial Networks: Closed-Loop and Feedforward Control

This module formalizes Subsections 4.1 and 4.2 of Stefanny Ramirez, Maaike Odijk, and Dario Bauso,
*Cascading failures: dynamics, stability and control* (`arXiv:2305.00838v2`), covering the
feedback-feedforward external-investment control architecture, feedforward offset-positivity laws,
and healthy-subspace invariance under bounded failed-company states:

1. **Feedback-feedforward closed-loop structure (Subsection 4.1)**: affine control law
   `controlSignal`, orthant-reflected feedback gain `feedbackMatrix`, closed-loop state matrix
   `closedLoopMatrix` and offset `closedLoopOffsetVec`, closed-loop step and trajectory
   `closedLoopStep` / `closedLoopTrajectory`, diagonal reflection cancellation
   `signMatrix_mul_externalDiag_mul_feedbackMatrix`, and exact substitution equivalence
   `orthantErrorStep_eq_closedLoopStep_of_mulVec_eq`.
2. **Feedforward control design (Subsection 4.2)**: state-dependent cancellation law
   `feedforwardControl` and orthant-constant law `constFeedforwardControl`, exact offset
   reduction to `externalDiag C *ᵥ ξ` and strict/nonnegative offset positivity, orthant-cone
   trajectory invariance `closedLoopTrajectory_constFeedforwardControl_invariant`, healthy-subset
   feedforward specification `IsPosFeedforwardDesign` and canonical constructor
   `posFeedforwardControl`, repaired healthy-component nonnegativity theorems under uncoupled or
   entrywise-nonnegative closed-loop feedback, and concrete `Fin 2` counterexamples to the
   unrestricted statement.

Linear-programming synthesis of the state-feedback gain `(LP1)` and bipartite network-flow
allocation of external-asset investments `(LP2)` (Subsections 4.3–4.4) are developed in
`Papers.arxiv_2305_00838.ControlLP`.

## Main declarations

- **Closed-loop feedback-feedforward system**: `FinancialNetwork.controlSignal`,
  `FinancialNetwork.feedbackMatrix`, `FinancialNetwork.closedLoopMatrix`,
  `FinancialNetwork.signMatrix_mul_externalDiag_mul_feedbackMatrix`,
  `FinancialNetwork.structureMatrix_add_feedbackMatrix_eq_closedLoopMatrix`,
  `FinancialNetwork.closedLoopMatrix_diag_apply`, `FinancialNetwork.closedLoopOffsetVec`,
  `FinancialNetwork.closedLoopStep`, `FinancialNetwork.closedLoopTrajectory`,
  `FinancialNetwork.orthantErrorStep_eq_closedLoopStep_of_mulVec_eq`.
- **Feedforward control laws and healthy-block invariance**: `FinancialNetwork.feedforwardControl`,
  `FinancialNetwork.constFeedforwardControl`,
  `FinancialNetwork.feedforwardControl_eq_constFeedforwardControl`,
  `FinancialNetwork.signMatrix_mul_externalDiag_mul_signMatrix`,
  `FinancialNetwork.closedLoopOffsetVec_feedforwardControl_eq`,
  `FinancialNetwork.closedLoopOffsetVec_feedforwardControl_pos`,
  `FinancialNetwork.closedLoopOffsetVec_feedforwardControl_nonneg`,
  `FinancialNetwork.closedLoopOffsetVec_constFeedforwardControl_eq`,
  `FinancialNetwork.closedLoopOffsetVec_constFeedforwardControl_nonneg`,
  `FinancialNetwork.closedLoopTrajectory_constFeedforwardControl_invariant`,
  `FinancialNetwork.IsPosFeedforwardDesign`, `FinancialNetwork.posFeedforwardControl`,
  `FinancialNetwork.isPosFeedforwardDesign_posFeedforwardControl`,
  `FinancialNetwork.closedLoopTrajectory_posIndexSet_nonneg_of_uncoupledFeedback`,
  `FinancialNetwork.closedLoopTrajectory_zero_feedback_posIndexSet_nonneg`,
  `FinancialNetwork.closedLoopTrajectory_posIndexSet_nonneg_of_closedLoopNonneg`,
  `FinancialNetwork.counterexample_thm5_unconstrained_feedback`,
  `FinancialNetwork.counterexample_thm5_nonneg_closedLoop_negative_stateNeg`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2305.00838v2`), Section 4:
  - Subsection 4.1 (`\label{sec4.1:notation and background}`, `\label{eq:Dpstart}`–
    `\label{eq:Dpstart3}`, lines 567–671): `controlSignal`,
    `feedbackMatrix`, `closedLoopMatrix`, `signMatrix_mul_externalDiag_mul_feedbackMatrix`,
    `structureMatrix_add_feedbackMatrix_eq_closedLoopMatrix`, `closedLoopMatrix_apply`,
    `closedLoopMatrix_diag_apply`, `closedLoopOffsetVec`, `closedLoopStep`,
    `closedLoopTrajectory`, `orthantErrorStep_eq_closedLoopStep_of_mulVec_eq`.
  - Subsection 4.2 (`\label{sec5.2.1}`, Theorem 4 `\label{trm:u1}`, Theorem 5
    `\label{trm:u1_pos}`, lines 673–740): `feedforwardControl`, `constFeedforwardControl`,
    `feedforwardControl_eq_constFeedforwardControl`, `signMatrix_mul_externalDiag_mul_signMatrix`,
    `closedLoopOffsetVec_feedforwardControl_eq`, `closedLoopOffsetVec_feedforwardControl_pos`,
    `closedLoopOffsetVec_feedforwardControl_nonneg`,
    `closedLoopOffsetVec_constFeedforwardControl_eq`,
    `closedLoopOffsetVec_constFeedforwardControl_nonneg`,
    `closedLoopTrajectory_constFeedforwardControl_invariant`, `IsPosFeedforwardDesign`,
    `posFeedforwardControl`, `isPosFeedforwardDesign_posFeedforwardControl`,
    `closedLoopTrajectory_posIndexSet_nonneg_of_uncoupledFeedback`,
    `closedLoopTrajectory_zero_feedback_posIndexSet_nonneg`,
    `closedLoopTrajectory_posIndexSet_nonneg_of_closedLoopNonneg`,
    `counterexample_thm5_unconstrained_feedback`,
    `counterexample_thm5_nonneg_closedLoop_negative_stateNeg`.

## Formalization Notes

- **Subsection 4.2, Theorem 4 (`\label{trm:u1}`, lines 676–709)**: Formula `\label{eq:u1}` writes
  $\underline{u}^{(r)}$ with the state-dependent term $U(J^{(r)} X) + \mathbf{1}(\beta / 2)$,
  whereas lines 676 and 695–699 treat $\underline{u}^{(r)}$ as a constant vector on the orthant
  $J^{(r)} X \in \mathcal{O}^{(r)}$ (taking value $\beta$ on $\mathcal{N}^{(r)}$ and $0$ on
  $\mathcal{P}^{(r)}$). Both `feedforwardControl` and `constFeedforwardControl` are formalized and
  shown to agree whenever `signMatrix r *ᵥ X ∈ orthantSet r`. In line 709, the prose summary writes
  $\tilde{b}^{(r)} = \hat{C} J^{(r)} x^{(r)} \ge 0$ for the vector derived in line 705 as
  $J^{(r)} \hat{C} J^{(r)} \xi = \hat{C} \xi$.
- **Subsection 4.2, Theorem 5 (`\label{trm:u1_pos}`, lines 711–740)**: Statement discrepancy in
  applying the open-loop argument of Theorem 3 directly to the closed-loop system
  `(\ref{manuscriptmodel})` without constraining the feedback gain $\tilde{K}^{(r)}$ or the lower
  sign of $X_-(t)$ inside the upper-bounded set $H = \{X_- \mid X_l \le \bar{X}_l\}$. When
  $\tilde{K}^{(r)}$ is unconstrained (`counterexample_thm5_unconstrained_feedback`), or even when
  $\tilde{A}^{(r)}$ is entrywise nonnegative and $X_-(t)$ takes negative values inside $H$
  (`counterexample_thm5_nonneg_closedLoop_negative_stateNeg`), $X_i(1)$ can become strictly
  negative for $i \in \mathcal{P}^{(r)}$. Repaired versions are proved both when healthy-to-healthy
  closed-loop entries are nonnegative and healthy-to-failed feedback entries vanish
  (`closedLoopTrajectory_posIndexSet_nonneg_of_uncoupledFeedback`, specializing to
  $\tilde{K}^{(r)} = 0$ in `closedLoopTrajectory_zero_feedback_posIndexSet_nonneg`) and when
  $\tilde{A}^{(r)}$ is entrywise nonnegative and $0 \le X_-(t) \le \bar{X}_-$
  (`closedLoopTrajectory_posIndexSet_nonneg_of_closedLoopNonneg`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2305_00838

namespace FinancialNetwork

/-! ### 1. Feedback-feedforward closed-loop structure -/

/-- Affine feedback-feedforward external-investment control law
$u^{(1)} + u^{(2)} = \underline{u}^{(r)} + K^{(r)} X$. -/
def controlSignal {n : ℕ} (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) : Fin n → ℝ :=
  uBar + K *ᵥ X

theorem controlSignal_def {n : ℕ} (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) :
    controlSignal uBar K X = uBar + K *ᵥ X := rfl

@[simp, grind =]
theorem controlSignal_apply {n : ℕ} (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (i : Fin n) :
    controlSignal uBar K X i = uBar i + (K *ᵥ X) i := rfl

@[simp]
theorem controlSignal_zero_feedback {n : ℕ} (uBar X : Fin n → ℝ) :
    controlSignal uBar 0 X = uBar := by
  simp [controlSignal_def]

/-- Orthant-reflected feedback gain matrix $K^{(r)} := J^{(r)} \tilde{K}^{(r)}$ associated with a
control input matrix `KTilde`. -/
def feedbackMatrix {n : ℕ} (r : Orthant n) (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  signMatrix r * KTilde

theorem feedbackMatrix_def {n : ℕ} (r : Orthant n) (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    feedbackMatrix r KTilde = signMatrix r * KTilde := rfl

@[simp, grind =]
theorem feedbackMatrix_apply {n : ℕ} (r : Orthant n) (KTilde : Matrix (Fin n) (Fin n) ℝ)
    (i l : Fin n) :
    feedbackMatrix r KTilde i l = signDiag r i * KTilde i l := by
  rw [feedbackMatrix_def, signMatrix_def, Matrix.diagonal_mul]

@[simp]
theorem feedbackMatrix_zero {n : ℕ} (r : Orthant n) :
    feedbackMatrix r 0 = 0 := by
  simp [feedbackMatrix_def]

/-- Closed-loop state transition matrix $\tilde{A}^{(r)} := A^{(r)} + \hat{C} \tilde{K}^{(r)}$. -/
noncomputable def closedLoopMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  structureMatrix C r + externalDiag C * KTilde

theorem closedLoopMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    closedLoopMatrix C r KTilde = structureMatrix C r + externalDiag C * KTilde := rfl

@[simp]
theorem closedLoopMatrix_zero_feedback {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    closedLoopMatrix C r 0 = structureMatrix C r := by
  simp [closedLoopMatrix_def]

/-- Diagonal reflection cancellation $J^{(r)} \hat{C} K^{(r)} = \hat{C} \tilde{K}^{(r)}$ for
$K^{(r)} = J^{(r)} \tilde{K}^{(r)}$. -/
theorem signMatrix_mul_externalDiag_mul_feedbackMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r : Orthant n) (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    signMatrix r * externalDiag C * feedbackMatrix r KTilde = externalDiag C * KTilde := by
  rw [feedbackMatrix_def, signMatrix_mul_externalDiag_comm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (signMatrix r), signMatrix_mul_self, Matrix.one_mul]

/-- Identity $A^{(r)} + J^{(r)} \hat{C} K^{(r)} = \tilde{A}^{(r)}$ rewriting the state-feedback
matrix sum in terms of `closedLoopMatrix`. -/
theorem structureMatrix_add_feedbackMatrix_eq_closedLoopMatrix {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    structureMatrix C r + signMatrix r * externalDiag C * feedbackMatrix r KTilde =
      closedLoopMatrix C r KTilde := by
  rw [signMatrix_mul_externalDiag_mul_feedbackMatrix, closedLoopMatrix_def]

@[simp, grind =]
theorem closedLoopMatrix_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    closedLoopMatrix C r KTilde i l =
      structureMatrix C r i l + externalShare C i * KTilde i l := by
  rw [closedLoopMatrix_def, Matrix.add_apply, externalDiag_def, Matrix.diagonal_mul]

/-- Diagonal entries of `closedLoopMatrix C r KTilde` simplify to $\hat{c}_{ii} \tilde{k}_{ii}$
for any cross-holding matrix `C`. -/
theorem closedLoopMatrix_diag_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Orthant n) (KTilde : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    closedLoopMatrix C r KTilde i i = externalShare C i * KTilde i i := by
  rw [closedLoopMatrix_apply, structureMatrix_diag_eq_zero hC, zero_add]

/-- Closed-loop offset vector
$$\tilde{b}^{(r)}(X) := J^{(r)}\Bigl((\hat{C} C \hat{C}^{-1} - I)\underline{v}
  + \hat{C}\bigl(\underline{u}^{(r)} - U(J^{(r)} X) - \mathbf{1}\tfrac{\beta}{2}\bigr)\Bigr)$$
driven by the feedforward control vector `uBar`. -/
noncomputable def closedLoopOffsetVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (uBar X : Fin n → ℝ) : Fin n → ℝ :=
  signMatrix r *ᵥ
    ((externalDiag C * C * (externalDiag C)⁻¹ - 1) *ᵥ vThreshold +
      externalDiag C *ᵥ (uBar - bangBangInput β (signMatrix r *ᵥ X) - bangBangOffset n β))

theorem closedLoopOffsetVec_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (vThreshold : Fin n → ℝ)
    (β : ℝ) (r : Orthant n) (uBar X : Fin n → ℝ) :
    closedLoopOffsetVec C vThreshold β r uBar X =
      signMatrix r *ᵥ
        ((externalDiag C * C * (externalDiag C)⁻¹ - 1) *ᵥ vThreshold +
          externalDiag C *ᵥ (uBar - bangBangInput β (signMatrix r *ᵥ X) - bangBangOffset n β)) :=
  rfl

/-- `closedLoopOffsetVec` agrees with `offsetVec` evaluated at the identity asset-share matrix
`1` and price/input vector `uBar`. -/
theorem closedLoopOffsetVec_eq_offsetVec_one {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (uBar X : Fin n → ℝ) :
    closedLoopOffsetVec C vThreshold β r uBar X =
      offsetVec C (1 : Matrix (Fin n) (Fin n) ℝ) uBar vThreshold β r X := by
  rw [closedLoopOffsetVec_def, offsetVec_def, Matrix.one_mulVec]

/-- Coordinatewise formula for `closedLoopOffsetVec` when `C` is a cross-holding matrix. -/
theorem IsCrossHoldingMatrix.closedLoopOffsetVec_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n)
    (uBar X : Fin n → ℝ) (i : Fin n) :
    closedLoopOffsetVec C vThreshold β r uBar X i =
      signDiag r i * externalShare C i *
        (uBar i - (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i -
          (bangBangInput β (signMatrix r *ᵥ X) + bangBangOffset n β) i) := by
  rw [closedLoopOffsetVec_eq_offsetVec_one, hC.offsetVec_apply, Matrix.one_mulVec]

/-- Evaluation of `closedLoopOffsetVec` at a healthy index `i ∈ posIndexSet r` when `0 ≤ X i`. -/
theorem closedLoopOffsetVec_apply_of_mem_posIndexSet {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ) (β : ℝ) {r : Orthant n}
    (uBar : Fin n → ℝ) {X : Fin n → ℝ} {i : Fin n} (hi : i ∈ posIndexSet r) (hX : 0 ≤ X i) :
    closedLoopOffsetVec C vThreshold β r uBar X i =
      externalShare C i *
        (uBar i - (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i) := by
  rw [closedLoopOffsetVec_eq_offsetVec_one,
    offsetVec_apply_of_mem_posIndexSet hC _ _ vThreshold β hi hX, Matrix.one_mulVec]

/-- Evaluation of `closedLoopOffsetVec` at a failed index `i ∈ negIndexSet r` when `0 < X i`. -/
theorem closedLoopOffsetVec_apply_of_mem_negIndexSet {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ) (β : ℝ) {r : Orthant n}
    (uBar : Fin n → ℝ) {X : Fin n → ℝ} {i : Fin n} (hi : i ∈ negIndexSet r) (hX : 0 < X i) :
    closedLoopOffsetVec C vThreshold β r uBar X i =
      externalShare C i *
        ((((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β - uBar i) := by
  rw [closedLoopOffsetVec_eq_offsetVec_one,
    offsetVec_apply_of_mem_negIndexSet hC _ _ vThreshold β hi hX, Matrix.one_mulVec]

/-- One-step closed-loop state update
$X(t + 1) = \tilde{A}^{(r)} X(t) + \tilde{b}^{(r)}(X(t))$. -/
noncomputable def closedLoopStep {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (uBar : Fin n → ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) : Fin n → ℝ :=
  closedLoopMatrix C r KTilde *ᵥ X + closedLoopOffsetVec C vThreshold β r uBar X

theorem closedLoopStep_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (vThreshold : Fin n → ℝ)
    (β : ℝ) (r : Orthant n) (uBar : Fin n → ℝ) (KTilde : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) :
    closedLoopStep C vThreshold β r uBar KTilde X =
      closedLoopMatrix C r KTilde *ᵥ X + closedLoopOffsetVec C vThreshold β r uBar X := rfl

@[simp, grind =]
theorem closedLoopStep_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (vThreshold : Fin n → ℝ)
    (β : ℝ) (r : Orthant n) (uBar : Fin n → ℝ) (KTilde : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (i : Fin n) :
    closedLoopStep C vThreshold β r uBar KTilde X i =
      (closedLoopMatrix C r KTilde *ᵥ X) i + closedLoopOffsetVec C vThreshold β r uBar X i := rfl

/-- Discrete-time closed-loop trajectory $t \mapsto X(t)$ initialized at `X₀`. -/
noncomputable def closedLoopTrajectory {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (uBar : Fin n → ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => X₀
  | t + 1 => closedLoopStep C vThreshold β r uBar KTilde
      (closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t)

@[simp, grind =]
theorem closedLoopTrajectory_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (uBar : Fin n → ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    closedLoopTrajectory C vThreshold β r uBar KTilde X₀ 0 = X₀ := rfl

@[simp, grind =]
theorem closedLoopTrajectory_succ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (uBar : Fin n → ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) (t : ℕ) :
    closedLoopTrajectory C vThreshold β r uBar KTilde X₀ (t + 1) =
      closedLoopStep C vThreshold β r uBar KTilde
        (closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t) := rfl

/-- Substituting the feedback-feedforward external investment law
$D p = \underline{u}^{(r)} + K^{(r)} X$ with $K^{(r)} = J^{(r)} \tilde{K}^{(r)}$ into
`orthantErrorStep` yields `closedLoopStep` exactly. -/
theorem orthantErrorStep_eq_closedLoopStep_of_mulVec_eq {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (uBar : Fin n → ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ)
    (hDp : D *ᵥ p = controlSignal uBar (feedbackMatrix r KTilde) X) :
    orthantErrorStep C D p vThreshold β r X =
      closedLoopStep C vThreshold β r uBar KTilde X := by
  have hrearr : uBar + feedbackMatrix r KTilde *ᵥ X - bangBangInput β (signMatrix r *ᵥ X) -
      bangBangOffset n β =
      (uBar - bangBangInput β (signMatrix r *ᵥ X) - bangBangOffset n β) +
        feedbackMatrix r KTilde *ᵥ X := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hgain : signMatrix r *ᵥ (externalDiag C *ᵥ (feedbackMatrix r KTilde *ᵥ X)) =
      (externalDiag C * KTilde) *ᵥ X := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      signMatrix_mul_externalDiag_mul_feedbackMatrix]
  rw [orthantErrorStep_def, offsetVec_def, closedLoopStep_def, closedLoopOffsetVec_def,
    closedLoopMatrix_def, hDp, controlSignal_def, hrearr, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_add, hgain, Matrix.add_mulVec]
  ext i
  simp only [Pi.add_apply]
  ring

/-! ### 2. Feedforward control design: offset nonnegativity and healthy-block invariance -/

/-- State-dependent feedforward control vector
$$\underline{u}^{(r)}(X) := (\hat{C}^{-1} - C \hat{C}^{-1})\underline{v}
  + U(J^{(r)} X) + \mathbf{1}\tfrac{\beta}{2} + J^{(r)} \xi.$$ -/
noncomputable def feedforwardControl {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (ξ X : Fin n → ℝ) : Fin n → ℝ :=
  ((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold +
    bangBangInput β (signMatrix r *ᵥ X) + bangBangOffset n β + signMatrix r *ᵥ ξ

theorem feedforwardControl_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (ξ X : Fin n → ℝ) :
    feedforwardControl C vThreshold β r ξ X =
      ((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold +
        bangBangInput β (signMatrix r *ᵥ X) + bangBangOffset n β + signMatrix r *ᵥ ξ := rfl

@[simp, grind =]
theorem feedforwardControl_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (ξ X : Fin n → ℝ) (i : Fin n) :
    feedforwardControl C vThreshold β r ξ X i =
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i +
        bangBangInput β (signMatrix r *ᵥ X) i + β / 2 + signDiag r i * ξ i := by
  simp [feedforwardControl_def, add_assoc]

/-- Constant orthant feedforward control vector evaluating the failure penalty on orthant `r` to
`0` on healthy coordinates (`r i = true`) and `β` on failed coordinates (`r i = false`). -/
noncomputable def constFeedforwardControl {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i +
    (if r i then 0 else β) + signDiag r i * ξ i

theorem constFeedforwardControl_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (ξ : Fin n → ℝ) :
    constFeedforwardControl C vThreshold β r ξ =
      fun i ↦ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i +
        (if r i then 0 else β) + signDiag r i * ξ i := rfl

@[simp, grind =]
theorem constFeedforwardControl_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (ξ : Fin n → ℝ) (i : Fin n) :
    constFeedforwardControl C vThreshold β r ξ i =
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i +
        (if r i then 0 else β) + signDiag r i * ξ i := rfl

/-- Whenever the reflected error state `signMatrix r *ᵥ X` lies in the partition orthant
`orthantSet r`, `feedforwardControl` coincides with the constant vector
`constFeedforwardControl`. -/
theorem feedforwardControl_eq_constFeedforwardControl {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) {r : Orthant n} (ξ : Fin n → ℝ) {X : Fin n → ℝ}
    (hX : signMatrix r *ᵥ X ∈ orthantSet r) :
    feedforwardControl C vThreshold β r ξ X = constFeedforwardControl C vThreshold β r ξ := by
  ext i
  have hpen : bangBangInput β (signMatrix r *ᵥ X) i + β / 2 = if r i then 0 else β := by
    by_cases hri : r i = true
    · have hi : i ∈ posIndexSet r := mem_posIndexSet.mpr hri
      have h0 := bangBangInput_add_offset_of_nonneg β ((mem_orthantSet_iff.mp hX).1 i hi)
      simp only [Pi.add_apply, bangBangOffset_apply] at h0
      rw [hri]; simpa using h0
    · have hrf : r i = false := Bool.eq_false_iff.mpr hri
      have hi : i ∈ negIndexSet r := mem_negIndexSet.mpr hrf
      have hβ := bangBangInput_add_offset_of_lt_zero β ((mem_orthantSet_iff.mp hX).2 i hi)
      simp only [Pi.add_apply, bangBangOffset_apply] at hβ
      rw [hrf]; simpa using hβ
  rw [feedforwardControl_apply, constFeedforwardControl_apply]
  linarith

/-- Diagonal conjugation identity $J^{(r)} \hat{C} J^{(r)} = \hat{C}$. -/
theorem signMatrix_mul_externalDiag_mul_signMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r : Orthant n) :
    signMatrix r * externalDiag C * signMatrix r = externalDiag C := by
  rw [signMatrix_mul_externalDiag_comm, Matrix.mul_assoc, signMatrix_mul_self, Matrix.mul_one]

/-- Under `feedforwardControl`, the closed-loop offset `closedLoopOffsetVec` reduces identically
to `(signMatrix r * externalDiag C * signMatrix r) *ᵥ ξ` and to `externalDiag C *ᵥ ξ` for any
cross-holding matrix `C`. -/
theorem closedLoopOffsetVec_feedforwardControl_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n)
    (ξ X : Fin n → ℝ) :
    closedLoopOffsetVec C vThreshold β r (feedforwardControl C vThreshold β r ξ X) X =
        (signMatrix r * externalDiag C * signMatrix r) *ᵥ ξ ∧
      closedLoopOffsetVec C vThreshold β r (feedforwardControl C vThreshold β r ξ X) X =
        externalDiag C *ᵥ ξ := by
  have hEq : closedLoopOffsetVec C vThreshold β r (feedforwardControl C vThreshold β r ξ X) X =
      externalDiag C *ᵥ ξ := by
    ext i
    rw [hC.closedLoopOffsetVec_apply, externalDiag_mulVec_apply, feedforwardControl_apply]
    have hpen : (bangBangInput β (signMatrix r *ᵥ X) + bangBangOffset n β) i =
        bangBangInput β (signMatrix r *ᵥ X) i + β / 2 := by
      simp
    rw [hpen]
    calc signDiag r i * externalShare C i *
          ((((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i +
            bangBangInput β (signMatrix r *ᵥ X) i + β / 2 + signDiag r i * ξ i -
            (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i -
            (bangBangInput β (signMatrix r *ᵥ X) i + β / 2))
        = (signDiag r i * signDiag r i) * (externalShare C i * ξ i) := by ring
      _ = externalShare C i * ξ i := by rw [signDiag_mul_self, one_mul]
  refine ⟨?_, hEq⟩
  rw [signMatrix_mul_externalDiag_mul_signMatrix, hEq]

/-- If `C` is a cross-holding matrix and every entry of `ξ` is strictly positive, then every
coordinate of `closedLoopOffsetVec` under `feedforwardControl` is strictly positive. -/
theorem closedLoopOffsetVec_feedforwardControl_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n)
    {ξ : Fin n → ℝ} (hξ : ∀ i, 0 < ξ i) (X : Fin n → ℝ) (i : Fin n) :
    0 < closedLoopOffsetVec C vThreshold β r (feedforwardControl C vThreshold β r ξ X) X i := by
  rw [(closedLoopOffsetVec_feedforwardControl_eq hC vThreshold β r ξ X).2,
    externalDiag_mulVec_apply]
  exact mul_pos (hC.externalShare_pos i) (hξ i)

/-- If `C` is a cross-holding matrix and `ξ` has strictly positive coordinates, then the
closed-loop offset vector `closedLoopOffsetVec` under `feedforwardControl` is nonnegative. -/
theorem closedLoopOffsetVec_feedforwardControl_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n)
    {ξ : Fin n → ℝ} (hξ : ∀ i, 0 < ξ i) (X : Fin n → ℝ) :
    0 ≤ closedLoopOffsetVec C vThreshold β r (feedforwardControl C vThreshold β r ξ X) X :=
  fun i ↦ (closedLoopOffsetVec_feedforwardControl_pos hC vThreshold β r hξ X i).le

/-- On `signMatrix r *ᵥ X ∈ orthantSet r`, the constant feedforward vector
`constFeedforwardControl` reduces `closedLoopOffsetVec` to
`(signMatrix r * externalDiag C * signMatrix r) *ᵥ ξ = externalDiag C *ᵥ ξ`. -/
theorem closedLoopOffsetVec_constFeedforwardControl_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ) (β : ℝ) {r : Orthant n}
    (ξ : Fin n → ℝ) {X : Fin n → ℝ} (hX : signMatrix r *ᵥ X ∈ orthantSet r) :
    closedLoopOffsetVec C vThreshold β r (constFeedforwardControl C vThreshold β r ξ) X =
        (signMatrix r * externalDiag C * signMatrix r) *ᵥ ξ ∧
      closedLoopOffsetVec C vThreshold β r (constFeedforwardControl C vThreshold β r ξ) X =
        externalDiag C *ᵥ ξ := by
  rw [← feedforwardControl_eq_constFeedforwardControl C vThreshold β ξ hX]
  exact closedLoopOffsetVec_feedforwardControl_eq hC vThreshold β r ξ X

/-- On `signMatrix r *ᵥ X ∈ orthantSet r`, `constFeedforwardControl` with `∀ i, 0 < ξ i` yields a
nonnegative (and coordinatewise strictly positive) closed-loop offset vector. -/
theorem closedLoopOffsetVec_constFeedforwardControl_nonneg {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ)
    (β : ℝ) {r : Orthant n} {ξ : Fin n → ℝ} (hξ : ∀ i, 0 < ξ i) {X : Fin n → ℝ}
    (hX : signMatrix r *ᵥ X ∈ orthantSet r) :
    (∀ i, 0 < closedLoopOffsetVec C vThreshold β r
        (constFeedforwardControl C vThreshold β r ξ) X i) ∧
      0 ≤ closedLoopOffsetVec C vThreshold β r
        (constFeedforwardControl C vThreshold β r ξ) X := by
  rw [← feedforwardControl_eq_constFeedforwardControl C vThreshold β ξ hX]
  exact ⟨closedLoopOffsetVec_feedforwardControl_pos hC vThreshold β r hξ X,
    closedLoopOffsetVec_feedforwardControl_nonneg hC vThreshold β r hξ X⟩

/-- When `closedLoopMatrix C r KTilde` is entrywise nonnegative, `C` is a cross-holding matrix,
`∀ i, 0 < ξ i`, and `signMatrix r *ᵥ X₀ ∈ orthantSet r`, the trajectory generated by the constant
feedforward control `constFeedforwardControl` remains in `{X | signMatrix r *ᵥ X ∈ orthantSet r}`
(hence nonnegative) for all `t : ℕ` and satisfies the linear affine recurrence
$X(t + 1) = \tilde{A}^{(r)} X(t) + J^{(r)} \hat{C} J^{(r)} \xi$. -/
theorem closedLoopTrajectory_constFeedforwardControl_invariant {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ)
    (β : ℝ) {r : Orthant n} {ξ : Fin n → ℝ} (hξ : ∀ i, 0 < ξ i)
    {KTilde : Matrix (Fin n) (Fin n) ℝ} (hA : (closedLoopMatrix C r KTilde).IsEntrywiseNonneg)
    {X₀ : Fin n → ℝ} (hX₀ : signMatrix r *ᵥ X₀ ∈ orthantSet r) (t : ℕ) :
    let uBar := constFeedforwardControl C vThreshold β r ξ
    let X := closedLoopTrajectory C vThreshold β r uBar KTilde X₀
    signMatrix r *ᵥ X t ∈ orthantSet r ∧
      0 ≤ X t ∧
      X (t + 1) =
        closedLoopMatrix C r KTilde *ᵥ X t +
          (signMatrix r * externalDiag C * signMatrix r) *ᵥ ξ := by
  intro uBar X
  have hmem : ∀ k : ℕ, signMatrix r *ᵥ X k ∈ orthantSet r := by
    intro k
    induction k with
    | zero => exact hX₀
    | succ k ih =>
      have hXk_nonneg : ∀ j, 0 ≤ X k j := by
        obtain ⟨hpos, hneg⟩ := signMatrix_mulVec_mem_orthantSet_iff.mp ih
        intro j
        by_cases hj : j ∈ posIndexSet r
        · exact hpos j hj
        · exact (hneg j (notMem_posIndexSet_iff.mp hj)).le
      have hb := (closedLoopOffsetVec_constFeedforwardControl_eq hC vThreshold β ξ ih).2
      have hstep_pos : ∀ i, 0 < X (k + 1) i := by
        intro i
        change 0 < closedLoopStep C vThreshold β r uBar KTilde (X k) i
        rw [closedLoopStep_apply, hb, externalDiag_mulVec_apply]
        exact add_pos_of_nonneg_of_pos (hA.mulVec_nonneg hXk_nonneg i)
          (mul_pos (hC.externalShare_pos i) (hξ i))
      exact signMatrix_mulVec_mem_orthantSet_iff.mpr
        ⟨fun i _ ↦ (hstep_pos i).le, fun i _ ↦ hstep_pos i⟩
  have hXt := hmem t
  have hXt_nonneg : 0 ≤ X t := by
    obtain ⟨hpos, hneg⟩ := signMatrix_mulVec_mem_orthantSet_iff.mp hXt
    intro j
    by_cases hj : j ∈ posIndexSet r
    · exact hpos j hj
    · exact (hneg j (notMem_posIndexSet_iff.mp hj)).le
  refine ⟨hXt, hXt_nonneg, ?_⟩
  change closedLoopStep C vThreshold β r uBar KTilde (X t) = _
  rw [closedLoopStep_def, (closedLoopOffsetVec_constFeedforwardControl_eq hC vThreshold β ξ hXt).1]

/-- Specification for the healthy-subset feedforward design
$$\underline{u}^{(r)}_i = \bigl((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v}\bigr)_i
  - \hat{c}_{ii}^{-1} (A^{(r)}_- \bar{X}_-)_i + \xi_i \quad \forall i \in \mathcal{P}^{(r)}.$$ -/
def IsPosFeedforwardDesign {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (vThreshold : Fin n → ℝ)
    (r : Orthant n) (XBar : {l // l ∈ negIndexSet r} → ℝ) (ξ uBar : Fin n → ℝ) : Prop :=
  ∀ i : {i // i ∈ posIndexSet r},
    uBar i.1 =
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1 -
        (externalShare C i.1)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) i + ξ i.1

theorem isPosFeedforwardDesign_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (r : Orthant n) (XBar : {l // l ∈ negIndexSet r} → ℝ)
    (ξ uBar : Fin n → ℝ) :
    IsPosFeedforwardDesign C vThreshold r XBar ξ uBar ↔
      ∀ i : {i // i ∈ posIndexSet r},
        uBar i.1 =
          (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1 -
            (externalShare C i.1)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) i + ξ i.1 := Iff.rfl

@[simp, grind =]
theorem isPosFeedforwardDesign_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vThreshold : Fin n → ℝ} {r : Orthant n} {XBar : {l // l ∈ negIndexSet r} → ℝ}
    {ξ uBar : Fin n → ℝ} :
    IsPosFeedforwardDesign C vThreshold r XBar ξ uBar ↔
      ∀ i : {i // i ∈ posIndexSet r},
        uBar i.1 =
          (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1 -
            (externalShare C i.1)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) i + ξ i.1 := Iff.rfl

/-- Canonical feedforward vector realizing `IsPosFeedforwardDesign` on `posIndexSet r` and
vanishing on `negIndexSet r`. -/
noncomputable def posFeedforwardControl {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (r : Orthant n) (XBar : {l // l ∈ negIndexSet r} → ℝ)
    (ξ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    if h : i ∈ posIndexSet r then
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i -
        (externalShare C i)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) ⟨i, h⟩ + ξ i
    else 0

theorem posFeedforwardControl_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (r : Orthant n) (XBar : {l // l ∈ negIndexSet r} → ℝ)
    (ξ : Fin n → ℝ) :
    posFeedforwardControl C vThreshold r XBar ξ = fun i ↦
      if h : i ∈ posIndexSet r then
        (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i -
          (externalShare C i)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) ⟨i, h⟩ + ξ i
      else 0 := rfl

@[simp]
theorem posFeedforwardControl_apply_of_mem_posIndexSet {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) {r : Orthant n} (XBar : {l // l ∈ negIndexSet r} → ℝ)
    (ξ : Fin n → ℝ) (i : {i // i ∈ posIndexSet r}) :
    posFeedforwardControl C vThreshold r XBar ξ i.1 =
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1 -
        (externalShare C i.1)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) i + ξ i.1 := by
  simp [posFeedforwardControl_def, i.2]

@[simp]
theorem posFeedforwardControl_apply_of_mem_negIndexSet {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) {r : Orthant n} (XBar : {l // l ∈ negIndexSet r} → ℝ)
    (ξ : Fin n → ℝ) {i : Fin n} (hi : i ∈ negIndexSet r) :
    posFeedforwardControl C vThreshold r XBar ξ i = 0 := by
  have hnot : i ∉ posIndexSet r := notMem_posIndexSet_iff.mpr hi
  simp [posFeedforwardControl_def, hnot]

/-- `posFeedforwardControl` satisfies `IsPosFeedforwardDesign`. -/
theorem isPosFeedforwardDesign_posFeedforwardControl {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (r : Orthant n) (XBar : {l // l ∈ negIndexSet r} → ℝ)
    (ξ : Fin n → ℝ) :
    IsPosFeedforwardDesign C vThreshold r XBar ξ
      (posFeedforwardControl C vThreshold r XBar ξ) := by
  intro i
  exact posFeedforwardControl_apply_of_mem_posIndexSet C vThreshold XBar ξ i

private lemma closedLoopOffsetVec_isPosFeedforwardDesign_apply {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ)
    (β : ℝ) {r : Orthant n} {XBar : {l // l ∈ negIndexSet r} → ℝ} {ξ uBar X : Fin n → ℝ}
    (hu : IsPosFeedforwardDesign C vThreshold r XBar ξ uBar) (i : {i // i ∈ posIndexSet r})
    (hX : 0 ≤ X i.1) :
    closedLoopOffsetVec C vThreshold β r uBar X i.1 =
      -(submatrixPosNeg C r *ᵥ XBar) i + externalShare C i.1 * ξ i.1 := by
  rw [closedLoopOffsetVec_apply_of_mem_posIndexSet hC vThreshold β uBar i.2 hX, hu i]
  have hne : externalShare C i.1 ≠ 0 := hC.externalShare_ne_zero i.1
  calc externalShare C i.1 *
        ((((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1 -
          (externalShare C i.1)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) i + ξ i.1 -
          (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1)
      = -(externalShare C i.1 * (externalShare C i.1)⁻¹) * (submatrixPosNeg C r *ᵥ XBar) i +
          externalShare C i.1 * ξ i.1 := by ring
    _ = -(submatrixPosNeg C r *ᵥ XBar) i + externalShare C i.1 * ξ i.1 := by
        rw [mul_inv_cancel₀ hne, neg_one_mul]

private lemma closedLoopStep_pos_decompose {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (uBar : Fin n → ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) (i : {i // i ∈ posIndexSet r}) :
    closedLoopStep C vThreshold β r uBar KTilde X i.1 =
      (∑ j : {j // j ∈ posIndexSet r}, closedLoopMatrix C r KTilde i.1 j.1 * X j.1) +
        (∑ l : {l // l ∈ negIndexSet r}, closedLoopMatrix C r KTilde i.1 l.1 * X l.1) +
        closedLoopOffsetVec C vThreshold β r uBar X i.1 := by
  rw [closedLoopStep_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  have hsplit : (∑ k : Fin n, closedLoopMatrix C r KTilde i.1 k * X k) =
      (∑ j ∈ posIndexSet r, closedLoopMatrix C r KTilde i.1 j * X j) +
        ∑ l ∈ negIndexSet r, closedLoopMatrix C r KTilde i.1 l * X l := by
    rw [← Finset.sum_union (disjoint_posIndexSet_negIndexSet r), posIndexSet_union_negIndexSet]
  rw [hsplit, Finset.sum_coe_sort (posIndexSet r) (fun j ↦ closedLoopMatrix C r KTilde i.1 j * X j),
    Finset.sum_coe_sort (negIndexSet r) (fun l ↦ closedLoopMatrix C r KTilde i.1 l * X l)]

/-- **Repaired healthy-block nonnegativity under uncoupled healthy-to-failed feedback**: if `C` is
a cross-holding matrix, `uBar` satisfies `IsPosFeedforwardDesign` with `0 < ξ i` on
`posIndexSet r`, the healthy-to-healthy block of `closedLoopMatrix C r KTilde` is nonnegative, the
healthy-to-failed feedback entries `KTilde i l` vanish, and `stateNeg` stays in `inHyperbox r XBar`
along `closedLoopTrajectory`, then `∀ i ∈ posIndexSet r, 0 ≤ X₀ i` implies
`∀ t, ∀ i ∈ posIndexSet r, 0 ≤ closedLoopTrajectory ... t i`. -/
theorem closedLoopTrajectory_posIndexSet_nonneg_of_uncoupledFeedback {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ)
    (β : ℝ) {r : Orthant n} {XBar : {l // l ∈ negIndexSet r} → ℝ} {ξ uBar : Fin n → ℝ}
    {KTilde : Matrix (Fin n) (Fin n) ℝ} {X₀ : Fin n → ℝ}
    (hξ : ∀ i ∈ posIndexSet r, 0 < ξ i)
    (hu : IsPosFeedforwardDesign C vThreshold r XBar ξ uBar)
    (hA_pos : ∀ i j : {i // i ∈ posIndexSet r}, 0 ≤ closedLoopMatrix C r KTilde i.1 j.1)
    (hK_neg : ∀ i ∈ posIndexSet r, ∀ l ∈ negIndexSet r, KTilde i l = 0)
    (hH : ∀ t : ℕ, inHyperbox r XBar
      (stateNeg r (closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t)))
    (hX₀ : ∀ i ∈ posIndexSet r, 0 ≤ X₀ i) :
    ∀ (t : ℕ), ∀ i ∈ posIndexSet r,
      0 ≤ closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t i := by
  intro t
  induction t with
  | zero => exact hX₀
  | succ t ih =>
    intro i hi
    let iPos : {k // k ∈ posIndexSet r} := ⟨i, hi⟩
    let Xt := closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t
    rw [closedLoopTrajectory_succ]
    change 0 ≤ closedLoopStep C vThreshold β r uBar KTilde Xt iPos.1
    rw [closedLoopStep_pos_decompose,
      closedLoopOffsetVec_isPosFeedforwardDesign_apply hC vThreshold β hu iPos (ih i hi)]
    have hsum_pos : 0 ≤ ∑ j : {j // j ∈ posIndexSet r},
        closedLoopMatrix C r KTilde iPos.1 j.1 * Xt j.1 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA_pos iPos j) (ih j.1 j.2)
    have hsum_neg : (∑ l : {l // l ∈ negIndexSet r},
        closedLoopMatrix C r KTilde iPos.1 l.1 * Xt l.1) =
        (submatrixPosNeg C r *ᵥ stateNeg r Xt) iPos := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [closedLoopMatrix_apply, hK_neg iPos.1 iPos.2 l.1 l.2, mul_zero, add_zero,
        submatrixPosNeg_apply, stateNeg_apply]
    have hbox := submatrixPosNeg_mulVec_le_of_inHyperbox hC (hH t) iPos
    have hmargin : 0 < externalShare C iPos.1 * ξ iPos.1 :=
      mul_pos (hC.externalShare_pos iPos.1) (hξ iPos.1 iPos.2)
    rw [hsum_neg]
    linarith

/-- Open-loop / pure-feedforward specialization (`KTilde = 0`) of healthy-block nonnegativity
under `IsPosFeedforwardDesign` and `inHyperbox r XBar`. -/
theorem closedLoopTrajectory_zero_feedback_posIndexSet_nonneg {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ)
    (β : ℝ) {r : Orthant n} {XBar : {l // l ∈ negIndexSet r} → ℝ} {ξ uBar : Fin n → ℝ}
    {X₀ : Fin n → ℝ} (hξ : ∀ i ∈ posIndexSet r, 0 < ξ i)
    (hu : IsPosFeedforwardDesign C vThreshold r XBar ξ uBar)
    (hH : ∀ t : ℕ, inHyperbox r XBar
      (stateNeg r (closedLoopTrajectory C vThreshold β r uBar 0 X₀ t)))
    (hX₀ : ∀ i ∈ posIndexSet r, 0 ≤ X₀ i) :
    ∀ (t : ℕ), ∀ i ∈ posIndexSet r,
      0 ≤ closedLoopTrajectory C vThreshold β r uBar 0 X₀ t i := by
  refine closedLoopTrajectory_posIndexSet_nonneg_of_uncoupledFeedback hC vThreshold β hξ hu
    (fun i j ↦ ?_) (fun _ _ _ _ ↦ rfl) hH hX₀
  rw [closedLoopMatrix_zero_feedback, ← submatrixPosPos_apply]
  exact submatrixPosPos_isEntrywiseNonneg hC r i j

/-- **Repaired healthy-block nonnegativity under entrywise-nonnegative closed-loop matrix and
nonnegative bounded failed states**: if `(closedLoopMatrix C r KTilde).IsEntrywiseNonneg`,
`0 ≤ XBar`, and `0 ≤ stateNeg r (X t) ≤ XBar` for all `t`, then `IsPosFeedforwardDesign` with
`0 < ξ i` on `posIndexSet r` preserves `∀ i ∈ posIndexSet r, 0 ≤ X t i`. -/
theorem closedLoopTrajectory_posIndexSet_nonneg_of_closedLoopNonneg {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ)
    (β : ℝ) {r : Orthant n} {XBar : {l // l ∈ negIndexSet r} → ℝ} {ξ uBar : Fin n → ℝ}
    {KTilde : Matrix (Fin n) (Fin n) ℝ} {X₀ : Fin n → ℝ}
    (hξ : ∀ i ∈ posIndexSet r, 0 < ξ i)
    (hu : IsPosFeedforwardDesign C vThreshold r XBar ξ uBar)
    (hA : (closedLoopMatrix C r KTilde).IsEntrywiseNonneg)
    (hXBar : 0 ≤ XBar)
    (hH : ∀ (t : ℕ) (l : {l // l ∈ negIndexSet r}),
      0 ≤ stateNeg r (closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t) l ∧
        stateNeg r (closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t) l ≤ XBar l)
    (hX₀ : ∀ i ∈ posIndexSet r, 0 ≤ X₀ i) :
    ∀ (t : ℕ), ∀ i ∈ posIndexSet r,
      0 ≤ closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t i := by
  intro t
  induction t with
  | zero => exact hX₀
  | succ t ih =>
    intro i hi
    let iPos : {k // k ∈ posIndexSet r} := ⟨i, hi⟩
    let Xt := closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t
    have hXt_nonneg : ∀ j : Fin n, 0 ≤ Xt j := by
      intro j
      by_cases hj : j ∈ posIndexSet r
      · exact ih j hj
      · exact (hH t ⟨j, notMem_posIndexSet_iff.mp hj⟩).1
    have hAX : 0 ≤ (closedLoopMatrix C r KTilde *ᵥ Xt) iPos.1 :=
      hA.mulVec_nonneg hXt_nonneg iPos.1
    have hAneg : (submatrixPosNeg C r *ᵥ XBar) iPos ≤ 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonpos fun l _ ↦
        mul_nonpos_of_nonpos_of_nonneg (submatrixPosNeg_entry_nonpos hC r iPos l) (hXBar l)
    have hmargin : 0 < externalShare C iPos.1 * ξ iPos.1 :=
      mul_pos (hC.externalShare_pos iPos.1) (hξ iPos.1 iPos.2)
    rw [closedLoopTrajectory_succ]
    change 0 ≤ closedLoopStep C vThreshold β r uBar KTilde Xt iPos.1
    rw [closedLoopStep_apply,
      closedLoopOffsetVec_isPosFeedforwardDesign_apply hC vThreshold β hu iPos (ih i hi)]
    linarith

private noncomputable def halfCrossHoldingFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then (1 / 2 : ℝ) else 0

private lemma isCrossHoldingMatrix_halfCrossHoldingFin2 :
    IsCrossHoldingMatrix halfCrossHoldingFin2 := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp [halfCrossHoldingFin2]
  · fin_cases i <;> fin_cases j <;> simp_all [halfCrossHoldingFin2] <;> norm_num
  · fin_cases i <;> norm_num [halfCrossHoldingFin2, externalShare_def, Fin.sum_univ_two]

private lemma externalShare_halfCrossHoldingFin2 (i : Fin 2) :
    externalShare halfCrossHoldingFin2 i = 1 / 2 := by
  fin_cases i <;> norm_num [halfCrossHoldingFin2, externalShare_def, Fin.sum_univ_two]

private lemma submatrixPosNeg_halfCrossHoldingFin2_eval :
    let r : Orthant 2 := ![true, false]
    let XBar : {l // l ∈ negIndexSet r} → ℝ := fun _ ↦ 1
    (submatrixPosNeg halfCrossHoldingFin2 r *ᵥ XBar) ⟨0, by simp [r]⟩ = -1 / 2 := by
  intro r XBar
  have hC := isCrossHoldingMatrix_halfCrossHoldingFin2
  have hcard : negIndexSet r = {1} := by ext l; fin_cases l <;> simp [r]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ l : {l // l ∈ negIndexSet r},
      submatrixPosNeg halfCrossHoldingFin2 r ⟨0, by simp [r]⟩ l * XBar l) =
      ∑ l ∈ negIndexSet r, structureMatrix halfCrossHoldingFin2 r 0 l := by
    rw [← Finset.sum_coe_sort (negIndexSet r)
      (fun l ↦ structureMatrix halfCrossHoldingFin2 r 0 l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [XBar]
  rw [hsum, hcard, Finset.sum_singleton, structureMatrix_apply hC,
    externalShare_halfCrossHoldingFin2, externalShare_halfCrossHoldingFin2]
  have hC01 : halfCrossHoldingFin2 0 1 = 1 / 2 := by simp [halfCrossHoldingFin2, h01]
  have hs0 : signDiag r 0 = 1 := by simp [signDiag_def, r]
  have hs1 : signDiag r 1 = -1 := by simp [signDiag_def, r]
  rw [hC01, hs0, hs1]
  norm_num

private noncomputable def thm5CounterexampleGain (k01 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i l ↦ if i = 0 ∧ l = 1 then k01 else if i = 1 ∧ l = 0 then 1 else 0

private lemma closedLoopMatrix_thm5CounterexampleGain (k01 : ℝ) :
    let C := halfCrossHoldingFin2
    let r : Orthant 2 := ![true, false]
    let KTilde := thm5CounterexampleGain k01
    closedLoopMatrix C r KTilde 0 0 = 0 ∧
      closedLoopMatrix C r KTilde 0 1 = -1 / 2 + (1 / 2) * k01 ∧
      closedLoopMatrix C r KTilde 1 0 = 0 ∧
      closedLoopMatrix C r KTilde 1 1 = 0 := by
  intro C r KTilde
  have hC := isCrossHoldingMatrix_halfCrossHoldingFin2
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hs0 : signDiag r 0 = 1 := by simp [signDiag_def, r]
  have hs1 : signDiag r 1 = -1 := by simp [signDiag_def, r]
  have hC01 : halfCrossHoldingFin2 0 1 = 1 / 2 := by simp [halfCrossHoldingFin2, h01]
  have hC10 : halfCrossHoldingFin2 1 0 = 1 / 2 := by simp [halfCrossHoldingFin2, h10]
  have hK01 : KTilde 0 1 = k01 := by simp [KTilde, thm5CounterexampleGain]
  have hK10 : KTilde 1 0 = 1 := by simp [KTilde, thm5CounterexampleGain, h10]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [closedLoopMatrix_diag_apply hC]; simp [KTilde, thm5CounterexampleGain]
  · rw [closedLoopMatrix_apply, structureMatrix_apply hC, externalShare_halfCrossHoldingFin2,
      externalShare_halfCrossHoldingFin2, hC01, hs0, hs1, hK01]; ring
  · rw [closedLoopMatrix_apply, structureMatrix_apply hC, externalShare_halfCrossHoldingFin2,
      externalShare_halfCrossHoldingFin2, hC10, hs0, hs1, hK10]; ring
  · rw [closedLoopMatrix_diag_apply hC]; simp [KTilde, thm5CounterexampleGain]

/-- **Counterexample to unrestricted healthy-block invariance when `KTilde` is unconstrained**:
on a non-degenerate two-company cross-holding matrix (`c₀₁ = c₁₀ = 1 / 2`), all hypotheses of
the printed healthy-subset feedforward theorem hold for all `t : ℕ` (including
`inHyperbox r XBar (stateNeg r (X t))` and `0 ≤ stateNeg r (X t)` for all `t`), yet an
unconstrained feedback entry `KTilde 0 1 = -10` drives the healthy state coordinate `X 1 0`
strictly negative. -/
theorem counterexample_thm5_unconstrained_feedback :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (vThreshold : Fin 2 → ℝ) (β : ℝ) (r : Orthant 2)
      (XBar : {l // l ∈ negIndexSet r} → ℝ) (ξ uBar : Fin 2 → ℝ)
      (KTilde : Matrix (Fin 2) (Fin 2) ℝ) (X₀ : Fin 2 → ℝ) (i₀ : Fin 2),
      IsCrossHoldingMatrix C ∧ i₀ ∈ posIndexSet r ∧ (∀ i ∈ posIndexSet r, 0 < ξ i) ∧
      IsPosFeedforwardDesign C vThreshold r XBar ξ uBar ∧
      (∀ t : ℕ, inHyperbox r XBar
        (stateNeg r (closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t))) ∧
      (∀ (t : ℕ) (l : {l // l ∈ negIndexSet r}),
        0 ≤ stateNeg r (closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t) l) ∧
      (∀ i ∈ posIndexSet r, 0 ≤ X₀ i) ∧
      closedLoopTrajectory C vThreshold β r uBar KTilde X₀ 1 i₀ < 0 := by
  let C := halfCrossHoldingFin2
  have hC : IsCrossHoldingMatrix C := isCrossHoldingMatrix_halfCrossHoldingFin2
  let r : Orthant 2 := ![true, false]
  let XBar : {l // l ∈ negIndexSet r} → ℝ := fun _ ↦ 1
  let ξ : Fin 2 → ℝ := fun _ ↦ 1
  let uBar : Fin 2 → ℝ := posFeedforwardControl C 0 r XBar ξ
  let KTilde := thm5CounterexampleGain (-10)
  let X₀ : Fin 2 → ℝ := ![0, 1]
  have hr0 : (0 : Fin 2) ∈ posIndexSet r := by simp [r]
  have hr1 : (1 : Fin 2) ∈ negIndexSet r := by simp [r]
  obtain ⟨hA00, hA01, hA10, hA11⟩ := closedLoopMatrix_thm5CounterexampleGain (-10)
  have hu1 : uBar 1 = 0 := posFeedforwardControl_apply_of_mem_negIndexSet C 0 XBar ξ hr1
  have hX1_const : ∀ t : ℕ, closedLoopTrajectory C 0 2 r uBar KTilde X₀ t 1 = 1 := by
    intro t
    induction t with
    | zero => simp [X₀]
    | succ t ih =>
      rw [closedLoopTrajectory_succ, closedLoopStep_apply]
      have hmul : (closedLoopMatrix C r KTilde *ᵥ
          closedLoopTrajectory C 0 2 r uBar KTilde X₀ t) 1 = 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]; ring
      have hb1 : closedLoopOffsetVec C 0 2 r uBar
          (closedLoopTrajectory C 0 2 r uBar KTilde X₀ t) 1 = 1 := by
        rw [closedLoopOffsetVec_apply_of_mem_negIndexSet hC 0 2 uBar hr1 (by linarith),
          externalShare_halfCrossHoldingFin2, hu1]
        norm_num
      linarith
  have hneg_unique : ∀ l : {l // l ∈ negIndexSet r}, l.1 = 1 := by
    rintro ⟨l, hl⟩
    fin_cases l
    · simp [r] at hl
    · rfl
  refine ⟨C, 0, 2, r, XBar, ξ, uBar, KTilde, X₀, 0, hC, hr0, fun _ _ ↦ zero_lt_one,
    isPosFeedforwardDesign_posFeedforwardControl C 0 r XBar ξ,
    fun t l ↦ by rw [stateNeg_apply, hneg_unique l, hX1_const t],
    fun t l ↦ by rw [stateNeg_apply, hneg_unique l, hX1_const t]; exact zero_le_one, ?_, ?_⟩
  · intro i hi
    fin_cases i
    · simp [X₀]
    · simp [r] at hi
  · have hb0 : closedLoopOffsetVec C 0 2 r uBar X₀ 0 = 1 := by
      rw [closedLoopOffsetVec_isPosFeedforwardDesign_apply hC 0 2
        (isPosFeedforwardDesign_posFeedforwardControl C 0 r XBar ξ) ⟨0, hr0⟩ (by simp [X₀]),
        submatrixPosNeg_halfCrossHoldingFin2_eval, externalShare_halfCrossHoldingFin2]
      norm_num [ξ]
    rw [closedLoopTrajectory_succ, closedLoopTrajectory_zero, closedLoopStep_apply, hb0,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]
    norm_num [X₀]

/-- **Counterexample to healthy-block invariance when `(closedLoopMatrix C r KTilde)` is entrywise
nonnegative but `stateNeg` takes negative values inside the upper-bounded set `inHyperbox`**:
because `H = {X_- | ∀ l, X_l ≤ XBar_l}` imposes no lower bound on `X_-`, choosing a positive
closed-loop coupling `closedLoopMatrix C r KTilde 0 1 = 1` and negative `X₀ 1 = -4 ≤ 1` makes
`X 1 0 < 0` while `stateNeg r (X t)` remains in `H` for all `t : ℕ`. -/
theorem counterexample_thm5_nonneg_closedLoop_negative_stateNeg :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (vThreshold : Fin 2 → ℝ) (β : ℝ) (r : Orthant 2)
      (XBar : {l // l ∈ negIndexSet r} → ℝ) (ξ uBar : Fin 2 → ℝ)
      (KTilde : Matrix (Fin 2) (Fin 2) ℝ) (X₀ : Fin 2 → ℝ) (i₀ : Fin 2),
      IsCrossHoldingMatrix C ∧ i₀ ∈ posIndexSet r ∧ (∀ i ∈ posIndexSet r, 0 < ξ i) ∧
      IsPosFeedforwardDesign C vThreshold r XBar ξ uBar ∧
      (closedLoopMatrix C r KTilde).IsEntrywiseNonneg ∧ (∀ l, 0 ≤ XBar l) ∧
      (∀ t : ℕ, inHyperbox r XBar
        (stateNeg r (closedLoopTrajectory C vThreshold β r uBar KTilde X₀ t))) ∧
      (∀ i ∈ posIndexSet r, 0 ≤ X₀ i) ∧
      closedLoopTrajectory C vThreshold β r uBar KTilde X₀ 1 i₀ < 0 := by
  let C := halfCrossHoldingFin2
  have hC : IsCrossHoldingMatrix C := isCrossHoldingMatrix_halfCrossHoldingFin2
  let r : Orthant 2 := ![true, false]
  let XBar : {l // l ∈ negIndexSet r} → ℝ := fun _ ↦ 1
  let ξ : Fin 2 → ℝ := fun _ ↦ 1
  let uBar : Fin 2 → ℝ := posFeedforwardControl C 0 r XBar ξ
  let KTilde := thm5CounterexampleGain 3
  let X₀ : Fin 2 → ℝ := ![0, -4]
  have hr0 : (0 : Fin 2) ∈ posIndexSet r := by simp [r]
  have hr1 : (1 : Fin 2) ∈ negIndexSet r := by simp [r]
  obtain ⟨hA00, hA01, hA10, hA11⟩ := closedLoopMatrix_thm5CounterexampleGain 3
  have hu1 : uBar 1 = 0 := posFeedforwardControl_apply_of_mem_negIndexSet C 0 XBar ξ hr1
  have hAnonneg : (closedLoopMatrix C r KTilde).IsEntrywiseNonneg := by
    intro i l
    fin_cases i <;> fin_cases l
    · exact hA00.symm.le
    · simp only [Fin.zero_eta, Fin.mk_one]; dsimp only [C, r, KTilde]; linarith [hA01]
    · exact hA10.symm.le
    · exact hA11.symm.le
  have hX1_le : ∀ t : ℕ, closedLoopTrajectory C 0 0 r uBar KTilde X₀ t 1 ≤ 1 := by
    intro t
    cases t with
    | zero => norm_num [X₀]
    | succ t =>
      rw [closedLoopTrajectory_succ, closedLoopStep_apply]
      have hmul : (closedLoopMatrix C r KTilde *ᵥ
          closedLoopTrajectory C 0 0 r uBar KTilde X₀ t) 1 = 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]; ring
      have hb1 : closedLoopOffsetVec C 0 0 r uBar
          (closedLoopTrajectory C 0 0 r uBar KTilde X₀ t) 1 = 0 := by
        rw [hC.closedLoopOffsetVec_apply, hu1, bangBangInput_add_offset_apply]
        simp
      linarith
  have hneg_unique : ∀ l : {l // l ∈ negIndexSet r}, l.1 = 1 := by
    rintro ⟨l, hl⟩
    fin_cases l
    · simp [r] at hl
    · rfl
  refine ⟨C, 0, 0, r, XBar, ξ, uBar, KTilde, X₀, 0, hC, hr0, fun _ _ ↦ zero_lt_one,
    isPosFeedforwardDesign_posFeedforwardControl C 0 r XBar ξ, hAnonneg, fun _ ↦ zero_le_one,
    fun t l ↦ by rw [stateNeg_apply, hneg_unique l]; exact hX1_le t, ?_, ?_⟩
  · intro i hi
    fin_cases i
    · simp [X₀]
    · simp [r] at hi
  · have hb0 : closedLoopOffsetVec C 0 0 r uBar X₀ 0 = 1 := by
      rw [closedLoopOffsetVec_isPosFeedforwardDesign_apply hC 0 0
        (isPosFeedforwardDesign_posFeedforwardControl C 0 r XBar ξ) ⟨0, hr0⟩ (by simp [X₀]),
        submatrixPosNeg_halfCrossHoldingFin2_eval, externalShare_halfCrossHoldingFin2]
      norm_num [ξ]
    rw [closedLoopTrajectory_succ, closedLoopTrajectory_zero, closedLoopStep_apply, hb0,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]
    norm_num [X₀]

end FinancialNetwork

end Papers.arxiv_2305_00838
