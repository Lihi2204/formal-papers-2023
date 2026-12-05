module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivesh Kumar, Andreas Mueller, Patrick
   Wensing, Frank Kirchner, "Towards Continuous Time Finite Horizon LQR Control in SE(3)",
   arXiv:2307.14164 (v1), https://arxiv.org/abs/2307.14164. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2307_14164.DynamicsLinearization

/-!
# Finite-Horizon Time-Varying LQR Trajectory Stabilization in `SE(3)`

Formalizes Section IV (`\label{sec_tvlqr_se3}`, lines 423–474) of Shivesh Kumar, Andreas Mueller,
Patrick Wensing, and Frank Kirchner, *"Towards Continuous Time Finite Horizon LQR Control in
SE(3)"* (`arXiv:2307.14164v1`):

1. **Tracking error coordinates and nominal trajectory linearization** (lines 425–446):
   12D state tracking error
   `\bar{\mathbf{x}}(t) = \mathbf{x}(t) - \mathbf{x}_0(t) ∈ \mathbb{R}^{12}`,
   6D wrench tracking error `\bar{\mathbf{W}}(t) = \mathbf{W}(t) - \mathbf{W}_0(t) ∈ \mathbb{R}^6`,
   exact error dynamics `\dot{\bar{\mathbf{x}}}(t) =
   \mathbf{f}(\mathbf{x}(t), \mathbf{W}(t)) - \mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t))`,
   and first-order Taylor expansion along `(\mathbf{x}_0(t), \mathbf{W}_0(t))` yielding the
   time-varying linear system `\dot{\bar{\mathbf{x}}}(t) =
   \mathbf{A}(t)\bar{\mathbf{x}}(t) + \mathbf{B}(t)\bar{\mathbf{W}}(t)`.
2. **Finite-horizon quadratic tracking cost and Differential Riccati Equation** (lines 448–463,
   Equations (21)–(22), `\label{eqn_diff_ricatti}`):
   quadratic stage cost `\bar{\mathbf{x}}^T \mathbf{Q} \bar{\mathbf{x}} +
   \bar{\mathbf{W}}^T \mathbf{R} \bar{\mathbf{W}}`, finite-horizon cost functional `J` on
   `[0, t_f]`, Differential Riccati Equation (DRE)
   `-\dot{\mathbf{S}}(t) = \mathbf{S}(t)\mathbf{A}(t) + \mathbf{A}^T(t)\mathbf{S}(t) -
   \mathbf{S}(t)\mathbf{B}(t)\mathbf{R}^{-1}\mathbf{B}^T(t)\mathbf{S}(t) + \mathbf{Q}` bridged to
   `Matrix.careResidual`, and terminal condition `\mathbf{S}(t_f) = \mathbf{Q}_f`.
3. **Optimal time-varying LQR feedback law, cost-to-go, and square-root factorization**
   (lines 464–473, Equations (23)–(24)):
   feedback gain `\mathbf{K}(t) = \mathbf{R}^{-1}\mathbf{B}^T(t)\mathbf{S}(t)` (`Matrix.careGain`),
   optimal error control `\bar{\mathbf{W}}^*(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)`, full tracking
   control `\mathbf{W}^*(t) = \mathbf{W}_0(t) - \mathbf{K}(t)(\mathbf{x}(t) - \mathbf{x}_0(t))`
   (together with the printed derivative-difference expression in Equation (23) and its
   counterexample), optimal cost-to-go `J^*(\mathbf{x}(t)) = \bar{\mathbf{x}}^T(t)\mathbf{S}(t)
   \bar{\mathbf{x}}(t)`, pointwise and integral completion of squares, global optimality of
   `\bar{\mathbf{W}}^*`, and symmetry / positive semi-definiteness of the square-root factorization
   `\mathbf{S}(t) = \mathbf{P}^T(t)\mathbf{P}(t)`.

## Main declarations

- `Papers.«arxiv-2307.14164».stateTrackingError`,
  `Papers.«arxiv-2307.14164».wrenchTrackingError`,
  `Papers.«arxiv-2307.14164».exactErrorDynamics`,
  `Papers.«arxiv-2307.14164».hasDerivAt_stateTrackingError`,
  `Papers.«arxiv-2307.14164».nominalStateJacobianPaper`,
  `Papers.«arxiv-2307.14164».nominalStateJacobian`,
  `Papers.«arxiv-2307.14164».nominalInputMatrix`,
  `Papers.«arxiv-2307.14164».taylorErrorApproximation`,
  `Papers.«arxiv-2307.14164».taylorErrorApproximation_eq_linearizedStateDynamics`.
- `Papers.«arxiv-2307.14164».trackingStageCost`,
  `Papers.«arxiv-2307.14164».trackingStageCost_nonneg`,
  `Papers.«arxiv-2307.14164».finiteHorizonTrackingCostPaper`,
  `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost`,
  `Papers.«arxiv-2307.14164».dreRightHandSide`,
  `Papers.«arxiv-2307.14164».dreRightHandSide_eq_careResidual`,
  `Papers.«arxiv-2307.14164».IsDiffRiccatiSolution`.
- `Papers.«arxiv-2307.14164».tvlqrGain`,
  `Papers.«arxiv-2307.14164».optimalErrorWrench`,
  `Papers.«arxiv-2307.14164».optimalTrackingWrench`,
  `Papers.«arxiv-2307.14164».optimalTrackingWrenchPaper`,
  `Papers.«arxiv-2307.14164».optimalCostToGo`,
  `Papers.«arxiv-2307.14164».hasDerivAt_optimalCostToGo`,
  `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost_eq_optimalCostToGo_add_integral`,
  `Papers.«arxiv-2307.14164».optimalCostToGo_le_finiteHorizonTrackingCost`,
  `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost_optimalErrorWrench`,
  `Papers.«arxiv-2307.14164».sqrtFactorization`,
  `Papers.«arxiv-2307.14164».isSymm_sqrtFactorization`,
  `Papers.«arxiv-2307.14164».posSemidef_sqrtFactorization`,
  `Papers.«arxiv-2307.14164».tvlqr_se3_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.14164v1`), Section IV
(`\label{sec_tvlqr_se3}`):
- Error coordinates and Taylor linearization (main.tex:425–446):
  `Papers.«arxiv-2307.14164».stateTrackingError`,
  `Papers.«arxiv-2307.14164».wrenchTrackingError`,
  `Papers.«arxiv-2307.14164».exactErrorDynamics`,
  `Papers.«arxiv-2307.14164».hasDerivAt_stateTrackingError`,
  `Papers.«arxiv-2307.14164».taylorErrorApproximation`,
  `Papers.«arxiv-2307.14164».taylorErrorApproximation_eq_linearizedStateDynamics`.
- Quadratic cost and Differential Riccati Equation, Equations (21)–(22), `\label{eqn_diff_ricatti}`
  (main.tex:448–463):
  `Papers.«arxiv-2307.14164».trackingStageCost`,
  `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost`,
  `Papers.«arxiv-2307.14164».dreRightHandSide`,
  `Papers.«arxiv-2307.14164».dreRightHandSide_eq_careResidual`,
  `Papers.«arxiv-2307.14164».IsDiffRiccatiSolution`.
- Optimal feedback controller and cost-to-go (Equations (23)–(24), main.tex:464–473):
  `Papers.«arxiv-2307.14164».tvlqrGain`,
  `Papers.«arxiv-2307.14164».optimalErrorWrench`,
  `Papers.«arxiv-2307.14164».optimalTrackingWrench`,
  `Papers.«arxiv-2307.14164».optimalTrackingWrenchPaper`,
  `Papers.«arxiv-2307.14164».optimalCostToGo`,
  `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost_eq_optimalCostToGo_add_integral`,
  `Papers.«arxiv-2307.14164».optimalCostToGo_le_finiteHorizonTrackingCost`,
  `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost_optimalErrorWrench`,
  `Papers.«arxiv-2307.14164».sqrtFactorization`,
  `Papers.«arxiv-2307.14164».isSymm_sqrtFactorization`,
  `Papers.«arxiv-2307.14164».posSemidef_sqrtFactorization`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2307_14164

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (v : n → ℝ) : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v

private lemma posDef_quad_nonneg {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (R *ᵥ v) :=
  posSemidef_quad_nonneg hR.posSemidef v

private lemma hasDerivAt_dotProduct_coord {n : Type*} [Fintype n] {f g : ℝ → n → ℝ}
    {df dg : n → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (fun τ ↦ f τ i) (df i) t)
    (hg : ∀ i, HasDerivAt (fun τ ↦ g τ i) (dg i) t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hf i).mul (hg i)

private lemma hasDerivAt_quadForm_curve_coord {n : Type*} [Fintype n] {z : ℝ → n → ℝ}
    {dz : n → ℝ} {S : ℝ → Matrix n n ℝ} {dS : Matrix n n ℝ} {t : ℝ} (hSsymm : (S t).IsSymm)
    (hz : ∀ i, HasDerivAt (fun τ ↦ z τ i) (dz i) t)
    (hS : ∀ i j, HasDerivAt (fun τ ↦ S τ i j) (dS i j) t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (S τ *ᵥ z τ))
      (2 * (dz ⬝ᵥ (S t *ᵥ z t)) + z t ⬝ᵥ (dS *ᵥ z t)) t := by
  have hSz : ∀ i, HasDerivAt (fun τ ↦ (S τ *ᵥ z τ) i) ((dS *ᵥ z t + S t *ᵥ dz) i) t := fun i ↦ by
    simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun j _ ↦ (hS i j).mul (hz j)
  convert hasDerivAt_dotProduct_coord hz hSz using 1
  rw [dotProduct_add, dotProduct_mulVec_symm hSsymm (z t) dz]
  ring

/-! ### 1. Tracking Error Coordinates and Nominal Trajectory Linearization -/

/-- State tracking error `\bar{\mathbf{x}}(t) = \mathbf{x}(t) - \mathbf{x}_0(t) ∈ \mathbb{R}^{12}`
relative to a nominal state trajectory `\mathbf{x}_0(t)` (main.tex:427). -/
def stateTrackingError (x x₀ : ℝ → StateIdx → ℝ) (t : ℝ) : StateIdx → ℝ :=
  x t - x₀ t

/-- Definitional formula for `stateTrackingError`. -/
theorem stateTrackingError_def (x x₀ : ℝ → StateIdx → ℝ) (t : ℝ) :
    stateTrackingError x x₀ t = x t - x₀ t := by rfl

@[simp, grind =]
lemma stateTrackingError_apply (x x₀ : ℝ → StateIdx → ℝ) (t : ℝ) (i : StateIdx) :
    stateTrackingError x x₀ t i = x t i - x₀ t i := by rfl

@[simp, grind =]
lemma stateTrackingError_self (x₀ : ℝ → StateIdx → ℝ) (t : ℝ) :
    stateTrackingError x₀ x₀ t = 0 := sub_self (x₀ t)

/-- Wrench input tracking error
`\bar{\mathbf{W}}(t) = \mathbf{W}(t) - \mathbf{W}_0(t) ∈ \mathbb{R}^6`
relative to a nominal wrench trajectory `\mathbf{W}_0(t)` (main.tex:428). -/
def wrenchTrackingError (W W₀ : ℝ → ScrewIdx → ℝ) (t : ℝ) : ScrewIdx → ℝ :=
  W t - W₀ t

/-- Definitional formula for `wrenchTrackingError`. -/
theorem wrenchTrackingError_def (W W₀ : ℝ → ScrewIdx → ℝ) (t : ℝ) :
    wrenchTrackingError W W₀ t = W t - W₀ t := by rfl

@[simp, grind =]
lemma wrenchTrackingError_apply (W W₀ : ℝ → ScrewIdx → ℝ) (t : ℝ) (i : ScrewIdx) :
    wrenchTrackingError W W₀ t i = W t i - W₀ t i := by rfl

@[simp, grind =]
lemma wrenchTrackingError_self (W₀ : ℝ → ScrewIdx → ℝ) (t : ℝ) :
    wrenchTrackingError W₀ W₀ t = 0 := sub_self (W₀ t)

/-- Exact nonlinear error dynamics
`\dot{\bar{\mathbf{x}}}(t) = \mathbf{f}(\mathbf{x}(t), \mathbf{W}(t)) -
\mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t))` (main.tex:432–433). -/
noncomputable def exactErrorDynamics (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x x₀ : ℝ → StateIdx → ℝ) (W W₀ : ℝ → ScrewIdx → ℝ) (t : ℝ) : StateIdx → ℝ :=
  stateDynamics M (x t) (W t) - stateDynamics M (x₀ t) (W₀ t)

/-- Definitional formula for `exactErrorDynamics`. -/
theorem exactErrorDynamics_def (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x x₀ : ℝ → StateIdx → ℝ) (W W₀ : ℝ → ScrewIdx → ℝ) (t : ℝ) :
    exactErrorDynamics M x x₀ W W₀ t =
      stateDynamics M (x t) (W t) - stateDynamics M (x₀ t) (W₀ t) := by rfl

/-- Time derivative of the state error trajectory
`\bar{\mathbf{x}}(t) = \mathbf{x}(t) - \mathbf{x}_0(t)`
when `\mathbf{x}` and `\mathbf{x}_0` satisfy the nonlinear state-space ODE (17)
(main.tex:431–434). -/
theorem hasDerivAt_stateTrackingError (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x x₀ : ℝ → StateIdx → ℝ) (W W₀ : ℝ → ScrewIdx → ℝ) (t : ℝ) (i : StateIdx)
    (hx : HasDerivAt (fun τ ↦ x τ i) (stateDynamics M (x t) (W t) i) t)
    (hx₀ : HasDerivAt (fun τ ↦ x₀ τ i) (stateDynamics M (x₀ t) (W₀ t) i) t) :
    HasDerivAt (fun τ ↦ stateTrackingError x x₀ τ i)
      (exactErrorDynamics M x x₀ W W₀ t i) t :=
  hx.sub hx₀

/-- Time-varying state Jacobian `\mathbf{A}(t)` along the nominal trajectory `\mathbf{x}_0(t)`
evaluated via the printed Equation (19) (`\label{eqn_mat_A}`, main.tex:445–446). -/
noncomputable def nominalStateJacobianPaper (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x₀ : ℝ → StateIdx → ℝ) (t : ℝ) : Matrix StateIdx StateIdx ℝ :=
  stateJacobianMatrixPaper M (x₀ t)

/-- Definitional formula for `nominalStateJacobianPaper`. -/
theorem nominalStateJacobianPaper_def (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x₀ : ℝ → StateIdx → ℝ) (t : ℝ) :
    nominalStateJacobianPaper M x₀ t = stateJacobianMatrixPaper M (x₀ t) := by rfl

/-- Sign-consistent time-varying state Jacobian `\mathbf{A}(t)` along the nominal trajectory
`\mathbf{x}_0(t)` (main.tex:445–446). -/
noncomputable def nominalStateJacobian (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x₀ : ℝ → StateIdx → ℝ) (t : ℝ) : Matrix StateIdx StateIdx ℝ :=
  stateJacobianMatrix M (x₀ t)

/-- Definitional formula for `nominalStateJacobian`. -/
theorem nominalStateJacobian_def (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x₀ : ℝ → StateIdx → ℝ) (t : ℝ) :
    nominalStateJacobian M x₀ t = stateJacobianMatrix M (x₀ t) := by rfl

/-- Time-varying input Jacobian `\mathbf{B}(t)` along the nominal trajectory, evaluated via
Equation (20) (`\label{eqn_mat_B}`, main.tex:445). -/
noncomputable def nominalInputMatrix (M : Matrix ScrewIdx ScrewIdx ℝ) (_t : ℝ) :
    Matrix StateIdx ScrewIdx ℝ :=
  stateInputMatrix M

/-- Definitional formula for `nominalInputMatrix`. -/
theorem nominalInputMatrix_def (M : Matrix ScrewIdx ScrewIdx ℝ) (t : ℝ) :
    nominalInputMatrix M t = stateInputMatrix M := by rfl

/-- First-order Taylor series expansion of the state-error derivative around
`(\mathbf{x}_0(t), \mathbf{W}_0(t))` before cancelling
`\mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t))` (main.tex:438–441):
`\mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t)) + \mathbf{A}(t)(\mathbf{x}(t) - \mathbf{x}_0(t)) +
\mathbf{B}(t)(\mathbf{W}(t) - \mathbf{W}_0(t)) - \mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t))`. -/
def taylorErrorApproximation (f₀ : StateIdx → ℝ) (A : Matrix StateIdx StateIdx ℝ)
    (B : Matrix StateIdx ScrewIdx ℝ) (x x₀ : StateIdx → ℝ) (W W₀ : ScrewIdx → ℝ) :
    StateIdx → ℝ :=
  f₀ + A *ᵥ (x - x₀) + B *ᵥ (W - W₀) - f₀

/-- Definitional formula for `taylorErrorApproximation`. -/
theorem taylorErrorApproximation_def (f₀ : StateIdx → ℝ) (A : Matrix StateIdx StateIdx ℝ)
    (B : Matrix StateIdx ScrewIdx ℝ) (x x₀ : StateIdx → ℝ) (W W₀ : ScrewIdx → ℝ) :
    taylorErrorApproximation f₀ A B x x₀ W W₀ =
      f₀ + A *ᵥ (x - x₀) + B *ᵥ (W - W₀) - f₀ := by rfl

/-- **First-order Taylor cancellation identity** (main.tex:438–443):
cancelling `\mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t))` in the first-order Taylor expansion
reduces the error dynamics to the linear time-varying form
`\mathbf{A}(t)\bar{\mathbf{x}}(t) + \mathbf{B}(t)\bar{\mathbf{W}}(t)`. -/
theorem taylorErrorApproximation_eq_linearizedStateDynamics (f₀ : StateIdx → ℝ)
    (A : Matrix StateIdx StateIdx ℝ) (B : Matrix StateIdx ScrewIdx ℝ)
    (x x₀ : StateIdx → ℝ) (W W₀ : ScrewIdx → ℝ) :
    taylorErrorApproximation f₀ A B x x₀ W W₀ =
      linearizedStateDynamics A B (x - x₀) (W - W₀) := by
  rw [taylorErrorApproximation_def, linearizedStateDynamics_def]
  abel

/-- When the state lies on the nominal trajectory (`\mathbf{x}(t) = \mathbf{x}_0(t)`), the
nonlinear error dynamics `\mathbf{f}(\mathbf{x}(t), \mathbf{W}(t)) -
\mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t))` coincides **exactly** with the linearized dynamics
`\mathbf{A}(t)\bar{\mathbf{x}}(t) + \mathbf{B}(t)\bar{\mathbf{W}}(t)` for any wrench
`\mathbf{W}(t)`. -/
theorem exactErrorDynamics_eq_linearized_of_state_eq (M : Matrix ScrewIdx ScrewIdx ℝ)
    (A : Matrix StateIdx StateIdx ℝ) (x x₀ : ℝ → StateIdx → ℝ) (W W₀ : ℝ → ScrewIdx → ℝ)
    (t : ℝ) (hx : x t = x₀ t) :
    exactErrorDynamics M x x₀ W W₀ t =
      linearizedStateDynamics A (stateInputMatrix M)
        (stateTrackingError x x₀ t) (wrenchTrackingError W W₀ t) := by
  have hW : W t = W₀ t + (W t - W₀ t) := (add_sub_cancel (W₀ t) (W t)).symm
  rw [exactErrorDynamics_def, stateTrackingError_def, wrenchTrackingError_def, hx, sub_self,
    linearizedStateDynamics_def, mulVec_zero, zero_add]
  conv_lhs => rw [hW, stateDynamics_add_wrench]
  abel

/-! ### 2. Quadratic Tracking Cost and Differential Riccati Equation -/

/-- Instantaneous quadratic tracking stage cost
`\bar{\mathbf{x}}^T \mathbf{Q} \bar{\mathbf{x}} + \bar{\mathbf{W}}^T \mathbf{R} \bar{\mathbf{W}}`
from main.tex:450. -/
def trackingStageCost (Q : Matrix StateIdx StateIdx ℝ) (R : Matrix ScrewIdx ScrewIdx ℝ)
    (xBar : StateIdx → ℝ) (WBar : ScrewIdx → ℝ) : ℝ :=
  xBar ⬝ᵥ (Q *ᵥ xBar) + WBar ⬝ᵥ (R *ᵥ WBar)

/-- Definitional formula for `trackingStageCost`. -/
theorem trackingStageCost_def (Q : Matrix StateIdx StateIdx ℝ) (R : Matrix ScrewIdx ScrewIdx ℝ)
    (xBar : StateIdx → ℝ) (WBar : ScrewIdx → ℝ) :
    trackingStageCost Q R xBar WBar = xBar ⬝ᵥ (Q *ᵥ xBar) + WBar ⬝ᵥ (R *ᵥ WBar) := by rfl

@[simp, grind =]
lemma trackingStageCost_zero (Q : Matrix StateIdx StateIdx ℝ) (R : Matrix ScrewIdx ScrewIdx ℝ) :
    trackingStageCost Q R 0 0 = 0 := by
  simp [trackingStageCost_def]

/-- Non-negativity of the quadratic stage cost under `\mathbf{Q} ⪰ 0` (`Q.PosSemidef`) and
`\mathbf{R} ≻ 0` (`R.PosDef`, main.tex:452). -/
theorem trackingStageCost_nonneg {Q : Matrix StateIdx StateIdx ℝ}
    {R : Matrix ScrewIdx ScrewIdx ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (xBar : StateIdx → ℝ) (WBar : ScrewIdx → ℝ) :
    0 ≤ trackingStageCost Q R xBar WBar :=
  add_nonneg (posSemidef_quad_nonneg hQ xBar) (posDef_quad_nonneg hR WBar)

/-- Finite-horizon trajectory-following quadratic cost functional as printed on main.tex:450 with
free time variable `t` in the terminal cost term
`\bar{\mathbf{x}}^T(t) \mathbf{Q}_f \bar{\mathbf{x}}(t)`. -/
noncomputable def finiteHorizonTrackingCostPaper (Q_f Q : Matrix StateIdx StateIdx ℝ)
    (R : Matrix ScrewIdx ScrewIdx ℝ) (t tf : ℝ) (xBar : ℝ → StateIdx → ℝ)
    (WBar : ℝ → ScrewIdx → ℝ) : ℝ :=
  xBar t ⬝ᵥ (Q_f *ᵥ xBar t) + ∫ τ in (0 : ℝ)..tf, trackingStageCost Q R (xBar τ) (WBar τ)

/-- Definitional formula for `finiteHorizonTrackingCostPaper`. -/
theorem finiteHorizonTrackingCostPaper_def (Q_f Q : Matrix StateIdx StateIdx ℝ)
    (R : Matrix ScrewIdx ScrewIdx ℝ) (t tf : ℝ) (xBar : ℝ → StateIdx → ℝ)
    (WBar : ℝ → ScrewIdx → ℝ) :
    finiteHorizonTrackingCostPaper Q_f Q R t tf xBar WBar =
      xBar t ⬝ᵥ (Q_f *ᵥ xBar t) +
        ∫ τ in (0 : ℝ)..tf, trackingStageCost Q R (xBar τ) (WBar τ) := by rfl

/-- Finite-horizon trajectory-following quadratic cost functional on `[0, t_f]` (main.tex:450,
evaluating the terminal penalty `\mathbf{Q}_f` at the horizon time `t_f` to match the terminal
condition `\mathbf{S}(t_f) = \mathbf{Q}_f` in Equation (22)):
`J = \bar{\mathbf{x}}^T(t_f) \mathbf{Q}_f \bar{\mathbf{x}}(t_f) +
\int_0^{t_f} (\bar{\mathbf{x}}^T(t)\mathbf{Q}\bar{\mathbf{x}}(t) +
\bar{\mathbf{W}}^T(t)\mathbf{R}\bar{\mathbf{W}}(t))\,dt`. -/
noncomputable def finiteHorizonTrackingCost (Q_f Q : Matrix StateIdx StateIdx ℝ)
    (R : Matrix ScrewIdx ScrewIdx ℝ) (tf : ℝ) (xBar : ℝ → StateIdx → ℝ)
    (WBar : ℝ → ScrewIdx → ℝ) : ℝ :=
  xBar tf ⬝ᵥ (Q_f *ᵥ xBar tf) + ∫ t in (0 : ℝ)..tf, trackingStageCost Q R (xBar t) (WBar t)

/-- Definitional formula for `finiteHorizonTrackingCost`. -/
theorem finiteHorizonTrackingCost_def (Q_f Q : Matrix StateIdx StateIdx ℝ)
    (R : Matrix ScrewIdx ScrewIdx ℝ) (tf : ℝ) (xBar : ℝ → StateIdx → ℝ)
    (WBar : ℝ → ScrewIdx → ℝ) :
    finiteHorizonTrackingCost Q_f Q R tf xBar WBar =
      xBar tf ⬝ᵥ (Q_f *ᵥ xBar tf) +
        ∫ t in (0 : ℝ)..tf, trackingStageCost Q R (xBar t) (WBar t) := by rfl

@[simp, grind =]
theorem finiteHorizonTrackingCostPaper_at_tf (Q_f Q : Matrix StateIdx StateIdx ℝ)
    (R : Matrix ScrewIdx ScrewIdx ℝ) (tf : ℝ) (xBar : ℝ → StateIdx → ℝ)
    (WBar : ℝ → ScrewIdx → ℝ) :
    finiteHorizonTrackingCostPaper Q_f Q R tf tf xBar WBar =
      finiteHorizonTrackingCost Q_f Q R tf xBar WBar := by rfl

/-- Right-hand side
`\mathbf{S}(t)\mathbf{A}(t) + \mathbf{A}^T(t)\mathbf{S}(t) -
\mathbf{S}(t)\mathbf{B}(t)\mathbf{R}^{-1}\mathbf{B}^T(t)\mathbf{S}(t) + \mathbf{Q}`
of the Differential Riccati Equation (21) (`\label{eqn_diff_ricatti}`, main.tex:454–458). -/
noncomputable def dreRightHandSide (A : Matrix StateIdx StateIdx ℝ)
    (B : Matrix StateIdx ScrewIdx ℝ) (R : Matrix ScrewIdx ScrewIdx ℝ)
    (Q S : Matrix StateIdx StateIdx ℝ) : Matrix StateIdx StateIdx ℝ :=
  S * A + Aᵀ * S - S * B * R⁻¹ * Bᵀ * S + Q

/-- Definitional formula for `dreRightHandSide`. -/
theorem dreRightHandSide_def (A : Matrix StateIdx StateIdx ℝ)
    (B : Matrix StateIdx ScrewIdx ℝ) (R : Matrix ScrewIdx ScrewIdx ℝ)
    (Q S : Matrix StateIdx StateIdx ℝ) :
    dreRightHandSide A B R Q S = S * A + Aᵀ * S - S * B * R⁻¹ * Bᵀ * S + Q := by rfl

/-- Equivalence of the Differential Riccati Equation right-hand side (21)
(`\label{eqn_diff_ricatti}`) with the canonical continuous-time Riccati residual
`Matrix.careResidual A B R⁻¹ Q S`. -/
theorem dreRightHandSide_eq_careResidual (A : Matrix StateIdx StateIdx ℝ)
    (B : Matrix StateIdx ScrewIdx ℝ) (R : Matrix ScrewIdx ScrewIdx ℝ)
    (Q S : Matrix StateIdx StateIdx ℝ) :
    dreRightHandSide A B R Q S = Matrix.careResidual A B R⁻¹ Q S := by
  rw [dreRightHandSide_def, Matrix.careResidual_def, add_comm (S * A) (Aᵀ * S)]

/-- Symmetry of the Differential Riccati Equation right-hand side (21) whenever `\mathbf{R}^{-1}`,
`\mathbf{Q}`, and `\mathbf{S}(t)` are symmetric. -/
theorem isSymm_dreRightHandSide (A : Matrix StateIdx StateIdx ℝ)
    (B : Matrix StateIdx ScrewIdx ℝ) {R : Matrix ScrewIdx ScrewIdx ℝ}
    {Q S : Matrix StateIdx StateIdx ℝ} (hRinv : R⁻¹.IsSymm) (hQ : Q.IsSymm) (hS : S.IsSymm) :
    (dreRightHandSide A B R Q S).IsSymm := by
  rw [dreRightHandSide_eq_careResidual]
  exact Matrix.isSymm_careResidual A B hRinv hQ hS

/-- Predicate asserting that a symmetric matrix trajectory `\mathbf{S}(t)` with derivative
`\dot{\mathbf{S}}(t) = \mathbf{dS}(t)` solves the Differential Riccati Equation (21)
(`\label{eqn_diff_ricatti}`, main.tex:454–459) on `[0, t_f]` with terminal condition
`\mathbf{S}(t_f) = \mathbf{Q}_f` (Equation (22), main.tex:461–463). -/
def IsDiffRiccatiSolution (A : ℝ → Matrix StateIdx StateIdx ℝ)
    (B : ℝ → Matrix StateIdx ScrewIdx ℝ) (R : Matrix ScrewIdx ScrewIdx ℝ)
    (Q Q_f : Matrix StateIdx StateIdx ℝ) (tf : ℝ)
    (S dS : ℝ → Matrix StateIdx StateIdx ℝ) : Prop :=
  (∀ t ∈ uIcc (0 : ℝ) tf,
    (S t).IsSymm ∧
      (∀ i j : StateIdx, HasDerivAt (fun τ ↦ S τ i j) (dS t i j) t) ∧
      -dS t = dreRightHandSide (A t) (B t) R Q (S t)) ∧
    S tf = Q_f

/-- Definitional formula for `IsDiffRiccatiSolution`. -/
theorem isDiffRiccatiSolution_def (A : ℝ → Matrix StateIdx StateIdx ℝ)
    (B : ℝ → Matrix StateIdx ScrewIdx ℝ) (R : Matrix ScrewIdx ScrewIdx ℝ)
    (Q Q_f : Matrix StateIdx StateIdx ℝ) (tf : ℝ)
    (S dS : ℝ → Matrix StateIdx StateIdx ℝ) :
    IsDiffRiccatiSolution A B R Q Q_f tf S dS =
      ((∀ t ∈ uIcc (0 : ℝ) tf,
        (S t).IsSymm ∧
          (∀ i j : StateIdx, HasDerivAt (fun τ ↦ S τ i j) (dS t i j) t) ∧
          -dS t = dreRightHandSide (A t) (B t) R Q (S t)) ∧
        S tf = Q_f) := by rfl

/-! ### 3. Optimal Time-Varying LQR Controller, Cost-to-Go, and Square-Root Factorization -/

/-- Time-varying LQR feedback gain matrix
`\mathbf{K}(t) = \mathbf{R}^{-1}\mathbf{B}^T(t)\mathbf{S}(t)` (`Matrix.careGain (B t) R (S t)`). -/
noncomputable def tvlqrGain (B : ℝ → Matrix StateIdx ScrewIdx ℝ)
    (R : Matrix ScrewIdx ScrewIdx ℝ) (S : ℝ → Matrix StateIdx StateIdx ℝ) (t : ℝ) :
    Matrix ScrewIdx StateIdx ℝ :=
  Matrix.careGain (B t) R (S t)

/-- Definitional formula for `tvlqrGain`. -/
theorem tvlqrGain_def (B : ℝ → Matrix StateIdx ScrewIdx ℝ)
    (R : Matrix ScrewIdx ScrewIdx ℝ) (S : ℝ → Matrix StateIdx StateIdx ℝ) (t : ℝ) :
    tvlqrGain B R S t = R⁻¹ * (B t)ᵀ * S t := by rfl

/-- Optimal linear error feedback controller
`\bar{\mathbf{W}}^*(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)` from main.tex:464. -/
def optimalErrorWrench (K : ℝ → Matrix ScrewIdx StateIdx ℝ)
    (xBar : ℝ → StateIdx → ℝ) (t : ℝ) : ScrewIdx → ℝ :=
  -(K t *ᵥ xBar t)

/-- Definitional formula for `optimalErrorWrench`. -/
theorem optimalErrorWrench_def (K : ℝ → Matrix ScrewIdx StateIdx ℝ)
    (xBar : ℝ → StateIdx → ℝ) (t : ℝ) :
    optimalErrorWrench K xBar t = -(K t *ᵥ xBar t) := by rfl

@[simp, grind =]
lemma optimalErrorWrench_apply (K : ℝ → Matrix ScrewIdx StateIdx ℝ)
    (xBar : ℝ → StateIdx → ℝ) (t : ℝ) (i : ScrewIdx) :
    optimalErrorWrench K xBar t i = -(K t *ᵥ xBar t) i := by rfl

/-- Optimal full wrench tracking controller
`\mathbf{W}^*(t) = \mathbf{W}_0(t) - \mathbf{K}(t)(\mathbf{x}(t) - \mathbf{x}_0(t))`
obtained from `\bar{\mathbf{W}}^*(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)` and
`\bar{\mathbf{x}}(t) = \mathbf{x}(t) - \mathbf{x}_0(t)` (main.tex:427–428, 464–467). -/
def optimalTrackingWrench (W₀ : ℝ → ScrewIdx → ℝ) (K : ℝ → Matrix ScrewIdx StateIdx ℝ)
    (x x₀ : ℝ → StateIdx → ℝ) (t : ℝ) : ScrewIdx → ℝ :=
  W₀ t - K t *ᵥ (x t - x₀ t)

/-- Definitional formula for `optimalTrackingWrench`. -/
theorem optimalTrackingWrench_def (W₀ : ℝ → ScrewIdx → ℝ)
    (K : ℝ → Matrix ScrewIdx StateIdx ℝ) (x x₀ : ℝ → StateIdx → ℝ) (t : ℝ) :
    optimalTrackingWrench W₀ K x x₀ t = W₀ t - K t *ᵥ (x t - x₀ t) := by rfl

/-- The tracking wrench error `\mathbf{W}^*(t) - \mathbf{W}_0(t)` of `optimalTrackingWrench`
equals the linear error control law `\bar{\mathbf{W}}^*(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)`. -/
@[simp, grind =]
theorem wrenchTrackingError_optimalTrackingWrench (W₀ : ℝ → ScrewIdx → ℝ)
    (K : ℝ → Matrix ScrewIdx StateIdx ℝ) (x x₀ : ℝ → StateIdx → ℝ) (t : ℝ) :
    wrenchTrackingError (optimalTrackingWrench W₀ K x x₀) W₀ t =
      optimalErrorWrench K (stateTrackingError x x₀) t := by
  rw [wrenchTrackingError_def, optimalTrackingWrench_def, optimalErrorWrench_def,
    stateTrackingError_def, sub_sub_cancel_left]

/-- Optimal full wrench controller as printed in Equation (23) (main.tex:466), where the
state error factor is written with time-derivative dots
`(\dot{\mathbf{x}}(t) - \dot{\mathbf{x}}_0(t))` instead of `(\mathbf{x}(t) - \mathbf{x}_0(t))`. -/
def optimalTrackingWrenchPaper (W₀ : ℝ → ScrewIdx → ℝ) (K : ℝ → Matrix ScrewIdx StateIdx ℝ)
    (dx dx₀ : ℝ → StateIdx → ℝ) (t : ℝ) : ScrewIdx → ℝ :=
  W₀ t - K t *ᵥ (dx t - dx₀ t)

/-- Definitional formula for `optimalTrackingWrenchPaper`. -/
theorem optimalTrackingWrenchPaper_def (W₀ : ℝ → ScrewIdx → ℝ)
    (K : ℝ → Matrix ScrewIdx StateIdx ℝ) (dx dx₀ : ℝ → StateIdx → ℝ) (t : ℝ) :
    optimalTrackingWrenchPaper W₀ K dx dx₀ t = W₀ t - K t *ᵥ (dx t - dx₀ t) := by rfl

/-- Optimal quadratic cost-to-go function
`J^*(\mathbf{x}(t)) = \bar{\mathbf{x}}^T(t)\mathbf{S}(t)\bar{\mathbf{x}}(t)` from Equation (24)
(main.tex:469–471). -/
def optimalCostToGo (S : ℝ → Matrix StateIdx StateIdx ℝ) (xBar : StateIdx → ℝ) (t : ℝ) : ℝ :=
  xBar ⬝ᵥ (S t *ᵥ xBar)

/-- Definitional formula for `optimalCostToGo`. -/
theorem optimalCostToGo_def (S : ℝ → Matrix StateIdx StateIdx ℝ)
    (xBar : StateIdx → ℝ) (t : ℝ) :
    optimalCostToGo S xBar t = xBar ⬝ᵥ (S t *ᵥ xBar) := by rfl

@[simp, grind =]
lemma optimalCostToGo_zero (S : ℝ → Matrix StateIdx StateIdx ℝ) (t : ℝ) :
    optimalCostToGo S 0 t = 0 := by
  simp [optimalCostToGo_def]

/-- **Pointwise time-derivative completion of squares along the Differential Riccati Equation**:
along any trajectory satisfying `\dot{\bar{\mathbf{x}}}(t) =
\mathbf{A}(t)\bar{\mathbf{x}}(t) + \mathbf{B}(t)\bar{\mathbf{W}}(t)` and the DRE (21)
`-\dot{\mathbf{S}}(t) = \mathbf{S}(t)\mathbf{A}(t) + \mathbf{A}^T(t)\mathbf{S}(t) -
\mathbf{S}(t)\mathbf{B}(t)\mathbf{R}^{-1}\mathbf{B}^T(t)\mathbf{S}(t) + \mathbf{Q}`,
`\frac{d}{dt}(\bar{\mathbf{x}}^T(t)\mathbf{S}(t)\bar{\mathbf{x}}(t)) =
(\bar{\mathbf{W}}(t) + \mathbf{K}(t)\bar{\mathbf{x}}(t))^T \mathbf{R}
(\bar{\mathbf{W}}(t) + \mathbf{K}(t)\bar{\mathbf{x}}(t)) -
(\bar{\mathbf{x}}^T(t)\mathbf{Q}\bar{\mathbf{x}}(t) +
\bar{\mathbf{W}}^T(t)\mathbf{R}\bar{\mathbf{W}}(t))`. -/
theorem hasDerivAt_optimalCostToGo (A : ℝ → Matrix StateIdx StateIdx ℝ)
    (B : ℝ → Matrix StateIdx ScrewIdx ℝ) (Q : Matrix StateIdx StateIdx ℝ)
    {R : Matrix ScrewIdx ScrewIdx ℝ} {S dS : ℝ → Matrix StateIdx StateIdx ℝ}
    {xBar : ℝ → StateIdx → ℝ} {WBar : ℝ → ScrewIdx → ℝ} {t : ℝ}
    (hSsymm : (S t).IsSymm) (hR : R.PosDef)
    (hx : ∀ i : StateIdx,
      HasDerivAt (fun τ ↦ xBar τ i) ((A t *ᵥ xBar t + B t *ᵥ WBar t) i) t)
    (hS : ∀ i j : StateIdx, HasDerivAt (fun τ ↦ S τ i j) (dS t i j) t)
    (hdre : -dS t = dreRightHandSide (A t) (B t) R Q (S t)) :
    HasDerivAt (fun τ ↦ optimalCostToGo S (xBar τ) τ)
      ((WBar t + tvlqrGain B R S t *ᵥ xBar t) ⬝ᵥ
          (R *ᵥ (WBar t + tvlqrGain B R S t *ᵥ xBar t)) -
        trackingStageCost Q R (xBar t) (WBar t)) t := by
  refine (hasDerivAt_quadForm_curve_coord hSsymm hx hS).congr_deriv ?_
  have hdS_eq : dS t = -Matrix.careResidual (A t) (B t) R⁻¹ Q (S t) := by
    rw [← dreRightHandSide_eq_careResidual, ← hdre, neg_neg]
  have hH := Matrix.quadAffineHamiltonian_eq_completion_of_squares
    (A t *ᵥ xBar t) (B t) (xBar t ⬝ᵥ (Q *ᵥ xBar t)) hR ((2 : ℝ) • (S t *ᵥ xBar t)) (WBar t)
  rw [Matrix.quadAffineHamiltonian_apply, Matrix.quadAffineMinimizer_two_smul_mulVec,
    sub_neg_eq_add,
    Matrix.reducedHamiltonian_two_smul_eq_careResidual (A t) (B t) R Q hSsymm (xBar t),
    dotProduct_smul, smul_eq_mul] at hH
  rw [hdS_eq, neg_mulVec, dotProduct_neg, trackingStageCost_def, tvlqrGain]
  linarith

/-- **Finite-horizon integral completion-of-squares identity on `[0, t_f]`** for the time-varying
LQR tracking problem in `SE(3)` (Section IV, main.tex:448–471):
if `\mathbf{S}(t)` solves the Differential Riccati Equation (21) with terminal condition
`\mathbf{S}(t_f) = \mathbf{Q}_f` (22), then for every linearized error trajectory
`(\bar{\mathbf{x}}, \bar{\mathbf{W}})`:
`J(\bar{\mathbf{x}}, \bar{\mathbf{W}}) =
J^*(\bar{\mathbf{x}}(0)) +
\int_0^{t_f} (\bar{\mathbf{W}}(t) - \bar{\mathbf{W}}^*(t))^T \mathbf{R}
(\bar{\mathbf{W}}(t) - \bar{\mathbf{W}}^*(t))\,dt`. -/
theorem finiteHorizonTrackingCost_eq_optimalCostToGo_add_integral
    {A : ℝ → Matrix StateIdx StateIdx ℝ} {B : ℝ → Matrix StateIdx ScrewIdx ℝ}
    {R : Matrix ScrewIdx ScrewIdx ℝ} {Q Q_f : Matrix StateIdx StateIdx ℝ}
    {tf : ℝ} {S dS : ℝ → Matrix StateIdx StateIdx ℝ}
    (hdre : IsDiffRiccatiSolution A B R Q Q_f tf S dS) (hR : R.PosDef)
    {xBar : ℝ → StateIdx → ℝ} {WBar : ℝ → ScrewIdx → ℝ}
    (hx : ∀ t ∈ uIcc (0 : ℝ) tf, ∀ i : StateIdx,
      HasDerivAt (fun τ ↦ xBar τ i) ((A t *ᵥ xBar t + B t *ᵥ WBar t) i) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ trackingStageCost Q R (xBar t) (WBar t)) volume 0 tf)
    (hint_res : IntervalIntegrable
      (fun t ↦ (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t) ⬝ᵥ
        (R *ᵥ (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t))) volume 0 tf) :
    finiteHorizonTrackingCost Q_f Q R tf xBar WBar =
      optimalCostToGo S (xBar 0) 0 +
        ∫ t in (0 : ℝ)..tf,
          (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t) ⬝ᵥ
            (R *ᵥ (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t)) := by
  obtain ⟨hsol, htf⟩ := hdre
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) tf,
      HasDerivAt (fun τ ↦ optimalCostToGo S (xBar τ) τ)
        ((WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t) ⬝ᵥ
            (R *ᵥ (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t)) -
          trackingStageCost Q R (xBar t) (WBar t)) t := fun t ht ↦ by
    obtain ⟨hSsymm, hSderiv, hdre_t⟩ := hsol t ht
    have hd := hasDerivAt_optimalCostToGo A B Q hSsymm hR (hx t ht) hSderiv hdre_t
    simpa [optimalErrorWrench_def, sub_neg_eq_add] using hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_res.sub hint_stage)
  rw [intervalIntegral.integral_sub hint_res hint_stage] at hftc
  rw [finiteHorizonTrackingCost_def, ← htf, ← optimalCostToGo_def]
  linarith

/-- **Global optimality lower bound of the TVLQR cost-to-go (Equation (24))** on `[0, t_f]`
(`0 ≤ tf`): for every admissible wrench error control `\bar{\mathbf{W}}(t)`,
`J^*(\bar{\mathbf{x}}(0)) = \bar{\mathbf{x}}^T(0)\mathbf{S}(0)\bar{\mathbf{x}}(0) ≤
J(\bar{\mathbf{x}}, \bar{\mathbf{W}})`. -/
theorem optimalCostToGo_le_finiteHorizonTrackingCost
    {A : ℝ → Matrix StateIdx StateIdx ℝ} {B : ℝ → Matrix StateIdx ScrewIdx ℝ}
    {R : Matrix ScrewIdx ScrewIdx ℝ} {Q Q_f : Matrix StateIdx StateIdx ℝ}
    {tf : ℝ} {S dS : ℝ → Matrix StateIdx StateIdx ℝ}
    (hdre : IsDiffRiccatiSolution A B R Q Q_f tf S dS) (hR : R.PosDef) (htf : 0 ≤ tf)
    {xBar : ℝ → StateIdx → ℝ} {WBar : ℝ → ScrewIdx → ℝ}
    (hx : ∀ t ∈ uIcc (0 : ℝ) tf, ∀ i : StateIdx,
      HasDerivAt (fun τ ↦ xBar τ i) ((A t *ᵥ xBar t + B t *ᵥ WBar t) i) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ trackingStageCost Q R (xBar t) (WBar t)) volume 0 tf)
    (hint_res : IntervalIntegrable
      (fun t ↦ (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t) ⬝ᵥ
        (R *ᵥ (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t))) volume 0 tf) :
    optimalCostToGo S (xBar 0) 0 ≤ finiteHorizonTrackingCost Q_f Q R tf xBar WBar := by
  rw [finiteHorizonTrackingCost_eq_optimalCostToGo_add_integral hdre hR hx hint_stage hint_res]
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..tf,
      (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t) ⬝ᵥ
        (R *ᵥ (WBar t - optimalErrorWrench (tvlqrGain B R S) xBar t)) :=
    intervalIntegral.integral_nonneg htf fun t _ ↦ posDef_quad_nonneg hR _
  linarith

/-- **Attainment of the optimal cost-to-go (Equation (24)) by the linear feedback controller**
`\bar{\mathbf{W}}^*(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)`:
when `\bar{\mathbf{W}}(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)` for all `t`,
`J(\bar{\mathbf{x}}, \bar{\mathbf{W}}^*) =
\bar{\mathbf{x}}^T(0)\mathbf{S}(0)\bar{\mathbf{x}}(0)`. -/
theorem finiteHorizonTrackingCost_optimalErrorWrench
    {A : ℝ → Matrix StateIdx StateIdx ℝ} {B : ℝ → Matrix StateIdx ScrewIdx ℝ}
    {R : Matrix ScrewIdx ScrewIdx ℝ} {Q Q_f : Matrix StateIdx StateIdx ℝ}
    {tf : ℝ} {S dS : ℝ → Matrix StateIdx StateIdx ℝ}
    (hdre : IsDiffRiccatiSolution A B R Q Q_f tf S dS) (hR : R.PosDef)
    {xBar : ℝ → StateIdx → ℝ}
    (hx : ∀ t ∈ uIcc (0 : ℝ) tf, ∀ i : StateIdx,
      HasDerivAt (fun τ ↦ xBar τ i)
        ((A t *ᵥ xBar t + B t *ᵥ optimalErrorWrench (tvlqrGain B R S) xBar t) i) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ trackingStageCost Q R (xBar t)
        (optimalErrorWrench (tvlqrGain B R S) xBar t)) volume 0 tf) :
    finiteHorizonTrackingCost Q_f Q R tf xBar (optimalErrorWrench (tvlqrGain B R S) xBar) =
      optimalCostToGo S (xBar 0) 0 := by
  have hint_res : IntervalIntegrable
      (fun t ↦
        (optimalErrorWrench (tvlqrGain B R S) xBar t -
          optimalErrorWrench (tvlqrGain B R S) xBar t) ⬝ᵥ
        (R *ᵥ (optimalErrorWrench (tvlqrGain B R S) xBar t -
          optimalErrorWrench (tvlqrGain B R S) xBar t))) volume 0 tf := by
    simp
  rw [finiteHorizonTrackingCost_eq_optimalCostToGo_add_integral hdre hR hx hint_stage hint_res]
  simp

/-- Square-root factorization `\mathbf{S}(t) = \mathbf{P}^T(t)\mathbf{P}(t)` from main.tex:472,
used to preserve the symmetric positive semi-definite structure of `\mathbf{S}(t)` during
numerical integration of the Differential Riccati Equation (21). -/
def sqrtFactorization (P : ℝ → Matrix StateIdx StateIdx ℝ) (t : ℝ) :
    Matrix StateIdx StateIdx ℝ :=
  (P t)ᵀ * P t

/-- Definitional formula for `sqrtFactorization`. -/
theorem sqrtFactorization_def (P : ℝ → Matrix StateIdx StateIdx ℝ) (t : ℝ) :
    sqrtFactorization P t = (P t)ᵀ * P t := by rfl

/-- The square-root factorization `\mathbf{S}(t) = \mathbf{P}^T(t)\mathbf{P}(t)` is unconditionally
symmetric (main.tex:472). -/
theorem isSymm_sqrtFactorization (P : ℝ → Matrix StateIdx StateIdx ℝ) (t : ℝ) :
    (sqrtFactorization P t).IsSymm := by
  rw [sqrtFactorization_def, Matrix.IsSymm, transpose_mul, transpose_transpose]

/-- The square-root factorization `\mathbf{S}(t) = \mathbf{P}^T(t)\mathbf{P}(t)` is unconditionally
positive semi-definite (main.tex:472). -/
theorem posSemidef_sqrtFactorization (P : ℝ → Matrix StateIdx StateIdx ℝ) (t : ℝ) :
    (sqrtFactorization P t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_sqrtFactorization P t) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (((P t)ᵀ * P t) *ᵥ x)
  rw [← mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((P t *ᵥ x) i)

/-- Counterexample witness for `README.md#formalization-notes` (Equation (23), main.tex:466):
for a constant non-zero state error `\mathbf{x}(t) - \mathbf{x}_0(t) = \mathbf{e}_0 ≠ 0` (whose
time derivative is `\dot{\mathbf{x}}(t) - \dot{\mathbf{x}}_0(t) = 0`) and a non-zero feedback gain
`\mathbf{K}(t)`, the printed Equation (23) `\mathbf{W}_0(t) -
\mathbf{K}(t)(\dot{\mathbf{x}}(t) - \dot{\mathbf{x}}_0(t)) = \mathbf{W}_0(t)` fails to apply any
corrective feedback and differs from `\mathbf{W}_0(t) + \bar{\mathbf{W}}^*(t) =
\mathbf{W}_0(t) - \mathbf{K}(t)(\mathbf{x}(t) - \mathbf{x}_0(t))`. -/
theorem optimalTrackingWrenchPaper_ne_optimalTrackingWrench_counterexample :
    let W₀ : ℝ → ScrewIdx → ℝ := fun _ ↦ 0
    let K : ℝ → Matrix ScrewIdx StateIdx ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 1
    let x₀ : ℝ → StateIdx → ℝ := fun _ ↦ 0
    let x : ℝ → StateIdx → ℝ := fun _ ↦ stateVec (screwBasis (Sum.inl 0)) 0
    let dx₀ : ℝ → StateIdx → ℝ := fun _ ↦ 0
    let dx : ℝ → StateIdx → ℝ := fun _ ↦ 0
    (∀ i : StateIdx, HasDerivAt (fun τ ↦ x τ i) (dx 0 i) 0) ∧
      (∀ i : StateIdx, HasDerivAt (fun τ ↦ x₀ τ i) (dx₀ 0 i) 0) ∧
      optimalTrackingWrenchPaper W₀ K dx dx₀ 0 ≠ optimalTrackingWrench W₀ K x x₀ 0 := by
  dsimp only
  refine ⟨fun i ↦ hasDerivAt_const 0 _, fun i ↦ hasDerivAt_const 0 _, ?_⟩
  intro heq
  have h0 := congr_fun heq (Sum.inl 0)
  simp [optimalTrackingWrenchPaper_def, optimalTrackingWrench_def,
    stateVec_def, screwBasis_def] at h0

/-- **Joint intended-domain non-vacuity witness** for the 12D/6D `SE(3)` TVLQR tracking framework:
on the unit rigid body `\mathbf{M} = \mathrm{massInertiaMatrix}(\mathbf{I}_3, 1)`
(`\mathbf{M} ≻ 0`), linearized around the rest trajectory `\mathbf{x}_0(t) = 0` via the genuine
geometric Jacobians `\mathbf{A}(t) = \mathrm{nominalStateJacobian}\,\mathbf{M}\,\mathbf{x}_0\,t`
and `\mathbf{B}(t) = \mathrm{nominalInputMatrix}\,\mathbf{M}\,t`, with positive-definite weights
`\mathbf{R} = \mathbf{I}_6 ≻ 0`, `\mathbf{Q} = \mathrm{diag}(\mathbf{I}_6, 2\mathbf{I}_6) ≻ 0`,
and `\mathbf{Q}_f = \begin{bmatrix} 2\mathbf{I}_6 & \mathbf{I}_6 \\ \mathbf{I}_6 & 2\mathbf{I}_6
\end{bmatrix} ≻ 0`, stationary Riccati solution `\mathbf{S}(t) = \mathbf{Q}_f` on `[0, 1]`, and
exponentially decaying closed-loop screw error trajectory
`\bar{\mathbf{x}}(t) = e^{-t}(\mathbf{e}_1, -\mathbf{e}_1)`, all hypotheses of
`IsDiffRiccatiSolution` and `finiteHorizonTrackingCost_optimalErrorWrench` are jointly satisfied
with non-zero initial state error `\bar{\mathbf{x}}(0) ≠ 0`, non-zero optimal feedback wrench
`\bar{\mathbf{W}}^*(0) ≠ 0`, strictly positive optimal cost-to-go
`0 < J^*(\bar{\mathbf{x}}(0))`, and exact finite-horizon cost attainment. -/
theorem tvlqr_se3_nonvacuity_witness :
    let M : Matrix ScrewIdx ScrewIdx ℝ := massInertiaMatrix 1 1
    let A : ℝ → Matrix StateIdx StateIdx ℝ := nominalStateJacobian M (fun _ ↦ 0)
    let B : ℝ → Matrix StateIdx ScrewIdx ℝ := nominalInputMatrix M
    let R : Matrix ScrewIdx ScrewIdx ℝ := 1
    let Q : Matrix StateIdx StateIdx ℝ :=
      Matrix.fromBlocks (1 : Matrix ScrewIdx ScrewIdx ℝ) 0 0 ((2 : ℝ) • 1)
    let Q_f : Matrix StateIdx StateIdx ℝ :=
      Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix ScrewIdx ScrewIdx ℝ)) 1 1 ((2 : ℝ) • 1)
    let S : ℝ → Matrix StateIdx StateIdx ℝ := fun _ ↦ Q_f
    let dS : ℝ → Matrix StateIdx StateIdx ℝ := fun _ ↦ 0
    let e : ScrewIdx → ℝ := screwBasis (Sum.inl 0)
    let xBar : ℝ → StateIdx → ℝ := fun t ↦ Real.exp (-t) • stateVec e (-e)
    M.PosDef ∧ R.PosDef ∧ Q.PosDef ∧ Q_f.PosDef ∧
      xBar 0 ≠ 0 ∧
      optimalErrorWrench (tvlqrGain B R S) xBar 0 ≠ 0 ∧
      IsDiffRiccatiSolution A B R Q Q_f 1 S dS ∧
      0 < optimalCostToGo S (xBar 0) 0 ∧
      finiteHorizonTrackingCost Q_f Q R 1 xBar (optimalErrorWrench (tvlqrGain B R S) xBar) =
        optimalCostToGo S (xBar 0) 0 := by
  dsimp only
  set M : Matrix ScrewIdx ScrewIdx ℝ := massInertiaMatrix 1 1
  set Q : Matrix StateIdx StateIdx ℝ :=
    Matrix.fromBlocks (1 : Matrix ScrewIdx ScrewIdx ℝ) 0 0 ((2 : ℝ) • 1)
  set Q_f : Matrix StateIdx StateIdx ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix ScrewIdx ScrewIdx ℝ)) 1 1 ((2 : ℝ) • 1)
  set e : ScrewIdx → ℝ := screwBasis (Sum.inl 0)
  set xBar : ℝ → StateIdx → ℝ := fun t ↦ Real.exp (-t) • stateVec e (-e)
  have hM_eq : M = 1 := by
    rw [show M = massInertiaMatrix 1 1 from rfl, massInertiaMatrix_def, one_smul,
      Matrix.fromBlocks_one]
  have hM_pd : M.PosDef := posDef_massInertiaMatrix Matrix.PosDef.one zero_lt_one
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm, show Q = Matrix.fromBlocks (1 : Matrix ScrewIdx ScrewIdx ℝ) 0 0
      ((2 : ℝ) • 1) from rfl, Matrix.fromBlocks_transpose]
    simp
  have hQ_pd : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQ_symm fun x hx ↦ ?_
    change 0 < x ⬝ᵥ (Q *ᵥ x)
    have hquad : x ⬝ᵥ (Q *ᵥ x) =
        ∑ i : ScrewIdx, ((x (Sum.inl i)) ^ 2 + 2 * (x (Sum.inr i)) ^ 2) := by
      have hdecomp : x = Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) := by
        ext i; cases i <;> rfl
      conv_lhs => rw [hdecomp]
      simp only [Q, Matrix.fromBlocks_mulVec, one_mulVec, zero_mulVec, add_zero, zero_add,
        smul_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul, Function.comp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad]
    obtain ⟨k, hk⟩ : ∃ k : StateIdx, x k ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have hnonneg : ∀ i : ScrewIdx, 0 ≤ (x (Sum.inl i)) ^ 2 + 2 * (x (Sum.inr i)) ^ 2 :=
      fun i ↦ by positivity
    cases k with
    | inl i =>
      exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨i, Finset.mem_univ i, by positivity⟩
    | inr i =>
      exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨i, Finset.mem_univ i, by positivity⟩
  have hQf_symm : Q_f.IsSymm := by
    rw [Matrix.IsSymm, show Q_f = Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix ScrewIdx ScrewIdx ℝ))
      1 1 ((2 : ℝ) • 1) from rfl, Matrix.fromBlocks_transpose]
    simp
  have hQf_pd : Q_f.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQf_symm fun x hx ↦ ?_
    change 0 < x ⬝ᵥ (Q_f *ᵥ x)
    have hquad : x ⬝ᵥ (Q_f *ᵥ x) =
        ∑ i : ScrewIdx, ((x (Sum.inl i)) ^ 2 + (x (Sum.inl i) + x (Sum.inr i)) ^ 2 +
          (x (Sum.inr i)) ^ 2) := by
      have hdecomp : x = Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) := by
        ext i; cases i <;> rfl
      conv_lhs => rw [hdecomp]
      simp only [Q_f, Matrix.fromBlocks_mulVec, one_mulVec, smul_mulVec, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad]
    obtain ⟨k, hk⟩ : ∃ k : StateIdx, x k ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have hnonneg : ∀ i : ScrewIdx,
        0 ≤ (x (Sum.inl i)) ^ 2 + (x (Sum.inl i) + x (Sum.inr i)) ^ 2 + (x (Sum.inr i)) ^ 2 :=
      fun i ↦ by positivity
    cases k with
    | inl i =>
      exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨i, Finset.mem_univ i, by positivity⟩
    | inr i =>
      exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨i, Finset.mem_univ i, by positivity⟩
  have hA_eq : ∀ t : ℝ,
      nominalStateJacobian M (fun _ ↦ 0) t =
        Matrix.fromBlocks (0 : Matrix ScrewIdx ScrewIdx ℝ) 1 0 0 := by
    intro t
    rw [nominalStateJacobian_def, stateJacobianMatrix_def]
    have hscr : stateScrew (0 : StateIdx → ℝ) = 0 := by ext i; simp
    have htw : stateTwist (0 : StateIdx → ℝ) = 0 := by ext i; simp
    have htop : dexpInvLinearizationBlock (0 : ScrewIdx → ℝ) 0 = 0 := by
      ext i j
      simp [dexpInvLinearizationBlock_def]
    have hcor : coriolisJacobian M 0 = 0 := by
      ext i j
      simp [coriolisJacobian_def, coriolisColumnMatrix_def, adSE3_zero]
    rw [hscr, htw, htop, hcor]
    simp
  have hBtQf_mulVec : ∀ (u v : ScrewIdx → ℝ),
      ((stateInputMatrix M)ᵀ * Q_f) *ᵥ stateVec u v = u + (2 : ℝ) • v := by
    intro u v
    ext i
    rw [stateVec_def, ← mulVec_mulVec, Matrix.fromBlocks_mulVec]
    simp [hM_eq, stateInputMatrix_def, mulVec, dotProduct, Matrix.one_apply]
  have hBtQf_entry : ∀ (i : ScrewIdx) (j : StateIdx),
      ((stateInputMatrix M)ᵀ * Q_f) i j =
        match j with
        | Sum.inl k => (1 : Matrix ScrewIdx ScrewIdx ℝ) i k
        | Sum.inr k => ((2 : ℝ) • (1 : Matrix ScrewIdx ScrewIdx ℝ)) i k := by
    intro i j
    cases j with
    | inl k =>
      simp [hM_eq, stateInputMatrix_def, Q_f, Matrix.mul_apply, Matrix.one_apply, eq_comm]
    | inr k =>
      simp [hM_eq, stateInputMatrix_def, Q_f, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hQfB_entry : ∀ (i : StateIdx) (j : ScrewIdx),
      (Q_f * stateInputMatrix M) i j =
        match i with
        | Sum.inl k => (1 : Matrix ScrewIdx ScrewIdx ℝ) k j
        | Sum.inr k => ((2 : ℝ) • (1 : Matrix ScrewIdx ScrewIdx ℝ)) k j := by
    intro i j
    cases i with
    | inl k =>
      simp [hM_eq, stateInputMatrix_def, Q_f, Matrix.mul_apply, Matrix.one_apply]
    | inr k =>
      simp [hM_eq, stateInputMatrix_def, Q_f, Matrix.mul_apply, Matrix.one_apply]
  have hdre : IsDiffRiccatiSolution (nominalStateJacobian M (fun _ ↦ 0))
      (nominalInputMatrix M) 1 Q Q_f 1 (fun _ ↦ Q_f) (fun _ ↦ 0) := by
    refine ⟨fun t _ ↦
      ⟨hQf_symm, fun i j ↦ hasDerivAt_const t (Q_f i j), ?_⟩, rfl⟩
    rw [dreRightHandSide_def, hA_eq t, nominalInputMatrix_def]
    ext i j
    have hmul : (Q_f * stateInputMatrix M * (1 : Matrix ScrewIdx ScrewIdx ℝ)⁻¹ *
        (stateInputMatrix M)ᵀ * Q_f) i j =
        ∑ k : ScrewIdx, (Q_f * stateInputMatrix M) i k * ((stateInputMatrix M)ᵀ * Q_f) k j := by
      rw [inv_one, Matrix.mul_one, Matrix.mul_assoc (Q_f * stateInputMatrix M), Matrix.mul_apply]
    simp only [Matrix.neg_apply, Matrix.zero_apply, Matrix.add_apply, Matrix.sub_apply, neg_zero]
    rw [hmul]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [Q, Q_f, hQfB_entry, hBtQf_entry, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_transpose, Matrix.one_apply]
      | inr j =>
        simp [Q, Q_f, hQfB_entry, hBtQf_entry, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_transpose, Matrix.one_apply]
    | inr i =>
      cases j with
      | inl j =>
        simp [Q, Q_f, hQfB_entry, hBtQf_entry, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_transpose, Matrix.one_apply]
      | inr j =>
        simp [Q, Q_f, hQfB_entry, hBtQf_entry, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_transpose, Matrix.one_apply]
        split_ifs <;> ring
  have he_ne : e ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (Sum.inl 0)
    simp [e, screwBasis_def] at h1
  have hx0_ne : xBar 0 ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (Sum.inl (Sum.inl 0))
    simp [xBar, e, stateVec_def, screwBasis_def] at h1
  have hW_eq : ∀ t : ℝ,
      optimalErrorWrench (tvlqrGain (nominalInputMatrix M) 1 (fun _ ↦ Q_f)) xBar t =
        Real.exp (-t) • e := by
    intro t
    rw [optimalErrorWrench_def, tvlqrGain_def, nominalInputMatrix_def, inv_one, Matrix.one_mul]
    change -(((stateInputMatrix M)ᵀ * Q_f) *ᵥ (Real.exp (-t) • stateVec e (-e))) =
      Real.exp (-t) • e
    rw [mulVec_smul, hBtQf_mulVec]
    ext i
    simp
    ring
  have hW0_ne :
      optimalErrorWrench (tvlqrGain (nominalInputMatrix M) 1 (fun _ ↦ Q_f)) xBar 0 ≠ 0 := by
    rw [hW_eq 0]
    simpa using he_ne
  refine ⟨hM_pd, Matrix.PosDef.one, hQ_pd, hQf_pd, hx0_ne, hW0_ne, hdre, ?_, ?_⟩
  · rw [optimalCostToGo_def]
    exact hQf_pd.dotProduct_mulVec_pos hx0_ne
  · refine finiteHorizonTrackingCost_optimalErrorWrench hdre Matrix.PosDef.one ?_ ?_
    · intro t _ i
      have hderiv : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ) * stateVec e (-e) i)
          (-Real.exp (-t) * stateVec e (-e) i) t := by
        have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        exact hexp.mul_const (stateVec e (-e) i)
      refine hderiv.congr_deriv ?_
      rw [hA_eq t, nominalInputMatrix_def, hW_eq t]
      cases i with
      | inl i =>
        have hdecomp : xBar t = Sum.elim (Real.exp (-t) • e) (Real.exp (-t) • (-e)) := by
          ext k; cases k <;> simp [xBar, stateVec_def]
        rw [hdecomp, Matrix.fromBlocks_mulVec]
        simp [hM_eq, stateInputMatrix_def, mulVec, dotProduct]
      | inr i =>
        have hdecomp : xBar t = Sum.elim (Real.exp (-t) • e) (Real.exp (-t) • (-e)) := by
          ext k; cases k <;> simp [xBar, stateVec_def]
        rw [hdecomp, Matrix.fromBlocks_mulVec]
        simp [hM_eq, stateInputMatrix_def, mulVec, dotProduct, Matrix.one_apply]
    · have hstage :
          (fun t : ℝ ↦
            trackingStageCost Q 1 (xBar t)
              (optimalErrorWrench (tvlqrGain (nominalInputMatrix M) 1 (fun _ ↦ Q_f)) xBar t)) =
          fun t : ℝ ↦ 4 * Real.exp (-t) * Real.exp (-t) := by
        ext t
        rw [trackingStageCost_def, hW_eq t]
        have hdecomp : xBar t = Sum.elim (Real.exp (-t) • e) (Real.exp (-t) • (-e)) := by
          ext k; cases k <;> simp [xBar, stateVec_def]
        rw [hdecomp, show Q = Matrix.fromBlocks (1 : Matrix ScrewIdx ScrewIdx ℝ) 0 0
          ((2 : ℝ) • 1) from rfl, Matrix.fromBlocks_mulVec]
        have he_dot : e ⬝ᵥ e = 1 := by
          simp [e, screwBasis_def, dotProduct, Pi.single_apply]
        simp [dotProduct_smul, smul_dotProduct, smul_mulVec, mulVec_smul, one_mulVec,
          dotProduct_neg, mulVec_neg, he_dot]
        ring
      rw [hstage]
      exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

end Papers.arxiv_2307_14164
