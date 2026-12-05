module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Hai Nguyen, Maurice Friedel, Rolf
   Findeisen, "LMI-based Data-Driven Robust Model Predictive Control", arXiv:2303.04777 (v1),
   https://arxiv.org/abs/2303.04777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_04777.LureMPC
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Flexible Link Robotic Arm Lur'e System Example and End-to-End Verification

This module formalizes the flexible link robotic arm Lur'e control system example from
Subsection 6.2 of *LMI-based Data-Driven Robust Model Predictive Control* (`arXiv:2303.04777v1`),
proves the exact sharp $[0, \beta]$ sector-bound characterization ($\beta \ge 2$) for the
trigonometric nonlinearity $\gamma(z) = \sin z + z$, verifies discrete-time Schur stability of the
linearized four-state robotic arm under the reported state-feedback gain via an explicit rational
Stein Lyapunov certificate, and constructs an end-to-end joint semidefinite program feasibility
certificate (`IsLureSdpFeasible`) and closed-loop nonlinear MPC guarantee (`theorem3_lure_scalar`)
directly on the four-state flexible link robotic arm driven by $\gamma(z) = \sin z + z$ at the
sharp sector bound $\beta = 2$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04777.robotArmA`, `Papers.arxiv_2303_04777.robotArmB`,
  `Papers.arxiv_2303_04777.robotArmE`, `Papers.arxiv_2303_04777.robotArmH`,
  `Papers.arxiv_2303_04777.robotArmGamma`: four-state flexible link robotic arm matrices and
  trigonometric static nonlinearity $\gamma(z) = \sin z + z$.
- `Papers.arxiv_2303_04777.robotArmStateCoeff`, `Papers.arxiv_2303_04777.robotArmInputCoeff`,
  `Papers.arxiv_2303_04777.robotArmX0`, `Papers.arxiv_2303_04777.robotArmQ`,
  `Papers.arxiv_2303_04777.robotArmR`, `Papers.arxiv_2303_04777.robotArmReportedK`: polyhedral
  state/input constraint normals, initial condition, positive-definite quadratic cost weights, and
  reported state-feedback gain.
- `Papers.arxiv_2303_04777.robotArmGamma_isScalarSectorBounded`,
  `Papers.arxiv_2303_04777.robotArmGamma_isScalarSectorBounded_iff`: sharp sector-bound
  verification $\gamma(z)(\beta z - \gamma(z)) \ge 0 \iff \beta \ge 2$.
- `Papers.arxiv_2303_04777.robotArmReportedK_isSchurStable`: discrete-time Schur stability of
  $A + B K$ for the four-state robotic arm model.
- `Papers.arxiv_2303_04777.robotArmExpXInit`, `Papers.arxiv_2303_04777.robotArmExpInput`,
  `Papers.arxiv_2303_04777.robotArmExpTrajectory`, `Papers.arxiv_2303_04777.robotArmUm`,
  `Papers.arxiv_2303_04777.robotArmXm`, `Papers.arxiv_2303_04777.robotArmXp`,
  `Papers.arxiv_2303_04777.robotArmWm`,
  `Papers.arxiv_2303_04777.robotArm_mem_consistentSystems`,
  `Papers.arxiv_2303_04777.robotArm_data_posDef`: horizon-$6$ open-loop robotic arm trajectory,
  data matrices $(U_-, X_-, X_+, W_-)$, consistency, and full row-rank regressor Gram positivity.
- `Papers.arxiv_2303_04777.robotArmCertN`, `Papers.arxiv_2303_04777.robotArmCertL`,
  `Papers.arxiv_2303_04777.robotArmCertK_ne_zero`,
  `Papers.arxiv_2303_04777.exists_eps_robotArm_isLureSdpFeasible`,
  `Papers.arxiv_2303_04777.robotArm_closedLoop_guarantees`: rational SDP certificate on the
  four-state robotic arm, strict feasibility of `IsLureSdpFeasible`, and end-to-end closed-loop
  nonlinear asymptotic convergence, state/input constraint satisfaction, and infinite-horizon cost
  bound $< 180$ with $\gamma(z) = \sin z + z$ ($\beta = 2$).

## Source correspondence

- `Sections/Sec5.tex`:
  - `\label{sec62}` (lines 69--141): `robotArmA`, `robotArmB`, `robotArmE`, `robotArmH`,
    `robotArmGamma`, `robotArmStateCoeff`, `robotArmInputCoeff`, `robotArmX0`, `robotArmQ`,
    `robotArmR`, `robotArmReportedK`, `robotArmGamma_isScalarSectorBounded`,
    `robotArmGamma_isScalarSectorBounded_iff`, `robotArmReportedK_isSchurStable`,
    `robotArmExpXInit`, `robotArmExpInput`, `robotArmExpTrajectory`, `robotArmUm`, `robotArmXm`,
    `robotArmXp`, `robotArmWm`, `robotArmCertN`, `robotArmCertL`, `robotArmCertK_ne_zero`,
    `exists_eps_robotArm_isLureSdpFeasible`, `robotArm_closedLoop_guarantees`.
-/

public section

namespace Papers.arxiv_2303_04777

open Filter Matrix Set Topology
open scoped Matrix MatrixOrder

noncomputable section

/-! ### 1. Flexible Link Robotic Arm Model, Constraints, and Cost Weights -/

section RoboticArmModel

/-- Discrete-time state matrix $A \in \mathbb{R}^{4 \times 4}$ of the flexible link robotic arm
discretized with sampling period $0.02\text{ s}$. -/
def robotArmA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 2 / 100, 0, 0],
    ![-972 / 1000, 975 / 1000, 972 / 1000, 0],
    ![0, 0, 1, 2 / 100],
    ![39 / 100, 0, -334 / 1000, 1]]

theorem robotArmA_def :
    robotArmA =
      Matrix.of ![![1, 2 / 100, 0, 0],
        ![-972 / 1000, 975 / 1000, 972 / 1000, 0],
        ![0, 0, 1, 2 / 100],
        ![39 / 100, 0, -334 / 1000, 1]] := by rfl

/-- Discrete-time control input matrix $B \in \mathbb{R}^{4 \times 1}$ of the flexible link robotic
arm. -/
def robotArmB : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![0], ![432 / 1000], ![0], ![0]]

theorem robotArmB_def :
    robotArmB = Matrix.of ![![0], ![432 / 1000], ![0], ![0]] := by rfl

/-- Nonlinearity injection matrix $E \in \mathbb{R}^{4 \times 1}$ of the flexible link robotic
arm. -/
def robotArmE : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![0], ![0], ![0], ![-666 / 10000]]

theorem robotArmE_def :
    robotArmE = Matrix.of ![![0], ![0], ![0], ![-666 / 10000]] := by rfl

/-- Linear output matrix $H \in \mathbb{R}^{1 \times 4}$ selecting the third state coordinate
$z = x_3$ entering the gravitational nonlinearity. -/
def robotArmH : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0]]

theorem robotArmH_def :
    robotArmH = Matrix.of ![![0, 0, 1, 0]] := by rfl

/-- Trigonometric scalar nonlinearity $\gamma(z) = \sin z + z$ of the flexible link robotic arm. -/
def robotArmGamma (z : ℝ) : ℝ :=
  Real.sin z + z

theorem robotArmGamma_def :
    robotArmGamma = fun z ↦ Real.sin z + z := by rfl

@[simp, grind =]
theorem robotArmGamma_apply (z : ℝ) :
    robotArmGamma z = Real.sin z + z := by rfl

/-- Halfspace normal rows encoding the robotic arm state constraints
$x_1, x_3 \in [-\pi / 2, \pi / 2]$ in normalized form $c_i x \le 1$. -/
def robotArmStateCoeff : Fin 4 → Fin 4 → ℝ :=
  ![![2 / Real.pi, 0, 0, 0],
    ![-2 / Real.pi, 0, 0, 0],
    ![0, 0, 2 / Real.pi, 0],
    ![0, 0, -2 / Real.pi, 0]]

theorem robotArmStateCoeff_def :
    robotArmStateCoeff =
      ![![2 / Real.pi, 0, 0, 0],
        ![-2 / Real.pi, 0, 0, 0],
        ![0, 0, 2 / Real.pi, 0],
        ![0, 0, -2 / Real.pi, 0]] := by rfl

/-- Equivalence between the normalized polyhedral state constraint set for `robotArmStateCoeff`
and the symmetric box bounds $x_0, x_2 \in [-\pi / 2, \pi / 2]$. -/
theorem mem_robotArm_stateConstraintSet_iff {x : Fin 4 → ℝ} :
    x ∈ stateConstraintSet robotArmStateCoeff ↔
      x 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        x 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos_iff (t : ℝ) : 2 / Real.pi * t ≤ 1 ↔ t ≤ Real.pi / 2 := by
    rw [div_mul_eq_mul_div, div_le_one hpi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hneg_iff (t : ℝ) : -(2 / Real.pi) * t ≤ 1 ↔ -(Real.pi / 2) ≤ t := by
    rw [neg_mul, neg_le_iff_add_nonneg, div_mul_eq_mul_div]
    constructor <;> intro h
    · have := ( le_div_iff₀ hpi ).mp (show -(1 : ℝ) ≤ 2 * t / Real.pi by linarith)
      linarith
    · have : -Real.pi ≤ 2 * t := by linarith
      have hdiv : -Real.pi / Real.pi ≤ 2 * t / Real.pi := div_le_div_of_nonneg_right this hpi.le
      rw [neg_div, div_self hpi.ne'] at hdiv
      linarith
  rw [mem_stateConstraintSet_iff, Set.mem_Icc, Set.mem_Icc]
  constructor
  · intro h
    have h0 : 2 / Real.pi * x 0 ≤ 1 := by
      simpa [robotArmStateCoeff, dotProduct, Fin.sum_univ_four] using h 0
    have h1 : -(2 / Real.pi) * x 0 ≤ 1 := by
      simpa [robotArmStateCoeff, dotProduct, Fin.sum_univ_four, neg_div] using h 1
    have h2 : 2 / Real.pi * x 2 ≤ 1 := by
      simpa [robotArmStateCoeff, dotProduct, Fin.sum_univ_four] using h 2
    have h3 : -(2 / Real.pi) * x 2 ≤ 1 := by
      simpa [robotArmStateCoeff, dotProduct, Fin.sum_univ_four, neg_div] using h 3
    exact ⟨⟨(hneg_iff (x 0)).mp h1, (hpos_iff (x 0)).mp h0⟩,
      ⟨(hneg_iff (x 2)).mp h3, (hpos_iff (x 2)).mp h2⟩⟩
  · rintro ⟨⟨hx0l, hx0u⟩, ⟨hx2l, hx2u⟩⟩ i
    fin_cases i
    · simpa [robotArmStateCoeff, dotProduct, Fin.sum_univ_four] using (hpos_iff (x 0)).mpr hx0u
    · simpa [robotArmStateCoeff, dotProduct, Fin.sum_univ_four, neg_div] using
        (hneg_iff (x 0)).mpr hx0l
    · simpa [robotArmStateCoeff, dotProduct, Fin.sum_univ_four] using (hpos_iff (x 2)).mpr hx2u
    · simpa [robotArmStateCoeff, dotProduct, Fin.sum_univ_four, neg_div] using
        (hneg_iff (x 2)).mpr hx2l

/-- Halfspace normal rows encoding the input constraint $u \in [-2, 2]$ in normalized form
$d_j u \le 1$. -/
def robotArmInputCoeff : Fin 2 → Fin 1 → ℝ :=
  ![![1 / 2], ![-1 / 2]]

theorem robotArmInputCoeff_def :
    robotArmInputCoeff = ![![1 / 2], ![-1 / 2]] := by rfl

/-- Equivalence between the normalized polyhedral input constraint set for `robotArmInputCoeff`
and the symmetric interval bound $u_0 \in [-2, 2]$. -/
theorem mem_robotArm_inputConstraintSet_iff {u : Fin 1 → ℝ} :
    u ∈ inputConstraintSet robotArmInputCoeff ↔ u 0 ∈ Set.Icc (-2) 2 := by
  rw [mem_inputConstraintSet_iff, Set.mem_Icc]
  constructor
  · intro h
    have h0 : 1 / 2 * u 0 ≤ 1 := by simpa [robotArmInputCoeff, dotProduct] using h 0
    have h1 : -(1 / 2) * u 0 ≤ 1 := by simpa [robotArmInputCoeff, dotProduct, neg_div] using h 1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩ j
    fin_cases j
    · simp only [robotArmInputCoeff, Fin.zero_eta, Fin.isValue, dotProduct, Fin.sum_univ_one,
        Matrix.cons_val_zero]
      linarith
    · simp only [robotArmInputCoeff, Fin.mk_one, Fin.isValue, dotProduct, Fin.sum_univ_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith

/-- Initial state $x_0 = [1.1, 0.2, 0, 0]^\top$ of the flexible link robotic arm example. -/
def robotArmX0 : Fin 4 → ℝ :=
  ![11 / 10, 2 / 10, 0, 0]

theorem robotArmX0_def :
    robotArmX0 = ![11 / 10, 2 / 10, 0, 0] := by rfl

/-- The initial state $x_0 = [1.1, 0.2, 0, 0]^\top$ satisfies the state constraints
$x_1, x_3 \in [-\pi / 2, \pi / 2]$. -/
theorem robotArmX0_mem_stateConstraintSet :
    robotArmX0 ∈ stateConstraintSet robotArmStateCoeff := by
  rw [mem_robotArm_stateConstraintSet_iff]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  simp only [robotArmX0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, Set.mem_Icc]
  constructor <;> constructor <;> linarith

/-- State stage-cost weight matrix $Q = 0.1\,\mathrm{diag}(1, 0.1, 1, 0.1)$ of the robotic arm
example. -/
def robotArmQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / 10, 1 / 100, 1 / 10, 1 / 100]

theorem robotArmQ_def :
    robotArmQ = Matrix.diagonal ![1 / 10, 1 / 100, 1 / 10, 1 / 100] := by rfl

/-- Positive definiteness of `robotArmQ`. -/
theorem robotArmQ_posDef : robotArmQ.PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Input stage-cost weight matrix $R = 0.1 I_1$ of the robotic arm example. -/
def robotArmR : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 / 10 : ℝ) • 1

theorem robotArmR_def :
    robotArmR = (1 / 10 : ℝ) • 1 := by rfl

/-- Positive definiteness of `robotArmR`. -/
theorem robotArmR_posDef : robotArmR.PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

/-- Numerical state-feedback gain $K = [-1.0342, -0.1949, -0.4329, -0.2236]$ reported for the
four-state robotic arm Lur'e SDP. -/
def robotArmReportedK : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of ![![-10342 / 10000, -1949 / 10000, -4329 / 10000, -2236 / 10000]]

theorem robotArmReportedK_def :
    robotArmReportedK =
      Matrix.of ![![-10342 / 10000, -1949 / 10000, -4329 / 10000, -2236 / 10000]] := by rfl

end RoboticArmModel

/-! ### 2. Sharp Sector Bound for $\gamma(z) = \sin z + z$ and Schur Stability of Reported $K$ -/

section SectorBoundAndSchurStability

/-- For every $\beta \ge 2$, the robotic arm nonlinearity $\gamma(z) = \sin z + z$ satisfies the
scalar $[0, \beta]$ sector-bound condition $\gamma(z)(\beta z - \gamma(z)) \ge 0$. -/
theorem robotArmGamma_isScalarSectorBounded {β : ℝ} (hβ : 2 ≤ β) :
    IsScalarSectorBounded β robotArmGamma := by
  rw [isScalarSectorBounded_iff]
  intro z
  rw [robotArmGamma_apply]
  have hsin := abs_le.mp (Real.abs_sin_le_abs (x := z))
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at hsin
    have h1 : 0 ≤ Real.sin z + z := by linarith
    have h2 : 0 ≤ β * z - (Real.sin z + z) := by nlinarith
    exact mul_nonneg h1 h2
  · rw [abs_of_nonpos hz] at hsin
    have h1 : Real.sin z + z ≤ 0 := by linarith
    have h2 : β * z - (Real.sin z + z) ≤ 0 := by nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

/-- Sharp characterization of the scalar sector bound for $\gamma(z) = \sin z + z$: the $[0, \beta]$
sector inequality holds for all $z \in \mathbb{R}$ if and only if $\beta \ge 2$. -/
theorem robotArmGamma_isScalarSectorBounded_iff {β : ℝ} :
    IsScalarSectorBounded β robotArmGamma ↔ 2 ≤ β := by
  refine ⟨fun h ↦ ?_, robotArmGamma_isScalarSectorBounded⟩
  by_contra hlt
  push Not at hlt
  let z : ℝ := min 1 (2 - β)
  have hz_pos : 0 < z := lt_min zero_lt_one (by linarith)
  have hz_le_one : z ≤ 1 := min_le_left _ _
  have hz_le_gap : z ≤ 2 - β := min_le_right _ _
  have hz_sq_le_one : z * z ≤ 1 := by nlinarith
  have hz_sq_le_gap : z * z ≤ 2 - β := by
    simpa only [one_mul] using mul_le_mul hz_le_one hz_le_gap hz_pos.le zero_le_one
  have hz_cube_le_z : z ^ 3 ≤ z := by
    calc z ^ 3 = (z * z) * z := by ring
      _ ≤ 1 * z := mul_le_mul_of_nonneg_right hz_sq_le_one hz_pos.le
      _ = z := one_mul z
  have hz_cube_le_gap : z ^ 3 ≤ (2 - β) * z := by
    calc z ^ 3 = (z * z) * z := by ring
      _ ≤ (2 - β) * z := mul_le_mul_of_nonneg_right hz_sq_le_gap hz_pos.le
  have hsin_gt : z - z ^ 3 / 6 < Real.sin z := Real.sin_gt_sub_cube hz_pos
  have hcube_pos : 0 < z ^ 3 := pow_pos hz_pos 3
  have hγ_pos : 0 < robotArmGamma z := by
    rw [robotArmGamma_apply]
    linarith
  have hdiff_neg : β * z - robotArmGamma z < 0 := by
    rw [robotArmGamma_apply]
    linarith
  have hsec := isScalarSectorBounded_iff.mp h z
  linarith [mul_neg_of_pos_of_neg hγ_pos hdiff_neg]

/-- Multi-channel lift of `robotArmGamma` to `Fin 1 → ℝ` at the sharp sector parameter
$\beta = 2$. -/
theorem robotArmGamma_lift_isSectorBounded_two :
    IsSectorBounded 2 (liftScalarNonlinearity robotArmGamma) :=
  isSectorBounded_liftScalarNonlinearity_iff.mpr
    (robotArmGamma_isScalarSectorBounded (le_refl 2))

private lemma posDef_fin2_of_symm_trace_det {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : M 1 0 = M 0 1) (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hsymm]
  · have hquad :
        M 0 0 * (star x ⬝ᵥ M *ᵥ x) =
          (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, hsymm]
      ring
    have hpos_prod : 0 < M 0 0 * (star x ⬝ᵥ M *ᵥ x) := by
      rw [hquad]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> assumption)
        rw [hx1]
        simpa only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
          sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos hdet (sq_pos_of_ne_zero hx1))
    exact pos_of_mul_pos_right hpos_prod h00.le

private lemma inv_fin2_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) :
    M⁻¹ =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ •
        Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j
  · suffices M 0 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 1) +
        -(M 0 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 0)) = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    calc M 0 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 1) +
          -(M 0 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 0))
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hd
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · suffices -(M 1 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 1)) +
        M 1 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 0) = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    calc -(M 1 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 1)) +
          M 1 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 0)
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hd

private def fin2SumFin2EquivFin4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
  left_inv x := by
    rcases x with (i | j)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma posDef_fin4_of_blocks {M : Matrix (Fin 4) (Fin 4) ℝ} (hMs : M.IsSymm)
    (h11 : (M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inl)).PosDef)
    (h22 :
      (M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inr) (fin2SumFin2EquivFin4 ∘ Sum.inr) -
        (M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inr))ᵀ *
          (M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inl))⁻¹ *
          M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl)
            (fin2SumFin2EquivFin4 ∘ Sum.inr)).PosDef) :
    M.PosDef := by
  let e := fin2SumFin2EquivFin4.symm
  let M₁₁ := M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inl)
  let M₁₂ := M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inr)
  let M₂₂ := M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inr) (fin2SumFin2EquivFin4 ∘ Sum.inr)
  have hblk : M.reindex e e = fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ := by
    ext (i | j) (i' | j')
    · rfl
    · rfl
    · simpa [e, M₁₂, reindex_apply, submatrix_apply, transpose_apply] using
        (congrFun (congrFun hMs (fin2SumFin2EquivFin4 (Sum.inr j)))
          (fin2SumFin2EquivFin4 (Sum.inl i'))).symm
    · rfl
  have hre : (M.reindex e e).PosDef := by
    rw [hblk, Matrix.posDef_fromBlocks_transpose_iff_of_posDef₁₁]
    exact ⟨h11, h22⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hMs) fun x hx ↦ ?_
  have hne : x ∘ fin2SumFin2EquivFin4 ≠ 0 := fun h0 ↦ hx <| by
    ext k
    have hk : (x ∘ fin2SumFin2EquivFin4) (fin2SumFin2EquivFin4.symm k) = 0 :=
      congrFun h0 (fin2SumFin2EquivFin4.symm k)
    simpa [Function.comp_apply] using hk
  have hpos := hre.dotProduct_mulVec_pos hne
  have hq : star (x ∘ fin2SumFin2EquivFin4) ⬝ᵥ (M.reindex e e) *ᵥ (x ∘ fin2SumFin2EquivFin4) =
      star x ⬝ᵥ M *ᵥ x := by
    simp only [star_trivial, dotProduct, mulVec, reindex_apply, submatrix_apply,
      Function.comp_apply, e, Equiv.symm_symm]
    rw [← fin2SumFin2EquivFin4.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← fin2SumFin2EquivFin4.sum_comp]
  rwa [hq] at hpos

/-- Rational symmetric Lyapunov certificate certifying Schur stability of the linearized four-state
robotic arm under `robotArmReportedK`. -/
private def robotArmLyapunovP : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 10 : ℝ) •
    Matrix.of ![![10692, 362, -6215, 888],
      ![362, 132, -262, -13],
      ![-6215, -262, 4889, -418],
      ![888, -13, -418, 303]]

private lemma isSymm_robotArmLyapunovP : robotArmLyapunovP.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [robotArmLyapunovP]

/-- The linearized closed-loop four-state robotic arm matrix
$A + B K$ under the reported feedback gain `robotArmReportedK` is Schur stable. -/
theorem robotArmReportedK_isSchurStable :
    (robotArmA + robotArmB * robotArmReportedK).IsSchurStable := by
  let AK := robotArmA + robotArmB * robotArmReportedK
  let P := robotArmLyapunovP
  have hPs : P.IsSymm := isSymm_robotArmLyapunovP
  have hP_posDef : P.PosDef := by
    refine posDef_fin4_of_blocks hPs ?_ ?_
    · refine posDef_fin2_of_symm_trace_det ?_ ?_ ?_ <;>
        norm_num [P, robotArmLyapunovP, fin2SumFin2EquivFin4]
    · let P₁₁ := P.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inl)
      have hdet₁₁ : P₁₁ 0 0 * P₁₁ 1 1 - P₁₁ 0 1 * P₁₁ 1 0 ≠ 0 := by
        norm_num [P₁₁, P, robotArmLyapunovP, fin2SumFin2EquivFin4]
      rw [show (P.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl)
          (fin2SumFin2EquivFin4 ∘ Sum.inl))⁻¹ = _ from inv_fin2_eq hdet₁₁]
      refine posDef_fin2_of_symm_trace_det ?_ ?_ ?_ <;>
        norm_num [P₁₁, P, robotArmLyapunovP, fin2SumFin2EquivFin4, Matrix.mul_apply,
          Fin.sum_univ_two]
  have hStein_posDef : (steinLinearMap AK P).PosDef := by
    have hSs : (steinLinearMap AK P).IsSymm := Matrix.isSymm_steinLinearMap AK hPs
    refine posDef_fin4_of_blocks hSs ?_ ?_
    · refine posDef_fin2_of_symm_trace_det ?_ ?_ ?_ <;>
        norm_num [steinLinearMap_apply, AK, robotArmA, robotArmB, robotArmReportedK, P,
          robotArmLyapunovP, fin2SumFin2EquivFin4, Matrix.mul_apply, Fin.sum_univ_four,
          Fin.sum_univ_one]
    · let S := steinLinearMap AK P
      let S₁₁ := S.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inl)
      have hdet₁₁ : S₁₁ 0 0 * S₁₁ 1 1 - S₁₁ 0 1 * S₁₁ 1 0 ≠ 0 := by
        norm_num [S₁₁, S, steinLinearMap_apply, AK, robotArmA, robotArmB, robotArmReportedK, P,
          robotArmLyapunovP, fin2SumFin2EquivFin4, Matrix.mul_apply, Fin.sum_univ_four,
          Fin.sum_univ_one]
      rw [show (S.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl)
          (fin2SumFin2EquivFin4 ∘ Sum.inl))⁻¹ = _ from inv_fin2_eq hdet₁₁]
      refine posDef_fin2_of_symm_trace_det ?_ ?_ ?_ <;>
        norm_num [S₁₁, S, steinLinearMap_apply, AK, robotArmA, robotArmB, robotArmReportedK, P,
          robotArmLyapunovP, fin2SumFin2EquivFin4, Matrix.mul_apply, Fin.sum_univ_four,
          Fin.sum_univ_two, Fin.sum_univ_one]
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨P, steinLinearMap AK P, hP_posDef, hStein_posDef, rfl⟩

end SectorBoundAndSchurStability

/-! ### 3. End-to-End Lur'e SDP Feasibility and Nonlinear MPC Certification -/

section EndToEndLureMPC

/-- Initial state $x_{\mathrm{init}}$ of the six-step open-loop identification experiment on the
four-state robotic arm. -/
def robotArmExpXInit : Fin 4 → ℝ :=
  ![752003 * Real.pi / 3900 + 111 / 650, -584001 * Real.pi / 26 - 111 / 13,
    Real.pi / 2, -25 * Real.pi]

theorem robotArmExpXInit_def :
    robotArmExpXInit =
      ![752003 * Real.pi / 3900 + 111 / 650, -584001 * Real.pi / 26 - 111 / 13,
        Real.pi / 2, -25 * Real.pi] := by rfl

/-- Exciting open-loop input sequence of horizon $T = 6$ driving the four-state robotic arm
trajectory through exact multiples of $\pi / 2$ in $z(t) = x_3(t)$. -/
def robotArmExpInput : ℕ → Fin 1 → ℝ
  | 0 => ![80669748883 * Real.pi / 842400 + 306619 / 15600]
  | 1 => ![-110547325 * Real.pi / 1872]
  | 2 => ![1] | 3 => ![0] | 4 => ![-1] | _ => ![2]

theorem robotArmExpInput_def :
    robotArmExpInput = fun
      | 0 => ![80669748883 * Real.pi / 842400 + 306619 / 15600]
      | 1 => ![-110547325 * Real.pi / 1872]
      | 2 => ![1] | 3 => ![0] | 4 => ![-1] | _ => ![2] := by rfl

/-- Six-step open-loop identification trajectory on the four-state robotic arm driven by
`robotArmGamma`. -/
def robotArmExpTrajectory : ℕ → Fin 4 → ℝ :=
  lureTrajectory robotArmA robotArmB robotArmE robotArmH
    (liftScalarNonlinearity robotArmGamma) robotArmExpXInit robotArmExpInput

theorem robotArmExpTrajectory_def :
    robotArmExpTrajectory =
      lureTrajectory robotArmA robotArmB robotArmE robotArmH
        (liftScalarNonlinearity robotArmGamma) robotArmExpXInit robotArmExpInput := by rfl

/-- Recorded input data matrix $U_-$ of horizon $T = 6$ for the four-state robotic arm. -/
def robotArmUm : Matrix (Fin 1) (Fin 6) ℝ := inputDataMatrix 6 robotArmExpInput

theorem robotArmUm_def : robotArmUm = inputDataMatrix 6 robotArmExpInput := by rfl

/-- Recorded pre-transition state data matrix $X_-$ of horizon $T = 6$. -/
def robotArmXm : Matrix (Fin 4) (Fin 6) ℝ := shiftedStatesMinus 6 robotArmExpTrajectory

theorem robotArmXm_def : robotArmXm = shiftedStatesMinus 6 robotArmExpTrajectory := by rfl

/-- Recorded post-transition state data matrix $X_+$ of horizon $T = 6$. -/
def robotArmXp : Matrix (Fin 4) (Fin 6) ℝ := shiftedStatesPlus 6 robotArmExpTrajectory

theorem robotArmXp_def : robotArmXp = shiftedStatesPlus 6 robotArmExpTrajectory := by rfl

/-- Recorded nonlinearity output data matrix $W_-$ of horizon $T = 6$ generated by
$\gamma(z) = \sin z + z$. -/
def robotArmWm : Matrix (Fin 1) (Fin 6) ℝ :=
  nonlinearityDataMatrix 6 robotArmH (liftScalarNonlinearity robotArmGamma) robotArmExpTrajectory

theorem robotArmWm_def :
    robotArmWm = nonlinearityDataMatrix 6 robotArmH
      (liftScalarNonlinearity robotArmGamma) robotArmExpTrajectory := by rfl

/-- Consistency of the four-state robotic arm `(robotArmA, robotArmB, robotArmE)` with the
recorded horizon-$6$ trajectory data `(robotArmUm, robotArmXm, robotArmXp, robotArmWm)`. -/
theorem robotArm_mem_consistentSystems :
    (robotArmA, robotArmB, robotArmE) ∈
      lureConsistentSystems robotArmUm robotArmXm robotArmXp robotArmWm :=
  mem_lureConsistentSystems_of_lureTrajectory robotArmA robotArmB robotArmE robotArmH
    (liftScalarNonlinearity robotArmGamma) robotArmExpXInit robotArmExpInput 6

private lemma robotArmExpTrajectory_vals :
    robotArmExpTrajectory 0 =
      ![752003 * Real.pi / 3900 + 111 / 650, -584001 * Real.pi / 26 - 111 / 13,
        Real.pi / 2, -25 * Real.pi] ∧
    robotArmExpTrajectory 1 =
      ![-10000 * Real.pi / 39, 752003 * Real.pi / 39, 0, 50 * Real.pi] ∧
    robotArmExpTrajectory 2 =
      ![84001 * Real.pi / 650, -84001 * Real.pi / 13, Real.pi, -50 * Real.pi] ∧
    robotArmExpTrajectory 3 = ![0, 54 / 125 - 2088032961 * Real.pi / 325000, 0, 0] ∧
    robotArmExpTrajectory 4 =
      ![27 / 3125 - 2088032961 * Real.pi / 16250000,
        1053 / 2500 - 6264098883 * Real.pi / 1000000, 0, 0] ∧
    robotArmExpTrajectory 5 =
      ![2133 / 125000 - 164954603919 * Real.pi / 650000000,
        -388868994557757 * Real.pi / 65000000000 - 371601 / 12500000, 0,
        1053 / 312500 - 6264098883 * Real.pi / 125000000] := by
  have h0 : robotArmExpTrajectory 0 =
      ![752003 * Real.pi / 3900 + 111 / 650, -584001 * Real.pi / 26 - 111 / 13,
        Real.pi / 2, -25 * Real.pi] := by
    rw [robotArmExpTrajectory_def, lureTrajectory_zero, robotArmExpXInit_def]
  have h1 : robotArmExpTrajectory 1 =
      ![-10000 * Real.pi / 39, 752003 * Real.pi / 39, 0, 50 * Real.pi] := by
    rw [robotArmExpTrajectory_def, lureTrajectory_succ, ← robotArmExpTrajectory_def,
      show liftScalarNonlinearity robotArmGamma (robotArmH *ᵥ robotArmExpTrajectory 0) =
        ![1 + Real.pi / 2] by ext j; fin_cases j; simp [h0, robotArmH, Real.sin_pi_div_two],
      h0]
    ext i; fin_cases i <;> simp [robotArmA, robotArmB, robotArmE, robotArmExpInput] <;> ring
  have h2 : robotArmExpTrajectory 2 =
      ![84001 * Real.pi / 650, -84001 * Real.pi / 13, Real.pi, -50 * Real.pi] := by
    rw [robotArmExpTrajectory_def, lureTrajectory_succ, ← robotArmExpTrajectory_def,
      show liftScalarNonlinearity robotArmGamma (robotArmH *ᵥ robotArmExpTrajectory 1) =
        ![0] by ext j; fin_cases j; simp [h1, robotArmH], h1]
    ext i; fin_cases i <;> simp [robotArmA, robotArmB, robotArmE, robotArmExpInput] <;> ring
  have h3 : robotArmExpTrajectory 3 =
      ![0, 54 / 125 - 2088032961 * Real.pi / 325000, 0, 0] := by
    rw [robotArmExpTrajectory_def, lureTrajectory_succ, ← robotArmExpTrajectory_def,
      show liftScalarNonlinearity robotArmGamma (robotArmH *ᵥ robotArmExpTrajectory 2) =
        ![Real.pi] by ext j; fin_cases j; simp [h2, robotArmH, Real.sin_pi], h2]
    ext i; fin_cases i <;> simp [robotArmA, robotArmB, robotArmE, robotArmExpInput] <;> ring
  have h4 : robotArmExpTrajectory 4 =
      ![27 / 3125 - 2088032961 * Real.pi / 16250000,
        1053 / 2500 - 6264098883 * Real.pi / 1000000, 0, 0] := by
    rw [robotArmExpTrajectory_def, lureTrajectory_succ, ← robotArmExpTrajectory_def,
      show liftScalarNonlinearity robotArmGamma (robotArmH *ᵥ robotArmExpTrajectory 3) =
        ![0] by ext j; fin_cases j; simp [h3, robotArmH], h3]
    ext i; fin_cases i <;> simp [robotArmA, robotArmB, robotArmE, robotArmExpInput] <;> ring
  have h5 : robotArmExpTrajectory 5 =
      ![2133 / 125000 - 164954603919 * Real.pi / 650000000,
        -388868994557757 * Real.pi / 65000000000 - 371601 / 12500000, 0,
        1053 / 312500 - 6264098883 * Real.pi / 125000000] := by
    rw [robotArmExpTrajectory_def, lureTrajectory_succ, ← robotArmExpTrajectory_def,
      show liftScalarNonlinearity robotArmGamma (robotArmH *ᵥ robotArmExpTrajectory 4) =
        ![0] by ext j; fin_cases j; simp [h4, robotArmH], h4]
    ext i; fin_cases i <;> simp [robotArmA, robotArmB, robotArmE, robotArmExpInput] <;> ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private lemma posDef_mul_transpose_self_of_ker_trivial {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Matrix ι κ ℝ} (hker : ∀ v : ι → ℝ, Vᵀ *ᵥ v = 0 → v = 0) :
    (V * Vᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (by simp [IsSymm, transpose_mul])) fun v hv ↦ ?_
  rcases Function.ne_iff.mp (fun h0 ↦ hv (hker v h0)) with ⟨t₀, ht₀⟩
  have hq : star v ⬝ᵥ (V * Vᵀ) *ᵥ v = ∑ t : κ, ((Vᵀ *ᵥ v) t) ^ 2 := by
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose Vᵀ v,
      transpose_transpose, dotProduct]
    exact Finset.sum_congr rfl fun t ht_mem ↦ (sq _).symm
  rw [hq]
  exact Finset.sum_pos' (fun t ht_mem ↦ sq_nonneg _)
    ⟨t₀, Finset.mem_univ t₀, sq_pos_of_ne_zero ht₀⟩

/-- Full row rank (positive definiteness of $V_W V_W^\top$) of the stacked regressor matrix
$[-X_-;\ -U_-;\ -W_-]$ generated by the horizon-$6$ trajectory of the four-state robotic arm. -/
theorem robotArm_data_posDef :
    (fromRows (fromRows (-robotArmXm) (-robotArmUm)) (-robotArmWm) *
      (fromRows (fromRows (-robotArmXm) (-robotArmUm)) (-robotArmWm))ᵀ).PosDef := by
  refine posDef_mul_transpose_self_of_ker_trivial fun v hv ↦ ?_
  rcases robotArmExpTrajectory_vals with ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three; have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hfac1 : 696010987 * Real.pi - 46800 ≠ 0 := by linarith
  have hfac2 : 3077686111338391 * Real.pi - 517644592400 ≠ 0 := by linarith
  let v0 := v (Sum.inl (Sum.inl 0)); let v1 := v (Sum.inl (Sum.inl 1))
  let v2 := v (Sum.inl (Sum.inl 2)); let v3 := v (Sum.inl (Sum.inl 3))
  let vu := v (Sum.inl (Sum.inr 0)); let vw := v (Sum.inr 0)
  have hcol (t : ℕ) (ht : t < 6) {x : Fin 4 → ℝ} (hx : robotArmExpTrajectory t = x)
      {s : ℝ} (hs : Real.sin (x 2) = s) :
      x 0 * v0 + x 1 * v1 + x 2 * v2 + x 3 * v3 + robotArmExpInput t 0 * vu +
        (s + x 2) * vw = 0 := by
    have hc := congrFun hv ⟨t, ht⟩
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_one,
      transpose_apply, fromRows_apply_inl, fromRows_apply_inr, Matrix.neg_apply,
      robotArmXm, robotArmUm, robotArmWm, shiftedStatesMinus_apply, inputDataMatrix_apply,
      nonlinearityDataMatrix_apply, liftScalarNonlinearity_apply, Pi.zero_apply] at hc
    simp only [robotArmH, Matrix.of_apply, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero,
      Fin.isValue, robotArmGamma_apply] at hc
    rw [hx] at hc; rw [← hs]
    dsimp only [v0, v1, v2, v3, vu, vw] at hc ⊢; linarith
  have ht0 := hcol 0 (by decide) hx0 Real.sin_pi_div_two
  have ht1 := hcol 1 (by decide) hx1 Real.sin_zero
  have ht2 := hcol 2 (by decide) hx2 Real.sin_pi
  have ht3 := hcol 3 (by decide) hx3 Real.sin_zero
  have ht4 := hcol 4 (by decide) hx4 Real.sin_zero
  have ht5 := hcol 5 (by decide) hx5 Real.sin_zero
  simp only [robotArmExpInput, Matrix.cons_val, Fin.isValue, zero_mul, add_zero,
    zero_add] at ht0 ht1 ht2 ht3 ht4 ht5
  have hv1 : v1 = 0 := (mul_eq_zero.mp ht3).resolve_left (by linarith)
  have hvu_eq : vu = -(3 * (696010987 * Real.pi - 46800) / 16250000) * v0 := by
    rw [hv1] at ht4; linarith
  have hv3_eq : v3 = -(265 / 26) * v0 := by
    rw [hv1, hvu_eq] at ht5
    have hmul : (696010987 * Real.pi - 46800) * (265 * v0 + 26 * v3) = 0 := by
      have h := congrArg (-(3250000000 / 9) * ·) ht5
      simp only [mul_zero] at h; rw [← h]; ring
    linarith [(mul_eq_zero.mp hmul).resolve_left hfac1]
  have hv0 : v0 = 0 := by
    rw [hv1, hvu_eq, hv3_eq] at ht1
    have hmul : Real.pi * (3077686111338391 * Real.pi - 517644592400) * v0 = 0 := by
      have h := congrArg (405600000 * ·) ht1
      simp only [mul_zero] at h; rw [← h]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hpi_ne hfac2)
  have hv3 : v3 = 0 := by rw [hv3_eq, hv0, mul_zero]
  have hvu : vu = 0 := by rw [hvu_eq, hv0, mul_zero]
  have hvw_eq : vw = -v2 := by
    rw [hv0, hv1, hv3, hvu] at ht2
    have hmul : Real.pi * (v2 + vw) = 0 := by rw [← ht2]; ring
    linarith [(mul_eq_zero.mp hmul).resolve_left hpi_ne]
  have hv2 : v2 = 0 := by rw [hv0, hv1, hv3, hvu, hvw_eq] at ht0; linarith
  have hvw : vw = 0 := by rw [hvw_eq, hv2, neg_zero]
  ext ((i | j) | k)
  · fin_cases i; exacts [hv0, hv1, hv2, hv3]
  · fin_cases j; exact hvu
  · fin_cases k; exact hvw

private lemma posDef_fin4_of_schur_fin2 {M : Matrix (Fin 4) (Fin 4) ℝ} (hMs : M.IsSymm)
    (h11 : 0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (h22 :
      let M₁₁ := M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inl)
      let M₁₂ := M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inr)
      let M₂₂ := M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inr) (fin2SumFin2EquivFin4 ∘ Sum.inr)
      let d := M₁₁ 0 0 * M₁₁ 1 1 - M₁₁ 0 1 * M₁₁ 1 0
      let S := M₂₂ -
        M₁₂ᵀ * (d⁻¹ • Matrix.of ![![M₁₁ 1 1, -M₁₁ 0 1], ![-M₁₁ 1 0, M₁₁ 0 0]]) * M₁₂
      S 1 0 = S 0 1 ∧ 0 < S 0 0 ∧ 0 < S 0 0 * S 1 1 - S 0 1 ^ 2) : M.PosDef := by
  have hsym : M 1 0 = M 0 1 := congrFun (congrFun hMs 0) 1
  refine posDef_fin4_of_blocks hMs (posDef_fin2_of_symm_trace_det hsym h11.1 h11.2) ?_
  have hdet :
      let M₁₁ := M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl) (fin2SumFin2EquivFin4 ∘ Sum.inl)
      M₁₁ 0 0 * M₁₁ 1 1 - M₁₁ 0 1 * M₁₁ 1 0 ≠ 0 := by
    dsimp [fin2SumFin2EquivFin4]; rw [hsym, ← sq]; exact h11.2.ne'
  rw [show (M.submatrix (fin2SumFin2EquivFin4 ∘ Sum.inl)
      (fin2SumFin2EquivFin4 ∘ Sum.inl))⁻¹ = _ from inv_fin2_eq hdet]
  exact posDef_fin2_of_symm_trace_det h22.1 h22.2.1 h22.2.2

private def robotArmNInt : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![210, -148, 23, -287], ![-148, 10955, 336, -3394],
    ![23, 336, 155, -99], ![-287, -3394, -99, 2857]]

private def robotArmEInt : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![0], ![-666]]

/-- Positive-definite two-decimal rational LMI Lyapunov inverse variable $N \in \mathbb{R}^{4
\times 4}$ for the four-state flexible link robotic arm Lur'e SDP. -/
def robotArmCertN : Matrix (Fin 4) (Fin 4) ℝ := (1 / 100 : ℝ) • robotArmNInt

theorem robotArmCertN_def :
    robotArmCertN = (1 / 100 : ℝ) •
      Matrix.of ![![210, -148, 23, -287], ![-148, 10955, 336, -3394],
        ![23, 336, 155, -99], ![-287, -3394, -99, 2857]] := by rfl

/-- Two-decimal rational LMI feedback variable $L \in \mathbb{R}^{1 \times 4}$ for the
four-state flexible link robotic arm Lur'e SDP. -/
def robotArmCertL : Matrix (Fin 1) (Fin 4) ℝ :=
  (1 / 100 : ℝ) • Matrix.of ![![-77, -1255, -153, 167]]

theorem robotArmCertL_def :
    robotArmCertL = (1 / 100 : ℝ) • Matrix.of ![![-77, -1255, -153, 167]] := by rfl

private lemma robotArmCertN_isSymm : robotArmCertN.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [robotArmCertN, robotArmNInt]

private lemma robotArmCertN_posDef : robotArmCertN.PosDef := by
  refine posDef_fin4_of_schur_fin2 robotArmCertN_isSymm
    (by norm_num [robotArmCertN, robotArmNInt]) ?_
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [robotArmCertN, robotArmNInt, fin2SumFin2EquivFin4, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Nonvanishing of the certified state-feedback gain $K = L N^{-1}$ on the four-state robotic
arm. -/
theorem robotArmCertK_ne_zero : robotArmCertL * robotArmCertN⁻¹ ≠ 0 := by
  intro hK
  let instInvN : Invertible robotArmCertN := robotArmCertN_posDef.isUnit.invertible
  have hL : robotArmCertL = 0 := by
    rw [← Matrix.mul_one robotArmCertL, ← Matrix.inv_mul_of_invertible robotArmCertN,
      ← Matrix.mul_assoc, hK, Matrix.zero_mul]
  have h00 := congrFun (congrFun hL 0) 0; norm_num [robotArmCertL] at h00

private lemma robotArm_initialEllipsoid_posDef :
    (initialEllipsoidLMIBlock robotArmX0 robotArmCertN).PosDef := by
  rw [initialEllipsoidLMIBlock_def, Matrix.fromBlocks_one_replicateRow_posDef_iff]
  refine ⟨robotArmCertN_posDef, ?_⟩
  let v : Fin 4 → ℝ :=
    ![3256937630 / 4118208783, 87569980 / 1372736261,
      -50696690 / 316785291, 616427020 / 4118208783]
  have hv : robotArmCertN *ᵥ v = robotArmX0 := by
    ext i; fin_cases i <;>
      norm_num [robotArmCertN, robotArmNInt, v, robotArmX0, mulVec, dotProduct, Fin.sum_univ_four]
  let instInvN : Invertible robotArmCertN := robotArmCertN_posDef.isUnit.invertible
  rw [show robotArmCertN⁻¹ *ᵥ robotArmX0 = v by
    rw [← hv, mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]]
  norm_num [robotArmX0, v, dotProduct, Fin.sum_univ_four]

private lemma robotArm_constraintLMI_posDef :
    ∀ i : Fin 4 ⊕ Fin 2,
      (constraintLMIBlock robotArmStateCoeff robotArmInputCoeff robotArmCertN
        robotArmCertL i).PosDef := by
  rintro (k | j)
  · have hmul_c :
        vecMul (robotArmStateCoeff k) robotArmCertN = robotArmCertN *ᵥ robotArmStateCoeff k := by
      rw [← vecMul_transpose, robotArmCertN_isSymm.eq]
    rw [constraintLMIBlock_def, coupledConstraintInputCoeff_inl, coupledConstraintStateCoeff_inl,
      zero_vecMul, zero_add, hmul_c, Matrix.fromBlocks_one_replicateRow_mulVec_posDef_iff]
    refine ⟨robotArmCertN_posDef, ?_⟩
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    fin_cases k <;>
      · simp [robotArmStateCoeff, robotArmCertN, robotArmNInt, dotProduct, mulVec,
          Fin.sum_univ_four]
        field_simp; nlinarith
  · rw [constraintLMIBlock_def, coupledConstraintInputCoeff_inr, coupledConstraintStateCoeff_inr,
      zero_vecMul, add_zero, Matrix.fromBlocks_one_replicateRow_posDef_iff]
    refine ⟨robotArmCertN_posDef, ?_⟩
    let uSol : Fin 4 → ℝ :=
      ![-80434759010 / 201792230367, -12715900789 / 134528153578,
        -9782350187 / 31044958518, -27044703487 / 201792230367]
    let w0 : Fin 4 → ℝ := vecMul (robotArmInputCoeff 0) robotArmCertL
    have hu0 : robotArmCertN *ᵥ uSol = w0 := by
      ext i; fin_cases i <;>
        norm_num [robotArmCertN, robotArmNInt, uSol, w0, robotArmInputCoeff, robotArmCertL,
          mulVec, vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_one]
    have hw1 : vecMul (robotArmInputCoeff 1) robotArmCertL = -w0 := by
      ext i; fin_cases i <;>
        norm_num [w0, robotArmInputCoeff, robotArmCertL, vecMul, dotProduct, Fin.sum_univ_one]
    let instInvN : Invertible robotArmCertN := robotArmCertN_posDef.isUnit.invertible
    have hpos0 : w0 ⬝ᵥ robotArmCertN⁻¹ *ᵥ w0 < 1 := by
      rw [show robotArmCertN⁻¹ *ᵥ w0 = uSol by
        rw [← hu0, mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]]
      norm_num [w0, uSol, robotArmInputCoeff, robotArmCertL, vecMul, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_one]
    fin_cases j
    · exact hpos0
    · change vecMul (robotArmInputCoeff 1) robotArmCertL ⬝ᵥ
          robotArmCertN⁻¹ *ᵥ vecMul (robotArmInputCoeff 1) robotArmCertL < 1
      rwa [hw1, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

private def robotArmM0₁₁Int : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
  ![![377390147, -266485568, 41219555, -515528293],
    ![-266485568, 19570370489, 598376204, -6060318342],
    ![41219555, 598376204, 278397673, -176301803],
    ![-515528293, -6060318342, -176301803, 5121717725]]

private def robotArmM0₁₂Int : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![-23], ![-336], ![-155], ![99]]

private def robotArmSc65Int : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
  ![![377337247, -267258368, 40863055, -515300593],
    ![-267258368, 19559080889, 593168204, -6056991942],
    ![40863055, 593168204, 275995173, -174767303],
    ![-515300593, -6056991942, -174767303, 5120737625]]

private lemma robotArmM0₁₁_eq :
    (180 : ℝ) • robotArmCertN -
        (robotArmCertNᵀ * robotArmQ * robotArmCertN +
          robotArmCertLᵀ * robotArmR * robotArmCertL) =
      (1000000 : ℝ)⁻¹ • robotArmM0₁₁Int := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [robotArmM0₁₁Int, robotArmCertN, robotArmNInt, robotArmQ, robotArmCertL, robotArmR,
      Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_one]

private lemma robotArm_N_mul_Ht_eq :
    robotArmCertN * robotArmHᵀ = (100 : ℝ)⁻¹ • (-robotArmM0₁₂Int) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [robotArmCertN, robotArmNInt, robotArmH, robotArmM0₁₂Int, Matrix.mul_apply, vecMul,
      dotProduct, Fin.sum_univ_four]

private lemma robotArmSc65_int_eq :
    robotArmM0₁₁Int - (100 : ℝ) • (robotArmM0₁₂Int * robotArmM0₁₂Intᵀ) = robotArmSc65Int := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
      Fin.sum_univ_one] <;>
    norm_num [robotArmSc65Int, robotArmM0₁₁Int, robotArmM0₁₂Int]

private lemma robotArmSc65Int_posDef : robotArmSc65Int.PosDef := by
  refine posDef_fin4_of_schur_fin2
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [robotArmSc65Int])
    (by norm_num [robotArmSc65Int]) ⟨?_, ?_, ?_⟩ <;>
    norm_num [robotArmSc65Int, fin2SumFin2EquivFin4, Matrix.mul_apply, Fin.sum_univ_two]

private lemma robotArm_c65_posDef :
    (fromBlocks
      (robotArmCertN - (180 : ℝ)⁻¹ • (robotArmCertNᵀ * robotArmQ * robotArmCertN +
        robotArmCertLᵀ * robotArmR * robotArmCertL))
      (-(2⁻¹ * (2 : ℝ)) • (robotArmCertN * robotArmHᵀ))
      (-(2⁻¹ * (2 : ℝ)) • (robotArmH * robotArmCertN))
      ((180 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
  have htr : (-(2⁻¹ * (2 : ℝ)) • (robotArmCertN * robotArmHᵀ))ᵀ =
      -(2⁻¹ * (2 : ℝ)) • (robotArmH * robotArmCertN) := by
    rw [transpose_smul, transpose_mul, transpose_transpose, robotArmCertN_isSymm.eq]
  rw [← htr, Matrix.posDef_fromBlocks_transpose_iff_of_posDef₂₂]
  refine ⟨Matrix.PosDef.one.smul (by norm_num), ?_⟩
  rw [show ((180 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (180 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num,
    show robotArmCertN - (180 : ℝ)⁻¹ • (robotArmCertNᵀ * robotArmQ * robotArmCertN +
          robotArmCertLᵀ * robotArmR * robotArmCertL) = (180000000 : ℝ)⁻¹ • robotArmM0₁₁Int by
      rw [show robotArmCertNᵀ * robotArmQ * robotArmCertN +
            robotArmCertLᵀ * robotArmR * robotArmCertL =
          (180 : ℝ) • robotArmCertN - (1000000 : ℝ)⁻¹ • robotArmM0₁₁Int by
        rw [← robotArmM0₁₁_eq]; abel, smul_sub, smul_smul, smul_smul]; norm_num,
    robotArm_N_mul_Ht_eq,
    show (-(2⁻¹ * (2 : ℝ)) • ((100 : ℝ)⁻¹ • (-robotArmM0₁₂Int))) *
          ((180 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (-(2⁻¹ * (2 : ℝ)) • ((100 : ℝ)⁻¹ • (-robotArmM0₁₂Int)))ᵀ =
        (180000000 : ℝ)⁻¹ • ((100 : ℝ) • (robotArmM0₁₂Int * robotArmM0₁₂Intᵀ)) by
      simp only [Matrix.mul_smul, smul_mul, Matrix.mul_one, transpose_smul, transpose_neg,
        Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_neg, smul_smul]
      apply congrArg₂ (· • ·) _ rfl; norm_num,
    ← smul_sub, robotArmSc65_int_eq]
  exact robotArmSc65Int_posDef.smul (by norm_num)

private def robotArmW1Int : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![207040, 71100, 29720, -354880], ![-359328, 10609413, 389808, -3054270],
      ![17260, 268120, 153020, -41860], ![-212782, -3563944, -141800, 2778136]]

private def robotArmColTopInt : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
  ![![2887504822660442135785022878510000, -3785931807183096743488285824059100,
      2216707881816911831537638470000, 1118284320121321081377494287474410],
    ![58086060547835789419343352030000, 2596006423585908334221926385050700,
      897994056900623430511643210000, -6409174808340172266417757013870],
    ![6349312810892749028563475845000, 2098881816735115921460984984176050,
      2911650034513772396505714353265000, -1184166450587054488302332348972655],
    ![-129349534995780715787922515000, -333781141116342031859880005635350,
      58238501442695075562960046045000, 2886479855240096305205803055551085]]

private def robotArmColBotInt : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of
  ![![869264763549159527582452355727700, 11435527413241148041789174845288633,
      4458928539912083074224299580009900, -39017258095024066335687820748731992]]

private def robotArmSlInt : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
  ![![795563116720336294462012553547619375, -3704687251940051690556979399746229000,
      -37496221458644400449237813540016250, 490308353063456665489232706024244150],
    ![-3704687251940051690556979399746229000, 378132454404346529523026841760895975565,
      1262505650092653089110080264855537000, -16626955634083426317059097769246785409],
    ![-37496221458644400449237813540016250, 1262505650092653089110080264855537000,
      909760193457760314510943059408575625, -431178916770245053605400734250071450],
    ![490308353063456665489232706024244150, -16626955634083426317059097769246785409,
      -431178916770245053605400734250071450, 1451718983301199331967378366773245052]]

private lemma robotArmW1_eq :
    robotArmA * robotArmCertN + robotArmB * robotArmCertL =
      (100000 : ℝ)⁻¹ • robotArmW1Int := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_one] <;>
    norm_num [robotArmW1Int, robotArmA, robotArmCertN, robotArmNInt, robotArmB, robotArmCertL]

private lemma robotArmColTop_mul_eq :
    robotArmM0₁₁Int * robotArmColTopInt + (10000 : ℝ) • (robotArmM0₁₂Int * robotArmColBotInt) =
      (5189167508438185796781849940747945000 : ℝ) • robotArmW1Intᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
      Fin.sum_univ_four, Fin.sum_univ_one] <;>
    norm_num [robotArmM0₁₁Int, robotArmColTopInt, robotArmM0₁₂Int, robotArmColBotInt,
      robotArmW1Int]

private lemma robotArmColBot_mul_eq :
    (100 : ℝ) • (robotArmM0₁₂Intᵀ * robotArmColTopInt) + (10000 : ℝ) • robotArmColBotInt =
      (518916750843818579678184994074794500 : ℝ) • robotArmEIntᵀ := by
  ext i j; fin_cases i; fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
      Fin.sum_univ_four] <;>
    norm_num [robotArmM0₁₂Int, robotArmColTopInt, robotArmColBotInt, robotArmEInt]

private lemma robotArmSl_int_eq :
    (25945837542190928983909249703739725000 : ℝ) • robotArmNInt -
      (12972918771095464491954624851869862500 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      ((9 : ℝ) • (robotArmW1Int * robotArmColTopInt) +
        (90 : ℝ) • (robotArmEInt * robotArmColBotInt)) =
      (20 : ℝ) • robotArmSlInt := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_four, Fin.sum_univ_one] <;>
    norm_num [robotArmNInt, robotArmW1Int, robotArmColTopInt, robotArmEInt, robotArmColBotInt,
      robotArmSlInt]

private lemma robotArmSlInt_posDef : robotArmSlInt.PosDef := by
  refine posDef_fin4_of_schur_fin2
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [robotArmSlInt])
    (by norm_num [robotArmSlInt]) ⟨?_, ?_, ?_⟩ <;>
    norm_num [robotArmSlInt, fin2SumFin2EquivFin4, Matrix.mul_apply, Fin.sum_univ_two]

private lemma robotArm_slater_posDef :
    ((robotArmCertN - (1 / 200 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) +
      (fromRows (fromRows robotArmAᵀ robotArmBᵀ) robotArmEᵀ)ᵀ *
        lureTheta₂₂ robotArmQ robotArmR robotArmH 2 robotArmCertN robotArmCertL 180 *
        fromRows (fromRows robotArmAᵀ robotArmBᵀ) robotArmEᵀ).PosDef := by
  let M₀ := lureThetaKernel robotArmQ robotArmR robotArmH 2 robotArmCertN robotArmCertL 180
  have hM₀ : M₀.PosDef :=
    (posDef_lureThetaKernel_and_scaling (by norm_num) robotArm_c65_posDef).1
  let instInvM₀ : Invertible M₀ := hM₀.isUnit.invertible
  let Z₀ := fromRows (fromRows robotArmAᵀ robotArmBᵀ) robotArmEᵀ
  let W₁ := (100000 : ℝ)⁻¹ • robotArmW1Int
  let W := fromCols W₁ robotArmE
  have hWt : robotArmCertN * robotArmAᵀ + robotArmCertLᵀ * robotArmBᵀ = W₁ᵀ := by
    dsimp only [W₁]
    rw [← robotArmW1_eq, transpose_add, transpose_mul, transpose_mul, robotArmCertN_isSymm.eq]
  have hJZ : (lureGainLift robotArmCertN robotArmCertL)ᵀ * Z₀ = Wᵀ := by
    rw [lureGainLift_def]
    simp only [Z₀, W, fromBlocks_transpose, transpose_fromRows, transpose_zero, transpose_one,
      fromBlocks_mul_fromRows, fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, add_zero,
      zero_add, transpose_fromCols, robotArmCertN_isSymm.eq, hWt]
  have hZΘZ :
      Z₀ᵀ * lureTheta₂₂ robotArmQ robotArmR robotArmH 2 robotArmCertN robotArmCertL 180 * Z₀ =
        -((180 : ℝ) • (W * (M₀⁻¹ * Wᵀ))) := by
    have h1 : Z₀ᵀ * lureGainLift robotArmCertN robotArmCertL = W := by
      simpa only [transpose_mul, transpose_transpose] using congrArg transpose hJZ
    rw [lureTheta₂₂_def]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, smul_mul, neg_inj]
    congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Z₀ᵀ, h1, hJZ]
  let dCol : ℝ := 518916750843818579678184994074794500
  let dSl : ℝ := 129729187710954644919546248518698625000
  let colMat := fromRows (dCol⁻¹ • robotArmColTopInt) (dCol⁻¹ • robotArmColBotInt)
  have hM₀_eq :
      M₀ = fromBlocks ((1000000 : ℝ)⁻¹ • robotArmM0₁₁Int) ((100 : ℝ)⁻¹ • robotArmM0₁₂Int)
          ((100 : ℝ)⁻¹ • robotArmM0₁₂Int)ᵀ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [M₀]; rw [lureThetaKernel_def, robotArmM0₁₁_eq]
    have h12 : -(2⁻¹ * (2 : ℝ)) • (robotArmCertN * robotArmHᵀ) =
        (100 : ℝ)⁻¹ • robotArmM0₁₂Int := by
      rw [robotArm_N_mul_Ht_eq]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [robotArmM0₁₂Int]
    rw [h12, show -(2⁻¹ * (2 : ℝ)) • (robotArmH * robotArmCertN) =
        ((100 : ℝ)⁻¹ • robotArmM0₁₂Int)ᵀ by
      rw [← h12, transpose_smul, transpose_mul, transpose_transpose, robotArmCertN_isSymm.eq]]
  have hM₀_col : M₀ * colMat = Wᵀ := by
    rw [hM₀_eq]; simp only [colMat, W, fromBlocks_mul_fromRows, transpose_fromCols]
    refine congrArg₂ fromRows ?_ ?_
    · simp only [Matrix.mul_smul, smul_mul, smul_smul]
      rw [show dCol⁻¹ * (1000000 : ℝ)⁻¹ = (1000000 * dCol)⁻¹ by norm_num [dCol],
        show dCol⁻¹ * (100 : ℝ)⁻¹ = (1000000 * dCol)⁻¹ * 10000 by norm_num [dCol],
        ← smul_smul (1000000 * dCol)⁻¹ 10000, ← smul_add, robotArmColTop_mul_eq, smul_smul,
        transpose_smul]
      apply congrArg₂ (· • ·) _ rfl; norm_num [dCol]
    · simp only [transpose_smul, Matrix.one_mul, Matrix.mul_smul, smul_mul, smul_smul]
      rw [show dCol⁻¹ * (100 : ℝ)⁻¹ = (10000 * dCol)⁻¹ * 100 by norm_num [dCol],
        show dCol⁻¹ = (10000 * dCol)⁻¹ * 10000 by norm_num [dCol],
        ← smul_smul (10000 * dCol)⁻¹ 100, ← smul_smul (10000 * dCol)⁻¹ 10000, ← smul_add,
        robotArmColBot_mul_eq, smul_smul,
        show robotArmEᵀ = (10000 : ℝ)⁻¹ • robotArmEIntᵀ by
          ext i j; fin_cases i; fin_cases j <;>
            simp only [Matrix.smul_apply, transpose_apply] <;>
            norm_num [robotArmE, robotArmEInt]]
      apply congrArg₂ (· • ·) _ rfl; norm_num [dCol]
  have hSl_eq :
      (robotArmCertN - (1 / 200 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) +
          Z₀ᵀ * lureTheta₂₂ robotArmQ robotArmR robotArmH 2 robotArmCertN robotArmCertL 180 * Z₀ =
        dSl⁻¹ • robotArmSlInt := by
    rw [hZΘZ, show M₀⁻¹ * Wᵀ = colMat by
      rw [← hM₀_col, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul],
      ← sub_eq_add_neg, show W * colMat =
        W₁ * (dCol⁻¹ • robotArmColTopInt) + robotArmE * (dCol⁻¹ • robotArmColBotInt) by
          simp only [W, colMat, fromCols_mul_fromRows],
      show robotArmE = (10000 : ℝ)⁻¹ • robotArmEInt by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [robotArmE, robotArmEInt],
      show robotArmCertN = (100 : ℝ)⁻¹ • robotArmNInt by rw [robotArmCertN]; norm_num]
    dsimp only [W₁]; simp only [Matrix.mul_smul, smul_mul, smul_smul, smul_add]
    have hsc := congrArg ((20 * dSl)⁻¹ • ·) robotArmSl_int_eq
    simp only [smul_sub, smul_add, smul_smul] at hsc
    rw [show (20 * dSl)⁻¹ * 25945837542190928983909249703739725000 = (100 : ℝ)⁻¹ by
        norm_num [dSl],
      show (20 * dSl)⁻¹ * 12972918771095464491954624851869862500 = 1 / 200 by norm_num [dSl],
      show (20 * dSl)⁻¹ * 9 = (180 : ℝ) * (dCol⁻¹ * 100000⁻¹) by norm_num [dCol, dSl],
      show (20 * dSl)⁻¹ * 90 = (180 : ℝ) * (dCol⁻¹ * 10000⁻¹) by norm_num [dCol, dSl],
      show (20 * dSl)⁻¹ * 20 = dSl⁻¹ by norm_num [dSl]] at hsc
    exact hsc
  rw [hSl_eq]; exact robotArmSlInt_posDef.smul (by norm_num [dSl])

/-- Joint strict feasibility (`IsLureSdpFeasible`) of `(robotArmCertN, robotArmCertL, 180,
1 / 200, ε)` for some multiplier $\varepsilon > 0$ on the horizon-$6$ single-trajectory data of
the four-state flexible link robotic arm driven by $\gamma(z) = \sin z + z$ at $\beta = 2$. -/
theorem exists_eps_robotArm_isLureSdpFeasible :
    ∃ ε : ℝ, 0 < ε ∧
      IsLureSdpFeasible robotArmQ robotArmR robotArmH 2 robotArmStateCoeff robotArmInputCoeff
        robotArmX0 robotArmUm robotArmXm robotArmXp robotArmWm robotArmCertN robotArmCertL 180
        (1 / 200) ε := by
  have hα : (0 : ℝ) < 180 := by norm_num
  have hη : (0 : ℝ) < 1 / 200 := by norm_num
  obtain ⟨ε, hε, hStab⟩ :=
    exists_eps_lureStabLMIBlock_posDef robotArmCertN_isSymm hα robotArmQ_posDef.posSemidef
      robotArmR_posDef.posSemidef robotArm_mem_consistentSystems robotArm_data_posDef
      robotArm_c65_posDef robotArm_slater_posDef
  refine ⟨ε, hε, isLureSdpFeasible_iff.mpr
    ⟨robotArmCertN_isSymm, robotArmCertN_posDef, hα, hη, hε,
      robotArm_initialEllipsoid_posDef, hStab,
      (lureStab2LMIBlock_posDef_iff hα robotArmQ_posDef.posSemidef
        robotArmR_posDef.posSemidef).mpr robotArm_c65_posDef,
      robotArm_constraintLMI_posDef⟩⟩

/-- End-to-end instantiation of `theorem3_lure_scalar` directly on the four-state flexible link
robotic arm driven by $\gamma(z) = \sin z + z$ ($\beta = 2$), certifying
`IsInformativeForLureMPC`, Schur stability of $A + B K$, global nonlinear convergence
$x(k) \to 0$ from $x_0 = [1.1, 0.2, 0, 0]^\top$, all-time joint-angle and torque bounds
$x_1(k), x_3(k) \in [-\pi / 2, \pi / 2]$ and $u(k) \in [-2, 2]$, summable stage cost, and
strict infinite-horizon cost bound $J < 180$. -/
theorem robotArm_closedLoop_guarantees :
    let K : Matrix (Fin 1) (Fin 4) ℝ := robotArmCertL * robotArmCertN⁻¹
    let γ := liftScalarNonlinearity robotArmGamma
    let x : ℕ → Fin 4 → ℝ :=
      lureClosedLoopTrajectory robotArmA robotArmB robotArmE robotArmH γ K robotArmX0
    K ≠ 0 ∧
      IsInformativeForLureMPC robotArmQ robotArmR robotArmH 2 γ robotArmStateCoeff
        robotArmInputCoeff robotArmX0 robotArmUm robotArmXm robotArmXp robotArmWm 180 ∧
      (robotArmA + robotArmB * K).IsSchurStable ∧
      Tendsto x atTop (𝓝 0) ∧
      (∀ k : ℕ,
        (x k 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
          x k 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
          (K *ᵥ x k) 0 ∈ Set.Icc (-2) 2) ∧
      Summable (fun k : ℕ ↦ stageCost robotArmQ robotArmR (x k) (K *ᵥ x k)) ∧
      infiniteHorizonCost robotArmQ robotArmR x (fun k ↦ K *ᵥ x k) < 180 := by
  obtain ⟨ε, hε, hFeas⟩ := exists_eps_robotArm_isLureSdpFeasible
  obtain ⟨hInf, hPlant⟩ :=
    theorem3_lure_scalar robotArmQ_posDef robotArmR_posDef
      (robotArmGamma_isScalarSectorBounded (le_refl 2)) hFeas
  rcases hPlant robotArmA robotArmB robotArmE robotArm_mem_consistentSystems with
    ⟨hSchur, hTendsto, hLyapLe, hLyapLt, hConstr, hSum, hCostLe, hCost⟩
  refine ⟨robotArmCertK_ne_zero, hInf, hSchur, hTendsto, fun k ↦ ?_, hSum, hCost⟩
  exact ⟨mem_robotArm_stateConstraintSet_iff.mp (hConstr k).1,
    mem_robotArm_inputConstraintSet_iff.mp (hConstr k).2⟩

end EndToEndLureMPC

end

end Papers.arxiv_2303_04777
