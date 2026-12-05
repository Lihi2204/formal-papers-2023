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

public import Papers.arxiv_2303_04777.PolytopicMPC

/-!
# Linear Time-Varying Angular Positioning System Example

This module formalizes the linear parameter-varying (LPV) angular positioning system benchmark
from Subsection 6.1 of *LMI-based Data-Driven Robust Model Predictive Control*
(`arXiv:2303.04777v1`), together with polytope membership over $\delta \in [0.1, 10]$, Schur
stability certificates for the reported gain $K = [-0.6489,\ -0.3809]$, and an end-to-end
verified polytopic and nominal SDP synthesis instantiating `theorem2_varying` and
`theorem1_nominal` on concrete open-loop vertex trajectories. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04777.angularKappa`, `Papers.arxiv_2303_04777.angularA`,
  `Papers.arxiv_2303_04777.angularB`, `Papers.arxiv_2303_04777.angularA1`,
  `Papers.arxiv_2303_04777.angularA2`, `Papers.arxiv_2303_04777.angularA3`,
  `Papers.arxiv_2303_04777.angularVertex`: discrete-time Euler-discretized angular positioning
  plant matrices, polytopic vertices, and interior test matrix $A_3 = 0.85 A_1 + 0.15 A_2$.
- `Papers.arxiv_2303_04777.angularX0`, `Papers.arxiv_2303_04777.angularQ`,
  `Papers.arxiv_2303_04777.angularR`, `Papers.arxiv_2303_04777.angularStateCoeff`,
  `Papers.arxiv_2303_04777.angularInputCoeff`,
  `Papers.arxiv_2303_04777.mem_angular_inputConstraintSet_iff`: initial state
  $x_0 = [0.95, 0]^\top$, quadratic cost weights $Q = I_2$ and $R = 0.01 I_1$, and symmetric
  input saturation $u \in [-1, 1]$.
- `Papers.arxiv_2303_04777.angular_mem_polytopicPlantHull`,
  `Papers.arxiv_2303_04777.angularA3_mem_polytopicPlantHull`: convex-combination membership of
  $(A(\delta), B)$ in `polytopicPlantHull angularVertex` for all $\delta \in [0.1, 10]$.
- `Papers.arxiv_2303_04777.angularReportedK`,
  `Papers.arxiv_2303_04777.angularReportedK_schurStable_vertex1`,
  `Papers.arxiv_2303_04777.angularReportedK_schurStable_vertex2`,
  `Papers.arxiv_2303_04777.angularReportedK_schurStable_A3`: reported feedback gain and common
  Stein--Lyapunov Schur stability across both vertices and $A_3$.
- `Papers.arxiv_2303_04777.angularDataConsistent`,
  `Papers.arxiv_2303_04777.angularCertN`, `Papers.arxiv_2303_04777.angularCertL`,
  `Papers.arxiv_2303_04777.angular_exists_polytopicSdpFeasible`,
  `Papers.arxiv_2303_04777.angular_exists_nominalSdpFeasible`,
  `Papers.arxiv_2303_04777.angular_closedLoop_guarantees`: concrete vertex experiment rollouts,
  rational SDP certificate $(N, L)$, verified feasibility of `IsPolytopicSdpFeasible` and
  `IsNominalSdpFeasible`, and closed-loop LPV convergence, input-constraint satisfaction, and
  infinite-horizon cost bound $< 500$.

## Source correspondence

- `Sections/Sec5.tex`, Subsection 6.1 (`\label{sec61}`, lines 4--67):
  - Parameterized LPV plant, vertices $A_1, A_2$, and $A_3 = 0.85 A_1 + 0.15 A_2$ (lines 5--36,
    49): `angularKappa`, `angularA`, `angularB`, `angularA1`, `angularA2`, `angularA3`,
    `angularVertex`, `angular_mem_polytopicPlantHull`, `angularA3_mem_polytopicPlantHull`.
  - Initial condition, cost weights, and input saturation $u(k) \in [-1, 1]$ (lines 37--40):
    `angularX0`, `angularQ`, `angularR`, `angularStateCoeff`, `angularInputCoeff`,
    `mem_angular_inputConstraintSet_iff`.
  - Reported feedback gain $K = [-0.6489, -0.3809]$ and closed-loop synthesis (lines 41--51):
    `angularReportedK`, `angularReportedK_schurStable_vertex1`,
    `angularReportedK_schurStable_vertex2`, `angularReportedK_schurStable_A3`,
    `angularDataConsistent`, `angular_exists_polytopicSdpFeasible`,
    `angular_exists_nominalSdpFeasible`, `angular_closedLoop_guarantees`.
-/

public section

namespace Papers.arxiv_2303_04777

open Filter Matrix Set Topology
open scoped Matrix MatrixOrder

/-! ### 1. Angular Positioning System Parameters, Constraints, and Reported Gain -/

section SystemDefinitions

/-- Gain constant $\kappa = 7.87$ of the discretized angular positioning actuator. -/
noncomputable def angularKappa : ℝ := 787 / 100

theorem angularKappa_def : angularKappa = 787 / 100 := by rfl

/-- Parameter-dependent state matrix
$A(\delta) = \begin{bmatrix} 1 & 0.1 \\ 0 & 1 - 0.1 \delta \end{bmatrix}$ of the Euler-discretized
angular positioning system with sampling period $0.1\text{ s}$. -/
noncomputable def angularA (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 10], ![0, 1 - δ / 10]]

theorem angularA_def (δ : ℝ) :
    angularA δ = Matrix.of ![![1, 1 / 10], ![0, 1 - δ / 10]] := by rfl

/-- Input matrix $B = \begin{bmatrix} 0 \\ 0.1 \kappa \end{bmatrix}$ of the discretized angular
positioning system. -/
noncomputable def angularB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![(1 / 10) * angularKappa]]

theorem angularB_def :
    angularB = Matrix.of ![![0], ![(1 / 10) * angularKappa]] := by rfl

/-- First polytopic vertex state matrix
$A_1 = \begin{bmatrix} 1 & 0.1 \\ 0 & 0.99 \end{bmatrix}$ corresponding to $\delta = 0.1$. -/
noncomputable def angularA1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 10], ![0, 99 / 100]]

theorem angularA1_def :
    angularA1 = Matrix.of ![![1, 1 / 10], ![0, 99 / 100]] := by rfl

/-- Evaluation identity $A_1 = A(0.1)$ at the lower damping bound $\delta = 0.1$. -/
theorem angularA1_eq : angularA1 = angularA (1 / 10) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [angularA1_def, angularA_def]
  norm_num

/-- Second polytopic vertex state matrix
$A_2 = \begin{bmatrix} 1 & 0.1 \\ 0 & 0 \end{bmatrix}$ corresponding to $\delta = 10$. -/
noncomputable def angularA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 10], ![0, 0]]

theorem angularA2_def :
    angularA2 = Matrix.of ![![1, 1 / 10], ![0, 0]] := by rfl

/-- Evaluation identity $A_2 = A(10)$ at the upper damping bound $\delta = 10$. -/
theorem angularA2_eq : angularA2 = angularA 10 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [angularA2_def, angularA_def]

/-- Interior test state matrix $A_3 = 0.85 A_1 + 0.15 A_2$ used for closed-loop simulation. -/
noncomputable def angularA3 : Matrix (Fin 2) (Fin 2) ℝ :=
  (85 / 100 : ℝ) • angularA1 + (15 / 100 : ℝ) • angularA2

theorem angularA3_def :
    angularA3 = (85 / 100 : ℝ) • angularA1 + (15 / 100 : ℝ) • angularA2 := by rfl

/-- Parameter realization $A_3 = A(1.585)$ inside the damping interval $[0.1, 10]$. -/
theorem angularA3_eq : angularA3 = angularA (1585 / 1000) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [angularA3_def, angularA1_def, angularA2_def, angularA_def] <;> norm_num

/-- Two-vertex family $\{(A_1, B), (A_2, B)\}$ generating the angular positioning plant
polytope. -/
noncomputable def angularVertex :
    Fin 2 → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ :=
  ![(angularA1, angularB), (angularA2, angularB)]

theorem angularVertex_def :
    angularVertex = ![(angularA1, angularB), (angularA2, angularB)] := by rfl

@[simp]
theorem angularVertex_zero : angularVertex 0 = (angularA1, angularB) := by rfl

@[simp]
theorem angularVertex_one : angularVertex 1 = (angularA2, angularB) := by rfl

/-- Initial state vector $x_0 = [0.95, 0]^\top$ of the angular positioning benchmark. -/
noncomputable def angularX0 : Fin 2 → ℝ := ![19 / 20, 0]

theorem angularX0_def : angularX0 = ![19 / 20, 0] := by rfl

@[simp]
theorem angularX0_zero : angularX0 0 = 19 / 20 := by rfl

@[simp]
theorem angularX0_one : angularX0 1 = 0 := by rfl

/-- Identity state stage-cost matrix $Q = I_2$. -/
noncomputable def angularQ : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem angularQ_def : angularQ = 1 := by rfl

/-- Positive definiteness of $Q = I_2$. -/
theorem angularQ_posDef : angularQ.PosDef := by
  rw [angularQ_def]
  exact Matrix.PosDef.one

/-- Scalar input stage-cost matrix $R = 0.01 I_1$. -/
noncomputable def angularR : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100 : ℝ) • 1

theorem angularR_def : angularR = (1 / 100 : ℝ) • 1 := by rfl

/-- Positive definiteness of $R = 0.01 I_1$. -/
theorem angularR_posDef : angularR.PosDef := by
  rw [angularR_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Empty state halfspace normal family modeling unconstrained states
$\mathcal{X} = \mathbb{R}^2$. -/
def angularStateCoeff : Empty → Fin 2 → ℝ := Empty.elim

theorem angularStateCoeff_def : angularStateCoeff = Empty.elim := by rfl

theorem mem_angular_stateConstraintSet (x : Fin 2 → ℝ) :
    x ∈ stateConstraintSet angularStateCoeff := by
  rw [mem_stateConstraintSet_iff]
  exact fun i ↦ Empty.elim i

/-- Two-sided input halfspace normal family $d_0 = [1]$, $d_1 = [-1]$ encoding $u \in [-1, 1]$. -/
noncomputable def angularInputCoeff : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]

theorem angularInputCoeff_def : angularInputCoeff = ![![1], ![-1]] := by rfl

@[simp]
theorem angularInputCoeff_zero : angularInputCoeff 0 = ![1] := by rfl

@[simp]
theorem angularInputCoeff_one : angularInputCoeff 1 = ![-1] := by rfl

/-- Membership in `inputConstraintSet angularInputCoeff` is equivalent to $u_0 \in [-1, 1]$. -/
theorem mem_angular_inputConstraintSet_iff {u : Fin 1 → ℝ} :
    u ∈ inputConstraintSet angularInputCoeff ↔ u 0 ∈ Set.Icc (-1) 1 := by
  rw [mem_inputConstraintSet_iff, Fin.forall_fin_two, Set.mem_Icc]
  simp only [angularInputCoeff_zero, angularInputCoeff_one, dotProduct, Fin.sum_univ_one,
    Fin.isValue, Matrix.cons_val_zero, one_mul, neg_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩

/-- Numerical state-feedback gain $K = [-0.6489,\ -0.3809]$ reported for the angular positioning
example. -/
noncomputable def angularReportedK : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![-6489 / 10000, -3809 / 10000]]

theorem angularReportedK_def :
    angularReportedK = Matrix.of ![![-6489 / 10000, -3809 / 10000]] := by rfl

end SystemDefinitions

/-! ### 2. Polytope Membership and Schur Stability of the Reported Gain -/

section PolytopeAndReportedGain

/-- Every parameter value $\delta \in [0.1, 10]$ places $(A(\delta), B)$ in the convex hull
`polytopicPlantHull angularVertex`. -/
theorem angular_mem_polytopicPlantHull {δ : ℝ} (hδ : δ ∈ Set.Icc (1 / 10 : ℝ) 10) :
    (angularA δ, angularB) ∈ polytopicPlantHull angularVertex := by
  rcases Set.mem_Icc.mp hδ with ⟨hlo, hhi⟩
  rw [mem_polytopicPlantHull_iff_exists_weights]
  refine ⟨![(10 - δ) / (99 / 10), (δ - 1 / 10) / (99 / 10)], ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> linarith
  · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · ext i j
    · fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, angularA_def, angularA1_def, angularA2_def] <;> ring
    · fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, angularB_def]
      ring

/-- The simulation test plant $(A_3, B)$ belongs to `polytopicPlantHull angularVertex`. -/
theorem angularA3_mem_polytopicPlantHull :
    (angularA3, angularB) ∈ polytopicPlantHull angularVertex := by
  rw [angularA3_eq]
  exact angular_mem_polytopicPlantHull (by norm_num)

private lemma posDef_fin2_of_entries {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : M 0 1 = M 1 0) (h00 : 0 < M 0 0)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  have hHerm : M.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hsymm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hquad :
      M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue]
    rw [← hsymm]
    ring
  have hprod_pos : 0 < M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) := by
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hx0
        apply hx
        ext i
        fin_cases i <;> assumption
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hx1))
  exact pos_of_mul_pos_right hprod_pos h00.le

private noncomputable def angularReportedLyapP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![16, 7 / 4], ![7 / 4, 3]]

private lemma angularReportedLyapP_posDef : angularReportedLyapP.PosDef :=
  posDef_fin2_of_entries (by simp [angularReportedLyapP]) (by norm_num [angularReportedLyapP])
    (by norm_num [angularReportedLyapP])

private lemma angularReportedK_schurStable_of_stein {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hstein : (steinLinearMap (A + angularB * angularReportedK) angularReportedLyapP).PosDef) :
    (A + angularB * angularReportedK).IsSchurStable :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨angularReportedLyapP, _, angularReportedLyapP_posDef, hstein, rfl⟩

/-- Closed-loop Schur stability of $A_1 + B K_{\mathrm{rep}}$ at the first vertex. -/
theorem angularReportedK_schurStable_vertex1 :
    (angularA1 + angularB * angularReportedK).IsSchurStable := by
  refine angularReportedK_schurStable_of_stein (posDef_fin2_of_entries ?_ ?_ ?_) <;>
    simp [Matrix.steinLinearMap_apply, angularReportedLyapP, angularA1_def, angularB_def,
      angularKappa_def, angularReportedK_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Closed-loop Schur stability of $A_2 + B K_{\mathrm{rep}}$ at the second vertex. -/
theorem angularReportedK_schurStable_vertex2 :
    (angularA2 + angularB * angularReportedK).IsSchurStable := by
  refine angularReportedK_schurStable_of_stein (posDef_fin2_of_entries ?_ ?_ ?_) <;>
    simp [Matrix.steinLinearMap_apply, angularReportedLyapP, angularA2_def, angularB_def,
      angularKappa_def, angularReportedK_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Closed-loop Schur stability of $A_3 + B K_{\mathrm{rep}}$ at the interior simulation plant. -/
theorem angularReportedK_schurStable_A3 :
    (angularA3 + angularB * angularReportedK).IsSchurStable := by
  refine angularReportedK_schurStable_of_stein (posDef_fin2_of_entries ?_ ?_ ?_) <;>
    simp [Matrix.steinLinearMap_apply, angularReportedLyapP, angularA3_eq, angularA_def,
      angularB_def, angularKappa_def, angularReportedK_def, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    norm_num

end PolytopeAndReportedGain

/-! ### 3. End-to-End SDP Feasibility and Closed-Loop LPV Synthesis Guarantees -/

section SDPFeasibilityAndSynthesis

/-- Open-loop persistently exciting input sequence $u = (1, -1, 1, 0, \dots)$ on horizon
$T = 4$. -/
noncomputable def angularExcitationInput : ℕ → Fin 1 → ℝ :=
  fun t ↦ if t = 0 then ![1] else if t = 1 then ![-1] else if t = 2 then ![1] else ![0]

theorem angularExcitationInput_def :
    angularExcitationInput =
      fun t ↦ if t = 0 then ![1] else if t = 1 then ![-1] else if t = 2 then ![1] else ![0] := by
  rfl

/-- Open-loop vertex state trajectory generated from $x_{\mathrm{init}} = [1, 0]^\top$ under
`angularExcitationInput`. -/
noncomputable def angularExcitationTraj (j : Fin 2) : ℕ → Fin 2 → ℝ :=
  Matrix.controlTrajectory (angularVertex j).1 (angularVertex j).2 ![1, 0] angularExcitationInput

theorem angularExcitationTraj_def (j : Fin 2) :
    angularExcitationTraj j =
      Matrix.controlTrajectory (angularVertex j).1 (angularVertex j).2 ![1, 0]
        angularExcitationInput := by rfl

/-- Vertex input data matrices $U_-^{(j)} \in \mathbb{R}^{1 \times 4}$ for $j \in \{0, 1\}$. -/
noncomputable def angularUm (_j : Fin 2) : Matrix (Fin 1) (Fin 4) ℝ :=
  inputDataMatrix 4 angularExcitationInput

theorem angularUm_def (j : Fin 2) : angularUm j = inputDataMatrix 4 angularExcitationInput := by
  rfl

/-- Left-shifted vertex state data matrices $X_-^{(j)} \in \mathbb{R}^{2 \times 4}$. -/
noncomputable def angularXm (j : Fin 2) : Matrix (Fin 2) (Fin 4) ℝ :=
  shiftedStatesMinus 4 (angularExcitationTraj j)

theorem angularXm_def (j : Fin 2) :
    angularXm j = shiftedStatesMinus 4 (angularExcitationTraj j) := by rfl

/-- Right-shifted vertex state data matrices $X_+^{(j)} \in \mathbb{R}^{2 \times 4}$. -/
noncomputable def angularXp (j : Fin 2) : Matrix (Fin 2) (Fin 4) ℝ :=
  shiftedStatesPlus 4 (angularExcitationTraj j)

theorem angularXp_def (j : Fin 2) :
    angularXp j = shiftedStatesPlus 4 (angularExcitationTraj j) := by rfl

/-- Exact per-vertex data consistency of `angularVertex` with
`(angularUm, angularXm, angularXp)`. -/
theorem angularDataConsistent :
    IsVertexDataConsistent angularUm angularXm angularXp angularVertex := by
  rw [isVertexDataConsistent_iff]
  intro j
  exact mem_ltiConsistentSystems_of_controlTrajectory (angularVertex j).1 (angularVertex j).2
    ![1, 0] angularExcitationInput 4

/-- Explicit rational LMI certificate matrix
$N = \begin{bmatrix} 3/2 & -9/5 \\ -9/5 & 23/2 \end{bmatrix}$. -/
noncomputable def angularCertN : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 2, -9 / 5], ![-9 / 5, 23 / 2]]

theorem angularCertN_def :
    angularCertN = Matrix.of ![![3 / 2, -9 / 5], ![-9 / 5, 23 / 2]] := by rfl

/-- Explicit rational LMI feedback variable $L = [-3/5,\ -9/5]$. -/
noncomputable def angularCertL : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![-3 / 5, -9 / 5]]

theorem angularCertL_def : angularCertL = Matrix.of ![![-3 / 5, -9 / 5]] := by rfl

private lemma angularCertN_isSymm : angularCertN.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [angularCertN_def]

private lemma angularCertN_posDef : angularCertN.PosDef :=
  posDef_fin2_of_entries (by simp [angularCertN_def]) (by norm_num [angularCertN_def])
    (by norm_num [angularCertN_def])

private lemma angularCertN_inv :
    angularCertN⁻¹ = Matrix.of ![![1150 / 1401, 60 / 467], ![60 / 467, 50 / 467]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [angularCertN_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma inv_fin2_eq (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) :
    M⁻¹ = (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ •
      Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, one_apply_eq]
    calc M 0 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 1) +
          M 0 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 1 0)
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
      _ = 1 := inv_mul_cancel₀ hd
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, one_apply_eq]
    calc M 1 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 0 1) +
          M 1 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 0)
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
      _ = 1 := inv_mul_cancel₀ hd

private lemma angular_initialEllipsoid_posDef :
    (initialEllipsoidLMIBlock angularX0 angularCertN).PosDef := by
  rw [initialEllipsoidLMIBlock_def, Matrix.fromBlocks_one_replicateRow_posDef_iff]
  refine ⟨angularCertN_posDef, ?_⟩
  rw [angularCertN_inv]
  simp only [angularX0_def, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma angular_constraintLMI_posDef :
    ∀ i : Empty ⊕ Fin 2,
      (constraintLMIBlock angularStateCoeff angularInputCoeff angularCertN
        angularCertL i).PosDef := by
  rintro (e | j)
  · exact Empty.elim e
  · rw [constraintLMIBlock_def, Matrix.fromBlocks_one_replicateRow_posDef_iff]
    refine ⟨angularCertN_posDef, ?_⟩
    rw [angularCertN_inv]
    fin_cases j <;>
      simp [angularCertL_def, dotProduct, mulVec, Fin.sum_univ_two] <;>
      norm_num

private noncomputable def angularCertS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![930633 / 625000, -2191527 / 1250000], ![-2191527 / 1250000, 7018097 / 625000]]

private lemma angularCertS_eq :
    angularCertN - (500 : ℝ)⁻¹ •
        (angularCertNᵀ * angularQ * angularCertN + angularCertLᵀ * angularR * angularCertL) =
      angularCertS := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [angularCertS, angularCertN_def, angularCertL_def, angularQ_def, angularR_def,
      Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma angularCertS_posDef : angularCertS.PosDef :=
  posDef_fin2_of_entries (by simp [angularCertS]) (by norm_num [angularCertS])
    (by norm_num [angularCertS])

private lemma angular_costBoundLMI_posDef :
    (costBoundLMIBlock angularQ angularR angularCertN angularCertL 500).PosDef := by
  rw [costBoundLMIBlock_posDef_iff (by norm_num) angularQ_posDef.posSemidef
    angularR_posDef.posSemidef, angularCertS_eq]
  exact angularCertS_posDef

private lemma swap_fin2 (a b c d : ℝ) :
    Function.swap ![![a, b], ![c, d]] = ![![a, c], ![b, d]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma angular_vertex_schurMargin_posDef (j : Fin 2) :
    ((angularCertN - (1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
      ((angularVertex j).1 * angularCertN + (angularVertex j).2 * angularCertL) *
        (angularCertN - (500 : ℝ)⁻¹ •
          (angularCertNᵀ * angularQ * angularCertN + angularCertLᵀ * angularR * angularCertL))⁻¹ *
        ((angularVertex j).1 * angularCertN + (angularVertex j).2 * angularCertL)ᵀ).PosDef := by
  rw [angularCertS_eq, inv_fin2_eq angularCertS (by norm_num [angularCertS])]
  fin_cases j
  · refine posDef_fin2_of_entries ?_ ?_ ?_ <;>
      simp [angularCertS, angularCertN_def, angularCertL_def, angularA1_def, angularB_def,
        angularKappa_def, swap_fin2] <;>
      norm_num
  · refine posDef_fin2_of_entries ?_ ?_ ?_ <;>
      simp [angularCertS, angularCertN_def, angularCertL_def, angularA2_def, angularB_def,
        angularKappa_def, swap_fin2] <;>
      norm_num

private lemma posDef_mul_transpose_self_of_injective {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M : Matrix ι₁ ι₂ ℝ} (hM : Function.Injective Mᵀ.mulVec) :
    (M * Mᵀ).PosDef := by
  classical
  have h := (Matrix.PosDef.one (n := ι₂) (R := ℝ)).conjTranspose_mul_mul_same hM
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_one] using h

private lemma angular_excitationGram_posDef (j : Fin 2) :
    (fromRows (-angularXm j) (-angularUm j) *
      (fromRows (-angularXm j) (-angularUm j))ᵀ).PosDef := by
  refine posDef_mul_transpose_self_of_injective fun x y hxy ↦ ?_
  have h0 : (fromRows (-angularXm j) (-angularUm j))ᵀ *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hxy, sub_self]
  have ht0 := congrFun h0 0
  have ht1 := congrFun h0 1
  have ht2 := congrFun h0 2
  fin_cases j
  · simp [angularXm_def, angularUm_def, angularExcitationTraj_def, angularA1_def, angularB_def,
      angularKappa_def, angularExcitationInput_def, mulVec, dotProduct,
      Fin.sum_univ_two] at ht0 ht1 ht2
    have hv0 : x (Sum.inl 0) = y (Sum.inl 0) := by linarith
    have hv1 : x (Sum.inl 1) = y (Sum.inl 1) := by linarith
    have hv2 : x (Sum.inr 0) = y (Sum.inr 0) := by linarith
    ext (i | i)
    · fin_cases i
      · exact hv0
      · exact hv1
    · fin_cases i
      exact hv2
  · simp [angularXm_def, angularUm_def, angularExcitationTraj_def, angularA2_def, angularB_def,
      angularKappa_def, angularExcitationInput_def, mulVec, dotProduct,
      Fin.sum_univ_two] at ht0 ht1 ht2
    have hv0 : x (Sum.inl 0) = y (Sum.inl 0) := by linarith
    have hv1 : x (Sum.inl 1) = y (Sum.inl 1) := by linarith
    have hv2 : x (Sum.inr 0) = y (Sum.inr 0) := by linarith
    ext (i | i)
    · fin_cases i
      · exact hv0
      · exact hv1
    · fin_cases i
      exact hv2

private lemma nominalStabLMIBlock_posDef_mono_eps {n m T : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂)
    (hpos : (nominalStabLMIBlock Q R Um Xm Xp N L α η ε₁).PosDef) :
    (nominalStabLMIBlock Q R Um Xm Xp N L α η ε₂).PosDef := by
  refine Matrix.posDef_of_posDef_of_posSemidef_sub hpos ?_
  have hdiff :
      nominalStabLMIBlock Q R Um Xm Xp N L α η ε₂ -
        nominalStabLMIBlock Q R Um Xm Xp N L α η ε₁ =
      (ε₂ - ε₁) • (nominalDataOuterStack Um Xm Xp * (nominalDataOuterStack Um Xm Xp)ᵀ) := by
    rw [nominalStabLMIBlock_def, nominalStabLMIBlock_def, sub_smul]
    abel
  rw [hdiff]
  have hpsd :
      (nominalDataOuterStack Um Xm Xp * (nominalDataOuterStack Um Xm Xp)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (nominalDataOuterStack Um Xm Xp)
  exact hpsd.smul (sub_nonneg.mpr hle)

/-- Joint polytopic SDP feasibility of the angular positioning system with explicit rational
certificate $(N, L)$, cost bound $\alpha = 500$, and stability margin $\eta = 1 / 20$. -/
theorem angular_exists_polytopicSdpFeasible :
    ∃ ε > 0, IsPolytopicSdpFeasible angularQ angularR angularStateCoeff angularInputCoeff
      angularX0 angularUm angularXm angularXp angularCertN angularCertL 500 (1 / 20) ε := by
  have hS :
      (angularCertN - (500 : ℝ)⁻¹ •
        (angularCertNᵀ * angularQ * angularCertN +
          angularCertLᵀ * angularR * angularCertL)).PosDef := by
    rw [angularCertS_eq]
    exact angularCertS_posDef
  have hcons := isVertexDataConsistent_iff.mp angularDataConsistent
  obtain ⟨ε₀, hε₀, hStab₀⟩ :=
    exists_eps_nominalStabLMIBlock_posDef (hcons 0) angularCertN_posDef
      (by norm_num) angularQ_posDef.posSemidef angularR_posDef.posSemidef hS
      (angular_vertex_schurMargin_posDef 0) (angular_excitationGram_posDef 0)
  obtain ⟨ε₁, _hε₁, hStab₁⟩ :=
    exists_eps_nominalStabLMIBlock_posDef (hcons 1) angularCertN_posDef
      (by norm_num) angularQ_posDef.posSemidef angularR_posDef.posSemidef hS
      (angular_vertex_schurMargin_posDef 1) (angular_excitationGram_posDef 1)
  refine ⟨max ε₀ ε₁, lt_max_of_lt_left hε₀, isPolytopicSdpFeasible_iff.mpr
    ⟨angularCertN_isSymm, angularCertN_posDef, by norm_num, by norm_num, lt_max_of_lt_left hε₀,
      angular_initialEllipsoid_posDef, fun j ↦ ?_, angular_costBoundLMI_posDef,
      angular_constraintLMI_posDef⟩⟩
  fin_cases j
  · exact nominalStabLMIBlock_posDef_mono_eps (le_max_left ε₀ ε₁) hStab₀
  · exact nominalStabLMIBlock_posDef_mono_eps (le_max_right ε₀ ε₁) hStab₁

/-- Nominal SDP feasibility of the angular positioning system at the first polytopic vertex. -/
theorem angular_exists_nominalSdpFeasible :
    ∃ ε > 0, IsNominalSdpFeasible angularQ angularR angularStateCoeff angularInputCoeff
      angularX0 (angularUm 0) (angularXm 0) (angularXp 0)
      angularCertN angularCertL 500 (1 / 20) ε := by
  obtain ⟨ε, hε, hfeas⟩ := angular_exists_polytopicSdpFeasible
  exact ⟨ε, hε, hfeas.isNominalSdpFeasible 0⟩

/-- End-to-end closed-loop guarantees for the angular positioning system obtained by instantiating
`theorem2_varying` and `theorem1_nominal`: the vertex data are informative for both polytopic and
nominal LMI-based MPC with cost bound $500$, every stationary parameter $\delta \in [0.1, 10]$ is
Schur stabilized by $K = L N^{-1}$, and every time-varying parameter sequence
$\delta : \mathbb{N} \to [0.1, 10]$ yields an LPV trajectory converging to $0$, satisfying
$u(k) \in [-1, 1]$ for all $k$, and achieving summable stage cost strictly below $500$. -/
theorem angular_closedLoop_guarantees :
    let K : Matrix (Fin 1) (Fin 2) ℝ := angularCertL * angularCertN⁻¹
    IsInformativeForPolytopicMPC angularQ angularR angularStateCoeff angularInputCoeff
      angularX0 angularUm angularXm angularXp 500 ∧
    IsInformativeForNominalMPC angularQ angularR angularStateCoeff angularInputCoeff
      angularX0 (angularUm 0) (angularXm 0) (angularXp 0) 500 ∧
    (∀ δ : ℝ, δ ∈ Set.Icc (1 / 10 : ℝ) 10 →
      (angularA δ + angularB * K).IsSchurStable) ∧
    ∀ δ : ℕ → ℝ, (∀ k : ℕ, δ k ∈ Set.Icc (1 / 10 : ℝ) 10) →
      let x : ℕ → Fin 2 → ℝ :=
        lpvClosedLoopTrajectory (fun k ↦ (angularA (δ k), angularB)) K angularX0
      Tendsto x atTop (𝓝 0) ∧
        (∀ k : ℕ, (K *ᵥ x k) 0 ∈ Set.Icc (-1 : ℝ) 1) ∧
        Summable (fun k : ℕ ↦ stageCost angularQ angularR (x k) (K *ᵥ x k)) ∧
        infiniteHorizonCost angularQ angularR x (fun k ↦ K *ᵥ x k) < 500 := by
  obtain ⟨ε, _hε, hfeas⟩ := angular_exists_polytopicSdpFeasible
  obtain ⟨hInfoPoly, hMainPoly⟩ := theorem2_varying angularQ_posDef angularR_posDef hfeas
  obtain ⟨hInfoNom, _hMainNom⟩ :=
    theorem1_nominal angularQ_posDef angularR_posDef (hfeas.isNominalSdpFeasible 0)
  obtain ⟨hStat, hLPV⟩ := hMainPoly angularVertex angularDataConsistent
  refine ⟨hInfoPoly, hInfoNom, fun δ hδ ↦ ?_, fun δ hδ ↦ ?_⟩
  · exact (mem_mpcCertifiedSystems_iff.mp (hStat (angularA δ, angularB)
      (angular_mem_polytopicPlantHull hδ))).1
  · obtain ⟨htend, _hstep, _hstrict, hcon, hsum, _hJ_le, hJ_lt⟩ :=
      hLPV (fun k ↦ (angularA (δ k), angularB)) (fun k ↦ angular_mem_polytopicPlantHull (hδ k))
    refine ⟨htend, fun k ↦ ?_, hsum, hJ_lt⟩
    exact mem_angular_inputConstraintSet_iff.mp (hcon k).2

end SDPFeasibilityAndSynthesis

end Papers.arxiv_2303_04777
