module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios S. Karachalios, Maryam Nezami,
   Georg Schildbach, Hossameldin S. Abbas, "Error Bounds in Nonlinear Model Predictive Control
   with Linear Differential Inclusions of Parametric-Varying Embeddings", arXiv:2310.01049,
   https://arxiv.org/abs/2310.01049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2310_01049.ErrorTubes
public import Papers.arxiv_2310_01049.LpvMpc
public import Papers.arxiv_2310_01049.PolytopicLdi

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unbalanced Disk Regulator Benchmark and LDI Error Tubes

This module formalizes Section 4 (Results: Unbalanced Disk Regulator Example) and the Appendix of
Karachalios, Nezami, Schildbach, and Abbas, *"Error Bounds in Nonlinear Model Predictive Control
with Linear Differential Inclusions of Parametric-Varying Embeddings"* (`arXiv:2310.01049v1`) in
standard Lean axioms.

## Main declarations

- `UnbalancedDiskParams`, `benchmarkDiskParams`, `benchmarkDiskParams_In_pos`,
  `benchmarkDiskParams_tau_pos`: physical parameters of the unbalanced disk plant.
- `benchmarkQ`, `benchmarkR`, `benchmarkX0`, `benchmarkXRef`, `benchmarkDelta1`, `benchmarkGx`,
  `benchmarkHx`, `benchmarkGu`, `benchmarkHu`, `mem_halfSpacePolytope_benchmarkGx_iff`,
  `mem_halfSpacePolytope_benchmarkGu_iff`, `posDef_benchmarkQ`, `posDef_benchmarkR`,
  `benchmarkMpcProblem`: benchmark LPVMPC regulator parameters, polytopic constraints, positive
  definite quadratic weights, and quadratic program specification.
- `diskContA`, `diskContB`, `diskDiscA`, `diskDiscB`, `diskDiscA_eq_euler`,
  `diskDiscB_eq_euler`: continuous-time LPV matrices and their Forward Euler discretizations.
- `diskNonlinearStep`, `diskStateLpv`, `diskStateLpv_evalMat_eq`, `diskStateLpv_embeds`:
  discrete-time nonlinear dynamics and exact state-dependent LPV embedding with `p(x) = sinc(x_0)`.
- `diskGamma`, `diskDelta`, `diskEta`, `diskAc0`, `diskAc1`, `disk_closedLoopA0_eq`,
  `disk_closedLoopMat_eq`: closed-loop LQR pre-stabilized affine decomposition.
- `disk_nonlinearOp_eq`, `diskG1`, `diskG2`, `disk_differentiableAt_nonlinearOp`,
  `disk_jacobianMatrix_eq`, `exists_appendix_g_jacobian_mismatch`, `disk_error_propagation_eq`:
  nonlinear operator, Jacobian matrix, mismatch witness for the appendix formula omitting
  `A_{c1}`, and one-step error propagation equation.
- `diskNu1Min`, `diskNu1Max`, `diskW`, `diskNu2Min`, `diskNu2Max`, `diskV`,
  `diskG1_mulVec_mem_diskW`, `diskG2_mulVec_mem_diskV`, `disk_error_tube_inclusion`: two-vertex
  polytopic LDI enclosures and receding-horizon error tube inclusion for the unbalanced disk.
- `benchmark_disk_nonvacuity_witness`: concrete 10-step rollout on `benchmarkDiskParams`
  satisfying all state, input, and variation bounds with nonzero prediction error at step 3.

## Source correspondence

- Benchmark MPC and physical parameters: `UnbalancedDiskParams`, `benchmarkDiskParams`,
  `benchmarkQ`,
  `benchmarkR`, `benchmarkX0`, `benchmarkXRef`, `benchmarkDelta1`, `benchmarkGx`, `benchmarkHx`,
  `benchmarkGu`, `benchmarkHu`, `benchmarkMpcProblem`.
- Forward Euler discrete LPV model: `diskContA`, `diskContB`, `diskDiscA`,
  `diskDiscB`, `diskDiscA_eq_euler`, `diskDiscB_eq_euler`, `diskNonlinearStep`, `diskStateLpv`,
  `diskStateLpv_embeds`.
- Closed-loop affine decomposition: `diskGamma`, `diskDelta`, `diskEta`,
  `diskAc0`, `diskAc1`, `disk_closedLoopA0_eq`, `disk_closedLoopMat_eq`.
- Appendix error propagation: `disk_nonlinearOp_eq`, `diskG1`, `diskG2`,
  `disk_jacobianMatrix_eq`, `disk_error_propagation_eq`.
- Polytopic error sets `W`, `V_{i|k}`, and tube inclusion:
  `diskNu1Min`, `diskNu1Max`, `diskW`, `diskNu2Min`, `diskNu2Max`, `diskV`,
  `diskG1_mulVec_mem_diskW`, `diskG2_mulVec_mem_diskV`, `disk_error_tube_inclusion`.

## Formalization Notes

- In the Appendix of `arXiv:2310.01049v1`, when writing `g(x) = \sigma(x) x` explicitly for the
  unbalanced disk, the matrix factor `A_{c1}` is omitted, yielding
  `[sin(\theta), \omega sinc(\theta)]^T` and a corresponding Jacobian with nonzero first row and
  `1/\theta` singularity. Including `A_{c1}` gives `g(x) = [0, \gamma sin(\theta)]^T`
  (`disk_nonlinearOp_eq`), which is everywhere differentiable with Jacobian `G_1(\theta)`
  (`disk_jacobianMatrix_eq`) matching the subsequent error propagation equation and Section 4
  (`exists_appendix_g_jacobian_mismatch`).
-/

@[expose] public section

namespace Papers.arxiv_2310_01049

open scoped Matrix Pointwise

/-! ### Physical Parameters and Benchmark MPC Setup -/

/-- Physical and sampling parameters of the unbalanced disk plant. -/
@[ext]
structure UnbalancedDiskParams where
  /-- Moment of inertia `I_n` [kg * m^2]. -/
  In_inertia : ℝ
  /-- Unbalanced mass `m` [kg]. -/
  mass : ℝ
  /-- Gravitational acceleration `g` [m / s^2]. -/
  gravity : ℝ
  /-- Distance `l` from pivot to center of mass [m]. -/
  armLength : ℝ
  /-- Motor time constant `τ` [s]. -/
  tau : ℝ
  /-- Motor gain constant `K_m` [rad / (V * s^2)]. -/
  Km : ℝ
  /-- Discrete sampling period `t_s` [s]. -/
  ts : ℝ

/-- Benchmark physical parameters for the unbalanced disk regulator example. -/
noncomputable def benchmarkDiskParams : UnbalancedDiskParams where
  In_inertia := 24 / 100000
  mass := 76 / 1000
  gravity := 981 / 100
  armLength := 41 / 1000
  tau := 4 / 10
  Km := 11
  ts := 1 / 100

/-- Positivity of the benchmark moment of inertia `I_n`. -/
theorem benchmarkDiskParams_In_pos : 0 < benchmarkDiskParams.In_inertia := by
  change (0 : ℝ) < 24 / 100000
  norm_num

/-- Positivity of the benchmark motor time constant `τ`. -/
theorem benchmarkDiskParams_tau_pos : 0 < benchmarkDiskParams.tau := by
  change (0 : ℝ) < 4 / 10
  norm_num

/-- Benchmark quadratic state weighting matrix `Q = diag(8, 0.1)`. -/
noncomputable def benchmarkQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![8, (1 : ℝ) / 10]

/-- Benchmark quadratic input weighting matrix `R = diag(0.5)`. -/
noncomputable def benchmarkR : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal ![(1 : ℝ) / 2]

/-- Benchmark initial state `x_0 = [-6, 0]ᵀ`. -/
def benchmarkX0 : Fin 2 → ℝ :=
  ![-6, 0]

/-- Benchmark reference state `x^{ref} = [0, 0]ᵀ`. -/
def benchmarkXRef : Fin 2 → ℝ :=
  ![0, 0]

/-- Benchmark angular displacement variation bound `Δ₁ = t_s * 10π`. -/
noncomputable def benchmarkDelta1 : ℝ :=
  benchmarkDiskParams.ts * (10 * Real.pi)

/-- Benchmark state constraint matrix `G_x` encoding `|θ| ≤ 2π` and `|ω| ≤ 10π`. -/
def benchmarkGx : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

/-- Benchmark state constraint right-hand side `h_x = [2π, 10π, 2π, 10π]ᵀ`. -/
noncomputable def benchmarkHx : Fin 4 → ℝ :=
  ![2 * Real.pi, 10 * Real.pi, 2 * Real.pi, 10 * Real.pi]

/-- Benchmark input constraint matrix `G_u` encoding `|u| ≤ 10`. -/
def benchmarkGu : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1], ![-1]]

/-- Benchmark input constraint right-hand side `h_u = [10, 10]ᵀ`. -/
def benchmarkHu : Fin 2 → ℝ :=
  ![10, 10]

/-- Characterization of membership in the benchmark state polytope `{x | G_x x ≤ h_x}`. -/
theorem mem_halfSpacePolytope_benchmarkGx_iff (x : Fin 2 → ℝ) :
    x ∈ halfSpacePolytope benchmarkGx benchmarkHx ↔
      -2 * Real.pi ≤ x 0 ∧ x 0 ≤ 2 * Real.pi ∧
        -10 * Real.pi ≤ x 1 ∧ x 1 ≤ 10 * Real.pi := by
  rw [mem_halfSpacePolytope_iff]
  constructor
  · intro h
    have h0 : x 0 ≤ 2 * Real.pi := by
      simpa [benchmarkGx, benchmarkHx, Matrix.mulVec, dotProduct] using h 0
    have h1 : x 1 ≤ 10 * Real.pi := by
      simpa [benchmarkGx, benchmarkHx, Matrix.mulVec, dotProduct] using h 1
    have h2 : -x 0 ≤ 2 * Real.pi := by
      simpa [benchmarkGx, benchmarkHx, Matrix.mulVec, dotProduct] using h 2
    have h3 : -x 1 ≤ 10 * Real.pi := by
      simpa [benchmarkGx, benchmarkHx, Matrix.mulVec, dotProduct] using h 3
    exact ⟨by linarith, h0, by linarith, h1⟩
  · rintro ⟨h0l, h0u, h1l, h1u⟩ r
    fin_cases r
    · simpa [benchmarkGx, benchmarkHx, Matrix.mulVec, dotProduct] using h0u
    · simpa [benchmarkGx, benchmarkHx, Matrix.mulVec, dotProduct] using h1u
    · have h2 : -x 0 ≤ 2 * Real.pi := by linarith
      simpa [benchmarkGx, benchmarkHx, Matrix.mulVec, dotProduct] using h2
    · have h3 : -x 1 ≤ 10 * Real.pi := by linarith
      simpa [benchmarkGx, benchmarkHx, Matrix.mulVec, dotProduct] using h3

/-- Characterization of membership in the benchmark input polytope `{u | G_u u ≤ h_u}`. -/
theorem mem_halfSpacePolytope_benchmarkGu_iff (u : Fin 1 → ℝ) :
    u ∈ halfSpacePolytope benchmarkGu benchmarkHu ↔ -10 ≤ u 0 ∧ u 0 ≤ 10 := by
  rw [mem_halfSpacePolytope_iff]
  constructor
  · intro h
    have h0 : u 0 ≤ 10 := by
      simpa [benchmarkGu, benchmarkHu, Matrix.mulVec, dotProduct] using h 0
    have h1 : -u 0 ≤ 10 := by
      simpa [benchmarkGu, benchmarkHu, Matrix.mulVec, dotProduct] using h 1
    exact ⟨by linarith, h0⟩
  · rintro ⟨hul, huu⟩ r
    fin_cases r
    · simpa [benchmarkGu, benchmarkHu, Matrix.mulVec, dotProduct] using huu
    · have h1 : -u 0 ≤ 10 := by linarith
      simpa [benchmarkGu, benchmarkHu, Matrix.mulVec, dotProduct] using h1

/-- Positive definiteness of the benchmark state weighting matrix `Q`. -/
theorem posDef_benchmarkQ : benchmarkQ.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [benchmarkQ]
  · simp only [benchmarkQ, star_trivial, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases ne_or_eq (x 0) 0 with h0 | h0
    · have hpos : 0 < x 0 * (8 * x 0) := by nlinarith [mul_self_pos.mpr h0]
      have hnonneg : 0 ≤ x 1 * ((1 : ℝ) / 10 * x 1) := by nlinarith [mul_self_nonneg (x 1)]
      linarith
    · have h1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        ext i
        fin_cases i <;> assumption
      rw [h0]
      nlinarith [mul_self_pos.mpr h1]

/-- Positive definiteness of the benchmark input weighting matrix `R`. -/
theorem posDef_benchmarkR : benchmarkR.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [benchmarkR]
  · have h0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      exact h0
    simp only [benchmarkR, star_trivial, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]
    nlinarith [mul_self_pos.mpr h0]

/-! ### Continuous-Time, Discrete-Time, and Closed-Loop LPV Models -/

/-- Continuous-time LPV state matrix `A_{cont}(p)` of the unbalanced disk. -/
noncomputable def diskContA (P : UnbalancedDiskParams) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![P.mass * P.gravity * P.armLength / P.In_inertia * p, -1 / P.tau]]

/-- Continuous-time input matrix `B_{cont}` of the unbalanced disk. -/
noncomputable def diskContB (P : UnbalancedDiskParams) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![P.Km / P.tau]]

/-- Discrete-time LPV state matrix `A(p)` of the unbalanced disk under Forward Euler. -/
noncomputable def diskDiscA (P : UnbalancedDiskParams) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, P.ts],
    ![P.ts * P.mass * P.gravity * P.armLength / P.In_inertia * p, 1 - P.ts / P.tau]]

/-- Discrete-time input matrix `B` of the unbalanced disk under Forward Euler. -/
noncomputable def diskDiscB (P : UnbalancedDiskParams) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![P.ts * (P.Km / P.tau)]]

/-- Forward Euler discretization identity `I + t_s A_{cont}(p) = A(p)` for the state matrix. -/
theorem diskDiscA_eq_euler (P : UnbalancedDiskParams) (p : ℝ)
    (hIn : P.In_inertia ≠ 0) (htau : P.tau ≠ 0) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + P.ts • diskContA P p = diskDiscA P p := by
  ext r s
  fin_cases r
  · fin_cases s <;> simp [diskContA, diskDiscA]
  · fin_cases s
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diskContA, diskDiscA]
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
          P.ts * (P.mass * P.gravity * P.armLength / P.In_inertia * p) =
        P.ts * P.mass * P.gravity * P.armLength / P.In_inertia * p
      rw [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
      field_simp [hIn]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diskContA, diskDiscA]
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 + P.ts * (-1 / P.tau) = 1 - P.ts / P.tau
      rw [Matrix.one_apply_eq]
      field_simp [htau]
      ring

/-- Forward Euler discretization identity `t_s B_{cont} = B` for the input matrix. -/
theorem diskDiscB_eq_euler (P : UnbalancedDiskParams) (htau : P.tau ≠ 0) :
    P.ts • diskContB P = diskDiscB P := by
  ext r s
  fin_cases r
  · fin_cases s
    simp [diskContB, diskDiscB]
  · fin_cases s
    simp only [Matrix.smul_apply, smul_eq_mul, diskContB, diskDiscB]
    change P.ts * (P.Km / P.tau) = P.ts * (P.Km / P.tau)
    field_simp [htau]

private lemma mul_sinc (θ : ℝ) : θ * Real.sinc θ = Real.sin θ := by
  by_cases h : θ = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]

private lemma sinc_mul (θ : ℝ) : Real.sinc θ * θ = Real.sin θ := by
  rw [mul_comm, mul_sinc]

/-- Discrete-time nonlinear dynamics step of the unbalanced disk. -/
noncomputable def diskNonlinearStep (P : UnbalancedDiskParams)
    (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 0 + P.ts * x 1,
    P.ts * P.mass * P.gravity * P.armLength / P.In_inertia * Real.sin (x 0) +
      (1 - P.ts / P.tau) * x 1 + P.ts * (P.Km / P.tau) * u 0]

/-- Unfolding lemma for `diskNonlinearStep`. -/
theorem diskNonlinearStep_def (P : UnbalancedDiskParams)
    (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    diskNonlinearStep P x u =
      ![x 0 + P.ts * x 1,
        P.ts * P.mass * P.gravity * P.armLength / P.In_inertia * Real.sin (x 0) +
          (1 - P.ts / P.tau) * x 1 + P.ts * (P.Km / P.tau) * u 0] :=
  rfl

/-- State-dependent LPV embedding of the discrete-time unbalanced disk with `p(x) = sinc(x_0)`. -/
noncomputable def diskStateLpv (P : UnbalancedDiskParams) : StateLpvEmbedding 2 1 1 where
  A0 := Matrix.of ![![1, P.ts], ![0, 1 - P.ts / P.tau]]
  A := fun _ ↦ Matrix.of ![![0, 0], ![P.ts * P.mass * P.gravity * P.armLength / P.In_inertia, 0]]
  B := diskDiscB P
  rho := fun x ↦ ![Real.sinc (x 0)]

/-- Evaluating the affine LPV matrix of `diskStateLpv P` at `p` yields `diskDiscA P (p 0)`. -/
theorem diskStateLpv_evalMat_eq (P : UnbalancedDiskParams) (p : Fin 1 → ℝ) :
    (diskStateLpv P).toLpvEmbedding.evalMat p = diskDiscA P (p 0) := by
  rw [LpvEmbedding.evalMat_def, Fin.sum_univ_one]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [diskStateLpv, diskDiscA]
  ring

/-- Exact equivalence between the nonlinear unbalanced disk dynamics `diskNonlinearStep P` and
the state-dependent LPV embedding `diskStateLpv P` across all states `x` (including `x 0 = 0`). -/
theorem diskStateLpv_embeds (P : UnbalancedDiskParams) :
    (diskStateLpv P).toLpvEmbedding.Embeds (diskNonlinearStep P) := by
  rw [LpvEmbedding.embeds_iff]
  intro x u
  rw [LpvEmbedding.step_def, diskStateLpv_evalMat_eq]
  ext r
  fin_cases r <;> dsimp
  · simp [diskNonlinearStep, diskDiscA, diskDiscB, diskStateLpv, dotProduct]
  · have hsinc : Real.sinc (x 0) * x 0 = Real.sin (x 0) := sinc_mul (x 0)
    simp [diskNonlinearStep, diskDiscA, diskDiscB, diskStateLpv, dotProduct, mul_assoc, hsinc]

/-- Scheduling coupling coefficient `γ := t_s * m * g * l / I_n`. -/
noncomputable def diskGamma (P : UnbalancedDiskParams) : ℝ :=
  P.ts * P.mass * P.gravity * P.armLength / P.In_inertia

/-- Closed-loop lower-left nominal entry `δ := K_{0,0} * t_s * K_m / τ`. -/
noncomputable def diskDelta (P : UnbalancedDiskParams) (K : Matrix (Fin 1) (Fin 2) ℝ) : ℝ :=
  K 0 0 * P.ts * P.Km / P.tau

/-- Closed-loop lower-right nominal entry `η := 1 - t_s / τ + K_{0,1} * t_s * K_m / τ`. -/
noncomputable def diskEta (P : UnbalancedDiskParams) (K : Matrix (Fin 1) (Fin 2) ℝ) : ℝ :=
  1 - P.ts / P.tau + K 0 1 * P.ts * P.Km / P.tau

/-- Closed-loop nominal matrix `A_{c0}` for the unbalanced disk under LQR gain `K`. -/
noncomputable def diskAc0 (P : UnbalancedDiskParams) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, P.ts], ![diskDelta P K, diskEta P K]]

/-- Closed-loop scheduling matrix `A_{c1}` for the unbalanced disk. -/
noncomputable def diskAc1 (P : UnbalancedDiskParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![diskGamma P, 0]]

/-- Identification of `(diskStateLpv P).toLpvEmbedding.closedLoopA0 K` with `diskAc0 P K`. -/
theorem disk_closedLoopA0_eq (P : UnbalancedDiskParams) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    (diskStateLpv P).toLpvEmbedding.closedLoopA0 K = diskAc0 P K := by
  change (diskStateLpv P).A0 + (diskStateLpv P).B * K = diskAc0 P K
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [diskStateLpv, diskDiscB, diskAc0, diskDelta, diskEta, Matrix.vecMul, dotProduct] <;>
    ring

/-- Affine decomposition `A_c(ρ(x)) = A_{c0} + sinc(x_0) A_{c1}` of the closed-loop state
matrix for the unbalanced disk. -/
theorem disk_closedLoopMat_eq (P : UnbalancedDiskParams) (K : Matrix (Fin 1) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) :
    (diskStateLpv P).toLpvEmbedding.closedLoopMat K ((diskStateLpv P).rho x) =
      diskAc0 P K + Real.sinc (x 0) • diskAc1 P := by
  rw [closedLoopMat_eq_affine, disk_closedLoopA0_eq, Fin.sum_univ_one]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [diskStateLpv, diskAc1, diskGamma]

/-- Finite-horizon LPVMPC quadratic program specification for the unbalanced disk benchmark
with horizon `N = 10`, feedback gain `K`, and terminal cost matrix `P`. -/
noncomputable def benchmarkMpcProblem (K : Matrix (Fin 1) (Fin 2) ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : LpvMpcProblem 2 1 1 10 4 2 where
  Q := benchmarkQ
  R := benchmarkR
  P := P
  Ac0 := diskAc0 benchmarkDiskParams K
  Acl := (diskStateLpv benchmarkDiskParams).A
  B := diskDiscB benchmarkDiskParams
  Gx := benchmarkGx
  hx := benchmarkHx
  Gu := benchmarkGu
  hu := benchmarkHu

/-! ### Appendix Nonlinear Operator, Jacobian, and Error Propagation -/

/-- Exact evaluation of the unbalanced disk nonlinear operator `g(x) = [0, γ sin(x_0)]ᵀ`. -/
theorem disk_nonlinearOp_eq (P : UnbalancedDiskParams) (x : Fin 2 → ℝ) :
    nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho x =
      ![0, diskGamma P * Real.sin (x 0)] := by
  rw [nonlinearOp_def, stateSigma_def, sigmaMat_def, Fin.sum_univ_one]
  ext r
  fin_cases r <;> dsimp
  · simp [diskStateLpv, Matrix.mulVec, dotProduct]
  · have hsinc : Real.sinc (x 0) * (P.ts * P.mass * P.gravity * P.armLength / P.In_inertia) * x 0 =
        P.ts * P.mass * P.gravity * P.armLength / P.In_inertia * Real.sin (x 0) := by
      rw [mul_comm (Real.sinc _), mul_assoc, sinc_mul]
    simp [diskStateLpv, diskGamma, Matrix.mulVec, dotProduct, hsinc]

/-- Jacobian matrix `G_1(θ)` of the unbalanced disk nonlinear operator `g`. -/
noncomputable def diskG1 (P : UnbalancedDiskParams) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![diskGamma P * Real.cos θ, 0]]

/-- Unfolding lemma for `diskG1`. -/
theorem diskG1_def (P : UnbalancedDiskParams) (θ : ℝ) :
    diskG1 P θ = Matrix.of ![![0, 0], ![diskGamma P * Real.cos θ, 0]] :=
  rfl

/-- Scheduling-mismatch matrix `G_2(p̂)` for the unbalanced disk. -/
noncomputable def diskG2 (P : UnbalancedDiskParams) (pHat : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![diskGamma P * pHat, 0]]

/-- Unfolding lemma for `diskG2`. -/
theorem diskG2_def (P : UnbalancedDiskParams) (pHat : ℝ) :
    diskG2 P pHat = Matrix.of ![![0, 0], ![diskGamma P * pHat, 0]] :=
  rfl

private def diskProj0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0

private lemma hasFDerivAt_diskNonlinearOp_row1 (P : UnbalancedDiskParams) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho z 1)
      (diskGamma P • (Real.cos (x 0) • diskProj0)) x := by
  have hfun : (fun z : Fin 2 → ℝ ↦ nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho z 1) =
      fun z ↦ diskGamma P * Real.sin (z 0) := by
    ext z
    rw [disk_nonlinearOp_eq]
    rfl
  rw [hfun]
  exact ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
    (diskProj0.hasFDerivAt (x := x))).const_mul (diskGamma P)

/-- Global differentiability of `nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho` on `ℝ²`. -/
theorem disk_differentiableAt_nonlinearOp (P : UnbalancedDiskParams) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho) x := by
  refine differentiableAt_pi.mpr fun r ↦ ?_
  fin_cases r <;> dsimp
  · have h0 : (fun z : Fin 2 → ℝ ↦ nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho z 0) =
        fun _ ↦ 0 := by
      ext z
      rw [disk_nonlinearOp_eq]
      rfl
    rw [h0]
    exact differentiableAt_const 0
  · exact (hasFDerivAt_diskNonlinearOp_row1 P x).differentiableAt

/-- Exact Jacobian formula `jacobianMatrix g x = diskG1 P (x 0)` across all `x : Fin 2 → ℝ`. -/
theorem disk_jacobianMatrix_eq (P : UnbalancedDiskParams) (x : Fin 2 → ℝ) :
    jacobianMatrix (nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho) x =
      diskG1 P (x 0) := by
  ext r s
  rw [jacobianMatrix_apply]
  fin_cases r <;> dsimp
  · have h0 : (fun z : Fin 2 → ℝ ↦ nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho z 0) =
        fun _ ↦ 0 := by
      ext z
      rw [disk_nonlinearOp_eq]
      rfl
    have hfd : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) x = 0 :=
      (hasFDerivAt_const (0 : ℝ) x).fderiv
    rw [h0, hfd, zero_apply]
    fin_cases s <;> rfl
  · rw [(hasFDerivAt_diskNonlinearOp_row1 P x).fderiv]
    fin_cases s <;> simp [diskG1, diskProj0]

/-- Concrete witness on `benchmarkDiskParams` showing that the Appendix formula omitting `A_{c1}`,
`gAppendix x = [sin(x_0), x_1 sinc(x_0)]ᵀ`, differs from both the true operator
`nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho` and its Jacobian `diskG1 P`. -/
theorem exists_appendix_g_jacobian_mismatch :
    let gAppendix : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ ![Real.sin (x 0), x 1 * Real.sinc (x 0)]
    ∃ x : Fin 2 → ℝ,
      gAppendix x ≠
        nonlinearOp (diskStateLpv benchmarkDiskParams).A
          (diskStateLpv benchmarkDiskParams).rho x ∧
      jacobianMatrix gAppendix x ≠ diskG1 benchmarkDiskParams (x 0) := by
  intro gAppendix
  let pt : Fin 2 → ℝ := ![1 / 2, 0]
  refine ⟨pt, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    rw [disk_nonlinearOp_eq] at h0
    simp only [gAppendix, pt, Matrix.cons_val_zero] at h0
    have hpos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [jacobianMatrix_apply] at h00
    have hfun : (fun z : Fin 2 → ℝ ↦ gAppendix z 0) = fun z ↦ Real.sin (z 0) := rfl
    have hfd := (Real.hasDerivAt_sin (pt 0)).comp_hasFDerivAt pt (diskProj0.hasFDerivAt (x := pt))
    change HasFDerivAt (fun z : Fin 2 → ℝ ↦ Real.sin (z 0))
      (Real.cos (pt 0) • diskProj0) pt at hfd
    rw [hfun, hfd.fderiv] at h00
    simp only [smul_apply, smul_eq_mul, diskProj0, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, mul_one, pt, Matrix.cons_val_zero, diskG1, Matrix.of_apply] at h00
    have hpos : 0 < Real.cos (1 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    linarith

private lemma sigmaMat_diskStateLpv_eq (P : UnbalancedDiskParams) (p : Fin 1 → ℝ) :
    sigmaMat (diskStateLpv P).A p = diskG2 P (p 0) := by
  rw [sigmaMat_def, Fin.sum_univ_one]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [diskStateLpv, diskG2, diskGamma]
  ring

/-- Exact one-step error propagation equation for the unbalanced disk with a single intermediate
point `ξ ∈ openSegment ℝ xPrev x`. -/
theorem disk_error_propagation_eq (P : UnbalancedDiskParams)
    (K : Matrix (Fin 1) (Fin 2) ℝ) (pHat : Fin 1 → ℝ)
    (x xHat xPrev : Fin 2 → ℝ) (uStar : Fin 1 → ℝ)
    (hp : pHat = (diskStateLpv P).rho xPrev) :
    ∃ ξ ∈ openSegment ℝ xPrev x,
      errorState
          ((diskStateLpv P).toLpvEmbedding.closedLoopMat K
              ((diskStateLpv P).rho x) *ᵥ x +
            (diskStateLpv P).B *ᵥ uStar)
          ((diskStateLpv P).toLpvEmbedding.closedLoopMat K pHat *ᵥ xHat +
            (diskStateLpv P).B *ᵥ uStar) =
        diskAc0 P K *ᵥ errorState x xHat +
          diskG2 P (pHat 0) *ᵥ (xPrev - xHat) +
          diskG1 P (ξ 0) *ᵥ (x - xPrev) := by
  have hcont : ContinuousOn (nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho)
      (segment ℝ xPrev x) := by
    refine continuousOn_nonlinearOp (diskStateLpv P).A ?_
    refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
    fin_cases i
    exact Real.continuous_sinc.comp (continuous_apply 0)
  have hdiff : ∀ z ∈ openSegment ℝ xPrev x,
      DifferentiableAt ℝ (nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho) z :=
    fun z _ ↦ disk_differentiableAt_nonlinearOp P z
  have hrow : ∀ z (r : Fin 2), r ≠ 1 →
      nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho z r = 0 := by
    intro z r hr
    rw [disk_nonlinearOp_eq]
    fin_cases r
    · rfl
    · exact False.elim (hr rfl)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    error_propagation_single_xi_of_row (diskAc0 P K) (diskStateLpv P).A (diskDiscB P)
      (diskStateLpv P).rho pHat x xHat xPrev uStar hp hcont hdiff 1 hrow
  refine ⟨ξ, hξ_mem, ?_⟩
  have h1 : (diskStateLpv P).toLpvEmbedding.closedLoopMat K ((diskStateLpv P).rho x) =
      diskAc0 P K + sigmaMat (diskStateLpv P).A ((diskStateLpv P).rho x) := by
    rw [closedLoopMat_eq_affine, disk_closedLoopA0_eq, sigmaMat_def]
    rfl
  have h2 : (diskStateLpv P).toLpvEmbedding.closedLoopMat K pHat =
      diskAc0 P K + sigmaMat (diskStateLpv P).A pHat := by
    rw [closedLoopMat_eq_affine, disk_closedLoopA0_eq, sigmaMat_def]
    rfl
  have hB : (diskStateLpv P).B = diskDiscB P := rfl
  rw [h1, h2, hB, hξ_eq, sigmaMat_diskStateLpv_eq, disk_jacobianMatrix_eq]

/-! ### Polytopic Error Enclosures and Horizon Tube Inclusion -/

/-- Minimum-cosine vertex `ν₁^{min} := [0, -γ Δ₁]ᵀ` of the Jacobian LDI polytope `W`. -/
noncomputable def diskNu1Min (P : UnbalancedDiskParams) (Δ1 : ℝ) : Fin 2 → ℝ :=
  ![0, -(diskGamma P * Δ1)]

/-- Maximum-cosine vertex `ν₁^{max} := [0, γ Δ₁]ᵀ` of the Jacobian LDI polytope `W`. -/
noncomputable def diskNu1Max (P : UnbalancedDiskParams) (Δ1 : ℝ) : Fin 2 → ℝ :=
  ![0, diskGamma P * Δ1]

/-- Polytopic convex-hull enclosure `W := Co(ν₁^{min}, ν₁^{max})` of the Jacobian-increment
product for the unbalanced disk. -/
noncomputable def diskW (P : UnbalancedDiskParams) (Δ1 : ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({diskNu1Min P Δ1, diskNu1Max P Δ1} : Set (Fin 2 → ℝ))

/-- Unfolding lemma for `diskW`. -/
theorem diskW_def (P : UnbalancedDiskParams) (Δ1 : ℝ) :
    diskW P Δ1 = convexHull ℝ ({diskNu1Min P Δ1, diskNu1Max P Δ1} : Set (Fin 2 → ℝ)) :=
  rfl

/-- Negative-increment vertex `ν₂^{min} := [0, -γ p̂ Δ₁]ᵀ` of the scheduling-mismatch
polytope `V`. -/
noncomputable def diskNu2Min (P : UnbalancedDiskParams) (pHat Δ1 : ℝ) : Fin 2 → ℝ :=
  ![0, -(diskGamma P * pHat * Δ1)]

/-- Positive-increment vertex `ν₂^{max} := [0, γ p̂ Δ₁]ᵀ` of the scheduling-mismatch
polytope `V`. -/
noncomputable def diskNu2Max (P : UnbalancedDiskParams) (pHat Δ1 : ℝ) : Fin 2 → ℝ :=
  ![0, diskGamma P * pHat * Δ1]

/-- Polytopic convex-hull enclosure `V := Co(ν₂^{min}, ν₂^{max})` of the scheduling-mismatch
product for predicted scheduling value `pHat`. -/
noncomputable def diskV (P : UnbalancedDiskParams) (pHat Δ1 : ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({diskNu2Min P pHat Δ1, diskNu2Max P pHat Δ1} : Set (Fin 2 → ℝ))

/-- Unfolding lemma for `diskV`. -/
theorem diskV_def (P : UnbalancedDiskParams) (pHat Δ1 : ℝ) :
    diskV P pHat Δ1 =
      convexHull ℝ ({diskNu2Min P pHat Δ1, diskNu2Max P pHat Δ1} : Set (Fin 2 → ℝ)) :=
  rfl

private lemma vec_second_mem_pair_convexHull {a b c : ℝ} (hab : |c| ≤ b) (hb : 0 ≤ b) :
    (![0, a * c] : Fin 2 → ℝ) ∈
      convexHull ℝ ({(![0, -(a * b)] : Fin 2 → ℝ), ![0, a * b]} : Set (Fin 2 → ℝ)) := by
  let v0 : Fin 2 → ℝ := ![0, -(a * b)]
  let v1 : Fin 2 → ℝ := ![0, a * b]
  have hv0 : v0 ∈ convexHull ℝ ({v0, v1} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp [v0])
  have hv1 : v1 ∈ convexHull ℝ ({v0, v1} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp [v1])
  by_cases hb0 : b = 0
  · subst hb0
    have hc0 : c = 0 := abs_nonpos_iff.mp hab
    subst hc0
    simp
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    obtain ⟨hcb_lo, hcb_hi⟩ := abs_le.mp hab
    let t : ℝ := (c + b) / (2 * b)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have hsub : 1 - t = (b - c) / (2 * b) := by
        dsimp [t]
        field_simp
        ring
      rw [hsub]
      exact div_nonneg (by linarith) (by linarith)
    have hcomb : (1 - t) • v0 + t • v1 = ![0, a * c] := by
      ext i
      fin_cases i
      · simp [v0, v1]
      · simp only [v0, v1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [t]
        field_simp
        ring
    rw [← hcomb]
    exact (convex_convexHull ℝ _) hv0 hv1 ht1 ht0 (sub_add_cancel 1 t)

/-- For any angle `θ` and increment vector `h` with `|h 0| ≤ Δ1`, the product
`diskG1 P θ *ᵥ h` belongs to `diskW P Δ1` whenever `0 ≤ diskGamma P` and `0 ≤ Δ1`. -/
theorem diskG1_mulVec_mem_diskW (P : UnbalancedDiskParams) (θ Δ1 : ℝ)
    (h : Fin 2 → ℝ) (hγ : 0 ≤ diskGamma P) (hΔ : 0 ≤ Δ1) (hh : |h 0| ≤ Δ1) :
    diskG1 P θ *ᵥ h ∈ diskW P Δ1 := by
  have hmul : diskG1 P θ *ᵥ h = ![0, 1 * (diskGamma P * Real.cos θ * h 0)] := by
    ext r
    fin_cases r <;> simp [diskG1, Matrix.mulVec, dotProduct]
  have habs : |diskGamma P * Real.cos θ * h 0| ≤ diskGamma P * Δ1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hγ]
    calc
      diskGamma P * |Real.cos θ| * |h 0|
        ≤ diskGamma P * 1 * Δ1 := by
          gcongr
          exact Real.abs_cos_le_one θ
      _ = diskGamma P * Δ1 := by ring
  rw [hmul, diskW_def]
  simpa [diskNu1Min, diskNu1Max] using
    vec_second_mem_pair_convexHull (a := 1) habs (mul_nonneg hγ hΔ)

/-- For any predicted scheduling parameter `pHat` and mismatch vector `h` with `|h 0| ≤ Δ1`,
the product `diskG2 P pHat *ᵥ h` belongs to `diskV P pHat Δ1` whenever `0 ≤ Δ1`. -/
theorem diskG2_mulVec_mem_diskV (P : UnbalancedDiskParams) (pHat Δ1 : ℝ)
    (h : Fin 2 → ℝ) (hΔ : 0 ≤ Δ1) (hh : |h 0| ≤ Δ1) :
    diskG2 P pHat *ᵥ h ∈ diskV P pHat Δ1 := by
  have hmul : diskG2 P pHat *ᵥ h = ![0, (diskGamma P * pHat) * h 0] := by
    ext r
    fin_cases r <;> simp [diskG2, Matrix.mulVec, dotProduct]
  rw [hmul, diskV_def]
  exact vec_second_mem_pair_convexHull hh hΔ

/-- Full receding-horizon polytopic error-tube inclusion for the unbalanced disk: under
angular variation bounds `|(xPrev i - xHat i) 0| ≤ Δ1` and `|(xTrue i - xPrev i) 0| ≤ Δ1`,
the true closed-loop trajectory remains inside `{xHat i} + E_i` for every step `i`. -/
theorem disk_error_tube_inclusion (P : UnbalancedDiskParams)
    (hγ : 0 ≤ diskGamma P) {N : ℕ} (K : Matrix (Fin 1) (Fin 2) ℝ)
    (x0 : Fin 2 → ℝ) (u : Fin N → Fin 1 → ℝ)
    (xPrev : Fin N → Fin 2 → ℝ) (pHat : Fin N → Fin 1 → ℝ)
    (Δ1 : ℝ) (hΔ1 : 0 ≤ Δ1)
    (hp : ∀ i : Fin N, pHat i = (diskStateLpv P).rho (xPrev i))
    (hv : ∀ i : Fin N,
      |(xPrev i -
        predictedTrajectory (diskAc0 P K) (diskStateLpv P).A (diskDiscB P)
          pHat x0 u (Fin.castSucc i)) 0| ≤ Δ1)
    (hw : ∀ i : Fin N,
      |(trueTrajectory (diskStateLpv P).toLpvEmbedding K x0 u
        (Fin.castSucc i) - xPrev i) 0| ≤ Δ1)
    (i : Fin (N + 1)) :
    trueTrajectory (diskStateLpv P).toLpvEmbedding K x0 u i ∈
      ({predictedTrajectory (diskAc0 P K) (diskStateLpv P).A (diskDiscB P)
          pHat x0 u i} : Set (Fin 2 → ℝ)) +
        errorTube (diskAc0 P K)
          (fun j ↦ if hj : j < N then diskV P (pHat ⟨j, hj⟩ 0) Δ1 else {0})
          (fun _ ↦ diskW P Δ1) i.val := by
  have hv' : ∀ j : Fin N,
      |(xPrev j -
        predictedTrajectory ((diskStateLpv P).toLpvEmbedding.closedLoopA0 K)
          (diskStateLpv P).A (diskStateLpv P).B pHat x0 u (Fin.castSucc j)) 0| ≤ Δ1 := by
    intro j
    rw [disk_closedLoopA0_eq]
    exact hv j
  rw [← disk_closedLoopA0_eq P K]
  refine lpvmpc_state_mem_error_tube (diskStateLpv P) K x0 u xPrev pHat
    (fun j ↦ if hj : j < N then diskV P (pHat ⟨j, hj⟩ 0) Δ1 else {0})
    (fun _ ↦ diskW P Δ1) hp ?_ ?_ ?_ ?_ i
  · intro j
    refine continuousOn_nonlinearOp (diskStateLpv P).A ?_
    refine Continuous.continuousOn (continuous_pi fun r ↦ ?_)
    fin_cases r
    exact Real.continuous_sinc.comp (continuous_apply 0)
  · intro j z _
    exact disk_differentiableAt_nonlinearOp P z
  · intro j
    split_ifs with hlt
    · rw [sigmaMat_diskStateLpv_eq]
      exact diskG2_mulVec_mem_diskV P (pHat ⟨j.val, hlt⟩ 0) Δ1 _ hΔ1 (hv' j)
    · exact False.elim (hlt j.isLt)
  · intro j ξ _
    have hrow : rowwiseJacobian (nonlinearOp (diskStateLpv P).A (diskStateLpv P).rho) ξ =
        diskG1 P (ξ 1 0) := by
      ext r s
      rw [rowwiseJacobian_apply, disk_jacobianMatrix_eq]
      fin_cases r <;> fin_cases s <;> simp [diskG1]
    rw [hrow]
    exact diskG1_mulVec_mem_diskW P (ξ 1 0) Δ1 _ hγ hΔ1 (hw j)

/-! ### Intended-Domain Benchmark Non-Vacuity Witness -/

private lemma posDef_one_two : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
  rcases ne_or_eq (x 0) 0 with h0 | h0
  · have hpos : 0 < x 0 * x 0 := mul_self_pos.mpr h0
    have hnonneg : 0 ≤ x 1 * x 1 := mul_self_nonneg (x 1)
    linarith
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      ext i
      fin_cases i <;> assumption
    simp [h0, h1]

private lemma benchmark_rollout_bound_aux (s : (Fin 2 → ℝ) → ℝ)
    (hs : ∀ z, |s z| ≤ |z 0|)
    (x : Fin 11 → Fin 2 → ℝ)
    (hx0 : x 0 = ![0, 0])
    (hxstep : ∀ i : Fin 10,
      x i.succ 0 = x (Fin.castSucc i) 0 + (1 / 100 : ℝ) * x (Fin.castSucc i) 1 ∧
      x i.succ 1 = -(11 / 40 : ℝ) * x (Fin.castSucc i) 0 +
        (254733 / 200000 : ℝ) * s (x (Fin.castSucc i)) +
        (7 / 10 : ℝ) * x (Fin.castSucc i) 1 + (11 / 40 : ℝ)) :
    ∀ i : Fin 11, |x i 0| ≤ (i.val : ℝ) / 50 ∧ |x i 1| ≤ 2 := by
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [hx0]
    norm_num
  | succ j ih =>
    have hj9 : (j.val : ℝ) ≤ 9 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    have ha : |x (Fin.castSucc j) 0| ≤ (j.val : ℝ) / 50 := ih.1
    have ha9 : |x (Fin.castSucc j) 0| ≤ 9 / 50 := ha.trans (by linarith)
    have hb : |x (Fin.castSucc j) 1| ≤ 2 := ih.2
    have hc : |s (x (Fin.castSucc j))| ≤ 9 / 50 := (hs _).trans ha9
    obtain ⟨hstep0, hstep1⟩ := hxstep j
    refine ⟨?_, ?_⟩
    · rw [hstep0]
      have h100 : |(1 / 100 : ℝ)| = 1 / 100 := by norm_num
      calc
        |x (Fin.castSucc j) 0 + (1 / 100 : ℝ) * x (Fin.castSucc j) 1|
          ≤ |x (Fin.castSucc j) 0| + |(1 / 100 : ℝ) * x (Fin.castSucc j) 1| := abs_add_le _ _
        _ = |x (Fin.castSucc j) 0| + (1 / 100 : ℝ) * |x (Fin.castSucc j) 1| := by
          rw [abs_mul, h100]
        _ ≤ (j.val : ℝ) / 50 + (1 / 100 : ℝ) * 2 := by gcongr
        _ = ((j.succ.val : ℕ) : ℝ) / 50 := by
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
          ring
    · rw [hstep1]
      obtain ⟨ha_lo, ha_hi⟩ := abs_le.mp ha9
      obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hb
      obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp hc
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma benchmark_mem_Gx_of_abs {x : Fin 2 → ℝ}
    (hx0 : |x 0| ≤ 1 / 5) (hx1 : |x 1| ≤ 2) :
    x ∈ halfSpacePolytope benchmarkGx benchmarkHx := by
  rw [mem_halfSpacePolytope_benchmarkGx_iff]
  obtain ⟨h0l, h0u⟩ := abs_le.mp hx0
  obtain ⟨h1l, h1u⟩ := abs_le.mp hx1
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Intended-domain non-vacuity and non-degeneracy witness on `benchmarkDiskParams` and
horizon `N = 10` (`K = [-1, -1]`, `P = I_2`): the 10-step rollout from `x_0 = [0, 0]ᵀ` under
constant input `u_i = 1` and prior trajectory `xPrev = 0` satisfies all benchmark state, input,
and variation constraints, solves the MPC feasibility condition, satisfies the polytopic error
tube inclusion at every step `i : Fin 11`, and has nonzero error state at step 3. -/
theorem benchmark_disk_nonvacuity_witness :
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), -1]]
    let prob := benchmarkMpcProblem K 1
    let x0 : Fin 2 → ℝ := ![0, 0]
    let u : Fin 10 → Fin 1 → ℝ := fun _ ↦ ![1]
    let xPrev : Fin 10 → Fin 2 → ℝ := 0
    let pHat : Fin 10 → Fin 1 → ℝ :=
      fun i ↦ (diskStateLpv benchmarkDiskParams).rho (xPrev i)
    let xHat := predictedTrajectory prob.Ac0 prob.Acl prob.B pHat x0 u
    let xTrue :=
      trueTrajectory (diskStateLpv benchmarkDiskParams).toLpvEmbedding K x0 u
    prob.Q.PosDef ∧
    prob.R.PosDef ∧
    prob.P.PosDef ∧
    prob.IsFeasible pHat x0 u ∧
    (∀ i : Fin 11, xTrue i ∈ halfSpacePolytope benchmarkGx benchmarkHx) ∧
    (∀ i : Fin 10,
      |(xPrev i - xHat (Fin.castSucc i)) 0| ≤ benchmarkDelta1) ∧
    (∀ i : Fin 10,
      |(xTrue (Fin.castSucc i) - xPrev i) 0| ≤ benchmarkDelta1) ∧
    (∀ i : Fin 11,
      xTrue i ∈ ({xHat i} : Set (Fin 2 → ℝ)) +
        errorTube (diskAc0 benchmarkDiskParams K)
          (fun j ↦ if hj : j < 10 then
            diskV benchmarkDiskParams (pHat ⟨j, hj⟩ 0) benchmarkDelta1
          else {0})
          (fun _ ↦ diskW benchmarkDiskParams benchmarkDelta1) i.val) ∧
    errorState (xTrue 3) (xHat 3) ≠ 0 := by
  intro K prob x0 u xPrev pHat xHat xTrue
  have hGamma : diskGamma benchmarkDiskParams = 254733 / 200000 := by
    change benchmarkDiskParams.ts * benchmarkDiskParams.mass *
      benchmarkDiskParams.gravity * benchmarkDiskParams.armLength /
      benchmarkDiskParams.In_inertia = 254733 / 200000
    simp [benchmarkDiskParams]
    norm_num
  have hDelta : diskDelta benchmarkDiskParams K = -(11 / 40) := by
    change K 0 0 * benchmarkDiskParams.ts * benchmarkDiskParams.Km /
      benchmarkDiskParams.tau = -(11 / 40)
    simp [K, benchmarkDiskParams]
    norm_num
  have hEta : diskEta benchmarkDiskParams K = 7 / 10 := by
    change 1 - benchmarkDiskParams.ts / benchmarkDiskParams.tau +
      K 0 1 * benchmarkDiskParams.ts * benchmarkDiskParams.Km /
      benchmarkDiskParams.tau = 7 / 10
    simp [K, benchmarkDiskParams]
    norm_num
  have hB : benchmarkDiskParams.ts * (benchmarkDiskParams.Km / benchmarkDiskParams.tau) *
      (1 : ℝ) = 11 / 40 := by
    simp [benchmarkDiskParams]
    norm_num
  have hp_one : ∀ i : Fin 10, pHat i = ![1] := by
    intro i
    ext r
    fin_cases r
    simp [pHat, diskStateLpv, xPrev]
  have hxHat_step : ∀ i : Fin 10,
      xHat i.succ 0 = xHat (Fin.castSucc i) 0 + (1 / 100 : ℝ) * xHat (Fin.castSucc i) 1 ∧
      xHat i.succ 1 = -(11 / 40 : ℝ) * xHat (Fin.castSucc i) 0 +
        (254733 / 200000 : ℝ) * xHat (Fin.castSucc i) 0 +
        (7 / 10 : ℝ) * xHat (Fin.castSucc i) 1 + (11 / 40 : ℝ) := by
    intro i
    have hsucc : xHat i.succ =
        (prob.Ac0 + ∑ l : Fin 1, pHat i l • prob.Acl l) *ᵥ xHat (Fin.castSucc i) +
          prob.B *ᵥ u i :=
      predictedTrajectory_succ prob.Ac0 prob.Acl prob.B pHat x0 u i
    rw [hsucc, Fin.sum_univ_one, hp_one i]
    constructor
    · simp [prob, benchmarkMpcProblem, diskAc0, diskStateLpv, diskDiscB, u,
        benchmarkDiskParams, dotProduct]
    · simp only [prob, benchmarkMpcProblem, diskAc0, diskStateLpv, diskDiscB, u,
        Matrix.cons_val_zero, one_smul, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Fin.sum_univ_one, Pi.add_apply]
      change (diskDelta benchmarkDiskParams K + diskGamma benchmarkDiskParams) *
          xHat (Fin.castSucc i) 0 +
        (diskEta benchmarkDiskParams K + 0) * xHat (Fin.castSucc i) 1 +
        benchmarkDiskParams.ts * (benchmarkDiskParams.Km / benchmarkDiskParams.tau) * 1 = _
      rw [hDelta, hGamma, hEta, hB]
      ring
  have hxTrue_step : ∀ i : Fin 10,
      xTrue i.succ 0 = xTrue (Fin.castSucc i) 0 + (1 / 100 : ℝ) * xTrue (Fin.castSucc i) 1 ∧
      xTrue i.succ 1 = -(11 / 40 : ℝ) * xTrue (Fin.castSucc i) 0 +
        (254733 / 200000 : ℝ) * Real.sin (xTrue (Fin.castSucc i) 0) +
        (7 / 10 : ℝ) * xTrue (Fin.castSucc i) 1 + (11 / 40 : ℝ) := by
    intro i
    have hsucc : xTrue i.succ =
        (diskStateLpv benchmarkDiskParams).toLpvEmbedding.closedLoopMat K
            ((diskStateLpv benchmarkDiskParams).rho (xTrue (Fin.castSucc i))) *ᵥ
          xTrue (Fin.castSucc i) +
        (diskStateLpv benchmarkDiskParams).B *ᵥ u i :=
      trueTrajectory_succ (diskStateLpv benchmarkDiskParams).toLpvEmbedding K x0 u i
    rw [hsucc, disk_closedLoopMat_eq]
    constructor
    · simp [diskAc0, diskAc1, diskStateLpv, diskDiscB, u, benchmarkDiskParams,
        dotProduct]
    · simp only [diskAc0, diskAc1, diskStateLpv, diskDiscB, u,
        Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Fin.sum_univ_one, Pi.add_apply]
      rw [hDelta, hGamma, hEta, hB, mul_zero, add_zero, add_mul,
        mul_comm (Real.sinc _) (254733 / 200000), mul_assoc, sinc_mul]
  have hxHat_bnd : ∀ i : Fin 11, |xHat i 0| ≤ (i.val : ℝ) / 50 ∧ |xHat i 1| ≤ 2 :=
    benchmark_rollout_bound_aux (fun z ↦ z 0) (fun _ ↦ le_rfl) xHat rfl hxHat_step
  have hxTrue_bnd : ∀ i : Fin 11, |xTrue i 0| ≤ (i.val : ℝ) / 50 ∧ |xTrue i 1| ≤ 2 :=
    benchmark_rollout_bound_aux (fun z ↦ Real.sin (z 0))
      (fun _ ↦ Real.abs_sin_le_abs) xTrue rfl hxTrue_step
  have hv_bnd : ∀ i : Fin 10, |(xPrev i - xHat (Fin.castSucc i)) 0| ≤ benchmarkDelta1 := by
    intro i
    have hi9 : (i.val : ℝ) ≤ 9 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    have h0 := (hxHat_bnd (Fin.castSucc i)).1
    simp only [Fin.val_castSucc] at h0
    have hi_le : |(xPrev i - xHat (Fin.castSucc i)) 0| ≤ 9 / 50 := by
      simpa [xPrev] using h0.trans (by linarith)
    have hdelta_ge : (9 / 50 : ℝ) ≤ benchmarkDelta1 := by
      change (9 / 50 : ℝ) ≤ (1 / 100 : ℝ) * (10 * Real.pi)
      linarith [Real.two_le_pi]
    exact hi_le.trans hdelta_ge
  have hw_bnd : ∀ i : Fin 10, |(xTrue (Fin.castSucc i) - xPrev i) 0| ≤ benchmarkDelta1 := by
    intro i
    have hi9 : (i.val : ℝ) ≤ 9 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    have h0 := (hxTrue_bnd (Fin.castSucc i)).1
    simp only [Fin.val_castSucc] at h0
    have hi_le : |(xTrue (Fin.castSucc i) - xPrev i) 0| ≤ 9 / 50 := by
      simpa [xPrev] using h0.trans (by linarith)
    have hdelta_ge : (9 / 50 : ℝ) ≤ benchmarkDelta1 := by
      change (9 / 50 : ℝ) ≤ (1 / 100 : ℝ) * (10 * Real.pi)
      linarith [Real.two_le_pi]
    exact hi_le.trans hdelta_ge
  have hxHat_mem : ∀ i : Fin 11, xHat i ∈ halfSpacePolytope benchmarkGx benchmarkHx := by
    intro i
    have hi10 : (i.val : ℝ) ≤ 10 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    exact benchmark_mem_Gx_of_abs
      ((hxHat_bnd i).1.trans (by linarith)) (hxHat_bnd i).2
  have hxTrue_mem : ∀ i : Fin 11, xTrue i ∈ halfSpacePolytope benchmarkGx benchmarkHx := by
    intro i
    have hi10 : (i.val : ℝ) ≤ 10 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    exact benchmark_mem_Gx_of_abs
      ((hxTrue_bnd i).1.trans (by linarith)) (hxTrue_bnd i).2
  have hu_mem : ∀ i : Fin 10, u i ∈ halfSpacePolytope benchmarkGu benchmarkHu := by
    intro i
    rw [mem_halfSpacePolytope_benchmarkGu_iff]
    simp only [u]
    norm_num
  have hFeas : prob.IsFeasible pHat x0 u :=
    (prob.isFeasible_iff pHat x0 u).mpr ⟨hxHat_mem, hu_mem⟩
  have hTube : ∀ i : Fin 11,
      xTrue i ∈ ({xHat i} : Set (Fin 2 → ℝ)) +
        errorTube (diskAc0 benchmarkDiskParams K)
          (fun j ↦ if hj : j < 10 then
            diskV benchmarkDiskParams (pHat ⟨j, hj⟩ 0) benchmarkDelta1
          else {0})
          (fun _ ↦ diskW benchmarkDiskParams benchmarkDelta1) i.val := by
    have hγ0 : 0 ≤ diskGamma benchmarkDiskParams := by
      rw [hGamma]
      norm_num
    have hΔ0 : 0 ≤ benchmarkDelta1 := by
      change 0 ≤ (1 / 100 : ℝ) * (10 * Real.pi)
      linarith [Real.two_le_pi]
    exact disk_error_tube_inclusion benchmarkDiskParams hγ0 K x0 u xPrev pHat
      benchmarkDelta1 hΔ0 (fun _ ↦ rfl) hv_bnd hw_bnd
  have herr3 : errorState (xTrue 3) (xHat 3) ≠ 0 := by
    have hxHat1 : xHat 1 = ![0, 11 / 40] := by
      ext r
      obtain ⟨h0, h1⟩ := hxHat_step 0
      fin_cases r
      · change xHat (0 : Fin 10).succ 0 = 0
        rw [h0]
        simp [xHat, x0]
      · change xHat (0 : Fin 10).succ 1 = 11 / 40
        rw [h1]
        simp [xHat, x0]
    have hxTrue1 : xTrue 1 = ![0, 11 / 40] := by
      ext r
      obtain ⟨h0, h1⟩ := hxTrue_step 0
      fin_cases r
      · change xTrue (0 : Fin 10).succ 0 = 0
        rw [h0]
        simp [xTrue, x0]
      · change xTrue (0 : Fin 10).succ 1 = 11 / 40
        rw [h1]
        simp [xTrue, x0]
    have hxHat2 : xHat 2 = ![11 / 4000, 187 / 400] := by
      ext r
      obtain ⟨h0, h1⟩ := hxHat_step 1
      fin_cases r
      · change xHat (1 : Fin 10).succ 0 = 11 / 4000
        rw [h0]
        change xHat 1 0 + (1 / 100 : ℝ) * xHat 1 1 = 11 / 4000
        rw [hxHat1]
        norm_num
      · change xHat (1 : Fin 10).succ 1 = 187 / 400
        rw [h1]
        change -(11 / 40 : ℝ) * xHat 1 0 + (254733 / 200000 : ℝ) * xHat 1 0 +
          (7 / 10 : ℝ) * xHat 1 1 + 11 / 40 = 187 / 400
        rw [hxHat1]
        norm_num
    have hxTrue2 : xTrue 2 = ![11 / 4000, 187 / 400] := by
      ext r
      obtain ⟨h0, h1⟩ := hxTrue_step 1
      fin_cases r
      · change xTrue (1 : Fin 10).succ 0 = 11 / 4000
        rw [h0]
        change xTrue 1 0 + (1 / 100 : ℝ) * xTrue 1 1 = 11 / 4000
        rw [hxTrue1]
        norm_num
      · change xTrue (1 : Fin 10).succ 1 = 187 / 400
        rw [h1]
        change -(11 / 40 : ℝ) * xTrue 1 0 +
          (254733 / 200000 : ℝ) * Real.sin (xTrue 1 0) +
          (7 / 10 : ℝ) * xTrue 1 1 + 11 / 40 = 187 / 400
        rw [hxTrue1]
        norm_num
    obtain ⟨_, hxHat3_1⟩ := hxHat_step 2
    obtain ⟨_, hxTrue3_1⟩ := hxTrue_step 2
    have hcs2 : (Fin.castSucc (2 : Fin 10) : Fin 11) = 2 := rfl
    rw [hcs2] at hxHat3_1 hxTrue3_1
    rw [hxHat2] at hxHat3_1
    rw [hxTrue2] at hxTrue3_1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxHat3_1 hxTrue3_1
    intro heq
    have h1 := congr_fun heq 1
    rw [errorState_def, Pi.sub_apply] at h1
    change xTrue (2 : Fin 10).succ 1 - xHat (2 : Fin 10).succ 1 = 0 at h1
    rw [hxTrue3_1, hxHat3_1] at h1
    have hsin : Real.sin (11 / 4000 : ℝ) < 11 / 4000 := Real.sin_lt (by norm_num)
    linarith
  exact ⟨posDef_benchmarkQ, posDef_benchmarkR, posDef_one_two, hFeas, hxTrue_mem,
    hv_bnd, hw_bnd, hTube, herr3⟩

end Papers.arxiv_2310_01049
