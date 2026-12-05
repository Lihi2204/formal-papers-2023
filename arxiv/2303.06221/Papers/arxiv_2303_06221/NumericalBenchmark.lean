module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.ProblemFormulation
public import Papers.arxiv_2303_06221.PersistentExcitation
public import Papers.arxiv_2303_06221.MSACStability
public import Papers.arxiv_2303_06221.MSACBoundedness
public import Papers.arxiv_2303_06221.ParameterConvergence

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2303_06221.ConstrainedLQTOptimality
import Papers.arxiv_2303_06221.HOTStability
import Papers.arxiv_2303_06221.MSACExistence

/-!
# Section V Numerical Benchmark, 7-Frequency Persistent Excitation, and Joint Non-Vacuity

Formalization under standard Lean axioms of Section V of Sunbochen Tang and Anuradha M.
Annaswamy, *Indirect Adaptive Optimal Control in the Presence of Input Saturation*,
`arXiv:2303.06221`, together with joint non-vacuity witnesses instantiating the main theorems
of Sections II–IV on the concrete `Fin 2` two-input benchmark:

1. **Benchmark plant, reference model, cost weights, and horizon parameters**:
   - Unstable second-order two-input plant (`benchAp`, `benchBp`, `benchLam`), Hurwitz reference
     model (`benchAm`, `benchBm`), ideal matching gains (`benchKx`, `benchKr`), quadratic weights
     (`benchQ`, `benchR`), saturation radius `benchUmax = 8`, horizons `benchTAdap = 32 * π` and
     `benchTMPC = 8`, and initial parameter estimate `benchThetaInit = (4 / 5) • benchThetaTrue`.
   - Open-loop instability of `benchAp` (`benchAp_eigenvector_one`, `benchAp_not_dissipative`),
     exact model matching (`bench_isPlantMatched`), isotropic weighting
     (`bench_isIsotropicControlWeight`), and explicit rational Hurwitz Lyapunov pair
     (`benchLyapP`, `benchLyapQ`, `bench_isHurwitzLyapunov`).
2. **7-frequency exogenous trajectory and persistent excitation**:
   - Multi-frequency reference trajectory `benchXd` (frequencies `1..7`), derivative `benchXdDeriv`,
     exact reference input `benchRefInput`, uniform norm bounds, and first-principles Parseval
     proof that the 4-dimensional reference regressor `benchRefRegressor` satisfies both
     `IsPersistentlyExciting 0 benchRefRegressor` and
     `IsPersistentlyExcitingSubinterval 0 benchRefRegressor`.
3. **Joint non-vacuity synthesis**:
   - Concrete satisfaction of the hypotheses of `weightedProj_admissibleBall_eq_ballSat`,
     `norm_estPlantA_sub_le`, `mpc_optGap_le_sq`, `norm_state_lt_xMax`,
     `norm_trackingError_le_sup_satDiscrepancy`, `IsHOTPESystem`,
     `isUniformlyAsymptoticallyStable_msac_origin`, and non-degenerate closed-loop MSAC trajectory
     existence (`exists_isMSACHOTClosedLoopSol_of_gains`, `isHOTPESystem_of_msac_closedLoop`).

## Main declarations

- `Papers.arxiv_2303_06221.benchAp`, `Papers.arxiv_2303_06221.benchBp`,
  `Papers.arxiv_2303_06221.benchLam`, `Papers.arxiv_2303_06221.benchAm`,
  `Papers.arxiv_2303_06221.benchBm`, `Papers.arxiv_2303_06221.benchKx`,
  `Papers.arxiv_2303_06221.benchKr`, `Papers.arxiv_2303_06221.benchQ`,
  `Papers.arxiv_2303_06221.benchR`, `Papers.arxiv_2303_06221.benchUmax`,
  `Papers.arxiv_2303_06221.benchTAdap`, `Papers.arxiv_2303_06221.benchTMPC`.
- `Papers.arxiv_2303_06221.bench_isPlantMatched`,
  `Papers.arxiv_2303_06221.bench_isIsotropicControlWeight`,
  `Papers.arxiv_2303_06221.bench_isHurwitzLyapunov`.
- `Papers.arxiv_2303_06221.benchXd`, `Papers.arxiv_2303_06221.benchXdDeriv`,
  `Papers.arxiv_2303_06221.benchRefInput`, `Papers.arxiv_2303_06221.benchRefRegressor`,
  `Papers.arxiv_2303_06221.benchRefRegressor_isPersistentlyExciting`,
  `Papers.arxiv_2303_06221.benchRefRegressor_isPersistentlyExcitingSubinterval`.
- `Papers.arxiv_2303_06221.bench_constrainedLQT_and_mpc_gap`,
  `Papers.arxiv_2303_06221.bench_msac_stability_witness`,
  `Papers.arxiv_2303_06221.bench_hot_pe_convergence`,
  `Papers.arxiv_2303_06221.bench_msac_closedLoop_witness`.

## Source correspondence

Anchored to `main.tex` (Section V, lines 456–552):
- Unstable `Fin 2` plant, reference model, cost matrices, and initial parameter error (lines
  457–500): `benchAp`, `benchBp`, `benchLam`, `benchAm`, `benchBm`, `benchKx`, `benchKr`,
  `benchQ`, `benchR`, `benchUmax`, `benchTAdap`, `benchTMPC`, `benchThetaTrue`, `benchThetaInit`.
- 7-frequency sinusoidal exogenous signal and persistent excitation (lines 480–488): `benchXd`,
  `benchXdDeriv`, `benchRefInput`, `benchRefRegressor`, `benchRefRegressor_isPersistentlyExciting`,
  `benchRefRegressor_isPersistentlyExcitingSubinterval`.
- Joint satisfiability across Sections II–IV: `bench_constrainedLQT_and_mpc_gap`,
  `bench_msac_stability_witness`, `bench_hot_pe_convergence`, `bench_msac_closedLoop_witness`.
-/

@[expose] public section

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2303_06221

/-! ### Part 1: Section V Benchmark Matrices, Parameters, and Lyapunov Pair -/

/-- Unstable Section V plant state matrix `[[1, 1], [0, 1]]`. -/
def benchAp : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 1

/-- Definitional unfolding of `benchAp`. -/
theorem benchAp_def :
    benchAp = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 :=
  rfl

/-- Section V plant input matrix `I₂`. -/
def benchBp : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `benchBp`. -/
theorem benchBp_def : benchBp = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Section V actuator effectiveness vector `λ = [1, 1]`. -/
def benchLam : Fin 2 → ℝ := ![1, 1]

/-- Definitional unfolding of `benchLam`. -/
theorem benchLam_def : benchLam = (![1, 1] : Fin 2 → ℝ) := rfl

/-- Hurwitz Section V reference model matrix `A_m = [[-1, 1], [0, -2]]`. -/
def benchAm : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => -2

/-- Definitional unfolding of `benchAm`. -/
theorem benchAm_def :
    benchAm = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -2 :=
  rfl

/-- Section V reference input matrix `B_m = I₂`. -/
def benchBm : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `benchBm`. -/
theorem benchBm_def : benchBm = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Ideal state-feedback matching gain `K_x = [[-2, 0], [0, -3]]`. -/
def benchKx : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -3

/-- Definitional unfolding of `benchKx`. -/
theorem benchKx_def :
    benchKx = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -3 :=
  rfl

/-- Ideal feedforward matching gain `K_r = I₂`. -/
def benchKr : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `benchKr`. -/
theorem benchKr_def : benchKr = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Section V state tracking cost matrix `Q = 20 I₂`. -/
def benchQ : Matrix (Fin 2) (Fin 2) ℝ := (20 : ℝ) • 1

/-- Definitional unfolding of `benchQ`. -/
theorem benchQ_def : benchQ = (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Section V control penalty matrix `R = I₂`. -/
def benchR : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `benchR`. -/
theorem benchR_def : benchR = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Section V input saturation radius `u_max = 8`. -/
def benchUmax : ℝ := 8

/-- Definitional unfolding of `benchUmax`. -/
theorem benchUmax_def : benchUmax = 8 := rfl

/-- Section V adaptation duration `T_adap = 32 π`. -/
noncomputable def benchTAdap : ℝ := 32 * Real.pi

/-- Definitional unfolding of `benchTAdap`. -/
theorem benchTAdap_def : benchTAdap = 32 * Real.pi := rfl

/-- Section V MPC prediction horizon `T_MPC = 8`. -/
def benchTMPC : ℝ := 8

/-- Definitional unfolding of `benchTMPC`. -/
theorem benchTMPC_def : benchTMPC = 8 := rfl

/-- True augmented parameter matrix `Θ_a = [K_x, K_r, diag(λ)]` (`2 × 6`, 12 entries). -/
def benchThetaTrue : Matrix (Fin 2) (Fin (2 + 2 * 2)) ℝ :=
  augParamTrue benchKx benchKr benchLam

/-- Definitional unfolding of `benchThetaTrue`. -/
theorem benchThetaTrue_def : benchThetaTrue = augParamTrue benchKx benchKr benchLam := rfl

/-- Initial parameter estimate `Θ̂_a(0) = 0.8 Θ_a` in Section V. -/
noncomputable def benchThetaInit : Matrix (Fin 2) (Fin (2 + 2 * 2)) ℝ :=
  (4 / 5 : ℝ) • benchThetaTrue

/-- Definitional unfolding of `benchThetaInit`. -/
theorem benchThetaInit_def : benchThetaInit = (4 / 5 : ℝ) • benchThetaTrue := rfl

/-- Explicit rational Lyapunov matrix `P = [[1, 1/3], [1/3, 2/3]]` solving
`A_mᵀ P + P A_m = -2 I₂`. -/
noncomputable def benchLyapP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1 / 3
    | 1, 0 => 1 / 3
    | 1, 1 => 2 / 3

/-- Definitional unfolding of `benchLyapP`. -/
theorem benchLyapP_def :
    benchLyapP = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 1 / 3 | 1, 0 => 1 / 3 | 1, 1 => 2 / 3 :=
  rfl

/-- Lyapunov right-hand side matrix `Q_L = 2 I₂`. -/
def benchLyapQ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1

/-- Definitional unfolding of `benchLyapQ`. -/
theorem benchLyapQ_def : benchLyapQ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Section V plant and reference model satisfy `IsPlantMatched`. -/
theorem bench_isPlantMatched :
    IsPlantMatched benchAp benchBp benchLam benchAm benchBm benchKx benchKr := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [benchAp_def, benchBp_def, benchLam_def, benchAm_def, benchBm_def, benchKx_def,
      benchKr_def, effInputMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Section V control weight `R = I₂` satisfies `IsIsotropicControlWeight`. -/
theorem bench_isIsotropicControlWeight : IsIsotropicControlWeight benchR :=
  ⟨1, zero_lt_one, by simp [benchR_def]⟩

/-- Open-loop instability witness: `[1, 0]ᵀ` is an eigenvector of `benchAp` with eigenvalue `1`. -/
theorem benchAp_eigenvector_one :
    benchAp.toEuclideanLin !₂[(1 : ℝ), 0] = !₂[(1 : ℝ), 0] := by
  have h00 : benchAp 0 0 = 1 := rfl
  have h01 : benchAp 0 1 = 1 := rfl
  have h10 : benchAp 1 0 = 0 := rfl
  have h11 : benchAp 1 1 = 1 := rfl
  ext i
  fin_cases i <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]

/-- Open-loop non-dissipativity witness: `⟪[1, 0]ᵀ, A_p [1, 0]ᵀ⟫ = 1 > 0`. -/
theorem benchAp_not_dissipative :
    0 < ⟪(!₂[(1 : ℝ), 0]), benchAp.toEuclideanLin !₂[(1 : ℝ), 0]⟫_ℝ := by
  rw [benchAp_eigenvector_one, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- Quadratic energy bounds `(1 / 3) ‖v‖^2 ≤ vᵀ P v ≤ (4 / 3) ‖v‖^2` for `benchLyapP`. -/
theorem benchLyapP_quad_bounds (v : EuclideanSpace ℝ (Fin 2)) :
    (1 / 3 : ℝ) * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq benchLyapP v ∧
      Optimization.weightedNormSq benchLyapP v ≤ (4 / 3 : ℝ) * ‖v‖ ^ 2 := by
  have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq_abs]
  have hquad : Optimization.weightedNormSq benchLyapP v =
      (v 0) ^ 2 + (2 / 3 : ℝ) * v 0 * v 1 + (2 / 3 : ℝ) * (v 1) ^ 2 := by
    rw [Optimization.weightedNormSq_eq_sum, Fin.sum_univ_two]
    simp [benchLyapP_def, Fin.sum_univ_two]; ring
  rw [hnorm, hquad]
  constructor
  · nlinarith [sq_nonneg (v 0 + (1 / 2 : ℝ) * v 1), sq_nonneg (v 1)]
  · nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]

/-- Quadratic lower bound `2 ‖v‖^2 ≤ vᵀ Q_L v` for `benchLyapQ`. -/
theorem benchLyapQ_quad_lower (v : EuclideanSpace ℝ (Fin 2)) :
    (2 : ℝ) * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq benchLyapQ v := by
  rw [benchLyapQ_def, Optimization.weightedNormSq_smul_matrix, Optimization.weightedNormSq_one]

/-- `benchLyapP` and `benchLyapQ` certify `IsHurwitzLyapunov benchAm benchLyapP benchLyapQ`. -/
theorem bench_isHurwitzLyapunov : IsHurwitzLyapunov benchAm benchLyapP benchLyapQ := by
  have hPsymm : benchLyapP.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [benchLyapP_def]
  have hQsymm : benchLyapQ.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [benchLyapQ_def]
  have hPpos : benchLyapP.PosDef := by
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [benchLyapP_def]
    · have hquad : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * benchLyapP i j * xj) =
          (v 0) ^ 2 + (2 / 3 : ℝ) * v 0 * v 1 + (2 / 3 : ℝ) * (v 1) ^ 2 := by
        rw [Finsupp.sum_fintype _ _
          (fun _ ↦ by simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])]
        have hinner :
            (∑ i : Fin 2, v.sum fun j xj ↦ star (v i) * benchLyapP i j * xj) =
              ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * benchLyapP i j * v j :=
          Finset.sum_congr rfl fun i _ ↦
            Finsupp.sum_fintype _ _ (fun _ ↦ by simp only [mul_zero])
        have h00 : benchLyapP 0 0 = 1 := rfl
        have h01 : benchLyapP 0 1 = 1 / 3 := rfl
        have h10 : benchLyapP 1 0 = 1 / 3 := rfl
        have h11 : benchLyapP 1 1 = 2 / 3 := rfl
        rw [hinner]
        simp only [Fin.sum_univ_two, star_trivial, h00, h01, h10, h11]
        ring
      rw [hquad]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! hzero
        exact hv (Finsupp.ext fun i ↦ by fin_cases i <;> simp [hzero.1, hzero.2])
      rcases hne with h0 | h1
      · have hsq0 : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (v 0 + (1 / 2 : ℝ) * v 1), sq_nonneg (v 1)]
      · have hsq1 : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (v 0 + (1 / 2 : ℝ) * v 1)]
  have hQpos : benchLyapQ.PosDef := by
    rw [benchLyapQ_def]; exact Matrix.PosDef.one.smul (by norm_num)
  have hlyap : benchAmᵀ * benchLyapP + benchLyapP * benchAm = -benchLyapQ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benchAm_def, benchLyapP_def, benchLyapQ_def, Matrix.mul_apply,
        Fin.sum_univ_two, Function.swap] <;>
      norm_num
  exact ⟨hPsymm, hPpos, hQsymm, hQpos, hlyap⟩

/-- Full column rank lower bound `1 * ‖v‖ ≤ ‖benchBp v‖`. -/
theorem benchBp_fullColumnRank (v : EuclideanSpace ℝ (Fin 2)) :
    (1 : ℝ) * ‖v‖ ≤ ‖benchBp.toEuclideanLin v‖ := by
  simp [benchBp_def]

/-- Squared Frobenius norm of `benchThetaTrue` is `17` and initial error is `17 / 25`. -/
theorem frobNormSq_benchThetaTrue_and_init :
    frobNormSq benchThetaTrue = 17 ∧
      frobNormSq (benchThetaInit - benchThetaTrue) = 17 / 25 := by
  have h00 : benchThetaTrue 0 0 = -2 := rfl
  have h01 : benchThetaTrue 0 1 = 0 := rfl
  have h02 : benchThetaTrue 0 2 = 1 := rfl
  have h03 : benchThetaTrue 0 3 = 0 := rfl
  have h04 : benchThetaTrue 0 4 = 1 := rfl
  have h05 : benchThetaTrue 0 5 = 0 := rfl
  have h10 : benchThetaTrue 1 0 = 0 := rfl
  have h11 : benchThetaTrue 1 1 = -3 := rfl
  have h12 : benchThetaTrue 1 2 = 0 := rfl
  have h13 : benchThetaTrue 1 3 = 1 := rfl
  have h14 : benchThetaTrue 1 4 = 0 := rfl
  have h15 : benchThetaTrue 1 5 = 1 := rfl
  have htrue : frobNormSq benchThetaTrue = 17 := by
    rw [frobNormSq_def, Fin.sum_univ_two, Fin.sum_univ_six, Fin.sum_univ_six,
      h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15]
    norm_num
  have hdiff : benchThetaInit - benchThetaTrue = (-(1 / 5 : ℝ)) • benchThetaTrue := by
    ext i j; simp [benchThetaInit_def]; ring
  refine ⟨htrue, ?_⟩
  rw [hdiff]
  simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [← frobNormSq_def, htrue]
  norm_num

/-! ### Part 2: 7-Frequency Exogenous Signal and Persistent Excitation -/

/-- Section V 7-frequency sinusoidal reference signal `x_d(t)`. -/
noncomputable def benchXd (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin t + Real.sin (3 * t) + Real.sin (5 * t) + Real.sin (7 * t),
     Real.sin (2 * t) + Real.sin (4 * t) + Real.sin (6 * t)]

/-- Definitional unfolding of `benchXd`. -/
theorem benchXd_def (t : ℝ) :
    benchXd t =
      !₂[Real.sin t + Real.sin (3 * t) + Real.sin (5 * t) + Real.sin (7 * t),
         Real.sin (2 * t) + Real.sin (4 * t) + Real.sin (6 * t)] :=
  rfl

/-- Exact time derivative `dx_d(t)` of `benchXd`. -/
noncomputable def benchXdDeriv (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t + 3 * Real.cos (3 * t) + 5 * Real.cos (5 * t) + 7 * Real.cos (7 * t),
     2 * Real.cos (2 * t) + 4 * Real.cos (4 * t) + 6 * Real.cos (6 * t)]

/-- Definitional unfolding of `benchXdDeriv`. -/
theorem benchXdDeriv_def (t : ℝ) :
    benchXdDeriv t =
      !₂[Real.cos t + 3 * Real.cos (3 * t) + 5 * Real.cos (5 * t) + 7 * Real.cos (7 * t),
         2 * Real.cos (2 * t) + 4 * Real.cos (4 * t) + 6 * Real.cos (6 * t)] :=
  rfl

private lemma hasDerivAt_sin_nat_mul (k : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (k * s)) (k * Real.cos (k * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (k * t)).comp t ((hasDerivAt_id t).const_mul k)

private lemma hasDerivAt_cos_nat_mul (k : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (k * s)) (-(k * Real.sin (k * t))) t := by
  have h := (Real.hasDerivAt_cos (k * t)).comp t ((hasDerivAt_id t).const_mul k)
  dsimp only [Function.comp_def] at h
  convert h using 1
  ring

/-- Differentiability of `benchXd` with exact derivative `benchXdDeriv`. -/
theorem hasDerivAt_benchXd (t : ℝ) : HasDerivAt benchXd (benchXdDeriv t) t := by
  have hd0 : HasDerivAt (fun s ↦ (benchXd s) 0) ((benchXdDeriv t) 0) t := by
    have h1 : HasDerivAt (fun s ↦ Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
    have h3 := hasDerivAt_sin_nat_mul 3 t
    have h5 := hasDerivAt_sin_nat_mul 5 t
    have h7 := hasDerivAt_sin_nat_mul 7 t
    refine (((h1.add h3).add h5).add h7).congr_deriv ?_
    simp [benchXdDeriv_def]
  have hd1 : HasDerivAt (fun s ↦ (benchXd s) 1) ((benchXdDeriv t) 1) t := by
    have h2 := hasDerivAt_sin_nat_mul 2 t
    have h4 := hasDerivAt_sin_nat_mul 4 t
    have h6 := hasDerivAt_sin_nat_mul 6 t
    refine ((h2.add h4).add h6).congr_deriv ?_
    simp [benchXdDeriv_def]
  have hpi : HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ) (benchXd s))
      (EuclideanSpace.equiv (Fin 2) ℝ (benchXdDeriv t)) t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hd0
    · exact hd1
  have hfin := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
  refine hfin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)
  simp [EuclideanSpace.equiv]

/-- Uniform Euclidean norm bound `‖benchXd t‖ ≤ 5`. -/
theorem norm_benchXd_le (t : ℝ) : ‖benchXd t‖ ≤ 5 := by
  have h0 : |(benchXd t) 0| ≤ 4 := by
    simp only [benchXd_def, Matrix.cons_val_zero]
    have h := abs_add_le (Real.sin t + Real.sin (3 * t) + Real.sin (5 * t)) (Real.sin (7 * t))
    have h1 := abs_add_le (Real.sin t + Real.sin (3 * t)) (Real.sin (5 * t))
    have h2 := abs_add_le (Real.sin t) (Real.sin (3 * t))
    linarith [Real.abs_sin_le_one t, Real.abs_sin_le_one (3 * t),
      Real.abs_sin_le_one (5 * t), Real.abs_sin_le_one (7 * t)]
  have h1 : |(benchXd t) 1| ≤ 3 := by
    simp only [benchXd_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    have ha := abs_add_le (Real.sin (2 * t) + Real.sin (4 * t)) (Real.sin (6 * t))
    have hb := abs_add_le (Real.sin (2 * t)) (Real.sin (4 * t))
    linarith [Real.abs_sin_le_one (2 * t), Real.abs_sin_le_one (4 * t),
      Real.abs_sin_le_one (6 * t)]
  have hsq : ‖benchXd t‖ ^ 2 ≤ 5 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg ((benchXd t) 0), abs_nonneg ((benchXd t) 1)]
  nlinarith [norm_nonneg (benchXd t)]

/-- Uniform Euclidean norm bound `‖benchXdDeriv t‖ ≤ 20`. -/
theorem norm_benchXdDeriv_le (t : ℝ) : ‖benchXdDeriv t‖ ≤ 20 := by
  have h0 : |(benchXdDeriv t) 0| ≤ 16 := by
    simp only [benchXdDeriv_def, Matrix.cons_val_zero]
    have ha := abs_add_le
      (Real.cos t + 3 * Real.cos (3 * t) + 5 * Real.cos (5 * t)) (7 * Real.cos (7 * t))
    have hb := abs_add_le (Real.cos t + 3 * Real.cos (3 * t)) (5 * Real.cos (5 * t))
    have hc := abs_add_le (Real.cos t) (3 * Real.cos (3 * t))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hc
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at hb
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at ha
    linarith [Real.abs_cos_le_one t, Real.abs_cos_le_one (3 * t),
      Real.abs_cos_le_one (5 * t), Real.abs_cos_le_one (7 * t)]
  have h1 : |(benchXdDeriv t) 1| ≤ 12 := by
    simp only [benchXdDeriv_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    have ha := abs_add_le
      (2 * Real.cos (2 * t) + 4 * Real.cos (4 * t)) (6 * Real.cos (6 * t))
    have hb := abs_add_le (2 * Real.cos (2 * t)) (4 * Real.cos (4 * t))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hb
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at ha
    linarith [Real.abs_cos_le_one (2 * t), Real.abs_cos_le_one (4 * t),
      Real.abs_cos_le_one (6 * t)]
  have hsq : ‖benchXdDeriv t‖ ^ 2 ≤ 20 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg ((benchXdDeriv t) 0), abs_nonneg ((benchXdDeriv t) 1)]
  nlinarith [norm_nonneg (benchXdDeriv t)]

/-- Section V feedforward reference input `r(t) = (B_mᵀ B_m)⁻¹ B_mᵀ (-A_m x_d(t) + dx_d(t))`. -/
noncomputable def benchRefInput (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  referenceInput benchAm benchBm (benchXd t) (benchXdDeriv t)

/-- Definitional unfolding of `benchRefInput`. -/
theorem benchRefInput_def (t : ℝ) :
    benchRefInput t = referenceInput benchAm benchBm (benchXd t) (benchXdDeriv t) :=
  rfl

/-- Exact cancellation `B_m r(t) = -A_m x_d(t) + dx_d(t)` for Section V. -/
theorem bench_refSystem_apply (t : ℝ) :
    benchBm.toEuclideanLin (benchRefInput t) =
      -(benchAm.toEuclideanLin (benchXd t)) + benchXdDeriv t := by
  have hBm : benchBm = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  simp [benchRefInput_def, referenceInput_def, hBm]

/-- Uniform norm bound `‖benchRefInput t‖ ≤ 35`. -/
theorem norm_benchRefInput_le (t : ℝ) : ‖benchRefInput t‖ ≤ 35 := by
  have hBm : benchBm = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  have h1 : benchRefInput t = -(benchAm.toEuclideanLin (benchXd t)) + benchXdDeriv t := by
    simpa [hBm] using bench_refSystem_apply t
  have hAm_le : ‖matCLM benchAm‖ ≤ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖matCLM benchAm v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, benchAm_def, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [norm_nonneg (matCLM benchAm v), norm_nonneg v]
  rw [h1]
  have hn := (norm_add_le _ _).trans (add_le_add
    ((norm_neg _).le.trans ((norm_toEuclideanLin_le benchAm (benchXd t)).trans
      (mul_le_mul hAm_le (norm_benchXd_le t) (norm_nonneg _) (by norm_num))))
    (norm_benchXdDeriv_le t))
  linarith

/-- Stacked 4-dimensional reference regressor `[x_d(t)ᵀ, r(t)ᵀ]ᵀ`. -/
noncomputable def benchRefRegressor (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(benchXd t) 0, (benchXd t) 1, (benchRefInput t) 0, (benchRefInput t) 1]

/-- Definitional unfolding of `benchRefRegressor`. -/
theorem benchRefRegressor_def (t : ℝ) :
    benchRefRegressor t =
      !₂[(benchXd t) 0, (benchXd t) 1, (benchRefInput t) 0, (benchRefInput t) 1] :=
  rfl

private lemma integral_sin_int_mul_two_pi (n : ℤ) (hn : n ≠ 0) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), Real.sin ((n : ℝ) * x) = 0 := by
  have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u) hnr
    (a := t) (b := t + 2 * Real.pi)
  rw [hcomp, integral_sin]
  have hper : Real.cos ((n : ℝ) * (t + 2 * Real.pi)) = Real.cos ((n : ℝ) * t) := by
    have heq : (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℝ) * (2 * Real.pi) := by ring
    rw [heq]; exact Real.cos_add_int_mul_two_pi ((n : ℝ) * t) n
  rw [hper, sub_self, smul_zero]

private lemma integral_cos_int_mul_two_pi (n : ℤ) (hn : n ≠ 0) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), Real.cos ((n : ℝ) * x) = 0 := by
  have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) hnr
    (a := t) (b := t + 2 * Real.pi)
  rw [hcomp, integral_cos]
  have hper : Real.sin ((n : ℝ) * (t + 2 * Real.pi)) = Real.sin ((n : ℝ) * t) := by
    have heq : (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℝ) * (2 * Real.pi) := by ring
    rw [heq]; exact Real.sin_add_int_mul_two_pi ((n : ℝ) * t) n
  rw [hper, sub_self, smul_zero]

private lemma integral_sin_nat_sq_two_pi (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), Real.sin ((n : ℝ) * x) ^ 2 = Real.pi := by
  have hfn : (fun x ↦ Real.sin ((n : ℝ) * x) ^ 2) =
      fun x ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (((2 * (n : ℤ) : ℤ) : ℝ) * x) := by
    ext x
    have hcos := Real.cos_two_mul ((n : ℝ) * x)
    have hsq := Real.sin_sq_add_cos_sq ((n : ℝ) * x)
    push_cast
    have harg : 2 * ((n : ℝ) * x) = 2 * (n : ℝ) * x := by ring
    rw [harg] at hcos
    linarith
  have hint : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos (((2 * (n : ℤ) : ℤ) : ℝ) * x))
      volume t (t + 2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _).const_mul _
  rw [hfn, intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_two_pi (2 * (n : ℤ)) (by omega) t]
  simp only [add_sub_cancel_left, smul_eq_mul, mul_zero, sub_zero]
  ring

private lemma integral_cos_nat_sq_two_pi (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), Real.cos ((n : ℝ) * x) ^ 2 = Real.pi := by
  have hfn : (fun x ↦ Real.cos ((n : ℝ) * x) ^ 2) =
      fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * (n : ℤ) : ℤ) : ℝ) * x) := by
    ext x
    have hcos := Real.cos_two_mul ((n : ℝ) * x)
    push_cast
    have harg : 2 * ((n : ℝ) * x) = 2 * (n : ℝ) * x := by ring
    rw [harg] at hcos
    linarith
  have hint : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos (((2 * (n : ℤ) : ℤ) : ℝ) * x))
      volume t (t + 2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _).const_mul _
  rw [hfn, intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_two_pi (2 * (n : ℤ)) (by omega) t]
  simp only [add_sub_cancel_left, smul_eq_mul, mul_zero, add_zero]
  ring

private lemma integral_sin_mul_sin_two_pi {m n : ℕ} (hmn : m ≠ n) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) = 0 := by
  have hfn : (fun x ↦ Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) =
      fun x ↦ (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x) -
        (1 / 2 : ℝ) * Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * x) := by
    ext x
    have h := Real.two_mul_sin_mul_sin ((m : ℝ) * x) ((n : ℝ) * x)
    push_cast
    have ha : ((m : ℝ) - (n : ℝ)) * x = (m : ℝ) * x - (n : ℝ) * x := by ring
    have hb : ((m : ℝ) + (n : ℝ)) * x = (m : ℝ) * x + (n : ℝ) * x := by ring
    rw [ha, hb]; linarith
  have hint1 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x))
      volume t (t + 2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _).const_mul _
  have hint2 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * x))
      volume t (t + 2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _).const_mul _
  rw [hfn, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_int_mul_two_pi ((m : ℤ) - (n : ℤ)) (by omega) t,
    integral_cos_int_mul_two_pi ((m : ℤ) + (n : ℤ)) (by omega) t]
  ring

private lemma integral_cos_mul_cos_two_pi {m n : ℕ} (hmn : m ≠ n) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) = 0 := by
  have hfn : (fun x ↦ Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) =
      fun x ↦ (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x) +
        (1 / 2 : ℝ) * Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * x) := by
    ext x
    have h := Real.two_mul_cos_mul_cos ((m : ℝ) * x) ((n : ℝ) * x)
    push_cast
    have ha : ((m : ℝ) - (n : ℝ)) * x = (m : ℝ) * x - (n : ℝ) * x := by ring
    have hb : ((m : ℝ) + (n : ℝ)) * x = (m : ℝ) * x + (n : ℝ) * x := by ring
    rw [ha, hb]; linarith
  have hint1 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x))
      volume t (t + 2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _).const_mul _
  have hint2 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * x))
      volume t (t + 2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _).const_mul _
  rw [hfn, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_int_mul_two_pi ((m : ℤ) - (n : ℤ)) (by omega) t,
    integral_cos_int_mul_two_pi ((m : ℤ) + (n : ℤ)) (by omega) t]
  ring

private lemma integral_sin_mul_cos_two_pi {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), Real.sin ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) = 0 := by
  have hfn : (fun x ↦ Real.sin ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) =
      fun x ↦ (1 / 2 : ℝ) * Real.sin ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x) +
        (1 / 2 : ℝ) * Real.sin ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * x) := by
    ext x
    have h := Real.two_mul_sin_mul_cos ((m : ℝ) * x) ((n : ℝ) * x)
    push_cast
    have ha : ((m : ℝ) - (n : ℝ)) * x = (m : ℝ) * x - (n : ℝ) * x := by ring
    have hb : ((m : ℝ) + (n : ℝ)) * x = (m : ℝ) * x + (n : ℝ) * x := by ring
    rw [ha, hb]; linarith
  have hint1 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.sin ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x))
      volume t (t + 2 * Real.pi) :=
    ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _).const_mul _
  have hint2 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * Real.sin ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * x))
      volume t (t + 2 * Real.pi) :=
    ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _).const_mul _
  rw [hfn, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sin_int_mul_two_pi ((m : ℤ) + (n : ℤ)) (by positivity) t]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [integral_sin_int_mul_two_pi ((m : ℤ) - (n : ℤ)) (by omega) t]; ring

private noncomputable def trigMode (j : Fin 14) (x : ℝ) : ℝ :=
  if j.val < 7 then Real.sin (((j.val + 1 : ℕ) : ℝ) * x)
  else Real.cos (((j.val - 6 : ℕ) : ℝ) * x)

private lemma continuous_trigMode (j : Fin 14) : Continuous (trigMode j) := by
  by_cases hj : j.val < 7
  · have heq : trigMode j = fun x ↦ Real.sin (((j.val + 1 : ℕ) : ℝ) * x) := by
      ext x; simp [trigMode, hj]
    rw [heq]; exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  · have heq : trigMode j = fun x ↦ Real.cos (((j.val - 6 : ℕ) : ℝ) * x) := by
      ext x; simp [trigMode, hj]
    rw [heq]; exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma integral_trigMode_mul_self (j : Fin 14) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), trigMode j x * trigMode j x = Real.pi := by
  simp only [trigMode]; split_ifs
  · simpa [sq] using integral_sin_nat_sq_two_pi (j.val + 1) (by omega) t
  · simpa [sq] using integral_cos_nat_sq_two_pi (j.val - 6) (by omega) t

private lemma integral_trigMode_mul_of_ne {i j : Fin 14} (hij : i ≠ j) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), trigMode i x * trigMode j x = 0 := by
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
  by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
  · simp only [trigMode, hi, hj, ↓reduceIte]
    exact integral_sin_mul_sin_two_pi (by omega) t
  · simp only [trigMode, hi, hj, ↓reduceIte]
    exact integral_sin_mul_cos_two_pi (by omega) (by omega) t
  · simp only [trigMode, hi, hj, ↓reduceIte]
    simp_rw [mul_comm (Real.cos _)]
    exact integral_sin_mul_cos_two_pi (by omega) (by omega) t
  · simp only [trigMode, hi, hj, ↓reduceIte]
    exact integral_cos_mul_cos_two_pi (by omega) t

private lemma intervalIntegral_finset_sum_bench {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_apply] at hadd
    rw [hadd, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma parseval_trigMode_two_pi (c : Fin 14 → ℝ) (t : ℝ) :
    ∫ x in t..(t + 2 * Real.pi), (∑ j : Fin 14, c j * trigMode j x) ^ 2 =
      Real.pi * ∑ j : Fin 14, c j ^ 2 := by
  have hint : ∀ i j : Fin 14,
      IntervalIntegrable (fun x ↦ (c i * c j) * (trigMode i x * trigMode j x))
        volume t (t + 2 * Real.pi) := fun i j ↦
    (((continuous_trigMode i).mul (continuous_trigMode j)).intervalIntegrable _ _).const_mul _
  have hexp : (fun x ↦ (∑ j : Fin 14, c j * trigMode j x) ^ 2) =
      fun x ↦ ∑ i : Fin 14, ∑ j : Fin 14, (c i * c j) * (trigMode i x * trigMode j x) := by
    ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  have hout := intervalIntegral_finset_sum_bench (Finset.univ : Finset (Fin 14))
    (f := fun i x ↦ ∑ j : Fin 14, (c i * c j) * (trigMode i x * trigMode j x))
    fun i _ ↦ IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
  rw [hout]
  have hdiag : ∀ i : Fin 14,
      (∫ x in t..(t + 2 * Real.pi), ∑ j : Fin 14, (c i * c j) * (trigMode i x * trigMode j x)) =
        Real.pi * c i ^ 2 := fun i ↦ by
    have hin := intervalIntegral_finset_sum_bench (Finset.univ : Finset (Fin 14))
      (f := fun j x ↦ (c i * c j) * (trigMode i x * trigMode j x)) fun j _ ↦ hint i j
    rw [hin, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [intervalIntegral.integral_const_mul, integral_trigMode_mul_of_ne hji.symm t, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
      intervalIntegral.integral_const_mul, integral_trigMode_mul_self i t]
    ring
  simp_rw [hdiag, ← Finset.mul_sum]

private noncomputable def benchRefCoeffs (ω : EuclideanSpace ℝ (Fin 4)) (j : Fin 14) : ℝ :=
  match j.val with
  | 0 | 2 | 4 | 6 => ω 0 + ω 2
  | 1 | 3 | 5 => ω 1 - ω 2 + 2 * ω 3
  | 7 => ω 2
  | 8 => 2 * ω 3
  | 9 => 3 * ω 2
  | 10 => 4 * ω 3
  | 11 => 5 * ω 2
  | 12 => 6 * ω 3
  | _ => 7 * ω 2

private lemma sum_fin_14 (f : Fin 14 → ℝ) :
    ∑ j : Fin 14, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private lemma inner_benchRefRegressor_eq_sum (t : ℝ) (ω : EuclideanSpace ℝ (Fin 4)) :
    ⟪benchRefRegressor t, ω⟫_ℝ = ∑ j : Fin 14, benchRefCoeffs ω j * trigMode j t := by
  have hBm : benchBm = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  have hr0 : (benchRefInput t) 0 = (benchXd t) 0 - (benchXd t) 1 + (benchXdDeriv t) 0 := by
    simp [benchRefInput_def, referenceInput_def, hBm, benchAm_def, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hr1 : (benchRefInput t) 1 = 2 * (benchXd t) 1 + (benchXdDeriv t) 1 := by
    simp [benchRefInput_def, referenceInput_def, hBm, benchAm_def, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ht0 : trigMode 0 t = Real.sin t := by simp [trigMode]
  have ht1 : trigMode 1 t = Real.sin (2 * t) := by simp [trigMode]
  have ht2 : trigMode 2 t = Real.sin (3 * t) := by simp [trigMode]
  have ht3 : trigMode 3 t = Real.sin (4 * t) := by simp [trigMode]
  have ht4 : trigMode 4 t = Real.sin (5 * t) := by simp [trigMode]
  have ht5 : trigMode 5 t = Real.sin (6 * t) := by simp [trigMode]
  have ht6 : trigMode 6 t = Real.sin (7 * t) := by simp [trigMode]
  have ht7 : trigMode 7 t = Real.cos t := by simp [trigMode]
  have ht8 : trigMode 8 t = Real.cos (2 * t) := by simp [trigMode]
  have ht9 : trigMode 9 t = Real.cos (3 * t) := by simp [trigMode]
  have ht10 : trigMode 10 t = Real.cos (4 * t) := by simp [trigMode]
  have ht11 : trigMode 11 t = Real.cos (5 * t) := by simp [trigMode]
  have ht12 : trigMode 12 t = Real.cos (6 * t) := by simp [trigMode]
  have ht13 : trigMode 13 t = Real.cos (7 * t) := by simp [trigMode]
  have hc0 : benchRefCoeffs ω 0 = ω 0 + ω 2 := rfl
  have hc1 : benchRefCoeffs ω 1 = ω 1 - ω 2 + 2 * ω 3 := rfl
  have hc2 : benchRefCoeffs ω 2 = ω 0 + ω 2 := rfl
  have hc3 : benchRefCoeffs ω 3 = ω 1 - ω 2 + 2 * ω 3 := rfl
  have hc4 : benchRefCoeffs ω 4 = ω 0 + ω 2 := rfl
  have hc5 : benchRefCoeffs ω 5 = ω 1 - ω 2 + 2 * ω 3 := rfl
  have hc6 : benchRefCoeffs ω 6 = ω 0 + ω 2 := rfl
  have hc7 : benchRefCoeffs ω 7 = ω 2 := rfl
  have hc8 : benchRefCoeffs ω 8 = 2 * ω 3 := rfl
  have hc9 : benchRefCoeffs ω 9 = 3 * ω 2 := rfl
  have hc10 : benchRefCoeffs ω 10 = 4 * ω 3 := rfl
  have hc11 : benchRefCoeffs ω 11 = 5 * ω 2 := rfl
  have hc12 : benchRefCoeffs ω 12 = 6 * ω 3 := rfl
  have hc13 : benchRefCoeffs ω 13 = 7 * ω 2 := rfl
  have hreg0 : (benchRefRegressor t) 0 = (benchXd t) 0 := rfl
  have hreg1 : (benchRefRegressor t) 1 = (benchXd t) 1 := rfl
  have hreg2 : (benchRefRegressor t) 2 = (benchRefInput t) 0 := rfl
  have hreg3 : (benchRefRegressor t) 3 = (benchRefInput t) 1 := rfl
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, hreg0, hreg1, hreg2, hreg3, hr0, hr1,
    benchXd_def, benchXdDeriv_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sum_fin_14, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]
  ring

/-- **Persistent excitation of the 7-frequency Section V reference regressor** (`Definition 1`):
`IsPersistentlyExciting 0 benchRefRegressor` with period `T = 2 π` and excitation level `α = π`. -/
theorem benchRefRegressor_isPersistentlyExciting : IsPersistentlyExciting 0 benchRefRegressor := by
  rw [isPersistentlyExciting_def]
  refine ⟨45, by norm_num, fun t _ ↦ ?_, 2 * Real.pi, by positivity, Real.pi, Real.pi_pos,
    fun t _ ω ↦ ?_⟩
  · have hsq : ‖benchRefRegressor t‖ ^ 2 ≤ 45 ^ 2 := by
      have hreg0 : (benchRefRegressor t) 0 = (benchXd t) 0 := rfl
      have hreg1 : (benchRefRegressor t) 1 = (benchXd t) 1 := rfl
      have hreg2 : (benchRefRegressor t) 2 = (benchRefInput t) 0 := rfl
      have hreg3 : (benchRefRegressor t) 3 = (benchRefInput t) 1 := rfl
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, hreg0, hreg1, hreg2, hreg3]
      have hxd : ((benchXd t) 0) ^ 2 + ((benchXd t) 1) ^ 2 = ‖benchXd t‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hri : ((benchRefInput t) 0) ^ 2 + ((benchRefInput t) 1) ^ 2 = ‖benchRefInput t‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h1 : ‖benchXd t‖ ^ 2 ≤ 5 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_benchXd_le t) 2
      have h2 : ‖benchRefInput t‖ ^ 2 ≤ 35 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_benchRefInput_le t) 2
      nlinarith
    nlinarith [norm_nonneg (benchRefRegressor t)]
  · have hfn : (fun τ ↦ ⟪benchRefRegressor τ, ω⟫_ℝ ^ 2) =
        fun τ ↦ (∑ j : Fin 14, benchRefCoeffs ω j * trigMode j τ) ^ 2 := by
      ext τ; rw [inner_benchRefRegressor_eq_sum]
    rw [hfn, parseval_trigMode_two_pi]
    have hsum_ge : ‖ω‖ ^ 2 ≤ ∑ j : Fin 14, benchRefCoeffs ω j ^ 2 := by
      have hc0 : benchRefCoeffs ω 0 = ω 0 + ω 2 := rfl
      have hc1 : benchRefCoeffs ω 1 = ω 1 - ω 2 + 2 * ω 3 := rfl
      have hc2 : benchRefCoeffs ω 2 = ω 0 + ω 2 := rfl
      have hc3 : benchRefCoeffs ω 3 = ω 1 - ω 2 + 2 * ω 3 := rfl
      have hc4 : benchRefCoeffs ω 4 = ω 0 + ω 2 := rfl
      have hc5 : benchRefCoeffs ω 5 = ω 1 - ω 2 + 2 * ω 3 := rfl
      have hc6 : benchRefCoeffs ω 6 = ω 0 + ω 2 := rfl
      have hc7 : benchRefCoeffs ω 7 = ω 2 := rfl
      have hc8 : benchRefCoeffs ω 8 = 2 * ω 3 := rfl
      have hc9 : benchRefCoeffs ω 9 = 3 * ω 2 := rfl
      have hc10 : benchRefCoeffs ω 10 = 4 * ω 3 := rfl
      have hc11 : benchRefCoeffs ω 11 = 5 * ω 2 := rfl
      have hc12 : benchRefCoeffs ω 12 = 6 * ω 3 := rfl
      have hc13 : benchRefCoeffs ω 13 = 7 * ω 2 := rfl
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, sum_fin_14,
        hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (ω 0 + 4 * ω 2), sq_nonneg (ω 1 - 3 * ω 2 + 6 * ω 3),
        sq_nonneg (4 * ω 2 + ω 3), sq_nonneg (ω 0), sq_nonneg (ω 1),
        sq_nonneg (ω 2), sq_nonneg (ω 3)]
    nlinarith [Real.pi_pos]

private noncomputable def stdBasis4 (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ if i = k then (1 : ℝ) else 0

private lemma inner_stdBasis4 (v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    ⟪v, stdBasis4 k⟫_ℝ = v k := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases k <;> simp [stdBasis4]

private lemma benchRefCoeffs_le_seven (ω : EuclideanSpace ℝ (Fin 4))
    (hω : ∀ i : Fin 4, |ω i| ≤ 1) (j : Fin 14) :
    |benchRefCoeffs ω j| ≤ 7 := by
  have h0 := abs_le.mp (hω 0)
  have h1 := abs_le.mp (hω 1)
  have h2 := abs_le.mp (hω 2)
  have h3 := abs_le.mp (hω 3)
  fin_cases j <;> simp only [benchRefCoeffs] <;> rw [abs_le] <;> constructor <;> linarith

private lemma benchRefCoeffs_stdBasis4_le (k : Fin 4) (j : Fin 14) :
    |benchRefCoeffs (stdBasis4 k) j| ≤ 7 := by
  refine benchRefCoeffs_le_seven (stdBasis4 k) (fun i ↦ ?_) j
  simp only [stdBasis4, WithLp.ofLp_toLp]
  split_ifs <;> norm_num

private noncomputable def trigModeDeriv (j : Fin 14) (t : ℝ) : ℝ :=
  if j.val < 7 then ((j.val + 1 : ℕ) : ℝ) * Real.cos (((j.val + 1 : ℕ) : ℝ) * t)
  else -(((j.val - 6 : ℕ) : ℝ) * Real.sin (((j.val - 6 : ℕ) : ℝ) * t))

private lemma hasDerivAt_trigMode (j : Fin 14) (t : ℝ) :
    HasDerivAt (trigMode j) (trigModeDeriv j t) t ∧ |trigModeDeriv j t| ≤ 7 := by
  by_cases hj : j.val < 7
  · have heq : trigMode j = fun s ↦ Real.sin (((j.val + 1 : ℕ) : ℝ) * s) := by
      ext s; simp [trigMode, hj]
    have hder : trigModeDeriv j t =
        ((j.val + 1 : ℕ) : ℝ) * Real.cos (((j.val + 1 : ℕ) : ℝ) * t) := by
      simp [trigModeDeriv, hj]
    rw [heq, hder]
    refine ⟨hasDerivAt_sin_nat_mul _ t, ?_⟩
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hk : ((j.val + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show j.val + 1 ≤ 7 by omega)
    nlinarith [Real.abs_cos_le_one (((j.val + 1 : ℕ) : ℝ) * t)]
  · have heq : trigMode j = fun s ↦ Real.cos (((j.val - 6 : ℕ) : ℝ) * s) := by
      ext s; simp [trigMode, hj]
    have hder : trigModeDeriv j t =
        -(((j.val - 6 : ℕ) : ℝ) * Real.sin (((j.val - 6 : ℕ) : ℝ) * t)) := by
      simp [trigModeDeriv, hj]
    rw [heq, hder]
    refine ⟨hasDerivAt_cos_nat_mul _ t, ?_⟩
    rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hk : ((j.val - 6 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show j.val - 6 ≤ 7 by omega)
    nlinarith [Real.abs_sin_le_one (((j.val - 6 : ℕ) : ℝ) * t)]

private noncomputable def benchRefRegressorDeriv (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 ↦
    ∑ j : Fin 14, benchRefCoeffs (stdBasis4 k) j * trigModeDeriv j t

private lemma hasDerivAt_benchRefRegressor (t : ℝ) :
    HasDerivAt benchRefRegressor (benchRefRegressorDeriv t) t ∧
      ‖benchRefRegressorDeriv t‖ ≤ 1400 := by
  have hpi : HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin 4) ℝ) (benchRefRegressor s))
      (EuclideanSpace.equiv (Fin 4) ℝ (benchRefRegressorDeriv t)) t := by
    rw [hasDerivAt_pi]; intro k
    change HasDerivAt (fun s ↦ (benchRefRegressor s) k) (benchRefRegressorDeriv t k) t
    have heq : (fun s ↦ (benchRefRegressor s) k) =
        fun s ↦ ∑ j : Fin 14, benchRefCoeffs (stdBasis4 k) j * trigMode j s := by
      ext s
      rw [← inner_stdBasis4 (benchRefRegressor s) k, inner_benchRefRegressor_eq_sum]
    rw [heq]
    exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_trigMode j t).1.const_mul _
  have hfin := (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
  refine ⟨hfin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl), ?_⟩
  have hk_le : ∀ k : Fin 4, |benchRefRegressorDeriv t k| ≤ 700 := fun k ↦ by
    have hk_eq : benchRefRegressorDeriv t k =
        ∑ j : Fin 14, benchRefCoeffs (stdBasis4 k) j * trigModeDeriv j t := rfl
    rw [hk_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le :
        (∑ j : Fin 14, |benchRefCoeffs (stdBasis4 k) j * trigModeDeriv j t|) ≤
          ∑ _ : Fin 14, (7 : ℝ) * 7 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (benchRefCoeffs_stdBasis4_le k j) (hasDerivAt_trigMode j t).2
        (abs_nonneg _) (by norm_num)
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsq : ‖benchRefRegressorDeriv t‖ ^ 2 ≤ 1400 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs]
    nlinarith [hk_le 0, hk_le 1, hk_le 2, hk_le 3,
      abs_nonneg (benchRefRegressorDeriv t 0), abs_nonneg (benchRefRegressorDeriv t 1),
      abs_nonneg (benchRefRegressorDeriv t 2), abs_nonneg (benchRefRegressorDeriv t 3)]
  nlinarith [norm_nonneg (benchRefRegressorDeriv t)]

/-- Subinterval persistent excitation (`Definition 2`) of `benchRefRegressor`. -/
theorem benchRefRegressor_isPersistentlyExcitingSubinterval :
    IsPersistentlyExcitingSubinterval 0 benchRefRegressor :=
  (isPersistentlyExciting_iff_subinterval
    (fun t _ ↦ hasDerivAt_benchRefRegressor t)).mp benchRefRegressor_isPersistentlyExciting

/-! ### Part 3: Joint Non-Vacuity Synthesis on the Concrete Section V Benchmark -/

/-- Joint non-vacuity of the constrained LQT projection (`Corollary 1`) and MPC quadratic
optimality gap (`mpc_optGap_le_sq`) on the Section V `Fin 2` benchmark. -/
theorem bench_constrainedLQT_and_mpc_gap :
    Optimization.weightedProj (admissibleBall 2 benchUmax) benchR = ballSat benchUmax ∧
      ballSat benchUmax !₂[(10 : ℝ), 0] = !₂[(8 : ℝ), 0] ∧
      ∀ {Q_f : Matrix (Fin 2) (Fin 2) ℝ} {t₀ t₁_mpc C_K M_x δ : ℝ}
        {S₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin 2)}
        {S₀ : ℝ → ℝ} {K₁_mpc : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
        {K₀_mpc : ℝ → EuclideanSpace ℝ (Fin 2)}
        {x_mpc : ℝ → EuclideanSpace ℝ (Fin 2)},
        0 ≤ C_K → 0 ≤ δ →
        IsUnconstrainedLQTSol Q_f benchQ benchR benchAp benchBp benchLam benchXd t₀
          (t₁_mpc + benchTMPC) S₂ S₁ S₀ →
        t₀ ≤ t₁_mpc →
        ContinuousOn K₁_mpc (Icc t₁_mpc (t₁_mpc + benchTMPC)) →
        ContinuousOn K₀_mpc (Icc t₁_mpc (t₁_mpc + benchTMPC)) →
        (∀ τ ∈ Icc t₁_mpc (t₁_mpc + benchTMPC),
          HasDerivAt x_mpc
            (linearPlantRHS benchAp benchBp benchLam (x_mpc τ)
              (linearFeedback K₁_mpc K₀_mpc (x_mpc τ) τ)) τ) →
        (∀ τ ∈ Icc t₁_mpc (t₁_mpc + benchTMPC),
          ‖matCLM (K₁_mpc τ - ucGainK1 benchR benchBp benchLam S₂ τ)‖ ≤ C_K * δ) →
        (∀ τ ∈ Icc t₁_mpc (t₁_mpc + benchTMPC),
          ‖K₀_mpc τ - ucGainK0 benchR benchBp benchLam S₁ τ‖ ≤ C_K * δ) →
        (∀ τ ∈ Icc t₁_mpc (t₁_mpc + benchTMPC), ‖x_mpc τ‖ ≤ M_x) →
        lqtCost Q_f benchQ benchR benchXd t₁_mpc (t₁_mpc + benchTMPC) x_mpc
            (fun s ↦ linearFeedback K₁_mpc K₀_mpc (x_mpc s) s) -
          quadValue S₂ S₁ S₀ (x_mpc t₁_mpc) t₁_mpc ≤
        benchTMPC * ‖matCLM benchR‖ * (M_x + 1) ^ 2 * C_K ^ 2 * δ ^ 2 := by
  have humax_pos : 0 < benchUmax := by norm_num [benchUmax_def]
  have hproj :
      Optimization.weightedProj (admissibleBall 2 benchUmax) benchR = ballSat benchUmax := by
    funext u
    exact weightedProj_admissibleBall_eq_ballSat bench_isIsotropicControlWeight humax_pos u
  have hsat : ballSat benchUmax !₂[(10 : ℝ), 0] = !₂[(8 : ℝ), 0] := by
    have hnorm : ‖(!₂[(10 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 10 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [ballSat_of_lt_norm (by rw [hnorm]; norm_num [benchUmax_def]), hnorm, benchUmax_def]
    ext i
    fin_cases i
    · simp [Matrix.cons_val_zero]
    · simp [Matrix.cons_val_one]
  have hQsym : benchQ.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [benchQ_def]
  have hRpos : benchR.PosDef := bench_isIsotropicControlWeight.posDef
  have hxd_cont : Continuous benchXd :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_benchXd s).continuousAt
  refine ⟨hproj, hsat, fun hCK hδ hSol ht₁ hK1c hK0c hxd hK1b hK0b hxb ↦ ?_⟩
  exact (mpc_optGap_le_sq (by norm_num [benchTMPC_def]) hCK hδ hRpos hQsym hSol
    hxd_cont.continuousOn ht₁ hK1c hK0c hxd hK1b hK0b hxb).2

private lemma norm_matCLM_benchLyapP_le : ‖matCLM benchLyapP‖ ≤ 4 / 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq : ‖matCLM benchLyapP v‖ ^ 2 ≤ ((4 / 3 : ℝ) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      benchLyapP_def, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (matCLM benchLyapP v), norm_nonneg v]

/-- Joint non-vacuity of the MSAC state-boundedness and saturation-error theorems
(`norm_state_lt_xMax` and `norm_trackingError_le_sup_satDiscrepancy`) on the concrete `Fin 2`
benchmark `(benchAm, benchBp, benchLam, benchLyapP, benchLyapQ)` with `p_min = 1 / 3`,
`p_max = 4 / 3`, `q_min = 2`, `K_x = (-1 / 2) • I₂`, `K_r = I₂`, `K_max = 1 / 20`,
`x_max = 100`, `r_max = 0`, and `u_max = 8`. -/
theorem bench_msac_stability_witness :
    let p_min : ℝ := 1 / 3
    let p_max : ℝ := 4 / 3
    let q_min : ℝ := 2
    let K_x : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 2 : ℝ) • 1
    let A_p : Matrix (Fin 2) (Fin 2) ℝ := benchAm - effInputMatrix benchBp benchLam * K_x
    let K_max : ℝ := 1 / 20
    let x_max : ℝ := 100
    let r_max : ℝ := 0
    IsPlantMatched A_p benchBp benchLam benchAm benchBm K_x benchKr ∧
      3 * msacPB benchLyapP benchBp benchLam * K_max < q_min ∧
      2 * msacPB benchLyapP benchBp benchLam * ‖matCLM K_x‖ < q_min ∧
      msacXMin q_min (msacPB benchLyapP benchBp benchLam) ‖matCLM benchKr‖ K_max r_max
        benchUmax < x_max / msacRho p_min p_max ∧
      2 * msacPB benchLyapP benchBp benchLam * benchUmax <
        (q_min - 2 * msacPB benchLyapP benchBp benchLam * ‖matCLM K_x‖) *
          (x_max / msacRho p_min p_max) := by
  intro p_min p_max q_min K_x A_p K_max x_max r_max
  have hmatch : IsPlantMatched A_p benchBp benchLam benchAm benchBm K_x benchKr := by
    refine ⟨by simp [A_p], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benchBp_def, benchLam_def, benchBm_def, benchKr_def, effInputMatrix_def,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hPB_eq : benchLyapP * effInputMatrix benchBp benchLam = benchLyapP := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benchLyapP_def, benchBp_def, benchLam_def, effInputMatrix_def, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hPB_le : msacPB benchLyapP benchBp benchLam ≤ 4 / 3 := by
    rw [msacPB_def, hPB_eq]
    exact norm_matCLM_benchLyapP_le
  have hPB_nn : 0 ≤ msacPB benchLyapP benchBp benchLam := norm_nonneg _
  have hKx_le : ‖matCLM K_x‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖matCLM K_x v‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        K_x, Matrix.smul_apply, Matrix.one_apply, ite_true, ite_false, one_ne_zero, zero_ne_one,
        smul_eq_mul, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [norm_nonneg (matCLM K_x v), norm_nonneg v]
  have hKx_nn : 0 ≤ ‖matCLM K_x‖ := norm_nonneg _
  have hKr_eq : ‖matCLM benchKr‖ = 1 := by
    have hid : matCLM benchKr = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      ext v i; simp [matCLM_apply, benchKr_def]
    rw [hid, ContinuousLinearMap.norm_id]
  have hrho : msacRho p_min p_max = 2 := by
    rw [msacRho_def]
    have h4 : p_max / p_min = 4 := by dsimp only [p_max, p_min]; norm_num
    rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 3 * msacPB benchLyapP benchBp benchLam * K_max < q_min := by
    dsimp only [K_max, q_min]; linarith
  have h2 : 2 * msacPB benchLyapP benchBp benchLam * ‖matCLM K_x‖ < q_min := by
    dsimp only [q_min]; nlinarith
  have h3 : msacXMin q_min (msacPB benchLyapP benchBp benchLam) ‖matCLM benchKr‖ K_max r_max
      benchUmax < x_max / msacRho p_min p_max := by
    rw [msacXMin_def, hKr_eq, hrho, benchUmax_def]
    dsimp only [q_min, K_max, x_max, r_max]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h4 : 2 * msacPB benchLyapP benchBp benchLam * benchUmax <
      (q_min - 2 * msacPB benchLyapP benchBp benchLam * ‖matCLM K_x‖) *
        (x_max / msacRho p_min p_max) := by
    rw [hrho, benchUmax_def]
    dsimp only [q_min, x_max]
    nlinarith
  exact ⟨hmatch, h1, h2, h3, h4⟩

/-- Joint non-vacuity of the High-Order Tuner PE error system (`IsHOTPESystem`) and uniform
asymptotic stability (`Theorem 3`) on the concrete `Fin 2` Section V plant and
7-frequency regressor `benchRefRegressor`. -/
theorem bench_hot_pe_convergence :
    IsHOTPESystem benchAm benchLyapP benchLyapQ benchBp
      (fun (_ : Fin 2) (_ : Fin 4) ↦ true) (fun i (_ : Fin 4) ↦ benchLam i) 1 1 1 10 1 2 0
      benchRefRegressor (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
    IsUniformlyAsymptoticallyStableOrigin benchAm benchLyapP benchLyapQ benchBp
      (fun (_ : Fin 2) (_ : Fin 4) ↦ true) (fun i (_ : Fin 4) ↦ benchLam i) 1 1 1 10 1 2 0
      benchRefRegressor := by
  rcases bench_isHurwitzLyapunov with ⟨hPsymm, hPpos, hQsymm, hQpos, hlyap⟩
  have hw_ge : ∀ (i : Fin 2) (j : Fin 4),
      (fun (_ : Fin 2) (_ : Fin 4) ↦ true) i j = true → (1 : ℝ) ≤ benchLam i := by
    intro i _ _; fin_cases i <;> simp [benchLam_def]
  have hsys : IsHOTPESystem benchAm benchLyapP benchLyapQ benchBp
      (fun (_ : Fin 2) (_ : Fin 4) ↦ true) (fun i (_ : Fin 4) ↦ benchLam i) 1 1 1 10 1 2 0
      benchRefRegressor (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    { P_symm := hPsymm
      P_posDef := hPpos
      Q_symm := hQsymm
      Q_posDef := hQpos
      lyap_eq := hlyap
      w_min_pos := zero_lt_one
      w_ge := hw_ge
      γ_pos := zero_lt_one
      β_pos := zero_lt_one
      μ_nonneg := by norm_num
      c_e_pos := zero_lt_one
      c_θ_pos := by norm_num
      mask_Ξ := fun _ _ _ hm ↦ by cases hm
      mask_Θ := fun _ _ _ hm ↦ by cases hm
      hasDerivAt_e_u := fun t _ ↦ by
        have hbw :
            blockWeightMul (fun i (_ : Fin 4) ↦ benchLam i) (0 : Matrix (Fin 2) (Fin 4) ℝ) =
              0 := by
          ext i j; simp [blockWeightMul_apply]
        rw [hbw]
        simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
      hasDerivAt_Ξ_a := fun t _ i j _ ↦ by
        simpa using hasDerivAt_const t (0 : ℝ)
      hasDerivAt_Θ_tilde := fun t _ i j _ ↦ by
        simpa using hasDerivAt_const t (0 : ℝ)
      lyap_decay := fun t _ ↦ by
        have hV0 :
            (fun _ : ℝ ↦ blockHotLyapunov benchLyapP (fun i (_ : Fin 4) ↦ benchLam i) 1
              (0 : EuclideanSpace ℝ (Fin 2)) (0 : Matrix (Fin 2) (Fin 4) ℝ) 0) =
              fun _ ↦ 0 := by
          ext s; simp [blockHotLyapunov_def, blockFrobSq_def]
        refine ⟨0, ?_, by simp [frobNormSq_def]⟩
        rw [hV0]
        exact hasDerivAt_const t (0 : ℝ) }
  exact ⟨hsys, isUniformlyAsymptoticallyStable_msac_origin hPpos zero_lt_one hw_ge zero_lt_one
    zero_lt_one (by norm_num) zero_lt_one (by norm_num)
    benchRefRegressor_isPersistentlyExciting
    (fun t _ ↦ hasDerivAt_benchRefRegressor t) zero_lt_one benchBp_fullColumnRank⟩

/-- Non-degenerate closed-loop MSAC + High-Order Tuner trajectory existence and `IsHOTPESystem`
witness on the concrete Section V benchmark (`benchAp`, `benchBp`, `benchLam`, `benchAm`, `benchBm`,
`benchLyapP`, `benchLyapQ`, `benchKx`, `benchKr`) with `x_p(0) = 0`, initial parameter estimate
`Θ̂_a(0) = benchThetaInit = (4 / 5) • benchThetaTrue`, reference input `r = benchRefInput`, and
saturation radius `u_max = benchUmax = 8`. At `t = 0`, the control command exceeds `benchUmax`
(`satDiscrepancy ≠ 0`), `x_p` moves away from the origin (`∃ t > 0, x_p t ≠ 0`), and the initial
parameter error is strictly non-zero (`frobNormSq (Θ̂_a(0) - benchThetaTrue) = 17 / 25`). -/
theorem bench_msac_closedLoop_witness :
    ∃ (x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin 2))
      (K_x_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (K_r_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (lam_hat : ℝ → Fin 2 → ℝ)
      (Ξ_a : ℝ → Matrix (Fin 2) (Fin (2 + 2 * 2)) ℝ),
      x_p 0 = 0 ∧ x_m 0 = 0 ∧ e_Δ 0 = 0 ∧ Ξ_a 0 = benchThetaInit ∧
      K_x_hat 0 = (4 / 5 : ℝ) • benchKx ∧
      K_r_hat 0 = (4 / 5 : ℝ) • benchKr ∧
      lam_hat 0 = (4 / 5 : ℝ) • benchLam ∧
      augParamEst (K_x_hat 0) (K_r_hat 0) (lam_hat 0) = benchThetaInit ∧
      frobNormSq (augParamEst (K_x_hat 0) (K_r_hat 0) (lam_hat 0) - benchThetaTrue) = 17 / 25 ∧
      (∀ t ≥ 0, HasDerivAt x_p
        (plantRHS benchAp benchBp benchLam benchUmax (x_p t)
          (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (benchRefInput t))) t) ∧
      (∀ t ≥ 0, HasDerivAt x_m (refSystemRHS benchAm benchBm (x_m t) (benchRefInput t)) t) ∧
      (∀ t ≥ 0, HasDerivAt e_Δ
        (auxErrorRHS benchAm benchBp (lam_hat t) (e_Δ t)
          (satDiscrepancy benchUmax
            (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (benchRefInput t)))) t) ∧
      IsMSACHOTSol benchBp benchLyapP 1 1 10 0 (fun s ↦ (x_p s - x_m s) - e_Δ s)
        (fun s ↦ augRegressor (x_p s) (benchRefInput s)
          (satDiscrepancy benchUmax
            (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (benchRefInput s))))
        Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)) ∧
      IsHOTPESystem benchAm benchLyapP benchLyapQ benchBp augParamMask (augBlockWeight benchLam)
        1 1 1 10 1 2 0
        (fun s ↦ augRegressor (x_p s) (benchRefInput s)
          (satDiscrepancy benchUmax
            (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (benchRefInput s))))
        (fun s ↦ (x_p s - x_m s) - e_Δ s)
        (fun s ↦ Ξ_a s - benchThetaTrue)
        (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) - benchThetaTrue) ∧
      satDiscrepancy benchUmax
        (msacControl (K_x_hat 0) (K_r_hat 0) (x_p 0) (benchRefInput 0)) =
        !₂[(-32 / 5 : ℝ), -24 / 5] ∧
      (∃ t > 0, x_p t ≠ 0) := by
  have hlam_bounds : ∀ i : Fin 2, (1 : ℝ) ≤ benchLam i ∧ benchLam i ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [benchLam_def]
  have hBpP_eq : benchBpᵀ * benchLyapP = benchLyapP := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benchBp_def, benchLyapP_def]
  have hμ : 4 * (1 : ℝ) * max 1 1 * ‖matCLM (benchBpᵀ * benchLyapP)‖ ^ 2 / (1 * 2) ≤ 10 := by
    rw [hBpP_eq]
    have hnorm := norm_matCLM_benchLyapP_le
    have hsq : ‖matCLM benchLyapP‖ ^ 2 ≤ (4 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [show max (1 : ℝ) 1 = 1 by norm_num]
    linarith
  have hr_cont : ContinuousOn benchRefInput (Ici (0 : ℝ)) := by
    have hreg_cont : Continuous benchRefRegressor :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_benchRefRegressor t).1.continuousAt
    have hpi : Continuous (fun t (i : Fin 2) ↦ benchRefInput t i) := continuous_pi fun i ↦ by
      fin_cases i
      · exact (EuclideanSpace.proj (2 : Fin 4)).continuous.comp hreg_cont
      · exact (EuclideanSpace.proj (3 : Fin 4)).continuous.comp hreg_cont
    exact ((PiLp.continuous_toLp 2 _).comp hpi).continuousOn
  have hΞ0 : ∀ i j, augParamMask i j = false → benchThetaInit i j = 0 := fun i j hm ↦ by
    simp [benchThetaInit_def, benchThetaTrue_def,
      augParamTrue_eq_zero_of_mask_false benchKx benchKr benchLam hm]
  obtain ⟨x_p, x_m, e_Δ, K_x_hat, K_r_hat, lam_hat, Ξ_a,
      hxp0, hxm0, heΔ0, hxi0, hkx0, hkr0, hlam0, hxp, hxm, heΔ, hHOT⟩ :=
    exists_isMSACHOTClosedLoopSol_of_gains (q_min := 2) (lam_min := 1) (lam_max := 1)
      (γ := 1) (β := 1) (μ := 10) (u_max := benchUmax) (r_max := 35) (t₀ := 0)
      bench_isHurwitzLyapunov bench_isPlantMatched
      (by norm_num) (by norm_num) hlam_bounds zero_lt_one zero_lt_one
      (by norm_num [benchUmax_def]) hμ benchLyapQ_quad_lower hr_cont
      (fun t _ ↦ norm_benchRefInput_le t) 0 0 0
      ((4 / 5 : ℝ) • benchKx) ((4 / 5 : ℝ) • benchKr) ((4 / 5 : ℝ) • benchLam)
      benchThetaInit hΞ0
  have hEst0 : augParamEst (K_x_hat 0) (K_r_hat 0) (lam_hat 0) = benchThetaInit := by
    rw [hkx0, hkr0, hlam0, augParamEst_def, augParamTrue_def, benchThetaInit_def,
      benchThetaTrue_def, augParamTrue_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    cases splitAugCol j with
    | inl s => cases s <;> rfl
    | inr iu => by_cases h : i = iu <;> simp [h]
  have hhot_raw := isHOTPESystem_of_msac_closedLoop bench_isHurwitzLyapunov bench_isPlantMatched
    (by norm_num) (by norm_num) hlam_bounds zero_lt_one zero_lt_one hμ benchLyapQ_quad_lower
    hxp hxm heΔ hHOT
  have hhot :
      IsHOTPESystem benchAm benchLyapP benchLyapQ benchBp augParamMask (augBlockWeight benchLam)
        1 1 1 10 1 2 0
        (fun s ↦ augRegressor (x_p s) (benchRefInput s)
          (satDiscrepancy benchUmax
            (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (benchRefInput s))))
        (fun s ↦ (x_p s - x_m s) - e_Δ s)
        (fun s ↦ Ξ_a s - benchThetaTrue)
        (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) - benchThetaTrue) := by
    have hmin1 : min (1 : ℝ) 1 = 1 := by norm_num
    have hc1 : (2 : ℝ) / 2 = 1 := by norm_num
    have hc2 : 2 * (1 : ℝ) * 1 / 1 = 2 := by norm_num
    simpa only [hmin1, hc1, hc2, ← benchThetaTrue_def] using hhot_raw
  have hr0 : benchRefInput 0 = !₂[(16 : ℝ), 12] := by
    have hxd0 : benchXd 0 = 0 := by
      ext i; fin_cases i <;> simp [benchXd_def]
    have hd0 : benchXdDeriv 0 = !₂[(16 : ℝ), 12] := by
      ext i; fin_cases i <;> simp [benchXdDeriv_def] <;> norm_num
    have hBm : benchBm = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    have h1 := bench_refSystem_apply 0
    rw [hBm, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hxd0, map_zero,
      neg_zero, zero_add, hd0] at h1
    exact h1
  have hu0 : msacControl (K_x_hat 0) (K_r_hat 0) (x_p 0) (benchRefInput 0) =
      !₂[(64 / 5 : ℝ), 48 / 5] := by
    rw [msacControl_def, hxp0, map_zero, zero_add, hkr0, hr0]
    ext i; fin_cases i <;> simp [benchKr_def] <;> norm_num
  have hu0_norm : ‖!₂[(64 / 5 : ℝ), 48 / 5]‖ = 16 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (64 / 5 : ℝ) ^ 2 + (48 / 5 : ℝ) ^ 2 = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsat0 :
      satDiscrepancy benchUmax (msacControl (K_x_hat 0) (K_r_hat 0) (x_p 0) (benchRefInput 0)) =
        !₂[(-32 / 5 : ℝ), -24 / 5] := by
    rw [hu0, satDiscrepancy_def, ballSat_of_lt_norm (by rw [hu0_norm]; norm_num [benchUmax_def]),
      hu0_norm, benchUmax_def]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hdx0 : HasDerivAt x_p !₂[(32 / 5 : ℝ), 24 / 5] 0 := by
    have hplant0 : plantRHS benchAp benchBp benchLam benchUmax (x_p 0)
        (msacControl (K_x_hat 0) (K_r_hat 0) (x_p 0) (benchRefInput 0)) =
        !₂[(32 / 5 : ℝ), 24 / 5] := by
      rw [plantRHS_def, hu0, hxp0, map_zero, zero_add,
        ballSat_of_lt_norm (by rw [hu0_norm]; norm_num [benchUmax_def]), hu0_norm, benchUmax_def]
      ext i; fin_cases i <;>
        simp [effInputMatrix_def, benchBp_def, benchLam_def, Matrix.mulVec_diagonal] <;>
        norm_num
    simpa only [hplant0] using hxp 0 le_rfl
  have hxp_nz : ∃ t > 0, x_p t ≠ 0 := by
    by_contra! hzero
    have hslope_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope x_p 0 t = 0 :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by
        rw [slope_def_module, hxp0, hzero t ht, sub_self, smul_zero]
    have hslope_tend : Tendsto (slope x_p 0) (𝓝[>] (0 : ℝ)) (𝓝 !₂[(32 / 5 : ℝ), 24 / 5]) :=
      (hasDerivAt_iff_tendsto_slope.mp hdx0).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have h0eq : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[(32 / 5 : ℝ), 24 / 5] :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hslope_zero.mono fun _ h ↦ h.symm))
        hslope_tend
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0eq
    norm_num at hc
  refine ⟨x_p, x_m, e_Δ, K_x_hat, K_r_hat, lam_hat, Ξ_a,
    hxp0, hxm0, heΔ0, hxi0, hkx0, hkr0, hlam0, hEst0, ?_, hxp, hxm, heΔ, hHOT, hhot, hsat0,
    hxp_nz⟩
  rw [hEst0]
  exact frobNormSq_benchThetaTrue_and_init.2

end Papers.arxiv_2303_06221
