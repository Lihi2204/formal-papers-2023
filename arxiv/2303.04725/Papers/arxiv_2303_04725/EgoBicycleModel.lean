module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Bethge, Maik Pfefferkorn, Alexander
   Rose, Jan Peters, Rolf Findeisen, "Model Predictive Control with Gaussian-Process-Supported
   Dynamical Constraints for Autonomous Vehicles", arXiv:2303.04725 (v1),
   https://arxiv.org/abs/2303.04725v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04725.ChebyshevMPCBridge

/-!
# Sections 4.1–4.2: Human-Driver GP Validation and 7-State Kinematic Bicycle Ego Model

Formalization of Subsections 4.1 and 4.2 (`Simulation.tex:7-82`) of Johanna Bethge, Maik
Pfefferkorn, Alexander Rose, Jan Peters, and Rolf Findeisen, *Model Predictive Control with
Gaussian-Process-Supported Dynamical Constraints for Autonomous Vehicles*, `arXiv:2303.04725v1`,
under standard Lean axioms:

1. **Section 4.1 — Modeling of Human Driving Behavior and Table 1 Empirical Confidence Validation
   (`Simulation.tex:7-39`, , )**:
   simulation parameters (`simSamplingTime`, `simHorizonLength`, `simViolationProb`,
   `simConfidenceLevel`, `simClassificationThreshold`, `simTrajectoryCount`,
   `simChebyshevFactor_eq_ten`), finite-difference velocity estimator (`finiteDiffVelocity`) and
   Euler round-trip inversion, canonical zero-mean squared-exponential GP
   (`zeroMeanSquaredExpVelocityGP`), empirical relative frequency (`empiricalRelativeFrequency`),
   and Table 1 horizon validation (`table1_optimal_horizon_forty`,
   `table1_isGreatest_horizon_forty`).
2. **Section 4.2 — 7-State Kinematic Bicycle and Path-Parameter Ego Vehicle Model
   (`Simulation.tex:41-82`, Equations (9)–(11))**:
   state and control spaces (`EgoBicycleState`, `EgoBicycleControl`), continuous-time vector fields
   (`egoBicycleContinuousRHS`, `egoBicycleContinuousRHSPathVel`), forward-Euler discretization
   (`egoBicycleDiscreteStep`), Cartesian output projection (`egoBicycleOutputMat`), bundled
   `egoBicycleSystem`, velocity-dependent safety distance (`egoVelocitySafetyDistance`), and
   straight intersection-crossing reference trackability
   (`isTrackableReference_egoBicycleSystem_straightCrossing`).

## Main declarations

- `Papers.arxiv_2303_04725.simSamplingTime`, `Papers.arxiv_2303_04725.simHorizonLength`,
  `Papers.arxiv_2303_04725.simViolationProb`, `Papers.arxiv_2303_04725.simConfidenceLevel`,
  `Papers.arxiv_2303_04725.simClassificationThreshold`,
  `Papers.arxiv_2303_04725.finiteDiffVelocity`,
  `Papers.arxiv_2303_04725.zeroMeanSquaredExpVelocityGP`,
  `Papers.arxiv_2303_04725.empiricalRelativeFrequency`,
  `Papers.arxiv_2303_04725.table1_optimal_horizon_forty`,
  `Papers.arxiv_2303_04725.table1_isGreatest_horizon_forty`
- `Papers.arxiv_2303_04725.EgoBicycleState`, `Papers.arxiv_2303_04725.EgoBicycleControl`,
  `Papers.arxiv_2303_04725.egoBicycleContinuousRHS`,
  `Papers.arxiv_2303_04725.egoBicycleDiscreteStep`, `Papers.arxiv_2303_04725.egoBicycleSystem`,
  `Papers.arxiv_2303_04725.egoVelocitySafetyDistance`,
  `Papers.arxiv_2303_04725.isTrackableReference_egoBicycleSystem_straightCrossing`

## Source correspondence

- `Simulation.tex` Sections 4.1–4.2 (,
  , Equations (9)–(11)): all declarations in this module.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2303_04725

/-! ## Section 4.1: Modeling of Human Driving Behavior and Empirical Confidence Validation -/

section HumanDrivingValidation

/-- Discrete sampling time $T_{\mathrm{s}} = 0.04\,\mathrm{s} = 1 / 25\,\mathrm{s}$. -/
noncomputable def simSamplingTime : ℝ := 1 / 25

/-- Unfolding equation for `simSamplingTime`. -/
theorem simSamplingTime_def : simSamplingTime = 1 / 25 := rfl

/-- Strict positivity of the sampling time $T_{\mathrm{s}} = 0.04\,\mathrm{s}$. -/
theorem simSamplingTime_pos : 0 < simSamplingTime := by norm_num [simSamplingTime]

/-- Nonzero sampling time $T_{\mathrm{s}} \ne 0$. -/
theorem simSamplingTime_ne_zero : simSamplingTime ≠ 0 := simSamplingTime_pos.ne'

/-- Validated multi-mode MPC prediction horizon length $N = 40$. -/
def simHorizonLength : ℕ := 40

/-- Unfolding equation for `simHorizonLength`. -/
theorem simHorizonLength_def : simHorizonLength = 40 := rfl

/-- Strict positivity of `simHorizonLength` ($0 < 40$). -/
theorem simHorizonLength_pos : 0 < simHorizonLength := by decide

/-- Design single-step confidence region violation probability $\omega = 0.01 = 1 / 100$. -/
noncomputable def simViolationProb : ℝ := 1 / 100

/-- Unfolding equation for `simViolationProb`. -/
theorem simViolationProb_def : simViolationProb = 1 / 100 := rfl

/-- Strict positivity of `simViolationProb` ($\omega = 0.01 > 0$). -/
theorem simViolationProb_pos : 0 < simViolationProb := by norm_num [simViolationProb]

/-- Upper bound $\omega = 0.01 < 1$ on `simViolationProb`. -/
theorem simViolationProb_lt_one : simViolationProb < 1 := by norm_num [simViolationProb]

/-- Design confidence level $1 - \omega = 0.99 = 99 / 100$ for the Chebyshev confidence regions. -/
noncomputable def simConfidenceLevel : ℝ := 99 / 100

/-- Unfolding equation for `simConfidenceLevel`. -/
theorem simConfidenceLevel_def : simConfidenceLevel = 99 / 100 := rfl

/-- Exact complement relation `simConfidenceLevel = 1 - simViolationProb`. -/
theorem simConfidenceLevel_eq_one_sub : simConfidenceLevel = 1 - simViolationProb := by
  norm_num [simConfidenceLevel, simViolationProb]

/-- Online intention classification pruning threshold $\epsilon_{\mathrm{P}} = 0.15 = 3 / 20$. -/
noncomputable def simClassificationThreshold : ℝ := 3 / 20

/-- Unfolding equation for `simClassificationThreshold`. -/
theorem simClassificationThreshold_def : simClassificationThreshold = 3 / 20 := rfl

/-- Strict positivity of `simClassificationThreshold` ($\epsilon_{\mathrm{P}} = 0.15 > 0$). -/
theorem simClassificationThreshold_pos : 0 < simClassificationThreshold := by
  norm_num [simClassificationThreshold]

/-- Number of right-turning human-driven validation trajectories ($114$ trajectories). -/
def simTrajectoryCount : ℕ := 114

/-- Unfolding equation for `simTrajectoryCount`. -/
theorem simTrajectoryCount_def : simTrajectoryCount = 114 := rfl

/-- At $\omega = 0.01$, the Chebyshev confidence scaling factor equals $\nu(0.01) = 10$. -/
@[simp, grind =] theorem simChebyshevFactor_eq_ten : chebyshevFactor simViolationProb = 10 := by
  have h100 : ((1 / 100 : ℝ)⁻¹) = (10 : ℝ) ^ 2 := by norm_num
  rw [chebyshevFactor_def, simViolationProb, h100, Real.sqrt_sq (by norm_num)]

/-- Finite-difference velocity estimator $v(k) = T_{\mathrm{s}}^{-1} (p(k+1) - p(k))$. -/
noncomputable def finiteDiffVelocity (Ts : ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) := Ts⁻¹ • (p (k + 1) - p k)

/-- Unfolding equation for `finiteDiffVelocity`. -/
theorem finiteDiffVelocity_def (Ts : ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    finiteDiffVelocity Ts p k = Ts⁻¹ • (p (k + 1) - p k) := rfl

/-- Coordinatewise evaluation of `finiteDiffVelocity`. -/
@[simp, grind =] theorem finiteDiffVelocity_apply (Ts : ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (c : Fin 2) : finiteDiffVelocity Ts p k c = Ts⁻¹ * (p (k + 1) c - p k c) := rfl

/-- Forward Euler integration of `finiteDiffVelocity` with $T_{\mathrm{s}} \ne 0$ recovers $p(k+1)$.
-/
theorem euler_step_finiteDiffVelocity {Ts : ℝ} (hTs : Ts ≠ 0)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    p k + Ts • finiteDiffVelocity Ts p k = p (k + 1) := by
  rw [finiteDiffVelocity_def, smul_smul, mul_inv_cancel₀ hTs, one_smul, add_sub_cancel]

/-- Applying `finiteDiffVelocity` to a forward Euler position trajectory recovers $v(k)$. -/
theorem finiteDiffVelocity_euler_step {Ts : ℝ} (hTs : Ts ≠ 0)
    (p v : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (hstep : p (k + 1) = p k + Ts • v k) :
    finiteDiffVelocity Ts p k = v k := by
  rw [finiteDiffVelocity_def, hstep, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hTs, one_smul]

/-- Applying `finiteDiffVelocity` to `targetModeRollout (humanDriverModeStep gp Ts)` with
$T_{\mathrm{s}} \ne 0$ recovers the GP predicted velocity mean vector at step $k$. -/
theorem finiteDiffVelocity_targetModeRollout_humanDriverModeStep {I : Type*} {Ts : ℝ}
    (hTs : Ts ≠ 0) (gp : I → HumanDriverVelocityGP) (i : I) (p₀ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) :
    finiteDiffVelocity Ts (targetModeRollout (humanDriverModeStep gp Ts) i p₀) k =
      humanDriverVelMeanVec (gp i) (humanDriverMeanRollout (gp i) Ts p₀ k) := by
  refine finiteDiffVelocity_euler_step hTs
    (targetModeRollout (humanDriverModeStep gp Ts) i p₀)
    (fun t ↦ humanDriverVelMeanVec (gp i) (humanDriverMeanRollout (gp i) Ts p₀ t)) k ?_
  ext c; simp

/-- Zero-mean squared-exponential human-driver planar velocity Gaussian process model
(`Simulation.tex:18`), with gradients computed directly via Mathlib's Fréchet `gradient`. -/
noncomputable def zeroMeanSquaredExpVelocityGP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lamX betaX σX lamY betaY σY : ℝ) (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ) :
    HumanDriverVelocityGP :=
  humanDriverSquaredExpVelocityGP 0 0 lamX betaX σX lamY betaY σY Z γX γY

/-- Unfolding equation for `zeroMeanSquaredExpVelocityGP`. -/
theorem zeroMeanSquaredExpVelocityGP_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lamX betaX σX lamY betaY σY : ℝ) (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ) :
    zeroMeanSquaredExpVelocityGP lamX betaX σX lamY betaY σY Z γX γY =
      humanDriverSquaredExpVelocityGP 0 0 lamX betaX σX lamY betaY σY Z γX γY := rfl

/-- Positive definiteness of longitudinal and lateral noisy training covariance matrices for the
zero-mean squared-exponential velocity GP. -/
theorem posDef_gpNoisyTrainCov_zeroMeanSquaredExp {ι : Type*} [DecidableEq ι]
    (Z : ι → EuclideanSpace ℝ (Fin 2)) {lamX betaX σX lamY betaY σY : ℝ}
    (hlamX : 0 ≤ lamX) (hbetaX : betaX ≠ 0) (hσX : σX ≠ 0)
    (hlamY : 0 ≤ lamY) (hbetaY : betaY ≠ 0) (hσY : σY ≠ 0) :
    (gpNoisyTrainCov (squaredExpKernel lamX betaX) Z σX).PosDef ∧
      (gpNoisyTrainCov (squaredExpKernel lamY betaY) Z σY).PosDef :=
  ⟨posDef_gpNoisyTrainCov (isCovarianceKernel_squaredExpKernel hlamX hbetaX) Z hσX,
    posDef_gpNoisyTrainCov (isCovarianceKernel_squaredExpKernel hlamY hbetaY) Z hσY⟩

/-- Positive semidefiniteness of `humanDriverCovRollout` for `zeroMeanSquaredExpVelocityGP`. -/
theorem posSemidef_humanDriverCovRollout_zeroMeanSquaredExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lamX betaX σX lamY betaY σY : ℝ} (hlamX : 0 ≤ lamX) (hbetaX : betaX ≠ 0) (hσX : σX ≠ 0)
    (hlamY : 0 ≤ lamY) (hbetaY : betaY ≠ 0) (hσY : σY ≠ 0)
    (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (humanDriverCovRollout
      (zeroMeanSquaredExpVelocityGP lamX betaX σX lamY betaY σY Z γX γY) Ts p₀ k).PosSemidef :=
  posSemidef_humanDriverCovRollout_squaredExp 0 0 hlamX hbetaX hσX hlamY hbetaY hσY Z γX γY Ts p₀ k

/-- Empirical relative frequency $|(S \cap P)| / |S|$ of a predicate $P$ over $S$. -/
noncomputable def empiricalRelativeFrequency {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] : ℝ := ((S.filter P).card : ℝ) / (S.card : ℝ)

/-- Unfolding equation for `empiricalRelativeFrequency`. -/
theorem empiricalRelativeFrequency_def {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] :
    empiricalRelativeFrequency S P = ((S.filter P).card : ℝ) / (S.card : ℝ) := rfl

/-- `empiricalRelativeFrequency` is always nonnegative. -/
theorem empiricalRelativeFrequency_nonneg {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] : 0 ≤ empiricalRelativeFrequency S P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `empiricalRelativeFrequency` is bounded above by $1$. -/
theorem empiricalRelativeFrequency_le_one {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] : empiricalRelativeFrequency S P ≤ 1 := by
  rw [empiricalRelativeFrequency_def]; rcases eq_or_ne S.card 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    exact_mod_cast Finset.card_filter_le S P

/-- For nonempty $S$, `empiricalRelativeFrequency S P = 1` iff every $x \in S$ satisfies $P(x)$. -/
theorem empiricalRelativeFrequency_eq_one_iff {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (P : α → Prop) [DecidablePred P] : empiricalRelativeFrequency S P = 1 ↔ ∀ x ∈ S, P x := by
  have hCardPos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [empiricalRelativeFrequency_def, div_eq_one_iff_eq hCardPos.ne', Nat.cast_inj,
    Finset.card_filter_eq_iff]

/-- Validated horizon lengths $N \in \{38, 39, 40, 41, 42, 43\}$ for right-turning vehicles. -/
def table1Horizons : Finset ℕ := {38, 39, 40, 41, 42, 43}

/-- Unfolding equation for `table1Horizons`. -/
theorem table1Horizons_def : table1Horizons = {38, 39, 40, 41, 42, 43} := rfl

/-- Count of right-turning validation trajectories (out of $114$) meeting $p_x$-confidence. -/
def table1PxValidCount (N : ℕ) : ℕ := if N ≤ 40 then 114 else 113

/-- Count of right-turning validation trajectories (out of $114$) meeting $p_y$-confidence. -/
def table1PyValidCount (N : ℕ) : ℕ := if N ≤ 40 then 114 else 113

/-- Count of right-turning validation trajectories (out of $114$) meeting total confidence. -/
def table1TotalValidCount (N : ℕ) : ℕ := if N ≤ 40 then 114 else 112

/-- Exact rational $p_x$-confidence level $\mathrm{count}_{p_x}(N) / 114$. -/
noncomputable def table1PxExactConfidence (N : ℕ) : ℝ := (table1PxValidCount N : ℝ) / 114

/-- Exact rational $p_y$-confidence level $\mathrm{count}_{p_y}(N) / 114$. -/
noncomputable def table1PyExactConfidence (N : ℕ) : ℝ := (table1PyValidCount N : ℝ) / 114

/-- Exact rational total confidence level $\mathrm{count}_{\mathrm{total}}(N) / 114$. -/
noncomputable def table1TotalExactConfidence (N : ℕ) : ℝ := (table1TotalValidCount N : ℝ) / 114

/-- Reported 4-decimal $p_x$-confidence level ($1$ for $N \le 40$, $0.9912$ for $N > 40$). -/
noncomputable def table1PxReported (N : ℕ) : ℝ := if N ≤ 40 then 1 else 9912 / 10000

/-- Reported 4-decimal $p_y$-confidence level ($1$ for $N \le 40$, $0.9912$ for $N > 40$). -/
noncomputable def table1PyReported (N : ℕ) : ℝ := if N ≤ 40 then 1 else 9912 / 10000

/-- Reported 4-decimal total confidence level ($1$ for $N \le 40$, $0.9825$ for $N > 40$). -/
noncomputable def table1TotalReported (N : ℕ) : ℝ := if N ≤ 40 then 1 else 9825 / 10000

/-- Four-decimal rounding accuracy for $113 / 114 \approx 0.9912$ and $112 / 114 \approx 0.9825$. -/
theorem table1_rounding_accuracy : |(113 : ℝ) / 114 - 9912 / 10000| < 5 / 100000 ∧
    |(112 : ℝ) / 114 - 9825 / 10000| < 5 / 100000 := by constructor <;> norm_num

/-- Reported empirical confidence levels agree with exact ratios to within $5 \cdot 10^{-5}$. -/
theorem table1_reported_approx_exact (N : ℕ) :
    |table1PxExactConfidence N - table1PxReported N| < 5 / 100000 ∧
      |table1PyExactConfidence N - table1PyReported N| < 5 / 100000 ∧
      |table1TotalExactConfidence N - table1TotalReported N| < 5 / 100000 := by
  by_cases hN : N ≤ 40 <;>
    simp [table1PxExactConfidence, table1PyExactConfidence, table1TotalExactConfidence,
      table1PxValidCount, table1PyValidCount, table1TotalValidCount,
      table1PxReported, table1PyReported, table1TotalReported, hN]
  norm_num

/-- For horizon lengths $N \le 40$, the $p_x$, $p_y$, and total confidence levels equal $1$. -/
theorem table1_confidence_eq_one_of_le_forty {N : ℕ} (hN : N ≤ 40) :
    table1PxReported N = 1 ∧ table1PyReported N = 1 ∧ table1TotalReported N = 1 ∧
      table1TotalExactConfidence N = 1 := by
  simp [table1PxReported, table1PyReported, table1TotalReported,
    table1TotalExactConfidence, table1TotalValidCount, hN]

/-- The empirical total confidence level is antitone as the horizon length $N$ increases. -/
theorem table1_total_confidence_antitone :
    Antitone table1TotalReported ∧ Antitone table1TotalExactConfidence := by
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hb : b ≤ 40
    · simp [table1TotalReported, le_trans hab hb, hb]
    · by_cases ha : a ≤ 40 <;> simp [table1TotalReported, ha, hb]; norm_num
  · by_cases hb : b ≤ 40
    · simp [table1TotalExactConfidence, table1TotalValidCount, le_trans hab hb, hb]
    · by_cases ha : a ≤ 40 <;>
        simp [table1TotalExactConfidence, table1TotalValidCount, ha, hb]
      norm_num

/-- **Sharp horizon length selection theorem:** total confidence meets `simConfidenceLevel` ($0.99$)
iff $N \le 40$ (`simHorizonLength`). -/
theorem table1_optimal_horizon_forty (N : ℕ) :
    (simConfidenceLevel ≤ table1TotalReported N ↔ N ≤ simHorizonLength) ∧
      (simConfidenceLevel ≤ table1TotalExactConfidence N ↔ N ≤ simHorizonLength) :=
  ⟨by by_cases hN : N ≤ 40 <;>
    simp [simConfidenceLevel, table1TotalReported, simHorizonLength, hN] <;> norm_num,
    by by_cases hN : N ≤ 40 <;> simp [simConfidenceLevel, table1TotalExactConfidence,
      table1TotalValidCount, simHorizonLength, hN] <;> norm_num⟩

/-- Among `table1Horizons`, `simHorizonLength` ($N = 40$) is the unique greatest horizon length
achieving the $99\%$ total empirical confidence requirement. -/
theorem table1_isGreatest_horizon_forty :
    IsGreatest {N ∈ table1Horizons | simConfidenceLevel ≤ table1TotalReported N}
      simHorizonLength := by
  refine ⟨⟨by decide, ?_⟩, fun N hN ↦ (table1_optimal_horizon_forty N).1.mp hN.2⟩
  rw [(table1_optimal_horizon_forty simHorizonLength).1]

end HumanDrivingValidation

/-! ## Section 4.2: 7-State Kinematic Bicycle and Path-Parameter Ego Vehicle Model -/

section EgoBicycleModel

/-- Seven-dimensional ego vehicle state space $x = [p_x, p_y, v, \psi, \delta, v_s, s]^\top$. -/
abbrev EgoBicycleState : Type := EuclideanSpace ℝ (Fin 7)

/-- Three-dimensional ego vehicle control space $u = [u_a, u_\delta, u_s]^\top$. -/
abbrev EgoBicycleControl : Type := EuclideanSpace ℝ (Fin 3)

/-- Explicit constructor for $x = [p_x, p_y, v, \psi, \delta, v_s, s]^\top$. -/
def mkEgoBicycleState (px py v psi delta vs s : ℝ) : EgoBicycleState :=
  WithLp.toLp 2 ![px, py, v, psi, delta, vs, s]

/-- Explicit constructor for $u = [u_a, u_\delta, u_s]^\top$. -/
def mkEgoBicycleControl (ua udelta us : ℝ) : EgoBicycleControl := WithLp.toLp 2 ![ua, udelta, us]

/-- Coordinate `0` ($p_x$) of `mkEgoBicycleState`. -/
@[simp, grind =] theorem mkEgoBicycleState_zero (px py v psi d vs s : ℝ) :
    mkEgoBicycleState px py v psi d vs s 0 = px := rfl

/-- Coordinate `1` ($p_y$) of `mkEgoBicycleState`. -/
@[simp, grind =] theorem mkEgoBicycleState_one (px py v psi d vs s : ℝ) :
    mkEgoBicycleState px py v psi d vs s 1 = py := rfl

/-- Coordinate `2` ($v$) of `mkEgoBicycleState`. -/
@[simp, grind =] theorem mkEgoBicycleState_two (px py v psi d vs s : ℝ) :
    mkEgoBicycleState px py v psi d vs s 2 = v := rfl

/-- Coordinate `3` ($\psi$) of `mkEgoBicycleState`. -/
@[simp, grind =] theorem mkEgoBicycleState_three (px py v psi d vs s : ℝ) :
    mkEgoBicycleState px py v psi d vs s 3 = psi := rfl

/-- Coordinate `4` ($\delta$) of `mkEgoBicycleState`. -/
@[simp, grind =] theorem mkEgoBicycleState_four (px py v psi d vs s : ℝ) :
    mkEgoBicycleState px py v psi d vs s 4 = d := rfl

/-- Coordinate `5` ($v_s$) of `mkEgoBicycleState`. -/
@[simp, grind =] theorem mkEgoBicycleState_five (px py v psi d vs s : ℝ) :
    mkEgoBicycleState px py v psi d vs s 5 = vs := rfl

/-- Coordinate `6` ($s$) of `mkEgoBicycleState`. -/
@[simp, grind =] theorem mkEgoBicycleState_six (px py v psi d vs s : ℝ) :
    mkEgoBicycleState px py v psi d vs s 6 = s := rfl

/-- Coordinate `0` ($u_a$) of `mkEgoBicycleControl`. -/
@[simp, grind =] theorem mkEgoBicycleControl_zero (ua ud us : ℝ) :
    mkEgoBicycleControl ua ud us 0 = ua := rfl

/-- Coordinate `1` ($u_\delta$) of `mkEgoBicycleControl`. -/
@[simp, grind =] theorem mkEgoBicycleControl_one (ua ud us : ℝ) :
    mkEgoBicycleControl ua ud us 1 = ud := rfl

/-- Coordinate `2` ($u_s$) of `mkEgoBicycleControl`. -/
@[simp, grind =] theorem mkEgoBicycleControl_two (ua ud us : ℝ) :
    mkEgoBicycleControl ua ud us 2 = us := rfl

/-- Cartesian x-position getter $p_x = x_0$ on `EgoBicycleState`. -/
def egoPosX (x : EgoBicycleState) : ℝ := x 0

/-- Cartesian y-position getter $p_y = x_1$ on `EgoBicycleState`. -/
def egoPosY (x : EgoBicycleState) : ℝ := x 1

/-- Longitudinal speed getter $v = x_2$ on `EgoBicycleState`. -/
def egoSpeed (x : EgoBicycleState) : ℝ := x 2

/-- Heading angle getter $\psi = x_3$ on `EgoBicycleState`. -/
def egoHeading (x : EgoBicycleState) : ℝ := x 3

/-- Steering angle getter $\delta = x_4$ on `EgoBicycleState`. -/
def egoSteeringAngle (x : EgoBicycleState) : ℝ := x 4

/-- Path velocity getter $v_s = x_5$ on `EgoBicycleState`. -/
def egoPathVel (x : EgoBicycleState) : ℝ := x 5

/-- Path parameter getter $s = x_6$ on `EgoBicycleState`. -/
def egoPathParam (x : EgoBicycleState) : ℝ := x 6

/-- Continuous-time kinematic bicycle vector field (`Simulation.tex:51`, Eq. (10)):
$\dot{x} = [v \cos \psi, v \sin \psi, u_a, \frac{v}{L} \tan \delta, u_\delta, s, u_s]^\top$. -/
noncomputable def egoBicycleContinuousRHS (L : ℝ) (x : EgoBicycleState) (u : EgoBicycleControl) :
    EgoBicycleState :=
  mkEgoBicycleState (x 2 * Real.cos (x 3)) (x 2 * Real.sin (x 3)) (u 0)
    ((x 2 / L) * Real.tan (x 4)) (u 1) (x 6) (u 2)

/-- Unfolding equation for `egoBicycleContinuousRHS`. -/
theorem egoBicycleContinuousRHS_def (L : ℝ) (x : EgoBicycleState) (u : EgoBicycleControl) :
    egoBicycleContinuousRHS L x u = mkEgoBicycleState (x 2 * Real.cos (x 3)) (x 2 * Real.sin (x 3))
      (u 0) ((x 2 / L) * Real.tan (x 4)) (u 1) (x 6) (u 2) := rfl

/-- Companion continuous-time kinematic bicycle vector field with path velocity $v_s = x_5$. -/
noncomputable def egoBicycleContinuousRHSPathVel (L : ℝ) (x : EgoBicycleState)
    (u : EgoBicycleControl) : EgoBicycleState :=
  mkEgoBicycleState (x 2 * Real.cos (x 3)) (x 2 * Real.sin (x 3)) (u 0)
    ((x 2 / L) * Real.tan (x 4)) (u 1) (x 5) (u 2)

/-- `egoBicycleContinuousRHS` and `egoBicycleContinuousRHSPathVel` coincide iff $s = v_s$. -/
theorem egoBicycleContinuousRHS_eq_pathVel_iff (L : ℝ) (x : EgoBicycleState)
    (u : EgoBicycleControl) :
    egoBicycleContinuousRHS L x u = egoBicycleContinuousRHSPathVel L x u ↔ x 6 = x 5 := by
  constructor
  · intro h
    simpa [egoBicycleContinuousRHS, egoBicycleContinuousRHSPathVel] using
      congr_arg (fun v : EgoBicycleState ↦ v 5) h
  · intro h; ext i
    fin_cases i <;> simp [egoBicycleContinuousRHS, egoBicycleContinuousRHSPathVel, h]

/-- Discrete-time forward Euler state transition map $f(x, u) = x + T_{\mathrm{s}} \dot{x}$. -/
noncomputable def egoBicycleDiscreteStep (Ts L : ℝ) (x : EgoBicycleState) (u : EgoBicycleControl) :
    EgoBicycleState := x + Ts • egoBicycleContinuousRHS L x u

/-- Unfolding equation for `egoBicycleDiscreteStep`. -/
theorem egoBicycleDiscreteStep_def (Ts L : ℝ) (x : EgoBicycleState) (u : EgoBicycleControl) :
    egoBicycleDiscreteStep Ts L x u = x + Ts • egoBicycleContinuousRHS L x u := rfl

/-- Linear output matrix $C \in \mathbb{R}^{2 \times 7}$ projecting onto $y = [p_x, p_y]^\top$. -/
def egoBicycleOutputMat : Matrix (Fin 2) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Unfolding equation for `egoBicycleOutputMat`. -/
theorem egoBicycleOutputMat_def :
    egoBicycleOutputMat = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 := rfl

/-- Bundled `EgoVehicleSystem 7 3 2` instance for the 7-state kinematic bicycle ego model. -/
noncomputable def egoBicycleSystem (Ts L : ℝ) (X : Set EgoBicycleState)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) (U : Set EgoBicycleControl) (Xf : Set EgoBicycleState) :
    EgoVehicleSystem 7 3 2 := ⟨egoBicycleDiscreteStep Ts L, egoBicycleOutputMat, X, Y, U, Xf⟩

/-- Step map of `egoBicycleSystem`. -/
@[simp, grind =] theorem egoBicycleSystem_step (Ts L : ℝ) (X : Set EgoBicycleState)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) (U : Set EgoBicycleControl) (Xf : Set EgoBicycleState) :
    (egoBicycleSystem Ts L X Y U Xf).step = egoBicycleDiscreteStep Ts L := rfl

/-- First output coordinate ($p_x$) of `egoBicycleSystem.egoOutput`. -/
@[simp, grind =] theorem egoBicycleSystem_egoOutput_zero (Ts L : ℝ) (X : Set EgoBicycleState)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) (U : Set EgoBicycleControl) (Xf : Set EgoBicycleState)
    (x : EgoBicycleState) : (egoBicycleSystem Ts L X Y U Xf).egoOutput x 0 = x 0 := by
  change (egoBicycleOutputMat *ᵥ x.ofLp) 0 = x 0
  simp [egoBicycleOutputMat, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]

/-- Second output coordinate ($p_y$) of `egoBicycleSystem.egoOutput`. -/
@[simp, grind =] theorem egoBicycleSystem_egoOutput_one (Ts L : ℝ) (X : Set EgoBicycleState)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) (U : Set EgoBicycleControl) (Xf : Set EgoBicycleState)
    (x : EgoBicycleState) : (egoBicycleSystem Ts L X Y U Xf).egoOutput x 1 = x 1 := by
  change (egoBicycleOutputMat *ᵥ x.ofLp) 1 = x 1
  simp [egoBicycleOutputMat, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]

/-- Exact Cartesian output formula $y = [p_x, p_y]^\top$ for `egoBicycleSystem.egoOutput`. -/
theorem egoBicycleSystem_egoOutput_eq (Ts L : ℝ) (X : Set EgoBicycleState)
    (Y : Set (EuclideanSpace ℝ (Fin 2))) (U : Set EgoBicycleControl) (Xf : Set EgoBicycleState)
    (x : EgoBicycleState) :
    (egoBicycleSystem Ts L X Y U Xf).egoOutput x = WithLp.toLp 2 ![x 0, x 1] := by
  ext i; fin_cases i
  · exact egoBicycleSystem_egoOutput_zero Ts L X Y U Xf x
  · exact egoBicycleSystem_egoOutput_one Ts L X Y U Xf x

/-- Velocity-dependent minimal safety distance $d_{\mathrm{safe}}(x) = t_{\mathrm{headway}} v$. -/
def egoVelocitySafetyDistance (tHeadway : ℝ) (x : EgoBicycleState) : ℝ := tHeadway * x 2

/-- Unfolding equation for `egoVelocitySafetyDistance`. -/
theorem egoVelocitySafetyDistance_def (tHeadway : ℝ) (x : EgoBicycleState) :
    egoVelocitySafetyDistance tHeadway x = tHeadway * x 2 := rfl

/-- Evaluation of `egoVelocitySafetyDistance` on `mkEgoBicycleState`. -/
@[simp, grind =] theorem egoVelocitySafetyDistance_mkEgoBicycleState
    (tHeadway px py v psi d vs s : ℝ) :
    egoVelocitySafetyDistance tHeadway (mkEgoBicycleState px py v psi d vs s) = tHeadway * v := rfl

/-- Initial and reference ego vehicle speed $v_{\mathrm{ref}} = 30\,\mathrm{km/h}$. -/
def egoRefSpeedKmh : ℝ := 30

/-- Initial and reference ego vehicle speed $v_{\mathrm{ref}} = 25 / 3\,\mathrm{m/s}$. -/
noncomputable def egoRefSpeedMps : ℝ := 25 / 3

/-- Unfolding equation for `egoRefSpeedMps`. -/
theorem egoRefSpeedMps_def : egoRefSpeedMps = 25 / 3 := rfl

/-- Unit conversion identity $30\,\mathrm{km/h} / 3.6 = 25 / 3\,\mathrm{m/s}$. -/
theorem egoRefSpeedMps_eq_kmh_div : egoRefSpeedKmh / (18 / 5) = egoRefSpeedMps := by
  norm_num [egoRefSpeedKmh, egoRefSpeedMps]

/-- At $v_0 = 25 / 3\,\mathrm{m/s}$ ($30\,\mathrm{km/h}$) with $1\,\mathrm{s}$ headway, the minimal
safety distance equals $25 / 3\,\mathrm{m} \approx 8.33333333333333\,\mathrm{m}$. -/
theorem egoVelocitySafetyDistance_at_refSpeed (px py psi d vs s : ℝ) :
    egoVelocitySafetyDistance 1 (mkEgoBicycleState px py egoRefSpeedMps psi d vs s) = 25 / 3 ∧
      |(25 : ℝ) / 3 - 833333333333333 / 100000000000000| < 1 / 10 ^ 13 :=
  ⟨by simp [egoRefSpeedMps], by norm_num⟩

/-- Straight intersection-crossing state reference trajectory at constant speed $v_0$. -/
noncomputable def straightCrossingStateRef (Ts px₀ py₀ v₀ psi₀ : ℝ) (k : ℕ) : EgoBicycleState :=
  mkEgoBicycleState (px₀ + (k : ℝ) * Ts * (v₀ * Real.cos psi₀))
    (py₀ + (k : ℝ) * Ts * (v₀ * Real.sin psi₀)) v₀ psi₀ 0 0 0

/-- Unfolding equation for `straightCrossingStateRef`. -/
theorem straightCrossingStateRef_def (Ts px₀ py₀ v₀ psi₀ : ℝ) (k : ℕ) :
    straightCrossingStateRef Ts px₀ py₀ v₀ psi₀ k =
      mkEgoBicycleState (px₀ + (k : ℝ) * Ts * (v₀ * Real.cos psi₀))
        (py₀ + (k : ℝ) * Ts * (v₀ * Real.sin psi₀)) v₀ psi₀ 0 0 0 := rfl

/-- Straight intersection-crossing Cartesian output reference trajectory. -/
noncomputable def straightCrossingOutputRef (Ts px₀ py₀ v₀ psi₀ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  ![px₀ + (k : ℝ) * Ts * (v₀ * Real.cos psi₀), py₀ + (k : ℝ) * Ts * (v₀ * Real.sin psi₀)]

/-- Unfolding equation for `straightCrossingOutputRef`. -/
theorem straightCrossingOutputRef_def (Ts px₀ py₀ v₀ psi₀ : ℝ) (k : ℕ) :
    straightCrossingOutputRef Ts px₀ py₀ v₀ psi₀ k = WithLp.toLp 2
      ![px₀ + (k : ℝ) * Ts * (v₀ * Real.cos psi₀),
        py₀ + (k : ℝ) * Ts * (v₀ * Real.sin psi₀)] := rfl

/-- Under zero control input $u = 0$, `egoBicycleDiscreteStep` advances `straightCrossingStateRef`
from step $k$ to step $k + 1$. -/
theorem egoBicycleDiscreteStep_straightCrossingStateRef (Ts L px₀ py₀ v₀ psi₀ : ℝ) (k : ℕ) :
    egoBicycleDiscreteStep Ts L (straightCrossingStateRef Ts px₀ py₀ v₀ psi₀ k) 0 =
      straightCrossingStateRef Ts px₀ py₀ v₀ psi₀ (k + 1) := by
  ext i; fin_cases i <;>
    simp [egoBicycleDiscreteStep, egoBicycleContinuousRHS, straightCrossingStateRef, Nat.cast_add]
    <;> ring

/-- Stationary zero-speed, zero-path-parameter bicycle state is a fixed point of
`egoBicycleDiscreteStep` under zero control. -/
theorem egoBicycleDiscreteStep_stationary_zero (Ts L px py : ℝ) :
    egoBicycleDiscreteStep Ts L (mkEgoBicycleState px py 0 0 0 0 0) 0 =
      mkEgoBicycleState px py 0 0 0 0 0 := by
  ext i; fin_cases i <;> simp [egoBicycleDiscreteStep, egoBicycleContinuousRHS]

/-- The state rollout of `egoBicycleSystem` from `straightCrossingStateRef Ts px₀ py₀ v₀ psi₀ 0`
under zero control equals `straightCrossingStateRef Ts px₀ py₀ v₀ psi₀`. -/
theorem egoStateRollout_straightCrossingStateRef (Ts L px₀ py₀ v₀ psi₀ : ℝ)
    (X : Set EgoBicycleState) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (U : Set EgoBicycleControl) (Xf : Set EgoBicycleState) (k : ℕ) :
    (egoBicycleSystem Ts L X Y U Xf).egoStateRollout
        (straightCrossingStateRef Ts px₀ py₀ v₀ psi₀ 0) (fun _ ↦ 0) k =
      straightCrossingStateRef Ts px₀ py₀ v₀ psi₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [EgoVehicleSystem.egoStateRollout_succ, ih]
    exact egoBicycleDiscreteStep_straightCrossingStateRef Ts L px₀ py₀ v₀ psi₀ k

/-- **Trackable reference satisfaction on the 7-state kinematic bicycle model:** any straight
intersection-crossing reference trajectory within `X` and `Y` with `0 ∈ U` satisfies
`IsTrackableReference`. -/
theorem isTrackableReference_egoBicycleSystem_straightCrossing (Ts L px₀ py₀ v₀ psi₀ : ℝ)
    (X : Set EgoBicycleState) (Y : Set (EuclideanSpace ℝ (Fin 2)))
    (U : Set EgoBicycleControl) (Xf : Set EgoBicycleState) (hu0 : (0 : EgoBicycleControl) ∈ U)
    (hx : ∀ k, straightCrossingStateRef Ts px₀ py₀ v₀ psi₀ k ∈ X)
    (hy : ∀ k, straightCrossingOutputRef Ts px₀ py₀ v₀ psi₀ k ∈ Y) :
    (egoBicycleSystem Ts L X Y U Xf).IsTrackableReference
      (straightCrossingStateRef Ts px₀ py₀ v₀ psi₀)
      (straightCrossingOutputRef Ts px₀ py₀ v₀ psi₀) := fun k ↦
  ⟨hx k, hy k, by rw [egoBicycleSystem_egoOutput_eq]; rfl, 0, hu0,
    (egoBicycleDiscreteStep_straightCrossingStateRef Ts L px₀ py₀ v₀ psi₀ k).symm⟩

end EgoBicycleModel

end Papers.arxiv_2303_04725
