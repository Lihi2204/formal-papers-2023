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

public import Papers.arxiv_2303_04725.EgoBicycleModel

/-!
# Section 4.3: Multi-Mode MPC Intersection Crossing and Intended-Domain Non-Vacuity

Formalization of Subsection 4.3 (`Simulation.tex:83-156`, Figures 2–5) of Johanna Bethge, Maik
Pfefferkorn, Alexander Rose, Jan Peters, and Rolf Findeisen, *Model Predictive Control with
Gaussian-Process-Supported Dynamical Constraints for Autonomous Vehicles*, `arXiv:2303.04725v1`,
under standard Lean axioms:

1. **Online Classification Mode Pruning (`Classification.tikz`, Figure 3)**:
   `fig3ProbAtZero`, `fig3ProbAt328`, `fig3ProbAt336`, `fig3ProbSeq`,
   `likelyIntentionsSeq_fig3_evolution`, and `probConstraintSatisfactionBound_fig3ProbAt336`.
2. **Intersection Positions and Safety Distance Verification (`Scenario.tikz`,
   `distanceActual.tikz`, Figures 2 and 5)**:
   `fig2TargetPosAtIdentification`, `fig2EgoPosAtIdentification`, `fig5SafetyDistAtIdentification`,
   `fig5ActualDistAtClosestApproach`, `fig5SafetyDistAtClosestApproach`, and
   `fig2_fig5_safety_distance_satisfied`.
3. **Non-Degenerate Intended-Domain Joint Non-Vacuity Witness**:
   `exists_bicycle_gp_multiModeMPC_theorem3_witness` jointly instantiates `egoBicycleSystem` with
   strictly proper constraint sets (`stateSet ≠ Set.univ`, `outputSet ≠ Set.univ`,
   `inputSet ≠ Set.univ`), a genuine `zeroMeanSquaredExpVelocityGP` with strictly positive
   Chebyshev safety margins for $j \ge 1$, a non-Dirac probability measure on `Fin 3 × Bool`
   assigning strictly positive probability to all three modes of `TargetIntention`, and the full
   `thm_chebyshev_gp_multiModeMPC_safety_guarantee` over horizon $N = 40$.

## Main declarations

- `Papers.arxiv_2303_04725.fig3ProbAtZero`, `Papers.arxiv_2303_04725.fig3ProbAt328`,
  `Papers.arxiv_2303_04725.fig3ProbAt336`, `Papers.arxiv_2303_04725.fig3ProbSeq`,
  `Papers.arxiv_2303_04725.likelyIntentionsSeq_fig3_evolution`,
  `Papers.arxiv_2303_04725.probConstraintSatisfactionBound_fig3ProbAt336`
- `Papers.arxiv_2303_04725.fig2TargetPosAtIdentification`,
  `Papers.arxiv_2303_04725.fig2EgoPosAtIdentification`,
  `Papers.arxiv_2303_04725.fig2_fig5_safety_distance_satisfied`,
  `Papers.arxiv_2303_04725.exists_bicycle_gp_multiModeMPC_theorem3_witness`

## Source correspondence

- `Simulation.tex` Section 4.3 (`Simulation.tex:83-156`,
  `Classification.tikz`, `Scenario.tikz`, `Velocities.tikz`, `distanceActual.tikz`): all
  declarations in this module.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Matrix MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2303_04725

section IntersectionCrossingScenario

/-- Online intention classification probability distribution at initial time $t = 0\,\mathrm{s}$
(`Classification.tikz`). -/
noncomputable def fig3ProbAtZero : TargetIntention → ℝ
  | .turningRight => 476537259214817 / 1000000000000000
  | .straightOn => 422840826377894 / 1000000000000000
  | .turningLeft => 100621914407289 / 1000000000000000

/-- Online intention classification probability distribution at $t = 3.28\,\mathrm{s}$
(`Classification.tikz`). -/
noncomputable def fig3ProbAt328 : TargetIntention → ℝ
  | .turningRight => 833276848759726 / 1000000000000000
  | .straightOn => 154200147053541 / 1000000000000000
  | .turningLeft => 12523004186733 / 1000000000000000

/-- Online intention classification distribution at identification $t = 3.36\,\mathrm{s}$
(`Classification.tikz`). -/
noncomputable def fig3ProbAt336 : TargetIntention → ℝ
  | .turningRight => 851827723711528 / 1000000000000000
  | .straightOn => 135518128599178 / 1000000000000000
  | .turningLeft => 12654147689294 / 1000000000000000

/-- Three-stage online classification probability sequence across $t = 0, 3.28, 3.36\,\mathrm{s}$.
-/
noncomputable def fig3ProbSeq : ℕ → TargetIntention → ℝ
  | 0 => fig3ProbAtZero | 1 => fig3ProbAt328 | _ => fig3ProbAt336

/-- Each of `fig3ProbAtZero`, `fig3ProbAt328`, and `fig3ProbAt336` sums to $1$. -/
theorem sum_fig3Prob_eq_one :
    (∑ i : TargetIntention, fig3ProbAtZero i = 1) ∧ (∑ i : TargetIntention, fig3ProbAt328 i = 1) ∧
      (∑ i : TargetIntention, fig3ProbAt336 i = 1) := by
  have hU : (Finset.univ : Finset TargetIntention) = {.turningRight, .turningLeft, .straightOn} :=
    rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [hU] <;> simp [fig3ProbAtZero, fig3ProbAt328, fig3ProbAt336] <;>
    norm_num

/-- At $t = 0\,\mathrm{s}$, left-turning ($0.1006 < 0.15$) is pruned, leaving two modes. -/
theorem updateLikelyIntentions_fig3ProbAtZero :
    updateLikelyIntentions simClassificationThreshold Finset.univ fig3ProbAtZero =
      {.turningRight, .straightOn} := by
  ext i; fin_cases i <;>
    simp [simClassificationThreshold_def, fig3ProbAtZero] <;> norm_num

/-- At $t = 3.28\,\mathrm{s}$, both `.turningRight` and `.straightOn` remain active. -/
theorem updateLikelyIntentions_fig3ProbAt328 :
    updateLikelyIntentions simClassificationThreshold
        {.turningRight, .straightOn} fig3ProbAt328 = {.turningRight, .straightOn} := by
  ext i; fin_cases i <;>
    simp [simClassificationThreshold_def, fig3ProbAt328] <;> norm_num

/-- At $t = 3.36\,\mathrm{s}$, `.straightOn` ($0.1355 < 0.15$) is pruned, uniquely identifying
`{.turningRight}`. -/
theorem updateLikelyIntentions_fig3ProbAt336 :
    updateLikelyIntentions simClassificationThreshold
        {.turningRight, .straightOn} fig3ProbAt336 = {.turningRight} := by
  ext i; fin_cases i <;>
    simp [simClassificationThreshold_def, fig3ProbAt336] <;> norm_num

/-- Complete three-stage evolution of `likelyIntentionsSeq` along `fig3ProbSeq`. -/
theorem likelyIntentionsSeq_fig3_evolution :
    likelyIntentionsSeq simClassificationThreshold fig3ProbSeq 0 = Finset.univ ∧
      likelyIntentionsSeq simClassificationThreshold fig3ProbSeq 1 =
        {.turningRight, .straightOn} ∧
      likelyIntentionsSeq simClassificationThreshold fig3ProbSeq 2 =
        {.turningRight, .straightOn} ∧
      likelyIntentionsSeq simClassificationThreshold fig3ProbSeq 3 = {.turningRight} := by
  have h1 : likelyIntentionsSeq simClassificationThreshold fig3ProbSeq 1 =
      {.turningRight, .straightOn} := updateLikelyIntentions_fig3ProbAtZero
  have h2 : likelyIntentionsSeq simClassificationThreshold fig3ProbSeq 2 =
      {.turningRight, .straightOn} := by
    rw [likelyIntentionsSeq_succ, h1]; exact updateLikelyIntentions_fig3ProbAt328
  have h3 : likelyIntentionsSeq simClassificationThreshold fig3ProbSeq 3 = {.turningRight} := by
    rw [likelyIntentionsSeq_succ, h2]; exact updateLikelyIntentions_fig3ProbAt336
  exact ⟨rfl, h1, h2, h3⟩

/-- At intention identification ($t = 3.36\,\mathrm{s}$), `probConstraintSatisfactionBound` equals
$0.841827723711528 > 0.84 > 1 - \omega - 2 \epsilon_{\mathrm{P}} = 0.69$. -/
theorem probConstraintSatisfactionBound_fig3ProbAt336 :
    probConstraintSatisfactionBound simViolationProb {.turningRight} fig3ProbAt336 =
        841827723711528 / 1000000000000000 ∧
      84 / 100 < probConstraintSatisfactionBound simViolationProb {.turningRight} fig3ProbAt336 ∧
      1 - simViolationProb - 2 * simClassificationThreshold <
        probConstraintSatisfactionBound simViolationProb {.turningRight} fig3ProbAt336 := by
  have hSdiff : (Finset.univ : Finset TargetIntention) \ {.turningRight} =
      {.turningLeft, .straightOn} := by decide
  have hVal : probConstraintSatisfactionBound simViolationProb {.turningRight} fig3ProbAt336 =
      841827723711528 / 1000000000000000 := by
    rw [probConstraintSatisfactionBound_def, hSdiff]
    simp [simViolationProb_def, fig3ProbAt336]; norm_num
  refine ⟨hVal, by rw [hVal]; norm_num, ?_⟩
  rw [hVal, simViolationProb_def, simClassificationThreshold_def]; norm_num

/-- Target vehicle Cartesian position $(5.262, 10.982)$ at intention identification
(`Scenario.tikz`). -/
noncomputable def fig2TargetPosAtIdentification : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5262 / 1000, 10982 / 1000]

/-- Ego vehicle Cartesian position $(3.47591992120239, 1.19812069376644)$ at identification
(`Scenario.tikz`). -/
noncomputable def fig2EgoPosAtIdentification : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![347591992120239 / 100000000000000, 119812069376644 / 100000000000000]

/-- Minimal safety distance $d_{\mathrm{safe}}(3.36\,\mathrm{s}) = 4.81942948620269\,\mathrm{m}$
(`distanceActual.tikz`). -/
noncomputable def fig5SafetyDistAtIdentification : ℝ := 481942948620269 / 100000000000000

/-- Minimum actual ego-to-target distance $d(4.52\,\mathrm{s}) = 6.88069895761461\,\mathrm{m}$
(`distanceActual.tikz`). -/
noncomputable def fig5ActualDistAtClosestApproach : ℝ := 688069895761461 / 100000000000000

/-- Upper-bracketing minimal safety distance $d_{\mathrm{safe}}(4.68\,\mathrm{s}) =
5.80243613708252\,\mathrm{m}$ around closest approach $t = 4.52\,\mathrm{s}$
(`distanceActual.tikz:491-492`, where $d_{\mathrm{safe}}(4.44\,\mathrm{s}) \approx 5.748$ and
$d_{\mathrm{safe}}(4.68\,\mathrm{s}) \approx 5.802\,\mathrm{m}$). -/
noncomputable def fig5SafetyDistAtClosestApproach : ℝ := 580243613708252 / 100000000000000

/-- Verification of actual safety distance satisfaction at identification and closest approach. -/
theorem fig2_fig5_safety_distance_satisfied :
    994 / 100 < predictedDistance fig2EgoPosAtIdentification fig2TargetPosAtIdentification ∧
      fig5SafetyDistAtIdentification <
        predictedDistance fig2EgoPosAtIdentification fig2TargetPosAtIdentification ∧
      fig5SafetyDistAtClosestApproach < fig5ActualDistAtClosestApproach := by
  have hDist : 994 / 100 <
      predictedDistance fig2EgoPosAtIdentification fig2TargetPosAtIdentification := by
    rw [predictedDistance_def, EuclideanSpace.norm_eq]; apply Real.lt_sqrt_of_sq_lt
    simp [fig2EgoPosAtIdentification, fig2TargetPosAtIdentification, Fin.sum_univ_two]; norm_num
  refine ⟨hDist, lt_trans (by norm_num [fig5SafetyDistAtIdentification]) hDist, ?_⟩
  norm_num [fig5SafetyDistAtClosestApproach, fig5ActualDistAtClosestApproach]

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

private lemma twoPointSymmetric_mean_var {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {a b : Ω} (μ σ : ℝ) (f : Ω → ℝ)
    (hfa : f a = μ - σ) (hfb : f b = μ + σ) :
    let Q : Measure Ω := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
    IsProbabilityMeasure Q ∧ MemLp f 2 Q ∧ (∫ ω, f ω ∂Q = μ) ∧ Var[f; Q] = σ ^ 2 := by
  intro Q
  have hQprob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hInt : ∀ g : Ω → ℝ, Integrable g Q := fun g ↦
    Integrable.add_measure
      ((integrable_dirac (a := a) (f := g) (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (a := b) (f := g) (by simp)).smul_measure (by norm_num))
  have hEval : ∀ g : Ω → ℝ, ∫ ω, g ω ∂Q = (1 / 2 : ℝ) * g a + (1 / 2 : ℝ) * g b := fun g ↦ by
    have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
      (integrable_dirac (a := a) (f := g) (by simp)).smul_measure (by norm_num)
    have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
      (integrable_dirac (a := b) (f := g) (by simp)).smul_measure (by norm_num)
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    simp only [smul_eq_mul]
  have hMean : ∫ ω, f ω ∂Q = μ := by rw [hEval f, hfa, hfb]; ring
  have hMem : MemLp f 2 Q := by
    rw [memLp_two_iff_integrable_sq_norm (hInt f).aestronglyMeasurable]
    exact hInt _
  have hVar : Var[f; Q] = σ ^ 2 := by
    rw [variance_eq_integral hMem.aemeasurable, hMean, hEval (fun ω ↦ (f ω - μ) ^ 2), hfa, hfb]
    ring
  exact ⟨hQprob, hMem, hMean, hVar⟩

private noncomputable def witnessGP : HumanDriverVelocityGP :=
  zeroMeanSquaredExpVelocityGP (1 / 10000) 1 (1 / 100) (1 / 10000) 1 (1 / 100)
    (fun (_ : Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0 0

private lemma witnessGP_meanX : witnessGP.meanX = 0 := by
  ext x
  simp [witnessGP, zeroMeanSquaredExpVelocityGP_def, humanDriverSquaredExpVelocityGP_meanX,
    ProbabilityTheory.gpPosteriorMean_apply]

private lemma witnessGP_meanY : witnessGP.meanY = 0 := by
  ext x
  simp [witnessGP, zeroMeanSquaredExpVelocityGP_def, humanDriverSquaredExpVelocityGP_meanY,
    ProbabilityTheory.gpPosteriorMean_apply]

private lemma witnessGP_varX_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 10000 : ℝ) ≤ witnessGP.varX x ∧ witnessGP.varX x ≤ 2 / 10000 := by
  have hCovK : ProbabilityTheory.IsCovarianceKernel
      (ProbabilityTheory.squaredExpKernel (V := EuclideanSpace ℝ (Fin 2)) (1 / 10000) 1) :=
    ProbabilityTheory.isCovarianceKernel_squaredExpKernel (by norm_num) (by norm_num)
  have hnn : 0 ≤ ProbabilityTheory.gpPosteriorVar
      (ProbabilityTheory.squaredExpKernel (1 / 10000) 1) (fun (_ : Fin 1) ↦ 0) (1 / 100) x :=
    ProbabilityTheory.gpPosteriorVar_nonneg hCovK _ (by norm_num) x
  have hle : ProbabilityTheory.gpPosteriorVar
      (ProbabilityTheory.squaredExpKernel (1 / 10000) 1) (fun (_ : Fin 1) ↦ 0) (1 / 100) x ≤
      ProbabilityTheory.squaredExpKernel (1 / 10000) 1 x x :=
    ProbabilityTheory.gpPosteriorVar_le_prior hCovK _ (1 / 100) x
  have hdiag : ProbabilityTheory.squaredExpKernel (1 / 10000) 1 x x = 1 / 10000 := by simp
  simp only [witnessGP, zeroMeanSquaredExpVelocityGP_def, humanDriverSquaredExpVelocityGP_varX,
    gpPosteriorNoisyVar_apply]
  constructor <;> linarith [show ((1 / 100 : ℝ) ^ 2) = 1 / 10000 by norm_num]

private lemma witnessGP_varY_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 10000 : ℝ) ≤ witnessGP.varY x ∧ witnessGP.varY x ≤ 2 / 10000 :=
  witnessGP_varX_bounds x

private lemma witnessGP_meanRoll (p₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    humanDriverMeanRollout witnessGP simSamplingTime p₀ j = p₀ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [humanDriverMeanRollout_succ, ih]; ext c; fin_cases c <;>
      simp [humanDriverEulerMeanStep_apply, witnessGP_meanX, witnessGP_meanY]

private lemma gradient_zero_fun (μ : EuclideanSpace ℝ (Fin 2)) :
    gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) μ = 0 := by
  have hf : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) 0) μ := by
    simpa using hasFDerivAt_const (0 : ℝ) μ
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

private lemma witnessGP_velVarX (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    humanDriverVelVarX witnessGP μ S = witnessGP.varX μ := by
  rw [humanDriverVelVarX_def, gpLinearizedPredVar_apply, witnessGP_meanX, gradient_zero_fun]
  simp

private lemma witnessGP_velVarY (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    humanDriverVelVarY witnessGP μ S = witnessGP.varY μ := by
  rw [humanDriverVelVarY_def, gpLinearizedPredVar_apply, witnessGP_meanY, gradient_zero_fun]
  simp

private lemma witnessGP_posVarX_pos (p₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) :
    0 < humanDriverPosVarX witnessGP simSamplingTime p₀ j := by
  rw [humanDriverPosVarX_eq_sum]
  refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  · rw [witnessGP_velVarX]
    have hb := (witnessGP_varX_bounds (humanDriverMeanRollout witnessGP simSamplingTime p₀ t)).1
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · rw [witnessGP_velVarX]
    have hb := (witnessGP_varX_bounds (humanDriverMeanRollout witnessGP simSamplingTime p₀ 0)).1
    exact mul_pos (sq_pos_of_pos simSamplingTime_pos) (by linarith)

private lemma witnessGP_posVarY_pos (p₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) :
    0 < humanDriverPosVarY witnessGP simSamplingTime p₀ j := by
  rw [humanDriverPosVarY_eq_sum]
  refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  · rw [witnessGP_velVarY]
    have hb := (witnessGP_varY_bounds (humanDriverMeanRollout witnessGP simSamplingTime p₀ t)).1
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · rw [witnessGP_velVarY]
    have hb := (witnessGP_varY_bounds (humanDriverMeanRollout witnessGP simSamplingTime p₀ 0)).1
    exact mul_pos (sq_pos_of_pos simSamplingTime_pos) (by linarith)

private lemma witnessGP_posVarX_le (p₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ}
    (hj : j < simHorizonLength) :
    humanDriverPosVarX witnessGP simSamplingTime p₀ j ≤ 40 * (1 / 25 : ℝ) ^ 2 * (2 / 10000) := by
  rw [humanDriverPosVarX_eq_sum]
  calc ∑ t ∈ Finset.range j, simSamplingTime ^ 2 *
        humanDriverVelVarX witnessGP (humanDriverMeanRollout witnessGP simSamplingTime p₀ t)
          (humanDriverCovRollout witnessGP simSamplingTime p₀ t)
    _ ≤ ∑ _t ∈ Finset.range j, (1 / 25 : ℝ) ^ 2 * (2 / 10000) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [witnessGP_velVarX, simSamplingTime_def]
        exact mul_le_mul_of_nonneg_left
          (witnessGP_varX_bounds (humanDriverMeanRollout witnessGP simSamplingTime p₀ t)).2
          (sq_nonneg _)
    _ = (j : ℝ) * ((1 / 25 : ℝ) ^ 2 * (2 / 10000)) := by simp
    _ ≤ 40 * (1 / 25 : ℝ) ^ 2 * (2 / 10000) := by
        have hjR : (j : ℝ) ≤ 40 := by exact_mod_cast (le_of_lt hj)
        nlinarith

private lemma witnessGP_posVarY_le (p₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ}
    (hj : j < simHorizonLength) :
    humanDriverPosVarY witnessGP simSamplingTime p₀ j ≤ 40 * (1 / 25 : ℝ) ^ 2 * (2 / 10000) := by
  rw [humanDriverPosVarY_eq_sum]
  calc ∑ t ∈ Finset.range j, simSamplingTime ^ 2 *
        humanDriverVelVarY witnessGP (humanDriverMeanRollout witnessGP simSamplingTime p₀ t)
          (humanDriverCovRollout witnessGP simSamplingTime p₀ t)
    _ ≤ ∑ _t ∈ Finset.range j, (1 / 25 : ℝ) ^ 2 * (2 / 10000) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [witnessGP_velVarY, simSamplingTime_def]
        exact mul_le_mul_of_nonneg_left
          (witnessGP_varY_bounds (humanDriverMeanRollout witnessGP simSamplingTime p₀ t)).2
          (sq_nonneg _)
    _ = (j : ℝ) * ((1 / 25 : ℝ) ^ 2 * (2 / 10000)) := by simp
    _ ≤ 40 * (1 / 25 : ℝ) ^ 2 * (2 / 10000) := by
        have hjR : (j : ℝ) ≤ 40 := by exact_mod_cast (le_of_lt hj)
        nlinarith

private def witnessMode : Fin 3 × Bool → TargetIntention := fun ω ↦
  match ω.1 with | 0 => .turningRight | 1 => .straightOn | 2 => .turningLeft

private noncomputable def witnessProbMeasure : Measure (Fin 3 × Bool) :=
  (43 / 100 : ℝ≥0∞) • Measure.dirac (0, false) + (43 / 100 : ℝ≥0∞) • Measure.dirac (0, true) +
  (13 / 200 : ℝ≥0∞) • Measure.dirac (1, false) + (13 / 200 : ℝ≥0∞) • Measure.dirac (1, true) +
  (1 / 200 : ℝ≥0∞) • Measure.dirac (2, false) + (1 / 200 : ℝ≥0∞) • Measure.dirac (2, true)

private lemma witnessProbMeasure_isProb : IsProbabilityMeasure witnessProbMeasure := by
  refine ⟨?_⟩
  simp only [witnessProbMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  have h43 : (43 / 100 : ℝ≥0∞) = (86 : ℝ≥0∞) / 200 := by
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  rw [h43, ← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div,
    ← ENNReal.add_div]
  have hsum : (86 : ℝ≥0∞) + 86 + 13 + 13 + 1 + 1 = 200 := by norm_num
  rw [hsum, ENNReal.div_self (by norm_num) (by norm_num)]

private lemma witnessProbMeasure_mode_right :
    witnessProbMeasure {ω' : Fin 3 × Bool | witnessMode ω' = .turningRight} = (43 / 50 : ℝ≥0∞) := by
  have hm : MeasurableSet {ω' : Fin 3 × Bool | witnessMode ω' = .turningRight} := .of_discrete
  simp only [witnessProbMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simp only [witnessMode, ↓reduceIte, mul_one, mul_zero, add_zero,
    show TargetIntention.straightOn ≠ .turningRight by decide,
    show TargetIntention.turningLeft ≠ .turningRight by decide]
  rw [← ENNReal.add_div, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

private lemma witnessProbMeasure_mode_straight :
    witnessProbMeasure {ω' : Fin 3 × Bool | witnessMode ω' = .straightOn} = (13 / 100 : ℝ≥0∞) := by
  have hm : MeasurableSet {ω' : Fin 3 × Bool | witnessMode ω' = .straightOn} := .of_discrete
  simp only [witnessProbMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simp only [witnessMode, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    show TargetIntention.turningRight ≠ .straightOn by decide,
    show TargetIntention.turningLeft ≠ .straightOn by decide]
  rw [← ENNReal.add_div, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

private lemma witnessProbMeasure_mode_left :
    witnessProbMeasure {ω' : Fin 3 × Bool | witnessMode ω' = .turningLeft} = (1 / 100 : ℝ≥0∞) := by
  have hm : MeasurableSet {ω' : Fin 3 × Bool | witnessMode ω' = .turningLeft} := .of_discrete
  simp only [witnessProbMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simp only [witnessMode, ↓reduceIte, mul_one, mul_zero, zero_add,
    show TargetIntention.turningRight ≠ .turningLeft by decide,
    show TargetIntention.straightOn ≠ .turningLeft by decide]
  rw [← ENNReal.add_div, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

private lemma witnessProbMeasure_cond_right :
    witnessProbMeasure[|{ω' : Fin 3 × Bool | witnessMode ω' = .turningRight}] =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : Fin 3), false) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : Fin 3), true) := by
  classical
  ext s hs
  have hm : MeasurableSet ({ω' : Fin 3 × Bool | witnessMode ω' = .turningRight} ∩ s) := .of_discrete
  rw [cond_apply .of_discrete witnessProbMeasure s, witnessProbMeasure_mode_right]
  simp only [witnessProbMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hs, Set.indicator_apply, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Pi.one_apply]
  simp only [witnessMode, true_and, show TargetIntention.straightOn ≠ .turningRight by decide,
    show TargetIntention.turningLeft ≠ .turningRight by decide, false_and, ↓reduceIte, mul_zero,
    add_zero]
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  have hhalf : (43 / 50 : ℝ≥0∞)⁻¹ * (43 / 100 : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_assoc (50 : ℝ≥0∞),
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, ← div_eq_mul_inv,
      ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hhalf]

private def witnessStateBox : Set EgoBicycleState := {x | 0 ≤ x 2 ∧ x 2 ≤ 15 ∧ |x 4| ≤ 1}

private def witnessOutputStrip : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0 ∧ y 0 ≤ 30}

private noncomputable def witnessControlBall : Set EgoBicycleControl := Metric.closedBall 0 5

private noncomputable def witnessX₀ : EgoBicycleState :=
  mkEgoBicycleState (fig2EgoPosAtIdentification 0) (fig2EgoPosAtIdentification 1) 0 0 0 0 0

private noncomputable def witnessSys : EgoVehicleSystem 7 3 2 :=
  egoBicycleSystem simSamplingTime 4 witnessStateBox witnessOutputStrip witnessControlBall
    {witnessX₀}

private noncomputable def witnessξActual (j : ℕ) (_i : TargetIntention) (ω : Fin 3 × Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  let μ := humanDriverMeanRollout witnessGP simSamplingTime fig2TargetPosAtIdentification j
  let sx := humanDriverPosStdX witnessGP simSamplingTime fig2TargetPosAtIdentification j
  let sy := humanDriverPosStdY witnessGP simSamplingTime fig2TargetPosAtIdentification j
  WithLp.toLp 2 ![μ 0 + (if ω.2 then sx else -sx), μ 1 + (if ω.2 then sy else -sy)]

private lemma witnessSets_ne_univ :
    witnessStateBox ≠ Set.univ ∧ witnessOutputStrip ≠ Set.univ ∧ witnessControlBall ≠ Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    have hmem : mkEgoBicycleState 0 0 20 0 0 0 0 ∈ witnessStateBox := by rw [hEq]; trivial
    norm_num [witnessStateBox] at hmem
  · intro hEq
    have hmem : (WithLp.toLp 2 ![(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ witnessOutputStrip := by
      rw [hEq]; trivial
    norm_num [witnessOutputStrip] at hmem
  · intro hEq
    have hmem : mkEgoBicycleControl 6 0 0 ∈ witnessControlBall := by rw [hEq]; trivial
    rw [witnessControlBall, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hmem
    have hsq : (6 : ℝ) ^ 2 ≤ 5 ^ 2 := by
      have h1 := (Real.sqrt_le_iff.mp hmem).2
      simpa [Fin.sum_univ_three] using h1
    norm_num at hsq

private lemma witnessProbMeasure_allPos_and_class :
    (∀ i : TargetIntention, 0 < witnessProbMeasure.real {ω' | witnessMode ω' = i}) ∧
      SatisfiesClassificationBounds {.turningRight} fig3ProbAt336
        (fun i ↦ witnessProbMeasure.real {ω' | witnessMode ω' = i}) := by
  have hR : witnessProbMeasure.real {ω' | witnessMode ω' = .turningRight} = 43 / 50 := by
    rw [Measure.real, witnessProbMeasure_mode_right, ENNReal.toReal_div]; norm_num
  have hS : witnessProbMeasure.real {ω' | witnessMode ω' = .straightOn} = 13 / 100 := by
    rw [Measure.real, witnessProbMeasure_mode_straight, ENNReal.toReal_div]; norm_num
  have hL : witnessProbMeasure.real {ω' | witnessMode ω' = .turningLeft} = 1 / 100 := by
    rw [Measure.real, witnessProbMeasure_mode_left, ENNReal.toReal_div]; norm_num
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · cases i
    · rw [hR]; norm_num
    · rw [hL]; norm_num
    · rw [hS]; norm_num
  · fin_cases i
    · simp at hi
    · dsimp only; rw [hL]; norm_num [fig3ProbAt336]
    · dsimp only; rw [hS]; norm_num [fig3ProbAt336]
  · rw [Finset.mem_singleton.mp hi]; dsimp only; rw [hR]; norm_num [fig3ProbAt336]

private lemma witnessGP_margin_bounds :
    (∀ i : TargetIntention, ∀ j, 1 ≤ j →
      0 < chebyshevSafetyMargin (fun _ ↦ witnessGP) simSamplingTime simViolationProb
        (fun _ ↦ fig2TargetPosAtIdentification) i j) ∧
    (∀ i : TargetIntention, ∀ j < simHorizonLength,
      chebyshevSafetyMargin (fun _ ↦ witnessGP) simSamplingTime simViolationProb
        (fun _ ↦ fig2TargetPosAtIdentification) i j < 1) := by
  refine ⟨fun i j hj ↦ ?_, fun i j hj ↦ ?_⟩
  · rw [chebyshevSafetyMargin_def, simChebyshevFactor_eq_ten, humanDriverPosTotalStd_def]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr
      (add_pos (witnessGP_posVarX_pos _ hj) (witnessGP_posVarY_pos _ hj)))
  · rw [chebyshevSafetyMargin_def, simChebyshevFactor_eq_ten, humanDriverPosTotalStd_def]
    have hsum : humanDriverPosVarX witnessGP simSamplingTime fig2TargetPosAtIdentification j +
        humanDriverPosVarY witnessGP simSamplingTime fig2TargetPosAtIdentification j <
        (1 / 10 : ℝ) ^ 2 := by
      linarith [witnessGP_posVarX_le fig2TargetPosAtIdentification hj,
        witnessGP_posVarY_le fig2TargetPosAtIdentification hj]
    have hsq : Real.sqrt (humanDriverPosVarX witnessGP simSamplingTime
        fig2TargetPosAtIdentification j +
        humanDriverPosVarY witnessGP simSamplingTime fig2TargetPosAtIdentification j) < 1 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; exact hsum
    linarith

private lemma witnessSys_rollout_and_feas :
    witnessSys.step witnessX₀ 0 = witnessX₀ ∧
      IsMultiModeMPCFeasible witnessSys (PathTimingLaw.integrator 1)
        (humanDriverModeStep (fun _ : TargetIntention ↦ witnessGP) simSamplingTime)
        simHorizonLength {TargetIntention.turningRight} (fun _ ↦ fig5SafetyDistAtIdentification)
        (chebyshevSafetyMargin (fun _ : TargetIntention ↦ witnessGP) simSamplingTime
          simViolationProb (fun _ ↦ fig2TargetPosAtIdentification))
        witnessX₀ 0 (fun _ ↦ fig2TargetPosAtIdentification) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hx₀_mem : witnessX₀ ∈ witnessStateBox := by simp [witnessStateBox, witnessX₀]
  have hy₀_mem : witnessSys.egoOutput witnessX₀ ∈ witnessOutputStrip := by
    rw [witnessSys, egoBicycleSystem_egoOutput_eq]
    simp [witnessOutputStrip, witnessX₀, fig2EgoPosAtIdentification]; norm_num
  have h0_ctrl : (0 : EgoBicycleControl) ∈ witnessControlBall := by simp [witnessControlBall]
  have hx₀_step : witnessSys.step witnessX₀ 0 = witnessX₀ :=
    egoBicycleDiscreteStep_stationary_zero simSamplingTime 4 _ _
  have hxRoll : ∀ j, witnessSys.egoStateRollout witnessX₀ (fun _ ↦ 0) j = witnessX₀ := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [EgoVehicleSystem.egoStateRollout_succ, ih, hx₀_step]
  have hyRoll : ∀ j, witnessSys.egoOutputRollout witnessX₀ (fun _ ↦ 0) j =
      fig2EgoPosAtIdentification := fun j ↦ by
    rw [EgoVehicleSystem.egoOutputRollout_apply, hxRoll j]; ext c; fin_cases c
    · exact egoBicycleSystem_egoOutput_zero simSamplingTime 4 _ _ _ _ witnessX₀
    · exact egoBicycleSystem_egoOutput_one simSamplingTime 4 _ _ _ _ witnessX₀
  have hsRoll : ∀ j, (PathTimingLaw.integrator 1).pathRollout 0 (fun _ ↦ 0) j ∈ Set.Ici (0 : ℝ) :=
    (PathTimingLaw.isForwardTimingLaw_integrator zero_le_one).pathRollout_mem_Ici le_rfl
      fun _ ↦ ⟨le_rfl, zero_le_one⟩
  refine ⟨hx₀_step, fun j hj ↦ ⟨by rw [hxRoll j]; exact hx₀_mem,
    by rw [EgoVehicleSystem.egoOutputRollout_apply, hxRoll j]; exact hy₀_mem,
    h0_ctrl, ⟨le_rfl, zero_le_one⟩, hsRoll j, fun i _ ↦ ?_⟩,
    by rw [hxRoll]; exact Set.mem_singleton witnessX₀, hsRoll simHorizonLength⟩
  dsimp only
  rw [referenceSafetyDistance_apply, hyRoll j, targetModeRollout_humanDriverModeStep,
    witnessGP_meanRoll]
  have hm := witnessGP_margin_bounds.2 i j hj
  have hd := fig2_fig5_safety_distance_satisfied.1
  have hds : fig5SafetyDistAtIdentification < 5 := by norm_num [fig5SafetyDistAtIdentification]
  linarith

/-- **Non-degenerate intended-domain joint non-vacuity witness for the 7-state kinematic bicycle
ego vehicle, 3-mode squared-exponential velocity GPs, online classification pruning, and
Chebyshev-discharged Multi-Mode MPC safety guarantee:** exhibits a 7-state `egoBicycleSystem` with
strictly proper constraint sets (`stateSet ≠ Set.univ`, `outputSet ≠ Set.univ`,
`inputSet ≠ Set.univ`), a genuine `zeroMeanSquaredExpVelocityGP` with strictly positive Chebyshev
safety margins for every $j \ge 1$, a non-Dirac probability measure $P$ on `Fin 3 × Bool` giving
strictly positive probability to all three modes in `TargetIntention`, and horizon $N = 40$ such
that `IsTrackableReference`, `Dynamics.IsControlInvariantSet`, `PathTimingLaw.IsForwardTimingLaw`,
`SatisfiesClassificationBounds`, `IsMultiModeMPCFeasible`, and the Chebyshev-discharged
probabilistic safety guarantee (> $84\%$) all hold simultaneously. -/
theorem exists_bicycle_gp_multiModeMPC_theorem3_witness :
    ∃ (P : Measure (Fin 3 × Bool)) (_ : IsProbabilityMeasure P)
      (sys : EgoVehicleSystem 7 3 2) (law : PathTimingLaw)
      (gp : TargetIntention → HumanDriverVelocityGP) (xRef : ℕ → EgoBicycleState)
      (yRef : ℕ → EuclideanSpace ℝ (Fin 2)) (dSafe : ℕ → ℝ) (x_k : EgoBicycleState) (s_k : ℝ)
      (p₀ : TargetIntention → EuclideanSpace ℝ (Fin 2)) (u : ℕ → EgoBicycleControl)
      (u_s : ℕ → ℝ) (iStar : Fin 3 × Bool → TargetIntention)
      (ξActual : ℕ → TargetIntention → Fin 3 × Bool → EuclideanSpace ℝ (Fin 2)),
      sys.stateSet ≠ Set.univ ∧ sys.outputSet ≠ Set.univ ∧ sys.inputSet ≠ Set.univ ∧
      sys.IsTrackableReference xRef yRef ∧
      Dynamics.IsControlInvariantSet sys.step sys.stateSet sys.inputSet sys.terminalSet ∧
      law.IsForwardTimingLaw ∧
      updateLikelyIntentions simClassificationThreshold
        {.turningRight, .straightOn} fig3ProbAt336 = {.turningRight} ∧
      (∀ i : TargetIntention, 0 < P.real {ω' : Fin 3 × Bool | iStar ω' = i}) ∧
      SatisfiesClassificationBounds {.turningRight} fig3ProbAt336
        (fun i ↦ P.real {ω' : Fin 3 × Bool | iStar ω' = i}) ∧
      (∀ i : TargetIntention, ∀ j, 1 ≤ j →
        0 < chebyshevSafetyMargin gp simSamplingTime simViolationProb p₀ i j) ∧
      IsMultiModeMPCFeasible sys law (humanDriverModeStep gp simSamplingTime)
        simHorizonLength {.turningRight} dSafe
        (chebyshevSafetyMargin gp simSamplingTime simViolationProb p₀)
        x_k s_k p₀ u u_s ∧
      84 / 100 <
        probConstraintSatisfactionBound simViolationProb {.turningRight} fig3ProbAt336 ∧
      (∀ j < simHorizonLength,
        probConstraintSatisfactionBound simViolationProb {.turningRight} fig3ProbAt336 ≤
          P.real {ω' : Fin 3 × Bool | sys.egoStateRollout x_k u j ∈ sys.stateSet ∧
            sys.egoOutputRollout x_k u j ∈ sys.outputSet ∧ u j ∈ sys.inputSet ∧
            u_s j ∈ Set.Icc law.uMin law.uMax ∧ law.pathRollout s_k u_s j ∈ Set.Ici (0 : ℝ) ∧
            sys.egoStateRollout x_k u simHorizonLength ∈ sys.terminalSet ∧
            law.pathRollout s_k u_s simHorizonLength ∈ Set.Ici (0 : ℝ) ∧
            dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j)
              (ξActual j (iStar ω') ω')}) := by
  have hx₀_mem : witnessX₀ ∈ witnessStateBox := by simp [witnessStateBox, witnessX₀]
  have h0_ctrl : (0 : EgoBicycleControl) ∈ witnessControlBall := by simp [witnessControlBall]
  have hxRef_mem : ∀ k,
      straightCrossingStateRef simSamplingTime 15 (-20) egoRefSpeedMps (Real.pi / 2) k ∈
        witnessStateBox := fun k ↦ by
    simp [witnessStateBox, straightCrossingStateRef_def, egoRefSpeedMps_def]; norm_num
  have hyRef_mem : ∀ k,
      straightCrossingOutputRef simSamplingTime 15 (-20) egoRefSpeedMps (Real.pi / 2) k ∈
        witnessOutputStrip := fun k ↦ by
    simp [witnessOutputStrip, straightCrossingOutputRef_def, Real.cos_pi_div_two]; norm_num
  have : IsProbabilityMeasure witnessProbMeasure := witnessProbMeasure_isProb
  refine ⟨witnessProbMeasure, witnessProbMeasure_isProb, witnessSys, PathTimingLaw.integrator 1,
    fun _ ↦ witnessGP,
    straightCrossingStateRef simSamplingTime 15 (-20) egoRefSpeedMps (Real.pi / 2),
    straightCrossingOutputRef simSamplingTime 15 (-20) egoRefSpeedMps (Real.pi / 2),
    fun _ ↦ fig5SafetyDistAtIdentification, witnessX₀, 0, fun _ ↦ fig2TargetPosAtIdentification,
    fun _ ↦ 0, fun _ ↦ 0, witnessMode, witnessξActual,
    witnessSets_ne_univ.1, witnessSets_ne_univ.2.1, witnessSets_ne_univ.2.2,
    isTrackableReference_egoBicycleSystem_straightCrossing simSamplingTime 4 15 (-20)
      egoRefSpeedMps (Real.pi / 2) witnessStateBox witnessOutputStrip witnessControlBall
      {witnessX₀} h0_ctrl hxRef_mem hyRef_mem,
    ⟨by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hx₀_mem,
      fun x hx ↦ ⟨0, h0_ctrl, by
        rw [Set.mem_singleton_iff.mp hx, witnessSys_rollout_and_feas.1]
        exact Set.mem_singleton witnessX₀⟩⟩,
    PathTimingLaw.isForwardTimingLaw_integrator zero_le_one,
    updateLikelyIntentions_fig3ProbAt336, witnessProbMeasure_allPos_and_class.1,
    witnessProbMeasure_allPos_and_class.2, witnessGP_margin_bounds.1,
    witnessSys_rollout_and_feas.2, probConstraintSatisfactionBound_fig3ProbAt336.2.1, ?_⟩
  intro j hj
  have hMomX := twoPointSymmetric_mean_var (a := ((0 : Fin 3), false)) (b := ((0 : Fin 3), true))
    (humanDriverMeanRollout witnessGP simSamplingTime fig2TargetPosAtIdentification j 0)
    (humanDriverPosStdX witnessGP simSamplingTime fig2TargetPosAtIdentification j)
    (fun ω' ↦ witnessξActual j .turningRight ω' 0) (by simp [witnessξActual]; ring)
    (by simp [witnessξActual])
  have hMomY := twoPointSymmetric_mean_var (a := ((0 : Fin 3), false)) (b := ((0 : Fin 3), true))
    (humanDriverMeanRollout witnessGP simSamplingTime fig2TargetPosAtIdentification j 1)
    (humanDriverPosStdY witnessGP simSamplingTime fig2TargetPosAtIdentification j)
    (fun ω' ↦ witnessξActual j .turningRight ω' 1) (by simp [witnessξActual]; ring)
    (by simp [witnessξActual])
  have hVarX_nn : 0 ≤ humanDriverPosVarX witnessGP simSamplingTime
      fig2TargetPosAtIdentification j :=
    humanDriverPosVarX_nonneg (fun x ↦ by linarith [(witnessGP_varX_bounds x).1])
      (fun x ↦ by linarith [(witnessGP_varY_bounds x).1])
      simSamplingTime fig2TargetPosAtIdentification j
  have hVarY_nn : 0 ≤ humanDriverPosVarY witnessGP simSamplingTime
      fig2TargetPosAtIdentification j :=
    humanDriverPosVarY_nonneg (fun x ↦ by linarith [(witnessGP_varX_bounds x).1])
      (fun x ↦ by linarith [(witnessGP_varY_bounds x).1])
      simSamplingTime fig2TargetPosAtIdentification j
  exact thm_chebyshev_gp_multiModeMPC_safety_guarantee witnessProbMeasure witnessSys
    (PathTimingLaw.integrator 1) (fun _ ↦ witnessGP) simSamplingTime simHorizonLength
    {.turningRight} fig3ProbAt336 (fun _ ↦ fig5SafetyDistAtIdentification) witnessX₀ 0
    (fun _ ↦ fig2TargetPosAtIdentification) (fun _ ↦ 0) (fun _ ↦ 0) witnessMode
    (witnessξActual j) simViolationProb_pos hj witnessSys_rollout_and_feas.2
    witnessProbMeasure_allPos_and_class.2 (fun _ ↦ .of_discrete)
    (fun i hi _ ↦ by
      rw [Finset.mem_singleton.mp hi, witnessProbMeasure_cond_right]; exact hMomX.2.1)
    (fun i hi _ ↦ by
      rw [Finset.mem_singleton.mp hi, witnessProbMeasure_cond_right]; exact hMomY.2.1)
    (fun i hi _ ↦ by
      rw [Finset.mem_singleton.mp hi, witnessProbMeasure_cond_right]; exact hMomX.2.2.1.symm)
    (fun i hi _ ↦ by
      rw [Finset.mem_singleton.mp hi, witnessProbMeasure_cond_right]; exact hMomY.2.2.1.symm)
    (fun i hi _ ↦ by
      rw [Finset.mem_singleton.mp hi, witnessProbMeasure_cond_right, hMomX.2.2.2,
        humanDriverPosStdX_def, Real.sq_sqrt hVarX_nn])
    (fun i hi _ ↦ by
      rw [Finset.mem_singleton.mp hi, witnessProbMeasure_cond_right, hMomY.2.2.2,
        humanDriverPosStdY_def, Real.sq_sqrt hVarY_nn])

end IntersectionCrossingScenario

end Papers.arxiv_2303_04725
