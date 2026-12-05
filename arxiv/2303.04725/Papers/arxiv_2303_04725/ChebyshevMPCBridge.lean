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

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2303_04725.HumanDriverModel
public import Papers.arxiv_2303_04725.RecursiveFeasibility

/-!
# Chebyshev-Discharged Multi-Mode MPC Safety and Recursive Feasibility Bridge

Connects the human-driver velocity Gaussian process rollout and Chebyshev confidence bounds of
Section 3.4 (`GPModelling.tex:83-119`, , Equation (8)) directly to
the Multi-Mode MPC optimal control problem and Theorem 3 guarantees of Section 2.3
(`MMConstrained.tex:100-185`, ), under standard Lean axioms:

1. **GP-Induced Mode Transition and Chebyshev Margin**:
   `humanDriverModeStep`, `targetModeRollout_humanDriverModeStep`, `chebyshevSafetyMargin`,
   `chebyshevSafetyMargin_mono`, and `chebyshev_confidence_humanDriverModeStep`.
2. **Chebyshev-Discharged Multi-Mode MPC Safety Guarantees**:
   conditional mode-moment form (`thm_chebyshev_gp_multiModeMPC_safety_guarantee`), unconditional
   union-bound form (`thm_chebyshev_gp_multiModeMPC_safety_guarantee_unconditional`), and
   single-mode specialization (`thm_chebyshev_gp_multiModeMPC_safety_guarantee_of_card_le_one`).
3. **Chebyshev-Discharged Repaired Recursive Feasibility**:
   `thm_chebyshev_gp_repaired_recursive_feasibility_of_card_le_one` discharging the one-step
   confidence event of `thm_repaired_recursive_feasibility_of_card_le_one` via the Euclidean
   Chebyshev bound.

## Main declarations

- `Papers.arxiv_2303_04725.humanDriverModeStep`,
  `Papers.arxiv_2303_04725.targetModeRollout_humanDriverModeStep`,
  `Papers.arxiv_2303_04725.chebyshevSafetyMargin`,
  `Papers.arxiv_2303_04725.chebyshev_confidence_humanDriverModeStep`
- `Papers.arxiv_2303_04725.thm_chebyshev_gp_multiModeMPC_safety_guarantee`,
  `Papers.arxiv_2303_04725.thm_chebyshev_gp_multiModeMPC_safety_guarantee_unconditional`,
  `Papers.arxiv_2303_04725.thm_chebyshev_gp_multiModeMPC_safety_guarantee_of_card_le_one`,
  `Papers.arxiv_2303_04725.thm_chebyshev_gp_repaired_recursive_feasibility_of_card_le_one`

## Source correspondence

- `GPModelling.tex` Section 3.4 (,
  Equation (8) ) and `MMConstrained.tex`
  Section 2.3 (Equations (4a)–(4h), Theorem 3 ): all
  declarations in this module.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2303_04725

section ChebyshevMPCBridge

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- Mode-specific one-step target vehicle planar position transition map induced by a family of
human-driver velocity Gaussian process surrogates `gp : I → HumanDriverVelocityGP`. -/
def humanDriverModeStep (gp : I → HumanDriverVelocityGP) (Ts : ℝ) (i : I)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  humanDriverEulerMeanStep (gp i) Ts x

/-- Unfolding equation for `humanDriverModeStep`. -/
theorem humanDriverModeStep_def (gp : I → HumanDriverVelocityGP) (Ts : ℝ) (i : I)
    (x : EuclideanSpace ℝ (Fin 2)) :
    humanDriverModeStep gp Ts i x = humanDriverEulerMeanStep (gp i) Ts x := rfl

/-- Coordinatewise evaluation of `humanDriverModeStep`. -/
@[simp, grind =] theorem humanDriverModeStep_apply (gp : I → HumanDriverVelocityGP) (Ts : ℝ)
    (i : I) (x : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    humanDriverModeStep gp Ts i x c = x c + Ts * humanDriverVelMeanVec (gp i) x c := rfl

/-- Exact bridge between the multi-mode MPC target prediction rollout `targetModeRollout` under
`humanDriverModeStep` and the forward Euler GP mean rollout `humanDriverMeanRollout`. -/
@[simp, grind =] theorem targetModeRollout_humanDriverModeStep
    (gp : I → HumanDriverVelocityGP) (Ts : ℝ) (i : I) (p₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    targetModeRollout (humanDriverModeStep gp Ts) i p₀ j =
      humanDriverMeanRollout (gp i) Ts p₀ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [targetModeRollout_succ, ih, humanDriverMeanRollout_succ]; rfl

/-- Chebyshev-tightened uncertainty safety margin $d_{\sigma,i}(j) = \nu(\omega) \sigma_i(j)$. -/
noncomputable def chebyshevSafetyMargin (gp : I → HumanDriverVelocityGP) (Ts ω : ℝ)
    (p₀ : I → EuclideanSpace ℝ (Fin 2)) (i : I) (j : ℕ) : ℝ :=
  chebyshevFactor ω * humanDriverPosTotalStd (gp i) Ts (p₀ i) j

/-- Unfolding equation for `chebyshevSafetyMargin`. -/
theorem chebyshevSafetyMargin_def (gp : I → HumanDriverVelocityGP) (Ts ω : ℝ)
    (p₀ : I → EuclideanSpace ℝ (Fin 2)) (i : I) (j : ℕ) :
    chebyshevSafetyMargin gp Ts ω p₀ i j =
      chebyshevFactor ω * humanDriverPosTotalStd (gp i) Ts (p₀ i) j := rfl

/-- At initial horizon step $j = 0$, the Chebyshev safety margin vanishes. -/
@[simp, grind =] theorem chebyshevSafetyMargin_zero (gp : I → HumanDriverVelocityGP) (Ts ω : ℝ)
    (p₀ : I → EuclideanSpace ℝ (Fin 2)) (i : I) : chebyshevSafetyMargin gp Ts ω p₀ i 0 = 0 := by
  simp [chebyshevSafetyMargin_def, humanDriverPosTotalStd_def]

/-- The Chebyshev safety margin `chebyshevSafetyMargin` is always nonnegative. -/
theorem chebyshevSafetyMargin_nonneg (gp : I → HumanDriverVelocityGP) (Ts ω : ℝ)
    (p₀ : I → EuclideanSpace ℝ (Fin 2)) (i : I) (j : ℕ) :
    0 ≤ chebyshevSafetyMargin gp Ts ω p₀ i j :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- When the velocity GP posterior variances for mode $i$ are pointwise nonnegative,
`chebyshevSafetyMargin gp Ts ω p₀ i` is monotone non-decreasing along the prediction horizon. -/
theorem chebyshevSafetyMargin_mono {gp : I → HumanDriverVelocityGP} {i : I}
    (hvarX : ∀ x, 0 ≤ (gp i).varX x) (hvarY : ∀ x, 0 ≤ (gp i).varY x)
    (Ts ω : ℝ) (p₀ : I → EuclideanSpace ℝ (Fin 2)) :
    Monotone (chebyshevSafetyMargin gp Ts ω p₀ i) :=
  fun _ _ hjk ↦ mul_le_mul_of_nonneg_left
    (humanDriverPosTotalStd_mono hvarX hvarY Ts (p₀ i) hjk) (Real.sqrt_nonneg _)

/-- Modewise Euclidean Chebyshev confidence bound for
`targetModeRollout (humanDriverModeStep gp Ts)` and `chebyshevSafetyMargin`. -/
theorem chebyshev_confidence_humanDriverModeStep {P : Measure Ω} [IsProbabilityMeasure P]
    (gp : I → HumanDriverVelocityGP) (Ts : ℝ) (p₀ : I → EuclideanSpace ℝ (Fin 2)) (i : I) (j : ℕ)
    {ξ : Ω → EuclideanSpace ℝ (Fin 2)}
    (hp₀ : MemLp (fun ω' ↦ ξ ω' 0) 2 P) (hp₁ : MemLp (fun ω' ↦ ξ ω' 1) 2 P)
    (hμ₀ : humanDriverMeanRollout (gp i) Ts (p₀ i) j 0 = ∫ ω', ξ ω' 0 ∂P)
    (hμ₁ : humanDriverMeanRollout (gp i) Ts (p₀ i) j 1 = ∫ ω', ξ ω' 1 ∂P)
    (hvar₀ : humanDriverPosVarX (gp i) Ts (p₀ i) j = Var[fun ω' ↦ ξ ω' 0; P])
    (hvar₁ : humanDriverPosVarY (gp i) Ts (p₀ i) j = Var[fun ω' ↦ ξ ω' 1; P])
    {ω : ℝ} (hω : 0 < ω) :
    1 - ω ≤ P.real {ω' : Ω |
      ‖ξ ω' - targetModeRollout (humanDriverModeStep gp Ts) i (p₀ i) j‖ ≤
        chebyshevSafetyMargin gp Ts ω p₀ i j} := by
  rw [targetModeRollout_humanDriverModeStep, chebyshevSafetyMargin_def]
  exact chebyshev_euclidean_humanDriverPosTotalStd (gp i) Ts (p₀ i) j hp₀ hp₁
    hμ₀ hμ₁ hvar₀ hvar₁ hω

private lemma sum_measureReal_inter_eq (P : Measure Ω) [IsFiniteMeasure P] (iStar : Ω → I)
    (hMeas : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i}) (s : Finset I) (E : Set Ω) :
    ∑ i ∈ s, P.real ({ω' : Ω | iStar ω' = i} ∩ E) = P.real ({ω' : Ω | iStar ω' ∈ s} ∩ E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let t : Set Ω := {ω' : Ω | iStar ω' ∈ insert a s} ∩ E
    let A : Set Ω := {ω' : Ω | iStar ω' = a}
    have hInter : t ∩ A = A ∩ E := by
      ext ω'; simp only [t, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert]; tauto
    have hDiff : t \ A = {ω' : Ω | iStar ω' ∈ s} ∩ E := by
      ext ω'
      simp only [t, A, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert]
      refine ⟨fun ⟨⟨h1, hE⟩, hna⟩ ↦ ⟨h1.resolve_left hna, hE⟩,
        fun ⟨hs, hE⟩ ↦ ⟨⟨Or.inr hs, hE⟩, fun hEq ↦ ha (hEq ▸ hs)⟩⟩
    have hAdd : P.real (t ∩ A) + P.real (t \ A) = P.real t := by
      rw [Measure.real, Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        measure_inter_add_sdiff t (hMeas a)]
    rw [Finset.sum_insert ha, ih, ← hInter, ← hDiff, hAdd]

omit [MeasurableSpace Ω] in
private lemma allConstraints_eq_safeSet {n_x n_u : ℕ}
    (sys : EgoVehicleSystem n_x n_u 2) (law : PathTimingLaw)
    (modeStep : I → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) (active : Finset I) (dSafe : ℕ → ℝ) (dSigma : I → ℕ → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (p₀ : I → EuclideanSpace ℝ (Fin 2))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (iStar : Ω → I) (ξActual : I → Ω → EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : j < N)
    (hFeas : IsMultiModeMPCFeasible sys law modeStep N active dSafe dSigma x_k s_k p₀ u u_s) :
    {ω' : Ω | sys.egoStateRollout x_k u j ∈ sys.stateSet ∧
      sys.egoOutputRollout x_k u j ∈ sys.outputSet ∧ u j ∈ sys.inputSet ∧
      u_s j ∈ Set.Icc law.uMin law.uMax ∧ law.pathRollout s_k u_s j ∈ Set.Ici (0 : ℝ) ∧
      sys.egoStateRollout x_k u N ∈ sys.terminalSet ∧
      law.pathRollout s_k u_s N ∈ Set.Ici (0 : ℝ) ∧
      dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} =
    {ω' : Ω |
      dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} := by
  have hDet := hFeas.1 j hj
  ext ω'; simp only [Set.mem_ofPred_eq, hDet.1, hDet.2.1, hDet.2.2.1, hDet.2.2.2.1,
    hDet.2.2.2.2.1, hFeas.2.1, hFeas.2.2, true_and]

/-- **Chebyshev-discharged Multi-Mode MPC probabilistic safety guarantee (conditional mode-moment
form):** If $(u, u_s)$ satisfies `IsMultiModeMPCFeasible` for `humanDriverModeStep gp Ts` and
`chebyshevSafetyMargin gp Ts ω p₀`, `SatisfiesClassificationBounds` holds for $i_* : \Omega \to I$,
$\omega > 0$, and for every active mode $i \in \mathrm{active}$ of nonzero probability the
conditional distribution of $\xi_{\mathrm{actual}}(i, \cdot)$ given $i_* = i$ has mean
`humanDriverMeanRollout (gp i) Ts (p₀ i) j` and variances `humanDriverPosVarX` and
`humanDriverPosVarY`, then all constraints hold at step $j < N$ with probability at least
`probConstraintSatisfactionBound ω active classProb`. -/
theorem thm_chebyshev_gp_multiModeMPC_safety_guarantee
    [Fintype I] [DecidableEq I] {n_x n_u : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u 2) (law : PathTimingLaw)
    (gp : I → HumanDriverVelocityGP) (Ts : ℝ) (N : ℕ) (active : Finset I)
    (classProb : I → ℝ) (dSafe : ℕ → ℝ) (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ)
    (p₀ : I → EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (iStar : Ω → I) (ξActual : I → Ω → EuclideanSpace ℝ (Fin 2))
    {ω : ℝ} (hω : 0 < ω) {j : ℕ} (hj : j < N)
    (hFeas : IsMultiModeMPCFeasible sys law (humanDriverModeStep gp Ts) N active dSafe
      (chebyshevSafetyMargin gp Ts ω p₀) x_k s_k p₀ u u_s)
    (hClass : SatisfiesClassificationBounds active classProb
      (fun i ↦ P.real {ω' : Ω | iStar ω' = i}))
    (hMeasI : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i})
    (hp₀ : ∀ i ∈ active, P {ω' : Ω | iStar ω' = i} ≠ 0 →
      MemLp (fun ω' ↦ ξActual i ω' 0) 2 (P[|{ω' : Ω | iStar ω' = i}]))
    (hp₁ : ∀ i ∈ active, P {ω' : Ω | iStar ω' = i} ≠ 0 →
      MemLp (fun ω' ↦ ξActual i ω' 1) 2 (P[|{ω' : Ω | iStar ω' = i}]))
    (hμ₀ : ∀ i ∈ active, P {ω' : Ω | iStar ω' = i} ≠ 0 →
      humanDriverMeanRollout (gp i) Ts (p₀ i) j 0 =
        ∫ ω', ξActual i ω' 0 ∂(P[|{ω' : Ω | iStar ω' = i}]))
    (hμ₁ : ∀ i ∈ active, P {ω' : Ω | iStar ω' = i} ≠ 0 →
      humanDriverMeanRollout (gp i) Ts (p₀ i) j 1 =
        ∫ ω', ξActual i ω' 1 ∂(P[|{ω' : Ω | iStar ω' = i}]))
    (hvar₀ : ∀ i ∈ active, P {ω' : Ω | iStar ω' = i} ≠ 0 →
      humanDriverPosVarX (gp i) Ts (p₀ i) j =
        Var[fun ω' ↦ ξActual i ω' 0; P[|{ω' : Ω | iStar ω' = i}]])
    (hvar₁ : ∀ i ∈ active, P {ω' : Ω | iStar ω' = i} ≠ 0 →
      humanDriverPosVarY (gp i) Ts (p₀ i) j =
        Var[fun ω' ↦ ξActual i ω' 1; P[|{ω' : Ω | iStar ω' = i}]]) :
    probConstraintSatisfactionBound ω active classProb ≤
      P.real {ω' : Ω | sys.egoStateRollout x_k u j ∈ sys.stateSet ∧
        sys.egoOutputRollout x_k u j ∈ sys.outputSet ∧ u j ∈ sys.inputSet ∧
        u_s j ∈ Set.Icc law.uMin law.uMax ∧ law.pathRollout s_k u_s j ∈ Set.Ici (0 : ℝ) ∧
        sys.egoStateRollout x_k u N ∈ sys.terminalSet ∧
        law.pathRollout s_k u_s N ∈ Set.Ici (0 : ℝ) ∧
        dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} := by
  let E_conf : Set Ω := {ω' : Ω | ‖ξActual (iStar ω') ω' -
    targetModeRollout (humanDriverModeStep gp Ts) (iStar ω') (p₀ (iStar ω')) j‖ ≤
    chebyshevSafetyMargin gp Ts ω p₀ (iStar ω') j}
  let E_safe : Set Ω :=
    {ω' : Ω | dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')}
  rw [allConstraints_eq_safeSet sys law _ N active dSafe _ x_k s_k _ u u_s iStar ξActual hj hFeas]
  have hModeBound : ∀ i ∈ active,
      (1 - ω) * P.real {ω' : Ω | iStar ω' = i} ≤ P.real ({ω' : Ω | iStar ω' = i} ∩ E_conf) := by
    intro i hi
    let A : Set Ω := {ω' : Ω | iStar ω' = i}
    by_cases hPi : P A = 0
    · have hReal0 : P.real A = 0 := by simp [Measure.real, hPi]
      rw [hReal0, mul_zero]; exact measureReal_nonneg
    · have _ : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPi
      have hCheb := chebyshev_confidence_humanDriverModeStep (P := P[|A]) gp Ts p₀ i j
        (hp₀ i hi hPi) (hp₁ i hi hPi) (hμ₀ i hi hPi) (hμ₁ i hi hPi)
        (hvar₀ i hi hPi) (hvar₁ i hi hPi) hω
      let E_i : Set Ω := {ω' : Ω | ‖ξActual i ω' -
        targetModeRollout (humanDriverModeStep gp Ts) i (p₀ i) j‖ ≤
        chebyshevSafetyMargin gp Ts ω p₀ i j}
      have hAEq : A ∩ E_i = A ∩ E_conf := by
        ext ω'; simp only [A, E_i, E_conf, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hEq, hB⟩ ↦ ⟨hEq, by simpa [hEq] using hB⟩,
          fun ⟨hEq, hB⟩ ↦ ⟨hEq, by simpa [hEq] using hB⟩⟩
      have hCondReal : (P[|A]).real E_i = (P.real A)⁻¹ * P.real (A ∩ E_conf) := by
        rw [Measure.real, cond_apply (hMeasI i) P E_i, hAEq,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real]
      have hRealPos : 0 < P.real A := ENNReal.toReal_pos hPi (measure_ne_top P A)
      have hMul := mul_le_mul_of_nonneg_right hCheb hRealPos.le
      rw [hCondReal, mul_right_comm, inv_mul_cancel₀ hRealPos.ne', one_mul] at hMul; exact hMul
  have hSumMode : (1 - ω) * ∑ i ∈ active, P.real {ω' : Ω | iStar ω' = i} ≤
      P.real ({ω' : Ω | iStar ω' ∈ active} ∩ E_conf) := by
    rw [Finset.mul_sum, ← sum_measureReal_inter_eq P iStar hMeasI active E_conf]
    exact Finset.sum_le_sum hModeBound
  have hSub : {ω' : Ω | iStar ω' ∈ active} ∩ E_conf ⊆ E_safe := fun ω' ⟨hAct, hConf⟩ ↦
    actualDistance_ge_dSafe_of_tightened_and_confidence
      ((hFeas.1 j hj).2.2.2.2.2 (iStar ω') hAct) hConf
  have hUnivSum : ∑ i : I, P.real {ω' : Ω | iStar ω' = i} = 1 := by
    have hU := sum_measureReal_inter_eq P iStar hMeasI Finset.univ Set.univ
    simp only [Set.inter_univ, Finset.mem_univ, Set.ofPred_true, probReal_univ] at hU; exact hU
  have hActLower := hClass.one_sub_sum_inactive_le_sum_active hUnivSum
  have hActUpper : ∑ i ∈ active, P.real {ω' : Ω | iStar ω' = i} ≤ 1 := by
    rw [← hUnivSum]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
  have hMono := measureReal_mono (μ := P) hSub
  have hω_mul : ω * ∑ i ∈ active, P.real {ω' : Ω | iStar ω' = i} ≤ ω := by nlinarith
  simp only [probConstraintSatisfactionBound_def]; linarith

/-- **Chebyshev-discharged Multi-Mode MPC probabilistic safety guarantee (unconditional mode-moment
union-bound form):** If $(u, u_s)$ satisfies `IsMultiModeMPCFeasible` for
`humanDriverModeStep gp Ts` and `chebyshevSafetyMargin gp Ts ω p₀`,
`SatisfiesClassificationBounds` holds for $i_* : \Omega \to I$, $\omega > 0$, and for every active
mode $i \in \mathrm{active}$ the target position $\xi_{\mathrm{actual}}(i, \cdot)$ has unconditional
mean `humanDriverMeanRollout` and variances `humanDriverPosVarX` and `humanDriverPosVarY` under $P$,
then all constraints hold at step $j < N$ with probability at least
`probConstraintSatisfactionBound ((active.card : ℝ) * ω) active classProb`. -/
theorem thm_chebyshev_gp_multiModeMPC_safety_guarantee_unconditional
    [Fintype I] [DecidableEq I] {n_x n_u : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u 2) (law : PathTimingLaw)
    (gp : I → HumanDriverVelocityGP) (Ts : ℝ) (N : ℕ) (active : Finset I)
    (classProb : I → ℝ) (dSafe : ℕ → ℝ) (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ)
    (p₀ : I → EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (iStar : Ω → I) (ξActual : I → Ω → EuclideanSpace ℝ (Fin 2))
    {ω : ℝ} (hω : 0 < ω) {j : ℕ} (hj : j < N)
    (hFeas : IsMultiModeMPCFeasible sys law (humanDriverModeStep gp Ts) N active dSafe
      (chebyshevSafetyMargin gp Ts ω p₀) x_k s_k p₀ u u_s)
    (hClass : SatisfiesClassificationBounds active classProb
      (fun i ↦ P.real {ω' : Ω | iStar ω' = i}))
    (hMeasI : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i})
    (hp₀ : ∀ i ∈ active, MemLp (fun ω' ↦ ξActual i ω' 0) 2 P)
    (hp₁ : ∀ i ∈ active, MemLp (fun ω' ↦ ξActual i ω' 1) 2 P)
    (hμ₀ : ∀ i ∈ active, humanDriverMeanRollout (gp i) Ts (p₀ i) j 0 = ∫ ω', ξActual i ω' 0 ∂P)
    (hμ₁ : ∀ i ∈ active, humanDriverMeanRollout (gp i) Ts (p₀ i) j 1 = ∫ ω', ξActual i ω' 1 ∂P)
    (hvar₀ : ∀ i ∈ active,
      humanDriverPosVarX (gp i) Ts (p₀ i) j = Var[fun ω' ↦ ξActual i ω' 0; P])
    (hvar₁ : ∀ i ∈ active,
      humanDriverPosVarY (gp i) Ts (p₀ i) j = Var[fun ω' ↦ ξActual i ω' 1; P]) :
    probConstraintSatisfactionBound ((active.card : ℝ) * ω) active classProb ≤
      P.real {ω' : Ω | sys.egoStateRollout x_k u j ∈ sys.stateSet ∧
        sys.egoOutputRollout x_k u j ∈ sys.outputSet ∧ u j ∈ sys.inputSet ∧
        u_s j ∈ Set.Icc law.uMin law.uMax ∧ law.pathRollout s_k u_s j ∈ Set.Ici (0 : ℝ) ∧
        sys.egoStateRollout x_k u N ∈ sys.terminalSet ∧
        law.pathRollout s_k u_s N ∈ Set.Ici (0 : ℝ) ∧
        dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} := by
  let E_conf : Set Ω := {ω' : Ω | ‖ξActual (iStar ω') ω' -
    targetModeRollout (humanDriverModeStep gp Ts) (iStar ω') (p₀ (iStar ω')) j‖ ≤
    chebyshevSafetyMargin gp Ts ω p₀ (iStar ω') j}
  let E_safe : Set Ω :=
    {ω' : Ω | dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')}
  rw [allConstraints_eq_safeSet sys law _ N active dSafe _ x_k s_k _ u u_s iStar ξActual hj hFeas]
  have hModeBound : ∀ i ∈ active,
      P.real {ω' : Ω | iStar ω' = i} - ω ≤ P.real ({ω' : Ω | iStar ω' = i} ∩ E_conf) := by
    intro i hi
    let A : Set Ω := {ω' : Ω | iStar ω' = i}
    let E_i : Set Ω := {ω' : Ω | ‖ξActual i ω' -
      targetModeRollout (humanDriverModeStep gp Ts) i (p₀ i) j‖ ≤
      chebyshevSafetyMargin gp Ts ω p₀ i j}
    have hCheb := chebyshev_confidence_humanDriverModeStep gp Ts p₀ i j
      (hp₀ i hi) (hp₁ i hi) (hμ₀ i hi) (hμ₁ i hi) (hvar₀ i hi) (hvar₁ i hi) hω
    have hAEq : E_i ∩ A = A ∩ E_conf := by
      ext ω'; simp only [A, E_i, E_conf, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hB, hEq⟩ ↦ ⟨hEq, by simpa [hEq] using hB⟩,
        fun ⟨hEq, hB⟩ ↦ ⟨by simpa [hEq] using hB, hEq⟩⟩
    have hUnionLe : P.real (E_i ∪ A) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hAddInter := measureReal_union_add_inter (μ := P) (s := E_i) (hMeasI i)
    rw [hAEq] at hAddInter; linarith
  have hSumMode : (∑ i ∈ active, P.real {ω' : Ω | iStar ω' = i}) - (active.card : ℝ) * ω ≤
      P.real ({ω' : Ω | iStar ω' ∈ active} ∩ E_conf) := by
    have hSum := Finset.sum_le_sum hModeBound
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_measureReal_inter_eq P iStar hMeasI active E_conf] at hSum; exact hSum
  have hSub : {ω' : Ω | iStar ω' ∈ active} ∩ E_conf ⊆ E_safe := fun ω' ⟨hAct, hConf⟩ ↦
    actualDistance_ge_dSafe_of_tightened_and_confidence
      ((hFeas.1 j hj).2.2.2.2.2 (iStar ω') hAct) hConf
  have hUnivSum : ∑ i : I, P.real {ω' : Ω | iStar ω' = i} = 1 := by
    have hU := sum_measureReal_inter_eq P iStar hMeasI Finset.univ Set.univ
    simp only [Set.inter_univ, Finset.mem_univ, Set.ofPred_true, probReal_univ] at hU; exact hU
  have hActLower := hClass.one_sub_sum_inactive_le_sum_active hUnivSum
  have hMono := measureReal_mono (μ := P) hSub
  simp only [probConstraintSatisfactionBound_def]; linarith

/-- Specialization of `thm_chebyshev_gp_multiModeMPC_safety_guarantee_unconditional` when
`active.card ≤ 1` (as after intention identification). -/
theorem thm_chebyshev_gp_multiModeMPC_safety_guarantee_of_card_le_one
    [Fintype I] [DecidableEq I] {n_x n_u : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u 2) (law : PathTimingLaw)
    (gp : I → HumanDriverVelocityGP) (Ts : ℝ) (N : ℕ) (active : Finset I) (hCard : active.card ≤ 1)
    (classProb : I → ℝ) (dSafe : ℕ → ℝ) (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ)
    (p₀ : I → EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (iStar : Ω → I) (ξActual : I → Ω → EuclideanSpace ℝ (Fin 2))
    {ω : ℝ} (hω : 0 < ω) {j : ℕ} (hj : j < N)
    (hFeas : IsMultiModeMPCFeasible sys law (humanDriverModeStep gp Ts) N active dSafe
      (chebyshevSafetyMargin gp Ts ω p₀) x_k s_k p₀ u u_s)
    (hClass : SatisfiesClassificationBounds active classProb
      (fun i ↦ P.real {ω' : Ω | iStar ω' = i}))
    (hMeasI : ∀ i : I, MeasurableSet {ω' : Ω | iStar ω' = i})
    (hp₀ : ∀ i ∈ active, MemLp (fun ω' ↦ ξActual i ω' 0) 2 P)
    (hp₁ : ∀ i ∈ active, MemLp (fun ω' ↦ ξActual i ω' 1) 2 P)
    (hμ₀ : ∀ i ∈ active, humanDriverMeanRollout (gp i) Ts (p₀ i) j 0 = ∫ ω', ξActual i ω' 0 ∂P)
    (hμ₁ : ∀ i ∈ active, humanDriverMeanRollout (gp i) Ts (p₀ i) j 1 = ∫ ω', ξActual i ω' 1 ∂P)
    (hvar₀ : ∀ i ∈ active,
      humanDriverPosVarX (gp i) Ts (p₀ i) j = Var[fun ω' ↦ ξActual i ω' 0; P])
    (hvar₁ : ∀ i ∈ active,
      humanDriverPosVarY (gp i) Ts (p₀ i) j = Var[fun ω' ↦ ξActual i ω' 1; P]) :
    probConstraintSatisfactionBound ω active classProb ≤
      P.real {ω' : Ω | sys.egoStateRollout x_k u j ∈ sys.stateSet ∧
        sys.egoOutputRollout x_k u j ∈ sys.outputSet ∧ u j ∈ sys.inputSet ∧
        u_s j ∈ Set.Icc law.uMin law.uMax ∧ law.pathRollout s_k u_s j ∈ Set.Ici (0 : ℝ) ∧
        sys.egoStateRollout x_k u N ∈ sys.terminalSet ∧
        law.pathRollout s_k u_s N ∈ Set.Ici (0 : ℝ) ∧
        dSafe j ≤ predictedDistance (sys.egoOutputRollout x_k u j) (ξActual (iStar ω') ω')} := by
  have hCardReal : (active.card : ℝ) ≤ 1 := by exact_mod_cast hCard
  have hBoundLe : probConstraintSatisfactionBound ω active classProb ≤
      probConstraintSatisfactionBound ((active.card : ℝ) * ω) active classProb := by
    simp only [probConstraintSatisfactionBound_def]; nlinarith
  exact hBoundLe.trans (thm_chebyshev_gp_multiModeMPC_safety_guarantee_unconditional
    P sys law gp Ts N active classProb dSafe x_k s_k p₀ u u_s iStar ξActual hω hj
    hFeas hClass hMeasI hp₀ hp₁ hμ₀ hμ₁ hvar₀ hvar₁)

/-- **Chebyshev-discharged repaired probabilistic recursive feasibility (single-mode form):**
discharges the one-step confidence hypothesis of `thm_repaired_recursive_feasibility`
directly from the Euclidean Chebyshev bound of Section 3.4 when `nextActive.card ≤ 1`. -/
theorem thm_chebyshev_gp_repaired_recursive_feasibility_of_card_le_one
    {n_x n_u : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : EgoVehicleSystem n_x n_u 2) (law : PathTimingLaw)
    (gp : I → HumanDriverVelocityGP) (Ts : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (active nextActive : Finset I) (hSubActive : nextActive ⊆ active) (hCard : nextActive.card ≤ 1)
    (dSafe dSafeNext : ℕ → ℝ) (dSigma dSigmaNext : I → ℕ → ℝ) (L : I → ℝ)
    {ω : ℝ} (hω : 0 < ω)
    (x_k : EuclideanSpace ℝ (Fin n_x)) (s_k : ℝ) (p₀ : I → EuclideanSpace ℝ (Fin 2))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_s : ℕ → ℝ)
    (ξNext : Ω → I → EuclideanSpace ℝ (Fin 2))
    (hInv : Dynamics.IsControlInvariantSet sys.step sys.stateSet sys.inputSet sys.terminalSet)
    (hTermOut : ∀ x ∈ sys.terminalSet, sys.egoOutput x ∈ sys.outputSet)
    (hLaw : law.IsForwardTimingLaw)
    (hFeas : IsMultiModeMPCFeasible sys law (humanDriverModeStep gp Ts) N active dSafe dSigma
      x_k s_k p₀ u u_s)
    (hL_nn : ∀ i ∈ nextActive, 0 ≤ L i)
    (hLip : ∀ i ∈ nextActive, ∀ x y,
      ‖humanDriverModeStep gp Ts i x - humanDriverModeStep gp Ts i y‖ ≤ L i * ‖x - y‖)
    (hShiftMargin : ∀ i ∈ nextActive, ∀ j < N - 1,
      referenceSafetyDistance (dSafeNext j) (dSigmaNext i j) +
        L i ^ j * chebyshevSafetyMargin gp Ts ω p₀ i 1 ≤
        referenceSafetyDistance (dSafe (j + 1)) (dSigma i (j + 1)))
    (hTermDist : ∀ i ∈ nextActive,
      referenceSafetyDistance (dSafeNext (N - 1)) (dSigmaNext i (N - 1)) +
        L i ^ (N - 1) * chebyshevSafetyMargin gp Ts ω p₀ i 1 ≤
        predictedDistance (sys.egoOutputRollout x_k u N)
          (targetModeRollout (humanDriverModeStep gp Ts) i (p₀ i) N))
    (hp₀ : ∀ i ∈ nextActive, MemLp (fun ω' ↦ ξNext ω' i 0) 2 P)
    (hp₁ : ∀ i ∈ nextActive, MemLp (fun ω' ↦ ξNext ω' i 1) 2 P)
    (hμ₀ : ∀ i ∈ nextActive,
      humanDriverMeanRollout (gp i) Ts (p₀ i) 1 0 = ∫ ω', ξNext ω' i 0 ∂P)
    (hμ₁ : ∀ i ∈ nextActive,
      humanDriverMeanRollout (gp i) Ts (p₀ i) 1 1 = ∫ ω', ξNext ω' i 1 ∂P)
    (hvar₀ : ∀ i ∈ nextActive,
      humanDriverPosVarX (gp i) Ts (p₀ i) 1 = Var[fun ω' ↦ ξNext ω' i 0; P])
    (hvar₁ : ∀ i ∈ nextActive,
      humanDriverPosVarY (gp i) Ts (p₀ i) 1 = Var[fun ω' ↦ ξNext ω' i 1; P]) :
    ∃ (uPlus : ℕ → EuclideanSpace ℝ (Fin n_u)) (u_sPlus : ℕ → ℝ),
      1 - ω ≤
        P.real {ω' : Ω | IsMultiModeMPCFeasible sys law (humanDriverModeStep gp Ts) N nextActive
          dSafeNext dSigmaNext (sys.step x_k (u 0)) (law.alpha s_k (u_s 0))
          (ξNext ω') uPlus u_sPlus} := by
  have hConfNext : 1 - ω ≤ P.real {ω' : Ω | ∀ i ∈ nextActive,
      ‖ξNext ω' i - targetModeRollout (humanDriverModeStep gp Ts) i (p₀ i) 1‖ ≤
        chebyshevFactor ω * humanDriverPosTotalStd (gp i) Ts (p₀ i) 1} := by
    by_cases hEmpty : nextActive = ∅
    · subst hEmpty
      have hU : {ω' : Ω | ∀ i ∈ (∅ : Finset I),
          ‖ξNext ω' i - targetModeRollout (humanDriverModeStep gp Ts) i (p₀ i) 1‖ ≤
            chebyshevFactor ω * humanDriverPosTotalStd (gp i) Ts (p₀ i) 1} = Set.univ := by
        ext ω'; simp
      rw [hU, probReal_univ]; linarith
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hCheb := chebyshev_confidence_humanDriverModeStep gp Ts p₀ i₀ 1
        (hp₀ i₀ hi₀) (hp₁ i₀ hi₀) (hμ₀ i₀ hi₀) (hμ₁ i₀ hi₀) (hvar₀ i₀ hi₀) (hvar₁ i₀ hi₀) hω
      have hEq : {ω' : Ω |
          ‖ξNext ω' i₀ - targetModeRollout (humanDriverModeStep gp Ts) i₀ (p₀ i₀) 1‖ ≤
            chebyshevSafetyMargin gp Ts ω p₀ i₀ 1} =
          {ω' : Ω | ∀ i ∈ nextActive,
            ‖ξNext ω' i - targetModeRollout (humanDriverModeStep gp Ts) i (p₀ i) 1‖ ≤
              chebyshevFactor ω * humanDriverPosTotalStd (gp i) Ts (p₀ i) 1} := by
        ext ω'
        simp only [Set.mem_ofPred_eq, chebyshevSafetyMargin_def]
        refine ⟨fun h i hi ↦ ?_, fun h ↦ h i₀ hi₀⟩
        rwa [Finset.card_le_one.mp hCard i hi i₀ hi₀]
      rwa [← hEq]
  exact thm_repaired_recursive_feasibility P sys law (humanDriverModeStep gp Ts) hN
    active nextActive hSubActive dSafe dSafeNext dSigma dSigmaNext L
    (chebyshevFactor ω) ω (fun i t ↦ humanDriverPosTotalStd (gp i) Ts (p₀ i) t)
    x_k s_k p₀ u u_s ξNext hInv hTermOut hLaw hFeas hL_nn hLip hShiftMargin hTermDist hConfNext

end ChebyshevMPCBridge

end Papers.arxiv_2303_04725
