module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Liu, Andrea Turrini, Moritz Hahn, Bai
   Xue, Lijun Zhang, "Scenario Approach for Parametric Markov Models", arXiv:2304.08330,
   https://arxiv.org/abs/2304.08330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08330.Models
public import Papers.arxiv_2304_08330.ScenarioApproach
public import Papers.arxiv_2304_08330.PACAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Non-Vacuity Witnesses for `arXiv:2304.08330`

This module constructs concrete, non-degenerate, intended-domain instances witnessing joint
satisfiability of the structures, assumptions, and main-theorem hypotheses in
`Papers.arxiv_2304_08330`:

- `Papers.arxiv_2304_08330.witness_parametricDTMRM_graphPreserving`: a concrete 4-state,
  2-atomic-proposition, 2-parameter graph-preserving `ParametricDTMRM` on the paper's domain
  `[0.01, 0.09] × [0.25, 0.8]` (with rational reachability function `q^2 / (q + 2p - 2pq)`).
- `Papers.arxiv_2304_08330.witness_scenario_pac_and_zero_approx`: a concrete 2-parameter
  joint-hypothesis instantiation of Theorem 1 (`scenario_pac_sample_bound`) and Lemma 1
  (`zero_approximation_safe`, `zero_approximation_unsafe_witness`).
- `Papers.arxiv_2304_08330.witness_lemmas_2_3_4`: a concrete 2-parameter non-unit-volume
  (`|X| = 2`) joint-hypothesis instantiation of Lemma 2 (`linear_approximation_safe` and
  `linear_approximation_counterexample`), Lemma 3 (`near_margin_lp_bound` with `p = 2`), and
  the repaired Lemma 4 (`reward_model_lower_bound`), verifying that both the theorem hypotheses
  and the inner certified antecedents are simultaneously satisfied.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2304_08330

/-! ### 1. Concrete 4-State, 2-Parameter Graph-Preserving `ParametricDTMRM` -/

/-- Parameter box `X = [0.01, 0.09] × [0.25, 0.8]` from `main.tex:416`. -/
noncomputable def exampleBox : ParameterDomain (Fin 2) where
  lower := ![1 / 100, 1 / 4]
  upper := ![9 / 100, 4 / 5]
  lower_le_upper := fun i => by fin_cases i <;> norm_num

/-- Concrete 4-state, 2-AP, 2-parameter pDTMC on `(p, q) ∈ [0.01, 0.09] × [0.25, 0.8]` whose
`F success` reachability probability is `q^2 / (q + 2p - 2pq)` (`main.tex:415-418`). -/
noncomputable def examplePDTMC : ParametricDTMC (Fin 4) (Fin 2) (Fin 2) where
  init := 0
  trans s s' :=
    if s = 0 ∧ s' = 1 then ParametricRatFun.ofPoly (MvPolynomial.X 1)
    else if s = 0 ∧ s' = 3 then ParametricRatFun.ofPoly (1 - MvPolynomial.X 1)
    else if s = 1 ∧ s' = 1 then
      ParametricRatFun.ofPoly ((1 - MvPolynomial.X 1) * (1 - 2 * MvPolynomial.X 0))
    else if s = 1 ∧ s' = 2 then ParametricRatFun.ofPoly (MvPolynomial.X 1)
    else if s = 1 ∧ s' = 3 then
      ParametricRatFun.ofPoly (2 * MvPolynomial.X 0 * (1 - MvPolynomial.X 1))
    else if s = 2 ∧ s' = 2 then ParametricRatFun.const 1
    else if s = 3 ∧ s' = 3 then ParametricRatFun.const 1
    else ParametricRatFun.const 0
  label s :=
    if s = 2 then {0}
    else if s = 3 then {1}
    else ∅

/-- Concrete 4-state, 2-parameter pDTMRM obtained by equipping `examplePDTMC` with the step-count
reward structure (`main.tex:324, 399-400`). -/
noncomputable def examplePDTMRM : ParametricDTMRM (Fin 4) (Fin 2) (Fin 2) where
  pdtmc := examplePDTMC
  reward := stepCountReward (Fin 4)

/-- Intended-domain witness for Definitions 1–4 and Assumption 1: `examplePDTMRM` is valid and
graph-preserving on `exampleBox = [0.01, 0.09] × [0.25, 0.8]`, with positive box volume
`11/250`, uniform probability measure, and well-behaved probability and reward queries. -/
theorem witness_parametricDTMRM_graphPreserving :
    ∃ (hvalid : ∀ ν ∈ exampleBox.boxSet, examplePDTMRM.pdtmc.IsValidEval ν),
      examplePDTMRM.pdtmc.IsGraphPreserving exampleBox hvalid ∧
      0 < exampleBox.volume ∧
      IsProbabilityMeasure exampleBox.uniformMeasure ∧
      (∀ ν, 0 ≤ examplePDTMRM.probFun exampleBox hvalid
          (PathFormula.eventually (0 : Fin 2) (StateFormula.atom 0)) ν ∧
        examplePDTMRM.probFun exampleBox hvalid
          (PathFormula.eventually (0 : Fin 2) (StateFormula.atom 0)) ν ≤ 1) ∧
      (∀ ν, 0 ≤ examplePDTMRM.rewFun exampleBox hvalid (StateFormula.atom 0) ν) := by
  have hbounds : ∀ ν ∈ exampleBox.boxSet,
      (1 / 100 : ℝ) ≤ ν 0 ∧ ν 0 ≤ 9 / 100 ∧ (1 / 4 : ℝ) ≤ ν 1 ∧ ν 1 ≤ 4 / 5 := by
    intro ν hν
    have h0 := (exampleBox.mem_boxSet_iff ν).mp hν 0
    have h1 := (exampleBox.mem_boxSet_iff ν).mp hν 1
    simp only [exampleBox, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  have hvalid : ∀ ν ∈ exampleBox.boxSet, examplePDTMRM.pdtmc.IsValidEval ν := by
    intro ν hν
    obtain ⟨hp0, hp1, hq0, hq1⟩ := hbounds ν hν
    refine ⟨fun s s' => ?_, fun s s' => ?_, fun s => ?_⟩
    · dsimp only [examplePDTMRM, examplePDTMC]
      split_ifs <;> simp
    · dsimp only [examplePDTMRM, examplePDTMC]
      split_ifs
      · simp only [ParametricRatFun.eval_ofPoly, MvPolynomial.eval_X]; linarith
      · simp only [ParametricRatFun.eval_ofPoly, map_sub, map_one, MvPolynomial.eval_X]; linarith
      · simp only [ParametricRatFun.eval_ofPoly, map_mul, map_sub, map_one, map_ofNat,
          MvPolynomial.eval_X]; nlinarith
      · simp only [ParametricRatFun.eval_ofPoly, MvPolynomial.eval_X]; linarith
      · simp only [ParametricRatFun.eval_ofPoly, map_mul, map_sub, map_one, map_ofNat,
          MvPolynomial.eval_X]; nlinarith
      · simp only [ParametricRatFun.eval_const]; norm_num
      · simp only [ParametricRatFun.eval_const]; norm_num
      · simp only [ParametricRatFun.eval_const]; norm_num
    · fin_cases s
      · simp [Fin.sum_univ_four, examplePDTMRM, examplePDTMC]
      · change ∑ s' : Fin 4, (examplePDTMC.trans 1 s').eval ν = 1
        rw [Fin.sum_univ_four]
        simp only [examplePDTMC, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
          ↓reduceIte, ParametricRatFun.eval_ofPoly, ParametricRatFun.eval_const, map_sub, map_mul,
          map_one, map_ofNat, MvPolynomial.eval_X]
        ring
      · simp [Fin.sum_univ_four, examplePDTMRM, examplePDTMC]
      · simp [Fin.sum_univ_four, examplePDTMRM, examplePDTMC]
  have hgp : examplePDTMRM.pdtmc.IsGraphPreserving exampleBox hvalid := by
    intro ν₁ h₁ ν₂ h₂ s s'
    obtain ⟨hp10, hp11, hq10, hq11⟩ := hbounds ν₁ h₁
    obtain ⟨hp20, hp21, hq20, hq21⟩ := hbounds ν₂ h₂
    simp only [ParametricDTMC.instantiate_trans]
    dsimp only [examplePDTMRM, examplePDTMC]
    split_ifs
    · simp only [ParametricRatFun.eval_ofPoly, MvPolynomial.eval_X]
      constructor <;> intro h <;> linarith
    · simp only [ParametricRatFun.eval_ofPoly, map_sub, map_one, MvPolynomial.eval_X]
      constructor <;> intro h <;> linarith
    · simp only [ParametricRatFun.eval_ofPoly, map_mul, map_sub, map_one, map_ofNat,
        MvPolynomial.eval_X]
      constructor <;> intro h <;> nlinarith
    · simp only [ParametricRatFun.eval_ofPoly, MvPolynomial.eval_X]
      constructor <;> intro h <;> linarith
    · simp only [ParametricRatFun.eval_ofPoly, map_mul, map_sub, map_one, map_ofNat,
        MvPolynomial.eval_X]
      constructor <;> intro h <;> nlinarith
    · simp only [ParametricRatFun.eval_const]
    · simp only [ParametricRatFun.eval_const]
    · simp only [ParametricRatFun.eval_const]
  have hXpos : ∀ i : Fin 2, exampleBox.lower i < exampleBox.upper i := fun i => by
    fin_cases i <;> simp [exampleBox] <;> norm_num
  refine ⟨hvalid, hgp, exampleBox.volume_pos hXpos,
    exampleBox.isProbabilityMeasure_uniformMeasure hXpos,
    fun ν => ⟨examplePDTMRM.probFun_nonneg exampleBox hvalid _ ν,
      examplePDTMRM.probFun_le_one exampleBox hvalid _ ν⟩,
    fun ν => examplePDTMRM.rewFun_nonneg exampleBox hvalid _ ν⟩

/-! ### 2. Joint Witness for Theorem 1 (`scenario_pac_sample_bound`) and Lemma 1 -/

/-- Non-unit-volume 2-parameter box `X = [0, 1] × [0, 2]` with `|X| = 2`. -/
def twoParamBox : ParameterDomain (Fin 2) where
  lower := ![0, 0]
  upper := ![1, 2]
  lower_le_upper := fun i => by fin_cases i <;> norm_num

/-- Positivity of every side length of `twoParamBox`. -/
theorem twoParamBox_pos : ∀ i : Fin 2, twoParamBox.lower i < twoParamBox.upper i :=
  fun i => by fin_cases i <;> simp [twoParamBox]

private theorem twoParamBox_volume : twoParamBox.volume = 2 := by
  simp [ParameterDomain.volume_eq_prod, twoParamBox, Fin.prod_univ_two]

/-- Joint non-vacuity witness for Theorem 1 (`scenario_pac_sample_bound`, with `m = 1, l = 8`) and
Lemma 1 (`zero_approximation_safe` and `zero_approximation_unsafe_witness`) on the 2-parameter
domain `twoParamBox = [0, 1] × [0, 2]`. -/
theorem witness_scenario_pac_and_zero_approx :
    let f : (Fin 2 → ℝ) → ℝ := fun v => v 0 + v 1 / 2
    let _ : IsProbabilityMeasure twoParamBox.uniformMeasure :=
      twoParamBox.isProbabilityMeasure_uniformMeasure twoParamBox_pos
    ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
      (Measure.pi fun _ : Fin 8 => twoParamBox.uniformMeasure)
        {vs : Fin 8 → (Fin 2 → ℝ) |
          violationProb twoParamBox.uniformMeasure (fun v (θ : Fin 1 → ℝ) => f v - θ 0)
            (fun _ => sampleMax (by omega : 0 < 8) f vs) < ENNReal.ofReal (1 / 2)} ∧
    ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
      (Measure.pi fun _ : Fin 8 => twoParamBox.uniformMeasure)
        {vs : Fin 8 → (Fin 2 → ℝ) |
          sampleMax (by omega : 0 < 8) f vs < 3 →
            ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
              twoParamBox.uniformMeasure {v ∈ twoParamBox.boxSet | IsSafePoint f 3 v}} ∧
    (∃ i : Fin 8,
      f ![1, 2] = sampleMax (by omega : 0 < 8) f (fun _ => ![1, 2]) ∧
      ¬ IsSafePoint f (3 / 2) ((fun _ : Fin 8 => (![1, 2] : Fin 2 → ℝ)) i)) := by
  intro f hprob
  have := twoParamBox.isProbabilityMeasure_uniformMeasure twoParamBox_pos
  have hf_meas : Measurable f :=
    (measurable_pi_apply 0).add ((measurable_pi_apply 1).div_const 2)
  have hl : (2 / (1 / 2 : ℝ)) * (Real.log (1 / (1 / 2 : ℝ)) + 1) ≤ (8 : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [h1]
    linarith
  have hthm1 : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
      (Measure.pi fun _ : Fin 8 => twoParamBox.uniformMeasure)
        {vs : Fin 8 → (Fin 2 → ℝ) |
          violationProb twoParamBox.uniformMeasure (fun v (θ : Fin 1 → ℝ) => f v - θ 0)
            (fun _ => sampleMax (by omega : 0 < 8) f vs) < ENNReal.ofReal (1 / 2)} := by
    refine scenario_pac_sample_bound (m := 1) (l := 8) twoParamBox.uniformMeasure
      convex_univ isClosed_univ (fun _ => (1 : ℝ)) (fun v θ => f v - θ 0)
      (fun v => ⟨convex_univ, fun x _ y _ a b _ _ hab => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hf : a * f v + b * f v = f v := by rw [← add_mul, hab, one_mul]
        linarith⟩)
      (fun v => (continuous_const.sub (continuous_apply 0)).continuousOn)
      (fun _ _ => hf_meas.sub measurable_const)
      (fun vs _ => sampleMax (by omega : 0 < 8) f vs)
      (zero_approximation_opt_unique (by omega : 0 < 8) f)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using hl)
  have hlem1_safe := zero_approximation_safe (l := 8) (by omega) twoParamBox
    twoParamBox.uniformMeasure twoParamBox.uniformMeasure_boxSet_compl f hf_meas 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl
  have hge_max : (3 / 2 : ℝ) ≤ sampleMax (by omega : 0 < 8) f (fun _ => ![1, 2]) := by
    have hfeas := (zero_approximation_opt_unique (by omega : 0 < 8) f (fun _ => ![1, 2])).1.1.2 0
    have hval : f ![1, 2] = 2 := by simp [f]; norm_num
    linarith
  obtain ⟨i, hi_eq, hi_unsafe⟩ :=
    zero_approximation_unsafe_witness (by omega : 0 < 8) f (fun _ => ![1, 2]) (3 / 2) hge_max
  exact ⟨hthm1, hlem1_safe, i, hi_eq, hi_unsafe⟩

/-! ### 3. Joint Non-Unit-Volume Witness for Lemmas 2, 3, and Repaired Lemma 4 -/

/-- Joint intended-domain witness on the 2-parameter non-unit-volume box
`twoParamBox = [0, 1] × [0, 2]` (`|X| = 2 ≠ 1`): constructs a genuine non-constant function
`f(v) = 1/2 + v₀/10 + v₁/20 ∈ [1/2, 7/10]` and a strictly distinct linear polynomial
`q(v) = 1/2 + v₀/10` with positive error margin `λ = 1/10`, verifying `IsPACApprox` and
simultaneously satisfying both the hypotheses and the inner certified antecedents of Lemma 2
(both parts), Lemma 3 (`p = 2`), and repaired Lemma 4 (`|X| = 2`). -/
theorem witness_lemmas_2_3_4 :
    let f : (Fin 2 → ℝ) → ℝ := fun v => 1 / 2 + v 0 / 10 + v 1 / 20
    let q : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (1 / 2) + MvPolynomial.C (1 / 10) * MvPolynomial.X 0
    IsPACApprox twoParamBox twoParamBox.uniformMeasure (Measure.dirac ()) f
      (fun _ => q) (fun _ => 1 / 10) (1 / 10) (1 / 10) ∧
    (∀ v ∈ twoParamBox.boxSet, MvPolynomial.eval v q + (1 / 10 : ℝ) < 4 / 5) ∧
    ENNReal.ofReal (1 - (1 / 10 : ℝ)) ≤
      twoParamBox.uniformMeasure {v ∈ twoParamBox.boxSet | f v < 4 / 5} ∧
    ENNReal.ofReal (1 / 10 : ℝ) <
      twoParamBox.uniformMeasure
        {v ∈ twoParamBox.boxSet | (3 / 10 : ℝ) < MvPolynomial.eval v q - 1 / 10} ∧
    (∃ v ∈ twoParamBox.boxSet, (3 / 10 : ℝ) < f v) ∧
    polyUpperBound twoParamBox 2 q (1 / 10) (1 / 10) 1 (1 / 2) < 2 ∧
    IsNearInLp twoParamBox 2 f (1 / 2) 2 ∧
    (1 / 4 : ℝ) <
      (∫ v in twoParamBox.boxSet, (MvPolynomial.eval v q - 1 / 10) ∂twoParamBox.uniformMeasure) -
        (1 / 10 : ℝ) * polyMarginMax twoParamBox q (1 / 10) ∧
    ReachesRewardLevel twoParamBox twoParamBox.uniformMeasure f (1 / 4) := by
  intro f q
  have := twoParamBox.isProbabilityMeasure_uniformMeasure twoParamBox_pos
  have hP_box : twoParamBox.uniformMeasure twoParamBox.boxSet = 1 := by
    have h := measure_add_measure_compl (μ := twoParamBox.uniformMeasure)
      twoParamBox.measurableSet_boxSet
    rw [twoParamBox.uniformMeasure_boxSet_compl, add_zero, measure_univ] at h
    exact h
  have hbox_b : ∀ v ∈ twoParamBox.boxSet, 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 2 := by
    intro v hv
    have h0 := (twoParamBox.mem_boxSet_iff v).mp hv 0
    have h1 := (twoParamBox.mem_boxSet_iff v).mp hv 1
    simp only [twoParamBox, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  have hq_eval : ∀ v : Fin 2 → ℝ, MvPolynomial.eval v q = 1 / 2 + v 0 / 10 := fun v => by
    simp only [q, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hgood : ENNReal.ofReal (1 - (1 / 10 : ℝ)) ≤
      twoParamBox.uniformMeasure
        {v ∈ twoParamBox.boxSet | |MvPolynomial.eval v q - f v| ≤ 1 / 10} := by
    have heq : {v ∈ twoParamBox.boxSet | |MvPolynomial.eval v q - f v| ≤ 1 / 10} =
        twoParamBox.boxSet := by
      ext v
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hv
      obtain ⟨_, _, hv10, hv11⟩ := hbox_b v hv
      rw [hq_eval]
      have hdiff : (1 / 2 + v 0 / 10) - f v = -(v 1 / 20) := by dsimp [f]; ring
      rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    rw [heq, hP_box]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have hpac : IsPACApprox twoParamBox twoParamBox.uniformMeasure (Measure.dirac ()) f
      (fun _ => q) (fun _ => 1 / 10) (1 / 10) (1 / 10) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num, ?_⟩
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have hmem : () ∈ {ω : Unit | ENNReal.ofReal (1 - (1 / 10 : ℝ)) ≤
        twoParamBox.uniformMeasure
          {v ∈ twoParamBox.boxSet | |MvPolynomial.eval v q - f v| ≤ 1 / 10}} := hgood
    rw [Set.indicator_of_mem hmem]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  -- Lemma 2, Part 1:
  have hupper : ∀ v ∈ twoParamBox.boxSet, MvPolynomial.eval v q + (1 / 10 : ℝ) < 4 / 5 := by
    intro v hv
    obtain ⟨_, hv01, _, _⟩ := hbox_b v hv
    rw [hq_eval]
    linarith
  have hsafe := linear_approximation_safe_pointwise twoParamBox twoParamBox.uniformMeasure
    f q (1 / 10) (4 / 5) (1 / 10) hgood hupper
  -- Lemma 2, Part 2:
  have hbad : ENNReal.ofReal (1 / 10 : ℝ) <
      twoParamBox.uniformMeasure
        {v ∈ twoParamBox.boxSet | (3 / 10 : ℝ) < MvPolynomial.eval v q - 1 / 10} := by
    have heq : {v ∈ twoParamBox.boxSet | (3 / 10 : ℝ) < MvPolynomial.eval v q - 1 / 10} =
        twoParamBox.boxSet := by
      ext v
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hv
      obtain ⟨hv00, _, _, _⟩ := hbox_b v hv
      rw [hq_eval]
      linarith
    rw [heq, hP_box, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hce := linear_approximation_counterexample_pointwise twoParamBox twoParamBox.uniformMeasure
    f q (1 / 10) (3 / 10) (1 / 10) (by norm_num) hgood hbad
  -- Lemma 3 (`p = 2, M = 1, β = 1/2`):
  have hf_meas : Measurable f :=
    (measurable_const.add ((measurable_pi_apply 0).div_const 10)).add
      ((measurable_pi_apply 1).div_const 20)
  have hf_nn : ∀ v ∈ twoParamBox.boxSet, 0 ≤ f v := fun v hv => by
    obtain ⟨hv00, _, hv10, _⟩ := hbox_b v hv; dsimp [f]; linarith
  have hf_le1 : ∀ v ∈ twoParamBox.boxSet, f v ≤ 1 := fun v hv => by
    obtain ⟨_, hv01, _, hv11⟩ := hbox_b v hv; dsimp [f]; linarith
  have hlp_q_le : lpNormOn twoParamBox 2 (fun v => MvPolynomial.eval v q - 1 / 2) ≤ 1 := by
    rw [lpNormOn_eq_rpow_integral]
    have hq_cont : Continuous (fun v : Fin 2 → ℝ => |MvPolynomial.eval v q - 1 / 2| ^ (2 : ℝ)) :=
      (((MvPolynomial.continuous_eval (p := q)).sub continuous_const).abs).rpow_const
        fun _ => Or.inr (by norm_num)
    have hq_int : IntegrableOn (fun v => |MvPolynomial.eval v q - 1 / 2| ^ (2 : ℝ))
        twoParamBox.boxSet volume :=
      hq_cont.continuousOn.integrableOn_compact twoParamBox.isCompact_boxSet
    have hint_le : ∫ v in twoParamBox.boxSet, |MvPolynomial.eval v q - 1 / 2| ^ (2 : ℝ) ≤ 1 := by
      have hconst : ∫ _ in twoParamBox.boxSet, (1 / 50 : ℝ) = 1 / 25 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, twoParamBox.measure_boxSet_eq,
          twoParamBox_volume, ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      have hle_c : ∫ v in twoParamBox.boxSet, |MvPolynomial.eval v q - 1 / 2| ^ (2 : ℝ) ≤
          ∫ _ in twoParamBox.boxSet, (1 / 50 : ℝ) := by
        refine setIntegral_mono_on hq_int
          (integrableOn_const (by rw [twoParamBox.measure_boxSet_eq]; exact ENNReal.ofReal_ne_top))
          twoParamBox.measurableSet_boxSet fun v hv => ?_
        obtain ⟨hv00, hv01, _, _⟩ := hbox_b v hv
        rw [hq_eval]
        have hsub : (1 / 2 + v 0 / 10) - 1 / 2 = v 0 / 10 := by ring
        rw [hsub, abs_of_nonneg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        nlinarith
      linarith
    calc
      (∫ v in twoParamBox.boxSet, |MvPolynomial.eval v q - 1 / 2| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (1 : ℝ) ^ (1 / (2 : ℝ)) :=
            Real.rpow_le_rpow
              (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
                Real.rpow_nonneg (abs_nonneg _) _))
              hint_le (by norm_num)
      _ = 1 := Real.one_rpow _
  have hub_lt : polyUpperBound twoParamBox 2 q (1 / 10) (1 / 10) 1 (1 / 2) < 2 := by
    rw [polyUpperBound_eq_rpow]
    rw [twoParamBox_volume]
    have hlp_nn : 0 ≤ lpNormOn twoParamBox 2 (fun v => MvPolynomial.eval v q - 1 / 2) :=
      Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _)) _
    have hsqrt_le : ((1 - (1 / 10 : ℝ)) * 2) ^ (1 / (2 : ℝ)) ≤ 2 := by
      have h1 : (1 - (1 / 10 : ℝ)) * 2 ≤ 4 := by norm_num
      calc
        ((1 - (1 / 10 : ℝ)) * 2) ^ (1 / (2 : ℝ))
          ≤ (4 : ℝ) ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
        _ = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hterm1 : (1 / 10 : ℝ) * ((1 - (1 / 10 : ℝ)) * 2) ^ (1 / (2 : ℝ)) +
        lpNormOn twoParamBox 2 (fun v => MvPolynomial.eval v q - 1 / 2) ≤ 6 / 5 := by
      linarith
    have hmax_le : max (|(1 : ℝ) - 1 / 2| ^ (2 : ℝ)) ((1 / 2 : ℝ) ^ (2 : ℝ)) = 1 / 4 := by
      have h1 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
      rw [h1, max_self, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hmax_le]
    have hinner_lt :
        ((1 / 10 : ℝ) * ((1 - (1 / 10 : ℝ)) * 2) ^ (1 / (2 : ℝ)) +
          lpNormOn twoParamBox 2 (fun v => MvPolynomial.eval v q - 1 / 2)) ^ (2 : ℝ) +
        (1 / 10 : ℝ) * 2 * (1 / 4 : ℝ) < 4 := by
      have hsq : ((1 / 10 : ℝ) * ((1 - (1 / 10 : ℝ)) * 2) ^ (1 / (2 : ℝ)) +
          lpNormOn twoParamBox 2 (fun v => MvPolynomial.eval v q - 1 / 2)) ^ (2 : ℝ) ≤
          (6 / 5 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (add_nonneg (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (by norm_num) _)) hlp_nn) hterm1 (by norm_num)
      have h65 : (6 / 5 : ℝ) ^ (2 : ℝ) = 36 / 25 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      linarith
    have hinner_nn : 0 ≤
        ((1 / 10 : ℝ) * ((1 - (1 / 10 : ℝ)) * 2) ^ (1 / (2 : ℝ)) +
          lpNormOn twoParamBox 2 (fun v => MvPolynomial.eval v q - 1 / 2)) ^ (2 : ℝ) +
        (1 / 10 : ℝ) * 2 * (1 / 4 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (add_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (by norm_num) _)) hlp_nn) _) (by norm_num)
    calc
      (((1 / 10 : ℝ) * ((1 - (1 / 10 : ℝ)) * 2) ^ (1 / (2 : ℝ)) +
          lpNormOn twoParamBox 2 (fun v => MvPolynomial.eval v q - 1 / 2)) ^ (2 : ℝ) +
        (1 / 10 : ℝ) * 2 * (1 / 4 : ℝ)) ^ (1 / (2 : ℝ))
        < (4 : ℝ) ^ (1 / (2 : ℝ)) := Real.rpow_lt_rpow hinner_nn hinner_lt (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hnear : IsNearInLp twoParamBox 2 f (1 / 2) 2 :=
    lt_of_le_of_lt
      (near_margin_lp_bound_pointwise twoParamBox twoParamBox_pos f hf_meas hf_nn hf_le1
        (by norm_num) (by norm_num) q (by norm_num) (by norm_num) (by norm_num) hgood)
      hub_lt
  -- Repaired Lemma 4 on `twoParamBox` (`|X| = 2 ≠ 1`):
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_int : IntegrableOn f twoParamBox.boxSet twoParamBox.uniformMeasure :=
    hf_cont.continuousOn.integrableOn_compact twoParamBox.isCompact_boxSet
  have hq_int_P : IntegrableOn (fun v => MvPolynomial.eval v q - 1 / 10) twoParamBox.boxSet
      twoParamBox.uniformMeasure :=
    ((MvPolynomial.continuous_eval (p := q)).sub continuous_const).continuousOn.integrableOn_compact
      twoParamBox.isCompact_boxSet
  have hint_q_ge : (2 / 5 : ℝ) ≤
      ∫ v in twoParamBox.boxSet, (MvPolynomial.eval v q - 1 / 10) ∂twoParamBox.uniformMeasure := by
    have hconst : ∫ _ in twoParamBox.boxSet, (2 / 5 : ℝ) ∂twoParamBox.uniformMeasure = 2 / 5 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hP_box, ENNReal.toReal_one, one_mul]
    rw [← hconst]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [hP_box]; exact ENNReal.one_ne_top))
      hq_int_P twoParamBox.measurableSet_boxSet fun v hv => ?_
    obtain ⟨hv00, _, _, _⟩ := hbox_b v hv
    rw [hq_eval]
    linarith
  have hmax_le : polyMarginMax twoParamBox q (1 / 10) ≤ 1 / 2 := by
    obtain ⟨v₀, hv₀, heq, _⟩ := isMaxOn_polyMarginMax twoParamBox q (1 / 10)
    obtain ⟨_, hv01, _, _⟩ := hbox_b v₀ hv₀
    rw [← heq, hq_eval]
    linarith
  have hrew_ant : (1 / 4 : ℝ) <
      (∫ v in twoParamBox.boxSet, (MvPolynomial.eval v q - 1 / 10) ∂twoParamBox.uniformMeasure) -
        (1 / 10 : ℝ) * polyMarginMax twoParamBox q (1 / 10) := by
    linarith
  have hrew : ReachesRewardLevel twoParamBox twoParamBox.uniformMeasure f (1 / 4) :=
    lt_of_lt_of_le hrew_ant
      (reward_model_lower_bound_pointwise twoParamBox twoParamBox.uniformMeasure
        twoParamBox.uniformMeasure_boxSet_compl f hf_int hf_nn q (1 / 10)
        (by norm_num) (by norm_num) hgood)
  exact ⟨hpac, hupper, hsafe, hbad, hce, hub_lt, hnear, hrew_ant, hrew⟩

end Papers.arxiv_2304_08330
