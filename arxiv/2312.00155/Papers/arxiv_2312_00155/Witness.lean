module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Shuo Xing, Victoria G.
   Crawford, "A Threshold Greedy Algorithm for Noisy Submodular Maximization", arXiv:2312.00155,
   https://arxiv.org/abs/2312.00155. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00155.ConfidentThresholdGreedy
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witness

Constructs a concrete, non-degenerate, strictly submodular (non-modular) data-summarization
set-coverage instance on 3 elements and 4 tags (`κ = 2`, `R = 2`, `α = 1/4`, `ε = 1/10`,
`δ = 1/5`) equipped with an explicit product-measure `NoisyMarginalProcess` of scaled Bernoulli
noisy marginal-gain queries, and instantiates `ctg_main_theorem`, `ctg_isPACApprox`, and
`epsAp_isPACApprox` unconditionally with zero paper-local `: Prop` assumptions.

## Main definitions

* `Papers.arxiv_2312_00155.witnessElems`, `witnessTags`, `witnessObj`: 3-element, 4-tag
  strictly submodular set-coverage instance (`witnessObj {0, 1} = 3 < 4 = witnessObj {0} +
  witnessObj {1}`, `optValue = 4`).
* `Papers.arxiv_2312_00155.witnessProcess`: concrete `NoisyMarginalProcess` on the finite
  product probability space `Measure.pi` of scaled Bernoulli distributions.

## Main results

* `Papers.arxiv_2312_00155.witnessObj_strictly_submodular`: verifies `witnessObj` is genuinely
  non-modular (`3 < 4`).
* `Papers.arxiv_2312_00155.ctg_main_theorem_nonvacuity`: unconditional joint-hypothesis
  non-vacuity witness instantiating `ctg_main_theorem` and `ctg_isPACApprox` on `witnessProcess`.
-/

public section

namespace Papers.arxiv_2312_00155

open MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.Submodular

/-! ## Concrete 3-element, 4-tag strictly submodular coverage instance -/

/-- Ground list `[0, 1, 2]` of cardinality `3`. -/
def witnessElems : List (Fin 3) := [0, 1, 2]

/-- `witnessElems` has positive length `3`. -/
theorem witnessElems_length_pos : 0 < witnessElems.length := by
  decide

/-- Tag assignment on 3 items and 4 tags: item `0 ↦ {0, 1}`, `1 ↦ {1, 2}`, `2 ↦ {2, 3}`. -/
def witnessTags : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {1, 2}
  | ⟨2, _⟩ => {2, 3}

/-- Set-coverage objective `tagCoverage witnessTags` on `Fin 3`. -/
noncomputable def witnessObj : Finset (Fin 3) → ℝ :=
  tagCoverage witnessTags

/-- `witnessObj` is strictly submodular (not modular): `f {0, 1} = 3 < 4 = f {0} + f {1}`. -/
theorem witnessObj_strictly_submodular :
    witnessObj {0, 1} < witnessObj {0} + witnessObj {1} := by
  have h01 : witnessObj {0, 1} = (3 : ℝ) := by
    simp only [witnessObj, tagCoverage_eq_weightedCoverage, weightedCoverage]
    have hbi : ({0, 1} : Finset (Fin 3)).biUnion witnessTags = {0, 1, 2} := by decide
    rw [hbi]
    norm_num
  have h0 : witnessObj {0} = (2 : ℝ) := by
    simp only [witnessObj, tagCoverage_eq_weightedCoverage, weightedCoverage]
    have hbi : ({0} : Finset (Fin 3)).biUnion witnessTags = {0, 1} := by decide
    rw [hbi]
    norm_num
  have h1 : witnessObj {1} = (2 : ℝ) := by
    simp only [witnessObj, tagCoverage_eq_weightedCoverage, weightedCoverage]
    have hbi : ({1} : Finset (Fin 3)).biUnion witnessTags = {1, 2} := by decide
    rw [hbi]
    norm_num
  linarith

/-- Optimal cardinality-2 coverage value is `4`, achieved by `{0, 2}`. -/
theorem witnessObj_optValue :
    optValue witnessObj witnessElems.toFinset 2 = 4 := by
  have h02 : witnessObj {0, 2} = (4 : ℝ) := by
    simp only [witnessObj, tagCoverage_eq_weightedCoverage, weightedCoverage]
    have hbi : ({0, 2} : Finset (Fin 3)).biUnion witnessTags = {0, 1, 2, 3} := by decide
    rw [hbi]
    norm_num
  apply le_antisymm
  · obtain ⟨OPT, _, _, hOPT⟩ := exists_opt_subset witnessObj witnessElems.toFinset 2
    rw [← hOPT]
    simp only [witnessObj, tagCoverage_eq_weightedCoverage, weightedCoverage, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : (OPT.biUnion witnessTags).card ≤ 4 := by
      have := Finset.card_le_univ (OPT.biUnion witnessTags)
      simpa using this
    exact_mod_cast hcard
  · rw [← h02]
    exact le_optValue (by decide) (by decide)

/-! ## Concrete product-measure Bernoulli `NoisyMarginalProcess` -/

/-- Scaled Bernoulli(`p`) probability measure on `Bool` for `p ∈ [0, 1]`. -/
private noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true

private lemma isProbabilityMeasure_bernoulliBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  refine ⟨?_⟩
  simp only [bernoulliBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hp0]
  norm_num

private lemma integral_bernoulliBool_scaled {p R : ℝ} (hp0 : 0 ≤ p) :
    ∫ b, (if b then R else 0) ∂bernoulliBoolMeasure p = p * R := by
  have hint_f : Integrable (fun b : Bool ↦ if b then R else 0)
      (ENNReal.ofReal (1 - p) • Measure.dirac false) := by
    have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := by
      refine ⟨?_⟩; simp
    exact Integrable.of_finite
  have hint_t : Integrable (fun b : Bool ↦ if b then R else 0)
      (ENNReal.ofReal p • Measure.dirac true) := by
    have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := by
      refine ⟨?_⟩; simp
    exact Integrable.of_finite
  rw [bernoulliBoolMeasure, integral_add_measure hint_f hint_t, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_ofReal hp0, smul_eq_mul, mul_zero,
    zero_add]

/-- Singleton sample size `N₁` for the concrete witness instance. -/
noncomputable def witnessN1 : ℕ :=
  max 1 (Nat.ceil ((2 : ℝ) ^ 2 * Real.log (6 * (witnessElems.length : ℝ) / (1 / 5)) /
    (2 * (1 / 10 : ℝ) ^ 2)))

/-- Maximum marginal-gain sample size `N₂` for the concrete witness instance. -/
noncomputable def witnessN2 : ℕ :=
  max 1 (Nat.ceil ((2 : ℝ) ^ 2 *
    Real.log (6 * ((thresholdRounds 2 (1 / 4) * witnessElems.length : ℕ) : ℝ) / (1 / 5)) /
    (2 * (1 / 10 : ℝ) ^ 2)))

/-- Flat query index type for the witness instance. -/
abbrev WitnessIndex : Type :=
  SamplerIndex witnessElems (thresholdRounds 2 (1 / 4)) witnessN1 witnessN2

/-- True expected value of query `idx : WitnessIndex`. -/
private noncomputable def witnessTargetMean (idx : WitnessIndex) : ℝ :=
  match idx with
  | Sum.inl (j, _) => witnessObj {witnessElems[j.1]'j.2}
  | Sum.inr (k, S, _) =>
    marginalGain witnessObj S.1 (witnessElems[k.1 % witnessElems.length]'(Nat.mod_lt k.1
      witnessElems_length_pos))

private lemma witnessObj_singleton_le_two (u : Fin 3) : witnessObj {u} ≤ 2 := by
  simp only [witnessObj, tagCoverage_eq_weightedCoverage, weightedCoverage, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have hcard : ({u} : Finset (Fin 3)).biUnion witnessTags = witnessTags u :=
    Finset.singleton_biUnion
  rw [hcard]
  fin_cases u <;> norm_num [witnessTags]

private lemma witnessTargetMean_mem_Icc (idx : WitnessIndex) :
    witnessTargetMean idx ∈ Set.Icc (0 : ℝ) 2 := by
  cases idx with
  | inl p =>
    rcases p with ⟨j, t⟩
    simp only [witnessTargetMean, Set.mem_Icc]
    refine ⟨?_, witnessObj_singleton_le_two _⟩
    exact nonneg_of_empty_nonneg_of_monotone (le_of_eq (tagCoverage_empty witnessTags).symm)
      (monotone_tagCoverage witnessTags) _
  | inr p =>
    rcases p with ⟨k, S, t⟩
    simp only [witnessTargetMean, Set.mem_Icc]
    let u := witnessElems[k.1 % witnessElems.length]'(Nat.mod_lt k.1 witnessElems_length_pos)
    have hnonneg : 0 ≤ marginalGain witnessObj S.1 u :=
      marginalGain_nonneg_of_monotone (monotone_tagCoverage witnessTags) S.1 u
    have hle : marginalGain witnessObj S.1 u ≤ 2 := by
      have hsub := (isSubmodular_tagCoverage witnessTags).marginalGain_le_of_monotone
        (monotone_tagCoverage witnessTags) u (Finset.empty_subset S.1)
      have hemp : marginalGain witnessObj ∅ u = witnessObj {u} :=
        marginalGain_empty_of_map_empty (tagCoverage_empty witnessTags) u
      exact (hsub.trans_eq hemp).trans (witnessObj_singleton_le_two u)
    exact ⟨hnonneg, hle⟩

/-- Concrete coordinate probability measure on `Bool` for query `idx : WitnessIndex`. -/
private noncomputable def witnessCoordMeasure (idx : WitnessIndex) : Measure Bool :=
  bernoulliBoolMeasure (witnessTargetMean idx / 2)

private lemma isProbabilityMeasure_witnessCoord (idx : WitnessIndex) :
    IsProbabilityMeasure (witnessCoordMeasure idx) := by
  have hm := witnessTargetMean_mem_Icc idx
  exact isProbabilityMeasure_bernoulliBool (by linarith [hm.1]) (by linarith [hm.2])

/-- Concrete finite product probability measure `μ` on `WitnessIndex → Bool`. -/
noncomputable def witnessMeasure : Measure (WitnessIndex → Bool) :=
  Measure.pi witnessCoordMeasure

/-- `witnessMeasure` is a probability measure. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  have : ∀ idx, IsProbabilityMeasure (witnessCoordMeasure idx) := isProbabilityMeasure_witnessCoord
  exact Measure.pi.instIsProbabilityMeasure witnessCoordMeasure

/-- Concrete `NoisyMarginalProcess` on `(WitnessIndex → Bool, witnessMeasure)` with independent
`{0, 2}`-valued scaled Bernoulli noisy marginal-gain samples. -/
noncomputable def witnessProcess :
    NoisyMarginalProcess witnessMeasure witnessObj witnessElems witnessElems_length_pos
      2 2 (1 / 4) (1 / 10) (1 / 5) where
  nInit := witnessN1
  nMax := witnessN2
  nInit_pos := le_max_left 1 _
  nMax_pos := le_max_left 1 _
  nInit_ge := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    dsimp only [witnessN1]
    exact le_max_right 1 _
  nMax_ge := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    dsimp only [witnessN2]
    push_cast
    exact le_max_right 1 _
  sample idx ω := if ω idx then (2 : ℝ) else 0
  indep := by
    have : ∀ idx, IsProbabilityMeasure (witnessCoordMeasure idx) :=
      isProbabilityMeasure_witnessCoord
    exact iIndepFun_pi (μ := witnessCoordMeasure)
      (X := fun _ b ↦ if b then (2 : ℝ) else 0) (fun _ ↦ (Measurable.of_discrete).aemeasurable)
  meas idx :=
    Measurable.comp (g := fun b : Bool ↦ if b then (2 : ℝ) else 0)
      Measurable.of_discrete (measurable_pi_apply idx)
  mem_Icc idx := Filter.Eventually.of_forall fun ω ↦ by
    cases ω idx <;> norm_num
  mean_init j t := by
    have : ∀ idx, IsProbabilityMeasure (witnessCoordMeasure idx) :=
      isProbabilityMeasure_witnessCoord
    have hmp := measurePreserving_eval witnessCoordMeasure (Sum.inl (j, t))
    have hint : ∫ ω, (if ω (Sum.inl (j, t)) then (2 : ℝ) else 0) ∂witnessMeasure =
        ∫ b, (if b then (2 : ℝ) else 0) ∂witnessCoordMeasure (Sum.inl (j, t)) := by
      rw [witnessMeasure, ← hmp.map_eq, integral_map (measurable_pi_apply _).aemeasurable
        (Measurable.of_discrete).aestronglyMeasurable]
    rw [hint]
    have hm := witnessTargetMean_mem_Icc (Sum.inl (j, t))
    rw [witnessCoordMeasure, integral_bernoulliBool_scaled (by linarith [hm.1])]
    simp only [witnessTargetMean]
    ring
  mean_slot k S t := by
    have : ∀ idx, IsProbabilityMeasure (witnessCoordMeasure idx) :=
      isProbabilityMeasure_witnessCoord
    have hmp := measurePreserving_eval witnessCoordMeasure (Sum.inr (k, S, t))
    have hint : ∫ ω, (if ω (Sum.inr (k, S, t)) then (2 : ℝ) else 0) ∂witnessMeasure =
        ∫ b, (if b then (2 : ℝ) else 0) ∂witnessCoordMeasure (Sum.inr (k, S, t)) := by
      rw [witnessMeasure, ← hmp.map_eq, integral_map (measurable_pi_apply _).aemeasurable
        (Measurable.of_discrete).aestronglyMeasurable]
    rw [hint]
    have hm := witnessTargetMean_mem_Icc (Sum.inr (k, S, t))
    rw [witnessCoordMeasure, integral_bernoulliBool_scaled (by linarith [hm.1])]
    simp only [witnessTargetMean]
    ring

/-- **Unconditional non-vacuity witness for `ctg_main_theorem`, `ctg_isPACApprox`, and
`epsAp_isPACApprox`**:
All hypotheses of the main theorems hold simultaneously on the concrete strictly submodular
3-element, 4-tag set-coverage instance with `κ = 2`, `R = 2`, `α = 1/4`, `ε = 1/10`, `δ = 1/5`
and scaled Bernoulli noisy queries on `Measure.pi`, yielding `(1/5, 1/5)`-PAC approximation with
ratio `1 - exp (-1) - 1/4` against `optValue = 4`. -/
theorem ctg_main_theorem_nonvacuity :
    IsSubmodular witnessObj ∧
    Monotone witnessObj ∧
    witnessObj {0, 1} < witnessObj {0} + witnessObj {1} ∧
    optValue witnessObj witnessElems.toFinset 2 = 4 ∧
    IsPACApprox witnessMeasure witnessObj witnessElems.toFinset 2
      (ctgOutput witnessProcess) (1 - Real.exp (-1) - 1 / 4) (2 * (1 / 10)) (1 / 5) ∧
    IsPACApprox witnessMeasure witnessObj witnessElems.toFinset 2
      (epsApOutput witnessProcess) (1 - Real.exp (-1) - 1 / 4)
      (2 * (1 / 10)) (2 * (1 / 5) / 3) := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hsub : IsSubmodular witnessObj := isSubmodular_tagCoverage witnessTags
  have hmono : Monotone witnessObj := monotone_tagCoverage witnessTags
  have hf0 : 0 ≤ witnessObj ∅ := le_of_eq (tagCoverage_empty witnessTags).symm
  refine ⟨hsub, hmono, witnessObj_strictly_submodular, witnessObj_optValue, ?_, ?_⟩
  · exact ctg_isPACApprox hsub hmono hf0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) witnessProcess
  · exact epsAp_isPACApprox hsub hmono hf0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) witnessProcess

end Papers.arxiv_2312_00155
