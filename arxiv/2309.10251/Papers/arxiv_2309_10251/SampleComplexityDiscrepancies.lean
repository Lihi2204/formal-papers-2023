module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vipul K. Sharma, S. Sivaranjani, "Safe
   Control Design through Risk-Tunable Control Barrier Functions", arXiv:2309.10251 (v1),
   https://arxiv.org/abs/2309.10251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10251.ScenarioDesign
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Sample-Complexity Statement Discrepancies

Genuine-carrier counterexamples under standard Lean axioms establishing four distinct
discrepancies in the literal statement of Theorem III.6 (`Draft-Safe-RL-Scenario.tex:457–471`):

1. `thm_num_sample_bound_typo_counterexample`: substituting `ln(1/β)` for `ln(2/ε)` in
   the third term of `sampleComplexityBoundLiteral` fails for `ε = 1/1000`, `β = 99/100`, `m = 2`,
   `N = 65` even on a compact convex box with strictly convex `C(u) = ‖u‖^2` and unique
   minimizers on every `ω ∈ D^65`.
2. `thm_num_sample_nonuniqueness_counterexample`: without minimizer uniqueness (or tie-breaking),
   `C = 0` permits optimal solutions `uStar ω` satisfying `V(uStar ω) ≥ 4/5 > ε` for every
   sample tuple in `D^12` even when `N = 12` satisfies both the literal and repaired bounds.
3. `thm_num_sample_conditional_prob_counterexample`: when `RCP^t_N` is feasible only on an event
   `F_s` of positive probability `≤ β`, the unconditional and conditional-on-feasibility forms
   can both equal `0 < 1 - β` even when `N` exceeds `sampleComplexityBoundRepaired`.
4. `thm_num_sample_eps_safe_counterexample`: `RCP^t_N` yields an `ε`-level feasible solution
   (`V(u_t^*) < ε`) rather than an optimal solution minimizing `C` over `CCP^t(ε)`
   (Definition II.8, `IsEpsSafe`).

## Source correspondence

Anchored to `Draft-Safe-RL-Scenario.tex:457–471`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of all four Theorem III.6
discrepancies.
-/

public section

namespace Papers.arxiv_2309_10251

open MeasureTheory Set
open scoped ENNReal

private lemma measure_pi_compl_zero_of_compl_zero {n N : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [SigmaFinite P]
    {D : Set (EuclideanSpace ℝ (Fin n))} (hPDc : P Dᶜ = 0) :
    (Measure.pi fun _ : Fin N ↦ P) (⋃ i : Fin N, {ω | ω i ∉ D}) = 0 := by
  let μN : Measure (Fin N → EuclideanSpace ℝ (Fin n)) := Measure.pi fun _ ↦ P
  refine le_antisymm ?_ zero_le
  calc
    μN (⋃ i : Fin N, {ω | ω i ∉ D}) ≤ ∑ i : Fin N, μN {ω | ω i ∉ D} :=
      measure_iUnion_fintype_le μN _
    _ = ∑ _i : Fin N, (0 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : {ω : Fin N → EuclideanSpace ℝ (Fin n) | ω i ∉ D} =
          Set.univ.pi fun k ↦ if k = i then Dᶜ else Set.univ := by
        ext ω; simp [mem_pi]
      rw [heq, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hPDc])
    _ = 0 := by simp

private lemma dirac_pair_apply {α : Type*} [MeasurableSpace α]
    (w₀ w₁ : ℝ≥0∞) (a b : α) {s : Set α} (hs : MeasurableSet s) :
    (w₀ • Measure.dirac a + w₁ • Measure.dirac b) s =
      w₀ * s.indicator 1 a + w₁ * s.indicator 1 b := by
  simp [Measure.dirac_apply' _ hs]

/-- **Discrepancy 1 for Theorem III.6 (`ln(1/β)` typo)**: at `ε = 1/1000`,
`β = 99/100`, `m = 2`, `N = 65` satisfies `(N : ℝ) ≥ sampleComplexityBoundLiteral ε β 2`, yet on
the compact convex box `U = [0, 1]^2` with strictly convex `C(u) = ‖u‖^2`, affine `L`, and unique
minimizer for every sample tuple in `D^65`, the good event has probability `< 1 - β`. -/
theorem thm_num_sample_bound_typo_counterexample :
    ∃ (U D : Set (EuclideanSpace ℝ (Fin 2))) (C : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 2))) (ε β : ℝ) (N : ℕ),
      IsProbabilityMeasure P ∧ P Dᶜ = 0 ∧ IsCompact U ∧ Convex ℝ U ∧ U.Nonempty ∧
        IsConvexControlDesign U D C L ∧ StrictConvexOn ℝ U C ∧
        ε ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
        sampleComplexityBoundLiteral ε β 2 ≤ (N : ℝ) ∧
        (∀ ω : Fin N → EuclideanSpace ℝ (Fin 2), (∀ i, ω i ∈ D) →
          ∃! u, IsScenarioOptimal U C L ω u) ∧
        (Measure.pi fun _ : Fin N ↦ P).real
          {ω | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} < 1 - β := by
  let zero2 : EuclideanSpace ℝ (Fin 2) := 0
  let one2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := controlBox zero2 one2
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {zero2, e₀, e₁}
  let C : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ‖u‖ ^ 2
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u d ↦ (1 - u 0) * d 0 + (1 - u 1) * d 1
  let p : ℝ := 11 / 10000
  let w₀ : ℝ≥0∞ := ENNReal.ofReal (1 - 2 * p)
  let wp : ℝ≥0∞ := ENNReal.ofReal p
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    w₀ • Measure.dirac zero2 + wp • Measure.dirac e₀ + wp • Measure.dirac e₁
  have hne01 : zero2 ≠ e₀ := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [zero2, e₀] at this
  have hne02 : zero2 ≠ e₁ := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [zero2, e₁] at this
  have hne12 : e₀ ≠ e₁ := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [e₀, e₁] at this
  have hP_apply : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet s →
      P s = w₀ * s.indicator 1 zero2 + wp * s.indicator 1 e₀ + wp * s.indicator 1 e₁ := by
    intro s hs
    simp [P, Measure.dirac_apply' _ hs]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [hP_apply MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num [p]) (by norm_num [p]),
      ← ENNReal.ofReal_add (by norm_num [p]) (by norm_num [p])]
    norm_num [p]
  have hD_meas : MeasurableSet D :=
    ((MeasurableSet.singleton e₁).insert e₀).insert zero2
  have hPDc : P Dᶜ = 0 := by
    rw [hP_apply hD_meas.compl]
    have h0 : zero2 ∉ Dᶜ := fun h ↦ h (by simp [D])
    have h1 : e₀ ∉ Dᶜ := fun h ↦ h (by simp [D])
    have h2 : e₁ ∉ Dᶜ := fun h ↦ h (by simp [D])
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    simp
  have hU_ne : U.Nonempty :=
    ⟨zero2, (mem_controlBox_iff zero2 one2 zero2).mpr fun i ↦ by fin_cases i <;> simp [zero2, one2]⟩
  have hC_strict : StrictConvexOn ℝ U C := strictConvexOn_sq_norm (convex_controlBox zero2 one2)
  have hDesign : IsConvexControlDesign U D C L := by
    rw [isConvexControlDesign_iff]
    refine ⟨convex_controlBox zero2 one2, isClosed_controlBox zero2 one2, hC_strict.convexOn,
      fun d _ ↦ ⟨?_, ?_⟩⟩
    · have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ L u d) :=
        ((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).mul
          continuous_const).add
          ((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).mul
            continuous_const)
      exact hcont.continuousOn
    · refine ⟨convex_controlBox zero2 one2, fun u₁ _ u₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        (1 - (a * u₁ 0 + b * u₂ 0)) * d 0 + (1 - (a * u₁ 1 + b * u₂ 1)) * d 1
          = (a + b) * d 0 - a * (u₁ 0 * d 0) - b * (u₂ 0 * d 0) +
              ((a + b) * d 1 - a * (u₁ 1 * d 1) - b * (u₂ 1 * d 1)) := by
              rw [hab, one_mul, one_mul]; ring
        _ = a * ((1 - u₁ 0) * d 0 + (1 - u₁ 1) * d 1) +
              b * ((1 - u₂ 0) * d 0 + (1 - u₂ 1) * d 1) := by ring
  have hbound : sampleComplexityBoundLiteral (1 / 1000) (99 / 100) 2 ≤ (65 : ℕ) := by
    have hlog : Real.log (1 / (99 / 100 : ℝ)) ≤ 1 / 99 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (99 / 100 : ℝ) by norm_num)]
    rw [sampleComplexityBoundLiteral_apply]
    push_cast
    linarith
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin 2), C u = (u 0) ^ 2 + (u 1) ^ 2 := fun u ↦ by
    simp [C, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hfeas_uniq : ∀ (ω : Fin 65 → EuclideanSpace ℝ (Fin 2)), (∀ i, ω i ∈ D) →
      ∃! u, IsScenarioOptimal U C L ω u := by
    intro ω hω
    have hcomp : IsCompact (scenarioFeasibleSet U L ω) :=
      isCompact_scenarioFeasibleSet (isCompact_controlBox zero2 one2)
        (fun i ↦ ((isConvexControlDesign_iff U D C L).mp hDesign).2.2.2 (ω i) (hω i) |>.1)
    have hconv : Convex ℝ (scenarioFeasibleSet U L ω) :=
      convex_scenarioFeasibleSet_of_design hDesign hω
    have hne : (scenarioFeasibleSet U L ω).Nonempty := by
      refine ⟨one2, (mem_scenarioFeasibleSet_iff U L ω one2).mpr
        ⟨(mem_controlBox_iff zero2 one2 one2).mpr
          fun j ↦ by fin_cases j <;> simp [zero2, one2], fun i ↦ ?_⟩⟩
      rcases hω i with h | h | h <;> simp [L, one2, zero2, e₀, h]
    have hC_cont : ContinuousOn C (scenarioFeasibleSet U L ω) :=
      (continuous_norm.pow 2).continuousOn
    have hsubU : scenarioFeasibleSet U L ω ⊆ U := by
      rw [scenarioFeasibleSet_eq_sampledFeasSet]
      exact VariationalAnalysis.sampledFeasSet_subset
    simpa [isScenarioOptimal_def, isOptimalSolution_def]
      using VariationalAnalysis.existsUnique_isMinOn_strictConvexOn hcomp hconv hne hC_cont
        (hC_strict.subset hsubU hconv)
  have hV_lt_imp : ∀ {ω : Fin 65 → EuclideanSpace ℝ (Fin 2)},
      (∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < 1 / 1000) →
      (∃ i, ω i ∉ D) ∨ ((∃ i, ω i = e₀) ∧ (∃ j, ω j = e₁)) := by
    intro ω ⟨u, hu_opt, hu_viol⟩
    rw [isScenarioOptimal_iff, mem_scenarioFeasibleSet_iff, mem_controlBox_iff] at hu_opt
    by_cases hD : ∀ i, ω i ∈ D
    · right
      have hD' : ∀ i : Fin 65, ω i = zero2 ∨ ω i = e₀ ∨ ω i = e₁ := fun i ↦ by
        simpa [D] using hD i
      have hmeasL : MeasurableSet {d ∈ D | 0 < L u d} := by
        have hcont : Continuous (fun d : EuclideanSpace ℝ (Fin 2) ↦ L u d) :=
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).add
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
        exact hD_meas.inter (isOpen_Ioi.preimage hcont).measurableSet
      have hnot0 : e₀ ∉ {d ∈ D | 0 < L u d} := by
        intro he0
        have hviol_ge : wp.toReal ≤ violationProb P D L u := by
          rw [violationProb_def, Measure.real, hP_apply hmeasL, Set.indicator_of_mem he0,
            Pi.one_apply, mul_one]
          have hfin : w₀ * ({d ∈ D | 0 < L u d}).indicator 1 zero2 + wp +
              wp * ({d ∈ D | 0 < L u d}).indicator 1 e₁ ≠ ⊤ := by
            by_cases h0 : zero2 ∈ {d ∈ D | 0 < L u d} <;>
              by_cases h1 : e₁ ∈ {d ∈ D | 0 < L u d} <;>
              simp [h0, h1, w₀, wp]
          have hle : wp ≤ w₀ * ({d ∈ D | 0 < L u d}).indicator 1 zero2 + wp +
              wp * ({d ∈ D | 0 < L u d}).indicator 1 e₁ :=
            le_add_of_le_of_nonneg (le_add_of_nonneg_of_le zero_le le_rfl) zero_le
          exact ENNReal.toReal_mono hfin hle
        rw [show wp.toReal = p from ENNReal.toReal_ofReal (by norm_num [p])] at hviol_ge
        dsimp only [p] at hviol_ge
        linarith
      have hnot1 : e₁ ∉ {d ∈ D | 0 < L u d} := by
        intro he1
        have hviol_ge : wp.toReal ≤ violationProb P D L u := by
          rw [violationProb_def, Measure.real, hP_apply hmeasL, Set.indicator_of_mem he1,
            Pi.one_apply, mul_one]
          have hfin : w₀ * ({d ∈ D | 0 < L u d}).indicator 1 zero2 +
              wp * ({d ∈ D | 0 < L u d}).indicator 1 e₀ + wp ≠ ⊤ := by
            by_cases h0 : zero2 ∈ {d ∈ D | 0 < L u d} <;>
              by_cases h1 : e₀ ∈ {d ∈ D | 0 < L u d} <;>
              simp [h0, h1, w₀, wp]
          have hle : wp ≤ w₀ * ({d ∈ D | 0 < L u d}).indicator 1 zero2 +
              wp * ({d ∈ D | 0 < L u d}).indicator 1 e₀ + wp :=
            le_add_of_nonneg_of_le zero_le le_rfl
          exact ENNReal.toReal_mono hfin hle
        rw [show wp.toReal = p from ENNReal.toReal_ofReal (by norm_num [p])] at hviol_ge
        dsimp only [p] at hviol_ge
        linarith
      have hu0_eq : u 0 = 1 := by
        have hle0 : L u e₀ ≤ 0 := by
          by_contra hlt
          exact hnot0 ⟨by simp [D], not_le.mp hlt⟩
        have hL0 : L u e₀ = 1 - u 0 := by simp [L, e₀]
        have huU := (hu_opt.1.1 0).2
        have h10 : one2 0 = 1 := rfl
        linarith
      have hu1_eq : u 1 = 1 := by
        have hle1 : L u e₁ ≤ 0 := by
          by_contra hlt
          exact hnot1 ⟨by simp [D], not_le.mp hlt⟩
        have hL1 : L u e₁ = 1 - u 1 := by simp [L, e₁]
        have huU := (hu_opt.1.1 1).2
        have h11 : one2 1 = 1 := rfl
        linarith
      have hit0 : ∃ i, ω i = e₀ := by
        by_contra hno
        push Not at hno
        have hu'_feas : e₁ ∈ scenarioFeasibleSet U L ω := by
          rw [mem_scenarioFeasibleSet_iff, mem_controlBox_iff]
          refine ⟨fun j ↦ by fin_cases j <;> simp [zero2, one2, e₁], fun i ↦ ?_⟩
          rcases hD' i with hi | hi | hi
          · simp [L, e₁, zero2, hi]
          · exact False.elim (hno i hi)
          · simp [L, e₁, hi]
        have hmin : C u ≤ C e₁ := hu_opt.2 hu'_feas
        rw [hnorm_sq, hnorm_sq, hu0_eq, hu1_eq] at hmin
        have he1_val : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by simp [e₁]
        linarith
      have hit1 : ∃ j, ω j = e₁ := by
        by_contra hno
        push Not at hno
        have hu'_feas : e₀ ∈ scenarioFeasibleSet U L ω := by
          rw [mem_scenarioFeasibleSet_iff, mem_controlBox_iff]
          refine ⟨fun j ↦ by fin_cases j <;> simp [zero2, one2, e₀], fun i ↦ ?_⟩
          rcases hD' i with hi | hi | hi
          · simp [L, e₀, zero2, hi]
          · simp [L, e₀, hi]
          · exact False.elim (hno i hi)
        have hmin : C u ≤ C e₀ := hu_opt.2 hu'_feas
        rw [hnorm_sq, hnorm_sq, hu0_eq, hu1_eq] at hmin
        have he0_val : (e₀ 0) ^ 2 + (e₀ 1) ^ 2 = 1 := by simp [e₀]
        linarith
      exact ⟨hit0, hit1⟩
    · left
      push Not at hD
      exact hD
  refine ⟨U, D, C, L, P, 1 / 1000, 99 / 100, 65, hP_prob, hPDc,
    isCompact_controlBox zero2 one2, convex_controlBox zero2 one2, hU_ne, hDesign, hC_strict,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hbound, hfeas_uniq, ?_⟩
  let μN : Measure (Fin 65 → EuclideanSpace ℝ (Fin 2)) := Measure.pi fun _ ↦ P
  let bad₀ : Set (Fin 65 → EuclideanSpace ℝ (Fin 2)) := ⋃ i : Fin 65, {ω | ω i ∉ D}
  let pairSet : Fin 65 × Fin 65 → Set (Fin 65 → EuclideanSpace ℝ (Fin 2)) :=
    fun ij ↦ {ω | ω ij.1 = e₀ ∧ ω ij.2 = e₁}
  have hsub : {ω | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < 1 / 1000} ⊆
      bad₀ ∪ ⋃ ij : Fin 65 × Fin 65, pairSet ij := by
    intro ω hω
    rcases hV_lt_imp hω with ⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨(i, j), hi, hj⟩)
  have hbad₀_zero : μN bad₀ = 0 := measure_pi_compl_zero_of_compl_zero hPDc
  have hpair_bound : ∀ ij : Fin 65 × Fin 65, μN (pairSet ij) ≤ wp * wp := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have hempty : pairSet (i, i) = ∅ := by
        ext ω
        simp only [pairSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact hne12 (h1.symm.trans h2)
      rw [hempty, measure_empty]
      exact zero_le
    · have heq : pairSet (i, j) = Set.univ.pi
          fun k ↦ if k = i then {e₀} else if k = j then {e₁} else Set.univ := by
        ext ω
        simp only [pairSet, mem_ofPred_eq, mem_pi, mem_univ, true_implies]
        constructor
        · intro ⟨h1, h2⟩ k
          split_ifs with hki hkj
          · exact hki ▸ h1
          · exact hkj ▸ h2
          · trivial
        · intro h
          refine ⟨?_, ?_⟩
          · simpa using h i
          · simpa [Ne.symm hij] using h j
      rw [heq, Measure.pi_pi]
      have hprod : (∏ k : Fin 65, P (if k = i then {e₀} else if k = j then {e₁} else Set.univ)) =
          P {e₀} * P {e₁} := by
        have hsplit : ∀ k : Fin 65,
            P (if k = i then {e₀} else if k = j then {e₁} else Set.univ) =
              if k = i then P {e₀} else if k = j then P {e₁} else 1 := fun k ↦ by
          split_ifs <;> simp [measure_univ]
        simp_rw [hsplit]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        have h_erase : ∀ k ∈ Finset.univ.erase i,
            (if k = i then P {e₀} else if k = j then P {e₁} else 1) =
              if k = j then P {e₁} else 1 := fun k hk ↦ by
          simp [Finset.ne_of_mem_erase hk]
        rw [Finset.prod_congr rfl h_erase]
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [Finset.prod_ite_eq' (Finset.univ.erase i) j (fun _ ↦ P {e₁})]
        simp [hj_mem]
      rw [hprod, hP_apply (measurableSet_singleton e₀), hP_apply (measurableSet_singleton e₁)]
      simp [hne01.symm, hne02.symm, hne12, hne12.symm]
  have hsum_le : μN {ω | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < 1 / 1000} ≤
      (4225 : ℝ≥0∞) * (wp * wp) := by
    calc
      μN {ω | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < 1 / 1000}
        ≤ μN (bad₀ ∪ ⋃ ij : Fin 65 × Fin 65, pairSet ij) :=
          measure_mono hsub
      _ ≤ μN bad₀ + μN (⋃ ij : Fin 65 × Fin 65, pairSet ij) :=
          measure_union_le _ _
      _ ≤ 0 + ∑ ij : Fin 65 × Fin 65, μN (pairSet ij) := by
          rw [hbad₀_zero]
          exact add_le_add le_rfl (measure_iUnion_fintype_le μN _)
      _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin 65 × Fin 65)), (wp * wp) := by
          rw [zero_add]
          exact Finset.sum_le_sum fun ij _ ↦ hpair_bound ij
      _ = (4225 : ℝ≥0∞) * (wp * wp) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hreal_le : μN.real
      {ω | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < 1 / 1000} ≤
      4225 * (p * p) := by
    have hfin : (4225 : ℝ≥0∞) * (wp * wp) ≠ ⊤ := by
      simp [wp, ENNReal.mul_eq_top]
    have hle := ENNReal.toReal_mono hfin hsum_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hle
    have hwp_real : wp.toReal = p := ENNReal.toReal_ofReal (by norm_num [p])
    simpa [Measure.real, hwp_real] using hle
  have hnum : (4225 : ℝ) * (p * p) < 1 - 99 / 100 := by norm_num [p]
  exact hreal_le.trans_lt hnum

/-- **Discrepancy 2 for Theorem III.6 (omitted minimizer uniqueness)**: when `C = 0`,
even if `N = 12` exceeds both `sampleComplexityBoundLiteral` and `sampleComplexityBoundRepaired`
at `ε = 3/4, β = 3/4, m = 2`, there exists an optimal choice `uStar ω` for every `ω ∈ D^12` with
`violationProb P D L (uStar ω) ≥ 4/5 > ε`. -/
theorem thm_num_sample_nonuniqueness_counterexample :
    ∃ (U D : Set (EuclideanSpace ℝ (Fin 2))) (C : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 2))) (ε β : ℝ) (N : ℕ)
      (uStar : (Fin N → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ P Dᶜ = 0 ∧ IsCompact U ∧ Convex ℝ U ∧ U.Nonempty ∧
        IsConvexControlDesign U D C L ∧
        ε ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
        sampleComplexityBoundLiteral ε β 2 ≤ (N : ℝ) ∧
        sampleComplexityBoundRepaired ε β 2 ≤ (N : ℝ) ∧
        (∀ ω : Fin N → EuclideanSpace ℝ (Fin 2), (∀ i, ω i ∈ D) →
          IsScenarioOptimal U C L ω (uStar ω) ∧ ε < violationProb P D L (uStar ω)) ∧
        (Measure.pi fun _ : Fin N ↦ P).real
          {ω | violationProb P D L (uStar ω) < ε} < 1 - β := by
  classical
  let zero2 : EuclideanSpace ℝ (Fin 2) := 0
  let one2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := controlBox zero2 one2
  let pts : Fin 60 → EuclideanSpace ℝ (Fin 2) := fun j ↦ WithLp.toLp 2 ![(j : ℝ), 0]
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.range pts
  let C : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 60 : ℝ≥0∞) • Measure.sum fun j : Fin 60 ↦ Measure.dirac (pts j)
  let idx : Finset (Fin 60) → ℝ := fun S ↦ (∑ j ∈ S, (2 : ℝ) ^ (j : ℕ)) / (2 : ℝ) ^ 60
  let δ : ℝ := 1 / (2 : ℝ) ^ 122
  let ell : Finset (Fin 60) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun S u ↦ 2 * idx S * u 0 - u 1 - (idx S) ^ 2 + δ
  let families : Fin 60 → Finset (Finset (Fin 60)) :=
    fun j ↦ (Finset.univ : Finset (Finset (Fin 60))).filter fun S ↦ S.card ≤ 12 ∧ j ∉ S
  have hfam_ne : ∀ j : Fin 60, (families j).Nonempty := fun j ↦
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, Finset.notMem_empty j⟩⟩
  let fJ : Fin 60 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun j u ↦ (families j).sup' (hfam_ne j) fun S ↦ ell S u
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u d ↦ if hd : d ∈ D then fJ hd.choose u else 0
  have hpts_inj : Function.Injective pts := fun a b hab ↦ by
    have h0 : ((pts a) 0) = ((pts b) 0) := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab
    simp only [pts] at h0
    exact Fin.ext (Nat.cast_injective (R := ℝ) h0)
  have hP_eval : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet s →
      P s = (1 / 60 : ℝ≥0∞) * ∑ j : Fin 60, s.indicator 1 (pts j) := by
    intro s hs
    simp [P, smul_apply, Measure.dirac_apply' _ hs]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [hP_eval MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hD_meas : MeasurableSet D := by
    have heq : D = ⋃ j : Fin 60, {pts j} := by
      ext x; simp [D, eq_comm]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_singleton (pts j)
  have hPDc : P Dᶜ = 0 := by
    rw [hP_eval hD_meas.compl]
    have h0 : (∑ j : Fin 60, Dᶜ.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (pts j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (by simp [D]) 1
    simp [h0]
  have hidx_mem : ∀ S : Finset (Fin 60), idx S ∈ Set.Icc (0 : ℝ) 1 := by
    intro S
    have hnonneg : 0 ≤ ∑ j ∈ S, (2 : ℝ) ^ (j : ℕ) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    have hlt_pow : (∑ j ∈ S, (2 : ℝ) ^ (j : ℕ)) < (2 : ℝ) ^ 60 := by
      have hsub : (∑ j ∈ S, (2 : ℝ) ^ (j : ℕ)) ≤ ∑ j : Fin 60, (2 : ℝ) ^ (j : ℕ) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
      have hgeom : (∑ j : Fin 60, (2 : ℝ) ^ (j : ℕ)) = (2 : ℝ) ^ 60 - 1 := by
        calc
          (∑ j : Fin 60, (2 : ℝ) ^ (j : ℕ)) = ∑ k ∈ Finset.range 60, (2 : ℝ) ^ k :=
            Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (2 : ℝ) ^ k) 60
          _ = ((2 : ℝ) ^ 60 - 1) / (2 - 1) := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) 60
          _ = (2 : ℝ) ^ 60 - 1 := by norm_num
      linarith
    exact ⟨div_nonneg hnonneg (by positivity), (div_le_one (by positivity)).mpr hlt_pow.le⟩
  have hidx_sep : ∀ {S₁ S₂ : Finset (Fin 60)}, S₁ ≠ S₂ →
      1 / (2 : ℝ) ^ 60 ≤ |idx S₁ - idx S₂| := by
    intro S₁ S₂ hne
    let n₁ : ℕ := ∑ j ∈ S₁, 2 ^ (j : ℕ)
    let n₂ : ℕ := ∑ j ∈ S₂, 2 ^ (j : ℕ)
    have hnat_ne : n₁ ≠ n₂ := by
      intro heq
      have hsym : (symmDiff S₁ S₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun hem ↦ hne (Finset.symmDiff_eq_empty.mp hem))
      let k : Fin 60 := (symmDiff S₁ S₂).max' hsym
      have hk_mem : k ∈ symmDiff S₁ S₂ := Finset.max'_mem _ hsym
      have h_gt : ∀ j : Fin 60, k < j → (j ∈ S₁ ↔ j ∈ S₂) := fun j hj ↦ by
        by_contra hneq
        have hj_sym : j ∈ symmDiff S₁ S₂ := Finset.mem_symmDiff.mpr (by tauto)
        exact absurd (Finset.le_max' _ j hj_sym) (not_le_of_gt hj)
      have htail_eq : ∑ j ∈ S₁ with k < j, 2 ^ (j : ℕ) =
          ∑ j ∈ S₂ with k < j, 2 ^ (j : ℕ) :=
        Finset.sum_congr (by
          ext j
          simp only [Finset.mem_filter, and_congr_left_iff]
          exact h_gt j) fun _ _ ↦ rfl
      have hsplit1 : n₁ = ∑ j ∈ S₁ with ¬k < j, 2 ^ (j : ℕ) +
          ∑ j ∈ S₁ with k < j, 2 ^ (j : ℕ) :=
        (Finset.sum_filter_not_add_sum_filter S₁ (fun j ↦ k < j) (fun j ↦ 2 ^ (j : ℕ))).symm
      have hsplit2 : n₂ = ∑ j ∈ S₂ with ¬k < j, 2 ^ (j : ℕ) +
          ∑ j ∈ S₂ with k < j, 2 ^ (j : ℕ) :=
        (Finset.sum_filter_not_add_sum_filter S₂ (fun j ↦ k < j) (fun j ↦ 2 ^ (j : ℕ))).symm
      have hhead_eq : ∑ j ∈ S₁ with ¬k < j, 2 ^ (j : ℕ) =
          ∑ j ∈ S₂ with ¬k < j, 2 ^ (j : ℕ) := by
        have h12 : n₁ = n₂ := heq
        linarith
      have hpow_sum : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have hlt_bound : ∀ (A : Finset (Fin 60)), k ∉ A →
          ∑ j ∈ A with ¬k < j, 2 ^ (j : ℕ) < 2 ^ (k : ℕ) := by
        intro A hkA
        have hsub : (A.filter fun j ↦ ¬k < j).image Fin.val ⊆ Finset.range (k : ℕ) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_range]
          exact lt_of_le_of_ne (not_lt.mp hj.2) fun hval ↦ hkA (Fin.ext hval ▸ hj.1)
        have hle_sum : ∑ j ∈ A with ¬k < j, 2 ^ (j : ℕ) ≤
            ∑ m ∈ Finset.range (k : ℕ), 2 ^ m := by
          rw [← Finset.sum_image (f := fun m ↦ 2 ^ m) (fun a _ b _ h ↦ Fin.val_injective h)]
          exact Finset.sum_le_sum_of_subset hsub
        have := hpow_sum (k : ℕ)
        omega
      have hge_bound : ∀ (A : Finset (Fin 60)), k ∈ A →
          2 ^ (k : ℕ) ≤ ∑ j ∈ A with ¬k < j, 2 ^ (j : ℕ) := fun A hkA ↦
        Finset.single_le_sum (f := fun j : Fin 60 ↦ 2 ^ (j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hkA, not_lt.mpr le_rfl⟩)
      rcases Finset.mem_symmDiff.mp hk_mem with ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩
      · have h1 := hge_bound S₁ hk1
        have h2 := hlt_bound S₂ hk2
        omega
      · have h2 := hge_bound S₂ hk2
        have h1 := hlt_bound S₁ hk1
        omega
    have hcast : |(n₁ : ℝ) - (n₂ : ℝ)| ≥ 1 := by
      have hdiff_ne : (n₁ : ℤ) - (n₂ : ℤ) ≠ 0 := fun h0 ↦
        hnat_ne (Int.ofNat.inj (sub_eq_zero.mp h0))
      have hge1 : (1 : ℤ) ≤ |(n₁ : ℤ) - (n₂ : ℤ)| := Int.one_le_abs hdiff_ne
      exact_mod_cast hge1
    have hidx1 : idx S₁ = (n₁ : ℝ) / (2 : ℝ) ^ 60 := by simp [idx, n₁]
    have hidx2 : idx S₂ = (n₂ : ℝ) / (2 : ℝ) ^ 60 := by simp [idx, n₂]
    rw [hidx1, hidx2, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 60)]
    exact div_le_div_of_nonneg_right hcast (by positivity)
  have hfJ_cont : ∀ j : Fin 60, Continuous (fJ j) := fun j ↦ by
    have hcont_ell : ∀ S : Finset (Fin 60), Continuous (ell S) := fun S ↦
      (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).sub continuous_const).add
        continuous_const
    have hgen : ∀ (F : Finset (Finset (Fin 60))) (hF : F.Nonempty),
        Continuous (fun u ↦ F.sup' hF fun S ↦ ell S u) := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro hF; exact absurd hF Finset.not_nonempty_empty
      | @insert S F hS ih =>
        intro _
        by_cases hFe : F.Nonempty
        · have heq : (fun u ↦ (insert S F).sup' (Finset.insert_nonempty S F) fun T ↦ ell T u) =
              fun u ↦ max (ell S u) (F.sup' hFe fun T ↦ ell T u) := by
            ext u
            exact Finset.sup'_insert (f := fun T ↦ ell T u) hFe
          rw [heq]
          exact (hcont_ell S).max (ih hFe)
        · have hF_emp : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFe
          subst hF_emp
          simpa using hcont_ell S
    exact hgen (families j) (hfam_ne j)
  have hfJ_conv : ∀ j : Fin 60, ConvexOn ℝ U (fJ j) := fun j ↦ by
    have hconv_ell : ∀ S : Finset (Fin 60), ConvexOn ℝ U (ell S) := fun S ↦ by
      refine ⟨convex_controlBox zero2 one2, fun u₁ _ u₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [ell, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        2 * idx S * (a * u₁ 0 + b * u₂ 0) - (a * u₁ 1 + b * u₂ 1) - (idx S) ^ 2 + δ
          = a * (2 * idx S * u₁ 0 - u₁ 1) + b * (2 * idx S * u₂ 0 - u₂ 1) +
              (a + b) * (-(idx S) ^ 2 + δ) := by rw [hab]; ring
        _ = a * (2 * idx S * u₁ 0 - u₁ 1 - (idx S) ^ 2 + δ) +
              b * (2 * idx S * u₂ 0 - u₂ 1 - (idx S) ^ 2 + δ) := by ring
    have hgen : ∀ (F : Finset (Finset (Fin 60))) (hF : F.Nonempty),
        ConvexOn ℝ U (fun u ↦ F.sup' hF fun S ↦ ell S u) := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro hF; exact absurd hF Finset.not_nonempty_empty
      | @insert S F hS ih =>
        intro _
        by_cases hFe : F.Nonempty
        · have heq : (fun u ↦ (insert S F).sup' (Finset.insert_nonempty S F) fun T ↦ ell T u) =
              fun u ↦ max (ell S u) (F.sup' hFe fun T ↦ ell T u) := by
            ext u
            exact Finset.sup'_insert (f := fun T ↦ ell T u) hFe
          rw [heq]
          exact (hconv_ell S).sup (ih hFe)
        · have hF_emp : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFe
          subst hF_emp
          simpa using hconv_ell S
    exact hgen (families j) (hfam_ne j)
  have hDesign : IsConvexControlDesign U D C L := by
    rw [isConvexControlDesign_iff]
    refine ⟨convex_controlBox zero2 one2, isClosed_controlBox zero2 one2,
      convexOn_const 0 (convex_controlBox zero2 one2), fun d hd ↦ ?_⟩
    have hL_eq : (fun u ↦ L u d) = fJ hd.choose := by
      ext u
      simp [L, hd]
    rw [hL_eq]
    exact ⟨(hfJ_cont hd.choose).continuousOn, hfJ_conv hd.choose⟩
  have hL_pts : ∀ (j : Fin 60) (u : EuclideanSpace ℝ (Fin 2)), L u (pts j) = fJ j u := by
    intro j u
    have hd : pts j ∈ D := ⟨j, rfl⟩
    have hch : hd.choose = j := hpts_inj hd.choose_spec
    simp [L, hd, hch]
  let uOf : Finset (Fin 60) → EuclideanSpace ℝ (Fin 2) :=
    fun S ↦ WithLp.toLp 2 ![idx S, (idx S) ^ 2]
  have huOf_U : ∀ S : Finset (Fin 60), uOf S ∈ U := fun S ↦ by
    rw [mem_controlBox_iff]
    intro i
    have h01 := hidx_mem S
    fin_cases i
    · simpa [uOf, zero2, one2] using h01
    · have hsq_le : (idx S) ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
      simpa [uOf, zero2, one2] using And.intro (sq_nonneg (idx S)) hsq_le
  have hell_self : ∀ S : Finset (Fin 60), ell S (uOf S) = δ := fun S ↦ by
    simp [ell, uOf]; ring
  have hell_other : ∀ {S S' : Finset (Fin 60)}, S' ≠ S → ell S' (uOf S) < 0 := by
    intro S S' hne
    have heval : ell S' (uOf S) = -(idx S - idx S') ^ 2 + δ := by
      simp [ell, uOf]; ring
    have hsep := hidx_sep hne.symm
    have hsq : 1 / (2 : ℝ) ^ 120 ≤ (idx S - idx S') ^ 2 := by
      have hsq' : (1 / (2 : ℝ) ^ 60) ^ 2 ≤ (|idx S - idx S'|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsep 2
      rw [sq_abs] at hsq'
      linarith [show (1 / (2 : ℝ) ^ 60) ^ 2 = 1 / (2 : ℝ) ^ 120 by norm_num]
    rw [heval]
    have hδ : δ = 1 / (2 : ℝ) ^ 122 := rfl
    rw [hδ]
    norm_num at hsq ⊢
    linarith
  let uStar : (Fin 12 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ if hω : ∀ i, ω i ∈ D then
      uOf (Finset.univ.image fun i : Fin 12 ↦ (hω i).choose) else zero2
  have hbound_lit : sampleComplexityBoundLiteral (3 / 4) (3 / 4) 2 ≤ (12 : ℕ) := by
    have hlog : Real.log (1 / (3 / 4 : ℝ)) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (3 / 4 : ℝ) by norm_num)]
    rw [sampleComplexityBoundLiteral_apply]
    push_cast
    linarith
  have hbound_rep : sampleComplexityBoundRepaired (3 / 4) (3 / 4) 2 ≤ (12 : ℕ) := by
    have hlog1 : Real.log (1 / (3 / 4 : ℝ)) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (3 / 4 : ℝ) by norm_num)]
    have hlog_split : Real.log (2 / (3 / 4 : ℝ)) = Real.log 2 + Real.log (4 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog43 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]
    rw [sampleComplexityBoundRepaired_apply]
    push_cast
    linarith
  have hopt_viol : ∀ ω : Fin 12 → EuclideanSpace ℝ (Fin 2), (∀ i, ω i ∈ D) →
      IsScenarioOptimal U C L ω (uStar ω) ∧ 3 / 4 < violationProb P D L (uStar ω) := by
    intro ω hω
    let S : Finset (Fin 60) := Finset.univ.image fun i : Fin 12 ↦ (hω i).choose
    have hScard : S.card ≤ 12 := (Finset.card_image_le).trans (by simp)
    have hu_eq : uStar ω = uOf S := by simp [uStar, hω, S]
    rw [hu_eq, isScenarioOptimal_iff, mem_scenarioFeasibleSet_iff]
    refine ⟨⟨⟨huOf_U S, fun i ↦ ?_⟩, fun v _ ↦ by simp [C]⟩, ?_⟩
    · have hi_eq : ω i = pts (hω i).choose := (hω i).choose_spec.symm
      rw [hi_eq, hL_pts]
      refine Finset.sup'_le (hfam_ne _) _ fun S' hS' ↦ ?_
      have hj_not : (hω i).choose ∉ S' := (Finset.mem_filter.mp hS').2.2
      have hj_in : (hω i).choose ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hne : S' ≠ S := fun h ↦ hj_not (h ▸ hj_in)
      exact (hell_other hne).le
    · have hS_viol : ∀ j : Fin 60, j ∉ S → 0 < L (uOf S) (pts j) := by
        intro j hj
        rw [hL_pts]
        have hmem : S ∈ families j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard, hj⟩
        have hle : ell S (uOf S) ≤ fJ j (uOf S) := Finset.le_sup' (fun T ↦ ell T (uOf S)) hmem
        rw [hell_self] at hle
        exact lt_of_lt_of_le (by positivity : 0 < δ) hle
      have hmeas_viol : MeasurableSet {d ∈ D | 0 < L (uOf S) d} := by
        have hDf : D.Finite := Set.finite_range pts
        exact (hDf.subset (sep_subset D _)).measurableSet
      have hcard_compl : 48 ≤ (Finset.univ \ S).card := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 60)) S
        rw [Finset.inter_eq_right.mpr (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin] at this
        omega
      have hsum_ge : (48 : ℝ≥0∞) ≤
          ∑ j : Fin 60, ({d ∈ D | 0 < L (uOf S) d}).indicator 1 (pts j) := by
        calc
          (48 : ℝ≥0∞) ≤ ((Finset.univ \ S).card : ℝ≥0∞) := by exact_mod_cast hcard_compl
          _ = ∑ _j ∈ (Finset.univ \ S), (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ∑ j ∈ (Finset.univ \ S),
                ({d ∈ D | 0 < L (uOf S) d}).indicator 1 (pts j) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
              have hj_mem : pts j ∈ {d ∈ D | 0 < L (uOf S) d} := ⟨⟨j, rfl⟩, hS_viol j hjS⟩
              exact (Set.indicator_of_mem hj_mem 1).symm
          _ ≤ ∑ j : Fin 60, ({d ∈ D | 0 < L (uOf S) d}).indicator 1 (pts j) :=
              Finset.sum_le_sum_of_subset Finset.sdiff_subset
      have hP_ge : (1 / 60 : ℝ≥0∞) * 48 ≤ P {d ∈ D | 0 < L (uOf S) d} := by
        rw [hP_eval hmeas_viol]
        exact mul_le_mul_of_nonneg_left hsum_ge zero_le
      have hreal_ge : (4 / 5 : ℝ) ≤ violationProb P D L (uOf S) := by
        rw [violationProb_def, Measure.real]
        have htop : P {d ∈ D | 0 < L (uOf S) d} ≠ ⊤ := measure_ne_top P _
        have hto := ENNReal.toReal_mono htop hP_ge
        rw [ENNReal.toReal_mul, ENNReal.toReal_div] at hto
        norm_num at hto
        linarith
      linarith
  have hbad_zero : (Measure.pi fun _ : Fin 12 ↦ P).real
      {ω | violationProb P D L (uStar ω) < 3 / 4} < 1 - 3 / 4 := by
    let μN : Measure (Fin 12 → EuclideanSpace ℝ (Fin 2)) := Measure.pi fun _ ↦ P
    have hsub : {ω | violationProb P D L (uStar ω) < 3 / 4} ⊆ ⋃ i : Fin 12, {ω | ω i ∉ D} := by
      intro ω hω
      change violationProb P D L (uStar ω) < 3 / 4 at hω
      by_contra hmem
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hmem
      linarith [(hopt_viol ω hmem).2, hω]
    have hzero : μN {ω | violationProb P D L (uStar ω) < 3 / 4} = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq (measure_pi_compl_zero_of_compl_zero hPDc)) zero_le
    rw [Measure.real, hzero]
    norm_num
  exact ⟨U, D, C, L, P, 3 / 4, 3 / 4, 12, uStar, hP_prob, hPDc,
    isCompact_controlBox zero2 one2, convex_controlBox zero2 one2,
    ⟨zero2, (mem_controlBox_iff zero2 one2 zero2).mpr
      fun i ↦ by fin_cases i <;> simp [zero2, one2]⟩, hDesign,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hbound_lit, hbound_rep,
    hopt_viol, hbad_zero⟩

/-- **Discrepancy 3 for Theorem III.6 (conditional vs unconditional feasibility)**:
when `RCP^t_N` is infeasible on an event of probability `1 - 2^(-N)` and feasible on an event
`F_s` of positive probability `2^(-N) ≤ β`, both the unconditional probability
`P^N {∃ u, optimal ∧ V(u) < ε}` and the conditional probability `P^N(V(u) < ε | F_s)` equal
`0 < 1 - β` even when `N` exceeds `sampleComplexityBoundRepaired`. -/
theorem thm_num_sample_conditional_prob_counterexample :
    ∃ (U D : Set (EuclideanSpace ℝ (Fin 1))) (C : EuclideanSpace ℝ (Fin 1) → ℝ)
      (L : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 1))) (ε β : ℝ) (N : ℕ),
      IsProbabilityMeasure P ∧ P Dᶜ = 0 ∧ IsCompact U ∧ Convex ℝ U ∧ U.Nonempty ∧
        IsConvexControlDesign U D C L ∧ StrictConvexOn ℝ U C ∧
        ε ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
        sampleComplexityBoundLiteral ε β 1 ≤ (N : ℝ) ∧
        sampleComplexityBoundRepaired ε β 1 ≤ (N : ℝ) ∧
        (∃ ω : Fin N → EuclideanSpace ℝ (Fin 1),
          (∀ i, ω i ∈ D) ∧ (scenarioFeasibleSet U L ω).Nonempty) ∧
        0 < (Measure.pi fun _ : Fin N ↦ P).real
          {ω | (scenarioFeasibleSet U L ω).Nonempty} ∧
        (Measure.pi fun _ : Fin N ↦ P).real
          {ω | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} < 1 - β ∧
        (Measure.pi fun _ : Fin N ↦ P).real
          {ω | (scenarioFeasibleSet U L ω).Nonempty ∧
            ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} /
          (Measure.pi fun _ : Fin N ↦ P).real
            {ω | (scenarioFeasibleSet U L ω).Nonempty} < 1 - β := by
  let zero1 : EuclideanSpace ℝ (Fin 1) := 0
  let one1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let U : Set (EuclideanSpace ℝ (Fin 1)) := controlBox zero1 one1
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {zero1, one1}
  let C : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ ‖u‖ ^ 2
  let L : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ d ↦ if d 0 = 0 then 1 else -1
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac zero1 + (1 / 2 : ℝ≥0∞) • Measure.dirac one1
  have hne : zero1 ≠ one1 := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [zero1, one1] at this
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [dirac_pair_apply (1 / 2) (1 / 2) zero1 one1 MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    simpa using ENNReal.add_halves 1
  have hD_meas : MeasurableSet D := (MeasurableSet.singleton one1).insert zero1
  have hPDc : P Dᶜ = 0 := by
    rw [dirac_pair_apply (1 / 2) (1 / 2) zero1 one1 hD_meas.compl]
    have h0 : zero1 ∉ Dᶜ := fun h ↦ h (by simp [D])
    have h1 : one1 ∉ Dᶜ := fun h ↦ h (by simp [D])
    simp [h0, h1]
  have hC_strict : StrictConvexOn ℝ U C := strictConvexOn_sq_norm (convex_controlBox zero1 one1)
  have hDesign : IsConvexControlDesign U D C L := by
    rw [isConvexControlDesign_iff]
    refine ⟨convex_controlBox zero1 one1, isClosed_controlBox zero1 one1, hC_strict.convexOn,
      fun d _ ↦ ⟨continuous_const.continuousOn, convexOn_const _ (convex_controlBox zero1 one1)⟩⟩
  have hbound_lit : sampleComplexityBoundLiteral (1 / 4) (1 / 2) 1 ≤ (40 : ℕ) := by
    have hlog : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 2 : ℝ) by norm_num)]
    rw [sampleComplexityBoundLiteral_apply]
    push_cast
    linarith
  have hbound_rep : sampleComplexityBoundRepaired (1 / 4) (1 / 2) 1 ≤ (40 : ℕ) := by
    have hlog1 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 2 : ℝ) by norm_num)]
    have hlog2 : Real.log (2 / (1 / 4 : ℝ)) ≤ 3 := by
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        have := Real.log_pow (2 : ℝ) 3
        norm_num at this
        exact this
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      linarith
    rw [sampleComplexityBoundRepaired_apply]
    push_cast
    linarith
  have hV_ge : ∀ u : EuclideanSpace ℝ (Fin 1), violationProb P D L u = 1 / 2 := fun u ↦ by
    have hs : {d ∈ D | 0 < L u d} = {zero1} := by
      ext d
      simp only [mem_ofPred_eq, mem_singleton_iff, D, L]
      constructor
      · rintro ⟨rfl | rfl, hpos⟩
        · rfl
        · simp [one1] at hpos
          norm_num at hpos
      · rintro rfl
        exact ⟨Or.inl rfl, by simp [zero1]⟩
    rw [violationProb_def, hs, Measure.real,
      dirac_pair_apply (1 / 2) (1 / 2) zero1 one1 (measurableSet_singleton zero1),
      Set.indicator_of_mem rfl, Set.indicator_of_notMem hne.symm]
    simp
  have hfeas_one : (fun _ : Fin 40 ↦ one1) ∈ {ω | (scenarioFeasibleSet U L ω).Nonempty} := by
    refine ⟨zero1, (mem_scenarioFeasibleSet_iff U L _ zero1).mpr ⟨?_, fun _ ↦ by simp [L, one1]⟩⟩
    exact (mem_controlBox_iff zero1 one1 zero1).mpr fun i ↦ by fin_cases i; simp [zero1, one1]
  have hmeas_feas :
      (Set.univ.pi fun _ : Fin 40 ↦ ({one1} : Set (EuclideanSpace ℝ (Fin 1)))) ⊆
        {ω | (scenarioFeasibleSet U L ω).Nonempty} := by
    intro ω hω
    have heq : ω = fun _ ↦ one1 := funext fun i ↦ hω i (mem_univ i)
    rw [heq]
    exact hfeas_one
  have hpos_feas : 0 < (Measure.pi fun _ : Fin 40 ↦ P).real
      {ω | (scenarioFeasibleSet U L ω).Nonempty} := by
    have hpi_eq : (Measure.pi fun _ : Fin 40 ↦ P)
        (Set.univ.pi fun _ : Fin 40 ↦ ({one1} : Set (EuclideanSpace ℝ (Fin 1)))) =
        (1 / 2 : ℝ≥0∞) ^ 40 := by
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        dirac_pair_apply (1 / 2) (1 / 2) zero1 one1 (measurableSet_singleton one1),
        Set.indicator_of_notMem hne, Set.indicator_of_mem rfl]
      simp
    have hmono : (1 / 2 : ℝ≥0∞) ^ 40 ≤
        (Measure.pi fun _ : Fin 40 ↦ P) {ω | (scenarioFeasibleSet U L ω).Nonempty} :=
      hpi_eq ▸ measure_mono hmeas_feas
    have hfin : (Measure.pi fun _ : Fin 40 ↦ P) {ω | (scenarioFeasibleSet U L ω).Nonempty} ≠ ⊤ :=
      measure_ne_top _ _
    have hreal : (1 / 2 : ℝ) ^ 40 ≤
        (Measure.pi fun _ : Fin 40 ↦ P).real {ω | (scenarioFeasibleSet U L ω).Nonempty} := by
      have := ENNReal.toReal_mono hfin hmono
      simpa [Measure.real] using this
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ 40 by positivity]
  have hempty : {ω : Fin 40 → EuclideanSpace ℝ (Fin 1) |
      ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < 1 / 4} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro u _
    rw [hV_ge u]
    norm_num
  have hempty2 : {ω : Fin 40 → EuclideanSpace ℝ (Fin 1) |
      (scenarioFeasibleSet U L ω).Nonempty ∧
        ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < 1 / 4} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ u _
    rw [hV_ge u]
    norm_num
  refine ⟨U, D, C, L, P, 1 / 4, 1 / 2, 40, hP_prob, hPDc,
    isCompact_controlBox zero1 one1, convex_controlBox zero1 one1,
    ⟨zero1, (mem_controlBox_iff zero1 one1 zero1).mpr fun i ↦ by fin_cases i; simp [zero1, one1]⟩,
    hDesign, hC_strict, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hbound_lit,
    hbound_rep, ⟨fun _ ↦ one1, fun _ ↦ Or.inr rfl, hfeas_one⟩, hpos_feas, ?_, ?_⟩
  · rw [hempty, measureReal_empty]
    norm_num
  · rw [hempty2, measureReal_empty, zero_div]
    norm_num

/-- **Discrepancy 4 for Theorem III.6 (Definition II.8 optimality vs
feasibility)**: even when `N = 200` satisfies the repaired Calafiore–Campi bound for `ε = 1/10`,
`β = 1/2`, `m = 1`, `C(u) = ‖u‖^2` is continuous and strictly convex on `U`, and `RCP^t_N`
admits a unique optimal solution for every `ω ∈ D^N`, `u_t^*` fails with probability `> 1 - β` to
minimize `C` over the `CCP^t(ε)` feasible set (`IsEpsSafe`). -/
theorem thm_num_sample_eps_safe_counterexample :
    ∃ (U D : Set (EuclideanSpace ℝ (Fin 1))) (C : EuclideanSpace ℝ (Fin 1) → ℝ)
      (L : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 1))) (ε β : ℝ) (N : ℕ),
      IsProbabilityMeasure P ∧ P Dᶜ = 0 ∧ IsCompact U ∧ Convex ℝ U ∧ U.Nonempty ∧
        IsConvexControlDesign U D C L ∧ ContinuousOn C U ∧ StrictConvexOn ℝ U C ∧
        ε ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
        sampleComplexityBoundLiteral ε β 1 ≤ (N : ℝ) ∧
        sampleComplexityBoundRepaired ε β 1 ≤ (N : ℝ) ∧
        (∀ ω : Fin N → EuclideanSpace ℝ (Fin 1), (∀ i, ω i ∈ D) →
          ∃! u, IsScenarioOptimal U C L ω u) ∧
        IsEpsSafe P D U C L ε ∧
        (Measure.pi fun _ : Fin N ↦ P).real
          {ω | ∃ u, IsScenarioOptimal U C L ω u ∧
            IsOptimalSolution C {v | IsCCPFeasible P D L ε U v} u} < 1 - β := by
  let zero1 : EuclideanSpace ℝ (Fin 1) := 0
  let one1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let U : Set (EuclideanSpace ℝ (Fin 1)) := controlBox zero1 one1
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {zero1, one1}
  let C : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ ‖u‖ ^ 2
  let L : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u d ↦ if d 0 = 0 then -u 0 else 1 / 2 - u 0
  let p₀ : ℝ≥0∞ := ENNReal.ofReal (99 / 100)
  let p₁ : ℝ≥0∞ := ENNReal.ofReal (1 / 100)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    p₀ • Measure.dirac zero1 + p₁ • Measure.dirac one1
  have hne : zero1 ≠ one1 := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [zero1, one1] at this
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [dirac_pair_apply p₀ p₁ zero1 one1 MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hD_meas : MeasurableSet D := (MeasurableSet.singleton one1).insert zero1
  have hPDc : P Dᶜ = 0 := by
    rw [dirac_pair_apply p₀ p₁ zero1 one1 hD_meas.compl]
    have h0 : zero1 ∉ Dᶜ := fun h ↦ h (by simp [D])
    have h1 : one1 ∉ Dᶜ := fun h ↦ h (by simp [D])
    simp [h0, h1]
  have hC_strict : StrictConvexOn ℝ U C := strictConvexOn_sq_norm (convex_controlBox zero1 one1)
  have hC_cont : ContinuousOn C U := (continuous_norm.pow 2).continuousOn
  have hDesign : IsConvexControlDesign U D C L := by
    rw [isConvexControlDesign_iff]
    refine ⟨convex_controlBox zero1 one1, isClosed_controlBox zero1 one1,
      hC_strict.convexOn, fun d _ ↦ ⟨?_, ?_⟩⟩
    · by_cases hd : d 0 = 0
      · simp only [L, hd, ↓reduceIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.neg.continuousOn
      · simp only [L, hd, ↓reduceIte]
        exact (continuous_const.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous).continuousOn
    · refine ⟨convex_controlBox zero1 one1, fun u₁ _ u₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
      by_cases hd : d 0 = 0
      · simp only [L, hd, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · simp only [L, hd, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc
          1 / 2 - (a * u₁ 0 + b * u₂ 0) = (a + b) * (1 / 2) - (a * u₁ 0 + b * u₂ 0) := by
              rw [hab, one_mul]
          _ = a * (1 / 2 - u₁ 0) + b * (1 / 2 - u₂ 0) := by ring
  have hfeas_uniq : ∀ ω : Fin 200 → EuclideanSpace ℝ (Fin 1), (∀ i, ω i ∈ D) →
      ∃! u, IsScenarioOptimal U C L ω u := by
    intro ω hω
    have hcomp : IsCompact (scenarioFeasibleSet U L ω) :=
      isCompact_scenarioFeasibleSet (isCompact_controlBox zero1 one1)
        (fun i ↦ ((isConvexControlDesign_iff U D C L).mp hDesign).2.2.2 (ω i) (hω i) |>.1)
    have hconv : Convex ℝ (scenarioFeasibleSet U L ω) :=
      convex_scenarioFeasibleSet_of_design hDesign hω
    have hne_feas : (scenarioFeasibleSet U L ω).Nonempty := by
      refine ⟨one1, (mem_scenarioFeasibleSet_iff U L ω one1).mpr
        ⟨(mem_controlBox_iff zero1 one1 one1).mpr
          fun j ↦ by fin_cases j; simp [zero1, one1], fun i ↦ ?_⟩⟩
      rcases hω i with h | h
      · simp [L, one1, zero1, h]
      · rw [mem_singleton_iff] at h
        simp [L, one1, h]
        norm_num
    have hC_cont_feas : ContinuousOn C (scenarioFeasibleSet U L ω) :=
      (continuous_norm.pow 2).continuousOn
    have hsubU : scenarioFeasibleSet U L ω ⊆ U := by
      rw [scenarioFeasibleSet_eq_sampledFeasSet]
      exact VariationalAnalysis.sampledFeasSet_subset
    simpa [isScenarioOptimal_def, isOptimalSolution_def]
      using VariationalAnalysis.existsUnique_isMinOn_strictConvexOn hcomp hconv hne_feas
        hC_cont_feas (hC_strict.subset hsubU hconv)
  have hbound_lit : sampleComplexityBoundLiteral (1 / 10) (1 / 2) 1 ≤ (200 : ℕ) := by
    have hlog : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 2 : ℝ) by norm_num)]
    rw [sampleComplexityBoundLiteral_apply]
    push_cast
    linarith
  have hbound_rep : sampleComplexityBoundRepaired (1 / 10) (1 / 2) 1 ≤ (200 : ℕ) := by
    have hlog1 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 2 : ℝ) by norm_num)]
    have hlog2 : Real.log (2 / (1 / 10 : ℝ)) ≤ 5 := by
      have h20 : Real.log (2 / (1 / 10 : ℝ)) = Real.log 4 + Real.log 5 := by
        rw [show (2 / (1 / 10 : ℝ)) = 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have h4_eq : Real.log 4 = 2 * Real.log 2 := by
        have := Real.log_pow (2 : ℝ) 2
        norm_num at this
        exact this
      have hlog5_le : Real.log 5 = Real.log (5 / 2) + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have h52 : Real.log (5 / 2) ≤ 3 / 2 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)]
      linarith
    rw [sampleComplexityBoundRepaired_apply]
    push_cast
    linarith
  have h0_ccp : IsCCPFeasible P D L (1 / 10) U zero1 := by
    rw [isCCPFeasible_iff]
    refine ⟨(mem_controlBox_iff zero1 one1 zero1).mpr
      fun i ↦ by fin_cases i; simp [zero1, one1], ?_⟩
    have hs : {d ∈ D | L zero1 d ≤ 0} = {zero1} := by
      ext d
      simp only [mem_ofPred_eq, mem_singleton_iff, D, L, zero1]
      constructor
      · rintro ⟨rfl | rfl, hle⟩
        · rfl
        · simp [one1] at hle; norm_num at hle
      · rintro rfl
        exact ⟨Or.inl rfl, by simp⟩
    rw [satisfiedProb_def, hs, Measure.real,
      dirac_pair_apply p₀ p₁ zero1 one1 (measurableSet_singleton zero1),
      Set.indicator_of_mem rfl, Set.indicator_of_notMem hne.symm]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero, p₀]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hEpsSafe : IsEpsSafe P D U C L (1 / 10) := by
    rw [isEpsSafe_iff]
    intro _ _
    refine ⟨zero1, ?_⟩
    rw [isOptimalSolution_iff]
    refine ⟨h0_ccp, fun v _ ↦ ?_⟩
    have hC0 : C zero1 = 0 := by simp [C, zero1]
    rw [hC0]
    exact sq_nonneg ‖v‖
  have hsub : {ω : Fin 200 → EuclideanSpace ℝ (Fin 1) |
      ∃ u, IsScenarioOptimal U C L ω u ∧
        IsOptimalSolution C {v | IsCCPFeasible P D L (1 / 10) U v} u} ⊆
      Set.univ.pi fun _ ↦ ({one1} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ := by
    intro ω ⟨u, hu_scn, hu_ccp⟩
    rw [isScenarioOptimal_iff, mem_scenarioFeasibleSet_iff] at hu_scn
    rw [isOptimalSolution_iff] at hu_ccp
    intro i _ hi
    rw [mem_singleton_iff] at hi
    have hle : L u one1 ≤ 0 := hi ▸ hu_scn.1.2 i
    have hL1 : L u one1 = 1 / 2 - u 0 := by simp [L, one1]
    have hmin_ccp : C u ≤ C zero1 := hu_ccp.2 h0_ccp
    have hCu : C u = (u 0) ^ 2 := by
      simp [C, EuclideanSpace.norm_sq_eq]
    have hC0 : C zero1 = 0 := by simp [C, zero1]
    have hu0 : u 0 = 0 := by nlinarith
    linarith
  have hpi_compl : (Measure.pi fun _ : Fin 200 ↦ P)
      (Set.univ.pi fun _ ↦ ({one1} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ) = p₀ ^ 200 := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hP_c : P ({one1} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ = p₀ := by
      rw [dirac_pair_apply p₀ p₁ zero1 one1 (measurableSet_singleton one1).compl,
        Set.indicator_of_mem (by simp [hne]), Set.indicator_of_notMem (by simp)]
      simp
    rw [hP_c]
  have hpow_lt : ((99 / 100 : ℝ)) ^ 200 < 1 - 1 / 2 := by
    have hbern : 1 + (200 : ℝ) * (1 / 99 : ℝ) ≤ (1 + 1 / 99 : ℝ) ^ 200 :=
      one_add_mul_le_pow (by norm_num) 200
    have hmul : (99 / 100 : ℝ) ^ 200 * (1 + 1 / 99 : ℝ) ^ 200 = 1 := by
      rw [← mul_pow]
      norm_num
    have hpos : (0 : ℝ) < (1 + 1 / 99 : ℝ) ^ 200 := by positivity
    nlinarith
  have hreal_lt : (Measure.pi fun _ : Fin 200 ↦ P).real
      {ω | ∃ u, IsScenarioOptimal U C L ω u ∧
        IsOptimalSolution C {v | IsCCPFeasible P D L (1 / 10) U v} u} < 1 - 1 / 2 := by
    have hle : (Measure.pi fun _ : Fin 200 ↦ P)
        {ω | ∃ u, IsScenarioOptimal U C L ω u ∧
          IsOptimalSolution C {v | IsCCPFeasible P D L (1 / 10) U v} u} ≤ p₀ ^ 200 :=
      hpi_compl ▸ measure_mono hsub
    have hfin : p₀ ^ 200 ≠ ⊤ := ENNReal.pow_ne_top (by simp [p₀])
    have hreal := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at hreal
    exact hreal.trans_lt hpow_lt
  exact ⟨U, D, C, L, P, 1 / 10, 1 / 2, 200, hP_prob, hPDc,
    isCompact_controlBox zero1 one1, convex_controlBox zero1 one1,
    ⟨zero1, (mem_controlBox_iff zero1 one1 zero1).mpr fun i ↦ by fin_cases i; simp [zero1, one1]⟩,
    hDesign, hC_cont, hC_strict, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hbound_lit, hbound_rep, hfeas_uniq, hEpsSafe, hreal_lt⟩

end Papers.arxiv_2309_10251
