module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Alexeenko, Vasileios Charisopoulos,
   "Reducing Aggregate Electric Vehicle Battery Capacity through Sharing", arXiv:2304.10461
   (v2), https://arxiv.org/abs/2304.10461. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10461.ScenarioApprox
public import Papers.arxiv_2304_10461.Algorithms
import PaperLib.Optimization.ChanceConstrained.ConvexScenarioMeasurability

/-!
# Pushforward Bridge, Conservatism Reduction Wiring, and Scenario Witnesses

- **Pushforward bridge**: `demandVec`, `demandLaw`, feasibility/violation equivalences between
  `(Ω, P, ξ)` and `(Fin N → ℝ, demandLaw P ξ, id)`, and lifted Calafiore–Campi guarantees.
- **Conservatism-reduction wiring**: `binarySearchScenarioReg`, `conservatismReductionScenarioReg`,
  `binarySearchScenarioOn`, `conservatismReductionScenarioOn`, and prefix-optimality theorems.
- **Witnesses**: `exists_nonDegenerate_scenario_innerApprox_unreg_witness`,
  `exists_nonDegenerate_scenario_innerApprox_witness`,
  `exists_nonDegenerate_conservatismReduction_witness`.

## Source & notes
- `results.tex:71-172` (`arXiv:2304.10461v2`).
- Formalization notes: see `Papers/arxiv_2304_10461/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2304_10461

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

public section

/-! ### Pushforward bridge from arbitrary `(Ω, P, ξ)` to `Fin N → ℝ` -/

/-- Random demand vector `ω ↦ (i ↦ ξ i ω)` mapping `Ω` into `Fin N → ℝ`. -/
@[expose] def demandVec {Ω : Type*} {N : ℕ} (ξ : Fin N → Ω → ℝ) : Ω → (Fin N → ℝ) :=
  fun ω i ↦ ξ i ω
theorem demandVec_def {Ω : Type*} {N : ℕ} (ξ : Fin N → Ω → ℝ) : demandVec ξ = fun ω i ↦ ξ i ω := rfl
@[simp] theorem demandVec_apply {Ω : Type*} {N : ℕ} (ξ : Fin N → Ω → ℝ) (ω : Ω) (i : Fin N) :
    demandVec ξ ω i = ξ i ω := rfl

/-- Pushforward demand distribution `P.map (demandVec ξ)` on `Fin N → ℝ`. -/
@[expose] noncomputable def demandLaw {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (ξ : Fin N → Ω → ℝ) : Measure (Fin N → ℝ) := P.map (demandVec ξ)
theorem demandLaw_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) (ξ : Fin N → Ω → ℝ) :
    demandLaw P ξ = P.map (demandVec ξ) := rfl
theorem measurable_demandVec {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {ξ : Fin N → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) : Measurable (demandVec ξ) := Measurable.of_eval hξ

theorem isProbabilityMeasure_demandLaw {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) : IsProbabilityMeasure (demandLaw P ξ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_demandVec hξ).aemeasurable).mpr inferInstance

theorem measurable_demandSampleMap {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) :
    Measurable (fun ωs : Fin M → Ω ↦ fun j : Fin M ↦ demandVec ξ (ωs j)) :=
  Measurable.of_eval fun j ↦ (measurable_demandVec hξ).comp (measurable_pi_apply j)

theorem pi_map_demandVec {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) :
    (Measure.pi fun _ : Fin M ↦ P).map (fun ωs j ↦ demandVec ξ (ωs j)) =
      Measure.pi fun _ : Fin M ↦ demandLaw P ξ := by
  have : IsProbabilityMeasure (P.map (demandVec ξ)) := isProbabilityMeasure_demandLaw P hξ
  exact Measure.pi_map_pi fun _ ↦ (measurable_demandVec hξ).aemeasurable

private lemma measurable_totalShortfall_right {N : ℕ} (x : Fin N → ℝ) :
    Measurable (fun ω : Fin N → ℝ ↦ totalShortfall x ω) := by
  rw [show (fun ω : Fin N → ℝ ↦ totalShortfall x ω) = fun ω ↦ ∑ i, max (ω i - x i) 0 by
    ext ω; simp [totalShortfall_def, shortfall_def]]
  fun_prop

theorem isFeasibleInnerApprox_demandLaw_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) (α : ℝ)
    (x : Fin N → ℝ) (s : ℝ) :
    IsFeasibleInnerApprox (demandLaw P ξ) (fun i ω ↦ ω i) α x s ↔
      IsFeasibleInnerApprox P ξ α x s := by
  have hS : MeasurableSet {ω : Fin N → ℝ | totalShortfall x ω ≤ s} :=
    measurableSet_le (measurable_totalShortfall_right x) measurable_const
  rw [isFeasibleInnerApprox_iff, isFeasibleInnerApprox_iff, demandLaw_def]
  change ENNReal.ofReal α ≤ (P.map (demandVec ξ)) {ω | totalShortfall x ω ≤ s} ↔ _
  rw [Measure.map_apply (measurable_demandVec hξ) hS]; rfl

theorem isFeasibleShared_demandLaw_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) (α : Fin N → ℝ)
    {f : AllocationRule (Fin N)} (hf_meas : ∀ x s, Measurable fun ξ' : Fin N → ℝ ↦ f x ξ' s)
    (x : Fin N → ℝ) (s : ℝ) :
    IsFeasibleShared (demandLaw P ξ) (fun i ω ↦ ω i) α f x s ↔ IsFeasibleShared P ξ α f x s := by
  have hEi : ∀ i : Fin N, MeasurableSet {ω : Fin N → ℝ | ω i ≤ x i + f x ω s i} := fun i ↦
    measurableSet_le (measurable_pi_apply i)
      (measurable_const.add ((measurable_pi_apply i).comp (hf_meas x s)))
  simp only [isFeasibleShared_iff, demandLaw_def]
  refine forall_congr' fun i ↦ ?_
  change ENNReal.ofReal (α i) ≤ (P.map (demandVec ξ)) {ω | ω i ≤ x i + f x ω s i} ↔ _
  rw [Measure.map_apply (measurable_demandVec hξ) (hEi i)]; rfl

theorem isFeasibleScenario_demandVec_iff {Ω κ : Type*} {N : ℕ} (ξ : Fin N → Ω → ℝ)
    (ωs : κ → Ω) (x : Fin N → ℝ) (s : ℝ) :
    IsFeasibleScenario (fun j ↦ demandVec ξ (ωs j)) x s ↔
      IsFeasibleScenario (fun j i ↦ ξ i (ωs j)) x s := by rfl

private lemma measurableSet_isFeasibleScenario {N M : ℕ} (x : Fin N → ℝ) (s : ℝ) :
    MeasurableSet {D : Fin M → Fin N → ℝ | IsFeasibleScenario D x s} := by
  rw [show {D : Fin M → Fin N → ℝ | IsFeasibleScenario D x s} =
      ⋂ j : Fin M, {D : Fin M → Fin N → ℝ | totalShortfall x (D j) ≤ s} by
    ext D; simp [isFeasibleScenario_iff]]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le
    ((measurable_totalShortfall_right x).comp (measurable_pi_apply j)) measurable_const

theorem ae_isFeasibleScenario_demandLaw_iff {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    (x : Fin N → ℝ) (s : ℝ) :
    (∀ᵐ D ∂(Measure.pi fun _ : Fin M ↦ demandLaw P ξ), IsFeasibleScenario D x s) ↔
      (∀ᵐ ωs ∂(Measure.pi fun _ : Fin M ↦ P), IsFeasibleScenario (fun j i ↦ ξ i (ωs j)) x s) := by
  rw [ae_iff, ae_iff, ← pi_map_demandVec P hξ,
    show {D : Fin M → Fin N → ℝ | ¬ IsFeasibleScenario D x s} =
      {D : Fin M → Fin N → ℝ | IsFeasibleScenario D x s}ᶜ from rfl,
    Measure.map_apply (measurable_demandSampleMap hξ)
      (measurableSet_isFeasibleScenario (M := M) x s).compl]; rfl

theorem prob_isFeasibleScenario_demandLaw_eq {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    (x : Fin N → ℝ) (s : ℝ) :
    (Measure.pi fun _ : Fin M ↦ demandLaw P ξ).real {D | IsFeasibleScenario D x s} =
      (Measure.pi fun _ : Fin M ↦ P).real {ωs | IsFeasibleScenario (fun j i ↦ ξ i (ωs j)) x s} := by
  rw [← pi_map_demandVec P hξ, MeasureTheory.map_measureReal_apply
    (measurable_demandSampleMap hξ) (measurableSet_isFeasibleScenario (M := M) x s)]; rfl

theorem violationProb_demandLaw_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) (p : (Fin N → ℝ) × ℝ) :
    ChanceConstrained.violationProb (demandLaw P ξ) (innerConstraintFun N) p =
      ChanceConstrained.violationProb P (fun q ω ↦ innerConstraintFun N q (demandVec ξ ω)) p := by
  have hm := ChanceConstrained.measurableSet_violationEvent (innerConstraintFun N) p
    (measurable_innerConstraintFun N p)
  rw [ChanceConstrained.violationProb_def, ChanceConstrained.violationProb_def, demandLaw_def,
    MeasureTheory.map_measureReal_apply (measurable_demandVec hξ) hm]; rfl

theorem violationProb_demandVec_le_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (p : (Fin N → ℝ) × ℝ) :
    ChanceConstrained.violationProb P (fun q ω ↦ innerConstraintFun N q (demandVec ξ ω)) p ≤ 1 - α ↔
      IsFeasibleInnerApprox P ξ α p.1 p.2 := by
  have : IsProbabilityMeasure (demandLaw P ξ) := isProbabilityMeasure_demandLaw P hξ
  rw [← violationProb_demandLaw_eq P hξ p,
    violationProb_innerConstraintFun_le_iff (demandLaw P ξ) hα p,
      isFeasibleInnerApprox_demandLaw_iff P hξ]

private lemma lift_pi_innerApprox_feasible {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    {Xset : Set ((Fin N → ℝ) × ℝ)} (hX_conv : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {J : (Fin N → ℝ) × ℝ → ℝ} (hJ_conv : ConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset)
    {α δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbase : 1 - δ ≤ (Measure.pi fun _ : Fin M ↦ demandLaw P ξ).real
      {D | IsFeasibleInnerApprox (demandLaw P ξ) (fun i ω ↦ ω i) α
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).1
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).2}) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ P).real
      {ωs : Fin M → Ω | IsFeasibleInnerApprox P ξ α
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N)
          (fun j i ↦ ξ i (ωs j)) Finset.univ).1
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N)
          (fun j i ↦ ξ i (ωs j)) Finset.univ).2} := by
  let _ : MeasurableSpace ((Fin N → ℝ) × ℝ) := borel ((Fin N → ℝ) × ℝ)
  have : BorelSpace ((Fin N → ℝ) × ℝ) := ⟨rfl⟩
  have : IsProbabilityMeasure (demandLaw P ξ) := isProbabilityMeasure_demandLaw P hξ
  have hg_conv : ∀ d : Fin N → ℝ,
      ConvexOn ℝ Xset (fun p : (Fin N → ℝ) × ℝ ↦ innerConstraintFun N p d) := fun d ↦ by
    simpa only [← innerConstraintFun_apply] using
      (convexOn_innerConstraint d).subset (Set.subset_univ _) hX_conv
  have hg_cont : ∀ d : Fin N → ℝ,
      ContinuousOn (fun p : (Fin N → ℝ) × ℝ ↦ innerConstraintFun N p d) Xset :=
    fun d ↦ (continuous_innerConstraintFun N d).continuousOn
  have hg_meas : ∀ p ∈ Xset, Measurable (innerConstraintFun N p) :=
    fun p _ ↦ measurable_innerConstraintFun N p
  have hv_meas := ChanceConstrained.measurable_violationProb_scenarioSolution Xset J
    (innerConstraintFun N) (demandLaw P ξ)
    (by rw [show Function.uncurry (innerConstraintFun N) =
          Function.uncurry (ChanceConstrained.gRestr Set.univ (innerConstraintFun N)) by
        ext ⟨p, d⟩; exact (ChanceConstrained.gRestr_eq_of_mem (Set.mem_univ p) d).symm]
        exact ChanceConstrained.measurable_uncurry_on_closed isClosed_univ
          (fun d ↦ (continuous_innerConstraintFun N d).continuousOn)
          (fun p _ ↦ measurable_innerConstraintFun N p))
    Finset.univ (ChanceConstrained.measurable_scenarioSolution_of_convex hX_conv hX_closed hJ_conv
      hJ_cont hg_conv hg_cont hg_meas Finset.univ (m := M))
  have hS_set :
      {D : Fin M → Fin N → ℝ | IsFeasibleInnerApprox (demandLaw P ξ) (fun i ω ↦ ω i) α
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).1
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).2} =
      {D : Fin M → Fin N → ℝ | 1 - α < ChanceConstrained.violationProb (demandLaw P ξ)
        (innerConstraintFun N)
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ)}ᶜ := by
    ext D; simp [violationProb_innerConstraintFun_le_iff (demandLaw P ξ) ⟨hα0, hα1⟩]
  have hS_meas : MeasurableSet
      {D : Fin M → Fin N → ℝ | IsFeasibleInnerApprox (demandLaw P ξ) (fun i ω ↦ ω i) α
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).1
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).2} := by
    rw [hS_set]
    exact (measurableSet_lt measurable_const hv_meas).compl
  have hpre_eq : (fun ωs : Fin M → Ω ↦ fun j ↦ demandVec ξ (ωs j)) ⁻¹'
      {D : Fin M → Fin N → ℝ | IsFeasibleInnerApprox (demandLaw P ξ) (fun i ω ↦ ω i) α
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).1
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).2} =
      {ωs : Fin M → Ω | IsFeasibleInnerApprox P ξ α
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N)
          (fun j i ↦ ξ i (ωs j)) Finset.univ).1
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N)
          (fun j i ↦ ξ i (ωs j)) Finset.univ).2} := by
    ext ωs; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      isFeasibleInnerApprox_demandLaw_iff P hξ]; rfl
  rw [← hpre_eq,
    ← MeasureTheory.map_measureReal_apply (measurable_demandSampleMap hξ) hS_meas,
    pi_map_demandVec P hξ]; exact hbase

/-- Lifted Calafiore–Campi guarantee for `scenarioInnerRegSolution` on `(Ω, P, ξ)`. -/
theorem scenario_innerApprox_reg_sample_complexity_on_space {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) {η α δ : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hM : (6 / (1 - α)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ P).real
      {ωs : Fin M → Ω | IsFeasibleInnerApprox P ξ α
        (scenarioInnerRegSolution N M η fun j i ↦ ξ i (ωs j)).1
        (scenarioInnerRegSolution N M η fun j i ↦ ξ i (ωs j)).2} := by
  have : IsProbabilityMeasure (demandLaw P ξ) := isProbabilityMeasure_demandLaw P hξ
  have h := scenario_innerApprox_reg_sample_complexity (demandLaw P ξ) hN hη hα0 hα1 hδ0 hδ1 hM
  simp_rw [scenarioInnerRegSolution_def] at h ⊢
  exact lift_pi_innerApprox_feasible convex_univ isClosed_univ P hξ
    (strictConvexOn_regularizedInnerObj hη).convexOn
    (continuous_regularizedInnerObj N η).continuousOn hα0.le hα1.le h

theorem scenario_shared_reg_sample_complexity_on_space {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) {f : AllocationRule (Fin N)} (hf : IsShortfallMinimizing f)
    {α : Fin N → ℝ} {η α₀ δ : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    (hα : ∀ i, α i ≤ α₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hM : (6 / (1 - α₀)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ P).real
      {ωs : Fin M → Ω | IsFeasibleShared P ξ α f
        (scenarioInnerRegSolution N M η fun j i ↦ ξ i (ωs j)).1
        (scenarioInnerRegSolution N M η fun j i ↦ ξ i (ωs j)).2} :=
  (scenario_innerApprox_reg_sample_complexity_on_space P hξ hN hη hα0 hα1 hδ0 hδ1 hM).trans
    (measureReal_mono (fun _ h ↦ inner_approx_feasible hf h hα) (measure_ne_top _ _))

/-- Lifted Calafiore–Campi guarantee for `scenarioInnerSolutionOn` over `Xset` on `(Ω, P, ξ)`. -/
theorem scenario_innerApprox_sample_complexity_on_space {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} {Xset : Set ((Fin N → ℝ) × ℝ)} (hX_conv : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) {α δ : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (huniq : ∀ m ≥ N + 1, ∀ᵐ ωs ∂(Measure.pi fun _ : Fin m ↦ P),
      ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer Xset (innerCapacityObj N)
        (innerConstraintFun N) (fun j i ↦ ξ i (ωs j)) Finset.univ p)
    (hM : (6 / (1 - α)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ P).real
      {ωs : Fin M → Ω | IsFeasibleInnerApprox P ξ α
        (scenarioInnerSolutionOn N M Xset fun j i ↦ ξ i (ωs j)).1
        (scenarioInnerSolutionOn N M Xset fun j i ↦ ξ i (ωs j)).2} := by
  have : IsProbabilityMeasure (demandLaw P ξ) := isProbabilityMeasure_demandLaw P hξ
  have hg_conv : ∀ d : Fin N → ℝ,
      ConvexOn ℝ Xset (fun p : (Fin N → ℝ) × ℝ ↦ innerConstraintFun N p d) := fun d ↦ by
    simpa only [← innerConstraintFun_apply] using
      (convexOn_innerConstraint d).subset (Set.subset_univ _) hX_conv
  have hg_cont : ∀ d : Fin N → ℝ,
      ContinuousOn (fun p : (Fin N → ℝ) × ℝ ↦ innerConstraintFun N p d) Xset :=
    fun d ↦ (continuous_innerConstraintFun N d).continuousOn
  have hg_meas : ∀ p ∈ Xset, Measurable (innerConstraintFun N p) :=
    fun p _ ↦ measurable_innerConstraintFun N p
  have huniq_hat : ∀ m ≥ N + 1, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ demandLaw P ξ),
      ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p := fun m hm ↦ by
    have hU : MeasurableSet {D : Fin m → Fin N →
      ℝ | ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p} := by
      simpa using ChanceConstrained.measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed
        hX_conv hX_closed ((convexOn_innerCapacityObj N).subset (Set.subset_univ _) hX_conv)
        (continuous_innerCapacityObj N).continuousOn hg_conv hg_cont hg_meas
        isClosed_univ Finset.univ
    have hpre_uniq : (fun ωs : Fin m → Ω ↦ fun j ↦ demandVec ξ (ωs j)) ⁻¹'
        {D : Fin m → Fin N → ℝ | ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
          Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p}ᶜ =
        {ωs : Fin m → Ω | ¬ ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
          Xset (innerCapacityObj N) (innerConstraintFun N)
          (fun j i ↦ ξ i (ωs j)) Finset.univ p} := rfl
    rw [ae_iff, ← pi_map_demandVec P hξ,
      show {D : Fin m → Fin N → ℝ | ¬ ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p} =
      {D : Fin m → Fin N → ℝ | ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p}ᶜ from rfl,
      Measure.map_apply (measurable_demandSampleMap hξ) hU.compl, hpre_uniq]
    exact ae_iff.mp (huniq m hm)
  have h := scenario_innerApprox_sample_complexity_on hX_conv hX_closed (demandLaw P ξ)
    hN hα0 hα1 hδ0 hδ1 huniq_hat hM
  simp_rw [scenarioInnerSolutionOn_def] at h ⊢
  exact lift_pi_innerApprox_feasible hX_conv hX_closed P hξ
    ((convexOn_innerCapacityObj N).subset (Set.subset_univ _) hX_conv)
    (continuous_innerCapacityObj N).continuousOn hα0.le hα1.le h

theorem scenario_shared_sample_complexity_on_space {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} {Xset : Set ((Fin N → ℝ) × ℝ)} (hX_conv : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : Fin N → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {f : AllocationRule (Fin N)} (hf : IsShortfallMinimizing f)
    {α : Fin N → ℝ} {α₀ δ : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    (hα : ∀ i, α i ≤ α₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (huniq : ∀ m ≥ N + 1, ∀ᵐ ωs ∂(Measure.pi fun _ : Fin m ↦ P),
      ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer Xset (innerCapacityObj N)
        (innerConstraintFun N) (fun j i ↦ ξ i (ωs j)) Finset.univ p)
    (hM : (6 / (1 - α₀)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ P).real
      {ωs : Fin M → Ω | IsFeasibleShared P ξ α f
        (scenarioInnerSolutionOn N M Xset fun j i ↦ ξ i (ωs j)).1
        (scenarioInnerSolutionOn N M Xset fun j i ↦ ξ i (ωs j)).2} :=
  (scenario_innerApprox_sample_complexity_on_space hX_conv hX_closed P hξ
    hN hα0 hα1 hδ0 hδ1 huniq hM).trans
    (measureReal_mono (fun _ h ↦ inner_approx_feasible hf h hα) (measure_ne_top _ _))

theorem scenario_innerApprox_reg_violationProb_on_space {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin N → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) {η α δ : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hM : (6 / (1 - α)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ P).real
      {ωs : Fin M → Ω | ChanceConstrained.violationProb P
        (fun q ω ↦ innerConstraintFun N q (demandVec ξ ω))
        (scenarioInnerRegSolution N M η (fun j i ↦ ξ i (ωs j))) ≤ 1 - α} :=
  (scenario_innerApprox_reg_sample_complexity_on_space P hξ hN hη hα0 hα1 hδ0 hδ1 hM).trans
    (measureReal_mono (fun _ h ↦ (violationProb_demandVec_le_iff P hξ ⟨hα0.le, hα1.le⟩ _).mpr h)
      (measure_ne_top _ _))

/-! ### Conservatism-reduction wiring to scenario solvers -/

/-- Binary-search conservatism reduction instantiated with `scenarioInnerRegSolution`. -/
noncomputable abbrev binarySearchScenarioReg {N Msc Meval : ℕ} [NeZero N] (η : ℝ)
    (Dsc : Fin Msc → Fin N → ℝ) (Deval : Fin Meval → Fin N → ℝ) (alpha : ℝ) : BinarySearchState N :=
  binarySearchConcrete (fun k D ↦ scenarioInnerRegSolution N k η D) Dsc Deval alpha

/-- Multi-trial conservatism reduction instantiated with `scenarioInnerRegSolution`. -/
noncomputable abbrev conservatismReductionScenarioReg {N Msc Meval T : ℕ} [NeZero N] [NeZero T]
    (η : ℝ) (Dsc : Fin T → Fin Msc → Fin N → ℝ) (Deval : Fin T → Fin Meval → Fin N → ℝ)
    (alpha : ℝ) : (Fin N → ℝ) × ℝ :=
  conservatismReductionConcrete (fun k D ↦ scenarioInnerRegSolution N k η D) Dsc Deval alpha

/-- Binary-search conservatism reduction instantiated with `scenarioInnerSolutionOn`. -/
noncomputable abbrev binarySearchScenarioOn {N Msc Meval : ℕ} [NeZero N]
    (Xset : Set ((Fin N → ℝ) × ℝ)) (Dsc : Fin Msc → Fin N → ℝ)
    (Deval : Fin Meval → Fin N → ℝ) (alpha : ℝ) : BinarySearchState N :=
  binarySearchConcrete (fun k D ↦ scenarioInnerSolutionOn N k Xset D) Dsc Deval alpha

/-- Multi-trial conservatism reduction instantiated with `scenarioInnerSolutionOn`. -/
noncomputable abbrev conservatismReductionScenarioOn {N Msc Meval T : ℕ} [NeZero N] [NeZero T]
    (Xset : Set ((Fin N → ℝ) × ℝ)) (Dsc : Fin T → Fin Msc → Fin N → ℝ)
    (Deval : Fin T → Fin Meval → Fin N → ℝ) (alpha : ℝ) : (Fin N → ℝ) × ℝ :=
  conservatismReductionConcrete (fun k D ↦ scenarioInnerSolutionOn N k Xset D) Dsc Deval alpha

/-- Prefix-optimality and termination certificate for `binarySearchScenarioReg` (`0 < \eta`,
`1 \le Msc`): verifies termination `mHi - mLo \le 1`, bracket preservation when `1 < Msc`, the
empirical reliability identity on `Deval`, and unique regularized optimality on the returned prefix
length `k \in [1, Msc]`. -/
theorem binarySearchScenarioReg_solves_prefix {N Msc Meval : ℕ} [NeZero N] {η : ℝ}
    (hη : 0 < η) (Dsc : Fin Msc → Fin N → ℝ) (Deval : Fin Meval → Fin N → ℝ) (alpha : ℝ)
    (hM : 1 ≤ Msc) :
    let st := binarySearchScenarioReg η Dsc Deval alpha
    st.mHi - st.mLo ≤ 1 ∧ (1 < Msc → 1 ≤ st.mLo ∧ st.mLo < st.mHi ∧ st.mHi ≤ Msc) ∧
      st.alphaHat = empiricalReliability (fun _ x' ξ s' ↦ s' - totalShortfall x' ξ)
        Deval st.x st.s ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ Msc ∧ (k = st.mLo ∨ k = st.mHi) ∧
        (st.x, st.s) = scenarioInnerRegSolution N k η (prefixSamples Dsc k) ∧
        ChanceConstrained.IsScenarioUniqueMinimizer Set.univ (regularizedInnerObj N η)
          (innerConstraintFun N) (prefixSamples Dsc k) Finset.univ (st.x, st.s) ∧
        IsFeasibleScenario (prefixSamples Dsc k) st.x st.s := by
  obtain ⟨k, hk1, hkM, hkend, hsol, huniq, hfeas⟩ := binarySearchConcrete_solves_prefix
    (fun k D ↦ scenarioInnerRegSolution N k η D) Dsc Deval alpha hM
    (fun _ D p ↦ ChanceConstrained.IsScenarioUniqueMinimizer Set.univ (regularizedInnerObj N η)
      (innerConstraintFun N) D Finset.univ p ∧ IsFeasibleScenario D p.1 p.2)
    (fun _ D _ _ ↦ let h := isScenarioUniqueMinimizer_scenarioInnerRegSolution hη D
      ⟨h, (mem_scenarioFeasibleSet_innerConstraintFun_iff D _).mp h.mem_scenarioFeasibleSet⟩)
  exact ⟨binarySearchConcrete_terminates _ Dsc Deval alpha, fun h ↦
    binarySearchConcrete_invariant _ Dsc Deval alpha h,
    binarySearchConcrete_alphaHat_eq _ Dsc Deval alpha, k, hk1, hkM, hkend, hsol, huniq, hfeas⟩

/-- End-to-end certificate for `conservatismReductionScenarioReg` (`0 < \eta`, `1 \le Msc`): the
selected capacity pair minimizes empirical reliability across trials `t : Fin T` and solves the
`\eta`-regularized scenario program on a prefix sample of `Dsc tStar` with suboptimality bound
`sharedCapacity_scenarioInnerRegSolution_le`. -/
theorem conservatismReductionScenarioReg_solves_prefix {N Msc Meval T : ℕ} [NeZero N] [NeZero T]
    {η : ℝ} (hη : 0 < η) (Dsc : Fin T → Fin Msc → Fin N → ℝ)
    (Deval : Fin T → Fin Meval → Fin N → ℝ) (alpha : ℝ) (hM : 1 ≤ Msc) :
    let trials : Fin T → (Fin N → ℝ) × ℝ × ℝ := fun s ↦
      let st := binarySearchScenarioReg η (Dsc s) (Deval s) alpha; (st.x, st.s, st.alphaHat)
    let tStar := selectMinReliabilityTrial trials
    let res := conservatismReductionScenarioReg η Dsc Deval alpha
    (∀ t : Fin T, empiricalReliability (fun _ x' ξ s' ↦ s' - totalShortfall x' ξ)
        (Deval tStar) res.1 res.2 ≤
      empiricalReliability (fun _ x' ξ s' ↦ s' - totalShortfall x' ξ) (Deval t)
        (binarySearchScenarioReg η (Dsc t) (Deval t) alpha).x
        (binarySearchScenarioReg η (Dsc t) (Deval t) alpha).s) ∧
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ Msc ∧
      res = scenarioInnerRegSolution N k η (prefixSamples (Dsc tStar) k) ∧
      ChanceConstrained.IsScenarioUniqueMinimizer Set.univ (regularizedInnerObj N η)
        (innerConstraintFun N) (prefixSamples (Dsc tStar) k) Finset.univ res ∧
      IsFeasibleScenario (prefixSamples (Dsc tStar) k) res.1 res.2 ∧
      ∀ p : (Fin N → ℝ) × ℝ, IsFeasibleScenario (prefixSamples (Dsc tStar) k) p.1 p.2 →
        sharedCapacity res.1 res.2 ≤ sharedCapacity p.1 p.2 + η * (p.2 ^ 2 + ∑ i, p.1 i ^ 2)) :=
  conservatismReductionConcrete_solves_prefix (fun k D ↦ scenarioInnerRegSolution N k η D)
    Dsc Deval alpha hM
    (fun _ D p ↦ ChanceConstrained.IsScenarioUniqueMinimizer Set.univ (regularizedInnerObj N η)
      (innerConstraintFun N) D Finset.univ p ∧ IsFeasibleScenario D p.1 p.2 ∧
      ∀ q : (Fin N → ℝ) × ℝ, IsFeasibleScenario D q.1 q.2 →
        sharedCapacity p.1 p.2 ≤ sharedCapacity q.1 q.2 + η * (q.2 ^ 2 + ∑ i, q.1 i ^ 2))
    (fun _ D _ _ ↦
      let h := isScenarioUniqueMinimizer_scenarioInnerRegSolution hη D
      ⟨h, (mem_scenarioFeasibleSet_innerConstraintFun_iff D _).mp h.mem_scenarioFeasibleSet,
        fun q hq ↦ sharedCapacity_scenarioInnerRegSolution_le hη D q hq⟩)

/-- Prefix-optimality and termination certificate for `binarySearchScenarioOn` over domain `Xset`:
returns a solution to `scenarioInnerSolutionOn N k Xset` on a prefix `k \in [1, Msc]` that is
optimal (`IsScenarioInnerOptimalOn`) whenever that prefix admits a unique minimizer. -/
theorem binarySearchScenarioOn_solves_prefix {N Msc Meval : ℕ} [NeZero N]
    (Xset : Set ((Fin N → ℝ) × ℝ)) (Dsc : Fin Msc → Fin N → ℝ)
    (Deval : Fin Meval → Fin N → ℝ) (alpha : ℝ) (hM : 1 ≤ Msc) :
    let st := binarySearchScenarioOn Xset Dsc Deval alpha
    st.mHi - st.mLo ≤ 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Msc ∧ (k = st.mLo ∨ k = st.mHi) ∧
      (st.x, st.s) = scenarioInnerSolutionOn N k Xset (prefixSamples Dsc k) ∧
      ((∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
          Xset (innerCapacityObj N) (innerConstraintFun N) (prefixSamples Dsc k) Finset.univ p) →
        IsScenarioInnerOptimalOn N k Xset (prefixSamples Dsc k) (st.x, st.s)) := by
  obtain ⟨k, hk1, hkM, hkend, hsol, hopt⟩ := binarySearchConcrete_solves_prefix
    (fun k D ↦ scenarioInnerSolutionOn N k Xset D) Dsc Deval alpha hM
    (fun k D sol ↦ (∃ p, ChanceConstrained.IsScenarioUniqueMinimizer Xset (innerCapacityObj N)
      (innerConstraintFun N) D Finset.univ p) → IsScenarioInnerOptimalOn N k Xset D sol)
    (fun _ D _ _ h ↦ isScenarioInnerOptimalOn_scenarioInnerSolutionOn D h)
  exact ⟨binarySearchConcrete_terminates _ Dsc Deval alpha, k, hk1, hkM, hkend, hsol, hopt⟩

/-- End-to-end certificate for `conservatismReductionScenarioOn` over domain `Xset`: the selected
trial minimizes empirical reliability across trials `t : Fin T` and yields an
`IsScenarioInnerOptimalOn` solution on a prefix of `Dsc tStar` whenever a unique minimizer exists.
-/
theorem conservatismReductionScenarioOn_solves_prefix {N Msc Meval T : ℕ} [NeZero N] [NeZero T]
    (Xset : Set ((Fin N → ℝ) × ℝ)) (Dsc : Fin T → Fin Msc → Fin N → ℝ)
    (Deval : Fin T → Fin Meval → Fin N → ℝ) (alpha : ℝ) (hM : 1 ≤ Msc) :
    let trials : Fin T → (Fin N → ℝ) × ℝ × ℝ := fun s ↦
      let st := binarySearchScenarioOn Xset (Dsc s) (Deval s) alpha; (st.x, st.s, st.alphaHat)
    let tStar := selectMinReliabilityTrial trials
    let res := conservatismReductionScenarioOn Xset Dsc Deval alpha
    (∀ t : Fin T, empiricalReliability (fun _ x' ξ s' ↦ s' - totalShortfall x' ξ)
        (Deval tStar) res.1 res.2 ≤
      empiricalReliability (fun _ x' ξ s' ↦ s' - totalShortfall x' ξ) (Deval t)
        (binarySearchScenarioOn Xset (Dsc t) (Deval t) alpha).x
        (binarySearchScenarioOn Xset (Dsc t) (Deval t) alpha).s) ∧
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ Msc ∧
      res = scenarioInnerSolutionOn N k Xset (prefixSamples (Dsc tStar) k) ∧
      ((∃ p, ChanceConstrained.IsScenarioUniqueMinimizer Xset (innerCapacityObj N)
          (innerConstraintFun N) (prefixSamples (Dsc tStar) k) Finset.univ p) →
        IsScenarioInnerOptimalOn N k Xset (prefixSamples (Dsc tStar) k) res)) :=
  conservatismReductionConcrete_solves_prefix (fun k D ↦ scenarioInnerSolutionOn N k Xset D)
    Dsc Deval alpha hM
    (fun k D sol ↦ (∃ p, ChanceConstrained.IsScenarioUniqueMinimizer Xset (innerCapacityObj N)
      (innerConstraintFun N) D Finset.univ p) → IsScenarioInnerOptimalOn N k Xset D sol)
    (fun _ D _ _ h ↦ isScenarioInnerOptimalOn_scenarioInnerSolutionOn D h)

/-! ### Unconditional non-degenerate witnesses -/

private lemma log_bound_48 :
    (6 / (1 - (1 / 2 : ℝ))) * (2 : ℝ) * Real.log (1 / (1 / 4 : ℝ)) ≤ ((48 : ℕ) : ℝ) := by
  have h4 : Real.log (1 / (1 / 4 : ℝ)) = 2 * Real.log 2 := by
    rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); rw [h4]; norm_num; linarith

private lemma scenarioInnerRegSolution_const_fin2 (c : ℝ) (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    scenarioInnerRegSolution 2 k (1 / 10) (fun _ _ ↦ c) =
      (fun _ : Fin 2 ↦ (2 * c / 3 : ℝ), (2 * c / 3 : ℝ)) := by
  let p₀ : (Fin 2 → ℝ) × ℝ := (fun _ : Fin 2 ↦ (2 * c / 3 : ℝ), (2 * c / 3 : ℝ))
  rw [scenarioInnerRegSolution_def]
  refine ChanceConstrained.scenarioSolution_eq_of_isScenarioUniqueMinimizer ⟨⟨Set.mem_univ _,
    fun _ _ ↦ by
      simp only [innerConstraintFun_apply, totalShortfall_def, shortfall_def, Fin.sum_univ_two]
      rw [max_eq_left (by linarith : 0 ≤ c - 2 * c / 3)]; linarith⟩, fun q hq hq_ne ↦ ?_⟩
  have hfeas0 := hq.2 (⟨0, hk⟩ : Fin k) (Finset.mem_univ _)
  simp only [innerConstraintFun_apply, totalShortfall_def, shortfall_def,
    Fin.sum_univ_two] at hfeas0
  have hsum_nn : 0 ≤ (q.1 0 - 2 * c / 3) + (q.1 1 - 2 * c / 3) + (q.2 - 2 * c / 3) := by
    linarith [le_max_left (c - q.1 0) 0, le_max_left (c - q.1 1) 0]
  have hsq_pos : 0 < (q.1 0 - 2 * c / 3) ^ 2 + (q.1 1 - 2 * c / 3) ^ 2 + (q.2 - 2 * c / 3) ^ 2 := by
    by_contra hle; push Not at hle
    have s0 := sq_nonneg (q.1 0 - 2 * c / 3); have s1 := sq_nonneg (q.1 1 - 2 * c / 3)
    have s2 := sq_nonneg (q.2 - 2 * c / 3)
    have z0 : q.1 0 = 2 * c / 3 := by
      have : q.1 0 - 2 * c / 3 = 0 := sq_eq_zero_iff.mp (by linarith [s0, s1, s2])
      linarith
    have z1 : q.1 1 = 2 * c / 3 := by
      have : q.1 1 - 2 * c / 3 = 0 := sq_eq_zero_iff.mp (by linarith [s0, s1, s2])
      linarith
    have z2 : q.2 = 2 * c / 3 := by
      have : q.2 - 2 * c / 3 = 0 := sq_eq_zero_iff.mp (by linarith [s0, s1, s2])
      linarith
    exact hq_ne (Prod.ext (funext fun i ↦ by fin_cases i <;> [exact z0; exact z1]) z2)
  have hdiff : regularizedInnerObj 2 (1 / 10) q - regularizedInnerObj 2 (1 / 10) p₀ =
      (1 + 2 * c / 15) * ((q.1 0 - 2 * c / 3) + (q.1 1 - 2 * c / 3) + (q.2 - 2 * c / 3)) +
        (1 / 10) * ((q.1 0 - 2 * c / 3) ^ 2 + (q.1 1 - 2 * c / 3) ^ 2 + (q.2 - 2 * c / 3) ^ 2) := by
    simp only [regularizedInnerObj_apply, sharedCapacity_def, Fin.sum_univ_two, p₀]; ring
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * c / 15) hsum_nn,
    mul_pos (by norm_num : (0 : ℝ) < 1 / 10) hsq_pos]

/-- Unconditional non-degenerate witness for `scenarioInnerSolutionOn` at `N = 2`, `M = 48`. -/
theorem exists_nonDegenerate_scenario_innerApprox_unreg_witness :
    let Xset : Set ((Fin 2 → ℝ) × ℝ) := {p | (∀ i, 1 ≤ p.1 i) ∧ 1 ≤ p.2}
    let Phat : Measure (Fin 2 → ℝ) := Measure.dirac (fun _ : Fin 2 ↦ (1 : ℝ))
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    ∃ M : ℕ, 1 ≤ M ∧ Convex ℝ Xset ∧ IsClosed Xset ∧
      (6 / (1 - α)) * (2 : ℝ) * Real.log (1 / δ) ≤ (M : ℝ) ∧
      (∀ m ≥ 2 + 1, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
        ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
          Xset (innerCapacityObj 2) (innerConstraintFun 2) D Finset.univ p) ∧
      scenarioInnerSolutionOn 2 M Xset (fun _ _ ↦ (1 : ℝ)) =
        (fun _ : Fin 2 ↦ (1 : ℝ), (1 : ℝ)) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
        {D | IsFeasibleInnerApprox Phat (fun i ω ↦ ω i) α
          (scenarioInnerSolutionOn 2 M Xset D).1 (scenarioInnerSolutionOn 2 M Xset D).2} ∧
      ∀ (f : AllocationRule (Fin 2)), IsShortfallMinimizing f →
        ∀ (αVec : Fin 2 → ℝ), (∀ i, αVec i ≤ α) →
        1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
          {D | IsFeasibleShared Phat (fun i ω ↦ ω i) αVec f
            (scenarioInnerSolutionOn 2 M Xset D).1 (scenarioInnerSolutionOn 2 M Xset D).2} := by
  intro Xset Phat α δ
  have hX_conv : Convex ℝ Xset := fun p hp q hq a b ha hb hab ↦
    ⟨fun i ↦ by
        change 1 ≤ a * p.1 i + b * q.1 i
        linarith [mul_le_mul_of_nonneg_left (hp.1 i) ha, mul_le_mul_of_nonneg_left (hq.1 i) hb],
      by
        change 1 ≤ a * p.2 + b * q.2
        linarith [mul_le_mul_of_nonneg_left hp.2 ha, mul_le_mul_of_nonneg_left hq.2 hb]⟩
  have hX_closed : IsClosed Xset := by
    rw [show Xset = (⋂ i : Fin 2, {p : (Fin 2 → ℝ) × ℝ | 1 ≤ p.1 i}) ∩
        {p : (Fin 2 → ℝ) × ℝ | 1 ≤ p.2} by ext p; simp [Xset]]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((continuous_apply i : Continuous fun x : Fin 2 → ℝ ↦ x i).comp
        (continuous_fst : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ p.1))).inter
      (isClosed_le continuous_const
        (continuous_snd : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ p.2))
  let p₀ : (Fin 2 → ℝ) × ℝ := (fun _ : Fin 2 ↦ (1 : ℝ), (1 : ℝ))
  have hp₀_uniq : ∀ m, ChanceConstrained.IsScenarioUniqueMinimizer Xset (innerCapacityObj 2)
      (innerConstraintFun 2) (fun _ : Fin m ↦ fun _ : Fin 2 ↦ (1 : ℝ)) Finset.univ p₀ := fun m ↦
    ⟨⟨⟨fun _ ↦ le_rfl, le_rfl⟩, fun j _ ↦ by
      simp [innerConstraintFun_apply, totalShortfall_def, shortfall_def, p₀]⟩,
    fun q hq hne ↦ by
      simp only [innerCapacityObj_apply, sharedCapacity_def, Fin.sum_univ_two, p₀]
      by_contra; exact hne (Prod.ext (funext fun i ↦ by
        fin_cases i <;> dsimp <;> linarith [hq.1.1 0, hq.1.1 1, hq.1.2])
        (by linarith [hq.1.1 0, hq.1.1 1, hq.1.2]))⟩
  have huniq : ∀ m ≥ 2 + 1, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset (innerCapacityObj 2) (innerConstraintFun 2) D Finset.univ p := fun m _ ↦ by
    have hae : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat), D = fun _ _ ↦ (1 : ℝ) := by
      rw [ae_iff]
      let E : Fin m → Set (Fin m → Fin 2 → ℝ) := fun j ↦ {D | D j ≠ fun _ ↦ 1}
      have hsub : {D : Fin m → Fin 2 → ℝ | ¬ D = fun _ _ ↦ (1 : ℝ)} ⊆ ⋃ j : Fin m, E j := by
        intro D hD
        rw [Set.mem_iUnion]
        by_contra hall; push Not at hall; apply hD; ext j i
        exact congrFun (not_not.mp (hall j)) i
      have hnull : (Measure.pi fun _ : Fin m ↦ Phat) (⋃ j : Fin m, E j) = 0 := by
        refine measure_iUnion_null fun j ↦ ?_
        have hpre : E j = (fun D : Fin m → Fin 2 → ℝ ↦ D j) ⁻¹' ({fun _ ↦ (1 : ℝ)}ᶜ) := rfl
        have hsing : Phat ({fun _ ↦ (1 : ℝ)}ᶜ) = 0 := by simp [Phat]
        rw [hpre]
        exact ((MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ Phat) j).measure_preimage
          (MeasurableSet.compl (measurableSet_singleton _)).nullMeasurableSet).trans hsing
      exact measure_mono_null hsub hnull
    filter_upwards [hae] with D hD; rw [hD]; exact ⟨p₀, hp₀_uniq m⟩
  refine ⟨48, by omega, hX_conv, hX_closed, log_bound_48, huniq,
    by rw [scenarioInnerSolutionOn_def]
       exact ChanceConstrained.scenarioSolution_eq_of_isScenarioUniqueMinimizer (hp₀_uniq 48),
    scenario_innerApprox_sample_complexity_on hX_conv hX_closed Phat (by decide)
      (by norm_num [α]) (by norm_num [α]) (by norm_num [δ]) (by norm_num [δ]) huniq log_bound_48,
    fun f hf _ hα ↦ scenario_shared_sample_complexity_on hX_conv hX_closed Phat hf (by decide)
      (by norm_num [α]) (by norm_num [α]) hα (by norm_num [δ]) (by norm_num [δ])
      huniq log_bound_48⟩

/-- Unconditional non-degenerate witness for `scenarioInnerRegSolution` at `N = 2`, `M = 48`. -/
theorem exists_nonDegenerate_scenario_innerApprox_witness :
    let Phat : Measure (Fin 2 → ℝ) := Measure.dirac (fun _ : Fin 2 ↦ (1 : ℝ))
    let η : ℝ := 1 / 10
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    ∃ M : ℕ, 1 ≤ M ∧ (6 / (1 - α)) * (2 : ℝ) * Real.log (1 / δ) ≤ (M : ℝ) ∧
      (∀ D : Fin M → Fin 2 → ℝ,
        ChanceConstrained.IsScenarioUniqueMinimizer
          Set.univ (regularizedInnerObj 2 η) (innerConstraintFun 2) D Finset.univ
          (scenarioInnerRegSolution 2 M η D)) ∧
      scenarioInnerRegSolution 2 M η (fun _ _ ↦ (1 : ℝ)) =
        (fun _ : Fin 2 ↦ (2 / 3 : ℝ), (2 / 3 : ℝ)) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
        {D | IsFeasibleInnerApprox Phat (fun i ω ↦ ω i) α
          (scenarioInnerRegSolution 2 M η D).1 (scenarioInnerRegSolution 2 M η D).2} ∧
      ∀ (f : AllocationRule (Fin 2)), IsShortfallMinimizing f →
        ∀ (αVec : Fin 2 → ℝ), (∀ i, αVec i ≤ α) →
        1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
          {D | IsFeasibleShared Phat (fun i ω ↦ ω i) αVec f
            (scenarioInnerRegSolution 2 M η D).1 (scenarioInnerRegSolution 2 M η D).2} := by
  intro Phat η α δ
  refine ⟨48, by omega, log_bound_48,
    fun D ↦ isScenarioUniqueMinimizer_scenarioInnerRegSolution (by norm_num [η]) D,
    by simpa [η] using scenarioInnerRegSolution_const_fin2 1 zero_le_one (by decide : 1 ≤ 48),
    scenario_innerApprox_reg_sample_complexity Phat (by decide) (by norm_num [η])
      (by norm_num [α]) (by norm_num [α]) (by norm_num [δ]) (by norm_num [δ]) log_bound_48,
    fun f hf _ hα ↦ scenario_shared_reg_sample_complexity Phat hf (by decide)
      (by norm_num [η]) (by norm_num [α]) (by norm_num [α]) hα (by norm_num [δ])
      (by norm_num [δ]) log_bound_48⟩

/-- Unconditional non-degenerate end-to-end execution witness connecting `binarySearchScenarioReg`,
`conservatismReductionScenarioReg`, and `selectMinReliabilityTrial` with `scenarioInnerRegSolution`
across two distinct 4-scenario trials (`Dsc 0 ≡ 1`, `Dsc 1 ≡ 2`) and 2-point evaluation arrays. -/
theorem exists_nonDegenerate_conservatismReduction_witness :
    let Dsc : Fin 2 → Fin 4 → Fin 2 → ℝ := ![fun _ _ ↦ 1, fun _ _ ↦ 2]
    let Deval : Fin 2 → Fin 2 → Fin 2 → ℝ :=
      ![ ![fun _ ↦ 1, fun _ ↦ 2], ![fun _ ↦ 2, fun _ ↦ 2] ]
    let st0 := binarySearchScenarioReg (1 / 10) (Dsc 0) (Deval 0) (1 / 2)
    let st1 := binarySearchScenarioReg (1 / 10) (Dsc 1) (Deval 1) (1 / 2)
    let trials : Fin 2 → (Fin 2 → ℝ) × ℝ × ℝ := fun t ↦
      let st := binarySearchScenarioReg (1 / 10) (Dsc t) (Deval t) (1 / 2)
      (st.x, st.s, st.alphaHat)
    let res := conservatismReductionScenarioReg (1 / 10) Dsc Deval (1 / 2)
    st0.mHi - st0.mLo ≤ 1 ∧ st1.mHi - st1.mLo ≤ 1 ∧
      (st0.x, st0.s) = (fun _ : Fin 2 ↦ (2 / 3 : ℝ), (2 / 3 : ℝ)) ∧
      (st1.x, st1.s) = (fun _ : Fin 2 ↦ (4 / 3 : ℝ), (4 / 3 : ℝ)) ∧
      st0.alphaHat = 1 / 2 ∧ st1.alphaHat = 1 ∧ selectMinReliabilityTrial trials = 0 ∧
      res = (fun _ : Fin 2 ↦ (2 / 3 : ℝ), (2 / 3 : ℝ)) ∧ (∀ i, 0 < res.1 i) ∧ 0 < res.2 ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧
        res = scenarioInnerRegSolution 2 k (1 / 10) (prefixSamples (Dsc 0) k) ∧
        IsFeasibleScenario (prefixSamples (Dsc 0) k) res.1 res.2 := by
  intro Dsc Deval st0 st1 trials res
  have hsol_k : ∀ c val : ℝ, 0 ≤ c → 2 * c / 3 = val → ∀ D : Fin 4 → Fin 2 → ℝ,
      D = (fun _ _ ↦ c) → ∀ k, 1 ≤ k → k ≤ 4 →
      scenarioInnerRegSolution 2 k (1 / 10) (prefixSamples D k) = (fun _ ↦ val, val) := by
    intro c val hc hv D hD k h1 h4; subst hv
    rw [show prefixSamples D k = fun _ _ ↦ c by
      ext j i; simp [prefixSamples_apply, Nat.lt_of_lt_of_le j.isLt h4, hD]]
    exact scenarioInnerRegSolution_const_fin2 c hc h1
  obtain ⟨ht0, _, ha0, k0, hk01, hk04, _, hs0, _, _⟩ := binarySearchScenarioReg_solves_prefix
    (by norm_num : (0 : ℝ) < 1 / 10) (Dsc 0) (Deval 0) (1 / 2) (by decide : 1 ≤ 4)
  obtain ⟨ht1, _, ha1, k1, hk11, hk14, _, hs1, _, _⟩ := binarySearchScenarioReg_solves_prefix
    (by norm_num : (0 : ℝ) < 1 / 10) (Dsc 1) (Deval 1) (1 / 2) (by decide : 1 ≤ 4)
  have hst0 := hs0.trans (hsol_k 1 (2 / 3) zero_le_one (by norm_num) (Dsc 0) rfl k0 hk01 hk04)
  have hst1 := hs1.trans (hsol_k 2 (4 / 3) (by norm_num) (by norm_num) (Dsc 1) rfl k1 hk11 hk14)
  have ha0v : st0.alphaHat = 1 / 2 := by
    have hst0_x : st0.x = fun _ : Fin 2 ↦ (2 / 3 : ℝ) := congrArg Prod.fst hst0
    have hst0_s : st0.s = (2 / 3 : ℝ) := congrArg Prod.snd hst0
    rw [ha0, empiricalReliability_aggregateShortfall_eq, hst0_x, hst0_s,
      show (Finset.univ.filter fun j : Fin 2 ↦
        totalShortfall (fun _ : Fin 2 ↦ (2 / 3 : ℝ)) (Deval 0 j) ≤ 2 / 3) = {0} by
      ext j; fin_cases j <;> simp [Deval, totalShortfall_def, shortfall_def] <;>
        norm_num]; norm_num
  have ha1v : st1.alphaHat = 1 := by
    have hst1_x : st1.x = fun _ : Fin 2 ↦ (4 / 3 : ℝ) := congrArg Prod.fst hst1
    have hst1_s : st1.s = (4 / 3 : ℝ) := congrArg Prod.snd hst1
    rw [ha1, empiricalReliability_aggregateShortfall_eq, hst1_x, hst1_s,
      show (Finset.univ.filter fun j : Fin 2 ↦
        totalShortfall (fun _ : Fin 2 ↦ (4 / 3 : ℝ)) (Deval 1 j) ≤ 4 / 3) = Finset.univ by
      ext j; fin_cases j <;> simp [Deval, totalShortfall_def, shortfall_def] <;>
        norm_num]; norm_num
  have htStar : selectMinReliabilityTrial trials = 0 := by
    by_contra hne
    have h1 : selectMinReliabilityTrial trials = 1 := Fin.ext (by
      have := (selectMinReliabilityTrial trials).isLt
      have : (selectMinReliabilityTrial trials).1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega)
    have hle := selectMinReliabilityTrial_le trials 0
    rw [h1] at hle; change st1.alphaHat ≤
      st0.alphaHat at hle; rw [ha1v, ha0v] at hle; norm_num at hle
  obtain ⟨_, k, hk1, hk4, hrs, _, hrf, _⟩ := conservatismReductionScenarioReg_solves_prefix
    (by norm_num : (0 : ℝ) < 1 / 10) Dsc Deval (1 / 2) (by decide : 1 ≤ 4)
  change res = scenarioInnerRegSolution 2 k (1 / 10)
      (prefixSamples (Dsc (selectMinReliabilityTrial trials)) k) at hrs
  change IsFeasibleScenario (prefixSamples (Dsc (selectMinReliabilityTrial trials)) k)
      res.1 res.2 at hrf
  rw [htStar] at hrs hrf
  have hreq := hrs.trans (hsol_k 1 (2 / 3) zero_le_one (by norm_num) (Dsc 0) rfl k hk1 hk4)
  exact ⟨ht0, ht1, hst0, hst1, ha0v, ha1v, htStar, hreq,
    fun _ ↦ by rw [hreq]; norm_num, by rw [hreq]; norm_num, k, hk1, hk4, hrs, hrf⟩

end

end Papers.arxiv_2304_10461
