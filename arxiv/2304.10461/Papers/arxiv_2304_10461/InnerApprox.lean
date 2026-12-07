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

public import Papers.arxiv_2304_10461.Defs

/-!
# Non-Shared Quantile Optimality, Convexity, and Inner Approximation

Formalizes the optimal solution characterization for the non-shared battery sizing problem
`(P-NS)`, joint convexity of the inner approximation `(P-SI)` and its scenario counterpart, and
Theorem 1 establishing that `(P-SI)` is an inner approximation to `(P-S)` for all
shortfall-minimizing allocation rules.

## Main declarations

- `quantileCapacity_le_of_isFeasibleNonShared`,
  `quantileCapacity_le_of_isFeasibleNonSharedStrict`: componentwise lower bound
  `F_i⁻¹(α_i) ≤ x_i` for every feasible solution `x` of `(P-NS)`.
- `nonSharedCapacity_quantileCapacity_le`,
  `nonSharedCapacity_quantileCapacity_le_of_strict`: global optimality of the quantile vector
  `i ↦ F_i⁻¹(α_i)` for the non-shared aggregate capacity `∑ i, x_i`.
- `isFeasibleNonShared_quantileCapacity`,
  `isFeasibleNonSharedStrict_quantileCapacity_of_measure_singleton_zero`,
  `isFeasibleNonSharedStrict_quantileCapacity_of_noAtoms`,
  `isFeasibleNonSharedStrict_quantileCapacity_of_continuous_cdf`,
  `sInf_nonSharedStrictCapacity_eq`: feasibility and infimum optimality of the quantile
  vector under non-strict and strict chance constraints.
- `convexOn_innerConstraint`, `convex_innerSublevelSet`, `convex_feasibleSet_scenario`:
  convexity of `(x, s) ↦ ∑ i, (ξ_i - x_i)_+ - s`, its sublevel sets, and the feasible set of
  the scenario program.
- `event_inner_subset_event_shared`, `inner_approx_feasible`,
  `feasibleSet_innerApprox_subset_shared`, `sInf_sharedCapacity_le_sInf_innerApprox`,
  `inner_approx_feasible_max`, `sInf_sharedCapacity_le_sInf_innerApprox_max`: Theorem 1,
  max-reliability specialization (`results.tex:16`), and
  resulting infimum bounds between `(P-S)` and `(P-SI)`.
- `nonneg_s_of_isFeasibleInnerApprox`: nonnegativity `0 ≤ s` for any `(P-SI)`-feasible pair when
  `0 < α₀`.
- `bddBelow_sharedCapacity_innerApprox`, `bddBelow_sharedCapacity_innerApprox_ae`,
  `bddBelow_sharedCapacity_shared`: lower bounds on the deployed battery capacity objective over
  the feasible sets of `(P-SI)` and `(P-S)`.
- `sInf_sharedCapacity_nonneg_s_le_sInf_innerApprox`,
  `sInf_sharedCapacity_nonneg_s_le_sInf_innerApprox_of_valid`,
  `sInf_sharedCapacity_nonneg_le_sInf_innerApprox`: infimum comparison bounds on `0 ≤ s` and
  `nonnegCapacitySet N`.
- `sInf_nonSharedCapacity_eq`, `not_isFeasibleNonSharedStrict_quantileCapacity_dirac`,
  `exists_nonDegenerate_innerApprox_witness`: non-strict quantile optimality, Dirac atom
  strict-feasibility counterexample, and unconditional 2-driver witness.

## Source correspondence

- `formulation.tex:18-27`
- `results.tex:16-20` (max target reliability and convexity of
  `(P-SI)`)
- `results.tex:41-64`
- `results.tex:73-82`
- Paper version: `arXiv:2304.10461v2`.

## Formalization notes

None in this module; see `Papers/arxiv_2304_10461/README.md`.
-/

namespace Papers.arxiv_2304_10461

open MeasureTheory ProbabilityTheory

public section

/-! ### Non-shared quantile optimality -/

/-- Any non-strictly feasible personal battery capacity `x` for `(P-NS)` satisfies
`F_i⁻¹(α_i) ≤ x_i` for every driver `i` with `0 < α_i < 1`. -/
theorem quantileCapacity_le_of_isFeasibleNonShared {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α x : ι → ℝ} {i : ι}
    (hα0 : 0 < α i) (hα1 : α i < 1) (hξ : Measurable (ξ i))
    (hx : IsFeasibleNonShared P ξ α x) :
    quantileCapacity P ξ α i ≤ x i := by
  rw [quantileCapacity_def, Measure.quantile_le_iff (P.map (ξ i)) hα0 hα1]
  have hprob : IsProbabilityMeasure (P.map (ξ i)) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  rw [← ENNReal.ofReal_le_ofReal_iff (cdf_nonneg _ (x i)),
    ProbabilityTheory.ofReal_cdf (P.map (ξ i)) (x i),
    Measure.map_apply hξ measurableSet_Iic]
  exact (isFeasibleNonShared_iff P ξ α x).mp hx i

/-- Any strictly feasible personal battery capacity `x` for `(P-NS)` satisfies
`F_i⁻¹(α_i) ≤ x_i` for every driver `i` with `0 < α_i < 1`. -/
theorem quantileCapacity_le_of_isFeasibleNonSharedStrict {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α x : ι → ℝ} {i : ι}
    (hα0 : 0 < α i) (hα1 : α i < 1) (hξ : Measurable (ξ i))
    (hx : IsFeasibleNonSharedStrict P ξ α x) :
    quantileCapacity P ξ α i ≤ x i :=
  quantileCapacity_le_of_isFeasibleNonShared hα0 hα1 hξ hx.toIsFeasibleNonShared

/-- Optimality of the quantile capacity vector `i ↦ F_i⁻¹(α_i)` for the non-shared aggregate
capacity objective `∑ i, x_i` over all non-strictly feasible solutions of `(P-NS)`. -/
theorem nonSharedCapacity_quantileCapacity_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α x : ι → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i))
    (hx : IsFeasibleNonShared P ξ α x) :
    nonSharedCapacity (quantileCapacity P ξ α) ≤ nonSharedCapacity x := by
  rw [nonSharedCapacity_def, nonSharedCapacity_def]
  exact Finset.sum_le_sum fun i _ ↦
    quantileCapacity_le_of_isFeasibleNonShared (hα0 i) (hα1 i) (hξ i) hx

/-- Optimality of the quantile capacity vector `i ↦ F_i⁻¹(α_i)` for the non-shared aggregate
capacity objective `∑ i, x_i` over all strictly feasible solutions of `(P-NS)`. -/
theorem nonSharedCapacity_quantileCapacity_le_of_strict {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α x : ι → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i))
    (hx : IsFeasibleNonSharedStrict P ξ α x) :
    nonSharedCapacity (quantileCapacity P ξ α) ≤ nonSharedCapacity x :=
  nonSharedCapacity_quantileCapacity_le hα0 hα1 hξ hx.toIsFeasibleNonShared

/-- The quantile capacity vector `i ↦ F_i⁻¹(α_i)` satisfies the non-strict chance constraints
`Pr(ξ_i ≤ F_i⁻¹(α_i)) ≥ α_i` whenever `α_i < 1` for every `i`. -/
theorem isFeasibleNonShared_quantileCapacity {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α : ι → ℝ}
    (hα : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i)) :
    IsFeasibleNonShared P ξ α (quantileCapacity P ξ α) := by
  rw [isFeasibleNonShared_iff]
  intro i
  rw [quantileCapacity_def]
  have hprob : IsProbabilityMeasure (P.map (ξ i)) :=
    (Measure.isProbabilityMeasure_map_iff (hξ i).aemeasurable).mpr inferInstance
  calc ENNReal.ofReal (α i)
      ≤ ENNReal.ofReal (cdf (P.map (ξ i)) ((P.map (ξ i)).quantile (α i))) :=
        ENNReal.ofReal_le_ofReal (Measure.le_cdf_quantile (P.map (ξ i)) (hα i))
    _ = (P.map (ξ i)) (Set.Iic ((P.map (ξ i)).quantile (α i))) :=
        ProbabilityTheory.ofReal_cdf (P.map (ξ i)) _
    _ = P {ω | ξ i ω ≤ (P.map (ξ i)).quantile (α i)} :=
        Measure.map_apply (hξ i) measurableSet_Iic

/-- When each marginal distribution `P.map (ξ_i)` assigns zero mass to its `α_i`-quantile, the
quantile capacity vector `i ↦ F_i⁻¹(α_i)` satisfies the strict chance constraints
`Pr(ξ_i < F_i⁻¹(α_i)) ≥ α_i` of `(P-NS)`. -/
theorem isFeasibleNonSharedStrict_quantileCapacity_of_measure_singleton_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {α : ι → ℝ} (hα : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i))
    (hzero : ∀ i, (P.map (ξ i)) {quantileCapacity P ξ α i} = 0) :
    IsFeasibleNonSharedStrict P ξ α (quantileCapacity P ξ α) := by
  have hns := (isFeasibleNonShared_iff P ξ α _).mp (isFeasibleNonShared_quantileCapacity hα hξ)
  rw [isFeasibleNonSharedStrict_iff]
  intro i
  set q := quantileCapacity P ξ α i
  have hsub : {ω | ξ i ω ≤ q} ⊆ {ω | ξ i ω < q} ∪ (ξ i ⁻¹' {q}) := by
    intro ω hω
    rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp hω) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq
  have hsingle : P (ξ i ⁻¹' {q}) = 0 := by
    rw [← Measure.map_apply (hξ i) (measurableSet_singleton q)]
    exact hzero i
  calc ENNReal.ofReal (α i)
      ≤ P {ω | ξ i ω ≤ q} := hns i
    _ ≤ P ({ω | ξ i ω < q} ∪ (ξ i ⁻¹' {q})) := measure_mono hsub
    _ ≤ P {ω | ξ i ω < q} + P (ξ i ⁻¹' {q}) := measure_union_le _ _
    _ = P {ω | ξ i ω < q} := by rw [hsingle, add_zero]

/-- When every marginal distribution `P.map (ξ_i)` is atomless, the quantile capacity vector
`i ↦ F_i⁻¹(α_i)` satisfies the strict chance constraints `Pr(ξ_i < F_i⁻¹(α_i)) ≥ α_i` of
`(P-NS)`. -/
theorem isFeasibleNonSharedStrict_quantileCapacity_of_noAtoms
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {α : ι → ℝ} [∀ i, NullSingletonClass (P.map (ξ i))]
    (hα : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i)) :
    IsFeasibleNonSharedStrict P ξ α (quantileCapacity P ξ α) :=
  isFeasibleNonSharedStrict_quantileCapacity_of_measure_singleton_zero hα hξ
    fun _ ↦ measure_singleton _

/-- When every marginal cumulative distribution function `cdf (P.map (ξ_i))` is continuous and
`0 < α_i < 1`, the quantile capacity vector `i ↦ F_i⁻¹(α_i)` satisfies the strict chance
constraints `Pr(ξ_i < F_i⁻¹(α_i)) ≥ α_i` of `(P-NS)`. -/
theorem isFeasibleNonSharedStrict_quantileCapacity_of_continuous_cdf
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {α : ι → ℝ}
    (hcont : ∀ i, Continuous (cdf (P.map (ξ i))))
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i)) :
    IsFeasibleNonSharedStrict P ξ α (quantileCapacity P ξ α) := by
  rw [isFeasibleNonSharedStrict_iff]
  intro i
  let μ := P.map (ξ i)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hξ i).aemeasurable).mpr inferInstance
  let q := quantileCapacity P ξ α i
  have hcdf : cdf μ q = α i := by
    dsimp only [q]
    rw [quantileCapacity_def]
    exact Measure.cdf_quantile μ (hcont i) (hα0 i) (hα1 i)
  have htend : Filter.Tendsto (fun y ↦ ENNReal.ofReal (cdf μ y))
      (nhdsWithin q (Set.Iio q)) (nhds (ENNReal.ofReal (cdf μ q))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp (hcont i).continuousAt).continuousWithinAt
  have hle : ENNReal.ofReal (cdf μ q) ≤ μ (Set.Iio q) := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [ProbabilityTheory.ofReal_cdf μ y]
    exact measure_mono (Set.Iic_subset_Iio.mpr hy)
  dsimp only [μ, q] at hle
  rw [hcdf, Measure.map_apply (hξ i) measurableSet_Iio] at hle
  exact hle

private theorem isFeasibleNonSharedStrict_quantileCapacity_add
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {α : ι → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hξ : ∀ i, Measurable (ξ i)) {δ : ℝ} (hδ : 0 < δ) :
    IsFeasibleNonSharedStrict P ξ α (fun i ↦ quantileCapacity P ξ α i + δ) := by
  rw [isFeasibleNonSharedStrict_iff]
  intro i
  let μ := P.map (ξ i)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hξ i).aemeasurable).mpr inferInstance
  let y := quantileCapacity P ξ α i + δ / 2
  have hle_y : μ.quantile (α i) ≤ y := by
    dsimp only [y]
    rw [← quantileCapacity_def]
    linarith
  have hcdf : α i ≤ cdf μ y :=
    (Measure.quantile_le_iff μ (hα0 i) (hα1 i)).mp hle_y
  calc ENNReal.ofReal (α i)
      ≤ ENNReal.ofReal (cdf μ y) := ENNReal.ofReal_le_ofReal hcdf
    _ = μ (Set.Iic y) := ProbabilityTheory.ofReal_cdf μ y
    _ ≤ μ (Set.Iio (quantileCapacity P ξ α i + δ)) :=
        measure_mono (Set.Iic_subset_Iio.mpr (by dsimp [y]; linarith))
    _ = P {ω | ξ i ω < quantileCapacity P ξ α i + δ} :=
        Measure.map_apply (hξ i) measurableSet_Iio

/-- Infimum characterization for `(P-NS)`: even without atomless marginals, the infimum of
`∑ i, x_i` over all strictly feasible vectors `x` for `(P-NS)` equals
`nonSharedCapacity (quantileCapacity P ξ α)`. -/
theorem sInf_nonSharedStrictCapacity_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α : ι → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i)) :
    sInf {c : ℝ | ∃ x, IsFeasibleNonSharedStrict P ξ α x ∧ nonSharedCapacity x = c} =
      nonSharedCapacity (quantileCapacity P ξ α) := by
  let S : Set ℝ := {c : ℝ | ∃ x, IsFeasibleNonSharedStrict P ξ α x ∧ nonSharedCapacity x = c}
  change sInf S = nonSharedCapacity (quantileCapacity P ξ α)
  have hbdd : BddBelow S := by
    refine ⟨nonSharedCapacity (quantileCapacity P ξ α), ?_⟩
    rintro c ⟨x, hx, rfl⟩
    exact nonSharedCapacity_quantileCapacity_le_of_strict hα0 hα1 hξ hx
  have hne : S.Nonempty := by
    have hx1 := isFeasibleNonSharedStrict_quantileCapacity_add (P := P) hα0 hα1 hξ zero_lt_one
    exact ⟨_, _, hx1, rfl⟩
  refine le_antisymm ?_ (le_csInf hne fun c ⟨x, hx, hc⟩ ↦
    hc ▸ nonSharedCapacity_quantileCapacity_le_of_strict hα0 hα1 hξ hx)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN1_pos : 0 < N + 1 := by positivity
  let δ : ℝ := ε / (N + 1)
  have hδ : 0 < δ := div_pos hε hN1_pos
  have hxδ := isFeasibleNonSharedStrict_quantileCapacity_add (P := P) hα0 hα1 hξ hδ
  have hcs : sInf S ≤ nonSharedCapacity (fun i ↦ quantileCapacity P ξ α i + δ) :=
    csInf_le hbdd (show nonSharedCapacity (fun i ↦ quantileCapacity P ξ α i + δ) ∈ S from
      ⟨_, hxδ, rfl⟩)
  have hcap : nonSharedCapacity (fun i ↦ quantileCapacity P ξ α i + δ) =
      nonSharedCapacity (quantileCapacity P ξ α) + N * δ := by
    simp only [nonSharedCapacity_def, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, N]
  have hNδ : N * δ ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hN1_pos]
    nlinarith
  linarith

/-! ### Non-strict infimum optimality and atom counterexample for `(P-NS)` -/

/-- The quantile capacity vector `i ↦ F_i⁻¹(α_i)` attains the minimum aggregate non-shared
capacity over all non-strictly feasible vectors `(P-NS)` when `∀ i, 0 < α_i < 1` and each `ξ_i` is
measurable. -/
theorem isLeast_nonSharedCapacity_quantileCapacity {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α : ι → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i)) :
    IsLeast {c : ℝ | ∃ x, IsFeasibleNonShared P ξ α x ∧ nonSharedCapacity x = c}
      (nonSharedCapacity (quantileCapacity P ξ α)) := by
  refine ⟨⟨quantileCapacity P ξ α, isFeasibleNonShared_quantileCapacity hα1 hξ, rfl⟩, ?_⟩
  rintro c ⟨x, hx, rfl⟩
  exact nonSharedCapacity_quantileCapacity_le hα0 hα1 hξ hx

/-- Infimum optimality for non-strict `(P-NS)`: under `∀ i, 0 < α_i < 1` and measurable `ξ_i`,
the infimum of `∑ i, x_i` over non-strictly feasible vectors equals
`nonSharedCapacity (quantileCapacity P ξ α)`. -/
theorem sInf_nonSharedCapacity_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α : ι → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hξ : ∀ i, Measurable (ξ i)) :
    IsLeast {c : ℝ | ∃ x, IsFeasibleNonShared P ξ α x ∧ nonSharedCapacity x = c}
        (nonSharedCapacity (quantileCapacity P ξ α)) ∧
      sInf {c : ℝ | ∃ x, IsFeasibleNonShared P ξ α x ∧ nonSharedCapacity x = c} =
        nonSharedCapacity (quantileCapacity P ξ α) := by
  have hleast :
      IsLeast {c : ℝ | ∃ x, IsFeasibleNonShared P ξ α x ∧ nonSharedCapacity x = c}
        (nonSharedCapacity (quantileCapacity P ξ α)) :=
    isLeast_nonSharedCapacity_quantileCapacity hα0 hα1 hξ
  exact ⟨hleast, hleast.csInf_eq⟩

/-- Atom counterexample for strict `(P-NS)`: for `1` driver with `ξ_0(ω) = ω` under
`Measure.dirac (0 : ℝ)` and `α_0 = 1 / 2`, the quantile vector `quantileCapacity P ξ α` equals `0`
and therefore fails the strict chance constraint `Pr(ξ_0 < 0) ≥ 1 / 2`, motivating the infimum
formulation `sInf_nonSharedStrictCapacity_eq`. -/
theorem not_isFeasibleNonSharedStrict_quantileCapacity_dirac :
    let P : Measure ℝ := Measure.dirac 0
    let α : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let ξ : Fin 1 → ℝ → ℝ := fun _ ω ↦ ω
    ¬ IsFeasibleNonSharedStrict P ξ α (quantileCapacity P ξ α) := by
  intro P α ξ hstrict
  have hmap : P.map (ξ 0) = Measure.dirac (0 : ℝ) := by
    simp [P, ξ]
  have hq : quantileCapacity P ξ α 0 = 0 := by
    rw [quantileCapacity_def, hmap]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff (Measure.dirac (0 : ℝ)) (by norm_num [α]) (by norm_num [α]),
        ← ENNReal.ofReal_le_ofReal_iff (cdf_nonneg _ _),
        ProbabilityTheory.ofReal_cdf (Measure.dirac (0 : ℝ)) 0,
        Measure.dirac_apply' 0 measurableSet_Iic]
      simp [α]
    · by_contra hlt
      push Not at hlt
      have hcdf : α 0 ≤ cdf (Measure.dirac (0 : ℝ)) ((Measure.dirac (0 : ℝ)).quantile (α 0)) :=
        Measure.le_cdf_quantile (Measure.dirac (0 : ℝ)) (by norm_num [α])
      have hreal : ENNReal.ofReal (α 0) ≤
          (Measure.dirac (0 : ℝ)) (Set.Iic ((Measure.dirac (0 : ℝ)).quantile (α 0))) := by
        rw [← ProbabilityTheory.ofReal_cdf]
        exact ENNReal.ofReal_le_ofReal hcdf
      rw [Measure.dirac_apply' 0 measurableSet_Iic,
        Set.indicator_of_notMem (by simpa using hlt)] at hreal
      norm_num [α] at hreal
  have h0 := (isFeasibleNonSharedStrict_iff P ξ α _).mp hstrict 0
  rw [hq] at h0
  have hzero : P {ω | ξ 0 ω < 0} = 0 := by
    have hmeas : MeasurableSet (Set.Iio (0 : ℝ)) := measurableSet_Iio
    change (Measure.dirac (0 : ℝ)) (Set.Iio 0) = 0
    rw [Measure.dirac_apply' 0 hmeas, Set.indicator_of_notMem (by simp)]
  rw [hzero] at h0
  norm_num [α] at h0

/-! ### Convexity of `(P-SI)` and its scenario approximation -/

/-- Joint convexity of the inner-approximation constraint function
`(x, s) ↦ ∑ i, (ξ_i - x_i)_+ - s` on `(ι → ℝ) × ℝ`. -/
theorem convexOn_innerConstraint {ι : Type*} [Fintype ι] (ξ : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun p : (ι → ℝ) × ℝ ↦ totalShortfall p.1 ξ - p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hts := (convexOn_totalShortfall ξ).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hts ⊢
  linarith

/-- Convexity of the single-scenario sublevel set `{(x, s) | ∑ i, (ξ_i - x_i)_+ ≤ s}`. -/
theorem convex_innerSublevelSet {ι : Type*} [Fintype ι] (ξ : ι → ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | totalShortfall p.1 ξ ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq] at hp hq ⊢
  have hconv := (convexOn_innerConstraint ξ).2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hp' : totalShortfall p.1 ξ - p.2 ≤ 0 := sub_nonpos.mpr hp
  have hq' : totalShortfall q.1 ξ - q.2 ≤ 0 := sub_nonpos.mpr hq
  have hle : totalShortfall (a • p + b • q).1 ξ - (a • p + b • q).2 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hp', mul_nonpos_of_nonneg_of_nonpos hb hq']
  exact sub_nonpos.mp hle

/-- Convexity of the feasible region of the scenario approximation `\label{eq:inner-scenario}`
over any sample family `samples`. -/
theorem convex_feasibleSet_scenario {ι κ : Type*} [Fintype ι] (samples : κ → ι → ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | IsFeasibleScenario samples p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, isFeasibleScenario_iff] at hp hq ⊢
  intro j
  have hconv :=
    (convexOn_innerConstraint (samples j)).2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hpj : totalShortfall p.1 (samples j) - p.2 ≤ 0 := sub_nonpos.mpr (hp j)
  have hqj : totalShortfall q.1 (samples j) - q.2 ≤ 0 := sub_nonpos.mpr (hq j)
  have hle : totalShortfall (a • p + b • q).1 (samples j) - (a • p + b • q).2 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hpj, mul_nonpos_of_nonneg_of_nonpos hb hqj]
  exact sub_nonpos.mp hle

/-! ### Inner approximation theorem -/

/-- Event inclusion underlying `\label{theorem:inner-approx}` (`results.tex:41-64`): under any
shortfall-minimizing allocation rule `f`, the aggregate-shortfall event
`{∑ i, (ξ_i - x_i)_+ ≤ s}` is contained in each individual adequacy event
`{ξ_i ≤ x_i + f_i(x, ξ, s)}`. -/
theorem event_inner_subset_event_shared {Ω ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ}
    {f : AllocationRule ι} {x : ι → ℝ} {s : ℝ} (hf : IsShortfallMinimizing f) (i : ι) :
    {ω | totalShortfall x (fun j ↦ ξ j ω) ≤ s} ⊆
      {ω | ξ i ω ≤ x i + f x (fun j ↦ ξ j ω) s i} := by
  intro ω hω
  rw [isShortfallMinimizing_iff] at hf
  exact sub_le_iff_le_add'.mp (hf x (fun j ↦ ξ j ω) s hω i)

/-- Inner-approximation feasibility: for any shortfall-minimizing allocation rule `f` and
target reliability `α₀ ≥ max_i α_i`, every feasible solution `(x, s)` of `(P-SI)` is feasible
for `(P-S)`. -/
theorem inner_approx_feasible {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {ξ : ι → Ω → ℝ} {α : ι → ℝ} {α₀ : ℝ} {f : AllocationRule ι} {x : ι → ℝ} {s : ℝ}
    (hf : IsShortfallMinimizing f) (hfeas : IsFeasibleInnerApprox P ξ α₀ x s)
    (hα : ∀ i, α i ≤ α₀) :
    IsFeasibleShared P ξ α f x s := by
  rw [isFeasibleInnerApprox_iff] at hfeas
  rw [isFeasibleShared_iff]
  intro i
  calc ENNReal.ofReal (α i)
      ≤ ENNReal.ofReal α₀ := ENNReal.ofReal_le_ofReal (hα i)
    _ ≤ P {ω | totalShortfall x (fun j ↦ ξ j ω) ≤ s} := hfeas
    _ ≤ P {ω | ξ i ω ≤ x i + f x (fun j ↦ ξ j ω) s i} :=
        measure_mono (event_inner_subset_event_shared hf i)

/-- Set inclusion between the feasible region of `(P-SI)` and the feasible region of `(P-S)`
under any shortfall-minimizing allocation rule `f` when `∀ i, α_i ≤ α₀`. -/
theorem feasibleSet_innerApprox_subset_shared {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ξ : ι → Ω → ℝ} {α : ι → ℝ} {α₀ : ℝ} {f : AllocationRule ι}
    (hf : IsShortfallMinimizing f) (hα : ∀ i, α i ≤ α₀) :
    {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2} ⊆
      {p : (ι → ℝ) × ℝ | IsFeasibleShared P ξ α f p.1 p.2} :=
  fun _ hp ↦ inner_approx_feasible hf hp hα

/-- Upper bound on the optimal shared battery capacity: under any shortfall-minimizing
allocation rule `f` and `∀ i, α_i ≤ α₀`, the infimum of `s + ∑ i, x_i` over `(P-S)` is at most
the infimum over the inner approximation `(P-SI)`. -/
theorem sInf_sharedCapacity_le_sInf_innerApprox {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ξ : ι → Ω → ℝ} {α : ι → ℝ} {α₀ : ℝ} {f : AllocationRule ι}
    (hf : IsShortfallMinimizing f) (hα : ∀ i, α i ≤ α₀)
    (h_nonempty : {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2}.Nonempty)
    (h_bdd : BddBelow
      {sharedCapacity p.1 p.2 | p ∈ {p : (ι → ℝ) × ℝ | IsFeasibleShared P ξ α f p.1 p.2}}) :
    sInf {sharedCapacity p.1 p.2 | p ∈ {p : (ι → ℝ) × ℝ | IsFeasibleShared P ξ α f p.1 p.2}} ≤
      sInf {sharedCapacity p.1 p.2 |
        p ∈ {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2}} :=
  csInf_le_csInf h_bdd (h_nonempty.image _)
    (Set.image_mono (feasibleSet_innerApprox_subset_shared hf hα))

/-- Whenever target reliability satisfies `0 < α₀`, any `(P-SI)`-feasible configuration `(x, s)`
automatically has nonnegative shared battery capacity `0 ≤ s`. -/
theorem nonneg_s_of_isFeasibleInnerApprox {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ξ : ι → Ω → ℝ} {α₀ : ℝ} {x : ι → ℝ} {s : ℝ}
    (hα₀ : 0 < α₀) (hfeas : IsFeasibleInnerApprox P ξ α₀ x s) : 0 ≤ s := by
  rw [isFeasibleInnerApprox_iff] at hfeas
  have hpos : (0 : ENNReal) < P {ω | totalShortfall x (fun j ↦ ξ j ω) ≤ s} :=
    (ENNReal.ofReal_pos.mpr hα₀).trans_le hfeas
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  rw [Set.mem_ofPred_eq] at hω
  exact (totalShortfall_nonneg x (fun j ↦ ξ j ω)).trans hω

/-- Infimum upper bound comparing `(P-S)` restricted to nonnegative shared capacity `0 ≤ s` with
`(P-SI)` whenever `0 < α₀`, `hf : IsShortfallMinimizing f`, and `∀ i, α_i ≤ α₀`. -/
theorem sInf_sharedCapacity_nonneg_s_le_sInf_innerApprox {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ξ : ι → Ω → ℝ} {α : ι → ℝ} {α₀ : ℝ} {f : AllocationRule ι}
    (hf : IsShortfallMinimizing f) (hα₀ : 0 < α₀) (hα : ∀ i, α i ≤ α₀)
    (h_nonempty : {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2}.Nonempty)
    (h_bdd : BddBelow {sharedCapacity p.1 p.2 |
      p ∈ {p : (ι → ℝ) × ℝ | 0 ≤ p.2 ∧ IsFeasibleShared P ξ α f p.1 p.2}}) :
    sInf {sharedCapacity p.1 p.2 |
        p ∈ {p : (ι → ℝ) × ℝ | 0 ≤ p.2 ∧ IsFeasibleShared P ξ α f p.1 p.2}} ≤
      sInf {sharedCapacity p.1 p.2 |
        p ∈ {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2}} := by
  refine csInf_le_csInf h_bdd (h_nonempty.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, ⟨nonneg_s_of_isFeasibleInnerApprox hα₀ hp, inner_approx_feasible hf hp hα⟩, rfl⟩

/-- Infimum upper bound comparing `(P-S)` restricted to `nonnegCapacitySet N` with `(P-SI)`
restricted to `nonnegCapacitySet N`, with automatic `BddBelow` since `0 ≤ s + ∑ i, x_i` on
`nonnegCapacitySet N`. -/
theorem sInf_sharedCapacity_nonneg_le_sInf_innerApprox {Ω : Type*} {N : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Fin N → Ω → ℝ} {α : Fin N → ℝ} {α₀ : ℝ} {f : AllocationRule (Fin N)}
    (hf : IsShortfallMinimizing f) (hα : ∀ i, α i ≤ α₀)
    (h_nonempty : {p : (Fin N → ℝ) × ℝ |
      p ∈ nonnegCapacitySet N ∧ IsFeasibleInnerApprox P ξ α₀ p.1 p.2}.Nonempty) :
    sInf {sharedCapacity p.1 p.2 | p ∈ {p : (Fin N → ℝ) × ℝ |
        p ∈ nonnegCapacitySet N ∧ IsFeasibleShared P ξ α f p.1 p.2}} ≤
      sInf {sharedCapacity p.1 p.2 | p ∈ {p : (Fin N → ℝ) × ℝ |
        p ∈ nonnegCapacitySet N ∧ IsFeasibleInnerApprox P ξ α₀ p.1 p.2}} := by
  have hbdd : BddBelow {sharedCapacity p.1 p.2 | p ∈ {p : (Fin N → ℝ) × ℝ |
      p ∈ nonnegCapacitySet N ∧ IsFeasibleShared P ξ α f p.1 p.2}} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨x, s⟩, ⟨hx, _⟩, rfl⟩
    rw [mem_nonnegCapacitySet_iff] at hx
    rw [sharedCapacity_def]
    exact add_nonneg hx.2 (Finset.sum_nonneg fun i _ ↦ hx.1 i)
  refine csInf_le_csInf hbdd (h_nonempty.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hp.1, inner_approx_feasible hf hp.2 hα⟩, rfl⟩

/-- Inner-approximation feasibility for `N` drivers (`[NeZero N]`) with target reliability
`α₀ := max_{i ∈ Fin N} α_i` (`results.tex:16`). -/
theorem inner_approx_feasible_max {Ω : Type*} {N : ℕ} [MeasurableSpace Ω] [NeZero N]
    {P : Measure Ω} {ξ : Fin N → Ω → ℝ} {α : Fin N → ℝ} {f : AllocationRule (Fin N)}
    {x : Fin N → ℝ} {s : ℝ} (hf : IsShortfallMinimizing f)
    (hfeas : IsFeasibleInnerApprox P ξ (Finset.univ.sup' Finset.univ_nonempty α) x s) :
    IsFeasibleShared P ξ α f x s :=
  inner_approx_feasible hf hfeas fun i ↦ Finset.le_sup' α (Finset.mem_univ i)

/-- Upper bound on the optimal shared battery capacity for `N` drivers (`[NeZero N]`) when `(P-SI)`
uses target reliability `α₀ := max_{i ∈ Fin N} α_i` (`results.tex:16`). -/
theorem sInf_sharedCapacity_le_sInf_innerApprox_max {Ω : Type*} {N : ℕ} [MeasurableSpace Ω]
    [NeZero N] {P : Measure Ω} {ξ : Fin N → Ω → ℝ} {α : Fin N → ℝ}
    {f : AllocationRule (Fin N)} (hf : IsShortfallMinimizing f)
    (h_nonempty : {p : (Fin N → ℝ) × ℝ |
      IsFeasibleInnerApprox P ξ (Finset.univ.sup' Finset.univ_nonempty α) p.1 p.2}.Nonempty)
    (h_bdd : BddBelow {sharedCapacity p.1 p.2 |
      p ∈ {p : (Fin N → ℝ) × ℝ | IsFeasibleShared P ξ α f p.1 p.2}}) :
    sInf {sharedCapacity p.1 p.2 |
        p ∈ {p : (Fin N → ℝ) × ℝ | IsFeasibleShared P ξ α f p.1 p.2}} ≤
      sInf {sharedCapacity p.1 p.2 | p ∈ {p : (Fin N → ℝ) × ℝ |
        IsFeasibleInnerApprox P ξ (Finset.univ.sup' Finset.univ_nonempty α) p.1 p.2}} :=
  sInf_sharedCapacity_le_sInf_innerApprox hf (fun i ↦ Finset.le_sup' α (Finset.mem_univ i))
    h_nonempty h_bdd

/-! ### Objective lower bounds for `(P-SI)` and `(P-S)` -/

private theorem quantile_sum_le_sharedCapacity {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} (hξ : ∀ i, AEMeasurable (ξ i) P)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {E : Set Ω} (hPE : ENNReal.ofReal β ≤ P E)
    {x : ι → ℝ} {s : ℝ} (hsub : E ⊆ {ω | ∑ i, ξ i ω ≤ sharedCapacity x s}) :
    (P.map (fun ω ↦ ∑ i, ξ i ω)).quantile β ≤ sharedCapacity x s := by
  let S : Ω → ℝ := fun ω ↦ ∑ i, ξ i ω
  have hS : AEMeasurable S P := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hξ i
  have hprob : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS).mpr inferInstance
  rw [Measure.quantile_le_iff (P.map S) hβ0 hβ1,
    ← ENNReal.ofReal_le_ofReal_iff (cdf_nonneg _ _),
    ProbabilityTheory.ofReal_cdf (P.map S) (sharedCapacity x s),
    Measure.map_apply_of_aemeasurable hS measurableSet_Iic]
  exact hPE.trans (measure_mono hsub)

/-- Lower bound on the objective set of `(P-SI)` under `AEMeasurable` trip energies `ξ_i`:
whenever `0 < α₀`, `s + ∑ i, x_i` is bounded below over all `(x, s)` feasible for `(P-SI)`. -/
theorem bddBelow_sharedCapacity_innerApprox_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α₀ : ℝ}
    (hα₀ : 0 < α₀) (hξ : ∀ i, AEMeasurable (ξ i) P) :
    BddBelow
      {sharedCapacity p.1 p.2 | p ∈ {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2}} := by
  let β : ℝ := min α₀ (1 / 2)
  have hβ0 : 0 < β := lt_min hα₀ (by norm_num)
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨(P.map (fun ω ↦ ∑ i, ξ i ω)).quantile β, ?_⟩
  rintro _ ⟨⟨x, s⟩, hx, rfl⟩
  rw [Set.mem_ofPred_eq, isFeasibleInnerApprox_iff] at hx
  have hPE : ENNReal.ofReal β ≤ P {ω | totalShortfall x (fun j ↦ ξ j ω) ≤ s} :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hx
  refine quantile_sum_le_sharedCapacity hξ hβ0 hβ1 hPE fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hsum : ∑ i, (ξ i ω - x i) ≤ s := by
    calc ∑ i, (ξ i ω - x i)
        ≤ ∑ i, shortfall (x i) (ξ i ω) :=
          Finset.sum_le_sum fun i _ ↦ sub_le_shortfall (x i) (ξ i ω)
      _ = totalShortfall x (fun j ↦ ξ j ω) := (totalShortfall_def _ _).symm
      _ ≤ s := hω
  rw [Finset.sum_sub_distrib] at hsum
  rw [sharedCapacity_def]
  linarith

/-- Lower bound on the objective set of `(P-SI)`: whenever `0 < α₀` and each `ξ_i` is measurable
under probability measure `P`, `s + ∑ i, x_i` is bounded below over all `(x, s)` feasible for
`(P-SI)`. -/
theorem bddBelow_sharedCapacity_innerApprox {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α₀ : ℝ}
    (hα₀ : 0 < α₀) (hξ : ∀ i, Measurable (ξ i)) :
    BddBelow
      {sharedCapacity p.1 p.2 | p ∈ {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2}} :=
  bddBelow_sharedCapacity_innerApprox_ae hα₀ fun i ↦ (hξ i).aemeasurable

private theorem one_sub_ofReal_le_ofReal_one_sub (r : ℝ) :
    1 - ENNReal.ofReal r ≤ ENNReal.ofReal (1 - r) := by
  rcases le_total 0 r with hr | hr
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr]
  · rw [ENNReal.ofReal_of_nonpos hr, tsub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Lower bound on the objective set of `(P-S)`: under a valid measurable allocation rule `f`,
when `|ι| - 1 < ∑ i, α_i` and `s ≥ 0`, `s + ∑ i, x_i` is bounded below over all `(x, s)`
feasible for `(P-S)`. -/
theorem bddBelow_sharedCapacity_shared {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {α : ι → ℝ}
    {f : AllocationRule ι} (hf : IsValidAllocation f)
    (hf_meas : ∀ x s, Measurable fun ξ' : ι → ℝ ↦ f x ξ' s)
    (hξ : ∀ i, Measurable (ξ i)) (hα : (Fintype.card ι : ℝ) - 1 < ∑ i, α i) :
    BddBelow {sharedCapacity p.1 p.2 |
      p ∈ {p : (ι → ℝ) × ℝ | 0 ≤ p.2 ∧ IsFeasibleShared P ξ α f p.1 p.2}} := by
  by_cases hα_gt : ∃ i, 1 < α i
  · obtain ⟨i₀, hi₀⟩ := hα_gt
    have hempty : {sharedCapacity p.1 p.2 |
        p ∈ {p : (ι → ℝ) × ℝ | 0 ≤ p.2 ∧ IsFeasibleShared P ξ α f p.1 p.2}} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro p ⟨_, hfeas⟩ _
      have hi₀_le : ENNReal.ofReal (α i₀) ≤ ENNReal.ofReal 1 := by
        calc ENNReal.ofReal (α i₀)
            ≤ P {ω | ξ i₀ ω ≤ p.1 i₀ + f p.1 (fun j ↦ ξ j ω) p.2 i₀} :=
              (isFeasibleShared_iff P ξ α f p.1 p.2).mp hfeas i₀
          _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
          _ = ENNReal.ofReal 1 := by simp
      linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hi₀_le]
    rw [hempty]
    exact bddBelow_empty
  push Not at hα_gt
  let N : ℝ := (Fintype.card ι : ℝ)
  have hγ : 0 < 1 - (N - ∑ i, α i) := by
    rw [show 1 - (N - ∑ i, α i) = (∑ i, α i) - (N - 1) by ring]
    exact sub_pos.mpr hα
  let β : ℝ := min (1 - (N - ∑ i, α i)) (1 / 2)
  have hβ0 : 0 < β := lt_min hγ (by norm_num)
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨(P.map (fun ω ↦ ∑ i, ξ i ω)).quantile β, ?_⟩
  rintro _ ⟨⟨x, s⟩, ⟨hs, hfeas⟩, rfl⟩
  let A : ι → Set Ω := fun i ↦ {ω | ξ i ω ≤ x i + f x (fun j ↦ ξ j ω) s i}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    measurableSet_le (hξ i)
      (measurable_const.add ((measurable_pi_apply i).comp ((hf_meas x s).comp
        (Measurable.of_eval hξ))))
  have hcompl_i : ∀ i, P (A i)ᶜ ≤ ENNReal.ofReal (1 - α i) := by
    intro i
    rw [prob_compl_eq_one_sub (hA_meas i)]
    exact (tsub_le_tsub_left ((isFeasibleShared_iff P ξ α f x s).mp hfeas i) 1).trans
      (one_sub_ofReal_le_ofReal_one_sub (α i))
  have hsum_eq : ∑ i : ι, (1 - α i) = N - ∑ i, α i := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, N]
  have hcompl_inter : P (⋂ i, A i)ᶜ ≤ ENNReal.ofReal (N - ∑ i, α i) := by
    rw [Set.compl_iInter]
    calc P (⋃ i, (A i)ᶜ)
        ≤ ∑ i, P (A i)ᶜ := measure_iUnion_fintype_le P fun i ↦ (A i)ᶜ
      _ ≤ ∑ i, ENNReal.ofReal (1 - α i) := Finset.sum_le_sum fun i _ ↦ hcompl_i i
      _ = ENNReal.ofReal (∑ i, (1 - α i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hα_gt i)).symm
      _ = ENNReal.ofReal (N - ∑ i, α i) := by rw [hsum_eq]
  have hN_sub_nonneg : 0 ≤ N - ∑ i, α i := by
    have hsum_le : ∑ i : ι, α i ≤ N := by
      calc ∑ i : ι, α i
          ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hα_gt i
        _ = N := by simp [N]
    linarith
  have hP_inter : ENNReal.ofReal β ≤ P (⋂ i, A i) := by
    have hcomp : P (⋂ i, A i) = 1 - P (⋂ i, A i)ᶜ := by
      simpa using prob_compl_eq_one_sub (MeasurableSet.iInter hA_meas).compl
    rw [hcomp]
    calc ENNReal.ofReal β
        ≤ ENNReal.ofReal (1 - (N - ∑ i, α i)) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = 1 - ENNReal.ofReal (N - ∑ i, α i) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hN_sub_nonneg]
      _ ≤ 1 - P (⋂ i, A i)ᶜ := tsub_le_tsub_left hcompl_inter 1
  refine quantile_sum_le_sharedCapacity (fun i ↦ (hξ i).aemeasurable) hβ0 hβ1 hP_inter
    fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq]
  have hω_i : ∀ i, ξ i ω ≤ x i + f x (fun j ↦ ξ j ω) s i := Set.mem_iInter.mp hω
  have hsum_f : ∑ i, f x (fun j ↦ ξ j ω) s i ≤ s :=
    ((isValidAllocation_iff f).mp hf).2 x (fun j ↦ ξ j ω) s hs
  calc ∑ i, ξ i ω
      ≤ ∑ i, (x i + f x (fun j ↦ ξ j ω) s i) := Finset.sum_le_sum fun i _ ↦ hω_i i
    _ = (∑ i, x i) + ∑ i, f x (fun j ↦ ξ j ω) s i := Finset.sum_add_distrib
    _ ≤ (∑ i, x i) + s := add_le_add_right hsum_f _
    _ = sharedCapacity x s := by rw [sharedCapacity_def, add_comm]

/-- Infimum upper bound comparing `(P-S)` restricted to `0 ≤ s` with `(P-SI)` when `f` is valid
and measurable, deriving `BddBelow` automatically from `bddBelow_sharedCapacity_shared`. -/
theorem sInf_sharedCapacity_nonneg_s_le_sInf_innerApprox_of_valid {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {α : ι → ℝ} {α₀ : ℝ} {f : AllocationRule ι}
    (hf : IsShortfallMinimizing f) (hf_valid : IsValidAllocation f)
    (hf_meas : ∀ x s, Measurable fun ξ' : ι → ℝ ↦ f x ξ' s)
    (hξ : ∀ i, Measurable (ξ i)) (hα_sum : (Fintype.card ι : ℝ) - 1 < ∑ i, α i)
    (hα₀ : 0 < α₀) (hα : ∀ i, α i ≤ α₀)
    (h_nonempty : {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2}.Nonempty) :
    sInf {sharedCapacity p.1 p.2 |
        p ∈ {p : (ι → ℝ) × ℝ | 0 ≤ p.2 ∧ IsFeasibleShared P ξ α f p.1 p.2}} ≤
      sInf {sharedCapacity p.1 p.2 |
        p ∈ {p : (ι → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ p.1 p.2}} :=
  sInf_sharedCapacity_nonneg_s_le_sInf_innerApprox hf hα₀ hα h_nonempty
    (bddBelow_sharedCapacity_shared hf_valid hf_meas hξ hα_sum)

/-! ### Unconditional non-degenerate 2-driver witness -/

/-- Unconditional non-degenerate 2-driver witness on `Ω = Fin 3` under `uniformOn Set.univ` with
`α_0 = α_1 = 2 / 3` and non-constant demands `ξ`: demonstrates joint feasibility and exercises
`sInf_nonSharedStrictCapacity_eq`, `bddBelow_sharedCapacity_innerApprox`, and
`sInf_sharedCapacity_nonneg_s_le_sInf_innerApprox`. -/
theorem exists_nonDegenerate_innerApprox_witness :
    let P : Measure (Fin 3) := uniformOn Set.univ
    let ξ : Fin 2 → Fin 3 → ℝ := ![ ![0, 1, 2], ![1, 0, 2] ]
    let α : Fin 2 → ℝ := fun _ ↦ 2 / 3
    let α₀ : ℝ := 2 / 3
    ∃ (q : Fin 2 → ℝ) (p : (Fin 2 → ℝ) × ℝ),
      q = quantileCapacity P ξ α ∧
      q 0 = 1 ∧ q 1 = 1 ∧
      sInf {c : ℝ | ∃ x, IsFeasibleNonSharedStrict P ξ α x ∧ nonSharedCapacity x = c} =
        nonSharedCapacity q ∧
      IsFeasibleInnerApprox P ξ α₀ p.1 p.2 ∧
      0 < p.2 ∧
      sharedCapacity p.1 p.2 < nonSharedCapacity q ∧
      BddBelow {sharedCapacity r.1 r.2 |
        r ∈ {r : (Fin 2 → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ r.1 r.2}} ∧
      ∀ (f : AllocationRule (Fin 2)), IsShortfallMinimizing f →
        BddBelow {sharedCapacity r.1 r.2 |
          r ∈ {r : (Fin 2 → ℝ) × ℝ | 0 ≤ r.2 ∧ IsFeasibleShared P ξ α f r.1 r.2}} →
        sInf {sharedCapacity r.1 r.2 |
            r ∈ {r : (Fin 2 → ℝ) × ℝ | 0 ≤ r.2 ∧ IsFeasibleShared P ξ α f r.1 r.2}} ≤
          sInf {sharedCapacity r.1 r.2 |
            r ∈ {r : (Fin 2 → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α₀ r.1 r.2}} := by
  intro P ξ α α₀
  have hξ_meas : ∀ i : Fin 2, Measurable (ξ i) := fun i ↦ measurable_of_finite (ξ i)
  have hP_eval : ∀ (S : Finset (Fin 3)), P (S : Set (Fin 3)) = (S.card : ENNReal) / 3 := by
    intro S
    simp [P, uniformOn_univ]
  have hmap_le : ∀ (i : Fin 2) (t : ℝ),
      (P.map (ξ i)) (Set.Iic t) =
        (((Finset.univ.filter fun ω : Fin 3 ↦ ξ i ω ≤ t).card : ℕ) : ENNReal) / 3 := by
    intro i t
    rw [Measure.map_apply (hξ_meas i) measurableSet_Iic]
    have hset : ξ i ⁻¹' Set.Iic t =
        ((Finset.univ.filter fun ω : Fin 3 ↦ ξ i ω ≤ t : Finset (Fin 3)) : Set (Fin 3)) := by
      ext ω
      simp
    rw [hset, hP_eval]
  have hofReal_23 : ENNReal.ofReal (2 / 3 : ℝ) = (2 : ENNReal) / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hq0 : quantileCapacity P ξ α 0 = 1 := by
    rw [quantileCapacity_def]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff (P.map (ξ 0)) (by norm_num [α]) (by norm_num [α]),
        ← ENNReal.ofReal_le_ofReal_iff (cdf_nonneg _ _),
        ProbabilityTheory.ofReal_cdf (P.map (ξ 0)) 1, hmap_le 0 1]
      have hfil : (Finset.univ.filter fun ω : Fin 3 ↦ ξ 0 ω ≤ 1) = ({0, 1} : Finset (Fin 3)) := by
        ext ω
        fin_cases ω <;> simp [ξ]
      rw [hfil]
      have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      rw [hcard]
      simp [α, hofReal_23]
    · by_contra hlt
      push Not at hlt
      have hprob : IsProbabilityMeasure (P.map (ξ 0)) :=
        (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).mpr inferInstance
      have hcdf : α 0 ≤ cdf (P.map (ξ 0)) ((P.map (ξ 0)).quantile (α 0)) :=
        Measure.le_cdf_quantile (P.map (ξ 0)) (by norm_num [α])
      have hle : ENNReal.ofReal (2 / 3 : ℝ) ≤
          (P.map (ξ 0)) (Set.Iic ((P.map (ξ 0)).quantile (α 0))) := by
        rw [← ProbabilityTheory.ofReal_cdf]
        exact ENNReal.ofReal_le_ofReal hcdf
      rw [hmap_le] at hle
      have hsub : Finset.univ.filter
          (fun ω : Fin 3 ↦ ξ 0 ω ≤ (P.map (ξ 0)).quantile (α 0)) ⊆ {0} := by
        intro ω hω
        rw [Finset.mem_filter] at hω
        have hlt' : (Measure.map ![0, 1, 2] P).quantile (α 0) < 1 := hlt
        fin_cases ω
        · simp
        · exfalso; simp [ξ] at hω; linarith
        · exfalso; simp [ξ] at hω; linarith
      have hcard : (Finset.univ.filter
          fun ω : Fin 3 ↦ ξ 0 ω ≤ (P.map (ξ 0)).quantile (α 0)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (by decide)
      have hle1 : (2 : ENNReal) / 3 ≤ (1 : ENNReal) / 3 := by
        rw [← hofReal_23]
        refine hle.trans ?_
        gcongr
        exact_mod_cast hcard
      have hlt_real : (1 : ENNReal) / 3 < (2 : ENNReal) / 3 :=
        ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)
      exact not_le_of_gt hlt_real hle1
  have hq1 : quantileCapacity P ξ α 1 = 1 := by
    rw [quantileCapacity_def]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff (P.map (ξ 1)) (by norm_num [α]) (by norm_num [α]),
        ← ENNReal.ofReal_le_ofReal_iff (cdf_nonneg _ _),
        ProbabilityTheory.ofReal_cdf (P.map (ξ 1)) 1, hmap_le 1 1]
      have hfil : (Finset.univ.filter fun ω : Fin 3 ↦ ξ 1 ω ≤ 1) = ({0, 1} : Finset (Fin 3)) := by
        ext ω
        fin_cases ω <;> simp [ξ]
      rw [hfil]
      have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      rw [hcard]
      simp [α, hofReal_23]
    · by_contra hlt
      push Not at hlt
      have hprob : IsProbabilityMeasure (P.map (ξ 1)) :=
        (Measure.isProbabilityMeasure_map_iff (hξ_meas 1).aemeasurable).mpr inferInstance
      have hcdf : α 1 ≤ cdf (P.map (ξ 1)) ((P.map (ξ 1)).quantile (α 1)) :=
        Measure.le_cdf_quantile (P.map (ξ 1)) (by norm_num [α])
      have hle : ENNReal.ofReal (2 / 3 : ℝ) ≤
          (P.map (ξ 1)) (Set.Iic ((P.map (ξ 1)).quantile (α 1))) := by
        rw [← ProbabilityTheory.ofReal_cdf]
        exact ENNReal.ofReal_le_ofReal hcdf
      rw [hmap_le] at hle
      have hsub : Finset.univ.filter
          (fun ω : Fin 3 ↦ ξ 1 ω ≤ (P.map (ξ 1)).quantile (α 1)) ⊆ {1} := by
        intro ω hω
        rw [Finset.mem_filter] at hω
        have hlt' : (Measure.map ![1, 0, 2] P).quantile (α 1) < 1 := hlt
        fin_cases ω
        · exfalso; simp [ξ] at hω; linarith
        · simp
        · exfalso; simp [ξ] at hω; linarith
      have hcard : (Finset.univ.filter
          fun ω : Fin 3 ↦ ξ 1 ω ≤ (P.map (ξ 1)).quantile (α 1)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (by decide)
      have hle1 : (2 : ENNReal) / 3 ≤ (1 : ENNReal) / 3 := by
        rw [← hofReal_23]
        refine hle.trans ?_
        gcongr
        exact_mod_cast hcard
      have hlt_real : (1 : ENNReal) / 3 < (2 : ENNReal) / 3 :=
        ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)
      exact not_le_of_gt hlt_real hle1
  let p₀ : (Fin 2 → ℝ) × ℝ := (fun _ ↦ 0, 1)
  have hp₀_feas : IsFeasibleInnerApprox P ξ α₀ p₀.1 p₀.2 := by
    rw [isFeasibleInnerApprox_iff]
    have hsub : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ⊆
        {ω : Fin 3 | totalShortfall p₀.1 (fun j ↦ ξ j ω) ≤ p₀.2} := by
      intro ω hω
      rw [Finset.mem_coe] at hω
      fin_cases ω <;>
        simp [p₀, ξ, totalShortfall_def, shortfall_def, Fin.sum_univ_two] at hω ⊢
    calc ENNReal.ofReal α₀
        = (2 : ENNReal) / 3 := hofReal_23
      _ = P (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
          rw [hP_eval]
          have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
          rw [hcard]
          norm_num
      _ ≤ P {ω : Fin 3 | totalShortfall p₀.1 (fun j ↦ ξ j ω) ≤ p₀.2} := measure_mono hsub
  have hcap_lt : sharedCapacity p₀.1 p₀.2 < nonSharedCapacity (quantileCapacity P ξ α) := by
    rw [sharedCapacity_def, nonSharedCapacity_def, Fin.sum_univ_two, Fin.sum_univ_two, hq0, hq1]
    norm_num [p₀]
  refine ⟨quantileCapacity P ξ α, p₀, rfl, hq0, hq1,
    sInf_nonSharedStrictCapacity_eq (fun _ ↦ by norm_num [α]) (fun _ ↦ by norm_num [α]) hξ_meas,
    hp₀_feas, by norm_num [p₀], hcap_lt,
    bddBelow_sharedCapacity_innerApprox (by norm_num [α₀]) hξ_meas,
    fun f hf hbdd ↦ sInf_sharedCapacity_nonneg_s_le_sInf_innerApprox hf (by norm_num [α₀])
      (fun _ ↦ le_rfl) ⟨p₀, hp₀_feas⟩ hbdd⟩

end

end Papers.arxiv_2304_10461
