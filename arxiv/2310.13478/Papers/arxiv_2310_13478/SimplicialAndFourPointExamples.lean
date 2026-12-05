module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis González-De La Fuente, Alicia
   Nieto-Reyes, Pedro Terán, "Statistical depth and support medians for fuzzy data",
   arXiv:2310.13478 (2023-10-20), https://arxiv.org/abs/2310.13478. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2310.13478/README.md.
-/

public import Papers.arxiv_2310_13478.OneMedianAndP3b
public import Papers.arxiv_2310_13478.TukeyAndProjection
public import Papers.arxiv_2310_13478.SimplicialMedians
public import PaperLib.Probability.Cdf.Basic

/-!
# Worked Examples (Part II): Simplicial Counterexample and Four-Point Medians

This module formalizes the remaining worked examples of Luis González-De La Fuente, Alicia
Nieto-Reyes, and Pedro Terán (*Statistical depth and support medians for fuzzy data*,
`arXiv:2310.13478v1`, 2023-10-20) under standard Lean axioms:

- **Example 4.10 (Section 4, lines 543–575)**: piecewise-linear CDF with a jump
  at $2$ where $\Med_s(\mathcal{X}) = \{I_{\{3\}}\}$ differs from $\Med(\mathcal{X}; D_{FS})$
  and $\Med(\mathcal{X}; D_{mS})$ because $D_{FS}(I_{\{3\}}; \mathcal{X}) = 1 / 2 < 0.6558 =
  D_{FS}(I_{\{2\}}; \mathcal{X})$.
- **Examples 4.12 and 4.13 (Section 4, lines 588–645 and lines 655–709)**: explicit 1-median,
  support median, and Tukey depth median sets for four-point fuzzy random numbers.

## Source correspondence

- `Median-20231020bis.tex`:
  - Section 4 (Example 4.10, lines 543–575): `simplicialCounterCDF`,
    `isCdf_simplicialCounterCDF`, `isFuzzyRandomVar_singleton`,
    `example_simplicial_supportMedianSet_eq`, `example_simplicial_fuzzyDepth_three`,
    `example_simplicial_fuzzyDepth_two`, `example_simplicial_modifiedDepth_three`,
    `example_simplicial_modifiedDepth_two`,
    `example_simplicial_supportMedianSet_ne_fuzzyDepthMedianSet`,
    `example_simplicial_supportMedianSet_ne_modifiedDepthMedianSet`.
  - Section 4 (Example 4.12, lines 588–645): `exampleFourPointSymmX`,
    `example_fourPointSymmetric_oneMedianSet_eq`,
    `example_fourPointSymmetric_supportMedianSet_eq`,
    `example_fourPointSymmetric_tukeyDepthMedianSet_eq`.
  - Section 4 (Example 4.13, lines 655–709): `exampleFourPointAsymmX`,
    `example_fourPointAsymmetric_oneMedianSet_eq`,
    `example_fourPointAsymmetric_supportMedianSet_eq`,
    `example_fourPointAsymmetric_tukeyDepthMedianSet_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13478

open _root_.ProbabilityTheory ProbabilityTheory

section FiniteFourPointHelpers

private def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  (1 / (n : ℝ≥0∞)) • Measure.count

private lemma isProbabilityMeasure_uniformFin (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformFinMeasure n) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [uniformFinMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel hn0 hnt

private lemma uniformFin_real_setOf (n : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    (uniformFinMeasure n).real {i : Fin n | p i} =
      ((Finset.univ.filter p).card : ℝ) / n := by
  have heq : ({i : Fin n | p i} : Set (Fin n)) =
      ((Finset.univ.filter p : Finset (Fin n)) : Set (Fin n)) := by
    ext i
    simp
  rw [heq, uniformFinMeasure, Measure.real, smul_apply, smul_eq_mul,
    Measure.count_apply_finset, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast, ENNReal.toReal_natCast, one_div_mul_eq_div]

private lemma isFuzzyRandomVar_of_discrete {Ω E : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (X : Ω → FuzzyConvexBody E) : IsFuzzyRandomVar X :=
  fun _ _ ↦ MeasurableSet.of_discrete

private lemma memFuzzyLp_of_finite {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Ω → FuzzyConvexBody E) (P : Measure Ω) [IsFiniteMeasure P] (r : ℝ) :
    MemFuzzyLp X P r :=
  ⟨isFuzzyRandomVar_of_discrete X, Integrable.of_finite⟩

private lemma medianSet_eq_Icc_of_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {a b : ℝ}
    (hPa : 1 / 2 ≤ P.real {ω | Z ω ≤ a}) (hPb : 1 / 2 ≤ P.real {ω | b ≤ Z ω})
    (hlt : ∀ x < a, P.real {ω | Z ω ≤ x} < 1 / 2)
    (hgt : ∀ x > b, P.real {ω | x ≤ Z ω} < 1 / 2) :
    medianSet P Z = Set.Icc a b := by
  ext x
  rw [mem_medianSet_iff, isMedian_iff, Set.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hax, hxb⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra hxa
    push Not at hxa
    exact (hlt x hxa).not_ge h1
  · by_contra hbx
    push Not at hbx
    exact (hgt x hbx).not_ge h2
  · exact hPa.trans (measureReal_mono fun ω hω ↦ hω.trans hax)
  · exact hPb.trans (measureReal_mono fun ω hω ↦ hxb.trans hω)

private lemma lowerMedian_eq_of_medianSet_eq_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {a b : ℝ}
    (hmed : medianSet P Z = Set.Icc a b) : lowerMedian P Z = a := by
  have h1 : lowerMedian P Z ∈ Set.Icc a b := hmed ▸ lowerMedian_mem_medianSet hZ
  have h2 : a ∈ Set.Icc (lowerMedian P Z) (upperMedian P Z) := by
    rw [← medianSet_eq_Icc hZ, hmed]
    exact ⟨le_rfl, h1.1.trans h1.2⟩
  exact le_antisymm h2.1 h1.1

private lemma upperMedian_eq_of_medianSet_eq_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {a b : ℝ}
    (hmed : medianSet P Z = Set.Icc a b) : upperMedian P Z = b := by
  have h1 : upperMedian P Z ∈ Set.Icc a b := hmed ▸ upperMedian_mem_medianSet hZ
  have h2 : b ∈ Set.Icc (lowerMedian P Z) (upperMedian P Z) := by
    rw [← medianSet_eq_Icc hZ, hmed]
    exact ⟨h1.1.trans h1.2, le_rfl⟩
  exact le_antisymm h1.2 h2.2

private lemma medianSet_uniformFin4_of_sorted {Z : Fin 4 → ℝ}
    (h01 : Z 0 ≤ Z 1) (h12 : Z 1 ≤ Z 2) (h23 : Z 2 ≤ Z 3) :
    medianSet (uniformFinMeasure 4) Z = Set.Icc (Z 1) (Z 2) := by
  have : IsProbabilityMeasure (uniformFinMeasure 4) := isProbabilityMeasure_uniformFin 4
  refine medianSet_eq_Icc_of_bounds ?_ ?_ ?_ ?_
  · rw [uniformFin_real_setOf]
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆
        Finset.univ.filter (fun i : Fin 4 ↦ Z i ≤ Z 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [h01]
    have hcard : (2 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin 4 ↦ Z i ≤ Z 1)).card : ℝ) := by
      have hc : 2 ≤ (Finset.univ.filter (fun i : Fin 4 ↦ Z i ≤ Z 1)).card :=
        le_trans (by decide) (Finset.card_le_card hsub)
      exact_mod_cast hc
    have hn : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hn]
    linarith
  · rw [uniformFin_real_setOf]
    have hsub : ({2, 3} : Finset (Fin 4)) ⊆
        Finset.univ.filter (fun i : Fin 4 ↦ Z 2 ≤ Z i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [h23]
    have hcard : (2 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin 4 ↦ Z 2 ≤ Z i)).card : ℝ) := by
      have hc : 2 ≤ (Finset.univ.filter (fun i : Fin 4 ↦ Z 2 ≤ Z i)).card :=
        le_trans (by decide) (Finset.card_le_card hsub)
      exact_mod_cast hc
    have hn : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hn]
    linarith
  · intro x hx
    rw [uniformFin_real_setOf]
    have hsub : Finset.univ.filter (fun i : Fin 4 ↦ Z i ≤ x) ⊆ ({0} : Finset (Fin 4)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      fin_cases i
      · simp
      · change Z 1 ≤ x at hi; linarith
      · change Z 2 ≤ x at hi; linarith
      · change Z 3 ≤ x at hi; linarith
    have hcard : ((Finset.univ.filter (fun i : Fin 4 ↦ Z i ≤ x)).card : ℝ) ≤ 1 := by
      have hc : (Finset.univ.filter (fun i : Fin 4 ↦ Z i ≤ x)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by decide)
      exact_mod_cast hc
    have hn : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hn]
    linarith
  · intro x hx
    rw [uniformFin_real_setOf]
    have hsub : Finset.univ.filter (fun i : Fin 4 ↦ x ≤ Z i) ⊆ ({3} : Finset (Fin 4)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      fin_cases i
      · change x ≤ Z 0 at hi; linarith
      · change x ≤ Z 1 at hi; linarith
      · change x ≤ Z 2 at hi; linarith
      · simp
    have hcard : ((Finset.univ.filter (fun i : Fin 4 ↦ x ≤ Z i)).card : ℝ) ≤ 1 := by
      have hc : (Finset.univ.filter (fun i : Fin 4 ↦ x ≤ Z i)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by decide)
      exact_mod_cast hc
    have hn : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hn]
    linarith

private lemma medianSet_uniformFin4_of_antitone {Z : Fin 4 → ℝ}
    (h32 : Z 3 ≤ Z 2) (h21 : Z 2 ≤ Z 1) (h10 : Z 1 ≤ Z 0) :
    medianSet (uniformFinMeasure 4) Z = Set.Icc (Z 2) (Z 1) := by
  classical
  have hrev := medianSet_uniformFin4_of_sorted (Z := Z ∘ Fin.rev) h32 h21 h10
  have hcard_eq : ∀ p : ℝ → Prop,
      (Finset.univ.filter (fun i : Fin 4 ↦ p (Z i))).card =
        (Finset.univ.filter (fun i : Fin 4 ↦ p ((Z ∘ Fin.rev) i))).card := by
    intro p
    refine Finset.card_bij (fun i _ ↦ Fin.rev i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ⟨Fin.rev j, ?_, Fin.rev_rev j⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Fin.rev_rev] at hi ⊢
      exact hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
      exact hj
  have heq : medianSet (uniformFinMeasure 4) Z = medianSet (uniformFinMeasure 4) (Z ∘ Fin.rev) := by
    ext x
    simp only [mem_medianSet_iff, isMedian_iff, uniformFin_real_setOf]
    rw [hcard_eq (· ≤ x), hcard_eq (x ≤ ·)]
  exact heq.trans hrev

private lemma sphere_real_eq_one_or_neg_one (u : Metric.sphere (0 : ℝ) 1) :
    (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
  have hn := mem_sphere_zero_iff_norm.mp u.2
  rw [Real.norm_eq_abs, abs_eq zero_le_one] at hn
  exact hn

end FiniteFourPointHelpers

section ExampleSimplicial

/-- Piecewise-linear cumulative distribution function with a jump of `0.20` at `2`
(Example 4.10, Section 4, lines 543–575). -/
@[expose] def simplicialCounterCDF (x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x < 2 then (29 / 200) * x
  else if x < 53 then (1 / 100) * x + (47 / 100)
  else 1

/-- Definitional unfolding of `simplicialCounterCDF`. -/
lemma simplicialCounterCDF_def (x : ℝ) :
    simplicialCounterCDF x =
      if x < 0 then 0
      else if x < 2 then (29 / 200) * x
      else if x < 53 then (1 / 100) * x + (47 / 100)
      else 1 :=
  rfl

/-- `simplicialCounterCDF` is a genuine cumulative distribution function (`IsCdf`). -/
theorem isCdf_simplicialCounterCDF : IsCdf simplicialCounterCDF := by
  rw [isCdf_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp only [simplicialCounterCDF]
    split_ifs <;> linarith
  · intro x
    by_cases hx0 : x < 0
    · refine (continuous_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp [simplicialCounterCDF, hx0])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx0)] with y hy
      simp [simplicialCounterCDF, Set.mem_Iio.mp hy]
    · by_cases hx2 : x < 2
      · refine (((continuous_const (y := (29 / 200 : ℝ))).mul
          continuous_id).continuousWithinAt).congr_of_eventuallyEq ?_
          (by simp [simplicialCounterCDF, hx0, hx2])
        have hmem : Set.Iio (2 : ℝ) ∈ 𝓝[Set.Ici x] x := nhdsWithin_le_nhds (Iio_mem_nhds hx2)
        filter_upwards [hmem, self_mem_nhdsWithin] with y hy2 hyx
        have hy0 : ¬ y < 0 := not_lt.mpr ((not_lt.mp hx0).trans hyx)
        simp [simplicialCounterCDF, hy0, Set.mem_Iio.mp hy2]
      · by_cases hx53 : x < 53
        · refine ((((continuous_const (y := (1 / 100 : ℝ))).mul continuous_id).add
            (continuous_const (y := (47 / 100 : ℝ)))).continuousWithinAt).congr_of_eventuallyEq
            ?_ (by simp [simplicialCounterCDF, hx0, hx2, hx53])
          have hmem : Set.Iio (53 : ℝ) ∈ 𝓝[Set.Ici x] x := nhdsWithin_le_nhds (Iio_mem_nhds hx53)
          filter_upwards [hmem, self_mem_nhdsWithin] with y hy53 hyx
          have hy2 : ¬ y < 2 := not_lt.mpr ((not_lt.mp hx2).trans hyx)
          have hy0 : ¬ y < 0 := not_lt.mpr (by linarith [not_lt.mp hx2, Set.mem_Ici.mp hyx])
          simp [simplicialCounterCDF, hy0, hy2, Set.mem_Iio.mp hy53]
        · refine (continuous_const (y := (1 : ℝ))).continuousWithinAt.congr_of_eventuallyEq ?_
            (by simp [simplicialCounterCDF, hx0, hx2, hx53])
          filter_upwards [self_mem_nhdsWithin] with y hyx
          have hy53 : ¬ y < 53 := not_lt.mpr ((not_lt.mp hx53).trans hyx)
          have hy2 : ¬ y < 2 := not_lt.mpr (by linarith [not_lt.mp hx53, Set.mem_Ici.mp hyx])
          have hy0 : ¬ y < 0 := not_lt.mpr (by linarith [not_lt.mp hx53, Set.mem_Ici.mp hyx])
          simp [simplicialCounterCDF, hy0, hy2, hy53]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simp [simplicialCounterCDF, hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (53 : ℝ)] with x hx
    have hx0 : ¬ x < 0 := by linarith
    have hx2 : ¬ x < 2 := by linarith
    have hx53 : ¬ x < 53 := not_lt.mpr hx
    simp [simplicialCounterCDF, hx0, hx2, hx53]

/-- The crisp embedding `x ↦ I_{\{x\}}` is a fuzzy random variable on any T2 Borel space. -/
theorem isFuzzyRandomVar_singleton {E : Type*} [TopologicalSpace E] [T2Space E]
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsFuzzyRandomVar (FuzzyConvexBody.singleton : E → FuzzyConvexBody E) := by
  intro α K
  have hset : {x : E | (((FuzzyConvexBody.singleton x).alphaCutBody α : Set E) ∩
      (K : Set E)).Nonempty} = (K : Set E) := by
    ext x
    simp only [FuzzyConvexBody.coe_alphaCutBody_singleton, Set.singleton_inter_nonempty,
      SetLike.mem_coe, Set.mem_ofPred_eq]
  rw [hset]
  exact K.isCompact.isClosed.measurableSet

private def simplicialCounterMeasure : Measure ℝ :=
  isCdf_simplicialCounterCDF.toStieltjesFunction.measure

private instance : IsProbabilityMeasure simplicialCounterMeasure :=
  isCdf_simplicialCounterCDF.isProbabilityMeasure_measure

private lemma cdf_simplicialCounterMeasure_eq :
    (cdf simplicialCounterMeasure : ℝ → ℝ) = simplicialCounterCDF :=
  isCdf_simplicialCounterCDF.cdf_measure

private lemma simplicialCounterMeasure_real_Ioc {a b : ℝ} (hab : a ≤ b) :
    simplicialCounterMeasure.real (Set.Ioc a b) =
      simplicialCounterCDF b - simplicialCounterCDF a := by
  rw [Measure.real, simplicialCounterMeasure, StieltjesFunction.measure_Ioc,
    isCdf_simplicialCounterCDF.coe_toStieltjesFunction,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (isCdf_simplicialCounterCDF.monotone hab))]

private lemma simplicialCounterMeasure_real_singleton (x : ℝ)
    {l : ℝ} (hl : Tendsto (fun n : ℕ ↦ simplicialCounterCDF x -
      simplicialCounterCDF (x - 1 / ((n : ℝ) + 1))) atTop (nhds l)) :
    simplicialCounterMeasure.real {x} = l := by
  have hinter : ({x} : Set ℝ) = ⋂ n : ℕ, Set.Ioc (x - 1 / ((n : ℝ) + 1)) x := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_Ioc]
    refine ⟨fun hy n ↦ ?_, fun h ↦ le_antisymm (h 0).2 ?_⟩
    · subst hy
      refine ⟨sub_lt_self _ (by positivity), le_rfl⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have hN' := (h N).1
      have hdiv : 1 / ((N : ℝ) + 1) < ε := by simpa using hN
      linarith
  have hanti : Antitone (fun n : ℕ ↦ Set.Ioc (x - 1 / ((n : ℝ) + 1)) x) := by
    intro m n hmn
    refine Set.Ioc_subset_Ioc_left (sub_le_sub_left ?_ x)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have ht := tendsto_measure_iInter_atTop (μ := simplicialCounterMeasure)
    (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti
    ⟨0, measure_ne_top simplicialCounterMeasure _⟩
  rw [← hinter] at ht
  have ht_real := (ENNReal.tendsto_toReal (measure_ne_top simplicialCounterMeasure {x})).comp ht
  change Tendsto
      (fun n : ℕ ↦ (simplicialCounterMeasure (Set.Ioc (x - 1 / ((n : ℝ) + 1)) x)).toReal)
      atTop (nhds (simplicialCounterMeasure.real {x})) at ht_real
  have heq_fn :
      (fun n : ℕ ↦ (simplicialCounterMeasure (Set.Ioc (x - 1 / ((n : ℝ) + 1)) x)).toReal) =
        fun n : ℕ ↦ simplicialCounterCDF x - simplicialCounterCDF (x - 1 / ((n : ℝ) + 1)) := by
    ext n
    exact simplicialCounterMeasure_real_Ioc (sub_le_self x (by positivity))
  rw [heq_fn] at ht_real
  exact tendsto_nhds_unique ht_real hl

private lemma simplicialCounterMeasure_real_three :
    simplicialCounterMeasure.real {3} = 0 := by
  refine simplicialCounterMeasure_real_singleton 3 ?_
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 100 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa only [one_div, mul_zero] using
      (tendsto_const_nhds (x := (1 / 100 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3_val : simplicialCounterCDF 3 = 1 / 2 := by
    simp [simplicialCounterCDF]; norm_num
  have hsub_val : simplicialCounterCDF (3 - 1 / ((n : ℝ) + 1)) =
      (1 / 100) * (3 - 1 / ((n : ℝ) + 1)) + 47 / 100 := by
    have h0 : ¬ (3 - 1 / ((n : ℝ) + 1) < 0) := by linarith
    have h2 : ¬ (3 - 1 / ((n : ℝ) + 1) < 2) := by linarith
    have h53 : 3 - 1 / ((n : ℝ) + 1) < 53 := by linarith
    rw [simplicialCounterCDF_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd h53 h]
  rw [h3_val, hsub_val]
  ring

private lemma simplicialCounterMeasure_real_two :
    simplicialCounterMeasure.real {2} = 1 / 5 := by
  refine simplicialCounterMeasure_real_singleton 2 ?_
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) + (29 / 200) * (1 / ((n : ℝ) + 1)))
      atTop (nhds (1 / 5)) := by
    simpa only [one_div, mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 / 5 : ℝ))).add
        ((tendsto_const_nhds (x := (29 / 200 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2_val : simplicialCounterCDF 2 = 49 / 100 := by
    simp [simplicialCounterCDF]; norm_num
  have hsub_val : simplicialCounterCDF (2 - 1 / ((n : ℝ) + 1)) =
      (29 / 200) * (2 - 1 / ((n : ℝ) + 1)) := by
    have h0 : ¬ (2 - 1 / ((n : ℝ) + 1) < 0) := by linarith
    have h2 : 2 - 1 / ((n : ℝ) + 1) < 2 := sub_lt_self _ (by positivity)
    rw [simplicialCounterCDF_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
  rw [h2_val, hsub_val]
  ring

private lemma simplicialCounterMeasure_real_Iic (x : ℝ) :
    simplicialCounterMeasure.real (Set.Iic x) = simplicialCounterCDF x := by
  rw [← cdf_eq_real, cdf_simplicialCounterMeasure_eq]

private lemma simplicialCounterMeasure_real_Ici (x : ℝ) :
    simplicialCounterMeasure.real (Set.Ici x) =
      1 - simplicialCounterCDF x + simplicialCounterMeasure.real {x} := by
  have hd : Disjoint (Set.Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have h1 : simplicialCounterMeasure.real (Set.Ici x) +
      simplicialCounterMeasure.real (Set.Iio x) = 1 := by
    rw [← Set.compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
    ring
  have h2 : simplicialCounterMeasure.real (Set.Iio x) + simplicialCounterMeasure.real {x} =
      simplicialCounterCDF x := by
    rw [← measureReal_union hd (measurableSet_singleton x)
      (measure_ne_top _ _) (measure_ne_top _ _), Set.Iio_union_right,
      simplicialCounterMeasure_real_Iic]
  linarith

private lemma simplicialCounter_medianSet_id :
    medianSet simplicialCounterMeasure id = {3} := by
  rw [← Set.Icc_self]
  refine medianSet_eq_Icc_of_bounds ?_ ?_ ?_ ?_
  · change 1 / 2 ≤ simplicialCounterMeasure.real (Set.Iic 3)
    rw [simplicialCounterMeasure_real_Iic]
    simp [simplicialCounterCDF]; norm_num
  · change 1 / 2 ≤ simplicialCounterMeasure.real (Set.Ici 3)
    rw [simplicialCounterMeasure_real_Ici, simplicialCounterMeasure_real_three]
    simp [simplicialCounterCDF]; norm_num
  · intro x hx
    change simplicialCounterMeasure.real (Set.Iic x) < 1 / 2
    rw [simplicialCounterMeasure_real_Iic]
    dsimp only [simplicialCounterCDF]
    split_ifs <;> linarith
  · intro x hx
    change simplicialCounterMeasure.real (Set.Ici x) < 1 / 2
    let z : ℝ := (x + 3) / 2
    have hz_gt : 3 < z := by dsimp [z]; linarith
    have hz_lt : z < x := by dsimp [z]; linarith
    have hsub : simplicialCounterMeasure.real (Set.Ici x) ≤
        simplicialCounterMeasure.real (Set.Ioi z) :=
      measureReal_mono (fun y hy ↦ hz_lt.trans_le hy)
    have hIoi : simplicialCounterMeasure.real (Set.Ioi z) = 1 - simplicialCounterCDF z := by
      rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
        simplicialCounterMeasure_real_Iic]
    have hgt : 1 / 2 < simplicialCounterCDF z := by
      dsimp only [simplicialCounterCDF]
      split_ifs <;> linarith
    linarith

private lemma simplicialCounter_prob_Icc (y : ℝ) :
    (iidSampleMeasure (Module.finrank ℝ ℝ + 1) simplicialCounterMeasure).real
      {ωs : Fin (Module.finrank ℝ ℝ + 1) → ℝ |
        y ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ωs i))
          (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ωs i))} =
      1 - (1 - simplicialCounterCDF y) ^ 2 -
        (simplicialCounterCDF y - simplicialCounterMeasure.real {y}) ^ 2 := by
  have hdim : Module.finrank ℝ ℝ + 1 = 2 := by rw [Module.finrank_self ℝ]
  have hp := prob_mem_Icc_iid_min_max (P := simplicialCounterMeasure) measurable_id
    (by positivity : 0 < Module.finrank ℝ ℝ + 1) y
  rw [Measure.map_id, cdf_simplicialCounterMeasure_eq] at hp
  have hp2 :
      (iidSampleMeasure (Module.finrank ℝ ℝ + 1) simplicialCounterMeasure).real
        {ωs : Fin (Module.finrank ℝ ℝ + 1) → ℝ |
          y ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ωs i))
            (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ωs i))} =
      1 - (1 - simplicialCounterCDF y) ^ (Module.finrank ℝ ℝ + 1) -
        (simplicialCounterCDF y - simplicialCounterMeasure.real {y}) ^
          (Module.finrank ℝ ℝ + 1) :=
    hp
  rw [hp2, hdim]

private lemma simplicialCounter_singleton_prob (y : ℝ) (u : Metric.sphere (0 : ℝ) 1)
    (α : Set.Icc (0 : ℝ) 1) :
    (iidSampleMeasure (Module.finrank ℝ ℝ + 1) simplicialCounterMeasure).real
      {ωs : Fin (Module.finrank ℝ ℝ + 1) → ℝ |
        (FuzzyConvexBody.singleton y).supportFun (u : ℝ) α ∈
          Set.Icc
            (simplicialMin (FuzzyConvexBody.singleton : ℝ → FuzzyConvexBody ℝ) (u : ℝ) α ωs)
            (simplicialMax (FuzzyConvexBody.singleton : ℝ → FuzzyConvexBody ℝ) (u : ℝ) α ωs)} =
      1 - (1 - simplicialCounterCDF y) ^ 2 -
        (simplicialCounterCDF y - simplicialCounterMeasure.real {y}) ^ 2 := by
  change (iidSampleMeasure (Module.finrank ℝ ℝ + 1) simplicialCounterMeasure).real
      {ωs : Fin (Module.finrank ℝ ℝ + 1) → ℝ |
        (FuzzyConvexBody.singleton y).supportFun (u : ℝ) α ∈
          Set.Icc
            (Finset.univ.inf' Finset.univ_nonempty
              (fun i ↦ (FuzzyConvexBody.singleton (ωs i)).supportFun (u : ℝ) α))
            (Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ (FuzzyConvexBody.singleton (ωs i)).supportFun (u : ℝ) α))} = _
  rcases sphere_real_eq_one_or_neg_one u with hu | hu
  · have hset :
        {ωs : Fin (Module.finrank ℝ ℝ + 1) → ℝ |
          (FuzzyConvexBody.singleton y).supportFun (u : ℝ) α ∈
            Set.Icc
              (Finset.univ.inf' Finset.univ_nonempty
                (fun i ↦ (FuzzyConvexBody.singleton (ωs i)).supportFun (u : ℝ) α))
              (Finset.univ.sup' Finset.univ_nonempty
                (fun i ↦ (FuzzyConvexBody.singleton (ωs i)).supportFun (u : ℝ) α))} =
          {ωs | y ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ωs i))
            (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ωs i))} := by
      ext ωs
      simp [FuzzyConvexBody.supportFun_singleton, hu]
    rw [hset, simplicialCounter_prob_Icc]
  · have hset :
        {ωs : Fin (Module.finrank ℝ ℝ + 1) → ℝ |
          (FuzzyConvexBody.singleton y).supportFun (u : ℝ) α ∈
            Set.Icc
              (Finset.univ.inf' Finset.univ_nonempty
                (fun i ↦ (FuzzyConvexBody.singleton (ωs i)).supportFun (u : ℝ) α))
              (Finset.univ.sup' Finset.univ_nonempty
                (fun i ↦ (FuzzyConvexBody.singleton (ωs i)).supportFun (u : ℝ) α))} =
          {ωs | y ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ωs i))
            (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ωs i))} := by
      ext ωs
      simp only [Set.mem_ofPred_eq, Set.mem_Icc,
        FuzzyConvexBody.supportFun_singleton, hu, RCLike.inner_apply, conj_trivial,
        neg_one_mul, Finset.inf'_le_iff, Finset.le_sup'_iff,
        Finset.mem_univ, true_and, neg_le_neg_iff]
      tauto
    rw [hset, simplicialCounter_prob_Icc]

private lemma simplicialCounter_fuzzyDepth_singleton (y : ℝ) :
    fuzzySimplicialDepth (FuzzyConvexBody.singleton y) FuzzyConvexBody.singleton
      simplicialCounterMeasure =
      1 - (1 - simplicialCounterCDF y) ^ 2 -
        (simplicialCounterCDF y - simplicialCounterMeasure.real {y}) ^ 2 := by
  rw [fuzzySimplicialDepth_eq_iInf_integral isFuzzyRandomVar_singleton]
  have hinner : ∀ u : Metric.sphere (0 : ℝ) 1,
      (∫ α : Set.Icc (0 : ℝ) 1,
        (iidSampleMeasure (Module.finrank ℝ ℝ + 1) simplicialCounterMeasure).real
          {ωs | (FuzzyConvexBody.singleton y).supportFun (u : ℝ) α ∈
            Set.Icc
              (simplicialMin (FuzzyConvexBody.singleton : ℝ → FuzzyConvexBody ℝ) (u : ℝ) α ωs)
              (simplicialMax (FuzzyConvexBody.singleton : ℝ → FuzzyConvexBody ℝ) (u : ℝ) α ωs)}
        ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))) =
        1 - (1 - simplicialCounterCDF y) ^ 2 -
          (simplicialCounterCDF y - simplicialCounterMeasure.real {y}) ^ 2 := by
    intro u
    have hcongr :
        (fun α : Set.Icc (0 : ℝ) 1 ↦
          (iidSampleMeasure (Module.finrank ℝ ℝ + 1) simplicialCounterMeasure).real
            {ωs | (FuzzyConvexBody.singleton y).supportFun (u : ℝ) α ∈
              Set.Icc
                (simplicialMin (FuzzyConvexBody.singleton : ℝ → FuzzyConvexBody ℝ) (u : ℝ) α ωs)
                (simplicialMax (FuzzyConvexBody.singleton : ℝ → FuzzyConvexBody ℝ) (u : ℝ) α ωs)}) =
          fun _ ↦ 1 - (1 - simplicialCounterCDF y) ^ 2 -
            (simplicialCounterCDF y - simplicialCounterMeasure.real {y}) ^ 2 :=
      funext fun α ↦ simplicialCounter_singleton_prob y u α
    rw [hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]
  simp_rw [hinner]
  exact ciInf_const

private lemma simplicialCounter_modifiedDepth_singleton (y : ℝ) :
    modifiedSimplicialDepth (FuzzyConvexBody.singleton y) FuzzyConvexBody.singleton
      simplicialCounterMeasure =
      1 - (1 - simplicialCounterCDF y) ^ 2 -
        (simplicialCounterCDF y - simplicialCounterMeasure.real {y}) ^ 2 := by
  rw [modifiedSimplicialDepth_eq_integral isFuzzyRandomVar_singleton]
  have hcongr :
      (fun p : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
        (iidSampleMeasure (Module.finrank ℝ ℝ + 1) simplicialCounterMeasure).real
          {ωs | (FuzzyConvexBody.singleton y).supportFun (p.1 : ℝ) p.2 ∈
            Set.Icc
              (simplicialMin (FuzzyConvexBody.singleton : ℝ → FuzzyConvexBody ℝ) (p.1 : ℝ) p.2 ωs)
              (simplicialMax (FuzzyConvexBody.singleton : ℝ → FuzzyConvexBody ℝ)
                (p.1 : ℝ) p.2 ωs)}) =
        fun _ ↦ 1 - (1 - simplicialCounterCDF y) ^ 2 -
          (simplicialCounterCDF y - simplicialCounterMeasure.real {y}) ^ 2 :=
    funext fun p ↦ simplicialCounter_singleton_prob y p.1 p.2
  rw [hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- **Example 4.10** (Eq. (16), line 560): For
$\mathcal{X} = I_{\{X\}}$ where $X$ has CDF `simplicialCounterCDF`,
$\Med_s(\mathcal{X}) = \{I_{\{3\}}\}$. -/
theorem example_simplicial_supportMedianSet_eq :
    supportMedianSet FuzzyConvexBody.singleton
      isCdf_simplicialCounterCDF.toStieltjesFunction.measure =
      {FuzzyConvexBody.singleton 3} := by
  change supportMedianSet FuzzyConvexBody.singleton simplicialCounterMeasure =
    {FuzzyConvexBody.singleton 3}
  have hmed_neg : medianSet simplicialCounterMeasure (-id) = {-3} := by
    rw [medianSet_eq_Icc measurable_id.neg]
    change Set.Icc (lowerMedian simplicialCounterMeasure fun ω ↦ -id ω)
      (upperMedian simplicialCounterMeasure fun ω ↦ -id ω) = {-3}
    rw [lowerMedian_neg measurable_id,
      upperMedian_neg measurable_id,
      lowerMedian_eq_of_medianSet_eq_Icc measurable_id
        (by rw [simplicialCounter_medianSet_id, Set.Icc_self]),
      upperMedian_eq_of_medianSet_eq_Icc measurable_id
        (by rw [simplicialCounter_medianSet_id, Set.Icc_self]),
      Set.Icc_self]
  ext A
  rw [mem_supportMedianSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hA
    rw [FuzzyConvexBody.eq_iff_supportFun_eq_sphere]
    intro u α
    have hm := hA u α
    rcases sphere_real_eq_one_or_neg_one u with hu | hu
    · have hfn : (fun ω : ℝ ↦ (FuzzyConvexBody.singleton ω).supportFun (u : ℝ) α) = id := by
        ext ω; simp [FuzzyConvexBody.supportFun_singleton, hu]
      rw [hfn, simplicialCounter_medianSet_id, Set.mem_singleton_iff] at hm
      rw [hm, FuzzyConvexBody.supportFun_singleton, hu]
      norm_num
    · have hfn :
          (fun ω : ℝ ↦ (FuzzyConvexBody.singleton ω).supportFun (u : ℝ) α) = -id := by
        ext ω; simp [FuzzyConvexBody.supportFun_singleton, hu]
      rw [hfn, hmed_neg, Set.mem_singleton_iff] at hm
      rw [hm, FuzzyConvexBody.supportFun_singleton, hu]
      norm_num
  · rintro rfl u α
    rcases sphere_real_eq_one_or_neg_one u with hu | hu
    · have hfn : (fun ω : ℝ ↦ (FuzzyConvexBody.singleton ω).supportFun (u : ℝ) α) = id := by
        ext ω; simp [FuzzyConvexBody.supportFun_singleton, hu]
      rw [hfn, simplicialCounter_medianSet_id, Set.mem_singleton_iff]
      simp [FuzzyConvexBody.supportFun_singleton, hu]
    · have hfn :
          (fun ω : ℝ ↦ (FuzzyConvexBody.singleton ω).supportFun (u : ℝ) α) = -id := by
        ext ω; simp [FuzzyConvexBody.supportFun_singleton, hu]
      rw [hfn, hmed_neg, Set.mem_singleton_iff]
      simp [FuzzyConvexBody.supportFun_singleton, hu]

/-- **Example 4.10** (line 568): $D_{FS}(I_{\{3\}}; \mathcal{X}) = 1 / 2$. -/
theorem example_simplicial_fuzzyDepth_three :
    fuzzySimplicialDepth (FuzzyConvexBody.singleton 3) FuzzyConvexBody.singleton
      isCdf_simplicialCounterCDF.toStieltjesFunction.measure = 1 / 2 := by
  change fuzzySimplicialDepth (FuzzyConvexBody.singleton 3) FuzzyConvexBody.singleton
    simplicialCounterMeasure = 1 / 2
  rw [simplicialCounter_fuzzyDepth_singleton, simplicialCounterMeasure_real_three]
  have h3 : simplicialCounterCDF 3 = 1 / 2 := by simp [simplicialCounterCDF]; norm_num
  rw [h3]
  norm_num

/-- **Example 4.10** (line 572):
$D_{FS}(I_{\{2\}}; \mathcal{X}) = 6558 / 10000 = 0.6558$. -/
theorem example_simplicial_fuzzyDepth_two :
    fuzzySimplicialDepth (FuzzyConvexBody.singleton 2) FuzzyConvexBody.singleton
      isCdf_simplicialCounterCDF.toStieltjesFunction.measure = 6558 / 10000 := by
  change fuzzySimplicialDepth (FuzzyConvexBody.singleton 2) FuzzyConvexBody.singleton
    simplicialCounterMeasure = 6558 / 10000
  rw [simplicialCounter_fuzzyDepth_singleton, simplicialCounterMeasure_real_two]
  have h2 : simplicialCounterCDF 2 = 49 / 100 := by simp [simplicialCounterCDF]; norm_num
  rw [h2]
  norm_num

/-- **Example 4.10** (line 574): $D_{mS}(I_{\{3\}}; \mathcal{X}) = 1 / 2$. -/
theorem example_simplicial_modifiedDepth_three :
    modifiedSimplicialDepth (FuzzyConvexBody.singleton 3) FuzzyConvexBody.singleton
      isCdf_simplicialCounterCDF.toStieltjesFunction.measure = 1 / 2 := by
  change modifiedSimplicialDepth (FuzzyConvexBody.singleton 3) FuzzyConvexBody.singleton
    simplicialCounterMeasure = 1 / 2
  rw [simplicialCounter_modifiedDepth_singleton, simplicialCounterMeasure_real_three]
  have h3 : simplicialCounterCDF 3 = 1 / 2 := by simp [simplicialCounterCDF]; norm_num
  rw [h3]
  norm_num

/-- **Example 4.10** (line 574):
$D_{mS}(I_{\{2\}}; \mathcal{X}) = 6558 / 10000 = 0.6558$. -/
theorem example_simplicial_modifiedDepth_two :
    modifiedSimplicialDepth (FuzzyConvexBody.singleton 2) FuzzyConvexBody.singleton
      isCdf_simplicialCounterCDF.toStieltjesFunction.measure = 6558 / 10000 := by
  change modifiedSimplicialDepth (FuzzyConvexBody.singleton 2) FuzzyConvexBody.singleton
    simplicialCounterMeasure = 6558 / 10000
  rw [simplicialCounter_modifiedDepth_singleton, simplicialCounterMeasure_real_two]
  have h2 : simplicialCounterCDF 2 = 49 / 100 := by simp [simplicialCounterCDF]; norm_num
  rw [h2]
  norm_num

/-- **Example 4.10** (line 574):
$\Med_s(\mathcal{X}) \neq \Med(\mathcal{X}; D_{FS})$. -/
theorem example_simplicial_supportMedianSet_ne_fuzzyDepthMedianSet :
    supportMedianSet FuzzyConvexBody.singleton
      isCdf_simplicialCounterCDF.toStieltjesFunction.measure ≠
      depthMedianSet fuzzySimplicialDepth FuzzyConvexBody.singleton
        isCdf_simplicialCounterCDF.toStieltjesFunction.measure := by
  intro heq
  have h3 : FuzzyConvexBody.singleton 3 ∈
      depthMedianSet fuzzySimplicialDepth FuzzyConvexBody.singleton
        isCdf_simplicialCounterCDF.toStieltjesFunction.measure := by
    rw [← heq, example_simplicial_supportMedianSet_eq]
    exact Set.mem_singleton _
  rw [mem_depthMedianSet_iff] at h3
  have hle := h3 (FuzzyConvexBody.singleton 2)
  rw [example_simplicial_fuzzyDepth_two, example_simplicial_fuzzyDepth_three] at hle
  norm_num at hle

/-- **Example 4.10** (line 574):
$\Med_s(\mathcal{X}) \neq \Med(\mathcal{X}; D_{mS})$. -/
theorem example_simplicial_supportMedianSet_ne_modifiedDepthMedianSet :
    supportMedianSet FuzzyConvexBody.singleton
      isCdf_simplicialCounterCDF.toStieltjesFunction.measure ≠
      depthMedianSet modifiedSimplicialDepth FuzzyConvexBody.singleton
        isCdf_simplicialCounterCDF.toStieltjesFunction.measure := by
  intro heq
  have h3 : FuzzyConvexBody.singleton 3 ∈
      depthMedianSet modifiedSimplicialDepth FuzzyConvexBody.singleton
        isCdf_simplicialCounterCDF.toStieltjesFunction.measure := by
    rw [← heq, example_simplicial_supportMedianSet_eq]
    exact Set.mem_singleton _
  rw [mem_depthMedianSet_iff] at h3
  have hle := h3 (FuzzyConvexBody.singleton 2)
  rw [example_simplicial_modifiedDepth_two, example_simplicial_modifiedDepth_three] at hle
  norm_num at hle

end ExampleSimplicial

section FourPointExamples

/-- Equiprobable four-point fuzzy random variable taking values `T(1, 2, 3)`, `I_{\{4\}}`,
`I_{\{5\}}`, and `T(6, 6, 7)` (Example 4.12, Section 4, lines 588–645). -/
@[expose] def exampleFourPointSymmX : Fin 4 → FuzzyConvexBody ℝ
  | 0 => FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
  | 1 => FuzzyConvexBody.singleton 4
  | 2 => FuzzyConvexBody.singleton 5
  | 3 => FuzzyConvexBody.triangular (by norm_num : (6 : ℝ) ≤ 6) (by norm_num : (6 : ℝ) ≤ 7)

/-- Definitional unfolding of `exampleFourPointSymmX`. -/
lemma exampleFourPointSymmX_def :
    exampleFourPointSymmX = fun i : Fin 4 ↦
      match i with
      | 0 => FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
      | 1 => FuzzyConvexBody.singleton 4
      | 2 => FuzzyConvexBody.singleton 5
      | 3 => FuzzyConvexBody.triangular (by norm_num : (6 : ℝ) ≤ 6) (by norm_num : (6 : ℝ) ≤ 7) :=
  rfl

/-- Evaluation of `exampleFourPointSymmX` at `0`. -/
@[simp] lemma exampleFourPointSymmX_zero :
    exampleFourPointSymmX 0 =
      FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) :=
  rfl

/-- Evaluation of `exampleFourPointSymmX` at `1`. -/
@[simp] lemma exampleFourPointSymmX_one :
    exampleFourPointSymmX 1 = FuzzyConvexBody.singleton 4 :=
  rfl

/-- Evaluation of `exampleFourPointSymmX` at `2`. -/
@[simp] lemma exampleFourPointSymmX_two :
    exampleFourPointSymmX 2 = FuzzyConvexBody.singleton 5 :=
  rfl

/-- Evaluation of `exampleFourPointSymmX` at `3`. -/
@[simp] lemma exampleFourPointSymmX_three :
    exampleFourPointSymmX 3 =
      FuzzyConvexBody.triangular (by norm_num : (6 : ℝ) ≤ 6) (by norm_num : (6 : ℝ) ≤ 7) :=
  rfl

private lemma exampleFourPointSymmX_medianSet_one (α : Set.Icc (0 : ℝ) 1) :
    medianSet (uniformFinMeasure 4) (fun i ↦ (exampleFourPointSymmX i).supportFun 1 α) =
      Set.Icc 4 5 := by
  have h0 : (exampleFourPointSymmX 0).supportFun 1 α = 3 - α.1 * (3 - 2) :=
    FuzzyConvexBody.supportFun_triangular_one (by norm_num) (by norm_num) α
  have h1 : (exampleFourPointSymmX 1).supportFun 1 α = 4 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have h2 : (exampleFourPointSymmX 2).supportFun 1 α = 5 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have h3 : (exampleFourPointSymmX 3).supportFun 1 α = 7 - α.1 * (7 - 6) :=
    FuzzyConvexBody.supportFun_triangular_one (by norm_num) (by norm_num) α
  have hs := medianSet_uniformFin4_of_sorted
    (Z := fun i ↦ (exampleFourPointSymmX i).supportFun 1 α)
    (by rw [h0, h1]; linarith [α.2.1])
    (by rw [h1, h2]; norm_num)
    (by rw [h2, h3]; linarith [α.2.2])
  rw [hs, h1, h2]

private lemma exampleFourPointSymmX_medianSet_neg_one (α : Set.Icc (0 : ℝ) 1) :
    medianSet (uniformFinMeasure 4) (fun i ↦ (exampleFourPointSymmX i).supportFun (-1) α) =
      Set.Icc (-5) (-4) := by
  have h0 : (exampleFourPointSymmX 0).supportFun (-1) α = -(1 + α.1 * (2 - 1)) :=
    FuzzyConvexBody.supportFun_triangular_neg_one (by norm_num) (by norm_num) α
  have h1 : (exampleFourPointSymmX 1).supportFun (-1) α = -4 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have h2 : (exampleFourPointSymmX 2).supportFun (-1) α = -5 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have h3 : (exampleFourPointSymmX 3).supportFun (-1) α = -(6 + α.1 * (6 - 6)) :=
    FuzzyConvexBody.supportFun_triangular_neg_one (by norm_num) (by norm_num) α
  have hs := medianSet_uniformFin4_of_antitone
    (Z := fun i ↦ (exampleFourPointSymmX i).supportFun (-1) α)
    (by rw [h3, h2]; linarith)
    (by rw [h2, h1]; norm_num)
    (by rw [h1, h0]; linarith [α.2.1, α.2.2])
  rw [hs, h2, h1]

/-- **Example 4.12** (Section 4, lines 588–645): Support median set
$\Med_s(\mathcal{X}) = \{M \in \mathcal{F}_c(\mathbb{R}) : M_\alpha \subseteq [4, 5]\text{ for
all }\alpha \in [0, 1]\}$. -/
theorem example_fourPointSymmetric_supportMedianSet_eq :
    supportMedianSet exampleFourPointSymmX ((1 / 4 : ℝ≥0∞) • Measure.count) =
      {M : FuzzyConvexBody ℝ |
        ∀ α : Set.Icc (0 : ℝ) 1, (M.alphaCutBody α : Set ℝ) ⊆ Set.Icc 4 5} := by
  change supportMedianSet exampleFourPointSymmX (uniformFinMeasure 4) = _
  ext M
  rw [mem_supportMedianSet_iff, Set.mem_ofPred_eq]
  constructor
  · intro hM α
    have h1 := hM ⟨1, by simp⟩ α
    have h2 := hM ⟨-1, by simp⟩ α
    rw [exampleFourPointSymmX_medianSet_one, Set.mem_Icc] at h1
    rw [exampleFourPointSymmX_medianSet_neg_one, Set.mem_Icc] at h2
    rw [M.coe_alphaCutBody_real α]
    exact Set.Icc_subset_Icc (by linarith [h2.2]) h1.2
  · intro hM u α
    have hsub := hM α
    rw [M.coe_alphaCutBody_real α] at hsub
    have hne : (-M.supportFun (-1) α) ≤ M.supportFun 1 α :=
      M.neg_supportFun_neg_one_le_supportFun_one α
    have hbounds := Set.Icc_subset_Icc_iff hne |>.mp hsub
    rcases sphere_real_eq_one_or_neg_one u with hu | hu
    · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu
      rw [hu_eq, exampleFourPointSymmX_medianSet_one, Set.mem_Icc]
      exact ⟨by linarith [hbounds.1], hbounds.2⟩
    · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu
      rw [hu_eq, exampleFourPointSymmX_medianSet_neg_one, Set.mem_Icc]
      exact ⟨by linarith [hbounds.2], by linarith [hbounds.1]⟩

/-- **Example 4.12** (Section 4, lines 639–641): Explicit 1-median set $\Med_1(\mathcal{X})$ for
`exampleFourPointSymmX`. -/
theorem example_fourPointSymmetric_oneMedianSet_eq :
    oneMedianSet exampleFourPointSymmX ((1 / 4 : ℝ≥0∞) • Measure.count) =
      {M : FuzzyConvexBody ℝ |
        ∀ α : Set.Icc (0 : ℝ) 1, (M.alphaCutBody α : Set ℝ) ⊆ Set.Icc 4 5} := by
  have : IsProbabilityMeasure (uniformFinMeasure 4) := isProbabilityMeasure_uniformFin 4
  change oneMedianSet exampleFourPointSymmX (uniformFinMeasure 4) = _
  rw [oneMedianSet_eq_supportMedianSet (memFuzzyLp_of_finite _ _ 1)]
  exact example_fourPointSymmetric_supportMedianSet_eq

/-- **Example 4.12** (Section 4, line 644): Explicit Tukey depth median set
$\Med(\mathcal{X}; D_{FT})$ for `exampleFourPointSymmX`. -/
theorem example_fourPointSymmetric_tukeyDepthMedianSet_eq :
    depthMedianSet fuzzyTukeyDepth exampleFourPointSymmX ((1 / 4 : ℝ≥0∞) • Measure.count) =
      {M : FuzzyConvexBody ℝ |
        ∀ α : Set.Icc (0 : ℝ) 1, (M.alphaCutBody α : Set ℝ) ⊆ Set.Icc 4 5} := by
  have : IsProbabilityMeasure (uniformFinMeasure 4) := isProbabilityMeasure_uniformFin 4
  change depthMedianSet fuzzyTukeyDepth exampleFourPointSymmX (uniformFinMeasure 4) = _
  rw [← supportMedianSet_eq_depthMedianSet_fuzzyTukeyDepth (isFuzzyRandomVar_of_discrete _)]
  exact example_fourPointSymmetric_supportMedianSet_eq

/-- Equiprobable four-point fuzzy random variable taking values `T(1, 2, 3)`, `T(4, 4, 5)`,
`T(6, 7, 8)`, and `I_{\{9\}}` (Example 4.13, Section 4, lines 655–709). -/
@[expose] def exampleFourPointAsymmX : Fin 4 → FuzzyConvexBody ℝ
  | 0 => FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
  | 1 => FuzzyConvexBody.triangular (by norm_num : (4 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 5)
  | 2 => FuzzyConvexBody.triangular (by norm_num : (6 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) ≤ 8)
  | 3 => FuzzyConvexBody.singleton 9

/-- Definitional unfolding of `exampleFourPointAsymmX`. -/
lemma exampleFourPointAsymmX_def :
    exampleFourPointAsymmX = fun i : Fin 4 ↦
      match i with
      | 0 => FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
      | 1 => FuzzyConvexBody.triangular (by norm_num : (4 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 5)
      | 2 => FuzzyConvexBody.triangular (by norm_num : (6 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) ≤ 8)
      | 3 => FuzzyConvexBody.singleton 9 :=
  rfl

/-- Evaluation of `exampleFourPointAsymmX` at `0`. -/
@[simp] lemma exampleFourPointAsymmX_zero :
    exampleFourPointAsymmX 0 =
      FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) :=
  rfl

/-- Evaluation of `exampleFourPointAsymmX` at `1`. -/
@[simp] lemma exampleFourPointAsymmX_one :
    exampleFourPointAsymmX 1 =
      FuzzyConvexBody.triangular (by norm_num : (4 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 5) :=
  rfl

/-- Evaluation of `exampleFourPointAsymmX` at `2`. -/
@[simp] lemma exampleFourPointAsymmX_two :
    exampleFourPointAsymmX 2 =
      FuzzyConvexBody.triangular (by norm_num : (6 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) ≤ 8) :=
  rfl

/-- Evaluation of `exampleFourPointAsymmX` at `3`. -/
@[simp] lemma exampleFourPointAsymmX_three :
    exampleFourPointAsymmX 3 = FuzzyConvexBody.singleton 9 :=
  rfl

private lemma exampleFourPointAsymmX_medianSet_one (α : Set.Icc (0 : ℝ) 1) :
    medianSet (uniformFinMeasure 4) (fun i ↦ (exampleFourPointAsymmX i).supportFun 1 α) =
      Set.Icc (5 - α.1) (8 - α.1) := by
  have h0 : (exampleFourPointAsymmX 0).supportFun 1 α = 3 - α.1 * (3 - 2) :=
    FuzzyConvexBody.supportFun_triangular_one (by norm_num) (by norm_num) α
  have h1 : (exampleFourPointAsymmX 1).supportFun 1 α = 5 - α.1 * (5 - 4) :=
    FuzzyConvexBody.supportFun_triangular_one (by norm_num) (by norm_num) α
  have h2 : (exampleFourPointAsymmX 2).supportFun 1 α = 8 - α.1 * (8 - 7) :=
    FuzzyConvexBody.supportFun_triangular_one (by norm_num) (by norm_num) α
  have h3 : (exampleFourPointAsymmX 3).supportFun 1 α = 9 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have hs := medianSet_uniformFin4_of_sorted
    (Z := fun i ↦ (exampleFourPointAsymmX i).supportFun 1 α)
    (by rw [h0, h1]; linarith)
    (by rw [h1, h2]; linarith)
    (by rw [h2, h3]; linarith [α.2.1])
  rw [hs, h1, h2]
  ring_nf

private lemma exampleFourPointAsymmX_medianSet_neg_one (α : Set.Icc (0 : ℝ) 1) :
    medianSet (uniformFinMeasure 4) (fun i ↦ (exampleFourPointAsymmX i).supportFun (-1) α) =
      Set.Icc (-6 - α.1) (-4) := by
  have h0 : (exampleFourPointAsymmX 0).supportFun (-1) α = -(1 + α.1 * (2 - 1)) :=
    FuzzyConvexBody.supportFun_triangular_neg_one (by norm_num) (by norm_num) α
  have h1 : (exampleFourPointAsymmX 1).supportFun (-1) α = -(4 + α.1 * (4 - 4)) :=
    FuzzyConvexBody.supportFun_triangular_neg_one (by norm_num) (by norm_num) α
  have h2 : (exampleFourPointAsymmX 2).supportFun (-1) α = -(6 + α.1 * (7 - 6)) :=
    FuzzyConvexBody.supportFun_triangular_neg_one (by norm_num) (by norm_num) α
  have h3 : (exampleFourPointAsymmX 3).supportFun (-1) α = -9 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have hs := medianSet_uniformFin4_of_antitone
    (Z := fun i ↦ (exampleFourPointAsymmX i).supportFun (-1) α)
    (by rw [h3, h2]; linarith [α.2.2])
    (by rw [h2, h1]; linarith [α.2.1])
    (by rw [h1, h0]; linarith [α.2.2])
  rw [hs, h2, h1]
  ring_nf

/-- **Example 4.13** (Section 4, lines 655–709): Support median set $\Med_s(\mathcal{X}) =
\{A \in \mathcal{F}_c(\mathbb{R}) : \inf A_\alpha \in [4, 6 + \alpha],\,
\sup A_\alpha \in [5 - \alpha, 8 - \alpha]\text{ for all }\alpha \in [0, 1]\}$. -/
theorem example_fourPointAsymmetric_supportMedianSet_eq :
    supportMedianSet exampleFourPointAsymmX ((1 / 4 : ℝ≥0∞) • Measure.count) =
      {A : FuzzyConvexBody ℝ | ∀ α : Set.Icc (0 : ℝ) 1,
        sInf (A.alphaCutBody α : Set ℝ) ∈ Set.Icc 4 (6 + α.1) ∧
          sSup (A.alphaCutBody α : Set ℝ) ∈ Set.Icc (5 - α.1) (8 - α.1)} := by
  change supportMedianSet exampleFourPointAsymmX (uniformFinMeasure 4) = _
  ext A
  rw [mem_supportMedianSet_iff, Set.mem_ofPred_eq]
  constructor
  · intro hA α
    have h1 := hA ⟨1, by simp⟩ α
    have h2 := hA ⟨-1, by simp⟩ α
    rw [exampleFourPointAsymmX_medianSet_one, Set.mem_Icc] at h1
    rw [exampleFourPointAsymmX_medianSet_neg_one, Set.mem_Icc] at h2
    rw [← A.neg_supportFun_neg_one_eq_sInf α, ← A.supportFun_one_eq_sSup α, Set.mem_Icc]
    exact ⟨⟨by linarith [h2.2], by linarith [h2.1]⟩, h1⟩
  · intro hA u α
    obtain ⟨hinf, hsup⟩ := hA α
    rw [← A.neg_supportFun_neg_one_eq_sInf α, Set.mem_Icc] at hinf
    rw [← A.supportFun_one_eq_sSup α] at hsup
    rcases sphere_real_eq_one_or_neg_one u with hu | hu
    · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu
      rw [hu_eq, exampleFourPointAsymmX_medianSet_one]
      exact hsup
    · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu
      rw [hu_eq, exampleFourPointAsymmX_medianSet_neg_one, Set.mem_Icc]
      exact ⟨by linarith [hinf.2], by linarith [hinf.1]⟩

/-- **Example 4.13** (Section 4, lines 705–708): Explicit 1-median set $\Med_1(\mathcal{X})$ for
`exampleFourPointAsymmX`. -/
theorem example_fourPointAsymmetric_oneMedianSet_eq :
    oneMedianSet exampleFourPointAsymmX ((1 / 4 : ℝ≥0∞) • Measure.count) =
      {A : FuzzyConvexBody ℝ | ∀ α : Set.Icc (0 : ℝ) 1,
        sInf (A.alphaCutBody α : Set ℝ) ∈ Set.Icc 4 (6 + α.1) ∧
          sSup (A.alphaCutBody α : Set ℝ) ∈ Set.Icc (5 - α.1) (8 - α.1)} := by
  have : IsProbabilityMeasure (uniformFinMeasure 4) := isProbabilityMeasure_uniformFin 4
  change oneMedianSet exampleFourPointAsymmX (uniformFinMeasure 4) = _
  rw [oneMedianSet_eq_supportMedianSet (memFuzzyLp_of_finite _ _ 1)]
  exact example_fourPointAsymmetric_supportMedianSet_eq

/-- **Example 4.13** (Section 4, lines 705–708): Explicit Tukey depth median set
$\Med(\mathcal{X}; D_{FT})$ for `exampleFourPointAsymmX`. -/
theorem example_fourPointAsymmetric_tukeyDepthMedianSet_eq :
    depthMedianSet fuzzyTukeyDepth exampleFourPointAsymmX ((1 / 4 : ℝ≥0∞) • Measure.count) =
      {A : FuzzyConvexBody ℝ | ∀ α : Set.Icc (0 : ℝ) 1,
        sInf (A.alphaCutBody α : Set ℝ) ∈ Set.Icc 4 (6 + α.1) ∧
          sSup (A.alphaCutBody α : Set ℝ) ∈ Set.Icc (5 - α.1) (8 - α.1)} := by
  have : IsProbabilityMeasure (uniformFinMeasure 4) := isProbabilityMeasure_uniformFin 4
  change depthMedianSet fuzzyTukeyDepth exampleFourPointAsymmX (uniformFinMeasure 4) = _
  rw [← supportMedianSet_eq_depthMedianSet_fuzzyTukeyDepth (isFuzzyRandomVar_of_discrete _)]
  exact example_fourPointAsymmetric_supportMedianSet_eq

end FourPointExamples

end Papers.arxiv_2310_13478
