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

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Worked Examples and Depth-Median Corollary (Part I)

This module formalizes Corollary 4.5 and the first three worked examples of Luis González-De La
Fuente, Alicia Nieto-Reyes, and Pedro Terán (*Statistical depth and support medians for fuzzy
data*, `arXiv:2310.13478v1`, 2023-10-20) under standard Lean axioms:

- **Corollary 4.5 (lines 471–474)**: `depthMedianSet_rNaturalDepth_one_eq_fuzzyTukeyDepth`, showing
  $\Med(\mathcal{X}; D_1) = \Med(\mathcal{X}; D_{FT})$ for every
  $\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$.
- **Crisp two-point comparison (Section 3, line 317)**: for an equiprobable sample on $\{0, 2\}$,
  $\med_{Gr}(\mathcal{X}) = I_{[0, 2]}$ whereas $\med_{Si}(\mathcal{X}) = I_{\{1\}}$.
- **Example 3.3 (Section 3, lines 345–397)**: bivariate crisp three-point variable on
  $\{(0, -1), (2, 0), (1, 1)\} \subset \mathbb{R}^2$ with $\Med_s(\mathcal{X}) = \emptyset$.
- **Example 4.7 (Section 4, lines 507–524)**: two-point variable on $\{1, 3\}$ with
  $I_{\{2\}}, T(1, 2, 3) \in \Med_1(\mathcal{X}) = \Med_s(\mathcal{X})$, $D_{FP}(I_{\{2\}};
  \mathcal{X}) = 1$, and $D_{FP}(T(1, 2, 3); \mathcal{X}) = 1 / 2$.

## Source correspondence

- `Median-20231020bis.tex`:
  - Section 3 (line 317): `twoPointZeroTwoX`, `grzegorzewskiMedian_twoPoint_zero_two`,
    `sinovaMedian_twoPoint_zero_two`.
  - Section 3 (Example 3.3, lines 345–397): `exampleSbVertex`, `exampleSbX`,
    `example_sb_isFuzzyRandomVar`, `example_sb_supportMedianSet_eq_empty`.
  - Section 4 (Corollary 4.5, lines 471–474):
    `depthMedianSet_rNaturalDepth_one_eq_fuzzyTukeyDepth`.
  - Section 4 (Example 4.7, lines 507–524): `exampleProjX`,
    `example_projection_oneMedianSet_eq`, `example_projection_supportMedianSet_eq`,
    `example_projection_singleton_two_mem`, `example_projection_triangular_mem`,
    `example_projection_outlier_singleton_two`, `example_projection_depth_singleton_two`,
    `example_projection_outlier_triangular`, `example_projection_depth_triangular`,
    `example_projection_triangular_notMem_depthMedianSet`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13478

open _root_.ProbabilityTheory ProbabilityTheory

section DepthCorollary

/-- **Corollary 4.5** (lines 471–474): For every $\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$,
the $D_1$-depth median set coincides with the fuzzy Tukey depth median set
$\Med(\mathcal{X}; D_{FT})$. -/
theorem depthMedianSet_rNaturalDepth_one_eq_fuzzyTukeyDepth
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → FuzzyConvexBody ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : MemFuzzyLp X P 1) :
    depthMedianSet (rNaturalDepth 1) X P = depthMedianSet fuzzyTukeyDepth X P :=
  (oneMedianSet_eq_depthMedianSet_rNaturalDepth_one hX).symm.trans
    ((oneMedianSet_eq_supportMedianSet hX).trans
      (supportMedianSet_eq_depthMedianSet_fuzzyTukeyDepth hX.1))

end DepthCorollary

section FiniteUniformHelpers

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

private lemma midpointMedian_eq_of_medianSet_eq_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {a b : ℝ}
    (hmed : medianSet P Z = Set.Icc a b) : midpointMedian P Z = (a + b) / 2 := by
  rw [midpointMedian_def, lowerMedian_eq_of_medianSet_eq_Icc hZ hmed,
    upperMedian_eq_of_medianSet_eq_Icc hZ hmed]

private lemma medianSet_uniformFin2 (Z : Fin 2 → ℝ) :
    medianSet (uniformFinMeasure 2) Z = Set.Icc (min (Z 0) (Z 1)) (max (Z 0) (Z 1)) := by
  have : IsProbabilityMeasure (uniformFinMeasure 2) := isProbabilityMeasure_uniformFin 2
  refine medianSet_eq_Icc_of_bounds ?_ ?_ ?_ ?_
  · rw [uniformFin_real_setOf]
    have hcard : (1 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin 2 ↦ Z i ≤ min (Z 0) (Z 1))).card : ℝ) := by
      rcases le_total (Z 0) (Z 1) with h | h
      · have h0 : (0 : Fin 2) ∈
            Finset.univ.filter (fun i : Fin 2 ↦ Z i ≤ min (Z 0) (Z 1)) := by
          simp [min_eq_left h]
        exact_mod_cast Finset.one_le_card.mpr ⟨0, h0⟩
      · have h1 : (1 : Fin 2) ∈
            Finset.univ.filter (fun i : Fin 2 ↦ Z i ≤ min (Z 0) (Z 1)) := by
          simp [min_eq_right h]
        exact_mod_cast Finset.one_le_card.mpr ⟨1, h1⟩
    have hn : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hn]
    linarith
  · rw [uniformFin_real_setOf]
    have hcard : (1 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin 2 ↦ max (Z 0) (Z 1) ≤ Z i)).card : ℝ) := by
      rcases le_total (Z 0) (Z 1) with h | h
      · have h1 : (1 : Fin 2) ∈
            Finset.univ.filter (fun i : Fin 2 ↦ max (Z 0) (Z 1) ≤ Z i) := by
          simp [max_eq_right h]
        exact_mod_cast Finset.one_le_card.mpr ⟨1, h1⟩
      · have h0 : (0 : Fin 2) ∈
            Finset.univ.filter (fun i : Fin 2 ↦ max (Z 0) (Z 1) ≤ Z i) := by
          simp [max_eq_left h]
        exact_mod_cast Finset.one_le_card.mpr ⟨0, h0⟩
    have hn : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hn]
    linarith
  · intro x hx
    rw [uniformFin_real_setOf]
    have hemp : Finset.univ.filter (fun i : Fin 2 ↦ Z i ≤ x) = ∅ := by
      ext i
      fin_cases i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_le]
        exact hx.trans_le (min_le_left _ _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_le]
        exact hx.trans_le (min_le_right _ _)
    rw [hemp]
    norm_num
  · intro x hx
    rw [uniformFin_real_setOf]
    have hemp : Finset.univ.filter (fun i : Fin 2 ↦ x ≤ Z i) = ∅ := by
      ext i
      fin_cases i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_le]
        exact (le_max_left _ _).trans_lt hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_le]
        exact (le_max_right _ _).trans_lt hx
    rw [hemp]
    norm_num

private def med3 (a b c : ℝ) : ℝ :=
  max (min a b) (min (max a b) c)

private lemma med3_le_iff {a b c x : ℝ} :
    med3 a b c ≤ x ↔ (a ≤ x ∧ b ≤ x) ∨ (a ≤ x ∧ c ≤ x) ∨ (b ≤ x ∧ c ≤ x) := by
  dsimp only [med3]
  simp only [max_le_iff, min_le_iff]
  constructor
  · rintro ⟨h1 | h2, ⟨h3, h4⟩ | h5⟩
    · exact Or.inl ⟨h1, h4⟩
    · exact Or.inr (Or.inl ⟨h1, h5⟩)
    · exact Or.inl ⟨h3, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h5⟩)
  · rintro (⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩)
    · exact ⟨Or.inl ha, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨Or.inl ha, Or.inr hc⟩
    · exact ⟨Or.inr hb, Or.inr hc⟩

private lemma le_med3_iff {a b c x : ℝ} :
    x ≤ med3 a b c ↔ (x ≤ a ∧ x ≤ b) ∨ (x ≤ a ∧ x ≤ c) ∨ (x ≤ b ∧ x ≤ c) := by
  dsimp only [med3]
  simp only [le_max_iff, le_min_iff]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha | hb, hc⟩)
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inl ⟨ha, hc⟩)
    · exact Or.inr (Or.inr ⟨hb, hc⟩)
  · rintro (⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩)
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨Or.inl ha, hc⟩
    · exact Or.inr ⟨Or.inr hb, hc⟩

private lemma medianSet_uniformFin3 (Z : Fin 3 → ℝ) :
    medianSet (uniformFinMeasure 3) Z = {med3 (Z 0) (Z 1) (Z 2)} := by
  have : IsProbabilityMeasure (uniformFinMeasure 3) := isProbabilityMeasure_uniformFin 3
  rw [← Set.Icc_self]
  refine medianSet_eq_Icc_of_bounds ?_ ?_ ?_ ?_
  · rw [uniformFin_real_setOf]
    have hle := med3_le_iff.mp (le_rfl : med3 (Z 0) (Z 1) (Z 2) ≤ med3 (Z 0) (Z 1) (Z 2))
    have hcard : (2 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin 3 ↦ Z i ≤ med3 (Z 0) (Z 1) (Z 2))).card : ℝ) := by
      rcases hle with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · have hsub : ({0, 1} : Finset (Fin 3)) ⊆
            Finset.univ.filter (fun i : Fin 3 ↦ Z i ≤ med3 (Z 0) (Z 1) (Z 2)) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [h0, h1]
        have hc : 2 ≤ (Finset.univ.filter
            (fun i : Fin 3 ↦ Z i ≤ med3 (Z 0) (Z 1) (Z 2))).card :=
          le_trans (by decide) (Finset.card_le_card hsub)
        exact_mod_cast hc
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter (fun i : Fin 3 ↦ Z i ≤ med3 (Z 0) (Z 1) (Z 2)) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [h0, h2]
        have hc : 2 ≤ (Finset.univ.filter
            (fun i : Fin 3 ↦ Z i ≤ med3 (Z 0) (Z 1) (Z 2))).card :=
          le_trans (by decide) (Finset.card_le_card hsub)
        exact_mod_cast hc
      · have hsub : ({1, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter (fun i : Fin 3 ↦ Z i ≤ med3 (Z 0) (Z 1) (Z 2)) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [h1, h2]
        have hc : 2 ≤ (Finset.univ.filter
            (fun i : Fin 3 ↦ Z i ≤ med3 (Z 0) (Z 1) (Z 2))).card :=
          le_trans (by decide) (Finset.card_le_card hsub)
        exact_mod_cast hc
    have hn : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hn]
    linarith
  · rw [uniformFin_real_setOf]
    have hge := le_med3_iff.mp (le_rfl : med3 (Z 0) (Z 1) (Z 2) ≤ med3 (Z 0) (Z 1) (Z 2))
    have hcard : (2 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin 3 ↦ med3 (Z 0) (Z 1) (Z 2) ≤ Z i)).card : ℝ) := by
      rcases hge with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · have hsub : ({0, 1} : Finset (Fin 3)) ⊆
            Finset.univ.filter (fun i : Fin 3 ↦ med3 (Z 0) (Z 1) (Z 2) ≤ Z i) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [h0, h1]
        have hc : 2 ≤ (Finset.univ.filter
            (fun i : Fin 3 ↦ med3 (Z 0) (Z 1) (Z 2) ≤ Z i)).card :=
          le_trans (by decide) (Finset.card_le_card hsub)
        exact_mod_cast hc
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter (fun i : Fin 3 ↦ med3 (Z 0) (Z 1) (Z 2) ≤ Z i) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [h0, h2]
        have hc : 2 ≤ (Finset.univ.filter
            (fun i : Fin 3 ↦ med3 (Z 0) (Z 1) (Z 2) ≤ Z i)).card :=
          le_trans (by decide) (Finset.card_le_card hsub)
        exact_mod_cast hc
      · have hsub : ({1, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter (fun i : Fin 3 ↦ med3 (Z 0) (Z 1) (Z 2) ≤ Z i) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [h1, h2]
        have hc : 2 ≤ (Finset.univ.filter
            (fun i : Fin 3 ↦ med3 (Z 0) (Z 1) (Z 2) ≤ Z i)).card :=
          le_trans (by decide) (Finset.card_le_card hsub)
        exact_mod_cast hc
    have hn : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hn]
    linarith
  · intro x hx
    rw [uniformFin_real_setOf]
    have hnot : ¬ ((Z 0 ≤ x ∧ Z 1 ≤ x) ∨ (Z 0 ≤ x ∧ Z 2 ≤ x) ∨ (Z 1 ≤ x ∧ Z 2 ≤ x)) := by
      rw [← med3_le_iff]; exact not_le.mpr hx
    have hcard : ((Finset.univ.filter (fun i : Fin 3 ↦ Z i ≤ x)).card : ℝ) ≤ 1 := by
      have hc : (Finset.univ.filter (fun i : Fin 3 ↦ Z i ≤ x)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
        rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
        · rfl
        · exact absurd (Or.inl ⟨ha, hb⟩) hnot
        · exact absurd (Or.inr (Or.inl ⟨ha, hb⟩)) hnot
        · exact absurd (Or.inl ⟨hb, ha⟩) hnot
        · rfl
        · exact absurd (Or.inr (Or.inr ⟨ha, hb⟩)) hnot
        · exact absurd (Or.inr (Or.inl ⟨hb, ha⟩)) hnot
        · exact absurd (Or.inr (Or.inr ⟨hb, ha⟩)) hnot
        · rfl
      exact_mod_cast hc
    have hn : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hn]
    linarith
  · intro x hx
    rw [uniformFin_real_setOf]
    have hnot : ¬ ((x ≤ Z 0 ∧ x ≤ Z 1) ∨ (x ≤ Z 0 ∧ x ≤ Z 2) ∨ (x ≤ Z 1 ∧ x ≤ Z 2)) := by
      rw [← le_med3_iff]; exact not_le.mpr hx
    have hcard : ((Finset.univ.filter (fun i : Fin 3 ↦ x ≤ Z i)).card : ℝ) ≤ 1 := by
      have hc : (Finset.univ.filter (fun i : Fin 3 ↦ x ≤ Z i)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
        rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
        · rfl
        · exact absurd (Or.inl ⟨ha, hb⟩) hnot
        · exact absurd (Or.inr (Or.inl ⟨ha, hb⟩)) hnot
        · exact absurd (Or.inl ⟨hb, ha⟩) hnot
        · rfl
        · exact absurd (Or.inr (Or.inr ⟨ha, hb⟩)) hnot
        · exact absurd (Or.inr (Or.inl ⟨hb, ha⟩)) hnot
        · exact absurd (Or.inr (Or.inr ⟨hb, ha⟩)) hnot
        · rfl
      exact_mod_cast hc
    have hn : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hn]
    linarith

private lemma sphere_real_eq_one_or_neg_one (u : Metric.sphere (0 : ℝ) 1) :
    (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
  have hn := mem_sphere_zero_iff_norm.mp u.2
  rw [Real.norm_eq_abs, abs_eq zero_le_one] at hn
  exact hn

end FiniteUniformHelpers

section TwoPointCrispExample

/-- Equiprobable two-point crisp fuzzy random variable taking values `I_{\{0\}}` and `I_{\{2\}}`
(Section 3, line 317). -/
@[expose] def twoPointZeroTwoX : Fin 2 → FuzzyConvexBody ℝ
  | 0 => FuzzyConvexBody.singleton 0
  | 1 => FuzzyConvexBody.singleton 2

/-- Definitional unfolding of `twoPointZeroTwoX`. -/
lemma twoPointZeroTwoX_def :
    twoPointZeroTwoX = fun i : Fin 2 ↦
      match i with
      | 0 => FuzzyConvexBody.singleton 0
      | 1 => FuzzyConvexBody.singleton 2 :=
  rfl

/-- Evaluation of `twoPointZeroTwoX` at `0`. -/
@[simp] lemma twoPointZeroTwoX_zero : twoPointZeroTwoX 0 = FuzzyConvexBody.singleton 0 := rfl

/-- Evaluation of `twoPointZeroTwoX` at `1`. -/
@[simp] lemma twoPointZeroTwoX_one : twoPointZeroTwoX 1 = FuzzyConvexBody.singleton 2 := rfl

private lemma twoPointZeroTwoX_medianSet_one (α : Set.Icc (0 : ℝ) 1) :
    medianSet (uniformFinMeasure 2) (fun i ↦ (twoPointZeroTwoX i).supportFun 1 α) =
      Set.Icc 0 2 := by
  have h0 : (twoPointZeroTwoX 0).supportFun 1 α = 0 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have h1 : (twoPointZeroTwoX 1).supportFun 1 α = 2 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  rw [medianSet_uniformFin2, h0, h1, min_eq_left (by norm_num), max_eq_right (by norm_num)]

private lemma twoPointZeroTwoX_medianSet_neg_one (α : Set.Icc (0 : ℝ) 1) :
    medianSet (uniformFinMeasure 2) (fun i ↦ (twoPointZeroTwoX i).supportFun (-1) α) =
      Set.Icc (-2) 0 := by
  have h0 : (twoPointZeroTwoX 0).supportFun (-1) α = 0 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have h1 : (twoPointZeroTwoX 1).supportFun (-1) α = -2 := by
    simp [FuzzyConvexBody.supportFun_singleton]
  rw [medianSet_uniformFin2, h0, h1, min_eq_right (by norm_num), max_eq_left (by norm_num)]

/-- **Crisp two-point comparison** (Section 3, line 317): For the equiprobable fuzzy random
variable taking values $I_{\{0\}}$ and $I_{\{2\}}$, Grzegorzewski's median is $I_{[0, 2]}$. -/
theorem grzegorzewskiMedian_twoPoint_zero_two
    (hP : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.count : Measure (Fin 2))) :
    @grzegorzewskiMedian _ _ twoPointZeroTwoX ((1 / 2 : ℝ≥0∞) • Measure.count) hP
      (fun _ _ ↦ MeasurableSet.of_discrete) =
      FuzzyConvexBody.crisp
        ⟨Set.Icc 0 2, convex_Icc 0 2, isCompact_Icc, Set.nonempty_Icc.mpr (by norm_num)⟩ := by
  have : IsProbabilityMeasure (uniformFinMeasure 2) := hP
  let hX := isFuzzyRandomVar_of_discrete twoPointZeroTwoX
  let G := grzegorzewskiMedian twoPointZeroTwoX (uniformFinMeasure 2) hX
  let K : ConvexBody ℝ :=
    ⟨Set.Icc 0 2, convex_Icc 0 2, isCompact_Icc, Set.nonempty_Icc.mpr (by norm_num)⟩
  change G = FuzzyConvexBody.crisp K
  have hpos : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → (G.alphaCutBody α : Set ℝ) = Set.Icc 0 2 := by
    intro α hα
    rw [coe_alphaCutBody_grzegorzewskiMedian_of_pos _ _ _ hα]
    have hmed_neg :
        medianSet (uniformFinMeasure 2) (fun i ↦ -(twoPointZeroTwoX i).supportFun (-1) α) =
          Set.Icc 0 2 := by
      have h0 : -(twoPointZeroTwoX 0).supportFun (-1) α = 0 := by
        simp [FuzzyConvexBody.supportFun_singleton]
      have h1 : -(twoPointZeroTwoX 1).supportFun (-1) α = 2 := by
        simp [FuzzyConvexBody.supportFun_singleton]
      rw [medianSet_uniformFin2, h0, h1, min_eq_left (by norm_num), max_eq_right (by norm_num)]
    rw [lowerMedian_eq_of_medianSet_eq_Icc Measurable.of_discrete hmed_neg,
      upperMedian_eq_of_medianSet_eq_Icc Measurable.of_discrete (twoPointZeroTwoX_medianSet_one α)]
  have hpos_one : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → G.supportFun 1 α = 2 := by
    intro α hα
    rw [G.supportFun_one_eq_sSup α, hpos α hα, csSup_Icc (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos_neg : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → G.supportFun (-1) α = 0 := by
    intro α hα
    have hinf : -G.supportFun (-1) α = 0 := by
      rw [G.neg_supportFun_neg_one_eq_sInf α, hpos α hα, csInf_Icc (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)⟩
  have hseq_pos : ∀ n : ℕ, 0 < (seq n).1 := fun n ↦ by dsimp [seq]; positivity
  have hseq_lim : Tendsto seq atTop (nhds ⟨0, le_rfl, zero_le_one⟩) := by
    rw [tendsto_subtype_rng]
    simpa only [seq] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0))
  have hzero_one : G.supportFun 1 ⟨0, le_rfl, zero_le_one⟩ = 2 := by
    have hlim := G.tendsto_supportFun_seq_zero 1 hseq_lim
    have hconst : (fun n ↦ G.supportFun 1 (seq n)) = fun _ ↦ (2 : ℝ) :=
      funext fun n ↦ hpos_one (seq n) (hseq_pos n)
    rw [hconst] at hlim
    exact (tendsto_const_nhds_iff.mp hlim).symm
  have hzero_neg : G.supportFun (-1) ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    have hlim := G.tendsto_supportFun_seq_zero (-1) hseq_lim
    have hconst : (fun n ↦ G.supportFun (-1) (seq n)) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ hpos_neg (seq n) (hseq_pos n)
    rw [hconst] at hlim
    exact (tendsto_const_nhds_iff.mp hlim).symm
  rw [FuzzyConvexBody.eq_iff_forall_alphaCutBody_eq]
  intro α
  ext x
  rw [FuzzyConvexBody.alphaCutBody_crisp]
  change x ∈ (G.alphaCutBody α : Set ℝ) ↔ x ∈ (K : Set ℝ)
  rcases eq_or_lt_of_le α.2.1 with h0 | hα
  · have hα0 : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0.symm
    rw [hα0, G.coe_alphaCutBody_real, hzero_neg, hzero_one, neg_zero]
    rfl
  · rw [hpos α hα]
    rfl

/-- **Crisp two-point comparison** (Section 3, line 317): For the equiprobable fuzzy random
variable taking values $I_{\{0\}}$ and $I_{\{2\}}$, Sinova et al.'s median is $I_{\{1\}}$. -/
theorem sinovaMedian_twoPoint_zero_two
    (hP : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.count : Measure (Fin 2))) :
    @sinovaMedian _ _ twoPointZeroTwoX ((1 / 2 : ℝ≥0∞) • Measure.count) hP
      (fun _ _ ↦ MeasurableSet.of_discrete) =
      FuzzyConvexBody.singleton 1 := by
  have : IsProbabilityMeasure (uniformFinMeasure 2) := hP
  let hX := isFuzzyRandomVar_of_discrete twoPointZeroTwoX
  change sinovaMedian twoPointZeroTwoX (uniformFinMeasure 2) hX = FuzzyConvexBody.singleton 1
  have hconst : ∀ (u : Metric.sphere (0 : ℝ) 1) (β γ : Set.Icc (0 : ℝ) 1),
      midpointMedian (uniformFinMeasure 2) (fun i ↦ (twoPointZeroTwoX i).supportFun u β) =
        midpointMedian (uniformFinMeasure 2) (fun i ↦ (twoPointZeroTwoX i).supportFun u γ) := by
    intro u β γ
    congr 1
    ext i
    fin_cases i <;> simp [FuzzyConvexBody.supportFun_singleton]
  rw [FuzzyConvexBody.eq_iff_supportFun_eq_sphere]
  intro u α
  rw [supportFun_sinovaMedian_of_continuous_midpoint _ _ hX
      (fun u γ _ ↦ (tendsto_const_nhds (x := midpointMedian (uniformFinMeasure 2)
        (fun i ↦ (twoPointZeroTwoX i).supportFun u γ))).congr'
        (Filter.Eventually.of_forall fun β ↦ hconst u γ β))
      (fun u ↦ (tendsto_const_nhds (x := midpointMedian (uniformFinMeasure 2)
        (fun i ↦ (twoPointZeroTwoX i).supportFun u ⟨0, le_rfl, zero_le_one⟩))).congr'
        (Filter.Eventually.of_forall fun β ↦ hconst u ⟨0, le_rfl, zero_le_one⟩ β))]
  rcases sphere_real_eq_one_or_neg_one u with hu | hu
  · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu
    rw [hu_eq, midpointMedian_eq_of_medianSet_eq_Icc Measurable.of_discrete
      (twoPointZeroTwoX_medianSet_one α), FuzzyConvexBody.supportFun_singleton]
    norm_num
  · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu
    rw [hu_eq, midpointMedian_eq_of_medianSet_eq_Icc Measurable.of_discrete
      (twoPointZeroTwoX_medianSet_neg_one α), FuzzyConvexBody.supportFun_singleton]
    norm_num

end TwoPointCrispExample

section ExampleSb

private def mkEucl2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma inner_mkEucl2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (mkEucl2 x₁ y₁) (mkEucl2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp [mkEucl2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma inner_eq_mkEucl2 (z : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    inner ℝ z (mkEucl2 x y) = z 0 * x + z 1 * y := by
  have hz : z = mkEucl2 (z 0) (z 1) := by
    ext i
    fin_cases i <;> rfl
  calc inner ℝ z (mkEucl2 x y)
      = inner ℝ (mkEucl2 (z 0) (z 1)) (mkEucl2 x y) := by rw [← hz]
    _ = z 0 * x + z 1 * y := inner_mkEucl2 (z 0) (z 1) x y

private lemma norm_mkEucl2_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖mkEucl2 x y‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_mkEucl2]
  have h1 : x * x + y * y = 1 := by linarith [sq x, sq y]
  rw [h1, Real.sqrt_one]

/-- The three planar vertices `(0, -1)`, `(2, 0)`, `(1, 1)` in `ℝ²` of Example 3.3
(Section 3, lines 345–397). -/
@[expose] def exampleSbVertex : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]

/-- Definitional unfolding of `exampleSbVertex`. -/
lemma exampleSbVertex_def :
    exampleSbVertex = fun i : Fin 3 ↦
      match i with
      | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
      | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]
      | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] :=
  rfl

/-- Evaluation of `exampleSbVertex` at `0`. -/
@[simp] lemma exampleSbVertex_zero :
    exampleSbVertex 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1] :=
  rfl

/-- Evaluation of `exampleSbVertex` at `1`. -/
@[simp] lemma exampleSbVertex_one :
    exampleSbVertex 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0] :=
  rfl

/-- Evaluation of `exampleSbVertex` at `2`. -/
@[simp] lemma exampleSbVertex_two :
    exampleSbVertex 2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] :=
  rfl

/-- Equiprobable three-point crisp fuzzy random variable on `{(0, -1), (2, 0), (1, 1)} ⊂ ℝ²`
(Example 3.3, Section 3, lines 345–397). -/
@[expose] def exampleSbX (i : Fin 3) : FuzzyConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  FuzzyConvexBody.singleton (exampleSbVertex i)

/-- Definitional unfolding of `exampleSbX`. -/
lemma exampleSbX_def :
    exampleSbX = fun i ↦ FuzzyConvexBody.singleton (exampleSbVertex i) :=
  rfl

/-- Pointwise evaluation of `exampleSbX`. -/
@[simp] lemma exampleSbX_apply (i : Fin 3) :
    exampleSbX i = FuzzyConvexBody.singleton (exampleSbVertex i) :=
  rfl

/-- Measurability of `exampleSbX` as a bivariate fuzzy random variable. -/
theorem example_sb_isFuzzyRandomVar : IsFuzzyRandomVar exampleSbX :=
  isFuzzyRandomVar_of_discrete exampleSbX

/-- **Example 3.3** (Section 3, lines 345–397): For the equiprobable bivariate fuzzy
random variable taking values $I_{\{(0, -1)\}}$, $I_{\{(2, 0)\}}$, and $I_{\{(1, 1)\}}$, the
support median set is empty: $\Med_s(\mathcal{X}) = \emptyset$. -/
theorem example_sb_supportMedianSet_eq_empty :
    supportMedianSet exampleSbX ((1 / 3 : ℝ≥0∞) • Measure.count) = ∅ := by
  change supportMedianSet exampleSbX (uniformFinMeasure 3) = ∅
  rw [Set.eq_empty_iff_forall_notMem]
  intro A hA
  rw [mem_supportMedianSet_iff] at hA
  have hmed : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (α : Set.Icc (0 : ℝ) 1),
      A.supportFun u α =
        med3 (inner ℝ (exampleSbVertex 0) u) (inner ℝ (exampleSbVertex 1) u)
          (inner ℝ (exampleSbVertex 2) u) := by
    intro u α
    have hm := hA u α
    rw [medianSet_uniformFin3, Set.mem_singleton_iff] at hm
    simpa [exampleSbX, FuzzyConvexBody.supportFun_singleton] using hm
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let u_x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨mkEucl2 1 0, mem_sphere_zero_iff_norm.mpr (norm_mkEucl2_eq_one (by norm_num))⟩
  let u_nx : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨mkEucl2 (-1) 0, mem_sphere_zero_iff_norm.mpr (norm_mkEucl2_eq_one (by norm_num))⟩
  let u_y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨mkEucl2 0 1, mem_sphere_zero_iff_norm.mpr (norm_mkEucl2_eq_one (by norm_num))⟩
  let u_ny : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨mkEucl2 0 (-1), mem_sphere_zero_iff_norm.mpr (norm_mkEucl2_eq_one (by norm_num))⟩
  have hs_x : A.supportFun u_x α₀ = 1 := by
    rw [hmed u_x α₀]
    change med3 (inner ℝ (mkEucl2 0 (-1)) (mkEucl2 1 0))
      (inner ℝ (mkEucl2 2 0) (mkEucl2 1 0)) (inner ℝ (mkEucl2 1 1) (mkEucl2 1 0)) = 1
    rw [inner_mkEucl2, inner_mkEucl2, inner_mkEucl2]
    norm_num [med3]
  have hs_nx : A.supportFun u_nx α₀ = -1 := by
    rw [hmed u_nx α₀]
    change med3 (inner ℝ (mkEucl2 0 (-1)) (mkEucl2 (-1) 0))
      (inner ℝ (mkEucl2 2 0) (mkEucl2 (-1) 0)) (inner ℝ (mkEucl2 1 1) (mkEucl2 (-1) 0)) = -1
    rw [inner_mkEucl2, inner_mkEucl2, inner_mkEucl2]
    norm_num [med3]
  have hs_y : A.supportFun u_y α₀ = 0 := by
    rw [hmed u_y α₀]
    change med3 (inner ℝ (mkEucl2 0 (-1)) (mkEucl2 0 1))
      (inner ℝ (mkEucl2 2 0) (mkEucl2 0 1)) (inner ℝ (mkEucl2 1 1) (mkEucl2 0 1)) = 0
    rw [inner_mkEucl2, inner_mkEucl2, inner_mkEucl2]
    norm_num [med3]
  have hs_ny : A.supportFun u_ny α₀ = 0 := by
    rw [hmed u_ny α₀]
    change med3 (inner ℝ (mkEucl2 0 (-1)) (mkEucl2 0 (-1)))
      (inner ℝ (mkEucl2 2 0) (mkEucl2 0 (-1))) (inner ℝ (mkEucl2 1 1) (mkEucl2 0 (-1))) = 0
    rw [inner_mkEucl2, inner_mkEucl2, inner_mkEucl2]
    norm_num [med3]
  have hz_eq : ∀ z ∈ A.alphaCutBody α₀, z = mkEucl2 1 0 := by
    intro z hz
    have h1 := A.inner_le_supportFun u_x hz
    have h2 := A.inner_le_supportFun u_nx hz
    have h3 := A.inner_le_supportFun u_y hz
    have h4 := A.inner_le_supportFun u_ny hz
    rw [hs_x] at h1
    rw [hs_nx] at h2
    rw [hs_y] at h3
    rw [hs_ny] at h4
    change inner ℝ z (mkEucl2 1 0) ≤ 1 at h1
    change inner ℝ z (mkEucl2 (-1) 0) ≤ -1 at h2
    change inner ℝ z (mkEucl2 0 1) ≤ 0 at h3
    change inner ℝ z (mkEucl2 0 (-1)) ≤ 0 at h4
    rw [inner_eq_mkEucl2] at h1 h2 h3 h4
    ext i
    fin_cases i
    · simp [mkEucl2]; linarith
    · simp [mkEucl2]; linarith
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_diag : ‖mkEucl2 (1 / Real.sqrt 5) (-2 / Real.sqrt 5)‖ = 1 := by
    refine norm_mkEucl2_eq_one ?_
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (1 / Real.sqrt 5) ^ 2 + (-2 / Real.sqrt 5) ^ 2
        = 5 / Real.sqrt 5 ^ 2 := by ring
      _ = 1 := by rw [hsq]; norm_num
  let u_diag : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨mkEucl2 (1 / Real.sqrt 5) (-2 / Real.sqrt 5), mem_sphere_zero_iff_norm.mpr hnorm_diag⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := A.exists_mem_inner_eq_supportFun u_diag α₀
  rw [hz_eq w hw_mem] at hw_eq
  have hlhs : A.supportFun u_diag α₀ = 1 / Real.sqrt 5 := by
    rw [← hw_eq]
    change inner ℝ (mkEucl2 1 0) (mkEucl2 (1 / Real.sqrt 5) (-2 / Real.sqrt 5)) = 1 / Real.sqrt 5
    rw [inner_mkEucl2]
    ring
  have hrhs : A.supportFun u_diag α₀ = 2 / Real.sqrt 5 := by
    rw [hmed u_diag α₀]
    change med3
      (inner ℝ (mkEucl2 0 (-1)) (mkEucl2 (1 / Real.sqrt 5) (-2 / Real.sqrt 5)))
      (inner ℝ (mkEucl2 2 0) (mkEucl2 (1 / Real.sqrt 5) (-2 / Real.sqrt 5)))
      (inner ℝ (mkEucl2 1 1) (mkEucl2 (1 / Real.sqrt 5) (-2 / Real.sqrt 5))) = 2 / Real.sqrt 5
    rw [inner_mkEucl2, inner_mkEucl2, inner_mkEucl2]
    have hi0 : 0 * (1 / Real.sqrt 5) + -1 * (-2 / Real.sqrt 5) = 2 / Real.sqrt 5 := by ring
    have hi1 : 2 * (1 / Real.sqrt 5) + 0 * (-2 / Real.sqrt 5) = 2 / Real.sqrt 5 := by ring
    have hi2 : 1 * (1 / Real.sqrt 5) + 1 * (-2 / Real.sqrt 5) = -1 / Real.sqrt 5 := by ring
    rw [hi0, hi1, hi2]
    have hle : -1 / Real.sqrt 5 ≤ 2 / Real.sqrt 5 :=
      div_le_div_of_nonneg_right (by norm_num) h5_pos.le
    dsimp only [med3]
    rw [min_self, max_self, min_eq_right hle, max_eq_left hle]
  have h12 : (1 : ℝ) / Real.sqrt 5 = 2 / Real.sqrt 5 := hlhs.symm.trans hrhs
  have h12' : (1 : ℝ) = 2 := (div_left_inj₀ h5_pos.ne').mp h12
  norm_num at h12'

end ExampleSb

section ExampleProjection

/-- Equiprobable two-point crisp fuzzy random variable taking values `I_{\{1\}}` and `I_{\{3\}}`
(Example 4.7, Section 4, lines 507–524). -/
@[expose] def exampleProjX : Fin 2 → FuzzyConvexBody ℝ
  | 0 => FuzzyConvexBody.singleton 1
  | 1 => FuzzyConvexBody.singleton 3

/-- Definitional unfolding of `exampleProjX`. -/
lemma exampleProjX_def :
    exampleProjX = fun i : Fin 2 ↦
      match i with
      | 0 => FuzzyConvexBody.singleton 1
      | 1 => FuzzyConvexBody.singleton 3 :=
  rfl

/-- Evaluation of `exampleProjX` at `0`. -/
@[simp] lemma exampleProjX_zero : exampleProjX 0 = FuzzyConvexBody.singleton 1 := rfl

/-- Evaluation of `exampleProjX` at `1`. -/
@[simp] lemma exampleProjX_one : exampleProjX 1 = FuzzyConvexBody.singleton 3 := rfl

private lemma exampleProjX_medianSet (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) :
    medianSet (uniformFinMeasure 2) (fun i ↦ (exampleProjX i).supportFun u α) =
      Set.Icc (min (u : ℝ) (3 * (u : ℝ))) (max (u : ℝ) (3 * (u : ℝ))) := by
  have h0 : (exampleProjX 0).supportFun u α = (u : ℝ) := by
    simp [FuzzyConvexBody.supportFun_singleton]
  have h1 : (exampleProjX 1).supportFun u α = 3 * (u : ℝ) := by
    simp [FuzzyConvexBody.supportFun_singleton, mul_comm]
  rw [medianSet_uniformFin2, h0, h1]

private lemma exampleProjX_midpointMedian (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) :
    midpointMedian (uniformFinMeasure 2) (fun i ↦ (exampleProjX i).supportFun u α) =
      2 * (u : ℝ) := by
  have : IsProbabilityMeasure (uniformFinMeasure 2) := isProbabilityMeasure_uniformFin 2
  rw [midpointMedian_eq_of_medianSet_eq_Icc Measurable.of_discrete (exampleProjX_medianSet u α)]
  rcases sphere_real_eq_one_or_neg_one u with hu | hu
  · rw [hu, min_eq_left (by norm_num), max_eq_right (by norm_num)]; norm_num
  · rw [hu, min_eq_right (by norm_num), max_eq_left (by norm_num)]; norm_num

private lemma exampleProjX_mad (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) :
    mad (uniformFinMeasure 2) (fun i ↦ (exampleProjX i).supportFun u α) = 1 := by
  have : IsProbabilityMeasure (uniformFinMeasure 2) := isProbabilityMeasure_uniformFin 2
  rw [mad_def, exampleProjX_midpointMedian]
  have h0 : |(exampleProjX 0).supportFun u α - 2 * (u : ℝ)| = 1 := by
    rcases sphere_real_eq_one_or_neg_one u with hu | hu <;>
      simp [FuzzyConvexBody.supportFun_singleton, hu] <;> norm_num
  have h1 : |(exampleProjX 1).supportFun u α - 2 * (u : ℝ)| = 1 := by
    rcases sphere_real_eq_one_or_neg_one u with hu | hu <;>
      simp [FuzzyConvexBody.supportFun_singleton, hu] <;> norm_num
  have hmed :
      medianSet (uniformFinMeasure 2)
        (fun i ↦ |(exampleProjX i).supportFun u α - 2 * (u : ℝ)|) = Set.Icc 1 1 := by
    rw [medianSet_uniformFin2, h0, h1, min_self, max_self]
  rw [midpointMedian_eq_of_medianSet_eq_Icc Measurable.of_discrete hmed]
  norm_num

/-- **Example 4.7** (Section 4, lines 507–514): Characterization of the 1-median set
$\Med_1(\mathcal{X})$ for the equiprobable sample on $\{1, 3\}$. -/
theorem example_projection_oneMedianSet_eq :
    oneMedianSet exampleProjX ((1 / 2 : ℝ≥0∞) • Measure.count) =
      {U : FuzzyConvexBody ℝ | ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
        U.supportFun u α ∈
          Set.Icc (min (u : ℝ) (3 * (u : ℝ))) (max (u : ℝ) (3 * (u : ℝ)))} := by
  have : IsProbabilityMeasure (uniformFinMeasure 2) := isProbabilityMeasure_uniformFin 2
  change oneMedianSet exampleProjX (uniformFinMeasure 2) = _
  rw [oneMedianSet_eq_supportMedianSet (memFuzzyLp_of_finite _ _ 1)]
  ext U
  simp only [mem_supportMedianSet_iff, exampleProjX_medianSet, Set.mem_ofPred_eq]

/-- **Example 4.7** (Section 4, line 523): Characterization of the support median set
$\Med_s(\mathcal{X})$ for the equiprobable sample on $\{1, 3\}$. -/
theorem example_projection_supportMedianSet_eq :
    supportMedianSet exampleProjX ((1 / 2 : ℝ≥0∞) • Measure.count) =
      {U : FuzzyConvexBody ℝ | ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
        U.supportFun u α ∈
          Set.Icc (min (u : ℝ) (3 * (u : ℝ))) (max (u : ℝ) (3 * (u : ℝ)))} := by
  have : IsProbabilityMeasure (uniformFinMeasure 2) := isProbabilityMeasure_uniformFin 2
  change supportMedianSet exampleProjX (uniformFinMeasure 2) = _
  rw [← oneMedianSet_eq_supportMedianSet (memFuzzyLp_of_finite _ _ 1)]
  exact example_projection_oneMedianSet_eq

/-- **Example 4.7** (line 515): $I_{\{2\}} \in \Med_1(\mathcal{X})$. -/
theorem example_projection_singleton_two_mem :
    FuzzyConvexBody.singleton 2 ∈ oneMedianSet exampleProjX ((1 / 2 : ℝ≥0∞) • Measure.count) := by
  rw [example_projection_oneMedianSet_eq, Set.mem_ofPred_eq]
  intro u α
  rcases sphere_real_eq_one_or_neg_one u with hu | hu <;>
    simp [FuzzyConvexBody.supportFun_singleton, hu] <;> norm_num

/-- **Example 4.7** (line 519): $T(1, 2, 3) \in \Med_1(\mathcal{X})$. -/
theorem example_projection_triangular_mem :
    FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) ∈
      oneMedianSet exampleProjX ((1 / 2 : ℝ≥0∞) • Measure.count) := by
  rw [example_projection_oneMedianSet_eq, Set.mem_ofPred_eq]
  intro u α
  have h0 := α.2.1
  have h1 := α.2.2
  rcases sphere_real_eq_one_or_neg_one u with hu | hu
  · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu
    rw [hu_eq, FuzzyConvexBody.supportFun_triangular_one]
    simp only [Set.mem_Icc]
    refine ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu
    rw [hu_eq, FuzzyConvexBody.supportFun_triangular_neg_one]
    simp only [Set.mem_Icc]
    refine ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩

/-- **Example 4.7** (line 517): $O(I_{\{2\}}; \mathcal{X}) = 0$. -/
theorem example_projection_outlier_singleton_two :
    projectionOutlier (FuzzyConvexBody.singleton 2) exampleProjX
      ((1 / 2 : ℝ≥0∞) • Measure.count) = 0 := by
  change projectionOutlier (FuzzyConvexBody.singleton 2) exampleProjX (uniformFinMeasure 2) = 0
  rw [projectionOutlier_eq_zero_iff]
  intro u α
  rw [exampleProjX_midpointMedian, FuzzyConvexBody.supportFun_singleton]
  simp [mul_comm]

/-- **Example 4.7** (line 519): $D_{FP}(I_{\{2\}}; \mathcal{X}) = 1$. -/
theorem example_projection_depth_singleton_two :
    fuzzyProjectionDepth (FuzzyConvexBody.singleton 2) exampleProjX
      ((1 / 2 : ℝ≥0∞) • Measure.count) = 1 := by
  rw [fuzzyProjectionDepth_eq_one_iff]
  exact example_projection_outlier_singleton_two

/-- **Example 4.7** (line 521): $O(T(1, 2, 3); \mathcal{X}) = 1$. -/
theorem example_projection_outlier_triangular :
    projectionOutlier
      (FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3))
      exampleProjX ((1 / 2 : ℝ≥0∞) • Measure.count) = 1 := by
  let B := FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
  change projectionOutlier B exampleProjX (uniformFinMeasure 2) = 1
  rw [projectionOutlier_def]
  have hterm : ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      ENNReal.ofReal
          |B.supportFun u α -
            midpointMedian (uniformFinMeasure 2) (fun i ↦ (exampleProjX i).supportFun u α)| /
        ENNReal.ofReal
          (mad (uniformFinMeasure 2) (fun i ↦ (exampleProjX i).supportFun u α)) =
        ENNReal.ofReal (1 - α.1) := by
    intro u α
    rw [exampleProjX_midpointMedian, exampleProjX_mad, ENNReal.ofReal_one, div_one]
    have h0 := α.2.1
    have h1 := α.2.2
    rcases sphere_real_eq_one_or_neg_one u with hu | hu
    · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu
      rw [hu_eq]
      dsimp [B]
      rw [FuzzyConvexBody.supportFun_triangular_one]
      have habs : |(3 - α.1 * (3 - 2)) - 2 * (1 : ℝ)| = 1 - α.1 := by
        rw [abs_of_nonneg (by linarith)]
        ring
      rw [habs]
    · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu
      rw [hu_eq]
      dsimp [B]
      rw [FuzzyConvexBody.supportFun_triangular_neg_one]
      have habs : |-(1 + α.1 * (2 - 1)) - 2 * (-1 : ℝ)| = 1 - α.1 := by
        rw [abs_of_nonneg (by linarith)]
        ring
      rw [habs]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u α ↦ ?_
    rw [hterm u α]
    exact ENNReal.ofReal_le_one.mpr (by linarith [α.2.1])
  · let u1 : Metric.sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    let α0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    have hle := le_iSup₂ (f := fun (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) ↦
      ENNReal.ofReal
          |B.supportFun u α -
            midpointMedian (uniformFinMeasure 2) (fun i ↦ (exampleProjX i).supportFun u α)| /
        ENNReal.ofReal
          (mad (uniformFinMeasure 2) (fun i ↦ (exampleProjX i).supportFun u α))) u1 α0
    rw [hterm u1 α0] at hle
    simpa [α0] using hle

/-- **Example 4.7** (line 523): $D_{FP}(T(1, 2, 3); \mathcal{X}) = 1 / 2$. -/
theorem example_projection_depth_triangular :
    fuzzyProjectionDepth
      (FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3))
      exampleProjX ((1 / 2 : ℝ≥0∞) • Measure.count) = 1 / 2 := by
  rw [fuzzyProjectionDepth_def, example_projection_outlier_triangular]
  norm_num

/-- **Example 4.7** (line 523): $T(1, 2, 3) \notin \Med(\mathcal{X}; D_{FP})$. -/
theorem example_projection_triangular_notMem_depthMedianSet :
    FuzzyConvexBody.triangular (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) ∉
      depthMedianSet fuzzyProjectionDepth exampleProjX ((1 / 2 : ℝ≥0∞) • Measure.count) := by
  intro hmem
  rw [mem_depthMedianSet_iff] at hmem
  have hle := hmem (FuzzyConvexBody.singleton 2)
  rw [example_projection_depth_singleton_two, example_projection_depth_triangular] at hle
  norm_num at hle

end ExampleProjection

end Papers.arxiv_2310_13478
