module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10721.CycleFixedPointStats

import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Limiting Fixed-Point CDFs and Sukhatme--Rényi Spacing Laws

Explicit limiting cumulative distribution functions for the leftmost and rightmost fixed-point
limits $m$ and $M$ and joint/marginal Sukhatme--Rényi exponential-ratio distributional
identities for the minimum and maximum limiting fixed-point spacings $\delta$ and $\Delta$ in
Proposition `\ref{prop:fixed_points_stats}` of Galganov--Ilienko (2024), together with a
canonical joint witness on `(poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ ↦ expMeasure 1)`.

## Main declarations

- `cdf_minFixedPointLimit_of_neg`, `cdf_minFixedPointLimit_of_mem_Ico`,
  `cdf_minFixedPointLimit_of_one_le`, `cdf_maxFixedPointLimit_of_neg`,
  `cdf_maxFixedPointLimit_of_mem_Ico`, `cdf_maxFixedPointLimit_of_one_le`: explicit CDFs of $m$
  and $M$.
- `cycleLevelOneMeasure`, `identDistrib_fixedPointSpacingsLimit_expRatio`,
  `identDistrib_minFixedPointSpacingLimit_expRatio`,
  `identDistrib_maxFixedPointSpacingLimit_expRatio`,
  `exists_fixedPointSpacingsLimit_expRatio_witness`: joint and marginal Sukhatme--Rényi
  exponential-ratio laws for $(\delta, \Delta)$ and canonical witness.

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Proposition `\ref{prop:fixed_points_stats}` (CDFs of $m$ and $M$):
  `cdf_minFixedPointLimit_of_mem_Ico`, `cdf_maxFixedPointLimit_of_mem_Ico`,
  `cyclePoissonLaw_real_minFixedPointLimit_le_of_mem_Ico`,
  `cyclePoissonLaw_real_maxFixedPointLimit_le_of_mem_Ico`.
- Proposition `\ref{prop:fixed_points_stats}` (spacing laws via Poisson sampling and
  Sukhatme--Rényi): `identDistrib_fixedPointSpacingsLimit_expRatio`,
  `identDistrib_minFixedPointSpacingLimit_expRatio`,
  `identDistrib_maxFixedPointSpacingLimit_expRatio`,
  `exists_fixedPointSpacingsLimit_expRatio_witness`.

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Nat NNReal Topology
open TauCeti.Probability (uniformMeasure)

namespace Papers.arxiv_2309_10721

section Helpers

private lemma inf'_tupleSpacings_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : ℝ) (x : Fin n₁ → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
        (TauCeti.tupleSpacings a b (fun j : Fin n₂ ↦ x (j.cast h.symm))) =
      Finset.univ.inf' Finset.univ_nonempty (TauCeti.tupleSpacings a b x) := by subst h; rfl

private lemma sup'_tupleSpacings_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : ℝ) (x : Fin n₁ → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (TauCeti.tupleSpacings a b (fun j : Fin n₂ ↦ x (j.cast h.symm))) =
      Finset.univ.sup' Finset.univ_nonempty (TauCeti.tupleSpacings a b x) := by subst h; rfl


private lemma finset_sum_measure_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integerMeasure_apply_ne_zero_iff (ν : IntegerPointMeasure (CycleLevel 1))
    {A : Set (CycleLevel 1)} (hA : MeasurableSet A) :
    (ν.1 : Measure (CycleLevel 1)) A ≠ 0 ↔
      ∃ u ∈ (ν.1 : Measure (CycleLevel 1)).positiveSingletons, u ∈ A := by
  classical
  have hsum : (ν.1 : Measure (CycleLevel 1)) A =
      ∑ u ∈ ν.finite_positiveSingletons.toFinset,
        if u ∈ A then (⌊((ν.1 : Measure (CycleLevel 1)) {u}).toNNReal⌋₊ : ℝ≥0∞) else 0 := by
    conv_lhs => rw [ν.eq_sum_smul_dirac]
    rw [finset_sum_measure_apply']
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  rw [hsum, ne_eq, Finset.sum_eq_zero_iff]; push Not
  refine ⟨fun ⟨u, hu, hne⟩ ↦ ⟨u, ν.finite_positiveSingletons.mem_toFinset.mp hu,
      by by_contra h; exact hne (ite_eq_right h)⟩,
    fun ⟨u, hu, huA⟩ ↦ ⟨u, ν.finite_positiveSingletons.mem_toFinset.mpr hu, ?_⟩⟩
  rw [ite_eq_left huA, ne_eq, Nat.cast_eq_zero]
  have h1 := ν.2.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hu)
  obtain ⟨m, hm⟩ := ν.2.exists_eq_natCast (measurableSet_singleton u) measure_singleton_lt_top
  rw [hm] at h1; have hm1 : 1 ≤ m := by exact_mod_cast h1
  rw [hm, ENNReal.toNNReal_natCast, Nat.floor_natCast]; omega

private lemma integerMeasure_infAtom_le_iff (ν : IntegerPointMeasure (CycleLevel 1))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (listSpacingsStats (ν.atomsList cycleLevelOneCoord)).1 ≤ x ↔
      (ν.1 : Measure (CycleLevel 1)) (cycleLevelOneCoord ⁻¹' Set.Icc 0 x) ≠ 0 := by
  rw [listSpacingsStats_def, integerMeasure_apply_ne_zero_iff ν
    (measurableSet_Icc.preimage measurable_cycleLevelOneCoord)]
  dsimp only
  rcases Nat.eq_zero_or_pos (ν.atomsList cycleLevelOneCoord).length with hl0 | hpos
  · rw [dite_eq_right (by omega)]
    refine ⟨fun h ↦ False.elim (not_le_of_gt hx.2 h), fun ⟨u, hu, _⟩ ↦ ?_⟩
    have hm0 : ν.totalMass = 0 := by rwa [← IntegerPointMeasure.length_atomsList]
    have h0 : (ν.1 : Measure (CycleLevel 1)) Set.univ = 0 := by
      rw [ν.measure_univ_eq_totalMass, hm0, Nat.cast_zero]
    exact False.elim ((Measure.mem_positiveSingletons_iff _ _).mp hu
      (measure_mono_null (Set.subset_univ _) h0))
  · rw [dite_eq_left hpos]; constructor
    · intro hle
      obtain ⟨u, hu, hu_eq⟩ := (ν.mem_atomsList_iff cycleLevelOneCoord _).mp (List.getElem_mem hpos)
      exact ⟨u, hu, (cycleLevelOneCoord_mem_Icc u).1, hu_eq.symm ▸ hle⟩
    · rintro ⟨u, hu, _, hux⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp
        ((ν.mem_atomsList_iff cycleLevelOneCoord _).mpr ⟨u, hu, rfl⟩)
      calc (ν.atomsList cycleLevelOneCoord)[0]'hpos
          ≤ (ν.atomsList cycleLevelOneCoord)[j]'hj := by
            rcases Nat.eq_zero_or_pos j with rfl | hj0
            · exact le_rfl
            · exact List.pairwise_iff_getElem.mp (ν.pairwise_atomsList cycleLevelOneCoord)
                0 j hpos hj hj0
        _ = cycleLevelOneCoord u := hj_eq
        _ ≤ x := hux

private lemma integerMeasure_supAtom_le_iff (ν : IntegerPointMeasure (CycleLevel 1))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (listSpacingsStats (ν.atomsList cycleLevelOneCoord)).2.1 ≤ x ↔
      (ν.1 : Measure (CycleLevel 1)) (cycleLevelOneCoord ⁻¹' Set.Ioc x 1) = 0 := by
  rw [listSpacingsStats_def, ← not_ne_iff, integerMeasure_apply_ne_zero_iff ν
    (measurableSet_Ioc.preimage measurable_cycleLevelOneCoord)]
  dsimp only; push Not
  rcases Nat.eq_zero_or_pos (ν.atomsList cycleLevelOneCoord).length with hl0 | hpos
  · rw [dite_eq_right (by omega)]
    refine ⟨fun _ u hu _ ↦ ?_, fun _ ↦ hx.1⟩
    have hm0 : ν.totalMass = 0 := by rwa [← IntegerPointMeasure.length_atomsList]
    have h0 : (ν.1 : Measure (CycleLevel 1)) Set.univ = 0 := by
      rw [ν.measure_univ_eq_totalMass, hm0, Nat.cast_zero]
    exact (Measure.mem_positiveSingletons_iff _ _).mp hu (measure_mono_null (Set.subset_univ _) h0)
  · rw [dite_eq_left hpos]
    have hidx : (ν.atomsList cycleLevelOneCoord).length - 1 <
        (ν.atomsList cycleLevelOneCoord).length := Nat.sub_lt hpos zero_lt_one
    constructor
    · intro hle u hu hu_pre
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp
        ((ν.mem_atomsList_iff cycleLevelOneCoord _).mpr ⟨u, hu, rfl⟩)
      have hju : cycleLevelOneCoord u ≤
          (ν.atomsList cycleLevelOneCoord)[(ν.atomsList cycleLevelOneCoord).length - 1]'hidx := by
        rw [← hj_eq]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with heq | hlt
        · simp [heq]
        · exact List.pairwise_iff_getElem.mp (ν.pairwise_atomsList cycleLevelOneCoord)
            j ((ν.atomsList cycleLevelOneCoord).length - 1) hj hidx hlt
      exact absurd (hju.trans hle) (not_le_of_gt hu_pre.1)
    · intro hall
      obtain ⟨u, hu, hu_eq⟩ := (ν.mem_atomsList_iff cycleLevelOneCoord _).mp
        (List.getElem_mem hidx)
      rw [← hu_eq]; by_contra hlt; push Not at hlt
      exact hall u hu ⟨hlt, (cycleLevelOneCoord_mem_Icc u).2⟩


end Helpers

section LimitingCdfs

private lemma cycleLevelOne_volume_preimage (S : Set ℝ) (hS : MeasurableSet S) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 1))).comap
        (Subtype.val : CycleLevel 1 → EuclideanSpace ℝ (Fin 1)))
      (cycleLevelOneCoord ⁻¹' S) =
    (volume : Measure ℝ) (S ∩ Set.Icc (0 : ℝ) 1) := by
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet 1)).comap_apply]
  have himg : (Subtype.val '' (cycleLevelOneCoord ⁻¹' S)) =
      {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ S ∩ Set.Icc (0 : ℝ) 1} := by
    ext v
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_ofPred_eq,
      Set.mem_inter_iff]
    refine ⟨fun ⟨w, hw, hwS, heq⟩ ↦ heq ▸ ⟨hwS, ((mem_cycleLevelSet_iff one_pos w).mp hw).1 0⟩,
      fun ⟨hvS, hvIcc⟩ ↦ ⟨v, (mem_cycleLevelSet_iff one_pos v).mpr ⟨fun j ↦ by
        rw [Subsingleton.elim j 0]; exact hvIcc, fun j ↦ by simp [Subsingleton.elim j 0]⟩,
        hvS, rfl⟩⟩
  let eLp : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
  have hpre : {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ S ∩ Set.Icc (0 : ℝ) 1} =
      eLp.symm ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ S ∩ Set.Icc (0 : ℝ) 1) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun h j ↦ by rw [Subsingleton.elim j 0]; exact h, fun h ↦ h 0⟩
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
  rw [himg, hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ hS.inter measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp

private lemma cyclePoissonLaw_real_preimage_eq_zero (θ : ℕ → ℝ≥0) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | (restrictCycleLevel 1 one_pos μ : Measure (CycleLevel 1))
          (cycleLevelOneCoord ⁻¹' S) = 0} =
      Real.exp (-((θ 1 : ℝ) * ((volume : Measure ℝ) (S ∩ Set.Icc (0 : ℝ) 1)).toReal)) := by
  let A : Set (CycleLevel 1) := cycleLevelOneCoord ⁻¹' S
  have hA : MeasurableSet A := hS.preimage measurable_cycleLevelOneCoord
  let Λ₁ : Measure (CycleLevel 1) := (θ 1 : ℝ≥0∞) •
    ((volume : Measure (EuclideanSpace ℝ (Fin 1))).comap
      (Subtype.val : CycleLevel 1 → EuclideanSpace ℝ (Fin 1)))
  have hΛ₁_fin : Λ₁ A < ∞ := (measure_mono (Set.subset_univ A)).trans_lt <| by
    rw [smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet 1)).comap_apply,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      volume_cycleLevelSet 1 one_pos]
    simp [ENNReal.coe_lt_top]
  have hlaw := (isPoissonRandomMeasure_restrictCycleLevel θ one_pos).hasLaw hA hΛ₁_fin
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext k; simp
  change (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
      ((fun μ : LocallyFiniteMeasure CycleSpace ↦
        (restrictCycleLevel 1 one_pos μ : Measure (CycleLevel 1)) A) ⁻¹' {0}) = _
  rw [Measure.real, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton 0), hlaw.map_eq, Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton 0), hpre, ← Measure.real,
    TauCeti.Probability.poissonMeasure_real_singleton_zero]
  congr 2
  have hcoe : ((Λ₁ A).toNNReal : ℝ) = (Λ₁ A).toReal := by
    rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal hΛ₁_fin.ne]
  rw [hcoe]
  simp only [Λ₁, smul_apply, smul_eq_mul, cycleLevelOne_volume_preimage S hS,
    ENNReal.toReal_mul, ENNReal.coe_toReal, A]

/-- Sublevel probability of `minFixedPointLimit` for `x < 0` is `0`. -/
theorem cyclePoissonLaw_real_minFixedPointLimit_le_of_neg (θ : ℕ → ℝ≥0) {x : ℝ} (hx : x < 0) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | minFixedPointLimit μ ≤ x} = 0 := by
  rw [show {μ : LocallyFiniteMeasure CycleSpace | minFixedPointLimit μ ≤ x} = ∅ from by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (minFixedPointLimit_mem_Icc μ).1, measureReal_empty]

/-- Sublevel probability of `minFixedPointLimit` on `[0, 1)`: for $x \in [0, 1)$,
$\mathbb{P}\{m \le x\} = 1 - \exp(-\theta_1 x)$. -/
theorem cyclePoissonLaw_real_minFixedPointLimit_le_of_mem_Ico (θ : ℕ → ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | minFixedPointLimit μ ≤ x} = 1 - Real.exp (-(θ 1 : ℝ) * x) := by
  let P := (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))
  let A : Set (CycleLevel 1) := cycleLevelOneCoord ⁻¹' Set.Icc 0 x
  have hae : {μ : LocallyFiniteMeasure CycleSpace | minFixedPointLimit μ ≤ x} =ᵐ[P]
      ({μ : LocallyFiniteMeasure CycleSpace |
        (restrictCycleLevel 1 one_pos μ : Measure (CycleLevel 1)) A = 0}ᶜ : Set _) := by
    filter_upwards [ae_isIntegerValued_restrictCycleLevel θ one_pos] with μ hμ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    let ν : IntegerPointMeasure (CycleLevel 1) := ⟨restrictCycleLevel 1 one_pos μ, hμ⟩
    simpa [minFixedPointLimit_def, fixedPointStatsLimit_def,
      toIntegerPointMeasure_of_isIntegerValued _ hμ, ν, A] using integerMeasure_infAtom_le_iff ν hx
  have hmeas_zero : MeasurableSet {μ : LocallyFiniteMeasure CycleSpace |
      (restrictCycleLevel 1 one_pos μ : Measure (CycleLevel 1)) A = 0} :=
    (measurableSet_singleton 0).preimage ((Measure.measurable_coe
      (measurableSet_Icc.preimage measurable_cycleLevelOneCoord)).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp (measurable_restrictCycleLevel 1 one_pos)))
  have hinter : Set.Icc (0 : ℝ) x ∩ Set.Icc 0 1 = Set.Icc 0 x :=
    Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc le_rfl hx.2.le)
  rw [measureReal_congr hae, measureReal_compl hmeas_zero, probReal_univ,
    cyclePoissonLaw_real_preimage_eq_zero θ measurableSet_Icc, hinter, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hx.1, neg_mul]

/-- Sublevel probability of `minFixedPointLimit` for `1 ≤ x` is `1`. -/
theorem cyclePoissonLaw_real_minFixedPointLimit_le_of_one_le (θ : ℕ → ℝ≥0) {x : ℝ} (hx : 1 ≤ x) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | minFixedPointLimit μ ≤ x} = 1 := by
  rw [show {μ : LocallyFiniteMeasure CycleSpace | minFixedPointLimit μ ≤ x} = Set.univ from by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (minFixedPointLimit_mem_Icc μ).2.trans hx, probReal_univ]

/-- CDF of `minFixedPointLimit` for `x < 0` is `0`. -/
theorem cdf_minFixedPointLimit_of_neg (θ : ℕ → ℝ≥0) {x : ℝ} (hx : x < 0) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        minFixedPointLimit) x = 0 := by
  rw [cdf_eq_real, map_measureReal_apply measurable_minFixedPointLimit measurableSet_Iic]
  exact cyclePoissonLaw_real_minFixedPointLimit_le_of_neg θ hx

/-- CDF of `minFixedPointLimit` on `[0, 1)`: for $x \in [0, 1)$,
`cdf (map minFixedPointLimit) x = 1 - Real.exp (-(θ 1 : ℝ) * x)`. -/
theorem cdf_minFixedPointLimit_of_mem_Ico (θ : ℕ → ℝ≥0) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        minFixedPointLimit) x = 1 - Real.exp (-(θ 1 : ℝ) * x) := by
  rw [cdf_eq_real, map_measureReal_apply measurable_minFixedPointLimit measurableSet_Iic]
  exact cyclePoissonLaw_real_minFixedPointLimit_le_of_mem_Ico θ hx

/-- CDF of `minFixedPointLimit` for `1 ≤ x` is `1`. -/
theorem cdf_minFixedPointLimit_of_one_le (θ : ℕ → ℝ≥0) {x : ℝ} (hx : 1 ≤ x) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        minFixedPointLimit) x = 1 := by
  rw [cdf_eq_real, map_measureReal_apply measurable_minFixedPointLimit measurableSet_Iic]
  exact cyclePoissonLaw_real_minFixedPointLimit_le_of_one_le θ hx

/-- Sublevel probability of `maxFixedPointLimit` for `x < 0` is `0`. -/
theorem cyclePoissonLaw_real_maxFixedPointLimit_le_of_neg (θ : ℕ → ℝ≥0) {x : ℝ} (hx : x < 0) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | maxFixedPointLimit μ ≤ x} = 0 := by
  rw [show {μ : LocallyFiniteMeasure CycleSpace | maxFixedPointLimit μ ≤ x} = ∅ from by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (maxFixedPointLimit_mem_Icc μ).1, measureReal_empty]

/-- Sublevel probability of `maxFixedPointLimit` on `[0, 1)`: for $x \in [0, 1)$,
$\mathbb{P}\{M \le x\} = \exp(\theta_1 (x - 1))$. -/
theorem cyclePoissonLaw_real_maxFixedPointLimit_le_of_mem_Ico (θ : ℕ → ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | maxFixedPointLimit μ ≤ x} = Real.exp ((θ 1 : ℝ) * (x - 1)) := by
  let P := (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))
  let A : Set (CycleLevel 1) := cycleLevelOneCoord ⁻¹' Set.Ioc x 1
  have hae : {μ : LocallyFiniteMeasure CycleSpace | maxFixedPointLimit μ ≤ x} =ᵐ[P]
      {μ : LocallyFiniteMeasure CycleSpace |
        (restrictCycleLevel 1 one_pos μ : Measure (CycleLevel 1)) A = 0} := by
    filter_upwards [ae_isIntegerValued_restrictCycleLevel θ one_pos] with μ hμ
    let ν : IntegerPointMeasure (CycleLevel 1) := ⟨restrictCycleLevel 1 one_pos μ, hμ⟩
    simpa [maxFixedPointLimit_def, fixedPointStatsLimit_def,
      toIntegerPointMeasure_of_isIntegerValued _ hμ, ν, A] using integerMeasure_supAtom_le_iff ν hx
  have hinter : Set.Ioc x 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc x 1 := Set.inter_eq_self_of_subset_left
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hx.1 le_rfl))
  rw [measureReal_congr hae, cyclePoissonLaw_real_preimage_eq_zero θ measurableSet_Ioc,
    hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2.le)]
  congr 1; ring

/-- Sublevel probability of `maxFixedPointLimit` for `1 ≤ x` is `1`. -/
theorem cyclePoissonLaw_real_maxFixedPointLimit_le_of_one_le (θ : ℕ → ℝ≥0) {x : ℝ} (hx : 1 ≤ x) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | maxFixedPointLimit μ ≤ x} = 1 := by
  rw [show {μ : LocallyFiniteMeasure CycleSpace | maxFixedPointLimit μ ≤ x} = Set.univ from by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (maxFixedPointLimit_mem_Icc μ).2.trans hx, probReal_univ]

/-- CDF of `maxFixedPointLimit` for `x < 0` is `0`. -/
theorem cdf_maxFixedPointLimit_of_neg (θ : ℕ → ℝ≥0) {x : ℝ} (hx : x < 0) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        maxFixedPointLimit) x = 0 := by
  rw [cdf_eq_real, map_measureReal_apply measurable_maxFixedPointLimit measurableSet_Iic]
  exact cyclePoissonLaw_real_maxFixedPointLimit_le_of_neg θ hx

/-- CDF of `maxFixedPointLimit` on `[0, 1)`: for $x \in [0, 1)$,
`cdf (map maxFixedPointLimit) x = Real.exp ((θ 1 : ℝ) * (x - 1))`. -/
theorem cdf_maxFixedPointLimit_of_mem_Ico (θ : ℕ → ℝ≥0) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        maxFixedPointLimit) x = Real.exp ((θ 1 : ℝ) * (x - 1)) := by
  rw [cdf_eq_real, map_measureReal_apply measurable_maxFixedPointLimit measurableSet_Iic]
  exact cyclePoissonLaw_real_maxFixedPointLimit_le_of_mem_Ico θ hx

/-- CDF of `maxFixedPointLimit` for `1 ≤ x` is `1`. -/
theorem cdf_maxFixedPointLimit_of_one_le (θ : ℕ → ℝ≥0) {x : ℝ} (hx : 1 ≤ x) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        maxFixedPointLimit) x = 1 := by
  rw [cdf_eq_real, map_measureReal_apply measurable_maxFixedPointLimit measurableSet_Iic]
  exact cyclePoissonLaw_real_maxFixedPointLimit_le_of_one_le θ hx

/-- Uniform permutation (`θ _ = 1`) specialization of the limiting CDFs of $m$ and $M$. -/
theorem cdf_fixedPointExtrema_uniform {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cdf ((cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)).map
        minFixedPointLimit) x = 1 - Real.exp (-x) ∧
    cdf ((cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)).map
        maxFixedPointLimit) x = Real.exp (x - 1) :=
  ⟨by simpa using cdf_minFixedPointLimit_of_mem_Ico (fun _ ↦ 1) hx,
    by simpa using cdf_maxFixedPointLimit_of_mem_Ico (fun _ ↦ 1) hx⟩

/-- Ewens permutation (`θ _ = c`) specialization of the limiting CDFs of $m$ and $M$. -/
theorem cdf_fixedPointExtrema_ewens (c : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cdf ((cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)).map
        minFixedPointLimit) x = 1 - Real.exp (-(c : ℝ) * x) ∧
    cdf ((cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)).map
        maxFixedPointLimit) x = Real.exp ((c : ℝ) * (x - 1)) :=
  ⟨cdf_minFixedPointLimit_of_mem_Ico (fun _ ↦ c) hx,
    cdf_maxFixedPointLimit_of_mem_Ico (fun _ ↦ c) hx⟩

/-- Fixed-point tilted (`θ 1 = 2, θ (k ≥ 2) = 1`) specialization of the limiting CDFs of $m$ and
$M$. -/
theorem cdf_fixedPointExtrema_tilted_fixedPoints {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cdf ((cyclePoissonLaw (fun k ↦ if k = 1 then 2 else 1) :
        Measure (LocallyFiniteMeasure CycleSpace)).map minFixedPointLimit) x =
      1 - Real.exp (-2 * x) ∧
    cdf ((cyclePoissonLaw (fun k ↦ if k = 1 then 2 else 1) :
        Measure (LocallyFiniteMeasure CycleSpace)).map maxFixedPointLimit) x =
      Real.exp (2 * (x - 1)) :=
  ⟨by simpa using cdf_minFixedPointLimit_of_mem_Ico (fun k ↦ if k = 1 then 2 else 1) hx,
    by simpa using cdf_maxFixedPointLimit_of_mem_Ico (fun k ↦ if k = 1 then 2 else 1) hx⟩

end LimitingCdfs

section LimitingSpacingsIdentDistrib

/-- Canonical uniform probability measure on `CycleLevel 1`, given by the subspace pullback of
1-dimensional Lebesgue measure. -/
def cycleLevelOneMeasure : Measure (CycleLevel 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 1))).comap Subtype.val

/-- Definitional unfolding of `cycleLevelOneMeasure`. -/
theorem cycleLevelOneMeasure_def :
    cycleLevelOneMeasure = (volume : Measure (EuclideanSpace ℝ (Fin 1))).comap Subtype.val := rfl

/-- `cycleLevelOneMeasure` is a probability measure on `CycleLevel 1`. -/
instance instIsProbabilityMeasureCycleLevelOneMeasure :
    IsProbabilityMeasure cycleLevelOneMeasure := by
  refine ⟨?_⟩
  rw [cycleLevelOneMeasure_def,
    (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet 1)).comap_apply,
    Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, volume_cycleLevelSet 1 one_pos]
  simp

/-- Pushing `cycleLevelOneMeasure` forward along `cycleLevelOneCoord` yields `uniformMeasure 0 1`.
-/
theorem map_cycleLevelOneCoord_cycleLevelOneMeasure :
    cycleLevelOneMeasure.map cycleLevelOneCoord = uniformMeasure 0 1 := by
  ext s hs
  rw [Measure.map_apply measurable_cycleLevelOneCoord hs, cycleLevelOneMeasure_def,
    cycleLevelOne_volume_preimage s hs, TauCeti.Probability.uniformMeasure_apply, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul]
  exact measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioc_ae_eq_Icc.symm)

private def spacingsFromMeasure (ξ : Measure (CycleLevel 1)) : ℝ × ℝ :=
  let stats := listSpacingsStats
    ((toIntegerPointMeasure (Measure.toLocallyFiniteMeasure (CycleLevel 1) ξ)).atomsList
      cycleLevelOneCoord)
  (stats.2.2.1, stats.2.2.2)

private lemma measurable_spacingsFromMeasure : Measurable spacingsFromMeasure :=
  ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    (continuous_listSpacingsStats_atomsList.measurable.comp
      (measurable_toIntegerPointMeasure.comp (Measure.measurable_toLocallyFiniteMeasure _)))

private lemma spacingsFromMeasure_restrictCycleLevel (μ : LocallyFiniteMeasure CycleSpace) :
    spacingsFromMeasure (restrictCycleLevel 1 one_pos μ : Measure (CycleLevel 1)) =
      (minFixedPointSpacingLimit μ, maxFixedPointSpacingLimit μ) := by
  dsimp only [spacingsFromMeasure]
  rw [Measure.toLocallyFiniteMeasure_of_isLocallyFiniteMeasure]
  rfl

private lemma spacingsFromMeasure_sum_dirac (r : ℕ) (u : ℕ → CycleLevel 1) :
    spacingsFromMeasure (∑ i ∈ Finset.range r, Measure.dirac (u i)) =
      (minUniformSpacing r (fun i : Fin r ↦ cycleLevelOneCoord (u i.1)),
        maxUniformSpacing r (fun i : Fin r ↦ cycleLevelOneCoord (u i.1))) := by
  let ξLF : LocallyFiniteMeasure (CycleLevel 1) :=
    ∑ i ∈ Finset.range r, LocallyFiniteMeasure.dirac (u i)
  have hξ_eq : (ξLF : Measure (CycleLevel 1)) = ∑ i ∈ Finset.range r, Measure.dirac (u i) := by
    simp [ξLF]
  have hLF : Measure.toLocallyFiniteMeasure (CycleLevel 1)
      (∑ i ∈ Finset.range r, Measure.dirac (u i)) = ξLF := by
    have : IsLocallyFiniteMeasure (∑ i ∈ Finset.range r, Measure.dirac (u i)) :=
      hξ_eq ▸ ξLF.2
    rw [Measure.toLocallyFiniteMeasure_of_isLocallyFiniteMeasure]
    exact LocallyFiniteMeasure.ext fun s _ ↦
      congrArg (fun ν : Measure (CycleLevel 1) ↦ ν s) hξ_eq.symm
  have hint : (ξLF : Measure (CycleLevel 1)).IsIntegerValued := hξ_eq ▸
    Finset.isIntegerValued_sum (Finset.range r) fun i _ ↦ Measure.isIntegerValued_dirac (u i)
  let ν : IntegerPointMeasure (CycleLevel 1) := toIntegerPointMeasure ξLF
  have hν_atoms : ν.atomsList cycleLevelOneCoord =
      List.ofFn (fun j : Fin r ↦
        TauCeti.orderStatistic j (fun i : Fin r ↦ cycleLevelOneCoord (u i.1))) := by
    let y : Fin r → ℝ := fun i ↦ cycleLevelOneCoord (u i.1)
    have hν_val : ν.1 = ∑ i ∈ Finset.range r, LocallyFiniteMeasure.dirac (u i) := by
      dsimp only [ν]; rw [toIntegerPointMeasure_of_isIntegerValued ξLF hint]
    have hsort := IntegerPointMeasure.atomsList_eq_sort_map_of_eq_sum_dirac (Finset.range r) u
      cycleLevelOneCoord ν hν_val
    have hp₂ : (List.ofFn (fun j : Fin r ↦ TauCeti.orderStatistic j y)).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn, TauCeti.orderStatistic_def]
        exact Tuple.monotone_sort y (Fin.mk_le_mk.mpr hij.le)
    refine List.Perm.eq_of_pairwise' (ν.pairwise_atomsList cycleLevelOneCoord) hp₂ ?_
    rw [← Multiset.coe_eq_coe, hsort, Multiset.sort_eq, List.ofFn_eq_map, ← Multiset.map_coe]
    have hsort_univ : Finset.univ.map (Tuple.sort y).toEmbedding = (Finset.univ : Finset (Fin r)) :=
      by ext i; simp
    have hfin_range : (List.finRange r : Multiset (Fin r)) = (Finset.univ : Finset (Fin r)).val :=
      rfl
    have hperm_sort :
        ((List.finRange r : Multiset (Fin r)).map (fun j ↦ y (Tuple.sort y j))) =
        (List.finRange r : Multiset (Fin r)).map y := by
      calc ((List.finRange r : Multiset (Fin r)).map (fun j ↦ y (Tuple.sort y j)))
          = ((Finset.univ : Finset (Fin r)).val.map (Tuple.sort y)).map y :=
            (Multiset.map_map y (Tuple.sort y) _).symm
        _ = (Finset.univ.map (Tuple.sort y).toEmbedding).val.map y := by rw [Finset.map_val]; rfl
        _ = (List.finRange r : Multiset (Fin r)).map y := by rw [hsort_univ, hfin_range]
    have hrange_fin : (Finset.range r).val =
        ((List.finRange r : Multiset (Fin r)).map Fin.val) := by
      have himg : (Finset.univ : Finset (Fin r)).map Fin.valEmbedding = Finset.range r := by
        ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
          Finset.mem_range]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun h ↦ ⟨⟨i, h⟩, rfl⟩⟩
      rw [← himg, Finset.map_val, hfin_range]; rfl
    rw [hrange_fin, Multiset.map_map]
    simpa [TauCeti.orderStatistic_def, y] using hperm_sort.symm
  dsimp only [spacingsFromMeasure]; rw [hLF]
  change ((listSpacingsStats (ν.atomsList cycleLevelOneCoord)).2.2.1,
    (listSpacingsStats (ν.atomsList cycleLevelOneCoord)).2.2.2) = _
  rw [hν_atoms, listSpacingsStats_def, minUniformSpacing_def, maxUniformSpacing_def]
  let z : Fin r → ℝ := fun j ↦ TauCeti.orderStatistic j (fun i : Fin r ↦ cycleLevelOneCoord (u i.1))
  have hlen : (List.ofFn z).length = r := by simp
  have hget : (fun j : Fin (List.ofFn z).length ↦ (List.ofFn z)[j.1]) =
      fun j : Fin (List.ofFn z).length ↦ z (j.cast hlen) := funext fun j ↦ by
    simp [List.getElem_ofFn]; rfl
  dsimp only; rw [hget, inf'_tupleSpacings_cast hlen.symm 0 1 z,
    sup'_tupleSpacings_cast hlen.symm 0 1 z]

private lemma map_finPrefix_infinitePi {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun u (i : Fin k) ↦ u i.1) =
      Measure.pi fun _ : Fin k ↦ μ := by
  have hind : iIndepFun (fun i (u : ℕ → X) ↦ u i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  exact ((hind.precomp (Fin.val_injective (n := k))).hasLaw_pi fun (i : Fin k) ↦
    (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1).hasLaw).map_eq

private lemma measurable_expSpacingRatio_prod :
    Measurable (fun p : ℕ × (ℕ → ℝ) ↦
      (p.2 p.1 / (((p.1 + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (p.1 + 1), p.2 i),
        (∑ i ∈ Finset.range (p.1 + 1), p.2 i / ((i + 1 : ℕ) : ℝ)) /
          ∑ i ∈ Finset.range (p.1 + 1), p.2 i)) :=
  measurable_from_prod_countable_right fun r ↦ by
    dsimp only
    exact ((measurable_pi_apply r).div (measurable_const.mul
      (Finset.measurable_sum (Finset.range (r + 1)) fun i _ ↦ measurable_pi_apply i))).prodMk
      ((Finset.measurable_sum (Finset.range (r + 1)) fun i _ ↦
        (measurable_pi_apply i).div_const _).div
        (Finset.measurable_sum (Finset.range (r + 1)) fun i _ ↦ measurable_pi_apply i))

private lemma map_spacings_cyclePoissonLaw_eq_expRatio (θ : ℕ → ℝ≥0) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (fun μ ↦ (minFixedPointSpacingLimit μ, maxFixedPointSpacingLimit μ)) =
      ((poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
        (fun p : ℕ × (ℕ → ℝ) ↦
          (p.2 p.1 / (((p.1 + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (p.1 + 1), p.2 i),
            (∑ i ∈ Finset.range (p.1 + 1), p.2 i / ((i + 1 : ℕ) : ℝ)) /
              ∑ i ∈ Finset.range (p.1 + 1), p.2 i)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hcomp := ((isPoissonRandomMeasure_restrictCycleLevel θ one_pos).identDistrib
    (TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw (θ 1) cycleLevelOneMeasure)).comp
    measurable_spacingsFromMeasure
  have heq₁ : (spacingsFromMeasure ∘ fun μ : LocallyFiniteMeasure CycleSpace ↦
        (restrictCycleLevel 1 one_pos μ : Measure (CycleLevel 1))) =
      fun μ ↦ (minFixedPointSpacingLimit μ, maxFixedPointSpacingLimit μ) :=
    funext spacingsFromMeasure_restrictCycleLevel
  simp only [heq₁, Function.comp_id] at hcomp
  have hm_sum : Measurable (fun p : ℕ × (ℕ → CycleLevel 1) ↦
      ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) :=
    measurable_from_prod_countable_right fun r ↦ Finset.measurable_sum (Finset.range r) fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  let Φ_U : ℕ × (ℕ → ℝ) → ℝ × ℝ := fun p ↦
    (minUniformSpacing p.1 (fun i : Fin p.1 ↦ p.2 i.1),
      maxUniformSpacing p.1 (fun i : Fin p.1 ↦ p.2 i.1))
  have hΦU_meas : Measurable Φ_U := measurable_from_prod_countable_right fun r ↦
    ((measurable_minUniformSpacing r).prodMk (measurable_maxUniformSpacing r)).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hmap_Q : ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (fun μ ↦ (minFixedPointSpacingLimit μ, maxFixedPointSpacingLimit μ))) =
      ((poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ cycleLevelOneMeasure)).map
        (fun p : ℕ × (ℕ → CycleLevel 1) ↦
          Φ_U (p.1, fun i ↦ cycleLevelOneCoord (p.2 i))) := by
    rw [hcomp.map_eq,
      TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi (θ 1) cycleLevelOneMeasure,
      Measure.map_map measurable_spacingsFromMeasure hm_sum]
    congr 1; funext p; exact spacingsFromMeasure_sum_dirac p.1 p.2
  have hmap_U :
      ((poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ cycleLevelOneMeasure)).map
        (fun p : ℕ × (ℕ → CycleLevel 1) ↦
          Φ_U (p.1, fun i ↦ cycleLevelOneCoord (p.2 i))) =
      ((poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)).map
        Φ_U := by
    let g : ℕ × (ℕ → CycleLevel 1) → ℕ × (ℕ → ℝ) :=
      fun p ↦ (p.1, fun i ↦ cycleLevelOneCoord (p.2 i))
    have hg_meas : Measurable g := measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
      measurable_cycleLevelOneCoord.comp ((measurable_pi_apply i).comp measurable_snd))
    have hinf : (Measure.infinitePi fun _ : ℕ ↦ cycleLevelOneMeasure).map
          (fun (x : ℕ → CycleLevel 1) i ↦ cycleLevelOneCoord (x i)) =
        Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1 := by
      have h := Measure.infinitePi_map_pi (fun _ : ℕ ↦ cycleLevelOneMeasure)
        (fun _ ↦ measurable_cycleLevelOneCoord)
      simpa only [map_cycleLevelOneCoord_cycleLevelOneMeasure] using h
    have hprod_map : ((poissonMeasure (θ 1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ cycleLevelOneMeasure)).map g =
        (poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1) := by
      have hp := Measure.map_prod_map (poissonMeasure (θ 1))
        (Measure.infinitePi fun _ : ℕ ↦ cycleLevelOneMeasure) measurable_id
        (measurable_pi_iff.mpr fun i ↦ measurable_cycleLevelOneCoord.comp (measurable_pi_apply i))
      have hp' : Measure.prod ((poissonMeasure (θ 1)).map id)
          ((Measure.infinitePi fun _ : ℕ ↦ cycleLevelOneMeasure).map
            (fun (x : ℕ → CycleLevel 1) i ↦ cycleLevelOneCoord (x i))) =
        ((poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ cycleLevelOneMeasure)).map g :=
        hp
      rw [Measure.map_id, hinf] at hp'
      exact hp'.symm
    rw [← hprod_map, Measure.map_map hΦU_meas hg_meas]; rfl
  rw [hmap_Q, hmap_U]
  ext B hB
  rw [Measure.map_apply hΦU_meas hB, Measure.map_apply measurable_expSpacingRatio_prod hB,
    Measure.prod_apply (hΦU_meas hB), Measure.prod_apply (measurable_expSpacingRatio_prod hB)]
  refine lintegral_congr fun r ↦ ?_
  have hmU : Measurable (fun u : ℕ → ℝ ↦ (minUniformSpacing r (fun i : Fin r ↦ u i.1),
      maxUniformSpacing r (fun i : Fin r ↦ u i.1))) :=
    ((measurable_minUniformSpacing r).prodMk (measurable_maxUniformSpacing r)).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hmE : Measurable (fun x : ℕ → ℝ ↦ (expMinSpacingRatio r (fun i : Fin (r + 1) ↦ x i.1),
      expMaxSpacingRatio r (fun i : Fin (r + 1) ↦ x i.1))) :=
    ((measurable_expMinSpacingRatio r).prodMk (measurable_expMaxSpacingRatio r)).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hE_pre : Prod.mk r ⁻¹' ((fun p : ℕ × (ℕ → ℝ) ↦
        (p.2 p.1 / (((p.1 + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (p.1 + 1), p.2 i),
          (∑ i ∈ Finset.range (p.1 + 1), p.2 i / ((i + 1 : ℕ) : ℝ)) /
            ∑ i ∈ Finset.range (p.1 + 1), p.2 i)) ⁻¹' B) =
      (fun x : ℕ → ℝ ↦ (expMinSpacingRatio r (fun i : Fin (r + 1) ↦ x i.1),
        expMaxSpacingRatio r (fun i : Fin (r + 1) ↦ x i.1))) ⁻¹' B := by
    ext x; simp only [Set.mem_preimage, expMinSpacingRatio_comp_val, expMaxSpacingRatio_comp_val]
  change (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)
      ((fun u : ℕ → ℝ ↦ (minUniformSpacing r (fun i : Fin r ↦ u i.1),
        maxUniformSpacing r (fun i : Fin r ↦ u i.1))) ⁻¹' B) = _
  rw [hE_pre, ← Measure.map_apply hmU hB, ← Measure.map_apply hmE hB]
  have hU_comp : (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1).map
        (fun u : ℕ → ℝ ↦ (minUniformSpacing r (fun i : Fin r ↦ u i.1),
          maxUniformSpacing r (fun i : Fin r ↦ u i.1))) =
      (Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map
        (fun u ↦ (minUniformSpacing r u, maxUniformSpacing r u)) := by
    rw [← map_finPrefix_infinitePi (uniformMeasure 0 1) r,
      Measure.map_map ((measurable_minUniformSpacing r).prodMk (measurable_maxUniformSpacing r))
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)]
    rfl
  have hE_comp : (Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)).map
        (fun x : ℕ → ℝ ↦ (expMinSpacingRatio r (fun i : Fin (r + 1) ↦ x i.1),
          expMaxSpacingRatio r (fun i : Fin (r + 1) ↦ x i.1))) =
      (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1).map
        (fun x ↦ (expMinSpacingRatio r x, expMaxSpacingRatio r x)) := by
    rw [← map_finPrefix_infinitePi (expMeasure (1 : ℝ)) (r + 1),
      Measure.map_map ((measurable_expMinSpacingRatio r).prodMk (measurable_expMaxSpacingRatio r))
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)]
    rfl
  rw [hU_comp, hE_comp, map_uniformSpacings_extrema_eq_expRatio r]

/-- Joint distributional equality for $(\delta, \Delta)$: for any Poisson($\theta_1$) count `ν`
and i.i.d. Exp($1$) sequence `X` independent of `ν`,
`(minFixedPointSpacingLimit, maxFixedPointSpacingLimit)` under `cyclePoissonLaw θ` has the same
joint distribution as
`(X (ν ω') ω' / (((ν ω' + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (ν ω' + 1), X i ω'),
  (∑ i ∈ Finset.range (ν ω' + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
    ∑ i ∈ Finset.range (ν ω' + 1), X i ω')`. -/
theorem identDistrib_fixedPointSpacingsLimit_expRatio (θ : ℕ → ℝ≥0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ν : Ω' → ℕ} {X : ℕ → Ω' → ℝ}
    (hν_law : HasLaw ν (poissonMeasure (θ 1)) P')
    (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P')
    (hX_ind : iIndepFun X P')
    (hνX_ind : IndepFun ν (fun ω' i ↦ X i ω') P') :
    IdentDistrib
      (fun μ ↦ (minFixedPointSpacingLimit μ, maxFixedPointSpacingLimit μ))
      (fun ω' ↦ (X (ν ω') ω' / (((ν ω' + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (ν ω' + 1), X i ω'),
        (∑ i ∈ Finset.range (ν ω' + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
          ∑ i ∈ Finset.range (ν ω' + 1), X i ω'))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) P' := by
  let _ : IsProbabilityMeasure P' := hν_law.isProbabilityMeasure
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hseq_aem : AEMeasurable (fun ω' i ↦ X i ω') P' :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
  have hpair := hνX_ind.hasLaw_prod hν_law (hX_ind.hasLaw_infinitePi hX_law hseq_aem)
  have hRHS_law := (hasLaw_map measurable_expSpacingRatio_prod.aemeasurable).fun_comp hpair
  have hLHS_meas : AEMeasurable (fun μ ↦
      (minFixedPointSpacingLimit μ, maxFixedPointSpacingLimit μ))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
    (measurable_minFixedPointSpacingLimit.prodMk measurable_maxFixedPointSpacingLimit).aemeasurable
  have hLHS_law : HasLaw (fun μ ↦ (minFixedPointSpacingLimit μ, maxFixedPointSpacingLimit μ))
      (((poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
        (fun p : ℕ × (ℕ → ℝ) ↦
          (p.2 p.1 / (((p.1 + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (p.1 + 1), p.2 i),
            (∑ i ∈ Finset.range (p.1 + 1), p.2 i / ((i + 1 : ℕ) : ℝ)) /
              ∑ i ∈ Finset.range (p.1 + 1), p.2 i)))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
    ⟨hLHS_meas, map_spacings_cyclePoissonLaw_eq_expRatio θ⟩
  exact hLHS_law.identDistrib hRHS_law

/-- Marginal distributional equality for $\delta$:
$\delta \overset{d}{=} X_{\nu + 1} / ((\nu + 1) \sum_{i=1}^{\nu+1} X_i)$. -/
theorem identDistrib_minFixedPointSpacingLimit_expRatio (θ : ℕ → ℝ≥0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ν : Ω' → ℕ} {X : ℕ → Ω' → ℝ}
    (hν_law : HasLaw ν (poissonMeasure (θ 1)) P')
    (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P')
    (hX_ind : iIndepFun X P')
    (hνX_ind : IndepFun ν (fun ω' i ↦ X i ω') P') :
    IdentDistrib minFixedPointSpacingLimit
      (fun ω' ↦ X (ν ω') ω' / (((ν ω' + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (ν ω' + 1), X i ω'))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) P' :=
  (identDistrib_fixedPointSpacingsLimit_expRatio θ hν_law hX_law hX_ind hνX_ind).comp
    measurable_fst

/-- Marginal distributional equality for $\Delta$:
$\Delta \overset{d}{=} (\sum_{i=1}^{\nu+1} X_i / i) / (\sum_{i=1}^{\nu+1} X_i)$. -/
theorem identDistrib_maxFixedPointSpacingLimit_expRatio (θ : ℕ → ℝ≥0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ν : Ω' → ℕ} {X : ℕ → Ω' → ℝ}
    (hν_law : HasLaw ν (poissonMeasure (θ 1)) P')
    (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P')
    (hX_ind : iIndepFun X P')
    (hνX_ind : IndepFun ν (fun ω' i ↦ X i ω') P') :
    IdentDistrib maxFixedPointSpacingLimit
      (fun ω' ↦ (∑ i ∈ Finset.range (ν ω' + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
        ∑ i ∈ Finset.range (ν ω' + 1), X i ω')
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) P' :=
  (identDistrib_fixedPointSpacingsLimit_expRatio θ hν_law hX_law hX_ind hνX_ind).comp
    measurable_snd

/-- Canonical active non-vacuity witness on
`(poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)` jointly satisfying every
hypothesis and conclusion of `identDistrib_fixedPointSpacingsLimit_expRatio`. -/
theorem exists_fixedPointSpacingsLimit_expRatio_witness (θ : ℕ → ℝ≥0) :
    let Ω' := ℕ × (ℕ → ℝ)
    let P' : Measure Ω' := (poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
    let ν : Ω' → ℕ := Prod.fst
    let X : ℕ → Ω' → ℝ := fun i p ↦ p.2 i
    IsProbabilityMeasure P' ∧
    HasLaw ν (poissonMeasure (θ 1)) P' ∧
    (∀ i, HasLaw (X i) (expMeasure 1) P') ∧
    iIndepFun X P' ∧
    IndepFun ν (fun ω' i ↦ X i ω') P' ∧
    IdentDistrib
      (fun μ ↦ (minFixedPointSpacingLimit μ, maxFixedPointSpacingLimit μ))
      (fun ω' ↦ (X (ν ω') ω' / (((ν ω' + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (ν ω' + 1), X i ω'),
        (∑ i ∈ Finset.range (ν ω' + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
          ∑ i ∈ Finset.range (ν ω' + 1), X i ω'))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) P' := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let Ω' := ℕ × (ℕ → ℝ)
  let P' : Measure Ω' := (poissonMeasure (θ 1)).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
  let ν : Ω' → ℕ := Prod.fst
  let X : ℕ → Ω' → ℝ := fun i p ↦ p.2 i
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hν_law : HasLaw ν (poissonMeasure (θ 1)) P' := measurePreserving_fst.hasLaw
  have hsnd_law : HasLaw (fun ω' i ↦ X i ω') (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) P' :=
    measurePreserving_snd.hasLaw
  have hX_law (i : ℕ) : HasLaw (X i) (expMeasure 1) P' :=
    (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) i).fun_comp_hasLaw
      hsnd_law
  have hX_ind : iIndepFun X P' :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hX_law
      (aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable)).mpr hsnd_law
  have hνX_ind : IndepFun ν (fun ω' i ↦ X i ω') P' :=
    (indepFun_iff_hasLaw_prodMk_prod hν_law hsnd_law).mpr HasLaw.id
  exact ⟨hP', hν_law, hX_law, hX_ind, hνX_ind,
    identDistrib_fixedPointSpacingsLimit_expRatio θ hν_law hX_law hX_ind hνX_ind⟩

end LimitingSpacingsIdentDistrib


end Papers.arxiv_2309_10721
