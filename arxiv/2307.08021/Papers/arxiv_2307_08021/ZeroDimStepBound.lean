module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_08021.LocalFrostman
import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
/-!
# Clopen Partitions and Single-Scale Frostman Step Bound in Zero Dimension
Formalization of clopen cover partitions, weak-star Cesàro limit invariance, existence of ergodic
measures on compact metrizable spaces, finiteness of local weighted pressure, and the single-scale
Frostman-to-invariant-measure entropy step bound used in Theorem 4.9 (Case 1) under standard Lean
axioms, following Section 4 of Fangzhou Cai, *Local weighted topological pressure*,
`arXiv:2307.08021` (J. Math. Phys. 2024).
## Main declarations
- `Papers.arxiv_2307_08021.ClopenCoverPart`, `Papers.arxiv_2307_08021.nonempty_clopenCoverPart`
- `Papers.arxiv_2307_08021.isClopen_mem_dynamicalRefinement`,
  `Papers.arxiv_2307_08021.continuous_partitionEntropy_of_clopen`
- `Papers.arxiv_2307_08021.isClosed_measurePreserving`,
  `Papers.arxiv_2307_08021.exists_ergodic_of_compact_metrizable`
- `Papers.arxiv_2307_08021.zeroDim_frostman_step_bound`
## Source correspondence
Corresponds to `main.tex` (`arXiv:2307.08021`, lines 519–620,
Theorem 4.9 Case 1).
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2307_08021
open CompactlySupportedContinuousMap Dynamics Filter Finset Function MeasureTheory
  ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal Topology
/-- An indexed clopen partition of `Set.univ` subordinated to a finite indexed cover `U`. -/
structure ClopenCoverPart {X : Type*} [TopologicalSpace X] {d : ℕ}
    (U : Fin d → Set X) where
  /-- Indexed family of clopen sets forming the partition. -/
  sets : Fin d → Set X
  /-- Pairwise disjointness of the indexed sets. -/
  disj : Pairwise (Disjoint on sets)
  /-- Full coverage of `Set.univ` by the indexed sets. -/
  univ : (⋃ r, sets r) = Set.univ
  /-- Each part in the indexed family is clopen. -/
  clopen : ∀ r, IsClopen (sets r)
  /-- Each part is contained in the corresponding cover member `U r`. -/
  sub : ∀ r, sets r ⊆ U r
/-- View a `ClopenCoverPart U` as a `Finpartition Set.univ`. -/
noncomputable def ClopenCoverPart.toFinpartition {X : Type*} [TopologicalSpace X] {d : ℕ}
    {U : Fin d → Set X} (β : ClopenCoverPart U) : Finpartition (Set.univ : Set X) :=
  indexedFinpartition β.sets β.disj β.univ

lemma ClopenCoverPart.toFinpartition_def {X : Type*} [TopologicalSpace X] {d : ℕ}
    {U : Fin d → Set X} (β : ClopenCoverPart U) :
    β.toFinpartition = indexedFinpartition β.sets β.disj β.univ := by rfl
/-- Every part of `β.toFinpartition` is measurable in the Borel `σ`-algebra. -/
lemma ClopenCoverPart.measurableSet_parts {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} {U : Fin d → Set X}
    (β : ClopenCoverPart U) : ∀ C ∈ β.toFinpartition.parts, MeasurableSet C :=
  fun _ hC ↦ measurableSet_of_mem_indexedFinpartition
    (fun r ↦ (β.clopen r).isOpen.measurableSet) hC
/-- Every part of `β.toFinpartition` is clopen. -/
lemma ClopenCoverPart.clopen_parts {X : Type*} [TopologicalSpace X] {d : ℕ}
    {U : Fin d → Set X} (β : ClopenCoverPart U) : ∀ C ∈ β.toFinpartition.parts, IsClopen C :=
  fun _ hC ↦ (mem_parts_indexedFinpartition_iff (A := β.sets) |>.mp hC).2.choose_spec ▸ β.clopen _
private lemma ClopenCoverPart.card_parts_le {X : Type*} [TopologicalSpace X] {d : ℕ}
    {U : Fin d → Set X} (β : ClopenCoverPart U) : β.toFinpartition.parts.card ≤ d := by
  classical
  exact (Finset.card_le_card (by
    rw [ClopenCoverPart.toFinpartition, parts_indexedFinpartition]
    exact Finset.erase_subset _ _)).trans (Finset.card_image_le.trans_eq (Fintype.card_fin d))
private lemma card_parts_dynamicalRefinement_le {X : Type*} (P : Finpartition (Set.univ : Set X))
    (T : X → X) (l : ℕ) : (P.dynamicalRefinement T l).parts.card ≤ P.parts.card ^ l := by
  classical
  induction l with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero, pow_zero]
    exact (Finset.card_le_card (Finpartition.parts_top_subset Set.univ)).trans (by simp)
  | succ l ih =>
    rw [Finpartition.dynamicalRefinement_succ, pow_succ', Finpartition.parts_inf,
      Finpartition.parts_preimage]
    exact ((Finset.card_le_card (Finset.erase_subset _ _)).trans
      (Finset.card_image_le.trans_eq (Finset.card_product _ _))).trans
      (Nat.mul_le_mul_left _ (Finset.card_erase_le.trans (Finset.card_image_le.trans ih)))
private lemma dynamicalRefinement_le_step {X : Type*} (P : Finpartition (Set.univ : Set X))
    (T : X → X) : ∀ {k l : ℕ}, k < l → P.dynamicalRefinement T l ≤ P.preimage (T^[k])
  | 0, _ + 1, _ =>
    by
      rw [Finpartition.dynamicalRefinement_succ, Function.iterate_zero, Finpartition.preimage_id]
      exact inf_le_left
  | k + 1, l + 1, hkl =>
    by
      rw [Finpartition.dynamicalRefinement_succ, Function.iterate_succ, Finpartition.preimage_comp]
      exact inf_le_right.trans (Finpartition.preimage_mono
        (dynamicalRefinement_le_step P T (Nat.lt_of_succ_lt_succ hkl)) T)
/-- On a compact Hausdorff totally disconnected space, every finite open cover admits an indexed
clopen partition subordinated to it. -/
lemma nonempty_clopenCoverPart {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] {d : ℕ} {U : Fin d → Set X} (hU_open : ∀ r, IsOpen (U r))
    (hU_cov : (⋃ r, U r) = Set.univ) : Nonempty (ClopenCoverPart U) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g ↦ g x₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      monotone' := fun _ _ h ↦ h x₀ }
  let μ₀ : Measure X := RealRMK.rieszMeasure Λ
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    let o : C_c(X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
    have ho : ∫ x, o x ∂μ₀ = 1 := RealRMK.integral_rieszMeasure Λ o
    have hval : (o : X → ℝ) = fun _ ↦ (1 : ℝ) := rfl
    rw [hval, integral_const, smul_eq_mul, mul_one, Measure.real] at ho
    exact (ENNReal.ofReal_toReal (measure_ne_top μ₀ Set.univ)).symm.trans
      (by rw [ho, ENNReal.ofReal_one])⟩
  let A₀ : Fin d → Set X := fun r ↦ U r \ ⋃ (s : Fin d) (_ : s < r), U s
  obtain ⟨C, hC_cl, hC_disj, hC_cov, hC_sub, -⟩ :=
    exists_clopen_indexed_partition_symmDiff_lt (μ := μ₀) hU_open hU_cov
      (fun r ↦ (hU_open r).measurableSet.diff (MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ (hU_open _).measurableSet))
      (fun r₁ r₂ hne ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1⟩)
        · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1⟩))
      (Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ by
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hU_cov.symm ▸ Set.mem_univ x)
        have hex : ∃ n : ℕ, ∃ hn : n < d, x ∈ U ⟨n, hn⟩ := ⟨r.1, r.2, hr⟩
        refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
        simp only [Set.mem_iUnion, not_exists]
        exact fun s hs hxs ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨s.2, hxs⟩) hs)
      (fun _ ↦ Set.sdiff_subset) zero_lt_one
  exact ⟨⟨C, hC_disj, hC_cov, hC_cl, hC_sub⟩⟩
/-- Dynamical refinement of a clopen partition under a continuous map consists of clopen sets. -/
lemma isClopen_mem_dynamicalRefinement {X : Type*} [TopologicalSpace X]
    {T : X → X} (hT_cont : Continuous T) {P : Finpartition (Set.univ : Set X)}
    (hP_cl : ∀ C ∈ P.parts, IsClopen C) (l : ℕ) :
    ∀ C ∈ (P.dynamicalRefinement T l).parts, IsClopen C := by
  classical
  induction l with
  | zero =>
    intro C hC; rw [Finpartition.dynamicalRefinement_zero] at hC
    exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)) ▸ isClopen_univ
  | succ l ih =>
    intro C hC; rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf] at hC
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hab
    obtain ⟨_, D, hD, hTD⟩ := Finpartition.mem_parts_preimage_iff.mp hB
    rw [← hTD]; exact (hP_cl ab.1 hA).inter ((ih D hD).preimage hT_cont)
private lemma continuous_indicator_one_of_isClopen {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsClopen C) : Continuous (C.indicator fun _ ↦ (1 : ℝ)) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ C
  · exact (continuousAt_const (y := (1 : ℝ))).congr (Filter.Eventually.mono
      (hC.isOpen.mem_nhds hx) fun _ hy ↦ (Set.indicator_of_mem hy (fun _ ↦ (1 : ℝ))).symm)
  · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.Eventually.mono
      (hC.isClosed.isOpen_compl.mem_nhds hx) fun _ hy ↦
        (Set.indicator_of_notMem hy (fun _ ↦ (1 : ℝ))).symm)
/-- Partition entropy of a clopen partition is continuous with respect to the weak-star topology on
probability measures. -/
lemma continuous_partitionEntropy_of_clopen {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : Finpartition (Set.univ : Set X)} (hP_cl : ∀ C ∈ P.parts, IsClopen C) :
    Continuous (fun μ : ProbabilityMeasure X ↦ partitionEntropy (μ : Measure X) P) := by
  simp_rw [partitionEntropy_def]
  suffices ∀ s : Finset (Set X), (∀ C ∈ s, IsClopen C) →
      Continuous (fun μ : ProbabilityMeasure X ↦ ∑ C ∈ s, Real.negMulLog ((μ : Measure X).real C))
    from this P.parts hP_cl
  intro s; induction s using Finset.induction_on with
  | empty => intro _; simp [continuous_const]
  | @insert C s hCs ih =>
    intro hs; simp_rw [Finset.sum_insert hCs]
    have hC := hs C (Finset.mem_insert_self C s)
    let gC : C(X, ℝ) := ⟨C.indicator fun _ ↦ (1 : ℝ), continuous_indicator_one_of_isClopen hC⟩
    have hterm : Continuous (fun μ : ProbabilityMeasure X ↦
        Real.negMulLog ((μ : Measure X).real C)) :=
      Real.continuous_negMulLog.comp (by
        convert ProbabilityMeasure.continuous_integral_continuousMap gC using 1
        ext μ; exact (integral_indicator_one hC.isOpen.measurableSet).symm)
    exact hterm.add (ih fun D hD ↦ hs D (Finset.mem_insert_of_mem hD))
private lemma cesaroMeasure_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT_cont : Continuous T)
    (ν : Measure X) [IsProbabilityMeasure ν] (k M : ℕ) (h : C(X, ℝ)) :
    ∫ x, h x ∂(cesaroMeasure T ν k M) =
      (1 / (M : ℝ)) * ∑ i ∈ Finset.Ico k (k + M), ∫ x, h (T^[i] x) ∂ν := by
  rw [cesaroMeasure_def, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  have hint (i : ℕ) : Integrable (fun x ↦ h (T^[i] x)) ν :=
    (h.continuous.comp (hT_cont.iterate i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  suffices H : ∀ s : Finset ℕ, Integrable h (∑ i ∈ s, ν.map (T^[i])) ∧
      ∫ x, h x ∂(∑ i ∈ s, ν.map (T^[i])) = ∑ i ∈ s, ∫ x, h (T^[i] x) ∂ν from
    (H (Finset.Ico k (k + M))).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have : IsFiniteMeasure (∑ i ∈ s, ν.map (T^[i])) := ⟨by simp⟩
    have ha_int : Integrable h (ν.map (T^[a])) :=
      (integrable_map_measure h.continuous.aestronglyMeasurable
        (hT_cont.iterate a).measurable.aemeasurable).mpr (hint a)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨integrable_add_measure.mpr ⟨ha_int, ih.1⟩, ?_⟩
    rw [integral_add_measure ha_int ih.1, ih.2,
      integral_map (hT_cont.iterate a).measurable.aemeasurable h.continuous.aestronglyMeasurable]
private lemma measurePreserving_of_forall_integral_comp {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT_cont : Continuous T) (μ : ProbabilityMeasure X)
    (hall : ∀ g : C(X, ℝ), ∫ x, g (T x) ∂(μ : Measure X) = ∫ x, g x ∂(μ : Measure X)) :
    MeasurePreserving T (μ : Measure X) (μ : Measure X) := by
  refine ⟨hT_cont.measurable, ?_⟩
  let μ_map : ProbabilityMeasure X := ProbabilityMeasure.map μ T
  suffices h : μ_map = μ by
    simpa [μ_map, ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure h
  have hconst : Tendsto (fun _ : ℕ ↦ μ_map) atTop (𝓝 μ_map) := tendsto_const_nhds
  refine tendsto_nhds_unique hconst ?_
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
  have hm : ∫ x, g x ∂(μ_map : Measure X) = ∫ x, g.toContinuousMap (T x) ∂(μ : Measure X) := by
    simp only [μ_map, ProbabilityMeasure.toMeasure_map]
    rw [integral_map hT_cont.measurable.aemeasurable g.continuous.aestronglyMeasurable]; rfl
  rw [hm, hall g.toContinuousMap]; exact tendsto_const_nhds
private lemma measurePreserving_of_weakStar_cesaro_subseq {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT_cont : Continuous T) (ν : Measure X) [IsProbabilityMeasure ν]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {seq : ℕ → ProbabilityMeasure X}
    (hseq : ∀ j : ℕ, (seq j : Measure X) = cesaroMeasure T ν 0 (max 1 (K (φ j))))
    {μ : ProbabilityMeasure X} (hlim : Tendsto seq atTop (𝓝 μ)) :
    MeasurePreserving T (μ : Measure X) (μ : Measure X) := by
  refine measurePreserving_of_forall_integral_comp hT_cont μ fun gc ↦ ?_
  let gcT : C(X, ℝ) := gc.comp ⟨T, hT_cont⟩
  have h1 := ((ProbabilityMeasure.continuous_integral_continuousMap gcT).tendsto μ).comp hlim
  have h2 := ((ProbabilityMeasure.continuous_integral_continuousMap gc).tendsto μ).comp hlim
  have hdiff : Tendsto (fun j : ℕ ↦ (∫ x, gcT x ∂(seq j : Measure X)) -
        ∫ x, gc x ∂(seq j : Measure X)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j : ℕ ↦ (2 * ‖gc‖) / max (1 : ℝ) ((K (φ j) : ℕ) : ℝ))
      (fun j ↦ ?_) (by
        have hlim_den : Tendsto (fun j ↦ max (1 : ℝ) ((K (φ j) : ℕ) : ℝ)) atTop atTop :=
          tendsto_atTop_mono (fun j ↦ le_max_right (1 : ℝ) _)
            (tendsto_natCast_atTop_atTop.comp (hK_top.comp hφ.tendsto_atTop))
        simpa using tendsto_const_nhds.div_atTop hlim_den)
    rw [Real.norm_eq_abs, hseq j]
    have hmax_cast : max (1 : ℝ) ((K (φ j) : ℕ) : ℝ) = ((max 1 (K (φ j)) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hmax_cast]
    let Mj := max 1 (K (φ j))
    have hMj_pos : (0 : ℝ) < Mj := Nat.cast_pos.mpr (le_max_left 1 _)
    rw [cesaroMeasure_integral hT_cont ν 0 Mj gcT, cesaroMeasure_integral hT_cont ν 0 Mj gc,
      ← mul_sub, zero_add, Nat.Ico_zero_eq_range]
    have h1s : ∑ i ∈ Finset.range Mj, ∫ x, gcT (T^[i] x) ∂ν =
        ∑ i ∈ Finset.range Mj, ∫ x, gc (T^[i + 1] x) ∂ν :=
      Finset.sum_congr rfl fun i _ ↦ integral_congr_ae
        (Filter.Eventually.of_forall fun x ↦ by
          simp [gcT, Function.iterate_succ_apply'])
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Mj ≠ 0)
    rw [h1s, hm', Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply]
    have hm'_pos : (0 : ℝ) < (m'.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m')
    rw [add_sub_add_comm, sub_self, zero_add, abs_mul,
      abs_of_pos (one_div_pos.mpr hm'_pos), one_div_mul_eq_div,
      ← show (Mj : ℝ) = (m'.succ : ℝ) from by exact_mod_cast hm']
    refine div_le_div_of_nonneg_right ?_ hMj_pos.le
    have hnorm_it (k : ℕ) : |∫ x, gc (T^[k] x) ∂ν| ≤ ‖gc‖ :=
      (abs_integral_le_integral_abs).trans ((integral_mono
        ((gc.continuous.comp (hT_cont.iterate k)).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _)
        fun x ↦ gc.norm_coe_le_norm (T^[k] x)).trans_eq (by simp [probReal_univ]))
    exact (abs_sub_le _ 0 _).trans (by
      simpa [sub_zero, zero_sub, abs_neg, two_mul] using
        add_le_add (hnorm_it (m' + 1)) (hnorm_it 0))
  exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h2) hdiff)
/-- The set of `T`-invariant probability measures on a compact metrizable space is closed in the
weak-star topology. -/
lemma isClosed_measurePreserving {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT_cont : Continuous T) :
    IsClosed {μ : ProbabilityMeasure X |
      MeasurePreserving T (μ : Measure X) (μ : Measure X)} := by
  have heq : {μ : ProbabilityMeasure X | MeasurePreserving T (μ : Measure X) (μ : Measure X)} =
      ⋂ g : C(X, ℝ), {μ : ProbabilityMeasure X |
        ∫ x, (g.comp ⟨T, hT_cont⟩) x ∂(μ : Measure X) = ∫ x, g x ∂(μ : Measure X)} := by
    ext μ
    simp only [Set.mem_ofPred, Set.mem_iInter, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    refine ⟨fun hmp g ↦ ?_, fun hall ↦ measurePreserving_of_forall_integral_comp hT_cont μ hall⟩
    rw [← integral_map hT_cont.measurable.aemeasurable g.continuous.aestronglyMeasurable,
      hmp.map_eq]
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_eq
    (ProbabilityMeasure.continuous_integral_continuousMap (g.comp ⟨T, hT_cont⟩))
    (ProbabilityMeasure.continuous_integral_continuousMap g)
/-- Existence of an ergodic Borel probability measure for any continuous self-map of a nonempty
compact metrizable space. -/
lemma exists_ergodic_of_compact_metrizable {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] {T : X → X} (hT_cont : Continuous T) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ Ergodic T μ := by
  have : PolishSpace X :=
    let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    let _ : MetricSpace X := MetricSpace.ofT0PseudoMetricSpace X
    inferInstance
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ν : Measure X := Measure.dirac x₀
  let seq : ℕ → ProbabilityMeasure X := fun n ↦ ⟨cesaroMeasure T ν 0 (max 1 (n + 1)),
      isProbabilityMeasure_cesaroMeasure hT_cont.measurable ν 0 (le_max_left 1 _)⟩
  obtain ⟨μ₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := seq) (fun _ ↦ Set.mem_univ _)
  have hμ₀_mp : MeasurePreserving T (μ₀ : Measure X) (μ₀ : Measure X) :=
    measurePreserving_of_weakStar_cesaro_subseq hT_cont ν (tendsto_add_atTop_nat 1) hφ
      (fun _ ↦ rfl) hlim
  obtain ⟨ω, hω⟩ := (ae_ergodic_ergodicComponentKernel hμ₀_mp).exists
  exact ⟨ergodicComponentKernel (μ₀ : Measure X) T ω, inferInstance, hω.toMeasurePreserving, hω⟩
private lemma tendsto_one_div_add_one_mul_log {C : ℝ} (hC : 1 ≤ C) :
    Tendsto (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) * Real.log (C * ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm
    (a := fun k : ℕ ↦ (2 * Real.sqrt C) / Real.sqrt ((k + 1 : ℕ) : ℝ))
    (fun k ↦ ?_)
    ((tendsto_const_nhds (x := 2 * Real.sqrt C)).div_atTop
      (tendsto_atTop_atTop.mpr fun B ↦ ⟨⌈(max 0 B) ^ 2⌉₊, fun k hk ↦ (le_max_right 0 B).trans
          ((Real.sqrt_sq (le_max_left 0 B)).symm.trans_le (Real.sqrt_le_sqrt
            ((Nat.le_ceil _).trans
              (Nat.cast_le.mpr (Nat.le_succ_of_le hk) :
                ((⌈(max 0 B) ^ 2⌉₊ : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ)))))⟩))
  rw [Real.norm_eq_abs]
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hx_ge1 : 1 ≤ C * ((k + 1 : ℕ) : ℝ) :=
    one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast Nat.succ_pos k)
  have hx_pos : 0 < C * ((k + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hx_ge1
  have hsq : Real.log (C * ((k + 1 : ℕ) : ℝ)) =
      2 * Real.log (Real.sqrt (C * ((k + 1 : ℕ) : ℝ))) := by
    rw [← Real.log_rpow (Real.sqrt_pos.mpr hx_pos), Real.rpow_two, Real.sq_sqrt hx_pos.le]
  have hlog_le : Real.log (C * ((k + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (C * ((k + 1 : ℕ) : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)]
  rw [abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hk_pos.le) (Real.log_nonneg hx_ge1)),
    one_div_mul_eq_div]
  refine (div_le_div_of_nonneg_right hlog_le hk_pos.le).trans_eq ?_
  rw [Real.sqrt_mul (zero_le_one.trans hC)]
  have hsr : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  calc 2 * (Real.sqrt C * Real.sqrt ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)
      = 2 * (Real.sqrt C * Real.sqrt ((k + 1 : ℕ) : ℝ)) /
          (Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2) := by
            rw [Real.sq_sqrt hk_pos.le]
    _ = (2 * Real.sqrt C) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      field_simp [hsr]
private noncomputable def prevHorizon {k : ℕ} (a : Fin k → ℝ) (i : Fin k) (n : ℕ) : ℕ :=
  if h : (i : ℕ) = 0 then 0 else weightedHorizon a ⟨(i : ℕ) - 1, by omega⟩ n
private lemma prevHorizon_zero {m : ℕ} (a : Fin (m + 1) → ℝ) (n : ℕ) :
    prevHorizon a 0 n = 0 := by simp [prevHorizon]
private lemma weightPrefixSum_eq_prev_add {m : ℕ} (a : Fin (m + 1) → ℝ)
    {i : Fin (m + 1)} (hi0 : (i : ℕ) ≠ 0) :
    weightPrefixSum a i = weightPrefixSum a ⟨(i : ℕ) - 1, by omega⟩ + a i := by
  let i' : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
  have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· ≤ i')) := by
    ext j; simp only [i', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.le_def]; omega
  have hnotmem : i ∉ Finset.univ.filter (· ≤ i') := by
    simp only [i', Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [weightPrefixSum_def, weightPrefixSum_def, hfilt, Finset.sum_insert hnotmem, add_comm]
private lemma prevHorizon_le_weightedHorizon {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) (i : Fin (m + 1)) (n : ℕ) :
    prevHorizon a i n ≤ weightedHorizon a i n := by
  dsimp only [prevHorizon]; split_ifs with hi0
  · exact Nat.zero_le _
  · rw [weightedHorizon_def, weightedHorizon_def]
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
    rw [weightPrefixSum_eq_prev_add a hi0]; linarith [(isValidWeights_iff.mp ha).2 i]
private lemma prevHorizon_eq_of_weight_zero {m : ℕ} {a : Fin (m + 1) → ℝ}
    {i : Fin (m + 1)} (hai : a i = 0) (n : ℕ) :
    prevHorizon a i n = weightedHorizon a i n := by
  dsimp only [prevHorizon]; split_ifs with hi0
  · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq; simp [hai]
  · rw [weightedHorizon_def, weightedHorizon_def, weightPrefixSum_eq_prev_add a hi0, hai, add_zero]
private lemma one_le_weightedHorizon {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) (i : Fin (m + 1)) {n : ℕ} (hn1 : 1 ≤ n) :
    1 ≤ weightedHorizon a i n := by
  rw [weightedHorizon_def]
  exact Nat.ceil_pos.mpr (mul_pos (ha.weightPrefixSum_pos i) (Nat.cast_pos.mpr hn1))
private lemma weightedHorizon_mono {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) {i j : Fin (m + 1)} (hij : i ≤ j) (n : ℕ) :
    weightedHorizon a i n ≤ weightedHorizon a j n := by
  rw [weightedHorizon_def, weightedHorizon_def, weightPrefixSum_def, weightPrefixSum_def]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hij⟩)
      (fun k _ _ ↦ (isValidWeights_iff.mp ha).2 k)) (Nat.cast_nonneg n))
private lemma weightedHorizon_le_last {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) (i : Fin (m + 1)) (n : ℕ) :
    weightedHorizon a i n ≤ weightedHorizon a ⟨m, Nat.lt_succ_self m⟩ n :=
  weightedHorizon_mono ha (Fin.le_def.mpr (Nat.le_of_lt_succ i.2)) n
private lemma two_mul_le_weightedHorizon_sub_prevHorizon {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : IsValidWeights a) {i : Fin (m + 1)} (hai : 0 < a i) {l n : ℕ}
    (hn : (2 * (l : ℝ) + 1) / a i ≤ (n : ℝ)) :
    2 * l ≤ weightedHorizon a i n - prevHorizon a i n := by
  have han : 2 * (l : ℝ) + 1 ≤ a i * (n : ℝ) := by have := (div_le_iff₀ hai).mp hn; linarith
  dsimp only [prevHorizon]; split_ifs with hi0
  · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq; rw [Nat.sub_zero, weightedHorizon_zero_left]
    exact_mod_cast (by linarith : 2 * (l : ℝ) ≤ a 0 * (n : ℝ)).trans (Nat.le_ceil _)
  · let i' : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hlo_lt : (weightedHorizon a i' n : ℝ) < weightPrefixSum a i' * (n : ℝ) + 1 := by
      rw [weightedHorizon_def]
      exact Nat.ceil_lt_add_one (mul_nonneg (ha.weightPrefixSum_pos i').le (Nat.cast_nonneg n))
    have hhi_ge : weightPrefixSum a i * (n : ℝ) ≤ (weightedHorizon a i n : ℝ) := by
      rw [weightedHorizon_def]; exact Nat.le_ceil _
    rw [weightPrefixSum_eq_prev_add a hi0, add_mul] at hhi_ge; dsimp only [i'] at hlo_lt
    have hlt_nat : 2 * l + weightedHorizon a ⟨(i : ℕ) - 1, by omega⟩ n < weightedHorizon a i n :=
      Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
    omega
private lemma finpartition_inf_measurable {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (Q : ι → Finpartition (Set.univ : Set X))
    (hQ : ∀ i ∈ s, ∀ C ∈ (Q i).parts, MeasurableSet C) :
    ∀ C ∈ (s.inf Q).parts, MeasurableSet C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro C hC; rw [Finset.inf_empty] at hC
    exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)) ▸ MeasurableSet.univ
  | @insert i s hi ih =>
    intro C hC; rw [Finset.inf_insert, Finpartition.parts_inf] at hC
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hab
    exact (hQ i (Finset.mem_insert_self i s) ab.1 hA).inter
      (ih (fun j hj ↦ hQ j (Finset.mem_insert_of_mem hj)) ab.2 hB)
private lemma partitionEntropy_finset_inf_le {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset ι)
    (Q : ι → Finpartition (Set.univ : Set X))
    (hQ : ∀ i ∈ s, ∀ C ∈ (Q i).parts, MeasurableSet C) :
    partitionEntropy μ (s.inf Q) ≤ ∑ i ∈ s, partitionEntropy μ (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.inf_empty]
  | @insert i s hi ih =>
    have hQ' : ∀ j ∈ s, ∀ C ∈ (Q j).parts, MeasurableSet C :=
      fun j hj ↦ hQ j (Finset.mem_insert_of_mem hj)
    rw [Finset.inf_insert, Finset.sum_insert hi]
    exact (partitionEntropy_inf_le_add (hQ i (Finset.mem_insert_self i s))
      (finpartition_inf_measurable s Q hQ')).trans (add_le_add le_rfl (ih hQ'))
private noncomputable def clopenDynEntropyInf {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (T : X → X) (l : ℕ) (θ : Measure X) {d : ℕ} (U : Fin d → Set X) : ℝ :=
  sInf {v : ℝ | ∃ β : ClopenCoverPart U,
    v = partitionEntropy θ (β.toFinpartition.dynamicalRefinement T l)}
private lemma clopenDynEntropyInf_bddBelow {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (T : X → X) (l : ℕ) (θ : Measure X) [IsProbabilityMeasure θ] {d : ℕ} (U : Fin d → Set X) :
    BddBelow {v : ℝ | ∃ β : ClopenCoverPart U,
      v = partitionEntropy θ (β.toFinpartition.dynamicalRefinement T l)} :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact partitionEntropy_nonneg _⟩
private lemma clopenDynEntropyInf_nonneg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (T : X → X) (l : ℕ) (θ : Measure X) [IsProbabilityMeasure θ] {d : ℕ} {U : Fin d → Set X}
    (hβ : Nonempty (ClopenCoverPart U)) :
    0 ≤ clopenDynEntropyInf T l θ U := by
  obtain ⟨β₀⟩ := hβ
  refine le_csInf ⟨partitionEntropy θ (β₀.toFinpartition.dynamicalRefinement T l), β₀, rfl⟩ ?_
  rintro _ ⟨_, rfl⟩; exact partitionEntropy_nonneg _
private lemma clopenDynEntropyInf_le_log {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] {T : X → X} (hT_cont : Continuous T)
    (l : ℕ) (θ : Measure X) [IsProbabilityMeasure θ] {d M : ℕ} {U : Fin d → Set X}
    (hβ : Nonempty (ClopenCoverPart U)) (hdM : d ≤ M) (_hM1 : 1 ≤ M) :
    clopenDynEntropyInf T l θ U ≤ (l : ℝ) * Real.log (M : ℝ) := by
  obtain ⟨β₀⟩ := hβ
  have hcard : (β₀.toFinpartition.dynamicalRefinement T l).parts.card ≤ M ^ l :=
    (card_parts_dynamicalRefinement_le _ _ _).trans
      (Nat.pow_le_pow_left (β₀.card_parts_le.trans hdM) l)
  have hmeas : ∀ C ∈ (β₀.toFinpartition.dynamicalRefinement T l).parts, MeasurableSet C :=
    fun _ ↦ β₀.toFinpartition.measurableSet_of_mem_dynamicalRefinement
      β₀.measurableSet_parts hT_cont.measurable l
  refine (csInf_le (clopenDynEntropyInf_bddBelow T l θ U) ⟨β₀, rfl⟩).trans
    ((partitionEntropy_le_log_card hmeas).trans ?_)
  have hpos_c : 0 < (β₀.toFinpartition.dynamicalRefinement T l).parts.card :=
    ((β₀.toFinpartition.dynamicalRefinement T l).parts_nonempty (by
      intro hbot; have h1 : (Set.univ : Set X) = ∅ := by
        simp [Set.bot_eq_empty] at hbot
      obtain ⟨x₀⟩ := ‹Nonempty X›; exact Set.notMem_empty x₀ (h1 ▸ Set.mem_univ x₀))).card_pos
  exact (Real.log_le_log (Nat.cast_pos.mpr hpos_c)
    (Nat.cast_le.mpr hcard : ((β₀.toFinpartition.dynamicalRefinement T l).parts.card : ℝ) ≤
      ((M ^ l : ℕ) : ℝ))).trans_eq (by rw [Nat.cast_pow, Real.log_pow])
private lemma abs_clopenDynEntropyInf_cesaro_succ_sub_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT_cont : Continuous T)
    (ν : Measure X) [IsProbabilityMeasure ν] (l : ℕ) {d M : ℕ} {U : Fin d → Set X}
    (hβ : Nonempty (ClopenCoverPart U)) (hdM : d ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    |clopenDynEntropyInf T l (cesaroMeasure T ν 0 (k + 1)) U -
        clopenDynEntropyInf T l (cesaroMeasure T ν 0 k) U| ≤
      (1 / ((k + 1 : ℕ) : ℝ)) * Real.log (3 * ((M ^ l : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure (cesaroMeasure T ν 0 (k + 1)) :=
    isProbabilityMeasure_cesaroMeasure hT_cont.measurable ν 0 (by omega)
  have : IsProbabilityMeasure (cesaroMeasure T ν 0 k) :=
    isProbabilityMeasure_cesaroMeasure hT_cont.measurable ν 0 hk
  have hpt (β : ClopenCoverPart U) :
      |partitionEntropy (cesaroMeasure T ν 0 (k + 1)) (β.toFinpartition.dynamicalRefinement T l) -
        partitionEntropy (cesaroMeasure T ν 0 k) (β.toFinpartition.dynamicalRefinement T l)| ≤
        (1 / ((k + 1 : ℕ) : ℝ)) * Real.log (3 * ((M ^ l : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ)) :=
    abs_partitionEntropy_cesaro_succ_sub_le hT_cont ν
      (fun _ ↦ β.toFinpartition.measurableSet_of_mem_dynamicalRefinement
        β.measurableSet_parts hT_cont.measurable l)
      ((card_parts_dynamicalRefinement_le _ _ _).trans
        (Nat.pow_le_pow_left (β.card_parts_le.trans hdM) l)) hk
  obtain ⟨β₀⟩ := hβ
  have h1 : clopenDynEntropyInf T l (cesaroMeasure T ν 0 (k + 1)) U -
      (1 / ((k + 1 : ℕ) : ℝ)) * Real.log (3 * ((M ^ l : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ)) ≤
      clopenDynEntropyInf T l (cesaroMeasure T ν 0 k) U := by
    refine le_csInf ⟨_, ⟨β₀, rfl⟩⟩ ?_
    rintro _ ⟨β, rfl⟩
    have hcs : clopenDynEntropyInf T l (cesaroMeasure T ν 0 (k + 1)) U ≤
        partitionEntropy (cesaroMeasure T ν 0 (k + 1)) (β.toFinpartition.dynamicalRefinement T l) :=
      csInf_le (clopenDynEntropyInf_bddBelow T l (cesaroMeasure T ν 0 (k + 1)) U) ⟨β, rfl⟩
    linarith [(abs_le.mp (hpt β)).2]
  have h2 : clopenDynEntropyInf T l (cesaroMeasure T ν 0 k) U -
      (1 / ((k + 1 : ℕ) : ℝ)) * Real.log (3 * ((M ^ l : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ)) ≤
      clopenDynEntropyInf T l (cesaroMeasure T ν 0 (k + 1)) U := by
    refine le_csInf ⟨_, ⟨β₀, rfl⟩⟩ ?_
    rintro _ ⟨β, rfl⟩
    have hcs : clopenDynEntropyInf T l (cesaroMeasure T ν 0 k) U ≤
        partitionEntropy (cesaroMeasure T ν 0 k) (β.toFinpartition.dynamicalRefinement T l) :=
      csInf_le (clopenDynEntropyInf_bddBelow T l (cesaroMeasure T ν 0 k) U) ⟨β, rfl⟩
    linarith [(abs_le.mp (hpt β)).1]
  exact abs_le.mpr ⟨neg_le_sub_iff_le_add.mpr (by linarith), sub_le_iff_le_add.mpr (by linarith)⟩
private lemma zeroDim_frostman_beta_bound {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (f' : C(X 0, ℝ))
    {d : Fin (m + 1) → ℕ} (U_idx : ∀ i, Fin (d i) → Set (X 0))
    (hU_sub : ∀ i r, ∃ E ∈ tailCoverJoin τ 𝒰 i, U_idx i r ⊆ E)
    {M : ℕ} (hd_le_M : ∀ i, d i ≤ M)
    {s : ℝ} {l n : ℕ} (hl : 1 ≤ l) (hn1 : 1 ≤ n)
    (hn_ge : ∀ i : Fin (m + 1), 0 < a i → (2 * (l : ℝ) + 1) / a i ≤ (n : ℝ))
    (ν : Measure (X 0)) [IsProbabilityMeasure ν]
    (hν_le_cost : ∀ E ∈ weightedCoverJoin (T 0) τ a 𝒰 n,
      ν E ≤ weightedTermCost (T 0) (a 0) s f' n E)
    (β : ∀ i : Fin (m + 1), ClopenCoverPart (U_idx i)) :
    (n : ℝ) * (l : ℝ) * s -
        ((2 * (l : ℝ) * (weightedHorizon a 0 n : ℝ)) / a 0) *
          coverOscillation (tailCoverJoin τ 𝒰 0) f' -
        (((weightedHorizon a 0 n : ℝ) * (l : ℝ)) / a 0) *
          (∫ x, f' x ∂(cesaroMeasure (T 0) ν 0 (weightedHorizon a 0 n))) -
        2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ) -
        ((m + 1 : ℕ) : ℝ) * (weightedHorizon a ⟨m, Nat.lt_succ_self m⟩ n : ℝ) * Real.log 2 ≤
      ∑ i : Fin (m + 1),
        ((weightedHorizon a i n : ℝ) *
            partitionEntropy (cesaroMeasure (T 0) ν 0 (weightedHorizon a i n))
              ((β i).toFinpartition.dynamicalRefinement (T 0) l) -
          (prevHorizon a i n : ℝ) *
            partitionEntropy (cesaroMeasure (T 0) ν 0 (prevHorizon a i n))
              ((β i).toFinpartition.dynamicalRefinement (T 0) l)) := by
  classical
  have hT₀_cont : Continuous (T 0) := hτ.continuous_map 0
  have ha0_pos : 0 < a 0 := (isValidWeights_iff.mp ha).1
  have ha_nn : ∀ i : Fin (m + 1), 0 ≤ a i := (isValidWeights_iff.mp ha).2
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let w_f : ℝ := coverOscillation (tailCoverJoin τ 𝒰 0) f'
  have hwf_nn : 0 ≤ w_f := coverOscillation_nonneg _ _
  let tH (i : Fin (m + 1)) : ℕ := weightedHorizon a i n
  let pH (i : Fin (m + 1)) : ℕ := prevHorizon a i n
  let tm : ℕ := weightedHorizon a ⟨m, Nat.lt_succ_self m⟩ n
  let ces (k : ℕ) : Measure (X 0) := cesaroMeasure (T 0) ν 0 k
  have ht0_ge1 : 1 ≤ tH 0 := one_le_weightedHorizon ha 0 hn1
  have hti_ge1 (i : Fin (m + 1)) : 1 ≤ tH i := one_le_weightedHorizon ha i hn1
  have hti_le_tm (i : Fin (m + 1)) : tH i ≤ tm := weightedHorizon_le_last ha i n
  let S_act := Finset.univ.filter fun i : Fin (m + 1) ↦ pH i < tH i
  let Q_part (i : Fin (m + 1)) : Finpartition (Set.univ : Set (X 0)) :=
    ((β i).toFinpartition.dynamicalRefinement (T 0) (tH i - pH i)).preimage ((T 0)^[pH i])
  have hQ_meas (i : Fin (m + 1)) : ∀ C ∈ (Q_part i).parts, MeasurableSet C := fun _ hC ↦
    Finpartition.measurableSet_of_mem_preimage
      (fun _ ↦ (β i).toFinpartition.measurableSet_of_mem_dynamicalRefinement
        (β i).measurableSet_parts hT₀_cont.measurable _)
      (hT₀_cont.iterate _).measurable hC
  let 𝒬 : Finpartition (Set.univ : Set (X 0)) := S_act.inf Q_part
  have h𝒬_meas : ∀ A ∈ 𝒬.parts, MeasurableSet A :=
    finpartition_inf_measurable S_act Q_part fun i _ ↦ hQ_meas i
  have h𝒬_ref : ∀ A ∈ 𝒬.parts, ∃ E ∈ weightedCoverJoin (T 0) τ a 𝒰 n, A ⊆ E ∧
      ∀ k < tH 0, ∃ V ∈ tailCoverJoin τ 𝒰 0, E ⊆ (T 0)^[k] ⁻¹' V := by
    intro A hA
    have hblock (j : Fin (m + 1)) (k : ℕ) (hk : k < tH j) :
        ∃ (i : Fin (m + 1)) (r : Fin (d i)), i ≤ j ∧ A ⊆ (T 0)^[k] ⁻¹' (U_idx i r) := by
      let Sj := Finset.univ.filter fun i : Fin (m + 1) ↦ i ≤ j ∧ k < tH i
      have hj_mem : j ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl, hk⟩
      let i := Sj.min' ⟨j, hj_mem⟩
      have hi_spec := Finset.mem_filter.mp (Sj.min'_mem ⟨j, hj_mem⟩)
      have hlo_le_k : pH i ≤ k := by
        dsimp only [pH, prevHorizon]; split_ifs with hi0
        · exact Nat.zero_le k
        · let i' : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
          by_contra hnot
          have hle := Sj.min'_le i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i',
            le_trans (by simp [i', Fin.le_def]; omega) hi_spec.2.1, Nat.lt_of_not_ge hnot⟩)
          change i ≤ i' at hle; simp only [i', Fin.le_def] at hle; omega
      have hi_act : i ∈ S_act :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_lt hlo_le_k hi_spec.2.2⟩
      obtain ⟨C_pre, hC_pre, hAC_pre⟩ := (Finset.inf_le hi_act : 𝒬 ≤ Q_part i) hA
      obtain ⟨_, C_dyn, hC_dyn, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC_pre
      obtain ⟨D_pre, hD_pre, hCD_pre⟩ := (dynamicalRefinement_le_step (β i).toFinpartition (T 0)
        (Nat.sub_lt_sub_right hlo_le_k hi_spec.2.2)) hC_dyn
      obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD_pre
      obtain ⟨_, r, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hD
      refine ⟨i, r, hi_spec.2.1, fun x hxA ↦ ?_⟩
      have hx2 : (T 0)^[k - pH i] ((T 0)^[pH i] x) ∈ (β i).sets r := hCD_pre (hAC_pre hxA)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlo_le_k] at hx2
      exact (β i).sub r hx2
    have hU_for (j : Fin (m + 1)) :
        ∃ Uj ∈ dynSetCover (T 0) (coverPreimage (τ j) (𝒰 j)) (tH j), A ⊆ Uj ∧
          ∀ k < tH j, ∃ B ∈ coverPreimage (τ j) (𝒰 j), Uj ⊆ (T 0)^[k] ⁻¹' B := by
      cases hk : tH j with
      | zero =>
        refine ⟨Set.univ, by rw [dynSetCover_zero]; exact Set.mem_singleton _,
          Set.subset_univ _, fun _ hk0 ↦ by
            omega⟩
      | succ r_len =>
        have hex_step (q : Fin (r_len + 1)) :
            ∃ Bq ∈ coverPreimage (τ j) (𝒰 j), A ⊆ (T 0)^[(q : ℕ)] ⁻¹' Bq := by
          obtain ⟨i, r, hij, hsub_q⟩ := hblock j q.1 (by rw [hk]; exact q.2)
          obtain ⟨E_i, hE_mem, hU_sub_E⟩ := hU_sub i r
          obtain ⟨W, hW_mem, hU_eq⟩ := mem_tailCoverJoin_iff.mp hE_mem
          let j_sub : {s : Fin (m + 1) // i ≤ s} := ⟨j, hij⟩
          exact ⟨W j_sub, hW_mem j_sub, hsub_q.trans (Set.preimage_mono
            (hU_sub_E.trans (hU_eq ▸ Set.iInter_subset W j_sub)))⟩
        choose B hB_mem hB_sub using hex_step
        refine ⟨⋂ q : Fin (r_len + 1), (T 0)^[(q : ℕ)] ⁻¹' B q,
          mem_dynSetCover_succ_iff.mpr ⟨B, hB_mem, rfl⟩,
          Set.subset_iInter hB_sub, fun k hk0 ↦ ⟨B ⟨k, hk0⟩, hB_mem ⟨k, hk0⟩,
              Set.iInter_subset (fun q : Fin (r_len + 1) ↦ (T 0)^[(q : ℕ)] ⁻¹' B q) ⟨k, hk0⟩⟩⟩
    choose U_all hU_all_mem hU_all_sub hU_all_step using hU_for
    refine ⟨⋂ j : Fin (m + 1), U_all j,
      mem_weightedCoverJoin_iff.mpr ⟨U_all, hU_all_mem, rfl⟩,
      Set.subset_iInter hU_all_sub, fun k hk0 ↦ ?_⟩
    have hstep_s (s : {s : Fin (m + 1) // 0 ≤ s}) :
        ∃ B ∈ coverPreimage (τ s.1) (𝒰 s.1), U_all s.1 ⊆ (T 0)^[k] ⁻¹' B :=
      hU_all_step s.1 k (lt_of_lt_of_le hk0 (weightedHorizon_mono ha (Fin.zero_le s.1) n))
    choose W hW_mem hW_sub using hstep_s
    exact ⟨⋂ s : {s : Fin (m + 1) // 0 ≤ s}, W s, mem_tailCoverJoin_iff.mpr ⟨W, hW_mem, rfl⟩,
      fun x hx ↦ Set.mem_iInter.mpr fun s ↦ hW_sub s (Set.mem_iInter.mp hx s.1)⟩
  have hbirk_int_k (k : ℕ) : Integrable (birkhoffSum (T 0) f' k) ν := by
    induction k with
    | zero => simp [birkhoffSum_zero]
    | succ k ih =>
      rw [birkhoffSum_succ]
      exact ih.add ((f'.continuous.comp (hT₀_cont.iterate k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hbirk_int := hbirk_int_k (tH 0)
  have hH_𝒬 : (n : ℝ) * s - ((2 * (tH 0 : ℝ)) / a 0) * w_f -
      (1 / a 0) * (∫ x, birkhoffSum (T 0) f' (tH 0) x ∂ν) ≤ partitionEntropy ν 𝒬 := by
    have hbdd_osc : BddAbove {r : ℝ | ∃ U ∈ tailCoverJoin τ 𝒰 0,
        ∃ u ∈ U, ∃ v ∈ U, r = |f' u - f' v|} :=
      ⟨2 * ‖f'‖, by
        rintro _ ⟨_, _, u, _, v, _, rfl⟩; rw [← Real.norm_eq_abs]
        linarith [norm_sub_le (f' u) (f' v), f'.norm_coe_le_norm u, f'.norm_coe_le_norm v]⟩
    have hpart_bound (A : Set (X 0)) (hA : A ∈ 𝒬.parts) :
        ∫ x in A, ((n : ℝ) * s - ((2 * (tH 0 : ℝ)) / a 0) * w_f -
          (1 / a 0) * birkhoffSum (T 0) f' (tH 0) x) ∂ν ≤ Real.negMulLog (ν.real A) := by
      by_cases hνA0 : ν.real A = 0
      · have hνA_zero : ν A = 0 := by
          rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hνA0
          exact hνA0.resolve_right (measure_ne_top ν A)
        rw [setIntegral_measure_zero _ hνA_zero, hνA0, Real.negMulLog_zero]
      · have hνA_pos : 0 < ν.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hνA0)
        obtain ⟨E, hE_mem, hAE, hE_osc⟩ := h𝒬_ref A hA
        have hνA_le_E : ν.real A ≤ Real.exp (-s * (n : ℝ) + (1 / a 0) *
            sSup ((birkhoffSum (T 0) f' (tH 0)) '' E)) := by
          have hle1 : ν A ≤ weightedTermCost (T 0) (a 0) s f' n E :=
            (measure_mono hAE).trans (hν_le_cost E hE_mem)
          rw [weightedTermCost_apply, ← weightedHorizon_zero_left] at hle1
          exact ((ENNReal.toReal_le_toReal (measure_ne_top ν A) ENNReal.ofReal_ne_top).mpr
            hle1).trans_eq (by rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), one_div, neg_mul])
        have hpt_le (x : X 0) (hxA : x ∈ A) :
            (n : ℝ) * s - ((2 * (tH 0 : ℝ)) / a 0) * w_f -
              (1 / a 0) * birkhoffSum (T 0) f' (tH 0) x ≤ -Real.log (ν.real A) := by
          have hsSup_bd : sSup ((birkhoffSum (T 0) f' (tH 0)) '' E) ≤
              birkhoffSum (T 0) f' (tH 0) x + (tH 0 : ℝ) * w_f := by
            refine csSup_le (((Set.nonempty_iff_ne_empty.mpr (𝒬.ne_bot hA)).mono hAE).image _) ?_
            rintro _ ⟨y, hyE, rfl⟩
            have hsum_diff : ∀ m_k ≤ tH 0,
                birkhoffSum (T 0) f' m_k y - birkhoffSum (T 0) f' m_k x ≤ (m_k : ℝ) * w_f := by
              intro m_k hm_le; induction m_k with
              | zero => simp [birkhoffSum_zero]
              | succ k ih =>
                rw [birkhoffSum_succ_apply, birkhoffSum_succ_apply]
                obtain ⟨V, hV_mem, hEV⟩ := hE_osc k (Nat.lt_of_succ_le hm_le)
                have hk_le : f' ((T 0)^[k] y) - f' ((T 0)^[k] x) ≤ w_f := by
                  dsimp only [w_f]; rw [coverOscillation_def]
                  exact (le_abs_self _).trans (le_csSup hbdd_osc
                    ⟨V, hV_mem, (T 0)^[k] y, hEV hyE, (T 0)^[k] x, hEV (hAE hxA), rfl⟩)
                have ih' := ih (Nat.le_of_succ_le hm_le); push_cast; linarith
            linarith [hsum_diff (tH 0) le_rfl]
          have hlog_le : Real.log (ν.real A) ≤ -s * (n : ℝ) + (1 / a 0) *
              (birkhoffSum (T 0) f' (tH 0) x + (tH 0 : ℝ) * w_f) :=
            (Real.log_le_log hνA_pos hνA_le_E).trans ((Real.log_exp _).le.trans
              (add_le_add_right
                (mul_le_mul_of_nonneg_left hsSup_bd (one_div_nonneg.mpr ha0_pos.le)) _))
          linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg (tH 0)) ha0_pos.le) hwf_nn,
            show ((2 * (tH 0 : ℝ)) / a 0) * w_f = 2 * (((tH 0 : ℝ) / a 0) * w_f) by ring,
            show (1 / a 0) * (birkhoffSum (T 0) f' (tH 0) x + (tH 0 : ℝ) * w_f) =
              (1 / a 0) * birkhoffSum (T 0) f' (tH 0) x + ((tH 0 : ℝ) / a 0) * w_f by ring]
        exact (setIntegral_mono_on (((integrable_const _).sub (hbirk_int.const_mul _)).integrableOn)
          (integrable_const _).integrableOn (h𝒬_meas A hA) hpt_le).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, Real.negMulLog]; ring)
    have hbi := integral_biUnion_finset 𝒬.parts
      (f := fun x ↦ (n : ℝ) * s - ((2 * (tH 0 : ℝ)) / a 0) * w_f -
        (1 / a 0) * birkhoffSum (T 0) f' (tH 0) x)
      (fun A hA ↦ h𝒬_meas A hA) (fun _ h₁ _ h₂ hne ↦ 𝒬.disjoint h₁ h₂ hne)
      (fun _ _ ↦ ((integrable_const _).sub (hbirk_int.const_mul _)).integrableOn)
    rw [partitionEntropy_def, ← show (∑ A ∈ 𝒬.parts, ∫ x in A, ((n : ℝ) * s -
        ((2 * (tH 0 : ℝ)) / a 0) * w_f - (1 / a 0) * birkhoffSum (T 0) f' (tH 0) x) ∂ν) =
        (n : ℝ) * s - ((2 * (tH 0 : ℝ)) / a 0) * w_f -
          (1 / a 0) * (∫ x, birkhoffSum (T 0) f' (tH 0) x ∂ν) by
      rw [← hbi, (by simpa [Finset.sup_id_set_eq_sUnion] using 𝒬.sup_parts :
          (⋃ A ∈ 𝒬.parts, A) = Set.univ), Measure.restrict_univ,
        integral_sub (integrable_const ((n : ℝ) * s - ((2 * (tH 0 : ℝ)) / a 0) * w_f))
          (hbirk_int.const_mul (1 / a 0)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]]
    exact Finset.sum_le_sum hpart_bound
  have hbirk_ces :
      (∫ x, birkhoffSum (T 0) f' (tH 0) x ∂ν) = (tH 0 : ℝ) * ∫ x, f' x ∂(ces (tH 0)) := by
    have hK₀_pos : (0 : ℝ) < tH 0 := Nat.cast_pos.mpr ht0_ge1
    have hbirk_sum : ∀ m_k : ℕ, (∫ x, birkhoffSum (T 0) f' m_k x ∂ν) =
        ∑ k ∈ Finset.range m_k, ∫ x, f' ((T 0)^[k] x) ∂ν := by
      intro m_k; induction m_k with
      | zero => simp [birkhoffSum_zero]
      | succ k ih =>
        rw [birkhoffSum_succ]; simp only [Pi.add_apply, Function.comp_apply]
        have hint_k : Integrable (fun x ↦ f' ((T 0)^[k] x)) ν :=
          (f'.continuous.comp (hT₀_cont.iterate k)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace (fun x ↦ f' ((T 0)^[k] x)))
        rw [integral_add (hbirk_int_k k) hint_k, ih, Finset.sum_range_succ]
    dsimp only [ces]; rw [cesaroMeasure_integral hT₀_cont ν 0 (tH 0) f', zero_add,
      Nat.Ico_zero_eq_range, ← mul_assoc, mul_one_div_cancel hK₀_pos.ne', one_mul, hbirk_sum]
  let D_part (i : Fin (m + 1)) := (β i).toFinpartition.dynamicalRefinement (T 0) l
  have hD_meas (i : Fin (m + 1)) : ∀ C ∈ (D_part i).parts, MeasurableSet C :=
    fun _ ↦ (β i).toFinpartition.measurableSet_of_mem_dynamicalRefinement
      (β i).measurableSet_parts hT₀_cont.measurable l
  have hterm_i (i : Fin (m + 1)) :
      (l : ℝ) * (if i ∈ S_act then partitionEntropy ν (Q_part i) else 0) ≤
        ((tH i : ℝ) * partitionEntropy (ces (tH i)) (D_part i) -
          (pH i : ℝ) * partitionEntropy (ces (pH i)) (D_part i)) +
          2 * (l : ℝ) ^ 2 * Real.log (M : ℝ) + (tm : ℝ) * Real.log 2 := by
    by_cases hi_act : i ∈ S_act
    · simp only [hi_act, ↓reduceIte]
      have hlt_i : pH i < tH i := (Finset.mem_filter.mp hi_act).2
      have hai_pos : 0 < a i := (lt_or_eq_of_le (ha_nn i)).resolve_right fun heq0 ↦
        absurd (prevHorizon_eq_of_weight_zero heq0.symm n) hlt_i.ne
      have h2l_le : 2 * l ≤ tH i - pH i :=
        two_mul_le_weightedHorizon_sub_prevHorizon ha hai_pos (hn_ge i hai_pos)
      let len_i := tH i - pH i
      have hlen_pos : (0 : ℝ) < len_i := Nat.cast_pos.mpr (by omega)
      let ν_shift := ν.map ((T 0)^[pH i])
      have : IsProbabilityMeasure ν_shift := ⟨by
        rw [Measure.map_apply (hT₀_cont.iterate _).measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hmp_shift : MeasurePreserving ((T 0)^[pH i]) ν ν_shift :=
        ⟨(hT₀_cont.iterate _).measurable, rfl⟩
      have hpre_ent : partitionEntropy ν (Q_part i) =
          partitionEntropy ν_shift ((β i).toFinpartition.dynamicalRefinement (T 0) len_i) :=
        hmp_shift.partitionEntropy_preimage
          (fun _ ↦ (β i).toFinpartition.measurableSet_of_mem_dynamicalRefinement
            (β i).measurableSet_parts hT₀_cont.measurable _)
      have hcfh := partitionEntropy_dynamicalRefinement_div_le_cesaro hT₀_cont ν_shift
        (β i).measurableSet_parts ((β i).card_parts_le.trans (hd_le_M i)) hl h2l_le
      have hces_shift : cesaroMeasure (T 0) ν_shift 0 len_i =
          cesaroMeasure (T 0) ν (pH i) len_i := by
        rw [cesaroMeasure_def, cesaroMeasure_def]; congr 1
        have hmap_sum : ∀ s : Finset ℕ,
            (∑ k ∈ s, ν_shift.map ((T 0)^[k])) = ∑ k ∈ s, ν.map ((T 0)^[pH i + k]) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk, ih,
              Measure.map_map (hT₀_cont.iterate k).measurable (hT₀_cont.iterate _).measurable,
              ← Function.iterate_add, add_comm k _]
        rw [hmap_sum, zero_add, Nat.Ico_zero_eq_range]
        have hico := Finset.sum_Ico_add (fun k ↦ ν.map ((T 0)^[k])) 0 len_i (pH i)
        rw [zero_add, add_comm len_i (pH i), Nat.Ico_zero_eq_range] at hico
        simpa only [add_comm (pH i)] using hico
      change (1 / (len_i : ℝ)) * partitionEntropy ν_shift
          ((β i).toFinpartition.dynamicalRefinement (T 0) len_i) ≤
        (1 / (l : ℝ)) * partitionEntropy (cesaroMeasure (T 0) ν_shift 0 len_i) (D_part i) +
          (2 * (l : ℝ) / (len_i : ℝ)) * Real.log (M : ℝ) at hcfh
      rw [← hpre_ent, hces_shift] at hcfh
      have hmul_cfh : (l : ℝ) * partitionEntropy ν (Q_part i) ≤
          (len_i : ℝ) * partitionEntropy (cesaroMeasure (T 0) ν (pH i) len_i) (D_part i) +
          2 * (l : ℝ) ^ 2 * Real.log (M : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcfh hlen_pos.le) hl_pos.le
        linarith [show (l : ℝ) * ((len_i : ℝ) * ((1 / (len_i : ℝ)) *
            partitionEntropy ν (Q_part i))) = (l : ℝ) * partitionEntropy ν (Q_part i) by
              field_simp [hlen_pos.ne'],
          show (l : ℝ) * ((len_i : ℝ) * ((1 / (l : ℝ)) *
            partitionEntropy (cesaroMeasure (T 0) ν (pH i) len_i) (D_part i) +
            (2 * (l : ℝ) / (len_i : ℝ)) * Real.log (M : ℝ))) =
            (len_i : ℝ) * partitionEntropy (cesaroMeasure (T 0) ν (pH i) len_i) (D_part i) +
            2 * (l : ℝ) ^ 2 * Real.log (M : ℝ) by field_simp [hl_pos.ne', hlen_pos.ne']]
      have hmix_i : (len_i : ℝ) * partitionEntropy (cesaroMeasure (T 0) ν (pH i) len_i) (D_part i) ≤
          ((tH i : ℝ) * partitionEntropy (ces (tH i)) (D_part i) -
            (pH i : ℝ) * partitionEntropy (ces (pH i)) (D_part i)) +
          (tm : ℝ) * Real.log 2 := by
        by_cases hprev0 : pH i = 0
        · have hlen_eq : len_i = tH i := by simp [len_i, hprev0]
          rw [hprev0, hlen_eq, Nat.cast_zero, zero_mul, sub_zero]
          exact le_add_of_nonneg_right
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
        · have hfh2 := abs_partitionEntropy_cesaro_add_sub_le hT₀_cont ν (hD_meas i)
            (Nat.pos_of_ne_zero hprev0) (by omega : 1 ≤ len_i)
          have hti_pos : (0 : ℝ) < tH i := Nat.cast_pos.mpr (hti_ge1 i)
          have hmul2 := mul_le_mul_of_nonneg_right (abs_le.mp hfh2).1 hti_pos.le
          rw [Nat.add_sub_of_le hlt_i.le] at hmul2
          linarith [show (partitionEntropy (ces (tH i)) (D_part i) -
              ((pH i : ℝ) / (tH i : ℝ)) * partitionEntropy (ces (pH i)) (D_part i) -
              ((len_i : ℝ) / (tH i : ℝ)) *
                partitionEntropy (cesaroMeasure (T 0) ν (pH i) len_i) (D_part i)) * (tH i : ℝ) =
              (tH i : ℝ) * partitionEntropy (ces (tH i)) (D_part i) -
              (pH i : ℝ) * partitionEntropy (ces (pH i)) (D_part i) -
              (len_i : ℝ) * partitionEntropy (cesaroMeasure (T 0) ν (pH i) len_i) (D_part i) by
                field_simp [hti_pos.ne'],
            neg_le_neg (mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (hti_le_tm i) : (tH i : ℝ) ≤ (tm : ℝ))
              (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))]
      linarith
    · simp only [hi_act, ↓reduceIte, mul_zero]
      have heq_hor : pH i = tH i := le_antisymm
        (prevHorizon_le_weightedHorizon ha i n) (not_lt.mp (by simpa [S_act] using hi_act))
      rw [heq_hor, sub_self, zero_add]
      exact add_nonneg (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_i i
  have hlhs_eq : (∑ i : Fin (m + 1),
      (l : ℝ) * (if i ∈ S_act then partitionEntropy ν (Q_part i) else 0)) =
      (l : ℝ) * ∑ i ∈ S_act, partitionEntropy ν (Q_part i) := by
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hlhs_eq, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
  have hmul_H := mul_le_mul_of_nonneg_left
    (hH_𝒬.trans (partitionEntropy_finset_inf_le ν S_act Q_part fun i _ ↦ hQ_meas i)) hl_pos.le
  rw [hbirk_ces] at hmul_H
  linarith [show (l : ℝ) * ((n : ℝ) * s - ((2 * (tH 0 : ℝ)) / a 0) * w_f -
      (1 / a 0) * ((tH 0 : ℝ) * ∫ x, f' x ∂(ces (tH 0)))) = (n : ℝ) * (l : ℝ) * s -
      ((2 * (l : ℝ) * (tH 0 : ℝ)) / a 0) * w_f -
      (((tH 0 : ℝ) * (l : ℝ)) / a 0) * (∫ x, f' x ∂(ces (tH 0))) by ring]
private noncomputable def ceilCSeq {m : ℕ} (a : Fin (m + 1) → ℝ) (j : Fin (2 * m)) : ℝ :=
  if _hj : (j : ℕ) < m then weightPrefixSum a ⟨(j : ℕ), by omega⟩ else a 0
private noncomputable def ceilRSeq {m : ℕ} (a : Fin (m + 1) → ℝ) (j : Fin (2 * m)) : ℝ :=
  if _hj : (j : ℕ) < m then a 0 else weightPrefixSum a ⟨(j : ℕ) - m + 1, by omega⟩
private noncomputable def ceilEntSeq {m : ℕ} {X : Fin (m + 1) → Type*}
    [TopologicalSpace (X 0)] [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (a : Fin (m + 1) → ℝ) {d : Fin (m + 1) → ℕ}
    (U_idx : ∀ i, Fin (d i) → Set (X 0)) (ν : Measure (X 0)) (l : ℕ)
    (j : Fin (2 * m)) (k : ℕ) : ℝ :=
  if _hj : (j : ℕ) < m then
    weightPrefixSum a ⟨(j : ℕ), by omega⟩ *
      clopenDynEntropyInf T₀ l (cesaroMeasure T₀ ν 0 (max 1 k)) (U_idx ⟨(j : ℕ) + 1, by omega⟩)
  else
    weightPrefixSum a ⟨(j : ℕ) - m + 1, by omega⟩ *
      clopenDynEntropyInf T₀ l (cesaroMeasure T₀ ν 0 (max 1 k)) (U_idx ⟨(j : ℕ) - m + 1, by omega⟩)
private lemma zeroDim_frostman_scale_lower {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (f' : C(X 0, ℝ))
    {d : Fin (m + 1) → ℕ} (U_idx : ∀ i, Fin (d i) → Set (X 0))
    (hU_sub : ∀ i r, ∃ E ∈ tailCoverJoin τ 𝒰 i, U_idx i r ⊆ E)
    (hβ_ne : ∀ i, Nonempty (ClopenCoverPart (U_idx i)))
    {M : ℕ} (hM1 : 1 ≤ M) (hd_le_M : ∀ i, d i ≤ M)
    {s : ℝ} {l n : ℕ} (hl : 1 ≤ l) (hn1 : 1 ≤ n)
    (hn_ge : ∀ i : Fin (m + 1), 0 < a i → (2 * (l : ℝ) + 1) / a i ≤ (n : ℝ))
    (ν : Measure (X 0)) [IsProbabilityMeasure ν]
    (hν_le_cost : ∀ E ∈ weightedCoverJoin (T 0) τ a 𝒰 n,
      ν E ≤ weightedTermCost (T 0) (a 0) s f' n E) :
    (l : ℝ) * (s - 2 * coverOscillation (tailCoverJoin τ 𝒰 0) f') -
        ((m + 1 : ℕ) : ℝ) * (∑ i : Fin (m + 1), a i) * Real.log 2 +
        (∑ j : Fin (2 * m),
          (ceilEntSeq (T 0) a U_idx ν l j ⌈ceilCSeq a j * (n : ℝ)⌉₊ -
            ceilEntSeq (T 0) a U_idx ν l j ⌈ceilRSeq a j * (n : ℝ)⌉₊)) -
        ((2 * (l : ℝ) * coverOscillation (tailCoverJoin τ 𝒰 0) f' + (l : ℝ) * ‖f'‖) / a 0 +
          2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ) +
          ((m + 1 : ℕ) : ℝ) * Real.log 2 +
          (3 * (m : ℝ) + 1) * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) ≤
      ∑ i : Fin (m + 1), a i *
        clopenDynEntropyInf (T 0) l (cesaroMeasure (T 0) ν 0 (weightedHorizon a 0 n)) (U_idx i) +
        (l : ℝ) * ∫ x, f' x ∂(cesaroMeasure (T 0) ν 0 (weightedHorizon a 0 n)) := by
  classical
  have hT₀_cont : Continuous (T 0) := hτ.continuous_map 0
  have ha0_pos : 0 < a 0 := (isValidWeights_iff.mp ha).1
  have ha_nn : ∀ i : Fin (m + 1), 0 ≤ a i := (isValidWeights_iff.mp ha).2
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let w_f : ℝ := coverOscillation (tailCoverJoin τ 𝒰 0) f'
  have hwf_nn : 0 ≤ w_f := coverOscillation_nonneg _ _
  let A_sum : ℝ := ∑ i : Fin (m + 1), a i
  have hAsum_pos : 0 < A_sum :=
    lt_of_lt_of_le ha0_pos (Finset.single_le_sum (fun i _ ↦ ha_nn i) (Finset.mem_univ 0))
  let tH (i : Fin (m + 1)) : ℕ := weightedHorizon a i n
  let pH (i : Fin (m + 1)) : ℕ := prevHorizon a i n
  let tm : ℕ := weightedHorizon a ⟨m, Nat.lt_succ_self m⟩ n
  have htm_eq_Asum : weightPrefixSum a ⟨m, Nat.lt_succ_self m⟩ = A_sum := by
    rw [weightPrefixSum_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]; omega
  let ces (k : ℕ) : Measure (X 0) := cesaroMeasure (T 0) ν 0 k
  let H_inf (k : ℕ) (i : Fin (m + 1)) : ℝ := clopenDynEntropyInf (T 0) l (ces k) (U_idx i)
  have ht0_ge1 : 1 ≤ tH 0 := one_le_weightedHorizon ha 0 hn1
  have hti_ge1 (i : Fin (m + 1)) : 1 ≤ tH i := one_le_weightedHorizon ha i hn1
  have : IsProbabilityMeasure (ces (tH 0)) :=
    isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 ht0_ge1
  have hti_le_tm (i : Fin (m + 1)) : tH i ≤ tm := weightedHorizon_le_last ha i n
  have h_theta :
      (n : ℝ) * (l : ℝ) * s - ((2 * (l : ℝ) * (tH 0 : ℝ)) / a 0) * w_f -
        (((tH 0 : ℝ) * (l : ℝ)) / a 0) * (∫ x, f' x ∂(ces (tH 0))) -
        2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ) -
        ((m + 1 : ℕ) : ℝ) * (tm : ℝ) * Real.log 2 ≤
      ∑ i : Fin (m + 1), ((tH i : ℝ) * H_inf (tH i) i - (pH i : ℝ) * H_inf (pH i) i) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := ε / (((m + 1 : ℕ) : ℝ) * ((tm : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hex_β (i : Fin (m + 1)) : ∃ β : ClopenCoverPart (U_idx i),
        partitionEntropy (ces (tH i)) (β.toFinpartition.dynamicalRefinement (T 0) l) ≤
        H_inf (tH i) i + δ := by
      obtain ⟨β₀⟩ := hβ_ne i
      have hne_s : ({v : ℝ | ∃ β : ClopenCoverPart (U_idx i),
          v = partitionEntropy (ces (tH i))
            (β.toFinpartition.dynamicalRefinement (T 0) l)}).Nonempty :=
        ⟨partitionEntropy (ces (tH i)) (β₀.toFinpartition.dynamicalRefinement (T 0) l), β₀, rfl⟩
      obtain ⟨_, ⟨β, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne_s
        (lt_add_of_pos_right (H_inf (tH i) i) hδ_pos)
      exact ⟨β, hv.le⟩
    choose β hβ_approx using hex_β
    refine (zeroDim_frostman_beta_bound T τ hτ ha 𝒰 f' U_idx hU_sub hd_le_M hl hn1 hn_ge ν
      hν_le_cost β).trans ?_
    have hterm_approx (i : Fin (m + 1)) :
        (tH i : ℝ) * partitionEntropy (ces (tH i))
            ((β i).toFinpartition.dynamicalRefinement (T 0) l) -
          (pH i : ℝ) * partitionEntropy (ces (pH i))
            ((β i).toFinpartition.dynamicalRefinement (T 0) l) ≤
        (tH i : ℝ) * H_inf (tH i) i - (pH i : ℝ) * H_inf (pH i) i + ((tm : ℝ) + 1) * δ := by
      have : IsProbabilityMeasure (ces (tH i)) :=
        isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 (hti_ge1 i)
      have hp_term : (pH i : ℝ) * H_inf (pH i) i ≤ (pH i : ℝ) *
          partitionEntropy (ces (pH i)) ((β i).toFinpartition.dynamicalRefinement (T 0) l) := by
        by_cases hp0 : pH i = 0
        · simp [hp0]
        · have : IsProbabilityMeasure (ces (pH i)) :=
            isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 (Nat.pos_of_ne_zero hp0)
          exact mul_le_mul_of_nonneg_left (csInf_le
            (clopenDynEntropyInf_bddBelow (T 0) l (ces (pH i)) (U_idx i)) ⟨β i, rfl⟩)
            (Nat.cast_nonneg _)
      linarith [sub_le_sub (mul_le_mul_of_nonneg_left (hβ_approx i) (Nat.cast_nonneg (tH i)))
          hp_term,
        mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hti_le_tm i) : (tH i : ℝ) ≤ tm).trans
          (le_add_of_nonneg_right zero_le_one)) hδ_pos.le]
    have hsum_approx := (Finset.sum_le_sum fun i _ ↦ hterm_approx i).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul])
    linarith [show ((m + 1 : ℕ) : ℝ) * (((tm : ℝ) + 1) * δ) = ε by dsimp only [δ]; field_simp]
  let γ_n : ℝ := ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
    ((tH i : ℝ) * (H_inf (tH i) i - H_inf (tH 0) i) -
      (pH i : ℝ) * (H_inf (pH i) i - H_inf (tH 0) i))
  have hdecomp :
      (∑ i : Fin (m + 1), ((tH i : ℝ) * H_inf (tH i) i - (pH i : ℝ) * H_inf (pH i) i)) =
      γ_n + ∑ i : Fin (m + 1), ((tH i : ℝ) - (pH i : ℝ)) * H_inf (tH 0) i := by
    dsimp only [γ_n]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
      add_left_comm, ← Finset.sum_add_distrib]
    congr 1
    · change (tH 0 : ℝ) * _ - (prevHorizon a 0 n : ℝ) * _ =
        ((tH 0 : ℝ) - (prevHorizon a 0 n : ℝ)) * _
      rw [prevHorizon_zero a n]; ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiv := div_le_div_of_nonneg_right (h_theta.trans_eq hdecomp) hn_pos.le
  have hW_le_gamma :
      (∑ j : Fin (2 * m),
        (ceilEntSeq (T 0) a U_idx ν l j ⌈ceilCSeq a j * (n : ℝ)⌉₊ -
          ceilEntSeq (T 0) a U_idx ν l j ⌈ceilRSeq a j * (n : ℝ)⌉₊)) ≤
      (-γ_n) / (n : ℝ) + (2 * (m : ℝ) * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * m)))
      (fun j : Fin (2 * m) ↦ (j : ℕ) < m)
      (fun j : Fin (2 * m) ↦ ceilEntSeq (T 0) a U_idx ν l j ⌈ceilCSeq a j * (n : ℝ)⌉₊ -
        ceilEntSeq (T 0) a U_idx ν l j ⌈ceilRSeq a j * (n : ℝ)⌉₊)).symm
    have hsum1 :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ (j : ℕ) < m),
          (ceilEntSeq (T 0) a U_idx ν l j ⌈ceilCSeq a j * (n : ℝ)⌉₊ -
            ceilEntSeq (T 0) a U_idx ν l j ⌈ceilRSeq a j * (n : ℝ)⌉₊)) =
        ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
          weightPrefixSum a ⟨(i : ℕ) - 1, by omega⟩ * (H_inf (pH i) i - H_inf (tH 0) i) := by
      refine Finset.sum_bij (fun (j : Fin (2 * m)) (hj : j ∈ Finset.univ.filter _) ↦
          (⟨(j : ℕ) + 1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (m + 1)))
        (fun _ _ ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (by
          simp only [Fin.ext_iff] at heq; exact Nat.add_right_cancel heq))
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        exact ⟨⟨(i : ℕ) - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
      · have hjm : (j : ℕ) < m := (Finset.mem_filter.mp hj).2
        have hp_eq : pH ⟨(j : ℕ) + 1, by omega⟩ =
            ⌈weightPrefixSum a ⟨(j : ℕ), by omega⟩ * (n : ℝ)⌉₊ := by
          simp [pH, prevHorizon, weightedHorizon_def]
        have hp_ge1 : 1 ≤ pH ⟨(j : ℕ) + 1, by omega⟩ := by
          rw [hp_eq]; exact Nat.ceil_pos.mpr (mul_pos (ha.weightPrefixSum_pos _) hn_pos)
        have ht0_1 : 1 ≤ weightedHorizon a 0 n := ht0_ge1
        dsimp only [tH, H_inf, ces, ceilEntSeq, ceilCSeq, ceilRSeq]
        simp only [hjm, ↓reduceDIte]
        rw [← hp_eq, ← weightedHorizon_zero_left a n, max_eq_right hp_ge1,
          max_eq_right ht0_1, ← mul_sub]
        simp only [Nat.add_sub_cancel]
    have hsum2 :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m),
          (ceilEntSeq (T 0) a U_idx ν l j ⌈ceilCSeq a j * (n : ℝ)⌉₊ -
            ceilEntSeq (T 0) a U_idx ν l j ⌈ceilRSeq a j * (n : ℝ)⌉₊)) =
        ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
          weightPrefixSum a i * (H_inf (tH 0) i - H_inf (tH i) i) := by
      refine Finset.sum_bij (fun (j : Fin (2 * m)) (hj : j ∈ Finset.univ.filter _) ↦
          (⟨(j : ℕ) - m + 1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (m + 1)))
        (fun _ _ ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
          simp only [Fin.ext_iff] at heq; ext; omega)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        exact ⟨⟨m + (i : ℕ) - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
      · have hjm : ¬(j : ℕ) < m := (Finset.mem_filter.mp hj).2
        have ht0_1 : 1 ≤ weightedHorizon a 0 n := ht0_ge1
        have hti_1 : 1 ≤ weightedHorizon a ⟨(j : ℕ) - m + 1, by omega⟩ n := hti_ge1 _
        dsimp only [tH, H_inf, ces, ceilEntSeq, ceilCSeq, ceilRSeq]
        simp only [hjm, ↓reduceDIte]
        rw [← weightedHorizon_def a ⟨(j : ℕ) - m + 1, by omega⟩ n,
          ← weightedHorizon_zero_left a n, max_eq_right ht0_1, max_eq_right hti_1, ← mul_sub]
    rw [hsplit, hsum1, hsum2, ← Finset.sum_add_distrib,
      show (-γ_n) / (n : ℝ) = ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (((pH i : ℝ) / (n : ℝ)) * (H_inf (pH i) i - H_inf (tH 0) i) +
          ((tH i : ℝ) / (n : ℝ)) * (H_inf (tH 0) i - H_inf (tH i) i)) by
        dsimp only [γ_n]; rw [← Finset.sum_neg_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          ring]
    have hterm_g (i : Fin (m + 1)) (hi : i ∈ Finset.univ.erase (0 : Fin (m + 1))) :
        weightPrefixSum a ⟨(i : ℕ) - 1, by omega⟩ * (H_inf (pH i) i - H_inf (tH 0) i) +
          weightPrefixSum a i * (H_inf (tH 0) i - H_inf (tH i) i) ≤
        ((pH i : ℝ) / (n : ℝ)) * (H_inf (pH i) i - H_inf (tH 0) i) +
          ((tH i : ℝ) / (n : ℝ)) * (H_inf (tH 0) i - H_inf (tH i) i) +
          (2 * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) := by
      have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      let i' : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hp_eq : pH i = ⌈weightPrefixSum a i' * (n : ℝ)⌉₊ := by
        dsimp only [pH, prevHorizon]; rw [dite_eq_right (fun h ↦ hi0 h), weightedHorizon_def]
      have : IsProbabilityMeasure (ces (pH i)) := isProbabilityMeasure_cesaroMeasure
        hT₀_cont.measurable ν 0 (by
          rw [hp_eq]
          exact Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr (mul_pos (ha.weightPrefixSum_pos i') hn_pos)))
      have : IsProbabilityMeasure (ces (tH i)) :=
        isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 (hti_ge1 i)
      have hceil_div (j : Fin (m + 1)) (k_hor : ℕ)
          (hk_eq : k_hor = ⌈weightPrefixSum a j * (n : ℝ)⌉₊) :
          0 ≤ (k_hor : ℝ) / (n : ℝ) - weightPrefixSum a j ∧
            (k_hor : ℝ) / (n : ℝ) - weightPrefixSum a j ≤ 1 / (n : ℝ) := by
        rw [hk_eq]
        exact ⟨by
          rw [sub_nonneg, le_div_iff₀ hn_pos]; exact Nat.le_ceil _, by
          rw [sub_le_iff_le_add, div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
          linarith [Nat.ceil_lt_add_one (mul_nonneg (ha.weightPrefixSum_pos j).le hn_pos.le)]⟩
      have hp_div := hceil_div i' (pH i) hp_eq
      have ht_div := hceil_div i (tH i) (weightedHorizon_def a i n)
      have hent_diff {k₁ k₂ : ℕ} [IsProbabilityMeasure (ces k₁)] [IsProbabilityMeasure (ces k₂)] :
          |H_inf k₁ i - H_inf k₂ i| ≤ (l : ℝ) * Real.log (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith [
          clopenDynEntropyInf_nonneg (T 0) l (ces k₁) (hβ_ne i),
          clopenDynEntropyInf_le_log hT₀_cont l (ces k₁) (hβ_ne i) (hd_le_M i) hM1,
          clopenDynEntropyInf_nonneg (T 0) l (ces k₂) (hβ_ne i),
          clopenDynEntropyInf_le_log hT₀_cont l (ces k₂) (hβ_ne i) (hd_le_M i) hM1]
      have hterm1 : (((pH i : ℝ) / (n : ℝ) - weightPrefixSum a ⟨(i : ℕ) - 1, by omega⟩) *
          (H_inf (tH 0) i - H_inf (pH i) i)) ≤
          (1 / (n : ℝ)) * ((l : ℝ) * Real.log (M : ℝ)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg hp_div.1]
        exact mul_le_mul hp_div.2 hent_diff (abs_nonneg _) (by positivity)
      have hterm2 : (((tH i : ℝ) / (n : ℝ) - weightPrefixSum a i) *
          (H_inf (tH i) i - H_inf (tH 0) i)) ≤
          (1 / (n : ℝ)) * ((l : ℝ) * Real.log (M : ℝ)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg ht_div.1]
        exact mul_le_mul ht_div.2 hent_diff (abs_nonneg _) (by positivity)
      linarith [show (1 / (n : ℝ)) * ((l : ℝ) * Real.log (M : ℝ)) +
        (1 / (n : ℝ)) * ((l : ℝ) * Real.log (M : ℝ)) =
        (2 * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) by ring]
    have hcard_er : ((Finset.univ.erase (0 : Fin (m + 1))).card : ℝ) = m := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (m + 1)))]
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
            ((((pH i : ℝ) / (n : ℝ)) * (H_inf (pH i) i - H_inf (tH 0) i) +
              ((tH i : ℝ) / (n : ℝ)) * (H_inf (tH 0) i - H_inf (tH i) i)) +
              (2 * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ)) :=
        Finset.sum_le_sum hterm_g
      _ = (∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
            (((pH i : ℝ) / (n : ℝ)) * (H_inf (pH i) i - H_inf (tH 0) i) +
              ((tH i : ℝ) / (n : ℝ)) * (H_inf (tH 0) i - H_inf (tH i) i))) +
            (2 * (m : ℝ) * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_er]; ring
  have hB_le : (∑ i : Fin (m + 1), ((tH i : ℝ) - (pH i : ℝ)) * H_inf (tH 0) i) / (n : ℝ) ≤
      (∑ i : Fin (m + 1), a i * H_inf (tH 0) i) +
        ((m + 1 : ℕ) : ℝ) * (l : ℝ) * Real.log (M : ℝ) / (n : ℝ) := by
    rw [Finset.sum_div]
    have hterm_b (i : Fin (m + 1)) :
        (((tH i : ℝ) - (pH i : ℝ)) * H_inf (tH 0) i) / (n : ℝ) ≤
          a i * H_inf (tH 0) i + (l : ℝ) * Real.log (M : ℝ) / (n : ℝ) := by
      have hhi : (tH i : ℝ) < weightPrefixSum a i * (n : ℝ) + 1 := by
        dsimp only [tH]; rw [weightedHorizon_def]
        exact Nat.ceil_lt_add_one (mul_nonneg (ha.weightPrefixSum_pos i).le hn_pos.le)
      have hlo : (weightPrefixSum a i - a i) * (n : ℝ) ≤ (pH i : ℝ) := by
        dsimp only [pH, prevHorizon]; split_ifs with hi0
        · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq; simp
        · let i' : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
          have hce : weightPrefixSum a i' * (n : ℝ) ≤ (weightedHorizon a i' n : ℝ) := by
            rw [weightedHorizon_def]; exact Nat.le_ceil _
          rw [weightPrefixSum_eq_prev_add a hi0] at *; linarith
      have hfrac : ((tH i : ℝ) - (pH i : ℝ)) / (n : ℝ) ≤ a i + 1 / (n : ℝ) := by
        rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']; linarith
      linarith [mul_le_mul_of_nonneg_right hfrac
          (clopenDynEntropyInf_nonneg (T 0) l (ces (tH 0)) (hβ_ne i)),
        mul_le_mul_of_nonneg_left
          (clopenDynEntropyInf_le_log hT₀_cont l (ces (tH 0)) (hβ_ne i) (hd_le_M i) hM1)
          (one_div_nonneg.mpr hn_pos.le),
        show (((tH i : ℝ) - (pH i : ℝ)) * H_inf (tH 0) i) / (n : ℝ) =
          (((tH i : ℝ) - (pH i : ℝ)) / (n : ℝ)) * H_inf (tH 0) i by ring,
        show (1 / (n : ℝ)) * ((l : ℝ) * Real.log (M : ℝ)) =
          (l : ℝ) * Real.log (M : ℝ) / (n : ℝ) by ring]
    exact (Finset.sum_le_sum fun _ _ ↦ hterm_b _).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring)
  have ha0n_pos : 0 < a 0 * (n : ℝ) := mul_pos ha0_pos hn_pos
  have h_err_bd :
      ((2 * (l : ℝ) * (tH 0 : ℝ)) / (a 0 * (n : ℝ)) - 2 * (l : ℝ)) * w_f +
        (((tH 0 : ℝ) * (l : ℝ)) / (a 0 * (n : ℝ)) - (l : ℝ)) * (∫ x, f' x ∂(ces (tH 0))) +
        (2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ)) / (n : ℝ) +
        ((m + 1 : ℕ) : ℝ) * ((tm : ℝ) / (n : ℝ) - A_sum) * Real.log 2 +
        (2 * (m : ℝ) * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) +
        ((m + 1 : ℕ) : ℝ) * (l : ℝ) * Real.log (M : ℝ) / (n : ℝ) ≤
      ((2 * (l : ℝ) * w_f + (l : ℝ) * ‖f'‖) / a 0 +
        2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ) +
        ((m + 1 : ℕ) : ℝ) * Real.log 2 +
        (3 * (m : ℝ) + 1) * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) := by
    have ht0_lo : a 0 * (n : ℝ) ≤ (tH 0 : ℝ) := by
      dsimp only [tH]; rw [weightedHorizon_zero_left]; exact Nat.le_ceil _
    have ht0_hi : (tH 0 : ℝ) < a 0 * (n : ℝ) + 1 := by
      dsimp only [tH]; rw [weightedHorizon_zero_left]
      exact Nat.ceil_lt_add_one (mul_nonneg ha0_pos.le hn_pos.le)
    have htm_hi : (tm : ℝ) < A_sum * (n : ℝ) + 1 := by
      dsimp only [tm]; rw [weightedHorizon_def, htm_eq_Asum]
      exact Nat.ceil_lt_add_one (mul_nonneg hAsum_pos.le hn_pos.le)
    have hf'_int_bd : |∫ x, f' x ∂(ces (tH 0))| ≤ ‖f'‖ :=
      (abs_integral_le_integral_abs).trans ((integral_mono
        (f'.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const _) fun x ↦ f'.norm_coe_le_norm x).trans_eq (by simp [probReal_univ]))
    have h1 : ((2 * (l : ℝ) * (tH 0 : ℝ)) / (a 0 * (n : ℝ)) - 2 * (l : ℝ)) * w_f ≤
        (2 * (l : ℝ) * w_f / a 0) / (n : ℝ) := by
      have hcoef1_le : (2 * (l : ℝ) * (tH 0 : ℝ)) / (a 0 * (n : ℝ)) - 2 * (l : ℝ) ≤
          (2 * (l : ℝ)) / (a 0 * (n : ℝ)) := by
        rw [sub_le_iff_le_add, div_le_iff₀ ha0n_pos, add_mul]
        linarith [div_mul_cancel₀ (2 * (l : ℝ)) ha0n_pos.ne',
          mul_le_mul_of_nonneg_left ht0_hi.le (mul_nonneg zero_le_two hl_pos.le)]
      exact (mul_le_mul_of_nonneg_right hcoef1_le hwf_nn).trans_eq
        (by field_simp [ha0_pos.ne', hn_pos.ne'])
    have h2 : (((tH 0 : ℝ) * (l : ℝ)) / (a 0 * (n : ℝ)) - (l : ℝ)) *
        (∫ x, f' x ∂(ces (tH 0))) ≤ ((l : ℝ) * ‖f'‖ / a 0) / (n : ℝ) := by
      have hcoef_nn : 0 ≤ ((tH 0 : ℝ) * (l : ℝ)) / (a 0 * (n : ℝ)) - (l : ℝ) := by
        rw [sub_nonneg, le_div_iff₀ ha0n_pos]
        exact (mul_le_mul_of_nonneg_right ht0_lo hl_pos.le).trans_eq' (by ring)
      have hcoef_le : ((tH 0 : ℝ) * (l : ℝ)) / (a 0 * (n : ℝ)) - (l : ℝ) ≤
          (l : ℝ) / (a 0 * (n : ℝ)) := by
        rw [sub_le_iff_le_add, div_le_iff₀ ha0n_pos, add_mul]
        linarith [div_mul_cancel₀ (l : ℝ) ha0n_pos.ne',
          mul_le_mul_of_nonneg_right ht0_hi.le hl_pos.le]
      exact ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf'_int_bd) hcoef_nn).trans
        (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _))).trans_eq
        (by field_simp [ha0_pos.ne', hn_pos.ne'])
    have h4 : ((m + 1 : ℕ) : ℝ) * ((tm : ℝ) / (n : ℝ) - A_sum) * Real.log 2 ≤
        (((m + 1 : ℕ) : ℝ) * Real.log 2) / (n : ℝ) := by
      have htm_sub : (tm : ℝ) / (n : ℝ) - A_sum ≤ 1 / (n : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hn_pos, add_mul]
        linarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htm_sub (Nat.cast_nonneg (α := ℝ) (m + 1)))
        (Real.log_nonneg (by norm_num))).trans_eq (by ring)
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) le_rfl) h4)
      le_rfl) le_rfl).trans_eq ?_; push_cast; ring
  have hstep1 :
      ((n : ℝ) * (l : ℝ) * s - ((2 * (l : ℝ) * (tH 0 : ℝ)) / a 0) * w_f -
        (((tH 0 : ℝ) * (l : ℝ)) / a 0) * (∫ x, f' x ∂(ces (tH 0))) -
        2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ) -
        ((m + 1 : ℕ) : ℝ) * (tm : ℝ) * Real.log 2) / (n : ℝ) +
      (∑ j : Fin (2 * m),
        (ceilEntSeq (T 0) a U_idx ν l j ⌈ceilCSeq a j * (n : ℝ)⌉₊ -
          ceilEntSeq (T 0) a U_idx ν l j ⌈ceilRSeq a j * (n : ℝ)⌉₊)) ≤
      (∑ i : Fin (m + 1), a i * H_inf (tH 0) i) +
        ((m + 1 : ℕ) : ℝ) * (l : ℝ) * Real.log (M : ℝ) / (n : ℝ) +
        (2 * (m : ℝ) * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) := by
    calc
      _ ≤ (γ_n + ∑ i : Fin (m + 1), ((tH i : ℝ) - (pH i : ℝ)) * H_inf (tH 0) i) / (n : ℝ) +
            ((-γ_n) / (n : ℝ) + (2 * (m : ℝ) * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ)) :=
        add_le_add hdiv hW_le_gamma
      _ = (∑ i : Fin (m + 1), ((tH i : ℝ) - (pH i : ℝ)) * H_inf (tH 0) i) / (n : ℝ) +
            (2 * (m : ℝ) * (l : ℝ) * Real.log (M : ℝ)) / (n : ℝ) := by ring
      _ ≤ _ := add_le_add hB_le le_rfl
  have h_alg :
      (l : ℝ) * (s - 2 * w_f) - ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2 =
      ((n : ℝ) * (l : ℝ) * s - ((2 * (l : ℝ) * (tH 0 : ℝ)) / a 0) * w_f -
        (((tH 0 : ℝ) * (l : ℝ)) / a 0) * (∫ x, f' x ∂(ces (tH 0))) -
        2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ) -
        ((m + 1 : ℕ) : ℝ) * (tm : ℝ) * Real.log 2) / (n : ℝ) +
      (l : ℝ) * (∫ x, f' x ∂(ces (tH 0))) +
      ((2 * (l : ℝ) * (tH 0 : ℝ)) / (a 0 * (n : ℝ)) - 2 * (l : ℝ)) * w_f +
      (((tH 0 : ℝ) * (l : ℝ)) / (a 0 * (n : ℝ)) - (l : ℝ)) * (∫ x, f' x ∂(ces (tH 0))) +
      (2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ)) / (n : ℝ) +
      ((m + 1 : ℕ) : ℝ) * ((tm : ℝ) / (n : ℝ) - A_sum) * Real.log 2 := by
    field_simp [ha0_pos.ne', hn_pos.ne']; ring
  dsimp only [tH, w_f, A_sum, ces, H_inf] at hstep1 h_err_bd h_alg
  linarith [hstep1, h_err_bd, h_alg]
/-- Single-scale Frostman-to-invariant-measure step in Theorem 4.9 Case 1. -/
lemma zeroDim_frostman_step_bound {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MetrizableSpace (X 0)] [MeasurableSpace (X 0)] [BorelSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (f' : C(X 0, ℝ))
    {d : Fin (m + 1) → ℕ} (U_idx : ∀ i, Fin (d i) → Set (X 0))
    (hU_sub : ∀ i r, ∃ E ∈ tailCoverJoin τ 𝒰 i, U_idx i r ⊆ E)
    (hβ_ne : ∀ i, Nonempty (ClopenCoverPart (U_idx i)))
    {M : ℕ} (hM1 : 1 ≤ M) (hd_le_M : ∀ i, d i ≤ M)
    {h s : ℝ} {l N : ℕ} (hl : 1 ≤ l) (hN1 : 1 ≤ N)
    (hs_ge : h - 1 / (2 * (l : ℝ)) ≤ s)
    (ν : Measure (X 0)) [IsProbabilityMeasure ν]
    (hν_frost : ∀ n ≥ N, ∀ E ∈ weightedCoverJoin (T 0) τ a 𝒰 n,
      ν E ≤ (avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s N f')⁻¹ *
        weightedTermCost (T 0) (a 0) s f' n E)
    (hN_gt1 : 1 < avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s N f') :
    ∃ μ : ProbabilityMeasure (X 0),
      MeasurePreserving (T 0) (μ : Measure (X 0)) (μ : Measure (X 0)) ∧
      ∀ β : ∀ i : Fin (m + 1), ClopenCoverPart (U_idx i),
        (l : ℝ) * (h - 2 * coverOscillation (tailCoverJoin τ 𝒰 0) f' -
            ∫ x, f' x ∂(μ : Measure (X 0))) - 1 -
            ((m + 1 : ℕ) : ℝ) * (∑ i : Fin (m + 1), a i) * Real.log 2 ≤
          ∑ i : Fin (m + 1), a i *
            partitionEntropy (μ : Measure (X 0))
              ((β i).toFinpartition.dynamicalRefinement (T 0) l) := by
  classical
  have hT₀_cont : Continuous (T 0) := hτ.continuous_map 0
  have ha0_pos : 0 < a 0 := (isValidWeights_iff.mp ha).1
  have ha_nn : ∀ i : Fin (m + 1), 0 ≤ a i := (isValidWeights_iff.mp ha).2
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let w_f : ℝ := coverOscillation (tailCoverJoin τ 𝒰 0) f'
  let A_sum : ℝ := ∑ i : Fin (m + 1), a i
  have hAsum_pos : 0 < A_sum :=
    lt_of_lt_of_le ha0_pos (Finset.single_le_sum (fun i _ ↦ ha_nn i) (Finset.mem_univ 0))
  have hpref_le_Asum (i : Fin (m + 1)) : weightPrefixSum a i ≤ A_sum :=
    (weightPrefixSum_def a i).symm ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ ha_nn j
  let tH (i : Fin (m + 1)) (n : ℕ) : ℕ := weightedHorizon a i n
  let ces (k : ℕ) : Measure (X 0) := cesaroMeasure (T 0) ν 0 k
  have hν_le_cost (n : ℕ) (hn : N ≤ n) {E : Set (X 0)}
      (hE : E ∈ weightedCoverJoin (T 0) τ a 𝒰 n) : ν E ≤ weightedTermCost (T 0) (a 0) s f' n E :=
    (hν_frost n hn E hE).trans (by
      simpa using mul_le_mul_left (ENNReal.inv_le_one.mpr hN_gt1.le)
        (weightedTermCost (T 0) (a 0) s f' n E))
  let u_ceil := ceilEntSeq (T 0) a U_idx ν l
  have hu_nonneg (j : Fin (2 * m)) (k : ℕ) : 0 ≤ u_ceil j k := by
    have : IsProbabilityMeasure (cesaroMeasure (T 0) ν 0 (max 1 k)) :=
      isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 (le_max_left 1 k)
    dsimp only [u_ceil, ceilEntSeq]; split_ifs
    · exact mul_nonneg (ha.weightPrefixSum_pos _).le
        (clopenDynEntropyInf_nonneg (T 0) l (cesaroMeasure (T 0) ν 0 (max 1 k)) (hβ_ne _))
    · exact mul_nonneg (ha.weightPrefixSum_pos _).le
        (clopenDynEntropyInf_nonneg (T 0) l (cesaroMeasure (T 0) ν 0 (max 1 k)) (hβ_ne _))
  have hu_le (j : Fin (2 * m)) (k : ℕ) : u_ceil j k ≤ A_sum * ((l : ℝ) * Real.log (M : ℝ)) := by
    have : IsProbabilityMeasure (cesaroMeasure (T 0) ν 0 (max 1 k)) :=
      isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 (le_max_left 1 k)
    dsimp only [u_ceil, ceilEntSeq]; split_ifs
    · exact mul_le_mul (hpref_le_Asum _)
        (clopenDynEntropyInf_le_log hT₀_cont l (cesaroMeasure (T 0) ν 0 (max 1 k))
          (hβ_ne _) (hd_le_M _) hM1)
        (clopenDynEntropyInf_nonneg (T 0) l (cesaroMeasure (T 0) ν 0 (max 1 k)) (hβ_ne _))
        hAsum_pos.le
    · exact mul_le_mul (hpref_le_Asum _)
        (clopenDynEntropyInf_le_log hT₀_cont l (cesaroMeasure (T 0) ν 0 (max 1 k))
          (hβ_ne _) (hd_le_M _) hM1)
        (clopenDynEntropyInf_nonneg (T 0) l (cesaroMeasure (T 0) ν 0 (max 1 k)) (hβ_ne _))
        hAsum_pos.le
  let W_seq (n : ℕ) : ℝ := ∑ j : Fin (2 * m), (u_ceil j ⌈ceilCSeq a j * (n : ℝ)⌉₊ -
    u_ceil j ⌈ceilRSeq a j * (n : ℝ)⌉₊)
  have hW_limsup : 0 ≤ limsup W_seq atTop := by
    refine limsup_sum_natCeil_sub_nonneg u_ceil
      (fun j ↦ ⟨A_sum * ((l : ℝ) * Real.log (M : ℝ)), fun k ↦
        (abs_of_nonneg (hu_nonneg j k)).trans_le (hu_le j k)⟩)
      (fun j ↦ ?_) (ceilCSeq a) (ceilRSeq a)
      (fun _ ↦ by
        dsimp only [ceilCSeq]; split_ifs <;> [exact ha.weightPrefixSum_pos _; exact ha0_pos])
      (fun _ ↦ by
        dsimp only [ceilRSeq]; split_ifs <;> [exact ha0_pos; exact ha.weightPrefixSum_pos _])
    let C_log : ℝ := 3 * ((M ^ l : ℕ) : ℝ) ^ 2
    have hC_ge1 : 1 ≤ C_log := by
      have : (1 : ℝ) ≤ ((M ^ l : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow l M hM1
      dsimp only [C_log]; nlinarith
    refine squeeze_zero
      (g := fun k : ℕ ↦ A_sum * ((1 / ((k + 1 : ℕ) : ℝ)) * Real.log (C_log * ((k + 1 : ℕ) : ℝ))))
      (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (by
        simpa using tendsto_const_nhds.mul (tendsto_one_div_add_one_mul_log hC_ge1))
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [u_ceil, ceilEntSeq, zero_add, max_self, max_eq_left (Nat.zero_le 1), sub_self,
        abs_zero, Nat.cast_one, div_one, mul_one, one_mul]
      exact mul_nonneg hAsum_pos.le (Real.log_nonneg hC_ge1)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      dsimp only [u_ceil, ceilEntSeq, C_log]
      split_ifs
      · rw [max_eq_right (by omega : 1 ≤ k + 1), max_eq_right hk1, ← mul_sub, abs_mul,
          abs_of_pos (ha.weightPrefixSum_pos _)]
        exact mul_le_mul (hpref_le_Asum _)
          (abs_clopenDynEntropyInf_cesaro_succ_sub_le hT₀_cont ν l (hβ_ne _) (hd_le_M _) hk1)
          (abs_nonneg _) hAsum_pos.le
      · rw [max_eq_right (by omega : 1 ≤ k + 1), max_eq_right hk1, ← mul_sub, abs_mul,
          abs_of_pos (ha.weightPrefixSum_pos _)]
        exact mul_le_mul (hpref_le_Asum _)
          (abs_clopenDynEntropyInf_cesaro_succ_sub_le hT₀_cont ν l (hβ_ne _) (hd_le_M _) hk1)
          (abs_nonneg _) hAsum_pos.le
  let N_thresh : ℕ := max N (Finset.univ.sup fun i : Fin (m + 1) ↦
    if hai : 0 < a i then ⌈(2 * (l : ℝ) + 1) / a i⌉₊ else 0)
  let C_err : ℝ := (2 * (l : ℝ) * w_f + (l : ℝ) * ‖f'‖) / a 0 +
    2 * ((m + 1 : ℕ) : ℝ) * (l : ℝ) ^ 2 * Real.log (M : ℝ) +
    ((m + 1 : ℕ) : ℝ) * Real.log 2 + (3 * (m : ℝ) + 1) * (l : ℝ) * Real.log (M : ℝ)
  have hfreq : ∀ K : ℕ, ∃ n ≥ K, -(1 / 4 : ℝ) < W_seq n := by
    intro K; by_contra hno; push Not at hno
    linarith [limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
      (x := -(2 * (m : ℝ) * A_sum * (l : ℝ) * Real.log (M : ℝ)))
      (Filter.Eventually.of_forall fun n ↦
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring : -(2 * (m : ℝ) * A_sum * (l : ℝ) * Real.log (M : ℝ)) =
              ∑ _j : Fin (2 * m), -(A_sum * (l : ℝ) * Real.log (M : ℝ))).trans_le
          (Finset.sum_le_sum fun j _ ↦ by
            linarith [hu_nonneg j ⌈ceilCSeq a j * (n : ℝ)⌉₊, hu_le j ⌈ceilRSeq a j * (n : ℝ)⌉₊])))
      (eventually_atTop.mpr ⟨K, hno⟩)]
  let N_cut : ℕ := N_thresh + ⌈4 * C_err⌉₊ + 1
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq N_cut))
    (fun _ prev ↦ Classical.choose (hfreq (max (prev + 1) N_cut)))
  have hψ_spec : ∀ k : ℕ, N_cut ≤ ψ k ∧ -(1 / 4 : ℝ) < W_seq (ψ k)
    | 0 => Classical.choose_spec (hfreq N_cut)
    | k + 1 => ⟨(le_max_right _ _).trans (Classical.choose_spec (hfreq (max (ψ k + 1) N_cut))).1,
        (Classical.choose_spec (hfreq (max (ψ k + 1) N_cut))).2⟩
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le
    ((le_max_left _ _).trans (Classical.choose_spec (hfreq (max (ψ k + 1) N_cut))).1)
  have hψ_eq (k : ℕ) : (l : ℝ) * (h - 2 * w_f - ∫ x, f' x ∂(ces (tH 0 (ψ k)))) - 1 -
        ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2 ≤
      ∑ i : Fin (m + 1), a i * clopenDynEntropyInf (T 0) l (ces (tH 0 (ψ k))) (U_idx i) := by
    have hn_gt : N_thresh < ψ k := by have := (hψ_spec k).1; dsimp only [N_cut] at this; omega
    have hnN : N ≤ ψ k := (le_max_left _ _).trans hn_gt.le
    have hn1 : 1 ≤ ψ k := hN1.trans hnN
    have hn_ge (i : Fin (m + 1)) (hai_pos : 0 < a i) :
        (2 * (l : ℝ) + 1) / a i ≤ Nat.cast (ψ k) := by
      have hle := Finset.le_sup (f := fun j : Fin (m + 1) ↦
        if haj : 0 < a j then ⌈(2 * (l : ℝ) + 1) / a j⌉₊ else 0) (Finset.mem_univ i)
      simp only [hai_pos, ↓reduceDIte] at hle
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((hle.trans (le_max_right _ _)).trans hn_gt.le))
    have h_n := zeroDim_frostman_scale_lower T τ hτ ha 𝒰 f' U_idx hU_sub hβ_ne hM1 hd_le_M
      hl hn1 hn_ge ν (fun E hE ↦ hν_le_cost (ψ k) hnN hE)
    have hψk_pos : (0 : ℝ) < Nat.cast (ψ k) := Nat.cast_pos.mpr hn1
    have hCerr_k : C_err / Nat.cast (ψ k) ≤ 1 / 4 := by
      rw [div_le_iff₀ hψk_pos]
      have h2 : ⌈4 * C_err⌉₊ ≤ ψ k := by have := (hψ_spec k).1; dsimp only [N_cut] at this; omega
      linarith [Nat.le_ceil (4 * C_err), (Nat.cast_le.mpr h2 : (⌈4 * C_err⌉₊ : ℝ) ≤ Nat.cast (ψ k))]
    linarith [(hψ_spec k).2, mul_le_mul_of_nonneg_left hs_ge hl_pos.le,
      show (l : ℝ) * (h - 1 / (2 * (l : ℝ))) = (l : ℝ) * h - 1 / 2 by field_simp [hl_pos.ne']]
  let seq : ℕ → ProbabilityMeasure (X 0) := fun k ↦ ⟨ces (max 1 (tH 0 (ψ k))),
      isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 (le_max_left 1 _)⟩
  obtain ⟨μ, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := seq) (fun _ ↦ Set.mem_univ _)
  have ht0_top : Tendsto (fun k : ℕ ↦ tH 0 (ψ k)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B; refine ⟨⌈(B : ℝ) / a 0⌉₊ + 1, fun k hk ↦ ?_⟩
    have hcast_le : (⌈(B : ℝ) / a 0⌉₊ : ℝ) ≤ Nat.cast (ψ k) :=
      Nat.cast_le.mpr ((Nat.le_succ _).trans (hk.trans (hψ_mono.id_le k)))
    have hB : (B : ℝ) ≤ a 0 * Nat.cast (ψ k) := by
      have := (div_le_iff₀ ha0_pos).mp ((Nat.le_ceil _).trans hcast_le); linarith
    dsimp only [tH]; rw [weightedHorizon_zero_left]; exact_mod_cast hB.trans (Nat.le_ceil _)
  refine ⟨μ, measurePreserving_of_weakStar_cesaro_subseq hT₀_cont ν ht0_top hφ
      (fun _ ↦ rfl) hlim, fun β ↦ ?_⟩
  let D_part (i : Fin (m + 1)) := (β i).toFinpartition.dynamicalRefinement (T 0) l
  have hlim_ent : ∀ s : Finset (Fin (m + 1)),
      Tendsto (fun j : ℕ ↦ ∑ i ∈ s, a i *
        partitionEntropy ((seq (φ j) : ProbabilityMeasure (X 0)) : Measure (X 0)) (D_part i))
        atTop (𝓝 (∑ i ∈ s, a i * partitionEntropy (μ : Measure (X 0)) (D_part i))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact (tendsto_const_nhds.mul (((continuous_partitionEntropy_of_clopen
        (isClopen_mem_dynamicalRefinement hT₀_cont (β i).clopen_parts l)).tendsto
        μ).comp hlim)).add ih
  refine le_of_tendsto_of_tendsto ((((tendsto_const_nhds.sub
      (((ProbabilityMeasure.continuous_integral_continuousMap f').tendsto μ).comp hlim)).const_mul
      (l : ℝ)).sub tendsto_const_nhds).sub tendsto_const_nhds) (hlim_ent Finset.univ) ?_
  filter_upwards with j
  have ht0_ge1 : 1 ≤ tH 0 (ψ (φ j)) := one_le_weightedHorizon ha 0 (by
    have := (hψ_spec (φ j)).1; dsimp only [N_cut] at this; omega)
  have : IsProbabilityMeasure (ces (tH 0 (ψ (φ j)))) :=
    isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 ht0_ge1
  have hseq_eq :
      ((seq (φ j) : ProbabilityMeasure (X 0)) : Measure (X 0)) = ces (tH 0 (ψ (φ j))) := by
    change ces (max 1 (tH 0 (ψ (φ j)))) = ces (tH 0 (ψ (φ j))); rw [max_eq_right ht0_ge1]
  dsimp only [Function.comp_apply, D_part]; rw [hseq_eq]
  exact (hψ_eq (φ j)).trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (csInf_le (clopenDynEntropyInf_bddBelow (T 0) l (ces (tH 0 (ψ (φ j)))) (U_idx i)) ⟨β i, rfl⟩)
    (ha_nn i))
end Papers.arxiv_2307_08021
