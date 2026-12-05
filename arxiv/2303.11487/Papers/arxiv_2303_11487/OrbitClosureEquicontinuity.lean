module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_2303_11487.DistributionContinuity

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import PaperLib.Probability.Ergodic.ErgodicDecomposition
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Orbit-Closure Unique Ergodicity and Measure Characterizations of Mean Orbital Continuity

Formalizes orbit-closure unique ergodicity under continuous distribution-measure maps, unique
ergodicity of $\bar{E}$-continuous systems with a dense orbit, the Hausdorff singleton identity on
probability measures, and the six-way measure and empirical-equicontinuity equivalence loop for
$\bar{E}$-continuous dynamical systems on compact metric Borel spaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11487.exists_ergodic_isGenericPoint_of_orbitClosure`,
  `isUniquelyErgodic_orbitClosureRestrict_of_continuous_distributionMeasuresCompacts`,
  `exists_ergodic_forall_orbitClosure_isGenericPoint_of_isUniquelyErgodic`:
  ergodic generic points on orbit closures and unique ergodicity of
  $(\overline{\mathrm{Orb}(x, T)}, T)$ when $x \mapsto \hat{\omega}_T(x)$ is Hausdorff continuous.
* `Papers.arxiv_2303_11487.isUniquelyErgodic_of_isMeanOrbitalContinuous_of_dense_orbit`:
  unique ergodicity of $\bar{E}$-continuous systems admitting a dense forward orbit.
* `Papers.arxiv_2303_11487.hausdorffDist_singleton_levyProkhorov`,
  `Papers.arxiv_2303_11487.dist_distributionMeasuresCompacts_of_isGenericPoint`,
  `continuous_iff_continuous_distributionMeasuresCompacts_of_isGenericPoint`:
  agreement of the Hausdorff and Lévy--Prokhorov metrics on singletons and equivalence between
  weak* continuity of $x \mapsto \mu(x)$ and Hausdorff continuity of $x \mapsto \hat{\omega}_T(x)$.
* `Papers.arxiv_2303_11487.uniformEquicontinuous_occupationProbMeasure_iff`,
  `continuous_distributionMeasuresCompacts_of_isMeanOrbitalContinuous`,
  `uniformEquicontinuous_occProbMeasure_of_continuous_distributionMeasuresCompacts`,
  `continuous_distributionMeasuresCompacts_of_uniformEquicontinuous_occProbMeasure`,
  `orbitClosureRestrict_isUniquelyErgodic_of_uniformEquicontinuous_occProbMeasure`,
  `exists_continuous_ergodic_isGenericPoint_of_orbitClosure_isUniquelyErgodic`,
  `Papers.arxiv_2303_11487.isMeanOrbitalContinuous_of_exists_continuous_isGenericPoint`,
  `Papers.arxiv_2303_11487.isMeanOrbitalContinuous_measure_tfae`:
  uniform equicontinuity of empirical occupation measures via ergodic decomposition and the six-way
  equivalence loop characterizing $\bar{E}$-continuity.

## Source correspondence

* `main.tex` (`arXiv:2303.11487v1`, Section 4):
  * `\label{lem:unique-erg}`:
    `Papers.arxiv_2303_11487.exists_ergodic_isGenericPoint_of_orbitClosure`,
    `isUniquelyErgodic_orbitClosureRestrict_of_continuous_distributionMeasuresCompacts`,
    `exists_ergodic_forall_orbitClosure_isGenericPoint_of_isUniquelyErgodic`.
  * `\label{lem-Fbar-continuous}`:
    `Papers.arxiv_2303_11487.isUniquelyErgodic_of_isMeanOrbitalContinuous_of_dense_orbit`.
  * `\label{rem:H-cont}`:
    `Papers.arxiv_2303_11487.hausdorffDist_singleton_levyProkhorov`,
    `Papers.arxiv_2303_11487.dist_distributionMeasuresCompacts_of_isGenericPoint`,
    `continuous_iff_continuous_distributionMeasuresCompacts_of_isGenericPoint`.
  * `\label{thm-Fbar-continuous}`:
    `Papers.arxiv_2303_11487.uniformEquicontinuous_occupationProbMeasure_iff`,
    `continuous_distributionMeasuresCompacts_of_isMeanOrbitalContinuous`,
    `uniformEquicontinuous_occProbMeasure_of_continuous_distributionMeasuresCompacts`,
    `continuous_distributionMeasuresCompacts_of_uniformEquicontinuous_occProbMeasure`,
    `orbitClosureRestrict_isUniquelyErgodic_of_uniformEquicontinuous_occProbMeasure`,
    `exists_continuous_ergodic_isGenericPoint_of_orbitClosure_isUniquelyErgodic`,
    `Papers.arxiv_2303_11487.isMeanOrbitalContinuous_of_exists_continuous_isGenericPoint`,
    `Papers.arxiv_2303_11487.isMeanOrbitalContinuous_measure_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11487

open Dynamics Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology ENNReal

section OrbitClosureAndEquicontinuity

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### Orbit-Closure Ergodic Bridges and Unique Ergodicity -/

omit [CompactSpace X] [BorelSpace X] in
private lemma measure_support_subset_of_isClosed_compl_null {μ : Measure X} {K : Set X}
    (hK : IsClosed K) (hnull : μ Kᶜ = 0) : μ.support ⊆ K := by
  intro z hz
  by_contra hzK
  exact (Measure.notMem_support_iff_exists.mpr ⟨Kᶜ, hK.isOpen_compl.mem_nhds hzK, hnull⟩) hz

omit [CompactSpace X] in
private lemma ergodic_map_subtype_orbitClosure {T : X → X} (hT : Continuous T) {x : X}
    {μY : Measure (forwardOrbitClosure T x)}
    (hErg : Ergodic (isClosedInvariant_forwardOrbitClosure hT x).restrict μY) :
    Ergodic T (μY.map Subtype.val) := by
  let hInv := isClosedInvariant_forwardOrbitClosure hT x
  let S := hInv.restrict
  have hι : Measurable (Subtype.val : forwardOrbitClosure T x → X) :=
    continuous_subtype_val.measurable
  have hcomm : Semiconj (Subtype.val : forwardOrbitClosure T x → X) S T :=
    fun y ↦ hInv.coe_restrict_apply y
  have hmp_ι :
      MeasurePreserving (Subtype.val : forwardOrbitClosure T x → X) μY (μY.map Subtype.val) :=
    ⟨hι, rfl⟩
  have hmp_T : MeasurePreserving T (μY.map Subtype.val) (μY.map Subtype.val) := by
    refine ⟨hT.measurable, ?_⟩
    rw [Measure.map_map hT.measurable hι,
      show T ∘ Subtype.val = Subtype.val ∘ S from funext fun y ↦ (hcomm y).symm,
      ← Measure.map_map hι (hInv.continuous_restrict hT).measurable,
      hErg.toMeasurePreserving.map_eq]
  exact ⟨hmp_T, hmp_ι.preErgodic_of_preErgodic_semiconj hErg.toPreErgodic hcomm⟩

omit [CompactSpace X] in
private lemma isGenericPoint_coe_orbitClosure {T : X → X} (hT : Continuous T) {x : X}
    {y : forwardOrbitClosure T x} {νY : ProbabilityMeasure (forwardOrbitClosure T x)}
    (hy : IsGenericPoint (isClosedInvariant_forwardOrbitClosure hT x).restrict y νY) :
    IsGenericPoint T (y : X)
      (⟨(νY : Measure (forwardOrbitClosure T x)).map Subtype.val,
        (Measure.isProbabilityMeasure_map_iff
          continuous_subtype_val.measurable.aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure X) := by
  let ν : ProbabilityMeasure X :=
    ⟨(νY : Measure (forwardOrbitClosure T x)).map Subtype.val,
      (Measure.isProbabilityMeasure_map_iff
        continuous_subtype_val.measurable.aemeasurable).mpr inferInstance⟩
  change IsGenericPoint T (y : X) ν
  rw [isGenericPoint_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hy ⊢
  intro f
  let fY : forwardOrbitClosure T x →ᵇ ℝ :=
    f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  have hlim := hy fY
  have hint_lim :
      ∫ z, f z ∂(ν : Measure X) = ∫ u, fY u ∂(νY : Measure (forwardOrbitClosure T x)) :=
    integral_map continuous_subtype_val.measurable.aemeasurable f.continuous.aestronglyMeasurable
  change Tendsto (fun n ↦ ∫ z, f z ∂(occupationProbMeasure (fun j ↦ T^[j] (y : X)) n : Measure X))
    atTop (𝓝 (∫ z, f z ∂(ν : Measure X)))
  rw [hint_lim]
  refine hlim.congr fun n ↦ ?_
  rw [coe_occupationProbMeasure, coe_occupationProbMeasure,
    integral_occupationMeasure_real_of_stronglyMeasurable _ _ fY.continuous.stronglyMeasurable,
    integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [fY, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    IsClosedInvariant.coe_restrict_iterate_apply]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma meanOrbitalDist_orbitClosureRestrict {T : X → X} (hT : Continuous T) (x : X)
    (u v : forwardOrbitClosure T x) :
    meanOrbitalDist (isClosedInvariant_forwardOrbitClosure hT x).restrict u v =
      meanOrbitalDist T (u : X) (v : X) := by
  rw [meanOrbitalDist_def, meanOrbitalDist_def]
  congr 1; ext n
  rw [meanOrbitalDistN_def, meanOrbitalDistN_def]
  split_ifs with hn
  · rfl
  · congr 1; ext r; simp only [mem_range]
    refine exists_congr fun σ ↦ iff_of_eq (congrArg (· = r) (congrArg ((n : ℝ)⁻¹ * ·) ?_))
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Subtype.dist_eq, IsClosedInvariant.coe_restrict_iterate_apply,
      IsClosedInvariant.coe_restrict_iterate_apply]

/-- Every forward-orbit closure `forwardOrbitClosure T x` of a continuous map `T : X → X` on a
compact metric Borel space supports an ergodic probability measure `ν` having a generic point
`y ∈ forwardOrbitClosure T x`. -/
theorem exists_ergodic_isGenericPoint_of_orbitClosure
    {T : X → X} (hT : Continuous T) (x : X) :
    ∃ ν : ProbabilityMeasure X,
      Ergodic T (ν : Measure X) ∧ (ν : Measure X).support ⊆ forwardOrbitClosure T x ∧
        ∃ y ∈ forwardOrbitClosure T x, IsGenericPoint T y ν := by
  let _ : CompactSpace (forwardOrbitClosure T x) :=
    isCompact_iff_compactSpace.mp (isClosed_forwardOrbitClosure T x).isCompact
  let _ : Nonempty (forwardOrbitClosure T x) := ⟨⟨x, mem_forwardOrbitClosure_self T x⟩⟩
  let S := (isClosedInvariant_forwardOrbitClosure hT x).restrict
  obtain ⟨νY_meas, hErgY, -, hprobY⟩ :=
    MeasureTheory.exists_ergodic_regular_isProbabilityMeasure
      ⟨S, (isClosedInvariant_forwardOrbitClosure hT x).continuous_restrict hT⟩
  let νY : ProbabilityMeasure (forwardOrbitClosure T x) := ⟨νY_meas, hprobY⟩
  obtain ⟨y, hy⟩ := (ae_isGenericPoint_of_ergodic (μ := νY) hErgY).exists
  let ν : ProbabilityMeasure X :=
    ⟨(νY : Measure (forwardOrbitClosure T x)).map Subtype.val,
      (Measure.isProbabilityMeasure_map_iff
        continuous_subtype_val.measurable.aemeasurable).mpr inferInstance⟩
  have hsupp : (ν : Measure X).support ⊆ forwardOrbitClosure T x := by
    refine measure_support_subset_of_isClosed_compl_null (isClosed_forwardOrbitClosure T x) ?_
    change ((νY : Measure (forwardOrbitClosure T x)).map Subtype.val)
      (forwardOrbitClosure T x)ᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable
      (isClosed_forwardOrbitClosure T x).isOpen_compl.measurableSet]
    have hempty :
        (Subtype.val : forwardOrbitClosure T x → X) ⁻¹' (forwardOrbitClosure T x)ᶜ = ∅ := by
      ext u; simp
    rw [hempty, measure_empty]
  exact ⟨ν, ergodic_map_subtype_orbitClosure hT hErgY, hsupp, y.1, y.2,
    isGenericPoint_coe_orbitClosure hT hy⟩

/-- If `T : X → X` is continuous and `distributionMeasuresCompacts T` is continuous on `X`, then
for every `x : X` the restricted system `(isClosedInvariant_forwardOrbitClosure hT x).restrict` on
`forwardOrbitClosure T x` is uniquely ergodic. -/
theorem isUniquelyErgodic_orbitClosureRestrict_of_continuous_distributionMeasuresCompacts
    {T : X → X} (hT : Continuous T)
    (hcont : Continuous (distributionMeasuresCompacts T)) (x : X) :
    IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure hT x).restrict := by
  let _ : CompactSpace (forwardOrbitClosure T x) :=
    isCompact_iff_compactSpace.mp (isClosed_forwardOrbitClosure T x).isCompact
  let _ : Nonempty (forwardOrbitClosure T x) := ⟨⟨x, mem_forwardOrbitClosure_self T x⟩⟩
  have hconst_orb : forwardOrbit T x ⊆
      {z : X | distributionMeasuresCompacts T z = distributionMeasuresCompacts T x} := by
    intro _ hz
    obtain ⟨k, rfl⟩ := (mem_forwardOrbit_iff).mp hz
    exact distributionMeasuresCompacts_iterate T k x
  have hclosed_eq :
      IsClosed {z : X | distributionMeasuresCompacts T z = distributionMeasuresCompacts T x} :=
    isClosed_eq hcont continuous_const
  have hconst : ∀ z ∈ forwardOrbitClosure T x,
      distributionMeasures T z = distributionMeasures T x := by
    intro z hz
    rw [forwardOrbitClosure_def] at hz
    have hcomp : distributionMeasuresCompacts T z = distributionMeasuresCompacts T x :=
      hclosed_eq.closure_subset_iff.mpr hconst_orb hz
    have himg := congrArg
      (fun K : NonemptyCompacts (LevyProkhorov (ProbabilityMeasure X)) ↦
        (K : Set (LevyProkhorov (ProbabilityMeasure X)))) hcomp
    simp only [coe_distributionMeasuresCompacts] at himg
    exact Set.image_injective.mpr (fun _ _ hab ↦ congrArg LevyProkhorov.toMeasure hab) himg
  obtain ⟨ν, -, -, y, hy_mem, hy_gen⟩ := exists_ergodic_isGenericPoint_of_orbitClosure hT x
  have hy_zero : ∀ u : forwardOrbitClosure T x, meanOrbitalDist T y (u : X) = 0 := fun u ↦ by
    refine (distributionMeasures_eq_iff_meanOrbitalDist_eq_zero_of_isGenericPoint ⟨ν, hy_gen⟩).mp ?_
    rw [hconst y hy_mem, hconst u.1 u.2]
  refine (isUniquelyErgodic_iff_forall_meanOrbitalDist_eq_zero
    ((isClosedInvariant_forwardOrbitClosure hT x).continuous_restrict hT)).mpr fun u v ↦ ?_
  rw [meanOrbitalDist_orbitClosureRestrict hT]
  refine le_antisymm ?_ (meanOrbitalDist_nonneg T (u : X) (v : X))
  calc
    meanOrbitalDist T (u : X) (v : X)
        ≤ meanOrbitalDist T (u : X) y + meanOrbitalDist T y (v : X) :=
          meanOrbitalDist_triangle T (u : X) y (v : X)
    _ = 0 := by rw [meanOrbitalDist_comm T (u : X) y, hy_zero u, hy_zero v, add_zero]

/-- If `(isClosedInvariant_forwardOrbitClosure hT x).restrict` is uniquely ergodic, its unique
invariant probability measure pushes forward to an ergodic probability measure `μ` on `X` for which
every `z ∈ forwardOrbitClosure T x` is a generic point. -/
theorem exists_ergodic_forall_orbitClosure_isGenericPoint_of_isUniquelyErgodic
    {T : X → X} (hT : Continuous T) {x : X}
    (hUE : IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure hT x).restrict) :
    ∃ μ : ProbabilityMeasure X,
      Ergodic T (μ : Measure X) ∧ ∀ z ∈ forwardOrbitClosure T x, IsGenericPoint T z μ := by
  have : CompactSpace (forwardOrbitClosure T x) :=
    isCompact_iff_compactSpace.mp (isClosed_forwardOrbitClosure T x).isCompact
  have : Nonempty (forwardOrbitClosure T x) := ⟨⟨x, mem_forwardOrbitClosure_self T x⟩⟩
  obtain ⟨μ, hErg, _, y, hy_mem, hy_gen⟩ := exists_ergodic_isGenericPoint_of_orbitClosure hT x
  refine ⟨μ, hErg, fun z hz ↦ ?_⟩
  have hzero_sub :
      meanOrbitalDist (isClosedInvariant_forwardOrbitClosure hT x).restrict ⟨y, hy_mem⟩ ⟨z, hz⟩ =
        0 :=
    (isUniquelyErgodic_iff_forall_meanOrbitalDist_eq_zero
      ((isClosedInvariant_forwardOrbitClosure hT x).continuous_restrict hT)).mp
      hUE ⟨y, hy_mem⟩ ⟨z, hz⟩
  rw [meanOrbitalDist_orbitClosureRestrict hT] at hzero_sub
  rw [isGenericPoint_iff_distributionMeasures_eq_singleton,
    ← distributionMeasures_eq_of_meanOrbitalDist_eq_zero hzero_sub]
  exact isGenericPoint_iff_distributionMeasures_eq_singleton.mp hy_gen

/-! ### Unique Ergodicity from Mean Orbital Continuity and a Dense Orbit -/

/-- Every $\bar{E}$-continuous dynamical system `(X, T)` with a dense forward orbit is uniquely
ergodic. -/
theorem isUniquelyErgodic_of_isMeanOrbitalContinuous_of_dense_orbit
    {T : X → X} (hT : Continuous T) (hcont : IsMeanOrbitalContinuous T)
    (hdense : ∃ x : X, Dense (forwardOrbit T x)) :
    IsUniquelyErgodic T := by
  obtain ⟨x₀, hx₀⟩ := hdense
  let _ : Nonempty X := ⟨x₀⟩
  refine (isUniquelyErgodic_iff_forall_meanOrbitalDist_eq_zero hT).mpr fun a b ↦ ?_
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (meanOrbitalDist_nonneg T a b)
  rw [zero_add]
  obtain ⟨δ, hδ, hδ_imp⟩ := isMeanOrbitalContinuous_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨u, hua_mem, ham⟩ :=
    Metric.mem_closure_iff.mp (hx₀.closure_eq.symm ▸ mem_univ a) δ hδ
  obtain ⟨m, rfl⟩ := (mem_forwardOrbit_iff).mp hua_mem
  obtain ⟨v, hvb_mem, hbk⟩ :=
    Metric.mem_closure_iff.mp (hx₀.closure_eq.symm ▸ mem_univ b) δ hδ
  obtain ⟨k, rfl⟩ := (mem_forwardOrbit_iff).mp hvb_mem
  have h1 : meanOrbitalDist T a (T^[m] x₀) < ε / 2 := hδ_imp a (T^[m] x₀) ham
  have h2 : meanOrbitalDist T (T^[k] x₀) b < ε / 2 :=
    hδ_imp (T^[k] x₀) b (by rwa [dist_comm])
  have hmid : meanOrbitalDist T (T^[m] x₀) (T^[k] x₀) = 0 := by
    rw [meanOrbitalDist_iterate, meanOrbitalDist_self]
  have htri1 := meanOrbitalDist_triangle T a (T^[m] x₀) b
  have htri2 := meanOrbitalDist_triangle T (T^[m] x₀) (T^[k] x₀) b
  linarith

/-! ### Hausdorff Metric on Singletons and Generic-Measure Continuity -/

omit [CompactSpace X] in
/-- On singletons in `LevyProkhorov (ProbabilityMeasure X)`, the Hausdorff metric coincides with the
Lévy--Prokhorov distance between the underlying probability measures. -/
theorem hausdorffDist_singleton_levyProkhorov (μ ν : ProbabilityMeasure X) :
    Metric.hausdorffDist
      ({LevyProkhorov.ofMeasure μ} : Set (LevyProkhorov (ProbabilityMeasure X)))
      {LevyProkhorov.ofMeasure ν} =
    levyProkhorovDist (μ : Measure X) (ν : Measure X) := by
  rw [Metric.hausdorffDist_singleton, LevyProkhorov.dist_probabilityMeasure_def]

/-- If `x` and `y` are generic for `μ` and `ν` respectively, the Hausdorff distance between
`distributionMeasuresCompacts T x` and `distributionMeasuresCompacts T y` equals the
Lévy--Prokhorov distance between `μ` and `ν`. -/
theorem dist_distributionMeasuresCompacts_of_isGenericPoint
    {T : X → X} {x y : X} {μ ν : ProbabilityMeasure X}
    (hx : IsGenericPoint T x μ) (hy : IsGenericPoint T y ν) :
    dist (distributionMeasuresCompacts T x) (distributionMeasuresCompacts T y) =
      levyProkhorovDist (μ : Measure X) (ν : Measure X) := by
  rw [dist_distributionMeasuresCompacts_eq,
    isGenericPoint_iff_distributionMeasures_eq_singleton.mp hx,
    isGenericPoint_iff_distributionMeasures_eq_singleton.mp hy,
    image_singleton, image_singleton, hausdorffDist_singleton_levyProkhorov]

/-- If every point `x : X` is generic for `μ x`, then weak* continuity of `μ : X →
ProbabilityMeasure X` is equivalent to Hausdorff continuity of `distributionMeasuresCompacts T`. -/
theorem continuous_iff_continuous_distributionMeasuresCompacts_of_isGenericPoint
    {T : X → X} {μ : X → ProbabilityMeasure X} (hgen : ∀ x, IsGenericPoint T x (μ x)) :
    Continuous μ ↔ Continuous (distributionMeasuresCompacts T) := by
  rw [continuous_iff_continuousAt, continuous_iff_continuousAt]
  refine forall_congr' fun x ↦ ?_
  rw [ContinuousAt, ContinuousAt,
    ← tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure,
    tendsto_iff_dist_tendsto_zero (f := distributionMeasuresCompacts T)]
  exact tendsto_congr fun y ↦ by
    rw [dist_distributionMeasuresCompacts_of_isGenericPoint (hgen y) (hgen x)]

/-! ### Uniform Equicontinuity of Empirical Measures and the Six-Way Measure Loop -/

omit [CompactSpace X] in
/-- Metric `ε`-`δ` characterization of uniform equicontinuity for the family of empirical
occupation probability measure maps `(n, x) ↦ occupationProbMeasure (fun j ↦ T^[j] x) n` in the
Lévy--Prokhorov metric. -/
theorem uniformEquicontinuous_occupationProbMeasure_iff {T : X → X} :
    UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
      LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n)) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ,
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X) < ε := by
  rw [Metric.uniformEquicontinuous_iff]
  simp only [LevyProkhorov.dist_probabilityMeasure_def]

/-- Every $\bar{E}$-continuous map `T : X → X` has a continuous distribution-measure hyperspace map
`distributionMeasuresCompacts T`. -/
theorem continuous_distributionMeasuresCompacts_of_isMeanOrbitalContinuous
    {T : X → X} (h : IsMeanOrbitalContinuous T) :
    Continuous (distributionMeasuresCompacts T) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨η, hη, hη_imp⟩ := uniformContinuous_distributionMeasuresCompacts_meanOrbitalDist T hε
  obtain ⟨δ, hδ, hδ_imp⟩ := isMeanOrbitalContinuous_iff.mp h η hη
  refine ⟨δ, hδ, fun y hyx ↦ ?_⟩
  exact hη_imp y x (hδ_imp y x hyx)

omit [CompactSpace X] in
private lemma continuous_occupationProbMeasure {T : X → X} (hT : Continuous T) (n : ℕ) :
    Continuous (fun x : X ↦ occupationProbMeasure (fun j ↦ T^[j] x) n) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hcont_int : Continuous (fun y : X ↦
      ∫ z, f z ∂(occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X)) := by
    have heq : (fun y : X ↦ ∫ z, f z ∂(occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X)) =
        fun y ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] y) := by
      ext y
      rw [coe_occupationProbMeasure,
        integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable]
    rw [heq]
    exact continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ f.continuous.comp (hT.iterate j))
  exact hcont_int.continuousAt

private lemma exists_prefix_levyProkhorovDist_lt {T : X → X} (hT : Continuous T) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n < N,
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X) < ε := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ n hn ↦ (Nat.not_lt_zero n hn).elim⟩
  | succ N ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    have huc : UniformContinuous (fun x : X ↦
        LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) N)) :=
      CompactSpace.uniformContinuous_of_continuous
        (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
          (continuous_occupationProbMeasure hT N))
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hxy n hn ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact h₁ x y (hxy.trans_le (min_le_left _ _)) n hlt
    · have hLP := h₂ (hxy.trans_le (min_le_right _ _))
      rwa [LevyProkhorov.dist_probabilityMeasure_def] at hLP

omit [CompactSpace X] in
private lemma measurePreserving_of_tendsto_occupationProbMeasure {T : X → X} (hT : Continuous T)
    {y : ℕ → X} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ξ : ProbabilityMeasure X}
    (hlim : Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] (y k)) (n k)) atTop (𝓝 ξ)) :
    MeasurePreserving T (ξ : Measure X) (ξ : Measure X) := by
  refine ⟨hT.measurable, congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X))
    (ProbabilityMeasure.eq_of_forall_integral_eq
      (ν₁ := ⟨(ξ : Measure X).map T,
        (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).mpr inferInstance⟩)
      (ν₂ := ξ) fun f ↦ ?_)⟩
  change ∫ z, f z ∂((ξ : Measure X).map T) = ∫ z, f z ∂(ξ : Measure X)
  rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let fT : X →ᵇ ℝ := f.compContinuous ⟨T, hT⟩
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fT
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  have hzero : Tendsto (fun k ↦
      (∫ z, fT z ∂(occupationProbMeasure (fun j ↦ T^[j] (y k)) (n k) : Measure X)) -
        (∫ z, f z ∂(occupationProbMeasure (fun j ↦ T^[j] (y k)) (n k) : Measure X)))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := 2 * ‖f‖)).div_atTop
          ((tendsto_natCast_atTop_atTop.comp hn).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, coe_occupationProbMeasure,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ fT.continuous.stronglyMeasurable,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
    have htel : ∑ j ∈ Finset.range (n k + 1), (fT (T^[j] (y k)) - f (T^[j] (y k))) =
        f (T^[n k + 1] (y k)) - f (y k) := by
      have hcongr : ∑ j ∈ Finset.range (n k + 1), (fT (T^[j] (y k)) - f (T^[j] (y k))) =
          ∑ j ∈ Finset.range (n k + 1), (f (T^[j + 1] (y k)) - f (T^[j] (y k))) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [fT, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
            Function.iterate_succ_apply']
      rw [hcongr, Finset.sum_range_sub (fun j ↦ f (T^[j] (y k))) (n k + 1), Function.iterate_zero,
        id_eq]
    rw [htel]
    have hb1 : |f (T^[n k + 1] (y k))| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (T^[n k + 1] (y k))
    have hb2 : |f (y k)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (y k)
    have hbd : |f (T^[n k + 1] (y k)) - f (y k)| ≤ 2 * ‖f‖ :=
      (abs_sub _ _).trans (by linarith)
    exact (div_le_div_of_nonneg_right hbd (by positivity)).trans_eq (by simp [Function.comp_apply])
  have hsub : ∫ z, f (T z) ∂(ξ : Measure X) - ∫ z, f z ∂(ξ : Measure X) = 0 :=
    tendsto_nhds_unique (h1.sub h2) hzero
  linarith

private lemma exists_ergodic_support_subset_ne_of_measurePreserving {T : X → X}
    {ξ μ₀ : ProbabilityMeasure X}
    (hξ_mp : MeasurePreserving T (ξ : Measure X) (ξ : Measure X)) (hξ_ne : ξ ≠ μ₀) :
    ∃ ν : ProbabilityMeasure X,
      Ergodic T (ν : Measure X) ∧ (ν : Measure X).support ⊆ (ξ : Measure X).support ∧ ν ≠ μ₀ := by
  let π : Measure (ProbabilityMeasure X) := ergodicMixingMeasure (ξ : Measure X) T
  have hcoe : Measurable (fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) := measurable_subtype_coe
  have hbind : (π.bind fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) = (ξ : Measure X) :=
    ergodicMixingMeasure_bind (ξ : Measure X) T
  have hae_erg : ∀ᵐ (ν : ProbabilityMeasure X) ∂π, Ergodic T (ν : Measure X) :=
    ae_ergodic_ergodicMixingMeasure hξ_mp
  have hcompl_meas : MeasurableSet ((ξ : Measure X).support)ᶜ :=
    Measure.isClosed_support.isOpen_compl.measurableSet
  have hlint_zero :
      ∫⁻ ν : ProbabilityMeasure X, (ν : Measure X) ((ξ : Measure X).support)ᶜ ∂π = 0 := by
    rw [← Measure.bind_apply hcompl_meas hcoe.aemeasurable, hbind, Measure.measure_compl_support]
  have hae_supp : ∀ᵐ ν : ProbabilityMeasure X ∂π,
      (ν : Measure X).support ⊆ (ξ : Measure X).support := by
    have hae_zero : ∀ᵐ ν : ProbabilityMeasure X ∂π,
        (ν : Measure X) ((ξ : Measure X).support)ᶜ = 0 :=
      (lintegral_eq_zero_iff
        ((Measure.measurable_coe hcompl_meas).comp hcoe)).mp hlint_zero
    exact hae_zero.mono fun ν hν ↦
      measure_support_subset_of_isClosed_compl_null Measure.isClosed_support hν
  by_contra! hall
  have hae_eq : ∀ᵐ ν : ProbabilityMeasure X ∂π, ν = μ₀ :=
    (hae_erg.and hae_supp).mono fun ν ⟨h1, h2⟩ ↦ hall ν h1 h2
  apply hξ_ne
  apply Subtype.ext
  ext B hB
  change (ξ : Measure X) B = (μ₀ : Measure X) B
  rw [← hbind, Measure.bind_apply hB hcoe.aemeasurable]
  calc
    ∫⁻ ν : ProbabilityMeasure X, (ν : Measure X) B ∂π =
        ∫⁻ _ν : ProbabilityMeasure X, (μ₀ : Measure X) B ∂π :=
      lintegral_congr_ae (hae_eq.mono fun ν hν ↦ by rw [hν])
    _ = (μ₀ : Measure X) B := by simp [π]

omit [CompactSpace X] in
private lemma exists_mem_open_of_occupationProbMeasure_pos {T : X → X} {w : X} {m : ℕ}
    {U : Set X} (hU : IsOpen U)
    (hpos : 0 < (occupationProbMeasure (fun j ↦ T^[j] w) m : Measure X) U) :
    ∃ j : ℕ, T^[j] w ∈ U := by
  rw [coe_occupationProbMeasure, occupationMeasure_apply _ _ hU.measurableSet] at hpos
  by_contra! hnot
  have hsum : ∑ t ∈ Finset.range (m + 1), U.indicator (1 : X → ℝ≥0∞) (T^[t] w) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ indicator_of_notMem (hnot t) _
  rw [hsum, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma exists_tail_levyProkhorovDist_lt_of_continuous_genericMeasure
    {T : X → X} (hT : Continuous T) {μ : X → ProbabilityMeasure X}
    (hcont : Continuous μ) (hgen : ∀ x : X, IsGenericPoint T x (μ x))
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ > 0, ∀ y : X, dist x y < δ → ∀ n ≥ N,
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X) < ε := by
  by_contra! hbad
  have hLP_x : Tendsto (fun n ↦
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
        (μ x : Measure X)) atTop (𝓝 0) :=
    tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure.mpr
      (isGenericPoint_iff.mp (hgen x))
  have hex : ∀ k : ℕ, ∃ y : X, ∃ n : ℕ,
      k ≤ n ∧ dist x y < ((k : ℝ) + 1)⁻¹ ∧
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
        (μ x : Measure X) < ((k : ℝ) + 1)⁻¹ ∧
      ε ≤ levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hLP_x.eventually (Iio_mem_nhds (inv_pos.mpr hk_pos)))
    obtain ⟨y, hy_dist, n, hn_ge, hn_bad⟩ := hbad (max k N₀) ((k : ℝ) + 1)⁻¹ (inv_pos.mpr hk_pos)
    exact ⟨y, n, (le_max_left k N₀).trans hn_ge, hy_dist,
      hN₀ n ((le_max_right k N₀).trans hn_ge), hn_bad⟩
  choose y n hn_ge hy_dist hnx_lt hbad_ge using hex
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono hn_ge tendsto_id
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      (fun _ ↦ dist_nonneg) fun k ↦ ?_
    rw [dist_comm]
    exact (hy_dist k).le
  obtain ⟨ξ, φ, hφ, hξ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] (y k)) (n k))
  have hξ_mp : MeasurePreserving T (ξ : Measure X) (ξ : Measure X) :=
    measurePreserving_of_tendsto_occupationProbMeasure hT (hn_top.comp hφ.tendsto_atTop) hξ_lim
  have hξ_ne : ξ ≠ μ x := by
    intro h_eq
    rw [h_eq] at hξ_lim
    have hLP_y : Tendsto (fun k ↦
        levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] (y (φ k))) (n (φ k)) : Measure X)
          (μ x : Measure X)) atTop (𝓝 0) :=
      tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure.mpr hξ_lim
    have hLP_xsub : Tendsto (fun k ↦
        levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) (n (φ k)) : Measure X)
          (μ x : Measure X)) atTop (𝓝 0) :=
      hLP_x.comp (hn_top.comp hφ.tendsto_atTop)
    obtain ⟨k, hkx, hky⟩ :=
      ((hLP_xsub.eventually (Iio_mem_nhds (half_pos hε))).and
        (hLP_y.eventually (Iio_mem_nhds (half_pos hε)))).exists
    have htri := levyProkhorovDist_triangle
      (occupationProbMeasure (fun j ↦ T^[j] x) (n (φ k)) : Measure X)
      (μ x : Measure X)
      (occupationProbMeasure (fun j ↦ T^[j] (y (φ k))) (n (φ k)) : Measure X)
    rw [levyProkhorovDist_comm (μ x : Measure X) _] at htri
    have hge := hbad_ge (φ k)
    linarith
  obtain ⟨ν, hν_erg, hν_supp, hν_ne⟩ :=
    exists_ergodic_support_subset_ne_of_measurePreserving hξ_mp hξ_ne
  have hae_supp_ν : ∀ᵐ z ∂(ν : Measure X), z ∈ (ν : Measure X).support :=
    ae_iff.mpr (Measure.measure_compl_support (μ := (ν : Measure X)))
  obtain ⟨z, hz_gen, hz_supp⟩ :=
    ((ae_isGenericPoint_of_ergodic hν_erg).and hae_supp_ν).exists
  have hμz_eq : μ z = ν := isGenericPoint_unique (hgen z) hz_gen
  have hμ_ne : μ x ≠ μ z := by rw [hμz_eq]; exact hν_ne.symm
  obtain ⟨Vx, Vz, hVx_open, hVz_open, hxVx, hzVz, hdisj⟩ := t2_separation hμ_ne
  let U : Set X := μ ⁻¹' Vz
  have hU_open : IsOpen U := hVz_open.preimage hcont
  have hzU : z ∈ U := hzVz
  have hξU_pos : 0 < (ξ : Measure X) U :=
    (Measure.mem_support_iff_forall z).mp (hν_supp hz_supp) U (hU_open.mem_nhds hzU)
  have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hξ_lim hU_open
  have hev_pos : ∀ᶠ k in atTop,
      0 < (occupationProbMeasure (fun j ↦ T^[j] (y (φ k))) (n (φ k)) : Measure X) U :=
    eventually_lt_of_lt_liminf (hξU_pos.trans_le hliminf)
  have hev_Vx : ∀ᶠ k in atTop, μ (y (φ k)) ∈ Vx :=
    ((hcont.tendsto x).comp (hy_lim.comp hφ.tendsto_atTop)).eventually (hVx_open.mem_nhds hxVx)
  obtain ⟨k, hk_pos, hk_Vx⟩ := (hev_pos.and hev_Vx).exists
  obtain ⟨j, hjU⟩ := exists_mem_open_of_occupationProbMeasure_pos hU_open hk_pos
  have horb_inv : μ (T^[j] (y (φ k))) = μ (y (φ k)) :=
    isGenericPoint_unique (hgen _) ((isGenericPoint_iterate_iff j).mpr (hgen _))
  have hk_Vz : μ (y (φ k)) ∈ Vz := horb_inv ▸ hjU
  exact hdisj.le_bot ⟨hk_Vx, hk_Vz⟩

/-- If `T : X → X` is continuous and `distributionMeasuresCompacts T` is continuous, then the
family of empirical occupation probability measure maps is uniformly equicontinuous in the
Lévy--Prokhorov metric. -/
theorem uniformEquicontinuous_occProbMeasure_of_continuous_distributionMeasuresCompacts
    {T : X → X} (hT : Continuous T)
    (hcont : Continuous (distributionMeasuresCompacts T)) :
    UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
      LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n)) := by
  rw [uniformEquicontinuous_occupationProbMeasure_iff]
  intro ε hε
  rcases isEmpty_or_nonempty X with hEmpty | _
  · exact ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩
  have hex_μ : ∀ x : X, ∃ μ : ProbabilityMeasure X,
      Ergodic T (μ : Measure X) ∧ IsGenericPoint T x μ := fun x ↦ by
    obtain ⟨μ, hErg, hgen⟩ :=
      exists_ergodic_forall_orbitClosure_isGenericPoint_of_isUniquelyErgodic hT
        (isUniquelyErgodic_orbitClosureRestrict_of_continuous_distributionMeasuresCompacts
          hT hcont x)
    exact ⟨μ, hErg, hgen x (mem_forwardOrbitClosure_self T x)⟩
  choose μ _ hμ_gen using hex_μ
  have hμ_cont : Continuous μ :=
    (continuous_iff_continuous_distributionMeasuresCompacts_of_isGenericPoint hμ_gen).mpr hcont
  choose Nx δx hδx_pos htail using fun x : X ↦
    exists_tail_levyProkhorovDist_lt_of_continuous_genericMeasure hT hμ_cont hμ_gen x (half_pos hε)
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (δx x))
    (fun x ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hδx_pos x)⟩)
  let c : {z // z ∈ s} → Set X := fun z ↦ Metric.ball z.1 (δx z.1)
  have hc_cov : (Set.univ : Set X) ⊆ ⋃ z : {z // z ∈ s}, c z := by
    intro x hx
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact mem_iUnion.mpr ⟨⟨z, hzs⟩, hxz⟩
  obtain ⟨δ₀, hδ₀, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ ↦ Metric.isOpen_ball) hc_cov
  let N : ℕ := s.sup Nx
  obtain ⟨δ₁, hδ₁, hpref⟩ := exists_prefix_levyProkhorovDist_lt hT N hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x y hxy n ↦ ?_⟩
  rcases lt_or_ge n N with hn_lt | hn_ge
  · exact hpref x y (hxy.trans_le (min_le_right _ _)) n hn_lt
  · obtain ⟨⟨z, hzs⟩, hball⟩ := hleb x (mem_univ x)
    have hzx : dist z x < δx z := by
      simpa [c, Metric.mem_ball, dist_comm] using hball (Metric.mem_ball_self hδ₀)
    have hzy : dist z y < δx z := by
      have hy_ball : y ∈ Metric.ball x δ₀ := by
        rw [Metric.mem_ball, dist_comm]
        exact hxy.trans_le (min_le_left _ _)
      simpa [c, Metric.mem_ball, dist_comm] using hball hy_ball
    have hn_z : Nx z ≤ n := (Finset.le_sup hzs).trans hn_ge
    have h1 := htail z x hzx n hn_z
    have h2 := htail z y hzy n hn_z
    rw [levyProkhorovDist_comm] at h1
    have htri := levyProkhorovDist_triangle
      (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
      (occupationProbMeasure (fun j ↦ T^[j] z) n : Measure X)
      (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X)
    linarith

private lemma exists_mem_distributionMeasures_levyProkhorovDist_le_of_forall_lt
    {T : X → X} {a b : X} {ε : ℝ} (hε : 0 < ε)
    (hall : ∀ n : ℕ,
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] a) n : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] b) n : Measure X) < ε / 6)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ distributionMeasures T a) :
    ∃ ν ∈ distributionMeasures T b,
      levyProkhorovDist (μ : Measure X) (ν : Measure X) ≤ ε / 2 := by
  obtain ⟨φ, hφ, hφ_lim⟩ := mem_distributionMeasures_iff_exists_strictMono.mp hμ
  obtain ⟨ν, ψ, hψ, hψ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] b) (φ k))
  have hν_mem : ν ∈ distributionMeasures T b :=
    mem_distributionMeasures_iff_exists_strictMono.mpr ⟨φ ∘ ψ, hφ.comp hψ, hψ_lim⟩
  have hLP_a : Tendsto (fun k ↦
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X)
        (μ : Measure X)) atTop (𝓝 0) :=
    tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure.mpr
      (hφ_lim.comp hψ.tendsto_atTop)
  have hLP_b : Tendsto (fun k ↦
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] b) (φ (ψ k)) : Measure X)
        (ν : Measure X)) atTop (𝓝 0) :=
    tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure.mpr hψ_lim
  have hsixth : 0 < ε / 6 := by positivity
  obtain ⟨k, hk1, hk2⟩ :=
    ((hLP_a.eventually (Iio_mem_nhds hsixth)).and
      (hLP_b.eventually (Iio_mem_nhds hsixth))).exists
  have hk3 := hall (φ (ψ k))
  refine ⟨ν, hν_mem, ?_⟩
  have ht1 := levyProkhorovDist_triangle (μ : Measure X)
    (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X) (ν : Measure X)
  have ht2 := levyProkhorovDist_triangle
    (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X)
    (occupationProbMeasure (fun j ↦ T^[j] b) (φ (ψ k)) : Measure X) (ν : Measure X)
  rw [levyProkhorovDist_comm (μ : Measure X)
    (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X)] at ht1
  linarith

/-- Uniform equicontinuity of the empirical occupation probability measure maps implies continuity
of `distributionMeasuresCompacts T`. -/
theorem continuous_distributionMeasuresCompacts_of_uniformEquicontinuous_occProbMeasure
    {T : X → X}
    (hequi : UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
      LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n))) :
    Continuous (distributionMeasuresCompacts T) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hδ_imp⟩ :=
    uniformEquicontinuous_occupationProbMeasure_iff.mp hequi (ε / 6) (by positivity)
  refine ⟨δ, hδ, fun y hyx ↦ ?_⟩
  have hxy : dist x y < δ := by rwa [dist_comm]
  rw [dist_distributionMeasuresCompacts_eq]
  refine (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨ν, hν, hdist⟩ :=
      exists_mem_distributionMeasures_levyProkhorovDist_le_of_forall_lt hε (hδ_imp y x hyx) hμ
    refine ⟨LevyProkhorov.ofMeasure ν, ⟨ν, hν, rfl⟩, ?_⟩
    rwa [LevyProkhorov.dist_probabilityMeasure_def]
  · rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨μ, hμ, hdist⟩ :=
      exists_mem_distributionMeasures_levyProkhorovDist_le_of_forall_lt hε (hδ_imp x y hxy) hν
    refine ⟨LevyProkhorov.ofMeasure μ, ⟨μ, hμ, rfl⟩, ?_⟩
    rwa [LevyProkhorov.dist_probabilityMeasure_def]

/-- If every orbit-closure restriction `(isClosedInvariant_forwardOrbitClosure hT x).restrict` is
uniquely ergodic and `distributionMeasuresCompacts T` is continuous, then there exists a
weak*-continuous assignment `μ : X → ProbabilityMeasure X` of ergodic probability measures such
that every point of `forwardOrbitClosure T x` is generic for `μ x`. -/
theorem exists_continuous_ergodic_isGenericPoint_of_orbitClosure_isUniquelyErgodic
    {T : X → X} (hT : Continuous T)
    (hUE : ∀ x : X, IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure hT x).restrict)
    (hcont : Continuous (distributionMeasuresCompacts T)) :
    ∃ μ : X → ProbabilityMeasure X,
      Continuous μ ∧ ∀ x : X, Ergodic T (μ x : Measure X) ∧
        ∀ z ∈ forwardOrbitClosure T x, IsGenericPoint T z (μ x) := by
  choose μ hμ_erg hμ_orb using fun x : X ↦
    exists_ergodic_forall_orbitClosure_isGenericPoint_of_isUniquelyErgodic hT (hUE x)
  have hμ_gen : ∀ x : X, IsGenericPoint T x (μ x) :=
    fun x ↦ hμ_orb x x (mem_forwardOrbitClosure_self T x)
  exact ⟨μ,
    (continuous_iff_continuous_distributionMeasuresCompacts_of_isGenericPoint hμ_gen).mpr hcont,
    fun x ↦ ⟨hμ_erg x, hμ_orb x⟩⟩

/-- Uniform equicontinuity of the empirical occupation probability measure maps implies unique
ergodicity of every orbit-closure restriction together with weak* continuity of the ergodic
generic-measure map `x ↦ μ x`. -/
theorem orbitClosureRestrict_isUniquelyErgodic_of_uniformEquicontinuous_occProbMeasure
    {T : X → X} (hT : Continuous T)
    (hequi : UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
      LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n))) :
    (∀ x : X, IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure hT x).restrict) ∧
      ∃ μ : X → ProbabilityMeasure X,
        Continuous μ ∧ ∀ x : X, Ergodic T (μ x : Measure X) ∧ IsGenericPoint T x (μ x) := by
  have hcont :=
    continuous_distributionMeasuresCompacts_of_uniformEquicontinuous_occProbMeasure hequi
  have hUE : ∀ x : X, IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure hT x).restrict :=
    isUniquelyErgodic_orbitClosureRestrict_of_continuous_distributionMeasuresCompacts hT hcont
  obtain ⟨μ, hμ_cont, hμ⟩ :=
    exists_continuous_ergodic_isGenericPoint_of_orbitClosure_isUniquelyErgodic hT hUE hcont
  exact ⟨hUE, μ, hμ_cont, fun x ↦ ⟨(hμ x).1, (hμ x).2 x (mem_forwardOrbitClosure_self T x)⟩⟩

/-- If every point `x : X` is generic for `μ x` and `μ : X → ProbabilityMeasure X` is weak*
continuous, then `(X, T)` is $\bar{E}$-continuous (`IsMeanOrbitalContinuous T`). -/
theorem isMeanOrbitalContinuous_of_exists_continuous_isGenericPoint
    {T : X → X} {μ : X → ProbabilityMeasure X}
    (hcont : Continuous μ) (hgen : ∀ x : X, IsGenericPoint T x (μ x)) :
    IsMeanOrbitalContinuous T := by
  have hcont_V : Continuous (distributionMeasuresCompacts T) :=
    (continuous_iff_continuous_distributionMeasuresCompacts_of_isGenericPoint hgen).mp hcont
  have huc_V : UniformContinuous (distributionMeasuresCompacts T) :=
    CompactSpace.uniformContinuous_of_continuous hcont_V
  rw [isMeanOrbitalContinuous_iff]
  intro ε hε
  obtain ⟨η, hη, hη_imp⟩ :=
    exists_meanOrbitalDist_le_of_isGenericPoint_of_dist_lt T (half_pos hε)
  obtain ⟨δ, hδ, hδ_imp⟩ := Metric.uniformContinuous_iff.mp huc_V η hη
  exact ⟨δ, hδ, fun x y hxy ↦
    (hη_imp x y ⟨μ x, hgen x⟩ (hδ_imp hxy)).trans_lt (half_lt_self hε)⟩

/-- Six-way equivalence between $\bar{E}$-continuity, Hausdorff continuity of distribution
measures, uniform equicontinuity of empirical occupation measures, orbit-closure unique ergodicity
with continuous generic measures, continuous ergodic generic measures, and continuous invariant
generic measures for a continuous map `T : X → X` on a compact metric Borel space. -/
theorem isMeanOrbitalContinuous_measure_tfae {T : X → X} (hT : Continuous T) :
    List.TFAE
      [ IsMeanOrbitalContinuous T,
        Continuous (distributionMeasuresCompacts T),
        UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
          LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n)),
        (∀ x : X, IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure hT x).restrict) ∧
          ∃ μ : X → ProbabilityMeasure X,
            Continuous μ ∧ ∀ x : X, Ergodic T (μ x : Measure X) ∧ IsGenericPoint T x (μ x),
        ∃ μ : X → ProbabilityMeasure X,
          Continuous μ ∧ ∀ x : X, Ergodic T (μ x : Measure X) ∧ IsGenericPoint T x (μ x),
        ∃ μ : X → ProbabilityMeasure X,
          Continuous μ ∧
            ∀ x : X,
              MeasurePreserving T (μ x : Measure X) (μ x : Measure X) ∧
                IsGenericPoint T x (μ x) ] := by
  tfae_have 1 → 2 := continuous_distributionMeasuresCompacts_of_isMeanOrbitalContinuous
  tfae_have 2 → 3 :=
    uniformEquicontinuous_occProbMeasure_of_continuous_distributionMeasuresCompacts hT
  tfae_have 3 → 4 :=
    orbitClosureRestrict_isUniquelyErgodic_of_uniformEquicontinuous_occProbMeasure hT
  tfae_have 4 → 5 := And.right
  tfae_have 5 → 6 := fun ⟨μ, hcont, hμ⟩ ↦
    ⟨μ, hcont, fun x ↦ ⟨(hμ x).1.toMeasurePreserving, (hμ x).2⟩⟩
  tfae_have 6 → 1 := fun ⟨μ, hcont, hμ⟩ ↦
    isMeanOrbitalContinuous_of_exists_continuous_isGenericPoint hcont fun x ↦ (hμ x).2
  tfae_finish

end OrbitClosureAndEquicontinuity

end Papers.arxiv_2303_11487

end
