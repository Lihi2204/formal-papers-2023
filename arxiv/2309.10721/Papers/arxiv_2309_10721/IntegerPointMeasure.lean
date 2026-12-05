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
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Integer-Valued Locally Finite Point Measures and Sorted-Atom Continuity

Subspace `IntegerPointMeasure K` of integer-valued locally finite measures on a
topological measurable space `K` with the subspace vague topology, measurable projection
`toIntegerPointMeasure`, Portmanteau transfer of weak convergence onto the
integer-valued subtype, and continuity of sorted-atom functionals (including minimum and maximum
atom evaluations) on compact metric Borel spaces (Resnick, *Extreme Values, Regular Variation,
and Point Processes*, Proposition 3.13).

## Main declarations

- `IntegerPointMeasure`, `IntegerPointMeasure.toLocallyFiniteMeasure`,
  `IntegerPointMeasure.totalMass`: integer-valued locally finite measure subtype,
  coercion, and total integer mass.
- `toIntegerPointMeasure`, `measurableSet_isIntegerValued`,
  `measurable_toIntegerPointMeasure`: Borel measurability of integer-valuedness and
  measurable projection from `LocallyFiniteMeasure K`.
- `tendstoInDistribution_integerPointMeasure`: weak convergence transfer onto
  `IntegerPointMeasure K` for almost surely integer-valued random point measures.
- `IntegerPointMeasure.atomsList`,
  `IntegerPointMeasure.atomsList_eq_sort_map_of_eq_sum_dirac`,
  `IntegerPointMeasure.tendsto_atomsList_of_tendsto`: sorted atom list by
  multiplicity and Resnick Proposition 3.13 sorted-atom continuity on compact metric Borel spaces.
- `IntegerPointMeasure.infAtom`, `IntegerPointMeasure.supAtom`,
  `IntegerPointMeasure.continuous_comp_atomsList`,
  `IntegerPointMeasure.continuous_inf_atom`,
  `IntegerPointMeasure.continuous_sup_atom`: vague continuity of sorted-atom
  functionals and minimum/maximum atom values.

## Source correspondence

Supports the point-measure continuity step in Section `\ref{sec:appl}` (Propositions
`\ref{prop:ranges}` and `\ref{prop:fixed_points_stats}`) of
`Cycles.tex` (`arXiv:2309.10721`).

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2309_10721

/-- Subtype of locally finite integer-valued measures on a topological measurable space `K`,
equipped with the subspace vague topology and its Borel $\sigma$-algebra. -/
def IntegerPointMeasure (K : Type*) [TopologicalSpace K] [MeasurableSpace K] : Type _ :=
  { μ : LocallyFiniteMeasure K // (μ : Measure K).IsIntegerValued }

namespace IntegerPointMeasure
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]

/-- Subspace topology on `IntegerPointMeasure K` induced from `LocallyFiniteMeasure K`. -/
instance instTopologicalSpace : TopologicalSpace (IntegerPointMeasure K) :=
  inferInstanceAs
    (TopologicalSpace { μ : LocallyFiniteMeasure K // (μ : Measure K).IsIntegerValued })

/-- Borel measurable space on `IntegerPointMeasure K`. -/
instance instMeasurableSpace : MeasurableSpace (IntegerPointMeasure K) :=
  borel (IntegerPointMeasure K)

/-- `IntegerPointMeasure K` carries its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace (IntegerPointMeasure K) := ⟨rfl⟩

/-- Forgetful coercion from `IntegerPointMeasure K` to `LocallyFiniteMeasure K`. -/
@[coe] def toLocallyFiniteMeasure (μ : IntegerPointMeasure K) : LocallyFiniteMeasure K := μ.1

/-- Canonical coercion from `IntegerPointMeasure K` to `LocallyFiniteMeasure K`. -/
instance instCoeOut : CoeOut (IntegerPointMeasure K) (LocallyFiniteMeasure K) :=
  ⟨toLocallyFiniteMeasure⟩

/-- Every `μ : IntegerPointMeasure K` is integer-valued as a measure on `K`. -/
theorem isIntegerValued (μ : IntegerPointMeasure K) : (μ.1 : Measure K).IsIntegerValued := μ.2

/-- Definitional unfolding of `IntegerPointMeasure.toLocallyFiniteMeasure`. -/
theorem toLocallyFiniteMeasure_def (μ : IntegerPointMeasure K) :
    μ.toLocallyFiniteMeasure = μ.1 := rfl

@[simp, grind =] theorem val_eq_toLocallyFiniteMeasure (μ : IntegerPointMeasure K) :
    μ.1 = (μ : LocallyFiniteMeasure K) := rfl

@[simp, norm_cast] theorem toLocallyFiniteMeasure_mk (μ : LocallyFiniteMeasure K)
    (h : (μ : Measure K).IsIntegerValued) :
    ((⟨μ, h⟩ : IntegerPointMeasure K) : LocallyFiniteMeasure K) = μ := rfl

/-- `IntegerPointMeasure.toLocallyFiniteMeasure` is injective. -/
theorem toLocallyFiniteMeasure_injective :
    Injective (toLocallyFiniteMeasure : IntegerPointMeasure K → LocallyFiniteMeasure K) :=
  Subtype.coe_injective

/-- Extensionality for `IntegerPointMeasure K` on measurable subsets of `K`. -/
@[ext] theorem ext {μ ν : IntegerPointMeasure K}
    (h : ∀ s : Set K, MeasurableSet s → (μ.1 : Measure K) s = (ν.1 : Measure K) s) : μ = ν :=
  toLocallyFiniteMeasure_injective (LocallyFiniteMeasure.ext h)

/-- Zero integer point measure. -/
instance instZero : Zero (IntegerPointMeasure K) := ⟨⟨0, Measure.isIntegerValued_zero⟩⟩

/-- Default `Inhabited` instance for `IntegerPointMeasure K`. -/
instance instInhabited : Inhabited (IntegerPointMeasure K) := ⟨0⟩

@[simp, norm_cast, grind =] theorem toLocallyFiniteMeasure_zero :
    ((0 : IntegerPointMeasure K) : LocallyFiniteMeasure K) = 0 := rfl

/-- Total integer mass `⌊((μ.1 : Measure K) Set.univ).toNNReal⌋₊` of an integer point measure. -/
def totalMass (μ : IntegerPointMeasure K) : ℕ := ⌊((μ.1 : Measure K) Set.univ).toNNReal⌋₊

/-- Definitional unfolding of `IntegerPointMeasure.totalMass`. -/
theorem totalMass_def (μ : IntegerPointMeasure K) :
    μ.totalMass = ⌊((μ.1 : Measure K) Set.univ).toNNReal⌋₊ := rfl

@[simp] theorem totalMass_zero : (0 : IntegerPointMeasure K).totalMass = 0 := by
  simp [totalMass_def]

/-- Coercion `IntegerPointMeasure K → LocallyFiniteMeasure K` is continuous. -/
@[fun_prop] theorem continuous_toLocallyFiniteMeasure :
    Continuous (toLocallyFiniteMeasure : IntegerPointMeasure K → LocallyFiniteMeasure K) :=
  continuous_subtype_val

/-- Coercion `IntegerPointMeasure K → LocallyFiniteMeasure K` is Borel measurable. -/
@[fun_prop] theorem measurable_toLocallyFiniteMeasure :
    Measurable (toLocallyFiniteMeasure : IntegerPointMeasure K → LocallyFiniteMeasure K) :=
  continuous_toLocallyFiniteMeasure.measurable

/-- Borel $\sigma$-algebra on `IntegerPointMeasure K` equals the pullback of the Borel
$\sigma$-algebra on `LocallyFiniteMeasure K`. -/
theorem borel_eq_comap_toLocallyFiniteMeasure :
    borel (IntegerPointMeasure K) = MeasurableSpace.comap
      (toLocallyFiniteMeasure : IntegerPointMeasure K → LocallyFiniteMeasure K) inferInstance := by
  have hind : IsInducing
      (toLocallyFiniteMeasure : IntegerPointMeasure K → LocallyFiniteMeasure K) := ⟨rfl⟩
  rw [hind.eq_induced, borel_comap, BorelSpace.measurable_eq (α := LocallyFiniteMeasure K)]

/-- Underlying-measure map `μ ↦ (μ.1 : Measure K)` on `IntegerPointMeasure K` is measurable on an
LCSC Hausdorff Borel space. -/
@[fun_prop] theorem measurable_toMeasure [SecondCountableTopology K] [LocallyCompactSpace K]
    [T2Space K] [BorelSpace K] :
    Measurable (fun μ : IntegerPointMeasure K ↦ (μ.1 : Measure K)) :=
  LocallyFiniteMeasure.measurable_toMeasure.comp measurable_toLocallyFiniteMeasure

end IntegerPointMeasure

section ToIntegerPointMeasure
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]

/-- Measurable projection from `LocallyFiniteMeasure K` to `IntegerPointMeasure K`, sending
non-integer-valued measures to `0`. -/
def toIntegerPointMeasure (μ : LocallyFiniteMeasure K) : IntegerPointMeasure K :=
  @dite _ ((μ : Measure K).IsIntegerValued) (Classical.propDecidable _)
    (fun h ↦ ⟨μ, h⟩) (fun _ ↦ 0)

/-- Definitional characterization of `toIntegerPointMeasure`. -/
theorem toIntegerPointMeasure_def (μ : LocallyFiniteMeasure K)
    [Decidable ((μ : Measure K).IsIntegerValued)] :
    toIntegerPointMeasure μ = if h : (μ : Measure K).IsIntegerValued then ⟨μ, h⟩ else 0 := by
  by_cases h : (μ : Measure K).IsIntegerValued
  · simp [toIntegerPointMeasure, h]; rfl
  · simp [toIntegerPointMeasure, h]

@[simp] theorem toIntegerPointMeasure_of_isIntegerValued (μ : LocallyFiniteMeasure K)
    (h : (μ : Measure K).IsIntegerValued) : toIntegerPointMeasure μ = ⟨μ, h⟩ := by
  simp [toIntegerPointMeasure, h]; rfl

/-- Non-integer-valued locally finite measures map to `0` under `toIntegerPointMeasure`. -/
theorem toIntegerPointMeasure_eq_zero {μ : LocallyFiniteMeasure K}
    (h : ¬ (μ : Measure K).IsIntegerValued) : toIntegerPointMeasure μ = 0 := by
  simp [toIntegerPointMeasure, h]

end ToIntegerPointMeasure

section MeasurabilityAndProjection

variable {K : Type*} [TopologicalSpace K] [SecondCountableTopology K]
  [LocallyCompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- On an LCSC Hausdorff Borel space `K`, the set of integer-valued measures in
`LocallyFiniteMeasure K` is Borel measurable. -/
theorem measurableSet_isIntegerValued :
    MeasurableSet { μ : LocallyFiniteMeasure K | (μ : Measure K).IsIntegerValued } := by
  obtain ⟨C, hC_count, hC_pi, hC_univ, hC_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := K)
  let E := CompactExhaustion.choice K
  have hC_meas : ∀ A ∈ C, MeasurableSet A := fun A hA ↦ by
    rw [hC_gen]; exact MeasurableSpace.measurableSet_generateFrom hA
  have heq : { μ : LocallyFiniteMeasure K | (μ : Measure K).IsIntegerValued } =
      ⋂ n : ℕ, ⋂ A ∈ C, { μ : LocallyFiniteMeasure K |
        (μ : Measure K) (A ∩ E n) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) } := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_range]
    refine ⟨fun hμ n A hA ↦ ?_, fun hμ ↦ Measure.isIntegerValued_of_restrict E.iUnion_eq fun n ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hμ.exists_eq_natCast
        ((hC_meas A hA).inter (E.isCompact n).isClosed.measurableSet)
        ((measure_mono inter_subset_right).trans_lt (E.isCompact n).measure_lt_top)
      exact ⟨m, hm.symm⟩
    · refine Measure.isIntegerValued_of_isPiSystem hC_gen hC_pi (fun A hA ↦ ?_) ?_
      · rw [Measure.restrict_apply (hC_meas A hA)]; obtain ⟨m, hm⟩ := hμ n A hA; exact ⟨m, hm.symm⟩
      · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        obtain ⟨m, hm⟩ := hμ n Set.univ hC_univ; rw [Set.univ_inter] at hm; exact ⟨m, hm.symm⟩
  rw [heq]; refine MeasurableSet.iInter fun n ↦ MeasurableSet.biInter hC_count fun A hA ↦ ?_
  exact ((Measure.measurable_coe ((hC_meas A hA).inter (E.isCompact n).isClosed.measurableSet)).comp
    LocallyFiniteMeasure.measurable_toMeasure) (Set.countable_range _).measurableSet

/-- Projection `toIntegerPointMeasure` is Borel measurable on an LCSC Hausdorff Borel space. -/
@[fun_prop] theorem measurable_toIntegerPointMeasure :
    Measurable (toIntegerPointMeasure : LocallyFiniteMeasure K → IntegerPointMeasure K) := by
  classical
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap toIntegerPointMeasure (borel (IntegerPointMeasure K)) ≤ _
  rw [IntegerPointMeasure.borel_eq_comap_toLocallyFiniteMeasure, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  have hfun : (IntegerPointMeasure.toLocallyFiniteMeasure ∘
        (toIntegerPointMeasure : LocallyFiniteMeasure K → IntegerPointMeasure K)) =
      fun μ : LocallyFiniteMeasure K ↦ if (μ : Measure K).IsIntegerValued then μ else 0 := by
    funext μ; by_cases h : (μ : Measure K).IsIntegerValued
    · simp [h]; rfl
    · simp [toIntegerPointMeasure_eq_zero h, h]
  rw [hfun]; exact Measurable.ite measurableSet_isIntegerValued measurable_id measurable_const

private lemma map_toIntegerPointMeasure_eq_of_ae {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {Y : Ω₀ → LocallyFiniteMeasure K}
    (hY : AEMeasurable Y P₀) (hY_int : ∀ᵐ ω ∂P₀, (Y ω : Measure K).IsIntegerValued)
    {G : Set (IntegerPointMeasure K)} {U : Set (LocallyFiniteMeasure K)}
    (hG : IsOpen G) (hU : IsOpen U) (hGU : Subtype.val ⁻¹' U = G) :
    (P₀.map (toIntegerPointMeasure ∘ Y) : Measure (IntegerPointMeasure K)) G =
      (P₀.map Y : Measure (LocallyFiniteMeasure K)) U := by
  have hae : AEMeasurable (toIntegerPointMeasure ∘ Y) P₀ :=
    measurable_toIntegerPointMeasure.comp_aemeasurable hY
  rw [Measure.map_apply_of_aemeasurable hae hG.measurableSet,
    Measure.map_apply_of_aemeasurable hY hU.measurableSet]
  refine measure_congr (hY_int.mono fun ω hω ↦ ?_)
  have hmem : ∀ ν : IntegerPointMeasure K, (ν ∈ G) ↔ (ν.1 ∈ U) := fun ν ↦ by
    change ν ∈ G ↔ ν ∈ (Subtype.val ⁻¹' U : Set {μ : LocallyFiniteMeasure K //
      (μ : Measure K).IsIntegerValued})
    rw [hGU]; exact Iff.rfl
  have hval : (toIntegerPointMeasure (Y ω)).1 = Y ω := by
    rw [toIntegerPointMeasure_of_isIntegerValued (Y ω) hω]
  change (toIntegerPointMeasure (Y ω) ∈ G) ↔ (Y ω ∈ U); rw [hmem, hval]

/-- Weak convergence in `LocallyFiniteMeasure K` of a.s. integer-valued random measures towards an
a.s. integer-valued limit transfers to `IntegerPointMeasure K` via Portmanteau on open sets of
the subtype. -/
theorem tendstoInDistribution_integerPointMeasure
    {ι Ω' : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → LocallyFiniteMeasure K} {Z : Ω' → LocallyFiniteMeasure K}
    (hlim : TendstoInDistribution X l Z μ μ')
    (hX_int : ∀ i, ∀ᵐ ω ∂(μ i), (X i ω : Measure K).IsIntegerValued)
    (hZ_int : ∀ᵐ ω ∂μ', (Z ω : Measure K).IsIntegerValued) :
    TendstoInDistribution (fun i ↦ toIntegerPointMeasure ∘ X i) l (toIntegerPointMeasure ∘ Z)
      μ μ' := by
  refine ⟨fun i ↦ measurable_toIntegerPointMeasure.comp_aemeasurable (hlim.forall_aemeasurable i),
    measurable_toIntegerPointMeasure.comp_aemeasurable hlim.aemeasurable_limit,
    tendsto_of_forall_isOpen_le_liminf' fun G hG ↦ ?_⟩
  obtain ⟨U, hU, hGU⟩ := isOpen_induced_iff.mp hG
  change ((μ'.map (toIntegerPointMeasure ∘ Z) : Measure (IntegerPointMeasure K)) G) ≤
    l.liminf fun i ↦ (((μ i).map (toIntegerPointMeasure ∘ X i) :
      Measure (IntegerPointMeasure K)) G)
  rw [map_toIntegerPointMeasure_eq_of_ae hlim.aemeasurable_limit hZ_int hG hU hGU]
  simp_rw [fun i ↦ map_toIntegerPointMeasure_eq_of_ae (hlim.forall_aemeasurable i)
    (hX_int i) hG hU hGU]
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim.tendsto hU

end MeasurabilityAndProjection

section CompactMetricAtoms

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Every locally finite integer-valued measure on a compact space is finite. -/
instance IntegerPointMeasure.instIsFiniteMeasure (μ : IntegerPointMeasure K) :
    IsFiniteMeasure (μ.1 : Measure K) := ⟨IsCompact.measure_lt_top isCompact_univ⟩

/-- Total extended mass `(μ.1 : Measure K) Set.univ` equals `(μ.totalMass : ℝ≥0∞)`. -/
theorem IntegerPointMeasure.measure_univ_eq_totalMass (μ : IntegerPointMeasure K) :
    (μ.1 : Measure K) Set.univ = (μ.totalMass : ℝ≥0∞) := by
  obtain ⟨m, hm⟩ := μ.2.exists_eq_natCast MeasurableSet.univ (measure_lt_top _ _)
  rw [IntegerPointMeasure.totalMass_def, hm, ENNReal.toNNReal_natCast, Nat.floor_natCast]

/-- Total real mass `(μ.1 : Measure K).real Set.univ` equals `(μ.totalMass : ℝ)`. -/
theorem IntegerPointMeasure.measureReal_univ_eq_totalMass (μ : IntegerPointMeasure K) :
    (μ.1 : Measure K).real Set.univ = (μ.totalMass : ℝ) := by
  rw [Measure.real, IntegerPointMeasure.measure_univ_eq_totalMass, ENNReal.toReal_natCast]

/-- On a compact metric Borel space `K`, the set of positive-mass singletons of an
`IntegerPointMeasure K` is finite. -/
theorem IntegerPointMeasure.finite_positiveSingletons (μ : IntegerPointMeasure K) :
    (μ.1 : Measure K).positiveSingletons.Finite := by
  by_contra hinf
  obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (μ.totalMass + 1)
  have hsum_eq : ∑ x ∈ S, (μ.1 : Measure K) {x} = (μ.1 : Measure K) (S : Set K) := by
    rw [← show (⋃ x ∈ S, ({x} : Set K)) = (S : Set K) by ext y; simp]
    exact (measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)).symm
  have hle_sum : ((S.card : ℕ) : ℝ≥0∞) ≤ ∑ x ∈ S, (μ.1 : Measure K) {x} :=
    calc ((S.card : ℕ) : ℝ≥0∞) = ∑ _x ∈ S, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ x ∈ S, (μ.1 : Measure K) {x} := Finset.sum_le_sum fun x hx ↦
          μ.2.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp (hS_sub hx))
  have hle_univ : ((μ.totalMass + 1 : ℕ) : ℝ≥0∞) ≤ (μ.totalMass : ℝ≥0∞) :=
    calc ((μ.totalMass + 1 : ℕ) : ℝ≥0∞) = ((S.card : ℕ) : ℝ≥0∞) := by rw [hS_card]
      _ ≤ (μ.1 : Measure K) (S : Set K) := hsum_eq ▸ hle_sum
      _ ≤ (μ.1 : Measure K) Set.univ := measure_mono (Set.subset_univ _)
      _ = (μ.totalMass : ℝ≥0∞) := μ.measure_univ_eq_totalMass
  have hle_nat : μ.totalMass + 1 ≤ μ.totalMass := Nat.cast_le.mp hle_univ; omega

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Finite Dirac decomposition of `μ : IntegerPointMeasure K` over its positive singletons. -/
theorem IntegerPointMeasure.eq_sum_smul_dirac (μ : IntegerPointMeasure K) :
    (μ.1 : Measure K) = ∑ u ∈ μ.finite_positiveSingletons.toFinset,
      (⌊((μ.1 : Measure K) {u}).toNNReal⌋₊ : ℝ≥0∞) • Measure.dirac u := by
  have : StandardBorelSpace K := inferInstance
  have hsum := μ.2.eq_sum_smul_dirac
  ext A hA; conv_lhs => rw [hsum, Measure.sum_apply _ hA]
  rw [finset_sum_measure_apply]
  let S := μ.finite_positiveSingletons.toFinset
  let eS : S ≃ (μ.1 : Measure K).positiveSingletons := Equiv.subtypeEquivRight fun x ↦ by simp [S]
  have hbi : (∑' x : (μ.1 : Measure K).positiveSingletons,
      ((μ.1 : Measure K) {(x : K)} • Measure.dirac (x : K)) A) =
      ∑ u ∈ S, ((μ.1 : Measure K) {u} • Measure.dirac u) A := by
    rw [← Equiv.tsum_eq eS (fun x ↦ ((μ.1 : Measure K) {(x : K)} • Measure.dirac (x : K)) A),
      tsum_fintype, ← Finset.sum_coe_sort S]; rfl
  rw [hbi]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  obtain ⟨m, hm⟩ := μ.2.exists_eq_natCast (measurableSet_singleton u) measure_singleton_lt_top
  simp only [smul_apply, smul_eq_mul]; rw [hm, ENNReal.toNNReal_natCast, Nat.floor_natCast]

/-- Sorted list of atom values `f u` of `μ : IntegerPointMeasure K`, repeated according to
their integer multiplicities `⌊(μ.1 {u}).toNNReal⌋₊` and sorted by `mergeSort (· ≤ ·)`. -/
def IntegerPointMeasure.atomsList (f : K → ℝ) (μ : IntegerPointMeasure K) : List ℝ :=
  (∑ u ∈ μ.finite_positiveSingletons.toFinset,
    Multiset.replicate ⌊((μ.1 : Measure K) {u}).toNNReal⌋₊ (f u)).sort (· ≤ ·)

private lemma flatMap_coe_multiset {α β : Type*} (t : Finset α) (g : α → List β) :
    ((t.toList.flatMap g : List β) : Multiset β) = ∑ a ∈ t, (g a : Multiset β) := by
  have hm : ∀ l : List α,
      ((l.flatMap g : List β) : Multiset β) = (l.map fun a ↦ (g a : Multiset β)).sum := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih => rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]
  rw [hm, show (t.toList.map fun a ↦ (g a : Multiset β)).sum =
      ((t.toList : Multiset α).map fun a ↦ (g a : Multiset β)).sum from by
    rw [Multiset.map_coe, Multiset.sum_coe], Finset.coe_toList, Finset.sum_eq_multiset_sum]

/-- Definitional `mergeSort` expansion of `IntegerPointMeasure.atomsList`. -/
theorem IntegerPointMeasure.atomsList_def (f : K → ℝ) (μ : IntegerPointMeasure K) :
    μ.atomsList f = ((μ.finite_positiveSingletons.toFinset.toList.flatMap fun u ↦
      List.replicate ⌊((μ.1 : Measure K) {u}).toNNReal⌋₊ (f u))).mergeSort (· ≤ ·) := by
  rw [IntegerPointMeasure.atomsList, ← Multiset.coe_sort]; congr 1; rw [flatMap_coe_multiset]; rfl

@[simp] theorem IntegerPointMeasure.atomsList_zero (f : K → ℝ) :
    (0 : IntegerPointMeasure K).atomsList f = [] := by
  rw [IntegerPointMeasure.atomsList]
  have hfin : (0 : IntegerPointMeasure K).finite_positiveSingletons.toFinset = (∅ : Finset K) := by
    ext x; simp [Set.Finite.mem_toFinset, Measure.mem_positiveSingletons_iff]
  rw [hfin, Finset.sum_empty, Multiset.sort_zero]

private lemma sum_multiset_eq_totalMass (μ : IntegerPointMeasure K) :
    ∑ y ∈ μ.finite_positiveSingletons.toFinset, ⌊((μ.1 : Measure K) {y}).toNNReal⌋₊ =
      μ.totalMass := by
  have htot := congrArg (fun ν : Measure K ↦ ν Set.univ) μ.eq_sum_smul_dirac
  rw [μ.measure_univ_eq_totalMass, finset_sum_measure_apply] at htot
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, ← Nat.cast_sum] at htot
  exact (Nat.cast_injective htot).symm

/-- Length of `μ.atomsList f` equals `μ.totalMass`. -/
theorem IntegerPointMeasure.length_atomsList (f : K → ℝ) (μ : IntegerPointMeasure K) :
    (μ.atomsList f).length = μ.totalMass := by
  rw [IntegerPointMeasure.atomsList, Multiset.length_sort, Multiset.card_sum]
  simp only [Multiset.card_replicate]; exact sum_multiset_eq_totalMass μ

/-- `μ.atomsList f` is sorted in nondecreasing order. -/
theorem IntegerPointMeasure.pairwise_atomsList (f : K → ℝ) (μ : IntegerPointMeasure K) :
    (μ.atomsList f).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)

/-- Membership in `μ.atomsList f` characterizes `f`-values of positive-mass singletons of `μ`. -/
theorem IntegerPointMeasure.mem_atomsList_iff (f : K → ℝ) (μ : IntegerPointMeasure K) (r : ℝ) :
    r ∈ μ.atomsList f ↔ ∃ u ∈ (μ.1 : Measure K).positiveSingletons, f u = r := by
  rw [IntegerPointMeasure.atomsList, Multiset.mem_sort, Multiset.mem_sum]
  refine ⟨fun ⟨u, hu, hmem⟩ ↦ ⟨u, μ.finite_positiveSingletons.mem_toFinset.mp hu,
      (Multiset.mem_replicate.mp hmem).2.symm⟩,
    fun ⟨u, hu, hfu⟩ ↦ ⟨u, μ.finite_positiveSingletons.mem_toFinset.mpr hu,
      Multiset.mem_replicate.mpr ⟨?_, hfu.symm⟩⟩⟩
  have h1 : (1 : ℝ≥0∞) ≤ (μ.1 : Measure K) {u} :=
    μ.2.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hu)
  obtain ⟨m, hm⟩ := μ.2.exists_eq_natCast (measurableSet_singleton u) measure_singleton_lt_top
  rw [hm] at h1; have hm1 : 1 ≤ m := by rw [← Nat.cast_le (α := ℝ≥0∞)]; simpa using h1
  rw [hm, ENNReal.toNNReal_natCast, Nat.floor_natCast]; exact Nat.one_le_iff_ne_zero.mp hm1

/-- For any finite Dirac sum `μ.1 = ∑ i ∈ s, LocallyFiniteMeasure.dirac (g i)`, `μ.atomsList f`
equals `(s.val.map (fun i ↦ f (g i))).sort (· ≤ ·)`. -/
theorem IntegerPointMeasure.atomsList_eq_sort_map_of_eq_sum_dirac
    {ι : Type*} (s : Finset ι) (g : ι → K) (f : K → ℝ) (μ : IntegerPointMeasure K)
    (hμ : μ.1 = ∑ i ∈ s, LocallyFiniteMeasure.dirac (g i)) :
    μ.atomsList f = (s.val.map (fun i ↦ f (g i))).sort (· ≤ ·) := by
  classical
  rw [IntegerPointMeasure.atomsList]; congr 1
  have hmeas_u (u : K) : (μ.1 : Measure K) {u} = (#(s.filter fun i ↦ g i = u) : ℝ≥0∞) := by
    rw [hμ, LocallyFiniteMeasure.toMeasure_sum, finset_sum_measure_apply]
    simp only [LocallyFiniteMeasure.toMeasure_dirac,
      Measure.dirac_apply' _ (measurableSet_singleton u), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : g i = u <;> simp [h]
  have hpos_eq : μ.finite_positiveSingletons.toFinset = s.image g := by
    ext u; rw [Set.Finite.mem_toFinset, Measure.mem_positiveSingletons_iff, hmeas_u,
      Nat.cast_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff, Finset.mem_image]
  ext r; rw [hpos_eq, Multiset.count_sum', Multiset.count_map]; simp only [Multiset.count_replicate]
  have hLHS : ∑ u ∈ s.image g, (if f u = r then ⌊((μ.1 : Measure K) {u}).toNNReal⌋₊ else 0) =
      ∑ u ∈ s.image g, if f u = r then #(s.filter fun i ↦ g i = u) else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by rw [hmeas_u u, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have hfilt : Multiset.filter (fun i ↦ r = f (g i)) s.val =
      (s.filter fun i ↦ f (g i) = r).val := by rw [Finset.filter_val]; congr 1; ext i; exact eq_comm
  have hRHS : (Multiset.filter (fun i ↦ r = f (g i)) s.val).card =
      #(s.filter fun i ↦ f (g i) = r) := by rw [hfilt, ← Finset.card_def]
  rw [hLHS, hRHS, Finset.card_filter]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image g) (g := g)
    (fun i hi ↦ Finset.mem_image_of_mem g hi)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.card_eq_sum_ones]; split_ifs with hfu
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2, hfu]
  · exact (Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2, hfu]).symm

private lemma countP_le_countP_of_forall {α : Type*} (l : List α) {p q : α → Bool}
    (hpq : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with | nil => simp | cons a t ih =>
    simp only [List.countP_cons]; have ih' := ih fun x hx ↦ hpq x (List.mem_cons_of_mem a hx)
    by_cases hp : p a = true
    · simp [hp, hpq a List.mem_cons_self hp, ih']
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      cases hq : q a <;> [simp [hpf, ih']; simp [hpf, Nat.le_succ_of_le ih']]

private lemma abs_getElem_sub_le_of_perm_pair {a b : List ℝ} {pairs : List (ℝ × ℝ)}
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·))
    (hp₁ : List.Perm (pairs.map Prod.fst) a) (hp₂ : List.Perm (pairs.map Prod.snd) b)
    {ε : ℝ} (hbound : ∀ p ∈ pairs, |p.1 - p.2| ≤ ε) :
    ∀ (j : ℕ) (hj₁ : j < a.length) (hj₂ : j < b.length), |a[j]'hj₁ - b[j]'hj₂| ≤ ε := by
  have half : ∀ {x y : List ℝ} {ps : List (ℝ × ℝ)},
      x.Pairwise (· ≤ ·) → y.Pairwise (· ≤ ·) → List.Perm (ps.map Prod.fst) x →
      List.Perm (ps.map Prod.snd) y → (∀ p ∈ ps, |p.1 - p.2| ≤ ε) →
      ∀ (j : ℕ) (hj₁ : j < x.length) (hj₂ : j < y.length), x[j]'hj₁ ≤ y[j]'hj₂ + ε := by
    intro x y ps hx hy hps₁ hps₂ hpb j hj₁ hj₂; by_contra hlt; push Not at hlt
    have hcx : x.countP (fun t ↦ decide (t < x[j]'hj₁)) ≤ j := by
      have hdz : (x.drop j).countP (fun t ↦ decide (t < x[j]'hj₁)) = 0 := by
        rw [List.countP_eq_zero]; intro t ht
        simp only [Bool.not_eq_true, decide_eq_false_iff_not, not_lt]
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
        rw [List.getElem_drop]; rw [List.length_drop] at hm
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hx j (j + m) hj₁ (by omega)
            (Nat.lt_add_of_pos_right hm0)
      calc x.countP (fun t ↦ decide (t < x[j]'hj₁))
          = (x.take j ++ x.drop j).countP (fun t ↦ decide (t < x[j]'hj₁)) := by
            rw [List.take_append_drop]
        _ = (x.take j).countP (fun t ↦ decide (t < x[j]'hj₁)) := by
            rw [List.countP_append, hdz, add_zero]
        _ ≤ (x.take j).length := List.countP_le_length
        _ = j := List.length_take_of_le hj₁.le
    have hcy : j + 1 ≤ y.countP (fun t ↦ decide (t ≤ y[j]'hj₂)) := by
      have hlen : (y.take (j + 1)).length = j + 1 := List.length_take_of_le hj₂
      have hta : (y.take (j + 1)).countP (fun t ↦ decide (t ≤ y[j]'hj₂)) =
          (y.take (j + 1)).length := by
        refine List.countP_eq_length.mpr fun t ht ↦ ?_; rw [decide_eq_true_eq]
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
        have hm' : m < j + 1 := lt_of_lt_of_le hm (List.length_take_le _ _)
        rw [List.getElem_take]; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm') with rfl | hmj
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hy m j (by omega) hj₂ hmj
      calc j + 1 = (y.take (j + 1)).countP (fun t ↦ decide (t ≤ y[j]'hj₂)) := by rw [hta, hlen]
        _ ≤ (y.take (j + 1) ++ y.drop (j + 1)).countP (fun t ↦ decide (t ≤ y[j]'hj₂)) := by
            rw [List.countP_append]; exact Nat.le_add_right _ _
        _ = y.countP (fun t ↦ decide (t ≤ y[j]'hj₂)) := by rw [List.take_append_drop]
    have hmono : ps.countP (fun p ↦ decide (p.2 ≤ y[j]'hj₂)) ≤
        ps.countP (fun p ↦ decide (p.1 < x[j]'hj₁)) :=
      countP_le_countP_of_forall ps fun p hp hpy ↦ by
        rw [decide_eq_true_eq] at hpy ⊢; linarith [(abs_sub_le_iff.mp (hpb p hp)).1]
    have h1 : y.countP (fun t ↦ decide (t ≤ y[j]'hj₂)) =
        ps.countP (fun p ↦ decide (p.2 ≤ y[j]'hj₂)) := by
      rw [← hps₂.countP_eq, List.countP_map]; rfl
    have h2 : x.countP (fun t ↦ decide (t < x[j]'hj₁)) =
        ps.countP (fun p ↦ decide (p.1 < x[j]'hj₁)) := by
      rw [← hps₁.countP_eq, List.countP_map]; rfl
    omega
  intro j hj₁ hj₂; rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (by linarith [half ha hb hp₁ hp₂ hbound j hj₁ hj₂]),
    sub_le_iff_le_add'.mpr (by
      have hswap₁ : List.Perm ((pairs.map Prod.swap).map Prod.fst) b := by
        simpa [List.map_map, Function.comp_def] using hp₂
      have hswap₂ : List.Perm ((pairs.map Prod.swap).map Prod.snd) a := by
        simpa [List.map_map, Function.comp_def] using hp₁
      have hswap_b : ∀ p ∈ pairs.map Prod.swap, |p.1 - p.2| ≤ ε := by
        rintro ⟨u, v⟩ hp; obtain ⟨⟨v', u'⟩, hp', heq⟩ := List.mem_map.mp hp
        cases heq; rw [abs_sub_comm]; exact hbound _ hp'
      linarith [half hb ha hswap₁ hswap₂ hswap_b j hj₂ hj₁])⟩

private lemma integral_eq_sum_of_eq_sum_smul_dirac (ν : IntegerPointMeasure K) (g : C_c(K, ℝ)) :
    ∫ u, g u ∂(ν.1 : Measure K) = ∑ u ∈ ν.finite_positiveSingletons.toFinset,
      (⌊((ν.1 : Measure K) {u}).toNNReal⌋₊ : ℝ) * g u := by
  classical
  have hsum_int : ∀ (S : Finset K) (w : K → ℝ≥0∞), (∀ u ∈ S, w u ≠ ∞) →
      ∫ u, (g : K → ℝ) u ∂(∑ u ∈ S, w u • Measure.dirac u) = ∑ u ∈ S, (w u).toReal * g u := by
    intro S w hw; induction S using Finset.induction_on with | empty => simp | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hwa : IsFiniteMeasure (w a • Measure.dirac a) := ⟨by
        simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
        exact (hw a (Finset.mem_insert_self a S)).lt_top⟩
      have hwS : IsFiniteMeasure (∑ u ∈ S, w u • Measure.dirac u) := ⟨by
        rw [finset_sum_measure_apply]; exact ENNReal.sum_lt_top.mpr fun u hu ↦ by
          simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
          exact (hw u (Finset.mem_insert_of_mem hu)).lt_top⟩
      change ∫ u, (fun x ↦ g x) u ∂(w a • Measure.dirac a + ∑ x ∈ S, w x • Measure.dirac x) = _
      rw [MeasureTheory.integral_add_measure g.integrable g.integrable,
        ih (fun u hu ↦ hw u (Finset.mem_insert_of_mem hu)), MeasureTheory.integral_smul_measure,
        MeasureTheory.integral_dirac' (g : K → ℝ) a g.continuous.stronglyMeasurable, smul_eq_mul]
  conv_lhs => rw [ν.eq_sum_smul_dirac]
  rw [hsum_int _ _ fun _ _ ↦ ENNReal.natCast_ne_top _]; exact Finset.sum_congr rfl fun u _ ↦ by simp

private lemma tendsto_totalMass_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → IntegerPointMeasure K} {μ : IntegerPointMeasure K} (hμ : Tendsto μs l (𝓝 μ)) :
    ∀ᶠ i in l, (μs i).totalMass = μ.totalMass := by
  have hμ_lf : Tendsto (fun i ↦ (μs i).1) l (𝓝 μ.1) :=
    (IntegerPointMeasure.continuous_toLocallyFiniteMeasure.tendsto μ).comp hμ
  let oneFun : C_c(K, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have h1 (ν : IntegerPointMeasure K) : ∫ x, oneFun x ∂(ν.1 : Measure K) = (ν.totalMass : ℝ) := by
    change ∫ _x, (1 : ℝ) ∂(ν.1 : Measure K) = _
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_one,
      IntegerPointMeasure.measureReal_univ_eq_totalMass]
  have ht := (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lf) oneFun
  simp_rw [h1] at ht; filter_upwards [Metric.tendsto_nhds.mp ht (1 / 2) (by norm_num)] with i hi
  rw [Real.dist_eq] at hi; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(abs_lt.mp hi).1, (by exact_mod_cast hlt : ((μs i).totalMass : ℝ) + 1 ≤ μ.totalMass)]
  · linarith [(abs_lt.mp hi).2, (by exact_mod_cast hgt : (μ.totalMass : ℝ) + 1 ≤ (μs i).totalMass)]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_ball_partition_data {f : K → ℝ} (hf : Continuous f) (S : Finset K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, (∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → δ₀ ≤ dist y₁ y₂) ∧
      ((S : Set K).PairwiseDisjoint fun y ↦ Metric.ball y (δ₀ / 2)) ∧
      (∀ y ∈ S, ∀ u ∈ Metric.ball y (δ₀ / 2), |f u - f y| ≤ ε) := by
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  let pairsS := S.offDiag
  let δ_sep : ℝ := if hne : pairsS.Nonempty then pairsS.inf' hne (fun p ↦ dist p.1 p.2) else 1
  have hδ_sep_pos : 0 < δ_sep := by
    dsimp only [δ_sep]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; exact fun p hp ↦ dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
    · exact zero_lt_one
  let δ₀ : ℝ := min δ₁ δ_sep
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ hδ_sep_pos
  have hδ₀_le_sep : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → δ₀ ≤ dist y₁ y₂ := fun y₁ hy₁ y₂ hy₂ hne ↦ by
    have hp : (y₁, y₂) ∈ pairsS := Finset.mem_offDiag.mpr ⟨hy₁, hy₂, hne⟩
    have hne_p : pairsS.Nonempty := ⟨(y₁, y₂), hp⟩
    calc δ₀ ≤ δ_sep := min_le_right δ₁ δ_sep
      _ = pairsS.inf' hne_p (fun p ↦ dist p.1 p.2) := dite_eq_left hne_p
      _ ≤ dist y₁ y₂ := Finset.inf'_le (fun p ↦ dist p.1 p.2) hp
  refine ⟨δ₀, hδ₀_pos, hδ₀_le_sep, fun y₁ hy₁ y₂ hy₂ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_,
    fun y _ u hu ↦ (huc ((Metric.mem_ball.mp hu).trans_le
      ((half_lt_self hδ₀_pos).le.trans (min_le_left δ₁ δ_sep)))).le⟩
  rw [Metric.mem_ball] at hu₁ hu₂
  linarith [dist_triangle y₁ u y₂, dist_comm y₁ u, hδ₀_le_sep y₁ hy₁ y₂ hy₂ hne]

private lemma atomsList_abs_sub_le_of_tent_bounds (μ ν : IntegerPointMeasure K) (f : K → ℝ)
    {ε δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hmass : ν.totalMass = μ.totalMass)
    (hdisj : (μ.finite_positiveSingletons.toFinset : Set K).PairwiseDisjoint
      fun y ↦ Metric.ball y (δ₀ / 2))
    (hclose : ∀ y ∈ μ.finite_positiveSingletons.toFinset,
      ∀ u ∈ Metric.ball y (δ₀ / 2), |f u - f y| ≤ ε)
    (htent : ∀ y ∈ μ.finite_positiveSingletons.toFinset,
      (⌊((μ.1 : Measure K) {y}).toNNReal⌋₊ : ℝ) - 1 / 2 <
        ∫ u, max 0 (1 - 2 * dist u y / δ₀) ∂(ν.1 : Measure K)) :
    ∀ (j : ℕ) (hj₁ : j < (ν.atomsList f).length) (hj₂ : j < (μ.atomsList f).length),
      |(ν.atomsList f)[j]'hj₁ - (μ.atomsList f)[j]'hj₂| ≤ ε := by
  classical
  let S := μ.finite_positiveSingletons.toFinset
  let m (η : IntegerPointMeasure K) (y : K) : ℕ := ⌊((η.1 : Measure K) {y}).toNNReal⌋₊
  let ballMass (y : K) : ℕ := ⌊(((ν.1 : Measure K) (Metric.ball y (δ₀ / 2))).toNNReal)⌋₊
  have hball_eq (y : K) : (ν.1 : Measure K) (Metric.ball y (δ₀ / 2)) = (ballMass y : ℝ≥0∞) := by
    obtain ⟨k, hk⟩ := ν.2.exists_eq_natCast Metric.isOpen_ball.measurableSet (measure_lt_top _ _)
    dsimp only [ballMass]; rw [hk, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have hle_ball (y : K) (hy : y ∈ S) : m μ y ≤ ballMass y := by
    let tent_y : C_c(K, ℝ) :=
      ⟨⟨fun u ↦ max 0 (1 - 2 * dist u y / δ₀), by fun_prop⟩, HasCompactSupport.of_compactSpace _⟩
    have hint_le : ∫ u, tent_y u ∂(ν.1 : Measure K) ≤
        (ν.1 : Measure K).real (Metric.ball y (δ₀ / 2)) := by
      rw [show (ν.1 : Measure K).real (Metric.ball y (δ₀ / 2)) =
          ∫ u, (Metric.ball y (δ₀ / 2)).indicator (fun _ ↦ (1 : ℝ)) u ∂(ν.1 : Measure K) from by
        rw [MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet,
          setIntegral_const, smul_eq_mul, mul_one]]
      refine MeasureTheory.integral_mono tent_y.integrable
        ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
          Metric.isOpen_ball.measurableSet) fun u ↦ ?_
      by_cases hu : u ∈ Metric.ball y (δ₀ / 2)
      · rw [Set.indicator_of_mem hu]; exact max_le zero_le_one (by
          linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            (dist_nonneg (x := u) (y := y))) hδ₀.le])
      · rw [Set.indicator_of_notMem hu]; rw [Metric.mem_ball, not_lt] at hu
        exact (max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hδ₀).mpr (by linarith)))).le
    have hlt : (m μ y : ℝ) - 1 / 2 < (ballMass y : ℝ) := by
      calc (m μ y : ℝ) - 1 / 2 < ∫ u, tent_y u ∂(ν.1 : Measure K) := htent y hy
        _ ≤ (ν.1 : Measure K).real (Metric.ball y (δ₀ / 2)) := hint_le
        _ = (ballMass y : ℝ) := by rw [Measure.real, hball_eq y, ENNReal.toReal_natCast]
    by_contra hnot; push Not at hnot
    linarith [(by exact_mod_cast hnot : (ballMass y : ℝ) + 1 ≤ m μ y)]
  have hsum_mu : ∑ y ∈ S, m μ y = μ.totalMass := sum_multiset_eq_totalMass μ
  have hsum_ball_le : ∑ y ∈ S, ballMass y ≤ μ.totalMass := Nat.cast_le.mp <| by
    calc ((∑ y ∈ S, ballMass y : ℕ) : ℝ≥0∞)
        = ∑ y ∈ S, (ν.1 : Measure K) (Metric.ball y (δ₀ / 2)) := by
          push_cast; exact Finset.sum_congr rfl fun y _ ↦ (hball_eq y).symm
      _ = (ν.1 : Measure K) (⋃ y ∈ S, Metric.ball y (δ₀ / 2)) :=
          (measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)).symm
      _ ≤ (ν.1 : Measure K) Set.univ := measure_mono (Set.subset_univ _)
      _ = (μ.totalMass : ℝ≥0∞) := by rw [ν.measure_univ_eq_totalMass, hmass]
  have hball_eq_mu (y : K) (hy : y ∈ S) : ballMass y = m μ y := by
    by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun z hz ↦ hle_ball z hz)
      ⟨y, hy, lt_of_le_of_ne (hle_ball y hy) (Ne.symm hne)⟩
    omega
  have hcompl_zero : (ν.1 : Measure K) (⋃ y ∈ S, Metric.ball y (δ₀ / 2))ᶜ = 0 := by
    have hunion_eq : (ν.1 : Measure K) (⋃ y ∈ S, Metric.ball y (δ₀ / 2)) =
        (ν.1 : Measure K) Set.univ := by
      rw [measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet),
        ν.measure_univ_eq_totalMass, hmass, ← hsum_mu]
      push_cast; exact Finset.sum_congr rfl fun y hy ↦ by rw [hball_eq y, hball_eq_mu y hy]
    have hmeas_U : MeasurableSet (⋃ y ∈ S, Metric.ball y (δ₀ / 2)) :=
      Finset.measurableSet_biUnion S fun _ _ ↦ Metric.isOpen_ball.measurableSet
    have hadd := measure_add_measure_compl (μ := (ν.1 : Measure K)) hmeas_U
    rw [hunion_eq] at hadd
    exact (ENNReal.add_left_inj (measure_ne_top (ν.1 : Measure K) Set.univ)).mp
      (by simpa using hadd)
  let S_i : Finset K := ν.finite_positiveSingletons.toFinset
  let U_i (y : K) : Finset K := S_i.filter (· ∈ Metric.ball y (δ₀ / 2))
  have hU_disj : (S : Set K).PairwiseDisjoint U_i := fun y₁ hy₁ y₂ hy₂ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ Set.disjoint_left.mp (hdisj hy₁ hy₂ hne)
      (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
  have hU_union : S.biUnion U_i = S_i := by
    ext u; rw [Finset.mem_biUnion]
    refine ⟨fun ⟨_, _, hu⟩ ↦ (Finset.mem_filter.mp hu).1, fun hu ↦ ?_⟩
    by_cases hmem : u ∈ ⋃ y ∈ S, Metric.ball y (δ₀ / 2)
    · obtain ⟨y, hy, huy⟩ := Set.mem_iUnion₂.mp hmem; exact ⟨y, hy, Finset.mem_filter.mpr ⟨hu, huy⟩⟩
    · exact False.elim ((Measure.mem_positiveSingletons_iff _ u).mp
        (ν.finite_positiveSingletons.mem_toFinset.mp hu)
          (measure_mono_null (Set.singleton_subset_iff.mpr hmem) hcompl_zero))
  have hU_sum (y : K) (hy : y ∈ S) : ∑ u ∈ U_i y, m ν u = m μ y := by
    have hmeas_b : (ν.1 : Measure K) (Metric.ball y (δ₀ / 2)) = ∑ u ∈ U_i y, (m ν u : ℝ≥0∞) := by
      conv_lhs => rw [ν.eq_sum_smul_dirac]
      rw [finset_sum_measure_apply]
      simp only [smul_apply, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
        Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
    rw [hball_eq y, hball_eq_mu y hy, ← Nat.cast_sum] at hmeas_b
    exact (Nat.cast_injective hmeas_b).symm
  let pairs_y (y : K) : List (ℝ × ℝ) :=
    ((U_i y).toList.flatMap fun u ↦ List.replicate (m ν u) (f u)).map (fun x ↦ (x, f y))
  let pairs : List (ℝ × ℝ) := S.toList.flatMap pairs_y
  have hp₁ : List.Perm (pairs.map Prod.fst) (ν.atomsList f) := by
    rw [← Multiset.coe_eq_coe, IntegerPointMeasure.atomsList, Multiset.sort_eq]
    dsimp only [pairs]; rw [List.map_flatMap]
    have hmap_fst' : (fun a ↦ List.map Prod.fst (pairs_y a)) =
        fun y ↦ (U_i y).toList.flatMap fun u ↦ List.replicate (m ν u) (f u) := funext fun y ↦ by
      simp [pairs_y, List.map_map, Function.comp_def]
    rw [hmap_fst', flatMap_coe_multiset]; simp_rw [flatMap_coe_multiset]
    change ∑ y ∈ S, ∑ u ∈ U_i y, Multiset.replicate (m ν u) (f u) =
      ∑ u ∈ S_i, Multiset.replicate (m ν u) (f u)
    rw [← hU_union, Finset.sum_biUnion hU_disj]
  have hp₂ : List.Perm (pairs.map Prod.snd) (μ.atomsList f) := by
    rw [← Multiset.coe_eq_coe, IntegerPointMeasure.atomsList, Multiset.sort_eq]
    dsimp only [pairs]; rw [List.map_flatMap, flatMap_coe_multiset]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hlen_l : ((U_i y).toList.flatMap fun u ↦ List.replicate (m ν u) (f u)).length = m μ y := by
      have hcard : (((U_i y).toList.flatMap fun u ↦
          List.replicate (m ν u) (f u) : List ℝ) : Multiset ℝ).card = m μ y := by
        rw [flatMap_coe_multiset, Multiset.card_sum]
        simpa [Multiset.card_replicate] using hU_sum y hy
      simpa using hcard
    change ((pairs_y y).map Prod.snd : Multiset ℝ) = Multiset.replicate (m μ y) (f y)
    rw [show (pairs_y y).map Prod.snd = List.replicate (m μ y) (f y) from by
      simp only [pairs_y, List.map_map, Function.comp_def, List.map_const', hlen_l]]; rfl
  have hbound : ∀ p ∈ pairs, |p.1 - p.2| ≤ ε := by
    rintro ⟨a, b⟩ hp; obtain ⟨y, hy_mem, hp_y⟩ := List.mem_flatMap.mp hp
    obtain ⟨z, hz_mem, hzy⟩ := List.mem_map.mp hp_y; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
    obtain ⟨u, hu_mem, hzu⟩ := List.mem_flatMap.mp hz_mem; rw [List.eq_of_mem_replicate hzu]
    exact hclose y (Finset.mem_toList.mp hy_mem) u
      (Finset.mem_filter.mp (Finset.mem_toList.mp hu_mem)).2
  exact abs_getElem_sub_le_of_perm_pair
    (ν.pairwise_atomsList f) (μ.pairwise_atomsList f) hp₁ hp₂ hbound

/-- Sorted-atom continuity under vague convergence: if `μs` converges vaguely to `μ` in
`IntegerPointMeasure K` on a compact metric Borel space `K`, and `f : K → ℝ` is continuous, then
eventually `(μs i).atomsList f` has the same length as `μ.atomsList f`, and for every `ε > 0`,
eventually corresponding sorted coordinates differ by at most `ε`. -/
theorem IntegerPointMeasure.tendsto_atomsList_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → IntegerPointMeasure K} {μ : IntegerPointMeasure K}
    {f : K → ℝ} (hf : Continuous f) (hμ : Tendsto μs l (𝓝 μ)) :
    (∀ᶠ i in l, ((μs i).atomsList f).length = (μ.atomsList f).length) ∧
    (∀ ε > 0, ∀ᶠ i in l, ∀ (j : ℕ) (hj₁ : j < ((μs i).atomsList f).length)
      (hj₂ : j < (μ.atomsList f).length),
      |((μs i).atomsList f)[j]'hj₁ - (μ.atomsList f)[j]'hj₂| ≤ ε) := by
  classical
  have hμ_lf : Tendsto (fun i ↦ (μs i).1) l (𝓝 μ.1) :=
    (IntegerPointMeasure.continuous_toLocallyFiniteMeasure.tendsto μ).comp hμ
  have hmass_eq := tendsto_totalMass_of_tendsto hμ
  have hlen : ∀ᶠ i in l, ((μs i).atomsList f).length = (μ.atomsList f).length := by
    filter_upwards [hmass_eq] with i hi
    rw [IntegerPointMeasure.length_atomsList, IntegerPointMeasure.length_atomsList, hi]
  refine ⟨hlen, fun ε hε ↦ ?_⟩
  by_cases hm0 : μ.totalMass = 0
  · filter_upwards [hlen] with i _ j _ hj₂
    rw [IntegerPointMeasure.length_atomsList, hm0] at hj₂; omega
  · let S : Finset K := μ.finite_positiveSingletons.toFinset
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le_sep, hdisj_balls, hclose⟩ := exists_ball_partition_data hf S hε
    let tent (y : K) : C_c(K, ℝ) :=
      ⟨⟨fun u ↦ max 0 (1 - 2 * dist u y / δ₀), by fun_prop⟩, HasCompactSupport.of_compactSpace _⟩
    have htent_zero {y u : K} (hu : u ∉ Metric.ball y (δ₀ / 2)) : tent y u = 0 := by
      rw [Metric.mem_ball, not_lt] at hu
      have h1 : 1 ≤ 2 * dist u y / δ₀ := (le_div_iff₀ hδ₀_pos).mpr (by linarith)
      change max 0 (1 - 2 * dist u y / δ₀) = 0; exact max_eq_left (sub_nonpos.mpr h1)
    have hint_mu (y : K) (hy : y ∈ S) :
        ∫ u, tent y u ∂(μ.1 : Measure K) = (⌊((μ.1 : Measure K) {y}).toNNReal⌋₊ : ℝ) := by
      rw [integral_eq_sum_of_eq_sum_smul_dirac μ (tent y), Finset.sum_eq_single y]
      · have hself : tent y y = 1 := by change max 0 (1 - 2 * dist y y / δ₀) = 1; simp
        simp [hself]
      · intro z hz hzy; simp [htent_zero (by
          rw [Metric.mem_ball, not_lt]
          exact (half_lt_self hδ₀_pos).le.trans (hδ₀_le_sep z hz y hy hzy))]
      · exact fun hy_not ↦ False.elim (hy_not hy)
    have htend_all : ∀ᶠ i in l, ∀ y ∈ S,
        (⌊((μ.1 : Measure K) {y}).toNNReal⌋₊ : ℝ) - 1 / 2 <
          ∫ u, tent y u ∂((μs i).1 : Measure K) :=
      (Finset.eventually_all S).mpr fun y hy ↦ by
        have ht := (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lf) (tent y)
        rw [hint_mu y hy] at ht; exact ht.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hmass_eq, htend_all] with i hi_mass hi_tent
    exact atomsList_abs_sub_le_of_tent_bounds μ (μs i) f hδ₀_pos hi_mass
      hdisj_balls hclose hi_tent

/-- Minimum `f`-atom value of an integer point measure on a compact metric Borel space `K`,
returning `d₀` when `μ.totalMass = 0`. -/
def IntegerPointMeasure.infAtom (f : K → ℝ) (d₀ : ℝ) (μ : IntegerPointMeasure K) : ℝ :=
  if h : 0 < (μ.atomsList f).length then (μ.atomsList f)[0]'h else d₀

/-- Definitional unfolding of `IntegerPointMeasure.infAtom`. -/
theorem IntegerPointMeasure.infAtom_def (f : K → ℝ) (d₀ : ℝ) (μ : IntegerPointMeasure K) :
    μ.infAtom f d₀ = if h : 0 < (μ.atomsList f).length then (μ.atomsList f)[0]'h else d₀ := rfl

@[simp] theorem IntegerPointMeasure.infAtom_zero (f : K → ℝ) (d₀ : ℝ) :
    (0 : IntegerPointMeasure K).infAtom f d₀ = d₀ := by simp [IntegerPointMeasure.infAtom_def]

/-- When `μ.totalMass = 0`, `μ.infAtom f d₀` equals `d₀`. -/
theorem IntegerPointMeasure.infAtom_eq_of_totalMass_eq_zero (f : K → ℝ) (d₀ : ℝ)
    {μ : IntegerPointMeasure K} (h : μ.totalMass = 0) : μ.infAtom f d₀ = d₀ :=
  IntegerPointMeasure.infAtom_def f d₀ μ ▸ dite_eq_right
    (by rw [IntegerPointMeasure.length_atomsList, h]; exact Nat.lt_irrefl 0)

/-- When `0 < μ.totalMass`, `μ.infAtom f d₀` equals
`sInf (f '' (μ.1 : Measure K).positiveSingletons)`. -/
theorem IntegerPointMeasure.infAtom_eq_sInf (f : K → ℝ) (d₀ : ℝ)
    {μ : IntegerPointMeasure K} (h : 0 < μ.totalMass) :
    μ.infAtom f d₀ = sInf (f '' (μ.1 : Measure K).positiveSingletons) := by
  have hlen : 0 < (μ.atomsList f).length := by rwa [IntegerPointMeasure.length_atomsList]
  rw [IntegerPointMeasure.infAtom_def, dite_eq_left hlen]
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := (μ.mem_atomsList_iff f _).mp (List.getElem_mem hlen)
  refine le_antisymm ?_ (csInf_le (μ.finite_positiveSingletons.image f).bddBelow ⟨u₀, hu₀, hu₀_eq⟩)
  refine le_csInf ⟨f u₀, u₀, hu₀, rfl⟩ ?_; rintro r ⟨u, hu, rfl⟩
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp ((μ.mem_atomsList_iff f (f u)).mpr ⟨u, hu, rfl⟩)
  rw [← hj_eq]; rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (μ.pairwise_atomsList f) 0 j hlen hj hj0

/-- Maximum `f`-atom value of an integer point measure on a compact metric Borel space `K`,
returning `d₀` when `μ.totalMass = 0`. -/
def IntegerPointMeasure.supAtom (f : K → ℝ) (d₀ : ℝ) (μ : IntegerPointMeasure K) : ℝ :=
  if h : 0 < (μ.atomsList f).length then
    (μ.atomsList f)[(μ.atomsList f).length - 1]'(Nat.sub_lt h zero_lt_one) else d₀

/-- Definitional unfolding of `IntegerPointMeasure.supAtom`. -/
theorem IntegerPointMeasure.supAtom_def (f : K → ℝ) (d₀ : ℝ) (μ : IntegerPointMeasure K) :
    μ.supAtom f d₀ = if h : 0 < (μ.atomsList f).length then
      (μ.atomsList f)[(μ.atomsList f).length - 1]'(Nat.sub_lt h zero_lt_one) else d₀ := rfl

@[simp] theorem IntegerPointMeasure.supAtom_zero (f : K → ℝ) (d₀ : ℝ) :
    (0 : IntegerPointMeasure K).supAtom f d₀ = d₀ := by simp [IntegerPointMeasure.supAtom_def]

/-- When `μ.totalMass = 0`, `μ.supAtom f d₀` equals `d₀`. -/
theorem IntegerPointMeasure.supAtom_eq_of_totalMass_eq_zero (f : K → ℝ) (d₀ : ℝ)
    {μ : IntegerPointMeasure K} (h : μ.totalMass = 0) : μ.supAtom f d₀ = d₀ :=
  IntegerPointMeasure.supAtom_def f d₀ μ ▸ dite_eq_right
    (by rw [IntegerPointMeasure.length_atomsList, h]; exact Nat.lt_irrefl 0)

/-- When `0 < μ.totalMass`, `μ.supAtom f d₀` equals
`sSup (f '' (μ.1 : Measure K).positiveSingletons)`. -/
theorem IntegerPointMeasure.supAtom_eq_sSup (f : K → ℝ) (d₀ : ℝ)
    {μ : IntegerPointMeasure K} (h : 0 < μ.totalMass) :
    μ.supAtom f d₀ = sSup (f '' (μ.1 : Measure K).positiveSingletons) := by
  have hlen : 0 < (μ.atomsList f).length := by rwa [IntegerPointMeasure.length_atomsList]
  rw [IntegerPointMeasure.supAtom_def, dite_eq_left hlen]
  have hidx : (μ.atomsList f).length - 1 < (μ.atomsList f).length := Nat.sub_lt hlen zero_lt_one
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := (μ.mem_atomsList_iff f _).mp (List.getElem_mem hidx)
  refine le_antisymm (le_csSup (μ.finite_positiveSingletons.image f).bddAbove ⟨u₀, hu₀, hu₀_eq⟩) ?_
  refine csSup_le ⟨f u₀, u₀, hu₀, rfl⟩ ?_; rintro r ⟨u, hu, rfl⟩
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp ((μ.mem_atomsList_iff f (f u)).mpr ⟨u, hu, rfl⟩)
  rw [← hj_eq]; rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with hjeq | hjlt
  · simp [hjeq]
  · exact List.pairwise_iff_getElem.mp (μ.pairwise_atomsList f) j
      ((μ.atomsList f).length - 1) hj hidx hjlt

/-- General continuity criterion for sorted-atom functionals `g (μ.atomsList f)` on
`IntegerPointMeasure K`. -/
theorem IntegerPointMeasure.continuous_comp_atomsList {β : Type*} [TopologicalSpace β]
    {f : K → ℝ} (hf : Continuous f) {g : List ℝ → β}
    (hg : ∀ l₀ : List ℝ, l₀.Pairwise (· ≤ ·) → ∀ V ∈ 𝓝 (g l₀), ∃ ε > 0, ∀ l : List ℝ,
      l.Pairwise (· ≤ ·) → l.length = l₀.length →
      (∀ (j : ℕ) (hj₁ : j < l.length) (hj₂ : j < l₀.length), |l[j]'hj₁ - l₀[j]'hj₂| ≤ ε) →
      g l ∈ V) :
    Continuous (fun μ : IntegerPointMeasure K ↦ g (μ.atomsList f)) := by
  rw [continuous_iff_continuousAt]; intro μ V hV; rw [Filter.mem_map]
  obtain ⟨ε, hε, hV_ball⟩ := hg (μ.atomsList f) (μ.pairwise_atomsList f) V hV
  obtain ⟨hlen, hclose⟩ := IntegerPointMeasure.tendsto_atomsList_of_tendsto (l := 𝓝 μ)
    (μs := id) hf tendsto_id
  filter_upwards [hlen, hclose ε hε] with ν hlen_ν hclose_ν
  exact hV_ball (ν.atomsList f) (ν.pairwise_atomsList f) hlen_ν hclose_ν

/-- Vague continuity of the minimum-atom functional `μ ↦ μ.infAtom f d₀` on
`IntegerPointMeasure K` for continuous `f : K → ℝ`. -/
@[fun_prop] theorem IntegerPointMeasure.continuous_inf_atom {f : K → ℝ} (hf : Continuous f)
    (d₀ : ℝ) : Continuous (fun μ : IntegerPointMeasure K ↦ μ.infAtom f d₀) := by
  let g : List ℝ → ℝ := fun l ↦ if h : 0 < l.length then l[0]'h else d₀
  change Continuous (fun μ : IntegerPointMeasure K ↦ g (μ.atomsList f))
  refine IntegerPointMeasure.continuous_comp_atomsList hf fun l₀ _ V hV ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε / 2, half_pos hε, fun l _ hlen hclose ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]; by_cases h0 : 0 < l₀.length
  · have hl : 0 < l.length := by omega
    simp only [g, dite_eq_left h0, dite_eq_left hl]
    exact (hclose 0 hl h0).trans_lt (half_lt_self hε)
  · have hl : ¬ 0 < l.length := by omega
    simp only [g, dite_eq_right h0, dite_eq_right hl, sub_self, abs_zero]; exact hε

/-- Vague continuity of the maximum-atom functional `μ ↦ μ.supAtom f d₀` on
`IntegerPointMeasure K` for continuous `f : K → ℝ`. -/
@[fun_prop] theorem IntegerPointMeasure.continuous_sup_atom {f : K → ℝ} (hf : Continuous f)
    (d₀ : ℝ) : Continuous (fun μ : IntegerPointMeasure K ↦ μ.supAtom f d₀) := by
  let g : List ℝ → ℝ := fun l ↦
    if h : 0 < l.length then l[l.length - 1]'(Nat.sub_lt h zero_lt_one) else d₀
  change Continuous (fun μ : IntegerPointMeasure K ↦ g (μ.atomsList f))
  refine IntegerPointMeasure.continuous_comp_atomsList hf fun l₀ _ V hV ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε / 2, half_pos hε, fun l _ hlen hclose ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]; by_cases h0 : 0 < l₀.length
  · have hl : 0 < l.length := by omega
    simp only [g, dite_eq_left h0, dite_eq_left hl]
    have hclose' := hclose (l.length - 1) (Nat.sub_lt hl zero_lt_one) (by omega)
    have hid : l.length - 1 = l₀.length - 1 := by omega
    convert hclose'.trans_lt (half_lt_self hε) using 3; simp [hid]
  · have hl : ¬ 0 < l.length := by omega
    simp only [g, dite_eq_right h0, dite_eq_right hl, sub_self, abs_zero]; exact hε

end CompactMetricAtoms
end Papers.arxiv_2309_10721
