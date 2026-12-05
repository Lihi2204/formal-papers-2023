module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
László Lovász, "The matroid of a graphing", arXiv:2311.03868, https://arxiv.org/abs/2311.03868
(J. Combin. Theory Ser. B, 2024, https://doi.org/10.1016/j.jctb.2024.08.001). Original paper
copyright (c) 2023–2024 László Lovász, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2311_03868.BorelPartitions

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Re-randomization Along Borel Partitions

This module formalizes re-randomization along a partition `P : Setoid J` on a measurable or
standard Borel space, the associated Markov kernel `Papers.arxiv_2311_03868.rerandKernel`, and
the re-randomizing property `Papers.arxiv_2311_03868.HasRerandomizingProperty` for a measure
`π : Measure J`.

## Main declarations

- `Papers.arxiv_2311_03868.rerandMeasure`,
  `Papers.arxiv_2311_03868.isProbabilityMeasure_rerandMeasure`,
  `Papers.arxiv_2311_03868.rerandKernel`,
  `Papers.arxiv_2311_03868.isMarkovKernel_rerandKernel`,
  `Papers.arxiv_2311_03868.IsBorelPartition.measurable_rerandMeasure_apply`:
  the re-randomization probability measure (uniform on finite classes, Dirac on infinite classes)
  and its Markov kernel for a Borel partition on a standard Borel space, together with evaluation,
  Lebesgue integration, and Bochner integration formulas.
- `Papers.arxiv_2311_03868.HasRerandomizingProperty`,
  `Papers.arxiv_2311_03868.hasRerandomizingProperty_iff_comp_eq`,
  `Papers.arxiv_2311_03868.hasRerandomizingProperty_bot`,
  `Papers.arxiv_2311_03868.hasRerandomizingProperty_of_finite_uniform`,
  `Papers.arxiv_2311_03868.HasRerandomizingProperty.lintegral_rerandMeasure_eq`,
  `Papers.arxiv_2311_03868.HasRerandomizingProperty.integral_rerandMeasure_eq`:
  the re-randomizing property, its equivalence with kernel invariance
  `(rerandKernel P hP) ∘ₘ π = π`, basic examples, and preservation of Lebesgue and Bochner
  integrals.
- `Papers.arxiv_2311_03868.integral_eq_zero_of_hasRerandomizingProperty`:
  vanishing of the integral of any integrable function that vanishes on infinite classes and has
  zero sum on every finite class.
- `Papers.arxiv_2311_03868.unitIntervalProbMeasure`,
  `Papers.arxiv_2311_03868.unitIntervalPairPartition`,
  `Papers.arxiv_2311_03868.isBorelPartition_unitIntervalPairPartition`,
  `Papers.arxiv_2311_03868.unitIntervalProbMeasure_lt_one_third`,
  `Papers.arxiv_2311_03868.lintegral_rerandMeasure_unitIntervalPairPartition_lt_one_third`,
  `Papers.arxiv_2311_03868.not_hasRerandomizingProperty_unitIntervalPairPartition`:
  concrete Borel partition of $[0, 1]$ with restricted Lebesgue measure failing the re-randomizing
  property.
- `Papers.arxiv_2311_03868.hasRerandomizingProperty_of_split_finite`:
  splitting finite classes of a Borel partition preserves the re-randomizing property.
- `Papers.arxiv_2311_03868.hasRerandomizingProperty_sup`:
  the join `P ⊔ Q` of two Borel partitions with the re-randomizing property also has the
  re-randomizing property.

## Source correspondence

Formalizes Section 2.2 ("Re-randomization") of László Lovász, "The matroid of a graphing"
(`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024):

- `LEM:RRAND-INT`: `Papers.arxiv_2311_03868.integral_eq_zero_of_hasRerandomizingProperty`.
- `EXA:NOT-RERAND`: `Papers.arxiv_2311_03868.unitIntervalProbMeasure`,
  `Papers.arxiv_2311_03868.unitIntervalPairPartition`,
  `Papers.arxiv_2311_03868.isBorelPartition_unitIntervalPairPartition`,
  `Papers.arxiv_2311_03868.unitIntervalProbMeasure_lt_one_third`,
  `Papers.arxiv_2311_03868.lintegral_rerandMeasure_unitIntervalPairPartition_lt_one_third`,
  `Papers.arxiv_2311_03868.not_hasRerandomizingProperty_unitIntervalPairPartition`.
- `LEM:REFINE-RESAMPLE`: `Papers.arxiv_2311_03868.hasRerandomizingProperty_of_split_finite`.
- `LEM:LOR-RESAMPLE`: `Papers.arxiv_2311_03868.hasRerandomizingProperty_sup`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2311_03868

/-! ### Re-randomization measure and Markov kernel -/

section RerandBasic

variable {J : Type*} [MeasurableSpace J]

/-- The re-randomization distribution `P.rerandMeasure x` at `x : J` along a partition
`P : Setoid J`: the uniform distribution on `P.equivClass x` when `P.equivClass x` is finite, and
the Dirac measure at `x` when `P.equivClass x` is infinite. -/
noncomputable def rerandMeasure (P : Setoid J) (x : J) : Measure J :=
  @ite _ (equivClass P x).Finite (Classical.propDecidable _)
    (((equivClass P x).ncard : ℝ≥0∞)⁻¹ • Measure.count.restrict (equivClass P x))
    (Measure.dirac x)

theorem rerandMeasure_def (P : Setoid J) (x : J) :
    rerandMeasure P x =
      @ite _ (equivClass P x).Finite (Classical.propDecidable _)
        (((equivClass P x).ncard : ℝ≥0∞)⁻¹ • Measure.count.restrict (equivClass P x))
        (Measure.dirac x) := rfl

/-- On a finite equivalence class, `P.rerandMeasure x` is the normalized counting measure on
`P.equivClass x`. -/
theorem rerandMeasure_of_finite {P : Setoid J} {x : J} (hx : (equivClass P x).Finite) :
    rerandMeasure P x =
      ((equivClass P x).ncard : ℝ≥0∞)⁻¹ • Measure.count.restrict (equivClass P x) := by
  simp [rerandMeasure_def, hx]

/-- On an infinite equivalence class, `P.rerandMeasure x` is the Dirac measure at `x`. -/
theorem rerandMeasure_of_infinite {P : Setoid J} {x : J} (hx : (equivClass P x).Infinite) :
    rerandMeasure P x = Measure.dirac x := by
  simp [rerandMeasure_def, hx.not_finite]

/-- Points in the same finite equivalence class induce the same re-randomization measure. -/
theorem rerandMeasure_eq_of_rel {P : Setoid J} {x y : J} (hx : (equivClass P x).Finite)
    (hxy : P x y) : rerandMeasure P x = rerandMeasure P y := by
  have hcls : equivClass P x = equivClass P y := equivClass_eq_iff.mpr hxy
  rw [rerandMeasure_of_finite hx, rerandMeasure_of_finite (hcls ▸ hx), hcls]

end RerandBasic

section RerandMeasurableSingleton

variable {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]

private lemma count_restrict_eq_sum_dirac {s : Set J} (hs : s.Finite) :
    Measure.count.restrict s = ∑ y ∈ hs.toFinset, Measure.dirac y := by
  classical
  ext A hA
  rw [Measure.restrict_apply' hs.measurableSet, sum_apply]
  have hinter : (A ∩ s).Finite := hs.subset Set.inter_subset_right
  rw [Measure.count_apply_finite _ hinter]
  have hcard :
      ∑ y ∈ hs.toFinset, Measure.dirac y A = ∑ y ∈ hs.toFinset with y ∈ A, (1 : ℝ≥0∞) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.dirac_apply' y hA, Set.indicator_apply]
    simp
  rw [hcard, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext y; simp [Set.mem_inter_iff, and_comm]

@[simp, grind =]
theorem rerandMeasure_apply_of_finite {P : Setoid J} {x : J} (hx : (equivClass P x).Finite)
    (A : Set J) :
    rerandMeasure P x A =
      ((equivClass P x ∩ A).ncard : ℝ≥0∞) / ((equivClass P x).ncard : ℝ≥0∞) := by
  have hinter : (equivClass P x ∩ A).Finite := hx.subset Set.inter_subset_left
  rw [rerandMeasure_of_finite hx, smul_apply, smul_eq_mul,
    Measure.restrict_apply' hx.measurableSet, Set.inter_comm A,
    Measure.count_apply_finite _ hinter, ← Set.ncard_eq_toFinset_card _ hinter,
    div_eq_mul_inv, mul_comm]

@[simp, grind =]
theorem rerandMeasure_apply_of_infinite {P : Setoid J} {x : J} (hx : (equivClass P x).Infinite)
    (A : Set J) : rerandMeasure P x A = A.indicator 1 x := by
  rw [rerandMeasure_of_infinite hx, Measure.dirac_apply x A]

/-- For every partition `P` on a measurable space with measurable singletons, `P.rerandMeasure x`
is a probability measure. -/
instance isProbabilityMeasure_rerandMeasure (P : Setoid J) (x : J) :
    IsProbabilityMeasure (rerandMeasure P x) := by
  refine ⟨?_⟩
  by_cases hx : (equivClass P x).Finite
  · rw [rerandMeasure_apply_of_finite hx, Set.inter_univ]
    have hpos : 0 < (equivClass P x).ncard := (Set.ncard_pos hx).mpr (equivClass_nonempty P x)
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)
  · rw [rerandMeasure_apply_of_infinite hx]; simp

/-- Lebesgue integral against `P.rerandMeasure x` on a finite equivalence class is the uniform
average over `hx.toFinset`. -/
theorem lintegral_rerandMeasure_of_finite {P : Setoid J} {x : J} (hx : (equivClass P x).Finite)
    (f : J → ℝ≥0∞) :
    ∫⁻ y, f y ∂rerandMeasure P x =
      ((equivClass P x).ncard : ℝ≥0∞)⁻¹ * ∑ y ∈ hx.toFinset, f y := by
  rw [rerandMeasure_of_finite hx, lintegral_smul_measure, smul_eq_mul,
    count_restrict_eq_sum_dirac hx, lintegral_finsetSum_measure]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ lintegral_dirac y f

/-- Lebesgue integral against `P.rerandMeasure x` on an infinite equivalence class evaluates `f` at
`x`. -/
theorem lintegral_rerandMeasure_of_infinite {P : Setoid J} {x : J}
    (hx : (equivClass P x).Infinite) (f : J → ℝ≥0∞) :
    ∫⁻ y, f y ∂rerandMeasure P x = f x := by
  rw [rerandMeasure_of_infinite hx, lintegral_dirac x f]

/-- Bochner integral against `P.rerandMeasure x` on a finite equivalence class is the uniform
average over `hx.toFinset`. -/
theorem integral_rerandMeasure_of_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Setoid J} {x : J} (hx : (equivClass P x).Finite) (f : J → E) :
    ∫ y, f y ∂rerandMeasure P x =
      ((equivClass P x).ncard : ℝ)⁻¹ • ∑ y ∈ hx.toFinset, f y := by
  rw [rerandMeasure_of_finite hx, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, count_restrict_eq_sum_dirac hx, integral_finsetSum_measure]
  · congr 1
    exact Finset.sum_congr rfl fun y _ ↦ integral_dirac f y
  · intro y _
    exact integrable_dirac (by simp)

/-- Bochner integral against `P.rerandMeasure x` on an infinite equivalence class evaluates `f` at
`x`. -/
theorem integral_rerandMeasure_of_infinite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Setoid J} {x : J} (hx : (equivClass P x).Infinite) (f : J → E) :
    ∫ y, f y ∂rerandMeasure P x = f x := by
  rw [rerandMeasure_of_infinite hx, integral_dirac f x]

end RerandMeasurableSingleton

section RerandKernel

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- For a Borel partition `P` on a standard Borel space and a measurable set `A`, the evaluation
map `x ↦ P.rerandMeasure x A` is measurable. -/
theorem IsBorelPartition.measurable_rerandMeasure_apply {P : Setoid J} (hP : IsBorelPartition P)
    {A : Set J} (hA : MeasurableSet A) : Measurable (fun x : J ↦ rerandMeasure P x A) := by
  classical
  have hEq : (fun x : J ↦ rerandMeasure P x A) =
      Set.piecewise (finiteClassUnion P)
        (fun x ↦ ((equivClass P x ∩ A).ncard : ℝ≥0∞) / ((equivClass P x).ncard : ℝ≥0∞))
        (A.indicator 1) := by
    ext x
    by_cases hx : (equivClass P x).Finite
    · have hmem : x ∈ finiteClassUnion P := hx
      simp [Set.piecewise, hmem, rerandMeasure_apply_of_finite hx]
    · have hmem : x ∉ finiteClassUnion P := hx
      simp [Set.piecewise, hmem, rerandMeasure_apply_of_infinite hx]
  rw [hEq]
  refine Measurable.piecewise hP.measurableSet_finiteClassUnion ?_ (measurable_const.indicator hA)
  exact ((measurable_from_top (f := (Nat.cast : ℕ → ℝ≥0∞))).comp
      (hP.measurable_ncard_equivClass_inter hA)).div
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hP.measurable_ncard_equivClass)

/-- The Markov kernel `x ↦ P.rerandMeasure x` induced by a Borel partition `P` on a standard
Borel space. -/
noncomputable def rerandKernel (P : Setoid J) (hP : IsBorelPartition P) : Kernel J J :=
  ⟨rerandMeasure P, Measure.measurable_of_measurable_coe _ fun _ hA ↦
    hP.measurable_rerandMeasure_apply hA⟩

@[simp, grind =]
theorem rerandKernel_apply (P : Setoid J) (hP : IsBorelPartition P) (x : J) :
    rerandKernel P hP x = rerandMeasure P x := rfl

/-- The re-randomization kernel of a Borel partition on a standard Borel space is a Markov
kernel. -/
instance isMarkovKernel_rerandKernel (P : Setoid J) (hP : IsBorelPartition P) :
    IsMarkovKernel (rerandKernel P hP) :=
  ⟨fun x ↦ by rw [rerandKernel_apply]; infer_instance⟩

end RerandKernel

/-! ### The re-randomizing property and integration identities -/

section HasRerandomizingProperty

variable {J : Type*} [MeasurableSpace J]

/-- A partition `P : Setoid J` has the re-randomizing property with respect to a measure `π` if
the `π`-mixture of `P.rerandMeasure` equals `π` on every measurable set. -/
def HasRerandomizingProperty (P : Setoid J) (π : Measure J) : Prop :=
  ∀ ⦃A : Set J⦄, MeasurableSet A → ∫⁻ x, rerandMeasure P x A ∂π = π A

theorem hasRerandomizingProperty_def (P : Setoid J) (π : Measure J) :
    HasRerandomizingProperty P π =
      (∀ ⦃A : Set J⦄, MeasurableSet A → ∫⁻ x, rerandMeasure P x A ∂π = π A) := rfl

@[grind =]
theorem hasRerandomizingProperty_iff {P : Setoid J} {π : Measure J} :
    HasRerandomizingProperty P π ↔
      ∀ ⦃A : Set J⦄, MeasurableSet A → ∫⁻ x, rerandMeasure P x A ∂π = π A := Iff.rfl

/-- The finest partition `⊥` (singleton classes) has the re-randomizing property for every measure
on a space with measurable singletons. -/
theorem hasRerandomizingProperty_bot [MeasurableSingletonClass J] (π : Measure J) :
    HasRerandomizingProperty (⊥ : Setoid J) π := by
  intro A hA
  have hfun : (fun x : J ↦ rerandMeasure (⊥ : Setoid J) x A) = A.indicator 1 := by
    ext x
    have hx : (equivClass (⊥ : Setoid J) x).Finite := by
      rw [equivClass_bot]; exact Set.finite_singleton x
    rw [rerandMeasure_apply_of_finite hx, equivClass_bot]
    by_cases hxA : x ∈ A
    · have hinter : {x} ∩ A = {x} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hxA)
      simp [hxA]
    · simp [hxA]
  rw [hfun, lintegral_indicator_one hA]

omit [MeasurableSpace J] in
/-- Finite double-sum identity: summing `|Q_y ∩ A| / |Q_y|` over a finite `Q`-saturated set `S`
gives `|S ∩ A|`. -/
private lemma sum_rerandMeasure_apply_eq_ncard {S : Set J} (hS : S.Finite)
    {Q : Setoid J} (hQ_sub : ∀ y ∈ S, equivClass Q y ⊆ S) (A : Set J) :
    ∑ y ∈ hS.toFinset,
        ((equivClass Q y ∩ A).ncard : ℝ≥0∞) / ((equivClass Q y).ncard : ℝ≥0∞) =
      ((S ∩ A).ncard : ℝ≥0∞) := by
  classical
  have hterm : ∀ y ∈ hS.toFinset,
      ((equivClass Q y ∩ A).ncard : ℝ≥0∞) / ((equivClass Q y).ncard : ℝ≥0∞) =
        ∑ z ∈ hS.toFinset,
          if Q y z ∧ z ∈ A then ((equivClass Q y).ncard : ℝ≥0∞)⁻¹ else 0 := by
    intro y hy
    have hyS : y ∈ S := hS.mem_toFinset.mp hy
    have hQy_fin : (equivClass Q y).Finite := hS.subset (hQ_sub y hyS)
    have hinter_fin : (equivClass Q y ∩ A).Finite := hQy_fin.subset Set.inter_subset_left
    rw [div_eq_mul_inv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card _ hinter_fin]
    congr 3; ext z
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_equivClass_iff]
    exact ⟨fun hz ↦ ⟨hQ_sub y hyS hz.1, hz.1, hz.2⟩, fun hz ↦ ⟨hz.2.1, hz.2.2⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ z ∈ hS.toFinset,
      (∑ y ∈ hS.toFinset, if Q y z ∧ z ∈ A then ((equivClass Q y).ncard : ℝ≥0∞)⁻¹ else 0) =
        if z ∈ A then 1 else 0 := by
    intro z hz
    have hzS : z ∈ S := hS.mem_toFinset.mp hz
    by_cases hzA : z ∈ A
    · have hQz_fin : (equivClass Q z).Finite := hS.subset (hQ_sub z hzS)
      have hpos : 0 < (equivClass Q z).ncard :=
        (Set.ncard_pos hQz_fin).mpr (equivClass_nonempty Q z)
      have hcongr : ∀ y ∈ hS.toFinset,
          (if Q y z ∧ z ∈ A then ((equivClass Q y).ncard : ℝ≥0∞)⁻¹ else 0) =
            if y ∈ equivClass Q z then ((equivClass Q z).ncard : ℝ≥0∞)⁻¹ else 0 := by
        intro y _
        by_cases hyz : Q y z
        · have hzy : y ∈ equivClass Q z := Q.symm' hyz
          have hcls : equivClass Q y = equivClass Q z := equivClass_eq_iff.mpr hyz
          simp [hyz, hzA, hzy, hcls]
        · have hzy : y ∉ equivClass Q z := fun h ↦ hyz (Q.symm' h)
          simp [hyz, hzy]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : hS.toFinset.filter (fun y ↦ y ∈ equivClass Q z) = hQz_fin.toFinset := by
        ext y
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQ_sub z hzS h, h⟩⟩
      rw [hfilt, ← Set.ncard_eq_toFinset_card _ hQz_fin]
      simp only [hzA, ↓reduceIte]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)
    · simp [hzA]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSA_fin : (S ∩ A).Finite := hS.subset Set.inter_subset_left
  rw [Set.ncard_eq_toFinset_card _ hSA_fin]
  congr 2; ext z; simp [Set.mem_inter_iff]

/-- Every partition of a finite space endowed with the uniform distribution has the re-randomizing
property. -/
theorem hasRerandomizingProperty_of_finite_uniform [Fintype J] [MeasurableSingletonClass J]
    (P : Setoid J) :
    HasRerandomizingProperty P ((Fintype.card J : ℝ≥0∞)⁻¹ • Measure.count) := by
  intro A _
  rw [lintegral_smul_measure, smul_eq_mul, smul_apply, smul_eq_mul,
    Measure.count_apply_finite _ (Set.toFinite A), lintegral_count, tsum_fintype]
  congr 1
  have huniv : (Set.univ : Set J).Finite := Set.finite_univ
  have hsum :
      ∑ x : J, rerandMeasure P x A =
        ∑ x ∈ huniv.toFinset,
          ((equivClass P x ∩ A).ncard : ℝ≥0∞) / ((equivClass P x).ncard : ℝ≥0∞) := by
    rw [Set.Finite.toFinset_univ]
    exact Finset.sum_congr rfl fun x _ ↦ rerandMeasure_apply_of_finite (Set.toFinite _) A
  rw [hsum, sum_rerandMeasure_apply_eq_ncard huniv (fun _ _ ↦ Set.subset_univ _) A,
    Set.univ_inter, Set.ncard_eq_toFinset_card _ (Set.toFinite A)]

end HasRerandomizingProperty

section StandardBorelRerand

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- On a standard Borel space, a Borel partition `P` has the re-randomizing property with respect
to `π` if and only if `π` is invariant under the Markov kernel `P.rerandKernel hP`. -/
theorem hasRerandomizingProperty_iff_comp_eq {P : Setoid J} (hP : IsBorelPartition P)
    {π : Measure J} :
    HasRerandomizingProperty P π ↔ (rerandKernel P hP) ∘ₘ π = π := by
  rw [hasRerandomizingProperty_iff, Measure.ext_iff]
  refine forall₂_congr fun A hA ↦ ?_
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  rfl

/-- Fundamental Lebesgue-integral invariance under re-randomization for measurable `ℝ≥0∞`-valued
functions. -/
theorem HasRerandomizingProperty.lintegral_rerandMeasure_eq {P : Setoid J} {π : Measure J}
    (hP : IsBorelPartition P) (hrr : HasRerandomizingProperty P π) {f : J → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, f y ∂rerandMeasure P x) ∂π = ∫⁻ x, f x ∂π := by
  have hcomp : (rerandKernel P hP) ∘ₘ π = π := (hasRerandomizingProperty_iff_comp_eq hP).mp hrr
  calc
    ∫⁻ x, (∫⁻ y, f y ∂rerandMeasure P x) ∂π
      = ∫⁻ x, (∫⁻ y, f y ∂(rerandKernel P hP) x) ∂π := rfl
    _ = ∫⁻ x, f x ∂((rerandKernel P hP) ∘ₘ π) :=
        (Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable).symm
    _ = ∫⁻ x, f x ∂π := by rw [hcomp]

/-- Fundamental Bochner-integral invariance under re-randomization for integrable functions. -/
theorem HasRerandomizingProperty.integral_rerandMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Setoid J} {π : Measure J} (hP : IsBorelPartition P)
    (hrr : HasRerandomizingProperty P π) {f : J → E} (hf : Integrable f π) :
    ∫ x, (∫ y, f y ∂rerandMeasure P x) ∂π = ∫ x, f x ∂π := by
  have hcomp : ((rerandKernel P hP) ∘ₖ Kernel.const Unit π) () = π := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact (hasRerandomizingProperty_iff_comp_eq hP).mp hrr
  have hf' : Integrable f (((rerandKernel P hP) ∘ₖ Kernel.const Unit π) ()) := hcomp.symm ▸ hf
  have h := Kernel.integral_comp hf'
  rw [hcomp, Kernel.const_apply] at h
  exact h.symm

/-- If a Borel partition `P` on a standard Borel space has the re-randomizing property with respect
to `π`, then any `π`-integrable function `f : J → ℝ` that vanishes on every infinite class of `P`
and sums to `0` over every finite class of `P` has integral `0`. -/
theorem integral_eq_zero_of_hasRerandomizingProperty {π : Measure J} {P : Setoid J}
    (hP : IsBorelPartition P) (hrr : HasRerandomizingProperty P π) {f : J → ℝ}
    (hf : Integrable f π) (hinf : ∀ x : J, (equivClass P x).Infinite → f x = 0)
    (hfin : ∀ (x : J) (hx : (equivClass P x).Finite), ∑ y ∈ hx.toFinset, f y = 0) :
    ∫ x, f x ∂π = 0 := by
  calc
    ∫ x, f x ∂π = ∫ x, (∫ y, f y ∂rerandMeasure P x) ∂π :=
      (hrr.integral_rerandMeasure_eq hP hf).symm
    _ = ∫ _, (0 : ℝ) ∂π := by
      congr 1; ext x
      by_cases hx : (equivClass P x).Finite
      · rw [integral_rerandMeasure_of_finite hx, hfin x hx, smul_zero]
      · rw [integral_rerandMeasure_of_infinite hx, hinf x hx]
    _ = 0 := integral_zero _ _

/-- Splitting finite equivalence classes of a Borel partition on a standard Borel space preserves
the re-randomizing property. -/
theorem hasRerandomizingProperty_of_split_finite {π : Measure J} {P Q : Setoid J}
    (hP : IsBorelPartition P) (hQ : IsBorelPartition Q) (hle : Q ≤ P)
    (hinf : ∀ x : J, (equivClass P x).Infinite → equivClass Q x = equivClass P x)
    (hrr : HasRerandomizingProperty P π) : HasRerandomizingProperty Q π := by
  have hker : (rerandKernel Q hQ) ∘ₖ (rerandKernel P hP) = rerandKernel P hP := by
    ext x A hA
    rw [Kernel.comp_apply' _ _ _ hA]
    simp_rw [rerandKernel_apply]
    by_cases hx : (equivClass P x).Finite
    · rw [lintegral_rerandMeasure_of_finite hx, rerandMeasure_apply_of_finite hx, div_eq_mul_inv,
        mul_comm]
      congr 1
      have hsub : ∀ y ∈ equivClass P x, equivClass Q y ⊆ equivClass P x := fun y hy ↦
        (equivClass_mono hle y).trans (equivClass_eq_iff.mpr (P.symm' hy)).subset
      have hsum :
          ∑ y ∈ hx.toFinset, rerandMeasure Q y A =
            ∑ y ∈ hx.toFinset,
              ((equivClass Q y ∩ A).ncard : ℝ≥0∞) / ((equivClass Q y).ncard : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        exact rerandMeasure_apply_of_finite (hx.subset (hsub y (hx.mem_toFinset.mp hy))) A
      rw [hsum, sum_rerandMeasure_apply_eq_ncard hx hsub A]
    · have hQx_inf : (equivClass Q x).Infinite := (hinf x hx).symm ▸ hx
      rw [lintegral_rerandMeasure_of_infinite hx, rerandMeasure_apply_of_infinite hQx_inf,
        rerandMeasure_apply_of_infinite hx]
  rw [hasRerandomizingProperty_iff_comp_eq hQ]
  have hP_comp : (rerandKernel P hP) ∘ₘ π = π := (hasRerandomizingProperty_iff_comp_eq hP).mp hrr
  calc
    (rerandKernel Q hQ) ∘ₘ π = (rerandKernel Q hQ) ∘ₘ ((rerandKernel P hP) ∘ₘ π) := by
      rw [hP_comp]
    _ = ((rerandKernel Q hQ) ∘ₖ (rerandKernel P hP)) ∘ₘ π := Measure.comp_assoc
    _ = (rerandKernel P hP) ∘ₘ π := by rw [hker]
    _ = π := hP_comp

end StandardBorelRerand

/-! ### Counterexample on `[0, 1]` failing the re-randomizing property -/

section UnitIntervalCounterexample

/-- The Lebesgue probability measure on the unit interval `[0, 1]`, defined by pulling back
`volume` along the subtype inclusion `Set.Icc (0 : ℝ) 1 → ℝ`. -/
noncomputable def unitIntervalProbMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) volume

theorem unitIntervalProbMeasure_def :
    unitIntervalProbMeasure = Measure.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) volume := rfl

private lemma unitIntervalProbMeasure_apply (s : Set (Set.Icc (0 : ℝ) 1)) :
    unitIntervalProbMeasure s = volume (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume s

/-- `unitIntervalProbMeasure` is a probability measure on `[0, 1]`. -/
instance isProbabilityMeasure_unitIntervalProbMeasure :
    IsProbabilityMeasure unitIntervalProbMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalProbMeasure_apply, Subtype.coe_image_univ, Real.volume_Icc]
  norm_num

/-- Concrete Borel partition of `[0, 1]` pairing each `x ∈ [0, 1/3)` with `2 * x + 1 / 3 ∈ [1/3, 1)`
and leaving `1` as a singleton equivalence class. -/
noncomputable def unitIntervalPairPartition : Setoid (Set.Icc (0 : ℝ) 1) :=
  Setoid.ker fun x : Set.Icc (0 : ℝ) 1 ↦
    if (x : ℝ) < 1 / 3 then (x : ℝ)
    else if (x : ℝ) < 1 then ((x : ℝ) - 1 / 3) / 2
    else 1

theorem unitIntervalPairPartition_def :
    unitIntervalPairPartition =
      Setoid.ker (fun x : Set.Icc (0 : ℝ) 1 ↦
        if (x : ℝ) < 1 / 3 then (x : ℝ)
        else if (x : ℝ) < 1 then ((x : ℝ) - 1 / 3) / 2
        else 1) := rfl

private noncomputable def unitIntervalPartner (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if _ : (x : ℝ) < 1 / 3 then
    ⟨2 * (x : ℝ) + 1 / 3, by constructor <;> linarith [x.2.1, x.2.2]⟩
  else if _ : (x : ℝ) < 1 then
    ⟨((x : ℝ) - 1 / 3) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
  else x

private lemma unitIntervalPartner_val (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalPartner x : ℝ) =
      if (x : ℝ) < 1 / 3 then 2 * (x : ℝ) + 1 / 3
      else if (x : ℝ) < 1 then ((x : ℝ) - 1 / 3) / 2
      else (x : ℝ) := by
  unfold unitIntervalPartner
  split_ifs <;> rfl

private lemma measurable_unitIntervalPartner : Measurable unitIntervalPartner := by
  have h1 : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1 / 3} :=
    measurable_subtype_coe measurableSet_Iio
  have h2 : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1} :=
    measurable_subtype_coe measurableSet_Iio
  have hval : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ (unitIntervalPartner x : ℝ)) := by
    have hfun : (fun x : Set.Icc (0 : ℝ) 1 ↦ (unitIntervalPartner x : ℝ)) =
        Set.piecewise {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1 / 3}
          (fun x ↦ 2 * (x : ℝ) + 1 / 3)
          (Set.piecewise {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1}
            (fun x ↦ ((x : ℝ) - 1 / 3) / 2)
            (fun x ↦ (x : ℝ))) := by
      ext x
      rw [unitIntervalPartner_val]
      by_cases hx1 : (x : ℝ) < 1 / 3
      · simp only [Set.piecewise, Set.mem_ofPred_eq, hx1, ↓reduceIte]
      · by_cases hx2 : (x : ℝ) < 1
        · simp only [Set.piecewise, Set.mem_ofPred_eq, hx1, hx2, ↓reduceIte]
        · simp only [Set.piecewise, Set.mem_ofPred_eq, hx1, hx2, ↓reduceIte]
    rw [hfun]
    exact Measurable.piecewise h1
      ((measurable_const.mul measurable_subtype_coe).add measurable_const)
      (Measurable.piecewise h2
        ((measurable_subtype_coe.sub measurable_const).div_const 2)
        measurable_subtype_coe)
  exact Measurable.subtype_mk hval

private lemma equivClass_unitIntervalPairPartition (x : Set.Icc (0 : ℝ) 1) :
    equivClass unitIntervalPairPartition x = {x, unitIntervalPartner x} := by
  ext y
  simp only [mem_equivClass_iff, unitIntervalPairPartition_def, Setoid.ker_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hx1 : (x : ℝ) < 1 / 3
    · by_cases hy1 : (y : ℝ) < 1 / 3
      · simp only [hx1, hy1, ↓reduceIte] at h
        exact Or.inl (Subtype.ext h.symm)
      · by_cases hy2 : (y : ℝ) < 1
        · simp only [hx1, hy1, hy2, ↓reduceIte] at h
          refine Or.inr (Subtype.ext ?_)
          rw [unitIntervalPartner_val]; simp only [hx1, ↓reduceIte]; linarith
        · simp only [hx1, hy1, hy2, ↓reduceIte] at h; linarith
    · by_cases hx2 : (x : ℝ) < 1
      · by_cases hy1 : (y : ℝ) < 1 / 3
        · simp only [hx1, hx2, hy1, ↓reduceIte] at h
          refine Or.inr (Subtype.ext ?_)
          rw [unitIntervalPartner_val]; simp only [hx1, hx2, ↓reduceIte]; linarith
        · by_cases hy2 : (y : ℝ) < 1
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at h
            exact Or.inl (Subtype.ext (by linarith))
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at h; linarith [x.2.2]
      · by_cases hy1 : (y : ℝ) < 1 / 3
        · simp only [hx1, hx2, hy1, ↓reduceIte] at h; linarith
        · by_cases hy2 : (y : ℝ) < 1
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at h; linarith [y.2.2]
          · exact Or.inl (Subtype.ext (by linarith [x.2.2, y.2.2]))
  · rintro (rfl | rfl)
    · rfl
    · rw [unitIntervalPartner_val]
      split_ifs <;> linarith [x.2.1, x.2.2]

/-- `unitIntervalPairPartition` is a Borel partition of `[0, 1]`. -/
theorem isBorelPartition_unitIntervalPairPartition :
    IsBorelPartition unitIntervalPairPartition := by
  intro A hA
  have hEq : saturation unitIntervalPairPartition A = A ∪ unitIntervalPartner ⁻¹' A := by
    ext y
    rw [mem_saturation_iff_nonempty_inter, equivClass_unitIntervalPairPartition y]
    simp only [Set.mem_union, Set.mem_preimage]
    constructor
    · rintro ⟨_, rfl | rfl, hzA⟩
      · exact Or.inl hzA
      · exact Or.inr hzA
    · rintro (hyA | htyA)
      · exact ⟨y, Set.mem_insert y _, hyA⟩
      · exact ⟨unitIntervalPartner y, Set.mem_insert_of_mem y (Set.mem_singleton _), htyA⟩
  rw [hEq]
  exact hA.union (measurable_unitIntervalPartner hA)

/-- The restricted Lebesgue measure of `[0, 1/3)` in `[0, 1]` is `1/3`. -/
theorem unitIntervalProbMeasure_lt_one_third :
    unitIntervalProbMeasure {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1 / 3} =
      ENNReal.ofReal (1 / 3) := by
  rw [unitIntervalProbMeasure_apply]
  have himg :
      ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1 / 3} =
        Set.Ico (0 : ℝ) (1 / 3) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    exact ⟨fun ⟨x, hx, hxr⟩ ↦ hxr ▸ ⟨x.2.1, hx⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨r, h0, by linarith⟩, h1, rfl⟩⟩
  rw [himg, Real.volume_Ico]
  norm_num

/-- Re-randomizing along `unitIntervalPairPartition` assigns probability `1/2` to `[0, 1/3)`. -/
theorem lintegral_rerandMeasure_unitIntervalPairPartition_lt_one_third :
    ∫⁻ x, rerandMeasure unitIntervalPairPartition x
        {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < 1 / 3} ∂unitIntervalProbMeasure =
      ENNReal.ofReal (1 / 2) := by
  let A : Set (Set.Icc (0 : ℝ) 1) := {y | (y : ℝ) < 1 / 3}
  let U : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) < 1}
  have hU_meas : MeasurableSet U := measurable_subtype_coe measurableSet_Iio
  have hfun : (fun x ↦ rerandMeasure unitIntervalPairPartition x A) =
      U.indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) := by
    ext x
    have hx_fin : (equivClass unitIntervalPairPartition x).Finite := by
      rw [equivClass_unitIntervalPairPartition]
      exact (Set.finite_singleton _).insert x
    rw [rerandMeasure_apply_of_finite hx_fin, equivClass_unitIntervalPairPartition]
    by_cases hxU : (x : ℝ) < 1
    · have hne : x ≠ unitIntervalPartner x := by
        intro heq
        have hval := congrArg Subtype.val heq
        rw [unitIntervalPartner_val] at hval
        split_ifs at hval <;> linarith [x.2.1, x.2.2]
      have hcard2 : ({x, unitIntervalPartner x} : Set (Set.Icc (0 : ℝ) 1)).ncard = 2 :=
        Set.ncard_pair hne
      have hinter1 : ({x, unitIntervalPartner x} ∩ A).ncard = 1 := by
        by_cases hx1 : (x : ℝ) < 1 / 3
        · have hnot : unitIntervalPartner x ∉ A := by
            change ¬ (unitIntervalPartner x : ℝ) < 1 / 3
            rw [unitIntervalPartner_val]
            simp only [hx1, ↓reduceIte]
            linarith [x.2.1]
          have hEq : {x, unitIntervalPartner x} ∩ A = {x} := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨hz, hzA⟩ ↦ hz.elim id fun h ↦ (hnot (h ▸ hzA)).elim,
              fun h ↦ by subst h; exact ⟨Or.inl rfl, hx1⟩⟩
          rw [hEq, Set.ncard_singleton]
        · have hmem : unitIntervalPartner x ∈ A := by
            change (unitIntervalPartner x : ℝ) < 1 / 3
            rw [unitIntervalPartner_val]
            simp only [hx1, hxU, ↓reduceIte]
            linarith
          have hEq : {x, unitIntervalPartner x} ∩ A = {unitIntervalPartner x} := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨hz, hzA⟩ ↦ hz.elim (fun h ↦ (hx1 (h ▸ hzA)).elim) id,
              fun h ↦ by subst h; exact ⟨Or.inr rfl, hmem⟩⟩
          rw [hEq, Set.ncard_singleton]
      have hmemU : x ∈ U := hxU
      rw [hcard2, hinter1, Set.indicator_of_mem hmemU]
      norm_num [ENNReal.ofReal_div_of_pos]
    · have hx1 : ¬ (x : ℝ) < 1 / 3 := by linarith
      have hpart : unitIntervalPartner x = x := Subtype.ext <| by
        rw [unitIntervalPartner_val]
        simp only [hx1, hxU, ↓reduceIte]
      have hinter : {x, unitIntervalPartner x} ∩ A = ∅ := by
        rw [hpart, Set.pair_eq_singleton]
        exact Set.singleton_inter_eq_empty.mpr hx1
      have hnotU : x ∉ U := hxU
      rw [hinter, Set.ncard_empty, Set.indicator_of_notMem hnotU]
      simp
  rw [hfun, lintegral_indicator_const hU_meas, unitIntervalProbMeasure_apply]
  have himg : ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' U = Set.Ico (0 : ℝ) 1 := by
    ext r
    simp only [U, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    exact ⟨fun ⟨x, hx, hxr⟩ ↦ hxr ▸ ⟨x.2.1, hx⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨r, h0, h1.le⟩, h1, rfl⟩⟩
  rw [himg, Real.volume_Ico]
  norm_num

/-- `unitIntervalPairPartition` does not have the re-randomizing property with respect to
`unitIntervalProbMeasure`. -/
theorem not_hasRerandomizingProperty_unitIntervalPairPartition :
    ¬ HasRerandomizingProperty unitIntervalPairPartition unitIntervalProbMeasure := by
  intro hrr
  have hmeas : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1 / 3} :=
    measurable_subtype_coe measurableSet_Iio
  have hEq := hrr hmeas
  rw [lintegral_rerandMeasure_unitIntervalPairPartition_lt_one_third,
    unitIntervalProbMeasure_lt_one_third] at hEq
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp hEq
  norm_num at hreal

end UnitIntervalCounterexample

/-! ### Alternating projections and closure of re-randomization under joins -/

section JoinRerandomizing

section FiniteAlternating

variable {ι : Type*} [Fintype ι]

private noncomputable def classAvg (S : Setoid ι) (g : ι → ℝ) (i : ι) : ℝ :=
  let _ := Classical.decRel S.r
  ((Finset.univ.filter (fun j : ι ↦ S i j)).card : ℝ)⁻¹ *
    ∑ j ∈ Finset.univ.filter (fun j : ι ↦ S i j), g j

private lemma classAvg_eq_of_rel (S : Setoid ι) (g : ι → ℝ) {i₁ i₂ : ι} (h : S i₁ i₂) :
    classAvg S g i₁ = classAvg S g i₂ := by
  classical
  have hfilt :
      Finset.univ.filter (fun j : ι ↦ S i₁ j) = Finset.univ.filter (fun j : ι ↦ S i₂ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 ↦ S.trans' (S.symm' h) h1, fun h2 ↦ S.trans' h h2⟩
  simp only [classAvg]
  exact congrArg₂ (fun s t ↦ (s.card : ℝ)⁻¹ * ∑ j ∈ t, g j) hfilt hfilt

private lemma classAvg_add (S : Setoid ι) (g₁ g₂ : ι → ℝ) :
    classAvg S (g₁ + g₂) = classAvg S g₁ + classAvg S g₂ := by
  ext i
  simp [classAvg, Finset.sum_add_distrib, mul_add]

private lemma classAvg_smul (S : Setoid ι) (c : ℝ) (g : ι → ℝ) :
    classAvg S (c • g) = c • classAvg S g := by
  ext i
  simp only [classAvg, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma classAvg_const (S : Setoid ι) (c : ℝ) :
    classAvg S (fun _ ↦ c) = fun _ ↦ c := by
  classical
  ext i
  simp only [classAvg, Finset.sum_const, nsmul_eq_mul]
  have hne : ((Finset.univ.filter (fun j : ι ↦ S i j)).card : ℝ) ≠ 0 := by
    have hmem : i ∈ Finset.univ.filter (fun j : ι ↦ S i j) := by simp
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hmem⟩).ne'
  field_simp [hne]

private lemma sum_classAvg (S : Setoid ι) (g : ι → ℝ) :
    ∑ i : ι, classAvg S g i = ∑ i : ι, g i := by
  classical
  have h1 : ∀ i : ι, classAvg S g i =
      ∑ j : ι, if S i j then ((Finset.univ.filter (fun k : ι ↦ S i k)).card : ℝ)⁻¹ * g j
        else 0 := by
    intro i
    simp only [classAvg, Finset.mul_sum, ← Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : ∀ i : ι,
      (if S i j then ((Finset.univ.filter (fun k : ι ↦ S i k)).card : ℝ)⁻¹ * g j else 0) =
        if S j i then ((Finset.univ.filter (fun k : ι ↦ S j k)).card : ℝ)⁻¹ * g j else 0 := by
    intro i
    by_cases hij : S i j
    · have hji : S j i := S.symm' hij
      have hfilt :
          Finset.univ.filter (fun k : ι ↦ S i k) = Finset.univ.filter (fun k : ι ↦ S j k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ S.trans' hji h, fun h ↦ S.trans' hij h⟩
      simp [hij, hji, hfilt]
    · have hji : ¬ S j i := fun h ↦ hij (S.symm' h)
      simp [hij, hji]
  simp_rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hne : ((Finset.univ.filter (fun k : ι ↦ S j k)).card : ℝ) ≠ 0 := by
    have hmem : j ∈ Finset.univ.filter (fun k : ι ↦ S j k) := by simp
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨j, hmem⟩).ne'
  field_simp [hne]

private lemma sum_mul_classAvg_eq_sum_sq (S : Setoid ι) (g : ι → ℝ) :
    ∑ i : ι, classAvg S g i * g i = ∑ i : ι, (classAvg S g i) ^ 2 := by
  classical
  have hmul : ∀ i : ι,
      classAvg S (fun j ↦ classAvg S g j * g j) i = (classAvg S g i) ^ 2 := by
    intro i
    have hcongr : ∀ j ∈ Finset.univ.filter (fun k : ι ↦ S i k),
        classAvg S g j * g j = classAvg S g i * g j := fun j hj ↦ by
      rw [classAvg_eq_of_rel S g (Finset.mem_filter.mp hj).2]
    change ((Finset.univ.filter (fun k : ι ↦ S i k)).card : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun k : ι ↦ S i k), classAvg S g j * g j =
      (classAvg S g i) ^ 2
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sq]
    simp only [classAvg]
    ring
  calc
    ∑ i : ι, classAvg S g i * g i
      = ∑ i : ι, classAvg S (fun j ↦ classAvg S g j * g j) i := (sum_classAvg S _).symm
    _ = ∑ i : ι, (classAvg S g i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ hmul i

private lemma sum_sq_eq_sum_classAvg_sq_add (S : Setoid ι) (g : ι → ℝ) :
    ∑ i : ι, (g i) ^ 2 =
      ∑ i : ι, (classAvg S g i) ^ 2 + ∑ i : ι, (g i - classAvg S g i) ^ 2 := by
  have hexp : ∑ i : ι, (g i - classAvg S g i) ^ 2 =
      ∑ i : ι, (g i) ^ 2 - 2 * ∑ i : ι, classAvg S g i * g i +
        ∑ i : ι, (classAvg S g i) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hexp, sum_mul_classAvg_eq_sum_sq S g]

private lemma sum_classAvg_sq_le (S : Setoid ι) (g : ι → ℝ) :
    ∑ i : ι, (classAvg S g i) ^ 2 ≤ ∑ i : ι, (g i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, (g i - classAvg S g i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith [sum_sq_eq_sum_classAvg_sq_add S g]

private lemma eq_classAvg_of_sum_sq_eq (S : Setoid ι) (g : ι → ℝ)
    (heq : ∑ i : ι, (classAvg S g i) ^ 2 = ∑ i : ι, (g i) ^ 2) :
    g = classAvg S g := by
  have hzero : ∑ i : ι, (g i - classAvg S g i) ^ 2 = 0 := by
    linarith [sum_sq_eq_sum_classAvg_sq_add S g]
  ext i
  have hi : (g i - classAvg S g i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hzero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

private lemma continuous_classAvg (S : Setoid ι) : Continuous (classAvg S) := by
  classical
  refine continuous_pi fun i ↦ ?_
  simp only [classAvg]
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_apply j)

private lemma exists_contraction_alternating [Nonempty ι] (P' Q' : Setoid ι)
    (hsup : P' ⊔ Q' = ⊤) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ g : ι → ℝ, ∑ i : ι, g i = 0 →
        ∑ i : ι, (classAvg P' (classAvg Q' g) i) ^ 2 ≤ c * ∑ i : ι, (g i) ^ 2 := by
  let T : (ι → ℝ) → (ι → ℝ) := fun g ↦ classAvg P' (classAvg Q' g)
  let E : (ι → ℝ) → ℝ := fun g ↦ ∑ i : ι, (T g i) ^ 2
  let S₀ : Set (ι → ℝ) := {g : ι → ℝ | (∑ i : ι, g i = 0) ∧ (∑ i : ι, (g i) ^ 2 = 1)}
  have hT_zero : T 0 = 0 := by
    have h1 : classAvg Q' (0 : ι → ℝ) = 0 := classAvg_const Q' 0
    have h2 : classAvg P' (0 : ι → ℝ) = 0 := classAvg_const P' 0
    change classAvg P' (classAvg Q' 0) = 0
    rw [h1, h2]
  have hT_eq_zero : ∀ g : ι → ℝ, ∑ i : ι, g i = 0 →
      E g = ∑ i : ι, (g i) ^ 2 → g = 0 := by
    intro g hsum hEg
    have hle1 : E g ≤ ∑ i : ι, (classAvg Q' g i) ^ 2 := sum_classAvg_sq_le P' (classAvg Q' g)
    have hle2 : ∑ i : ι, (classAvg Q' g i) ^ 2 ≤ ∑ i : ι, (g i) ^ 2 := sum_classAvg_sq_le Q' g
    have hgQ : g = classAvg Q' g :=
      eq_classAvg_of_sum_sq_eq Q' g (le_antisymm hle2 (hEg ▸ hle1))
    have hgP : g = classAvg P' g :=
      eq_classAvg_of_sum_sq_eq P' g (by simpa only [E, T, ← hgQ] using hEg)
    have hconst : ∀ i j : ι, g i = g j := by
      intro i j
      have hrel : (P' ⊔ Q') i j := by rw [hsup]; trivial
      rw [Setoid.sup_eq_eqvGen] at hrel
      induction hrel with
      | rel a b hab =>
        rcases hab with hPab | hQab
        · rw [hgP]; exact classAvg_eq_of_rel P' g hPab
        · rw [hgQ]; exact classAvg_eq_of_rel Q' g hQab
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hsum_c : (Fintype.card ι : ℝ) * g i₀ = 0 := by
      calc
        (Fintype.card ι : ℝ) * g i₀ = ∑ _ : ι, g i₀ := by simp
        _ = ∑ i : ι, g i := Finset.sum_congr rfl fun i _ ↦ hconst i₀ i
        _ = 0 := hsum
    have hgi0 : g i₀ = 0 :=
      (mul_eq_zero.mp hsum_c).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    ext i
    exact (hconst i i₀).trans hgi0
  have hunit : ∀ {g : ι → ℝ}, ∑ i : ι, g i = 0 → ∑ i : ι, (g i) ^ 2 ≠ 0 →
      (Real.sqrt (∑ i : ι, (g i) ^ 2))⁻¹ • g ∈ S₀ := by
    intro g hsum hnz
    have hpos : 0 < ∑ i : ι, (g i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hnz)
    have hr_pos : 0 < Real.sqrt (∑ i : ι, (g i) ^ 2) := Real.sqrt_pos.mpr hpos
    refine ⟨by simp [← Finset.mul_sum, hsum], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  by_cases hne : S₀.Nonempty
  · have hclosed : IsClosed S₀ :=
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2) continuous_const)
    have hbdd : Bornology.IsBounded S₀ := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun g hg ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : (g i) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) (Finset.mem_univ i)).trans_eq hg.2
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (g i), abs_nonneg (g i)]
    have hE_cont : Continuous E :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp ((continuous_classAvg P').comp (continuous_classAvg Q'))).pow 2
    obtain ⟨g0, hg0, hmax⟩ :=
      (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).exists_isMaxOn hne hE_cont.continuousOn
    refine ⟨E g0, Finset.sum_nonneg fun i _ ↦ sq_nonneg _, ?_, fun g hsum ↦ ?_⟩
    · have hle : E g0 ≤ 1 :=
        (sum_classAvg_sq_le P' (classAvg Q' g0)).trans ((sum_classAvg_sq_le Q' g0).trans_eq hg0.2)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hg0_zero : g0 = 0 := hT_eq_zero g0 hg0.1 (heq.trans hg0.2.symm)
      have h1 : (0 : ℝ) = 1 := by simpa [hg0_zero] using hg0.2
      norm_num at h1
    · by_cases hnorm : ∑ i : ι, (g i) ^ 2 = 0
      · have hg0' : g = 0 := by
          ext i
          exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
            hnorm i (Finset.mem_univ i))
        simp [hg0', T, hT_zero]
      · have hpos : 0 < ∑ i : ι, (g i) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hnorm)
        let r : ℝ := Real.sqrt (∑ i : ι, (g i) ^ 2)
        have hEu : E (r⁻¹ • g) ≤ E g0 := hmax (hunit hsum hnorm)
        have hEu_eq : E (r⁻¹ • g) = (∑ i : ι, (g i) ^ 2)⁻¹ * E g := by
          have hTu : T (r⁻¹ • g) = r⁻¹ • T g := by simp only [T, classAvg_smul]
          simp only [E, hTu, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
            r, Real.sq_sqrt hpos.le]
        rw [hEu_eq] at hEu
        have hmul := mul_le_mul_of_nonneg_right hEu hpos.le
        have hsimp : (∑ i : ι, (g i) ^ 2)⁻¹ * E g * ∑ i : ι, (g i) ^ 2 = E g := by
          field_simp [hpos.ne']
        rwa [hsimp] at hmul
  · refine ⟨0, le_rfl, zero_lt_one, fun g hsum ↦ ?_⟩
    have hnorm : ∑ i : ι, (g i) ^ 2 = 0 := by
      by_contra hnz
      exact hne ⟨_, hunit hsum hnz⟩
    have hg0 : g = 0 := by
      ext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
        hnorm i (Finset.mem_univ i))
    simp [hg0, T, hT_zero]

private lemma tendsto_alternating_classAvg [Nonempty ι] (P' Q' : Setoid ι)
    (hsup : P' ⊔ Q' = ⊤) (g : ι → ℝ) (i₀ : ι) :
    Tendsto (fun n ↦ ((classAvg P' ∘ classAvg Q')^[n] g) i₀) atTop
      (𝓝 ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g i)) := by
  let T : (ι → ℝ) → (ι → ℝ) := classAvg P' ∘ classAvg Q'
  let μ : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g i
  let h : ι → ℝ := fun i ↦ g i - μ
  have hT_add : ∀ u v : ι → ℝ, T (u + v) = T u + T v := fun u v ↦ by
    simp only [T, Function.comp_apply, classAvg_add]
  have hT_const : T (fun _ ↦ μ) = fun _ ↦ μ := by
    simp only [T, Function.comp_apply, classAvg_const]
  have hT_sum : ∀ u : ι → ℝ, ∑ i : ι, T u i = ∑ i : ι, u i := fun u ↦ by
    simp only [T, Function.comp_apply, sum_classAvg]
  have h_sum : ∑ i : ι, h i = 0 := by
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard_ne]; ring
  have hiter_decomp : ∀ n : ℕ, T^[n] g = T^[n] h + fun _ ↦ μ := by
    intro n
    induction n with
    | zero => ext i; simp [h]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hT_add, hT_const]
  have hiter_sum : ∀ n : ℕ, ∑ i : ι, T^[n] h i = 0 := by
    intro n
    induction n with
    | zero => exact h_sum
    | succ n ih => rw [Function.iterate_succ_apply', hT_sum, ih]
  obtain ⟨c, hc0, hc1, hcontr⟩ := exists_contraction_alternating P' Q' hsup
  have hiter_sq : ∀ n : ℕ, ∑ i : ι, (T^[n] h i) ^ 2 ≤ c ^ n * ∑ i : ι, (h i) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc
        ∑ i : ι, (T (T^[n] h) i) ^ 2 ≤ c * ∑ i : ι, (T^[n] h i) ^ 2 := hcontr _ (hiter_sum n)
        _ ≤ c * (c ^ n * ∑ i : ι, (h i) ^ 2) := mul_le_mul_of_nonneg_left ih hc0
        _ = c * c ^ n * ∑ i : ι, (h i) ^ 2 := by ring
  have hsq_tendsto : Tendsto (fun n ↦ (T^[n] h i₀) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ c ^ n * ∑ i : ι, (h i) ^ 2)
      (fun n ↦ sq_nonneg _) (fun n ↦ ?_) ?_
    · exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans (hiter_sq n)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (∑ i : ι, (h i) ^ 2)
  have h_tendsto : Tendsto (fun n ↦ T^[n] h i₀) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hsq_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_tendsto (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (T^[n] h i₀), abs_nonneg (T^[n] h i₀)]
  have heq : (fun n ↦ (T^[n] g) i₀) = fun n ↦ T^[n] h i₀ + μ := by
    ext n; rw [hiter_decomp n, Pi.add_apply]
  rw [heq]
  simpa using h_tendsto.add tendsto_const_nhds

end FiniteAlternating

section JoinProof

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

private noncomputable def rerandStep (P : Setoid J) (f : J → ℝ) (x : J) : ℝ :=
  ∫ y, f y ∂rerandMeasure P x

private lemma stronglyMeasurable_rerandStep {P : Setoid J} (hP : IsBorelPartition P)
    {f : J → ℝ} (hf : StronglyMeasurable f) : StronglyMeasurable (rerandStep P f) :=
  hf.integral_kernel (κ := rerandKernel P hP)

private lemma norm_rerandStep_le {P : Setoid J} {f : J → ℝ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : J) :
    ‖rerandStep P f x‖ ≤ 1 := by
  simpa [rerandStep] using norm_integral_le_of_norm_le_const (μ := rerandMeasure P x) (C := (1 : ℝ))
    (ae_of_all _ hf)

private lemma integral_rerandStep_eq {π : Measure J} [IsFiniteMeasure π] {P : Setoid J}
    (hP : IsBorelPartition P) (hrr : HasRerandomizingProperty P π) {f : J → ℝ}
    (hf_meas : StronglyMeasurable f) (hf_bd : ∀ x, ‖f x‖ ≤ 1) :
    ∫ x, rerandStep P f x ∂π = ∫ x, f x ∂π :=
  hrr.integral_rerandMeasure_eq hP (Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (ae_of_all _ hf_bd))

private lemma rerandStep_eq_zero_of_notMem_finiteClassUnion_sup {P Q : Setoid J} {f : J → ℝ}
    (hf : ∀ y ∉ finiteClassUnion (P ⊔ Q), f y = 0) {x : J}
    (hx : x ∉ finiteClassUnion (P ⊔ Q)) :
    rerandStep P f x = 0 := by
  unfold rerandStep
  by_cases hPx : (equivClass P x).Finite
  · rw [integral_rerandMeasure_of_finite hPx]
    have hsum : ∑ y ∈ hPx.toFinset, f y = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ hf y fun hyB ↦ hx ?_
      have hxy : (P ⊔ Q) x y := (le_sup_left : P ≤ P ⊔ Q) (hPx.mem_toFinset.mp hy)
      have hcls : equivClass (P ⊔ Q) x = equivClass (P ⊔ Q) y := equivClass_eq_iff.mpr hxy
      change (equivClass (P ⊔ Q) x).Finite
      rwa [hcls]
    rw [hsum, smul_zero]
  · rw [integral_rerandMeasure_of_infinite hPx, hf x hx]

private lemma rerandStep_eq_classAvg_on_finite_sup {P Q S : Setoid J} (hS : S ≤ P ⊔ Q)
    {x : J} (hx : (equivClass (P ⊔ Q) x).Finite) (f : J → ℝ)
    (y : {z : J // z ∈ hx.toFinset}) :
    rerandStep S f y.1 =
      classAvg (Setoid.comap Subtype.val S) (fun z : {z : J // z ∈ hx.toFinset} ↦ f z.1) y := by
  classical
  let R : Setoid J := P ⊔ Q
  have hSy_sub : equivClass S y.1 ⊆ equivClass R x := fun z hz ↦
    R.trans' (hx.mem_toFinset.mp y.2) (hS hz)
  have hSy_fin : (equivClass S y.1).Finite := hx.subset hSy_sub
  rw [rerandStep, integral_rerandMeasure_of_finite hSy_fin, smul_eq_mul, classAvg]
  let g : ∀ z ∈ hSy_fin.toFinset, {z : J // z ∈ hx.toFinset} :=
    fun z hz ↦ ⟨z, hx.mem_toFinset.mpr (hSy_sub (hSy_fin.mem_toFinset.mp hz))⟩
  have hbij :
      ∑ z ∈ hSy_fin.toFinset, f z =
        ∑ z ∈ Finset.univ.filter (fun z : {z : J // z ∈ hx.toFinset} ↦ S y.1 z.1), f z.1 := by
    refine Finset.sum_nbij' (fun z ↦ if h : z ∈ hSy_fin.toFinset then g z h else y)
      (fun z ↦ z.1) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [hz, ↓reduceDIte, g, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hSy_fin.mem_toFinset.mp hz
    · intro z hz
      exact hSy_fin.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
    · intro z hz; simp [hz, g]
    · intro z hz
      have hz' : z.1 ∈ hSy_fin.toFinset := hSy_fin.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
      ext; simp [hz', g]
    · intro z hz; simp [hz, g]
  have hcard :
      (equivClass S y.1).ncard =
        (Finset.univ.filter (fun z : {z : J // z ∈ hx.toFinset} ↦ S y.1 z.1)).card := by
    rw [Set.ncard_eq_toFinset_card _ hSy_fin]
    have h1 : (hSy_fin.toFinset.card : ℝ) =
        ((Finset.univ.filter (fun z : {z : J // z ∈ hx.toFinset} ↦ S y.1 z.1)).card : ℝ) := by
      have hb1 : ∑ _z ∈ hSy_fin.toFinset, (1 : ℝ) =
          ∑ _z ∈ Finset.univ.filter (fun z : {z : J // z ∈ hx.toFinset} ↦ S y.1 z.1), (1 : ℝ) :=
        Finset.sum_nbij'
          (fun z ↦ if h : z ∈ hSy_fin.toFinset then g z h else y) (fun z ↦ z.1)
          (fun z hz ↦ by
            simp only [hz, ↓reduceDIte, g, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hSy_fin.mem_toFinset.mp hz)
          (fun z hz ↦ hSy_fin.mem_toFinset.mpr (Finset.mem_filter.mp hz).2)
          (fun z hz ↦ by simp [hz, g])
          (fun z hz ↦ by
            have hz' : z.1 ∈ hSy_fin.toFinset :=
              hSy_fin.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
            ext; simp [hz', g])
          (fun _ _ ↦ rfl)
      simpa using hb1
    exact Nat.cast_injective h1
  rw [hcard, hbij]
  rfl

omit [MeasurableSpace J] [StandardBorelSpace J] in
private lemma comap_sup_eq_top_on_equivClass {P Q : Setoid J} {x : J}
    (hx : (equivClass (P ⊔ Q) x).Finite) :
    Setoid.comap (Subtype.val : {z : J // z ∈ hx.toFinset} → J) P ⊔
      Setoid.comap (Subtype.val : {z : J // z ∈ hx.toFinset} → J) Q = ⊤ := by
  let P' := Setoid.comap (Subtype.val : {z : J // z ∈ hx.toFinset} → J) P
  let Q' := Setoid.comap (Subtype.val : {z : J // z ∈ hx.toFinset} → J) Q
  ext a b
  have htop : (⊤ : Setoid {z : J // z ∈ hx.toFinset}) a b := trivial
  simp only [htop, iff_true]
  have hsup_iff : ∀ u v : J, (P ⊔ Q) u v ↔ Relation.EqvGen (fun s t ↦ P s t ∨ Q s t) u v := by
    intro u v
    rw [Setoid.sup_eq_eqvGen]
    rfl
  have hRab : Relation.EqvGen (fun s t ↦ P s t ∨ Q s t) a.1 b.1 :=
    (hsup_iff a.1 b.1).mp
      ((P ⊔ Q).trans' ((P ⊔ Q).symm' (hx.mem_toFinset.mp a.2)) (hx.mem_toFinset.mp b.2))
  have hlift : ∀ {u v : J} (huv : Relation.EqvGen (fun s t ↦ P s t ∨ Q s t) u v)
      (hu : u ∈ hx.toFinset) (hv : v ∈ hx.toFinset), (P' ⊔ Q') ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | rel s t hst =>
      intro hs ht
      rcases hst with hPst | hQst
      · exact (le_sup_left : P' ≤ P' ⊔ Q') hPst
      · exact (le_sup_right : Q' ≤ P' ⊔ Q') hQst
    | refl s => intro hs _; exact (P' ⊔ Q').refl' ⟨s, hs⟩
    | symm s t _ ih => intro hs ht; exact (P' ⊔ Q').symm' (ih ht hs)
    | trans s t w hst htw ih1 ih2 =>
      intro hs hw
      have hRst : (P ⊔ Q) s t := (hsup_iff s t).mpr hst
      have ht : t ∈ hx.toFinset :=
        hx.mem_toFinset.mpr ((P ⊔ Q).trans' (hx.mem_toFinset.mp hs) hRst)
      exact (P' ⊔ Q').trans' (ih1 hs ht) (ih2 ht hw)
  exact hlift hRab a.2 b.2

private lemma tendsto_iter_rerandStep_on_finite_sup {P Q : Setoid J} {A' : Set J} {x : J}
    (hx : (equivClass (P ⊔ Q) x).Finite) :
    Tendsto (fun n ↦ ((fun f ↦ rerandStep P (rerandStep Q f))^[n]
        (A'.indicator (fun _ ↦ (1 : ℝ)))) x) atTop
      (𝓝 ((rerandMeasure (P ⊔ Q) x A').toReal)) := by
  classical
  let R : Setoid J := P ⊔ Q
  let f₀ : J → ℝ := A'.indicator (fun _ ↦ (1 : ℝ))
  let step : (J → ℝ) → (J → ℝ) := fun f ↦ rerandStep P (rerandStep Q f)
  let Z := hx.toFinset
  let ι := {z : J // z ∈ Z}
  have hne : Nonempty ι := ⟨⟨x, hx.mem_toFinset.mpr (R.refl' x)⟩⟩
  let P' : Setoid ι := Setoid.comap Subtype.val P
  let Q' : Setoid ι := Setoid.comap Subtype.val Q
  have hiter_eq : ∀ n : ℕ, ∀ y : ι,
      step^[n] f₀ y.1 = ((classAvg P' ∘ classAvg Q')^[n] (fun z : ι ↦ f₀ z.1)) y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change rerandStep P (rerandStep Q (step^[n] f₀)) y.1 =
        classAvg P' (classAvg Q' ((classAvg P' ∘ classAvg Q')^[n] (fun z : ι ↦ f₀ z.1))) y
      rw [rerandStep_eq_classAvg_on_finite_sup (le_sup_left : P ≤ P ⊔ Q) hx]
      have hQ_fun : (fun z : ι ↦ rerandStep Q (step^[n] f₀) z.1) =
          classAvg Q' ((classAvg P' ∘ classAvg Q')^[n] (fun z : ι ↦ f₀ z.1)) := by
        ext z
        rw [rerandStep_eq_classAvg_on_finite_sup (le_sup_right : Q ≤ P ⊔ Q) hx]
        congr 1; ext w; exact ih w
      rw [hQ_fun]
  let x₀ : ι := ⟨x, hx.mem_toFinset.mpr (R.refl' x)⟩
  have hlim := tendsto_alternating_classAvg P' Q' (comap_sup_eq_top_on_equivClass hx)
    (fun z : ι ↦ f₀ z.1) x₀
  have hlim_eq :
      (Fintype.card ι : ℝ)⁻¹ * ∑ z : ι, f₀ z.1 = (rerandMeasure R x A').toReal := by
    rw [rerandMeasure_apply_of_finite hx, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_eq_inv_mul]
    have hcardZ : Fintype.card ι = (equivClass R x).ncard := by
      rw [Fintype.card_coe, Set.ncard_eq_toFinset_card _ hx]
    have hsumZ : ∑ z : ι, f₀ z.1 = ((equivClass R x ∩ A').ncard : ℝ) := by
      have hinter : (equivClass R x ∩ A').Finite := hx.subset Set.inter_subset_left
      rw [Set.ncard_eq_toFinset_card _ hinter, Finset.sum_coe_sort Z f₀]
      have h1 : ∑ z ∈ Z, f₀ z = ∑ z ∈ Z with z ∈ A', (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ A' <;> simp [f₀, hz]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext z; simp [Z, Set.mem_inter_iff]
    rw [hcardZ, hsumZ]
  rw [hlim_eq] at hlim
  convert hlim using 1
  ext n
  exact hiter_eq n x₀

/-- The join `P ⊔ Q` of two Borel partitions with the re-randomizing property with respect to a
finite measure `π` on a standard Borel space also has the re-randomizing property. -/
theorem hasRerandomizingProperty_sup {π : Measure J} [IsFiniteMeasure π] {P Q : Setoid J}
    (hP : IsBorelPartition P) (hQ : IsBorelPartition Q)
    (hrrP : HasRerandomizingProperty P π) (hrrQ : HasRerandomizingProperty Q π) :
    HasRerandomizingProperty (P ⊔ Q) π := by
  let R : Setoid J := P ⊔ Q
  have hR : IsBorelPartition R := isBorelPartition_sup hP hQ
  let B : Set J := finiteClassUnion R
  have hB : MeasurableSet B := hR.measurableSet_finiteClassUnion
  have h_compl : ∀ ⦃A' : Set J⦄, MeasurableSet A' → A' ⊆ Bᶜ →
      ∫⁻ x, rerandMeasure R x A' ∂π = π A' := by
    intro A' hA' hsub
    have hfun : (fun x : J ↦ rerandMeasure R x A') = A'.indicator 1 := by
      ext x
      by_cases hx : (equivClass R x).Finite
      · have hxnot : x ∉ A' := fun hxA ↦ hsub hxA hx
        have hinter : equivClass R x ∩ A' = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, mem_equivClass_iff, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro hxy hyA
          have hyfin : (equivClass R y).Finite := by rwa [← equivClass_eq_iff.mpr hxy]
          exact hsub hyA hyfin
        rw [rerandMeasure_apply_of_finite hx, hinter, Set.ncard_empty,
          Set.indicator_of_notMem hxnot]
        simp
      · exact rerandMeasure_apply_of_infinite hx A'
    rw [hfun, lintegral_indicator_one hA']
  have h_fin : ∀ ⦃A' : Set J⦄, MeasurableSet A' → A' ⊆ B →
      ∫⁻ x, rerandMeasure R x A' ∂π = π A' := by
    intro A' hA' hsub
    let f₀ : J → ℝ := A'.indicator (fun _ ↦ (1 : ℝ))
    let step : (J → ℝ) → (J → ℝ) := fun f ↦ rerandStep P (rerandStep Q f)
    have hiter_props : ∀ n : ℕ,
        StronglyMeasurable (step^[n] f₀) ∧ (∀ x, ‖step^[n] f₀ x‖ ≤ 1) ∧
          ∫ x, step^[n] f₀ x ∂π = ∫ x, f₀ x ∂π := by
      intro n
      induction n with
      | zero =>
        exact ⟨stronglyMeasurable_const.indicator hA',
          fun x ↦ by by_cases hx : x ∈ A' <;> simp [f₀, hx], rfl⟩
      | succ n ih =>
        obtain ⟨hm, hb, hint⟩ := ih
        rw [Function.iterate_succ_apply']
        have hmQ := stronglyMeasurable_rerandStep hQ hm
        have hbQ := norm_rerandStep_le (P := Q) hb
        refine ⟨stronglyMeasurable_rerandStep hP hmQ, norm_rerandStep_le (P := P) hbQ, ?_⟩
        rw [integral_rerandStep_eq hP hrrP hmQ hbQ, integral_rerandStep_eq hQ hrrQ hm hb, hint]
    have hiter_zero_compl : ∀ n : ℕ, ∀ x ∉ B, step^[n] f₀ x = 0 := by
      intro n
      induction n with
      | zero => intro x hx; simp [f₀, show x ∉ A' from fun h ↦ hx (hsub h)]
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply']
        have hQzero : ∀ y ∉ B, rerandStep Q (step^[n] f₀) y = 0 := fun y hy ↦ by
          have hy' : y ∉ finiteClassUnion (Q ⊔ P) := by simpa [B, R, sup_comm] using hy
          have ih' : ∀ z ∉ finiteClassUnion (Q ⊔ P), step^[n] f₀ z = 0 := fun z hz ↦
            ih z (by simpa [B, R, sup_comm] using hz)
          exact rerandStep_eq_zero_of_notMem_finiteClassUnion_sup ih' hy'
        exact rerandStep_eq_zero_of_notMem_finiteClassUnion_sup hQzero hx
    have htendsto : ∀ x : J,
        Tendsto (fun n ↦ step^[n] f₀ x) atTop (𝓝 ((rerandMeasure R x A').toReal)) := by
      intro x
      by_cases hx : (equivClass R x).Finite
      · exact tendsto_iter_rerandStep_on_finite_sup hx
      · have hxnotB : x ∉ B := hx
        have hxnotA : x ∉ A' := fun h ↦ hxnotB (hsub h)
        have hEq : (fun n ↦ step^[n] f₀ x) = fun _ ↦ 0 := funext fun n ↦ hiter_zero_compl n x hxnotB
        rw [hEq, rerandMeasure_apply_of_infinite hx, Set.indicator_of_notMem hxnotA,
          ENNReal.toReal_zero]
        exact tendsto_const_nhds
    have hlim_int :
        Tendsto (fun n ↦ ∫ x, step^[n] f₀ x ∂π) atTop
          (𝓝 (∫ x, (rerandMeasure R x A').toReal ∂π)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hiter_props n).1.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ ae_of_all _ (hiter_props n).2.1) (ae_of_all _ htendsto)
    have hconst_int :
        Tendsto (fun n ↦ ∫ x, step^[n] f₀ x ∂π) atTop (𝓝 (∫ x, f₀ x ∂π)) := by
      have hEq : (fun n ↦ ∫ x, step^[n] f₀ x ∂π) = fun _ ↦ ∫ x, f₀ x ∂π :=
        funext fun n ↦ (hiter_props n).2.2
      rw [hEq]
      exact tendsto_const_nhds
    have hint_eq : ∫ x, (rerandMeasure R x A').toReal ∂π = (π A').toReal := by
      calc
        ∫ x, (rerandMeasure R x A').toReal ∂π = ∫ x, f₀ x ∂π :=
          tendsto_nhds_unique hlim_int hconst_int
        _ = (π A').toReal := by simp [f₀, integral_indicator_const _ hA', measureReal_def]
    have htoReal_eq : (∫⁻ x, rerandMeasure R x A' ∂π).toReal = (π A').toReal := by
      rw [← integral_toReal (hR.measurable_rerandMeasure_apply hA').aemeasurable
        (ae_of_all _ fun x ↦ measure_lt_top (rerandMeasure R x) A')]
      exact hint_eq
    have hlint_ne_top : ∫⁻ x, rerandMeasure R x A' ∂π ≠ ⊤ := by
      have hle : ∫⁻ x, rerandMeasure R x A' ∂π ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂π :=
        lintegral_mono fun x ↦ prob_le_one
      exact ne_top_of_le_ne_top (by simp) hle
    exact (ENNReal.toReal_eq_toReal_iff' hlint_ne_top (measure_ne_top π A')).mp htoReal_eq
  intro A hA
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hunion : A = (A ∩ B) ∪ (A \ B) := (Set.inter_union_sdiff A B).symm
  have h1 : MeasurableSet (A ∩ B) := hA.inter hB
  have h2 : MeasurableSet (A \ B) := hA.diff hB
  have hadd : ∀ x : J, rerandMeasure R x A =
      rerandMeasure R x (A ∩ B) + rerandMeasure R x (A \ B) := fun x ↦ by
    conv_lhs => rw [hunion]
    exact measure_union hdisj h2
  calc
    ∫⁻ x, rerandMeasure R x A ∂π
      = ∫⁻ x, (rerandMeasure R x (A ∩ B) + rerandMeasure R x (A \ B)) ∂π := by simp_rw [hadd]
    _ = ∫⁻ x, rerandMeasure R x (A ∩ B) ∂π + ∫⁻ x, rerandMeasure R x (A \ B) ∂π :=
          lintegral_add_left (hR.measurable_rerandMeasure_apply h1) _
    _ = π (A ∩ B) + π (A \ B) := by
          rw [h_fin h1 Set.inter_subset_right, h_compl h2 fun _ h ↦ h.2]
    _ = π A := by rw [← measure_union hdisj h2, ← hunion]

end JoinProof

end JoinRerandomizing

end Papers.arxiv_2311_03868
