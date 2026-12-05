module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2301_05655.NonBayesianUpdating

/-!
# Section 4.1 (Updating Rules): Geometric, Dempster's, and Gärdenfors' Rules

Formalizes Section 4.1 (`\label{geom-def}`,
lines 531–575) of `arXiv:2301.05655` inside `namespace Papers.arxiv_2301_05655` under standard
Lean axioms:

1. **Geometric updating rule (`\label{geom-def}`, `\eqref{geom}`, lines 532–541)**:
   `capGeomLower`, `capGeomUpper`, `geomLowerProb`, `geomUpperProb`, `[0, 1]` bounds,
   monotonicity, conjugacy, `geomLowerProb_le_geomUpperProb`, `capGeomLower_le_capGeomUpper` for
   `2`-monotone capacities, and compatible-core recovery.
2. **Dempster's updating rule (`\label{dempster-def}`, `\eqref{demp}`, lines 543–556)**:
   `dempsterMass` (guarded at `A = ∅`), `capDempsterUpper`, `capDempsterLower`,
   `dempsterUpperProb`, `dempsterLowerProb`, normalization, denominator-plausibility equality,
   `beliefOfMass_dempsterMass_eq_capDempsterLower`, `isBeliefFunction_capDempsterLower`,
   compatible-core recovery, and the unguarded literal ratio `dempsterMassLiteral` with a `Bool`
   counterexample (`dempsterMass_literal_empty_counterexample`).
3. **Gärdenfors' generalized imaging updating rule (`\label{garden}`, `\eqref{garden-eq}`,
   lines 560–575)**: `IsImagingKernel`, `imagingMass`, `imagingLowerProb`, `imagingUpperProb`,
   `isBeliefFunction_imagingLowerProb`, `finsetMass_imagingLowerProb`,
   `imagingLowerProb_le_imagingUpperProb`, `credalLowerProb_compatibleCore_imagingLowerProb`, and
   `exists_isImagingKernel_of_nonempty`.

## Formalization Notes

In `arXiv:2301.05655` (Definition 8, line 547), `m^D(A | E)` is written for all `A ∈ 𝓕` without
guarding `A ≠ ∅` (and `m^D(∅ | E) := 0`). Whenever `conjugateCap ν E < 1`, the literal formula
assigns `(1 - conjugateCap ν E) / conjugateCap ν E > 0` to `∅` and sums to `> 1`; see
`dempsterMass_literal_empty_counterexample`.
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Finset Function NNReal ProbabilityTheory

/-! ### 1. Geometric updating rule -/

section GeometricUpdating

/-- Capacity-level geometric lower conditional probability `ν(A ∩ E) / ν(E)`. -/
noncomputable def capGeomLower {Ω : Type*} (ν : Set Ω → ℝ) (A E : Set Ω) : ℝ := ν (A ∩ E) / ν E
/-- Definitional unfolding of `capGeomLower`. -/
theorem capGeomLower_def {Ω : Type*} (ν : Set Ω → ℝ) :
    capGeomLower ν = fun A E ↦ ν (A ∩ E) / ν E := by rfl
@[simp, grind =] theorem capGeomLower_apply {Ω : Type*} (ν : Set Ω → ℝ) (A E : Set Ω) :
    capGeomLower ν A E = ν (A ∩ E) / ν E := by rfl

/-- Capacity-level geometric upper conditional probability `1 - capGeomLower ν Aᶜ E`. -/
noncomputable def capGeomUpper {Ω : Type*} (ν : Set Ω → ℝ) (A E : Set Ω) : ℝ :=
  1 - capGeomLower ν Aᶜ E
/-- Definitional unfolding of `capGeomUpper`. -/
theorem capGeomUpper_def {Ω : Type*} (ν : Set Ω → ℝ) :
    capGeomUpper ν = fun A E ↦ 1 - capGeomLower ν Aᶜ E := by rfl
@[simp, grind =] theorem capGeomUpper_apply {Ω : Type*} (ν : Set Ω → ℝ) (A E : Set Ω) :
    capGeomUpper ν A E = 1 - capGeomLower ν Aᶜ E := by rfl

/-- Geometric lower conditional probability `credalLowerProb 𝓟 (A ∩ E) / credalLowerProb 𝓟 E`. -/
noncomputable def geomLowerProb {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) : ℝ :=
  credalLowerProb 𝓟 (A ∩ E) / credalLowerProb 𝓟 E
/-- Definitional unfolding of `geomLowerProb`. -/
theorem geomLowerProb_def {Ω : Type*} [MeasurableSpace Ω] (𝓟 : Set (ProbabilityMeasure Ω)) :
    geomLowerProb 𝓟 = fun A E ↦ credalLowerProb 𝓟 (A ∩ E) / credalLowerProb 𝓟 E := by rfl
@[simp, grind =] theorem geomLowerProb_apply {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    geomLowerProb 𝓟 A E = credalLowerProb 𝓟 (A ∩ E) / credalLowerProb 𝓟 E := by rfl

/-- Geometric upper conditional probability `1 - geomLowerProb 𝓟 Aᶜ E`. -/
noncomputable def geomUpperProb {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) : ℝ :=
  1 - geomLowerProb 𝓟 Aᶜ E
/-- Definitional unfolding of `geomUpperProb`. -/
theorem geomUpperProb_def {Ω : Type*} [MeasurableSpace Ω] (𝓟 : Set (ProbabilityMeasure Ω)) :
    geomUpperProb 𝓟 = fun A E ↦ 1 - geomLowerProb 𝓟 Aᶜ E := by rfl
@[simp, grind =] theorem geomUpperProb_apply {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    geomUpperProb 𝓟 A E = 1 - geomLowerProb 𝓟 Aᶜ E := by rfl
/-- Complement conjugacy for `geomUpperProb`. -/
theorem geomUpperProb_eq_one_sub_geomLowerProb_compl {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    geomUpperProb 𝓟 A E = 1 - geomLowerProb 𝓟 Aᶜ E := by rfl
/-- Complement conjugacy for `geomLowerProb`. -/
theorem geomLowerProb_eq_one_sub_geomUpperProb_compl {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    geomLowerProb 𝓟 A E = 1 - geomUpperProb 𝓟 Aᶜ E := by simp [geomUpperProb_apply]

section CapacityGeometric
variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a normalized Choquet capacity `ν`, `capGeomLower ν A E ∈ [0, 1]` on measurable `A, E`. -/
theorem capGeomLower_mem_Icc {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) {A E : Set Ω}
    (hA : MeasurableSet A) (hE : MeasurableSet E) : capGeomLower ν A E ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (hν.apply_nonneg (hA.inter hE)) (hν.apply_nonneg hE),
    div_le_one_of_le₀ (hν.mono (hA.inter hE) hE Set.inter_subset_right) (hν.apply_nonneg hE)⟩
/-- Event monotonicity of `capGeomLower` for a normalized Choquet capacity `ν`. -/
theorem capGeomLower_mono_set {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) {A B E : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E) (hAB : A ⊆ B) :
    capGeomLower ν A E ≤ capGeomLower ν B E :=
  div_le_div_of_nonneg_right
    (hν.mono (hA.inter hE) (hB.inter hE) (Set.inter_subset_inter_left E hAB))
    (hν.apply_nonneg hE)
/-- For a normalized Choquet capacity `ν`, `capGeomUpper ν A E ∈ [0, 1]` on measurable `A, E`. -/
theorem capGeomUpper_mem_Icc {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) {A E : Set Ω}
    (hA : MeasurableSet A) (hE : MeasurableSet E) : capGeomUpper ν A E ∈ Set.Icc 0 1 := by
  have hmem := capGeomLower_mem_Icc hν hA.compl hE
  rw [capGeomUpper_apply]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
/-- Event monotonicity of `capGeomUpper` for a normalized Choquet capacity `ν`. -/
theorem capGeomUpper_mono_set {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) {A B E : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E) (hAB : A ⊆ B) :
    capGeomUpper ν A E ≤ capGeomUpper ν B E := by
  rw [capGeomUpper_apply, capGeomUpper_apply]
  linarith [capGeomLower_mono_set hν hB.compl hA.compl hE (Set.compl_subset_compl.mpr hAB)]
/-- When `ν` is `2`-monotone, `capGeomLower ν A E ≤ capGeomUpper ν A E` on measurable `A, E`. -/
theorem capGeomLower_le_capGeomUpper {ν : Set Ω → ℝ} (h2 : IsKMonotoneCapacity 2 ν)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) :
    capGeomLower ν A E ≤ capGeomUpper ν A E := by
  have hcap := (isKMonotoneCapacity_iff.mp h2).1
  rw [capGeomLower_apply, capGeomUpper_apply, capGeomLower_apply]
  rcases eq_or_lt_of_le (hcap.apply_nonneg hE) with h0 | hpos
  · rw [← h0, div_zero, div_zero, sub_zero]; exact zero_le_one
  · have hsup := (isKMonotoneCapacity_two_iff.mp h2).2 (hA.inter hE) (hA.compl.inter hE)
    have hinter : (A ∩ E) ∩ (Aᶜ ∩ E) = ∅ := by ext x; simp; tauto
    have hunion : (A ∩ E) ∪ (Aᶜ ∩ E) = E := by ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [hinter, hunion, hcap.apply_empty, sub_zero] at hsup
    rw [le_sub_iff_add_le, ← add_div, div_le_one hpos]; exact hsup
/-- Conditioning a normalized Choquet capacity by the geometric rule yields a normalized Choquet
capacity whenever `0 < ν E`. -/
theorem isNormChoquetCapacity_capGeomLower {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < ν E) :
    IsNormChoquetCapacity (fun A ↦ capGeomLower ν A E) :=
  isNormChoquetCapacity_iff.mpr ⟨by simp [hν.apply_empty], by simp [hpos.ne'],
    fun _ _ hA hB hAB ↦ capGeomLower_mono_set hν hA hB hE hAB⟩

end CapacityGeometric

section CredalGeometric
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `geomLowerProb 𝓟 ∅ E = 0` for every `𝓟` and `E`. -/
theorem geomLowerProb_empty (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    geomLowerProb 𝓟 ∅ E = 0 := by simp
/-- `geomLowerProb 𝓟 E E = 1` whenever `0 < credalLowerProb 𝓟 E`. -/
theorem geomLowerProb_self {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : 0 < credalLowerProb 𝓟 E) : geomLowerProb 𝓟 E E = 1 := by simp [hE.ne']
/-- `geomLowerProb 𝓟 Set.univ E = 1` whenever `0 < credalLowerProb 𝓟 E`. -/
theorem geomLowerProb_univ {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : 0 < credalLowerProb 𝓟 E) : geomLowerProb 𝓟 Set.univ E = 1 := by simp [hE.ne']
/-- `geomUpperProb 𝓟 ∅ E = 0` whenever `0 < credalLowerProb 𝓟 E`. -/
theorem geomUpperProb_empty {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : 0 < credalLowerProb 𝓟 E) : geomUpperProb 𝓟 ∅ E = 0 := by simp [hE.ne']
/-- `geomUpperProb 𝓟 E E = 1` for every `𝓟` and `E`. -/
theorem geomUpperProb_self (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    geomUpperProb 𝓟 E E = 1 := by simp
/-- `geomUpperProb 𝓟 Set.univ E = 1` for every `𝓟` and `E`. -/
theorem geomUpperProb_univ (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    geomUpperProb 𝓟 Set.univ E = 1 := by simp
/-- Geometric lower probability is nonnegative for every `𝓟`, `A`, and `E`. -/
theorem geomLowerProb_nonneg (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    0 ≤ geomLowerProb 𝓟 A E :=
  div_nonneg (credalLowerProb_nonneg 𝓟 (A ∩ E)) (credalLowerProb_nonneg 𝓟 E)
/-- On a nonempty credal set `𝓟`, `geomLowerProb 𝓟 A E ≤ 1`. -/
theorem geomLowerProb_le_one {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) (A E : Set Ω) :
    geomLowerProb 𝓟 A E ≤ 1 :=
  div_le_one_of_le₀ (credalLowerProb_mono_set h𝓟 Set.inter_subset_right)
    (credalLowerProb_nonneg 𝓟 E)
/-- On a nonempty credal set `𝓟`, `geomLowerProb 𝓟 A E ∈ [0, 1]`. -/
theorem geomLowerProb_mem_Icc {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) (A E : Set Ω) :
    geomLowerProb 𝓟 A E ∈ Set.Icc 0 1 := ⟨geomLowerProb_nonneg 𝓟 A E, geomLowerProb_le_one h𝓟 A E⟩
/-- Event monotonicity of `geomLowerProb` on a nonempty credal set `𝓟`. -/
theorem geomLowerProb_mono_set {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    {A B : Set Ω} (hAB : A ⊆ B) (E : Set Ω) : geomLowerProb 𝓟 A E ≤ geomLowerProb 𝓟 B E :=
  div_le_div_of_nonneg_right (credalLowerProb_mono_set h𝓟 (Set.inter_subset_inter_left E hAB))
    (credalLowerProb_nonneg 𝓟 E)
/-- On a nonempty credal set `𝓟`, `geomUpperProb 𝓟 A E ∈ [0, 1]`. -/
theorem geomUpperProb_mem_Icc {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) (A E : Set Ω) :
    geomUpperProb 𝓟 A E ∈ Set.Icc 0 1 := by
  have hmem := geomLowerProb_mem_Icc h𝓟 Aᶜ E
  rw [geomUpperProb_apply]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
/-- Event monotonicity of `geomUpperProb` on a nonempty credal set `𝓟`. -/
theorem geomUpperProb_mono_set {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    {A B : Set Ω} (hAB : A ⊆ B) (E : Set Ω) : geomUpperProb 𝓟 A E ≤ geomUpperProb 𝓟 B E := by
  rw [geomUpperProb_apply, geomUpperProb_apply]
  linarith [geomLowerProb_mono_set h𝓟 (Set.compl_subset_compl.mpr hAB) E]
/-- On any nonempty credal set `𝓟`, `geomLowerProb 𝓟 A E ≤ geomUpperProb 𝓟 A E` for measurable
events `A, E`. -/
theorem geomLowerProb_le_geomUpperProb {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) :
    geomLowerProb 𝓟 A E ≤ geomUpperProb 𝓟 A E := by
  rw [geomLowerProb_apply, geomUpperProb_apply, geomLowerProb_apply]
  rcases eq_or_lt_of_le (credalLowerProb_nonneg 𝓟 E) with h0 | hpos
  · rw [← h0, div_zero, div_zero, sub_zero]; exact zero_le_one
  · have hdisj : Disjoint (A ∩ E) (Aᶜ ∩ E) :=
      disjoint_left.mpr fun _ ⟨hxA, _⟩ ⟨hxAc, _⟩ ↦ hxAc hxA
    have hunion : (A ∩ E) ∪ (Aᶜ ∩ E) = E := by ext x; by_cases hx : x ∈ A <;> simp [hx]
    have hadd : credalLowerProb 𝓟 (A ∩ E) + credalLowerProb 𝓟 (Aᶜ ∩ E) ≤
        credalLowerProb 𝓟 E := by
      have hsub := ProbabilityTheory.add_lowerProb_le_lowerProb_union (measureSet_nonempty.mpr h𝓟)
        (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) hdisj (hA.compl.inter hE)
      rw [hunion] at hsub; simpa only [credalLowerProb_def] using hsub
    rw [le_sub_iff_add_le, ← add_div, div_le_one hpos]; exact hadd
/-- For a nonempty credal set `𝓟` with `0 < credalLowerProb 𝓟 E`, `geomLowerProb 𝓟 · E` is a
normalized Choquet capacity. -/
theorem isNormChoquetCapacity_geomLowerProb {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    {E : Set Ω} (hE : 0 < credalLowerProb 𝓟 E) :
    IsNormChoquetCapacity (fun A ↦ geomLowerProb 𝓟 A E) :=
  isNormChoquetCapacity_iff.mpr ⟨geomLowerProb_empty 𝓟 E, geomLowerProb_univ hE,
    fun _ _ _ _ hAB ↦ geomLowerProb_mono_set h𝓟 hAB E⟩

end CredalGeometric

/-- On a finite discrete space, the geometric lower conditional probability of `compatibleCore ν`
equals `capGeomLower ν A E` for any belief function `ν`. -/
theorem geomLowerProb_compatibleCore_eq_capGeomLower {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) (A E : Set Ω) :
    geomLowerProb (compatibleCore ν) A E = capGeomLower ν A E := by
  have hrec := (credalLowerProb_compatibleCore_of_isBeliefFunction hbel).2
  rw [geomLowerProb_apply, hrec (A ∩ E), hrec E, capGeomLower_apply]
/-- On a finite discrete space, the geometric upper conditional probability of `compatibleCore ν`
equals `capGeomUpper ν A E` for any belief function `ν`. -/
theorem geomUpperProb_compatibleCore_eq_capGeomUpper {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) (A E : Set Ω) :
    geomUpperProb (compatibleCore ν) A E = capGeomUpper ν A E := by
  rw [geomUpperProb_apply, capGeomUpper_apply,
    geomLowerProb_compatibleCore_eq_capGeomLower hbel Aᶜ E]

end GeometricUpdating

/-! ### 2. Dempster's updating rule and erratum -/

section DempsterUpdating

/-- **Dempster's conditional mass function** `m^D(· | E)`, guarded at `A = ∅` so that
`m^D(∅ | E) = 0`. -/
noncomputable def dempsterMass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (m : Finset Ω → ℝ)
    (E A : Finset Ω) : ℝ :=
  if A = ∅ then 0 else (∑ C : Finset Ω with C ∩ E = A, m C) /
    (∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C')
/-- Definitional unfolding of `dempsterMass`. -/
theorem dempsterMass_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (m : Finset Ω → ℝ)
    (E : Finset Ω) : dempsterMass m E = fun A ↦ if A = ∅ then 0 else
      (∑ C : Finset Ω with C ∩ E = A, m C) /
        (∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C') := by rfl
@[simp, grind =] theorem dempsterMass_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (m : Finset Ω → ℝ) (E A : Finset Ω) : dempsterMass m E A = if A = ∅ then 0 else
      (∑ C : Finset Ω with C ∩ E = A, m C) /
        (∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C') := by rfl

/-- Unguarded literal ratio from the source paper (`m^D(A | E)` without `A ≠ ∅`), defined to
exhibit the `A = ∅` normalization erratum. -/
noncomputable def dempsterMassLiteral {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (m : Finset Ω → ℝ)
    (E A : Finset Ω) : ℝ :=
  (∑ C : Finset Ω with C ∩ E = A, m C) / (∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C')
/-- Definitional unfolding of `dempsterMassLiteral`. -/
theorem dempsterMassLiteral_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (m : Finset Ω → ℝ)
    (E : Finset Ω) : dempsterMassLiteral m E = fun A ↦
      (∑ C : Finset Ω with C ∩ E = A, m C) /
        (∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C') := by rfl
@[simp, grind =] theorem dempsterMassLiteral_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (m : Finset Ω → ℝ) (E A : Finset Ω) : dempsterMassLiteral m E A =
      (∑ C : Finset Ω with C ∩ E = A, m C) /
        (∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C') := by rfl

/-- Capacity-level Dempster upper probability `conjugateCap ν (A ∩ E) / conjugateCap ν E`. -/
noncomputable def capDempsterUpper {Ω : Type*} (ν : Set Ω → ℝ) (A E : Set Ω) : ℝ :=
  conjugateCap ν (A ∩ E) / conjugateCap ν E
/-- Definitional unfolding of `capDempsterUpper`. -/
theorem capDempsterUpper_def {Ω : Type*} (ν : Set Ω → ℝ) :
    capDempsterUpper ν = fun A E ↦ conjugateCap ν (A ∩ E) / conjugateCap ν E := by rfl
@[simp, grind =] theorem capDempsterUpper_apply {Ω : Type*} (ν : Set Ω → ℝ) (A E : Set Ω) :
    capDempsterUpper ν A E = conjugateCap ν (A ∩ E) / conjugateCap ν E := by rfl

/-- Capacity-level Dempster lower probability `1 - capDempsterUpper ν Aᶜ E`. -/
noncomputable def capDempsterLower {Ω : Type*} (ν : Set Ω → ℝ) (A E : Set Ω) : ℝ :=
  1 - capDempsterUpper ν Aᶜ E
/-- Definitional unfolding of `capDempsterLower`. -/
theorem capDempsterLower_def {Ω : Type*} (ν : Set Ω → ℝ) :
    capDempsterLower ν = fun A E ↦ 1 - capDempsterUpper ν Aᶜ E := by rfl
@[simp, grind =] theorem capDempsterLower_apply {Ω : Type*} (ν : Set Ω → ℝ) (A E : Set Ω) :
    capDempsterLower ν A E = 1 - capDempsterUpper ν Aᶜ E := by rfl

/-- Dempster upper conditional probability `credalUpperProb 𝓟 (A ∩ E) / credalUpperProb 𝓟 E`. -/
noncomputable def dempsterUpperProb {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) : ℝ :=
  credalUpperProb 𝓟 (A ∩ E) / credalUpperProb 𝓟 E
/-- Definitional unfolding of `dempsterUpperProb`. -/
theorem dempsterUpperProb_def {Ω : Type*} [MeasurableSpace Ω] (𝓟 : Set (ProbabilityMeasure Ω)) :
    dempsterUpperProb 𝓟 = fun A E ↦ credalUpperProb 𝓟 (A ∩ E) / credalUpperProb 𝓟 E := by rfl
@[simp, grind =] theorem dempsterUpperProb_apply {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    dempsterUpperProb 𝓟 A E = credalUpperProb 𝓟 (A ∩ E) / credalUpperProb 𝓟 E := by rfl

/-- Dempster lower conditional probability `1 - dempsterUpperProb 𝓟 Aᶜ E`. -/
noncomputable def dempsterLowerProb {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) : ℝ :=
  1 - dempsterUpperProb 𝓟 Aᶜ E
/-- Definitional unfolding of `dempsterLowerProb`. -/
theorem dempsterLowerProb_def {Ω : Type*} [MeasurableSpace Ω] (𝓟 : Set (ProbabilityMeasure Ω)) :
    dempsterLowerProb 𝓟 = fun A E ↦ 1 - dempsterUpperProb 𝓟 Aᶜ E := by rfl
@[simp, grind =] theorem dempsterLowerProb_apply {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    dempsterLowerProb 𝓟 A E = 1 - dempsterUpperProb 𝓟 Aᶜ E := by rfl

section MassDempster
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Guarded Dempster conditional mass assigns `0` to `∅`. -/
theorem dempsterMass_empty (m : Finset Ω → ℝ) (E : Finset Ω) : dempsterMass m E ∅ = 0 := by simp
/-- Guarded Dempster conditional mass is pointwise nonnegative when `m` is nonnegative. -/
theorem dempsterMass_nonneg {m : Finset Ω → ℝ} (hm : ∀ C : Finset Ω, 0 ≤ m C)
    (E A : Finset Ω) : 0 ≤ dempsterMass m E A := by
  rw [dempsterMass_apply]; split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun C _ ↦ hm C) (Finset.sum_nonneg fun C' _ ↦ hm C')
/-- Guarded Dempster conditional masses sum to `1` whenever the denominator is positive. -/
theorem sum_dempsterMass_eq_one {m : Finset Ω → ℝ} {E : Finset Ω}
    (hpos : 0 < ∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C') :
    ∑ A : Finset Ω, dempsterMass m E A = 1 := by
  let D : ℝ := ∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C'
  have hterm : ∀ A : Finset Ω, dempsterMass m E A =
      (if A = ∅ then 0 else ∑ C : Finset Ω with C ∩ E = A, m C) / D := by
    intro A; rw [dempsterMass_apply]; split_ifs with hA <;> simp [D]
  rw [Finset.sum_congr rfl fun A _ ↦ hterm A, ← Finset.sum_div]
  have hnum : (∑ A : Finset Ω, if A = ∅ then 0 else ∑ C : Finset Ω with C ∩ E = A, m C) = D := by
    let S := Finset.univ.filter (fun C' : Finset Ω ↦ (C' ∩ E).Nonempty)
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (g := fun C ↦ C ∩ E)
      (t := Finset.univ.filter (fun A : Finset Ω ↦ A ≠ ∅))
      (fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.nonempty_iff_ne_empty.mp (Finset.mem_filter.mp hC).2⟩) m
    have hlhs : (∑ A : Finset Ω, if A = ∅ then 0 else ∑ C : Finset Ω with C ∩ E = A, m C) =
        ∑ A : Finset Ω with A ≠ ∅, ∑ C : Finset Ω with C ∩ E = A, m C := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A = ∅ <;> simp [hA]
    rw [hlhs]; change _ = ∑ i ∈ S, m i; rw [← hfib]
    refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext C; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hCE ↦ ⟨Finset.nonempty_iff_ne_empty.mpr
      (hCE.symm ▸ (Finset.mem_filter.mp hA).2), hCE⟩, fun ⟨_, hCE⟩ ↦ hCE⟩
  rw [hnum, div_self hpos.ne']
/-- The Dempster denominator `∑_{C' ∩ E ≠ ∅} m(C')` equals the plausibility `conjugateCap ν E`. -/
theorem dempsterMass_denom_eq_conjugateCap {ν : Set Ω → ℝ} (h1 : ν Set.univ = 1) (E : Finset Ω) :
    (∑ C' : Finset Ω with (C' ∩ E).Nonempty, finsetMass ν C') = conjugateCap ν (E : Set Ω) := by
  classical
  rw [conjugateCap_eq_sum_finsetMass_inter_nonempty h1 (E : Set Ω), Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun C' _ ↦ ?_
  have hiff : (C' ∩ E).Nonempty ↔ ((C' : Set Ω) ∩ (E : Set Ω)).Nonempty := by
    rw [← Finset.coe_inter, Finset.coe_nonempty]
  by_cases hC' : (C' ∩ E).Nonempty
  · simp only [hC', ↓reduceIte, hiff.mp hC']
  · simp only [hC', ↓reduceIte, mt hiff.mpr hC']

end MassDempster

section CapacityDempster
variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a `2`-monotone capacity `ν`, `ν E ≤ conjugateCap ν E` on measurable `E`. -/
theorem IsKMonotoneCapacity.le_conjugateCap {ν : Set Ω → ℝ} (h2 : IsKMonotoneCapacity 2 ν)
    {E : Set Ω} (hE : MeasurableSet E) : ν E ≤ conjugateCap ν E := by
  rw [conjugateCap_apply]; linarith [h2.add_compl_le_one hE]
/-- For a belief function `ν`, `0 < ν E` implies `0 < conjugateCap ν E` on measurable `E`. -/
theorem IsBeliefFunction.pos_conjugateCap_of_pos {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < ν E) : 0 < conjugateCap ν E :=
  hpos.trans_le (hbel.twoMonotone.le_conjugateCap hE)
/-- For a normalized Choquet capacity `ν`, `capDempsterUpper ν A E ∈ [0, 1]`. -/
theorem capDempsterUpper_mem_Icc {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) {A E : Set Ω}
    (hA : MeasurableSet A) (hE : MeasurableSet E) : capDempsterUpper ν A E ∈ Set.Icc 0 1 := by
  have hu := hν.conjugateCap; rw [capDempsterUpper_apply]
  exact ⟨div_nonneg (hu.apply_nonneg (hA.inter hE)) (hu.apply_nonneg hE),
    div_le_one_of_le₀ (hu.mono (hA.inter hE) hE Set.inter_subset_right) (hu.apply_nonneg hE)⟩
/-- For a normalized Choquet capacity `ν`, `capDempsterLower ν A E ∈ [0, 1]`. -/
theorem capDempsterLower_mem_Icc {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) {A E : Set Ω}
    (hA : MeasurableSet A) (hE : MeasurableSet E) : capDempsterLower ν A E ∈ Set.Icc 0 1 := by
  have hmem := capDempsterUpper_mem_Icc hν hA.compl hE
  rw [capDempsterLower_apply]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
/-- For a `2`-monotone capacity `ν` with `0 < conjugateCap ν E`,
`capDempsterLower ν A E ≤ capDempsterUpper ν A E` on measurable `A, E`. -/
theorem capDempsterLower_le_capDempsterUpper {ν : Set Ω → ℝ} (h2 : IsKMonotoneCapacity 2 ν)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hpos : 0 < conjugateCap ν E) : capDempsterLower ν A E ≤ capDempsterUpper ν A E := by
  have hcap := (isKMonotoneCapacity_iff.mp h2).1
  have hsub := h2.conjugateCap_union_add_inter_le (hA.inter hE) (hA.compl.inter hE)
  have hinter : (A ∩ E) ∩ (Aᶜ ∩ E) = ∅ := by ext x; simp; tauto
  have hunion : (A ∩ E) ∪ (Aᶜ ∩ E) = E := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [hinter, hunion, hcap.conjugateCap.apply_empty, add_zero] at hsub
  rw [capDempsterLower_apply, capDempsterUpper_apply, capDempsterUpper_apply,
    sub_le_iff_le_add, ← add_div, one_le_div hpos]; linarith

end CapacityDempster

/-- On a finite state space, the conjugate of `beliefOfMass (dempsterMass (finsetMass ν) E)`
equals `capDempsterUpper`. -/
theorem conjugateCap_beliefOfMass_dempsterMass_eq_capDempsterUpper {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {ν : Set Ω → ℝ} (h1 : ν Set.univ = 1) {E : Finset Ω}
    (hE : 0 < conjugateCap ν (E : Set Ω)) (A : Set Ω) :
    conjugateCap (beliefOfMass (dempsterMass (finsetMass ν) E)) A =
      capDempsterUpper ν A (E : Set Ω) := by
  classical
  let m := finsetMass ν
  let mD := dempsterMass m E
  have hdenom_pos : 0 < ∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C' := by
    rwa [dempsterMass_denom_eq_conjugateCap h1 E]
  have hsum1 : beliefOfMass mD Set.univ = 1 := by
    rw [beliefOfMass_univ]; exact sum_dempsterMass_eq_one hdenom_pos
  rw [conjugateCap_eq_sum_finsetMass_inter_nonempty hsum1 A, finsetMass_beliefOfMass,
    capDempsterUpper_apply, conjugateCap_eq_sum_finsetMass_inter_nonempty h1 (A ∩ (E : Set Ω)),
    ← dempsterMass_denom_eq_conjugateCap h1 E]
  have hterm : ∀ B : Finset Ω, (if ((B : Set Ω) ∩ A).Nonempty then mD B else 0) =
      (if ((B : Set Ω) ∩ A).Nonempty then (∑ C : Finset Ω with C ∩ E = B, m C) else 0) /
        (∑ C' : Finset Ω with (C' ∩ E).Nonempty, m C') := fun B ↦ by
    by_cases hBA : ((B : Set Ω) ∩ A).Nonempty
    · have hBne : B ≠ ∅ := by intro rfl; simp at hBA
      simp only [hBA, ↓reduceIte, mD, dempsterMass_apply, hBne]
    · simp only [hBA, ↓reduceIte, zero_div]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun B _ ↦ hterm B, ← Finset.sum_div]
  congr 1; simp only [Finset.sum_filter]
  have hpull : ∀ B : Finset Ω,
      (if ((B : Set Ω) ∩ A).Nonempty then ∑ C : Finset Ω, if C ∩ E = B then m C else 0 else 0) =
      ∑ C : Finset Ω, if C ∩ E = B then (if ((B : Set Ω) ∩ A).Nonempty then m C else 0) else 0 :=
    fun B ↦ by by_cases h : ((B : Set Ω) ∩ A).Nonempty <;> simp [h]
  rw [Finset.sum_congr rfl fun B _ ↦ hpull B, Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ (C ∩ E)]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.coe_inter]
  rw [show ((C : Set Ω) ∩ (E : Set Ω)) ∩ A = (C : Set Ω) ∩ (A ∩ (E : Set Ω)) by
    ext x; simp only [Set.mem_inter_iff]; tauto]

/-- On a finite state space, `beliefOfMass (dempsterMass (finsetMass ν) E)` equals
`capDempsterLower`. -/
theorem beliefOfMass_dempsterMass_eq_capDempsterLower {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ν : Set Ω → ℝ} (h1 : ν Set.univ = 1) {E : Finset Ω}
    (hE : 0 < conjugateCap ν (E : Set Ω)) (A : Set Ω) :
    beliefOfMass (dempsterMass (finsetMass ν) E) A = capDempsterLower ν A (E : Set Ω) := by
  have h := conjugateCap_beliefOfMass_dempsterMass_eq_capDempsterUpper h1 hE Aᶜ
  have hcc := congr_fun (conjugateCap_conjugateCap
    (beliefOfMass (dempsterMass (finsetMass ν) E))) A
  rw [← hcc, conjugateCap_apply, h, capDempsterLower_apply]

/-- For a belief function `ν` on a finite discrete measurable space with `0 < conjugateCap ν E`,
`capDempsterLower ν · E` is a belief function. -/
theorem isBeliefFunction_capDempsterLower {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν) {E : Set Ω}
    (hE : 0 < conjugateCap ν E) : IsBeliefFunction (fun A ↦ capDempsterLower ν A E) := by
  classical
  let _instFin := Fintype.ofFinite Ω
  let Ef : Finset Ω := E.toFinset
  have hEf : (Ef : Set Ω) = E := Set.coe_toFinset E
  have h1 : ν Set.univ = 1 := hbel.isNormChoquetCapacity.apply_univ
  have hnn := (isBeliefFunction_iff_finsetMass_nonneg.mp hbel).2.2
  have hdenom : 0 < ∑ C' : Finset Ω with (C' ∩ Ef).Nonempty, finsetMass ν C' := by
    rwa [dempsterMass_denom_eq_conjugateCap h1 Ef, hEf]
  have heq : (fun A ↦ capDempsterLower ν A E) =
      beliefOfMass (dempsterMass (finsetMass ν) Ef) := by
    ext A; rw [← hEf, beliefOfMass_dempsterMass_eq_capDempsterLower h1 (hEf.symm ▸ hE) A]
  rw [heq]
  exact isBeliefFunction_beliefOfMass (dempsterMass_empty _ Ef) (sum_dempsterMass_eq_one hdenom)
    (dempsterMass_nonneg hnn Ef)

section CredalDempster
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `dempsterUpperProb 𝓟 ∅ E = 0` for every `𝓟` and `E`. -/
theorem dempsterUpperProb_empty (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    dempsterUpperProb 𝓟 ∅ E = 0 := by simp
/-- `dempsterUpperProb 𝓟 Set.univ E = 1` whenever `0 < credalUpperProb 𝓟 E`. -/
theorem dempsterUpperProb_univ {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : 0 < credalUpperProb 𝓟 E) : dempsterUpperProb 𝓟 Set.univ E = 1 := by simp [hE.ne']
/-- `dempsterLowerProb 𝓟 ∅ E = 0` whenever `0 < credalUpperProb 𝓟 E`. -/
theorem dempsterLowerProb_empty {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : 0 < credalUpperProb 𝓟 E) : dempsterLowerProb 𝓟 ∅ E = 0 := by simp [hE.ne']
/-- `dempsterLowerProb 𝓟 Set.univ E = 1` for every `𝓟` and `E`. -/
theorem dempsterLowerProb_univ (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    dempsterLowerProb 𝓟 Set.univ E = 1 := by simp
/-- On a nonempty credal set `𝓟`, `dempsterUpperProb 𝓟 A E ∈ [0, 1]`. -/
theorem dempsterUpperProb_mem_Icc {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (A E : Set Ω) : dempsterUpperProb 𝓟 A E ∈ Set.Icc 0 1 := by
  rw [dempsterUpperProb_apply]
  exact ⟨div_nonneg (credalUpperProb_nonneg h𝓟 (A ∩ E)) (credalUpperProb_nonneg h𝓟 E),
    div_le_one_of_le₀ (credalUpperProb_mono_set h𝓟 Set.inter_subset_right)
      (credalUpperProb_nonneg h𝓟 E)⟩
/-- On a nonempty credal set `𝓟`, `dempsterLowerProb 𝓟 A E ∈ [0, 1]`. -/
theorem dempsterLowerProb_mem_Icc {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (A E : Set Ω) : dempsterLowerProb 𝓟 A E ∈ Set.Icc 0 1 := by
  have hmem := dempsterUpperProb_mem_Icc h𝓟 Aᶜ E
  rw [dempsterLowerProb_apply]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
/-- On a nonempty credal set `𝓟` with `0 < credalUpperProb 𝓟 E`,
`dempsterLowerProb 𝓟 A E ≤ dempsterUpperProb 𝓟 A E`. -/
theorem dempsterLowerProb_le_dempsterUpperProb {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (A : Set Ω) {E : Set Ω} (hE : 0 < credalUpperProb 𝓟 E) :
    dempsterLowerProb 𝓟 A E ≤ dempsterUpperProb 𝓟 A E := by
  have hunion : (A ∩ E) ∪ (Aᶜ ∩ E) = E := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hsub : credalUpperProb 𝓟 E ≤
      credalUpperProb 𝓟 (A ∩ E) + credalUpperProb 𝓟 (Aᶜ ∩ E) := by
    have hu := ProbabilityTheory.upperProb_union_le (measureSet_nonempty.mpr h𝓟)
      (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) (A ∩ E) (Aᶜ ∩ E)
    rw [hunion] at hu; simpa only [credalUpperProb_def] using hu
  rw [dempsterLowerProb_apply, dempsterUpperProb_apply, dempsterUpperProb_apply,
    sub_le_iff_le_add, ← add_div, one_le_div hE]; linarith

end CredalDempster

/-- On a finite discrete measurable space, `dempsterUpperProb (compatibleCore ν) A E` equals
`capDempsterUpper ν A E`. -/
theorem dempsterUpperProb_compatibleCore_eq_capDempsterUpper {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) (A E : Set Ω) :
    dempsterUpperProb (compatibleCore ν) A E = capDempsterUpper ν A E := by
  rw [dempsterUpperProb_apply, credalUpperProb_compatibleCore_of_isBeliefFunction hbel (A ∩ E),
    credalUpperProb_compatibleCore_of_isBeliefFunction hbel E, capDempsterUpper_apply]
/-- On a finite discrete measurable space, `dempsterLowerProb (compatibleCore ν) A E` equals
`capDempsterLower ν A E`. -/
theorem dempsterLowerProb_compatibleCore_eq_capDempsterLower {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) (A E : Set Ω) :
    dempsterLowerProb (compatibleCore ν) A E = capDempsterLower ν A E := by
  rw [dempsterLowerProb_apply, capDempsterLower_apply,
    dempsterUpperProb_compatibleCore_eq_capDempsterUpper hbel Aᶜ E]
/-- On a finite discrete measurable space with `IsBeliefFunction ν` and `0 < conjugateCap ν E`,
`compatibleCore (capDempsterLower ν · E)` is nonempty and recovers `capDempsterLower` and
`capDempsterUpper`. -/
theorem credalLowerProb_compatibleCore_capDempsterLower {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {E : Set Ω} (hE : 0 < conjugateCap ν E) :
    (compatibleCore (fun A ↦ capDempsterLower ν A E)).Nonempty ∧
      (∀ A : Set Ω,
        credalLowerProb (compatibleCore (fun A ↦ capDempsterLower ν A E)) A =
          capDempsterLower ν A E) ∧
      (∀ A : Set Ω,
        credalUpperProb (compatibleCore (fun A ↦ capDempsterLower ν A E)) A =
          capDempsterUpper ν A E) := by
  have hbelD := isBeliefFunction_capDempsterLower hbel hE
  obtain ⟨hne, hlow⟩ := credalLowerProb_compatibleCore_of_isBeliefFunction hbelD
  refine ⟨hne, hlow, fun A ↦ ?_⟩
  rw [credalUpperProb_compatibleCore_of_isBeliefFunction hbelD A, conjugateCap_apply,
    capDempsterLower_apply, compl_compl]; ring

section DempsterErratum

/-- **Erratum counterexample** on `Bool` (`m {false} = 1/2`, `m {true} = 1/2`, `E = {true}`):
`beliefOfMass m` is a belief function with `0 < beliefOfMass m E`, yet the unguarded literal
formula `dempsterMassLiteral m E` assigns `1 ≠ 0` to `∅` and has total mass `2 ≠ 1`. -/
theorem dempsterMass_literal_empty_counterexample :
    ∃ (m : Finset Bool → ℝ) (E : Finset Bool),
      m ∅ = 0 ∧ (∀ B : Finset Bool, 0 ≤ m B) ∧ (∑ B : Finset Bool, m B = 1) ∧
      IsBeliefFunction (beliefOfMass m) ∧ 0 < beliefOfMass m (E : Set Bool) ∧
      0 < conjugateCap (beliefOfMass m) (E : Set Bool) ∧
      dempsterMassLiteral m E ∅ = 1 ∧ dempsterMassLiteral m E ∅ ≠ 0 ∧
      (∑ B : Finset Bool, dempsterMassLiteral m E B) = 2 ∧
      (∑ B : Finset Bool, dempsterMassLiteral m E B) ≠ 1 := by
  let m : Finset Bool → ℝ := fun B ↦
    if B = ({false} : Finset Bool) then 1 / 2
    else if B = ({true} : Finset Bool) then 1 / 2 else 0
  let E : Finset Bool := {true}
  have hm0 : m ∅ = 0 := by simp [m]
  have hm_f : m {false} = 1 / 2 := by simp [m]
  have hm_t : m {true} = 1 / 2 := by simp [m, show ({true} : Finset Bool) ≠ {false} by decide]
  have hm_ft : m {false, true} = 0 := by
    simp [m, show ({false, true} : Finset Bool) ≠ {false} by decide,
      show ({false, true} : Finset Bool) ≠ {true} by decide]
  have hmnn : ∀ B : Finset Bool, 0 ≤ m B := fun B ↦ by dsimp only [m]; split_ifs <;> norm_num
  have huniv : (Finset.univ : Finset (Finset Bool)) =
      {∅, ({false} : Finset Bool), ({true} : Finset Bool), ({false, true} : Finset Bool)} := by
    decide
  have hm1 : ∑ B : Finset Bool, m B = 1 := by
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
      hm0, hm_f, hm_t, hm_ft] <;> [norm_num; decide; decide; decide]
  have hbel : IsBeliefFunction (beliefOfMass m) := isBeliefFunction_beliefOfMass hm0 hm1 hmnn
  have hPE : beliefOfMass m (E : Set Bool) = 1 / 2 := by
    rw [beliefOfMass_coe, show E.powerset = {∅, ({true} : Finset Bool)} by decide,
      Finset.sum_insert, Finset.sum_singleton, hm0, hm_t] <;> [norm_num; decide]
  have hdenom : (∑ C' : Finset Bool with (C' ∩ E).Nonempty, m C') = 1 / 2 := by
    rw [show (Finset.univ.filter fun C' : Finset Bool ↦ (C' ∩ E).Nonempty) =
      {({true} : Finset Bool), ({false, true} : Finset Bool)} by decide,
      Finset.sum_insert, Finset.sum_singleton, hm_t, hm_ft] <;> [norm_num; decide]
  have hconj : conjugateCap (beliefOfMass m) (E : Set Bool) = 1 / 2 := by
    rw [← dempsterMass_denom_eq_conjugateCap hbel.isNormChoquetCapacity.apply_univ E,
      finsetMass_beliefOfMass, hdenom]
  have hlit_emp : dempsterMassLiteral m E ∅ = 1 := by
    rw [dempsterMassLiteral_apply, hdenom, show (Finset.univ.filter fun C ↦ C ∩ E = ∅) =
      {∅, ({false} : Finset Bool)} by decide, Finset.sum_insert, Finset.sum_singleton, hm0,
      hm_f] <;> [norm_num; decide]
  have hlit_f : dempsterMassLiteral m E {false} = 0 := by
    rw [dempsterMassLiteral_apply, hdenom, show (Finset.univ.filter fun C ↦
      C ∩ E = ({false} : Finset Bool)) = ∅ by decide]; simp
  have hlit_t : dempsterMassLiteral m E {true} = 1 := by
    rw [dempsterMassLiteral_apply, hdenom, show (Finset.univ.filter fun C ↦
      C ∩ E = ({true} : Finset Bool)) = {({true} : Finset Bool), ({false, true} : Finset Bool)}
      by decide, Finset.sum_insert, Finset.sum_singleton, hm_t, hm_ft] <;> [norm_num; decide]
  have hlit_ft : dempsterMassLiteral m E {false, true} = 0 := by
    rw [dempsterMassLiteral_apply, hdenom, show (Finset.univ.filter fun C ↦
      C ∩ E = ({false, true} : Finset Bool)) = ∅ by decide]; simp
  have hsum_lit : (∑ B : Finset Bool, dempsterMassLiteral m E B) = 2 := by
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
      hlit_emp, hlit_f, hlit_t, hlit_ft] <;> [norm_num; decide; decide; decide]
  exact ⟨m, E, hm0, hmnn, hm1, hbel, by linarith, by linarith, hlit_emp,
    by rw [hlit_emp]; norm_num, hsum_lit, by rw [hsum_lit]; norm_num⟩

end DempsterErratum
end DempsterUpdating

/-! ### 3. Gärdenfors' generalized imaging updating rule -/

section GardenforsImaging

/-- **Gärdenfors' generalized imaging kernel** on a finite state space relative to evidence `E`:
`f B X ∈ [0, 1]`, `∑ B, f B X = 1`, `f B X = 0` whenever `B ⊆ Eᶜ`, and `f ∅ X = 0`. -/
def IsImagingKernel {Ω : Type*} [Fintype Ω] (E : Set Ω) (f : Finset Ω → Finset Ω → ℝ) : Prop :=
  (∀ B X : Finset Ω, 0 ≤ f B X ∧ f B X ≤ 1) ∧ (∀ X : Finset Ω, ∑ B : Finset Ω, f B X = 1) ∧
  (∀ B X : Finset Ω, (B : Set Ω) ⊆ Eᶜ → f B X = 0) ∧ (∀ X : Finset Ω, f ∅ X = 0)
/-- Definitional unfolding of `IsImagingKernel`. -/
theorem isImagingKernel_def {Ω : Type*} [Fintype Ω] (E : Set Ω) (f : Finset Ω → Finset Ω → ℝ) :
    IsImagingKernel E f = ((∀ B X : Finset Ω, 0 ≤ f B X ∧ f B X ≤ 1) ∧
      (∀ X : Finset Ω, ∑ B : Finset Ω, f B X = 1) ∧
      (∀ B X : Finset Ω, (B : Set Ω) ⊆ Eᶜ → f B X = 0) ∧ (∀ X : Finset Ω, f ∅ X = 0)) := by rfl
@[simp, grind =] theorem isImagingKernel_iff {Ω : Type*} [Fintype Ω] {E : Set Ω}
    {f : Finset Ω → Finset Ω → ℝ} : IsImagingKernel E f ↔
      (∀ B X : Finset Ω, 0 ≤ f B X ∧ f B X ≤ 1) ∧ (∀ X : Finset Ω, ∑ B : Finset Ω, f B X = 1) ∧
      (∀ B X : Finset Ω, (B : Set Ω) ⊆ Eᶜ → f B X = 0) ∧ (∀ X : Finset Ω, f ∅ X = 0) := by rfl

/-- Every entry `f B X` of an imaging kernel lies in `[0, 1]`. -/
theorem IsImagingKernel.mem_Icc {Ω : Type*} [Fintype Ω] {E : Set Ω}
    {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) (B X : Finset Ω) :
    f B X ∈ Set.Icc 0 1 := hf.1 B X
/-- Each column `B ↦ f B X` of an imaging kernel sums to `1`. -/
theorem IsImagingKernel.sum_eq_one {Ω : Type*} [Fintype Ω] {E : Set Ω}
    {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) (X : Finset Ω) :
    ∑ B : Finset Ω, f B X = 1 := hf.2.1 X
/-- An imaging kernel vanishes whenever `B ⊆ Eᶜ`. -/
theorem IsImagingKernel.eq_zero_of_subset_compl {Ω : Type*} [Fintype Ω] {E : Set Ω}
    {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) {B : Finset Ω} (X : Finset Ω)
    (hB : (B : Set Ω) ⊆ Eᶜ) : f B X = 0 := hf.2.2.1 B X hB
/-- An imaging kernel vanishes on `∅`. -/
theorem IsImagingKernel.apply_empty {Ω : Type*} [Fintype Ω] {E : Set Ω}
    {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) (X : Finset Ω) :
    f ∅ X = 0 := hf.2.2.2 X

/-- **Gärdenfors' generalized imaging mass function** `m^I(A | E) = ∑ X, f A X * m X`. -/
noncomputable def imagingMass {Ω : Type*} [Fintype Ω] (f : Finset Ω → Finset Ω → ℝ)
    (m : Finset Ω → ℝ) (A : Finset Ω) : ℝ := ∑ X : Finset Ω, f A X * m X
/-- Definitional unfolding of `imagingMass`. -/
theorem imagingMass_def {Ω : Type*} [Fintype Ω] (f : Finset Ω → Finset Ω → ℝ)
    (m : Finset Ω → ℝ) : imagingMass f m = fun A ↦ ∑ X : Finset Ω, f A X * m X := by rfl
@[simp, grind =] theorem imagingMass_apply {Ω : Type*} [Fintype Ω] (f : Finset Ω → Finset Ω → ℝ)
    (m : Finset Ω → ℝ) (A : Finset Ω) :
    imagingMass f m A = ∑ X : Finset Ω, f A X * m X := by rfl

/-- **Gärdenfors' generalized imaging lower probability**
`beliefOfMass (imagingMass f (finsetMass ν))`. -/
noncomputable def imagingLowerProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Set Ω → ℝ)
    (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) : ℝ :=
  beliefOfMass (imagingMass f (finsetMass ν)) A
/-- Definitional unfolding of `imagingLowerProb`. -/
theorem imagingLowerProb_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Set Ω → ℝ)
    (f : Finset Ω → Finset Ω → ℝ) :
    imagingLowerProb ν f = beliefOfMass (imagingMass f (finsetMass ν)) := by rfl
@[simp, grind =] theorem imagingLowerProb_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : Set Ω → ℝ) (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    imagingLowerProb ν f A = beliefOfMass (imagingMass f (finsetMass ν)) A := by rfl

/-- **Gärdenfors' generalized imaging upper probability**
`conjugateCap (imagingLowerProb ν f)`. -/
noncomputable def imagingUpperProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Set Ω → ℝ)
    (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) : ℝ :=
  conjugateCap (imagingLowerProb ν f) A
/-- Definitional unfolding of `imagingUpperProb`. -/
theorem imagingUpperProb_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Set Ω → ℝ)
    (f : Finset Ω → Finset Ω → ℝ) :
    imagingUpperProb ν f = conjugateCap (imagingLowerProb ν f) := by rfl
@[simp, grind =] theorem imagingUpperProb_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : Set Ω → ℝ) (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    imagingUpperProb ν f A = conjugateCap (imagingLowerProb ν f) A := by rfl

/-- Under any imaging kernel `f`, `imagingMass f m ∅ = 0`. -/
theorem imagingMass_empty {Ω : Type*} [Fintype Ω] {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ}
    (hf : IsImagingKernel E f) (m : Finset Ω → ℝ) : imagingMass f m ∅ = 0 := by
  rw [imagingMass_apply]; exact Finset.sum_eq_zero fun X _ ↦ by rw [hf.apply_empty X, zero_mul]
/-- Under any imaging kernel `f`, `imagingMass f m` is nonnegative when `m` is nonnegative. -/
theorem imagingMass_nonneg {Ω : Type*} [Fintype Ω] {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ}
    (hf : IsImagingKernel E f) {m : Finset Ω → ℝ} (hm : ∀ X : Finset Ω, 0 ≤ m X)
    (A : Finset Ω) : 0 ≤ imagingMass f m A := by
  rw [imagingMass_apply]; exact Finset.sum_nonneg fun X _ ↦ mul_nonneg (hf.mem_Icc A X).1 (hm X)
/-- Under any imaging kernel `f`, `imagingMass f m` vanishes on subsets of `Eᶜ`. -/
theorem imagingMass_eq_zero_of_subset_compl {Ω : Type*} [Fintype Ω] {E : Set Ω}
    {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) (m : Finset Ω → ℝ)
    {A : Finset Ω} (hA : (A : Set Ω) ⊆ Eᶜ) : imagingMass f m A = 0 := by
  rw [imagingMass_apply]
  exact Finset.sum_eq_zero fun X _ ↦ by rw [hf.eq_zero_of_subset_compl X hA, zero_mul]
/-- Under any imaging kernel `f`, `imagingMass f m` sums to `1` whenever `m` sums to `1`. -/
theorem sum_imagingMass_eq_one {Ω : Type*} [Fintype Ω] {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ}
    (hf : IsImagingKernel E f) {m : Finset Ω → ℝ} (hm1 : ∑ X : Finset Ω, m X = 1) :
    ∑ A : Finset Ω, imagingMass f m A = 1 := by
  simp only [imagingMass_apply]; rw [Finset.sum_comm]
  calc ∑ X : Finset Ω, ∑ A : Finset Ω, f A X * m X
      = ∑ X : Finset Ω, (∑ A : Finset Ω, f A X) * m X :=
        Finset.sum_congr rfl fun X _ ↦ (Finset.sum_mul _ _ (m X)).symm
    _ = ∑ X : Finset Ω, m X := by simp [hf.sum_eq_one]
    _ = 1 := hm1
/-- Gärdenfors' generalized imaging of a belief function `ν` under any imaging kernel `f` is again
a belief function. -/
theorem isBeliefFunction_imagingLowerProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν)
    {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) :
    IsBeliefFunction (imagingLowerProb ν f) := by
  have hm_nn := (isBeliefFunction_iff_finsetMass_nonneg.mp hbel).2.2
  have hm1 := sum_finsetMass_eq_one hbel.isNormChoquetCapacity.apply_univ
  rw [imagingLowerProb_def]
  exact isBeliefFunction_beliefOfMass (imagingMass_empty hf _)
    (sum_imagingMass_eq_one hf hm1) (imagingMass_nonneg hf hm_nn)
/-- The Möbius mass function of `imagingLowerProb ν f` is `imagingMass f (finsetMass ν)`. -/
theorem finsetMass_imagingLowerProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Set Ω → ℝ)
    (f : Finset Ω → Finset Ω → ℝ) :
    finsetMass (imagingLowerProb ν f) = imagingMass f (finsetMass ν) := by
  rw [imagingLowerProb_def, finsetMass_beliefOfMass]
/-- Under an imaging kernel for evidence `E`, `imagingLowerProb ν f Eᶜ = 0`. -/
theorem imagingLowerProb_compl_eq_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Set Ω → ℝ)
    {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) :
    imagingLowerProb ν f Eᶜ = 0 := by
  classical
  rw [imagingLowerProb_apply, beliefOfMass_apply]
  exact Finset.sum_eq_zero fun B hB ↦
    imagingMass_eq_zero_of_subset_compl hf _ (Finset.mem_filter.mp hB).2
/-- Under an imaging kernel for evidence `E`, `imagingUpperProb ν f E = 1`. -/
theorem imagingUpperProb_evidence_eq_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Set Ω → ℝ)
    {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) :
    imagingUpperProb ν f E = 1 := by
  rw [imagingUpperProb_apply, conjugateCap_apply, imagingLowerProb_compl_eq_zero ν hf, sub_zero]
/-- On a finite discrete measurable space, `imagingLowerProb ν f A ≤ imagingUpperProb ν f A`. -/
theorem imagingLowerProb_le_imagingUpperProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν)
    {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) (A : Set Ω) :
    imagingLowerProb ν f A ≤ imagingUpperProb ν f A := by
  have hadd := (isBeliefFunction_imagingLowerProb hbel hf).twoMonotone.add_compl_le_one
    (MeasurableSet.of_discrete (s := A))
  rw [imagingUpperProb_apply, conjugateCap_apply]; linarith
/-- On a finite discrete measurable space, the compatible core of `imagingLowerProb ν f` is
nonempty and its envelopes recover `imagingLowerProb ν f` and `imagingUpperProb ν f`. -/
theorem credalLowerProb_compatibleCore_imagingLowerProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν)
    {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) :
    (compatibleCore (imagingLowerProb ν f)).Nonempty ∧
      (∀ A : Set Ω,
        credalLowerProb (compatibleCore (imagingLowerProb ν f)) A = imagingLowerProb ν f A) ∧
      (∀ A : Set Ω,
        credalUpperProb (compatibleCore (imagingLowerProb ν f)) A = imagingUpperProb ν f A) := by
  have hbelI := isBeliefFunction_imagingLowerProb hbel hf
  obtain ⟨hne, hlow⟩ := credalLowerProb_compatibleCore_of_isBeliefFunction hbelI
  exact ⟨hne, hlow, fun A ↦ by
    rw [credalUpperProb_compatibleCore_of_isBeliefFunction hbelI A, imagingUpperProb_apply]⟩
/-- No imaging kernel can exist for the empty evidence set `E = ∅`. -/
theorem not_isImagingKernel_empty {Ω : Type*} [Fintype Ω] (f : Finset Ω → Finset Ω → ℝ) :
    ¬ IsImagingKernel (∅ : Set Ω) f := fun hf ↦ by
  have hsum := hf.sum_eq_one ∅
  have hzero : ∀ B : Finset Ω, f B ∅ = 0 := fun B ↦ hf.eq_zero_of_subset_compl ∅ (by simp)
  simp [hzero] at hsum
/-- Non-vacuity witness: whenever `E` is nonempty on a finite state space, an imaging kernel
`IsImagingKernel E f` exists. -/
theorem exists_isImagingKernel_of_nonempty {Ω : Type*} [Fintype Ω] {E : Set Ω} (hE : E.Nonempty) :
    ∃ f : Finset Ω → Finset Ω → ℝ, IsImagingKernel E f := by
  classical
  obtain ⟨x₀, hx₀⟩ := hE
  refine ⟨fun B _ ↦ if B = ({x₀} : Finset Ω) then 1 else 0,
    fun B _ ↦ by dsimp only; split_ifs <;> norm_num, fun _ ↦ by simp, fun B _ hB ↦ ?_,
    fun _ ↦ by simp⟩
  have hne : B ≠ {x₀} := by intro rfl; exact hB (by simp) hx₀
  simp [hne]
/-- An imaging kernel relative to `E` exists if and only if `E` is nonempty. -/
theorem exists_isImagingKernel_iff_nonempty {Ω : Type*} [Fintype Ω] {E : Set Ω} :
    (∃ f : Finset Ω → Finset Ω → ℝ, IsImagingKernel E f) ↔ E.Nonempty :=
  ⟨fun ⟨f, hf⟩ ↦ by_contra fun hemp ↦
    not_isImagingKernel_empty f ((Set.not_nonempty_iff_eq_empty.mp hemp) ▸ hf),
    exists_isImagingKernel_of_nonempty⟩

end GardenforsImaging

end Papers.arxiv_2301_05655
