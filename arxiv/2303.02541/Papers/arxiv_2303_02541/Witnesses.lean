module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihao Sheng, Yongsheng Song, "Continuous
   Ergodic Capacities", arXiv:2303.02541v1, https://arxiv.org/abs/2303.02541v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.TailBound
public import Papers.arxiv_2303_02541.ErgodicTheorem

/-!
# Intended-Domain Witnesses, Sharpness Examples, and Errata Counterexamples (`arXiv:2303.02541`)

This module constructs concrete dynamical systems and credal sets satisfying or refuting the
hypotheses and remarks of Yihao Sheng and Yongsheng Song, *Continuous Ergodic Capacities*
(`arXiv:2303.02541`):

1. **Multi-component continuous ergodic capacity witness (`Fin 4`)**: `fourPointSwap` and
   `fourPointCredal` form a continuous, $T$-invariant, $T$-ergodic capacity with **two distinct**
   ergodic components `fourComp01`, `fourComp23 ∈ ergodicSubset T (credalCore Pset)`, showing the
   structure and ergodic theorems are jointly inhabited on a genuinely multi-component system
   (`fourPoint_witness_nonvacuous`, `fourPoint_ergodic_witness`).
2. **Sharpness counterexamples**:
   - `not_isTInvariantCapacity_asymmetric` shows a continuous $T$-ergodic capacity on `Fin 2` can
     fail $T$-invariance (`{Measure.dirac 0, (1/3) • dirac 0 + (2/3) • dirac 1}` under `swap 0 1`).
   - `not_isTErgodicCapacity_twoPoint` shows a continuous $T$-invariant capacity on `Fin 2` can
     fail $T$-ergodicity (`{Measure.dirac 0, (1/2) • dirac 0 + (1/2) • dirac 1}` under `id`).
   - `not_isContinuousCapacity_natDiracCredal` shows the escaping-Dirac capacity `natDiracCredal`
     on `ℕ` fails continuity from above (`¬ IsContinuousCapacity natDiracCredal`).
3. **Source discrepancy counterexample (`Fin 2`, `Equiv.swap 0 1`)**: `twoPointCredal`
   `{Measure.dirac 0, Measure.dirac 1}` under `T := Equiv.swap (0 : Fin 2) 1` satisfies
   `IsContinuousCapacity`, `IsTInvariantCapacity`, and `IsTErgodicCapacity`, yet for
   `ξ := ({0} : Set (Fin 2)).indicator 1`:
   - `Θ₀ = {twoPointUnif}`, so `𝔼⁰[ξ] = 1 / 2 = C_V[ξ^*]` (refuting the claim in Remark 3.5 and
     the Abstract that `𝔼⁰[ξ]` is strictly smaller than `C_V[ξ^*]` generally), while
   - `𝔼[ξ] = upperExpectation (credalCore twoPointCredal) ξ = 1 > 1 / 2 = 𝔼⁰[ξ]` (clarifying
     that the Abstract's `\sup_{P \in \Theta} E_P[\xi]` differs from `\mathbb{E}^0[\xi]`, and that
     the strict gap holds against `𝔼[ξ]` and `C_V[ξ] = 1`, not against `C_V[ξ^*]`).

## Main declarations

* `Papers.«arxiv-2303.02541».fourPointSwap`, `Papers.«arxiv-2303.02541».fourPointCredal`:
  four-point two-orbit witness with two distinct ergodic measures.
* `Papers.«arxiv-2303.02541».fourPoint_witness_nonvacuous`,
  `Papers.«arxiv-2303.02541».fourPoint_ergodic_witness`: joint non-vacuity, two-component
  verification, and Birkhoff/Choquet evaluation on `Fin 4`.
* `Papers.«arxiv-2303.02541».not_isContinuousCapacity_natDiracCredal`,
  `Papers.«arxiv-2303.02541».not_isTInvariantCapacity_asymmetric`,
  `Papers.«arxiv-2303.02541».not_isTErgodicCapacity_twoPoint`: sharpness counterexamples separating
  continuity, invariance, and ergodicity.
* `Papers.«arxiv-2303.02541».twoPointSwap`, `Papers.«arxiv-2303.02541».twoPointCredal`,
  `Papers.«arxiv-2303.02541».twoPointUnif`, `Papers.«arxiv-2303.02541».twoPointInd0`:
  two-point involution counterexample.
* `Papers.«arxiv-2303.02541».errata_abstract_and_remark35_counterexample`: verified counterexample
  for the Abstract and Remark 3.5.

## Source correspondence

* `main.tex`:
  - Section 2 continuity vs invariance vs ergodicity sharpness:
    `not_isContinuousCapacity_natDiracCredal`, `not_isTInvariantCapacity_asymmetric`,
    `not_isTErgodicCapacity_twoPoint`.
  - Section 3 (`\label{main result}`, `\label{improve}` non-vacuity):
    `fourPoint_witness_nonvacuous`, `fourPoint_ergodic_witness`.
  - Abstract (line 62) and Section 3 (Remark 3.5, lines 204–206):
    `errata_abstract_and_remark35_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_02541

/-! ### 1. Continuity of finite credal capacities -/

section FiniteContinuity

private lemma isContinuousCapacity_of_finite {Ω : Type*} [MeasurableSpace Ω]
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q) (hfin : Pset.Finite) :
    IsContinuousCapacity Pset := fun A hA hanti hinter ↦ by
  have ht := tendsto_upperProb_iInter_of_antitone_of_finite hne hprob hfin hA hanti
  rwa [hinter, upperProb_empty] at ht

end FiniteContinuity

/-! ### 2. Two-component intended-domain witness on `Fin 4` -/

section FourPointWitness

/-- Involution on `Fin 4` swapping `{0, 1}` and `{2, 3}` (`0 ↔ 1`, `2 ↔ 3`). -/
def fourPointSwap : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- Definitional unfolding of `fourPointSwap`. -/
theorem fourPointSwap_def :
    fourPointSwap = fun x : Fin 4 ↦ match x with
      | 0 => 1
      | 1 => 0
      | 2 => 3
      | 3 => 2 :=
  rfl

/-- `fourPointSwap` is an involution. -/
@[simp, grind =]
theorem fourPointSwap_involutive (x : Fin 4) : fourPointSwap (fourPointSwap x) = x := by
  fin_cases x <;> rfl

/-- Measurability of `fourPointSwap` (under discrete measurable space on `Fin 4`). -/
theorem measurable_fourPointSwap : Measurable fourPointSwap := measurable_of_countable _

/-- Uniform probability measure on the first orbit `{0, 1}` of `Fin 4`. -/
noncomputable def fourComp01 : Measure (Fin 4) :=
  ((2⁻¹ : ℝ≥0) • Measure.dirac 0) + ((2⁻¹ : ℝ≥0) • Measure.dirac 1)

/-- Uniform probability measure on the second orbit `{2, 3}` of `Fin 4`. -/
noncomputable def fourComp23 : Measure (Fin 4) :=
  ((2⁻¹ : ℝ≥0) • Measure.dirac 2) + ((2⁻¹ : ℝ≥0) • Measure.dirac 3)

/-- Definitional unfolding of `fourComp01`. -/
theorem fourComp01_def :
    fourComp01 = ((2⁻¹ : ℝ≥0) • Measure.dirac 0) + ((2⁻¹ : ℝ≥0) • Measure.dirac 1) :=
  rfl

/-- Definitional unfolding of `fourComp23`. -/
theorem fourComp23_def :
    fourComp23 = ((2⁻¹ : ℝ≥0) • Measure.dirac 2) + ((2⁻¹ : ℝ≥0) • Measure.dirac 3) :=
  rfl

/-- `fourComp01` is a probability measure on `Fin 4`. -/
instance instIsProbabilityMeasure_fourComp01 : IsProbabilityMeasure fourComp01 := by
  rw [fourComp01_def]
  exact isProbabilityMeasure_smul_add_smul (by norm_num)

/-- `fourComp23` is a probability measure on `Fin 4`. -/
instance instIsProbabilityMeasure_fourComp23 : IsProbabilityMeasure fourComp23 := by
  rw [fourComp23_def]
  exact isProbabilityMeasure_smul_add_smul (by norm_num)

/-- Discrete four-Dirac credal set `{Measure.dirac 0, Measure.dirac 1, Measure.dirac 2,
Measure.dirac 3}` on `Fin 4`. Its credal core consists of all probability measures on `Fin 4`,
including non-invariant measures such as `Measure.dirac 0`, while its `fourPointSwap`-ergodic
components are precisely `fourComp01` and `fourComp23`. -/
noncomputable def fourPointCredal : Set (Measure (Fin 4)) :=
  {Measure.dirac 0, Measure.dirac 1, Measure.dirac 2, Measure.dirac 3}

/-- Definitional unfolding of `fourPointCredal`. -/
theorem fourPointCredal_def :
    fourPointCredal = {Measure.dirac 0, Measure.dirac 1, Measure.dirac 2, Measure.dirac 3} :=
  rfl

/-- Membership characterization for `fourPointCredal`. -/
@[simp, grind =]
theorem mem_fourPointCredal_iff {Q : Measure (Fin 4)} :
    Q ∈ fourPointCredal ↔
      Q = Measure.dirac 0 ∨ Q = Measure.dirac 1 ∨ Q = Measure.dirac 2 ∨ Q = Measure.dirac 3 := by
  simp [fourPointCredal_def]

private lemma invTwo_mul_indicator_one {α : Type*} (A : Set α) (k : α) :
    ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * A.indicator 1 k = A.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) k := by
  by_cases hk : k ∈ A <;> simp [hk]

private lemma fourComp01_apply (A : Set (Fin 4)) :
    fourComp01 A =
      A.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) 0 + A.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) 1 := by
  rw [fourComp01_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp only [ENNReal.smul_def, smul_eq_mul, invTwo_mul_indicator_one]

private lemma fourComp23_apply (A : Set (Fin 4)) :
    fourComp23 A =
      A.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) 2 + A.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) 3 := by
  rw [fourComp23_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp only [ENNReal.smul_def, smul_eq_mul, invTwo_mul_indicator_one]

private lemma fourPoint_invariants_mem_iff {A : Set (Fin 4)}
    (hA : MeasurableSet[MeasurableSpace.invariants fourPointSwap] A) :
    ((0 : Fin 4) ∈ A ↔ (1 : Fin 4) ∈ A) ∧ ((2 : Fin 4) ∈ A ↔ (3 : Fin 4) ∈ A) := by
  have hT : fourPointSwap ⁻¹' A = A :=
    ((MeasurableSpace.measurableSet_invariants (f := fourPointSwap)).mp hA).2
  have h1 : (1 : Fin 4) ∈ fourPointSwap ⁻¹' A ↔ (1 : Fin 4) ∈ A := by rw [hT]
  have h3 : (3 : Fin 4) ∈ fourPointSwap ⁻¹' A ↔ (3 : Fin 4) ∈ A := by rw [hT]
  simp only [mem_preimage, fourPointSwap_def] at h1 h3
  exact ⟨h1, h3⟩

private lemma measurePreserving_fourComp01 :
    MeasurePreserving fourPointSwap fourComp01 fourComp01 := by
  refine ⟨measurable_fourPointSwap, Measure.ext fun A _ ↦ ?_⟩
  rw [Measure.map_apply measurable_fourPointSwap MeasurableSet.of_discrete,
    fourComp01_apply, fourComp01_apply]
  have h0 : (0 : Fin 4) ∈ fourPointSwap ⁻¹' A ↔ (1 : Fin 4) ∈ A := by simp [fourPointSwap_def]
  have h1 : (1 : Fin 4) ∈ fourPointSwap ⁻¹' A ↔ (0 : Fin 4) ∈ A := by simp [fourPointSwap_def]
  classical
  simp only [indicator_apply, h0, h1, add_comm]

private lemma measurePreserving_fourComp23 :
    MeasurePreserving fourPointSwap fourComp23 fourComp23 := by
  refine ⟨measurable_fourPointSwap, Measure.ext fun A _ ↦ ?_⟩
  rw [Measure.map_apply measurable_fourPointSwap MeasurableSet.of_discrete,
    fourComp23_apply, fourComp23_apply]
  have h2 : (2 : Fin 4) ∈ fourPointSwap ⁻¹' A ↔ (3 : Fin 4) ∈ A := by simp [fourPointSwap_def]
  have h3 : (3 : Fin 4) ∈ fourPointSwap ⁻¹' A ↔ (2 : Fin 4) ∈ A := by simp [fourPointSwap_def]
  classical
  simp only [indicator_apply, h2, h3, add_comm]

private lemma ergodic_fourComp01 : Ergodic fourPointSwap fourComp01 := by
  refine Ergodic.of_preimage_eq measurePreserving_fourComp01 fun A _ hAT ↦ ?_
  have hA_inv : MeasurableSet[MeasurableSpace.invariants fourPointSwap] A :=
    (MeasurableSpace.measurableSet_invariants (f := fourPointSwap)).mpr
      ⟨MeasurableSet.of_discrete, hAT⟩
  have h01 := (fourPoint_invariants_mem_iff hA_inv).1
  rw [Filter.eventuallyEmptyOrUniv_iff']
  by_cases h0 : (0 : Fin 4) ∈ A
  · right
    have h1 : (1 : Fin 4) ∈ A := h01.mp h0
    rw [ae_eq_univ, prob_compl_eq_zero_iff MeasurableSet.of_discrete, fourComp01_apply,
      indicator_of_mem h0, indicator_of_mem h1, ENNReal.inv_two_add_inv_two]
  · left
    have h1 : (1 : Fin 4) ∉ A := mt h01.mpr h0
    rw [ae_eq_empty, fourComp01_apply, indicator_of_notMem h0, indicator_of_notMem h1, add_zero]

private lemma ergodic_fourComp23 : Ergodic fourPointSwap fourComp23 := by
  refine Ergodic.of_preimage_eq measurePreserving_fourComp23 fun A _ hAT ↦ ?_
  have hA_inv : MeasurableSet[MeasurableSpace.invariants fourPointSwap] A :=
    (MeasurableSpace.measurableSet_invariants (f := fourPointSwap)).mpr
      ⟨MeasurableSet.of_discrete, hAT⟩
  have h23 := (fourPoint_invariants_mem_iff hA_inv).2
  rw [Filter.eventuallyEmptyOrUniv_iff']
  by_cases h2 : (2 : Fin 4) ∈ A
  · right
    have h3 : (3 : Fin 4) ∈ A := h23.mp h2
    rw [ae_eq_univ, prob_compl_eq_zero_iff MeasurableSet.of_discrete, fourComp23_apply,
      indicator_of_mem h2, indicator_of_mem h3, ENNReal.inv_two_add_inv_two]
  · left
    have h3 : (3 : Fin 4) ∉ A := mt h23.mpr h2
    rw [ae_eq_empty, fourComp23_apply, indicator_of_notMem h2, indicator_of_notMem h3, add_zero]

private lemma fourPointCredal_nonempty : fourPointCredal.Nonempty :=
  ⟨Measure.dirac 0, by simp⟩

private lemma fourPointCredal_prob : ∀ Q ∈ fourPointCredal, IsProbabilityMeasure Q := by
  intro Q hQ
  rcases mem_fourPointCredal_iff.mp hQ with rfl | rfl | rfl | rfl <;> infer_instance

private lemma upperProb_fourPointCredal_of_nonempty {A : Set (Fin 4)} (hne : A.Nonempty) :
    upperProb fourPointCredal A = 1 := by
  obtain ⟨x, hx⟩ := hne
  have hmem : Measure.dirac x ∈ fourPointCredal := by
    fin_cases x <;> simp [fourPointCredal_def]
  have hle := upperProb_le_one fourPointCredal_nonempty fourPointCredal_prob A
  have hge := le_upperProb_of_mem fourPointCredal_prob hmem A
  have h1 : (Measure.dirac x).real A = 1 := by simp [measureReal_def, hx]
  linarith

private lemma fourPointCredal_mem_credalCore_iff {P : Measure (Fin 4)} :
    P ∈ credalCore fourPointCredal ↔ IsProbabilityMeasure P := by
  refine ⟨fun h ↦ h.1, fun hP ↦ ⟨hP, fun A _ ↦ ?_⟩⟩
  by_cases hne : A.Nonempty
  · rw [upperProb_fourPointCredal_of_nonempty hne]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty, upperProb_empty]

private lemma isContinuousCapacity_fourPointCredal : IsContinuousCapacity fourPointCredal := by
  have hfin : fourPointCredal.Finite := by
    rw [fourPointCredal_def]
    exact ((finite_singleton _).insert _).insert _ |>.insert _
  exact isContinuousCapacity_of_finite fourPointCredal_nonempty fourPointCredal_prob hfin

private lemma isTInvariantCapacity_fourPointCredal :
    IsTInvariantCapacity fourPointSwap fourPointCredal := by
  refine ⟨measurable_fourPointSwap, fun A _ ↦ ?_⟩
  by_cases hne : A.Nonempty
  · have hpre_ne : (fourPointSwap ⁻¹' A).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨fourPointSwap x, by simpa [mem_preimage, fourPointSwap_involutive] using hx⟩
    rw [upperProb_fourPointCredal_of_nonempty hne,
      upperProb_fourPointCredal_of_nonempty hpre_ne]
  · have hA_eq : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hA_eq, preimage_empty, upperProb_empty]

private lemma isTErgodicCapacity_fourPointCredal :
    IsTErgodicCapacity fourPointSwap fourPointCredal := fun A _ ↦ by
  by_cases hne : A.Nonempty
  · right; exact upperProb_fourPointCredal_of_nonempty hne
  · left; rw [Set.not_nonempty_iff_eq_empty.mp hne, upperProb_empty]

/-- **Intended-domain non-vacuity witness on `Fin 4`**: `fourPointCredal` under `fourPointSwap`
is continuous, `T`-invariant, and `T`-ergodic, has `fourComp01` and `fourComp23` as two distinct
ergodic components in `ergodicSubset`, and satisfies the conclusion of the structure theorem
(`Θ₀ = convexHull ℝ≥0 {fourComp01, fourComp23}`). -/
theorem fourPoint_witness_nonvacuous :
    fourPointCredal.Nonempty ∧
    (∀ Q ∈ fourPointCredal, IsProbabilityMeasure Q) ∧
    IsContinuousCapacity fourPointCredal ∧
    IsTInvariantCapacity fourPointSwap fourPointCredal ∧
    IsTErgodicCapacity fourPointSwap fourPointCredal ∧
    fourComp01 ∈ ergodicSubset fourPointSwap (credalCore fourPointCredal) ∧
    fourComp23 ∈ ergodicSubset fourPointSwap (credalCore fourPointCredal) ∧
    fourComp01 ≠ fourComp23 ∧
    ergodicSubset fourPointSwap (credalCore fourPointCredal) = {fourComp01, fourComp23} ∧
    invariantSubset fourPointSwap (credalCore fourPointCredal) =
      convexHull ℝ≥0 {fourComp01, fourComp23} := by
  have hcont := isContinuousCapacity_fourPointCredal
  have hinv := isTInvariantCapacity_fourPointCredal
  have herg := isTErgodicCapacity_fourPointCredal
  have h01_mem : fourComp01 ∈ ergodicSubset fourPointSwap (credalCore fourPointCredal) :=
    ⟨fourPointCredal_mem_credalCore_iff.mpr instIsProbabilityMeasure_fourComp01, ergodic_fourComp01⟩
  have h23_mem : fourComp23 ∈ ergodicSubset fourPointSwap (credalCore fourPointCredal) :=
    ⟨fourPointCredal_mem_credalCore_iff.mpr instIsProbabilityMeasure_fourComp23, ergodic_fourComp23⟩
  have hne_comp : fourComp01 ≠ fourComp23 := by
    intro h
    have h0 : fourComp01 ({0} : Set (Fin 4)) = fourComp23 ({0} : Set (Fin 4)) := by rw [h]
    rw [fourComp01_apply, fourComp23_apply,
      indicator_of_mem (mem_singleton (0 : Fin 4)),
      indicator_of_notMem (by decide),
      indicator_of_notMem (by decide),
      indicator_of_notMem (by decide)] at h0
    simp at h0
  have hset : ergodicSubset fourPointSwap (credalCore fourPointCredal) =
      {fourComp01, fourComp23} := by
    ext P
    constructor
    · rintro ⟨hP_core, hP_erg⟩
      have hP_prob := hP_core.1
      have hP_mp := hP_erg.toMeasurePreserving
      have hP_01 : P ({0, 1} : Set (Fin 4)) = 0 ∨ P ({0, 1} : Set (Fin 4)) = 1 := by
        have hT01 : fourPointSwap ⁻¹' ({0, 1} : Set (Fin 4)) = ({0, 1} : Set (Fin 4)) := by
          ext x; fin_cases x <;> simp [fourPointSwap_def]
        exact hP_erg.toPreErgodic.prob_eq_zero_or_one MeasurableSet.of_discrete.nullMeasurableSet
          (by rw [hT01])
      have h_eq_01 : P {0} = P {1} := by
        have hpre : fourPointSwap ⁻¹' ({0} : Set (Fin 4)) = {1} := by
          ext x; fin_cases x <;> simp [fourPointSwap_def]
        have hm := hP_mp.measure_preimage (s := ({0} : Set (Fin 4)))
          MeasurableSet.of_discrete.nullMeasurableSet
        rw [hpre] at hm
        exact hm.symm
      have h_eq_23 : P {2} = P {3} := by
        have hpre : fourPointSwap ⁻¹' ({2} : Set (Fin 4)) = {3} := by
          ext x; fin_cases x <;> simp [fourPointSwap_def]
        have hm := hP_mp.measure_preimage (s := ({2} : Set (Fin 4)))
          MeasurableSet.of_discrete.nullMeasurableSet
        rw [hpre] at hm
        exact hm.symm
      have h_univ_sum : P {0} + P {1} + P {2} + P {3} = 1 := by
        have huniv : (univ : Set (Fin 4)) = (({0} ∪ {1}) ∪ {2}) ∪ {3} := by
          ext x; fin_cases x <;> simp
        have hd01 : Disjoint ({0} : Set (Fin 4)) {1} := by simp
        have hd012 : Disjoint ({0} ∪ {1} : Set (Fin 4)) {2} := by simp
        have hd0123 : Disjoint (({0} ∪ {1}) ∪ {2} : Set (Fin 4)) {3} := by simp
        have h1 : P ((({0} ∪ {1}) ∪ {2}) ∪ {3}) = 1 := by
          rw [← huniv]; exact measure_univ
        rwa [measure_union hd0123 MeasurableSet.of_discrete,
          measure_union hd012 MeasurableSet.of_discrete,
          measure_union hd01 MeasurableSet.of_discrete] at h1
      have hhalf : ∀ a : ℝ≥0∞, 2 * a = 1 → a = 2⁻¹ := fun a ha ↦ by
        have hmul : (2 : ℝ≥0∞) * a = 2 * 2⁻¹ := by
          rw [ha]; exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
        exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hmul
      rcases hP_01 with h0 | h1
      · have h0' : P {0} + P {1} = 0 := by
          have hd : Disjoint ({0} : Set (Fin 4)) {1} := by simp
          rw [show ({0, 1} : Set (Fin 4)) = {0} ∪ {1} from rfl,
            measure_union hd MeasurableSet.of_discrete] at h0
          exact h0
        have hp0 : P {0} = 0 := (add_eq_zero.mp h0').1
        have hp1 : P {1} = 0 := (add_eq_zero.mp h0').2
        rw [hp0, hp1, zero_add, zero_add, h_eq_23, ← two_mul] at h_univ_sum
        have hp3 : P {3} = 2⁻¹ := hhalf (P {3}) h_univ_sum
        have hp2 : P {2} = 2⁻¹ := h_eq_23.trans hp3
        right
        refine Measure.ext_of_singleton fun x ↦ ?_
        rw [fourComp23_apply]
        fin_cases x
        · simp [hp0]
        · simp [hp1]
        · simp [hp2]
        · simp [hp3]
      · have hd01 : Disjoint ({0} : Set (Fin 4)) {1} := by simp
        have h1' : P {0} + P {1} = 1 := by
          rw [show ({0, 1} : Set (Fin 4)) = {0} ∪ {1} from rfl,
            measure_union hd01 MeasurableSet.of_discrete] at h1
          exact h1
        rw [h_eq_01, ← two_mul] at h1'
        have hp1 : P {1} = 2⁻¹ := hhalf (P {1}) h1'
        have hp0 : P {0} = 2⁻¹ := h_eq_01.trans hp1
        have hadd23 : P {2} + P {3} = 0 := by
          have hc : ({0, 1} : Set (Fin 4))ᶜ = {2} ∪ {3} := by
            ext x; fin_cases x <;> simp
          have hc0 : P ({0, 1} : Set (Fin 4))ᶜ = 0 :=
            (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr h1
          rw [hc, measure_union (by simp : Disjoint ({2} : Set (Fin 4)) {3})
            MeasurableSet.of_discrete] at hc0
          exact hc0
        have hp2 : P {2} = 0 := (add_eq_zero.mp hadd23).1
        have hp3 : P {3} = 0 := (add_eq_zero.mp hadd23).2
        left
        refine Measure.ext_of_singleton fun x ↦ ?_
        rw [fourComp01_apply]
        fin_cases x
        · simp [hp0]
        · simp [hp1]
        · simp [hp2]
        · simp [hp3]
    · intro hP
      rcases hP with rfl | rfl
      · exact h01_mem
      · exact h23_mem
  have hch : invariantSubset fourPointSwap (credalCore fourPointCredal) =
      convexHull ℝ≥0 {fourComp01, fourComp23} := by
    rw [invariantSubset_eq_convexHull_ergodicSubset fourPointCredal_nonempty fourPointCredal_prob
      hcont hinv herg, hset]
  exact ⟨fourPointCredal_nonempty, fourPointCredal_prob, hcont, hinv, herg, h01_mem, h23_mem,
    hne_comp, hset, hch⟩

/-- Multi-component Birkhoff and Choquet witness on `Fin 4`: for the two-component system
`fourPointCredal` under `fourPointSwap` and the asymmetric observable `ξ = 1_{{0}}`, the invariant
upper expectations and Choquet integrals of `ξ^*` and `-ξ^*` equal `1 / 2` and `0` respectively,
and every measure in `credalCore fourPointCredal` assigns full measure to Birkhoff convergence in
`[0, 1 / 2]`. -/
theorem fourPoint_ergodic_witness :
    let ξ : Fin 4 → ℝ := ({0} : Set (Fin 4)).indicator 1
    upperExpectation (invariantSubset fourPointSwap (credalCore fourPointCredal)) ξ = (1 / 2 : ℝ) ∧
    upperExpectation (invariantSubset fourPointSwap (credalCore fourPointCredal)) (-ξ) = 0 ∧
    choquetIntegral (upperProb fourPointCredal) (limsupBirkhoffAvg fourPointSwap ξ) =
      (1 / 2 : ℝ) ∧
    choquetIntegral (upperProb fourPointCredal) (fun ω ↦ -limsupBirkhoffAvg fourPointSwap ξ ω) = 0 ∧
    ∀ P ∈ credalCore fourPointCredal, ∀ᵐ ω ∂P, ∃ l : ℝ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ fourPointSwap ξ n ω) atTop (𝓝 l) ∧
        0 ≤ l ∧ l ≤ (1 / 2 : ℝ) := by
  intro ξ
  have hcont := isContinuousCapacity_fourPointCredal
  have hinv := isTInvariantCapacity_fourPointCredal
  have herg := isTErgodicCapacity_fourPointCredal
  obtain ⟨_, _, _, _, _, _, _, _, hset, _⟩ := fourPoint_witness_nonvacuous
  have hξ_meas : Measurable ξ := measurable_of_countable _
  have hξ_bdd : ∀ ω : Fin 4, |ξ ω| ≤ 1 := fun ω ↦ by
    fin_cases ω <;> simp [ξ]
  have hint01 : ∫ ω, ξ ω ∂fourComp01 = (1 / 2 : ℝ) := by
    rw [integral_indicator_one MeasurableSet.of_discrete, measureReal_def, fourComp01_apply,
      indicator_of_mem (mem_singleton (0 : Fin 4)), indicator_of_notMem (by decide), add_zero]
    simp
  have hint23 : ∫ ω, ξ ω ∂fourComp23 = 0 := by
    rw [integral_indicator_one MeasurableSet.of_discrete, measureReal_def, fourComp23_apply,
      indicator_of_notMem (by decide), indicator_of_notMem (by decide), add_zero,
      ENNReal.toReal_zero]
  have hΘ₀_ch : invariantSubset fourPointSwap (credalCore fourPointCredal) =
      convexHull ℝ≥0 {fourComp01, fourComp23} := by
    rw [invariantSubset_eq_convexHull_ergodicSubset fourPointCredal_nonempty fourPointCredal_prob
      hcont hinv herg, hset]
  have h01_inv : fourComp01 ∈ invariantSubset fourPointSwap (credalCore fourPointCredal) := by
    rw [hΘ₀_ch]; exact subset_convexHull ℝ≥0 _ (by simp)
  have h23_inv : fourComp23 ∈ invariantSubset fourPointSwap (credalCore fourPointCredal) := by
    rw [hΘ₀_ch]; exact subset_convexHull ℝ≥0 _ (by simp)
  have hbdd_pos : BddAbove ((fun P : Measure (Fin 4) ↦ ∫ ω, ξ ω ∂P) ''
      invariantSubset fourPointSwap (credalCore fourPointCredal)) := ⟨1, by
    rintro _ ⟨P, hP, rfl⟩
    have := hP.1.1
    dsimp only
    rw [integral_indicator_one MeasurableSet.of_discrete]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hbdd_neg : BddAbove ((fun P : Measure (Fin 4) ↦ ∫ ω, (-ξ) ω ∂P) ''
      invariantSubset fourPointSwap (credalCore fourPointCredal)) := ⟨0, by
    rintro _ ⟨P, hP, rfl⟩
    have := hP.1.1
    dsimp only
    rw [Pi.neg_def, integral_neg, integral_indicator_one MeasurableSet.of_discrete, neg_nonpos]
    exact measureReal_nonneg⟩
  have hmem_comb : ∀ P ∈ invariantSubset fourPointSwap (credalCore fourPointCredal),
      ∃ a b : ℝ≥0, a + b = 1 ∧ P = a • fourComp01 + b • fourComp23 := by
    intro P hP
    rw [hΘ₀_ch, convexHull_pair] at hP
    obtain ⟨a, b, _, _, hab, rfl⟩ := hP
    exact ⟨a, b, hab, rfl⟩
  have hE0 : upperExpectation (invariantSubset fourPointSwap (credalCore fourPointCredal)) ξ =
      (1 / 2 : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [upperExpectation_apply]
      refine csSup_le ⟨∫ ω, ξ ω ∂fourComp01, fourComp01, h01_inv, rfl⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨a, b, hab, rfl⟩ := hmem_comb P hP
      have ha_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
      have h_int : ∫ ω, ξ ω ∂(a • fourComp01 + b • fourComp23) = (a : ℝ) * (1 / 2 : ℝ) := by
        have hi01 : Integrable ξ (a • fourComp01) :=
          (Integrable.of_finite).smul_measure ENNReal.coe_ne_top
        have hi23 : Integrable ξ (b • fourComp23) :=
          (Integrable.of_finite).smul_measure ENNReal.coe_ne_top
        rw [integral_add_measure hi01 hi23, integral_smul_nnreal_measure,
          integral_smul_nnreal_measure, hint01, hint23, smul_zero, add_zero]
        rfl
      have ha_le : (a : ℝ) ≤ 1 := by linarith [b.coe_nonneg]
      dsimp only
      rw [h_int]
      nlinarith
    · have hle := le_upperExpectation_of_mem hbdd_pos h01_inv
      linarith
  have hE0_neg :
      upperExpectation (invariantSubset fourPointSwap (credalCore fourPointCredal)) (-ξ) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [upperExpectation_apply]
      refine csSup_le ⟨∫ ω, (-ξ) ω ∂fourComp23, fourComp23, h23_inv, rfl⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      have := hP.1.1
      dsimp only
      rw [Pi.neg_def, integral_neg, integral_indicator_one MeasurableSet.of_discrete, neg_nonpos]
      exact measureReal_nonneg
    · have hle := le_upperExpectation_of_mem hbdd_neg h23_inv
      have hint23_neg : ∫ ω, (-ξ) ω ∂fourComp23 = 0 := by
        rw [Pi.neg_def, integral_neg, hint23, neg_zero]
      linarith
  have hCV_pos : choquetIntegral (upperProb fourPointCredal) (limsupBirkhoffAvg fourPointSwap ξ) =
      (1 / 2 : ℝ) :=
    (choquetIntegral_limsupBirkhoffAvg_eq_upperExpectation fourPointCredal_nonempty
      fourPointCredal_prob hcont hinv herg hξ_meas hξ_bdd).trans hE0
  have hCV_neg :
      choquetIntegral (upperProb fourPointCredal) (fun ω ↦ -limsupBirkhoffAvg fourPointSwap ξ ω) =
        0 :=
    (choquetIntegral_neg_limsupBirkhoffAvg_eq_upperExpectation_neg fourPointCredal_nonempty
      fourPointCredal_prob hcont hinv herg hξ_meas hξ_bdd).trans hE0_neg
  refine ⟨hE0, hE0_neg, hCV_pos, hCV_neg, fun P hP ↦ ?_⟩
  filter_upwards [ae_tendsto_birkhoffAverage_bounds fourPointCredal_nonempty fourPointCredal_prob
    hcont hinv herg hP hξ_meas hξ_bdd] with ω ⟨l, hlim, hl1, hl2⟩
  rw [hE0_neg, neg_zero] at hl1
  rw [hE0] at hl2
  exact ⟨l, hlim, hl1, hl2⟩

end FourPointWitness

/-! ### 3. Hypothesis sharpness witnesses -/

section SharpnessWitnesses

/-- The escaping-Dirac credal set `natDiracCredal` on `ℕ` is not continuous from above
(`upperProb natDiracCredal (Set.Ici n) = 1` for all `n`, while `⋂ n, Set.Ici n = ∅`). -/
theorem not_isContinuousCapacity_natDiracCredal :
    ¬ IsContinuousCapacity natDiracCredal := fun hcont ↦ by
  have hinter : (⋂ n : ℕ, Set.Ici n) = ∅ := by
    ext n
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨n + 1, by omega⟩
  have hlim := hcont (fun n ↦ Set.Ici n) (fun _ ↦ MeasurableSet.of_discrete)
    (fun (_ _ : ℕ) h ↦ Set.Ici_subset_Ici.mpr h) hinter
  have hlim' : Tendsto (fun n : ℕ ↦ upperProb natDiracCredal (Set.Ici n)) atTop
      (𝓝 (upperProb natDiracCredal (⋂ n : ℕ, Set.Ici n))) := by
    rwa [upperProb_natDiracCredal_iInter_Ici]
  exact not_tendsto_upperProb_natDiracCredal_iInter hlim'

/-- Asymmetric singleton/two-point credal set `{Measure.dirac 0, (1/3) • dirac 0 + (2/3) • dirac 1}`
under `Equiv.swap (0 : Fin 2) 1` is continuous and `T`-ergodic (`I_T = {∅, univ}`), yet fails
`T`-invariance (`V({0}) = 1 ≠ 2/3 = V({1})`). -/
theorem not_isTInvariantCapacity_asymmetric :
    ∃ (T : Fin 2 → Fin 2) (Pset : Set (Measure (Fin 2))),
      Pset.Nonempty ∧ (∀ Q ∈ Pset, IsProbabilityMeasure Q) ∧
      IsContinuousCapacity Pset ∧ IsTErgodicCapacity T Pset ∧ ¬ IsTInvariantCapacity T Pset := by
  let T : Fin 2 → Fin 2 := Equiv.swap 0 1
  let Q₁ : Measure (Fin 2) := Measure.dirac 0
  let Q₂ : Measure (Fin 2) := ((1 / 3 : ℝ≥0) • Measure.dirac 0) + ((2 / 3 : ℝ≥0) • Measure.dirac 1)
  have hQ₂_prob : IsProbabilityMeasure Q₂ := isProbabilityMeasure_smul_add_smul (by norm_num)
  let Pset : Set (Measure (Fin 2)) := {Q₁, Q₂}
  have hne : Pset.Nonempty := ⟨Q₁, by simp [Pset]⟩
  have hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q := by
    rintro Q (rfl | rfl)
    · infer_instance
    · exact hQ₂_prob
  have hcont : IsContinuousCapacity Pset :=
    isContinuousCapacity_of_finite hne hprob ((finite_singleton Q₂).insert Q₁)
  have hinv_sets : ∀ A : Set (Fin 2),
      MeasurableSet[MeasurableSpace.invariants T] A → A = ∅ ∨ A = univ := fun A hA ↦ by
    have hT : T ⁻¹' A = A := ((MeasurableSpace.measurableSet_invariants (f := T)).mp hA).2
    have h01 : (0 : Fin 2) ∈ A ↔ (1 : Fin 2) ∈ A := by
      have h : (1 : Fin 2) ∈ T ⁻¹' A ↔ (1 : Fin 2) ∈ A := by rw [hT]
      simpa [T, Equiv.swap_apply_right] using h
    by_cases h0 : (0 : Fin 2) ∈ A
    · right; ext x; fin_cases x <;> simp [h0, h01.mp h0]
    · left; ext x; fin_cases x <;> simp [h0, mt h01.mpr h0]
  have herg : IsTErgodicCapacity T Pset := fun A hA ↦ by
    rcases hinv_sets A hA with rfl | rfl
    · left; exact upperProb_empty Pset
    · right; exact upperProb_univ hne hprob
  have hnot_inv : ¬ IsTInvariantCapacity T Pset := fun ⟨_, hV⟩ ↦ by
    have heq := hV ({0} : Set (Fin 2)) MeasurableSet.of_discrete
    have hpre : T ⁻¹' ({0} : Set (Fin 2)) = {1} := by
      ext x; fin_cases x <;> simp [T]
    rw [hpre] at heq
    have hV0 : upperProb Pset ({0} : Set (Fin 2)) = 1 := by
      refine le_antisymm (upperProb_le_one hne hprob _) ?_
      have h := le_upperProb_of_mem hprob (P := Q₁) (by simp [Pset]) ({0} : Set (Fin 2))
      simpa [Q₁, measureReal_def] using h
    have hV1 : upperProb Pset ({1} : Set (Fin 2)) = 2 / 3 := by
      rw [upperProb_apply]
      have himg : ((fun P : Measure (Fin 2) ↦ P.real ({1} : Set (Fin 2))) '' Pset) =
          {Q₁.real ({1} : Set (Fin 2)), Q₂.real ({1} : Set (Fin 2))} := by
        ext r; simp [Pset]
      rw [himg]
      have hq1 : Q₁.real ({1} : Set (Fin 2)) = 0 := by simp [Q₁, measureReal_def]
      have hq2 : Q₂.real ({1} : Set (Fin 2)) = 2 / 3 := by
        simp [Q₂, measureReal_def]
      rw [hq1, hq2, csSup_pair, max_eq_right (by norm_num)]
    linarith
  exact ⟨T, Pset, hne, hprob, hcont, herg, hnot_inv⟩

/-- Under `id : Fin 2 → Fin 2`, `{Measure.dirac 0, (1/2) • dirac 0 + (1/2) • dirac 1}` is
continuous and `T`-invariant, yet fails `T`-ergodicity (`V({1}) = 1 / 2 ∉ {0, 1}`). -/
theorem not_isTErgodicCapacity_twoPoint :
    ∃ (T : Fin 2 → Fin 2) (Pset : Set (Measure (Fin 2))),
      Pset.Nonempty ∧ (∀ Q ∈ Pset, IsProbabilityMeasure Q) ∧
      IsContinuousCapacity Pset ∧ IsTInvariantCapacity T Pset ∧ ¬ IsTErgodicCapacity T Pset := by
  let T : Fin 2 → Fin 2 := id
  let Q₁ : Measure (Fin 2) := Measure.dirac 0
  let Q₂ : Measure (Fin 2) := ((1 / 2 : ℝ≥0) • Measure.dirac 0) + ((1 / 2 : ℝ≥0) • Measure.dirac 1)
  have hQ₂_prob : IsProbabilityMeasure Q₂ := isProbabilityMeasure_smul_add_smul (by norm_num)
  let Pset : Set (Measure (Fin 2)) := {Q₁, Q₂}
  have hne : Pset.Nonempty := ⟨Q₁, by simp [Pset]⟩
  have hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q := by
    rintro Q (rfl | rfl)
    · infer_instance
    · exact hQ₂_prob
  have hcont : IsContinuousCapacity Pset :=
    isContinuousCapacity_of_finite hne hprob ((finite_singleton Q₂).insert Q₁)
  have hinv : IsTInvariantCapacity T Pset := ⟨measurable_id, fun _ _ ↦ rfl⟩
  have hnot_erg : ¬ IsTErgodicCapacity T Pset := fun herg ↦ by
    have h1_inv : MeasurableSet[MeasurableSpace.invariants T] ({1} : Set (Fin 2)) :=
      (MeasurableSpace.measurableSet_invariants (f := T)).mpr ⟨MeasurableSet.of_discrete, rfl⟩
    have hV1 : upperProb Pset ({1} : Set (Fin 2)) = 1 / 2 := by
      rw [upperProb_apply]
      have himg : ((fun P : Measure (Fin 2) ↦ P.real ({1} : Set (Fin 2))) '' Pset) =
          {Q₁.real ({1} : Set (Fin 2)), Q₂.real ({1} : Set (Fin 2))} := by
        ext r; simp [Pset]
      rw [himg]
      have hq1 : Q₁.real ({1} : Set (Fin 2)) = 0 := by simp [Q₁, measureReal_def]
      have hq2 : Q₂.real ({1} : Set (Fin 2)) = 1 / 2 := by
        simp [Q₂, measureReal_def]
      rw [hq1, hq2, csSup_pair, max_eq_right (by norm_num)]
    rcases herg ({1} : Set (Fin 2)) h1_inv with h0 | h1 <;> linarith
  exact ⟨T, Pset, hne, hprob, hcont, hinv, hnot_erg⟩

end SharpnessWitnesses

/-! ### 4. Source discrepancy counterexample on `(Fin 2, Equiv.swap 0 1)` -/

section ErrataCounterexample

/-- Involution swapping `0` and `1` on `Fin 2`. -/
def twoPointSwap : Fin 2 → Fin 2 := Equiv.swap 0 1

/-- Definitional unfolding of `twoPointSwap`. -/
theorem twoPointSwap_def : twoPointSwap = Equiv.swap (0 : Fin 2) 1 := rfl

/-- Measurability of `twoPointSwap`. -/
theorem measurable_twoPointSwap : Measurable twoPointSwap := measurable_of_countable _

/-- Two-Dirac credal family `{Measure.dirac 0, Measure.dirac 1}` on `Fin 2`. -/
noncomputable def twoPointCredal : Set (Measure (Fin 2)) :=
  {Measure.dirac 0, Measure.dirac 1}

/-- Definitional unfolding of `twoPointCredal`. -/
theorem twoPointCredal_def : twoPointCredal = {Measure.dirac 0, Measure.dirac 1} := rfl

/-- Unique invariant probability measure `(1 / 2) • dirac 0 + (1 / 2) • dirac 1` on `Fin 2` under
`twoPointSwap`. -/
noncomputable def twoPointUnif : Measure (Fin 2) :=
  ((2⁻¹ : ℝ≥0) • Measure.dirac 0) + ((2⁻¹ : ℝ≥0) • Measure.dirac 1)

/-- Definitional unfolding of `twoPointUnif`. -/
theorem twoPointUnif_def :
    twoPointUnif = ((2⁻¹ : ℝ≥0) • Measure.dirac 0) + ((2⁻¹ : ℝ≥0) • Measure.dirac 1) :=
  rfl

/-- `twoPointUnif` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasure_twoPointUnif : IsProbabilityMeasure twoPointUnif := by
  rw [twoPointUnif_def]
  exact isProbabilityMeasure_smul_add_smul (by norm_num)

private lemma twoPointUnif_apply (A : Set (Fin 2)) :
    twoPointUnif A =
      A.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) 0 + A.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) 1 := by
  rw [twoPointUnif_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp only [ENNReal.smul_def, smul_eq_mul, invTwo_mul_indicator_one]

/-- Bounded measurable indicator observable `ξ = 1_{{0}}` on `Fin 2`. -/
noncomputable def twoPointInd0 : Fin 2 → ℝ := ({0} : Set (Fin 2)).indicator 1

/-- Definitional unfolding of `twoPointInd0`. -/
theorem twoPointInd0_def : twoPointInd0 = ({0} : Set (Fin 2)).indicator 1 := rfl

private lemma twoPointCredal_nonempty : twoPointCredal.Nonempty :=
  ⟨Measure.dirac 0, by simp [twoPointCredal_def]⟩

private lemma twoPointCredal_prob : ∀ Q ∈ twoPointCredal, IsProbabilityMeasure Q := by
  rintro Q hQ
  rw [twoPointCredal_def] at hQ
  rcases hQ with rfl | rfl <;> infer_instance

private lemma upperProb_twoPointCredal_of_nonempty {A : Set (Fin 2)} (hne : A.Nonempty) :
    upperProb twoPointCredal A = 1 := by
  obtain ⟨x, hx⟩ := hne
  have hmem : Measure.dirac x ∈ twoPointCredal := by
    fin_cases x <;> simp [twoPointCredal_def]
  have hle := upperProb_le_one twoPointCredal_nonempty twoPointCredal_prob A
  have hge := le_upperProb_of_mem twoPointCredal_prob hmem A
  have h1 : (Measure.dirac x).real A = 1 := by simp [measureReal_def, hx]
  linarith

/-- Finite counterexample on `(Fin 2, twoPointSwap, twoPointCredal)`: the capacity is continuous,
`T`-invariant, and `T`-ergodic, with `Θ₀ = {twoPointUnif}`, `𝔼⁰[twoPointInd0] = 1 / 2 = C_V[ξ^*]`,
and `𝔼[twoPointInd0] = 1 = C_V[twoPointInd0]`. -/
theorem errata_abstract_and_remark35_counterexample :
    twoPointCredal.Nonempty ∧
    (∀ Q ∈ twoPointCredal, IsProbabilityMeasure Q) ∧
    IsContinuousCapacity twoPointCredal ∧
    IsTInvariantCapacity twoPointSwap twoPointCredal ∧
    IsTErgodicCapacity twoPointSwap twoPointCredal ∧
    invariantSubset twoPointSwap (credalCore twoPointCredal) = {twoPointUnif} ∧
    upperExpectation (invariantSubset twoPointSwap (credalCore twoPointCredal)) twoPointInd0 =
      (1 / 2 : ℝ) ∧
    choquetIntegral (upperProb twoPointCredal)
        (limsupBirkhoffAvg twoPointSwap twoPointInd0) = (1 / 2 : ℝ) ∧
    upperExpectation (credalCore twoPointCredal) twoPointInd0 = 1 ∧
    choquetIntegral (upperProb twoPointCredal) twoPointInd0 = 1 := by
  have hfin : twoPointCredal.Finite := by
    rw [twoPointCredal_def]
    exact (finite_singleton _).insert _
  have hcont : IsContinuousCapacity twoPointCredal :=
    isContinuousCapacity_of_finite twoPointCredal_nonempty twoPointCredal_prob hfin
  have hinv : IsTInvariantCapacity twoPointSwap twoPointCredal := by
    refine ⟨measurable_twoPointSwap, fun A _ ↦ ?_⟩
    by_cases hne : A.Nonempty
    · have hpre_ne : (twoPointSwap ⁻¹' A).Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨twoPointSwap x, by simpa [mem_preimage, twoPointSwap_def] using hx⟩
      rw [upperProb_twoPointCredal_of_nonempty hne,
        upperProb_twoPointCredal_of_nonempty hpre_ne]
    · have hA_eq : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hA_eq, preimage_empty, upperProb_empty]
  have herg : IsTErgodicCapacity twoPointSwap twoPointCredal := fun A _ ↦ by
    by_cases hne : A.Nonempty
    · right; exact upperProb_twoPointCredal_of_nonempty hne
    · left; rw [Set.not_nonempty_iff_eq_empty.mp hne, upperProb_empty]
  have hcore_eq : ∀ P : Measure (Fin 2),
      P ∈ credalCore twoPointCredal ↔ IsProbabilityMeasure P := fun P ↦ by
    refine ⟨fun h ↦ h.1, fun hP ↦ ⟨hP, fun A _ ↦ ?_⟩⟩
    by_cases hne : A.Nonempty
    · rw [upperProb_twoPointCredal_of_nonempty hne]
      exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty, upperProb_empty]
  have hUnif_inv : twoPointUnif ∈ invariantSubset twoPointSwap (credalCore twoPointCredal) := by
    refine ⟨(hcore_eq twoPointUnif).mpr instIsProbabilityMeasure_twoPointUnif,
      ⟨measurable_twoPointSwap, Measure.ext fun A _ ↦ ?_⟩⟩
    rw [Measure.map_apply measurable_twoPointSwap MeasurableSet.of_discrete,
      twoPointUnif_apply, twoPointUnif_apply]
    have h0 : (0 : Fin 2) ∈ twoPointSwap ⁻¹' A ↔ (1 : Fin 2) ∈ A := by simp [twoPointSwap_def]
    have h1 : (1 : Fin 2) ∈ twoPointSwap ⁻¹' A ↔ (0 : Fin 2) ∈ A := by simp [twoPointSwap_def]
    classical
    simp only [indicator_apply, h0, h1, add_comm]
  have hΘ₀_eq : invariantSubset twoPointSwap (credalCore twoPointCredal) = {twoPointUnif} := by
    ext P
    constructor
    · rintro ⟨hP_core, hP_mp⟩
      have hP_prob := hP_core.1
      have h_eq : P {0} = P {1} := by
        have hpre : twoPointSwap ⁻¹' ({0} : Set (Fin 2)) = {1} := by
          ext x; fin_cases x <;> simp [twoPointSwap_def]
        have hm := hP_mp.measure_preimage (s := ({0} : Set (Fin 2)))
          MeasurableSet.of_discrete.nullMeasurableSet
        rw [hpre] at hm
        exact hm.symm
      have h_univ_sum : P {0} + P {1} = 1 := by
        have huniv : (univ : Set (Fin 2)) = {0} ∪ {1} := by ext x; fin_cases x <;> simp
        have hd : Disjoint ({0} : Set (Fin 2)) {1} := by simp
        have h1 : P ({0} ∪ {1}) = 1 := by
          rw [← huniv]; exact measure_univ
        rwa [measure_union hd MeasurableSet.of_discrete] at h1
      rw [h_eq, ← two_mul] at h_univ_sum
      have hp1 : P {1} = 2⁻¹ := by
        have hmul : (2 : ℝ≥0∞) * P {1} = 2 * 2⁻¹ := by
          rw [h_univ_sum]; exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
        exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hmul
      have hp0 : P {0} = 2⁻¹ := h_eq.trans hp1
      refine Measure.ext_of_singleton fun x ↦ ?_
      rw [twoPointUnif_apply]
      fin_cases x
      · simp [hp0]
      · simp [hp1]
    · rintro rfl
      exact hUnif_inv
  have hint_unif : ∫ ω, twoPointInd0 ω ∂twoPointUnif = 1 / 2 := by
    rw [twoPointInd0_def, integral_indicator_one MeasurableSet.of_discrete, measureReal_def,
      twoPointUnif_apply, indicator_of_mem (mem_singleton (0 : Fin 2)),
      indicator_of_notMem (by decide), add_zero]
    simp
  have hE0 : upperExpectation (invariantSubset twoPointSwap (credalCore twoPointCredal))
      twoPointInd0 = (1 / 2 : ℝ) := by
    rw [hΘ₀_eq, upperExpectation_singleton, hint_unif]
  have hξ_meas : Measurable twoPointInd0 := measurable_of_countable _
  have hξ_bdd : ∀ ω : Fin 2, |twoPointInd0 ω| ≤ 1 := fun ω ↦ by
    fin_cases ω <;> simp [twoPointInd0_def]
  have hCV_star : choquetIntegral (upperProb twoPointCredal)
      (limsupBirkhoffAvg twoPointSwap twoPointInd0) = (1 / 2 : ℝ) :=
    (choquetIntegral_limsupBirkhoffAvg_eq_upperExpectation twoPointCredal_nonempty
      twoPointCredal_prob hcont hinv herg hξ_meas hξ_bdd).trans hE0
  have hE_full : upperExpectation (credalCore twoPointCredal) twoPointInd0 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [upperExpectation_apply]
      refine csSup_le ⟨∫ ω, twoPointInd0 ω ∂Measure.dirac 0,
        Measure.dirac 0, (hcore_eq _).mpr inferInstance, rfl⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      have hP_prob := hP.1
      dsimp only
      rw [twoPointInd0_def, integral_indicator_one MeasurableSet.of_discrete]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · have hmem : Measure.dirac 0 ∈ credalCore twoPointCredal := (hcore_eq _).mpr inferInstance
      have hbdd : BddAbove ((fun P : Measure (Fin 2) ↦ ∫ ω, twoPointInd0 ω ∂P) ''
          credalCore twoPointCredal) := ⟨1, by
        rintro _ ⟨P, hP, rfl⟩
        have hP_prob := hP.1
        dsimp only
        rw [twoPointInd0_def, integral_indicator_one MeasurableSet.of_discrete]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
      have hle := le_upperExpectation_of_mem hbdd hmem
      have h1 : ∫ ω, twoPointInd0 ω ∂Measure.dirac 0 = 1 := by
        rw [twoPointInd0_def, integral_indicator_one MeasurableSet.of_discrete]
        simp [measureReal_def]
      linarith
  have hCV_ξ : choquetIntegral (upperProb twoPointCredal) twoPointInd0 = 1 := by
    have hC := choquetIntegral_eq_intervalIntegral_sub (upperProb_empty twoPointCredal)
      (upperProb_univ twoPointCredal_nonempty twoPointCredal_prob)
      (fun _ _ h ↦ upperProb_mono_set twoPointCredal_nonempty twoPointCredal_prob h)
      zero_le_one hξ_bdd
    have h_ae : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (-1 : ℝ) 1),
        upperProb twoPointCredal {ω | t ≤ twoPointInd0 ω} = 1 := by
      have hae : ∀ t ∈ Ioc (-1 : ℝ) 1,
          upperProb twoPointCredal {ω | t ≤ twoPointInd0 ω} = 1 := fun t htm ↦ by
        refine upperProb_twoPointCredal_of_nonempty ⟨(0 : Fin 2), ?_⟩
        simp only [mem_ofPred_eq, twoPointInd0_def, indicator_of_mem (mem_singleton (0 : Fin 2)),
          Pi.one_apply]
        exact htm.2
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hae)
    rw [hC, intervalIntegral.integral_of_le (by norm_num), integral_congr_ae h_ae,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  exact ⟨twoPointCredal_nonempty, twoPointCredal_prob, hcont, hinv, herg, hΘ₀_eq, hE0, hCV_star,
    hE_full, hCV_ξ⟩

end ErrataCounterexample

end Papers.arxiv_2303_02541
