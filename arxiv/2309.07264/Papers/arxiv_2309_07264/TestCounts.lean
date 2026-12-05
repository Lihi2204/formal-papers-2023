module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MultinomialOccupancy
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2309_07264.WitnessCounts

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Multinomial Test-Count Law and Binomial Marginals (`arXiv:2309.07264v2`, Section 6.2)

Formalization of the test-outcome partition counts (`M_\infty`, `M_r`, `\overline{M}_r`,
`M_{r,s}`, `M_{r,+}`), test-outcome probabilities, the exact multinomial vector law with its
Binomial marginals, and the multinomial occupancy lower bound from Sections 6.2 and 7.1 of *Small
Error Algorithms for Tropical Group Testing* by Paligadu, Johnson, and Aldridge
(`arXiv:2309.07264v2`, `revised.tex`, lines 743–782, 828–849, 970–997). Re-exports
Section 6.1 DD witness count results from `Papers.arxiv-2309.07264.WitnessCounts`.

## Main declarations

- **Outcome and sole-defective counts**: `negTestCount`, `levelTestCount`,
  `aboveLevelTestCount`, `soleDefectiveTestCount`, `multiLevelTestCount`, `mVectorCounts`,
  `aboveCountSum`, their `_def`/`_permCols` API, partition identities (`aboveLevelTestCount_eq`,
  `levelTestCount_eq_sum_soleDefectiveTestCount_add_multiLevelTestCount`,
  `negTestCount_add_sum_levelTestCount_eq`, `aboveCountSum_mVectorCounts`), and
  `ddWitnessCount` bounds (`ddWitnessCount_le_soleDefectiveTestCount`).
- **Simplex probabilities and multinomial law**: `levelTailAvoidProb`,
  `soleDefectiveProb`, `levelOutcomeProb`, `multiLevelProb`, `negOutcomeProb`, `unitInterval`
  wrappers (`*I`), `mVectorSimplex`, `hasLaw_mVectorCounts`,
  `bernoulliDesignMeasure_real_mVectorCounts_singleton`, `hasLaw_soleDefectiveTestCount`,
  `hasLaw_levelTestCount`, `hasLaw_negTestCount`, `hasLaw_aboveLevelTestCount`,
  `bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero`,
  `le_bernoulliDesignMeasure_real_ddEstimate_ne`, `le_decoderErrorProb_ddEstimate`.

## Source correspondence

- `revised.tex` lines 747–781: `negTestCount`,
  `levelTestCount`, `aboveLevelTestCount`, `soleDefectiveTestCount`, `multiLevelTestCount`,
  `mVectorCounts`, `aboveCountSum`, `mVectorSimplex`, `hasLaw_mVectorCounts`,
  `bernoulliDesignMeasure_real_mVectorCounts_singleton`, Binomial marginals.
- `revised.tex` lines 828–849:
  `sum_Ioi_levelOutcomeProb_add_negOutcomeProb_eq_levelTailAvoidProb`,
  `hasLaw_aboveLevelTestCount`.
- `revised.tex` lines 970–997:
  `bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero`,
  `le_bernoulliDesignMeasure_real_ddEstimate_ne`, `le_decoderErrorProb_ddEstimate`.

## Formalization Notes

None.
-/

open Convexity MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_07264

@[expose] public section

/-! ### Outcome and sole-defective test counts -/

/-- Number of negative tests `M_\infty` (outcome `⊤`) under `(x, u)`. -/
def negTestCount {T N d : ℕ} [NeZero d] (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) :
    ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = ⊤).card

/-- Number of level-`r` tests `M_r` (outcome `r`) under `(x, u)`. -/
def levelTestCount {T N d : ℕ} [NeZero d] (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
    (r : Fin d) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (r : DefectivityLevel d)).card

/-- Number of tests `\overline{M}_r` with outcome strictly above `r`. -/
def aboveLevelTestCount {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ (r : DefectivityLevel d) < testOutcome x u t).card

/-- Number of sole-defective tests `M_{r,s}` for item `i`. -/
def soleDefectiveTestCount {T N d : ℕ} (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
    (i : Fin N) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦
    x t i = true ∧ ∀ j : Fin N, j ≠ i → u j ≤ u i → x t j = false).card

/-- Number of multi-defective tests `M_{r,+}` at level `r`. -/
def multiLevelTestCount {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦
    testOutcome x u t = (r : DefectivityLevel d) ∧
      2 ≤ (Finset.univ.filter fun j : Fin N ↦
        u j = (r : DefectivityLevel d) ∧ x t j = true).card).card

/-- Full test-count vector `\mathbf{M}` indexed by `Option (Fin d ⊕ {i // u₀ i < ⊤})`. -/
def mVectorCounts {T N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d) (x : TestMatrix T N) :
    Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) → ℕ
  | none => negTestCount x u₀
  | some (Sum.inl r) => multiLevelTestCount x u₀ r
  | some (Sum.inr i) => soleDefectiveTestCount x u₀ i.1

/-- Combinatorial sum
`\overline{m}_r = m_\infty + \sum_{s > r} (m_{s,+} + \sum_{u₀ i = s} m_{s,i})`. -/
def aboveCountSum {N d : ℕ} (u₀ : Fin N → DefectivityLevel d) (r : Fin d)
    (m : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) → ℕ) : ℕ :=
  m none + ∑ s ∈ Finset.Ioi r, (m (some (Sum.inl s)) +
    ∑ i ∈ Finset.univ.filter (fun i : {i : Fin N // u₀ i < ⊤} ↦
      u₀ i.1 = (s : DefectivityLevel d)), m (some (Sum.inr i)))

/-! ### Unfolding and column-permutation API -/

/-- Definitional unfolding of `negTestCount`. -/
theorem negTestCount_def {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) :
    negTestCount x u = (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = ⊤).card := rfl

/-- Definitional unfolding of `levelTestCount`. -/
theorem levelTestCount_def {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) :
    levelTestCount x u r =
      (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (r : DefectivityLevel d)).card := rfl

/-- Definitional unfolding of `aboveLevelTestCount`. -/
theorem aboveLevelTestCount_def {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) :
    aboveLevelTestCount x u r =
      (Finset.univ.filter fun t : Fin T ↦ (r : DefectivityLevel d) < testOutcome x u t).card := rfl

/-- Definitional unfolding of `soleDefectiveTestCount`. -/
theorem soleDefectiveTestCount_def {T N d : ℕ} (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
    (i : Fin N) : soleDefectiveTestCount x u i = (Finset.univ.filter fun t : Fin T ↦
      x t i = true ∧ ∀ j : Fin N, j ≠ i → u j ≤ u i → x t j = false).card := rfl

/-- Definitional unfolding of `multiLevelTestCount`. -/
theorem multiLevelTestCount_def {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) :
    multiLevelTestCount x u r = (Finset.univ.filter fun t : Fin T ↦
      testOutcome x u t = (r : DefectivityLevel d) ∧
        2 ≤ (Finset.univ.filter fun j : Fin N ↦
          u j = (r : DefectivityLevel d) ∧ x t j = true).card).card := rfl

/-- Definitional unfolding of `mVectorCounts`. -/
theorem mVectorCounts_def {T N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (x : TestMatrix T N) (e : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤})) :
    mVectorCounts u₀ x e = match e with
      | none => negTestCount x u₀
      | some (Sum.inl r) => multiLevelTestCount x u₀ r
      | some (Sum.inr i) => soleDefectiveTestCount x u₀ i.1 := rfl

@[simp, grind =] theorem mVectorCounts_none {T N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (x : TestMatrix T N) :
    mVectorCounts u₀ x none = negTestCount x u₀ := rfl

@[simp, grind =] theorem mVectorCounts_inl {T N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (x : TestMatrix T N) (r : Fin d) :
    mVectorCounts u₀ x (some (Sum.inl r)) = multiLevelTestCount x u₀ r := rfl

@[simp, grind =] theorem mVectorCounts_inr {T N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (x : TestMatrix T N) (i : {i : Fin N // u₀ i < ⊤}) :
    mVectorCounts u₀ x (some (Sum.inr i)) = soleDefectiveTestCount x u₀ i.1 := rfl

/-- Definitional unfolding of `aboveCountSum`. -/
theorem aboveCountSum_def {N d : ℕ} (u₀ : Fin N → DefectivityLevel d) (r : Fin d)
    (m : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) → ℕ) :
    aboveCountSum u₀ r m = m none + ∑ s ∈ Finset.Ioi r, (m (some (Sum.inl s)) +
      ∑ i ∈ Finset.univ.filter (fun i : {i : Fin N // u₀ i < ⊤} ↦
        u₀ i.1 = (s : DefectivityLevel d)), m (some (Sum.inr i))) := rfl

@[simp] theorem negTestCount_permCols {T N d : ℕ} [NeZero d] (pσ : Equiv.Perm (Fin N))
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) :
    negTestCount (fun t j ↦ x t (pσ j)) (u ∘ pσ) = negTestCount x u := by simp [negTestCount_def]

@[simp] theorem levelTestCount_permCols {T N d : ℕ} [NeZero d] (pσ : Equiv.Perm (Fin N))
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) (r : Fin d) :
    levelTestCount (fun t j ↦ x t (pσ j)) (u ∘ pσ) r = levelTestCount x u r := by
  simp [levelTestCount_def]

@[simp] theorem aboveLevelTestCount_permCols {T N d : ℕ} [NeZero d] (pσ : Equiv.Perm (Fin N))
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) (r : Fin d) :
    aboveLevelTestCount (fun t j ↦ x t (pσ j)) (u ∘ pσ) r = aboveLevelTestCount x u r := by
  simp [aboveLevelTestCount_def]

@[simp] theorem soleDefectiveTestCount_permCols {T N d : ℕ} (pσ : Equiv.Perm (Fin N))
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) (i : Fin N) :
    soleDefectiveTestCount (fun t j ↦ x t (pσ j)) (u ∘ pσ) i =
      soleDefectiveTestCount x u (pσ i) := by
  simp only [soleDefectiveTestCount_def, Function.comp_apply]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun h j hj hle ↦ ?_, fun h j hj hle ↦ h (pσ j) (pσ.injective.ne hj) hle⟩
  simpa using h (pσ.symm j) (fun h' ↦ hj (by simpa using congrArg pσ h')) (by simpa using hle)

@[simp] theorem multiLevelTestCount_permCols {T N d : ℕ} [NeZero d] (pσ : Equiv.Perm (Fin N))
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) (r : Fin d) :
    multiLevelTestCount (fun t j ↦ x t (pσ j)) (u ∘ pσ) r = multiLevelTestCount x u r := by
  simp only [multiLevelTestCount_def, testOutcome_permCols]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ?_
  suffices hcard : (Finset.univ.filter fun j : Fin N ↦
        (u ∘ pσ) j = (r : DefectivityLevel d) ∧ x t (pσ j) = true).card =
      (Finset.univ.filter fun j : Fin N ↦
        u j = (r : DefectivityLevel d) ∧ x t j = true).card by rw [hcard]
  exact Finset.card_bij (fun j _ ↦ pσ j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ pσ.injective h)
    (fun j hj ↦ ⟨pσ.symm j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
      by simp⟩)

/-- Decomposition `\overline{M}_r = M_\infty + \sum_{s > r} M_s`. -/
theorem aboveLevelTestCount_eq {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) :
    aboveLevelTestCount x u r = negTestCount x u + ∑ s ∈ Finset.Ioi r, levelTestCount x u s := by
  classical
  rw [aboveLevelTestCount_def, negTestCount_def]
  have hpart : (Finset.univ.filter fun t : Fin T ↦ (r : DefectivityLevel d) < testOutcome x u t) =
      (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = ⊤) ∪ (Finset.Ioi r).biUnion fun s ↦
        Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (s : DefectivityLevel d) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_Ioi]
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · rcases eq_or_ne (testOutcome x u t) ⊤ with htop | hne
      · exact Or.inl htop
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
        exact Or.inr ⟨s, WithTop.coe_lt_coe.mp (hs ▸ hlt), hs.symm⟩
    · rintro (htop | ⟨s, hrs, hs⟩)
      · exact htop ▸ WithTop.coe_lt_top r
      · exact hs ▸ WithTop.coe_lt_coe.mpr hrs
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = ⊤)
      ((Finset.Ioi r).biUnion fun s ↦
        Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (s : DefectivityLevel d)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Ioi] at ht1 ht2
    obtain ⟨s, _, hs⟩ := ht2; exact absurd (ht1.symm.trans hs) WithTop.top_ne_coe
  have hdisj2 : (Finset.Ioi r : Set (Fin d)).PairwiseDisjoint fun s ↦
      Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (s : DefectivityLevel d) := by
    intro s₁ _ s₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact hne (WithTop.coe_injective (ht1.symm.trans ht2))
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hdisj2]; rfl

/-- Decomposition `M_r = \sum_{u_i = r} M_{r,s} + M_{r,+}`. -/
theorem levelTestCount_eq_sum_soleDefectiveTestCount_add_multiLevelTestCount {T N d : ℕ}
    [NeZero d] (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) (r : Fin d) :
    levelTestCount x u r =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ u i = (r : DefectivityLevel d)),
        soleDefectiveTestCount x u i) + multiLevelTestCount x u r := by
  classical
  let Si : Fin N → Finset (Fin T) := fun i ↦
    Finset.univ.filter fun t : Fin T ↦ x t i = true ∧ ∀ j, j ≠ i → u j ≤ u i → x t j = false
  let Ir : Finset (Fin N) := Finset.univ.filter fun i ↦ u i = (r : DefectivityLevel d)
  let Mplus := Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (r : DefectivityLevel d) ∧
    2 ≤ (Finset.univ.filter fun j : Fin N ↦ u j = (r : DefectivityLevel d) ∧ x t j = true).card
  have hpart : (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (r : DefectivityLevel d)) =
      Ir.biUnion Si ∪ Mplus := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Ir, Si, Mplus]
    refine ⟨fun hout ↦ ?_, fun h ↦ ?_⟩
    · let At := Finset.univ.filter fun j : Fin N ↦ u j = (r : DefectivityLevel d) ∧ x t j = true
      have hne : At.Nonempty := by
        obtain ⟨i, hti, hui⟩ := exists_eq_testOutcome_of_ne_top (hout ▸ WithTop.coe_ne_top)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui.trans hout, hti⟩⟩
      rcases Nat.lt_or_ge At.card 2 with hlt | hge
      · left
        have hcard1 : At.card = 1 :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Finset.card_pos.mpr hne)
        obtain ⟨i, hi_at⟩ := Finset.card_eq_one.mp hcard1
        have hi_mem : i ∈ At := hi_at ▸ Finset.mem_singleton_self i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, At] at hi_mem
        refine ⟨i, hi_mem.1, hi_mem.2, fun j hji hle ↦ by_contra fun hnot ↦ ?_⟩
        have htj : x t j = true := Bool.eq_true_of_not_eq_false hnot
        have hj_mem : j ∈ At := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, le_antisymm (hi_mem.1 ▸ hle) (hout ▸ testOutcome_le htj), htj⟩
        rw [hi_at, Finset.mem_singleton] at hj_mem; exact hji hj_mem
      · right; exact ⟨hout, hge⟩
    · rcases h with ⟨i, hi, hti, hsole⟩ | ⟨hout, _⟩
      · exact (testOutcome_eq_of_soleDefective hti hsole).trans hi
      · exact hout
  have hdisj_bi : (Ir : Set (Fin N)).PairwiseDisjoint Si := by
    intro i₁ hi₁ i₂ hi₂ hne; simp only [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Ir, Si] at hi₁ hi₂ ht1 ht2
    exact absurd ht2.1 (by simp [ht1.2 i₂ hne.symm (hi₂.symm ▸ hi₁.symm ▸ le_rfl)])
  have hdisj_union : Disjoint (Ir.biUnion Si) Mplus := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Ir, Si, Mplus] at ht1 ht2
    obtain ⟨i, hi, hti, hsole⟩ := ht1
    have hsub : (Finset.univ.filter fun j : Fin N ↦
        u j = (r : DefectivityLevel d) ∧ x t j = true) ⊆ {i} := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
      by_contra hji; exact absurd hj.2 (by simp [hsole j hji (hi.symm ▸ hj.1.le)])
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i); omega
  rw [levelTestCount_def, hpart, Finset.card_union_of_disjoint hdisj_union,
    Finset.card_biUnion hdisj_bi]; rfl

/-- Total test count partition `M_\infty + \sum_{r=1}^d M_r = T`. -/
theorem negTestCount_add_sum_levelTestCount_eq {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) :
    negTestCount x u + ∑ r : Fin d, levelTestCount x u r = T := by
  classical
  have hpart : (Finset.univ : Finset (Fin T)) =
      (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = ⊤) ∪
        (Finset.univ : Finset (Fin d)).biUnion fun r ↦
          Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (r : DefectivityLevel d) := by
    ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      Finset.mem_biUnion, true_iff]
    rcases eq_or_ne (testOutcome x u t) ⊤ with htop | hne
    · exact Or.inl htop
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne; exact Or.inr ⟨r, hr.symm⟩
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = ⊤)
      ((Finset.univ : Finset (Fin d)).biUnion fun r ↦
        Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (r : DefectivityLevel d)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at ht1 ht2
    obtain ⟨r, hr⟩ := ht2; exact absurd (ht1.symm.trans hr) WithTop.top_ne_coe
  have hdisj2 : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint fun r ↦
      Finset.univ.filter fun t : Fin T ↦ testOutcome x u t = (r : DefectivityLevel d) := by
    intro r₁ _ r₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact hne (WithTop.coe_injective (ht1.symm.trans ht2))
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
    Finset.card_biUnion hdisj2] at hcard
  exact hcard.symm

/-- Every DD witness test for item `i` is a sole-defective test: `L_{r,s} \le M_{r,s}`. -/
theorem ddWitnessCount_le_soleDefectiveTestCount {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (i : Fin N) :
    ddWitnessCount x u i ≤ soleDefectiveTestCount x u i := by
  rw [ddWitnessCount_def, soleDefectiveTestCount_def]
  exact Finset.card_le_card fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDDWitnessTest_iff] at ht ⊢
    exact ⟨ht.1, ht.2.1⟩

/-- Zero sole-defective tests (`M_{r,s} = 0`) forces zero DD witness tests (`L_{r,s} = 0`). -/
theorem ddWitnessCount_eq_zero_of_soleDefectiveTestCount_eq_zero {T N d : ℕ} [NeZero d]
    {x : TestMatrix T N} {u : Fin N → DefectivityLevel d} {i : Fin N}
    (h : soleDefectiveTestCount x u i = 0) : ddWitnessCount x u i = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ ddWitnessCount_le_soleDefectiveTestCount x u i)

/-- Identity `aboveCountSum u₀ r (mVectorCounts u₀ x) = aboveLevelTestCount x u₀ r`. -/
theorem aboveCountSum_mVectorCounts {T N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (x : TestMatrix T N) (r : Fin d) :
    aboveCountSum u₀ r (mVectorCounts u₀ x) = aboveLevelTestCount x u₀ r := by
  rw [aboveCountSum_def, aboveLevelTestCount_eq, mVectorCounts_none]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mVectorCounts_inl, levelTestCount_eq_sum_soleDefectiveTestCount_add_multiLevelTestCount,
    add_comm]; congr 1
  simp_rw [mVectorCounts_inr]
  exact Finset.sum_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2 ▸ WithTop.coe_lt_top s⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### Test-outcome probabilities and multinomial simplex -/

/-- Probability `\psi_r = \prod_{t \le r} (1 - p)^{K_t}` of avoiding levels `\le r`. -/
noncomputable def levelTailAvoidProb {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) : ℝ :=
  ∏ t ∈ Finset.Iic r, (1 - p) ^ K t

/-- Definitional unfolding of `levelTailAvoidProb`. -/
theorem levelTailAvoidProb_def {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) :
    levelTailAvoidProb K p r = ∏ t ∈ Finset.Iic r, (1 - p) ^ K t := rfl

/-- Single-item sole-defective test probability `q_{r,s}`. -/
noncomputable def soleDefectiveProb {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) : ℝ :=
  (∏ t ∈ Finset.Iio r, (1 - p) ^ K t) * ((1 - p) ^ (K r - 1) * p)

/-- Definitional unfolding of `soleDefectiveProb`. -/
theorem soleDefectiveProb_def {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) :
    soleDefectiveProb K p r = (∏ t ∈ Finset.Iio r, (1 - p) ^ K t) * ((1 - p) ^ (K r - 1) * p) :=
  rfl

/-- Probability `q_r` that a test has outcome `r`. -/
noncomputable def levelOutcomeProb {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) : ℝ :=
  (∏ t ∈ Finset.Iio r, (1 - p) ^ K t) * (1 - (1 - p) ^ K r)

/-- Definitional unfolding of `levelOutcomeProb`. -/
theorem levelOutcomeProb_def {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) :
    levelOutcomeProb K p r = (∏ t ∈ Finset.Iio r, (1 - p) ^ K t) * (1 - (1 - p) ^ K r) := rfl

/-- Multi-defective outcome probability `q_{r,+} = q_r - K_r q_{r,s}`. -/
noncomputable def multiLevelProb {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) : ℝ :=
  levelOutcomeProb K p r - (K r : ℝ) * soleDefectiveProb K p r

/-- Definitional unfolding of `multiLevelProb`. -/
theorem multiLevelProb_def {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) :
    multiLevelProb K p r = levelOutcomeProb K p r - (K r : ℝ) * soleDefectiveProb K p r := rfl

/-- Negative test outcome probability `q_\infty = (1 - p)^K`. -/
noncomputable def negOutcomeProb {d : ℕ} (K : Fin d → ℕ) (p : ℝ) : ℝ :=
  (1 - p) ^ (∑ r : Fin d, K r)

/-- Definitional unfolding of `negOutcomeProb`. -/
theorem negOutcomeProb_def {d : ℕ} (K : Fin d → ℕ) (p : ℝ) :
    negOutcomeProb K p = (1 - p) ^ (∑ r : Fin d, K r) := rfl

/-- Power formula `levelTailAvoidProb K p r = (1 - p) ^ (\sum_{t \le r} K_t)`. -/
theorem levelTailAvoidProb_eq_pow {d : ℕ} (K : Fin d → ℕ) (p : ℝ) (r : Fin d) :
    levelTailAvoidProb K p r = (1 - p) ^ (∑ t ∈ Finset.Iic r, K t) := by
  rw [levelTailAvoidProb_def, ← Finset.prod_pow_eq_pow_sum]

/-- Compact form `q_{r,s} = p (1 - p)^{\sum_{t \le r} K_t - 1}` when `1 ≤ K r`. -/
theorem soleDefectiveProb_eq_of_pos {d : ℕ} {K : Fin d → ℕ} (p : ℝ) {r : Fin d} (hr : 1 ≤ K r) :
    soleDefectiveProb K p r = p * (1 - p) ^ ((∑ t ∈ Finset.Iic r, K t) - 1) := by
  rw [soleDefectiveProb_def, Finset.prod_pow_eq_pow_sum (Finset.Iio r) K (1 - p)]
  have hsum : (∑ t ∈ Finset.Iic r, K t) - 1 = (∑ t ∈ Finset.Iio r, K t) + (K r - 1) := by
    have hIic : Finset.Iic r = insert r (Finset.Iio r) := by ext; simp [le_iff_lt_or_eq]
    rw [hIic, Finset.sum_insert Finset.notMem_Iio_self]; omega
  rw [hsum, pow_add]; ring

/-- Relation `(1 - p) q_{r,s} = p \psi_r` when `1 ≤ K r`. -/
theorem one_sub_mul_soleDefectiveProb_eq {d : ℕ} {K : Fin d → ℕ} (p : ℝ) {r : Fin d}
    (hr : 1 ≤ K r) : (1 - p) * soleDefectiveProb K p r = p * levelTailAvoidProb K p r := by
  rw [soleDefectiveProb_eq_of_pos p hr, levelTailAvoidProb_eq_pow]
  have hpos : 1 ≤ ∑ t ∈ Finset.Iic r, K t :=
    hr.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
  calc (1 - p) * (p * (1 - p) ^ ((∑ t ∈ Finset.Iic r, K t) - 1))
      = p * ((1 - p) ^ 1 * (1 - p) ^ ((∑ t ∈ Finset.Iic r, K t) - 1)) := by ring
    _ = p * (1 - p) ^ (1 + ((∑ t ∈ Finset.Iic r, K t) - 1)) := by rw [pow_add]
    _ = p * (1 - p) ^ (∑ t ∈ Finset.Iic r, K t) := by congr 2; omega

private lemma sum_filter_le_levelOutcomeProb_add_negOutcomeProb {d : ℕ} (K : Fin d → ℕ) (p : ℝ) :
    ∀ (n k : ℕ), k + n = d →
      (∑ s ∈ Finset.univ.filter (fun j : Fin d ↦ k ≤ j.1), levelOutcomeProb K p s) +
          negOutcomeProb K p =
        ∏ t ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k), (1 - p) ^ K t := by
  intro n; induction n with
  | zero =>
    intro k hk
    have hemp : Finset.univ.filter (fun j : Fin d ↦ k ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; omega
    have huniv : Finset.univ.filter (fun j : Fin d ↦ j.1 < k) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [hemp, huniv, Finset.sum_empty, zero_add, negOutcomeProb_def, Finset.prod_pow_eq_pow_sum]
  | succ n ih =>
    intro k hk; let j₀ : Fin d := ⟨k, by omega⟩
    have hpart : Finset.univ.filter (fun j : Fin d ↦ k ≤ j.1) =
        insert j₀ (Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j₀]; omega
    have hIic : Finset.Iic j₀ = insert j₀ (Finset.Iio j₀) := by ext; simp [le_iff_lt_or_eq]
    have hsub : levelOutcomeProb K p j₀ =
        (∏ t ∈ Finset.Iio j₀, (1 - p) ^ K t) - ∏ t ∈ Finset.Iic j₀, (1 - p) ^ K t := by
      rw [levelOutcomeProb_def, hIic, Finset.prod_insert Finset.notMem_Iio_self]; ring
    have hIio : Finset.Iio j₀ = Finset.univ.filter (fun t : Fin d ↦ t.1 < k) := by
      ext t; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        j₀]
    have hIic' : Finset.Iic j₀ = Finset.univ.filter (fun t : Fin d ↦ t.1 < k + 1) := by
      ext t; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        j₀]; omega
    rw [hpart, Finset.sum_insert (by simp [j₀]), add_assoc, ih (k + 1) (by omega), hsub, hIio,
      hIic']; ring

/-- Telescoping identity `\sum_{s > r} q_s + q_\infty = \psi_r`. -/
theorem sum_Ioi_levelOutcomeProb_add_negOutcomeProb_eq_levelTailAvoidProb {d : ℕ}
    (K : Fin d → ℕ) (p : ℝ) (r : Fin d) :
    (∑ s ∈ Finset.Ioi r, levelOutcomeProb K p s) + negOutcomeProb K p =
      levelTailAvoidProb K p r := by
  have h1 := sum_filter_le_levelOutcomeProb_add_negOutcomeProb K p (d - (r.1 + 1)) (r.1 + 1)
    (by omega)
  have hIoi : Finset.Ioi r = Finset.univ.filter (fun j : Fin d ↦ r.1 + 1 ≤ j.1) := by
    ext j; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  have hIic : Finset.Iic r = Finset.univ.filter (fun j : Fin d ↦ j.1 < r.1 + 1) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [← hIoi, ← hIic] at h1; simpa [levelTailAvoidProb_def] using h1

/-- Normalization `\sum_{r=1}^d q_r + q_\infty = 1`. -/
theorem sum_levelOutcomeProb_add_negOutcomeProb_eq_one {d : ℕ} (K : Fin d → ℕ) (p : ℝ) :
    (∑ r : Fin d, levelOutcomeProb K p r) + negOutcomeProb K p = 1 := by
  have h1 := sum_filter_le_levelOutcomeProb_add_negOutcomeProb K p d 0 (by omega)
  have huniv : Finset.univ.filter (fun j : Fin d ↦ 0 ≤ j.1) = Finset.univ := by ext j; simp
  have hemp : Finset.univ.filter (fun j : Fin d ↦ j.1 < 0) = ∅ := by ext j; simp
  rw [huniv, hemp, Finset.prod_empty] at h1; exact h1

/-- Simplex total weight identity `\sum_r (K_r q_{r,s} + q_{r,+}) + q_\infty = 1`. -/
theorem sum_mul_soleDefectiveProb_add_multiLevelProb_add_negOutcomeProb_eq_one {d : ℕ}
    (K : Fin d → ℕ) (p : ℝ) :
    (∑ r : Fin d, ((K r : ℝ) * soleDefectiveProb K p r + multiLevelProb K p r)) +
        negOutcomeProb K p = 1 := by
  simp_rw [show ∀ r : Fin d,
      (K r : ℝ) * soleDefectiveProb K p r + multiLevelProb K p r = levelOutcomeProb K p r from
    fun r ↦ by rw [multiLevelProb_def]; ring]
  exact sum_levelOutcomeProb_add_negOutcomeProb_eq_one K p

private lemma one_sub_pow_nonneg {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) : 0 ≤ (1 - p) ^ n :=
  pow_nonneg (sub_nonneg.mpr hp1) n

private lemma one_sub_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : (1 - p) ^ n ≤ 1 :=
  pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)

/-- Nonnegativity of `levelTailAvoidProb`. -/
theorem levelTailAvoidProb_nonneg {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp1 : p ≤ 1) (r : Fin d) :
    0 ≤ levelTailAvoidProb K p r := Finset.prod_nonneg fun t _ ↦ one_sub_pow_nonneg hp1 (K t)

/-- Upper bound `levelTailAvoidProb K p r ≤ 1`. -/
theorem levelTailAvoidProb_le_one {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin d) : levelTailAvoidProb K p r ≤ 1 :=
  Finset.prod_le_one₀ (fun t _ ↦ one_sub_pow_nonneg hp1 (K t))
    fun t _ ↦ one_sub_pow_le_one hp0 hp1 (K t)

/-- Antitonicity of `levelTailAvoidProb` in the level `r`. -/
theorem levelTailAvoidProb_antitone {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {r s : Fin d} (hrs : r ≤ s) : levelTailAvoidProb K p s ≤ levelTailAvoidProb K p r := by
  rw [levelTailAvoidProb_def, levelTailAvoidProb_def,
    ← Finset.prod_sdiff (Finset.Iic_subset_Iic.mpr hrs)]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun t _ ↦ one_sub_pow_nonneg hp1 (K t))
    (Finset.prod_le_one₀ (fun t _ ↦ one_sub_pow_nonneg hp1 (K t))
      fun t _ ↦ one_sub_pow_le_one hp0 hp1 (K t))

/-- Nonnegativity of `negOutcomeProb`. -/
theorem negOutcomeProb_nonneg {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    0 ≤ negOutcomeProb K p := one_sub_pow_nonneg hp1 _

/-- Upper bound `negOutcomeProb K p ≤ 1`. -/
theorem negOutcomeProb_le_one {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    negOutcomeProb K p ≤ 1 := one_sub_pow_le_one hp0 hp1 _

/-- Nonnegativity of `soleDefectiveProb`. -/
theorem soleDefectiveProb_nonneg {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin d) : 0 ≤ soleDefectiveProb K p r :=
  mul_nonneg (Finset.prod_nonneg fun t _ ↦ one_sub_pow_nonneg hp1 (K t))
    (mul_nonneg (one_sub_pow_nonneg hp1 _) hp0)

/-- Nonnegativity of `levelOutcomeProb`. -/
theorem levelOutcomeProb_nonneg {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin d) : 0 ≤ levelOutcomeProb K p r :=
  mul_nonneg (Finset.prod_nonneg fun t _ ↦ one_sub_pow_nonneg hp1 (K t))
    (sub_nonneg.mpr (one_sub_pow_le_one hp0 hp1 (K r)))

/-- Nonnegativity of `multiLevelProb`. -/
theorem multiLevelProb_nonneg {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin d) : 0 ≤ multiLevelProb K p r := by
  rw [multiLevelProb_def, levelOutcomeProb_def, soleDefectiveProb_def]
  have hfac : (∏ t ∈ Finset.Iio r, (1 - p) ^ K t) * (1 - (1 - p) ^ K r) -
      (K r : ℝ) * ((∏ t ∈ Finset.Iio r, (1 - p) ^ K t) * ((1 - p) ^ (K r - 1) * p)) =
      (∏ t ∈ Finset.Iio r, (1 - p) ^ K t) *
        (1 - (1 - p) ^ K r - (K r : ℝ) * (1 - p) ^ (K r - 1) * p) := by ring
  rw [hfac]; refine mul_nonneg (Finset.prod_nonneg fun t _ ↦ one_sub_pow_nonneg hp1 (K t)) ?_
  rcases Nat.lt_or_ge (K r) 2 with hlt | hge
  · interval_cases hKr : K r
    · simp
    · simp
  · have hbinom : ∑ j ∈ Finset.range (K r + 1),
        ((K r).choose j : ℝ) * p ^ j * (1 - p) ^ (K r - j) = 1 := by
      have h := add_pow p (1 - p) (K r); rw [add_sub_cancel, one_pow] at h
      calc ∑ j ∈ Finset.range (K r + 1), ((K r).choose j : ℝ) * p ^ j * (1 - p) ^ (K r - j)
          = ∑ j ∈ Finset.range (K r + 1), p ^ j * (1 - p) ^ (K r - j) * ((K r).choose j : ℝ) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 1 := h.symm
    have hsplit : ∑ j ∈ Finset.range (K r + 1),
        ((K r).choose j : ℝ) * p ^ j * (1 - p) ^ (K r - j) =
        (1 - p) ^ K r + (K r : ℝ) * (1 - p) ^ (K r - 1) * p +
          ∑ j ∈ Finset.Ico 2 (K r + 1), ((K r).choose j : ℝ) * p ^ j * (1 - p) ^ (K r - j) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ K r + 1), Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero,
        Nat.choose_one_right, pow_one]; ring
    rw [show 1 - (1 - p) ^ K r - (K r : ℝ) * (1 - p) ^ (K r - 1) * p =
        ∑ j ∈ Finset.Ico 2 (K r + 1), ((K r).choose j : ℝ) * p ^ j * (1 - p) ^ (K r - j) by
      linarith [hbinom, hsplit]]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 j)) (one_sub_pow_nonneg hp1 _)

/-- Simplex admissibility `K r * q_{r,s} ≤ q_r`. -/
theorem mul_soleDefectiveProb_le_levelOutcomeProb {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (r : Fin d) : (K r : ℝ) * soleDefectiveProb K p r ≤ levelOutcomeProb K p r :=
  sub_nonneg.mp (multiLevelProb_nonneg K hp0 hp1 r)

/-- Upper bound `levelOutcomeProb K p r ≤ 1`. -/
theorem levelOutcomeProb_le_one {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin d) : levelOutcomeProb K p r ≤ 1 := by
  have hsum := sum_levelOutcomeProb_add_negOutcomeProb_eq_one K p
  have hsingle : levelOutcomeProb K p r ≤ ∑ s : Fin d, levelOutcomeProb K p s :=
    Finset.single_le_sum (fun s _ ↦ levelOutcomeProb_nonneg K hp0 hp1 s) (Finset.mem_univ r)
  linarith [negOutcomeProb_nonneg K hp1]

/-- Upper bound `multiLevelProb K p r ≤ 1`. -/
theorem multiLevelProb_le_one {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin d) : multiLevelProb K p r ≤ 1 := by
  rw [multiLevelProb_def]
  linarith [levelOutcomeProb_le_one K hp0 hp1 r,
    mul_nonneg (Nat.cast_nonneg (K r)) (soleDefectiveProb_nonneg K hp0 hp1 r)]

/-- Upper bound `soleDefectiveProb K p r ≤ 1`. -/
theorem soleDefectiveProb_le_one {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin d) : soleDefectiveProb K p r ≤ 1 := by
  rw [soleDefectiveProb_def]
  have hprod1 : ∏ t ∈ Finset.Iio r, (1 - p) ^ K t ≤ 1 :=
    Finset.prod_le_one₀ (fun t _ ↦ one_sub_pow_nonneg hp1 (K t))
      fun t _ ↦ one_sub_pow_le_one hp0 hp1 (K t)
  exact (mul_le_of_le_one_left (mul_nonneg (one_sub_pow_nonneg hp1 _) hp0) hprod1).trans
    ((mul_le_of_le_one_left hp0 (one_sub_pow_le_one hp0 hp1 _)).trans hp1)

/-- `unitInterval` wrapper for `levelTailAvoidProb`. -/
noncomputable def levelTailAvoidProbI {d : ℕ} (K : Fin d → ℕ) (p : unitInterval) (r : Fin d) :
    unitInterval :=
  ⟨levelTailAvoidProb K p r, levelTailAvoidProb_nonneg K p.2.2 r,
    levelTailAvoidProb_le_one K p.2.1 p.2.2 r⟩

@[simp, grind =] theorem coe_levelTailAvoidProbI {d : ℕ} (K : Fin d → ℕ) (p : unitInterval)
    (r : Fin d) : (levelTailAvoidProbI K p r : ℝ) = levelTailAvoidProb K (p : ℝ) r := rfl

/-- `unitInterval` wrapper for `soleDefectiveProb`. -/
noncomputable def soleDefectiveProbI {d : ℕ} (K : Fin d → ℕ) (p : unitInterval) (r : Fin d) :
    unitInterval :=
  ⟨soleDefectiveProb K p r, soleDefectiveProb_nonneg K p.2.1 p.2.2 r,
    soleDefectiveProb_le_one K p.2.1 p.2.2 r⟩

@[simp, grind =] theorem coe_soleDefectiveProbI {d : ℕ} (K : Fin d → ℕ) (p : unitInterval)
    (r : Fin d) : (soleDefectiveProbI K p r : ℝ) = soleDefectiveProb K (p : ℝ) r := rfl

/-- `unitInterval` wrapper for `levelOutcomeProb`. -/
noncomputable def levelOutcomeProbI {d : ℕ} (K : Fin d → ℕ) (p : unitInterval) (r : Fin d) :
    unitInterval :=
  ⟨levelOutcomeProb K p r, levelOutcomeProb_nonneg K p.2.1 p.2.2 r,
    levelOutcomeProb_le_one K p.2.1 p.2.2 r⟩

@[simp, grind =] theorem coe_levelOutcomeProbI {d : ℕ} (K : Fin d → ℕ) (p : unitInterval)
    (r : Fin d) : (levelOutcomeProbI K p r : ℝ) = levelOutcomeProb K (p : ℝ) r := rfl

/-- `unitInterval` wrapper for `negOutcomeProb`. -/
noncomputable def negOutcomeProbI {d : ℕ} (K : Fin d → ℕ) (p : unitInterval) : unitInterval :=
  ⟨negOutcomeProb K p, negOutcomeProb_nonneg K p.2.2, negOutcomeProb_le_one K p.2.1 p.2.2⟩

@[simp, grind =] theorem coe_negOutcomeProbI {d : ℕ} (K : Fin d → ℕ) (p : unitInterval) :
    (negOutcomeProbI K p : ℝ) = negOutcomeProb K (p : ℝ) := rfl

private lemma card_filter_subtype_eq_levelCount {N d : ℕ} (u₀ : Fin N → DefectivityLevel d)
    (r : Fin d) :
    (Finset.univ.filter fun i : {i : Fin N // u₀ i < ⊤} ↦
        u₀ i.1 = (r : DefectivityLevel d)).card = levelCount u₀ r := by
  rw [levelCount_def]
  refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i, hi ▸ WithTop.coe_lt_top r⟩, by simpa using hi, rfl⟩)

/-- Multinomial probability simplex `\mathbf{q}` for test-outcome counts `\mathbf{M}`. -/
noncomputable def mVectorSimplex {d N : ℕ} (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) :
    StdSimplex NNReal (Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤})) where
  weights := Finsupp.equivFunOnFinite.symm fun e ↦
    e.elim (NNReal.mk (negOutcomeProb (levelCount u₀) (p : ℝ))
        (negOutcomeProb_nonneg _ (unitInterval.le_one p)))
      (Sum.elim
        (fun r ↦ NNReal.mk (multiLevelProb (levelCount u₀) (p : ℝ) r)
          (multiLevelProb_nonneg _ (unitInterval.nonneg p) (unitInterval.le_one p) r))
        (fun i ↦ NNReal.mk
          (soleDefectiveProb (levelCount u₀) (p : ℝ) (WithTop.untop (u₀ i.1) i.2.ne))
          (soleDefectiveProb_nonneg _ (unitInterval.nonneg p) (unitInterval.le_one p) _)))
  nonneg _ := bot_le
  total := by
    classical
    apply NNReal.eq
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_option, Fintype.sum_sum_type,
      Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    push_cast
    have hfib : ∑ i : {i : Fin N // u₀ i < ⊤},
        soleDefectiveProb (levelCount u₀) (p : ℝ) (WithTop.untop (u₀ i.1) i.2.ne) =
        ∑ r : Fin d, (levelCount u₀ r : ℝ) * soleDefectiveProb (levelCount u₀) (p : ℝ) r := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun i : {i : Fin N // u₀ i < ⊤} ↦ WithTop.untop (u₀ i.1) i.2.ne) (fun _ _ ↦ by simp)
        (fun i ↦ soleDefectiveProb (levelCount u₀) (p : ℝ) (WithTop.untop (u₀ i.1) i.2.ne))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcard : (Finset.univ.filter (fun i : {i : Fin N // u₀ i < ⊤} ↦
          WithTop.untop (u₀ i.1) i.2.ne = r)).card = levelCount u₀ r := by
        rw [← card_filter_subtype_eq_levelCount u₀ r]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by rw [← h, WithTop.coe_untop],
          fun h ↦ WithTop.coe_injective (by rw [WithTop.coe_untop, h])⟩
      rw [Finset.sum_congr rfl (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]),
        Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hfib, add_comm (negOutcomeProb _ _), ← Finset.sum_add_distrib]
    simpa [add_comm] using
      sum_mul_soleDefectiveProb_add_multiLevelProb_add_negOutcomeProb_eq_one (levelCount u₀) (p : ℝ)

@[simp, grind =] theorem mVectorSimplex_weights_none {d N : ℕ} (u₀ : Fin N → DefectivityLevel d)
    (p : unitInterval) : ((mVectorSimplex u₀ p).weights none : ℝ) =
      negOutcomeProb (levelCount u₀) (p : ℝ) := rfl

@[simp, grind =] theorem mVectorSimplex_weights_inl {d N : ℕ} (u₀ : Fin N → DefectivityLevel d)
    (p : unitInterval) (r : Fin d) : ((mVectorSimplex u₀ p).weights (some (Sum.inl r)) : ℝ) =
      multiLevelProb (levelCount u₀) (p : ℝ) r := rfl

@[simp, grind =] theorem mVectorSimplex_weights_inr {d N : ℕ} (u₀ : Fin N → DefectivityLevel d)
    (p : unitInterval) (i : {i : Fin N // u₀ i < ⊤}) :
    ((mVectorSimplex u₀ p).weights (some (Sum.inr i)) : ℝ) =
      soleDefectiveProb (levelCount u₀) (p : ℝ) (WithTop.untop (u₀ i.1) i.2.ne) := rfl

/-- Value of `mVectorSimplex` at `none` when `u₀ ∈ defectiveVectors d N K`. -/
theorem mVectorSimplex_weights_none_of_mem {d N : ℕ} {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval) :
    ((mVectorSimplex u₀ p).weights none : ℝ) = negOutcomeProb K (p : ℝ) := by
  rw [mVectorSimplex_weights_none, show levelCount u₀ = K from funext (mem_defectiveVectors.mp hu₀)]

/-- Value of `mVectorSimplex` at `some (Sum.inl r)` when `u₀ ∈ defectiveVectors d N K`. -/
theorem mVectorSimplex_weights_inl_of_mem {d N : ℕ} {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) :
    ((mVectorSimplex u₀ p).weights (some (Sum.inl r)) : ℝ) = multiLevelProb K (p : ℝ) r := by
  rw [mVectorSimplex_weights_inl, show levelCount u₀ = K from funext (mem_defectiveVectors.mp hu₀)]

/-- Value of `mVectorSimplex` at `some (Sum.inr i)` when `u₀ ∈ defectiveVectors d N K`. -/
theorem mVectorSimplex_weights_inr_of_mem {d N : ℕ} {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (i : {i : Fin N // u₀ i < ⊤}) :
    ((mVectorSimplex u₀ p).weights (some (Sum.inr i)) : ℝ) =
      soleDefectiveProb K (p : ℝ) (WithTop.untop (u₀ i.1) i.2.ne) := by
  rw [mVectorSimplex_weights_inr, show levelCount u₀ = K from funext (mem_defectiveVectors.mp hu₀)]

private lemma card_filter_u_mem {N d : ℕ} (u₀ : Fin N → DefectivityLevel d) (s : Finset (Fin d)) :
    (Finset.univ.filter fun i : Fin N ↦ ∃ r ∈ s, u₀ i = (r : DefectivityLevel d)).card =
      ∑ r ∈ s, levelCount u₀ r := by
  classical
  have hpart : Finset.univ.filter (fun i : Fin N ↦ ∃ r ∈ s, u₀ i = (r : DefectivityLevel d)) =
      s.biUnion fun r ↦ Finset.univ.filter fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d) := by
    ext i; simp
  have hdisj : (s : Set (Fin d)).PairwiseDisjoint fun r ↦
      Finset.univ.filter fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d) := by
    intro r₁ _ r₂ _ hne; simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter,
      Finset.mem_univ, true_and]
    intro i h1 h2; exact hne (WithTop.coe_injective (h1.symm.trans h2))
  rw [hpart, Finset.card_biUnion hdisj]; rfl

private lemma card_filter_u_lt {N d : ℕ} (u₀ : Fin N → DefectivityLevel d) (r : Fin d) :
    (Finset.univ.filter fun i : Fin N ↦ u₀ i < (r : DefectivityLevel d)).card =
      ∑ t ∈ Finset.Iio r, levelCount u₀ t := by
  rw [← card_filter_u_mem u₀ (Finset.Iio r)]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  exact ⟨fun hlt ↦ by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans (WithTop.coe_lt_top r)).ne
      exact ⟨t, WithTop.coe_lt_coe.mp (ht ▸ hlt), ht.symm⟩,
    fun ⟨t, htr, ht⟩ ↦ ht ▸ WithTop.coe_lt_coe.mpr htr⟩

private lemma card_filter_u_le {N d : ℕ} (u₀ : Fin N → DefectivityLevel d) (r : Fin d) :
    (Finset.univ.filter fun i : Fin N ↦ u₀ i ≤ (r : DefectivityLevel d)).card =
      ∑ t ∈ Finset.Iic r, levelCount u₀ t := by
  rw [← card_filter_u_mem u₀ (Finset.Iic r)]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  exact ⟨fun hle ↦ by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hle.trans_lt (WithTop.coe_lt_top r)).ne
      exact ⟨t, WithTop.coe_le_coe.mp (ht ▸ hle), ht.symm⟩,
    fun ⟨t, htr, ht⟩ ↦ ht ▸ WithTop.coe_le_coe.mpr htr⟩

/-- Number of defective items (`u₀ i < ⊤`) equals `∑ r, levelCount u₀ r`. -/
theorem card_filter_u_lt_top {N d : ℕ} (u₀ : Fin N → DefectivityLevel d) :
    (Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤).card = ∑ r : Fin d, levelCount u₀ r := by
  rw [← card_filter_u_mem u₀ Finset.univ]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hlt ↦ by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hlt.ne; exact ⟨r, hr.symm⟩,
    fun ⟨r, hr⟩ ↦ hr ▸ WithTop.coe_lt_top r⟩

private lemma bernoulliRowMeasure_real_testOutcome_top {N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) :
    (bernoulliRowMeasure N p).real {v : Fin N → Bool | testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = ⊤} =
      negOutcomeProb (levelCount u₀) (p : ℝ) := by
  let D := Finset.univ.filter fun i : Fin N ↦ u₀ i < ⊤
  have hset : {v : Fin N → Bool | testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = ⊤} =
      {v : Fin N → Bool | ∀ i ∈ D, v i = false} := by
    ext v; simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, D]
    refine ⟨fun htop i hi ↦ by_contra fun hnot ↦
        absurd (htop ▸ testOutcome_le (Bool.eq_true_of_not_eq_false hnot)) (not_le_of_gt hi),
      fun hfalse ↦ top_le_iff.mp (le_testOutcome_iff.mpr fun j hvj ↦ by_contra fun hlt ↦
        absurd hvj (by simp [hfalse j (lt_top_iff_ne_top.mpr (ne_top_of_lt (not_le.mp hlt)))]))⟩
  rw [hset, bernoulliRowMeasure_real_forall_false D p, card_filter_u_lt_top, negOutcomeProb_def]

private lemma bernoulliRowMeasure_real_testOutcome_above {N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) (r : Fin d) :
    (bernoulliRowMeasure N p).real
        {v : Fin N → Bool | (r : DefectivityLevel d) < testOutcome (fun _ : Fin 1 ↦ v) u₀ 0} =
      levelTailAvoidProb (levelCount u₀) (p : ℝ) r := by
  let Dle := Finset.univ.filter fun j : Fin N ↦ u₀ j ≤ (r : DefectivityLevel d)
  have hset : {v : Fin N → Bool | (r : DefectivityLevel d) < testOutcome (fun _ : Fin 1 ↦ v) u₀ 0} =
      {v : Fin N → Bool | ∀ j ∈ Dle, v j = false} := by
    ext v; simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, Dle]
    refine ⟨fun hlt j hj ↦ by_contra fun hnot ↦ ?_, fun hfalse ↦ ?_⟩
    · have hvj : v j = true := Bool.eq_true_of_not_eq_false hnot
      exact absurd ((testOutcome_le hvj).trans hj) (not_le_of_gt hlt)
    · rcases eq_or_ne (testOutcome (fun _ : Fin 1 ↦ v) u₀ 0) ⊤ with htop | hne
      · exact htop ▸ WithTop.coe_lt_top r
      · obtain ⟨j, hvj, huj⟩ := exists_eq_testOutcome_of_ne_top hne
        by_contra hle; exact absurd hvj (by simp [hfalse j (huj.trans_le (not_lt.mp hle))])
  rw [hset, bernoulliRowMeasure_real_forall_false Dle p, card_filter_u_le,
    levelTailAvoidProb_eq_pow]

private lemma bernoulliRowMeasure_real_testOutcome_eq {N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) (r : Fin d) :
    (bernoulliRowMeasure N p).real
        {v : Fin N → Bool | testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = (r : DefectivityLevel d)} =
      levelOutcomeProb (levelCount u₀) (p : ℝ) r := by
  let Dlt := Finset.univ.filter fun j : Fin N ↦ u₀ j < (r : DefectivityLevel d)
  let Dle := Finset.univ.filter fun j : Fin N ↦ u₀ j ≤ (r : DefectivityLevel d)
  have hdiff :
      {v : Fin N → Bool | testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = (r : DefectivityLevel d)} =
      {v | ∀ j ∈ Dlt, v j = false} \ {v | ∀ j ∈ Dle, v j = false} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Dlt, Dle]
    refine ⟨fun hout ↦ ⟨fun j hj ↦ by_contra fun hnot ↦ ?_, fun hle ↦ ?_⟩,
      fun ⟨hlt, hnot⟩ ↦ ?_⟩
    · have hvj : v j = true := Bool.eq_true_of_not_eq_false hnot
      exact absurd (hout ▸ testOutcome_le hvj) (not_le_of_gt hj)
    · obtain ⟨j, hvj, huj⟩ := exists_eq_testOutcome_of_ne_top (hout ▸ WithTop.coe_ne_top)
      exact absurd hvj (by simp [hle j (huj.trans hout).le])
    · push Not at hnot; obtain ⟨j, hjle, hvj⟩ := hnot
      have hvj' : v j = true := Bool.eq_true_of_not_eq_false hvj
      refine le_antisymm ((testOutcome_le hvj').trans hjle) (le_testOutcome_iff.mpr fun k hvk ↦ ?_)
      by_contra hk; exact absurd hvk (by simp [hlt k (not_le.mp hk)])
  have hsub : {v : Fin N → Bool | ∀ j ∈ Dle, v j = false} ⊆
      {v : Fin N → Bool | ∀ j ∈ Dlt, v j = false} := fun v hv j hj ↦
    hv j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.le⟩)
  rw [hdiff, measureReal_sdiff hsub MeasurableSet.of_discrete,
    bernoulliRowMeasure_real_forall_false Dlt p, bernoulliRowMeasure_real_forall_false Dle p,
    card_filter_u_lt, card_filter_u_le]
  have hIic : Finset.Iic r = insert r (Finset.Iio r) := by ext; simp [le_iff_lt_or_eq]
  rw [hIic, Finset.sum_insert Finset.notMem_Iio_self, add_comm (levelCount u₀ r), pow_add,
    levelOutcomeProb_def, ← Finset.prod_pow_eq_pow_sum]; ring

private noncomputable def rowCategory {N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (v : Fin N → Bool) : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) :=
  (testOutcome (fun _ : Fin 1 ↦ v) u₀ 0).recTopCoe none fun r ↦
    let S := Finset.univ.filter fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d) ∧ v i = true
    if hS : S.card = 1 then
      let i₀ := Classical.choose (Finset.card_eq_one.mp hS)
      have hi₀ : u₀ i₀ < ⊤ := by
        have hmem : i₀ ∈ S :=
          (Classical.choose_spec (Finset.card_eq_one.mp hS)) ▸ Finset.mem_singleton_self i₀
        exact ((Finset.mem_filter.mp hmem).2.1 ▸ WithTop.coe_lt_top r)
      some (Sum.inr ⟨i₀, hi₀⟩)
    else some (Sum.inl r)

private lemma rowCategory_eq_none_iff {N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (v : Fin N → Bool) :
    rowCategory u₀ v = none ↔ testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = ⊤ := by
  rcases eq_or_ne (testOutcome (fun _ : Fin 1 ↦ v) u₀ 0) ⊤ with htop | hne
  · simp [rowCategory, htop]
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    dsimp [rowCategory]; rw [← hr, WithTop.recTopCoe_coe]; split_ifs <;> simp [WithTop.coe_ne_top]

private lemma rowCategory_eq_inr_iff {N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (v : Fin N → Bool) (i : {i : Fin N // u₀ i < ⊤}) :
    rowCategory u₀ v = some (Sum.inr i) ↔
      v i.1 = true ∧ ∀ j : Fin N, j ≠ i.1 → u₀ j ≤ u₀ i.1 → v j = false := by
  constructor
  · intro h
    rcases eq_or_ne (testOutcome (fun _ : Fin 1 ↦ v) u₀ 0) ⊤ with htop | hne
    · simp [rowCategory, htop] at h
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      dsimp [rowCategory] at h; rw [← hr, WithTop.recTopCoe_coe] at h
      split_ifs at h with hS
      · simp only [Option.some.injEq, Sum.inr.injEq] at h
        have hS_eq := Classical.choose_spec (Finset.card_eq_one.mp hS)
        have hi_mem : i.1 ∈ Finset.univ.filter (fun j : Fin N ↦
            u₀ j = (r : DefectivityLevel d) ∧ v j = true) := by
          let i₀ := Classical.choose (Finset.card_eq_one.mp hS)
          have hmem : i₀ ∈ Finset.univ.filter (fun j : Fin N ↦
              u₀ j = (r : DefectivityLevel d) ∧ v j = true) :=
            hS_eq.symm ▸ Finset.mem_singleton_self i₀
          have hval : i₀ = i.1 := congrArg Subtype.val h
          rwa [hval] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
        refine ⟨hi_mem.2, fun j hji hle ↦ by_contra fun hnot ↦ ?_⟩
        have hvj : v j = true := Bool.eq_true_of_not_eq_false hnot
        have hj_mem : j ∈ Finset.univ.filter (fun k : Fin N ↦
            u₀ k = (r : DefectivityLevel d) ∧ v k = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            le_antisymm (hi_mem.1 ▸ hle) (hr ▸ testOutcome_le hvj), hvj⟩
        have hj_eq : j = i.1 := by
          have h₁ : j ∈ ({Classical.choose (Finset.card_eq_one.mp hS)} : Finset (Fin N)) :=
            hS_eq ▸ hj_mem
          exact (Finset.mem_singleton.mp h₁).trans (congrArg Subtype.val h)
        exact hji hj_eq
      · cases h
  · rintro ⟨hvi, hsole⟩
    have hy_eq : testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = u₀ i.1 :=
      testOutcome_eq_of_soleDefective hvi hsole
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp i.2.ne
    have hout : testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = (r : DefectivityLevel d) :=
      hy_eq.trans hr.symm
    have hS_eq : (Finset.univ.filter fun j : Fin N ↦
        u₀ j = (r : DefectivityLevel d) ∧ v j = true) = {i.1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨huj, hvj⟩ ↦ by_contra fun hji ↦
          absurd hvj (by simp [hsole j hji (hr ▸ huj.le)]),
        fun hj ↦ hj ▸ ⟨hr.symm, hvi⟩⟩
    have hS1 : (Finset.univ.filter fun j : Fin N ↦
        u₀ j = (r : DefectivityLevel d) ∧ v j = true).card = 1 := by
      rw [hS_eq, Finset.card_singleton]
    dsimp [rowCategory]; rw [hout, WithTop.recTopCoe_coe]; split_ifs
    refine congrArg (Option.some ∘ Sum.inr) (Subtype.ext ?_)
    let i₀ := Classical.choose (Finset.card_eq_one.mp hS1)
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp hS1)
    have hmem : i₀ ∈ ({i.1} : Finset (Fin N)) :=
      hS_eq ▸ hspec.symm ▸ Finset.mem_singleton_self i₀
    exact Finset.mem_singleton.mp hmem

private lemma rowCategory_eq_inl_iff {N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (v : Fin N → Bool) (r : Fin d) :
    rowCategory u₀ v = some (Sum.inl r) ↔
      testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = (r : DefectivityLevel d) ∧
      2 ≤ (Finset.univ.filter fun j : Fin N ↦
        u₀ j = (r : DefectivityLevel d) ∧ v j = true).card := by
  rcases eq_or_ne (testOutcome (fun _ : Fin 1 ↦ v) u₀ 0) ⊤ with htop | hne
  · simp [rowCategory, htop]
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
    dsimp [rowCategory]; conv_lhs => rw [← hs, WithTop.recTopCoe_coe]
    split_ifs with hS
    · simp only [Option.some.injEq, Sum.inr_ne_inl, false_iff, not_and, not_le]; intro hout
      obtain rfl : s = r := WithTop.coe_injective (hs.trans hout)
      omega
    · simp only [Option.some.injEq, Sum.inl.injEq]
      refine ⟨fun hsr ↦ ?_, fun ⟨hout, _⟩ ↦ WithTop.coe_injective (hs.trans hout)⟩
      subst hsr
      obtain ⟨j, hvj, huj⟩ := exists_eq_testOutcome_of_ne_top (hs ▸ WithTop.coe_ne_top)
      have hpos : 0 < (Finset.univ.filter fun k : Fin N ↦
          u₀ k = (s : DefectivityLevel d) ∧ v k = true).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, huj.trans hs.symm, hvj⟩⟩
      exact ⟨hs.symm, by omega⟩

private lemma rowCategory_row_eq {T N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (x : TestMatrix T N) (e : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤})) :
    (Finset.univ.filter fun t : Fin T ↦ rowCategory u₀ (x t) = e).card = mVectorCounts u₀ x e := by
  cases e with
  | none =>
    rw [mVectorCounts_none, negTestCount_def]; congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rowCategory_eq_none_iff, testOutcome_def, testOutcome_def]
  | some s =>
    cases s with
    | inl r =>
      rw [mVectorCounts_inl, multiLevelTestCount_def]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [rowCategory_eq_inl_iff, testOutcome_def, testOutcome_def]
    | inr i =>
      rw [mVectorCounts_inr, soleDefectiveTestCount_def]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [rowCategory_eq_inr_iff]

private lemma bernoulliRowMeasure_real_sole_row {N d : ℕ}
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) (i : {i : Fin N // u₀ i < ⊤}) :
    (bernoulliRowMeasure N p).real
        {v : Fin N → Bool | v i.1 = true ∧ ∀ j : Fin N, j ≠ i.1 → u₀ j ≤ u₀ i.1 → v j = false} =
      soleDefectiveProb (levelCount u₀) (p : ℝ) (WithTop.untop (u₀ i.1) i.2.ne) := by
  classical
  let r : Fin d := WithTop.untop (u₀ i.1) i.2.ne
  have hir : u₀ i.1 = (r : DefectivityLevel d) := (WithTop.coe_untop (u₀ i.1) i.2.ne).symm
  let B := Finset.univ.filter fun j : Fin N ↦ j ≠ i.1 ∧ u₀ j ≤ u₀ i.1
  have hset : {v : Fin N → Bool |
      v i.1 = true ∧ ∀ j : Fin N, j ≠ i.1 → u₀ j ≤ u₀ i.1 → v j = false} =
      {v : Fin N → Bool | (∀ k ∈ ({i.1} : Finset (Fin N)), v k = true) ∧
        (∀ j ∈ B, v j = false)} := by ext v; simp [B]
  have hdisj : Disjoint ({i.1} : Finset (Fin N)) B := Finset.disjoint_left.mpr fun j hj hB ↦ by
    simp only [Finset.mem_singleton] at hj; simp only [Finset.mem_filter, B] at hB; exact hB.2.1 hj
  have hB_card : B.card = (∑ t ∈ Finset.Iio r, levelCount u₀ t) + (levelCount u₀ r - 1) := by
    let B₁ := Finset.univ.filter fun j : Fin N ↦ u₀ j < (r : DefectivityLevel d)
    let B₂ := (Finset.univ.filter fun j : Fin N ↦ u₀ j = (r : DefectivityLevel d)).erase i.1
    have hBpart : B = B₁ ∪ B₂ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_erase, hir, B, B₁, B₂]
      refine ⟨fun ⟨hji, hle⟩ ↦ (lt_or_eq_of_le hle).imp id (fun heq ↦ ⟨hji, heq⟩), ?_⟩
      rintro (hlt | ⟨hji, heq⟩)
      · exact ⟨fun h ↦ by rw [h, hir] at hlt; exact lt_irrefl _ hlt, hlt.le⟩
      · exact ⟨hji, heq.le⟩
    have hBdisj : Disjoint B₁ B₂ := by
      dsimp only [B₁, B₂]
      simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      intro j h1 h2; exact ne_of_lt h1 h2.2
    rw [hBpart, Finset.card_union_of_disjoint hBdisj, card_filter_u_lt,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, hir⟩), levelCount_def]
  rw [hset, bernoulliRowMeasure_real_cylinder hdisj p, Finset.card_singleton, pow_one,
    hB_card, pow_add, soleDefectiveProb_def, ← Finset.prod_pow_eq_pow_sum]; dsimp only [r]; ring

private lemma bernoulliRowMeasure_real_rowCategory_singleton {N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval)
    (e : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤})) :
    (bernoulliRowMeasure N p).real {v : Fin N → Bool | rowCategory u₀ v = e} =
      ((mVectorSimplex u₀ p).weights e : ℝ) := by
  classical
  cases e with
  | none =>
    simp_rw [rowCategory_eq_none_iff]
    rw [bernoulliRowMeasure_real_testOutcome_top, mVectorSimplex_weights_none]
  | some s => cases s with
    | inr i =>
      simp_rw [rowCategory_eq_inr_iff]
      rw [bernoulliRowMeasure_real_sole_row, mVectorSimplex_weights_inr]
    | inl r =>
      let Er : Set (Fin N → Bool) :=
        {v | testOutcome (fun _ : Fin 1 ↦ v) u₀ 0 = (r : DefectivityLevel d)}
      let Ir : Finset {i : Fin N // u₀ i < ⊤} :=
        Finset.univ.filter fun i ↦ u₀ i.1 = (r : DefectivityLevel d)
      have hEr_part : Er = {v | rowCategory u₀ v = some (Sum.inl r)} ∪
          ⋃ i ∈ Ir, {v | rowCategory u₀ v = some (Sum.inr i)} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, rowCategory_eq_inl_iff,
          rowCategory_eq_inr_iff, Finset.mem_filter, Finset.mem_univ, true_and, Er, Ir]
        refine ⟨fun hout ↦ ?_, fun h ↦ ?_⟩
        · let At := Finset.univ.filter fun j : Fin N ↦ u₀ j = (r : DefectivityLevel d) ∧ v j = true
          have hne : At.Nonempty := by
            obtain ⟨i, hvi, hui⟩ := exists_eq_testOutcome_of_ne_top (hout ▸ WithTop.coe_ne_top)
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui.trans hout, hvi⟩⟩
          rcases Nat.lt_or_ge At.card 2 with hlt | hge
          · right
            have hcard1 : At.card = 1 :=
              Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Finset.card_pos.mpr hne)
            obtain ⟨i, hi_at⟩ := Finset.card_eq_one.mp hcard1
            have hi_mem : u₀ i = (r : DefectivityLevel d) ∧ v i = true := by
              have hmem : i ∈ At := hi_at ▸ Finset.mem_singleton_self i
              exact (Finset.mem_filter.mp hmem).2
            refine ⟨⟨i, hi_mem.1 ▸ WithTop.coe_lt_top r⟩, hi_mem.1, hi_mem.2,
              fun j hji hle ↦ by_contra fun hnot ↦ ?_⟩
            have hvj : v j = true := Bool.eq_true_of_not_eq_false hnot
            have hj_mem : j ∈ At := Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, le_antisymm (hi_mem.1 ▸ hle) (hout ▸ testOutcome_le hvj), hvj⟩
            rw [hi_at, Finset.mem_singleton] at hj_mem; exact hji hj_mem
          · left; exact ⟨hout, hge⟩
        · rcases h with ⟨hout, _⟩ | ⟨i, hir, hvi, hsole⟩
          · exact hout
          · exact (testOutcome_eq_of_soleDefective hvi hsole).trans hir
      have hdisj_u : Disjoint {v : Fin N → Bool | rowCategory u₀ v = some (Sum.inl r)}
          (⋃ i ∈ Ir, {v : Fin N → Bool | rowCategory u₀ v = some (Sum.inr i)}) := by
        rw [Set.disjoint_left]; intro v hv1 hv2
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hv1 hv2
        obtain ⟨i, _, hv2⟩ := hv2; exact absurd (hv1.symm.trans hv2) (by simp)
      have hdisj_ir : (Ir : Set {i : Fin N // u₀ i < ⊤}).PairwiseDisjoint fun i ↦
          {v : Fin N → Bool | rowCategory u₀ v = some (Sum.inr i)} := by
        intro i₁ _ i₂ _ hne; rw [Function.onFun, Set.disjoint_left]
        intro v hv1 hv2; exact hne (by simpa using hv1.symm.trans hv2)
      have hsum_inr : (bernoulliRowMeasure N p).real
          (⋃ i ∈ Ir, {v : Fin N → Bool | rowCategory u₀ v = some (Sum.inr i)}) =
          (levelCount u₀ r : ℝ) * soleDefectiveProb (levelCount u₀) (p : ℝ) r := by
        rw [measureReal_biUnion_finset hdisj_ir (fun _ _ ↦ MeasurableSet.of_discrete)]
        have hterm : ∀ i ∈ Ir, (bernoulliRowMeasure N p).real
            {v : Fin N → Bool | rowCategory u₀ v = some (Sum.inr i)} =
            soleDefectiveProb (levelCount u₀) (p : ℝ) r := fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ir] at hi
          simp_rw [rowCategory_eq_inr_iff]; rw [bernoulliRowMeasure_real_sole_row]
          have huntop : (WithTop.untop (u₀ i.1) i.2.ne : Fin d) = r :=
            WithTop.coe_injective (by rw [WithTop.coe_untop, hi])
          rw [huntop]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_subtype_eq_levelCount,
          nsmul_eq_mul]
      have hsum_eq := measureReal_union (μ := bernoulliRowMeasure N p) hdisj_u
        MeasurableSet.of_discrete (measure_ne_top _ _) (measure_ne_top _ _)
      rw [← hEr_part, bernoulliRowMeasure_real_testOutcome_eq, hsum_inr] at hsum_eq
      rw [mVectorSimplex_weights_inl, multiLevelProb_def]; linarith

/-- **Multinomial distribution of the test-count vector `M`**: under
`bernoulliDesignMeasure T N p`, `mVectorCounts u₀` follows
`multinomialMeasure T (mVectorSimplex u₀ p)`. -/
theorem hasLaw_mVectorCounts {T N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (p : unitInterval) :
    HasLaw (mVectorCounts u₀) (multinomialMeasure T (mVectorSimplex u₀ p))
      (bernoulliDesignMeasure T N p) := by
  classical
  let instM : MeasurableSpace (Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤})) := ⊤
  have instS : MeasurableSingletonClass (Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤})) :=
    ⟨fun _ ↦ trivial⟩
  have hrow_cat : HasLaw (rowCategory u₀) (categoricalMeasure (mVectorSimplex u₀ p))
      (bernoulliRowMeasure N p) := by
    refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun e ↦ ?_⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton e),
      categoricalMeasure_real_singleton]
    exact bernoulliRowMeasure_real_rowCategory_singleton u₀ p e
  have hind : iIndepFun (fun t (x : TestMatrix T N) ↦ rowCategory u₀ (x t))
      (bernoulliDesignMeasure T N p) :=
    (iIndepFun_rows_bernoulliDesignMeasure T N p).comp (fun _ ↦ rowCategory u₀)
      (fun _ ↦ Measurable.of_discrete)
  have hmult := hind.hasLaw_card_filter_multinomialMeasure
    (fun t ↦ hrow_cat.comp (hasLaw_row_bernoulliDesignMeasure T N p t)) Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hmult
  have hfun : (fun x : TestMatrix T N ↦ fun e ↦
      (Finset.univ.filter fun t : Fin T ↦ rowCategory u₀ (x t) = e).card) =
      mVectorCounts u₀ := funext fun x ↦ funext fun e ↦ rowCategory_row_eq u₀ x e
  rwa [hfun] at hmult

/-- Bridge from `bernoulliDesignMeasure` on `mVectorCounts` to `multinomialMeasure`. -/
theorem bernoulliDesignMeasure_real_mVectorCounts_eq {T N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval)
    (m : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) → ℕ) :
    (bernoulliDesignMeasure T N p).real {x | mVectorCounts u₀ x = m} =
      (multinomialMeasure T (mVectorSimplex u₀ p)).real {m} := by
  rw [show {x : TestMatrix T N | mVectorCounts u₀ x = m} = (mVectorCounts u₀) ⁻¹' {m} from rfl,
    ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton m),
    (hasLaw_mVectorCounts (T := T) u₀ p).map_eq]

/-- Explicit factorial multinomial probability mass formula for `P(M = m)`. -/
theorem bernoulliDesignMeasure_real_mVectorCounts_singleton {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (m : Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤}) → ℕ) :
    (bernoulliDesignMeasure T N p).real {x | mVectorCounts u₀ x = m} =
      if ∑ e, m e = T then
        ((T.factorial : ℝ) /
          (((m none).factorial : ℝ) *
            (∏ r : Fin d, ((m (some (Sum.inl r))).factorial : ℝ)) *
            (∏ i : {i : Fin N // u₀ i < ⊤}, ((m (some (Sum.inr i))).factorial : ℝ)))) *
          (negOutcomeProb K (p : ℝ) ^ m none *
            (∏ r : Fin d, multiLevelProb K (p : ℝ) r ^ m (some (Sum.inl r))) *
            (∏ i : {i : Fin N // u₀ i < ⊤},
              soleDefectiveProb K (p : ℝ) (WithTop.untop (u₀ i.1) i.2.ne) ^
                m (some (Sum.inr i))))
      else 0 := by
  rw [bernoulliDesignMeasure_real_mVectorCounts_eq, multinomialMeasure_real_singleton]
  split_ifs with hsum
  · rw [Fintype.prod_option, Fintype.prod_sum_type, mul_assoc, Fintype.prod_option,
      Fintype.prod_sum_type]
    simp_rw [mVectorSimplex_weights_none_of_mem hu₀ p, mVectorSimplex_weights_inl_of_mem hu₀ p,
      mVectorSimplex_weights_inr_of_mem hu₀ p]; ring
  · rfl

/-- Binomial law for the number of rows in a Bernoulli design matrix satisfying `P`. -/
theorem hasLaw_card_filter_rows {T N : ℕ} (p : unitInterval)
    (P : (Fin N → Bool) → Prop) [DecidablePred P] (q : unitInterval)
    (hq : (bernoulliRowMeasure N p).real {v | P v} = (q : ℝ)) :
    HasLaw (fun x : TestMatrix T N ↦ (Finset.univ.filter fun t : Fin T ↦ P (x t)).card)
      Bin(T, q) (bernoulliDesignMeasure T N p) := by
  classical
  let f : (Fin N → Bool) → ℕ := fun v ↦ if P v then 1 else 0
  have hf_law : HasLaw f Ber((1 : ℕ), 0, q) (bernoulliRowMeasure N p) := by
    refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton k)]
    match k with
    | 0 =>
      rw [show f ⁻¹' {0} = {v | P v}ᶜ from by ext; simp [f],
        measureReal_compl MeasurableSet.of_discrete, probReal_univ, hq,
        bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0) one_ne_zero rfl]
    | 1 =>
      rw [show f ⁻¹' {1} = {v | P v} from by ext; simp [f], hq,
        bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl zero_ne_one]
    | k + 2 =>
      rw [show f ⁻¹' {k + 2} = ∅ from by ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, f]; split_ifs <;> simp, measureReal_empty,
        bernoulliMeasure_real_apply_of_notMem_of_notMem q (measurableSet_singleton (k + 2))
          (by simp) (by simp)]
  have hind : iIndepFun (fun t (x : TestMatrix T N) ↦ f (x t)) (bernoulliDesignMeasure T N p) :=
    (iIndepFun_rows_bernoulliDesignMeasure T N p).comp (fun _ ↦ f) (fun _ ↦ Measurable.of_discrete)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind
    (fun t ↦ hf_law.comp (hasLaw_row_bernoulliDesignMeasure T N p t))
  simp only [Fintype.card_fin] at hsum
  rwa [show (fun x : TestMatrix T N ↦ ∑ t : Fin T, f (x t)) =
      fun x ↦ (Finset.univ.filter fun t : Fin T ↦ P (x t)).card from funext fun x ↦
    (Finset.card_filter (fun t : Fin T ↦ P (x t)) Finset.univ).symm] at hsum

private lemma hasLaw_testOutcome_count {T N d : ℕ} [NeZero d] (u₀ : Fin N → DefectivityLevel d)
    (p : unitInterval) (Q : DefectivityLevel d → Prop) [DecidablePred Q] (q : unitInterval)
    (hq : (bernoulliRowMeasure N p).real
        {v : Fin N → Bool | Q (testOutcome (fun _ : Fin 1 ↦ v) u₀ 0)} = (q : ℝ)) :
    HasLaw (fun x : TestMatrix T N ↦ (Finset.univ.filter fun t ↦ Q (testOutcome x u₀ t)).card)
      Bin(T, q) (bernoulliDesignMeasure T N p) := by
  classical
  have hlaw := hasLaw_card_filter_rows (T := T) p _ q hq
  rwa [show (fun x : TestMatrix T N ↦ (Finset.univ.filter fun t : Fin T ↦
      Q (testOutcome (fun _ : Fin 1 ↦ x t) u₀ 0)).card) =
      fun x ↦ (Finset.univ.filter fun t : Fin T ↦ Q (testOutcome x u₀ t)).card from
    funext fun x ↦ by congr 1] at hlaw

/-- Marginal Binomial law of `soleDefectiveTestCount x u₀ i`
(`M_{r,s} \sim \mathrm{Bin}(T, q_{r,s})`). -/
theorem hasLaw_soleDefectiveTestCount {T N d : ℕ} {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    {i : Fin N} {r : Fin d} (hir : u₀ i = (r : DefectivityLevel d)) :
    HasLaw (fun x : TestMatrix T N ↦ soleDefectiveTestCount x u₀ i)
      Bin(T, soleDefectiveProbI K p r) (bernoulliDesignMeasure T N p) := by
  classical
  let i' : {j : Fin N // u₀ j < ⊤} := ⟨i, hir ▸ WithTop.coe_lt_top r⟩
  have hq : (bernoulliRowMeasure N p).real
      {v : Fin N → Bool | v i = true ∧ ∀ j, j ≠ i → u₀ j ≤ u₀ i → v j = false} =
      (soleDefectiveProbI K p r : ℝ) := by
    rw [bernoulliRowMeasure_real_sole_row u₀ p i',
      show (WithTop.untop (u₀ i) i'.2.ne : Fin d) = r from
        WithTop.coe_injective (by rw [WithTop.coe_untop, hir]),
      show levelCount u₀ = K from funext (mem_defectiveVectors.mp hu₀), coe_soleDefectiveProbI]
  simpa only [soleDefectiveTestCount_def] using
    hasLaw_card_filter_rows (T := T) p _ (soleDefectiveProbI K p r) hq

/-- Marginal Binomial law of `negTestCount x u₀` (`M_\infty \sim \mathrm{Bin}(T, q_\infty)`). -/
theorem hasLaw_negTestCount {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval) :
    HasLaw (fun x : TestMatrix T N ↦ negTestCount x u₀)
      Bin(T, negOutcomeProbI K p) (bernoulliDesignMeasure T N p) :=
  hasLaw_testOutcome_count u₀ p (· = ⊤) (negOutcomeProbI K p) (by
    rw [bernoulliRowMeasure_real_testOutcome_top,
      show levelCount u₀ = K from funext (mem_defectiveVectors.mp hu₀), coe_negOutcomeProbI])

/-- Marginal Binomial law of `levelTestCount x u₀ r` (`M_r \sim \mathrm{Bin}(T, q_r)`). -/
theorem hasLaw_levelTestCount {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) :
    HasLaw (fun x : TestMatrix T N ↦ levelTestCount x u₀ r)
      Bin(T, levelOutcomeProbI K p r) (bernoulliDesignMeasure T N p) :=
  hasLaw_testOutcome_count u₀ p (· = (r : DefectivityLevel d)) (levelOutcomeProbI K p r) (by
    rw [bernoulliRowMeasure_real_testOutcome_eq,
      show levelCount u₀ = K from funext (mem_defectiveVectors.mp hu₀), coe_levelOutcomeProbI])

/-- Marginal Binomial law of `aboveLevelTestCount x u₀ r`
(`\overline{M}_r \sim \mathrm{Bin}(T, \psi_r)`). -/
theorem hasLaw_aboveLevelTestCount {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) :
    HasLaw (fun x : TestMatrix T N ↦ aboveLevelTestCount x u₀ r)
      Bin(T, levelTailAvoidProbI K p r) (bernoulliDesignMeasure T N p) :=
  hasLaw_testOutcome_count u₀ p ((r : DefectivityLevel d) < ·) (levelTailAvoidProbI K p r) (by
    rw [bernoulliRowMeasure_real_testOutcome_above,
      show levelCount u₀ = K from funext (mem_defectiveVectors.mp hu₀), coe_levelTailAvoidProbI])

/-- Occupancy formula `P(\exists s, M_{r,s} = 0) = 1 - \phi_{K_r}(q_{r,s}, T)`. -/
theorem bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (r : Fin d) :
    (bernoulliDesignMeasure T N p).real
        {x | ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} =
      1 - multinomialAllOccupiedProb (K r) (soleDefectiveProb K (p : ℝ) r) T := by
  classical
  let Ir : Finset {i : Fin N // u₀ i < ⊤} :=
    Finset.univ.filter fun i ↦ u₀ i.1 = (r : DefectivityLevel d)
  let s : Finset (Option (Fin d ⊕ {i : Fin N // u₀ i < ⊤})) := Ir.image (fun i ↦ some (Sum.inr i))
  have hs_card : s.card = K r := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)),
      ← mem_defectiveVectors.mp hu₀ r]
    exact card_filter_subtype_eq_levelCount u₀ r
  have hq : ∀ e ∈ s, ((mVectorSimplex u₀ p).weights e : ℝ) = soleDefectiveProb K (p : ℝ) r := by
    intro e he; rw [Finset.mem_image] at he; rcases he with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ir] at hi
    rw [mVectorSimplex_weights_inr_of_mem hu₀ p i]
    have huntop : (WithTop.untop (u₀ i.1) i.2.ne : Fin d) = r :=
      WithTop.coe_injective (by rw [WithTop.coe_untop, hi])
    rw [huntop]
  have hocc := multinomialMeasure_real_exists_zero_of_subset T (mVectorSimplex u₀ p) s hq
  rw [hs_card] at hocc
  have hpre : {x : TestMatrix T N |
      ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} =
      (mVectorCounts u₀) ⁻¹' {k | ∃ e ∈ s, k e = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Ir, s]
    exact ⟨fun ⟨i, hir, hzero⟩ ↦ ⟨some (Sum.inr ⟨i, hir ▸ WithTop.coe_lt_top r⟩),
        ⟨⟨i, hir ▸ WithTop.coe_lt_top r⟩, hir, rfl⟩, by simpa [mVectorCounts_inr] using hzero⟩,
      fun ⟨e, ⟨i, hir, he⟩, hzero⟩ ↦ ⟨i.1, hir, by
        rw [← he, mVectorCounts_inr] at hzero; exact hzero⟩⟩
  rw [hpre, ← map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    (hasLaw_mVectorCounts u₀ p).map_eq, hocc]

/-- Fixed-`u₀` occupancy lower bound on Tropical DD failure probability. -/
theorem le_bernoulliDesignMeasure_real_ddEstimate_ne {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) :
    1 - multinomialAllOccupiedProb (K r) (soleDefectiveProb K (p : ℝ) r) T ≤
      (bernoulliDesignMeasure T N p).real {x | ddEstimate x (testOutcome x u₀) ≠ u₀} := by
  rw [← bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero hu₀ p r]
  refine measureReal_mono fun x ⟨i, hir, hsole0⟩ ↦ ?_
  dsimp only [Set.mem_ofPred_eq]; rw [ddEstimate_ne_iff_exists_ddWitnessCount_eq_zero]
  exact ⟨r, i, hir, ddWitnessCount_eq_zero_of_soleDefectiveTestCount_eq_zero hsole0⟩

/-- Multinomial occupancy lower bound `1 - \phi_{K_r}(q_{r,1}, T)` on the Tropical DD error
probability `decoderErrorProb hK p ddEstimate`. -/
theorem le_decoderErrorProb_ddEstimate {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) (r : Fin d) :
    1 - multinomialAllOccupiedProb (K r) (soleDefectiveProb K (p : ℝ) r) T ≤
      decoderErrorProb (T := T) hK p ddEstimate := by
  obtain ⟨u₀, hu₀⟩ := defectiveVectors_nonempty_iff.mpr hK
  rw [decoderErrorProb_eq_bernoulliDesignMeasure_of_perm hK p ddEstimate
    (fun σ x y ↦ funext fun i ↦ ddEstimate_permCols σ x y i) hu₀]
  exact le_bernoulliDesignMeasure_real_ddEstimate_ne hu₀ p r

end

end Papers.arxiv_2309_07264
