module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2306_17716.Algorithm

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Impossibility of Competitive Ratio Below 2 for Deterministic Mechanisms

This module formalizes the lower-bound construction from Section 1.2 ("Bad Example") showing that
no causal deterministic single-sample prophet inequality mechanism can achieve a competitive ratio
strictly better than `2` on uniform matroids of rank `2`.

## Main declarations

* `Papers.arxiv_2306_17716.badExampleDetMeasure`: deterministic 3-item distribution `(m, m, 0)`.
* `Papers.arxiv_2306_17716.badExampleRandMeasure`: 3-item distribution `(m, m, Unif{0, M})`.
* `Papers.arxiv_2306_17716.badExample_case_le_one`: when the mechanism accepts `β ≤ 1` of the
  first two
  items on sample `(m, m, 0)` and prefix `(m, m)`, the prophet achieves `2 * m` while the gambler
  achieves `β * m ≤ m` on `badExampleDetMeasure m`.
* `Papers.arxiv_2306_17716.badExample_case_eq_two`: when the mechanism accepts both of the first
  two
  items on sample `(m, m, 0)` and prefix `(m, m)`, the prophet achieves `(1 / 2) * M + (3 / 2) * m`
  while the gambler achieves at most `(1 / 4) * M + (7 / 4) * m` on `badExampleRandMeasure m M`.
* `Papers.arxiv_2306_17716.no_deterministic_sspi_better_than_two`: for every causal deterministic
  rank-2 mechanism `decide` and every `α < 2`, there exists a 3-item independent nonnegative
  product distribution on which `α * E[Gambler] < E[Prophet]`.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* Section 1.2 ("Bad Example", lines 102–120): `Papers.arxiv_2306_17716.badExampleDetMeasure`,
`Papers.arxiv_2306_17716.badExampleRandMeasure`,
  `Papers.arxiv_2306_17716.badExample_case_le_one`,
  `Papers.arxiv_2306_17716.badExample_case_eq_two`, and
  `Papers.arxiv_2306_17716.no_deterministic_sspi_better_than_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Finset

namespace Papers.arxiv_2306_17716

/-! ### Distributions for the 3-item lower-bound instances -/

/-- Deterministic 3-item product-factor distributions with values `m`, `m`, and `0`. -/
noncomputable def badExampleDetMeasure (m : ℝ) : Fin 3 → MeasureTheory.Measure ℝ :=
  ![MeasureTheory.Measure.dirac m, MeasureTheory.Measure.dirac m, MeasureTheory.Measure.dirac 0]

/-- Three-item product-factor distributions with deterministic values `m`, `m` on the first two
items and a uniform two-point distribution on `{0, M}` for the third item. -/
noncomputable def badExampleRandMeasure (m M : ℝ) : Fin 3 → MeasureTheory.Measure ℝ :=
  ![MeasureTheory.Measure.dirac m, MeasureTheory.Measure.dirac m,
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac 0 +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac M]

instance instIsProbabilityMeasureBadExampleDet (m : ℝ) (i : Fin 3) :
    MeasureTheory.IsProbabilityMeasure (badExampleDetMeasure m i) := by
  fin_cases i <;> dsimp [badExampleDetMeasure] <;> infer_instance

instance instIsProbabilityMeasureBadExampleRand (m M : ℝ) (i : Fin 3) :
    MeasureTheory.IsProbabilityMeasure (badExampleRandMeasure m M i) := by
  fin_cases i
  · dsimp [badExampleRandMeasure]; infer_instance
  · dsimp [badExampleRandMeasure]; infer_instance
  · refine ⟨?_⟩
    change ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac 0 +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac M : MeasureTheory.Measure ℝ) Set.univ = 1
    rw [add_apply, smul_apply, smul_apply,
      MeasureTheory.measure_univ, MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    simpa using ENNReal.inv_two_add_inv_two

lemma badExampleDetMeasure_ae_nonneg {m : ℝ} (hm : 0 ≤ m) (i : Fin 3) :
    ∀ᵐ x ∂(badExampleDetMeasure m i), 0 ≤ x := by
  fin_cases i <;> simp [badExampleDetMeasure, hm]

lemma badExampleRandMeasure_ae_nonneg {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) (i : Fin 3) :
    ∀ᵐ x ∂(badExampleRandMeasure m M i), 0 ≤ x := by
  fin_cases i
  · simp [badExampleRandMeasure, hm]
  · simp [badExampleRandMeasure, hm]
  · rw [MeasureTheory.ae_iff]
    simp [badExampleRandMeasure, hM]

/-! ### Product measure expansion and Dirac expectation helpers -/

private lemma mem_univ_pi_fin3 {α : Type*} (a b c : α) (s : Fin 3 → Set α) :
    (![a, b, c] : Fin 3 → α) ∈ Set.univ.pi s ↔ a ∈ s 0 ∧ b ∈ s 1 ∧ c ∈ s 2 := by
  simp only [Set.mem_univ_pi]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption

private lemma indicator_one_mem_univ_pi_fin3 {α : Type*} (a b c : α) (s : Fin 3 → Set α) :
    (Set.univ.pi s).indicator (1 : (Fin 3 → α) → ℝ≥0∞) ![a, b, c] =
      (s 0).indicator 1 a * (s 1).indicator 1 b * (s 2).indicator 1 c := by
  by_cases h : (![a, b, c] : Fin 3 → α) ∈ Set.univ.pi s
  · obtain ⟨ha, hb, hc⟩ := (mem_univ_pi_fin3 a b c s).mp h
    simp [Set.indicator_of_mem, h, ha, hb, hc]
  · rw [Set.indicator_of_notMem h, mem_univ_pi_fin3] at *
    by_cases ha : a ∈ s 0
    · by_cases hb : b ∈ s 1
      · have hc : c ∉ s 2 := fun hc ↦ h ⟨ha, hb, hc⟩
        simp [Set.indicator_of_notMem hc]
      · simp [Set.indicator_of_notMem hb]
    · simp [Set.indicator_of_notMem ha]

private lemma pi_badExampleDetMeasure (m : ℝ) :
    MeasureTheory.Measure.pi (badExampleDetMeasure m) =
      MeasureTheory.Measure.dirac (![m, m, 0] : Fin 3 → ℝ) := by
  refine MeasureTheory.Measure.pi_eq fun s _ ↦ ?_
  have h0 : badExampleDetMeasure m 0 = MeasureTheory.Measure.dirac m := rfl
  have h1 : badExampleDetMeasure m 1 = MeasureTheory.Measure.dirac m := rfl
  have h2 : badExampleDetMeasure m 2 = MeasureTheory.Measure.dirac 0 := rfl
  rw [Fin.prod_univ_three, h0, h1, h2, MeasureTheory.Measure.dirac_apply,
    MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply,
    MeasureTheory.Measure.dirac_apply, indicator_one_mem_univ_pi_fin3]

private lemma pi_badExampleRandMeasure (m M : ℝ) :
    MeasureTheory.Measure.pi (badExampleRandMeasure m M) =
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (![m, m, 0] : Fin 3 → ℝ) +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (![m, m, M] : Fin 3 → ℝ) := by
  refine MeasureTheory.Measure.pi_eq fun s _ ↦ ?_
  have h0 : badExampleRandMeasure m M 0 = MeasureTheory.Measure.dirac m := rfl
  have h1 : badExampleRandMeasure m M 1 = MeasureTheory.Measure.dirac m := rfl
  have h2 : badExampleRandMeasure m M 2 =
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac M := rfl
  rw [Fin.prod_univ_three, h0, h1, h2, add_apply, smul_apply, smul_apply,
    add_apply, smul_apply, smul_apply,
    MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply,
    MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply,
    MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply,
    indicator_one_mem_univ_pi_fin3, indicator_one_mem_univ_pi_fin3]
  ring

private lemma integrable_half_dirac_add {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) (f : α → ℝ) :
    MeasureTheory.Integrable f
      ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac a +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac b) := by
  have hc : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  exact ((MeasureTheory.integrable_dirac (eNorm_lt_top)).smul_measure hc).add_measure
    ((MeasureTheory.integrable_dirac (eNorm_lt_top)).smul_measure hc)

private lemma integral_half_dirac_add {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) (f : α → ℝ) :
    ∫ z, f z ∂((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac a +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac b) =
      (1 / 2 : ℝ) * (f a + f b) := by
  have hc : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [MeasureTheory.integral_add_measure
      ((MeasureTheory.integrable_dirac (eNorm_lt_top)).smul_measure hc)
      ((MeasureTheory.integrable_dirac (eNorm_lt_top)).smul_measure hc),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num [ENNReal.toReal_div]
  ring

private lemma integral_prod_half_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) (f : α × α → ℝ) :
    let P := (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac a +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac b
    ∫ sr, f sr ∂(P.prod P) =
      (1 / 4 : ℝ) * (f (a, a) + f (a, b) + f (b, a) + f (b, b)) := by
  intro P
  have hP : P.prod P =
      (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (a, a) +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (a, b)) +
      (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (b, a) +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (b, b)) := by
    dsimp only [P]
    rw [MeasureTheory.Measure.add_prod, MeasureTheory.Measure.prod_add,
      MeasureTheory.Measure.prod_add]
    simp only [MeasureTheory.Measure.prod_smul_left, MeasureTheory.Measure.prod_smul_right,
      MeasureTheory.Measure.dirac_prod_dirac, smul_add]
  have hc : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [hP, MeasureTheory.integral_add_measure
      ((integrable_half_dirac_add (a, a) (a, b) f).smul_measure hc)
      ((integrable_half_dirac_add (b, a) (b, b) f).smul_measure hc),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    integral_half_dirac_add, integral_half_dirac_add]
  norm_num [ENNReal.toReal_div]
  ring

/-! ### Deterministic value evaluations on the 3-item configurations -/

private lemma sum_fin3_eq (r : Fin 3 → ℝ) :
    ∑ i : Fin 3, r i = r 0 + r 1 + r 2 :=
  Fin.sum_univ_three r

private lemma sum_subset_fin3_le_two_m {S : Finset (Fin 3)} {m : ℝ} (hm : 0 ≤ m) :
    ∑ i ∈ S, (![m, m, 0] : Fin 3 → ℝ) i ≤ 2 * m := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      i ∉ S → 0 ≤ (![m, m, 0] : Fin 3 → ℝ) i := by
    intro i _ _
    fin_cases i <;> simp [hm]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) hnonneg
  rw [sum_fin3_eq] at hle
  simp at hle
  linarith

private lemma sum_subset_fin3_le_m_add_M {S : Finset (Fin 3)} {m M : ℝ} (hm : 0 ≤ m)
    (hmM : m ≤ M) (hcard : S.card ≤ 2) :
    ∑ i ∈ S, (![m, m, M] : Fin 3 → ℝ) i ≤ m + M := by
  let r : Fin 3 → ℝ := ![m, m, M]
  have hr_le : ∀ i : Fin 3, i ≠ 2 → r i ≤ m := by
    intro i hi
    fin_cases i
    · simp [r]
    · simp [r]
    · exact absurd rfl hi
  by_cases h2 : (2 : Fin 3) ∈ S
  · have herase : (S.erase 2).card ≤ 1 := by
      have hc := Finset.card_erase_of_mem h2
      omega
    have hsum_erase : ∑ i ∈ S.erase 2, r i ≤ m := by
      calc
        ∑ i ∈ S.erase 2, r i ≤ ∑ _i ∈ S.erase 2, m :=
          Finset.sum_le_sum fun i hi ↦ hr_le i (Finset.ne_of_mem_erase hi)
        _ = ((S.erase 2).card : ℝ) * m := by simp
        _ ≤ 1 * m := mul_le_mul_of_nonneg_right (by exact_mod_cast herase) hm
        _ = m := one_mul m
    rw [← Finset.add_sum_erase S r h2]
    have hr2 : r 2 = M := by simp [r]
    linarith
  · have hsub : S ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro i hi
      fin_cases i
      · simp
      · simp
      · exact absurd hi h2
    have hr_nonneg : ∀ i ∈ ({0, 1} : Finset (Fin 3)), i ∉ S → 0 ≤ r i := by
      intro i hi _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [r, hm]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hr_nonneg
    have hpair : ∑ i ∈ ({0, 1} : Finset (Fin 3)), r i = m + m := by
      rw [Finset.sum_pair (by decide)]
      simp [r]
    linarith

private lemma prophet_sum_mm0 {m : ℝ} (hm : 0 ≤ m) :
    ∑ i ∈ prophetSelect 2 (![m, m, 0] : Fin 3 → ℝ), (![m, m, 0] : Fin 3 → ℝ) i = 2 * m := by
  refine le_antisymm (sum_subset_fin3_le_two_m hm) ?_
  have hind : (Matroid.unif 2 3).Indep (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [Matroid.unif_indep_iff, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_pair (by decide)]
  have hr_nonneg : ∀ i : Fin 3, 0 ≤ (![m, m, 0] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hm]
  have hge := sum_le_sum_prophetSelect_real hr_nonneg hind
  have hpair : ∑ i ∈ ({0, 1} : Finset (Fin 3)), (![m, m, 0] : Fin 3 → ℝ) i = 2 * m := by
    rw [Finset.sum_pair (by decide)]
    simp [two_mul]
  linarith

private lemma prophet_sum_mmM {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) :
    ∑ i ∈ prophetSelect 2 (![m, m, M] : Fin 3 → ℝ), (![m, m, M] : Fin 3 → ℝ) i = m + M := by
  refine le_antisymm
    (sum_subset_fin3_le_m_add_M hm hmM (by simp [prophetSelect_card])) ?_
  have hind : (Matroid.unif 2 3).Indep (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [Matroid.unif_indep_iff, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_pair (by decide)]
  have hr_nonneg : ∀ i : Fin 3, 0 ≤ (![m, m, M] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hm, le_trans hm hmM]
  have hge := sum_le_sum_prophetSelect_real hr_nonneg hind
  have hpair : ∑ i ∈ ({0, 2} : Finset (Fin 3)), (![m, m, M] : Fin 3 → ℝ) i = m + M := by
    rw [Finset.sum_pair (by decide)]
    simp
  linarith

/-! ### Prefix acceptance count and the two lower-bound cases -/

/-- Number of items accepted among the first two items (`t = 0, 1`) by a causal deterministic
mechanism `decide` when the sample tuple is `(m, m, 0)` and the first two realizations are
`(m, m)`. -/
def badExamplePrefixCount
    (decide : (t : Fin 3) → (Fin 3 → ℝ) → (Fin (t.1 + 1) → ℝ) → Bool) (m : ℝ) : ℕ :=
  let s₀ : Fin 3 → ℝ := ![m, m, 0]
  let r₀ : Fin 3 → ℝ := ![m, m, 0]
  (if decide 0 s₀ (fun j ↦ r₀ ⟨j.1, by omega⟩) then 1 else 0) +
    (if decide 1 s₀ (fun j ↦ r₀ ⟨j.1, by omega⟩) then 1 else 0)

lemma badExamplePrefixCount_le_two
    (decide : (t : Fin 3) → (Fin 3 → ℝ) → (Fin (t.1 + 1) → ℝ) → Bool) (m : ℝ) :
    badExamplePrefixCount decide m ≤ 2 := by
  dsimp only [badExamplePrefixCount]
  split_ifs <;> omega

/-- Case 1 of Section 1.2 (`β ≤ 1`): on `badExampleDetMeasure m`, the prophet's expected gain is
`2 * m` whereas the gambler's expected gain is `β * m ≤ m`. -/
theorem badExample_case_le_one
    (decide : (t : Fin 3) → (Fin 3 → ℝ) → (Fin (t.1 + 1) → ℝ) → Bool)
    {m : ℝ} (hm : 0 ≤ m) (hβ : badExamplePrefixCount decide m ≤ 1) :
    let P := (MeasureTheory.Measure.pi (badExampleDetMeasure m)).prod
      (MeasureTheory.Measure.pi (badExampleDetMeasure m))
    (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i ∂P) = 2 * m ∧
      (∫ sr, ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i ∂P) =
        (badExamplePrefixCount decide m : ℝ) * m ∧
      (∫ sr, ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i ∂P) ≤ m := by
  intro P
  let s₀ : Fin 3 → ℝ := ![m, m, 0]
  have hP : P = MeasureTheory.Measure.dirac (s₀, s₀) := by
    dsimp only [P]
    rw [pi_badExampleDetMeasure, MeasureTheory.Measure.dirac_prod_dirac]
  have hp : (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i ∂P) = 2 * m := by
    rw [hP, MeasureTheory.integral_dirac]
    exact prophet_sum_mm0 hm
  have hg_eval :
      (∑ i ∈ onlineAcceptedSet decide s₀ s₀, s₀ i) =
        (badExamplePrefixCount decide m : ℝ) * m := by
    rw [onlineAcceptedSet_def, Finset.sum_filter, Fin.sum_univ_three]
    have hs0 : s₀ 0 = m := by simp [s₀]
    have hs1 : s₀ 1 = m := by simp [s₀]
    have hs2 : s₀ 2 = 0 := by simp [s₀]
    simp only [hs0, hs1, hs2, ite_self, add_zero]
    dsimp only [badExamplePrefixCount]
    split_ifs <;> ring
  have hg : (∫ sr, ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i ∂P) =
      (badExamplePrefixCount decide m : ℝ) * m := by
    rw [hP, MeasureTheory.integral_dirac]
    exact hg_eval
  have hg_le : (badExamplePrefixCount decide m : ℝ) * m ≤ m := by
    calc
      (badExamplePrefixCount decide m : ℝ) * m ≤ 1 * m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hβ) hm
      _ = m := one_mul m
  exact ⟨hp, hg, hg ▸ hg_le⟩

/-- Case 2 of Section 1.2 (`β = 2`): on `badExampleRandMeasure m M`, the prophet's expected gain
is `(1 / 2) * M + (3 / 2) * m` (at least `(1 / 2) * M`) whereas the gambler's expected gain is at
most `(1 / 4) * M + (7 / 4) * m`. -/
theorem badExample_case_eq_two
    (decide : (t : Fin 3) → (Fin 3 → ℝ) → (Fin (t.1 + 1) → ℝ) → Bool)
    (h_indep : ∀ s r : Fin 3 → ℝ,
      (Matroid.unif 2 3).Indep (onlineAcceptedSet decide s r : Set (Fin 3)))
    {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) (hβ : badExamplePrefixCount decide m = 2) :
    let P := (MeasureTheory.Measure.pi (badExampleRandMeasure m M)).prod
      (MeasureTheory.Measure.pi (badExampleRandMeasure m M))
    (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i ∂P) = (1 / 2 : ℝ) * M + (3 / 2 : ℝ) * m ∧
      (1 / 2 : ℝ) * M ≤ (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i ∂P) ∧
      (∫ sr, ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i ∂P) ≤
        (1 / 4 : ℝ) * M + (7 / 4 : ℝ) * m := by
  intro P
  let a : Fin 3 → ℝ := ![m, m, 0]
  let b : Fin 3 → ℝ := ![m, m, M]
  have hpi : MeasureTheory.Measure.pi (badExampleRandMeasure m M) =
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac a +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac b :=
    pi_badExampleRandMeasure m M
  have hp : (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i ∂P) =
      (1 / 2 : ℝ) * M + (3 / 2 : ℝ) * m := by
    dsimp only [P]
    rw [hpi, integral_prod_half_dirac a b (fun sr ↦ ∑ i ∈ prophetSelect 2 sr.2, sr.2 i)]
    dsimp only
    rw [prophet_sum_mm0 hm, prophet_sum_mmM hm hmM]
    ring
  have hd0 : decide 0 a (fun j : Fin ((0 : Fin 3).1 + 1) ↦ a ⟨j.1, by omega⟩) = true := by
    dsimp only [badExamplePrefixCount] at hβ
    split_ifs at hβ <;> first | assumption | omega
  have hd1 : decide 1 a (fun j : Fin ((1 : Fin 3).1 + 1) ↦ a ⟨j.1, by omega⟩) = true := by
    dsimp only [badExamplePrefixCount] at hβ
    split_ifs at hβ <;> first | assumption | omega
  have hab_eq : ∑ i ∈ onlineAcceptedSet decide a b, b i = 2 * m := by
    have h0 : (0 : Fin 3) ∈ onlineAcceptedSet decide a b := by
      rw [mem_onlineAcceptedSet_iff]
      have hpref : (fun j : Fin ((0 : Fin 3).1 + 1) ↦ b ⟨j.1, by omega⟩) =
          (fun j : Fin ((0 : Fin 3).1 + 1) ↦ a ⟨j.1, by omega⟩) := by
        funext j; fin_cases j; rfl
      rw [hpref]
      exact hd0
    have h1 : (1 : Fin 3) ∈ onlineAcceptedSet decide a b := by
      rw [mem_onlineAcceptedSet_iff]
      have hpref : (fun j : Fin ((1 : Fin 3).1 + 1) ↦ b ⟨j.1, by omega⟩) =
          (fun j : Fin ((1 : Fin 3).1 + 1) ↦ a ⟨j.1, by omega⟩) := by
        funext j; fin_cases j <;> rfl
      rw [hpref]
      exact hd1
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ onlineAcceptedSet decide a b := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact h1
    have hcard : (onlineAcceptedSet decide a b).card ≤ 2 := by
      have hi := h_indep a b
      rw [Matroid.unif_indep_iff, Set.encard_coe_eq_coe_finsetCard] at hi
      exact Nat.cast_le.mp hi
    have heq : onlineAcceptedSet decide a b = {0, 1} := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [Finset.card_pair (by decide)]
      exact hcard
    rw [heq, Finset.sum_pair (by decide)]
    simp [b, two_mul]
  have hcard_le : ∀ s r : Fin 3 → ℝ, (onlineAcceptedSet decide s r).card ≤ 2 := by
    intro s r
    have hi := h_indep s r
    rw [Matroid.unif_indep_iff, Set.encard_coe_eq_coe_finsetCard] at hi
    exact Nat.cast_le.mp hi
  have hg_le : (∫ sr, ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i ∂P) ≤
      (1 / 4 : ℝ) * M + (7 / 4 : ℝ) * m := by
    dsimp only [P]
    rw [hpi, integral_prod_half_dirac a b
      (fun sr ↦ ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i)]
    dsimp only
    have haa : ∑ i ∈ onlineAcceptedSet decide a a, a i ≤ 2 * m :=
      sum_subset_fin3_le_two_m hm
    have hba : ∑ i ∈ onlineAcceptedSet decide b a, a i ≤ 2 * m :=
      sum_subset_fin3_le_two_m hm
    have hbb : ∑ i ∈ onlineAcceptedSet decide b b, b i ≤ m + M :=
      sum_subset_fin3_le_m_add_M hm hmM (hcard_le b b)
    rw [hab_eq]
    linarith
  exact ⟨hp, by linarith, hg_le⟩

/-! ### Main impossibility theorem (Section 1.2) -/

/-- No causal deterministic mechanism for uniform matroids of rank `2` achieves a competitive ratio
`α < 2` across all independent nonnegative 3-item product distributions. -/
theorem no_deterministic_sspi_better_than_two
    (decide : (t : Fin 3) → (Fin 3 → ℝ) → (Fin (t.1 + 1) → ℝ) → Bool)
    (h_indep : ∀ s r : Fin 3 → ℝ,
      (Matroid.unif 2 3).Indep (onlineAcceptedSet decide s r : Set (Fin 3)))
    {α : ℝ} (hα : α < 2) :
    ∃ (μ : Fin 3 → MeasureTheory.Measure ℝ),
      (∀ i, MeasureTheory.IsProbabilityMeasure (μ i)) ∧
      (∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x) ∧
      α * (∫ sr, ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i
          ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) <
        (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i
          ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) := by
  by_cases hα_nonpos : α ≤ 0
  · refine ⟨badExampleDetMeasure 1,
      fun i ↦ instIsProbabilityMeasureBadExampleDet 1 i,
      fun i ↦ badExampleDetMeasure_ae_nonneg zero_le_one i, ?_⟩
    let s₀ : Fin 3 → ℝ := ![1, 1, 0]
    have hP : (MeasureTheory.Measure.pi (badExampleDetMeasure 1)).prod
        (MeasureTheory.Measure.pi (badExampleDetMeasure 1)) =
        MeasureTheory.Measure.dirac (s₀, s₀) := by
      rw [pi_badExampleDetMeasure, MeasureTheory.Measure.dirac_prod_dirac]
    rw [hP, MeasureTheory.integral_dirac, MeasureTheory.integral_dirac, prophet_sum_mm0 zero_le_one]
    have hg_nonneg : 0 ≤ ∑ i ∈ onlineAcceptedSet decide s₀ s₀, s₀ i := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      fin_cases i <;> simp [s₀]
    have hmul : α * (∑ i ∈ onlineAcceptedSet decide s₀ s₀, s₀ i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hα_nonpos hg_nonneg
    linarith
  · push Not at hα_nonpos
    have hβ_bound := badExamplePrefixCount_le_two decide 1
    by_cases hβ1 : badExamplePrefixCount decide 1 ≤ 1
    · refine ⟨badExampleDetMeasure 1,
        fun i ↦ instIsProbabilityMeasureBadExampleDet 1 i,
        fun i ↦ badExampleDetMeasure_ae_nonneg zero_le_one i, ?_⟩
      obtain ⟨hp, _, hg_le⟩ := badExample_case_le_one decide zero_le_one hβ1
      have hmul : α * (∫ sr, ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i
          ∂((MeasureTheory.Measure.pi (badExampleDetMeasure 1)).prod
            (MeasureTheory.Measure.pi (badExampleDetMeasure 1)))) ≤ α * 1 :=
        mul_le_mul_of_nonneg_left hg_le hα_nonpos.le
      linarith
    · have hβ2 : badExamplePrefixCount decide 1 = 2 := by omega
      let M : ℝ := max 1 ((7 * α + 8) / (2 - α))
      have hM1 : 1 ≤ M := le_max_left 1 _
      have hM_ge : (7 * α + 8) / (2 - α) ≤ M := le_max_right 1 _
      have h2α : 0 < 2 - α := sub_pos.mpr hα
      have hM_mul : 7 * α + 8 ≤ M * (2 - α) := (div_le_iff₀ h2α).mp hM_ge
      refine ⟨badExampleRandMeasure 1 M,
        fun i ↦ instIsProbabilityMeasureBadExampleRand 1 M i,
        fun i ↦ badExampleRandMeasure_ae_nonneg zero_le_one (le_trans zero_le_one hM1) i, ?_⟩
      obtain ⟨hp, _, hg_le⟩ := badExample_case_eq_two decide h_indep zero_le_one hM1 hβ2
      have hmul : α * (∫ sr, ∑ i ∈ onlineAcceptedSet decide sr.1 sr.2, sr.2 i
          ∂((MeasureTheory.Measure.pi (badExampleRandMeasure 1 M)).prod
            (MeasureTheory.Measure.pi (badExampleRandMeasure 1 M)))) ≤
          α * ((1 / 4 : ℝ) * M + (7 / 4 : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left hg_le hα_nonpos.le
      linarith

end Papers.arxiv_2306_17716
