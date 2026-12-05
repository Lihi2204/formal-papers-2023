module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar and Aaditya Ramdas, "Reducing sequential change detection to sequential
estimation", arXiv:2309.09111 (v2), https://arxiv.org/abs/2309.09111. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.CoinBetting.KrichevskyTrofimov
public import PaperLib.Statistics.Sequential.EDetector
public import Papers.arxiv_2309_09111.Defs

import PaperLib.Statistics.CoinBetting.Potential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Krichevsky–Trofimov Betting Confidence Sequences for Bounded-Mean Change Detection

This module constructs the explicit Krichevsky–Trofimov (KT) `Beta(1/2, 1/2)` mixture betting
confidence sequence family `ktBettingCS` for `[0, 1]`-valued observations
(`\label{proof:bounded-mean}`), establishes conditional confidence-sequence validity and average run
length (ARL) control for the resulting repeated-FCS stopping times, and derives the logarithmic
regret and deterministic width bounds used in the non-partitioned and partitioned bounded-mean
change detection analysis.

## Main declarations

- `Papers.arxiv_2309_09111.ktBettingWealth`, `Papers.arxiv_2309_09111.ktBettingCS`,
  `Papers.arxiv_2309_09111.ktBettingWealth_congr`, `Papers.arxiv_2309_09111.ktBettingCS_congr`,
  `Papers.arxiv_2309_09111.ktBettingWealth_one_sub`, `Papers.arxiv_2309_09111.ktBettingCS_one_sub`,
  `Papers.arxiv_2309_09111.measurableSet_mem_ktBettingCS`.
- `Papers.arxiv_2309_09111.isConditionalConfidenceSequence_ktBettingCS`,
  `Papers.arxiv_2309_09111.measureReal_ktBettingCS_notMem_le`,
  `Papers.arxiv_2309_09111.measureReal_forall_ktBettingCS_mem_ge`,
  `Papers.arxiv_2309_09111.ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime`,
  `Papers.arxiv_2309_09111.ofReal_one_div_le_lintegral_ktBetting_nonPartitionedFCSStoppingTime`.
- `Papers.arxiv_2309_09111.ktBettingWealth_regret_bound`,
  `Papers.arxiv_2309_09111.ktBettingWealth_regret_bound_real`,
  `Papers.arxiv_2309_09111.abs_sub_avg_le_of_mem_ktBettingCS`,
  `Papers.arxiv_2309_09111.diam_le_of_mem_ktBettingCS`,
  `Papers.arxiv_2309_09111.ktBettingCS_subset_ball_half_delta`.
- `Papers.arxiv_2309_09111.exists_betting_log_quadratic_counterexample`,
  `Papers.arxiv_2309_09111.forall_predictable_bet_regret_at_one_gt_two_log_one`,
  `Papers.arxiv_2309_09111.exists_ktBettingWealth_regret_at_one_gt_two_log_one`.

## Source correspondence

From `main.tex` (`arXiv:2309.09111v2`):

- `\label{proof:bounded-mean}` (Background on betting CS and Proof of `\label{eq:bounded-mean-1}`):
  `ktBettingWealth`, `ktBettingCS`, `isConditionalConfidenceSequence_ktBettingCS`,
  `ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime`,
  `ktBettingWealth_regret_bound`, `abs_sub_avg_le_of_mem_ktBettingCS`,
  `ktBettingCS_subset_ball_half_delta`,
  `exists_betting_log_quadratic_counterexample`,
  `forall_predictable_bet_regret_at_one_gt_two_log_one`,
  `exists_ktBettingWealth_regret_at_one_gt_two_log_one`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2309_09111

/-! ### Section 1: Concrete KT betting wealth and confidence sequence on `[0, 1]` -/

section KTBettingCSDefs

/-- Cumulative Krichevsky–Trofimov betting wealth initialized at time `m` and evaluated at time
`n` for candidate mean `s ∈ ℝ`, using coin outcomes `X (m + t) ω - s ∈ [-s, 1 - s]` for
`0 ≤ t < n - m`, and equal to `1` for `n ≤ m`. -/
noncomputable def ktBettingWealth {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℕ) (s : ℝ) (n : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  if m < n then ktWealth s (1 - s) (fun t ↦ X (m + t) ω - s) (n - m) else 1

/-- Definitional formula for `ktBettingWealth`. -/
lemma ktBettingWealth_def {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℕ) (s : ℝ) (n : ℕ) (ω : Ω) :
    ktBettingWealth X m s n ω =
      if m < n then ktWealth s (1 - s) (fun t ↦ X (m + t) ω - s) (n - m) else 1 :=
  rfl

/-- Before start index `m` becomes active (`n ≤ m`), `ktBettingWealth` equals `1`. -/
@[simp, grind =]
lemma ktBettingWealth_of_le {Ω : Type*} (X : ℕ → Ω → ℝ) {m n : ℕ} (hnm : n ≤ m) (s : ℝ)
    (ω : Ω) : ktBettingWealth X m s n ω = 1 :=
  ite_eq_right (not_lt.mpr hnm)

/-- On active times `m < n`, `ktBettingWealth` unfolds to `ktWealth`. -/
lemma ktBettingWealth_of_lt {Ω : Type*} (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m < n) (s : ℝ)
    (ω : Ω) :
    ktBettingWealth X m s n ω = ktWealth s (1 - s) (fun t ↦ X (m + t) ω - s) (n - m) :=
  ite_eq_left hmn

/-- The Krichevsky–Trofimov level-`(1 - α)` betting confidence sequence initialized at start index
`m` and evaluated at time `n` for `[0, 1]`-valued observations `X`:
`{s ∈ [0, 1] | ktBettingWealth X m s n ω < ENNReal.ofReal (1 / α)}` when `m < n`, and `[0, 1]`
when `n ≤ m`. -/
noncomputable def ktBettingCS {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (m n : ℕ) (ω : Ω) :
    Set ℝ :=
  if m < n then
    {s ∈ Set.Icc (0 : ℝ) 1 | ktBettingWealth X m s n ω < ENNReal.ofReal (1 / α)}
  else Set.Icc (0 : ℝ) 1

/-- Definitional formula for `ktBettingCS`. -/
lemma ktBettingCS_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (m n : ℕ) (ω : Ω) :
    ktBettingCS X α m n ω =
      if m < n then
        {s ∈ Set.Icc (0 : ℝ) 1 | ktBettingWealth X m s n ω < ENNReal.ofReal (1 / α)}
      else Set.Icc (0 : ℝ) 1 :=
  rfl

/-- When `n ≤ m`, `ktBettingCS` equals `Set.Icc 0 1`. -/
@[simp, grind =]
lemma ktBettingCS_of_le {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) {m n : ℕ} (hnm : n ≤ m) (ω : Ω) :
    ktBettingCS X α m n ω = Set.Icc (0 : ℝ) 1 :=
  ite_eq_right (not_lt.mpr hnm)

/-- Membership characterization of `ktBettingCS` on active times `m < n`. -/
lemma mem_ktBettingCS_iff_of_lt {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ} {m n : ℕ}
    (hmn : m < n) {ω : Ω} {s : ℝ} :
    s ∈ ktBettingCS X α m n ω ↔
      s ∈ Set.Icc (0 : ℝ) 1 ∧ ktBettingWealth X m s n ω < ENNReal.ofReal (1 / α) := by
  rw [ktBettingCS_def, ite_eq_left hmn]; rfl

/-- `ktBettingCS` is always a subset of `Set.Icc (0 : ℝ) 1`. -/
lemma ktBettingCS_subset_Icc {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (m n : ℕ) (ω : Ω) :
    ktBettingCS X α m n ω ⊆ Set.Icc (0 : ℝ) 1 := by
  by_cases hmn : m < n
  · intro s hs; exact ((mem_ktBettingCS_iff_of_lt hmn).mp hs).1
  · rw [ktBettingCS_of_le X α (not_lt.mp hmn)]

end KTBettingCSDefs

/-! ### Private congruence and reflection lemmas for `ktBetFraction` and `ktWealth` -/

section KTLocalHelpers

private lemma ktBetFraction_congr {a b : ℝ} {c₁ c₂ : ℕ → ℝ} {t : ℕ}
    (hc : ∀ i < t, c₁ i = c₂ i) : ktBetFraction a b c₁ t = ktBetFraction a b c₂ t := by
  rw [ktBetFraction_def, ktBetFraction_def]
  by_cases ha : a = 0; · simp [ha]
  by_cases hb : b = 0; · simp [ha, hb]
  simp only [ha, hb, ↓reduceIte, ktMixtureProb_def, ktNumerator_eq_sum_ktWeight,
    ktDenominator_eq_sum_ktWeight]
  have hsum_congr (d : ℕ) :
      ∑ s ∈ (Finset.range t).powerset,
        ((∏ i ∈ s, (1 + c₁ i / a)) * (∏ i ∈ Finset.range t \ s, (1 - c₁ i / b))) *
          ktWeight (s.card + d) (t - s.card) =
      ∑ s ∈ (Finset.range t).powerset,
        ((∏ i ∈ s, (1 + c₂ i / a)) * (∏ i ∈ Finset.range t \ s, (1 - c₂ i / b))) *
          ktWeight (s.card + d) (t - s.card) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsub : s ⊆ Finset.range t := Finset.mem_powerset.mp hs
    have h1 : ∏ i ∈ s, (1 + c₁ i / a) = ∏ i ∈ s, (1 + c₂ i / a) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hc i (Finset.mem_range.mp (hsub hi))]
    have h2 : ∏ i ∈ Finset.range t \ s, (1 - c₁ i / b) =
        ∏ i ∈ Finset.range t \ s, (1 - c₂ i / b) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [hc i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)]
    rw [h1, h2]
  simpa only [add_zero] using congrArg₂ (fun u v ↦
      ((-1 / b + (1 / a + 1 / b) * ((Real.pi * u) / (Real.pi * v)) : ℝ) : EReal))
    (hsum_congr 1) (hsum_congr 0)

private lemma ktWealth_congr {a b : ℝ} {c₁ c₂ : ℕ → ℝ} {T : ℕ}
    (hc : ∀ t < T, c₁ t = c₂ t) : ktWealth a b c₁ T = ktWealth a b c₂ T := by
  rw [ktWealth_def, ktWealth_def]
  exact coinWealth_congr (fun t ht ↦ ktBetFraction_congr fun i hi ↦ hc i (hi.trans ht)) hc

private lemma ktDenominator_one_sub (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    ktDenominator b a (-c) t = ktDenominator a b c t := by
  rw [ktDenominator_eq_sum_ktWeight, ktDenominator_eq_sum_ktWeight]
  congr 1
  refine Finset.sum_bij (fun s _ ↦ Finset.range t \ s) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1 := congrArg (fun u ↦ Finset.range t \ u) heq
    rwa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs₁),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs₂)] at h1
  · intro u hu
    refine ⟨Finset.range t \ u, Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hu)
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hcard : (Finset.range t \ s).card = t - s.card := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    have hdiff : Finset.range t \ (Finset.range t \ s) = s :=
      Finset.sdiff_sdiff_eq_self hsub
    have hsub_card : t - (t - s.card) = s.card :=
      Nat.sub_sub_self (by simpa using Finset.card_le_card hsub)
    rw [hcard, hsub_card, hdiff, ktWeight_comm (t - s.card) s.card]
    have hp1 : ∏ i ∈ s, (1 + (-c) i / b) = ∏ i ∈ s, (1 - c i / b) :=
      Finset.prod_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
    have hp2 : ∏ i ∈ Finset.range t \ s, (1 - (-c) i / a) =
        ∏ i ∈ Finset.range t \ s, (1 + c i / a) :=
      Finset.prod_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
    rw [hp1, hp2]; ring

private lemma ktWealth_one_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {c : ℕ → ℝ} {T : ℕ}
    (hc : ∀ t < T, c t ∈ Set.Icc (-a) b) :
    ktWealth b a (-c) T = ktWealth a b c T := by
  by_cases ha0 : a = 0
  · subst ha0
    have hnn : ∀ t < T, 0 ≤ c t := fun t ht ↦ by linarith [(hc t ht).1]
    by_cases hall : ∀ t < T, c t = 0
    · rw [ktWealth_def, ktWealth_def, coinWealth_eq_one_of_zero fun t ht ↦ by simp [hall t ht],
        coinWealth_eq_one_of_zero hall]
    · push Not at hall
      obtain ⟨t₀, ht₀, hne⟩ := hall
      have hlt0 : 0 < c t₀ := lt_of_le_of_ne (hnn t₀ ht₀) (Ne.symm hne)
      have hpos : ∃ t < T, 0 < c t := ⟨t₀, ht₀, hlt0⟩
      have hneg : ∃ t < T, (-c) t < 0 := ⟨t₀, ht₀, by simpa using hlt0⟩
      have hnp : ∀ t < T, (-c) t ≤ 0 := fun t ht ↦ by simpa using hnn t ht
      by_cases hb0 : b = 0
      · subst hb0
        exact absurd (le_antisymm (hc t₀ ht₀).2 (by linarith [(hc t₀ ht₀).1])) hne
      · rw [ktWealth_def, ktWealth_def,
          coinWealth_congr (fun t _ ↦ ktBetFraction_zero_right hb0 _ t) fun _ _ ↦ rfl,
          coinWealth_congr (fun t _ ↦ ktBetFraction_zero_left _ _ t) fun _ _ ↦ rfl,
          coinWealth_const_bot_eq_top hnp hneg, coinWealth_const_top_eq_top hnn hpos]
  by_cases hb0 : b = 0
  · subst hb0
    have hnp : ∀ t < T, c t ≤ 0 := fun t ht ↦ (hc t ht).2
    by_cases hall : ∀ t < T, c t = 0
    · rw [ktWealth_def, ktWealth_def, coinWealth_eq_one_of_zero fun t ht ↦ by simp [hall t ht],
        coinWealth_eq_one_of_zero hall]
    · push Not at hall
      obtain ⟨t₀, ht₀, hne⟩ := hall
      have hlt0 : c t₀ < 0 := lt_of_le_of_ne (hnp t₀ ht₀) hne
      have hneg : ∃ t < T, c t < 0 := ⟨t₀, ht₀, hlt0⟩
      have hpos : ∃ t < T, 0 < (-c) t := ⟨t₀, ht₀, by simpa using hlt0⟩
      have hnn : ∀ t < T, 0 ≤ (-c) t := fun t ht ↦ by simpa using hnp t ht
      rw [ktWealth_def, ktWealth_def,
        coinWealth_congr (fun t _ ↦ ktBetFraction_zero_left _ _ t) fun _ _ ↦ rfl,
        coinWealth_congr (fun t _ ↦ ktBetFraction_zero_right ha0 _ t) fun _ _ ↦ rfl,
        coinWealth_const_top_eq_top hnn hpos, coinWealth_const_bot_eq_top hnp hneg]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hc' : ∀ t < T, (-c) t ∈ Set.Icc (-b) a := fun t ht ↦ by
    have ht_mem := hc t ht
    simp only [Pi.neg_apply]
    exact ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
  rw [ktWealth_eq_ofReal_ktDenominator_div_pi hb' ha' hc',
    ktWealth_eq_ofReal_ktDenominator_div_pi ha' hb' hc, ktDenominator_one_sub]

end KTLocalHelpers

section ReflectionAndMeasurability

/-- Sample-path congruence for `ktBettingWealth`: agreement of `X` and `Y` on indices
`[m, n)` implies `ktBettingWealth X m s n ω₁ = ktBettingWealth Y m s n ω₂`. -/
theorem ktBettingWealth_congr {Ω₁ Ω₂ : Type*} {X : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ}
    {m n : ℕ} {s : ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hXY : ∀ t < n - m, X (m + t) ω₁ = Y (m + t) ω₂) :
    ktBettingWealth X m s n ω₁ = ktBettingWealth Y m s n ω₂ := by
  by_cases hmn : m < n
  · rw [ktBettingWealth_of_lt X hmn, ktBettingWealth_of_lt Y hmn]
    exact ktWealth_congr fun t ht ↦ by rw [hXY t ht]
  · have hle : n ≤ m := not_lt.mp hmn
    rw [ktBettingWealth_of_le X hle, ktBettingWealth_of_le Y hle]

/-- Sample-path congruence for `ktBettingCS`: agreement of `X` and `Y` on indices
`[m, n)` implies `ktBettingCS X α m n ω₁ = ktBettingCS Y α m n ω₂`. -/
theorem ktBettingCS_congr {Ω₁ Ω₂ : Type*} {X : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ}
    {α : ℝ} {m n : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hXY : ∀ t < n - m, X (m + t) ω₁ = Y (m + t) ω₂) :
    ktBettingCS X α m n ω₁ = ktBettingCS Y α m n ω₂ := by
  by_cases hmn : m < n
  · ext s
    rw [mem_ktBettingCS_iff_of_lt hmn, mem_ktBettingCS_iff_of_lt hmn,
      ktBettingWealth_congr hXY]
  · have hle : n ≤ m := not_lt.mp hmn
    rw [ktBettingCS_of_le X α hle, ktBettingCS_of_le Y α hle]

/-- **Reflection symmetry of `ktBettingWealth`** under `X ↦ 1 - X` and `s ↦ 1 - s`, whenever
all observations `X (m + t) ω` (`t < n - m`) lie in `[0, 1]` and `s ∈ [0, 1]`. -/
theorem ktBettingWealth_one_sub {Ω : Type*} {X : ℕ → Ω → ℝ} {m n : ℕ} {s : ℝ} {ω : Ω}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hX : ∀ t < n - m, X (m + t) ω ∈ Set.Icc (0 : ℝ) 1) :
    ktBettingWealth (fun t ω' ↦ 1 - X t ω') m (1 - s) n ω = ktBettingWealth X m s n ω := by
  by_cases hmn : m < n
  · rw [ktBettingWealth_of_lt _ hmn, ktBettingWealth_of_lt _ hmn, sub_sub_cancel]
    have hcongr : (fun t ↦ 1 - X (m + t) ω - (1 - s)) = -(fun t ↦ X (m + t) ω - s) := by
      ext t; simp only [Pi.neg_apply]; ring
    rw [hcongr]
    exact ktWealth_one_sub hs.1 (sub_nonneg.mpr hs.2) fun t ht ↦
      ⟨by linarith [(hX t ht).1], by linarith [(hX t ht).2]⟩
  · have hle : n ≤ m := not_lt.mp hmn
    rw [ktBettingWealth_of_le _ hle, ktBettingWealth_of_le _ hle]

/-- **Reflection symmetry of `ktBettingCS`** under `X ↦ 1 - X` and `s ↦ 1 - s`, whenever all
observations `X (m + t) ω` (`t < n - m`) lie in `[0, 1]`. -/
theorem ktBettingCS_one_sub {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ} {m n : ℕ} {ω : Ω} {s : ℝ}
    (hX : ∀ t < n - m, X (m + t) ω ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) ∈ ktBettingCS (fun t ω' ↦ 1 - X t ω') α m n ω ↔ s ∈ ktBettingCS X α m n ω := by
  by_cases hmn : m < n
  · rw [mem_ktBettingCS_iff_of_lt hmn, mem_ktBettingCS_iff_of_lt hmn]
    have hIcc : (1 - s ∈ Set.Icc (0 : ℝ) 1) ↔ (s ∈ Set.Icc (0 : ℝ) 1) := by
      simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    constructor
    · rintro ⟨hs1, hlt⟩
      have hs : s ∈ Set.Icc (0 : ℝ) 1 := hIcc.mp hs1
      refine ⟨hs, ?_⟩
      rwa [ktBettingWealth_one_sub hs hX] at hlt
    · rintro ⟨hs, hlt⟩
      refine ⟨hIcc.mpr hs, ?_⟩
      rwa [ktBettingWealth_one_sub hs hX]
  · have hle : n ≤ m := not_lt.mp hmn
    rw [ktBettingCS_of_le _ _ hle, ktBettingCS_of_le _ _ hle]
    simp only [Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For `ℱ`-adapted observations `X` (`X k` is `ℱ (k + 1)`-strongly measurable), the shifted
Krichevsky–Trofimov betting fraction at step `t` starting from `m` is `ℱ (m + t)`-strongly
measurable. -/
theorem stronglyMeasurable_ktBetFraction_shifted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (m t : ℕ) (s : ℝ) :
    StronglyMeasurable[ℱ (m + t)]
      (fun ω ↦ (ktBetFraction s (1 - s) (fun i ↦ X (m + i) ω - s) t).toReal) := by
  let c : ℕ → Ω → ℝ := fun i ω ↦ if i < t then X (m + i) ω - s else 0
  have hc_meas (i : ℕ) : Measurable[ℱ (m + t)] (c i) := by
    by_cases hit : i < t
    · have hle : m + i + 1 ≤ m + t := by omega
      have hXi : Measurable[ℱ (m + t)] (X (m + i)) :=
        ((hX (m + i)).mono (ℱ.mono hle)).measurable
      simpa only [c, hit, ↓reduceIte] using hXi.sub_const s
    · simpa only [c, hit, ↓reduceIte] using (@measurable_const ℝ Ω _ (ℱ (m + t)) 0)
  have hmeas_frac :
      @Measurable Ω EReal (ℱ (m + t)) _
        (fun ω ↦ ktBetFraction s (1 - s) (fun i ↦ c i ω) t) :=
    @measurable_ktBetFraction Ω (ℱ (m + t)) (fun _ ↦ s) (fun _ ↦ 1 - s) c
      (@measurable_const ℝ Ω _ (ℱ (m + t)) s)
      (@measurable_const ℝ Ω _ (ℱ (m + t)) (1 - s)) hc_meas t
  have heq : (fun ω ↦ (ktBetFraction s (1 - s) (fun i ↦ X (m + i) ω - s) t).toReal) =
      fun ω ↦ (ktBetFraction s (1 - s) (fun i ↦ c i ω) t).toReal := by
    ext ω
    congr 1
    exact ktBetFraction_congr fun i hi ↦ by simp [c, hi]
  rw [heq]
  exact hmeas_frac.ereal_toReal.stronglyMeasurable

/-- For `ℱ`-adapted observations `X`, `ω ↦ ktBettingWealth X m s n ω` is `ℱ n`-measurable. -/
theorem measurable_ktBettingWealth {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (m : ℕ) (s : ℝ) (n : ℕ) :
    Measurable[ℱ n] (ktBettingWealth X m s n) := by
  by_cases hmn : m < n
  · let c : ℕ → Ω → ℝ := fun t ω ↦ if t < n - m then X (m + t) ω - s else 0
    have hc_meas (t : ℕ) : Measurable[ℱ n] (c t) := by
      by_cases htnm : t < n - m
      · have hle : m + t + 1 ≤ n := by omega
        have hXt : Measurable[ℱ n] (X (m + t)) := ((hX (m + t)).mono (ℱ.mono hle)).measurable
        simpa only [c, htnm, ↓reduceIte] using hXt.sub_const s
      · simpa only [c, htnm, ↓reduceIte] using (@measurable_const ℝ Ω _ (ℱ n) 0)
    have hmeas_w :
        @Measurable Ω ℝ≥0∞ (ℱ n) _ (fun ω ↦ ktWealth s (1 - s) (fun t ↦ c t ω) (n - m)) :=
      @measurable_ktWealth Ω (ℱ n) (fun _ ↦ s) (fun _ ↦ 1 - s) c
        (@measurable_const ℝ Ω _ (ℱ n) s) (@measurable_const ℝ Ω _ (ℱ n) (1 - s)) hc_meas (n - m)
    have heq : ktBettingWealth X m s n = fun ω ↦ ktWealth s (1 - s) (fun t ↦ c t ω) (n - m) := by
      ext ω
      rw [ktBettingWealth_of_lt X hmn]
      exact ktWealth_congr fun t ht ↦ by simp [c, ht]
    rw [heq]
    exact hmeas_w
  · have hle : n ≤ m := not_lt.mp hmn
    have heq : ktBettingWealth X m s n = fun _ ↦ 1 := by
      ext ω; exact ktBettingWealth_of_le X hle s ω
    rw [heq]
    exact @measurable_const ℝ≥0∞ Ω _ (ℱ n) 1

/-- For `ℱ`-adapted observations `X`, the coverage event `{ω | s ∈ ktBettingCS X α m n ω}` is
`ℱ n`-measurable for every `s : ℝ` and `m, n : ℕ`. -/
theorem measurableSet_mem_ktBettingCS {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (α : ℝ) (m n : ℕ)
    (s : ℝ) : MeasurableSet[ℱ n] {ω | s ∈ ktBettingCS X α m n ω} := by
  by_cases hmn : m < n
  · by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · have heq : {ω | s ∈ ktBettingCS X α m n ω} =
          {ω | ktBettingWealth X m s n ω < ENNReal.ofReal (1 / α)} := by
        ext ω; simp [mem_ktBettingCS_iff_of_lt hmn, hs]
      rw [heq]
      let _ : MeasurableSpace Ω := ℱ n
      exact measurableSet_lt (measurable_ktBettingWealth hX m s n) measurable_const
    · have hemp : {ω | s ∈ ktBettingCS X α m n ω} = ∅ := by
        ext ω; simp [mem_ktBettingCS_iff_of_lt hmn, hs]
      rw [hemp]; exact @MeasurableSet.empty Ω (ℱ n)
  · have hle : n ≤ m := not_lt.mp hmn
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · have huniv : {ω | s ∈ ktBettingCS X α m n ω} = Set.univ := by
        ext ω; simp [ktBettingCS_of_le X α hle, hs]
      rw [huniv]; exact @MeasurableSet.univ Ω (ℱ n)
    · have hemp : {ω | s ∈ ktBettingCS X α m n ω} = ∅ := by
        ext ω; simp [ktBettingCS_of_le X α hle, hs]
      rw [hemp]; exact @MeasurableSet.empty Ω (ℱ n)

end ReflectionAndMeasurability

/-! ### Section 2: Conditional confidence-sequence validity and ARL control -/

section ConditionalCSAndARL

private def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (m : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (m + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij m)
  le' k := ℱ.le (m + k)

private lemma ktWealth_eq_ofReal_bettingWealthProcess {Ω : Type*} {X : ℕ → Ω → ℝ} {m : ℕ}
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ω : Ω} (hX : ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    let X' : ℕ → Ω → ℝ := fun t ω' ↦ X (m + t) ω'
    let lam' : ℕ → Ω → ℝ :=
      fun t ω' ↦ (ktBetFraction s (1 - s) (fun i ↦ X' i ω' - s) t).toReal
    ktWealth s (1 - s) (fun t ↦ X' t ω - s) k =
      ENNReal.ofReal (bettingWealthProcess X' lam' s k ω) ∧
      ∀ t, 0 < 1 + lam' t ω * (X' t ω - s) := by
  intro X' lam'
  have hc_mem (i : ℕ) : X' i ω - s ∈ Set.Icc (-s) (1 - s) :=
    ⟨by linarith [(hX (m + i)).1], by linarith [(hX (m + i)).2]⟩
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hfac_pos (t : ℕ) : 0 < 1 + lam' t ω * (X' t ω - s) := by
    have hIoo := ktBetFraction_mem_Ioo hs0 h1s (c := fun i ↦ X' i ω - s) (t := t)
      (fun i _ ↦ hc_mem i)
    have hcoe : (lam' t ω : EReal) = ktBetFraction s (1 - s) (fun i ↦ X' i ω - s) t :=
      EReal.coe_toReal (ne_top_of_lt hIoo.2) (ne_bot_of_gt hIoo.1)
    have hlo : -(1 / (1 - s)) < lam' t ω := by
      rw [← EReal.coe_lt_coe_iff, hcoe]
      simpa [one_div] using hIoo.1
    have hhi : lam' t ω < 1 / s := by
      rw [← EReal.coe_lt_coe_iff, hcoe]
      simpa [one_div] using hIoo.2
    rcases lt_trichotomy (X' t ω - s) 0 with hlt | heq | hgt
    · have h1 : (1 / s) * (X' t ω - s) < lam' t ω * (X' t ω - s) :=
        mul_lt_mul_of_neg_right hhi hlt
      have h2 : -1 ≤ (1 / s) * (X' t ω - s) := by
        have hmul := mul_le_mul_of_nonneg_left (hc_mem t).1 (by positivity : (0 : ℝ) ≤ 1 / s)
        have heq1 : (1 / s) * (-s) = -1 := by field_simp [hs0.ne']
        linarith
      linarith
    · rw [heq]; norm_num
    · have h1 : -(1 / (1 - s)) * (X' t ω - s) < lam' t ω * (X' t ω - s) :=
        mul_lt_mul_of_pos_right hlo hgt
      have h2 : -1 ≤ -(1 / (1 - s)) * (X' t ω - s) := by
        have hmul := mul_le_mul_of_nonpos_left (hc_mem t).2
          (show -(1 / (1 - s)) ≤ 0 by rw [neg_nonpos]; positivity)
        have heq1 : -(1 / (1 - s)) * (1 - s) = -1 := by field_simp [h1s.ne']
        linarith
      linarith
  have hw_eq : ktWealth s (1 - s) (fun t ↦ X' t ω - s) k =
      ENNReal.ofReal (bettingWealthProcess X' lam' s k ω) := by
    rw [ktWealth_def, coinWealth_def, bettingWealthProcess_eq_prod,
      ENNReal.ofReal_prod_of_nonneg fun t _ ↦ (hfac_pos t).le]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hIoo := ktBetFraction_mem_Ioo hs0 h1s (c := fun i ↦ X' i ω - s) (t := t)
      (fun i _ ↦ hc_mem i)
    have hcoe : (lam' t ω : EReal) = ktBetFraction s (1 - s) (fun i ↦ X' i ω - s) t :=
      EReal.coe_toReal (ne_top_of_lt hIoo.2) (ne_bot_of_gt hIoo.1)
    rw [← hcoe, coinFactor_coe]
  exact ⟨hw_eq, hfac_pos⟩

private lemma ktBetFraction_fac_pos {Ω : Type*} {X : ℕ → Ω → ℝ} {m : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {ω : Ω} (hX : ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    0 < 1 + (ktBetFraction s (1 - s) (fun i ↦ X (m + i) ω - s) t).toReal * (X (m + t) ω - s) :=
  (ktWealth_eq_ofReal_bettingWealthProcess (m := m) hs0 hs1 hX t).2 t

private lemma ae_eq_const_of_mem_Icc_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_int : ∀ k, Integrable (X k) P) (hcond : ∀ k, P[X k | ℱ k] =ᵐ[P] fun _ ↦ (0 : ℝ))
    (k : ℕ) : X k =ᵐ[P] 0 := by
  have hint0 : ∫ ω, X k ω ∂P = 0 := by
    rw [← integral_condExp (ℱ.le k)]
    rw [integral_congr_ae (hcond k)]
    simp
  exact (integral_eq_zero_iff_of_nonneg_ae (hX_mem k |>.mono fun _ hx ↦ hx.1)
    (hX_int k)).mp hint0

private lemma ae_eq_one_of_mem_Icc_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_int : ∀ k, Integrable (X k) P) (hcond : ∀ k, P[X k | ℱ k] =ᵐ[P] fun _ ↦ (1 : ℝ))
    (k : ℕ) : X k =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  have h1X_mem : ∀ j, ∀ᵐ ω ∂P, 1 - X j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    (hX_mem j).mono fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1X_int : ∀ j, Integrable (fun ω ↦ 1 - X j ω) P := fun j ↦
    (integrable_const 1).sub (hX_int j)
  have h1cond : ∀ j, P[fun ω ↦ 1 - X j ω | ℱ j] =ᵐ[P] fun _ ↦ (0 : ℝ) := fun j ↦ by
    have hrew : (fun ω ↦ 1 - X j ω) = (fun _ : Ω ↦ (1 : ℝ)) - X j := rfl
    have hsub := hrew ▸ condExp_sub (integrable_const (1 : ℝ)) (hX_int j) (ℱ j)
    rw [condExp_const (ℱ.le j)] at hsub
    filter_upwards [hsub, hcond j] with ω h1 h2
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, sub_self]
  have h0 := ae_eq_const_of_mem_Icc_condExp h1X_mem h1X_int h1cond k
  filter_upwards [h0] with ω hω
  simp only [Pi.zero_apply] at hω
  linarith

/-- **Conditional confidence sequence validity of `ktBettingCS`**: if `X` is `ℱ`-adapted,
`[0, 1]`-valued `P`-a.e., and satisfies `P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀` for all `k`, then for
every start index `m : ℕ` and significance level `0 < α`, `ktBettingCS X α m` is an
`m`-conditional `(1 - α)`-confidence sequence for `θ₀` under `(ℱ, P)`. -/
theorem isConditionalConfidenceSequence_ktBettingCS {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {θ₀ α : ℝ} (hcond : ∀ k, P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀) (hα : 0 < α) (m : ℕ) :
    IsConditionalConfidenceSequence ℱ P (ktBettingCS X α m) θ₀ m α := by
  refine ⟨fun n ↦ measurableSet_mem_ktBettingCS hX_meas α m n θ₀, fun A hA ↦ ?_⟩
  have hX_int (k : ℕ) : Integrable (X k) P :=
    Integrable.of_bound ((hX_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable 1
      ((hX_mem k).mono fun _ hx ↦ by
        rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) 1 := by
    have hmean : ∫ ω, X 0 ω ∂P = θ₀ := by
      rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hcond 0)]; simp
    rw [← hmean]
    refine ⟨integral_nonneg_of_ae ((hX_mem 0).mono fun _ hx ↦ hx.1), ?_⟩
    calc ∫ ω, X 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono_ae (hX_int 0) (integrable_const 1) ((hX_mem 0).mono fun _ hx ↦ hx.2)
      _ = 1 := by simp
  by_cases hα1 : 1 ≤ α
  · calc P (A ∩ {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ ktBettingCS X α m n ω})
        ≤ P A := measure_mono Set.inter_subset_left
      _ = 1 * P A := (one_mul _).symm
      _ ≤ ENNReal.ofReal α * P A :=
        mul_le_mul_of_nonneg_right (ENNReal.one_le_ofReal.mpr hα1) bot_le
  have hα_lt1 : α < 1 := lt_of_not_ge hα1
  have h1_lt_ofReal : 1 < ENNReal.ofReal (1 / α) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hα)).mpr (one_lt_one_div hα hα_lt1)
  rcases hθ₀_mem.1.eq_or_lt with rfl | hθ₀_pos
  · have hae_all : ∀ᵐ ω ∂P, ∀ k, X k ω = 0 :=
      ae_all_iff.mpr fun k ↦ ae_eq_const_of_mem_Icc_condExp hX_mem hX_int hcond k
    have hnull : P (A ∩ {ω | ∃ n : ℕ, m < n ∧ (0 : ℝ) ∉ ktBettingCS X α m n ω}) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_all)
      rintro hall
      obtain ⟨n, hmn, hnot⟩ := hω.2
      apply hnot
      rw [mem_ktBettingCS_iff_of_lt hmn]
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [ktBettingWealth_of_lt X hmn, ktWealth_def,
        coinWealth_eq_one_of_zero fun t _ ↦ by simp [hall (m + t)]]
      exact h1_lt_ofReal
    rw [hnull]; exact bot_le
  rcases hθ₀_mem.2.eq_or_lt with rfl | hθ₀_lt1
  · have hae_all : ∀ᵐ ω ∂P, ∀ k, X k ω = 1 :=
      ae_all_iff.mpr fun k ↦ ae_eq_one_of_mem_Icc_condExp hX_mem hX_int hcond k
    have hnull : P (A ∩ {ω | ∃ n : ℕ, m < n ∧ (1 : ℝ) ∉ ktBettingCS X α m n ω}) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_all)
      rintro hall
      obtain ⟨n, hmn, hnot⟩ := hω.2
      apply hnot
      rw [mem_ktBettingCS_iff_of_lt hmn]
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [ktBettingWealth_of_lt X hmn, ktWealth_def,
        coinWealth_eq_one_of_zero fun t _ ↦ by simp [hall (m + t)]]
      exact h1_lt_ofReal
    rw [hnull]; exact bot_le
  -- Interior case `θ₀ ∈ (0, 1)`
  let ℱ' : Filtration ℕ mΩ := shiftedFiltration ℱ m
  let X' : ℕ → Ω → ℝ := fun t ω ↦ X (m + t) ω
  let lam' : ℕ → Ω → ℝ :=
    fun t ω ↦ (ktBetFraction θ₀ (1 - θ₀) (fun i ↦ X' i ω - θ₀) t).toReal
  let M : ℕ → Ω → ℝ := bettingWealthProcess X' lam' θ₀
  have hX'_meas (t : ℕ) : StronglyMeasurable[ℱ' (t + 1)] (X' t) := hX_meas (m + t)
  have hX'_int (t : ℕ) : Integrable (X' t) P := hX_int (m + t)
  have hlam'_meas (t : ℕ) : StronglyMeasurable[ℱ' t] (lam' t) :=
    stronglyMeasurable_ktBetFraction_shifted hX_meas m t θ₀
  have hae_Icc : ∀ᵐ ω ∂P, ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_mem
  have hfac_nn (t : ℕ) : 0 ≤ᵐ[P] fun ω ↦ 1 + lam' t ω * (X' t ω - θ₀) :=
    hae_Icc.mono fun ω hω ↦ (ktBetFraction_fac_pos hθ₀_pos hθ₀_lt1 hω t).le
  have hcond' (t : ℕ) : P[X' t | ℱ' t] =ᵐ[P] fun _ ↦ θ₀ := hcond (m + t)
  have hM_mart : IsTestMartingale M ℱ' P :=
    isTestMartingale_bettingWealthProcess hX'_meas hX'_int hlam'_meas hfac_nn hcond'
  have hM_cond : IsConditionalEProcess (fun k ω ↦ if (0 : ℕ) ≤ k then M k ω else 0) ℱ' P 0 :=
    isConditionalEProcess_of_supermartingale hM_mart.isTestSupermartingale.supermartingale
      hM_mart.ae_nonneg (Eventually.of_forall fun _ ↦ by simp [M])
  have hM_cond' : IsConditionalEProcess M ℱ' P 0 := by
    convert hM_cond using 2 with k ω
    simp
  have hville := hM_cond'.measure_inter_exists_one_div_le hα (A := A) hA
  have hsub : A ∩ {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ ktBettingCS X α m n ω} ⊆
      (A ∩ {ω | ∃ k : ℕ, 0 < k ∧ 1 / α ≤ M k ω}) ∪ {ω | ¬ ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1} := by
    rintro ω ⟨hωA, n, hmn, hnot⟩
    by_cases hall : ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1
    · refine Or.inl ⟨hωA, n - m, Nat.sub_pos_of_lt hmn, ?_⟩
      rw [mem_ktBettingCS_iff_of_lt hmn] at hnot
      push Not at hnot
      have hw := hnot hθ₀_mem
      rw [ktBettingWealth_of_lt X hmn,
        (ktWealth_eq_ofReal_bettingWealthProcess (m := m) hθ₀_pos hθ₀_lt1 hall (n - m)).1] at hw
      have hfac_all (t : ℕ) : 0 ≤ 1 + lam' t ω * (X' t ω - θ₀) :=
        (ktBetFraction_fac_pos hθ₀_pos hθ₀_lt1 hall t).le
      have hM_nn : 0 ≤ M (n - m) ω := by
        dsimp only [M]
        rw [bettingWealthProcess_eq_prod]
        exact Finset.prod_nonneg fun t _ ↦ hfac_all t
      exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hw
    · exact Or.inr hall
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.mp hae_Icc, add_zero]
  exact hville

/-- Wait-free simplification of the conditional coverage bound: if `∀ k < T, P[X k | ℱ k] =ᵐ[P] θ₀`,
then `P.real {ω | ∃ n, 1 ≤ n ∧ n ≤ T ∧ θ₀ ∉ ktBettingCS X α 0 n ω} ≤ α`, hence
`1 - α ≤ P.real {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω}`. -/
theorem measureReal_ktBettingCS_notMem_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {θ₀ α : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hcond : ∀ k < T, P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀) (hα : 0 < α) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ θ₀ ∉ ktBettingCS X α 0 n ω} ≤ α := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ if k < T then X k ω else θ₀
  have hY_meas (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (Y k) := by
    by_cases hk : k < T
    · simpa only [Y, hk, ↓reduceIte] using hX_meas k
    · simpa only [Y, hk, ↓reduceIte] using
        (by let _ : MeasurableSpace Ω := ℱ (k + 1); exact stronglyMeasurable_const :
          StronglyMeasurable[ℱ (k + 1)] fun _ : Ω ↦ θ₀)
  have hY_mem (k : ℕ) : ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hk : k < T
    · simpa only [Y, hk, ↓reduceIte] using hX_mem k
    · exact Eventually.of_forall fun _ ↦ by simpa [Y, hk] using hθ₀
  have hY_cond (k : ℕ) : P[Y k | ℱ k] =ᵐ[P] fun _ ↦ θ₀ := by
    by_cases hk : k < T
    · simpa only [Y, hk, ↓reduceIte] using hcond k hk
    · have hconst : Y k = fun _ ↦ θ₀ := by ext ω; simp [Y, hk]
      rw [hconst, condExp_const (ℱ.le k)]
  have hcs := isConditionalConfidenceSequence_ktBettingCS hY_meas hY_mem hY_cond hα 0
  have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ θ₀ ∉ ktBettingCS X α 0 n ω} ⊆
      Set.univ ∩ {ω | ∃ n : ℕ, 0 < n ∧ θ₀ ∉ ktBettingCS Y α 0 n ω} := by
    rintro ω ⟨n, hn1, hnT, hnot⟩
    refine ⟨Set.mem_univ _, n, hn1, fun hmem ↦ hnot ?_⟩
    rw [mem_ktBettingCS_iff_of_lt hn1] at hmem ⊢
    refine ⟨hmem.1, ?_⟩
    have heq : ktBettingWealth Y 0 θ₀ n ω = ktBettingWealth X 0 θ₀ n ω := by
      rw [ktBettingWealth_of_lt Y hn1, ktBettingWealth_of_lt X hn1]
      exact ktWealth_congr fun t ht ↦ by simp [Y, show t < T by omega]
    rw [← heq]; exact hmem.2
  have hmeas_le := hcs.measure_inter_exists_notMem_le (A := Set.univ)
    (@MeasurableSet.univ Ω (ℱ 0))
  rw [measure_univ, mul_one] at hmeas_le
  have hreal : P.real (Set.univ ∩ {ω | ∃ n : ℕ, 0 < n ∧ θ₀ ∉ ktBettingCS Y α 0 n ω}) ≤ α := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal hα.le)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans hreal

/-- Lower bound `1 - α ≤ P.real {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω}` on the
good pre-change coverage event up to changepoint `T`. -/
theorem measureReal_forall_ktBettingCS_mem_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {θ₀ α : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hcond : ∀ k < T, P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀) (hα : 0 < α) :
    1 - α ≤ P.real {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω} := by
  let E : Set Ω := {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ n ∈ Set.Icc 1 T, {ω | θ₀ ∈ ktBettingCS X α 0 n ω} := by
      ext ω; simp [E]
    exact heq ▸ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      ℱ.le n _ (measurableSet_mem_ktBettingCS hX_meas α 0 n θ₀)
  have hcompl : Eᶜ = {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ θ₀ ∉ ktBettingCS X α 0 n ω} := by
    ext ω; simp [E, Set.mem_Icc]
  have hle := measureReal_ktBettingCS_notMem_le hX_meas hX_mem hθ₀ hcond hα
  rw [← hcompl, probReal_compl_eq_one_sub hE_meas] at hle
  linarith

/-- **Average run length (ARL) lower bound** for the partitioned repeated-FCS detector
`repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)`: when `θ₀ ∈ Θ₀`, `X` is `ℱ`-adapted,
`[0, 1]`-valued `P`-a.e., and `P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀`, we have
`ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α) ω) ∂P`.
-/
theorem ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {Θ₀ : Set ℝ} {θ₀ α : ℝ}
    (hθ₀ : θ₀ ∈ Θ₀) (hcond : ∀ k, P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀) (hα : 0 < α) :
    ENNReal.ofReal (1 / α) ≤
      ∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α) ω) ∂P := by
  let C := ktBettingCS X α
  have hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α :=
    fun m ↦ isConditionalConfidenceSequence_ktBettingCS hX_meas hX_mem hcond hα m
  let M := sumEDetector fun m ↦ csEProcess (C m) θ₀ m α
  have hM : IsEDetector M ℱ P := isEDetector_sumEDetector_csEProcess hα hC
  have hdom : eDetectorStoppingTime M (1 / α) ≤ repeatedFCSStoppingTime Θ₀ C := by
    intro ω
    cases hτ : repeatedFCSStoppingTime Θ₀ C ω with
    | top => exact le_top
    | coe n =>
      have hle_n : repeatedFCSStoppingTime Θ₀ C ω ≤ (n : WithTop ℕ) := hτ.le
      obtain ⟨hn1, hemp⟩ := repeatedFCSStoppingTime_le_iff.mp hle_n
      have hnot : θ₀ ∉ repeatedFCSRunningInter Θ₀ C n ω := hemp ▸ Set.notMem_empty θ₀
      rw [mem_repeatedFCSRunningInter_iff] at hnot
      push Not at hnot
      obtain ⟨m, _, i, hmi, hin, hi_not⟩ := hnot hθ₀
      have hi_le_M : 1 / α ≤ M i ω := by
        have hsingle : csEProcess (C m) θ₀ m α i ω = 1 / α :=
          csEProcess_of_lt_notMem hmi hi_not
        rw [← hsingle]
        exact Finset.single_le_sum (f := fun j ↦ csEProcess (C j) θ₀ j α i ω)
          (fun j _ ↦ csEProcess_nonneg hα.le i ω) (Finset.mem_range.mpr hmi)
      exact eDetectorStoppingTime_le_iff.mpr ⟨i, hin, hi_le_M⟩
  exact hM.ofReal_le_lintegral_of_le (1 / α) hdom

/-- **ARL lower bound for the non-partitioned KT repeated-FCS detector**
`nonPartitionedFCSStoppingTime (ktBettingCS X α)`. -/
theorem ofReal_one_div_le_lintegral_ktBetting_nonPartitionedFCSStoppingTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {θ₀ α : ℝ}
    (hcond : ∀ k, P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀) (hα : 0 < α) :
    ENNReal.ofReal (1 / α) ≤
      ∫⁻ ω, ENat.toENNReal (nonPartitionedFCSStoppingTime (ktBettingCS X α) ω) ∂P :=
  ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime hX_meas hX_mem (Set.mem_univ θ₀)
    hcond hα

end ConditionalCSAndARL

/-! ### Section 3: Logarithmic regret and deterministic width bound -/

section RegretAndWidth

/-- **Multiplicative regret bound for `ktBettingWealth`** against any constant extended stake
`lam ∈ coinBetDomain s (1 - s)`: for `m < n`, `s ∈ [0, 1]`, and `X (m + t) ω ∈ [0, 1]`
(`t < n - m`),
`coinWealth (fun _ ↦ lam) (fun t ↦ X (m + t) ω - s) (n - m) ≤`
`ENNReal.ofReal (2 * √(n - m)) * ktBettingWealth X m s n ω`.
-/
theorem ktBettingWealth_regret_bound {Ω : Type*} {X : ℕ → Ω → ℝ} {m n : ℕ} (hmn : m < n)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {ω : Ω}
    (hX : ∀ t < n - m, X (m + t) ω ∈ Set.Icc (0 : ℝ) 1) {lam : EReal}
    (hlam : lam ∈ coinBetDomain s (1 - s)) :
    coinWealth (fun _ ↦ lam) (fun t ↦ X (m + t) ω - s) (n - m) ≤
      ENNReal.ofReal (2 * Real.sqrt (n - m)) * ktBettingWealth X m s n ω := by
  have hc : ∀ t < n - m, X (m + t) ω - s ∈ Set.Icc (-s) (1 - s) := fun t ht ↦
    ⟨by linarith [(hX t ht).1], by linarith [(hX t ht).2]⟩
  rw [ktBettingWealth_of_lt X hmn, ← Nat.cast_sub hmn.le]
  exact (coinWealth_le_coinOptimalWealth hlam _ _).trans
    (coinOptimalWealth_le_two_mul_sqrt_mul_ktWealth hs.1 (sub_nonneg.mpr hs.2)
      (Nat.sub_pos_of_lt hmn) hc)

/-- Real-stake specialization of `ktBettingWealth_regret_bound`. -/
theorem ktBettingWealth_regret_bound_real {Ω : Type*} {X : ℕ → Ω → ℝ} {m n : ℕ} (hmn : m < n)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {ω : Ω}
    (hX : ∀ t < n - m, X (m + t) ω ∈ Set.Icc (0 : ℝ) 1) {lam : ℝ}
    (hlam : (lam : EReal) ∈ coinBetDomain s (1 - s)) :
    ∏ t ∈ Finset.range (n - m), ENNReal.ofReal (1 + lam * (X (m + t) ω - s)) ≤
      ENNReal.ofReal (2 * Real.sqrt (n - m)) * ktBettingWealth X m s n ω := by
  have h := ktBettingWealth_regret_bound hmn hs hX hlam
  simpa [coinWealth_def, coinFactor_coe] using h

private lemma mem_coinBetDomain_of_Ioo {s lam : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (-(1 - s)⁻¹) s⁻¹) :
    (lam : EReal) ∈ coinBetDomain s (1 - s) := by
  rw [mem_coinBetDomain_iff_of_pos hs.1 (sub_pos.mpr hs.2)]
  refine ⟨lam, rfl, ?_⟩
  simpa [one_div] using hlam

/-- **Deterministic deviation bound from sample average** for `ktBettingCS X α 0 n ω`:
whenever `1 ≤ n`, `0 < α`, `∀ t < n, X t ω ∈ [0, 1]`, and `s ∈ ktBettingCS X α 0 n ω`,
`|s - (∑ t ∈ Finset.range n, X t ω) / n| ≤ √(log (2 * √n / α) / (2 * n))`. -/
theorem abs_sub_avg_le_of_mem_ktBettingCS {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 1 ≤ n) {ω : Ω} (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) {s : ℝ}
    (hs_mem : s ∈ ktBettingCS X α 0 n ω) :
    |s - (∑ t ∈ Finset.range n, X t ω) / n| ≤
      Real.sqrt (Real.log (2 * Real.sqrt n / α) / (2 * n)) := by
  have hn_pos : 0 < n := hn
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨hs, hwealth_lt⟩ := (mem_ktBettingCS_iff_of_lt hn_pos).mp hs_mem
  have hsqrt_pos : 0 < 2 * Real.sqrt n := by positivity
  have hratio_gt_one : 1 < 2 * Real.sqrt n / α := by
    have hone_le : (1 : ℝ≥0∞) ≤ coinOptimalWealth s (1 - s) (fun t ↦ X t ω - s) n :=
      one_le_coinOptimalWealth hs.1 (sub_nonneg.mpr hs.2) _ _
    have hopt_le := coinOptimalWealth_le_two_mul_sqrt_mul_ktWealth hs.1 (sub_nonneg.mpr hs.2)
      (c := fun t ↦ X t ω - s) (T := n) hn
      (fun t ht ↦ ⟨by linarith [(hX t ht).1], by linarith [(hX t ht).2]⟩)
    have hmul_lt : ENNReal.ofReal (2 * Real.sqrt n) * ktBettingWealth X 0 s n ω <
        ENNReal.ofReal (2 * Real.sqrt n / α) := by
      rw [ktBettingWealth_of_lt X hn_pos, Nat.sub_zero]
      have h1 : ENNReal.ofReal (2 * Real.sqrt n) *
          ktWealth s (1 - s) (fun t ↦ X (0 + t) ω - s) n <
          ENNReal.ofReal (2 * Real.sqrt n) * ENNReal.ofReal (1 / α) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsqrt_pos).ne' ENNReal.ofReal_ne_top
          (by simpa [ktBettingWealth_of_lt X hn_pos] using hwealth_lt)
      simpa only [← ENNReal.ofReal_mul hsqrt_pos.le, mul_one_div] using h1
    have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.sqrt n / α) := by
      refine lt_of_le_of_lt (hone_le.trans hopt_le) ?_
      simpa [ktBettingWealth_of_lt X hn_pos] using hmul_lt
    rw [← ENNReal.ofReal_one] at h1_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1_lt
  have hlog_pos : 0 < Real.log (2 * Real.sqrt n / α) := Real.log_pos hratio_gt_one
  let z : Fin n → ℝ := fun t ↦ X t ω
  have hz : ∀ t : Fin n, z t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ hX t t.isLt
  have havg_eq : sampleMean z = (∑ t ∈ Finset.range n, X t ω) / n := by
    simp only [sampleMean_apply, z, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ X t ω)]
  rw [← havg_eq]
  rcases hs.1.eq_or_lt with rfl | hs0
  · have hzero : ∀ t < n, X t ω = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨t₀, ht₀, hne0⟩ := hne
      have hpos : ∃ t < n, 0 < X (0 + t) ω - 0 :=
        ⟨t₀, ht₀, by simpa using lt_of_le_of_ne (hX t₀ ht₀).1 (Ne.symm hne0)⟩
      have htop : ktBettingWealth X 0 0 n ω = ⊤ := by
        rw [ktBettingWealth_of_lt X hn_pos, Nat.sub_zero, ktWealth_def]
        rw [coinWealth_congr (fun t _ ↦ ktBetFraction_zero_left _ _ t) fun _ _ ↦ rfl]
        exact coinWealth_const_top_eq_top (fun t ht ↦ by simpa using (hX t ht).1) hpos
      rw [htop] at hwealth_lt
      exact absurd hwealth_lt (not_lt_of_ge le_top)
    have hsm0 : sampleMean z = 0 := (sampleMean_eq_zero_iff fun t ↦ (hz t).1).mpr
      fun t ↦ hzero t t.isLt
    rw [hsm0, sub_self, abs_zero]
    exact Real.sqrt_nonneg _
  rcases hs.2.eq_or_lt with rfl | hs1
  · have hone : ∀ t < n, X t ω = 1 := by
      by_contra hne
      push Not at hne
      obtain ⟨t₀, ht₀, hne1⟩ := hne
      have hneg : ∃ t < n, X (0 + t) ω - 1 < 0 :=
        ⟨t₀, ht₀, by simpa using by linarith [lt_of_le_of_ne (hX t₀ ht₀).2 hne1]⟩
      have htop : ktBettingWealth X 0 1 n ω = ⊤ := by
        rw [ktBettingWealth_of_lt X hn_pos, Nat.sub_zero, ktWealth_def, sub_self]
        rw [coinWealth_congr (fun t _ ↦ ktBetFraction_zero_right one_ne_zero _ t)
          fun _ _ ↦ rfl]
        exact coinWealth_const_bot_eq_top (fun t ht ↦ by simpa using by linarith [(hX t ht).2]) hneg
      rw [htop] at hwealth_lt
      exact absurd hwealth_lt (not_lt_of_ge le_top)
    have hsm1 : sampleMean z = 1 := (sampleMean_eq_one_iff fun t ↦ (hz t).2).mpr
      fun t ↦ hone t t.isLt
    rw [hsm1, sub_self, abs_zero]
    exact Real.sqrt_nonneg _
  have hpot_le : coinCumLogPotential z s ≤ ENNReal.ofReal (Real.log (2 * Real.sqrt n / α)) := by
    rw [coinCumLogPotential_le_iff hn, coinLogPotential_of_mem_Ioo z ⟨hs0, hs1⟩]
    refine iSup₂_le fun lam hlam ↦ ?_
    by_cases hpos : ∀ t : Fin n, 0 < 1 + lam * (z t - s)
    · rw [coinBettingObj_of_pos hpos]
      have hsum_le : ∑ t : Fin n, Real.log (1 + lam * (z t - s)) ≤
          Real.log (2 * Real.sqrt n / α) := by
        have hreg := ktBettingWealth_regret_bound_real hn_pos hs
          (fun t ht ↦ by simpa using hX t ht) (mem_coinBetDomain_of_Ioo ⟨hs0, hs1⟩ hlam)
        simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at hreg
        have hlt_top : ENNReal.ofReal (2 * Real.sqrt n) * ktBettingWealth X 0 s n ω <
            ENNReal.ofReal (2 * Real.sqrt n / α) := by
          have h1 := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsqrt_pos).ne'
            ENNReal.ofReal_ne_top hwealth_lt
          simpa only [← ENNReal.ofReal_mul hsqrt_pos.le, mul_one_div] using h1
        have hprod_le : ENNReal.ofReal (Real.exp (∑ t : Fin n, Real.log (1 + lam * (z t - s)))) ≤
            ENNReal.ofReal (2 * Real.sqrt n / α) := by
          rw [Real.exp_sum]
          have hprod_eq : ∏ t : Fin n, Real.exp (Real.log (1 + lam * (z t - s))) =
              ∏ t ∈ Finset.range n, (1 + lam * (X (0 + t) ω - s)) := by
            rw [← Fin.prod_univ_eq_prod_range]
            refine Finset.prod_congr rfl fun t _ ↦ ?_
            rw [Real.exp_log (hpos t)]
            simp [z]
          rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg fun t _ ↦ by
            have ht_fin : t < n := Finset.mem_range.mp ‹_›
            simpa [z] using (hpos ⟨t, ht_fin⟩).le]
          exact hreg.trans hlt_top.le
        have hre_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprod_le
        calc ∑ t : Fin n, Real.log (1 + lam * (z t - s))
            = Real.log (Real.exp (∑ t : Fin n, Real.log (1 + lam * (z t - s)))) :=
              (Real.log_exp _).symm
          _ ≤ Real.log (2 * Real.sqrt n / α) := Real.log_le_log (Real.exp_pos _) hre_le
      have hdiv_le : (n : ℝ)⁻¹ * ∑ t : Fin n, Real.log (1 + lam * (z t - s)) ≤
          Real.log (2 * Real.sqrt n / α) / n := by
        rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      refine (ENNReal.ofReal_le_ofReal hdiv_le).trans_eq ?_
      rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_div_of_pos hnr_pos]
    · rw [coinBettingObj_of_not_pos hpos]; exact bot_le
  have hpinsker : ENNReal.ofReal (2 * (n : ℝ) * (sampleMean z - s) ^ 2) ≤
      coinCumLogPotential z s := by
    have hb := mul_binaryKL_sampleMean_le_coinCumLogPotential hn hz ⟨s, hs⟩
    have hp := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL
      ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ ⟨s, hs⟩
    have hmul := mul_le_mul_right hp (n : ℝ≥0∞)
    rw [mul_comm] at hmul
    refine le_trans ?_ (hmul.trans hb)
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have hsq_le : 2 * (n : ℝ) * (sampleMean z - s) ^ 2 ≤ Real.log (2 * Real.sqrt n / α) :=
    (ENNReal.ofReal_le_ofReal_iff hlog_pos.le).mp (hpinsker.trans hpot_le)
  have hsq_div : (s - sampleMean z) ^ 2 ≤ Real.log (2 * Real.sqrt n / α) / (2 * n) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (s - sampleMean z) ^ 2 = (sampleMean z - s) ^ 2 by ring]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_div

/-- **Deterministic diameter bound** for `ktBettingCS X α 0 n ω`: any two parameters
`s₁, s₂ ∈ ktBettingCS X α 0 n ω` satisfy `|s₁ - s₂| ≤ √(2 * log (2 * √n / α) / n)`. -/
theorem diam_le_of_mem_ktBettingCS {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 1 ≤ n) {ω : Ω} (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ ktBettingCS X α 0 n ω) (hs₂ : s₂ ∈ ktBettingCS X α 0 n ω) :
    |s₁ - s₂| ≤ Real.sqrt (2 * Real.log (2 * Real.sqrt n / α) / n) := by
  set xbar := (∑ t ∈ Finset.range n, X t ω) / n
  have h1 := abs_sub_avg_le_of_mem_ktBettingCS hα hn hX hs₁
  have h2 := abs_sub_avg_le_of_mem_ktBettingCS hα hn hX hs₂
  have htri : |s₁ - s₂| ≤ |s₁ - xbar| + |s₂ - xbar| := by
    rw [abs_sub_comm s₂ xbar]
    exact abs_sub_le s₁ xbar s₂
  by_cases hlog : 0 ≤ Real.log (2 * Real.sqrt n / α)
  · have hdouble : 2 * Real.sqrt (Real.log (2 * Real.sqrt n / α) / (2 * n)) =
        Real.sqrt (2 * Real.log (2 * Real.sqrt n / α) / n) := by
      have harg : 2 ^ 2 * (Real.log (2 * Real.sqrt n / α) / (2 * n)) =
          2 * Real.log (2 * Real.sqrt n / α) / n := by ring
      conv_lhs => arg 1; rw [← Real.sqrt_sq zero_le_two]
      rw [← Real.sqrt_mul (sq_nonneg 2), harg]
    linarith
  · have hneg : Real.log (2 * Real.sqrt n / α) / (2 * n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_le.mp hlog).le (by positivity)
    rw [Real.sqrt_eq_zero_of_nonpos hneg] at h1 h2
    have h1z : s₁ - xbar = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have h2z : s₂ - xbar = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
    have heq : s₁ = s₂ := by linarith
    rw [heq, sub_self, abs_zero]
    exact Real.sqrt_nonneg _

private lemma four_lt_log_64 : (4 : ℝ) < Real.log 64 := by
  have hexp : Real.exp 4 < 64 := by
    have he := Real.exp_one_lt_d9
    have hp : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    have he2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith
    have he4 : Real.exp 1 ^ 4 < 64 := by nlinarith [sq_nonneg (Real.exp 1)]
    simpa [← Real.exp_nat_mul] using he4
  rwa [Real.lt_log_iff_exp_lt (by norm_num)]

private lemma log_16_lt_three : Real.log 16 < 3 := by
  have hexp : (16 : ℝ) < Real.exp 3 := by
    have he := Real.exp_one_gt_d9
    have he2 : 2.71 ^ 2 < Real.exp 1 ^ 2 := by nlinarith
    have he3 : (16 : ℝ) < Real.exp 1 ^ 3 := by nlinarith
    simpa [← Real.exp_nat_mul] using he3
  rwa [Real.log_lt_iff_lt_exp (by norm_num)]

/-- **Deterministic `(Δ / 2)`-localization under calibrated KT betting**: if `0 < α < 1`,
`θ₀, θ₁ ∈ [0, 1]`, `Δ = |θ₁ - θ₀| > 0`, `64 * log (64 / (Δ ^ 2 * α)) / Δ ^ 2 ≤ T`,
`X t ω ∈ [0, 1]` for all `t < T`, and `θ₀ ∈ ktBettingCS X α 0 T ω`, then every
`s ∈ ktBettingCS X α 0 T ω` satisfies `s ∈ Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)`. -/
theorem ktBettingCS_subset_ball_half_delta {Ω : Type*} {X : ℕ → Ω → ℝ} {α θ₀ θ₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1) (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1)
    (hΔ_pos : 0 < |θ₁ - θ₀|) {T : ℕ}
    (hT : 64 * Real.log (64 / (|θ₁ - θ₀| ^ 2 * α)) / |θ₁ - θ₀| ^ 2 ≤ (T : ℝ)) {ω : Ω}
    (hX : ∀ t < T, X t ω ∈ Set.Icc (0 : ℝ) 1) (hmem : θ₀ ∈ ktBettingCS X α 0 T ω) :
    ktBettingCS X α 0 T ω ⊆ Set.Icc (θ₀ - |θ₁ - θ₀| / 2) (θ₀ + |θ₁ - θ₀| / 2) := by
  set Δ := |θ₁ - θ₀|
  have hΔ_le1 : Δ ≤ 1 := by
    rw [show Δ = |θ₁ - θ₀| from rfl, abs_le]
    exact ⟨by linarith [hθ₀.2, hθ₁.1], by linarith [hθ₀.1, hθ₁.2]⟩
  have harg_ge : (64 : ℝ) ≤ 64 / (Δ ^ 2 * α) := by
    have hmul : Δ ^ 2 * α ≤ 1 := by
      have hsq : Δ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hlog64 : 4 < Real.log (64 / (Δ ^ 2 * α)) :=
    four_lt_log_64.trans_le (Real.log_le_log (by norm_num) harg_ge)
  set x : ℝ := (T : ℝ) * Δ ^ 2
  have hx_ge : 64 * Real.log (64 / (Δ ^ 2 * α)) ≤ x := by
    rwa [div_le_iff₀ (sq_pos_of_pos hΔ_pos)] at hT
  have hx_gt : 256 < x := by linarith
  have hT_ge1 : 1 ≤ T := by
    by_contra hT0
    have hT_eq : T = 0 := by omega
    dsimp only [x] at hx_gt
    rw [hT_eq, Nat.cast_zero, zero_mul] at hx_gt
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_ge1
  have hkey : 8 * Real.log (2 * Real.sqrt T / α) < x := by
    have hsqrt_x : Real.sqrt x = Real.sqrt T * Δ := by
      dsimp [x]
      rw [Real.sqrt_mul hT_pos.le, Real.sqrt_sq hΔ_pos.le]
    have hrew : 2 * Real.sqrt T / α = (2 / (Δ * α)) * Real.sqrt x := by
      rw [hsqrt_x]; field_simp [hΔ_pos.ne', hα0.ne']
    have hlog_split : Real.log (2 * Real.sqrt T / α) =
        Real.log (2 / (Δ * α)) + (1 / 2 : ℝ) * Real.log x := by
      rw [hrew, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
    have hlog1 : 8 * Real.log (2 / (Δ * α)) ≤ x / 8 := by
      have hle : 2 / (Δ * α) ≤ 64 / (Δ ^ 2 * α) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Δ ^ 2 ≤ Δ := by nlinarith
        have h1 : 2 * (Δ ^ 2 * α) ≤ 2 * (Δ * α) := by
          nlinarith [mul_le_mul_of_nonneg_right hsq hα0.le]
        have h2 : 2 * (Δ * α) ≤ 64 * (Δ * α) := by
          have : 0 ≤ Δ * α := by positivity
          linarith
        exact h1.trans h2
      have hll := Real.log_le_log (by positivity) hle
      linarith
    have hlog2 : 4 * Real.log x ≤ 8 + x / 4 := by
      have hsub := Real.log_le_sub_one_of_pos (show 0 < x / 16 by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at hsub
      have hlogx : Real.log x ≤ Real.log 16 + x / 16 - 1 := by linarith
      linarith [log_16_lt_three]
    have hx_split : 8 * Real.log (2 * Real.sqrt T / α) =
        8 * Real.log (2 / (Δ * α)) + 4 * Real.log x := by
      rw [hlog_split]; ring
    linarith
  have hwidth_lt : Real.sqrt (2 * Real.log (2 * Real.sqrt T / α) / T) < Δ / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    rw [div_pow, div_lt_div_iff₀ hT_pos (by norm_num)]
    linarith
  intro s hs
  have hdist : |s - θ₀| < Δ / 2 :=
    (diam_le_of_mem_ktBettingCS hα0 hT_ge1 hX hs hmem).trans_lt hwidth_lt
  rw [abs_sub_lt_iff] at hdist
  exact ⟨by linarith, by linarith⟩

end RegretAndWidth

/-! ### Section 4: Section 4.3 proof errata counterexamples -/

section Counterexamples

private lemma five_eighths_lt_log_two : (5 / 8 : ℝ) < Real.log 2 := by
  have hexp5 : Real.exp 5 < 2 ^ 8 := by
    have he := Real.exp_one_lt_d9
    have hp : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    have he2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith
    have he4 : Real.exp 1 ^ 4 < 2.72 ^ 4 := by nlinarith [sq_nonneg (Real.exp 1)]
    have he5 : Real.exp 1 ^ 5 < 2 ^ 8 := by nlinarith
    simpa [← Real.exp_nat_mul] using he5
  have hexp_pow : Real.exp (5 / 8) ^ 8 < (2 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (5 / 8) = 5 by norm_num]
    exact hexp5
  have hexp : Real.exp (5 / 8) < 2 := lt_of_pow_lt_pow_left₀ 8 (by norm_num) hexp_pow
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private lemma coinRegret_ge_two_of_opt_two {c : ℕ → ℝ} {lam₀ : ℝ}
    (hopt : coinOptimalWealth (1 / 2) (1 - 1 / 2) c 1 = 2) (hstep : 1 + lam₀ * c 0 ≤ 1) :
    (2 : ℝ≥0∞) ≤ coinRegret (1 / 2) (1 - 1 / 2) (fun _ ↦ (lam₀ : EReal)) c 1 := by
  have hw_eq : coinWealth (fun _ ↦ (lam₀ : EReal)) c 1 = ENNReal.ofReal (1 + lam₀ * c 0) := by
    rw [coinWealth_succ, coinWealth_zero, one_mul, coinFactor_coe]
  have hw_le : coinWealth (fun _ ↦ (lam₀ : EReal)) c 1 ≤ 1 := by
    rw [hw_eq]
    simpa using ENNReal.ofReal_le_ofReal hstep
  by_cases hw0 : coinWealth (fun _ ↦ (lam₀ : EReal)) c 1 = 0
  · rw [coinRegret_def, hopt, hw0]
    simp [ENNReal.div_zero]
  · have hw_ne_top : coinWealth (fun _ ↦ (lam₀ : EReal)) c 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hw_le
    rw [coinRegret_eq_div_of_ne hw0 hw_ne_top, hopt]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hw0) (Or.inl hw_ne_top)).mpr
      (by simpa using mul_le_mul_right hw_le 2)

private lemma coinOptimalWealth_half_one :
    coinOptimalWealth (1 / 2) (1 - 1 / 2) (fun _ : ℕ ↦ (1 : ℝ) - 1 / 2) 1 = 2 := by
  rw [coinOptimalWealth_eq_iSup_ktIntegrand (by norm_num) (by norm_num)
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (le_iSup₂_of_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩ ?_)
  · rw [ktIntegrand_def, Finset.prod_range_one]
    have hval : p * (1 + ((1 : ℝ) - 1 / 2) / (1 / 2)) +
        (1 - p) * (1 - ((1 : ℝ) - 1 / 2) / (1 - 1 / 2)) = 2 * p := by ring
    rw [hval]
    have hle : ENNReal.ofReal (2 * p) ≤ ENNReal.ofReal 2 :=
      ENNReal.ofReal_le_ofReal (by linarith [hp.2])
    simpa using hle
  · rw [ktIntegrand_def, Finset.prod_range_one]
    norm_num

private lemma coinOptimalWealth_half_zero :
    coinOptimalWealth (1 / 2) (1 - 1 / 2) (fun _ : ℕ ↦ (0 : ℝ) - 1 / 2) 1 = 2 := by
  rw [coinOptimalWealth_eq_iSup_ktIntegrand (by norm_num) (by norm_num)
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, zero_le_one⟩ ?_)
  · rw [ktIntegrand_def, Finset.prod_range_one]
    have hval : p * (1 + ((0 : ℝ) - 1 / 2) / (1 / 2)) +
        (1 - p) * (1 - ((0 : ℝ) - 1 / 2) / (1 - 1 / 2)) = 2 * (1 - p) := by ring
    rw [hval]
    have hle : ENNReal.ofReal (2 * (1 - p)) ≤ ENNReal.ofReal 2 :=
      ENNReal.ofReal_le_ofReal (by linarith [hp.1])
    simpa using hle
  · rw [ktIntegrand_def, Finset.prod_range_one]
    norm_num

/-- **Counterexample to `log (1 + x) ≥ x - x^2 / 2` on negative betting increments**: for candidate
mean `s = 1 / 2`, `[0, 1]`-observation `x = 0`, and admissible betting fraction `lam = 1 ∈ [-2, 2]`,
the betting increment `lam * (x - s) = -1 / 2` satisfies `1 + (-1 / 2) = 1 / 2 > 0` while
`Real.log (1 + (-1 / 2)) = -Real.log 2 < -5 / 8 = (-1 / 2) - (-1 / 2) ^ 2 / 2`. -/
theorem exists_betting_log_quadratic_counterexample :
    ∃ (s x lam : ℝ),
      s ∈ Set.Ioo (0 : ℝ) 1 ∧
      x ∈ Set.Icc (0 : ℝ) 1 ∧
      (lam : EReal) ∈ coinBetDomain s (1 - s) ∧
      0 < 1 + lam * (x - s) ∧
      lam * (x - s) < 0 ∧
      Real.log (1 + lam * (x - s)) <
        lam * (x - s) - (lam * (x - s)) ^ 2 / 2 := by
  refine ⟨1 / 2, 0, 1, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩, ?_,
    by norm_num, by norm_num, ?_⟩
  · rw [mem_coinBetDomain_iff_of_pos (by norm_num) (by norm_num)]
    refine ⟨1, rfl, ?_⟩
    norm_num
  · have hlog_half : Real.log (1 + (1 : ℝ) * (0 - 1 / 2)) = -Real.log 2 := by
      rw [show (1 : ℝ) + (1 : ℝ) * (0 - 1 / 2) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hlog_half]
    linarith [five_eighths_lt_log_two]

/-- **Universal `n = 1` counterexample to the `2 log n` regret bound**: at `s = 1 / 2` and
horizon `n = 1` (where `2 * Real.log (1 : ℕ) = 0`), every admissible initial stake
`lam₀ ∈ Set.Icc (-2 : ℝ) 2` faces a `[0, 1]`-valued outcome `x ∈ ({0, 1} : Set ℝ)` where optimal
constant-bet wealth equals `2`, the round-1 factor is at most `1`, the multiplicative regret is at
least `2 > 1 = ENNReal.ofReal (Real.exp (2 * Real.log 1))`, and whenever `0 < 1 + lam₀ * (x - s)`
the logarithmic regret is at least `Real.log 2 > 0 = 2 * Real.log (1 : ℕ)`. -/
theorem forall_predictable_bet_regret_at_one_gt_two_log_one :
    ∀ lam₀ : ℝ, lam₀ ∈ Set.Icc (-2 : ℝ) 2 →
      ∃ x ∈ ({0, 1} : Set ℝ),
        x ∈ Set.Icc (0 : ℝ) 1 ∧
        coinOptimalWealth (1 / 2) (1 - 1 / 2) (fun _ ↦ x - 1 / 2) 1 = 2 ∧
        coinFactor (lam₀ : EReal) (x - 1 / 2) ≤ 1 ∧
        ENNReal.ofReal (Real.exp (2 * Real.log ((1 : ℕ) : ℝ))) < (2 : ℝ≥0∞) ∧
        (2 : ℝ≥0∞) ≤ coinRegret (1 / 2) (1 - 1 / 2) (fun _ ↦ (lam₀ : EReal))
          (fun _ ↦ x - 1 / 2) 1 ∧
        (0 < 1 + lam₀ * (x - 1 / 2) →
          2 * Real.log ((1 : ℕ) : ℝ) < Real.log 2 - Real.log (1 + lam₀ * (x - 1 / 2))) := by
  intro lam₀ _
  have h1lt2 : ENNReal.ofReal (Real.exp (2 * Real.log ((1 : ℕ) : ℝ))) < (2 : ℝ≥0∞) := by
    simp
  have hlog2 : 0 < Real.log 2 := by linarith [five_eighths_lt_log_two]
  by_cases hsign : lam₀ ≤ 0
  · refine ⟨1, Or.inr rfl, ⟨zero_le_one, le_rfl⟩, coinOptimalWealth_half_one, ?_, h1lt2, ?_, ?_⟩
    · rw [coinFactor_coe]
      simpa using ENNReal.ofReal_le_ofReal (show 1 + lam₀ * (1 - 1 / 2) ≤ 1 by linarith)
    · exact coinRegret_ge_two_of_opt_two coinOptimalWealth_half_one (by linarith)
    · intro hpos
      have hlog_le : Real.log (1 + lam₀ * (1 - 1 / 2)) ≤ 0 :=
        Real.log_nonpos hpos.le (by linarith)
      simp only [Nat.cast_one, Real.log_one, mul_zero]
      linarith
  · have hpos_lam : 0 < lam₀ := lt_of_not_ge hsign
    refine ⟨0, Or.inl rfl, ⟨le_rfl, zero_le_one⟩, coinOptimalWealth_half_zero, ?_, h1lt2, ?_, ?_⟩
    · rw [coinFactor_coe]
      simpa using ENNReal.ofReal_le_ofReal (show 1 + lam₀ * (0 - 1 / 2) ≤ 1 by linarith)
    · exact coinRegret_ge_two_of_opt_two coinOptimalWealth_half_zero (by linarith)
    · intro hpos
      have hlog_le : Real.log (1 + lam₀ * (0 - 1 / 2)) ≤ 0 :=
        Real.log_nonpos hpos.le (by linarith)
      simp only [Nat.cast_one, Real.log_one, mul_zero]
      linarith

/-- **Concrete KT-wealth `n = 1` counterexample to the `2 log n` regret bound**: on
`X k ω = ω k` and `ω = fun _ ↦ 1`, at `s = 1 / 2` and `n = 1`, `ktBettingWealth X 0 (1 / 2) 1 ω = 1`
while `coinOptimalWealth (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1 = 2`, so the KT
forecaster suffers multiplicative regret `2 > 1 = ENNReal.ofReal (Real.exp (2 * Real.log 1))`
and positive logarithmic regret `Real.log 2 > 0 = 2 * Real.log (1 : ℕ)`. -/
theorem exists_ktBettingWealth_regret_at_one_gt_two_log_one :
    ∃ (X : ℕ → (ℕ → ℝ) → ℝ) (ω : ℕ → ℝ),
      (∀ k, X k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ktBettingWealth X 0 (1 / 2) 1 ω = 1 ∧
      coinOptimalWealth (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1 = 2 ∧
      ktRegret (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1 = 2 ∧
      ENNReal.ofReal (Real.exp (2 * Real.log ((1 : ℕ) : ℝ))) <
        ktRegret (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1 ∧
      2 * Real.log ((1 : ℕ) : ℝ) <
        Real.log (coinOptimalWealth (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1).toReal -
          Real.log (ktBettingWealth X 0 (1 / 2) 1 ω).toReal := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let ω : ℕ → ℝ := fun _ ↦ 1
  have hbet0 : ktBetFraction (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 0 = 0 := by
    rw [ktBetFraction_of_ne_zero (by norm_num) (by norm_num), ktMixtureProb_zero]
    norm_num
  have hwealth1 : ktBettingWealth X 0 (1 / 2) 1 ω = 1 := by
    rw [ktBettingWealth_of_lt X Nat.zero_lt_one, Nat.sub_zero, ktWealth_def, coinWealth_succ,
      coinWealth_zero, one_mul]
    simp only [X, ω, zero_add, hbet0, coinFactor_zero_left]
  have hktw1 : ktWealth (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1 = 1 := by
    simpa [ktBettingWealth_of_lt X Nat.zero_lt_one] using hwealth1
  have hreg2 : ktRegret (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1 = 2 := by
    rw [ktRegret_def, coinRegret_eq_div_of_ne
      (by rw [← ktWealth_def, hktw1]; exact one_ne_zero)
      (by rw [← ktWealth_def, hktw1]; exact ENNReal.one_ne_top)]
    have hopt2 : coinOptimalWealth (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1 = 2 := by
      simpa [X, ω] using coinOptimalWealth_half_one
    rw [hopt2, ← ktWealth_def, hktw1, div_one]
  refine ⟨X, ω, fun _ ↦ ⟨zero_le_one, le_rfl⟩, hwealth1, ?_, hreg2, ?_, ?_⟩
  · simpa [X, ω] using coinOptimalWealth_half_one
  · rw [hreg2]
    simp
  · have hopt2 : coinOptimalWealth (1 / 2) (1 - 1 / 2) (fun t ↦ X t ω - 1 / 2) 1 = 2 := by
      simpa [X, ω] using coinOptimalWealth_half_one
    rw [hopt2, hwealth1]
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_one, Real.log_one, sub_zero, Nat.cast_one,
      mul_zero]
    linarith [five_eighths_lt_log_two]

end Counterexamples

end Papers.arxiv_2309_09111
