module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.LowerBounds.Common

/-!
# Comparison of Identityless and Identity-Based Lower Bounds (`lemma:comparison_of_LB`)

This module proves the strict rate comparison (`comparison_of_LB_rates`), strict sample-complexity
lower-bound comparison (`comparison_of_LB_bounds`), and ratio inequality (`comparison_of_LB_ratio`)
between identityless and identity-based sampling.

## Main declarations

- `comparison_of_LB_rates`: `g*(p) < log ((N - d₁ + d₀) / N) < log ((N - d₁ + d₀ + 1) / N)`.
- `comparison_of_LB_bounds`: strict ordering of the information-theoretic sample-complexity lower
  bounds for `δ ∈ Set.Ioo 0 (5 / 12)`.
- `comparison_of_LB_bounds_eq_zero`, `comparison_of_LB_bounds_reverse`,
  `erratum_comparison_of_LB_bounds`: equality at `δ = 5 / 12`, strict reversal on
  `δ ∈ Set.Ioo (5 / 12) 1`, and concrete counterexample on `examplePartitionI1` at `δ = 1 / 2`.
- `comparison_of_LB_ratio`: `(p₀ + p₁) * log 2 / (p₀ - p₁) < log ((N - d₁ + d₀) / N) / g*(p) <
  log ((N - d₁ + d₀ + 1) / N) / g*(p)`.

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`):

- `\label{lemma:comparison_of_LB}` and `\label{eq:lbs_ratio}`: `comparison_of_LB_rates`,
  `comparison_of_LB_bounds`, `comparison_of_LB_bounds_eq_zero`,
  `comparison_of_LB_bounds_reverse`, `erratum_comparison_of_LB_bounds`, `comparison_of_LB_ratio`.

## Formalization notes

Lemma 4.2 (`\label{lemma:comparison_of_LB}`) states the strict inequality between the Lemma 3.1
and Lemma 4.1 expected stopping-time lower bounds under the standing domain `δ ∈ (0, 1)`, whereas
the shared numerator `log (1 / (2.4 * δ))` is zero at `δ = 5 / 12` and negative on `(5 / 12, 1)`,
reversing the inequality (`erratum_comparison_of_LB_bounds`); `comparison_of_LB_bounds` proves the
sharp `δ ∈ Set.Ioo 0 (5 / 12)` repair (Item 5 of `README.md#formalization-notes`).
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2309_12687

section Comparison

private lemma gStar_lt_mul_log_two {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) :
    gStar hK d.prob < (d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) * Real.log 2 := by
  obtain ⟨hp0, hp1, hp10⟩ := ordered_top_two_probs hK hd
  set p₀ := d.prob ⟨0, by omega⟩
  set p₁ := d.prob ⟨1, by omega⟩
  have hsum : 0 < p₀ + p₁ := add_pos hp0 hp1
  have hdiff : 0 < p₀ - p₁ := sub_pos.mpr hp10
  have hdecomp : gStar hK d.prob =
      (p₀ - p₁) * Real.log (2 * p₀ / (p₀ + p₁)) +
        p₁ * Real.log (4 * p₀ * p₁ / (p₀ + p₁) ^ 2) := by
    rw [gStar_eq_sum_log hK d]
    have hlog1 : p₀ / ((p₀ + p₁) / 2) = 2 * p₀ / (p₀ + p₁) := by field_simp [hsum.ne']
    have hlog2 : p₁ / ((p₀ + p₁) / 2) = 2 * p₁ / (p₀ + p₁) := by field_simp [hsum.ne']
    have hlog_mul : Real.log (4 * p₀ * p₁ / (p₀ + p₁) ^ 2) =
        Real.log (2 * p₀ / (p₀ + p₁)) + Real.log (2 * p₁ / (p₀ + p₁)) := by
      rw [← Real.log_mul (div_pos (by positivity) hsum).ne' (div_pos (by positivity) hsum).ne']
      congr 1; field_simp [hsum.ne']; ring
    rw [hlog1, hlog2, hlog_mul]
    ring
  have h1 : Real.log (2 * p₀ / (p₀ + p₁)) < Real.log 2 := by
    refine Real.log_lt_log (div_pos (by positivity) hsum) ?_
    rw [div_lt_iff₀ hsum]
    linarith
  have h2 : Real.log (4 * p₀ * p₁ / (p₀ + p₁) ^ 2) < 0 := by
    rw [← Real.log_one]
    refine Real.log_lt_log (div_pos (by positivity) (sq_pos_of_pos hsum)) ?_
    rw [div_lt_one (sq_pos_of_pos hsum)]
    nlinarith [sq_pos_of_pos hdiff]
  rw [hdecomp]
  linarith [mul_lt_mul_of_pos_left h1 hdiff, mul_neg_of_pos_of_neg hp1 h2]

private lemma mul_log_two_lt_log_rate {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) :
    (d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) * Real.log 2 <
      Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
        (d.totalSize : ℝ)) := by
  have : NeZero K := ⟨by omega⟩
  obtain ⟨hp0, hp1, hp10⟩ := ordered_top_two_probs hK hd
  set p₀ := d.prob ⟨0, by omega⟩
  set p₁ := d.prob ⟨1, by omega⟩
  have hp0_lt1 : p₀ < 1 := d.prob_lt_one hK _
  let α : ℝ := p₀ - p₁
  have hα0 : 0 < α := sub_pos.mpr hp10
  have hα1 : 0 < 1 - α := by linarith
  have hconc := strictConcaveOn_log_Ioi.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num) hα1 hα0 (by ring)
  have hratio : (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
      (d.totalSize : ℝ)) = (1 - α) • (1 : ℝ) + α • (2 : ℝ) := by
    have hN : (d.totalSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.totalSize_pos.ne'
    have hle : d.sizes ⟨1, by omega⟩ ≤ d.totalSize := (d.sizes_lt_totalSize hK _).le
    have hp₀_eq : (d.totalSize : ℝ) * p₀ = (d.sizes ⟨0, by omega⟩ : ℝ) := by
      simp [p₀, CommunityPartition.prob_def, mul_div_cancel₀ _ hN]
    have hp₁_eq : (d.totalSize : ℝ) * p₁ = (d.sizes ⟨1, by omega⟩ : ℝ) := by
      simp [p₁, CommunityPartition.prob_def, mul_div_cancel₀ _ hN]
    rw [div_eq_iff hN, Nat.cast_add, Nat.cast_sub hle]
    simp only [α, smul_eq_mul]
    calc (d.totalSize : ℝ) - (d.sizes ⟨1, by omega⟩ : ℝ) + (d.sizes ⟨0, by omega⟩ : ℝ)
        = (d.totalSize : ℝ) + (d.totalSize : ℝ) * p₀ - (d.totalSize : ℝ) * p₁ := by
          linarith [hp₀_eq, hp₁_eq]
      _ = ((1 - (p₀ - p₁)) * 1 + (p₀ - p₁) * 2) * (d.totalSize : ℝ) := by ring
  rw [hratio]
  simpa [smul_eq_mul, Real.log_one] using hconc

/-- **Comparison of information rates (`lemma:comparison_of_LB`).**
For any ordered partition `d` with `2 ≤ K`, `g*(p) < log ((N - d₁ + d₀) / N)` and
`log ((N - d₁ + d₀) / N) < log ((N - d₁ + d₀ + 1) / N)`. -/
theorem comparison_of_LB_rates {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) :
    gStar hK d.prob <
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)) ∧
      Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)) <
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (d.totalSize : ℝ)) := by
  have : NeZero K := ⟨by omega⟩
  have hN_pos : 0 < (d.totalSize : ℝ) := Nat.cast_pos.mpr d.totalSize_pos
  have hlt1 : d.sizes ⟨1, by omega⟩ < d.sizes ⟨0, by omega⟩ := hd.sizes_one_lt_zero hK
  have hltN : d.sizes ⟨1, by omega⟩ < d.totalSize := d.sizes_lt_totalSize hK _
  refine ⟨(gStar_lt_mul_log_two hK hd).trans (mul_log_two_lt_log_rate hK hd), ?_⟩
  refine Real.log_lt_log (div_pos (Nat.cast_pos.mpr (by omega)) hN_pos) ?_
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hN_pos

/-- **Strict comparison of sample-complexity lower bounds (`lemma:comparison_of_LB`).**
For any ordered partition `d` with `2 ≤ K` and `δ ∈ Set.Ioo 0 (5 / 12)`, the identity-based
lower bound is strictly smaller than the asymptotic intermediate bound and strictly smaller than
the identityless lower bound. -/
theorem comparison_of_LB_bounds {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (5 / 12)) :
    Real.log (1 / (2.4 * δ)) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (d.totalSize : ℝ)) <
      Real.log (1 / (2.4 * δ)) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)) ∧
    Real.log (1 / (2.4 * δ)) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)) <
      Real.log (1 / (2.4 * δ)) / gStar hK d.prob := by
  obtain ⟨hr1, hr2⟩ := comparison_of_LB_rates hK hd
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  have hlog_pos : 0 < Real.log (1 / (2.4 * δ)) := by
    refine Real.log_pos ((one_lt_div (by linarith [hδ.1])).mpr ?_)
    linarith [hδ.2]
  exact ⟨div_lt_div_of_pos_left hlog_pos (hg_pos.trans hr1) hr2,
    div_lt_div_of_pos_left hlog_pos hg_pos hr1⟩

/-- **Equality of sample-complexity lower bounds at `δ = 5 / 12` (`lemma:comparison_of_LB`).**
At `δ = 5 / 12 ∈ Set.Ioo 0 1`, `log (1 / (2.4 * δ)) = 0`, so both lower-bound expressions vanish
and Lemma 4.2's strict inequality fails to hold. -/
theorem comparison_of_LB_bounds_eq_zero {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) :
    Real.log (1 / (2.4 * (5 / 12 : ℝ))) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (d.totalSize : ℝ)) = 0 ∧
    Real.log (1 / (2.4 * (5 / 12 : ℝ))) / gStar hK d.prob = 0 := by
  have h1 : (1 : ℝ) / (2.4 * (5 / 12 : ℝ)) = 1 := by norm_num
  simp [h1]

/-- **Strict reversal of sample-complexity lower bounds on `(5 / 12, 1)`.**
For any ordered partition `d` with `2 ≤ K` and `δ ∈ Set.Ioo (5 / 12) 1`,
`log (1 / (2.4 * δ)) < 0`, so the identityless lower-bound expression from Lemma 3.1 is
strictly smaller than the intermediate and identity-based lower-bound expressions from
Lemma 4.1. -/
theorem comparison_of_LB_bounds_reverse {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {δ : ℝ} (hδ : δ ∈ Set.Ioo (5 / 12 : ℝ) 1) :
    Real.log (1 / (2.4 * δ)) / gStar hK d.prob <
      Real.log (1 / (2.4 * δ)) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)) ∧
    Real.log (1 / (2.4 * δ)) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)) <
      Real.log (1 / (2.4 * δ)) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (d.totalSize : ℝ)) := by
  obtain ⟨hr1, hr2⟩ := comparison_of_LB_rates hK hd
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  have hδ_pos : 0 < δ := by linarith [hδ.1]
  have hlog_neg : Real.log (1 / (2.4 * δ)) < 0 := by
    refine Real.log_neg (div_pos one_pos (by positivity)) ?_
    rw [div_lt_one (by positivity)]
    linarith [hδ.1]
  have hdiv {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      Real.log (1 / (2.4 * δ)) / a < Real.log (1 / (2.4 * δ)) / b := by
    have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ ha hab
    simpa only [div_eq_mul_inv] using mul_lt_mul_of_neg_left hinv hlog_neg
  exact ⟨hdiv hg_pos hr1, hdiv (hg_pos.trans hr1) hr2⟩

/-- **Counterexample to Lemma 4.2's unrestricted `δ ∈ (0, 1)` bound comparison.**
On the paper's benchmark instance `examplePartitionI1` (`K = 5`, `[20, 12, 8, 5, 5]`, `N = 50`)
at `δ = 1 / 2 ∈ Set.Ioo 0 1`, all standing assumptions hold (`IsOrdered examplePartitionI1`),
yet Lemma 3.1's identityless lower-bound expression is strictly smaller than Lemma 4.1's
identity-based lower-bound expression. -/
theorem erratum_comparison_of_LB_bounds :
    IsOrdered examplePartitionI1 ∧
    (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
    Real.log (1 / (2.4 * (1 / 2 : ℝ))) / gStar (by decide : 2 ≤ 5) examplePartitionI1.prob <
      Real.log (1 / (2.4 * (1 / 2 : ℝ))) /
        Real.log (((examplePartitionI1.totalSize - examplePartitionI1.sizes 1 +
            examplePartitionI1.sizes 0 + 1 : ℕ) : ℝ) /
          (examplePartitionI1.totalSize : ℝ)) := by
  refine ⟨examplePartitionI1_ordered, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hrev := comparison_of_LB_bounds_reverse (by decide : 2 ≤ 5) examplePartitionI1_ordered
    (δ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  exact hrev.1.trans hrev.2

/-- **Ratio comparison of lower bounds (`\label{eq:lbs_ratio}`).**
For any ordered partition `d` with `2 ≤ K`,
`(p₀ + p₁) * log 2 / (p₀ - p₁) < log ((N - d₁ + d₀) / N) / g*(p)`
`< log ((N - d₁ + d₀ + 1) / N) / g*(p)`. -/
theorem comparison_of_LB_ratio {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) :
    (d.prob ⟨0, by omega⟩ + d.prob ⟨1, by omega⟩) * Real.log 2 /
        (d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) <
      Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)) / gStar hK d.prob ∧
    Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
        (d.totalSize : ℝ)) / gStar hK d.prob <
      Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (d.totalSize : ℝ)) / gStar hK d.prob := by
  obtain ⟨hp0, hp1, hp10⟩ := ordered_top_two_probs hK hd
  set p₀ := d.prob ⟨0, by omega⟩
  set p₁ := d.prob ⟨1, by omega⟩
  have hsum : 0 < p₀ + p₁ := add_pos hp0 hp1
  have hdiff : 0 < p₀ - p₁ := sub_pos.mpr hp10
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  have hg_ub : gStar hK d.prob < (p₀ - p₁) ^ 2 / (p₀ + p₁) := by
    rw [gStar_eq_sum_log hK d]
    have hlog1 : Real.log (p₀ / ((p₀ + p₁) / 2)) < p₀ / ((p₀ + p₁) / 2) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hp0 (half_pos hsum)) (by
        intro h
        have : 2 * p₀ = p₀ + p₁ := by field_simp [hsum.ne'] at h; linarith
        linarith)
    have hlog2 : Real.log (p₁ / ((p₀ + p₁) / 2)) < p₁ / ((p₀ + p₁) / 2) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hp1 (half_pos hsum)) (by
        intro h
        have : 2 * p₁ = p₀ + p₁ := by field_simp [hsum.ne'] at h; linarith
        linarith)
    have hsum_lt := add_lt_add (mul_lt_mul_of_pos_left hlog1 hp0)
      (mul_lt_mul_of_pos_left hlog2 hp1)
    have hEq : p₀ * (p₀ / ((p₀ + p₁) / 2) - 1) + p₁ * (p₁ / ((p₀ + p₁) / 2) - 1) =
        (p₀ - p₁) ^ 2 / (p₀ + p₁) := by
      field_simp [hsum.ne']; ring
    exact hsum_lt.trans_eq hEq
  have hnum_lt := mul_log_two_lt_log_rate hK hd
  have hrew : (p₀ + p₁) * Real.log 2 / (p₀ - p₁) =
      ((p₀ - p₁) * Real.log 2) / ((p₀ - p₁) ^ 2 / (p₀ + p₁)) := by
    field_simp [hdiff.ne', hsum.ne']
  have hfirst : (p₀ + p₁) * Real.log 2 / (p₀ - p₁) <
      Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
        (d.totalSize : ℝ)) / gStar hK d.prob := by
    rw [hrew, div_lt_div_iff₀ (div_pos (sq_pos_of_pos hdiff) hsum) hg_pos]
    have hlhs_pos : 0 ≤ (p₀ - p₁) * Real.log 2 :=
      mul_nonneg hdiff.le (Real.log_nonneg one_le_two)
    calc (p₀ - p₁) * Real.log 2 * gStar hK d.prob
        ≤ (p₀ - p₁) * Real.log 2 * ((p₀ - p₁) ^ 2 / (p₀ + p₁)) :=
          mul_le_mul_of_nonneg_left hg_ub.le hlhs_pos
      _ < Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
            (d.totalSize : ℝ)) * ((p₀ - p₁) ^ 2 / (p₀ + p₁)) :=
          mul_lt_mul_of_pos_right hnum_lt (div_pos (sq_pos_of_pos hdiff) hsum)
  have hsecond := div_lt_div_of_pos_right (comparison_of_LB_rates hK hd).2 hg_pos
  exact ⟨hfirst, hsecond⟩

end Comparison

end Papers.arxiv_2309_12687
