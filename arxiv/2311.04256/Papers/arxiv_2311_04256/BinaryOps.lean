module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng
   Cheng, Tongbin Yang, "Foundational theories of hesitant fuzzy sets and families of hesitant
   fuzzy sets", arXiv:2311.04256, https://arxiv.org/abs/2311.04256. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Foundational theories of hesitant fuzzy sets and families of hesitant fuzzy sets
- Authors: Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- Source: arXiv:2311.04256 (v1), https://arxiv.org/abs/2311.04256
- Copyright: Copyright © 2023–2025 Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided as-is without warranties; see Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Adaptation is not endorsed by the original authors or licensors.
-/

public import Papers.arxiv_2311_04256.Foundations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary Intersection and Union of Hesitant Fuzzy Sets

This module formalizes Section 2.3 (`A.tex:336-576`) of `arXiv:2311.04256v1` strictly inside
`namespace Papers.arxiv_2311_04256`, establishing how the six inclusion relations (`⊂_p`, `⊂_a`,
`⊂_m`, `⊂_s`, `⊂_t`, `⊂_n`) and their disjunction `⊂_{sot}` behave under binary intersection
and union of two hesitant fuzzy sets, together with all examples and counterexamples in Section 2.3.

## Main declarations

- `pro2_9`: Proposition 2.13, `⊂_p` laws for `A₁ ∩ A₂` and `A₁ ∪ A₂`.
- `pro2_10`: Proposition 2.14, `⊂_a` laws for `A₁ ∩ A₂` and `A₁ ∪ A₂`.
- `pro3`: Proposition 2.15, `⊂_m` laws for `A ∩ B` and `A ∪ B`.
- `exam2_12`: Example 2.16, concrete `⊂_m` behavior of intersection and union.
- `pro1` and `pro1_prime`: Propositions 2.17 and 2.17', `⊂_s`/`⊂_t` (`⊂_{sot}`)
  laws for `A₁ ∪ A₂` and `A₁ ∩ A₂`.
- `pro1nw` and `pro1nw_prime`: Propositions 2.18 and 2.18',
  `A ⊂_{sot} A ∩ B` under `A ⊂_* B`.
- `exam2_19`: Example 2.19, non-inclusion of `A ∩ B` in `A` or `B` under `⊂_s` and `⊂_t`.
- `pro2_15` and `exam2_21`: Proposition 2.20 and Example 2.21 for `⊂_n`.

## Source correspondence

- `\label{pro2.9}` (`A.tex:346-357`) → `pro2_9`
  (`pro2_9_1_left`, `pro2_9_1_right`, `pro2_9_2_left`, `pro2_9_2_right`, `pro2_9_3`)
- Proposition 2.14 (`A.tex:359-370`) → `pro2_10`
  (`pro2_10_1_left`, `pro2_10_1_right`, `pro2_10_2_left`, `pro2_10_2_right`, `pro2_10_3`)
- `\label{pro3}` (`A.tex:372-459`) → `pro3` (`pro3_1`–`pro3_5`)
- `\label{exam2.12}` (`A.tex:461-479`) → `Exam212U`, `exam212A`, `exam212B`, `exam2_12`
  (`exam2_12_1`–`exam2_12_5`, `exam2_12_not_inter_subsetM`)
- `\label{pro1}` (`A.tex:482-509`) → `pro1`, `pro1_prime`
- `\label{pro1nw}` (`A.tex:512-548`) → `pro1nw`, `pro1nw_prime`
- Example 2.19 (`A.tex:552-558`) → `Exam219U`, `exam219A`, `exam219B`, `exam2_19`
- `\label{pro2.15}` (`A.tex:560-569`) → `pro2_15` (`pro2_15_1`–`pro2_15_3`)
- Example 2.21 (`A.tex:571-574`) → `exam221A`, `exam221B`, `exam2_21`
-/

public section

namespace Papers.arxiv_2311_04256

open scoped HesitantFuzzySet

variable {U : Type*}

/-! ### Section 2.3: Binary Operations under `⊂_a` and `⊂_p` (Propositions 2.13–2.14) -/

/-- Part (1, `i = 1`) of Proposition 2.14: `A₁ ∩ A₂ ⊂_a A₁`. -/
theorem pro2_10_1_left (A₁ A₂ : HesitantFuzzySet U) : (A₁ ∩ A₂).SubsetA A₁ :=
  fun _ ↦ by simp [HesitantFuzzyElement.subsetA_def]

/-- Part (1, `i = 2`) of Proposition 2.14: `A₁ ∩ A₂ ⊂_a A₂`. -/
theorem pro2_10_1_right (A₁ A₂ : HesitantFuzzySet U) : (A₁ ∩ A₂).SubsetA A₂ :=
  fun _ ↦ by simp [HesitantFuzzyElement.subsetA_def]

/-- Part (2, `i = 1`) of Proposition 2.14: `A₁ ⊂_a A₁ ∪ A₂`. -/
theorem pro2_10_2_left (A₁ A₂ : HesitantFuzzySet U) : A₁.SubsetA (A₁ ∪ A₂) :=
  fun _ ↦ by simp [HesitantFuzzyElement.subsetA_def]

/-- Part (2, `i = 2`) of Proposition 2.14: `A₂ ⊂_a A₁ ∪ A₂`. -/
theorem pro2_10_2_right (A₁ A₂ : HesitantFuzzySet U) : A₂.SubsetA (A₁ ∪ A₂) :=
  fun _ ↦ by simp [HesitantFuzzyElement.subsetA_def]

/-- Part (3) of Proposition 2.14: `A₁ ∩ A₂ ⊂_a A₁ ∪ A₂`. -/
theorem pro2_10_3 (A₁ A₂ : HesitantFuzzySet U) : (A₁ ∩ A₂).SubsetA (A₁ ∪ A₂) := by
  intro x
  simp only [HesitantFuzzyElement.subsetA_def, HesitantFuzzySet.inter_apply,
    HesitantFuzzySet.union_apply, HesitantFuzzyElement.inter_upperBound,
    HesitantFuzzyElement.union_upperBound, HesitantFuzzyElement.inter_lowerBound,
    HesitantFuzzyElement.union_lowerBound]
  exact ⟨le_trans (min_le_left _ _) (le_max_left _ _),
    le_trans (min_le_left _ _) (le_max_left _ _)⟩

/-- Combined statement of Proposition 2.14: `⊂_a` inclusion laws for intersection and union of
two hesitant fuzzy sets `A₁, A₂ ∈ HF(U)`. -/
theorem pro2_10 (A₁ A₂ : HesitantFuzzySet U) :
    ((A₁ ∩ A₂).SubsetA A₁ ∧ (A₁ ∩ A₂).SubsetA A₂) ∧
      (A₁.SubsetA (A₁ ∪ A₂) ∧ A₂.SubsetA (A₁ ∪ A₂)) ∧ (A₁ ∩ A₂).SubsetA (A₁ ∪ A₂) :=
  ⟨⟨pro2_10_1_left A₁ A₂, pro2_10_1_right A₁ A₂⟩,
    ⟨pro2_10_2_left A₁ A₂, pro2_10_2_right A₁ A₂⟩, pro2_10_3 A₁ A₂⟩

/-- Part (1, `i = 1`) of `\label{pro2.9}`: `A₁ ∩ A₂ ⊂_p A₁`. -/
theorem pro2_9_1_left (A₁ A₂ : HesitantFuzzySet U) : (A₁ ∩ A₂).SubsetP A₁ :=
  pro9ch_1 (pro2_10_1_left A₁ A₂)

/-- Part (1, `i = 2`) of `\label{pro2.9}`: `A₁ ∩ A₂ ⊂_p A₂`. -/
theorem pro2_9_1_right (A₁ A₂ : HesitantFuzzySet U) : (A₁ ∩ A₂).SubsetP A₂ :=
  pro9ch_1 (pro2_10_1_right A₁ A₂)

/-- Part (2, `i = 1`) of `\label{pro2.9}`: `A₁ ⊂_p A₁ ∪ A₂`. -/
theorem pro2_9_2_left (A₁ A₂ : HesitantFuzzySet U) : A₁.SubsetP (A₁ ∪ A₂) :=
  pro9ch_1 (pro2_10_2_left A₁ A₂)

/-- Part (2, `i = 2`) of `\label{pro2.9}`: `A₂ ⊂_p A₁ ∪ A₂`. -/
theorem pro2_9_2_right (A₁ A₂ : HesitantFuzzySet U) : A₂.SubsetP (A₁ ∪ A₂) :=
  pro9ch_1 (pro2_10_2_right A₁ A₂)

/-- Part (3) of `\label{pro2.9}`: `A₁ ∩ A₂ ⊂_p A₁ ∪ A₂`. -/
theorem pro2_9_3 (A₁ A₂ : HesitantFuzzySet U) : (A₁ ∩ A₂).SubsetP (A₁ ∪ A₂) :=
  pro9ch_1 (pro2_10_3 A₁ A₂)

/-- Combined statement of `\label{pro2.9}`: `⊂_p` inclusion laws for intersection and union of
two hesitant fuzzy sets `A₁, A₂ ∈ HF(U)`. -/
theorem pro2_9 (A₁ A₂ : HesitantFuzzySet U) :
    ((A₁ ∩ A₂).SubsetP A₁ ∧ (A₁ ∩ A₂).SubsetP A₂) ∧
      (A₁.SubsetP (A₁ ∪ A₂) ∧ A₂.SubsetP (A₁ ∪ A₂)) ∧ (A₁ ∩ A₂).SubsetP (A₁ ∪ A₂) :=
  ⟨⟨pro2_9_1_left A₁ A₂, pro2_9_1_right A₁ A₂⟩,
    ⟨pro2_9_2_left A₁ A₂, pro2_9_2_right A₁ A₂⟩, pro2_9_3 A₁ A₂⟩

/-! ### Mean-Value Inclusion Laws -/

private lemma multiset_filter_le_mean_le {s : Multiset ℝ} {c : ℝ}
    (hne : s.filter (· ≤ c) ≠ 0) :
    (s.filter (· ≤ c)).sum / ((s.filter (· ≤ c)).card : ℝ) ≤ s.sum / (s.card : ℝ) := by
  set s₁ := s.filter (· ≤ c)
  set s₂ := s.filter (fun x ↦ ¬ x ≤ c)
  have hpart : s₁ + s₂ = s := Multiset.filter_add_not (· ≤ c) s
  have hsum : s.sum = s₁.sum + s₂.sum := by rw [← hpart, Multiset.sum_add]
  have hcard : (s.card : ℝ) = (s₁.card : ℝ) + (s₂.card : ℝ) := by
    exact_mod_cast (by rw [← hpart, Multiset.card_add] : s.card = s₁.card + s₂.card)
  have hs₁ : s₁.sum ≤ (s₁.card : ℝ) * c := by
    simpa [nsmul_eq_mul] using
      Multiset.sum_le_card_nsmul s₁ c (fun _ hx ↦ (Multiset.mem_filter.mp hx).2)
  have hs₂ : (s₂.card : ℝ) * c ≤ s₂.sum := by
    simpa [nsmul_eq_mul] using
      Multiset.card_nsmul_le_sum (s := s₂) (a := c)
        (fun _ hx ↦ le_of_not_ge (Multiset.mem_filter.mp hx).2)
  have hc₁ : (0 : ℝ) < (s₁.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hne)
  have hc₂ : (0 : ℝ) ≤ (s₂.card : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ hc₁ (by linarith), hsum, hcard]
  linarith [mul_le_mul_of_nonneg_right hs₁ hc₂, mul_le_mul_of_nonneg_left hs₂ hc₁.le]

private lemma multiset_mean_le_filter_ge_mean {s : Multiset ℝ} {c : ℝ}
    (hne : s.filter (c ≤ ·) ≠ 0) :
    s.sum / (s.card : ℝ) ≤ (s.filter (c ≤ ·)).sum / ((s.filter (c ≤ ·)).card : ℝ) := by
  set s₁ := s.filter (c ≤ ·)
  set s₂ := s.filter (fun x ↦ ¬ c ≤ x)
  have hpart : s₁ + s₂ = s := Multiset.filter_add_not (c ≤ ·) s
  have hsum : s.sum = s₁.sum + s₂.sum := by rw [← hpart, Multiset.sum_add]
  have hcard : (s.card : ℝ) = (s₁.card : ℝ) + (s₂.card : ℝ) := by
    exact_mod_cast (by rw [← hpart, Multiset.card_add] : s.card = s₁.card + s₂.card)
  have hs₁ : (s₁.card : ℝ) * c ≤ s₁.sum := by
    simpa [nsmul_eq_mul] using
      Multiset.card_nsmul_le_sum (s := s₁) (a := c) (fun _ hx ↦ (Multiset.mem_filter.mp hx).2)
  have hs₂ : s₂.sum ≤ (s₂.card : ℝ) * c := by
    simpa [nsmul_eq_mul] using
      Multiset.sum_le_card_nsmul s₂ c (fun _ hx ↦ le_of_not_ge (Multiset.mem_filter.mp hx).2)
  have hc₁ : (0 : ℝ) < (s₁.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hne)
  have hc₂ : (0 : ℝ) ≤ (s₂.card : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by linarith) hc₁, hsum, hcard]
  linarith [mul_le_mul_of_nonneg_right hs₂ hc₁.le, mul_le_mul_of_nonneg_left hs₁ hc₂]

namespace HesitantFuzzyElement

/-- The mean of `S₁ ∩ S₂` is at most the pooled mean of `S₁.elems + S₂.elems`. -/
theorem inter_mean_le_add_mean (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∩ S₂).mean ≤ (S₁.elems + S₂.elems).sum / ((S₁.elems + S₂.elems).card : ℝ) := by
  simpa [mean_def, card_def, inter_elems] using
    multiset_filter_le_mean_le (s := S₁.elems + S₂.elems)
      (c := min S₁.upperBound S₂.upperBound) (S₁ ∩ S₂).nonempty

/-- The pooled mean of `S₁.elems + S₂.elems` is at most the mean of `S₁ ∪ S₂`. -/
theorem add_mean_le_union_mean (S₁ S₂ : HesitantFuzzyElement) :
    (S₁.elems + S₂.elems).sum / ((S₁.elems + S₂.elems).card : ℝ) ≤ (S₁ ∪ S₂).mean := by
  simpa [mean_def, card_def, union_elems] using
    multiset_mean_le_filter_ge_mean (s := S₁.elems + S₂.elems)
      (c := max S₁.lowerBound S₂.lowerBound) (S₁ ∪ S₂).nonempty

/-- The pooled mean of `S₁.elems + S₂.elems` is at most `max(mean[S₁], mean[S₂])`. -/
theorem add_mean_le_max_mean (S₁ S₂ : HesitantFuzzyElement) :
    (S₁.elems + S₂.elems).sum / ((S₁.elems + S₂.elems).card : ℝ) ≤ max S₁.mean S₂.mean := by
  have hc₁ : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr S₁.card_pos
  have hc₂ : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr S₂.card_pos
  have hsum₁ : S₁.elems.sum = S₁.mean * (S₁.card : ℝ) := by
    rw [mean_def, div_mul_cancel₀ _ hc₁.ne']
  have hsum₂ : S₂.elems.sum = S₂.mean * (S₂.card : ℝ) := by
    rw [mean_def, div_mul_cancel₀ _ hc₂.ne']
  have hcard : ((S₁.elems + S₂.elems).card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    simp [card_def]
  rw [Multiset.sum_add, hcard, div_le_iff₀ (by linarith), hsum₁, hsum₂]
  linarith [mul_le_mul_of_nonneg_right (le_max_left S₁.mean S₂.mean) hc₁.le,
    mul_le_mul_of_nonneg_right (le_max_right S₁.mean S₂.mean) hc₂.le]

/-- `min(mean[S₁], mean[S₂])` is at most the pooled mean of `S₁.elems + S₂.elems`. -/
theorem min_mean_le_add_mean (S₁ S₂ : HesitantFuzzyElement) :
    min S₁.mean S₂.mean ≤ (S₁.elems + S₂.elems).sum / ((S₁.elems + S₂.elems).card : ℝ) := by
  have hc₁ : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr S₁.card_pos
  have hc₂ : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr S₂.card_pos
  have hsum₁ : S₁.elems.sum = S₁.mean * (S₁.card : ℝ) := by
    rw [mean_def, div_mul_cancel₀ _ hc₁.ne']
  have hsum₂ : S₂.elems.sum = S₂.mean * (S₂.card : ℝ) := by
    rw [mean_def, div_mul_cancel₀ _ hc₂.ne']
  have hcard : ((S₁.elems + S₂.elems).card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    simp [card_def]
  rw [Multiset.sum_add, hcard, le_div_iff₀ (by linarith), hsum₁, hsum₂]
  linarith [mul_le_mul_of_nonneg_right (min_le_left S₁.mean S₂.mean) hc₁.le,
    mul_le_mul_of_nonneg_right (min_le_right S₁.mean S₂.mean) hc₂.le]

end HesitantFuzzyElement

/-- Part (1) of `\label{pro3}`: for `x ∈ U` and `A, B ∈ HF(U)`, at least one of
`(A ∩ B)(x) ⊂_m A(x)` and `(A ∩ B)(x) ⊂_m B(x)` holds. -/
theorem pro3_1 (A B : HesitantFuzzySet U) (x : U) :
    ((A ∩ B) x).SubsetM (A x) ∨ ((A ∩ B) x).SubsetM (B x) :=
  le_max_iff.mp (le_trans (HesitantFuzzyElement.inter_mean_le_add_mean (A x) (B x))
    (HesitantFuzzyElement.add_mean_le_max_mean (A x) (B x)))

/-- Part (2) of `\label{pro3}`: for `x ∈ U` and `A, B ∈ HF(U)`, at least one of
`A(x) ⊂_m (A ∪ B)(x)` and `B(x) ⊂_m (A ∪ B)(x)` holds. -/
theorem pro3_2 (A B : HesitantFuzzySet U) (x : U) :
    (A x).SubsetM ((A ∪ B) x) ∨ (B x).SubsetM ((A ∪ B) x) :=
  min_le_iff.mp (le_trans (HesitantFuzzyElement.min_mean_le_add_mean (A x) (B x))
    (HesitantFuzzyElement.add_mean_le_union_mean (A x) (B x)))

/-- Part (3) of `\label{pro3}`: for `A, B ∈ HF(U)`, `A ∩ B ⊂_m A ∪ B`. -/
theorem pro3_3 (A B : HesitantFuzzySet U) : (A ∩ B).SubsetM (A ∪ B) := fun x ↦
  le_trans (HesitantFuzzyElement.inter_mean_le_add_mean (A x) (B x))
    (HesitantFuzzyElement.add_mean_le_union_mean (A x) (B x))

/-- Part (4) of `\label{pro3}`: if `A ⊂_m B`, then `A ∩ B ⊂_m B`. -/
theorem pro3_4 {A B : HesitantFuzzySet U} (h : A.SubsetM B) : (A ∩ B).SubsetM B := fun x ↦
  (pro3_1 A B x).elim (fun hA ↦ le_trans hA (h x)) id

/-- Part (5) of `\label{pro3}`: if `A ⊂_m B`, then `A ⊂_m A ∪ B`. -/
theorem pro3_5 {A B : HesitantFuzzySet U} (h : A.SubsetM B) : A.SubsetM (A ∪ B) := fun x ↦
  (pro3_2 A B x).elim id (fun hB ↦ le_trans (h x) hB)

/-- Combined statement of `\label{pro3}` (Proposition 2.15 (1)–(5)). -/
theorem pro3 (A B : HesitantFuzzySet U) (x : U) :
    (((A ∩ B) x).SubsetM (A x) ∨ ((A ∩ B) x).SubsetM (B x)) ∧
      ((A x).SubsetM ((A ∪ B) x) ∨ (B x).SubsetM ((A ∪ B) x)) ∧
      (A ∩ B).SubsetM (A ∪ B) ∧ (A.SubsetM B → (A ∩ B).SubsetM B) ∧
      (A.SubsetM B → A.SubsetM (A ∪ B)) :=
  ⟨pro3_1 A B x, pro3_2 A B x, pro3_3 A B, pro3_4, pro3_5⟩

/-! ### Private Helpers for Concrete Example Computations -/

private lemma mk_hfe_mem_Icc {L : List ℝ}
    (h : List.all L (fun x ↦ decide (0 ≤ x ∧ x ≤ 1)) = true) :
    ∀ x ∈ L, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦
  of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma lowerBound_ofList_eq {L : List ℝ} {l : ℝ}
    (h : (decide (l ∈ L) && List.all L (fun x ↦ decide (l ≤ x))) = true)
    (hne : L ≠ [] := by decide)
    (hmem : ∀ x ∈ L, x ∈ Set.Icc (0 : ℝ) 1 := by exact mk_hfe_mem_Icc (by norm_num)) :
    (HesitantFuzzyElement.ofList L hne hmem).lowerBound = l := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hmemL, hall⟩
  let S := HesitantFuzzyElement.ofList L hne hmem
  exact le_antisymm
    (S.lowerBound_le (Multiset.mem_coe.mpr (of_decide_eq_true hmemL)))
    (S.le_lowerBound_iff.mpr fun x hx ↦
      of_decide_eq_true (List.all_eq_true.mp hall x (Multiset.mem_coe.mp hx)))

private lemma upperBound_ofList_eq {L : List ℝ} {u : ℝ}
    (h : (decide (u ∈ L) && List.all L (fun x ↦ decide (x ≤ u))) = true)
    (hne : L ≠ [] := by decide)
    (hmem : ∀ x ∈ L, x ∈ Set.Icc (0 : ℝ) 1 := by exact mk_hfe_mem_Icc (by norm_num)) :
    (HesitantFuzzyElement.ofList L hne hmem).upperBound = u := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hmemL, hall⟩
  let S := HesitantFuzzyElement.ofList L hne hmem
  exact le_antisymm
    (S.upperBound_le_iff.mpr fun x hx ↦
      of_decide_eq_true (List.all_eq_true.mp hall x (Multiset.mem_coe.mp hx)))
    (S.le_upperBound (Multiset.mem_coe.mpr (of_decide_eq_true hmemL)))

private lemma inter_elems_of_bounds {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ} {u₁ u₂ : ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂)
    (hu₁ : S₁.upperBound = u₁) (hu₂ : S₂.upperBound = u₂) :
    (S₁ ∩ S₂).elems =
      Multiset.ofList ((L₁ ++ L₂).filter (fun h ↦ decide (h ≤ min u₁ u₂))) := by
  have hadd : Multiset.ofList L₁ + Multiset.ofList L₂ = Multiset.ofList (L₁ ++ L₂) :=
    (Multiset.coe_add L₁ L₂).symm
  rw [HesitantFuzzyElement.inter_elems, h₁, h₂, hu₁, hu₂, hadd]
  exact (Multiset.filter_coe (· ≤ min u₁ u₂) (L₁ ++ L₂)).symm

private lemma union_elems_of_bounds {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ} {l₁ l₂ : ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂)
    (hl₁ : S₁.lowerBound = l₁) (hl₂ : S₂.lowerBound = l₂) :
    (S₁ ∪ S₂).elems =
      Multiset.ofList ((L₁ ++ L₂).filter (fun h ↦ decide (max l₁ l₂ ≤ h))) := by
  have hadd : Multiset.ofList L₁ + Multiset.ofList L₂ = Multiset.ofList (L₁ ++ L₂) :=
    (Multiset.coe_add L₁ L₂).symm
  rw [HesitantFuzzyElement.union_elems, h₁, h₂, hl₁, hl₂, hadd]
  exact (Multiset.filter_coe (max l₁ l₂ ≤ ·) (L₁ ++ L₂)).symm

private lemma subsetM_iff_of_elems_eq_ofList {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂) :
    S₁.SubsetM S₂ ↔ L₁.sum / (L₁.length : ℝ) ≤ L₂.sum / (L₂.length : ℝ) := by
  have hm : ∀ (S : HesitantFuzzyElement) (L : List ℝ), S.elems = Multiset.ofList L →
      S.mean = L.sum / (L.length : ℝ) := by
    intro S L hL
    rw [HesitantFuzzyElement.mean_def, HesitantFuzzyElement.card_def, hL]
    exact congrArg₂ (· / ·) (Multiset.sum_coe L) (congrArg Nat.cast (Multiset.coe_card L))
  rw [HesitantFuzzyElement.subsetM_def, hm S₁ L₁ h₁, hm S₂ L₂ h₂]

private lemma not_subsetSOT_of_elems_eq_ofList {S₁ S₂ : HesitantFuzzyElement} {L₁ L₂ : List ℝ}
    (h₁ : S₁.elems = Multiset.ofList L₁) (h₂ : S₂.elems = Multiset.ofList L₂)
    (i : ℕ) (t : ℝ) (hi₂ : i < L₂.length)
    (h₂f : (L₂.filter (fun h ↦ decide (t ≤ h))).length < i + 1)
    (h₁f : i + 1 ≤ (L₁.filter (fun h ↦ decide (t ≤ h))).length) :
    ¬ S₁.SubsetSOT S₂ := by
  have hc₂ : S₂.card = L₂.length := by
    rw [HesitantFuzzyElement.card_def, h₂, Multiset.coe_card]
  have hf : ∀ (S : HesitantFuzzyElement) (L : List ℝ), S.elems = Multiset.ofList L →
      (S.elems.filter (t ≤ ·)).card = (L.filter (fun h ↦ decide (t ≤ h))).length := by
    intro S L hL; rw [hL]; simp [Multiset.coe_card]
  have hi₂' : i < S₂.card := hc₂.symm ▸ hi₂
  have h₁' : i + 1 ≤ (S₁.elems.filter (t ≤ ·)).card := by rw [hf S₁ L₁ h₁]; exact h₁f
  have h₂' : (S₂.elems.filter (t ≤ ·)).card < i + 1 := by rw [hf S₂ L₂ h₂]; exact h₂f
  rw [HesitantFuzzyElement.subsetSOT_iff]
  intro h
  have hi₁ : i < S₁.card :=
    lt_of_lt_of_le h₁' (Multiset.card_le_card (Multiset.filter_le _ _))
  have ht₁ : t ≤ S₁.descSeq[i]'(by simp [hi₁]) :=
    (S₁.le_descSeq_iff_le_card_filter i hi₁ t).mpr h₁'
  have ht₂ : t ≤ S₂.descSeq[i]'(by simp [hi₂']) := le_trans ht₁ (h i (lt_min hi₁ hi₂'))
  have hge := (S₂.le_descSeq_iff_le_card_filter i hi₂' t).mp ht₂
  omega

/-! ### Example 2.16 -/

/-- The three-element universe `U = {x, y, z}` of Example 2.16. -/
inductive Exam212U : Type
  | x | y | z
  deriving DecidableEq

/-- Hesitant fuzzy set `A` in Example 2.16:
`A(x) = {0.1, 0.8}`, `A(y) = {0.1, 0.8}`, `A(z) = {0.7, 0.9}`. -/
def exam212A : HesitantFuzzySet Exam212U
  | .x | .y => HesitantFuzzyElement.ofList [0.1, 0.8] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .z => HesitantFuzzyElement.ofList [0.7, 0.9] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Hesitant fuzzy set `B` in Example 2.16:
`B(x) = {0.7, 0.9}`, `B(y) = {0.1, 0.9}`, `B(z) = {0.1, 0.8}`. -/
def exam212B : HesitantFuzzySet Exam212U
  | .x => HesitantFuzzyElement.ofList [0.7, 0.9] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .y => HesitantFuzzyElement.ofList [0.1, 0.9] (by decide) (mk_hfe_mem_Icc (by norm_num))
  | .z => HesitantFuzzyElement.ofList [0.1, 0.8] (by decide) (mk_hfe_mem_Icc (by norm_num))

private lemma exam2_12_bounds :
    (exam212A .x).lowerBound = 0.1 ∧ (exam212A .x).upperBound = 0.8 ∧
      (exam212B .x).lowerBound = 0.7 ∧ (exam212B .x).upperBound = 0.9 ∧
      (exam212A .y).lowerBound = 0.1 ∧ (exam212A .y).upperBound = 0.8 ∧
      (exam212B .y).lowerBound = 0.1 ∧ (exam212B .y).upperBound = 0.9 ∧
      (exam212A .z).lowerBound = 0.7 ∧ (exam212A .z).upperBound = 0.9 ∧
      (exam212B .z).lowerBound = 0.1 ∧ (exam212B .z).upperBound = 0.8 :=
  ⟨lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num),
    lowerBound_ofList_eq (by norm_num), upperBound_ofList_eq (by norm_num)⟩

/-- Claim (1) of `\label{exam2.12}`: `(A ∩ B)(x) ⊄_m A(x)` and `(A ∩ B)(x) ⊂_m B(x)`. -/
theorem exam2_12_1 :
    ¬ ((exam212A ∩ exam212B) .x).SubsetM (exam212A .x) ∧
      ((exam212A ∩ exam212B) .x).SubsetM (exam212B .x) := by
  have hb := exam2_12_bounds
  have hI := inter_elems_of_bounds (S₁ := exam212A .x) (S₂ := exam212B .x)
    rfl rfl hb.2.1 hb.2.2.2.1
  rw [HesitantFuzzySet.inter_apply, subsetM_iff_of_elems_eq_ofList hI rfl,
    subsetM_iff_of_elems_eq_ofList hI rfl]; norm_num

/-- Claim (2) of `\label{exam2.12}`: `B(y) ⊄_m (A ∪ B)(y)` and `A(y) ⊂_m (A ∪ B)(y)`. -/
theorem exam2_12_2 :
    ¬ (exam212B .y).SubsetM ((exam212A ∪ exam212B) .y) ∧
      (exam212A .y).SubsetM ((exam212A ∪ exam212B) .y) := by
  have hb := exam2_12_bounds
  have hU := union_elems_of_bounds (S₁ := exam212A .y) (S₂ := exam212B .y)
    rfl rfl hb.2.2.2.2.1 hb.2.2.2.2.2.2.1
  rw [HesitantFuzzySet.union_apply, subsetM_iff_of_elems_eq_ofList rfl hU,
    subsetM_iff_of_elems_eq_ofList rfl hU]; norm_num

/-- Claim (3) of `\label{exam2.12}`: `(A ∩ B)(y) ⊂_m A(y)` and `(A ∩ B)(y) ⊂_m B(y)`. -/
theorem exam2_12_3 :
    ((exam212A ∩ exam212B) .y).SubsetM (exam212A .y) ∧
      ((exam212A ∩ exam212B) .y).SubsetM (exam212B .y) := by
  have hb := exam2_12_bounds
  have hI := inter_elems_of_bounds (S₁ := exam212A .y) (S₂ := exam212B .y)
    rfl rfl hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1
  rw [HesitantFuzzySet.inter_apply, subsetM_iff_of_elems_eq_ofList hI rfl,
    subsetM_iff_of_elems_eq_ofList hI rfl]; norm_num

/-- Claim (4) of `\label{exam2.12}`: `A(x) ⊂_m (A ∪ B)(x)` and `B(x) ⊂_m (A ∪ B)(x)`. -/
theorem exam2_12_4 :
    (exam212A .x).SubsetM ((exam212A ∪ exam212B) .x) ∧
      (exam212B .x).SubsetM ((exam212A ∪ exam212B) .x) := by
  have hb := exam2_12_bounds
  have hU := union_elems_of_bounds (S₁ := exam212A .x) (S₂ := exam212B .x)
    rfl rfl hb.1 hb.2.2.1
  rw [HesitantFuzzySet.union_apply, subsetM_iff_of_elems_eq_ofList rfl hU,
    subsetM_iff_of_elems_eq_ofList rfl hU]; norm_num

/-- Claim (5) of `\label{exam2.12}`: `(A ∩ B)(z) ⊂_m A(z)` and `(A ∩ B)(z) ⊄_m B(z)`. -/
theorem exam2_12_5 :
    ((exam212A ∩ exam212B) .z).SubsetM (exam212A .z) ∧
      ¬ ((exam212A ∩ exam212B) .z).SubsetM (exam212B .z) := by
  have hb := exam2_12_bounds
  have hI := inter_elems_of_bounds (S₁ := exam212A .z) (S₂ := exam212B .z)
    rfl rfl hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2
  rw [HesitantFuzzySet.inter_apply, subsetM_iff_of_elems_eq_ofList hI rfl,
    subsetM_iff_of_elems_eq_ofList hI rfl]; norm_num

/-- Set-level conclusion of `\label{exam2.12}`: neither `A ∩ B ⊂_m A` nor `A ∩ B ⊂_m B` holds. -/
theorem exam2_12_not_inter_subsetM :
    ¬ (exam212A ∩ exam212B).SubsetM exam212A ∧
      ¬ (exam212A ∩ exam212B).SubsetM exam212B :=
  ⟨fun h ↦ exam2_12_1.1 (h .x), fun h ↦ exam2_12_5.2 (h .z)⟩

/-- Combined statement of `\label{exam2.12}` (Example 2.16). -/
theorem exam2_12 :
    (¬ ((exam212A ∩ exam212B) .x).SubsetM (exam212A .x) ∧
        ((exam212A ∩ exam212B) .x).SubsetM (exam212B .x)) ∧
      (¬ (exam212B .y).SubsetM ((exam212A ∪ exam212B) .y) ∧
        (exam212A .y).SubsetM ((exam212A ∪ exam212B) .y)) ∧
      (((exam212A ∩ exam212B) .y).SubsetM (exam212A .y) ∧
        ((exam212A ∩ exam212B) .y).SubsetM (exam212B .y)) ∧
      ((exam212A .x).SubsetM ((exam212A ∪ exam212B) .x) ∧
        (exam212B .x).SubsetM ((exam212A ∪ exam212B) .x)) ∧
      (((exam212A ∩ exam212B) .z).SubsetM (exam212A .z) ∧
        ¬ ((exam212A ∩ exam212B) .z).SubsetM (exam212B .z)) ∧
      (¬ (exam212A ∩ exam212B).SubsetM exam212A ∧
        ¬ (exam212A ∩ exam212B).SubsetM exam212B) :=
  ⟨exam2_12_1, exam2_12_2, exam2_12_3, exam2_12_4, exam2_12_5, exam2_12_not_inter_subsetM⟩

/-! ### Propositions 2.17 and 2.17' -/

namespace HesitantFuzzyElement

/-- For hesitant fuzzy elements `S₁` and `S₂`, `S₁ ⊂_{sot} S₁ ∪ S₂`. -/
theorem subsetSOT_union_left (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetSOT (S₁ ∪ S₂) := by
  rw [subsetSOT_iff]
  intro i hi
  have hi₁ : i < S₁.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hiu : i < (S₁ ∪ S₂).card := lt_of_lt_of_le hi (min_le_right _ _)
  set t := S₁.descSeq[i]'(by simp [hi₁])
  rcases le_or_gt t (S₁ ∪ S₂).lowerBound with hle | hgt
  · exact le_trans hle
      ((S₁ ∪ S₂).lowerBound_le (((S₁ ∪ S₂).mem_descSeq).mp (List.getElem_mem (by simp [hiu]))))
  · rw [(S₁ ∪ S₂).le_descSeq_iff_le_card_filter i hiu t]
    have ht₁ := (S₁.le_descSeq_iff_le_card_filter i hi₁ t).mp le_rfl
    have hsub : S₁.elems.filter (t ≤ ·) ≤ (S₁ ∪ S₂).elems.filter (t ≤ ·) := by
      rw [union_elems, Multiset.filter_filter]
      have hiff : ∀ a, (t ≤ a ∧ max S₁.lowerBound S₂.lowerBound ≤ a) ↔ t ≤ a :=
        fun a ↦ and_iff_left_of_imp (fun hta ↦ le_trans (by simpa using hgt.le) hta)
      simp only [hiff]
      exact Multiset.filter_le_filter _ (Multiset.le_add_right _ _)
    exact le_trans ht₁ (Multiset.card_le_card hsub)

/-- For hesitant fuzzy elements `S₁` and `S₂`, `S₂ ⊂_{sot} S₁ ∪ S₂`. -/
theorem subsetSOT_union_right (S₁ S₂ : HesitantFuzzyElement) : S₂.SubsetSOT (S₁ ∪ S₂) := by
  rw [union_comm]; exact subsetSOT_union_left S₂ S₁

/-- For hesitant fuzzy elements `S₁` and `S₂`, `S₁ ∩ S₂ ⊂_{sot} S₁ ∪ S₂`. -/
theorem inter_subsetSOT_union (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∩ S₂).SubsetSOT (S₁ ∪ S₂) := by
  rw [subsetSOT_iff]
  intro i hi
  have hii : i < (S₁ ∩ S₂).card := lt_of_lt_of_le hi (min_le_left _ _)
  have hiu : i < (S₁ ∪ S₂).card := lt_of_lt_of_le hi (min_le_right _ _)
  set t := (S₁ ∩ S₂).descSeq[i]'(by simp [hii])
  rcases le_or_gt t (S₁ ∪ S₂).lowerBound with hle | hgt
  · exact le_trans hle
      ((S₁ ∪ S₂).lowerBound_le (((S₁ ∪ S₂).mem_descSeq).mp (List.getElem_mem (by simp [hiu]))))
  · rw [(S₁ ∪ S₂).le_descSeq_iff_le_card_filter i hiu t]
    have ht₁ := ((S₁ ∩ S₂).le_descSeq_iff_le_card_filter i hii t).mp le_rfl
    have hsub : (S₁ ∩ S₂).elems.filter (t ≤ ·) ≤ (S₁ ∪ S₂).elems.filter (t ≤ ·) := by
      rw [inter_elems, union_elems, Multiset.filter_filter, Multiset.filter_filter]
      have hle_sum :
          (S₁.elems + S₂.elems).filter
              (fun a ↦ t ≤ a ∧ a ≤ min S₁.upperBound S₂.upperBound) ≤
            (S₁.elems + S₂.elems).filter (t ≤ ·) := by
        rw [← Multiset.filter_filter]
        exact Multiset.filter_le_filter _ (Multiset.filter_le _ _)
      have hiff : ∀ a, (t ≤ a ∧ max S₁.lowerBound S₂.lowerBound ≤ a) ↔ t ≤ a :=
        fun a ↦ and_iff_left_of_imp (fun hta ↦ le_trans (by simpa using hgt.le) hta)
      simpa only [hiff] using hle_sum
    exact le_trans ht₁ (Multiset.card_le_card hsub)

end HesitantFuzzyElement

/-- Part (1, `i = 1`) of `\label{pro1}`: at least one of `A₁(x) ⊂_s (A₁ ∪ A₂)(x)` and
`A₁(x) ⊂_t (A₁ ∪ A₂)(x)` holds. -/
theorem pro1_1_left (A₁ A₂ : HesitantFuzzySet U) (x : U) :
    (A₁ x).SubsetS ((A₁ ∪ A₂) x) ∨ (A₁ x).SubsetT ((A₁ ∪ A₂) x) :=
  HesitantFuzzyElement.subsetSOT_union_left (A₁ x) (A₂ x)

/-- Part (1, `i = 2`) of `\label{pro1}`: at least one of `A₂(x) ⊂_s (A₁ ∪ A₂)(x)` and
`A₂(x) ⊂_t (A₁ ∪ A₂)(x)` holds. -/
theorem pro1_1_right (A₁ A₂ : HesitantFuzzySet U) (x : U) :
    (A₂ x).SubsetS ((A₁ ∪ A₂) x) ∨ (A₂ x).SubsetT ((A₁ ∪ A₂) x) :=
  HesitantFuzzyElement.subsetSOT_union_right (A₁ x) (A₂ x)

/-- Part (2) of `\label{pro1}`: at least one of `(A₁ ∩ A₂)(x) ⊂_s (A₁ ∪ A₂)(x)` and
`(A₁ ∩ A₂)(x) ⊂_t (A₁ ∪ A₂)(x)` holds. -/
theorem pro1_2 (A₁ A₂ : HesitantFuzzySet U) (x : U) :
    ((A₁ ∩ A₂) x).SubsetS ((A₁ ∪ A₂) x) ∨ ((A₁ ∩ A₂) x).SubsetT ((A₁ ∪ A₂) x) :=
  HesitantFuzzyElement.inter_subsetSOT_union (A₁ x) (A₂ x)

/-- Combined statement of `\label{pro1}` (Proposition 2.17 (1)–(2)). -/
theorem pro1 (A₁ A₂ : HesitantFuzzySet U) (x : U) :
    (((A₁ x).SubsetS ((A₁ ∪ A₂) x) ∨ (A₁ x).SubsetT ((A₁ ∪ A₂) x)) ∧
        ((A₂ x).SubsetS ((A₁ ∪ A₂) x) ∨ (A₂ x).SubsetT ((A₁ ∪ A₂) x))) ∧
      (((A₁ ∩ A₂) x).SubsetS ((A₁ ∪ A₂) x) ∨ ((A₁ ∩ A₂) x).SubsetT ((A₁ ∪ A₂) x)) :=
  ⟨⟨pro1_1_left A₁ A₂ x, pro1_1_right A₁ A₂ x⟩, pro1_2 A₁ A₂ x⟩

/-- Part (1, `i = 1`) of Proposition 2.17' (`\label{pro1}'`): `A₁ ⊂_{sot} A₁ ∪ A₂`. -/
theorem pro1_prime_1_left (A₁ A₂ : HesitantFuzzySet U) : A₁.SubsetSOT (A₁ ∪ A₂) :=
  pro1_1_left A₁ A₂

/-- Part (1, `i = 2`) of Proposition 2.17' (`\label{pro1}'`): `A₂ ⊂_{sot} A₁ ∪ A₂`. -/
theorem pro1_prime_1_right (A₁ A₂ : HesitantFuzzySet U) : A₂.SubsetSOT (A₁ ∪ A₂) :=
  pro1_1_right A₁ A₂

/-- Part (2) of Proposition 2.17' (`\label{pro1}'`): `A₁ ∩ A₂ ⊂_{sot} A₁ ∪ A₂`. -/
theorem pro1_prime_2 (A₁ A₂ : HesitantFuzzySet U) : (A₁ ∩ A₂).SubsetSOT (A₁ ∪ A₂) :=
  pro1_2 A₁ A₂

/-- Combined statement of Proposition 2.17' (`\label{pro1}'`). -/
theorem pro1_prime (A₁ A₂ : HesitantFuzzySet U) :
    (A₁.SubsetSOT (A₁ ∪ A₂) ∧ A₂.SubsetSOT (A₁ ∪ A₂)) ∧
      (A₁ ∩ A₂).SubsetSOT (A₁ ∪ A₂) :=
  ⟨⟨pro1_prime_1_left A₁ A₂, pro1_prime_1_right A₁ A₂⟩, pro1_prime_2 A₁ A₂⟩

/-! ### Propositions 2.18 and 2.18' -/

namespace HesitantFuzzyElement

/-- When `S₁⁺ ≤ S₂⁺`, `S₁.elems` is a submultiset of `(S₁ ∩ S₂).elems`. -/
theorem elems_le_inter_elems_of_subsetP {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetP S₂) :
    S₁.elems ≤ (S₁ ∩ S₂).elems := by
  have hfilter : S₁.elems.filter (fun a ↦ a ≤ min S₁.upperBound S₂.upperBound) = S₁.elems :=
    Multiset.filter_eq_self.mpr
      (fun a ha ↦ le_min (S₁.le_upperBound ha) (le_trans (S₁.le_upperBound ha) h))
  rw [← hfilter, inter_elems]
  exact Multiset.filter_le_filter _ (Multiset.le_add_right _ _)

/-- Element-level Proposition 2.18(1): if `S₁ ⊂_p S₂`, then `S₁ ⊂_{sot} S₁ ∩ S₂`. -/
theorem subsetSOT_inter_of_subsetP {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetP S₂) :
    S₁.SubsetSOT (S₁ ∩ S₂) := by
  rw [subsetSOT_iff]
  intro i hi
  exact multiset_sort_le_sort_of_le (elems_le_inter_elems_of_subsetP h) i
    (lt_of_lt_of_le hi (min_le_left _ _))

/-- Element-level implication `S₁ ⊂_{sot} S₂ → S₁ ⊂_p S₂`. -/
theorem subsetP_of_subsetSOT {S₁ S₂ : HesitantFuzzyElement} (h : S₁.SubsetSOT S₂) :
    S₁.SubsetP S₂ :=
  h.elim subsetP_of_subsetS subsetP_of_subsetT

end HesitantFuzzyElement

/-- Part (1) of `\label{pro1nw}`: if `A ⊂_p B`, then at least one of `A(x) ⊂_s (A ∩ B)(x)` and
`A(x) ⊂_t (A ∩ B)(x)` holds. -/
theorem pro1nw_1 {A B : HesitantFuzzySet U} (h : A.SubsetP B) (x : U) :
    (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x) :=
  HesitantFuzzyElement.subsetSOT_inter_of_subsetP (h x)

/-- Part (2) of `\label{pro1nw}`: if `A ⊂_a B`, then at least one of `A(x) ⊂_s (A ∩ B)(x)` and
`A(x) ⊂_t (A ∩ B)(x)` holds. -/
theorem pro1nw_2 {A B : HesitantFuzzySet U} (h : A.SubsetA B) (x : U) :
    (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x) :=
  pro1nw_1 (pro9ch_1 h) x

/-- Part (3) of `\label{pro1nw}`: if `A ⊂_s B`, then at least one of `A(x) ⊂_s (A ∩ B)(x)` and
`A(x) ⊂_t (A ∩ B)(x)` holds. -/
theorem pro1nw_3 {A B : HesitantFuzzySet U} (h : A.SubsetS B) (x : U) :
    (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x) :=
  pro1nw_1 (pro9ch_2 h) x

/-- Part (4) of `\label{pro1nw}`: if `A ⊂_t B`, then at least one of `A(x) ⊂_s (A ∩ B)(x)` and
`A(x) ⊂_t (A ∩ B)(x)` holds. -/
theorem pro1nw_4 {A B : HesitantFuzzySet U} (h : A.SubsetT B) (x : U) :
    (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x) :=
  pro1nw_1 (pro9ch_5 h) x

/-- Part (5) of `\label{pro1nw}`: if `A ⊂_n B`, then at least one of `A(x) ⊂_s (A ∩ B)(x)` and
`A(x) ⊂_t (A ∩ B)(x)` holds. -/
theorem pro1nw_5 {A B : HesitantFuzzySet U} (h : A.SubsetN B) (x : U) :
    (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x) :=
  pro1nw_1 (pro9ch_6 h) x

/-- Combined statement of `\label{pro1nw}` (Proposition 2.18 (1)–(5)). -/
theorem pro1nw (A B : HesitantFuzzySet U) (x : U) :
    (A.SubsetP B → (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x)) ∧
      (A.SubsetA B → (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x)) ∧
      (A.SubsetS B → (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x)) ∧
      (A.SubsetT B → (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x)) ∧
      (A.SubsetN B → (A x).SubsetS ((A ∩ B) x) ∨ (A x).SubsetT ((A ∩ B) x)) :=
  ⟨fun h ↦ pro1nw_1 h x, fun h ↦ pro1nw_2 h x, fun h ↦ pro1nw_3 h x,
    fun h ↦ pro1nw_4 h x, fun h ↦ pro1nw_5 h x⟩

/-- Part (1) of Proposition 2.18' (`\label{pro1nw}'`): if `A ⊂_p B`, then `A ⊂_{sot} A ∩ B`. -/
theorem pro1nw_prime_1 {A B : HesitantFuzzySet U} (h : A.SubsetP B) : A.SubsetSOT (A ∩ B) :=
  pro1nw_1 h

/-- Part (2) of Proposition 2.18' (`\label{pro1nw}'`): if `A ⊂_a B`, then `A ⊂_{sot} A ∩ B`. -/
theorem pro1nw_prime_2 {A B : HesitantFuzzySet U} (h : A.SubsetA B) : A.SubsetSOT (A ∩ B) :=
  pro1nw_2 h

/-- Part (3) of Proposition 2.18' (`\label{pro1nw}'`): if `A ⊂_{sot} B`, then `A ⊂_{sot} A ∩ B`. -/
theorem pro1nw_prime_3 {A B : HesitantFuzzySet U} (h : A.SubsetSOT B) : A.SubsetSOT (A ∩ B) :=
  pro1nw_1 (fun x ↦ HesitantFuzzyElement.subsetP_of_subsetSOT (h x))

/-- Part (4) of Proposition 2.18' (`\label{pro1nw}'`): if `A ⊂_n B`, then `A ⊂_{sot} A ∩ B`. -/
theorem pro1nw_prime_4 {A B : HesitantFuzzySet U} (h : A.SubsetN B) : A.SubsetSOT (A ∩ B) :=
  pro1nw_5 h

/-- Combined statement of Proposition 2.18' (`\label{pro1nw}'` (1)–(4)). -/
theorem pro1nw_prime (A B : HesitantFuzzySet U) :
    (A.SubsetP B → A.SubsetSOT (A ∩ B)) ∧ (A.SubsetA B → A.SubsetSOT (A ∩ B)) ∧
      (A.SubsetSOT B → A.SubsetSOT (A ∩ B)) ∧ (A.SubsetN B → A.SubsetSOT (A ∩ B)) :=
  ⟨pro1nw_prime_1, pro1nw_prime_2, pro1nw_prime_3, pro1nw_prime_4⟩

/-! ### Example 2.19 -/

/-- The two-element universe `U = {x, y}` of Example 2.19. -/
inductive Exam219U : Type
  | x | y
  deriving DecidableEq

/-- Hesitant fuzzy set `A` in Example 2.19:
`A(x) = {0.1, 0.2, 0.5, 0.6, 0.9}`, `A(y) = {0.1, 0.7}`. -/
def exam219A : HesitantFuzzySet Exam219U
  | .x => HesitantFuzzyElement.ofList [0.1, 0.2, 0.5, 0.6, 0.9] (by decide)
      (mk_hfe_mem_Icc (by norm_num))
  | .y => HesitantFuzzyElement.ofList [0.1, 0.7] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Hesitant fuzzy set `B` in Example 2.19:
`B(x) = {0.05, 0.3, 0.4, 0.7, 0.8}`, `B(y) = {0.8, 0.9, 0.9}`. -/
def exam219B : HesitantFuzzySet Exam219U
  | .x => HesitantFuzzyElement.ofList [0.05, 0.3, 0.4, 0.7, 0.8] (by decide)
      (mk_hfe_mem_Icc (by norm_num))
  | .y => HesitantFuzzyElement.ofList [0.8, 0.9, 0.9] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Example 2.19: `(A ∩ B)(x)` is neither `⊂_s` nor `⊂_t` in `A(x)` or `B(x)`, while
`A(y) ⊂_t (A ∪ B)(y)` and `B(y) ⊂_s (A ∪ B)(y)`. -/
theorem exam2_19 :
    ¬ ((exam219A ∩ exam219B) .x).SubsetS (exam219A .x) ∧
      ¬ ((exam219A ∩ exam219B) .x).SubsetS (exam219B .x) ∧
      ¬ ((exam219A ∩ exam219B) .x).SubsetT (exam219A .x) ∧
      ¬ ((exam219A ∩ exam219B) .x).SubsetT (exam219B .x) ∧
      (exam219A .y).SubsetT ((exam219A ∪ exam219B) .y) ∧
      (exam219B .y).SubsetS ((exam219A ∪ exam219B) .y) := by
  have huAx : (exam219A .x).upperBound = 0.9 := upperBound_ofList_eq (by norm_num)
  have huBx : (exam219B .x).upperBound = 0.8 := upperBound_ofList_eq (by norm_num)
  have hlAy : (exam219A .y).lowerBound = 0.1 := lowerBound_ofList_eq (by norm_num)
  have hlBy : (exam219B .y).lowerBound = 0.8 := lowerBound_ofList_eq (by norm_num)
  have hIx := inter_elems_of_bounds (S₁ := exam219A .x) (S₂ := exam219B .x) rfl rfl huAx huBx
  have hUy := union_elems_of_bounds (S₁ := exam219A .y) (S₂ := exam219B .y) rfl rfl hlAy hlBy
  have hnotA : ¬ ((exam219A ∩ exam219B) .x).SubsetSOT (exam219A .x) :=
    not_subsetSOT_of_elems_eq_ofList hIx rfl 1 0.7 (by norm_num) (by norm_num) (by norm_num)
  have hnotB : ¬ ((exam219A ∩ exam219B) .x).SubsetSOT (exam219B .x) :=
    not_subsetSOT_of_elems_eq_ofList hIx rfl 2 0.6 (by norm_num) (by norm_num) (by norm_num)
  have heqUy : (exam219A ∪ exam219B) .y = exam219B .y := by
    ext1; rw [HesitantFuzzySet.union_apply, hUy]; exact congrArg Multiset.ofList (by norm_num)
  refine ⟨fun h ↦ hnotA (Or.inl h), fun h ↦ hnotB (Or.inl h),
    fun h ↦ hnotA (Or.inr h), fun h ↦ hnotB (Or.inr h), ?_, ?_⟩
  · rcases pro1_1_left exam219A exam219B .y with hs | ht
    · exfalso; have hcard := hs.1; rw [heqUy] at hcard
      simp [HesitantFuzzyElement.card_def, exam219A, exam219B] at hcard
    · exact ht
  · rw [heqUy]; exact ⟨le_rfl, fun _ _ ↦ le_rfl⟩

/-! ### Proposition 2.20 and Example 2.21 -/

/-- Part (1) of `\label{pro2.15}`: if `A ⊂_n B`, then `A ∩ B ⊂_n B`. -/
theorem pro2_15_1 {A B : HesitantFuzzySet U} (h : A.SubsetN B) : (A ∩ B).SubsetN B := by
  intro x
  simp only [HesitantFuzzyElement.subsetN_def, HesitantFuzzySet.inter_apply,
    HesitantFuzzyElement.inter_upperBound]
  exact min_le_of_left_le (h x)

/-- Part (2) of `\label{pro2.15}`: if `A ⊂_n B`, then `A ⊂_n A ∪ B`. -/
theorem pro2_15_2 {A B : HesitantFuzzySet U} (h : A.SubsetN B) : A.SubsetN (A ∪ B) := by
  intro x
  simp only [HesitantFuzzyElement.subsetN_def, HesitantFuzzySet.union_apply,
    HesitantFuzzyElement.union_lowerBound]
  exact le_max_of_le_right (h x)

/-- Part (3) of `\label{pro2.15}`: if `A ⊂_n B`, then `A ∩ B ⊂_n A ∪ B`. -/
theorem pro2_15_3 {A B : HesitantFuzzySet U} (h : A.SubsetN B) : (A ∩ B).SubsetN (A ∪ B) := by
  intro x
  simp only [HesitantFuzzyElement.subsetN_def, HesitantFuzzySet.inter_apply,
    HesitantFuzzySet.union_apply, HesitantFuzzyElement.inter_upperBound,
    HesitantFuzzyElement.union_lowerBound]
  exact le_trans (min_le_left _ _) (le_max_of_le_right (h x))

/-- Combined statement of `\label{pro2.15}` (Proposition 2.20 (1)–(3)). -/
theorem pro2_15 (A B : HesitantFuzzySet U) :
    (A.SubsetN B → (A ∩ B).SubsetN B) ∧ (A.SubsetN B → A.SubsetN (A ∪ B)) ∧
      (A.SubsetN B → (A ∩ B).SubsetN (A ∪ B)) :=
  ⟨pro2_15_1, pro2_15_2, pro2_15_3⟩

/-- Hesitant fuzzy set `A` on `Unit` in Example 2.21: `A(x) = {0.1, 0.3, 0.5}`. -/
def exam221A : HesitantFuzzySet Unit :=
  fun _ ↦ HesitantFuzzyElement.ofList [0.1, 0.3, 0.5] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Hesitant fuzzy set `B` on `Unit` in Example 2.21: `B(x) = {0.2, 0.4, 0.6}`. -/
def exam221B : HesitantFuzzySet Unit :=
  fun _ ↦ HesitantFuzzyElement.ofList [0.2, 0.4, 0.6] (by decide) (mk_hfe_mem_Icc (by norm_num))

/-- Example 2.21: for `A(x) = {0.1, 0.3, 0.5}` and `B(x) = {0.2, 0.4, 0.6}`, none of
`A ∩ B ⊂_n A`, `A ∩ B ⊂_n B`, `A ⊂_n A ∪ B`, `B ⊂_n A ∪ B`, or `A ∩ B ⊂_n A ∪ B` holds. -/
theorem exam2_21 :
    ¬ (exam221A ∩ exam221B).SubsetN exam221A ∧
      ¬ (exam221A ∩ exam221B).SubsetN exam221B ∧
      ¬ exam221A.SubsetN (exam221A ∪ exam221B) ∧
      ¬ exam221B.SubsetN (exam221A ∪ exam221B) ∧
      ¬ (exam221A ∩ exam221B).SubsetN (exam221A ∪ exam221B) := by
  have hlA : (exam221A ()).lowerBound = 0.1 := lowerBound_ofList_eq (by norm_num)
  have huA : (exam221A ()).upperBound = 0.5 := upperBound_ofList_eq (by norm_num)
  have hlB : (exam221B ()).lowerBound = 0.2 := lowerBound_ofList_eq (by norm_num)
  have huB : (exam221B ()).upperBound = 0.6 := upperBound_ofList_eq (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have h0 := h ()
    simp only [HesitantFuzzyElement.subsetN_def, HesitantFuzzySet.inter_apply,
      HesitantFuzzySet.union_apply, HesitantFuzzyElement.inter_upperBound,
      HesitantFuzzyElement.union_lowerBound, huA, huB, hlA, hlB] at h0
    norm_num at h0

end Papers.arxiv_2311_04256
