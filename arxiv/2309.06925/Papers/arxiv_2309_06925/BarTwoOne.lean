module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, Jianqiang Zhao, "On Some Unramified
   Families of Motivic Euler Sums", arXiv:2309.06925, https://arxiv.org/abs/2309.06925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06925.BarTwoOneBase
public import Papers.arxiv_2309_06925.BarTwoOneDeriv

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 5: Motivic Proofs of `(1.5)` and `(1.6)` and Errata Witnesses (`arXiv:2309.06925v1`)

This module completes Section 5 of Ce Xu and Jianqiang Zhao, *On some unramified families of
motivic Euler sums* (`arXiv:2309.06925v1`), establishing the $r \equiv 3 \pmod 6$ derivations, the
inductive steps for `(1.5)` (`equ:bar21bar2Motivic`) and `(1.6)` (`equ:bar21Motivic`), and the
Subsubsection 5.2.2 and 5.3.2 errata witnesses.

## Main declarations

- `Papers.arxiv_2309_06925.deriv_mod_three_sumAltMotivicThreeTwoThree`,
  `Papers.arxiv_2309_06925.deriv_mod_three_sumAltMotivicOneThreeTwoThree`,
  `Papers.arxiv_2309_06925.deriv_mod_three_rhs_bar21`: exact $D_{3q}$ formulas ($q$ odd) on the
  right-hand sides of `(1.5)` and `(1.6)`.
- `Papers.arxiv_2309_06925.bar21_motivic_step`,
  `Papers.arxiv_2309_06925.bar21bar2_motivic_step`: inductive steps for `(1.6)` and `(1.5)`
  assuming `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`.
- `Papers.arxiv_2309_06925.sec522_cut_endpoints_ne`,
  `Papers.arxiv_2309_06925.sec522_deriv_five_bar21bar2_two`,
  `Papers.arxiv_2309_06925.sec522_rhs_deriv_five_two`,
  `Papers.arxiv_2309_06925.sec532_cut_endpoints_ne`,
  `Papers.arxiv_2309_06925.sec532_deriv_five_bar21_three`,
  `Papers.arxiv_2309_06925.sec532_rhs_deriv_five_three`: compiling counterexamples and exact
  $D_5$ evaluations for Subsubsections 5.2.2 and 5.3.2.

## Source correspondence

Corresponds to Subsections 5.2 and 5.3 of `main.tex`
(`arXiv:2309.06925v1`):
- Equations `(1.5)` (`\label{equ:bar21bar2Motivic}`) and `(5.1)` (`\label{equ:bar21bar2MotivicN}`),
  Subsubsection 5.2.1 (`\label{sec:D_6n+3-3a23b}`):
  `deriv_mod_three_sumAltMotivicThreeTwoThree`, `bar21bar2_motivic_step`
- Equations `(1.6)` (`\label{equ:bar21Motivic}`) and `(5.2)` (`\label{equ:bar21MotivicN}`),
  Subsubsection 5.3.1 (`\label{sec:D_6n+3-bar21}`):
  `deriv_mod_three_rhs_bar21`, `bar21_motivic_step`

## Formalization notes

Subsubsections 5.2.2 (`\label{sec:D_6n+5-bar21bar2}`, `main.tex:1837–1893`) and 5.3.2
(`main.tex:2004–2006`) assert that every $D_{6n+5}$ cut starts and ends with the same letter and
that both sides of `(5.5)` and `(5.11)` vanish for $r = 6n + 5$. At $n = 0, r = 5$, the $p = 0$
boundary cuts have distinct endpoints $a_0 = 0 \ne -1 = a_6$ (`sec522_cut_endpoints_ne`,
`sec532_cut_endpoints_ne`, proved under standard Lean axioms); both sides evaluate to matching
boundary pure tensors (`sec522_deriv_five_bar21bar2_two`, `sec522_rhs_deriv_five_two`,
`sec532_deriv_five_bar21_three`, `sec532_rhs_deriv_five_three`) with unconditionally nonzero right
factors (`sec522_idxOneBar2_one_ne_zero`, `sec532_idxOneBar2One_one_ne_zero`), and are nonzero
whenever the left Lie factor is nonzero (`sec522_deriv_five_bar21bar2_two_ne_zero`,
`sec532_deriv_five_bar21_three_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

/-! ### Case $r \equiv 3 \pmod 6$ on `word323` and Shifted Alternating Sums -/

section DerivModThree

private lemma cutTerm_shift_mod_three_pre_pair {c a b r p : ℕ} (hodd : Odd r) (hr3 : r % 3 = 0)
    (hp3 : p % 3 = 0) (hp_le : p + r ≤ 3 * a) :
    cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + p) +
      cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + (p + 1)) = 0 := by
  have hlen : (word323 a b).length = 3 * a + 2 + 3 * b := length_word323 a b
  have hr1 : 1 ≤ r := hodd.pos
  refine cutTerm_shift_add_eq_zero_of_reverse hodd (by rw [hlen]; omega) (by rw [hlen]; omega)
    ?_ ?_ ?_ (cutSub_word323_pre_reverse (by omega) (by omega))
  · refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
    rw [word323_getElem_lt (by omega), word323_getElem_le_mid0 hp_le]
    simp [hp3, show (p + r) % 3 = 0 by omega]
  · rw [cutLeft_word323_le (by omega), cutRight_word323_le hp_le]
    simp [show (p + 1) % 3 = 1 by omega, show (p + r) % 3 = 0 by omega]
  · rw [cutLeft_word323_le (by omega)]
    rcases eq_or_lt_of_le hp_le with hEq | hLt
    · rw [cutRight_word323_mid1 (by omega)]
      simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega]
    · rw [cutRight_word323_le (by omega)]
      simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + 1 + r) % 3 ≠ 0 by omega]

private lemma cutTerm_shift_mod_three_post_pair {c a b r p : ℕ} (hodd : Odd r) (hr3 : r % 3 = 0)
    (hpost : 3 * a + 2 ≤ p) (hp3 : p % 3 = 2) (hp_lt : p + 1 + r ≤ 3 * a + 2 + 3 * b) :
    cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + p) +
      cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + (p + 1)) = 0 := by
  have hlen : (word323 a b).length = 3 * a + 2 + 3 * b := length_word323 a b
  refine cutTerm_shift_add_eq_zero_of_reverse hodd (by rw [hlen]; omega) (by rw [hlen]; exact hp_lt)
    ?_ ?_ ?_ (cutSub_word323_post_reverse hpost hp_lt (by omega))
  · refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; exact hp_lt) ?_
    rw [word323_getElem_gt hpost (by omega), word323_getElem_gt (by omega) (by omega)]
    simp [hp3, show (p + r) % 3 = 2 by omega]
  · rw [cutLeft_word323_gt (by omega) (by omega), cutRight_word323_gt (by omega) (by omega)]
    simp [show (p + 1) % 3 = 0 by omega, show (p + r) % 3 = 2 by omega]
  · rw [cutRight_word323_gt (by omega) hp_lt, cutLeft_word323_gt hpost (by omega)]
    simp [show (p + 1 + r) % 3 ≠ 2 by omega, show p % 3 ≠ 0 by omega]

private lemma cutSumShift_mod_three_word323 (c a b q : ℕ) (hq : Odd q) (hqab : q ≤ a + b) :
    let r := 3 * q
    cutSumShift c r (word323 a b) =
      (if q ≤ b then
          motivicProjLie r (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q))
            ⊗ₜ[ℚ] motivicMZV c (threeTwoThreeList (a + b - q) a)
              (pos_threeTwoThreeList (a + b - q) a)
        else 0) -
      (∑ i ∈ (Finset.range q).filter (fun i ↦ i ≤ a ∧ q - i ≤ b),
        motivicProjLie r
            (motivicMZV 1 (threeTwoThreeList (q - 1) (q - 1 - i))
              (pos_threeTwoThreeList (q - 1) (q - 1 - i)))
          ⊗ₜ[ℚ] motivicMZV c (threeTwoThreeList (a + b - q) (a - i))
            (pos_threeTwoThreeList (a + b - q) (a - i))) +
      (∑ i ∈ (Finset.range q).filter (fun i ↦ i + 1 ≤ a ∧ q - 1 - i ≤ b),
        motivicProjLie r
            (motivicMZV 1 (threeTwoThreeList (q - 1) i) (pos_threeTwoThreeList (q - 1) i))
          ⊗ₜ[ℚ] motivicMZV c (threeTwoThreeList (a + b - q) (a - 1 - i))
            (pos_threeTwoThreeList (a + b - q) (a - 1 - i))) := by
  intro r
  set w := word323 a b
  have hlen : w.length = 3 * a + 2 + 3 * b := length_word323 a b
  have hodd_r : Odd r := (by decide : Odd 3).mul hq
  have hq1 : 1 ≤ q := hq.pos
  rw [cutSumShift_def, hlen]
  let S0 : Finset ℕ := if q ≤ b then {3 * (a + b - q) + 2} else ∅
  let F1 := (Finset.range q).filter (fun i ↦ i ≤ a ∧ q - i ≤ b)
  let F2 := (Finset.range q).filter (fun i ↦ i + 1 ≤ a ∧ q - 1 - i ≤ b)
  let S1 : Finset ℕ := F1.image (fun i ↦ 3 * (a - i) + 1)
  let S2 : Finset ℕ := F2.image (fun i ↦ 3 * (a - 1 - i) + 2)
  let S : Finset ℕ := S0 ∪ (S1 ∪ S2)
  have hS : ∀ p ∈ S, p < 3 * a + 2 + 3 * b + 1 - r := by
    intro p hp; rcases Finset.mem_union.mp hp with h0 | h12
    · dsimp only [S0] at h0; split_ifs at h0 with hqb
      · rw [Finset.mem_singleton.mp h0]; omega
      · simp at h0
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have := (Finset.mem_filter.mp hi).2; omega
      · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have := (Finset.mem_filter.mp hi).2; omega
  have hmod0_not_S : ∀ p, p % 3 = 0 → p ∉ S := by
    intro p hp3 hpS; rcases Finset.mem_union.mp hpS with h0 | h12
    · dsimp only [S0] at h0; split_ifs at h0 with hqb
      · have := Finset.mem_singleton.mp h0; omega
      · simp at h0
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, hEq⟩; omega
      · rcases Finset.mem_image.mp h2 with ⟨i, _, hEq⟩; omega
  let f : ℕ → TensorProduct ℚ (motivicLiePiece r) MotivicEulerSum :=
    fun p ↦ cutTerm r .zero (List.replicate c .zero ++ w) .pos (c + p)
  let τ : ℕ → ℕ := fun p ↦
    if p + r ≤ 3 * a + 1 then (if p % 3 = 0 then p + 1 else p - 1)
    else (if p % 3 = 2 then p + 1 else p - 1)
  have hsurv : ∑ p ∈ Finset.range (3 * a + 2 + 3 * b + 1 - r), f p = ∑ p ∈ S, f p := by
    refine sum_range_eq_sum_survivors _ f S hS τ fun p hp hpS ↦ ?_
    have hp_le : p + r ≤ 3 * a + 2 + 3 * b := by have := Finset.mem_range.mp hp; omega
    have hle_w : p + r ≤ w.length := by rw [hlen]; exact hp_le
    by_cases hpre : p + r ≤ 3 * a + 1
    · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
      · have hτp : τ p = p + 1 := by simp [τ, hpre, hp3]
        have hnS : p + 1 ∉ S := by
          intro hm; rcases Finset.mem_union.mp hm with h0 | h12
          · dsimp only [S0] at h0; split_ifs at h0 with hqb
            · have := Finset.mem_singleton.mp h0; omega
            · simp at h0
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨i, hi, hEq⟩
              have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              have := (Finset.mem_filter.mp hi).2; omega
            · rcases Finset.mem_image.mp h2 with ⟨i, _, hEq⟩; omega
        refine Or.inr ⟨by rw [hτp]; exact Finset.mem_range.mpr (by omega),
          by rw [hτp]; exact hnS,
          by rw [hτp]; simp [τ, show p + 1 + r ≤ 3 * a + 1 by omega,
            show (p + 1) % 3 ≠ 0 by omega],
          by rw [hτp]; exact cutTerm_shift_mod_three_pre_pair hodd_r (by omega) hp3 (by omega)⟩
      · have hτp : τ p = p - 1 := by simp [τ, hpre, hp3]
        refine Or.inr ⟨by rw [hτp]; exact Finset.mem_range.mpr (by omega),
          by rw [hτp]; exact hmod0_not_S (p - 1) (by omega), ?_, ?_⟩
        · rw [hτp]; simp [τ, show p - 1 + r ≤ 3 * a + 1 by omega, show (p - 1) % 3 = 0 by omega]
          omega
        · rw [hτp, add_comm]
          have h := cutTerm_shift_mod_three_pre_pair (c := c) (a := a) (b := b) hodd_r (by omega)
            (show (p - 1) % 3 = 0 by omega) (by omega)
          rwa [show p - 1 + 1 = p by omega] at h
      · refine Or.inl (cutTerm_shift_eq_zero_of_same_end hodd_r.pos hle_w ?_)
        rw [cutLeft_word323_le (by omega), cutRight_word323_le (by omega)]
        simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 0 by omega]
    · by_cases hpost : 3 * a + 2 ≤ p
      · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
        · have hτp : τ p = p - 1 := by simp [τ, hpre, hp3]
          have hnS : p - 1 ∉ S := by
            intro hm; rcases Finset.mem_union.mp hm with h0 | h12
            · dsimp only [S0] at h0; split_ifs at h0 with hqb
              · have := Finset.mem_singleton.mp h0; omega
              · simp at h0
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨i, _, hEq⟩; omega
              · rcases Finset.mem_image.mp h2 with ⟨i, hi, hEq⟩
                have := (Finset.mem_filter.mp hi).2; omega
          refine Or.inr ⟨by rw [hτp]; exact Finset.mem_range.mpr (by omega),
            by rw [hτp]; exact hnS, ?_, ?_⟩
          · rw [hτp]; simp [τ, show ¬ (p - 1 + r ≤ 3 * a + 1) by omega,
              show (p - 1) % 3 = 2 by omega]; omega
          · rw [hτp, add_comm]
            have h := cutTerm_shift_mod_three_post_pair (c := c) (a := a) (b := b) hodd_r
              (by omega) (by omega) (show (p - 1) % 3 = 2 by omega) (by omega)
            rwa [show p - 1 + 1 = p by omega] at h
        · refine Or.inl (cutTerm_shift_eq_zero_of_same_end hodd_r.pos hle_w ?_)
          rw [cutLeft_word323_gt hpost (by omega), cutRight_word323_gt (by omega) hp_le]
          simp [hp3, show (p + r) % 3 ≠ 2 by omega]
        · have hne_end : p + r ≠ 3 * a + 2 + 3 * b := by
            intro hEq; apply hpS; refine Finset.mem_union_left _ ?_
            have hqb : q ≤ b := by omega
            simp only [S0, hqb, ↓reduceIte, Finset.mem_singleton]; omega
          have hτp : τ p = p + 1 := by simp [τ, hpre, hp3]
          refine Or.inr ⟨by rw [hτp]; exact Finset.mem_range.mpr (by omega),
            by rw [hτp]; exact hmod0_not_S (p + 1) (by omega),
            by rw [hτp]; simp [τ, show ¬ (p + 1 + r ≤ 3 * a + 1) by omega,
              show (p + 1) % 3 ≠ 2 by omega], ?_⟩
          rw [hτp]
          exact cutTerm_shift_mod_three_post_pair hodd_r (by omega) hpost hp3 (by omega)
      · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
        · refine Or.inl (cutTerm_shift_eq_zero_of_same_end hodd_r.pos hle_w ?_)
          rw [cutLeft_word323_le (by omega), cutRight_word323_gt (by omega) hp_le]
          simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 2 by omega]
        · exfalso; apply hpS
          refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
          exact ⟨a - p / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by omega, by omega⟩, by omega⟩
        · exfalso; apply hpS
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
          exact ⟨a - 1 - p / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by omega, by omega⟩, by omega⟩
  have hdisj0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]; intro p h0 h12
    dsimp only [S0] at h0; split_ifs at h0 with hqb
    · have hpEq := Finset.mem_singleton.mp h0
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, hEq⟩; omega
      · rcases Finset.mem_image.mp h2 with ⟨i, hi, hEq⟩
        have := (Finset.mem_filter.mp hi).2; omega
    · simp at h0
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩; omega
  change ∑ p ∈ Finset.range (3 * a + 2 + 3 * b + 1 - r), f p = _
  rw [hsurv, Finset.sum_union hdisj0, Finset.sum_union hdisj12]
  have hT0 : ∑ p ∈ S0, f p =
      if q ≤ b then
        motivicProjLie r (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q))
          ⊗ₜ[ℚ] motivicMZV c (threeTwoThreeList (a + b - q) a)
            (pos_threeTwoThreeList (a + b - q) a)
      else 0 := by
    dsimp only [S0]; split_ifs with hqb
    · rw [Finset.sum_singleton]; dsimp only [f]
      rw [cutTerm_def, cutLeft_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
        cutRight_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
        cutSub_replicate_zero_append_add, cutQuot_replicate_zero_append_add,
        cutLeft_word323_gt (by omega) (by omega), cutRight_word323_gt (by omega) (by omega),
        word323_cutSub_mod_three_S0 hqb, word323_cutQuot_mod_three_S0 hqb]
      simp only [show (3 * (a + b - q) + 2) % 3 ≠ 0 by omega, ↓reduceIte,
        show (3 * (a + b - q) + 2 + r) % 3 = 2 by omega]
      have hL := iterInt_word3 0 q; simp only [List.replicate_zero, List.nil_append] at hL
      rw [hL, iterInt_word323, show a + (b - q) = a + b - q by omega]
    · simp
  have hT1 : ∑ p ∈ S1, f p = -(∑ i ∈ F1,
      motivicProjLie r (motivicMZV 1 (threeTwoThreeList (q - 1) (q - 1 - i))
        (pos_threeTwoThreeList (q - 1) (q - 1 - i)))
        ⊗ₜ[ℚ] motivicMZV c (threeTwoThreeList (a + b - q) (a - i))
          (pos_threeTwoThreeList (a + b - q) (a - i))) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_image (fun i hi j hj h ↦ by
      have := (Finset.mem_filter.mp hi).2.1; have := (Finset.mem_filter.mp hj).2.1; omega)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiq : i < q := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have ⟨hia, hib⟩ := (Finset.mem_filter.mp hi).2
    dsimp only [f]
    rw [cutTerm_def, cutLeft_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
      cutRight_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
      cutSub_replicate_zero_append_add, cutQuot_replicate_zero_append_add,
      cutRight_word323_gt (by omega) (by omega), word323_cutQuot_mod_three_S1 hiq hia hib]
    have hcl : cutLeft .zero w .pos (3 * (a - i) + 1) = .pos := by
      rcases eq_or_lt_of_le (by omega : 3 * (a - i) + 1 ≤ 3 * a + 1) with hEq | hlt
      · rw [hEq, cutLeft_word323_mid1]
      · rw [cutLeft_word323_le (by omega)]; simp [show (3 * (a - i) + 1) % 3 = 1 by omega]
    rw [hcl]; simp only [show (3 * (a - i) + 1 + r) % 3 ≠ 2 by omega, ↓reduceIte]
    rw [motivicIterInt_pos_zero, length_cutSub_of_add_le (by rw [hlen]; omega), hodd_r.neg_one_pow,
      word323_cutSub_mod_three_S1_rev hiq hia hib, neg_one_smul, map_neg, neg_tmul]
    have hL := iterInt_word323 1 (q - 1 - i) i
    simp only [List.replicate_one, List.singleton_append, show q - 1 - i + i = q - 1 by omega] at hL
    rw [hL, iterInt_word323, show a - i + (b - (q - i)) = a + b - q by omega]
  have hT2 : ∑ p ∈ S2, f p = ∑ i ∈ F2,
      motivicProjLie r (motivicMZV 1 (threeTwoThreeList (q - 1) i)
        (pos_threeTwoThreeList (q - 1) i))
        ⊗ₜ[ℚ] motivicMZV c (threeTwoThreeList (a + b - q) (a - 1 - i))
          (pos_threeTwoThreeList (a + b - q) (a - 1 - i)) := by
    rw [Finset.sum_image (fun i hi j hj h ↦ by
      have := (Finset.mem_filter.mp hi).2.1; have := (Finset.mem_filter.mp hj).2.1; omega)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiq : i < q := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have ⟨hia, hib⟩ := (Finset.mem_filter.mp hi).2
    dsimp only [f]
    rw [cutTerm_def, cutLeft_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
      cutRight_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
      cutSub_replicate_zero_append_add, cutQuot_replicate_zero_append_add,
      cutLeft_word323_le (by omega), cutRight_word323_gt (by omega) (by omega),
      word323_cutSub_mod_three_S2 hiq hia hib, word323_cutQuot_mod_three_S2 hiq hia hib]
    simp only [show ¬ (3 * (a - 1 - i) + 2 ≠ 0 ∧ (3 * (a - 1 - i) + 2) % 3 = 1) by omega,
      ↓reduceIte, show (3 * (a - 1 - i) + 2 + r) % 3 = 2 by omega]
    have hL := iterInt_word323 1 i (q - 1 - i)
    simp only [List.replicate_one, List.singleton_append,
      show i + (q - 1 - i) = q - 1 by omega] at hL
    rw [hL, iterInt_word323, show a - 1 - i + (b - (q - 1 - i)) = a + b - q by omega]
  rw [hT0, hT1, hT2]; abel

/-- Unified alternating sum of shifted $D_{3q}$ cuts ($q$ odd, $q \le m$) for every
$c \in \mathbb{N}$. -/
theorem sum_alt_cutSumShift_mod_three_word323 (c : ℕ) {m q : ℕ} (hq : Odd q) (hqm : q ≤ m) :
    ∑ a ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ a) • cutSumShift c (3 * q) (word323 a (m - a)) =
      (motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q)) -
          (2 : ℚ) • sumAltLieOneThreeTwoThree q)
        ⊗ₜ[ℚ]
          (∑ t ∈ Finset.range (m - q + 1),
            ((-1 : ℚ) ^ t) •
              motivicMZV c (threeTwoThreeList (m - q) t) (pos_threeTwoThreeList (m - q) t)) := by
  set m' := m - q
  let L0 : motivicLiePiece (3 * q) :=
    motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q))
  let L : ℕ → motivicLiePiece (3 * q) := fun j ↦
    motivicProjLie (3 * q)
      (motivicMZV 1 (threeTwoThreeList (q - 1) j) (pos_threeTwoThreeList (q - 1) j))
  let R : ℕ → MotivicEulerSum := fun t ↦
    motivicMZV c (threeTwoThreeList m' t) (pos_threeTwoThreeList m' t)
  have hsplit : ∀ a ∈ Finset.range (m + 1),
      ((-1 : ℚ) ^ a) • cutSumShift c (3 * q) (word323 a (m - a)) =
        (if q ≤ m - a then ((-1 : ℚ) ^ a) • (L0 ⊗ₜ[ℚ] R a) else 0) -
        (∑ i ∈ Finset.range q,
          if i ≤ a ∧ q - i ≤ m - a then ((-1 : ℚ) ^ a) • (L (q - 1 - i) ⊗ₜ[ℚ] R (a - i))
          else 0) +
        (∑ i ∈ Finset.range q,
          if i + 1 ≤ a ∧ q - 1 - i ≤ m - a then ((-1 : ℚ) ^ a) • (L i ⊗ₜ[ℚ] R (a - 1 - i))
          else 0) := by
    intro a ha; have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [cutSumShift_mod_three_word323 c a (m - a) q hq (by omega),
      show a + (m - a) - q = m' by omega, smul_add, smul_sub, Finset.smul_sum, Finset.smul_sum,
      Finset.sum_filter, Finset.sum_filter]
    congr 1; congr 1; split_ifs <;> simp [L0, R]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS0 : ∑ a ∈ Finset.range (m + 1),
        (if q ≤ m - a then ((-1 : ℚ) ^ a) • (L0 ⊗ₜ[ℚ] R a) else 0) =
      L0 ⊗ₜ[ℚ] (∑ t ∈ Finset.range (m' + 1), ((-1 : ℚ) ^ t) • R t) := by
    rw [← Finset.sum_filter, tmul_sum, show (Finset.range (m + 1)).filter (fun a ↦ q ≤ m - a) =
      Finset.range (m' + 1) by ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    exact Finset.sum_congr rfl fun t _ ↦ (tmul_smul _ _ _).symm
  have hq_even : Even (q - 1) := by obtain ⟨k, rfl⟩ := hq; exact ⟨k, by omega⟩
  have hS1 : ∑ a ∈ Finset.range (m + 1), ∑ i ∈ Finset.range q,
        (if i ≤ a ∧ q - i ≤ m - a then ((-1 : ℚ) ^ a) • (L (q - 1 - i) ⊗ₜ[ℚ] R (a - i)) else 0) =
      sumAltLieOneThreeTwoThree q ⊗ₜ[ℚ] (∑ t ∈ Finset.range (m' + 1), ((-1 : ℚ) ^ t) • R t) := by
    rw [Finset.sum_comm, sumAltLieOneThreeTwoThree_def, sum_tmul]
    refine Finset.sum_bij (fun i _ ↦ q - 1 - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj ↦ ⟨q - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩) ?_
    intro i hi; have hiq : i < q := Finset.mem_range.mp hi
    rw [← Finset.sum_filter, ← smul_tmul', tmul_sum, Finset.smul_sum]
    refine Finset.sum_bij (fun a _ ↦ a - i)
      (fun a ha ↦ Finset.mem_range.mpr (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have := (Finset.mem_filter.mp ha).2; omega))
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have := (Finset.mem_filter.mp ha₁).2.1; have := (Finset.mem_filter.mp ha₂).2.1; omega)
      (fun t ht ↦ ⟨t + i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by omega,
          by have := Finset.mem_range.mp ht; omega⟩, by omega⟩) ?_
    intro a ha; have hia : i ≤ a := (Finset.mem_filter.mp ha).2.1
    rw [tmul_smul, smul_smul]; congr 1
    have hpar : (-1 : ℚ) ^ (q - 1 - i) = (-1 : ℚ) ^ i := by
      have hmul : (-1 : ℚ) ^ (q - 1 - i) * (-1 : ℚ) ^ i = 1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ q - 1), hq_even.neg_pow, one_pow]
      have hsq : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by
        rw [← pow_add, ← two_mul, (even_two_mul i).neg_pow, one_pow]
      calc (-1 : ℚ) ^ (q - 1 - i)
          = ((-1 : ℚ) ^ (q - 1 - i) * (-1 : ℚ) ^ i) * (-1 : ℚ) ^ i := by
            rw [mul_assoc, hsq, mul_one]
        _ = (-1 : ℚ) ^ i := by rw [hmul, one_mul]
    rw [hpar, ← pow_add, show i + (a - i) = a by omega]
  have hS2 : ∑ a ∈ Finset.range (m + 1), ∑ i ∈ Finset.range q,
        (if i + 1 ≤ a ∧ q - 1 - i ≤ m - a then ((-1 : ℚ) ^ a) • (L i ⊗ₜ[ℚ] R (a - 1 - i))
         else 0) =
      -(sumAltLieOneThreeTwoThree q ⊗ₜ[ℚ] (∑ t ∈ Finset.range (m' + 1), ((-1 : ℚ) ^ t) • R t)) := by
    rw [Finset.sum_comm, sumAltLieOneThreeTwoThree_def, sum_tmul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiq : i < q := Finset.mem_range.mp hi
    rw [← Finset.sum_filter, ← smul_tmul', tmul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun a _ ↦ a - 1 - i)
      (fun a ha ↦ Finset.mem_range.mpr (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have := (Finset.mem_filter.mp ha).2; omega))
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have := (Finset.mem_filter.mp ha₁).2.1; have := (Finset.mem_filter.mp ha₂).2.1; omega)
      (fun t ht ↦ ⟨t + 1 + i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by omega,
          by have := Finset.mem_range.mp ht; omega⟩, by omega⟩) ?_
    intro a ha; have hia : i + 1 ≤ a := (Finset.mem_filter.mp ha).2.1
    rw [tmul_smul, smul_smul, ← neg_smul]; congr 1
    rw [← pow_add, show (-1 : ℚ) ^ a = (-1 : ℚ) ^ (1 + (i + (a - 1 - i))) by congr 1; omega,
      pow_add, pow_one]; ring
  rw [hS0, hS1, hS2, sub_tmul, ← smul_tmul', two_smul]; abel

/-- Exact $D_{3q}$ ($q$ odd, $q \le k$) on `sumAltMotivicThreeTwoThree k`. -/
theorem deriv_mod_three_sumAltMotivicThreeTwoThree {k q : ℕ} (hq : Odd q) (hqk : q ≤ k) :
    motivicDeriv (3 * q) (sumAltMotivicThreeTwoThree k) =
      (motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q)) -
          (2 : ℚ) • sumAltLieOneThreeTwoThree q)
        ⊗ₜ[ℚ] sumAltMotivicThreeTwoThree (k - q) := by
  have hodd : Odd (3 * q) := (by decide : Odd 3).mul hq
  rw [sumAltMotivicThreeTwoThree_def, sumAltMotivicThreeTwoThree_def, map_sum,
    ← sum_alt_cutSumShift_mod_three_word323 0 hq hqk]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeTwoThree,
    List.replicate_zero, List.nil_append, motivicDeriv_iterInt_eq_cutSumShift_zero hodd]

private lemma cutTerm_zero_cons_mod_three {a b q : ℕ} (hq : Odd q) (hqab : q ≤ a + b) :
    cutTerm (3 * q) .zero (.zero :: word323 a b) .pos 0 =
      if a < q then
        motivicProjLie (3 * q)
            (motivicMZV 1 (threeTwoThreeList (q - 1) a) (pos_threeTwoThreeList (q - 1) a))
          ⊗ₜ[ℚ] motivicMZV 0 (List.replicate (a + b + 1 - q) 3)
            (pos_replicate_three (a + b + 1 - q))
      else 0 := by
  set w := word323 a b
  have hq1 : 1 ≤ q := hq.pos
  have hlen : (.zero :: w).length = 3 * a + 3 + 3 * b := by simp [w, length_word323]; omega
  have hright : cutRight .zero (.zero :: w) .pos (3 * q) 0 =
      w[3 * q - 1]'(by rw [length_word323]; omega) := by
    rw [cutRight_of_add_lt_length (by omega),
      show (.zero :: w)[0 + 3 * q]'(by omega) = (.zero :: w)[(3 * q - 1) + 1]'(by omega) by
        congr 1; omega,
      List.getElem_cons_succ]
  split_ifs with haq
  · rw [cutTerm_def, cutLeft_zero, hright, word323_getElem_gt (by omega) (by omega)]
    simp only [show (3 * q - 1) % 3 = 2 by omega, ↓reduceIte]
    have hsub : cutSub (.zero :: w) (3 * q) 0 =
        List.replicate 1 .zero ++ word323 a (q - 1 - a) := by
      have hslen := length_cutSub_of_add_le (w := .zero :: w) (r := 3 * q) (p := 0) (by omega)
      have hlen' : (cutSub (.zero :: w) (3 * q) 0).length =
          (List.replicate 1 LevelTwoLetter.zero ++ word323 a (q - 1 - a)).length := by
        rw [hslen, List.length_append, List.length_replicate, length_word323]; omega
      apply List.ext_getElem hlen'
      intro j hj1 _
      have hj : j < 3 * q := hslen ▸ hj1
      simp only [cutSub_def, List.drop_zero, List.getElem_take, List.replicate_one,
        List.singleton_append]
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_succ]
        rcases lt_or_ge j' (3 * a) with h1 | h1
        · rw [word323_getElem_lt h1, word323_getElem_lt h1]
        · rcases eq_or_lt_of_le h1 with rfl | h2
          · rw [word323_getElem_mid0, word323_getElem_mid0]
          · rcases eq_or_lt_of_le (by omega : 3 * a + 1 ≤ j') with rfl | h3
            · rw [word323_getElem_mid1, word323_getElem_mid1]
            · rw [word323_getElem_gt (by omega) (by omega),
                word323_getElem_gt (by omega) (by omega)]
    have hquot : cutQuot (.zero :: w) (3 * q) 0 =
        List.replicate 0 .zero ++ word3 (a + b + 1 - q) := by
      rw [cutQuot_def, List.take_zero, List.nil_append, zero_add,
        show 3 * q = (3 * q - 1) + 1 by omega, List.drop_succ_cons,
        List.replicate_zero, List.nil_append]
      apply List.ext_getElem (by rw [List.length_drop, length_word323, length_word3]; omega)
      intro j hj1 _
      have hj : j < 3 * (a + b + 1 - q) := by
        rw [List.length_drop, length_word323] at hj1; omega
      rw [List.getElem_drop, word323_getElem_gt (by omega) (by omega), word3_getElem hj]
      simp [show (3 * q - 1 + j) % 3 = 2 ↔ j % 3 = 0 by omega]
    rw [hsub, hquot, iterInt_word323, iterInt_word3, show a + (q - 1 - a) = q - 1 by omega]
  · refine cutTerm_eq_zero_of_same_end (by omega) (by omega) ?_
    rw [cutLeft_zero, hright, word323_getElem_lt (by omega)]
    simp [show (3 * q - 1) % 3 ≠ 0 by omega]

/-- Exact $D_{3q}$ ($q$ odd, $q < k$) on `sumAltMotivicOneThreeTwoThree k`. -/
theorem deriv_mod_three_sumAltMotivicOneThreeTwoThree {k q : ℕ} (hq : Odd q) (hqk : q < k) :
    motivicDeriv (3 * q) (sumAltMotivicOneThreeTwoThree k) =
      sumAltLieOneThreeTwoThree q ⊗ₜ[ℚ]
          motivicMZV 0 (List.replicate (k - q) 3) (pos_replicate_three (k - q)) +
      (motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q)) -
          (2 : ℚ) • sumAltLieOneThreeTwoThree q)
        ⊗ₜ[ℚ] sumAltMotivicOneThreeTwoThree (k - q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hodd : Odd (3 * q) := (by decide : Odd 3).mul hq
  rw [sumAltMotivicOneThreeTwoThree_def, map_sum]
  have hsplit : ∀ a ∈ Finset.range (m + 1),
      motivicDeriv (3 * q)
          (((-1 : ℚ) ^ a) •
            motivicMZV 1 (threeTwoThreeList m a) (pos_threeTwoThreeList m a)) =
        (if a < q then
          ((-1 : ℚ) ^ a) •
            (motivicProjLie (3 * q)
                (motivicMZV 1 (threeTwoThreeList (q - 1) a) (pos_threeTwoThreeList (q - 1) a))
              ⊗ₜ[ℚ] motivicMZV 0 (List.replicate (m + 1 - q) 3)
                (pos_replicate_three (m + 1 - q)))
        else 0) +
        ((-1 : ℚ) ^ a) • cutSumShift 1 (3 * q) (word323 a (m - a)) := by
    intro a ha; have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [map_smul, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeTwoThree,
      List.replicate_one, List.singleton_append,
      motivicDeriv_iterInt_zero_cons_eq_cutSumShift hodd (by rw [length_word323]; omega),
      smul_add, cutTerm_zero_cons_mod_three hq (by omega),
      show a + (m - a) + 1 - q = m + 1 - q by omega]
    congr 1; split_ifs <;> simp
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter, sumAltLieOneThreeTwoThree_def, sum_tmul,
      show (Finset.range (m + 1)).filter (fun a ↦ a < q) = Finset.range q by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    exact Finset.sum_congr rfl fun a _ ↦ (smul_tmul' _ _ _).symm
  · rw [sum_alt_cutSumShift_mod_three_word323 1 hq (by omega), sumAltMotivicOneThreeTwoThree_def,
      show m + 1 - q = m - q + 1 by omega, Nat.add_sub_cancel]

/-- Exact $D_{3q}$ derivation ($q$ odd, $q < k$) on
$\zeta^{\mathfrak{m}}(3_k) - 2\sum_{\alpha+\beta=k-1}(-1)^\alpha
\zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$. -/
theorem deriv_mod_three_rhs_bar21 {k q : ℕ} (hq : Odd q) (hqk : q < k) :
    motivicDeriv (3 * q)
        (motivicMZV 0 (List.replicate k 3) (pos_replicate_three k) -
          (2 : ℚ) • sumAltMotivicOneThreeTwoThree k) =
      (motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q)) -
          (2 : ℚ) • sumAltLieOneThreeTwoThree q)
        ⊗ₜ[ℚ]
          (motivicMZV 0 (List.replicate (k - q) 3) (pos_replicate_three (k - q)) -
            (2 : ℚ) • sumAltMotivicOneThreeTwoThree (k - q)) := by
  rw [map_sub, map_smul, deriv_mod_three_replicate_three hq hqk,
    deriv_mod_three_sumAltMotivicOneThreeTwoThree hq hqk]
  set A := motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q))
  set B := sumAltLieOneThreeTwoThree q
  set X := motivicMZV 0 (List.replicate (k - q) 3) (pos_replicate_three (k - q))
  set Y := sumAltMotivicOneThreeTwoThree (k - q)
  rw [sub_tmul, sub_tmul, tmul_sub, tmul_sub, ← smul_tmul', ← smul_tmul', ← smul_tmul',
    tmul_smul, tmul_smul, smul_add, smul_sub]
  abel

end DerivModThree

/-! ### Section 5 Base Cases and Inductive Steps for `(1.5)` and `(1.6)` -/

section SectionFiveInduction

/-- Base case $k = 0$: $2\,\zeta^{\mathfrak{m}}(\overline{2}) = -\zeta^{\mathfrak{m}}(2)$. -/
theorem bar21bar2_motivic_zero :
    (2 : ℚ) ^ (3 * 0 + 1) • motivicEulerSum 0 (idxBar21Bar2 0) =
      -sumAltMotivicThreeTwoThree 0 := by
  rw [idxBar21Bar2_def, idxBar21_zero, List.nil_append, sumAltMotivicThreeTwoThree_zero]
  obtain ⟨c, hc_sh, hc_eq⟩ := prop_singleES_even (s := 1) (d := 1) le_rfl le_rfl
  have hrep : List.replicate 1 (SignedIndex.ofNeg (by omega : 1 ≤ 2 * 1)) = [.neg 2] := rfl
  have hc_eq' : motivicEulerSum 0 [.neg 2] = c • motivicZeta 2 := by simpa [hrep] using hc_eq
  have hval : c = -1 / 2 := by
    rw [shenHeCoeff_one_one] at hc_sh
    exact Rat.cast_injective (show (c : ℂ) = ((-1 / 2 : ℚ) : ℂ) by rw [hc_sh]; push_cast; ring)
  rw [hc_eq', hval, smul_smul]; norm_num

/-- Base case $k = 0$ for $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k)$: both sides equal $1$. -/
theorem bar21_motivic_zero :
    (2 : ℚ) ^ (3 * 0) • motivicEulerSum 0 (idxBar21 0) =
      motivicMZV 0 (List.replicate 0 3) (pos_replicate_three 0) -
        (2 : ℚ) • sumAltMotivicOneThreeTwoThree 0 := by
  rw [idxBar21_zero, sumAltMotivicOneThreeTwoThree_zero, smul_zero, sub_zero, mul_zero, pow_zero,
    one_smul, motivicMZV_eq_eulerSum]
  simp [motivicEulerSum_eq_iterInt, motivicIterInt_nil]

/-- Base case $k = 0$ of $2^{3k+1}\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_k, 1) =
\zeta_1^{\mathfrak{m}}(3_k)$: both sides equal $0$. -/
theorem oneBar2One_motivic_zero :
    (2 : ℚ) ^ (3 * 0 + 1) • motivicEulerSum 0 (idxOneBar2One 0) =
      motivicMZV 1 (List.replicate 0 3) (pos_replicate_three 0) := by
  rw [idxOneBar2One_def, idxOneBar2_zero, List.nil_append, motivicMZV_eq_eulerSum,
    motivicEulerSum_eq_iterInt, motivicEulerSum_eq_iterInt]
  have h1 : eulerWord 0 [.pos 1] = List.replicate 1 .pos := by
    rw [eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  have h2 : eulerWord 1 (SignedIndex.ofPosList (List.replicate 0 3) (pos_replicate_three 0)) =
      List.replicate 1 .zero := by
    change eulerWord 1 (SignedIndex.ofPosList [] _) = _
    rw [SignedIndex.ofPosList_nil, eulerWord_eq_replicate_append, eulerWord_zero_nil,
      List.append_nil]
  rw [h1, h2, motivicIterInt_replicate_eq_zero le_rfl LevelTwoLetter.isLevelOne_pos,
    motivicIterInt_replicate_eq_zero le_rfl LevelTwoLetter.isLevelOne_zero, smul_zero]

private lemma isAdmissible_idxBar21Bar2 (k : ℕ) : IsAdmissibleEuler (idxBar21Bar2 k) := by
  rw [idxBar21Bar2_def, isAdmissibleEuler_iff]
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  decide

private lemma isAdmissible_replicate_three {k : ℕ} (hk : 1 ≤ k) :
    IsAdmissibleEuler (SignedIndex.ofPosList (List.replicate k 3) (pos_replicate_three k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero =>
    change IsAdmissibleEuler (SignedIndex.ofPosList [3] _)
    rw [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil, isAdmissibleEuler_singleton]
    intro h; exact absurd (congrArg (fun x : SignedIndex ↦ (x.abs : ℕ)) h) (by decide)
  | succ m ih =>
    change IsAdmissibleEuler (SignedIndex.ofPosList (3 :: List.replicate (m + 1) 3) _)
    rw [SignedIndex.ofPosList_cons, isAdmissibleEuler_cons]
    · exact ih (by omega)
    · change SignedIndex.ofPosList (3 :: List.replicate m 3) _ ≠ []
      rw [SignedIndex.ofPosList_cons]; exact List.cons_ne_nil _ _

/-- Inductive step for $2^{3k}\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k)$: given the evaluations of
$\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_l, \overline{2})$,
$\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_l)$, and
$\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_l, 1)$ for all $l < k$ ($k \ge 1$) together with
`MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`, proves the evaluation at $k$. -/
theorem bar21_motivic_step (hconj : HiroseSatoAlternatingTwoOneConjecture) {k : ℕ} (hk : 1 ≤ k)
    (ih14 : ∀ l < k,
      (2 : ℚ) ^ (3 * l + 1) • motivicEulerSum 0 (idxBar21Bar2 l) = -sumAltMotivicThreeTwoThree l)
    (ih15 : ∀ l < k,
      (2 : ℚ) ^ (3 * l) • motivicEulerSum 0 (idxBar21 l) =
        motivicMZV 0 (List.replicate l 3) (pos_replicate_three l) -
          (2 : ℚ) • sumAltMotivicOneThreeTwoThree l)
    (ih16 : ∀ l < k,
      (2 : ℚ) ^ (3 * l + 1) • motivicEulerSum 0 (idxOneBar2One l) =
        motivicMZV 1 (List.replicate l 3) (pos_replicate_three l)) :
    (2 : ℚ) ^ (3 * k) • motivicEulerSum 0 (idxBar21 k) =
      motivicMZV 0 (List.replicate k 3) (pos_replicate_three k) -
        (2 : ℚ) • sumAltMotivicOneThreeTwoThree k := by
  have hwtL : (2 : ℚ) ^ (3 * k) • motivicEulerSum 0 (idxBar21 k) ∈ motivicWeightPiece (3 * k) := by
    refine Submodule.smul_mem _ _ ?_
    have h := motivicEulerSum_mem_weightPiece 0 (idxBar21 k)
    rwa [zero_add, weight_idxBar21] at h
  have hwtR : motivicMZV 0 (List.replicate k 3) (pos_replicate_three k) -
      (2 : ℚ) • sumAltMotivicOneThreeTwoThree k ∈ motivicWeightPiece (3 * k) := by
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _
      (sumAltMotivicOneThreeTwoThree_mem_weightPiece k))
    rw [motivicMZV_eq_eulerSum]
    have h := motivicEulerSum_mem_weightPiece 0
      (SignedIndex.ofPosList (List.replicate k 3) (pos_replicate_three k))
    rwa [zero_add, weight_ofPosList_replicate_three] at h
  refine eq_of_motivicDeriv_eq_of_period_eq (by omega) hwtL hwtR ?_ ?_
  · intro r hodd hlt
    have hr2 : r % 2 = 1 := Nat.odd_iff.mp hodd
    rcases (by omega : r % 6 = 1 ∨ r % 6 = 3 ∨ r % 6 = 5) with hr1 | hr3 | hr5
    · rcases eq_or_ne r 1 with rfl | hr_ne1
      · rw [map_smul, lem_D1 (idxBar21_not_mem_neg_one k), smul_zero, map_sub, map_smul,
          motivicMZV_eq_eulerSum, lem_D1 (not_mem_neg_one_ofPosList _ _),
          deriv_one_sumAltMotivicOneThreeTwoThree, smul_zero, sub_zero]
      · obtain ⟨q, rfl⟩ : ∃ q, r = 3 * q + 1 := ⟨r / 3, by omega⟩
        have hq : Even q := ⟨q / 2, by omega⟩
        have hqk : q < k := by omega
        rw [map_smul, deriv_mod_one_idxBar21 hq hqk, deriv_mod_one_rhs_bar21 hq hqk]
        have hpow : (2 : ℚ) ^ (3 * k) =
            (2 : ℚ) * ((2 : ℚ) ^ (3 * q + 1) * (2 : ℚ) ^ (3 * (k - 1 - q) + 1)) := by
          rw [← pow_add, ← pow_succ']; congr 1; omega
        rw [hpow, mul_smul, mul_smul, ← tmul_smul, smul_tmul', ← map_smul,
          ih16 q hqk, ih14 (k - 1 - q) (by omega), tmul_neg, smul_neg, ← neg_smul]
    · obtain ⟨q, rfl⟩ : ∃ q, r = 3 * q := ⟨r / 3, by omega⟩
      have hq : Odd q := ⟨q / 2, by omega⟩
      have hqk : q < k := by omega
      rw [map_smul, deriv_mod_three_idxBar21 hq hqk, deriv_mod_three_rhs_bar21 hq hqk]
      have hpow : (2 : ℚ) ^ (3 * k) = (2 : ℚ) ^ (3 * q) * (2 : ℚ) ^ (3 * (k - q)) := by
        rw [← pow_add]; congr 1; omega
      have hL : motivicProjLie (3 * q) ((2 : ℚ) ^ (3 * q) • motivicEulerSum 0 (idxBar21 q)) =
          motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q)) -
            (2 : ℚ) • sumAltLieOneThreeTwoThree q := by
        rw [ih15 q hqk, map_sub, map_smul, motivicProjLie_sumAltMotivicOneThreeTwoThree]
      rw [hpow, mul_smul, ← tmul_smul, smul_tmul', ← map_smul, hL,
        ih15 (k - q) (by have := hq.pos; omega)]
    · obtain ⟨q, rfl⟩ : ∃ q, r = 3 * q + 2 := ⟨r / 3, by omega⟩
      have hq : Odd q := ⟨q / 2, by omega⟩
      have hqk : q < k := by omega
      rw [map_smul, deriv_mod_five_idxBar21 hq hqk, deriv_mod_five_rhs_bar21 hq hqk]
      have hpow : (2 : ℚ) ^ (3 * k) =
          (2 : ℚ) * ((2 : ℚ) ^ (3 * q + 1) * (2 : ℚ) ^ (3 * (k - 1 - q) + 1)) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      have hL : motivicProjLie (3 * q + 2)
            ((2 : ℚ) ^ (3 * q + 1) • motivicEulerSum 0 (idxBar21Bar2 q)) =
          -sumAltLieThreeTwoThree q := by
        rw [ih14 q hqk, map_neg, motivicProjLie_sumAltMotivicThreeTwoThree]
      rw [hpow, mul_smul, mul_smul, ← tmul_smul, smul_tmul', ← map_smul, hL,
        ih16 (k - 1 - q) (by omega), neg_tmul, smul_neg, ← neg_smul]
  · have hreal := (hconj k hk).2.2
    rw [map_smul, map_sub, map_smul, Rat.smul_def, Rat.smul_def, motivicPeriod_eulerSum,
      motivicPeriod_sumAltMotivicOneThreeTwoThree, motivicMZV_eq_eulerSum, motivicPeriod_eulerSum,
      ascEulerSumReg_zero_of_admissible (isAdmissible_replicate_three hk),
      ascEulerSum_ofPosList (pos_replicate_three k) (fun hne ↦ by
        have := List.mem_replicate.mp (List.getLast_mem hne); omega),
      idxBar21_def]
    simpa [threeTwoThreeList_def] using hreal

/-- Inductive step for $2^{3k+1}\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k, \overline{2})$: given
the evaluation of $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_l, \overline{2})$ for $l < k$, the
evaluation of $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_l)$ for $l \le k$ ($k \ge 1$), and
`MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`, proves the evaluation at $k$. -/
theorem bar21bar2_motivic_step (hconj : HiroseSatoAlternatingTwoOneConjecture) {k : ℕ} (hk : 1 ≤ k)
    (ih14 : ∀ l < k,
      (2 : ℚ) ^ (3 * l + 1) • motivicEulerSum 0 (idxBar21Bar2 l) = -sumAltMotivicThreeTwoThree l)
    (ih15 : ∀ l ≤ k,
      (2 : ℚ) ^ (3 * l) • motivicEulerSum 0 (idxBar21 l) =
        motivicMZV 0 (List.replicate l 3) (pos_replicate_three l) -
          (2 : ℚ) • sumAltMotivicOneThreeTwoThree l) :
    (2 : ℚ) ^ (3 * k + 1) • motivicEulerSum 0 (idxBar21Bar2 k) = -sumAltMotivicThreeTwoThree k := by
  have hwtL : (2 : ℚ) ^ (3 * k + 1) • motivicEulerSum 0 (idxBar21Bar2 k) ∈
      motivicWeightPiece (3 * k + 2) := by
    refine Submodule.smul_mem _ _ ?_
    have h := motivicEulerSum_mem_weightPiece 0 (idxBar21Bar2 k)
    rwa [zero_add, weight_idxBar21Bar2] at h
  have hwtR : -sumAltMotivicThreeTwoThree k ∈ motivicWeightPiece (3 * k + 2) :=
    Submodule.neg_mem _ (sumAltMotivicThreeTwoThree_mem_weightPiece k)
  refine eq_of_motivicDeriv_eq_of_period_eq (by omega) hwtL hwtR ?_ ?_
  · intro r hodd hlt
    have hr2 : r % 2 = 1 := Nat.odd_iff.mp hodd
    rcases (by omega : r % 6 = 1 ∨ r % 6 = 3 ∨ r % 6 = 5) with hr1 | hr3 | hr5
    · rw [map_smul, map_neg, deriv_mod_one_idxBar21Bar2 hodd (by omega) hr1,
        deriv_mod_one_sumAltMotivicThreeTwoThree k hodd hr1, smul_zero, neg_zero]
    · obtain ⟨q, rfl⟩ : ∃ q, r = 3 * q := ⟨r / 3, by omega⟩
      have hq : Odd q := ⟨q / 2, by omega⟩
      have hqk : q ≤ k := by omega
      rw [map_smul, map_neg, deriv_mod_three_idxBar21Bar2 hq hqk,
        deriv_mod_three_sumAltMotivicThreeTwoThree hq hqk]
      have hpow : (2 : ℚ) ^ (3 * k + 1) = (2 : ℚ) ^ (3 * q) * (2 : ℚ) ^ (3 * (k - q) + 1) := by
        rw [← pow_add]; congr 1; omega
      have hL : motivicProjLie (3 * q) ((2 : ℚ) ^ (3 * q) • motivicEulerSum 0 (idxBar21 q)) =
          motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q)) -
            (2 : ℚ) • sumAltLieOneThreeTwoThree q := by
        rw [ih15 q hqk, map_sub, map_smul, motivicProjLie_sumAltMotivicOneThreeTwoThree]
      rw [hpow, mul_smul, ← tmul_smul, smul_tmul', ← map_smul, hL,
        ih14 (k - q) (by have := hq.pos; omega), tmul_neg]
    · obtain ⟨q, rfl⟩ : ∃ q, r = 3 * q + 2 := ⟨r / 3, by omega⟩
      have hq : Odd q := ⟨q / 2, by omega⟩
      have hqk : q < k := by omega
      rw [map_smul, map_neg, deriv_mod_five_idxBar21Bar2 hq hqk,
        deriv_mod_five_sumAltMotivicThreeTwoThree hq hqk.le]
      have hpow : (2 : ℚ) ^ (3 * k + 1) =
          (2 : ℚ) ^ (3 * q + 1) * (2 : ℚ) ^ (3 * (k - q)) := by
        rw [← pow_add]; congr 1; omega
      have hL : motivicProjLie (3 * q + 2)
            ((2 : ℚ) ^ (3 * q + 1) • motivicEulerSum 0 (idxBar21Bar2 q)) =
          -sumAltLieThreeTwoThree q := by
        rw [ih14 q hqk, map_neg, motivicProjLie_sumAltMotivicThreeTwoThree]
      rw [hpow, mul_smul, ← tmul_smul, smul_tmul', ← map_smul, hL,
        idxOneBar2_def, zhao_one_neg_two_motivic (k - q), neg_tmul]
  · have hreal := (hconj k hk).1
    rw [map_smul, map_neg, Rat.smul_def, motivicPeriod_eulerSum,
      ascEulerSumReg_zero_of_admissible (isAdmissible_idxBar21Bar2 k),
      motivicPeriod_sumAltMotivicThreeTwoThree, idxBar21Bar2_def, idxBar21_def]
    simpa using hreal

end SectionFiveInduction

/-! ### Subsubsection 5.2.2 and 5.3.2 Errata Counterexamples ($r = 5$) -/

section ErrataCounterexamples

/-- Pure tensor non-vanishing over $\mathbb{Q}$: if $u \ne 0$ and $v \ne 0$ in $\mathbb{Q}$-vector
spaces $M, N$, then $u \otimes_{\mathbb{Q}} v \ne 0$. -/
theorem tmul_ne_zero_of_ne_zero {M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] {u : M} {v : N} (hu : u ≠ 0) (hv : v ≠ 0) :
    u ⊗ₜ[ℚ] v ≠ 0 := by
  intro h0
  have hinj_u : Function.Injective (LinearMap.toSpanSingleton ℚ M u) := fun a b h ↦ by
    have hsub : (a - b) • u = 0 := by simpa [sub_smul] using sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu)
  have hinj_v : Function.Injective (LinearMap.toSpanSingleton ℚ N v) := fun a b h ↦ by
    have hsub : (a - b) • v = 0 := by simpa [sub_smul] using sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton ℚ M u)
    (LinearMap.ker_eq_bot.mpr hinj_u)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton ℚ N v)
    (LinearMap.ker_eq_bot.mpr hinj_v)
  have hφu : φ u = 1 := by simpa using LinearMap.congr_fun hφ (1 : ℚ)
  have hψv : ψ v = 1 := by simpa using LinearMap.congr_fun hψ (1 : ℚ)
  have h1 : (TensorProduct.rid ℚ ℚ).toLinearMap (TensorProduct.map φ ψ (u ⊗ₜ[ℚ] v)) = 0 := by
    rw [h0, map_zero, map_zero]
  simp only [TensorProduct.map_tmul, hφu, hψv, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
    one_smul] at h1
  exact one_ne_zero h1

/-- Endpoint discrepancy at $n = 0, r = 5, k = 2, p = 0$ in
$\rho(\{\overline{2}, 1\}_2, \overline{2})$: $a_0 = 0 \ne -1 = a_6$. -/
theorem sec522_cut_endpoints_ne :
    cutLeft .zero (eulerWord 0 (idxBar21Bar2 2)) .pos 0 ≠
      cutRight .zero (eulerWord 0 (idxBar21Bar2 2)) .pos 5 0 := by
  rw [eulerWord_idxBar21Bar2]
  have hev : Even 2 := by decide
  simp only [hev, ↓reduceIte]
  rw [cutLeft_zero, cutRight_pWord6_add (a := 0) (s₀ := 4) (N := 8) (r := 5) (m := 0)
    (by rw [isValidEnd6_iff]; left; decide) (by omega)]
  decide

/-- Exact $D_5$-derivation at $k = 2$:
$D_5 \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_2, \overline{2}) =
\zeta^{\mathfrak{l}}(\overline{2}, 1, \overline{2}) \otimes
\zeta^{\mathfrak{m}}(1, \overline{2})$. -/
theorem sec522_deriv_five_bar21bar2_two :
    motivicDeriv 5 (motivicEulerSum 0 (idxBar21Bar2 2)) =
      motivicProjLie 5 (motivicEulerSum 0 (idxBar21Bar2 1)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxOneBar2 1) := by
  simpa using deriv_mod_five_idxBar21Bar2 (k := 2) (q := 1) odd_one (by omega)

/-- Non-vanishing of the right tensor factor $\zeta^{\mathfrak{m}}(1, \overline{2})$
in `sec522_deriv_five_bar21bar2_two` (independent of `HiroseSatoAlternatingTwoOneConjecture`). -/
theorem sec522_idxOneBar2_one_ne_zero :
    motivicEulerSum 0 (idxOneBar2 1) ≠ 0 := by
  intro h0
  have hz := zhao_one_neg_two_motivic 1
  rw [← idxOneBar2_def, h0, smul_zero] at hz
  have hper := congrArg motivicPeriod hz.symm
  rw [map_zero, motivicMZV_eq_eulerSum, motivicPeriod_eulerSum,
    ascEulerSumReg_zero_of_admissible (isAdmissible_replicate_three le_rfl),
    ascEulerSum_ofPosList (pos_replicate_three 1) (fun hne ↦ by
      have := List.mem_replicate.mp (List.getLast_mem hne); omega),
    List.replicate_one] at hper
  exact (mzv_singleton_pos (by decide : 2 ≤ 3)).ne' hper

/-- Whenever $\zeta^{\mathfrak{l}}(\overline{2}, 1, \overline{2}) \ne 0$ in $\mathcal{L}^2_5$, the
derivation $D_5 \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_2, \overline{2})$ is nonzero. -/
theorem sec522_deriv_five_bar21bar2_two_ne_zero
    (hlie : motivicProjLie 5 (motivicEulerSum 0 (idxBar21Bar2 1)) ≠ 0) :
    motivicDeriv 5 (motivicEulerSum 0 (idxBar21Bar2 2)) ≠ 0 := by
  rw [sec522_deriv_five_bar21bar2_two]
  exact tmul_ne_zero_of_ne_zero hlie sec522_idxOneBar2_one_ne_zero

/-- Exact $D_5$-derivation on $-\sum_{\alpha+\beta=2} (-1)^\alpha
\zeta^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$:
$D_5\bigl(-\sum_{\alpha+\beta=2} (-1)^\alpha \zeta^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)\bigr) =
-\bigl(\sum_{\alpha+\beta=1} (-1)^\alpha \zeta^{\mathfrak{l}}(3_\alpha, 2, 3_\beta)\bigr) \otimes
\zeta^{\mathfrak{m}}(3)$. -/
theorem sec522_rhs_deriv_five_two :
    motivicDeriv 5 (-sumAltMotivicThreeTwoThree 2) =
      -(sumAltLieThreeTwoThree 1 ⊗ₜ[ℚ]
        motivicMZV 0 (List.replicate 1 3) (pos_replicate_three 1)) := by
  rw [map_neg]
  simpa using congrArg Neg.neg
    (deriv_mod_five_sumAltMotivicThreeTwoThree (k := 2) (q := 1) odd_one (by omega))

/-- Endpoint discrepancy at $n = 0, r = 5, k = 3, p = 0$ in $\rho(\{\overline{2}, 1\}_3)$:
$a_0 = 0 \ne -1 = a_6$. -/
theorem sec532_cut_endpoints_ne :
    cutLeft .zero (eulerWord 0 (idxBar21 3)) .pos 0 ≠
      cutRight .zero (eulerWord 0 (idxBar21 3)) .pos 5 0 := by
  rw [eulerWord_idxBar21]
  have hodd : ¬ Even 3 := by decide
  simp only [hodd, ↓reduceIte]
  rw [cutLeft_zero, cutRight_pWord6_add (a := 0) (s₀ := 4) (N := 9) (r := 5) (m := 0)
    (by rw [isValidEnd6_iff]; right; decide) (by omega)]
  decide

/-- Exact $D_5$-derivation at $k = 3$:
$D_5 \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_3) =
\zeta^{\mathfrak{l}}(\overline{2}, 1, \overline{2}) \otimes
\zeta^{\mathfrak{m}}(1, \overline{2}, 1)$. -/
theorem sec532_deriv_five_bar21_three :
    motivicDeriv 5 (motivicEulerSum 0 (idxBar21 3)) =
      motivicProjLie 5 (motivicEulerSum 0 (idxBar21Bar2 1)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxOneBar2One 1) := by
  simpa using deriv_mod_five_idxBar21 (k := 3) (q := 1) odd_one (by omega)

/-- Non-vanishing of the right tensor factor $\zeta^{\mathfrak{m}}(1, \overline{2}, 1)$ in
`sec532_deriv_five_bar21_three`, via the period inequality `ell_one_1_bar2_1_real_neg`. -/
theorem sec532_idxOneBar2One_one_ne_zero :
    motivicEulerSum 0 (idxOneBar2One 1) ≠ 0 := by
  intro h0
  have hper := congrArg motivicPeriod h0
  have h1 : idxOneBar2One 1 = [.pos 1, .neg 2, .pos 1] := by
    simp [idxOneBar2One_def, idxOneBar2_def]
  rw [h1, motivicPeriod_eulerSum, map_zero] at hper
  exact ell_one_1_bar2_1_real_neg.ne hper

/-- Whenever $\zeta^{\mathfrak{l}}(\overline{2}, 1, \overline{2}) \ne 0$ in $\mathcal{L}^2_5$, the
derivation $D_5 \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_3)$ is nonzero. -/
theorem sec532_deriv_five_bar21_three_ne_zero
    (hlie : motivicProjLie 5 (motivicEulerSum 0 (idxBar21Bar2 1)) ≠ 0) :
    motivicDeriv 5 (motivicEulerSum 0 (idxBar21 3)) ≠ 0 := by
  rw [sec532_deriv_five_bar21_three]
  exact tmul_ne_zero_of_ne_zero hlie sec532_idxOneBar2One_one_ne_zero

/-- Exact $D_5$-derivation on $\zeta^{\mathfrak{m}}(3_3) - 2\sum_{\alpha+\beta=2}(-1)^\alpha
\zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$:
$D_5\bigl(\zeta^{\mathfrak{m}}(3_3) - 2\sum_{\alpha+\beta=2}(-1)^\alpha
\zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)\bigr) = -2\bigl(\sum_{\alpha+\beta=1}(-1)^\alpha
\zeta^{\mathfrak{l}}(3_\alpha, 2, 3_\beta)\bigr) \otimes \zeta_1^{\mathfrak{m}}(3)$. -/
theorem sec532_rhs_deriv_five_three :
    motivicDeriv 5
        (motivicMZV 0 (List.replicate 3 3) (pos_replicate_three 3) -
          (2 : ℚ) • sumAltMotivicOneThreeTwoThree 3) =
      (-2 : ℚ) •
        (sumAltLieThreeTwoThree 1 ⊗ₜ[ℚ]
          motivicMZV 1 (List.replicate 1 3) (pos_replicate_three 1)) := by
  simpa using deriv_mod_five_rhs_bar21 (k := 3) (q := 1) odd_one (by omega)

end ErrataCounterexamples

end Papers.arxiv_2309_06925
