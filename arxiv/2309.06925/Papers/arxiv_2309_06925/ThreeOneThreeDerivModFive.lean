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

public import Papers.arxiv_2309_06925.ThreeOneThreeWords

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 6 Derivation for $r \equiv 5 \pmod 6$ (`arXiv:2309.06925v1`)

This module proves the Subsubsection 6.2.2 vanishing identity
`deriv_mod_five_sumMotivicThreeOneThree` in Ce Xu and Jianqiang Zhao, *On some unramified families
of motivic Euler sums* (`arXiv:2309.06925v1`): for odd $r \equiv 5 \pmod 6$ with $r < 3m + 1$,
$$D_r \sum_{\substack{a+b=m \\ 2 \nmid b}} \zeta^{\mathfrak{m}}(3_a, 1, 3_b) = 0.$$

## Main declarations

- `Papers.arxiv_2309_06925.deriv_mod_five_sumMotivicThreeOneThree`: vanishing of $D_r$ on
  $\sum_{a+b=m,\, 2 \nmid b} \zeta^{\mathfrak{m}}(3_a, 1, 3_b)$ for $r \equiv 5 \pmod 6$.

## Source correspondence

Corresponds to Subsubsection 6.2.2 (`\label{sec:D_6n+5-1bar2k1}`) of
`main.tex` (`arXiv:2309.06925v1`):
- Subsubsection 6.2.2 (`\label{sec:D_6n+5-1bar2k1}`): `deriv_mod_five_sumMotivicThreeOneThree`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section DerivModFiveWord313

private lemma getElem_ofFn_reverse {α : Type*} {n : ℕ} (f : Fin n → α) {j : ℕ}
    (hj : j < (List.ofFn f).reverse.length) :
    (List.ofFn f).reverse[j]'hj = f ⟨n - 1 - j, by simp at hj; omega⟩ := by
  rw [List.getElem_reverse]
  have hidx : (List.ofFn f)[(List.ofFn f).length - 1 - j]'(by simp at hj ⊢; omega) =
      (List.ofFn f)[n - 1 - j]'(by simp at hj ⊢; omega) := by
    congr 1; rw [List.length_ofFn]
  rw [hidx, List.getElem_ofFn]

private def word323 (a b : ℕ) : List LevelTwoLetter :=
  word3 a ++ [.pos, .zero] ++ word3 b

private lemma word313_sub_crossing_one_five {q i : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    (List.ofFn fun j : Fin (3 * q + 2) ↦
        if j.1 < 3 * i - 1 then (if (1 + j.1) % 3 = 0 then LevelTwoLetter.pos else .zero)
        else if j.1 = 3 * i - 1 then .pos
        else (if (1 + j.1) % 3 = 1 then .pos else .zero)).reverse =
      .zero :: word313 (q - i) i := by
  have hlen : (.zero :: word313 (q - i) i).length = 3 * q + 2 := by
    rw [List.length_cons, length_word313]; omega
  apply List.ext_getElem (by rw [List.length_reverse, List.length_ofFn, hlen])
  intro j hj1 _
  have hjr : j < 3 * q + 2 := by rw [List.length_reverse, List.length_ofFn] at hj1; exact hj1
  rw [getElem_ofFn_reverse]
  dsimp only
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ j' =>
    simp only [List.getElem_cons_succ, show 3 * q + 2 - 1 - (j' + 1) = 3 * q - j' by omega]
    rcases (by omega : j' < 3 * (q - i) ∨ j' = 3 * (q - i) ∨ j' = 3 * (q - i) + 1 ∨
        3 * (q - i) + 1 < j') with hj_lt | rfl | rfl | hj_gt
    · rw [word313_getElem_lt hj_lt, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [show (1 + (3 * q - j')) % 3 = 1 ↔ j' % 3 = 0 by omega]
    · rw [word313_getElem_mid, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    · rw [word313_getElem_gt (by omega) (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [word313_getElem_gt (by omega) (by omega), ite_eq_left (by omega)]
      simp [show (1 + (3 * q - j')) % 3 = 0 ↔ j' % 3 = 1 by omega]

private lemma word313_sub_crossing_two_five {q i : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q + 1) :
    (List.ofFn fun j : Fin (3 * q + 2) ↦
        if j.1 < 3 * i - 2 then (if (2 + j.1) % 3 = 0 then LevelTwoLetter.pos else .zero)
        else if j.1 = 3 * i - 2 then .pos
        else (if (2 + j.1) % 3 = 1 then .pos else .zero)) =
      .zero :: word313 (i - 1) (q + 1 - i) := by
  have hlen : (.zero :: word313 (i - 1) (q + 1 - i)).length = 3 * q + 2 := by
    rw [List.length_cons, length_word313]; omega
  apply List.ext_getElem (by rw [List.length_ofFn, hlen])
  intro j hj1 _
  have hjr : j < 3 * q + 2 := by rw [List.length_ofFn] at hj1; exact hj1
  rw [List.getElem_ofFn]
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero]
    by_cases hi1' : i = 1
    · subst hi1'; simp
    · have h1 : 0 < 3 * i - 2 := by omega
      simp [h1]
  | succ j' =>
    simp only [List.getElem_cons_succ]
    rcases lt_trichotomy j' (3 * (i - 1)) with hj_lt | hj_eq | hj_gt
    · rw [word313_getElem_lt hj_lt]
      have h1 : j' + 1 < 3 * i - 2 := by omega
      simp only [h1, ↓reduceIte]
      have hiff : (2 + (j' + 1)) % 3 = 0 ↔ j' % 3 = 0 := by omega
      simp [hiff]
    · subst hj_eq
      rw [word313_getElem_mid]
      have h2 : 3 * (i - 1) + 1 = 3 * i - 2 := by omega
      simp [h2]
    · rw [word313_getElem_gt (by omega) (by omega)]
      have h1 : ¬ (j' + 1 < 3 * i - 2) := by omega
      have h2 : ¬ (j' + 1 = 3 * i - 2) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hiff : (2 + (j' + 1)) % 3 = 1 ↔ j' % 3 = 1 := by omega
      simp [hiff]

private lemma word313_sub_post_rev_five (q : ℕ) :
    (List.ofFn fun j : Fin (3 * q + 2) ↦
        if j.1 % 3 = 0 then LevelTwoLetter.pos else .zero).reverse =
      .zero :: word313 q 0 := by
  have hlen : (.zero :: word313 q 0).length = 3 * q + 2 := by
    rw [List.length_cons, length_word313]
  apply List.ext_getElem (by rw [List.length_reverse, List.length_ofFn, hlen])
  intro j hj1 _
  have hjr : j < 3 * q + 2 := by rw [List.length_reverse, List.length_ofFn] at hj1; exact hj1
  rw [getElem_ofFn_reverse]
  dsimp only
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero]
    rw [ite_eq_right (by omega)]
  | succ j' =>
    simp only [List.getElem_cons_succ, show 3 * q + 2 - 1 - (j' + 1) = 3 * q - j' by omega]
    rcases eq_or_lt_of_le (by omega : j' ≤ 3 * q) with hEq | hj_lt
    · subst hEq
      rw [word313_getElem_mid, ite_eq_left (by omega)]
    · rw [word313_getElem_lt hj_lt]
      simp [show (3 * q - j') % 3 = 0 ↔ j' % 3 = 0 by omega]

private lemma deriv_mod_five_word313 {a b q : ℕ} (hr : 3 * q + 2 ≤ 3 * (a + b) + 1)
    (hodd_r : Odd (3 * q + 2)) :
    let r := 3 * q + 2
    motivicDeriv r (motivicMZV 0 (threeOneThreeList (a + b) a)
        (pos_threeOneThreeList (a + b) a)) =
      (∑ i ∈ (Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ b),
        (motivicProjLie r (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (b - (q + 1 - i))) .pos -
          motivicProjLie r (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (b - (q + 1 - i))) .pos)) +
      (if q + 1 ≤ a then
        motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 (a - (q + 1)) b) .pos
      else 0) -
      (if q + 1 ≤ b then
        motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 a (b - (q + 1))) .pos
      else 0) := by
  intro r
  set w := word313 a b
  have hlen : w.length = 3 * a + 1 + 3 * b := length_word313 a b
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeOneThree,
    motivicDeriv_iterInt_eq_sum hodd_r, hlen]
  change ∑ p ∈ Finset.range (3 * a + 1 + 3 * b + 1 - r), cutTerm r .zero w .pos p = _
  set R := Finset.range (3 * a + 1 + 3 * b + 1 - r)
  let S1 : Finset ℕ :=
    ((Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ b)).image (fun i ↦ 3 * (a - i) + 1)
  let S2 : Finset ℕ :=
    ((Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ b)).image (fun i ↦ 3 * (a - i) + 2)
  let S3 : Finset ℕ := if q + 1 ≤ a then {3 * (a - (q + 1)) + 2} else ∅
  let S4 : Finset ℕ := if q + 1 ≤ b then {3 * a + 1} else ∅
  let S : Finset ℕ := S1 ∪ S2 ∪ S3 ∪ S4
  have hS_sub : S ⊆ R := by
    intro p hp
    simp only [S, S1, S2, S3, S4, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc] at hp
    refine Finset.mem_range.mpr ?_
    rcases hp with ((⟨i, ⟨⟨_, _⟩, _, _⟩, rfl⟩ | ⟨i, ⟨⟨_, _⟩, _, _⟩, rfl⟩) | h3) | h4
    · omega
    · omega
    · split_ifs at h3 with hq1
      · rw [Finset.mem_singleton.mp h3]; omega
      · simp at h3
    · split_ifs at h4 with hq1
      · rw [Finset.mem_singleton.mp h4]; omega
      · simp at h4
  have hzero : ∀ p ∈ R, p ∉ S → cutTerm r .zero w .pos p = 0 := by
    intro p hp hpS
    have hp_le : p + r ≤ 3 * a + 1 + 3 * b := by have := Finset.mem_range.mp hp; omega
    refine cutTerm_eq_zero_of_same_end hodd_r.pos (by rw [hlen]; exact hp_le) ?_
    by_cases hpre : p + r ≤ 3 * a
    · rw [cutLeft_word313_le (by omega), cutRight_word313_le hpre]
      rcases (by omega : p = 0 ∨ (p ≠ 0 ∧ p % 3 = 0) ∨ (p ≠ 0 ∧ p % 3 = 1) ∨
          (p ≠ 0 ∧ p % 3 = 2)) with rfl | ⟨_, h0⟩ | ⟨hn0, h1⟩ | ⟨_, h2⟩
      · simp [show r % 3 ≠ 0 by omega]
      · simp [h0, show (p + r) % 3 ≠ 0 by omega]
      · simp [hn0, h1, show (p + r) % 3 = 0 by omega]
      · simp [h2, show (p + r) % 3 ≠ 0 by omega]
    · have hgt : 3 * a + 1 ≤ p + r := by omega
      by_cases hpa : p ≤ 3 * a
      · rw [cutLeft_word313_le hpa, cutRight_word313_gt hgt hp_le]
        rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
        · simp [hp3, show (p + r) % 3 ≠ 1 by omega]
        · exfalso; apply hpS
          by_cases hp0 : p = 0
          · have : r % 3 = 1 := by omega
            omega
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
            refine Finset.mem_image.mpr ⟨a - p / 3, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
        · exfalso; apply hpS
          by_cases heq : 3 * a - p = 3 * q + 1
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            have hq1 : q + 1 ≤ a := by omega
            simp [S3, hq1]; omega
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            refine Finset.mem_image.mpr ⟨a - p / 3, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      · have hp_ge : 3 * a + 1 ≤ p := by omega
        rcases eq_or_lt_of_le hp_ge with rfl | hp_gt
        · exfalso; apply hpS
          refine Finset.mem_union_right _ ?_
          have hq1 : q + 1 ≤ b := by omega
          simp [S4, hq1]
        · rw [cutLeft_word313_gt hp_gt (by omega), cutRight_word313_gt hgt hp_le]
          rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
          · simp [hp3, show (p + r) % 3 ≠ 1 by omega]
          · simp [hp3, show (p + r) % 3 ≠ 1 by omega]
          · simp [hp3, show (p + r) % 3 = 1 by omega]
  rw [← Finset.sum_subset hS_sub hzero]
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨i₂, _, hEq⟩
    omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    dsimp only [S3] at hp3
    split_ifs at hp3 with hq1
    · rw [Finset.mem_singleton.mp hp3] at hp12
      rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨i, _, hEq⟩; omega
      · rcases Finset.mem_image.mp hp2 with ⟨i, hi, hEq⟩
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
        omega
    · simp at hp3
  have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]
    intro p hp123 hp4
    dsimp only [S4] at hp4
    split_ifs at hp4 with hq1
    · rw [Finset.mem_singleton.mp hp4] at hp123
      rcases Finset.mem_union.mp hp123 with hp12 | hp3
      · rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · rcases Finset.mem_image.mp hp1 with ⟨i, hi, hEq⟩
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
          have := (Finset.mem_filter.mp hi).2.1
          omega
        · rcases Finset.mem_image.mp hp2 with ⟨i, _, hEq⟩; omega
      · dsimp only [S3] at hp3; split_ifs at hp3 <;> simp at hp3; omega
    · simp at hp4
  rw [Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hS1 : ∑ p ∈ S1, cutTerm r .zero w .pos p =
      - ∑ i ∈ (Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ b),
        motivicProjLie r (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 (a - i) (b - (q + 1 - i))) .pos := by
    rw [Finset.sum_image, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      have hiq := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      have hia := (Finset.mem_filter.mp hi).2.1
      have hib := (Finset.mem_filter.mp hi).2.2
      rw [cutTerm_def, cutLeft_word313_le (by omega), cutRight_word313_gt (by omega) (by omega),
        ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega)]
      rw [motivicIterInt_pos_zero, length_cutSub_of_add_le (by rw [hlen]; omega),
        hodd_r.neg_one_pow, neg_smul, one_smul, map_neg, TensorProduct.neg_tmul]
      have hsub : (cutSub w r (3 * (a - i) + 1)).reverse = .zero :: word313 (q - i) i := by
        have hslice : cutSub w r (3 * (a - i) + 1) = List.ofFn fun j : Fin r ↦
            if j.1 < 3 * i - 1 then (if (1 + j.1) % 3 = 0 then LevelTwoLetter.pos else .zero)
            else if j.1 = 3 * i - 1 then .pos
            else (if (1 + j.1) % 3 = 1 then .pos else .zero) := by
          have hl := length_cutSub_of_add_le (w := w) (r := r) (p := 3 * (a - i) + 1)
            (by rw [hlen]; omega)
          apply List.ext_getElem (by rw [hl, List.length_ofFn])
          intro j hj1 _
          have hjr : j < r := hl ▸ hj1
          simp only [cutSub_def, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
          rcases lt_trichotomy (3 * (a - i) + 1 + j) (3 * a) with hlt | heq | hgt
          · rw [word313_getElem_lt hlt]
            simp only [show j < 3 * i - 1 by omega, ↓reduceIte,
              show (3 * (a - i) + 1 + j) % 3 = 0 ↔ (1 + j) % 3 = 0 by omega]
          · have hidx : w[3 * (a - i) + 1 + j]'(by rw [hlen]; omega) =
                (word313 a b)[3 * a]'(by rw [length_word313]; omega) := by
              change (word313 a b)[3 * (a - i) + 1 + j]'_ = _
              congr 1
            rw [hidx, word313_getElem_mid]
            simp [show j = 3 * i - 1 by omega]
          · rw [word313_getElem_gt hgt (by omega)]
            simp only [show ¬ (j < 3 * i - 1) by omega, show ¬ (j = 3 * i - 1) by omega,
              ↓reduceIte, show (3 * (a - i) + 1 + j) % 3 = 1 ↔ (1 + j) % 3 = 1 by omega]
        rw [hslice]
        exact word313_sub_crossing_one_five hi1 hiq
      have hquot : cutQuot w r (3 * (a - i) + 1) = word323 (a - i) (b - (q + 1 - i)) := by
        rw [cutQuot_def]; dsimp only [w]; rw [word313_def]
        have hdrop : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).drop (3 * (a - i) + 1 + r) =
            .zero :: word3 (b - (q + 1 - i)) := by
          have hskip : (word3 a ++ [LevelTwoLetter.pos]).length ≤ 3 * (a - i) + 1 + r := by
            simp [length_word3]; omega
          rw [List.drop_append, List.drop_of_length_le hskip, List.nil_append]
          have hd : 3 * (a - i) + 1 + r - (word3 a ++ [LevelTwoLetter.pos]).length =
              3 * (q + 1 - i) - 1 := by
            simp [length_word3]; omega
          rw [hd]
          apply List.ext_getElem (by simp [length_word3]; omega)
          intro j hj1 _
          have hj' : j < 1 + 3 * (b - (q + 1 - i)) := by
            simp [length_word3] at hj1; omega
          rw [List.getElem_drop]
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            rw [word3_getElem (by omega)]
            simp [show (3 * (q + 1 - i) - 1) % 3 ≠ 0 by omega]
          | succ j' =>
            simp only [List.getElem_cons_succ]
            rw [word3_getElem (by omega), word3_getElem (by omega)]
            have hiff : (3 * (q + 1 - i) - 1 + (j' + 1)) % 3 = 0 ↔ j' % 3 = 0 := by omega
            simp [hiff]
        have htake : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).take (3 * (a - i) + 1) =
            word3 (a - i) ++ [.pos] := by
          rw [List.append_assoc, List.take_append_of_le_length (by rw [length_word3]; omega)]
          apply List.ext_getElem (by simp [length_word3]; omega)
          intro j hj1 _
          have hj' : j < 3 * (a - i) + 1 := by simp [length_word3] at hj1; omega
          rw [List.getElem_take]
          rcases lt_or_eq_of_le (by omega : j ≤ 3 * (a - i)) with hj_lt | rfl
          · rw [word3_getElem (by omega),
              List.getElem_append_left (by rw [length_word3]; exact hj_lt),
              word3_getElem hj_lt]
          · rw [word3_getElem (by omega),
              List.getElem_append_right (by rw [length_word3])]
            simp [length_word3]
        rw [htake, hdrop, word323]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsub, hquot]
    · intro i₁ hi₁ i₂ hi₂ hEq
      have := (Finset.mem_filter.mp hi₁).2.1
      have := (Finset.mem_filter.mp hi₂).2.1
      dsimp only at hEq
      omega
  have hS2 : ∑ p ∈ S2, cutTerm r .zero w .pos p =
      ∑ i ∈ (Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ b),
        motivicProjLie r (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 (a - i) (b - (q + 1 - i))) .pos := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      have hiq := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      have hia := (Finset.mem_filter.mp hi).2.1
      have hib := (Finset.mem_filter.mp hi).2.2
      rw [cutTerm_def, cutLeft_word313_le (by omega), cutRight_word313_gt (by omega) (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
      have hsub : cutSub w r (3 * (a - i) + 2) = .zero :: word313 (i - 1) (q + 1 - i) := by
        have hslice : cutSub w r (3 * (a - i) + 2) = List.ofFn fun j : Fin r ↦
            if j.1 < 3 * i - 2 then (if (2 + j.1) % 3 = 0 then LevelTwoLetter.pos else .zero)
            else if j.1 = 3 * i - 2 then .pos
            else (if (2 + j.1) % 3 = 1 then .pos else .zero) := by
          have hl := length_cutSub_of_add_le (w := w) (r := r) (p := 3 * (a - i) + 2)
            (by rw [hlen]; omega)
          apply List.ext_getElem (by rw [hl, List.length_ofFn])
          intro j hj1 _
          have hjr : j < r := hl ▸ hj1
          simp only [cutSub_def, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
          rcases lt_trichotomy (3 * (a - i) + 2 + j) (3 * a) with hlt | heq | hgt
          · rw [word313_getElem_lt hlt]
            simp only [show j < 3 * i - 2 by omega, ↓reduceIte,
              show (3 * (a - i) + 2 + j) % 3 = 0 ↔ (2 + j) % 3 = 0 by omega]
          · have hidx : w[3 * (a - i) + 2 + j]'(by rw [hlen]; omega) =
                (word313 a b)[3 * a]'(by rw [length_word313]; omega) := by
              change (word313 a b)[3 * (a - i) + 2 + j]'_ = _
              congr 1
            rw [hidx, word313_getElem_mid]
            simp [show j = 3 * i - 2 by omega]
          · rw [word313_getElem_gt hgt (by omega)]
            simp only [show ¬ (j < 3 * i - 2) by omega, show ¬ (j = 3 * i - 2) by omega,
              ↓reduceIte, show (3 * (a - i) + 2 + j) % 3 = 1 ↔ (2 + j) % 3 = 1 by omega]
        rw [hslice]
        exact word313_sub_crossing_two_five hi1 (by omega)
      have hquot : cutQuot w r (3 * (a - i) + 2) = word323 (a - i) (b - (q + 1 - i)) := by
        rw [cutQuot_def]; dsimp only [w]; rw [word313_def]
        have hdrop : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).drop (3 * (a - i) + 2 + r) =
            word3 (b - (q + 1 - i)) := by
          have hskip : (word3 a ++ [LevelTwoLetter.pos]).length ≤ 3 * (a - i) + 2 + r := by
            simp [length_word3]; omega
          rw [List.drop_append, List.drop_of_length_le hskip, List.nil_append]
          have hd : 3 * (a - i) + 2 + r - (word3 a ++ [LevelTwoLetter.pos]).length =
              3 * (q + 1 - i) := by
            simp [length_word3]; omega
          rw [hd]
          apply List.ext_getElem (by simp [length_word3]; omega)
          intro j hj1 _
          have hj' : j < 3 * (b - (q + 1 - i)) := by simp [length_word3] at hj1; omega
          rw [List.getElem_drop, word3_getElem (by omega), word3_getElem hj']
          simp
        have htake : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).take (3 * (a - i) + 2) =
            word3 (a - i) ++ [.pos, .zero] := by
          rw [List.append_assoc, List.take_append_of_le_length (by rw [length_word3]; omega)]
          apply List.ext_getElem (by simp [length_word3]; omega)
          intro j hj1 _
          have hj' : j < 3 * (a - i) + 2 := by simp [length_word3] at hj1; omega
          rw [List.getElem_take]
          rcases lt_or_eq_of_le (by omega : j ≤ 3 * (a - i) + 1) with hj_lt | rfl
          · rcases lt_or_eq_of_le (by omega : j ≤ 3 * (a - i)) with hj_lt2 | rfl
            · rw [word3_getElem (by omega),
                List.getElem_append_left (by rw [length_word3]; exact hj_lt2),
                word3_getElem hj_lt2]
            · rw [word3_getElem (by omega),
                List.getElem_append_right (by rw [length_word3])]
              simp [length_word3]
          · rw [word3_getElem (by omega),
              List.getElem_append_right (by rw [length_word3]; omega)]
            simp [length_word3]
        rw [htake, hdrop, word323]
      rw [hsub, hquot]
    · intro i₁ hi₁ i₂ hi₂ hEq
      have := (Finset.mem_filter.mp hi₁).2.1
      have := (Finset.mem_filter.mp hi₂).2.1
      dsimp only at hEq
      omega
  have hS3 : ∑ p ∈ S3, cutTerm r .zero w .pos p =
      if q + 1 ≤ a then
        motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 (a - (q + 1)) b) .pos
      else 0 := by
    dsimp only [S3]
    split_ifs with hq1
    · rw [Finset.sum_singleton, cutTerm_def, cutLeft_word313_le (by omega),
        cutRight_word313_gt (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hsub : cutSub w r (3 * (a - (q + 1)) + 2) = .zero :: word313 q 0 := by
        have hslice : cutSub w r (3 * (a - (q + 1)) + 2) = List.ofFn fun j : Fin r ↦
            if j.1 < 3 * (q + 1) - 2 then (if (2 + j.1) % 3 = 0 then LevelTwoLetter.pos else .zero)
            else if j.1 = 3 * (q + 1) - 2 then .pos
            else (if (2 + j.1) % 3 = 1 then .pos else .zero) := by
          have hl := length_cutSub_of_add_le (w := w) (r := r) (p := 3 * (a - (q + 1)) + 2)
            (by rw [hlen]; omega)
          apply List.ext_getElem (by rw [hl, List.length_ofFn])
          intro j hj1 _
          have hjr : j < r := hl ▸ hj1
          simp only [cutSub_def, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
          rcases lt_or_eq_of_le (by omega : 3 * (a - (q + 1)) + 2 + j ≤ 3 * a) with hlt | heq
          · rw [word313_getElem_lt hlt]
            simp only [show j < 3 * (q + 1) - 2 by omega, ↓reduceIte,
              show (3 * (a - (q + 1)) + 2 + j) % 3 = 0 ↔ (2 + j) % 3 = 0 by omega]
          · have hidx : w[3 * (a - (q + 1)) + 2 + j]'(by rw [hlen]; omega) =
                (word313 a b)[3 * a]'(by rw [length_word313]; omega) := by
              change (word313 a b)[3 * (a - (q + 1)) + 2 + j]'_ = _
              congr 1
            rw [hidx, word313_getElem_mid]
            simp [show j = 3 * (q + 1) - 2 by omega]
        rw [hslice]
        simpa [Nat.sub_self] using
          word313_sub_crossing_two_five (q := q) (i := q + 1) (by omega) le_rfl
      have hquot : cutQuot w r (3 * (a - (q + 1)) + 2) = word323 (a - (q + 1)) b := by
        rw [cutQuot_def]; dsimp only [w]; rw [word313_def]
        have hdrop : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).drop (3 * (a - (q + 1)) + 2 + r) =
            word3 b := by
          have hskip : (word3 a ++ [LevelTwoLetter.pos]).length = 3 * (a - (q + 1)) + 2 + r := by
            simp [length_word3]; omega
          rw [← hskip, List.drop_left]
        have htake : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).take (3 * (a - (q + 1)) + 2) =
            word3 (a - (q + 1)) ++ [.pos, .zero] := by
          rw [List.append_assoc, List.take_append_of_le_length (by rw [length_word3]; omega)]
          apply List.ext_getElem (by simp [length_word3]; omega)
          intro j hj1 _
          have hj' : j < 3 * (a - (q + 1)) + 2 := by simp [length_word3] at hj1; omega
          rw [List.getElem_take]
          rcases lt_or_eq_of_le (by omega : j ≤ 3 * (a - (q + 1)) + 1) with hj_lt | rfl
          · rcases lt_or_eq_of_le (by omega : j ≤ 3 * (a - (q + 1))) with hj_lt2 | rfl
            · rw [word3_getElem (by omega),
                List.getElem_append_left (by rw [length_word3]; exact hj_lt2),
                word3_getElem hj_lt2]
            · rw [word3_getElem (by omega),
                List.getElem_append_right (by rw [length_word3])]
              simp [length_word3]
          · rw [word3_getElem (by omega),
              List.getElem_append_right (by rw [length_word3]; omega)]
            simp [length_word3]
        rw [htake, hdrop, word323]
      rw [hsub, hquot]
    · simp
  have hS4 : ∑ p ∈ S4, cutTerm r .zero w .pos p =
      if q + 1 ≤ b then
        -(motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 a (b - (q + 1))) .pos)
      else 0 := by
    dsimp only [S4]
    split_ifs with hq1
    · rw [Finset.sum_singleton, cutTerm_def, cutLeft_word313_mid,
        cutRight_word313_gt (by omega) (by omega), ite_eq_right (by omega)]
      rw [motivicIterInt_pos_zero, length_cutSub_of_add_le (by rw [hlen]; omega),
        hodd_r.neg_one_pow, neg_smul, one_smul, map_neg, TensorProduct.neg_tmul]
      have hsub : (cutSub w r (3 * a + 1)).reverse = .zero :: word313 q 0 := by
        have hslice : cutSub w r (3 * a + 1) =
            List.ofFn fun j : Fin r ↦ if j.1 % 3 = 0 then LevelTwoLetter.pos else .zero := by
          rw [cutSub_word3_tail_slice le_rfl (by omega)]
          apply List.ext_getElem (by simp)
          intro j hj1 _
          rw [List.getElem_ofFn, List.getElem_ofFn]
          simp [show ((3 * a + 1 + j) % 3 = 1) ↔ (j % 3 = 0) by omega]
        rw [hslice, word313_sub_post_rev_five]
      have hquot : cutQuot w r (3 * a + 1) = word323 a (b - (q + 1)) := by
        rw [cutQuot_word313_post le_rfl]
        have hcut : cutQuot (word3 b) r (3 * a + 1 - (3 * a + 1)) =
            .zero :: word3 (b - (q + 1)) := by
          rw [Nat.sub_self, cutQuot_def, List.take_zero, List.nil_append, zero_add]
          apply List.ext_getElem (by simp [length_word3]; omega)
          intro j hj1 _
          have hj' : j < 1 + 3 * (b - (q + 1)) := by
            simp [length_word3] at hj1; omega
          rw [List.getElem_drop]
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            rw [word3_getElem (by omega)]
            simp [show r % 3 ≠ 0 by omega]
          | succ j' =>
            simp only [List.getElem_cons_succ]
            rw [word3_getElem (by omega), word3_getElem (by omega)]
            have hiff : (r + (j' + 1)) % 3 = 0 ↔ j' % 3 = 0 := by omega
            simp [hiff]
        rw [hcut, word323]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsub, hquot]
    · simp
  rw [hS1, hS2, hS3, hS4]
  have hcomb :
      -∑ i ∈ (Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ b),
          motivicProjLie r (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (b - (q + 1 - i))) .pos +
        ∑ i ∈ (Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ b),
          motivicProjLie r (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (b - (q + 1 - i))) .pos =
      ∑ i ∈ (Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ b),
        (motivicProjLie r (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (b - (q + 1 - i))) .pos -
          motivicProjLie r (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (b - (q + 1 - i))) .pos) := by
    rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hneg_ite :
      (if q + 1 ≤ b then
        -(motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 a (b - (q + 1))) .pos)
      else 0) =
      -(if q + 1 ≤ b then
        motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 a (b - (q + 1))) .pos
      else 0) := by
    split_ifs <;> simp
  rw [hcomb, hneg_ite, ← sub_eq_add_neg]

/-- For odd $r \equiv 5 \pmod 6$ with $r < 3m + 1$,
$D_r \sum_{a+b=m,\, 2 \nmid b} \zeta^{\mathfrak{m}}(3_a, 1, 3_b) = 0$. -/
theorem deriv_mod_five_sumMotivicThreeOneThree {m r : ℕ} (hodd : Odd r)
    (hr : r < 3 * m + 1) (hr5 : r % 6 = 5) :
    motivicDeriv r (sumMotivicThreeOneThree m) = 0 := by
  set q := r / 3
  have hrq : r = 3 * q + 2 := by omega
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    omega
  rw [sumMotivicThreeOneThree_def, map_sum]
  have hcongr :
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
          motivicDeriv r (motivicMZV 0 (threeOneThreeList m a) (pos_threeOneThreeList m a)) =
        ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
          ((∑ i ∈ (Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ m - a),
            (motivicProjLie r
                (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
              motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos -
            motivicProjLie r
                (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
              motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos)) +
          (if q + 1 ≤ a then
            motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
              motivicIterInt .zero (word323 (a - (q + 1)) (m - a)) .pos
          else 0) -
          (if q + 1 ≤ m - a then
            motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
              motivicIterInt .zero (word323 a (m - a - (q + 1))) .pos
          else 0)) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    set b := m - a
    have hab : a + b = m := Nat.add_sub_cancel' ham
    have h1 := deriv_mod_five_word313 (a := a) (b := b) (q := q)
      (by omega) (by rw [← hrq]; exact hodd)
    dsimp only at h1
    rw [← hrq, hab] at h1
    exact h1
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hbound_cancel :
      (∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
          if q + 1 ≤ a then
            motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
              motivicIterInt .zero (word323 (a - (q + 1)) (m - a)) .pos
          else 0) -
        ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
          (if q + 1 ≤ m - a then
            motivicProjLie r (motivicIterInt .zero (.zero :: word313 q 0) .pos) ⊗ₜ[ℚ]
              motivicIterInt .zero (word323 a (m - a - (q + 1))) .pos
          else 0) = 0 := by
    rw [sub_eq_zero, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ ↦ a - (q + 1)) ?_ ?_ ?_ ?_
    · intro a ha
      have ha1 := Finset.mem_filter.mp ha
      have ha2 := Finset.mem_filter.mp ha1.1
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2.1)
      have hnd := ha2.2
      have hle : q + 1 ≤ a := ha1.2
      have hq1_ev : 2 ∣ (q + 1) := by
        rw [Nat.odd_iff] at hq_odd; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      intro hd
      apply hnd
      rw [show m - a = (m - (a - (q + 1))) - (q + 1) by omega]
      exact Nat.dvd_sub hd hq1_ev
    · intro a₁ ha₁ a₂ ha₂ hEq
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      omega
    · intro a' ha'
      have h1 := Finset.mem_filter.mp ha'
      have h2 := Finset.mem_filter.mp h1.1
      have ha'm : a' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2.1)
      have hq1_ev : 2 ∣ (q + 1) := by rw [Nat.odd_iff] at hq_odd; omega
      refine ⟨a' + (q + 1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩, by omega⟩
      intro hd
      apply h2.2
      rw [show m - a' = (m - (a' + (q + 1))) + (q + 1) by omega]
      exact Nat.dvd_add hd hq1_ev
    · intro a ha
      have h1 := (Finset.mem_filter.mp ha).2
      rw [show m - (a - (q + 1)) - (q + 1) = m - a by omega]
  have hcross_cancel :
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
        ∑ i ∈ (Finset.Icc 1 q).filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ m - a),
          (motivicProjLie r
              (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos -
          motivicProjLie r
              (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    let A := (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a))
    let B := Finset.Icc 1 q
    change ∑ a ∈ A, ∑ i ∈ B.filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ m - a),
        motivicProjLie r
            (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos =
      ∑ a ∈ A, ∑ i ∈ B.filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ m - a),
        motivicProjLie r
            (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos
    have hr1 : ∀ a ∈ A, ∑ i ∈ B.filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ m - a),
        motivicProjLie r
            (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos =
        ∑ i ∈ B, if i ≤ a ∧ q + 1 - i ≤ m - a then
          motivicProjLie r
              (motivicIterInt .zero (.zero :: word313 (i - 1) (q + 1 - i)) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos
        else 0 := fun _ _ ↦ Finset.sum_filter _ _
    have hr2 : ∀ a ∈ A, ∑ i ∈ B.filter (fun i ↦ i ≤ a ∧ q + 1 - i ≤ m - a),
        motivicProjLie r
            (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos =
        ∑ i ∈ B, if i ≤ a ∧ q + 1 - i ≤ m - a then
          motivicProjLie r
              (motivicIterInt .zero (.zero :: word313 (q - i) i) .pos) ⊗ₜ[ℚ]
            motivicIterInt .zero (word323 (a - i) (m - a - (q + 1 - i))) .pos
        else 0 := fun _ _ ↦ Finset.sum_filter _ _
    rw [Finset.sum_congr rfl hr1, Finset.sum_congr rfl hr2,
      Finset.sum_comm (s := A), Finset.sum_comm (s := A)]
    refine Finset.sum_bij (fun i _ ↦ q + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      have h1 := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_Icc.mp hi₁).2
      have h2 := (Finset.mem_Icc.mp hi₂).2
      omega
    · intro j hj
      have h1 := Finset.mem_Icc.mp hj
      exact ⟨q + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hiq := (Finset.mem_Icc.mp hi).2
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun a _ ↦ a + (q + 1) - 2 * i) ?_ ?_ ?_ ?_
      · intro a ha
        have h1 := Finset.mem_filter.mp ha
        have h2 := Finset.mem_filter.mp h1.1
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2.1)
        have hq1_ev : 2 ∣ (q + 1) := by rw [Nat.odd_iff] at hq_odd; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ?_⟩, ⟨by omega, by omega⟩⟩
        intro hd
        apply h2.2
        have hev_diff : (m - a) % 2 = (m - (a + (q + 1) - 2 * i)) % 2 := by
          rw [Nat.odd_iff] at hq_odd; omega
        omega
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (Finset.mem_filter.mp ha₁).2.1
        have h2 := (Finset.mem_filter.mp ha₂).2.1
        omega
      · intro a' ha'
        have h1 := Finset.mem_filter.mp ha'
        have h2 := Finset.mem_filter.mp h1.1
        have ha'm : a' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2.1)
        refine ⟨a' + 2 * i - (q + 1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ?_⟩, ⟨by omega, by omega⟩⟩, by omega⟩
        intro hd
        apply h2.2
        have hev_diff : (m - a') % 2 = (m - (a' + 2 * i - (q + 1))) % 2 := by
          rw [Nat.odd_iff] at hq_odd; omega
        omega
      · intro a ha
        have h1 := (Finset.mem_filter.mp ha).2
        have ha2 := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2.1)
        have h_ord1 : q - (q + 1 - i) = i - 1 := by omega
        have h_ord2 : q + 1 - (q + 1 - i) = i := by omega
        have h_a : a + (q + 1) - 2 * i - (q + 1 - i) = a - i := by omega
        have h_b : m - (a + (q + 1) - 2 * i) - (q + 1 - (q + 1 - i)) =
            m - a - (q + 1 - i) := by omega
        rw [h_ord1, h_a, h_b]
  rw [hcross_cancel, zero_add]
  exact hbound_cancel

end DerivModFiveWord313

end Papers.arxiv_2309_06925
