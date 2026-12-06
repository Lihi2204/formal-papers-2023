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

public import Papers.arxiv_2309_06925.ThreeOneThreeDeriv
public import Papers.arxiv_2309_06925.ThreeOneThreeDerivModFive

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 6: Motivic Identity for $\zeta_1^{\mathfrak{m}}(3_m)$ and $\{3\}_a, 1, \{3\}_b$

This module establishes the unconditional motivic lift of Section 6's $\{3\}_a, 1, \{3\}_b$ sum
identity in Ce Xu and Jianqiang Zhao, *On some unramified families of motivic Euler sums*
(`arXiv:2309.06925v1`), together with the exact boundary-tensor $D_r$ formula for
$r \equiv 1 \pmod 6$ ($r \ge 7$) repairing Subsubsection 6.2.3.

## Main declarations

- `Papers.arxiv_2309_06925.deriv_mod_seven_sumMotivicThreeOneThree`: exact coaction derivation
  $D_r$ on $\sum_{a+b=m,\, 2 \nmid b} \zeta^{\mathfrak{m}}(3_a, 1, 3_b)$ for odd
  $r \equiv 1 \pmod 6$, $r \ge 7$.
- `Papers.arxiv_2309_06925.motivicMZV_one_three_rep`,
  `Papers.arxiv_2309_06925.sum_motivicMZV_three_four_three_eq`:
  $$\zeta_1^{\mathfrak{m}}(3_m) = -12 \sum_{\substack{a+b=m \\ 2 \nmid b}}
    \zeta^{\mathfrak{m}}(3_a, 1, 3_b), \qquad
  \sum_{\alpha=0}^{m-1} \zeta^{\mathfrak{m}}(3_\alpha, 4, 3_{m-1-\alpha}) =
    4 \sum_{\substack{a+b=m \\ 2 \nmid b}} \zeta^{\mathfrak{m}}(3_a, 1, 3_b).$$

## Source correspondence

Corresponds to Section 6 (Subsubsections 6.2.1 and 6.2.3) of
`main.tex` (`arXiv:2309.06925v1`):
- Equation `(6.6)` (`\label{equ:type(i)Contr313}`): `motivicMZV_one_three_rep`,
  `sum_motivicMZV_three_four_three_eq`
- Subsubsection 6.2.3 (`\label{sec:D_6n+7-1bar2k1}`): `deriv_mod_seven_sumMotivicThreeOneThree`

## Formalization notes

In Subsubsection 6.2.3 (`main.tex:2218–2279`), $D_{6n+7}$ on $\sum_{a+b=m,\, 2 \nmid b}
\zeta^{\mathfrak{m}}(3_a, 1, 3_b)$ does not vanish identically; instead it equals the boundary
tensor `deriv_mod_seven_sumMotivicThreeOneThree`, which matches the corresponding boundary term on
$D_{6n+7} \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_m, 1)$ in `OneBarTwoOne.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section DerivModOneWord313

private lemma getElem_ofFn_reverse {α : Type*} {n : ℕ} (f : Fin n → α) {j : ℕ}
    (hj : j < (List.ofFn f).reverse.length) :
    (List.ofFn f).reverse[j]'hj = f ⟨n - 1 - j, by simp at hj; omega⟩ := by
  rw [List.getElem_reverse]
  have hidx : (List.ofFn f)[(List.ofFn f).length - 1 - j]'(by simp at hj ⊢; omega) =
      (List.ofFn f)[n - 1 - j]'(by simp at hj ⊢; omega) := by
    congr 1; rw [List.length_ofFn]
  rw [hidx, List.getElem_ofFn]

private lemma word313_sub_crossing_one_seven {q i : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    (List.ofFn fun j : Fin (3 * q + 1) ↦
        if j.1 < 3 * i - 1 then (if (1 + j.1) % 3 = 0 then LevelTwoLetter.pos else .zero)
        else if j.1 = 3 * i - 1 then .pos
        else (if (1 + j.1) % 3 = 1 then .pos else .zero)).reverse =
      word313 (q - i) i := by
  have hlen : (word313 (q - i) i).length = 3 * q + 1 := by
    rw [length_word313]; omega
  apply List.ext_getElem (by rw [List.length_reverse, List.length_ofFn, hlen])
  intro j hj1 _
  have hjr : j < 3 * q + 1 := by rw [List.length_reverse, List.length_ofFn] at hj1; exact hj1
  rw [getElem_ofFn_reverse]
  dsimp only
  simp only [show 3 * q + 1 - 1 - j = 3 * q - j by omega]
  rcases (by omega : j < 3 * (q - i) ∨ j = 3 * (q - i) ∨ j = 3 * (q - i) + 1 ∨
      3 * (q - i) + 1 < j) with hj_lt | rfl | rfl | hj_gt
  · rw [word313_getElem_lt hj_lt, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [show (1 + (3 * q - j)) % 3 = 1 ↔ j % 3 = 0 by omega]
  · rw [word313_getElem_mid, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · rw [word313_getElem_gt (by omega) (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [word313_getElem_gt (by omega) (by omega), ite_eq_left (by omega)]
    simp [show (1 + (3 * q - j)) % 3 = 0 ↔ j % 3 = 1 by omega]

private lemma word313_sub_post_rev_seven (q : ℕ) :
    (List.ofFn fun j : Fin (3 * q + 1) ↦
        if j.1 % 3 = 0 then LevelTwoLetter.pos else .zero).reverse =
      word313 q 0 := by
  have hlen : (word313 q 0).length = 3 * q + 1 := by
    rw [length_word313]
  apply List.ext_getElem (by rw [List.length_reverse, List.length_ofFn, hlen])
  intro j hj1 _
  have hjr : j < 3 * q + 1 := by rw [List.length_reverse, List.length_ofFn] at hj1; exact hj1
  rw [getElem_ofFn_reverse]
  dsimp only
  simp only [show 3 * q + 1 - 1 - j = 3 * q - j by omega]
  rcases eq_or_lt_of_le (by omega : j ≤ 3 * q) with hEq | hj_lt
  · subst hEq
    rw [word313_getElem_mid, ite_eq_left (by omega)]
  · rw [word313_getElem_lt hj_lt]
    simp [show (3 * q - j) % 3 = 0 ↔ j % 3 = 0 by omega]

private lemma deriv_mod_one_word313 {a b q : ℕ} (hq_pos : 1 ≤ q)
    (hr : 3 * q + 1 ≤ 3 * (a + b) + 1) (hodd_r : Odd (3 * q + 1)) :
    let r := 3 * q + 1
    motivicDeriv r (motivicMZV 0 (threeOneThreeList (a + b) a)
        (pos_threeOneThreeList (a + b) a)) =
      (∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ j ≤ a ∧ q - j ≤ b),
        motivicProjLie r (motivicMZV 0 (threeOneThreeList q j)
            (pos_threeOneThreeList q j)) ⊗ₜ[ℚ]
          motivicMZV 0 (List.replicate (a + b - q) 3) (pos_replicate_three (a + b - q))) -
      (∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ q - j ≤ a ∧ j + 1 ≤ b),
        motivicProjLie r (motivicMZV 0 (threeOneThreeList q j)
            (pos_threeOneThreeList q j)) ⊗ₜ[ℚ]
          motivicMZV 0 (List.replicate (a + b - q) 3) (pos_replicate_three (a + b - q))) := by
  intro r
  set w := word313 a b
  have hlen : w.length = 3 * a + 1 + 3 * b := length_word313 a b
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeOneThree,
    motivicDeriv_iterInt_eq_sum hodd_r, hlen]
  change ∑ p ∈ Finset.range (3 * a + 1 + 3 * b + 1 - r), cutTerm r .zero w .pos p = _
  let S1 : Finset ℕ :=
    ((Finset.range (q + 1)).filter (fun j ↦ j ≤ a ∧ q - j ≤ b)).image (fun j ↦ 3 * (a - j))
  let S2 : Finset ℕ :=
    ((Finset.range (q + 1)).filter (fun j ↦ q - j ≤ a ∧ j + 1 ≤ b)).image
      (fun j ↦ 3 * (a - (q - j)) + 1)
  let S : Finset ℕ := S1 ∪ S2
  have hS : ∀ p ∈ S, p < 3 * a + 1 + 3 * b + 1 - r := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨j, hj, rfl⟩
      have hjq := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hja := (Finset.mem_filter.mp hj).2.1
      have hjb := (Finset.mem_filter.mp hj).2.2
      omega
    · rcases Finset.mem_image.mp hp2 with ⟨j, hj, rfl⟩
      have hjq := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hja := (Finset.mem_filter.mp hj).2.1
      have hjb := (Finset.mem_filter.mp hj).2.2
      omega
  let τ : ℕ → ℕ := fun p ↦
    if p + r ≤ 3 * a then (if p % 3 = 1 then p + 1 else p - 1)
    else (if p % 3 = 2 then p + 1 else p - 1)
  have hsurv : ∑ p ∈ Finset.range (3 * a + 1 + 3 * b + 1 - r), cutTerm r .zero w .pos p =
      ∑ p ∈ S, cutTerm r .zero w .pos p := by
    refine sum_range_eq_sum_survivors (3 * a + 1 + 3 * b + 1 - r)
      (cutTerm r .zero w .pos) S hS τ ?_
    intro p hp hpS
    have hp_le : p + r ≤ 3 * a + 1 + 3 * b := by have := Finset.mem_range.mp hp; omega
    by_cases hpre : p + r ≤ 3 * a
    · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
      · refine Or.inl (cutTerm_eq_zero_of_same_end hodd_r.pos (by rw [hlen]; exact hp_le) ?_)
        rw [cutLeft_word313_le (by omega), cutRight_word313_le hpre]
        simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 0 by omega]
      · have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp3
        have hp_lt : p + 1 + r ≤ 3 * a := by omega
        have hτp : τ p = p + 1 := by simp [τ, hpre, hp3]
        have hτp' : τ (p + 1) = p := by
          simp [τ, hp_lt, show (p + 1) % 3 ≠ 1 by omega]
        have hnS : p + 1 ∉ S := by
          intro hm
          rcases Finset.mem_union.mp hm with hm1 | hm2
          · rcases Finset.mem_image.mp hm1 with ⟨j, _, hEq⟩; omega
          · rcases Finset.mem_image.mp hm2 with ⟨j, _, hEq⟩; omega
        refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hnS,
          by rw [hτp]; exact hτp', ?_⟩
        rw [hτp]
        refine cutTerm_add_eq_zero_of_reverse hodd_r (by rw [hlen]; exact hp_le) ?_ ?_ ?_ ?_
        · refine cutQuot_eq_of_eq_prefix_suffix (Nat.le_succ p) (by rw [hlen]; omega) ?_
          apply List.ext_getElem (by simp [hlen]; omega) (fun j hj1 _ ↦ ?_)
          have hj0 : j = 0 := by simp [hlen] at hj1; omega
          subst hj0
          simp only [List.getElem_take, List.getElem_drop, add_zero]
          rw [word313_getElem_lt (by omega), word313_getElem_lt (by omega)]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [cutLeft_word313_le (by omega), cutRight_word313_le hpre]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [cutRight_word313_le hp_lt, cutLeft_word313_le (by omega)]
          rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩]
        · rw [cutSub_word3_slice hpre, cutSub_word3_slice hp_lt]
          apply List.ext_getElem (by simp)
          intro j hj1 _
          have hjr : j < r := by rw [List.length_ofFn] at hj1; exact hj1
          rw [List.getElem_ofFn, getElem_ofFn_reverse]
          dsimp only
          exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp3
        have hτp : τ p = p - 1 := by simp [τ, hpre, hp3]
        have hτp' : τ (p - 1) = p := by
          simp [τ, show p - 1 + r ≤ 3 * a by omega, show (p - 1) % 3 = 1 by omega]; omega
        have hnS : p - 1 ∉ S := by
          intro hm
          rcases Finset.mem_union.mp hm with hm1 | hm2
          · rcases Finset.mem_image.mp hm1 with ⟨j, _, hEq⟩; omega
          · rcases Finset.mem_image.mp hm2 with ⟨j, _, hEq⟩; omega
        refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hnS,
          by rw [hτp]; exact hτp', ?_⟩
        rw [hτp, add_comm]
        refine cutTerm_add_eq_zero_of_reverse hodd_r (by rw [hlen]; omega) ?_ ?_ ?_ ?_
        · refine cutQuot_eq_of_eq_prefix_suffix (Nat.sub_le p 1) (by rw [hlen]; omega) ?_
          apply List.ext_getElem (by simp [hlen]; omega) (fun j hj1 _ ↦ ?_)
          have hj0 : j = 0 := by simp [hlen] at hj1; omega
          subst hj0
          simp only [List.getElem_take, List.getElem_drop, add_zero]
          rw [word313_getElem_lt (by omega), word313_getElem_lt (by omega)]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [cutLeft_word313_le (by omega), cutRight_word313_le (by omega)]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [cutRight_word313_le hpre, cutLeft_word313_le (by omega)]
          rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩]
        · rw [cutSub_word3_slice hpre, cutSub_word3_slice (by omega)]
          apply List.ext_getElem (by simp)
          intro j hj1 _
          have hjr : j < r := by rw [List.length_ofFn] at hj1; exact hj1
          rw [List.getElem_ofFn, getElem_ofFn_reverse]
          dsimp only
          exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · have hgt : 3 * a + 1 ≤ p + r := by omega
      by_cases hpa : p ≤ 3 * a
      · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
        · exfalso; apply hpS
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a - p / 3, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩)
        · exfalso; apply hpS
          refine Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨q - (a - p / 3), Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩)
        · refine Or.inl (cutTerm_eq_zero_of_same_end hodd_r.pos (by rw [hlen]; exact hp_le) ?_)
          rw [cutLeft_word313_le hpa, cutRight_word313_gt hgt hp_le]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · have hp_ge : 3 * a + 1 ≤ p := by omega
        rcases eq_or_lt_of_le hp_ge with rfl | hp_gt
        · exfalso; apply hpS
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩)
        · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
          · have hp_prev_gt : 3 * a + 1 < p - 1 := by omega
            have hτp : τ p = p - 1 := by simp [τ, hpre, hp3]
            have hτp' : τ (p - 1) = p := by
              simp [τ, show ¬ (p - 1 + r ≤ 3 * a) by omega, show (p - 1) % 3 = 2 by omega]; omega
            have hnS : p - 1 ∉ S := by
              intro hm
              rcases Finset.mem_union.mp hm with hm1 | hm2
              · rcases Finset.mem_image.mp hm1 with ⟨j, _, hEq⟩; omega
              · rcases Finset.mem_image.mp hm2 with ⟨j, _, hEq⟩; omega
            refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hnS,
              by rw [hτp]; exact hτp', ?_⟩
            rw [hτp, add_comm]
            refine cutTerm_add_eq_zero_of_reverse hodd_r (by rw [hlen]; omega) ?_ ?_ ?_ ?_
            · refine cutQuot_eq_of_eq_prefix_suffix (Nat.sub_le p 1) (by rw [hlen]; exact hp_le) ?_
              apply List.ext_getElem (by simp [hlen]; omega) (fun j hj1 _ ↦ ?_)
              have hj0 : j = 0 := by simp [hlen] at hj1; omega
              subst hj0
              simp only [List.getElem_take, List.getElem_drop, add_zero]
              rw [word313_getElem_gt (by omega) (by omega),
                word313_getElem_gt (by omega) (by omega)]
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            · rw [cutLeft_word313_gt hp_gt (by omega),
                cutRight_word313_gt (by omega) (by omega)]
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            · rw [cutRight_word313_gt hgt hp_le, cutLeft_word313_gt hp_prev_gt (by omega)]
              rw [ite_eq_left (by omega), ite_eq_left (by omega)]
            · rw [cutSub_word3_tail_slice hp_gt.le hp_le,
                cutSub_word3_tail_slice hp_prev_gt.le (by omega)]
              apply List.ext_getElem (by simp)
              intro j hj1 _
              have hjr : j < r := by rw [List.length_ofFn] at hj1; exact hj1
              rw [List.getElem_ofFn, getElem_ofFn_reverse]
              dsimp only
              exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
          · refine Or.inl (cutTerm_eq_zero_of_same_end hodd_r.pos (by rw [hlen]; exact hp_le) ?_)
            rw [cutLeft_word313_gt hp_gt (by omega), cutRight_word313_gt hgt hp_le]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · have hp_lt : p + 1 + r ≤ 3 * a + 1 + 3 * b := by omega
            have hτp : τ p = p + 1 := by simp [τ, hpre, hp3]
            have hτp' : τ (p + 1) = p := by
              simp [τ, show ¬ (p + 1 + r ≤ 3 * a) by omega, show (p + 1) % 3 ≠ 2 by omega]
            have hnS : p + 1 ∉ S := by
              intro hm
              rcases Finset.mem_union.mp hm with hm1 | hm2
              · rcases Finset.mem_image.mp hm1 with ⟨j, _, hEq⟩; omega
              · rcases Finset.mem_image.mp hm2 with ⟨j, _, hEq⟩; omega
            refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hnS,
              by rw [hτp]; exact hτp', ?_⟩
            rw [hτp]
            refine cutTerm_add_eq_zero_of_reverse hodd_r (by rw [hlen]; exact hp_le) ?_ ?_ ?_ ?_
            · refine cutQuot_eq_of_eq_prefix_suffix (Nat.le_succ p) (by rw [hlen]; exact hp_lt) ?_
              apply List.ext_getElem (by simp [hlen]; omega) (fun j hj1 _ ↦ ?_)
              have hj0 : j = 0 := by simp [hlen] at hj1; omega
              subst hj0
              simp only [List.getElem_take, List.getElem_drop, add_zero]
              rw [word313_getElem_gt (by omega) (by omega),
                word313_getElem_gt (by omega) (by omega)]
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            · rw [cutLeft_word313_gt (by omega) (by omega), cutRight_word313_gt hgt hp_le]
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            · rw [cutRight_word313_gt (by omega) hp_lt, cutLeft_word313_gt hp_gt (by omega)]
              rw [ite_eq_left (by omega), ite_eq_left (by omega)]
            · rw [cutSub_word3_tail_slice (by omega) hp_lt,
                cutSub_word3_tail_slice hp_gt.le hp_le]
              apply List.ext_getElem (by simp)
              intro j hj1 _
              have hjr : j < r := by rw [List.length_ofFn] at hj1; exact hj1
              rw [List.getElem_ofFn, getElem_ofFn_reverse]
              dsimp only
              exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j₂, _, hEq⟩
    omega
  rw [hsurv, Finset.sum_union hd12]
  have hS1 : ∑ p ∈ S1, cutTerm r .zero w .pos p =
      ∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ j ≤ a ∧ q - j ≤ b),
        motivicProjLie r (motivicMZV 0 (threeOneThreeList q j)
            (pos_threeOneThreeList q j)) ⊗ₜ[ℚ]
          motivicMZV 0 (List.replicate (a + b - q) 3) (pos_replicate_three (a + b - q)) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hja := (Finset.mem_filter.mp hj).2.1
      have hjb := (Finset.mem_filter.mp hj).2.2
      rw [cutTerm_def, cutLeft_word313_le (by omega), cutRight_word313_gt (by omega) (by omega)]
      simp only [show ¬ (3 * (a - j) ≠ 0 ∧ (3 * (a - j)) % 3 = 1) by omega,
        show (3 * (a - j) + r) % 3 = 1 by omega, ↓reduceIte]
      have hsub : cutSub w r (3 * (a - j)) = word313 j (q - j) := by
        have hl := length_cutSub_of_add_le (w := w) (r := r) (p := 3 * (a - j))
          (by rw [hlen]; omega)
        apply List.ext_getElem (by rw [hl, length_word313]; omega)
        intro t ht1 _
        have htr : t < r := hl ▸ ht1
        simp only [cutSub_def, List.getElem_take, List.getElem_drop]
        rcases lt_trichotomy t (3 * j) with ht_lt | ht_eq | ht_gt
        · rw [word313_getElem_lt (by omega), word313_getElem_lt ht_lt]
          simp
        · subst ht_eq
          have hidx : w[3 * (a - j) + 3 * j]'(by rw [hlen]; omega) =
              (word313 a b)[3 * a]'(by rw [length_word313]; omega) := by
            change (word313 a b)[3 * (a - j) + 3 * j]'_ = _
            congr 1; omega
          rw [hidx, word313_getElem_mid, word313_getElem_mid]
        · rw [word313_getElem_gt (by omega) (by omega), word313_getElem_gt (by omega) (by omega)]
          simp
      have hquot : cutQuot w r (3 * (a - j)) = word3 (a + b - q) := by
        rw [cutQuot_def]; dsimp only [w]; rw [word313_def]
        have htake : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).take (3 * (a - j)) =
            word3 (a - j) := by
          rw [List.append_assoc, List.take_append_of_le_length (by rw [length_word3]; omega)]
          apply List.ext_getElem (by simp [length_word3])
          intro t ht1 _
          have ht' : t < 3 * (a - j) := by simp [length_word3] at ht1; omega
          rw [List.getElem_take, word3_getElem (by omega), word3_getElem ht']
        have hdrop : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).drop (3 * (a - j) + r) =
            word3 (b - (q - j)) := by
          have hskip : (word3 a ++ [LevelTwoLetter.pos]).length ≤ 3 * (a - j) + r := by
            simp [length_word3]; omega
          rw [List.drop_append, List.drop_of_length_le hskip, List.nil_append]
          have hd : 3 * (a - j) + r - (word3 a ++ [LevelTwoLetter.pos]).length = 3 * (q - j) := by
            simp [length_word3]; omega
          rw [hd]
          apply List.ext_getElem (by simp [length_word3]; omega)
          intro t ht1 _
          have ht' : t < 3 * (b - (q - j)) := by simp [length_word3] at ht1; omega
          rw [List.getElem_drop, word3_getElem (by omega), word3_getElem ht']
          simp
        rw [htake, hdrop, ← word3_add, show a - j + (b - (q - j)) = a + b - q by omega]
      have hw_q : eulerWord 0 (SignedIndex.ofPosList (threeOneThreeList q j)
          (pos_threeOneThreeList q j)) = word313 j (q - j) := by
        have hsum : j + (q - j) = q := Nat.add_sub_cancel' hjq
        simpa [hsum] using eulerWord_threeOneThree j (q - j)
      rw [hsub, hquot, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, hw_q,
        motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
        List.replicate_zero, List.nil_append]
    · intro j₁ hj₁ j₂ hj₂ hEq
      have := (Finset.mem_filter.mp hj₁).2.1
      have := (Finset.mem_filter.mp hj₂).2.1
      dsimp only at hEq
      omega
  have hS2 : ∑ p ∈ S2, cutTerm r .zero w .pos p =
      - ∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ q - j ≤ a ∧ j + 1 ≤ b),
        motivicProjLie r (motivicMZV 0 (threeOneThreeList q j)
            (pos_threeOneThreeList q j)) ⊗ₜ[ℚ]
          motivicMZV 0 (List.replicate (a + b - q) 3) (pos_replicate_three (a + b - q)) := by
    rw [Finset.sum_image, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hja := (Finset.mem_filter.mp hj).2.1
      have hjb := (Finset.mem_filter.mp hj).2.2
      by_cases hj_eq : j = q
      · subst j
        rw [Nat.sub_self, Nat.sub_zero, cutTerm_def, cutLeft_word313_mid,
          cutRight_word313_gt (by omega) (by omega), ite_eq_right (by omega)]
        rw [motivicIterInt_pos_zero, length_cutSub_of_add_le (by rw [hlen]; omega),
          hodd_r.neg_one_pow, neg_smul, one_smul, map_neg, TensorProduct.neg_tmul]
        have hsub : (cutSub w r (3 * a + 1)).reverse = word313 q 0 := by
          have hslice : cutSub w r (3 * a + 1) = List.ofFn fun t : Fin r ↦
              if t.1 % 3 = 0 then LevelTwoLetter.pos else .zero := by
            rw [cutSub_word3_tail_slice le_rfl (by omega)]
            apply List.ext_getElem (by simp)
            intro t ht1 _
            rw [List.getElem_ofFn, List.getElem_ofFn]
            exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
          rw [hslice, word313_sub_post_rev_seven]
        have hquot : cutQuot w r (3 * a + 1) = word3 (a + b - q) := by
          rw [cutQuot_word313_post le_rfl]
          have hcut : cutQuot (word3 b) r (3 * a + 1 - (3 * a + 1)) =
              .zero :: (.zero :: word3 (b - (q + 1))) := by
            rw [Nat.sub_self, cutQuot_def, List.take_zero, List.nil_append, zero_add]
            apply List.ext_getElem (by simp [length_word3]; omega)
            intro t ht1 _
            have ht' : t < 2 + 3 * (b - (q + 1)) := by simp [length_word3] at ht1; omega
            rw [List.getElem_drop]
            cases t with
            | zero =>
              simp only [List.getElem_cons_zero]
              rw [word3_getElem (by omega), ite_eq_right (by omega)]
            | succ t' =>
              cases t' with
              | zero =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [word3_getElem (by omega), ite_eq_right (by omega)]
              | succ t'' =>
                simp only [List.getElem_cons_succ]
                rw [word3_getElem (by omega), word3_getElem (by omega)]
                exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
          rw [hcut, List.append_assoc,
            show [LevelTwoLetter.pos] ++ (.zero :: .zero :: word3 (b - (q + 1))) =
              word3 1 ++ word3 (b - (q + 1)) by simp [word3_succ, word3_zero],
            ← word3_add, ← word3_add, show a + (1 + (b - (q + 1))) = a + b - q by omega]
        have hw_q : eulerWord 0 (SignedIndex.ofPosList (threeOneThreeList q q)
            (pos_threeOneThreeList q q)) = word313 q 0 := by
          simpa using eulerWord_threeOneThree q 0
        rw [hsub, hquot, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, hw_q,
          motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
          List.replicate_zero, List.nil_append]
      · have hj_lt : j < q := lt_of_le_of_ne hjq hj_eq
        set i := q - j
        have hi1 : 1 ≤ i := by omega
        have hiq : i ≤ q := by omega
        rw [cutTerm_def, cutLeft_word313_le (by omega), cutRight_word313_gt (by omega) (by omega),
          ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega)]
        rw [motivicIterInt_pos_zero, length_cutSub_of_add_le (by rw [hlen]; omega),
          hodd_r.neg_one_pow, neg_smul, one_smul, map_neg, TensorProduct.neg_tmul]
        have hsub : (cutSub w r (3 * (a - i) + 1)).reverse = word313 j (q - j) := by
          have hslice : cutSub w r (3 * (a - i) + 1) = List.ofFn fun t : Fin r ↦
              if t.1 < 3 * i - 1 then (if (1 + t.1) % 3 = 0 then LevelTwoLetter.pos else .zero)
              else if t.1 = 3 * i - 1 then .pos
              else (if (1 + t.1) % 3 = 1 then .pos else .zero) := by
            have hl := length_cutSub_of_add_le (w := w) (r := r) (p := 3 * (a - i) + 1)
              (by rw [hlen]; omega)
            apply List.ext_getElem (by rw [hl, List.length_ofFn])
            intro t ht1 _
            have htr : t < r := hl ▸ ht1
            simp only [cutSub_def, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
            rcases lt_trichotomy (3 * (a - i) + 1 + t) (3 * a) with hlt | heq | hgt
            · rw [word313_getElem_lt hlt]
              simp only [show t < 3 * i - 1 by omega, ↓reduceIte,
                show (3 * (a - i) + 1 + t) % 3 = 0 ↔ (1 + t) % 3 = 0 by omega]
            · have hidx : w[3 * (a - i) + 1 + t]'(by rw [hlen]; omega) =
                  (word313 a b)[3 * a]'(by rw [length_word313]; omega) := by
                change (word313 a b)[3 * (a - i) + 1 + t]'_ = _
                congr 1
              rw [hidx, word313_getElem_mid]
              simp [show t = 3 * i - 1 by omega]
            · rw [word313_getElem_gt hgt (by omega)]
              simp only [show ¬ (t < 3 * i - 1) by omega, show ¬ (t = 3 * i - 1) by omega,
                ↓reduceIte, show (3 * (a - i) + 1 + t) % 3 = 1 ↔ (1 + t) % 3 = 1 by omega]
          rw [hslice, word313_sub_crossing_one_seven hi1 hiq, show q - i = j by omega]
        have hquot : cutQuot w r (3 * (a - i) + 1) = word3 (a + b - q) := by
          rw [cutQuot_def]; dsimp only [w]; rw [word313_def]
          have htake : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).take (3 * (a - i) + 1) =
              word3 (a - i) ++ [.pos] := by
            rw [List.append_assoc, List.take_append_of_le_length (by rw [length_word3]; omega)]
            apply List.ext_getElem (by simp [length_word3]; omega)
            intro t ht1 _
            have ht' : t < 3 * (a - i) + 1 := by simp [length_word3] at ht1; omega
            rw [List.getElem_take]
            rcases lt_or_eq_of_le (by omega : t ≤ 3 * (a - i)) with ht_lt | rfl
            · rw [word3_getElem (by omega),
                List.getElem_append_left (by rw [length_word3]; exact ht_lt),
                word3_getElem ht_lt]
            · rw [word3_getElem (by omega),
                List.getElem_append_right (by rw [length_word3])]
              simp [length_word3]
          have hdrop : (word3 a ++ [LevelTwoLetter.pos] ++ word3 b).drop (3 * (a - i) + 1 + r) =
              .zero :: (.zero :: word3 (b - (j + 1))) := by
            have hskip : (word3 a ++ [LevelTwoLetter.pos]).length ≤ 3 * (a - i) + 1 + r := by
              simp [length_word3]; omega
            rw [List.drop_append, List.drop_of_length_le hskip, List.nil_append]
            have hd : 3 * (a - i) + 1 + r - (word3 a ++ [LevelTwoLetter.pos]).length =
                3 * j + 1 := by
              simp [length_word3]; omega
            rw [hd]
            apply List.ext_getElem (by simp [length_word3]; omega)
            intro t ht1 _
            have ht' : t < 2 + 3 * (b - (j + 1)) := by simp [length_word3] at ht1; omega
            rw [List.getElem_drop]
            cases t with
            | zero =>
              simp only [List.getElem_cons_zero]
              rw [word3_getElem (by omega)]
              simp
            | succ t' =>
              cases t' with
              | zero =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [word3_getElem (by omega)]
                simp [show (3 * j + 1 + 1) % 3 ≠ 0 by omega]
              | succ t'' =>
                simp only [List.getElem_cons_succ]
                rw [word3_getElem (by omega), word3_getElem (by omega)]
                simp [show (3 * j + 1 + (t'' + 2)) % 3 = 0 ↔ t'' % 3 = 0 by omega]
          rw [htake, hdrop, List.append_assoc, List.singleton_append,
            show word3 (a - i) ++ (.pos :: .zero :: .zero :: word3 (b - (j + 1))) =
              word3 (a - i) ++ (word3 1 ++ word3 (b - (j + 1))) by simp [word3_succ, word3_zero],
            ← word3_add, ← word3_add, show a - i + (1 + (b - (j + 1))) = a + b - q by omega]
        have hw_q : eulerWord 0 (SignedIndex.ofPosList (threeOneThreeList q j)
            (pos_threeOneThreeList q j)) = word313 j (q - j) := by
          have hsum : j + (q - j) = q := Nat.add_sub_cancel' hjq
          simpa [hsum] using eulerWord_threeOneThree j (q - j)
        rw [hsub, hquot, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, hw_q,
          motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
          List.replicate_zero, List.nil_append]
    · intro j₁ hj₁ j₂ hj₂ hEq
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have := (Finset.mem_filter.mp hj₁).2.1
      have := (Finset.mem_filter.mp hj₂).2.1
      dsimp only at hEq
      omega
  rw [hS1, hS2, ← sub_eq_add_neg]

/-- For odd $r \equiv 1 \pmod 6$ with $7 \le r < 3m + 1$,
$D_r \sum_{a+b=m,\, 2 \nmid b} \zeta^{\mathfrak{m}}(3_a, 1, 3_b) =
\left(\sum_{a+b=r/3,\, 2 \nmid b} \zeta^{\mathfrak{l}}(3_a, 1, 3_b)\right) \otimes
\zeta^{\mathfrak{m}}(3_{m - r/3})$. -/
theorem deriv_mod_seven_sumMotivicThreeOneThree {m r : ℕ} (hodd : Odd r)
    (hr : r < 3 * m + 1) (hr1 : r % 6 = 1) (hr7 : 7 ≤ r) :
    motivicDeriv r (sumMotivicThreeOneThree m) =
      motivicProjLie r (sumMotivicThreeOneThree (r / 3)) ⊗ₜ[ℚ]
        motivicMZV 0 (List.replicate (m - r / 3) 3) (pos_replicate_three (m - r / 3)) := by
  set q := r / 3
  have hrq : r = 3 * q + 1 := by omega
  have hq2 : q % 2 = 0 := by omega
  have hq_pos : 1 ≤ q := by omega
  have hqm : q < m := by omega
  rw [sumMotivicThreeOneThree_def, sumMotivicThreeOneThree_def, map_sum, map_sum, sum_tmul]
  have hcongr :
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
          motivicDeriv r (motivicMZV 0 (threeOneThreeList m a) (pos_threeOneThreeList m a)) =
        ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
          ((∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ j ≤ a ∧ q - j ≤ m - a),
            motivicProjLie r (motivicMZV 0 (threeOneThreeList q j)
                (pos_threeOneThreeList q j)) ⊗ₜ[ℚ]
              motivicMZV 0 (List.replicate (m - q) 3) (pos_replicate_three (m - q))) -
          (∑ j ∈ (Finset.range (q + 1)).filter (fun j ↦ q - j ≤ a ∧ j + 1 ≤ m - a),
            motivicProjLie r (motivicMZV 0 (threeOneThreeList q j)
                (pos_threeOneThreeList q j)) ⊗ₜ[ℚ]
              motivicMZV 0 (List.replicate (m - q) 3) (pos_replicate_three (m - q)))) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    set b := m - a
    have hab : a + b = m := Nat.add_sub_cancel' ham
    have h1 := deriv_mod_one_word313 (a := a) (b := b) (q := q) hq_pos
      (by omega) (by rw [← hrq]; exact hodd)
    dsimp only at h1
    rw [← hrq, hab] at h1
    exact h1
  rw [hcongr, Finset.sum_sub_distrib]
  let A := (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a))
  let Q := Finset.range (q + 1)
  let F : ℕ → TensorProduct ℚ (motivicLiePiece r) MotivicEulerSum := fun j ↦
    motivicProjLie r (motivicMZV 0 (threeOneThreeList q j) (pos_threeOneThreeList q j)) ⊗ₜ[ℚ]
      motivicMZV 0 (List.replicate (m - q) 3) (pos_replicate_three (m - q))
  have hs1 : ∑ a ∈ A, ∑ j ∈ Q.filter (fun j ↦ j ≤ a ∧ q - j ≤ m - a), F j =
      ∑ j ∈ Q, ∑ a ∈ A.filter (fun a ↦ j ≤ a ∧ q - j ≤ m - a), F j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  have hs2 : ∑ a ∈ A, ∑ j ∈ Q.filter (fun j ↦ q - j ≤ a ∧ j + 1 ≤ m - a), F j =
      ∑ j ∈ Q, ∑ a ∈ A.filter (fun a ↦ q - j ≤ a ∧ j + 1 ≤ m - a), F j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hs1, hs2, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.sum_const]
  have hcount :
      (A.filter (fun a ↦ j ≤ a ∧ q - j ≤ m - a)).card =
        (A.filter (fun a ↦ q - j ≤ a ∧ j + 1 ≤ m - a)).card +
          if ¬ 2 ∣ (q - j) then 1 else 0 := by
    have hbij :
        (A.filter (fun a ↦ j ≤ a ∧ q - j + 1 ≤ m - a)).card =
          (A.filter (fun a ↦ q - j ≤ a ∧ j + 1 ≤ m - a)).card := by
      refine Finset.card_bij (fun a _ ↦ a + q - 2 * j) ?_ ?_ ?_
      · intro a ha
        have h1 := Finset.mem_filter.mp ha
        have h2 := Finset.mem_filter.mp h1.1
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2.1)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ?_⟩, ⟨by omega, by omega⟩⟩
        intro hd
        apply h2.2
        rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (Finset.mem_filter.mp ha₁).2.1
        have h2 := (Finset.mem_filter.mp ha₂).2.1
        omega
      · intro a' ha'
        have h1 := Finset.mem_filter.mp ha'
        have h2 := Finset.mem_filter.mp h1.1
        have ha'm : a' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2.1)
        refine ⟨a' + 2 * j - q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ?_⟩, ⟨by omega, by omega⟩⟩, by omega⟩
        intro hd
        apply h2.2
        rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
        omega
    have hpart :
        A.filter (fun a ↦ j ≤ a ∧ q - j ≤ m - a) =
          (if ¬ 2 ∣ (q - j) then {m - (q - j)} else ∅) ∪
            A.filter (fun a ↦ j ≤ a ∧ q - j + 1 ≤ m - a) := by
      ext a
      by_cases hnd : ¬ 2 ∣ (q - j)
      · rw [ite_eq_left hnd]
        simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨ham, hnd_m⟩, hja, hqb⟩
          rcases eq_or_lt_of_le hqb with heq | hgt
          · exact Or.inl (by omega)
          · exact Or.inr ⟨⟨ham, hnd_m⟩, hja, by omega⟩
        · rintro (rfl | ⟨⟨ham, hnd_m⟩, hja, hgt⟩)
          · refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
            rwa [show m - (m - (q - j)) = q - j by omega]
          · exact ⟨⟨ham, hnd_m⟩, hja, by omega⟩
      · rw [ite_eq_right hnd]
        simp only [Finset.empty_union, A, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨ham, hnd_m⟩, hja, hqb⟩
          refine ⟨⟨ham, hnd_m⟩, hja, ?_⟩
          rcases eq_or_lt_of_le hqb with heq | hgt
          · exfalso; apply hnd; rwa [heq]
          · omega
        · rintro ⟨⟨ham, hnd_m⟩, hja, hgt⟩
          exact ⟨⟨ham, hnd_m⟩, hja, by omega⟩
    have hdisj : Disjoint (if ¬ 2 ∣ (q - j) then ({m - (q - j)} : Finset ℕ) else ∅)
        (A.filter (fun a ↦ j ≤ a ∧ q - j + 1 ≤ m - a)) := by
      by_cases hnd : ¬ 2 ∣ (q - j)
      · rw [ite_eq_left hnd, Finset.disjoint_singleton_left]
        simp only [Finset.mem_filter]
        rintro ⟨_, _, hgt⟩
        omega
      · rw [ite_eq_right hnd]
        exact Finset.disjoint_empty_left _
    rw [hpart, Finset.card_union_of_disjoint hdisj, hbij, add_comm]
    congr 1
    split_ifs <;> simp
  rw [hcount, add_nsmul, add_sub_cancel_left]
  split_ifs <;> simp [F]

end DerivModOneWord313

section MainSectionSevenTheorem

private lemma isAdmissibleEuler_ofPosList {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    IsAdmissibleEuler (SignedIndex.ofPosList k hk) := by
  induction k with
  | nil => simp [SignedIndex.ofPosList_nil]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil,
        isAdmissibleEuler_singleton]
      intro h
      have h' := congrArg (fun z : SignedIndex ↦ (z.abs : ℕ)) h
      have hx := hlast (List.cons_ne_nil _ _)
      simp only [List.getLast_singleton] at hx
      change x = 1 at h'
      omega
    | cons y ys =>
      rw [SignedIndex.ofPosList_cons, isAdmissibleEuler_cons (by simp)]
      exact ih (fun c hc ↦ hk c (List.mem_cons_of_mem x hc)) fun hne ↦ by
        simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil x _)

/-- For every $m \in \mathbb{N}$,
$$\zeta_1^{\mathfrak{m}}(3_m) = -12 \sum_{\substack{a + b = m \\ 2 \nmid b}}
  \zeta^{\mathfrak{m}}(3_a, 1, 3_b).$$ -/
theorem motivicMZV_one_three_rep (m : ℕ) :
    motivicMZV 1 (List.replicate m 3) (pos_replicate_three m) =
      (-12 : ℚ) • sumMotivicThreeOneThree m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have hL : motivicMZV 1 (List.replicate 0 3) (pos_replicate_three 0) = 0 := by
        rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
          List.replicate_one, word3_zero, List.append_nil]
        exact motivicIterInt_replicate_eq_zero le_rfl LevelTwoLetter.isLevelOne_zero
      have hR : sumMotivicThreeOneThree 0 = 0 := by
        rw [sumMotivicThreeOneThree_def]
        have hfilt : (Finset.range (0 + 1)).filter (fun a ↦ ¬ 2 ∣ (0 - a)) = ∅ := by decide
        rw [hfilt, Finset.sum_empty]
      rw [hL, hR, smul_zero]
    | succ k =>
      set m := k + 1
      have hwtL : motivicMZV 1 (List.replicate m 3) (pos_replicate_three m) ∈
          motivicWeightPiece (3 * m + 1) := by
        rw [motivicMZV_eq_eulerSum]
        have h := motivicEulerSum_mem_weightPiece 1
          (SignedIndex.ofPosList (List.replicate m 3) (pos_replicate_three m))
        rwa [weight_ofPosList_replicate_three, add_comm] at h
      have hwtR : (-12 : ℚ) • sumMotivicThreeOneThree m ∈ motivicWeightPiece (3 * m + 1) :=
        Submodule.smul_mem _ _ (sumMotivicThreeOneThree_mem_weightPiece m)
      refine eq_of_motivicDeriv_eq_of_period_eq (by omega) hwtL hwtR ?_ ?_
      · intro r hodd hr
        rw [map_smul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hodd.pos) with rfl | hr1
        · rw [motivicMZV_eq_eulerSum, lem_D1 (not_mem_neg_one_ofPosList _ _),
            sumMotivicThreeOneThree_def, map_sum, Finset.sum_eq_zero (fun a _ ↦ by
              rw [motivicMZV_eq_eulerSum, lem_D1 (not_mem_neg_one_ofPosList _ _)]),
            smul_zero]
        · have hmod6 : r % 6 = 1 ∨ r % 6 = 3 ∨ r % 6 = 5 := by
            have := Nat.odd_iff.mp hodd; omega
          rcases hmod6 with hr6 | hr6 | hr6
          · have hr7 : 7 ≤ r := by omega
            rw [deriv_mod_one_one_three hodd hr hr6 hr7,
              deriv_mod_seven_sumMotivicThreeOneThree hodd hr hr6 hr7,
              ih (r / 3) (by omega), map_smul, smul_tmul']
          · rw [deriv_mod_three_one_three hodd hr hr6,
              deriv_mod_three_sumMotivicThreeOneThree hodd hr hr6,
              ih (m - r / 3) (by omega), tmul_smul]
          · rw [deriv_mod_five_one_three hodd hr hr6,
              deriv_mod_five_sumMotivicThreeOneThree hodd hr hr6, smul_zero]
      · rw [motivicMZV_one_three_eq_neg_three_sum m, map_smul, map_smul, Rat.smul_def,
          Rat.smul_def, sumMotivicThreeFourThree_def, sumMotivicThreeOneThree_def,
          map_sum, map_sum]
        have hperL : ∀ α ∈ Finset.range m,
            motivicPeriod (motivicMZV 0 (threeFourThreeList m α) (pos_threeFourThreeList m α)) =
              mzv (List.replicate α 3 ++ [4] ++ List.replicate (m - 1 - α) 3) := by
          intro α _
          have hlast : ∀ hne : threeFourThreeList m α ≠ [],
              2 ≤ (threeFourThreeList m α).getLast hne := fun hne ↦ by
            set x := (threeFourThreeList m α).getLast hne
            have hmem : x ∈ threeFourThreeList m α := List.getLast_mem hne
            rw [threeFourThreeList_def] at hmem
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hmem
            omega
          rw [motivicMZV_eq_eulerSum, motivicPeriod_eulerSum,
            ascEulerSumReg_zero_of_admissible (isAdmissibleEuler_ofPosList _ hlast),
            ascEulerSum_ofPosList _ hlast]
          rfl
        have hperR : ∀ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
            motivicPeriod (motivicMZV 0 (threeOneThreeList m a) (pos_threeOneThreeList m a)) =
              mzv (List.replicate a 3 ++ [1] ++ List.replicate (m - a) 3) := by
          intro a ha
          have hnd : ¬ 2 ∣ (m - a) := (Finset.mem_filter.mp ha).2
          have hpos_sub : 1 ≤ m - a := by
            by_contra h0
            have hz : m - a = 0 := by omega
            rw [hz] at hnd
            exact hnd ⟨0, rfl⟩
          have hlast : ∀ hne : threeOneThreeList m a ≠ [],
              2 ≤ (threeOneThreeList m a).getLast hne := fun hne ↦ by
            have heq : threeOneThreeList m a =
                (List.replicate a 3 ++ [1] ++ List.replicate (m - a - 1) 3) ++ [3] := by
              conv_lhs =>
                rw [threeOneThreeList_def, ← Nat.sub_add_cancel hpos_sub, List.replicate_succ',
                  ← List.append_assoc]
            have hget : (threeOneThreeList m a).getLast hne = 3 := by simp [heq]
            omega
          rw [motivicMZV_eq_eulerSum, motivicPeriod_eulerSum,
            ascEulerSumReg_zero_of_admissible (isAdmissibleEuler_ofPosList _ hlast),
            ascEulerSum_ofPosList _ hlast]
          rfl
        rw [Finset.sum_congr rfl hperL, Finset.sum_congr rfl hperR, sum_mzv_three_four_three_eq m]
        push_cast
        ring

/-- For every $m \in \mathbb{N}$,
$$\sum_{\alpha = 0}^{m - 1} \zeta^{\mathfrak{m}}(3_\alpha, 4, 3_{m - 1 - \alpha}) =
  4 \sum_{\substack{a + b = m \\ 2 \nmid b}} \zeta^{\mathfrak{m}}(3_a, 1, 3_b).$$ -/
theorem sum_motivicMZV_three_four_three_eq (m : ℕ) :
    sumMotivicThreeFourThree m = (4 : ℚ) • sumMotivicThreeOneThree m := by
  have h1 := motivicMZV_one_three_eq_neg_three_sum m
  have h2 := motivicMZV_one_three_rep m
  have h3 : (-3 : ℚ) • sumMotivicThreeFourThree m = (-12 : ℚ) • sumMotivicThreeOneThree m :=
    h1.symm.trans h2
  have h4 := congrArg ((-1 / 3 : ℚ) • ·) h3
  simpa only [smul_smul, show (-1 / 3 : ℚ) * -3 = 1 by norm_num,
    show (-1 / 3 : ℚ) * -12 = 4 by norm_num, one_smul] using h4

end MainSectionSevenTheorem

end Papers.arxiv_2309_06925
