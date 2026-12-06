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

public import Papers.arxiv_2309_06925.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 3: Motivic Lift of Zhao's $(1, \overline{2})$ Identity (`arXiv:2309.06925v1`)

This module formalizes Subsections 3.1--3.2 of Ce Xu and Jianqiang Zhao, *On some unramified
families of motivic Euler sums* (`arXiv:2309.06925v1`), lifting Zhao's identity
$8^\ell \zeta(\{1, \overline{2}\}_\ell) = \zeta(3_\ell)$ to motivic Euler sums without assuming
`MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`.

## Main declarations

- `Papers.arxiv_2309_06925.zhao_deriv_mod_one`,
  `Papers.arxiv_2309_06925.zhao_deriv_mod_three`,
  `Papers.arxiv_2309_06925.zhao_deriv_mod_five`: Goncharov coaction derivations $D_r$ on
  $\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell)$ for odd $r \equiv 1, 3, 5 \pmod 6$.
- `Papers.arxiv_2309_06925.zhao_one_neg_two_motivic`,
  `Papers.arxiv_2309_06925.eight_pow_zhao_one_neg_two_motivic`: motivic identity
  $2^{3\ell}\,\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell) = \zeta^{\mathfrak{m}}(3_\ell)$
  for all $\ell \in \mathbb{N}$.

## Source correspondence

Corresponds to Section 1 and Subsections 3.1--3.2 of `main.tex`
(`arXiv:2309.06925v1`):
- Equation `(1.4)` (`\label{equ:1bar2Motivic}`) and `(3.1)` (`\label{equ:1bar2MotivicAgain}`):
  `zhao_one_neg_two_motivic`, `eight_pow_zhao_one_neg_two_motivic`
- Equation `(3.2)` (`\label{equ:D_r1bar2}`): `zhao_deriv_mod_three`, `three_deriv_mod_three`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section ZhaoLift

/-- Every element of `List.replicate l 3` is at least $1$. -/
theorem posThree_mem_ge_one (l : ℕ) : ∀ c ∈ List.replicate l 3, 1 ≤ c := by
  intro c hc
  rcases List.mem_replicate.mp hc with ⟨_, rfl⟩
  decide

private lemma zhao_not_mem_neg_one (l : ℕ) :
    SignedIndex.neg 1 ∉ List.flatten (List.replicate l [.pos 1, .neg 2]) := by
  intro hmem
  rcases List.mem_flatten.mp hmem with ⟨u, hu, hcu⟩
  rcases List.mem_replicate.mp hu with ⟨_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
  rcases hcu with h | h <;> cases h

private lemma three_not_mem_neg_one (l : ℕ) :
    SignedIndex.neg 1 ∉ SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l) := by
  induction l with
  | zero => simp [SignedIndex.ofPosList_nil]
  | succ l ih =>
    simp only [List.replicate_succ, SignedIndex.ofPosList_cons, List.mem_cons]
    rintro (h | h)
    · have : (SignedIndex.neg 1).sgn = 1 := by
        rw [h, SignedIndex.ofPos_sgn]
      norm_num at this
    · exact ih h

private lemma zhao_weight (l : ℕ) :
    SignedIndex.weight (List.flatten (List.replicate l [.pos 1, .neg 2])) = 3 * l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, List.flatten_cons, SignedIndex.weight_append, ih,
      SignedIndex.weight_cons, SignedIndex.weight_cons, SignedIndex.weight_nil]
    have h1 : (SignedIndex.pos 1).abs = 1 := rfl
    have h2 : (SignedIndex.neg 2).abs = 2 := rfl
    rw [h1, h2]
    ring

private lemma three_weight (l : ℕ) :
    SignedIndex.weight (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l)) =
      3 * l := by
  induction l with
  | zero => simp [SignedIndex.ofPosList_nil]
  | succ l ih =>
    simp only [List.replicate_succ, SignedIndex.ofPosList_cons, SignedIndex.weight_cons,
      SignedIndex.ofPos_abs]
    rw [ih]
    ring

private lemma zhao_eulerSignProd (l : ℕ) :
    eulerSignProd (List.flatten (List.replicate l [.pos 1, .neg 2])) = decide (Even l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, List.flatten_cons, eulerSignProd_append, ih]
    have h12 : eulerSignProd [.pos 1, .neg 2] = false := rfl
    rw [h12]
    by_cases hl : Even l <;> simp [hl, Nat.even_add_one]

private lemma zhao_eulerWord_length (l : ℕ) :
    (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))).length = 3 * l := by
  rw [length_eulerWord, zero_add, zhao_weight]

private lemma three_eulerWord_length (l : ℕ) :
    (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l))).length =
      3 * l := by
  rw [length_eulerWord, zero_add, three_weight]

private lemma zhao_eulerWord_cons (l : ℕ) :
    eulerWord 0 (List.flatten (List.replicate (l + 1) [.pos 1, .neg 2])) =
      [LevelTwoLetter.ofSign (decide (Even (l + 1))),
        LevelTwoLetter.ofSign (decide (Even (l + 1))), .zero] ++
        eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2])) := by
  rw [List.replicate_succ, List.flatten_cons, eulerWord_append, zhao_eulerSignProd]
  have h12 : eulerWord 0 [.pos 1, .neg 2] = [.neg, .neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]
    rfl
  rw [h12]
  by_cases hl : Even l <;> simp [hl, Nat.even_add_one]

private lemma three_eulerWord_cons (l : ℕ) :
    eulerWord 0 (SignedIndex.ofPosList (List.replicate (l + 1) 3) (posThree_mem_ge_one (l + 1))) =
      [.pos, .zero, .zero] ++
        eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l)) := by
  have hlist : SignedIndex.ofPosList (List.replicate (l + 1) 3) (posThree_mem_ge_one (l + 1)) =
      [SignedIndex.ofPos (by omega : 1 ≤ 3)] ++
        SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l) := by
    simp only [List.replicate_succ, SignedIndex.ofPosList_cons, List.singleton_append]
  rw [hlist, eulerWord_append]
  have hsign : ∀ (m : ℕ) (hm : ∀ c ∈ List.replicate m 3, 1 ≤ c),
      eulerSignProd (SignedIndex.ofPosList (List.replicate m 3) hm) = true := by
    intro m
    induction m with
    | zero => intro _; simp [SignedIndex.ofPosList_nil]
    | succ k ih =>
      intro hk
      simp only [List.replicate_succ, SignedIndex.ofPosList_cons, eulerSignProd_cons, ih]
      rfl
  simp only [hsign l (posThree_mem_ge_one l), ↓reduceIte]
  rw [← zetaWord_eq_eulerWord (by omega), zetaWord_of_pos (by omega)]
  rfl

private lemma zhao_eulerWord_getElem (l : ℕ) {i : ℕ} (hi : i < 3 * l) :
    (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2])))[i]'(by
        rw [zhao_eulerWord_length]; exact hi) =
      if i % 3 = 2 then .zero else LevelTwoLetter.ofSign (decide (Even (l - i / 3))) := by
  induction l generalizing i with
  | zero => simp at hi
  | succ l ih =>
    have hcons := zhao_eulerWord_cons l
    have hget_cons :
        (eulerWord 0 (List.flatten (List.replicate (l + 1) [.pos 1, .neg 2])))[i]'(by
            rw [zhao_eulerWord_length]; exact hi) =
          ([LevelTwoLetter.ofSign (decide (Even (l + 1))),
            LevelTwoLetter.ofSign (decide (Even (l + 1))), .zero] ++
            eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2])))[i]'(by
              rw [← hcons, zhao_eulerWord_length]; exact hi) := by
      congr 1
    rw [hget_cons]
    by_cases hi3 : i < 3
    · rw [List.getElem_append_left (by simpa using hi3), Nat.div_eq_of_lt hi3, Nat.sub_zero]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
    · have hge : 3 ≤ i := Nat.le_of_not_lt hi3
      have hsub_lt : i - 3 < 3 * l := by omega
      have hlen_le :
          ([LevelTwoLetter.ofSign (decide (Even (l + 1))),
            LevelTwoLetter.ofSign (decide (Even (l + 1))), .zero] :
            List LevelTwoLetter).length ≤ i := by
        simpa using hge
      rw [List.getElem_append_right hlen_le]
      have hidx := ih hsub_lt
      have hidx_eq :
          (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2])))[i -
              ([LevelTwoLetter.ofSign (decide (Even (l + 1))),
                LevelTwoLetter.ofSign (decide (Even (l + 1))), .zero] :
                List LevelTwoLetter).length]'(by
              rw [zhao_eulerWord_length]; simpa using hsub_lt) =
            (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2])))[i - 3]'(by
              rw [zhao_eulerWord_length]; exact hsub_lt) := by
        congr 1
      have hmod_eq : (i - 3) % 3 = i % 3 := by
        rw [← Nat.add_mod_right (i - 3) 3, Nat.sub_add_cancel hge]
      have hdiv_eq : l - (i - 3) / 3 = l + 1 - i / 3 := by
        have hd := Nat.div_eq_sub_div (by omega : 0 < 3) hge
        have hi_lt : i / 3 < l + 1 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [hidx_eq, hidx, hmod_eq, hdiv_eq]

private lemma three_eulerWord_getElem (l : ℕ) {i : ℕ} (hi : i < 3 * l) :
    (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l)))[i]'(by
        rw [three_eulerWord_length]; exact hi) =
      if i % 3 = 0 then .pos else .zero := by
  induction l generalizing i with
  | zero => simp at hi
  | succ l ih =>
    have hcons := three_eulerWord_cons l
    have hget_cons :
        (eulerWord 0 (SignedIndex.ofPosList (List.replicate (l + 1) 3)
            (posThree_mem_ge_one (l + 1))))[i]'(by
            rw [three_eulerWord_length]; exact hi) =
          ([LevelTwoLetter.pos, .zero, .zero] ++
            eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
              (posThree_mem_ge_one l)))[i]'(by
              rw [← hcons, three_eulerWord_length]; exact hi) := by
      congr 1
    rw [hget_cons]
    by_cases hi3 : i < 3
    · rw [List.getElem_append_left (by simpa using hi3)]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
    · have hge : 3 ≤ i := Nat.le_of_not_lt hi3
      have hsub_lt : i - 3 < 3 * l := by omega
      have hlen_le : ([LevelTwoLetter.pos, .zero, .zero] : List LevelTwoLetter).length ≤ i := by
        simpa using hge
      rw [List.getElem_append_right hlen_le]
      have hidx := ih hsub_lt
      have hidx_eq :
          (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
              (posThree_mem_ge_one l)))[i -
              ([LevelTwoLetter.pos, .zero, .zero] : List LevelTwoLetter).length]'(by
              rw [three_eulerWord_length]; simpa using hsub_lt) =
            (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
              (posThree_mem_ge_one l)))[i - 3]'(by
              rw [three_eulerWord_length]; exact hsub_lt) := by
        congr 1
      have hmod_eq : (i - 3) % 3 = i % 3 := by
        rw [← Nat.add_mod_right (i - 3) 3, Nat.sub_add_cancel hge]
      rw [hidx_eq, hidx, hmod_eq]

private lemma cutQuot_eq_succ_of_getElem_eq {w : List LevelTwoLetter} {r p : ℕ}
    (hp : p + 1 + r ≤ w.length)
    (heq : w[p]'(by omega) = w[p + r]'(by omega)) :
    cutQuot w r p = cutQuot w r (p + 1) := by
  have htake : w.take (p + 1) = w.take p ++ [w[p]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have hdrop : w.drop (p + r) = w[p + r]'(by omega) :: w.drop (p + 1 + r) := by
    rw [List.drop_eq_getElem_cons (by omega), show p + r + 1 = p + 1 + r by omega]
  rw [cutQuot_def, cutQuot_def, htake, hdrop, heq, List.append_assoc, List.singleton_append]

private lemma getElem_cutSub {w : List LevelTwoLetter} {r p j : ℕ}
    (hp : p + r ≤ w.length) (hj : j < r) (hj1 : j < (cutSub w r p).length) :
    (cutSub w r p)[j]'hj1 = w[p + j]'(by omega) := by
  simp only [cutSub_def, List.getElem_take, List.getElem_drop]

private lemma getElem_cutSub_reverse {w : List LevelTwoLetter} {r p j : ℕ}
    (hp : p + r ≤ w.length) (hj : j < r) (hj1 : j < (cutSub w r p).reverse.length) :
    ((cutSub w r p).reverse)[j]'hj1 = w[p + (r - 1 - j)]'(by omega) := by
  have hlen : (cutSub w r p).length = r := length_cutSub_of_add_le hp
  rw [List.getElem_reverse]
  simp only [cutSub_def, List.getElem_take, List.getElem_drop]
  congr 1
  simp only [List.length_take, List.length_drop]
  omega

private lemma cutLeft_zhao_of_mod_two {l p : ℕ} (hp1 : 1 ≤ p) (hple : p ≤ 3 * l)
    (hm2 : (p - 1) % 3 = 2) :
    cutLeft .zero (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))) .pos p =
      .zero := by
  have hp_lt : p - 1 < (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))).length := by
    rw [zhao_eulerWord_length]; omega
  rw [← Nat.sub_add_cancel hp1, cutLeft_succ_of_lt hp_lt, zhao_eulerWord_getElem l (by omega)]
  simp [hm2]

private lemma cutLeft_zhao_of_ne_two {l p : ℕ} (hp1 : 1 ≤ p) (hple : p ≤ 3 * l)
    (hm2 : (p - 1) % 3 ≠ 2) :
    cutLeft .zero (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))) .pos p =
      LevelTwoLetter.ofSign (decide (Even (l - (p - 1) / 3))) := by
  have hp_lt : p - 1 < (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))).length := by
    rw [zhao_eulerWord_length]; omega
  rw [← Nat.sub_add_cancel hp1, cutLeft_succ_of_lt hp_lt, zhao_eulerWord_getElem l (by omega)]
  simp [hm2]

private lemma cutRight_zhao_of_eq {l r p : ℕ} (heq : p + r = 3 * l) :
    cutRight .zero (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))) .pos r p =
      .pos :=
  cutRight_of_add_eq_length (heq.trans (zhao_eulerWord_length l).symm)

private lemma cutRight_zhao_of_lt_mod_two {l r p : ℕ} (hlt : p + r < 3 * l)
    (hm2 : (p + r) % 3 = 2) :
    cutRight .zero (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))) .pos r p =
      .zero := by
  rw [cutRight_of_add_lt_length ((zhao_eulerWord_length l).symm ▸ hlt),
    zhao_eulerWord_getElem l hlt]
  simp [hm2]

private lemma cutRight_zhao_of_lt_ne_two {l r p : ℕ} (hlt : p + r < 3 * l)
    (hm2 : (p + r) % 3 ≠ 2) :
    cutRight .zero (eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))) .pos r p =
      LevelTwoLetter.ofSign (decide (Even (l - (p + r) / 3))) := by
  rw [cutRight_of_add_lt_length ((zhao_eulerWord_length l).symm ▸ hlt),
    zhao_eulerWord_getElem l hlt]
  simp [hm2]

private lemma cutLeft_three_of_mod_zero {l p : ℕ} (hp1 : 1 ≤ p) (hple : p ≤ 3 * l)
    (hm0 : (p - 1) % 3 = 0) :
    cutLeft .zero (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
      (posThree_mem_ge_one l))) .pos p = .pos := by
  have hp_lt : p - 1 < (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
      (posThree_mem_ge_one l))).length := by
    rw [three_eulerWord_length]; omega
  rw [← Nat.sub_add_cancel hp1, cutLeft_succ_of_lt hp_lt, three_eulerWord_getElem l (by omega)]
  simp [hm0]

private lemma cutLeft_three_of_ne_zero {l p : ℕ} (hple : p ≤ 3 * l)
    (hp0 : p = 0 ∨ (p - 1) % 3 ≠ 0) :
    cutLeft .zero (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
      (posThree_mem_ge_one l))) .pos p = .zero := by
  rcases eq_or_ne p 0 with rfl | hpos
  · exact cutLeft_zero _ _ _
  · have hm0 : (p - 1) % 3 ≠ 0 := hp0.resolve_left hpos
    have hp_lt : p - 1 < (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
        (posThree_mem_ge_one l))).length := by
      rw [three_eulerWord_length]; omega
    rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos), cutLeft_succ_of_lt hp_lt,
      three_eulerWord_getElem l (by omega)]
    simp [hm0]

private lemma cutRight_three_of_eq {l r p : ℕ} (heq : p + r = 3 * l) :
    cutRight .zero (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
      (posThree_mem_ge_one l))) .pos r p = .pos :=
  cutRight_of_add_eq_length (heq.trans (three_eulerWord_length l).symm)

private lemma cutRight_three_of_lt_mod_zero {l r p : ℕ} (hlt : p + r < 3 * l)
    (hm0 : (p + r) % 3 = 0) :
    cutRight .zero (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
      (posThree_mem_ge_one l))) .pos r p = .pos := by
  rw [cutRight_of_add_lt_length ((three_eulerWord_length l).symm ▸ hlt),
    three_eulerWord_getElem l hlt]
  simp [hm0]

private lemma cutRight_three_of_lt_ne_zero {l r p : ℕ} (hlt : p + r < 3 * l)
    (hm0 : (p + r) % 3 ≠ 0) :
    cutRight .zero (eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3)
      (posThree_mem_ge_one l))) .pos r p = .zero := by
  rw [cutRight_of_add_lt_length ((three_eulerWord_length l).symm ▸ hlt),
    three_eulerWord_getElem l hlt]
  simp [hm0]

private lemma zhao_cutSub_reverse {l r p q : ℕ} (hp : p + r ≤ 3 * l) (hq : q + r ≤ 3 * l)
    (hmod : ∀ j < r, (q + j) % 3 = 2 ↔ (p + (r - 1 - j)) % 3 = 2)
    (hpar : ∀ j < r, (q + j) % 3 ≠ 2 →
      (Even (l - (q + j) / 3) ↔ Even (l - (p + (r - 1 - j)) / 3))) :
    let w := eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))
    cutSub w r q = (cutSub w r p).reverse := by
  intro w
  have hlen : w.length = 3 * l := zhao_eulerWord_length l
  have hlenp : (cutSub w r p).length = r := length_cutSub_of_add_le (hlen ▸ hp)
  have hlenq : (cutSub w r q).length = r := length_cutSub_of_add_le (hlen ▸ hq)
  apply List.ext_getElem (by rw [hlenq, List.length_reverse, hlenp])
  intro j hj1 hj2
  have hjr : j < r := hlenq ▸ hj1
  rw [getElem_cutSub (hlen ▸ hq) hjr hj1, getElem_cutSub_reverse (hlen ▸ hp) hjr hj2,
    zhao_eulerWord_getElem l (by omega), zhao_eulerWord_getElem l (by omega)]
  by_cases hjm : (q + j) % 3 = 2
  · have hjqm : (p + (r - 1 - j)) % 3 = 2 := (hmod j hjr).mp hjm
    simp [hjm, hjqm]
  · have hjqm : (p + (r - 1 - j)) % 3 ≠ 2 := fun h ↦ hjm ((hmod j hjr).mpr h)
    simp only [hjm, hjqm, ↓reduceIte]
    rw [decide_eq_decide.mpr (hpar j hjr hjm)]

private lemma zhao_cutSub_antisymm {l r p : ℕ} (hp : p + r ≤ 3 * l)
    (hmod : ∀ j < r, (p + (r - 1 - j)) % 3 = 2 ↔ (p + j) % 3 = 2)
    (hpar : ∀ j < r, (p + j) % 3 ≠ 2 →
      (¬ Even (l - (p + (r - 1 - j)) / 3) ↔ Even (l - (p + j) / 3))) :
    let w := eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))
    LevelTwoLetter.negateWord (cutSub w r p).reverse = cutSub w r p := by
  intro w
  have hlen : w.length = 3 * l := zhao_eulerWord_length l
  have hlenp : (cutSub w r p).length = r := length_cutSub_of_add_le (hlen ▸ hp)
  apply List.ext_getElem
    (by rw [LevelTwoLetter.length_negateWord, List.length_reverse, hlenp])
  intro j hj1 hj2
  have hjr : j < r := hlenp ▸ hj2
  simp only [LevelTwoLetter.negateWord_def, List.getElem_map]
  rw [getElem_cutSub_reverse (hlen ▸ hp) hjr (by rwa [LevelTwoLetter.length_negateWord] at hj1),
    getElem_cutSub (hlen ▸ hp) hjr hj2,
    zhao_eulerWord_getElem l (by omega), zhao_eulerWord_getElem l (by omega)]
  by_cases hjm : (p + j) % 3 = 2
  · have hjqm : (p + (r - 1 - j)) % 3 = 2 := (hmod j hjr).mpr hjm
    simp [hjm, hjqm]
  · have hjqm : (p + (r - 1 - j)) % 3 ≠ 2 := fun h ↦ hjm ((hmod j hjr).mp h)
    simp only [hjm, hjqm, ↓reduceIte, LevelTwoLetter.negate_ofSign]
    rw [← decide_not, decide_eq_decide.mpr (hpar j hjr hjm)]

private lemma three_cutSub_reverse {l r p q : ℕ} (hp : p + r ≤ 3 * l) (hq : q + r ≤ 3 * l)
    (hmod : ∀ j < r, (q + j) % 3 = 0 ↔ (p + (r - 1 - j)) % 3 = 0) :
    let w := eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l))
    cutSub w r q = (cutSub w r p).reverse := by
  intro w
  have hlen : w.length = 3 * l := three_eulerWord_length l
  have hlenp : (cutSub w r p).length = r := length_cutSub_of_add_le (hlen ▸ hp)
  have hlenq : (cutSub w r q).length = r := length_cutSub_of_add_le (hlen ▸ hq)
  apply List.ext_getElem (by rw [hlenq, List.length_reverse, hlenp])
  intro j hj1 hj2
  have hjr : j < r := hlenq ▸ hj1
  rw [getElem_cutSub (hlen ▸ hq) hjr hj1, getElem_cutSub_reverse (hlen ▸ hp) hjr hj2,
    three_eulerWord_getElem l (by omega), three_eulerWord_getElem l (by omega)]
  by_cases h0 : (q + j) % 3 = 0
  · have h0' : (p + (r - 1 - j)) % 3 = 0 := (hmod j hjr).mp h0
    simp [h0, h0']
  · have h0' : (p + (r - 1 - j)) % 3 ≠ 0 := fun h ↦ h0 ((hmod j hjr).mpr h)
    simp [h0, h0']

/-- Goncharov coaction derivation $D_{3q}$ ($q$ odd, $q < \ell$) on
$\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell)$:
$D_{3q} \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell) =
\zeta^{\mathfrak{l}}(\{1, \overline{2}\}_q) \otimes
\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_{\ell-q})$. -/
theorem zhao_deriv_mod_three {l q : ℕ} (hodd : Odd q) (hql : q < l) :
    let z := fun m ↦ motivicEulerSum 0 (List.flatten (List.replicate m [.pos 1, .neg 2]))
    motivicDeriv (3 * q) (z l) =
      motivicProjLie (3 * q) (z q) ⊗ₜ[ℚ] z (l - q) := by
  intro z
  dsimp only [z]
  set r := 3 * q
  set w := eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))
  have hlen : w.length = 3 * l := zhao_eulerWord_length l
  have hodd_r : Odd r := (by decide : Odd 3).mul hodd
  have hr_lt : r < 3 * l := by omega
  rw [motivicEulerSum_eq_iterInt, motivicDeriv_iterInt_eq_sum hodd_r, hlen]
  let τ : ℕ → ℕ := fun p ↦ if p % 3 = 0 then p - 1 else p + 1
  have hsurv : ∑ p ∈ Finset.range (3 * l + 1 - r), cutTerm r .zero w .pos p =
      ∑ p ∈ ({0} : Finset ℕ), cutTerm r .zero w .pos p := by
    refine sum_range_eq_sum_survivors (3 * l + 1 - r) (cutTerm r .zero w .pos) {0}
      (fun p hp ↦ by rw [Finset.mem_singleton] at hp; subst hp; omega) τ ?_
    intro p hp hp0
    have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (by simpa using hp0)
    have hp_le : p + r ≤ 3 * l := by have := Finset.mem_range.mp hp; omega
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
    · set p' := p - 1
      have hp'_le : p' + r ≤ 3 * l := by omega
      have hτp : τ p = p' := by simp only [τ, hp3, ↓reduceIte]; rfl
      have hτp' : τ p' = p := by simp only [τ, show p' % 3 ≠ 0 by omega, ↓reduceIte]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτp]; omega,
        by rw [hτp]; exact hτp', ?_⟩
      rw [hτp, add_comm]
      have hquot : cutQuot w r p' = cutQuot w r p := by
        rw [show p = p' + 1 by omega]
        refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
        rw [zhao_eulerWord_getElem l (by omega), zhao_eulerWord_getElem l (by omega)]
        simp [show p' % 3 = 2 by omega, show (p' + r) % 3 = 2 by omega]
      have hlr1 : cutLeft .zero w .pos p = cutRight .zero w .pos r p' :=
        (cutLeft_zhao_of_mod_two hp_pos (by omega) (by omega)).trans
          (cutRight_zhao_of_lt_mod_two (by omega) (by omega)).symm
      have hlr2 : cutRight .zero w .pos r p = cutLeft .zero w .pos p' := by
        rw [cutLeft_zhao_of_ne_two (by omega) (by omega) (by omega)]
        have hevq : Even (q + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hodd)
        by_cases heq : p + r = 3 * l
        · rw [cutRight_zhao_of_eq heq]
          have h0 : l - (p' - 1) / 3 = q + 1 := by omega
          rw [h0]
          simp [hevq]
        · rw [cutRight_zhao_of_lt_ne_two (lt_of_le_of_ne hp_le heq) (by omega)]
          have hiff : Even (l - (p + r) / 3) ↔ Even (l - (p' - 1) / 3) := by
            rw [show l - (p' - 1) / 3 = l - (p + r) / 3 + (q + 1) by omega,
              Nat.even_add, iff_true_intro hevq, iff_true]
          rw [decide_eq_decide.mpr hiff]
      refine cutTerm_add_eq_zero_of_reverse hodd_r (hlen ▸ hp'_le) hquot hlr1 hlr2 ?_
      refine zhao_cutSub_reverse hp'_le hp_le (fun j _ ↦ by omega) (fun j hj _ ↦ ?_)
      obtain ⟨t, ht⟩ := hodd
      rw [Nat.even_iff, Nat.even_iff]; omega
    · refine Or.inl (cutTerm_eq_zero_of_antisymm hodd_r (hlen ▸ hp_le) ?_ ?_)
      · have hne : p + r ≠ 3 * l := by omega
        rw [cutLeft_zhao_of_ne_two hp_pos (by omega) (by omega),
          cutRight_zhao_of_lt_ne_two (lt_of_le_of_ne hp_le hne) (by omega),
          LevelTwoLetter.negate_ofSign]
        have hiff : Even (l - (p + r) / 3) ↔ ¬ Even (l - (p - 1) / 3) := by
          rw [show l - (p - 1) / 3 = l - (p + r) / 3 + q by omega, Nat.even_add]
          simp [Nat.not_even_iff_odd.mpr hodd]
        rw [← decide_not, decide_eq_decide.mpr hiff]
      · refine zhao_cutSub_antisymm hp_le (fun j _ ↦ by omega) (fun j hj _ ↦ ?_)
        obtain ⟨t, ht⟩ := hodd
        rw [Nat.even_iff, Nat.even_iff]; omega
    · set p' := p + 1
      have hp'_le : p' + r ≤ 3 * l := by omega
      have hτp : τ p = p' := ite_eq_right_iff.mpr fun h ↦ by omega
      have hτp' : τ p' = p := by simp only [τ, show p' % 3 = 0 by omega, ↓reduceIte]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτp],
        by rw [hτp]; exact hτp', ?_⟩
      rw [hτp]
      have hquot : cutQuot w r p = cutQuot w r p' := by
        refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
        rw [zhao_eulerWord_getElem l (by omega), zhao_eulerWord_getElem l (by omega)]
        simp [hp3, show (p + r) % 3 = 2 by omega]
      have hlr1 : cutLeft .zero w .pos p' = cutRight .zero w .pos r p :=
        (cutLeft_zhao_of_mod_two (by omega) (by omega) (by omega)).trans
          (cutRight_zhao_of_lt_mod_two (by omega) (by omega)).symm
      have hlr2 : cutRight .zero w .pos r p' = cutLeft .zero w .pos p := by
        rw [cutLeft_zhao_of_ne_two hp_pos (by omega) (by omega)]
        have hevq : Even (q + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hodd)
        by_cases heq : p' + r = 3 * l
        · rw [cutRight_zhao_of_eq heq]
          have h0 : l - (p - 1) / 3 = q + 1 := by omega
          rw [h0]
          simp [hevq]
        · rw [cutRight_zhao_of_lt_ne_two (lt_of_le_of_ne hp'_le heq) (by omega)]
          have hiff : Even (l - (p' + r) / 3) ↔ Even (l - (p - 1) / 3) := by
            rw [show l - (p - 1) / 3 = l - (p' + r) / 3 + (q + 1) by omega,
              Nat.even_add, iff_true_intro hevq, iff_true]
          rw [decide_eq_decide.mpr hiff]
      refine cutTerm_add_eq_zero_of_reverse hodd_r (hlen ▸ hp_le) hquot hlr1 hlr2 ?_
      refine zhao_cutSub_reverse hp_le hp'_le (fun j _ ↦ by omega) (fun j hj _ ↦ ?_)
      obtain ⟨t, ht⟩ := hodd
      rw [Nat.even_iff, Nat.even_iff]; omega
  rw [hsurv, Finset.sum_singleton, cutTerm_def]
  have hquot0 : cutQuot w r 0 =
      eulerWord 0 (List.flatten (List.replicate (l - q) [.pos 1, .neg 2])) := by
    rw [cutQuot_def, List.take_zero, List.nil_append, zero_add]
    apply List.ext_getElem
    · rw [List.length_drop, hlen, zhao_eulerWord_length]; omega
    · intro i hi1 hi2
      rw [List.getElem_drop]
      have hi_lt : i < 3 * (l - q) := by rwa [zhao_eulerWord_length] at hi2
      rw [zhao_eulerWord_getElem l (by omega), zhao_eulerWord_getElem (l - q) hi_lt]
      rw [show (r + i) % 3 = i % 3 by omega, show l - (r + i) / 3 = (l - q) - i / 3 by omega]
  have hright0 : cutRight .zero w .pos r 0 = LevelTwoLetter.ofSign (decide (Even (l - q))) := by
    rw [cutRight_zhao_of_lt_ne_two (by omega) (by omega), zero_add, show r / 3 = q by omega]
  set wq := eulerWord 0 (List.flatten (List.replicate q [.pos 1, .neg 2]))
  have hsub0 : cutSub w r 0 = if Even (l - q) then wq else LevelTwoLetter.negateWord wq := by
    have hsub_get : ∀ (i : ℕ) (hi : i < r), (cutSub w r 0)[i]'(by
        rw [length_cutSub_of_add_le (by rw [hlen, zero_add]; exact hr_lt.le)]; exact hi) =
        w[i]'(by rw [hlen]; omega) :=
      fun _ _ ↦ by simp only [cutSub_def, List.getElem_take, List.getElem_drop, zero_add]
    split_ifs with hlq
    · apply List.ext_getElem
      · rw [length_cutSub_of_add_le (by rw [hlen, zero_add]; exact hr_lt.le), zhao_eulerWord_length]
      · intro i hi1 hi2
        have hi_lt : i < 3 * q := by rwa [zhao_eulerWord_length] at hi2
        rw [hsub_get i (by omega), zhao_eulerWord_getElem l (by omega),
          zhao_eulerWord_getElem q hi_lt]
        by_cases hmod : i % 3 = 2
        · simp [hmod]
        · simp only [hmod, ↓reduceIte]
          have hiff : Even (l - i / 3) ↔ Even (q - i / 3) := by
            have hiq : i / 3 < q := Nat.div_lt_of_lt_mul (by omega)
            rw [show l - i / 3 = q - i / 3 + (l - q) by omega, Nat.even_add,
              iff_true_intro hlq, iff_true]
          rw [decide_eq_decide.mpr hiff]
    · apply List.ext_getElem
      · rw [length_cutSub_of_add_le (by rw [hlen, zero_add]; exact hr_lt.le),
          LevelTwoLetter.length_negateWord, zhao_eulerWord_length]
      · intro i hi1 hi2
        have hi_lt : i < 3 * q := by
          rwa [LevelTwoLetter.length_negateWord, zhao_eulerWord_length] at hi2
        rw [hsub_get i (by omega)]
        simp only [LevelTwoLetter.negateWord_def, List.getElem_map]
        rw [zhao_eulerWord_getElem l (by omega), zhao_eulerWord_getElem q hi_lt]
        by_cases hmod : i % 3 = 2
        · simp [hmod]
        · simp only [hmod, ↓reduceIte, LevelTwoLetter.negate_ofSign]
          have hiff : Even (l - i / 3) ↔ ¬ Even (q - i / 3) := by
            have hiq : i / 3 < q := Nat.div_lt_of_lt_mul (by omega)
            rw [show l - i / 3 = q - i / 3 + (l - q) by omega, Nat.even_add]; simp [hlq]
          rw [← decide_not, decide_eq_decide.mpr hiff]
  rw [hquot0, cutLeft_zero, hright0, hsub0]
  have hleft_eq : motivicIterInt .zero (if Even (l - q) then wq else LevelTwoLetter.negateWord wq)
      (LevelTwoLetter.ofSign (decide (Even (l - q)))) =
      motivicEulerSum 0 (List.flatten (List.replicate q [.pos 1, .neg 2])) := by
    split_ifs with hlq
    · simp [hlq, motivicEulerSum_eq_iterInt, wq]
    · simp only [hlq, decide_false, LevelTwoLetter.ofSign_false]
      rw [motivicIterInt_zero_neg, LevelTwoLetter.negateWord_negateWord,
        motivicEulerSum_eq_iterInt]
  rw [hleft_eq, ← motivicEulerSum_eq_iterInt]

/-- Goncharov coaction derivation $D_{3q}$ ($q$ odd, $q < \ell$) on $\zeta^{\mathfrak{m}}(3_\ell)$:
$D_{3q} \zeta^{\mathfrak{m}}(3_\ell) = \zeta^{\mathfrak{l}}(3_q) \otimes
\zeta^{\mathfrak{m}}(3_{\ell-q})$. -/
theorem three_deriv_mod_three {l q : ℕ} (hodd : Odd q) (hql : q < l) :
    motivicDeriv (3 * q) (motivicMZV 0 (List.replicate l 3) (posThree_mem_ge_one l)) =
      motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (posThree_mem_ge_one q)) ⊗ₜ[ℚ]
        motivicMZV 0 (List.replicate (l - q) 3) (posThree_mem_ge_one (l - q)) := by
  set r := 3 * q
  set w := eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l))
  have hlen : w.length = 3 * l := three_eulerWord_length l
  have hodd_r : Odd r := (by decide : Odd 3).mul hodd
  have hr_pos : 1 ≤ r := hodd_r.pos
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, motivicDeriv_iterInt_eq_sum hodd_r, hlen]
  let p₀ := 3 * (l - q)
  let τ : ℕ → ℕ := fun p ↦ if p % 3 = 0 then p + 1 else p - 1
  have hsurv : ∑ p ∈ Finset.range (3 * l + 1 - r), cutTerm r .zero w .pos p =
      ∑ p ∈ ({p₀} : Finset ℕ), cutTerm r .zero w .pos p := by
    refine sum_range_eq_sum_survivors (3 * l + 1 - r) (cutTerm r .zero w .pos) {p₀}
      (fun p hp ↦ by
        rw [Finset.mem_singleton] at hp; subst hp
        dsimp only [p₀, r]
        rw [Nat.mul_sub]
        omega) τ ?_
    intro p hp hp0
    have hp_lt : p < p₀ := by
      have h1 := Finset.mem_range.mp hp
      have h2 : p ≠ p₀ := by simpa using hp0
      omega
    have hpr_lt : p + r < 3 * l := by omega
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
    · set p' := p + 1
      have hp'_lt : p' + r < 3 * l := by omega
      have hτp : τ p = p' := by simp only [τ, hp3, ↓reduceIte]; rfl
      have hτp' : τ p' = p := by simp only [τ, show p' % 3 ≠ 0 by omega, ↓reduceIte]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτp]; omega,
        by rw [hτp]; exact hτp', ?_⟩
      rw [hτp]
      have hquot : cutQuot w r p = cutQuot w r p' := by
        refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
        rw [three_eulerWord_getElem l (by omega), three_eulerWord_getElem l hpr_lt]
        simp [hp3, show (p + r) % 3 = 0 by omega]
      have hlr1 : cutLeft .zero w .pos p' = cutRight .zero w .pos r p :=
        (cutLeft_three_of_mod_zero (by omega) (by omega) (by omega)).trans
          (cutRight_three_of_lt_mod_zero hpr_lt (by omega)).symm
      have hlr2 : cutRight .zero w .pos r p' = cutLeft .zero w .pos p :=
        (cutRight_three_of_lt_ne_zero hp'_lt (by omega)).trans
          (cutLeft_three_of_ne_zero (by omega)
            ((eq_or_ne p 0).imp_right fun _ ↦ by omega)).symm
      exact cutTerm_add_eq_zero_of_reverse hodd_r (hlen ▸ hpr_lt.le) hquot hlr1 hlr2
        (three_cutSub_reverse hpr_lt.le hp'_lt.le fun j _ ↦ by omega)
    · set p' := p - 1
      have hp'_lt : p' + r < 3 * l := by omega
      have hτp : τ p = p' := ite_eq_right_iff.mpr fun h ↦ by omega
      have hτp' : τ p' = p := by simp only [τ, show p' % 3 = 0 by omega, ↓reduceIte]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτp]; omega,
        by rw [hτp]; exact hτp', ?_⟩
      rw [hτp, add_comm]
      have hquot : cutQuot w r p' = cutQuot w r p := by
        rw [show p = p' + 1 by omega]
        refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
        rw [three_eulerWord_getElem l (by omega), three_eulerWord_getElem l hp'_lt]
        simp [show p' % 3 = 0 by omega, show (p' + r) % 3 = 0 by omega]
      have hlr1 : cutLeft .zero w .pos p = cutRight .zero w .pos r p' :=
        (cutLeft_three_of_mod_zero (by omega) (by omega) (by omega)).trans
          (cutRight_three_of_lt_mod_zero hp'_lt (by omega)).symm
      have hlr2 : cutRight .zero w .pos r p = cutLeft .zero w .pos p' :=
        (cutRight_three_of_lt_ne_zero hpr_lt (by omega)).trans
          (cutLeft_three_of_ne_zero (by omega)
            ((eq_or_ne p' 0).imp_right fun _ ↦ by omega)).symm
      exact cutTerm_add_eq_zero_of_reverse hodd_r (hlen ▸ hp'_lt.le) hquot hlr1 hlr2
        (three_cutSub_reverse hp'_lt.le hpr_lt.le fun j _ ↦ by omega)
    · exact Or.inl (cutTerm_eq_zero_of_same_end hr_pos (hlen ▸ hpr_lt.le)
        ((cutLeft_three_of_ne_zero (by omega) (Or.inr (by omega))).trans
          (cutRight_three_of_lt_ne_zero hpr_lt (by omega)).symm))
  rw [hsurv, Finset.sum_singleton, cutTerm_def]
  have hp0_add : p₀ + r = 3 * l := by omega
  have hl0 : cutLeft .zero w .pos p₀ = .zero :=
    cutLeft_three_of_ne_zero (by omega) (Or.inr (by omega))
  have hr0 : cutRight .zero w .pos r p₀ = .pos := cutRight_three_of_eq hp0_add
  have hquot0 : cutQuot w r p₀ =
      eulerWord 0 (SignedIndex.ofPosList (List.replicate (l - q) 3)
        (posThree_mem_ge_one (l - q))) := by
    rw [cutQuot_def, show w.drop (p₀ + r) = [] from List.drop_of_length_le (by rw [hlen, hp0_add]),
      List.append_nil]
    apply List.ext_getElem
    · rw [List.length_take, hlen, three_eulerWord_length]; omega
    · intro i hi1 hi2
      have hi_lt : i < 3 * (l - q) := by rwa [three_eulerWord_length] at hi2
      rw [List.getElem_take, three_eulerWord_getElem l (by omega),
        three_eulerWord_getElem (l - q) hi_lt]
  have hsub0 : cutSub w r p₀ =
      eulerWord 0 (SignedIndex.ofPosList (List.replicate q 3) (posThree_mem_ge_one q)) := by
    apply List.ext_getElem
    · rw [length_cutSub_of_add_le (hlen ▸ hp0_add.le), three_eulerWord_length]
    · intro i hi1 hi2
      have hi_lt : i < 3 * q := by rwa [three_eulerWord_length] at hi2
      simp only [cutSub_def, List.getElem_take, List.getElem_drop]
      rw [three_eulerWord_getElem l (by omega), three_eulerWord_getElem q hi_lt,
        show p₀ + i = 3 * (l - q) + i by rfl]
      simp
  rw [hl0, hr0, hquot0, hsub0, ← motivicEulerSum_eq_iterInt, ← motivicMZV_eq_eulerSum,
    ← motivicEulerSum_eq_iterInt, ← motivicMZV_eq_eulerSum]

/-- Vanishing of $D_r \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell)$ for odd $r < 3\ell$ with
$r \equiv 5 \pmod 6$. -/
theorem zhao_deriv_mod_five {l r : ℕ} (hodd : Odd r) (hr : r < 3 * l) (hr6 : r % 6 = 5) :
    motivicDeriv r (motivicEulerSum 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))) = 0 := by
  set w := eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))
  have hlen : w.length = 3 * l := zhao_eulerWord_length l
  have hr_pos : 1 ≤ r := hodd.pos
  rw [motivicEulerSum_eq_iterInt, motivicDeriv_iterInt_eq_sum hodd, hlen]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_le : p + r ≤ 3 * l := by have := Finset.mem_range.mp hp; omega
  refine cutTerm_eq_zero_of_same_end hr_pos (hlen ▸ hp_le) ?_
  rcases eq_or_ne p 0 with rfl | hp_pos
  · exact (cutLeft_zero _ _ _).trans
      (cutRight_zhao_of_lt_mod_two (by rw [zero_add]; exact hr) (by omega)).symm
  · have hp_ge : 1 ≤ p := Nat.pos_of_ne_zero hp_pos
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
    · have hlt : p + r < 3 * l := lt_of_le_of_ne hp_le (by omega)
      exact (cutLeft_zhao_of_mod_two hp_ge (by omega) (by omega)).trans
        (cutRight_zhao_of_lt_mod_two hlt (by omega)).symm
    · rw [cutLeft_zhao_of_ne_two hp_ge (by omega) (by omega)]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : (r + 1) % 6 = 0)
      have hevq : Even ((r + 1) / 3) := by
        rw [show (r + 1) / 3 = 2 * k by omega]
        exact even_two_mul k
      by_cases heq : p + r = 3 * l
      · rw [cutRight_zhao_of_eq heq, show l - (p - 1) / 3 = 2 * k by omega]
        simp [even_two_mul k]
      · rw [cutRight_zhao_of_lt_ne_two (lt_of_le_of_ne hp_le heq) (by omega)]
        have hiff : Even (l - (p - 1) / 3) ↔ Even (l - (p + r) / 3) := by
          rw [show l - (p - 1) / 3 = l - (p + r) / 3 + (r + 1) / 3 by omega,
            Nat.even_add, iff_true_intro hevq, iff_true]
        rw [decide_eq_decide.mpr hiff]
    · have hlt : p + r < 3 * l := lt_of_le_of_ne hp_le (by omega)
      rw [cutLeft_zhao_of_ne_two hp_ge (by omega) (by omega),
        cutRight_zhao_of_lt_ne_two hlt (by omega)]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : (r + 1) % 6 = 0)
      have hevq : Even ((r + 2) / 3) := by
        rw [show (r + 2) / 3 = 2 * k by omega]
        exact even_two_mul k
      have hiff : Even (l - (p - 1) / 3) ↔ Even (l - (p + r) / 3) := by
        rw [show l - (p - 1) / 3 = l - (p + r) / 3 + (r + 2) / 3 by omega,
          Nat.even_add, iff_true_intro hevq, iff_true]
      rw [decide_eq_decide.mpr hiff]

/-- Vanishing of $D_r \zeta^{\mathfrak{m}}(3_\ell)$ for odd $r < 3\ell$ with
$r \equiv 5 \pmod 6$. -/
theorem three_deriv_mod_five {l r : ℕ} (hodd : Odd r) (hr : r < 3 * l) (hr6 : r % 6 = 5) :
    motivicDeriv r (motivicMZV 0 (List.replicate l 3) (posThree_mem_ge_one l)) = 0 := by
  set w := eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l))
  have hlen : w.length = 3 * l := three_eulerWord_length l
  have hr_pos : 1 ≤ r := hodd.pos
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, motivicDeriv_iterInt_eq_sum hodd, hlen]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_le : p + r ≤ 3 * l := by have := Finset.mem_range.mp hp; omega
  refine cutTerm_eq_zero_of_same_end hr_pos (hlen ▸ hp_le) ?_
  rcases eq_or_ne p 0 with rfl | hp_pos
  · exact (cutLeft_zero _ _ _).trans
      (cutRight_three_of_lt_ne_zero (by rw [zero_add]; exact hr) (by omega)).symm
  · have hp_ge : 1 ≤ p := Nat.pos_of_ne_zero hp_pos
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
    · exact (cutLeft_three_of_ne_zero (by omega) (Or.inr (by omega))).trans
        (cutRight_three_of_lt_ne_zero (lt_of_le_of_ne hp_le (by omega)) (by omega)).symm
    · rw [cutLeft_three_of_mod_zero hp_ge (by omega) (by omega)]
      by_cases heq : p + r = 3 * l
      · exact (cutRight_three_of_eq heq).symm
      · exact (cutRight_three_of_lt_mod_zero (lt_of_le_of_ne hp_le heq) (by omega)).symm
    · exact (cutLeft_three_of_ne_zero (by omega) (Or.inr (by omega))).trans
        (cutRight_three_of_lt_ne_zero (lt_of_le_of_ne hp_le (by omega)) (by omega)).symm

/-- Vanishing of $D_r \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell)$ for odd $r < 3\ell$ with
$r \equiv 1 \pmod 6$. -/
theorem zhao_deriv_mod_one {l r : ℕ} (hodd : Odd r) (hr : r < 3 * l) (hr6 : r % 6 = 1) :
    motivicDeriv r (motivicEulerSum 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))) = 0 := by
  set w := eulerWord 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))
  have hlen : w.length = 3 * l := zhao_eulerWord_length l
  set m := r / 3
  have hm_ev : Even m := by
    obtain ⟨n, hn⟩ := Nat.dvd_of_mod_eq_zero (show (r - 1) % 6 = 0 by omega)
    rw [show m = 2 * n by omega]
    exact even_two_mul n
  rw [motivicEulerSum_eq_iterInt, motivicDeriv_iterInt_eq_sum hodd, hlen]
  let τ : ℕ → ℕ := fun p ↦ if p % 3 = 0 then p + 1 else p - 1
  refine sum_range_eq_zero_of_pairing (3 * l + 1 - r) (cutTerm r .zero w .pos) τ ?_
  intro p hp
  have hp_le : p + r ≤ 3 * l := by have := Finset.mem_range.mp hp; omega
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
  · set p' := p + 1
    have hpr_lt : p + r < 3 * l := by omega
    have hp'r_lt : p' + r < 3 * l := by omega
    have hτp : τ p = p' := by simp only [τ, hp3, ↓reduceIte]; rfl
    have hτp' : τ p' = p := by simp only [τ, show p' % 3 ≠ 0 by omega, ↓reduceIte]; omega
    refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hτp', ?_⟩
    rw [hτp]
    have hquot : cutQuot w r p = cutQuot w r p' := by
      refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
      rw [zhao_eulerWord_getElem l (by omega), zhao_eulerWord_getElem l hpr_lt]
      simp only [hp3, show (0 : ℕ) ≠ 2 by decide, show (p + r) % 3 ≠ 2 by omega, ↓reduceIte]
      have hiff : Even (l - p / 3) ↔ Even (l - (p + r) / 3) := by
        rw [show l - p / 3 = l - (p + r) / 3 + m by omega, Nat.even_add,
          iff_true_intro hm_ev, iff_true]
      rw [decide_eq_decide.mpr hiff]
    have hl_p : cutLeft .zero w .pos p = .zero := by
      rcases eq_or_ne p 0 with rfl | hpos
      · exact cutLeft_zero _ _ _
      · exact cutLeft_zhao_of_mod_two (Nat.pos_of_ne_zero hpos) (by omega) (by omega)
    have hr_p' : cutRight .zero w .pos r p' = .zero :=
      cutRight_zhao_of_lt_mod_two hp'r_lt (by omega)
    have hlr1 : cutLeft .zero w .pos p' = cutRight .zero w .pos r p := by
      rw [cutLeft_zhao_of_ne_two (by omega) (by omega) (by omega),
        cutRight_zhao_of_lt_ne_two hpr_lt (by omega)]
      have hiff : Even (l - (p' - 1) / 3) ↔ Even (l - (p + r) / 3) := by
        rw [show l - (p' - 1) / 3 = l - (p + r) / 3 + m by omega, Nat.even_add,
          iff_true_intro hm_ev, iff_true]
      rw [decide_eq_decide.mpr hiff]
    refine cutTerm_add_eq_zero_of_reverse hodd (hlen ▸ hp_le) hquot hlr1 (hr_p'.trans hl_p.symm) ?_
    refine zhao_cutSub_reverse hp_le hp'r_lt.le (fun j _ ↦ by omega) (fun j hj _ ↦ ?_)
    obtain ⟨t, ht⟩ := hm_ev
    rw [Nat.even_iff, Nat.even_iff]; omega
  · set p' := p - 1
    have hpr_lt : p + r < 3 * l := by omega
    have hp'r_lt : p' + r < 3 * l := by omega
    have hτp : τ p = p' := ite_eq_right_iff.mpr fun h ↦ by omega
    have hτp' : τ p' = p := by simp only [τ, show p' % 3 = 0 by omega, ↓reduceIte]; omega
    refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hτp', ?_⟩
    rw [hτp, add_comm]
    have hquot : cutQuot w r p' = cutQuot w r p := by
      rw [show p = p' + 1 by omega]
      refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
      rw [zhao_eulerWord_getElem l (by omega), zhao_eulerWord_getElem l hp'r_lt]
      simp only [show p' % 3 = 0 by omega, show (0 : ℕ) ≠ 2 by decide,
        show (p' + r) % 3 ≠ 2 by omega, ↓reduceIte]
      have hiff : Even (l - p' / 3) ↔ Even (l - (p' + r) / 3) := by
        rw [show l - p' / 3 = l - (p' + r) / 3 + m by omega, Nat.even_add,
          iff_true_intro hm_ev, iff_true]
      rw [decide_eq_decide.mpr hiff]
    have hl_p' : cutLeft .zero w .pos p' = .zero := by
      rcases eq_or_ne p' 0 with h0 | hpos
      · rw [h0]; exact cutLeft_zero _ _ _
      · exact cutLeft_zhao_of_mod_two (Nat.pos_of_ne_zero hpos) (by omega) (by omega)
    have hr_p : cutRight .zero w .pos r p = .zero := cutRight_zhao_of_lt_mod_two hpr_lt (by omega)
    have hlr1 : cutLeft .zero w .pos p = cutRight .zero w .pos r p' := by
      rw [cutLeft_zhao_of_ne_two (by omega) (by omega) (by omega),
        cutRight_zhao_of_lt_ne_two hp'r_lt (by omega)]
      have hiff : Even (l - (p - 1) / 3) ↔ Even (l - (p' + r) / 3) := by
        rw [show l - (p - 1) / 3 = l - (p' + r) / 3 + m by omega, Nat.even_add,
          iff_true_intro hm_ev, iff_true]
      rw [decide_eq_decide.mpr hiff]
    refine cutTerm_add_eq_zero_of_reverse hodd (hlen ▸ hp'r_lt.le) hquot hlr1
      (hr_p.trans hl_p'.symm) ?_
    refine zhao_cutSub_reverse hp'r_lt.le hp_le (fun j _ ↦ by omega) (fun j hj _ ↦ ?_)
    obtain ⟨t, ht⟩ := hm_ev
    rw [Nat.even_iff, Nat.even_iff]; omega
  · refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (hlen ▸ hp_le) ?_ ?_)
    · rw [cutLeft_zhao_of_ne_two (by omega) (by omega) (by omega), LevelTwoLetter.negate_ofSign]
      have hm1_odd : Odd (m + 1) := hm_ev.add_one
      by_cases heq : p + r = 3 * l
      · rw [cutRight_zhao_of_eq heq, show l - (p - 1) / 3 = m + 1 by omega]
        simp [Nat.not_even_iff_odd.mpr hm1_odd]
      · rw [cutRight_zhao_of_lt_ne_two (lt_of_le_of_ne hp_le heq) (by omega)]
        have hiff : Even (l - (p + r) / 3) ↔ ¬ Even (l - (p - 1) / 3) := by
          rw [show l - (p - 1) / 3 = l - (p + r) / 3 + (m + 1) by omega, Nat.even_add]
          simp [Nat.not_even_iff_odd.mpr hm1_odd]
        rw [← decide_not, decide_eq_decide.mpr hiff]
    · refine zhao_cutSub_antisymm hp_le (fun j _ ↦ by omega) (fun j hj _ ↦ ?_)
      obtain ⟨t, ht⟩ := hm_ev
      rw [Nat.even_iff, Nat.even_iff]; omega

/-- Vanishing of $D_r \zeta^{\mathfrak{m}}(3_\ell)$ for odd $r < 3\ell$ with
$r \equiv 1 \pmod 6$. -/
theorem three_deriv_mod_one {l r : ℕ} (hodd : Odd r) (hr : r < 3 * l) (hr6 : r % 6 = 1) :
    motivicDeriv r (motivicMZV 0 (List.replicate l 3) (posThree_mem_ge_one l)) = 0 := by
  set w := eulerWord 0 (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l))
  have hlen : w.length = 3 * l := three_eulerWord_length l
  have hr_pos : 1 ≤ r := hodd.pos
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, motivicDeriv_iterInt_eq_sum hodd, hlen]
  let τ : ℕ → ℕ := fun p ↦ if p % 3 = 1 then p + 1 else p - 1
  refine sum_range_eq_zero_of_pairing (3 * l + 1 - r) (cutTerm r .zero w .pos) τ ?_
  intro p hp
  have hp_le : p + r ≤ 3 * l := by have := Finset.mem_range.mp hp; omega
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
  · have hpr_lt : p + r < 3 * l := by omega
    refine Or.inl (cutTerm_eq_zero_of_same_end hr_pos (hlen ▸ hp_le) ?_)
    refine (cutLeft_three_of_ne_zero (by omega)
      ((eq_or_ne p 0).imp_right fun _ ↦ by omega)).trans
      (cutRight_three_of_lt_ne_zero hpr_lt (by omega)).symm
  · set p' := p + 1
    have hp'_le : p' + r ≤ 3 * l := by omega
    have hpr_lt : p + r < 3 * l := by omega
    have hτp : τ p = p' := by simp only [τ, hp3, ↓reduceIte]; rfl
    have hτp' : τ p' = p := by simp only [τ, show p' % 3 ≠ 1 by omega, ↓reduceIte]; omega
    refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hτp', ?_⟩
    rw [hτp]
    have hquot : cutQuot w r p = cutQuot w r p' := by
      refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
      rw [three_eulerWord_getElem l (by omega), three_eulerWord_getElem l hpr_lt]
      simp [show p % 3 ≠ 0 by omega, show (p + r) % 3 ≠ 0 by omega]
    have hlr1 : cutLeft .zero w .pos p' = cutRight .zero w .pos r p :=
      (cutLeft_three_of_ne_zero (by omega) (Or.inr (by omega))).trans
        (cutRight_three_of_lt_ne_zero hpr_lt (by omega)).symm
    have hlr2 : cutRight .zero w .pos r p' = cutLeft .zero w .pos p := by
      rw [cutLeft_three_of_mod_zero (by omega) (by omega) (by omega)]
      by_cases heq : p' + r = 3 * l
      · exact cutRight_three_of_eq heq
      · exact cutRight_three_of_lt_mod_zero (lt_of_le_of_ne hp'_le heq) (by omega)
    exact cutTerm_add_eq_zero_of_reverse hodd (hlen ▸ hp_le) hquot hlr1 hlr2
      (three_cutSub_reverse hp_le hp'_le fun j _ ↦ by omega)
  · set p' := p - 1
    have hp'r_lt : p' + r < 3 * l := by omega
    have hτp : τ p = p' := ite_eq_right_iff.mpr fun h ↦ by omega
    have hτp' : τ p' = p := by simp only [τ, show p' % 3 = 1 by omega, ↓reduceIte]; omega
    refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hτp', ?_⟩
    rw [hτp, add_comm]
    have hquot : cutQuot w r p' = cutQuot w r p := by
      rw [show p = p' + 1 by omega]
      refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
      rw [three_eulerWord_getElem l (by omega), three_eulerWord_getElem l hp'r_lt]
      simp [show p' % 3 ≠ 0 by omega, show (p' + r) % 3 ≠ 0 by omega]
    have hlr1 : cutLeft .zero w .pos p = cutRight .zero w .pos r p' :=
      (cutLeft_three_of_ne_zero (by omega) (Or.inr (by omega))).trans
        (cutRight_three_of_lt_ne_zero hp'r_lt (by omega)).symm
    have hlr2 : cutRight .zero w .pos r p = cutLeft .zero w .pos p' := by
      rw [cutLeft_three_of_mod_zero (by omega) (by omega) (by omega)]
      by_cases heq : p + r = 3 * l
      · exact cutRight_three_of_eq heq
      · exact cutRight_three_of_lt_mod_zero (lt_of_le_of_ne hp_le heq) (by omega)
    exact cutTerm_add_eq_zero_of_reverse hodd (hlen ▸ hp'r_lt.le) hquot hlr1 hlr2
      (three_cutSub_reverse hp'r_lt.le hp_le fun j _ ↦ by omega)

/-- For every $\ell \in \mathbb{N}$,
$2^{3\ell}\,\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell) = \zeta^{\mathfrak{m}}(3_\ell)$
in $\mathcal{H}^2_{3\ell}$. -/
theorem zhao_one_neg_two_motivic (l : ℕ) :
    (2 : ℚ) ^ (3 * l) •
        motivicEulerSum 0 (List.flatten (List.replicate l [.pos 1, .neg 2])) =
      motivicMZV 0 (List.replicate l 3)
        (fun c hc ↦ by rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; decide) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, one_smul, List.replicate_zero, List.flatten_nil,
        motivicEulerSum_zero_nil, motivicMZV_zero_nil]
    | succ k =>
      set l := k + 1
      have hwtL :
          (2 : ℚ) ^ (3 * l) •
              motivicEulerSum 0 (List.flatten (List.replicate l [.pos 1, .neg 2])) ∈
            motivicWeightPiece (3 * l) := by
        refine Submodule.smul_mem _ _ ?_
        have h :=
          motivicEulerSum_mem_weightPiece 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))
        rwa [zero_add, zhao_weight l] at h
      have hwtR : motivicMZV 0 (List.replicate l 3) (posThree_mem_ge_one l) ∈
          motivicWeightPiece (3 * l) := by
        rw [motivicMZV_eq_eulerSum]
        have h := motivicEulerSum_mem_weightPiece 0
          (SignedIndex.ofPosList (List.replicate l 3) (posThree_mem_ge_one l))
        rwa [zero_add, three_weight l] at h
      refine eq_of_motivicDeriv_eq_of_period_eq (by omega) hwtL hwtR ?_
        (motivicPeriod_zhao_one_neg_two l)
      intro r hodd hr
      rw [map_smul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hodd.pos) with rfl | hr1
      · rw [lem_D1 (zhao_not_mem_neg_one l), smul_zero,
          motivicMZV_eq_eulerSum, lem_D1 (three_not_mem_neg_one l)]
      · have hmod6 : r % 6 = 1 ∨ r % 6 = 3 ∨ r % 6 = 5 := by
          have := Nat.odd_iff.mp hodd
          omega
        rcases hmod6 with hr6 | hr6 | hr6
        · rw [zhao_deriv_mod_one hodd hr hr6, smul_zero, three_deriv_mod_one hodd hr hr6]
        · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : r % 3 = 0)
          have hq_odd : Odd q := by
            by_contra hq_ev
            rw [Nat.not_odd_iff_even] at hq_ev
            exact (Nat.not_even_iff_odd.mpr hodd) (hq_ev.mul_left 3)
          have hql : q < l := by omega
          have hlq : l - q < l := by have := hq_odd.pos; omega
          rw [zhao_deriv_mod_three hq_odd hql, three_deriv_mod_three hq_odd hql]
          have ih1 := ih q hql
          have ih2 := ih (l - q) hlq
          dsimp only
          rw [← ih1, ← ih2, map_smul, smul_tmul_smul, ← pow_add,
            show 3 * q + 3 * (l - q) = 3 * l by omega]
        · rw [zhao_deriv_mod_five hodd hr hr6, smul_zero, three_deriv_mod_five hodd hr hr6]

/-- Equivalent $8^\ell$ formulation of `zhao_one_neg_two_motivic`:
$8^\ell\,\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell) = \zeta^{\mathfrak{m}}(3_\ell)$. -/
theorem eight_pow_zhao_one_neg_two_motivic (l : ℕ) :
    (8 : ℚ) ^ l •
        motivicEulerSum 0 (List.flatten (List.replicate l [.pos 1, .neg 2])) =
      motivicMZV 0 (List.replicate l 3)
        (fun c hc ↦ by rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; decide) := by
  have h8 : (8 : ℚ) ^ l = (2 : ℚ) ^ (3 * l) := by
    rw [pow_mul]; norm_num
  rw [h8]
  exact zhao_one_neg_two_motivic l

end ZhaoLift

end Papers.arxiv_2309_06925
