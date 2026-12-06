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

public import PaperLib.NumberTheory.MultipleZeta.AlternatingEvenBlock
public import Papers.arxiv_2309_06925.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 2: Repeated Single Alternating Euler Sums (`arXiv:2309.06925v1`)

This module formalizes Proposition 2.3 (`prop-singleES`) of Ce Xu and Jianqiang Zhao,
*On some unramified families of motivic Euler sums* (`arXiv:2309.06925v1`).

## Main declarations

- `Papers.arxiv_2309_06925.prop_singleES_unramified`: for all $m \ge 2$ and $d \ge 1$,
  $\zeta^{\mathfrak{m}}(\{\overline{m}\}_d)$ is unramified of weight $md$.
- `Papers.arxiv_2309_06925.prop_singleES_even`: for all $s \ge 1$ and $d \ge 1$,
  $\zeta^{\mathfrak{m}}(\{\overline{2s}\}_d) = c\,\zeta^{\mathfrak{m}}(2sd)$ for the rational
  Shen--He coefficient $c \in \mathbb{Q}$ (`MultipleZeta.shenHeCoeff s d`).

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2309.06925v1`):
- Proposition 2.3 (`\label{prop-singleES}`), `(2.3)` (`\label{equ:zbarmd}`):
  `prop_singleES_unramified`
- Proposition 2.3 (`\label{prop-singleES}`), `(2.4)` (`\label{equ:2sd}`):
  `prop_singleES_even`

## Formalization notes

In `(2.4)` (`main.tex:535–538`), the printed formula for the Shen--He coefficient $c$ writes $m$
for the upper summation limit $s$ in the exponent and parenthesizes the exponential factor inside
$\prod_{j=1}^s$; `prop_singleES_even` uses the exact Shen--He formula (`MultipleZeta.shenHeCoeff`),
and the $(s, d) = (2, 1)$ counterexample is recorded in `OneBarTwoOne.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section SingleEulerSum

private lemma eulerSignProd_replicate_ofNeg {m d : ℕ} (hm : 1 ≤ m) :
    eulerSignProd (List.replicate d (SignedIndex.ofNeg hm)) = decide (Even d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, eulerSignProd_cons, ih, SignedIndex.ofNeg_def]
    have hsgn : signedIndexBool (SignedIndex.neg ⟨m, hm⟩) = false := rfl
    rw [hsgn]
    by_cases hd : Even d <;> simp [hd, Nat.even_add_one]

private lemma eulerWord_replicate_ofNeg_length {m d : ℕ} (hm : 1 ≤ m) :
    (eulerWord 0 (List.replicate d (SignedIndex.ofNeg hm))).length = m * d := by
  rw [length_eulerWord, zero_add]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, SignedIndex.weight_cons, ih, SignedIndex.ofNeg_abs]
    ring

private lemma eulerWord_replicate_ofNeg_getElem {m d : ℕ} (hm : 1 ≤ m) {i : ℕ}
    (hi : i < m * d) :
    (eulerWord 0 (List.replicate d (SignedIndex.ofNeg hm)))[i]'(by
        rw [eulerWord_replicate_ofNeg_length hm]; exact hi) =
      if i % m = 0 then LevelTwoLetter.ofSign (decide (Even (d - i / m))) else .zero := by
  induction d generalizing i with
  | zero => simp at hi
  | succ d ih =>
    have hcons : eulerWord 0 (List.replicate (d + 1) (SignedIndex.ofNeg hm)) =
        LevelTwoLetter.ofSign (decide (Even (d + 1))) ::
          List.replicate (m - 1) .zero ++
            eulerWord 0 (List.replicate d (SignedIndex.ofNeg hm)) := by
      rw [List.replicate_succ, eulerWord_zero_cons, ← List.replicate_succ,
        eulerSignProd_replicate_ofNeg hm, SignedIndex.ofNeg_abs]
    have hhead_len :
        (LevelTwoLetter.ofSign (decide (Even (d + 1))) :: List.replicate (m - 1) .zero).length =
          m := by
      simp only [List.length_cons, List.length_replicate]
      omega
    have hget_cons :
        (eulerWord 0 (List.replicate (d + 1) (SignedIndex.ofNeg hm)))[i]'(by
            rw [eulerWord_replicate_ofNeg_length hm]; exact hi) =
          (LevelTwoLetter.ofSign (decide (Even (d + 1))) :: List.replicate (m - 1) .zero ++
            eulerWord 0 (List.replicate d (SignedIndex.ofNeg hm)))[i]'(by
              rw [← hcons, eulerWord_replicate_ofNeg_length hm]; exact hi) := by
      congr 1
    rw [hget_cons]
    by_cases him : i < m
    · rw [List.getElem_append_left (by rw [hhead_len]; exact him), Nat.div_eq_of_lt him,
        Nat.sub_zero]
      cases i with
      | zero => simp [Nat.zero_mod]
      | succ j =>
        have hmod : (j + 1) % m ≠ 0 := by rw [Nat.mod_eq_of_lt him]; omega
        simp [hmod, List.getElem_cons_succ, List.getElem_replicate]
    · have hge : m ≤ i := Nat.le_of_not_lt him
      have hsub_lt : i - m < m * d := by rw [Nat.mul_succ] at hi; omega
      have hhead_le :
          (LevelTwoLetter.ofSign (decide (Even (d + 1))) ::
            List.replicate (m - 1) .zero).length ≤ i := by
        rw [hhead_len]; exact hge
      rw [List.getElem_append_right hhead_le]
      have hidx :
          (eulerWord 0 (List.replicate d (SignedIndex.ofNeg hm)))[i -
              (LevelTwoLetter.ofSign (decide (Even (d + 1))) ::
                List.replicate (m - 1) .zero).length]'(by
            rw [eulerWord_replicate_ofNeg_length hm, hhead_len]; exact hsub_lt) =
          (eulerWord 0 (List.replicate d (SignedIndex.ofNeg hm)))[i - m]'(by
            rw [eulerWord_replicate_ofNeg_length hm]; exact hsub_lt) := by
        congr 1
        omega
      have hmod_eq : (i - m) % m = i % m := by
        rw [← Nat.add_mod_right (i - m) m, Nat.sub_add_cancel hge]
      rw [hidx, ih hsub_lt, hmod_eq]
      have hdiv_eq : d - (i - m) / m = d + 1 - i / m := by
        have hd_div := Nat.div_eq_sub_div (by omega : 0 < m) hge
        have hi_lt : i / m < d + 1 := Nat.div_lt_of_lt_mul hi
        omega
      rw [hdiv_eq]

private lemma cutQuot_eq_of_eq_prefix_suffix {w : List LevelTwoLetter} {r p q : ℕ}
    (hpq : p ≤ q) (hqr : q + r ≤ w.length)
    (hshift : (w.drop (p + r)).take (q - p) = (w.drop p).take (q - p)) :
    cutQuot w r p = cutQuot w r q := by
  have htake_q : w.take q = w.take p ++ (w.drop p).take (q - p) := by
    conv_lhs => rw [← List.take_append_drop p w, List.take_append]
    congr 1
    · rw [List.take_take, Nat.min_eq_right hpq]
    · simp only [List.length_take]
      rw [Nat.min_eq_left (by omega : p ≤ w.length)]
  have hdrop_p : w.drop (p + r) = (w.drop (p + r)).take (q - p) ++ w.drop (q + r) := by
    have h1 := List.take_append_drop (q - p) (w.drop (p + r))
    rw [List.drop_drop, show p + r + (q - p) = q + r by omega] at h1
    exact h1.symm
  rw [cutQuot_def, cutQuot_def, htake_q, hdrop_p, hshift, List.append_assoc]

private lemma cutQuot_replicate_ofNeg_eq_drop {m d q : ℕ} (hm : 1 ≤ m) :
    let w := eulerWord 0 (List.replicate d (SignedIndex.ofNeg hm))
    w.drop (q * m) = eulerWord 0 (List.replicate (d - q) (SignedIndex.ofNeg hm)) := by
  intro w
  apply List.ext_getElem
  · rw [List.length_drop, eulerWord_replicate_ofNeg_length hm,
      eulerWord_replicate_ofNeg_length hm, Nat.mul_sub, mul_comm q m]
  · intro i hi1 hi2
    rw [List.getElem_drop]
    have hlt2 : i < m * (d - q) := by rwa [eulerWord_replicate_ofNeg_length hm] at hi2
    have hlt1 : q * m + i < m * d := by
      have : m * (d - q) = m * d - q * m := by rw [Nat.mul_sub, mul_comm q m]
      omega
    rw [eulerWord_replicate_ofNeg_getElem hm hlt1, eulerWord_replicate_ofNeg_getElem hm hlt2]
    have hqm : (q * m + i) % m = i % m := by rw [mul_comm q m, Nat.mul_add_mod]
    have hdiv : d - (q * m + i) / m = (d - q) - i / m := by
      rw [mul_comm q m, Nat.mul_add_div (by omega : 0 < m)]
      omega
    rw [hqm, hdiv]

private lemma cutLeft_replicate_ofNeg_of_mod_one {m d p : ℕ} (hm : 2 ≤ m) (hp : p ≤ m * d)
    (hp1 : p % m = 1) :
    let w := eulerWord 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))
    cutLeft .zero w .pos p = LevelTwoLetter.ofSign (decide (Even (d - p / m))) := by
  intro w
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp1
  have hi_lt : p - 1 < m * d := by omega
  have hp_lt : p - 1 < w.length := by rw [eulerWord_replicate_ofNeg_length (by omega)]; exact hi_lt
  have hp_div : p = m * (p / m) + 1 := by
    have := Nat.div_add_mod p m; rw [hp1] at this; exact this.symm
  have hp1m : (p - 1) % m = 0 := by
    rw [show p - 1 = m * (p / m) by omega, Nat.mul_mod_right]
  have hp1d : (p - 1) / m = p / m := by
    rw [show p - 1 = m * (p / m) by omega, Nat.mul_div_right _ (by omega)]
  calc cutLeft .zero w .pos p
      = cutLeft .zero w .pos ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp_pos]
    _ = w[p - 1]'hp_lt := cutLeft_succ_of_lt hp_lt
    _ = LevelTwoLetter.ofSign (decide (Even (d - p / m))) := by
        rw [eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hi_lt]
        simp [hp1m, hp1d]

private lemma cutLeft_replicate_ofNeg_eq_zero {m d p : ℕ} (hm : 2 ≤ m) (hp : p ≤ m * d)
    (hpne : p % m ≠ 1) :
    let w := eulerWord 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))
    cutLeft .zero w .pos p = .zero := by
  intro w
  rcases eq_or_ne p 0 with rfl | hp0
  · exact cutLeft_zero .zero w .pos
  · have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp0
    have hi_lt : p - 1 < m * d := by omega
    have hp_lt : p - 1 < w.length := by
      rw [eulerWord_replicate_ofNeg_length (by omega)]; exact hi_lt
    have hp1m : (p - 1) % m ≠ 0 := by
      intro h0
      have : p % m = ((p - 1) + 1) % m := by rw [Nat.sub_add_cancel hp_pos]
      rw [this, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm] at hpne
      exact hpne rfl
    calc cutLeft .zero w .pos p
        = cutLeft .zero w .pos ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp_pos]
      _ = w[p - 1]'hp_lt := cutLeft_succ_of_lt hp_lt
      _ = .zero := by
          rw [eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hi_lt]
          simp [hp1m]

private lemma cutRight_replicate_ofNeg_of_dvd {m d r p : ℕ} (hm : 2 ≤ m)
    (hp : p + r ≤ m * d) (hpr : (p + r) % m = 0) :
    let w := eulerWord 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))
    cutRight .zero w .pos r p = LevelTwoLetter.ofSign (decide (Even (d - (p + r) / m))) := by
  intro w
  have hlen : w.length = m * d := eulerWord_replicate_ofNeg_length (by omega)
  rcases eq_or_lt_of_le hp with heq | hlt
  · rw [cutRight_of_add_eq_length (heq.trans hlen.symm), heq, Nat.mul_div_right _ (by omega),
      Nat.sub_self]
    simp
  · rw [cutRight_of_add_lt_length (hlen ▸ hlt),
      eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hlt]
    simp [hpr]

private lemma cutRight_replicate_ofNeg_eq_zero {m d r p : ℕ} (hm : 2 ≤ m)
    (hp : p + r ≤ m * d) (hpr : (p + r) % m ≠ 0) :
    let w := eulerWord 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))
    cutRight .zero w .pos r p = .zero := by
  intro w
  have hlen : w.length = m * d := eulerWord_replicate_ofNeg_length (by omega)
  have hlt : p + r < m * d := lt_of_le_of_ne hp fun heq ↦ hpr (by rw [heq, Nat.mul_mod_right])
  rw [cutRight_of_add_lt_length (hlen ▸ hlt),
    eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hlt]
  simp [hpr]

private lemma cutQuot_replicate_ofNeg_zeros_eq {m d r p q : ℕ} (hm : 2 ≤ m)
    (hpq : p ≤ q) (hqr : q + r ≤ m * d)
    (hz1 : ∀ i, p ≤ i → i < q → i % m ≠ 0)
    (hz2 : ∀ i, p + r ≤ i → i < q + r → i % m ≠ 0) :
    let w := eulerWord 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))
    cutQuot w r p = cutQuot w r q := by
  intro w
  have hlen : w.length = m * d := eulerWord_replicate_ofNeg_length (by omega)
  refine cutQuot_eq_of_eq_prefix_suffix hpq (hlen ▸ hqr) ?_
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, hlen]; omega
  · intro i hi1 hi2
    simp only [List.length_take, List.length_drop, hlen] at hi1 hi2
    simp only [List.getElem_take, List.getElem_drop]
    have hlt1 : p + r + i < m * d := by omega
    have hlt2 : p + i < m * d := by omega
    rw [eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hlt1,
      eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hlt2]
    simp [hz2 (p + r + i) (by omega) (by omega), hz1 (p + i) (by omega) (by omega)]

private lemma cutSub_replicate_ofNeg_span {m d r p q : ℕ} (hm : 2 ≤ m)
    (hp1 : p % m = 1) (hpq : p ≤ q) (hq_add : q + r = m * (p / m + r / m + 1))
    (hq_le : q + r ≤ m * d) :
    let w := eulerWord 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))
    (if Even (r / m + 1) then
      cutSub w r q = (cutSub w r p).reverse ∧ cutRight .zero w .pos r q = cutLeft .zero w .pos p
    else
      cutSub w r q = LevelTwoLetter.negateWord (cutSub w r p).reverse ∧
        cutRight .zero w .pos r q = (cutLeft .zero w .pos p).negate) := by
  intro w
  have hlen : w.length = m * d := eulerWord_replicate_ofNeg_length (by omega)
  have hp_le : p + r ≤ m * d := by omega
  have hlenp : (cutSub w r p).length = r := length_cutSub_of_add_le (hlen ▸ hp_le)
  have hlenq : (cutSub w r q).length = r := length_cutSub_of_add_le (hlen ▸ hq_le)
  have hp_div : p = m * (p / m) + 1 := by
    have := Nat.div_add_mod p m; rw [hp1] at this; exact this.symm
  have hr_lt_mul : r < m * (r / m + 1) := by
    have h1 := Nat.div_add_mod r m
    have h2 : r % m < m := Nat.mod_lt r (by omega)
    rw [mul_add, mul_one]; omega
  have hk_le : p / m + r / m + 1 ≤ d := by nlinarith
  have hl_p := cutLeft_replicate_ofNeg_of_mod_one (d := d) hm (by omega) hp1
  have hr_q := cutRight_replicate_ofNeg_of_dvd (d := d) hm hq_le (by rw [hq_add, Nat.mul_mod_right])
  dsimp only at hl_p hr_q
  rw [hq_add, Nat.mul_div_right _ (by omega)] at hr_q
  have hidx_rel : ∀ i, i < r →
      ((p + i) % m = 0 ↔ (q + (r - 1 - i)) % m = 0) ∧
      ((p + i) % m = 0 →
        (d - (q + (r - 1 - i)) / m) + (d - (p + i) / m) =
          2 * (d - (p / m + r / m + 1)) + (r / m + 1)) := by
    intro i hi
    have hpi : p + i = m * (p / m) + (i + 1) := by omega
    have hsub_le : i + 1 ≤ m * (p / m + r / m + 1) := by nlinarith
    have hqi : q + (r - 1 - i) = m * (p / m + r / m + 1) - (i + 1) := by omega
    have hmod_iff : (p + i) % m = 0 ↔ (q + (r - 1 - i)) % m = 0 := by
      constructor <;> intro hm0
      · have hdvd : m ∣ (i + 1) := by
          rw [hpi, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hm0
          exact Nat.dvd_of_mod_eq_zero hm0
        rcases hdvd with ⟨t, ht⟩
        have ht_le : t ≤ p / m + r / m + 1 := by nlinarith
        rw [hqi, ht, ← Nat.mul_sub, Nat.mul_mod_right]
      · have hdvd : m ∣ (i + 1) := (Nat.dvd_sub_iff_right hsub_le (dvd_mul_right m _)).mp
          (Nat.dvd_of_mod_eq_zero (hqi ▸ hm0))
        rcases hdvd with ⟨t, ht⟩
        rw [hpi, ht, ← mul_add, Nat.mul_mod_right]
    refine ⟨hmod_iff, fun hm0 ↦ ?_⟩
    have hdvd : m ∣ (i + 1) := by
      rw [hpi, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hm0
      exact Nat.dvd_of_mod_eq_zero hm0
    rcases hdvd with ⟨t, ht⟩
    have ht_le : t ≤ r / m := by nlinarith
    have hpd' : p / m + t ≤ d := by
      have : m * (p / m + t) = p + i := by rw [mul_add, ← ht]; omega
      nlinarith
    have hqd' : t ≤ p / m + r / m + 1 :=
      Nat.le_trans ht_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))
    have hpd : (p + i) / m = p / m + t := by
      rw [hpi, ht, ← mul_add, mul_comm m (p / m + t), Nat.mul_div_cancel _ (by omega)]
    have hqd : (q + (r - 1 - i)) / m = p / m + r / m + 1 - t := by
      rw [hqi, ht, ← Nat.mul_sub, mul_comm m (p / m + r / m + 1 - t),
        Nat.mul_div_cancel _ (by omega)]
    rw [hpd, hqd]
    zify [hk_le, hpd', hqd', show p / m + r / m + 1 - t ≤ d by omega]
    ring
  have hpoint : ∀ j (hj : j < r),
      (cutSub w r q)[j]'(hlenq.symm ▸ hj) =
        let opp := ((cutSub w r p).reverse)[j]'(by rw [List.length_reverse, hlenp]; exact hj)
        if Even (r / m + 1) then opp else opp.negate := by
    intro j hj
    set i := r - 1 - j
    have hi : i < r := by omega
    have hj_eq : r - 1 - i = j := by omega
    have hqj_lt : q + j < m * d := by omega
    have hpi_lt : p + i < m * d := by omega
    have hq_el : (cutSub w r q)[j]'(hlenq.symm ▸ hj) = w[q + j]'(hlen ▸ hqj_lt) := by
      simp only [cutSub_def, List.getElem_take, List.getElem_drop]
    have hp_el : ((cutSub w r p).reverse)[j]'(by rw [List.length_reverse, hlenp]; exact hj) =
        w[p + i]'(hlen ▸ hpi_lt) := by
      rw [List.getElem_reverse]
      simp only [cutSub_def, List.getElem_take, List.getElem_drop]
      congr 1
      simp only [List.length_take, List.length_drop, hlen]
      omega
    rw [hq_el, hp_el, eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hqj_lt,
      eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hpi_lt]
    obtain ⟨hmod_iff, hpar⟩ := hidx_rel i hi
    rw [hj_eq] at hmod_iff hpar
    by_cases hmodp : (p + i) % m = 0
    · have hmodq : (q + j) % m = 0 := hmod_iff.mp hmodp
      have hsum := hpar hmodp
      simp only [hmodq, hmodp, ↓reduceIte]
      split_ifs with hev
      · obtain ⟨t, ht⟩ := hev
        have hiff : Even (d - (q + j) / m) ↔ Even (d - (p + i) / m) := by
          rw [Nat.even_iff, Nat.even_iff]; omega
        rw [show decide (Even (d - (q + j) / m)) = decide (Even (d - (p + i) / m)) from
          decide_eq_decide.mpr hiff]
      · rw [LevelTwoLetter.negate_ofSign]
        have h1 : (r / m + 1) % 2 = 1 := Nat.not_even_iff.mp hev
        have hiff : Even (d - (q + j) / m) ↔ ¬ Even (d - (p + i) / m) := by
          rw [Nat.even_iff, Nat.even_iff]; omega
        rw [show decide (Even (d - (q + j) / m)) = !decide (Even (d - (p + i) / m)) from by
          rw [← decide_not]; exact decide_eq_decide.mpr hiff]
    · have hmodq : (q + j) % m ≠ 0 := fun h ↦ hmodp (hmod_iff.mpr h)
      simp only [hmodq, hmodp, ↓reduceIte]
      split_ifs <;> rfl
  have hpd_le : p / m ≤ d :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_succ _) hk_le)
  have hdiff : d - p / m = d - (p / m + r / m + 1) + (r / m + 1) := by
    zify [hk_le, hpd_le]
    ring
  split_ifs with hev
  · refine ⟨List.ext_getElem (by rw [hlenq, List.length_reverse, hlenp]) fun j hj1 hj2 ↦ ?_, ?_⟩
    · simpa [hev] using hpoint j (hlenq ▸ hj1)
    · rw [hr_q, hl_p]
      have hiff : Even (d - (p / m + r / m + 1)) ↔ Even (d - p / m) := by
        rw [hdiff, Nat.even_add, iff_true_intro hev, iff_true]
      rw [show decide (Even (d - (p / m + r / m + 1))) = decide (Even (d - p / m)) from
        decide_eq_decide.mpr hiff]
  · refine ⟨List.ext_getElem
        (by rw [hlenq, LevelTwoLetter.length_negateWord, List.length_reverse, hlenp])
        fun j hj1 hj2 ↦ ?_, ?_⟩
    · have hmap : (LevelTwoLetter.negateWord (cutSub w r p).reverse)[j]'hj2 =
          (((cutSub w r p).reverse)[j]'(by
            rwa [LevelTwoLetter.length_negateWord] at hj2)).negate := by
        simp [LevelTwoLetter.negateWord_def]
      rw [hmap]
      simpa [hev] using hpoint j (hlenq ▸ hj1)
    · rw [hr_q, hl_p, LevelTwoLetter.negate_ofSign]
      have hiff : Even (d - (p / m + r / m + 1)) ↔ ¬ Even (d - p / m) := by
        rw [hdiff, Nat.even_add]
        simp [hev]
      rw [show decide (Even (d - (p / m + r / m + 1))) = !decide (Even (d - p / m)) from by
        rw [← decide_not]; exact decide_eq_decide.mpr hiff]

private lemma cutTerm_replicate_ofNeg_pair_cancel {m d r p q : ℕ} (hm : 2 ≤ m)
    (hodd : Odd r) (hr_mod : r % m ≠ m - 1) (hp1 : p % m = 1)
    (hq_eq : q = p + (m - 1 - r % m)) (hq_le : q + r ≤ m * d) :
    let w := eulerWord 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))
    cutTerm r .zero w .pos p + cutTerm r .zero w .pos q = 0 := by
  intro w
  have hlen : w.length = m * d := eulerWord_replicate_ofNeg_length (by omega)
  have hp_div : p = m * (p / m) + 1 := by
    have := Nat.div_add_mod p m; rw [hp1] at this; exact this.symm
  have hr_div : r = m * (r / m) + r % m := (Nat.div_add_mod r m).symm
  have hr_lt : r % m < m := Nat.mod_lt r (by omega)
  have hp_le : p + r ≤ m * d := by omega
  have hq_add : q + r = m * (p / m + r / m + 1) := by
    have hsum_m : m - 1 - r % m + 1 + r % m = m := by omega
    calc q + r = p + (m - 1 - r % m) + r := by rw [hq_eq]
      _ = m * (p / m) + m * (r / m) + (m - 1 - r % m + 1 + r % m) := by omega
      _ = m * (p / m + r / m + 1) := by rw [hsum_m]; ring
  have hq_le_mul : q ≤ m * (p / m + 1) := by
    rw [mul_add, mul_one]; omega
  have hpr_div : p + r = m * (p / m + r / m) + (1 + r % m) := by
    conv_lhs => rw [hp_div, hr_div]
    ring
  have hquot : cutQuot w r p = cutQuot w r q := by
    refine cutQuot_replicate_ofNeg_zeros_eq (d := d) hm (by omega) hq_le ?_ ?_
    · intro i hi1 hi2 hm0
      rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨t, rfl⟩
      have h1 : p / m < t := Nat.lt_of_mul_lt_mul_left (by omega : m * (p / m) < m * t)
      have h2 : t < p / m + 1 := Nat.lt_of_mul_lt_mul_left (by omega : m * t < m * (p / m + 1))
      omega
    · intro i hi1 hi2 hm0
      rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨t, rfl⟩
      have h1 : p / m + r / m < t :=
        Nat.lt_of_mul_lt_mul_left (by omega : m * (p / m + r / m) < m * t)
      have h2 : t < p / m + r / m + 1 :=
        Nat.lt_of_mul_lt_mul_left (by omega : m * t < m * (p / m + r / m + 1))
      omega
  have hpr_nz : (p + r) % m ≠ 0 := by
    rw [hpr_div, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have hq_mod : q % m ≠ 1 := by
    rw [show q = m * (p / m) + (m - r % m) by omega, Nat.mul_add_mod]
    rcases eq_or_ne (r % m) 0 with h0 | hpos
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hrp := cutRight_replicate_ofNeg_eq_zero (d := d) hm hp_le hpr_nz
  have hlq := cutLeft_replicate_ofNeg_eq_zero (d := d) hm (by omega) hq_mod
  dsimp only at hrp hlq
  have hspan := cutSub_replicate_ofNeg_span hm hp1 (by omega) hq_add hq_le
  dsimp only at hspan
  split_ifs at hspan with hev
  · exact cutTerm_add_eq_zero_of_reverse hodd (hlen ▸ hp_le) hquot
      (hlq.trans hrp.symm) hspan.2 hspan.1
  · exact cutTerm_add_eq_zero_of_negate_reverse hodd (hlen ▸ hp_le) hquot
      (by rw [hlq, hrp]; rfl) hspan.2 hspan.1

private lemma cut_replicate_ofNeg_eq_zero_of_not_dvd {m d r : ℕ} (hm : 2 ≤ m)
    (hodd : Odd r) (hr : r < m * d) (hndvd : ¬ m ∣ r) :
    motivicDeriv r (motivicEulerSum 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))) =
      0 := by
  set x := SignedIndex.ofNeg (by omega : 1 ≤ m)
  set w := eulerWord 0 (List.replicate d x)
  have hlen : w.length = m * d := eulerWord_replicate_ofNeg_length (by omega)
  have hrem_pos : 0 < r % m := Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hrem_lt : r % m < m := Nat.mod_lt r (by omega)
  have hr_pos : 1 ≤ r := hodd.pos
  rw [motivicEulerSum_eq_iterInt, motivicDeriv_iterInt_eq_sum hodd, hlen]
  by_cases hlast : r % m = m - 1
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_le : p + r ≤ m * d := by have := Finset.mem_range.mp hp; omega
    rcases eq_or_ne (p % m) 1 with hp1 | hpne1
    · have hp_div : p = m * (p / m) + 1 := by
        have := Nat.div_add_mod p m; rw [hp1] at this; exact this.symm
      have hr_div : r = m * (r / m) + (m - 1) := by
        have := Nat.div_add_mod r m; rw [hlast] at this; exact this.symm
      have hp_add : p + r = m * (p / m + r / m + 1) := by
        calc p + r = m * (p / m) + m * (r / m) + m := by omega
          _ = m * (p / m + r / m + 1) := by ring
      have hspan := cutSub_replicate_ofNeg_span hm hp1 le_rfl hp_add hp_le
      dsimp only at hspan
      split_ifs at hspan with hev
      · exact cutTerm_eq_zero_of_same_end hr_pos (hlen ▸ hp_le) hspan.2.symm
      · exact cutTerm_eq_zero_of_antisymm hodd (hlen ▸ hp_le) hspan.2 hspan.1.symm
    · have hpr_nz : (p + r) % m ≠ 0 := by
        rw [Nat.add_mod, hlast]
        have hlt : p % m < m := Nat.mod_lt p (by omega)
        intro h0
        rcases eq_or_ne (p % m) 0 with hp0 | hpn0
        · rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [show p % m + (m - 1) = m + (p % m - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at h0
          exact hpne1 (by omega)
      exact cutTerm_eq_zero_of_same_end hr_pos (hlen ▸ hp_le)
        ((cutLeft_replicate_ofNeg_eq_zero (d := d) hm (by omega) hpne1).trans
          (cutRight_replicate_ofNeg_eq_zero (d := d) hm hp_le hpr_nz).symm)
  · let τ : ℕ → ℕ := fun p ↦ if p % m = 1 then p + (m - 1 - r % m) else p - (m - 1 - r % m)
    refine sum_range_eq_zero_of_pairing (m * d + 1 - r) (cutTerm r .zero w .pos) τ ?_
    intro p hp
    have hp_le : p + r ≤ m * d := by have := Finset.mem_range.mp hp; omega
    have hr_div : r = m * (r / m) + r % m := (Nat.div_add_mod r m).symm
    by_cases hp1 : p % m = 1
    · set q := p + (m - 1 - r % m)
      have hp_div : p = m * (p / m) + 1 := by
        have := Nat.div_add_mod p m; rw [hp1] at this; exact this.symm
      have hk_lt : p / m + r / m < d :=
        Nat.lt_of_mul_lt_mul_left (by rw [mul_add]; omega : m * (p / m + r / m) < m * d)
      have hq_add : q + r = m * (p / m + r / m + 1) := by
        have hsum_m : m - 1 - r % m + 1 + r % m = m := by omega
        calc q + r = m * (p / m) + m * (r / m) + (m - 1 - r % m + 1 + r % m) := by omega
          _ = m * (p / m + r / m + 1) := by rw [hsum_m]; ring
      have hq_le : q + r ≤ m * d := by rw [hq_add]; exact Nat.mul_le_mul_left m hk_lt
      have hq_mod : q % m = m - r % m := by
        rw [show q = m * (p / m) + (m - r % m) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]
      have hτp : τ p = q := by simp only [τ, hp1, ↓reduceIte]; rfl
      have hτq : τ q = p := by
        simp only [τ, show q % m ≠ 1 by rw [hq_mod]; omega, ↓reduceIte]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hτq, ?_⟩
      rw [hτp]
      exact cutTerm_replicate_ofNeg_pair_cancel hm hodd hlast hp1 rfl hq_le
    · by_cases hpm : p % m = m - r % m
      · set q := p - (m - 1 - r % m)
        have hp_div : p = m * (p / m) + (m - r % m) := by
          have := Nat.div_add_mod p m; rw [hpm] at this; exact this.symm
        have hq_mod : q % m = 1 := by
          rw [show q = m * (p / m) + 1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
        have hτp : τ p = q := ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim
        have hτq : τ q = p := by simp only [τ, hq_mod, ↓reduceIte]; omega
        refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτp]; exact hτq, ?_⟩
        rw [hτp, add_comm]
        exact cutTerm_replicate_ofNeg_pair_cancel hm hodd hlast hq_mod (by omega) hp_le
      · have hpr_nz : (p + r) % m ≠ 0 := by
          rw [Nat.add_mod]
          have hlt : p % m < m := Nat.mod_lt p (by omega)
          intro h0
          rcases eq_or_ne (p % m) 0 with hp0 | hpn0
          · rw [hp0, zero_add, Nat.mod_eq_of_lt hrem_lt] at h0; omega
          · rcases lt_or_ge (p % m + r % m) m with hltm | hgem
            · rw [Nat.mod_eq_of_lt hltm] at h0; omega
            · rw [show p % m + r % m = m + (p % m + r % m - m) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)] at h0
              exact hpm (by omega)
        exact Or.inl (cutTerm_eq_zero_of_same_end hr_pos (hlen ▸ hp_le)
          ((cutLeft_replicate_ofNeg_eq_zero (d := d) hm (by omega) hp1).trans
            (cutRight_replicate_ofNeg_eq_zero (d := d) hm hp_le hpr_nz).symm))

private lemma cut_replicate_ofNeg_eq_of_dvd {m d q : ℕ} (hm : 2 ≤ m)
    (hodd_m : Odd m) (hodd_q : Odd q) (hqd : q < d) :
    let x := SignedIndex.ofNeg (by omega : 1 ≤ m)
    motivicDeriv (q * m) (motivicEulerSum 0 (List.replicate d x)) =
      motivicProjLie (q * m) (motivicEulerSum 0 (List.replicate q x)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (List.replicate (d - q) x) := by
  intro x
  set r := q * m
  set w := eulerWord 0 (List.replicate d x)
  have hlen : w.length = m * d := eulerWord_replicate_ofNeg_length (by omega)
  have hodd_r : Odd r := hodd_q.mul hodd_m
  have hr_pos : 1 ≤ r := hodd_r.pos
  have hr_lt : r < m * d := by
    rw [mul_comm m d]; exact Nat.mul_lt_mul_of_pos_right hqd (by omega)
  have hr_mod0 : r % m = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left m q)
  rw [motivicEulerSum_eq_iterInt, motivicDeriv_iterInt_eq_sum hodd_r, hlen]
  let τ : ℕ → ℕ := fun p ↦ if p % m = 1 then p + (m - 1) else p - (m - 1)
  have hsurv : ∑ p ∈ Finset.range (m * d + 1 - r), cutTerm r .zero w .pos p =
      ∑ p ∈ ({0} : Finset ℕ), cutTerm r .zero w .pos p := by
    refine sum_range_eq_sum_survivors (m * d + 1 - r) (cutTerm r .zero w .pos) {0}
      (fun p hp ↦ by rw [Finset.mem_singleton] at hp; subst hp; omega) τ ?_
    intro p hp hp0
    have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (by simpa using hp0)
    have hp_le : p + r ≤ m * d := by have := Finset.mem_range.mp hp; omega
    by_cases hp1 : p % m = 1
    · set p' := p + (m - 1)
      have hp_div : p = m * (p / m) + 1 := by
        have := Nat.div_add_mod p m; rw [hp1] at this; exact this.symm
      have hp'_eq : p' = m * (p / m + 1) := by rw [mul_add, mul_one]; omega
      have hkq_lt : p / m + q < d :=
        Nat.lt_of_mul_lt_mul_left (by rw [mul_add, mul_comm m q]; omega : m * (p / m + q) < m * d)
      have hp'_add : p' + r = m * (p / m + q + 1) := by
        rw [hp'_eq]; ring
      have hp'_le : p' + r ≤ m * d := by rw [hp'_add]; exact Nat.mul_le_mul_left m hkq_lt
      have hp'_mod : p' % m = 0 := by rw [hp'_eq, Nat.mul_mod_right]
      have hp'_ne1 : p' % m ≠ 1 := by rw [hp'_mod]; omega
      have hτp : τ p = p' := by simp only [τ, hp1, ↓reduceIte]; rfl
      have hτp' : τ p' = p := by simp only [τ, hp'_ne1, ↓reduceIte]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by rw [hτp]; omega),
        by simp [hτp]; omega, by rw [hτp]; exact hτp', ?_⟩
      rw [hτp]
      simpa [hr_mod0] using
        cutTerm_replicate_ofNeg_pair_cancel hm hodd_r (by omega) hp1 (by omega) hp'_le
    · by_cases hp0m : p % m = 0
      · set p' := p - (m - 1)
        have hp_div : p = m * (p / m) := by
          have := Nat.div_add_mod p m; rw [hp0m] at this; exact this.symm
        have hpm_pos : 1 ≤ p / m := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hp_div; omega
        have hm_le : m ≤ m * (p / m) := Nat.le_mul_of_pos_right m hpm_pos
        have hp'_eq : p' = m * (p / m - 1) + 1 := by
          conv_lhs => dsimp only [p']; rw [hp_div]
          rw [Nat.mul_sub, mul_one]
          zify [hm_le, show 1 ≤ m by omega, show m - 1 ≤ m * (p / m) by omega]
          ring
        have hp'_mod : p' % m = 1 := by rw [hp'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
        have hτp : τ p = p' := ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim
        have hτp' : τ p' = p := by simp only [τ, hp'_mod, ↓reduceIte]; omega
        refine Or.inr ⟨Finset.mem_range.mpr (by rw [hτp]; omega),
          by simp [hτp]; omega, by rw [hτp]; exact hτp', ?_⟩
        rw [hτp, add_comm]
        simpa [hr_mod0] using
          cutTerm_replicate_ofNeg_pair_cancel hm hodd_r (by omega) hp'_mod (by omega) hp_le
      · have hpr_nz : (p + r) % m ≠ 0 := by
          rw [Nat.add_mod, hr_mod0, add_zero, Nat.mod_mod]
          exact hp0m
        exact Or.inl (cutTerm_eq_zero_of_same_end hr_pos (hlen ▸ hp_le)
          ((cutLeft_replicate_ofNeg_eq_zero (d := d) hm (by omega) hp1).trans
            (cutRight_replicate_ofNeg_eq_zero (d := d) hm hp_le hpr_nz).symm))
  rw [hsurv, Finset.sum_singleton, cutTerm_def]
  have hquot0 : cutQuot w r 0 = eulerWord 0 (List.replicate (d - q) x) := by
    rw [cutQuot_def, List.take_zero, List.nil_append, zero_add]
    exact cutQuot_replicate_ofNeg_eq_drop (by omega)
  have hright0 := cutRight_replicate_ofNeg_of_dvd (d := d) (r := r) (p := 0) hm
    (by rw [zero_add]; exact hr_lt.le) (by rw [zero_add]; exact hr_mod0)
  dsimp only at hright0
  rw [zero_add, show r / m = q from Nat.mul_div_cancel q (by omega)] at hright0
  have hsub0 : cutSub w r 0 = if Even (d - q) then
      eulerWord 0 (List.replicate q x)
    else
      LevelTwoLetter.negateWord (eulerWord 0 (List.replicate q x)) := by
    have hsub_get : ∀ (i : ℕ) (hi : i < q * m),
        (cutSub w r 0)[i]'(by
          rw [length_cutSub_of_add_le (by rw [hlen, zero_add]; exact hr_lt.le)]; exact hi) =
        w[i]'(by rw [hlen]; omega) := fun i hi ↦ by
      simp only [cutSub_def, List.getElem_take, List.getElem_drop, zero_add]
    split_ifs with hdq
    · apply List.ext_getElem
      · rw [length_cutSub_of_add_le (by rw [hlen, zero_add]; exact hr_lt.le),
          eulerWord_replicate_ofNeg_length]
        exact mul_comm q m
      · intro i hi1 hi2
        have hi_lt : i < m * q := by rwa [eulerWord_replicate_ofNeg_length] at hi2
        have hi_lt_md : i < m * d := by nlinarith
        rw [hsub_get i (by linarith),
          eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hi_lt_md,
          eulerWord_replicate_ofNeg_getElem (d := q) (by omega) hi_lt]
        by_cases hmod : i % m = 0
        · simp only [hmod, ↓reduceIte]
          have hiq : i / m < q := Nat.div_lt_of_lt_mul (by linarith)
          have hdiff : q - i / m + (d - q) = d - i / m := by omega
          have hiff : Even (d - i / m) ↔ Even (q - i / m) := by
            rw [← hdiff, Nat.even_add, iff_true_intro hdq, iff_true]
          rw [show decide (Even (d - i / m)) = decide (Even (q - i / m)) from
            decide_eq_decide.mpr hiff]
        · simp [hmod]
    · apply List.ext_getElem
      · rw [length_cutSub_of_add_le (by rw [hlen, zero_add]; exact hr_lt.le),
          LevelTwoLetter.length_negateWord, eulerWord_replicate_ofNeg_length]
        exact mul_comm q m
      · intro i hi1 hi2
        have hi_lt : i < m * q := by
          rwa [LevelTwoLetter.length_negateWord, eulerWord_replicate_ofNeg_length] at hi2
        have hi_lt_md : i < m * d := by nlinarith
        rw [hsub_get i (by linarith)]
        simp only [LevelTwoLetter.negateWord_def, List.getElem_map]
        rw [eulerWord_replicate_ofNeg_getElem (d := d) (by omega) hi_lt_md,
          eulerWord_replicate_ofNeg_getElem (d := q) (by omega) hi_lt]
        by_cases hmod : i % m = 0
        · simp only [hmod, ↓reduceIte, LevelTwoLetter.negate_ofSign]
          have hiq : i / m < q := Nat.div_lt_of_lt_mul (by linarith)
          have hdiff : q - i / m + (d - q) = d - i / m := by omega
          have hiff : Even (d - i / m) ↔ ¬ Even (q - i / m) := by
            rw [← hdiff, Nat.even_add]; simp [hdq]
          rw [show decide (Even (d - i / m)) = !decide (Even (q - i / m)) from by
            rw [← decide_not]; exact decide_eq_decide.mpr hiff]
        · simp [hmod]
  rw [hquot0, cutLeft_zero, hright0, hsub0]
  have hleft_eq : motivicIterInt .zero (if Even (d - q) then
        eulerWord 0 (List.replicate q x)
      else
        LevelTwoLetter.negateWord (eulerWord 0 (List.replicate q x)))
      (LevelTwoLetter.ofSign (decide (Even (d - q)))) =
      motivicEulerSum 0 (List.replicate q x) := by
    split_ifs with hdq
    · simp [hdq, motivicEulerSum_eq_iterInt]
    · simp only [hdq, decide_false, LevelTwoLetter.ofSign_false]
      rw [motivicIterInt_zero_neg, LevelTwoLetter.negateWord_negateWord, motivicEulerSum_eq_iterInt]
  rw [hleft_eq, ← motivicEulerSum_eq_iterInt]

private lemma weight_replicate_ofNeg {m d : ℕ} (hm : 1 ≤ m) :
    SignedIndex.weight (List.replicate d (SignedIndex.ofNeg hm)) = m * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, SignedIndex.weight_cons, ih, SignedIndex.ofNeg_abs]
    ring

/-- For all integers $m \ge 2$ and $d \ge 1$, the repeated single alternating motivic Euler sum
$\zeta^{\mathfrak{m}}(\{\overline{m}\}_d)$ is unramified of weight $md$. -/
theorem prop_singleES_unramified {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) :
    IsUnramified (m * d)
      (motivicEulerSum 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ m)))) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    set x := SignedIndex.ofNeg (by omega : 1 ≤ m)
    have hwt : motivicEulerSum 0 (List.replicate d x) ∈ motivicWeightPiece (m * d) := by
      have h := motivicEulerSum_mem_weightPiece 0 (List.replicate d x)
      rwa [zero_add, weight_replicate_ofNeg (by omega)] at h
    rw [isUnramified_iff_deriv hwt]
    refine ⟨?_, fun r hodd hr ↦ ?_⟩
    · refine lem_D1 fun hmem ↦ ?_
      rcases List.mem_replicate.mp hmem with ⟨_, heq⟩
      have habs := congrArg SignedIndex.abs heq
      dsimp only [x] at habs
      simp only [SignedIndex.ofNeg_abs, SignedIndex.neg_abs, PNat.val_ofNat] at habs
      omega
    · by_cases hdvd : m ∣ r
      · rcases hdvd with ⟨q, rfl⟩
        have hm_odd : Odd m := by
          by_contra hm_even
          rw [Nat.not_odd_iff_even] at hm_even
          exact (Nat.not_even_iff_odd.mpr hodd) (hm_even.mul_right q)
        have hq_odd : Odd q := by
          by_contra hq_even
          rw [Nat.not_odd_iff_even] at hq_even
          exact (Nat.not_even_iff_odd.mpr hodd) (hq_even.mul_left m)
        have hqd : q < d := by nlinarith
        have hq_pos : 1 ≤ q := hq_odd.pos
        have hdq_pos : 1 ≤ d - q := by omega
        have hderiv := cut_replicate_ofNeg_eq_of_dvd hm hm_odd hq_odd hqd
        have h_ih_q := ih q hqd hq_pos
        rw [mul_comm m q] at h_ih_q
        rw [mul_comm m q, show m * d - q * m = m * (d - q) by rw [mul_comm q m, Nat.mul_sub],
          hderiv]
        exact tmul_mem_unramifiedTensor_of_isUnramified h_ih_q (ih (d - q) (by omega) hdq_pos)
      · rw [cut_replicate_ofNeg_eq_zero_of_not_dvd hm hodd hr hdvd]
        exact Submodule.zero_mem _

/-- For all integers $s \ge 1$ and $d \ge 1$,
$\zeta^{\mathfrak{m}}(\{\overline{2s}\}_d) = c\,\zeta^{\mathfrak{m}}(2sd)$ for a rational
number $c \in \mathbb{Q}$ equal to `MultipleZeta.shenHeCoeff s d`. -/
theorem prop_singleES_even {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ c : ℚ, (c : ℂ) = shenHeCoeff s d ∧
      motivicEulerSum 0 (List.replicate d (SignedIndex.ofNeg (by omega : 1 ≤ 2 * s))) =
        c • motivicZeta (2 * s * d) := by
  set m := 2 * s
  set x := SignedIndex.ofNeg (by omega : 1 ≤ m)
  have hmd_ge2 : 2 ≤ m * d := le_trans (by omega : 2 ≤ m) (Nat.le_mul_of_pos_right m hd)
  have hwt : motivicEulerSum 0 (List.replicate d x) ∈ motivicWeightPiece (m * d) := by
    have h := motivicEulerSum_mem_weightPiece 0 (List.replicate d x)
    rwa [zero_add, weight_replicate_ofNeg (by omega)] at h
  have hd1 : motivicDeriv 1 (motivicEulerSum 0 (List.replicate d x)) = 0 := by
    refine lem_D1 fun hmem ↦ ?_
    rcases List.mem_replicate.mp hmem with ⟨_, heq⟩
    have habs := congrArg SignedIndex.abs heq
    dsimp only [x] at habs
    simp only [SignedIndex.ofNeg_abs, SignedIndex.neg_abs, PNat.val_ofNat] at habs
    omega
  have hdr : ∀ r, Odd r → r < m * d →
      motivicDeriv r (motivicEulerSum 0 (List.replicate d x)) = 0 := by
    intro r hodd hr
    refine cut_replicate_ofNeg_eq_zero_of_not_dvd (by omega) hodd hr fun hdvd ↦ ?_
    rcases hdvd with ⟨q, rfl⟩
    exact (Nat.not_even_iff_odd.mpr hodd) ((even_two.mul_right s).mul_right q)
  obtain ⟨c, hc_mot⟩ := exists_rat_smul_motivicZeta (by omega : 1 ≤ m * d) hwt hd1 hdr
  refine ⟨c, ?_, hc_mot⟩
  have hper := congrArg motivicPeriod hc_mot
  rw [motivicPeriod_eulerSum, map_smul, Rat.smul_def, motivicPeriod_zeta hmd_ge2] at hper
  have hadm : IsAdmissibleEuler (List.replicate d x) := by
    rw [isAdmissibleEuler_iff]
    cases d with
    | zero => omega
    | succ d' =>
      rw [List.getLast?_replicate]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ne_eq,
        Option.some.injEq]
      intro heq
      have hsgn := congrArg SignedIndex.sgn heq
      rw [SignedIndex.ofNeg_sgn, SignedIndex.pos_sgn] at hsgn
      norm_num at hsgn
  rw [ascEulerSumReg_zero_of_admissible hadm, ascEulerSum_def, List.reverse_replicate] at hper
  obtain ⟨q, hq_sh⟩ := exists_rat_eq_shenHeCoeff hs hd
  have hev_c := eulerSum_replicate_neg_even hs hd
  rw [← hq_sh] at hev_c
  have hre := congrArg Complex.re hev_c
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul,
    sub_zero, ← mzv_singleton_eq_riemannZeta_re hmd_ge2] at hre
  have hx_eq : x = SignedIndex.neg ⟨2 * s, by omega⟩ := SignedIndex.ofNeg_def _
  rw [hx_eq, hre] at hper
  have hmzv_ne : mzv [2 * s * d] ≠ 0 := (mzv_singleton_pos hmd_ge2).ne'
  have hcr : (c : ℝ) = (q : ℝ) := mul_right_cancel₀ hmzv_ne (by linarith)
  have hcq : c = q := by exact_mod_cast hcr
  rw [hcq, hq_sh]

end SingleEulerSum

end Papers.arxiv_2309_06925
