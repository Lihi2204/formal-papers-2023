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

public import Papers.arxiv_2309_06925.BarTwoOneWords

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 5 Right-Hand Side Derivations ($r \equiv 1, 5 \pmod 6$) (`arXiv:2309.06925v1`)

This module develops `word323` slice/quotient helpers and computes the exact Goncharov coaction
derivations $D_r$ for odd $r \equiv 1, 5 \pmod 6$ on the right-hand sides of `(1.5)`
(`equ:bar21bar2Motivic`) and `(1.6)` (`equ:bar21Motivic`) in Section 5 of Ce Xu and Jianqiang
Zhao, *On some unramified families of motivic Euler sums* (`arXiv:2309.06925v1`).

## Main declarations

- `Papers.arxiv_2309_06925.deriv_mod_one_sumAltMotivicThreeTwoThree`,
  `Papers.arxiv_2309_06925.deriv_mod_one_sumAltMotivicOneThreeTwoThree`,
  `Papers.arxiv_2309_06925.deriv_mod_one_rhs_bar21`: right-hand side derivations for
  $r \equiv 1 \pmod 6$.
- `Papers.arxiv_2309_06925.sum_alt_cutSumShift_mod_five_word323`,
  `Papers.arxiv_2309_06925.deriv_mod_five_sumAltMotivicThreeTwoThree`,
  `Papers.arxiv_2309_06925.deriv_mod_five_sumAltMotivicOneThreeTwoThree`,
  `Papers.arxiv_2309_06925.deriv_mod_five_rhs_bar21`: exact boundary-tensor right-hand side
  derivations for $r \equiv 5 \pmod 6$.

## Source correspondence

Corresponds to Subsubsections 5.2.2, 5.2.3, 5.3.2, and 5.3.3 of
`main.tex` (`arXiv:2309.06925v1`):
- Subsubsections 5.2.2 (`\label{sec:D_6n+5-bar21bar2}`) and 5.3.2 (`main.tex:2004–2006`):
  `deriv_mod_five_sumAltMotivicThreeTwoThree`, `deriv_mod_five_rhs_bar21`
- Subsubsections 5.2.3 (`main.tex:1895–1899`) and 5.3.3 (`\label{sec:D_6n+7-bar21}`):
  `deriv_mod_one_sumAltMotivicThreeTwoThree`, `deriv_mod_one_rhs_bar21`

## Formalization notes

In Subsubsections 5.2.2 (`main.tex:1837–1893`) and 5.3.2 (`main.tex:2004–2006`), the right-hand
side $D_{6n+5}$ derivations evaluate to explicit boundary pure tensors
(`deriv_mod_five_sumAltMotivicThreeTwoThree`, `deriv_mod_five_rhs_bar21`) matching the left-hand
side $p = 0$ boundary cuts; see `BarTwoOne.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

/-! ### Word Slice and Quotient Helpers on `word323` -/

section Word323Slices

theorem word323_getElem_le_mid0 {a b i : ℕ} (hi : i ≤ 3 * a) :
    (word323 a b)[i]'(by rw [length_word323]; omega) =
      if i % 3 = 0 then .pos else .zero := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [word323_getElem_mid0]; simp
  · exact word323_getElem_lt hlt

private lemma cutSub_word323_pre {a b r p : ℕ} (hp : p + r ≤ 3 * a + 1) :
    cutSub (word323 a b) r p =
      List.ofFn fun j : Fin r ↦ if (p + j) % 3 = 0 then LevelTwoLetter.pos else .zero := by
  have hlen := length_cutSub_of_add_le (w := word323 a b) (r := r) (p := p)
    (by rw [length_word323]; omega)
  apply List.ext_getElem (by rw [hlen, List.length_ofFn])
  intro j hj1 _
  have hjr : j < r := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  exact word323_getElem_le_mid0 (by omega)

private lemma cutSub_word323_post {a b r p : ℕ} (hp1 : 3 * a + 2 ≤ p)
    (hp2 : p + r ≤ 3 * a + 2 + 3 * b) :
    cutSub (word323 a b) r p =
      List.ofFn fun j : Fin r ↦ if (p + j) % 3 = 2 then LevelTwoLetter.pos else .zero := by
  have hlen := length_cutSub_of_add_le (w := word323 a b) (r := r) (p := p)
    (by rw [length_word323]; exact hp2)
  apply List.ext_getElem (by rw [hlen, List.length_ofFn])
  intro j hj1 _
  have hjr : j < r := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  exact word323_getElem_gt (by omega) (by omega)

theorem cutSub_word323_pre_reverse {a b r p : ℕ} (hp : p + 1 + r ≤ 3 * a + 1)
    (hsum : (2 * p + r) % 3 = 0) :
    cutSub (word323 a b) r (p + 1) = (cutSub (word323 a b) r p).reverse := by
  rw [cutSub_word323_pre hp, cutSub_word323_pre (by omega)]
  apply List.ext_getElem (by simp)
  intro j hj1 _
  have hjr : j < r := by simpa using hj1
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  simp [show (p + 1 + j) % 3 = 0 ↔ (p + (r - 1 - j)) % 3 = 0 by omega]

theorem cutSub_word323_post_reverse {a b r p : ℕ} (hp1 : 3 * a + 2 ≤ p)
    (hp2 : p + 1 + r ≤ 3 * a + 2 + 3 * b) (hsum : (2 * p + r) % 3 = 1) :
    cutSub (word323 a b) r (p + 1) = (cutSub (word323 a b) r p).reverse := by
  rw [cutSub_word323_post (by omega) hp2, cutSub_word323_post hp1 (by omega)]
  apply List.ext_getElem (by simp)
  intro j hj1 _
  have hjr : j < r := by simpa using hj1
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  simp [show (p + 1 + j) % 3 = 2 ↔ (p + (r - 1 - j)) % 3 = 2 by omega]

private lemma getElem_cutSub_reverse {w : List LevelTwoLetter} {r p j : ℕ}
    (hp : p + r ≤ w.length) (hj : j < (cutSub w r p).reverse.length) :
    (cutSub w r p).reverse[j]'hj = w[p + (r - 1 - j)]'(by
      have hlen := length_cutSub_of_add_le hp
      rw [List.length_reverse, hlen] at hj; omega) := by
  have hlen : (cutSub w r p).length = r := length_cutSub_of_add_le hp
  have hjr : j < r := by rwa [List.length_reverse, hlen] at hj
  rw [List.getElem_reverse]
  trans (cutSub w r p)[r - 1 - j]'(by rw [hlen]; omega)
  · congr 1; omega
  · simp only [cutSub_def, List.getElem_take, List.getElem_drop]

private lemma word323_rev_slice_eq {a b q x : ℕ} (hx : x ≤ q) (hqa : q - x ≤ a) (hxb : x + 1 ≤ b) :
    (cutSub (word323 a b) (3 * q + 2) (3 * (a - (q - x)) + 1)).reverse = word323 x (q - x) := by
  set p := 3 * (a - (q - x)) + 1
  set r := 3 * q + 2
  have hp : p + r ≤ (word323 a b).length := by rw [length_word323]; omega
  have hlen : (cutSub (word323 a b) r p).length = r := length_cutSub_of_add_le hp
  apply List.ext_getElem (by rw [List.length_reverse, hlen, length_word323]; omega)
  intro j hj1 _
  have hjr : j < r := by rwa [List.length_reverse, hlen] at hj1
  rw [getElem_cutSub_reverse hp hj1]
  rcases lt_or_ge j (3 * x) with hj1' | hj1'
  · rw [word323_getElem_lt hj1', word323_getElem_gt (by omega) (by omega)]
    simp [show (p + (r - 1 - j)) % 3 = 2 ↔ j % 3 = 0 by omega]
  · rcases eq_or_lt_of_le hj1' with rfl | hj2'
    · rw [word323_getElem_mid0, word323_getElem_gt (by omega) (by omega)]
      simp [show (p + (r - 1 - 3 * x)) % 3 = 2 by omega]
    · rcases eq_or_lt_of_le (by omega : 3 * x + 1 ≤ j) with rfl | hj3'
      · rw [word323_getElem_mid1, show (word323 a b)[p + (r - 1 - (3 * x + 1))]'(by
            rw [length_word323]; omega) = (word323 a b)[3 * a + 1]'(by rw [length_word323]; omega)
          by congr 1; omega, word323_getElem_mid1]
      · rw [word323_getElem_le_mid0 (by omega), word323_getElem_gt (by omega) (by omega)]
        simp [show (p + (r - 1 - j)) % 3 = 0 ↔ j % 3 = 2 by omega]

private lemma word323_cutSub_mod_five_even {a b q x : ℕ} (hx : x ≤ q) (hxa : x ≤ a)
    (hxb : q - x ≤ b) :
    cutSub (word323 a b) (3 * q + 2) (3 * (a - x)) = word323 x (q - x) := by
  set p := 3 * (a - x); set r := 3 * q + 2
  have hlen := length_cutSub_of_add_le (w := word323 a b) (r := r) (p := p)
    (by rw [length_word323]; omega)
  apply List.ext_getElem (by rw [hlen, length_word323]; omega)
  intro j hj1 _
  have hjr : j < r := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop]
  rcases lt_or_ge j (3 * x) with hj1' | hj1'
  · rw [word323_getElem_lt (by omega), word323_getElem_lt hj1']
    simp [show (p + j) % 3 = 0 ↔ j % 3 = 0 by omega]
  · rcases eq_or_lt_of_le hj1' with rfl | hj2'
    · rw [word323_getElem_mid0, show (word323 a b)[p + 3 * x]'(by rw [length_word323]; omega) =
          (word323 a b)[3 * a]'(by rw [length_word323]; omega) by congr 1; omega,
        word323_getElem_mid0]
    · rcases eq_or_lt_of_le (by omega : 3 * x + 1 ≤ j) with rfl | hj3'
      · rw [word323_getElem_mid1, show (word323 a b)[p + (3 * x + 1)]'(by
            rw [length_word323]; omega) =
          (word323 a b)[3 * a + 1]'(by rw [length_word323]; omega) by congr 1; omega,
          word323_getElem_mid1]
      · rw [word323_getElem_gt (by omega) (by omega), word323_getElem_gt (by omega) (by omega)]
        simp [show (p + j) % 3 = 2 ↔ j % 3 = 2 by omega]

private lemma word323_cutQuot_mod_five {a b q p : ℕ} (hp1 : p ≤ 3 * a + 1)
    (hp2 : 3 * a + 2 ≤ p + (3 * q + 2)) (hp3 : p + (3 * q + 2) ≤ 3 * a + 2 + 3 * b) :
    cutQuot (word323 a b) (3 * q + 2) p = word3 (a + b - q) := by
  set w := word323 a b
  have hlen : w.length = 3 * a + 2 + 3 * b := length_word323 a b
  have htlen : (w.take p).length = p := by simp [hlen]; omega
  have hqlen : (cutQuot w (3 * q + 2) p).length = (word3 (a + b - q)).length := by
    rw [cutQuot_def, List.length_append, htlen, List.length_drop, hlen, length_word3]; omega
  apply List.ext_getElem hqlen
  intro j hj1 _
  have hj : j < 3 * (a + b - q) := by rwa [hqlen, length_word3] at hj1
  rw [word3_getElem hj]; simp only [cutQuot_def]
  by_cases hjp : j < p
  · rw [List.getElem_append_left (by rw [htlen]; exact hjp), List.getElem_take]
    exact word323_getElem_le_mid0 (by omega)
  · rw [List.getElem_append_right (by rw [htlen]; exact Nat.le_of_not_lt hjp), List.getElem_drop,
      show w[p + (3 * q + 2) + (j - (w.take p).length)]'(by rw [hlen, htlen]; omega) =
        w[j + (3 * q + 2)]'(by rw [hlen]; omega) by congr 1; omega,
      word323_getElem_gt (by omega) (by omega)]
    simp [show (j + (3 * q + 2)) % 3 = 2 ↔ j % 3 = 0 by omega]

theorem word323_cutSub_mod_three_S0 {a b q : ℕ} (hqb : q ≤ b) :
    cutSub (word323 a b) (3 * q) (3 * (a + b - q) + 2) = word3 q := by
  set p := 3 * (a + b - q) + 2
  have hlen := length_cutSub_of_add_le (w := word323 a b) (r := 3 * q) (p := p)
    (by rw [length_word323]; omega)
  apply List.ext_getElem (by rw [hlen, length_word3])
  intro j hj1 _
  have hj : j < 3 * q := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop]
  rw [word323_getElem_gt (by omega) (by omega), word3_getElem hj]
  simp [show (p + j) % 3 = 2 ↔ j % 3 = 0 by omega]

theorem word323_cutQuot_mod_three_S0 {a b q : ℕ} (hqb : q ≤ b) :
    cutQuot (word323 a b) (3 * q) (3 * (a + b - q) + 2) = word323 a (b - q) := by
  set w := word323 a b
  have hlen : w.length = 3 * a + 2 + 3 * b := length_word323 a b
  rw [cutQuot_def, List.drop_of_length_le (by rw [hlen]; omega), List.append_nil]
  apply List.ext_getElem (by rw [List.length_take, hlen, length_word323]; omega)
  intro j hj1 _
  have hj : j < 3 * a + 2 + 3 * (b - q) := by rw [List.length_take, hlen] at hj1; omega
  rw [List.getElem_take]
  rcases lt_or_ge j (3 * a) with h1 | h1
  · rw [word323_getElem_lt h1, word323_getElem_lt h1]
  · rcases eq_or_lt_of_le h1 with rfl | h2
    · rw [word323_getElem_mid0, word323_getElem_mid0]
    · rcases eq_or_lt_of_le (by omega : 3 * a + 1 ≤ j) with rfl | h3
      · rw [word323_getElem_mid1, word323_getElem_mid1]
      · rw [word323_getElem_gt (by omega) (by omega), word323_getElem_gt (by omega) hj]

theorem word323_cutSub_mod_three_S1_rev {a b q i : ℕ} (hiq : i < q) (hia : i ≤ a)
    (hib : q - i ≤ b) :
    (cutSub (word323 a b) (3 * q) (3 * (a - i) + 1)).reverse =
      .zero :: word323 (q - 1 - i) i := by
  set p := 3 * (a - i) + 1
  have hp : p + 3 * q ≤ (word323 a b).length := by rw [length_word323]; omega
  have hlen : (cutSub (word323 a b) (3 * q) p).length = 3 * q := length_cutSub_of_add_le hp
  have hlen' : (cutSub (word323 a b) (3 * q) p).reverse.length =
      (LevelTwoLetter.zero :: word323 (q - 1 - i) i).length := by
    rw [List.length_reverse, hlen, List.length_cons, length_word323]; omega
  apply List.ext_getElem hlen'
  intro j hj1 _
  have hj : j < 3 * q := by rwa [List.length_reverse, hlen] at hj1
  rw [getElem_cutSub_reverse hp hj1]
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero]
    rw [word323_getElem_gt (by omega) (by omega)]
    simp [show (p + (3 * q - 1)) % 3 ≠ 2 by omega]
  | succ j' =>
    simp only [List.getElem_cons_succ]
    rcases lt_or_ge j' (3 * (q - 1 - i)) with h1 | h1
    · rw [word323_getElem_lt h1, word323_getElem_gt (by omega) (by omega)]
      simp [show (p + (3 * q - 1 - (j' + 1))) % 3 = 2 ↔ j' % 3 = 0 by omega]
    · rcases eq_or_lt_of_le h1 with rfl | h2
      · rw [word323_getElem_mid0, word323_getElem_gt (by omega) (by omega)]
        simp [show (p + (3 * q - 1 - (3 * (q - 1 - i) + 1))) % 3 = 2 by omega]
      · rcases eq_or_lt_of_le (by omega : 3 * (q - 1 - i) + 1 ≤ j') with rfl | h3
        · rw [word323_getElem_mid1, show (word323 a b)[p + (3 * q - 1 - (3 * (q - 1 - i) + 1 + 1))]'
              (by rw [length_word323]; omega) =
              (word323 a b)[3 * a + 1]'(by rw [length_word323]; omega) by congr 1; omega,
            word323_getElem_mid1]
        · rw [word323_getElem_le_mid0 (by omega), word323_getElem_gt (by omega) (by omega)]
          simp [show (p + (3 * q - 1 - (j' + 1))) % 3 = 0 ↔ j' % 3 = 2 by omega]

theorem word323_cutQuot_mod_three_S1 {a b q i : ℕ} (hiq : i < q) (hia : i ≤ a)
    (hib : q - i ≤ b) :
    cutQuot (word323 a b) (3 * q) (3 * (a - i) + 1) = word323 (a - i) (b - (q - i)) := by
  set w := word323 a b; set p := 3 * (a - i) + 1
  have hlen : w.length = 3 * a + 2 + 3 * b := length_word323 a b
  have htlen : (w.take p).length = p := by simp [hlen]; omega
  have hqlen : (cutQuot w (3 * q) p).length = (word323 (a - i) (b - (q - i))).length := by
    rw [cutQuot_def, List.length_append, htlen, List.length_drop, hlen, length_word323]
    dsimp only [p]; omega
  apply List.ext_getElem hqlen
  intro j hj1 _
  have hj : j < 3 * (a - i) + 2 + 3 * (b - (q - i)) := by rwa [hqlen, length_word323] at hj1
  simp only [cutQuot_def]
  rcases lt_or_ge j (3 * (a - i)) with h1 | h1
  · rw [List.getElem_append_left (by rw [htlen]; omega), List.getElem_take,
      word323_getElem_lt (by omega), word323_getElem_lt h1]
  · rcases eq_or_lt_of_le h1 with rfl | h2
    · rw [List.getElem_append_left (by rw [htlen]; omega), List.getElem_take,
        word323_getElem_le_mid0 (by omega), word323_getElem_mid0]; simp
    · rcases eq_or_lt_of_le (by omega : 3 * (a - i) + 1 ≤ j) with rfl | h3
      · rw [List.getElem_append_right htlen.le, List.getElem_drop, word323_getElem_mid1,
          show w[p + 3 * q + (3 * (a - i) + 1 - (w.take p).length)]'(by rw [hlen, htlen]; omega) =
            w[3 * (a - i) + 1 + 3 * q]'(by rw [hlen]; omega) by congr 1; omega,
          word323_getElem_gt (by omega) (by omega)]; simp
      · rw [List.getElem_append_right (by rw [htlen]; omega), List.getElem_drop,
          word323_getElem_gt (by omega) hj,
          show w[p + 3 * q + (j - (w.take p).length)]'(by rw [hlen, htlen]; omega) =
            w[j + 3 * q]'(by rw [hlen]; omega) by congr 1; omega,
          word323_getElem_gt (by omega) (by omega)]; simp

theorem word323_cutSub_mod_three_S2 {a b q i : ℕ} (hiq : i < q) (hia : i + 1 ≤ a)
    (hib : q - 1 - i ≤ b) :
    cutSub (word323 a b) (3 * q) (3 * (a - 1 - i) + 2) = .zero :: word323 i (q - 1 - i) := by
  set p := 3 * (a - 1 - i) + 2
  have hlen := length_cutSub_of_add_le (w := word323 a b) (r := 3 * q) (p := p)
    (by rw [length_word323]; omega)
  apply List.ext_getElem (by rw [hlen, List.length_cons, length_word323]; omega)
  intro j hj1 _
  have hj : j < 3 * q := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop]
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero, add_zero]
    rw [word323_getElem_lt (by omega)]; simp [show p % 3 ≠ 0 by omega]
  | succ j' =>
    simp only [List.getElem_cons_succ]
    rcases lt_or_ge j' (3 * i) with h1 | h1
    · rw [word323_getElem_lt (by omega), word323_getElem_lt h1]
      simp [show (p + (j' + 1)) % 3 = 0 ↔ j' % 3 = 0 by omega]
    · rcases eq_or_lt_of_le h1 with rfl | h2
      · rw [word323_getElem_mid0, show (word323 a b)[p + (3 * i + 1)]'(by
            rw [length_word323]; omega) =
          (word323 a b)[3 * a]'(by rw [length_word323]; omega) by congr 1; omega,
          word323_getElem_mid0]
      · rcases eq_or_lt_of_le (by omega : 3 * i + 1 ≤ j') with rfl | h3
        · rw [word323_getElem_mid1, show (word323 a b)[p + (3 * i + 1 + 1)]'(by
              rw [length_word323]; omega) =
            (word323 a b)[3 * a + 1]'(by rw [length_word323]; omega) by congr 1; omega,
            word323_getElem_mid1]
        · rw [word323_getElem_gt (by omega) (by omega), word323_getElem_gt (by omega) (by omega)]
          simp [show (p + (j' + 1)) % 3 = 2 ↔ j' % 3 = 2 by omega]

theorem word323_cutQuot_mod_three_S2 {a b q i : ℕ} (hiq : i < q) (hia : i + 1 ≤ a)
    (hib : q - 1 - i ≤ b) :
    cutQuot (word323 a b) (3 * q) (3 * (a - 1 - i) + 2) =
      word323 (a - 1 - i) (b - (q - 1 - i)) := by
  set w := word323 a b; set p := 3 * (a - 1 - i) + 2
  have hlen : w.length = 3 * a + 2 + 3 * b := length_word323 a b
  have htlen : (w.take p).length = p := by simp [hlen]; omega
  have hqlen : (cutQuot w (3 * q) p).length =
      (word323 (a - 1 - i) (b - (q - 1 - i))).length := by
    rw [cutQuot_def, List.length_append, htlen, List.length_drop, hlen, length_word323]
    dsimp only [p]; omega
  apply List.ext_getElem hqlen
  intro j hj1 _
  have hj : j < 3 * (a - 1 - i) + 2 + 3 * (b - (q - 1 - i)) := by
    rwa [hqlen, length_word323] at hj1
  simp only [cutQuot_def]
  rcases lt_or_ge j (3 * (a - 1 - i)) with h1 | h1
  · rw [List.getElem_append_left (by rw [htlen]; omega), List.getElem_take,
      word323_getElem_lt (by omega), word323_getElem_lt h1]
  · rcases eq_or_lt_of_le h1 with rfl | h2
    · rw [List.getElem_append_left (by rw [htlen]; omega), List.getElem_take,
        word323_getElem_lt (by omega), word323_getElem_mid0]; simp
    · rcases eq_or_lt_of_le (by omega : 3 * (a - 1 - i) + 1 ≤ j) with rfl | h3
      · rw [List.getElem_append_left (by rw [htlen]; omega), List.getElem_take,
          word323_getElem_lt (by omega), word323_getElem_mid1]; simp
      · rw [List.getElem_append_right (by rw [htlen]; omega), List.getElem_drop,
          word323_getElem_gt (by omega) hj,
          show w[p + 3 * q + (j - (w.take p).length)]'(by rw [hlen, htlen]; omega) =
            w[j + 3 * q]'(by rw [hlen]; omega) by congr 1; omega,
          word323_getElem_gt (by omega) (by omega)]; simp

end Word323Slices

/-! ### Case $r \equiv 1 \pmod 6$ on `word323` and Shifted Alternating Sums -/

section DerivModOne

private lemma cutTerm_shift_mod_one_pre_pair {c a b r p : ℕ} (hodd : Odd r) (hr3 : r % 3 = 1)
    (hp3 : p % 3 = 1) (hp_lt : p + 1 + r ≤ 3 * a) :
    cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + p) +
      cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + (p + 1)) = 0 := by
  have hlen : (word323 a b).length = 3 * a + 2 + 3 * b := length_word323 a b
  refine cutTerm_shift_add_eq_zero_of_reverse hodd (by rw [hlen]; omega) (by rw [hlen]; omega)
    ?_ ?_ ?_ (cutSub_word323_pre_reverse (by omega) (by omega))
  · refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
    rw [word323_getElem_lt (by omega), word323_getElem_lt (by omega)]
    simp [hp3, show (p + r) % 3 ≠ 0 by omega]
  · rw [cutLeft_word323_le (by omega), cutRight_word323_le (by omega)]
    simp [show (p + 1) % 3 ≠ 1 by omega, show (p + r) % 3 ≠ 0 by omega]
  · rw [cutRight_word323_le hp_lt, cutLeft_word323_le (by omega)]
    simp [show p ≠ 0 by omega, hp3, show (p + 1 + r) % 3 = 0 by omega]

private lemma cutTerm_shift_mod_one_post_pair {c a b r p : ℕ} (hodd : Odd r) (hr3 : r % 3 = 1)
    (hpost : 3 * a + 2 ≤ p) (hp3 : p % 3 = 0) (hp_lt : p + 1 + r ≤ 3 * a + 2 + 3 * b) :
    cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + p) +
      cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + (p + 1)) = 0 := by
  have hlen : (word323 a b).length = 3 * a + 2 + 3 * b := length_word323 a b
  refine cutTerm_shift_add_eq_zero_of_reverse hodd (by rw [hlen]; omega) (by rw [hlen]; exact hp_lt)
    ?_ ?_ ?_ (cutSub_word323_post_reverse hpost hp_lt (by omega))
  · refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; exact hp_lt) ?_
    rw [word323_getElem_gt hpost (by omega), word323_getElem_gt (by omega) (by omega)]
    simp [show p % 3 ≠ 2 by omega, show (p + r) % 3 ≠ 2 by omega]
  · rw [cutLeft_word323_gt (by omega) (by omega), cutRight_word323_gt (by omega) (by omega)]
    simp [show (p + 1) % 3 ≠ 0 by omega, show (p + r) % 3 ≠ 2 by omega]
  · rw [cutRight_word323_gt (by omega) hp_lt, cutLeft_word323_gt hpost (by omega)]
    simp [hp3, show (p + 1 + r) % 3 = 2 by omega]

theorem iterInt_word323 (c a b : ℕ) :
    motivicIterInt .zero (List.replicate c .zero ++ word323 a b) .pos =
      motivicMZV c (threeTwoThreeList (a + b) a) (pos_threeTwoThreeList (a + b) a) := by
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeTwoThree,
    show a + b - a = b by omega]

theorem iterInt_word3 (c m : ℕ) :
    motivicIterInt .zero (List.replicate c .zero ++ word3 m) .pos =
      motivicMZV c (List.replicate m 3) (pos_replicate_three m) := by
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three]

/-- For every odd $r \equiv 1 \pmod 3$ and every leading-zero shift $c \in \mathbb{N}$, the shifted
cut sum on `word323 a b` vanishes identically. -/
theorem cutSumShift_mod_one_word323 (c a b : ℕ) {r : ℕ} (hodd : Odd r) (hr3 : r % 3 = 1) :
    cutSumShift c r (word323 a b) = 0 := by
  have hlen : (word323 a b).length = 3 * a + 2 + 3 * b := length_word323 a b
  rw [cutSumShift_def, hlen]
  let f : ℕ → TensorProduct ℚ (motivicLiePiece r) MotivicEulerSum :=
    fun p ↦ cutTerm r .zero (List.replicate c .zero ++ word323 a b) .pos (c + p)
  let τ : ℕ → ℕ := fun p ↦
    if p + r ≤ 3 * a then (if p % 3 = 1 then p + 1 else p - 1)
    else (if p % 3 = 0 then p + 1 else p - 1)
  change ∑ p ∈ Finset.range (3 * a + 2 + 3 * b + 1 - r), f p = 0
  refine sum_range_eq_zero_of_pairing (3 * a + 2 + 3 * b + 1 - r) f τ ?_
  intro p hp
  have hp_le : p + r ≤ 3 * a + 2 + 3 * b := by have := Finset.mem_range.mp hp; omega
  by_cases hpre : p + r ≤ 3 * a
  · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
    · refine Or.inl (cutTerm_shift_eq_zero_of_same_end hodd.pos (by rw [hlen]; exact hp_le) ?_)
      rw [cutLeft_word323_le (by omega), cutRight_word323_le hpre]
      simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 0 by omega]
    · have hp_lt : p + 1 + r ≤ 3 * a := by omega
      have hτp : τ p = p + 1 := by simp [τ, hpre, hp3]
      refine Or.inr ⟨by rw [hτp]; exact Finset.mem_range.mpr (by omega),
        by rw [hτp]; simp [τ, hp_lt, show (p + 1) % 3 ≠ 1 by omega],
        by rw [hτp]; exact cutTerm_shift_mod_one_pre_pair hodd hr3 hp3 hp_lt⟩
    · have hτp : τ p = p - 1 := by simp [τ, hpre, hp3]
      refine Or.inr ⟨by rw [hτp]; exact Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · rw [hτp]; simp [τ, show p - 1 + r ≤ 3 * a by omega, show (p - 1) % 3 = 1 by omega]; omega
      · rw [hτp, add_comm]
        have h := cutTerm_shift_mod_one_pre_pair (c := c) (a := a) (b := b) hodd hr3
          (show (p - 1) % 3 = 1 by omega) (by omega)
        rwa [show p - 1 + 1 = p by omega] at h
  · by_cases hpost : 3 * a + 2 ≤ p
    · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
      · have hp_lt : p + 1 + r ≤ 3 * a + 2 + 3 * b := by omega
        have hτp : τ p = p + 1 := by simp [τ, hpre, hp3]
        refine Or.inr ⟨by rw [hτp]; exact Finset.mem_range.mpr (by omega),
          by rw [hτp]; simp [τ, show ¬ (p + 1 + r ≤ 3 * a) by omega,
            show (p + 1) % 3 ≠ 0 by omega],
          by rw [hτp]; exact cutTerm_shift_mod_one_post_pair hodd hr3 hpost hp3 hp_lt⟩
      · have hτp : τ p = p - 1 := by simp [τ, hpre, hp3]
        refine Or.inr ⟨by rw [hτp]; exact Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · rw [hτp]; simp [τ, show ¬ (p - 1 + r ≤ 3 * a) by omega, show (p - 1) % 3 = 0 by omega]
          omega
        · rw [hτp, add_comm]
          have h := cutTerm_shift_mod_one_post_pair (c := c) (a := a) (b := b) hodd hr3
            (by omega) (show (p - 1) % 3 = 0 by omega) (by omega)
          rwa [show p - 1 + 1 = p by omega] at h
      · refine Or.inl (cutTerm_shift_eq_zero_of_same_end hodd.pos (by rw [hlen]; exact hp_le) ?_)
        rw [cutLeft_word323_gt hpost (by omega), cutRight_word323_gt (by omega) hp_le]
        simp [hp3, show (p + r) % 3 ≠ 2 by omega]
    · refine Or.inl (cutTerm_shift_eq_zero_of_same_end hodd.pos (by rw [hlen]; exact hp_le) ?_)
      rcases eq_or_lt_of_le (by omega : p ≤ 3 * a + 1) with rfl | hplt
      · rw [cutLeft_word323_mid1, cutRight_word323_gt (by omega) hp_le]
        simp [show (3 * a + 1 + r) % 3 = 2 by omega]
      · rcases eq_or_lt_of_le (by omega : 3 * a + 1 ≤ p + r) with hEq | hgt
        · rw [cutLeft_word323_le (by omega), cutRight_word323_mid1 hEq.symm]
          simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega]
        · rw [cutLeft_word323_le (by omega), cutRight_word323_gt (by omega) hp_le]
          rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
          · simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 2 by omega]
          · simp [show p ≠ 0 by omega, hp3, show (p + r) % 3 = 2 by omega]
          · simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 2 by omega]

/-- Exact vanishing of $D_r$ ($r \equiv 1 \pmod 6$) on `sumAltMotivicThreeTwoThree k`. -/
theorem deriv_mod_one_sumAltMotivicThreeTwoThree (k : ℕ) {r : ℕ} (hodd : Odd r) (hr1 : r % 6 = 1) :
    motivicDeriv r (sumAltMotivicThreeTwoThree k) = 0 := by
  rw [sumAltMotivicThreeTwoThree_def, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_smul, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeTwoThree,
    List.replicate_zero, List.nil_append, motivicDeriv_iterInt_eq_cutSumShift_zero hodd,
    cutSumShift_mod_one_word323 0 a (k - a) hodd (by omega), smul_zero]

private lemma cutTerm_zero_cons_mod_one {a b q : ℕ} (hqm : q ≤ a + b) :
    cutTerm (3 * q + 1) .zero (.zero :: word323 a b) .pos 0 =
      if q ≤ a then
        motivicProjLie (3 * q + 1) (motivicMZV 1 (List.replicate q 3) (pos_replicate_three q))
          ⊗ₜ[ℚ] motivicMZV 0 (threeTwoThreeList (a + b - q) (a - q))
            (pos_threeTwoThreeList (a + b - q) (a - q))
      else 0 := by
  set w := word323 a b
  have hlen : (.zero :: w).length = 3 * a + 3 + 3 * b := by simp [w, length_word323]; omega
  have hright : cutRight .zero (.zero :: w) .pos (3 * q + 1) 0 =
      w[3 * q]'(by rw [length_word323]; omega) := by
    rw [cutRight_of_add_lt_length (by omega)]; simp only [zero_add, List.getElem_cons_succ]
  split_ifs with hqa
  · rw [cutTerm_def, cutLeft_zero, hright, word323_getElem_le_mid0 (by omega)]
    simp only [Nat.mul_mod_right, ↓reduceIte]
    have hsub : cutSub (.zero :: w) (3 * q + 1) 0 = List.replicate 1 .zero ++ word3 q := by
      have hslen := length_cutSub_of_add_le (w := .zero :: w) (r := 3 * q + 1) (p := 0) (by omega)
      have hlen' : (cutSub (.zero :: w) (3 * q + 1) 0).length =
          (List.replicate 1 LevelTwoLetter.zero ++ word3 q).length := by
        rw [hslen, List.length_append, List.length_replicate, length_word3]; omega
      apply List.ext_getElem hlen'
      intro j hj1 _
      have hj : j < 3 * q + 1 := hslen ▸ hj1
      simp only [cutSub_def, List.drop_zero, List.getElem_take, List.replicate_one,
        List.singleton_append]
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_succ]
        rw [word323_getElem_lt (by omega), word3_getElem (by omega)]
    have hquot : cutQuot (.zero :: w) (3 * q + 1) 0 =
        List.replicate 0 .zero ++ word323 (a - q) b := by
      rw [cutQuot_def, List.take_zero, List.nil_append, zero_add, List.drop_succ_cons,
        List.replicate_zero, List.nil_append]
      apply List.ext_getElem (by rw [List.length_drop, length_word323, length_word323]; omega)
      intro j hj1 _
      have hj : j < 3 * (a - q) + 2 + 3 * b := by
        rw [List.length_drop, length_word323] at hj1; omega
      rw [List.getElem_drop]
      rcases lt_or_ge j (3 * (a - q)) with h1 | h1
      · rw [word323_getElem_lt (by omega), word323_getElem_lt h1]; simp
      · rcases eq_or_lt_of_le h1 with rfl | h2
        · rw [word323_getElem_mid0, show w[3 * q + 3 * (a - q)]'(by rw [length_word323]; omega) =
              w[3 * a]'(by rw [length_word323]; omega) by congr 1; omega, word323_getElem_mid0]
        · rcases eq_or_lt_of_le (by omega : 3 * (a - q) + 1 ≤ j) with rfl | h3
          · rw [word323_getElem_mid1, show w[3 * q + (3 * (a - q) + 1)]'(by
                rw [length_word323]; omega) =
              w[3 * a + 1]'(by rw [length_word323]; omega) by congr 1; omega,
              word323_getElem_mid1]
          · rw [word323_getElem_gt (by omega) (by omega), word323_getElem_gt (by omega) hj]; simp
    rw [hsub, hquot, iterInt_word3, iterInt_word323, show a - q + b = a + b - q by omega]
  · refine cutTerm_eq_zero_of_same_end (by omega) (by omega) ?_
    rw [cutLeft_zero, hright, word323_getElem_gt (by omega) (by omega)]; simp

/-- Exact $D_{3q+1}$ ($q$ even, $q < k$) on `sumAltMotivicOneThreeTwoThree k`. -/
theorem deriv_mod_one_sumAltMotivicOneThreeTwoThree {k q : ℕ} (hq : Even q) (hqk : q < k) :
    motivicDeriv (3 * q + 1) (sumAltMotivicOneThreeTwoThree k) =
      motivicProjLie (3 * q + 1) (motivicMZV 1 (List.replicate q 3) (pos_replicate_three q))
        ⊗ₜ[ℚ] sumAltMotivicThreeTwoThree (k - 1 - q) := by
  have hodd : Odd (3 * q + 1) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t, by omega⟩
  rw [sumAltMotivicOneThreeTwoThree_def, map_sum]
  have hterm : ∀ a ∈ Finset.range k,
      motivicDeriv (3 * q + 1)
          (((-1 : ℚ) ^ a) •
            motivicMZV 1 (threeTwoThreeList (k - 1) a) (pos_threeTwoThreeList (k - 1) a)) =
        if q ≤ a then
          ((-1 : ℚ) ^ a) •
            (motivicProjLie (3 * q + 1) (motivicMZV 1 (List.replicate q 3) (pos_replicate_three q))
              ⊗ₜ[ℚ] motivicMZV 0 (threeTwoThreeList (k - 1 - q) (a - q))
                (pos_threeTwoThreeList (k - 1 - q) (a - q)))
        else 0 := by
    intro a ha; have hak : a ≤ k - 1 := by have := Finset.mem_range.mp ha; omega
    rw [map_smul, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeTwoThree,
      List.replicate_one, List.singleton_append,
      motivicDeriv_iterInt_zero_cons_eq_cutSumShift hodd (by rw [length_word323]; omega),
      cutSumShift_mod_one_word323 1 a (k - 1 - a) hodd (by omega), add_zero,
      cutTerm_zero_cons_mod_one (by omega), show a + (k - 1 - a) - q = k - 1 - q by omega]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, sumAltMotivicThreeTwoThree_def, tmul_sum]
  refine Finset.sum_bij (fun a _ ↦ a - q)
    (fun a ha ↦ Finset.mem_range.mpr (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have := (Finset.mem_filter.mp ha).2; omega))
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      have := (Finset.mem_filter.mp ha₁).2; have := (Finset.mem_filter.mp ha₂).2; omega)
    (fun t ht ↦ ⟨t + q, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by omega⟩, by omega⟩) ?_
  intro a ha
  have ha2 := (Finset.mem_filter.mp ha).2
  have hp : (-1 : ℚ) ^ a = (-1 : ℚ) ^ (a - q) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha2]
    rw [pow_add, hq.neg_pow, one_pow, mul_one]
  rw [tmul_smul]
  exact congrArg (· • _) hp

/-- Exact $D_{3q+1}$ derivation ($q$ even, $q < k$) on
$\zeta^{\mathfrak{m}}(3_k) - 2\sum_{\alpha+\beta=k-1}(-1)^\alpha
\zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$. -/
theorem deriv_mod_one_rhs_bar21 {k q : ℕ} (hq : Even q) (hqk : q < k) :
    motivicDeriv (3 * q + 1)
        (motivicMZV 0 (List.replicate k 3) (pos_replicate_three k) -
          (2 : ℚ) • sumAltMotivicOneThreeTwoThree k) =
      (-2 : ℚ) •
        (motivicProjLie (3 * q + 1) (motivicMZV 1 (List.replicate q 3) (pos_replicate_three q))
          ⊗ₜ[ℚ] sumAltMotivicThreeTwoThree (k - 1 - q)) := by
  have hodd : Odd (3 * q + 1) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t, by omega⟩
  have hr1 : (3 * q + 1) % 6 = 1 := by obtain ⟨t, rfl⟩ := hq; omega
  rw [map_sub, map_smul, deriv_mod_one_replicate_three hodd (by omega) hr1, zero_sub,
    deriv_mod_one_sumAltMotivicOneThreeTwoThree hq hqk, neg_smul]

end DerivModOne

/-! ### Case $r \equiv 5 \pmod 6$ on `word323` and Shifted Alternating Sums -/

section DerivModFive

private lemma cutSumShift_mod_five_word323 (c a b q : ℕ) (hq : Odd q) (hqab : q ≤ a + b) :
    let r := 3 * q + 2
    cutSumShift c r (word323 a b) =
      (∑ x ∈ (Finset.range (q + 1)).filter (fun x ↦ x ≤ a ∧ q - x ≤ b),
        motivicProjLie r (motivicMZV 0 (threeTwoThreeList q x) (pos_threeTwoThreeList q x))
          ⊗ₜ[ℚ] motivicMZV c (List.replicate (a + b - q) 3) (pos_replicate_three (a + b - q))) -
      (∑ x ∈ (Finset.range (q + 1)).filter (fun x ↦ q - x ≤ a ∧ x + 1 ≤ b),
        motivicProjLie r (motivicMZV 0 (threeTwoThreeList q x) (pos_threeTwoThreeList q x))
          ⊗ₜ[ℚ] motivicMZV c (List.replicate (a + b - q) 3) (pos_replicate_three (a + b - q))) := by
  intro r
  set w := word323 a b
  have hlen : w.length = 3 * a + 2 + 3 * b := length_word323 a b
  have hodd_r : Odd r := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t + 2, by omega⟩
  rw [cutSumShift_def, hlen]
  let F1 := (Finset.range (q + 1)).filter (fun x ↦ x ≤ a ∧ q - x ≤ b)
  let F2 := (Finset.range (q + 1)).filter (fun x ↦ q - x ≤ a ∧ x + 1 ≤ b)
  let S1 : Finset ℕ := F1.image (fun x ↦ 3 * (a - x))
  let S2 : Finset ℕ := F2.image (fun x ↦ 3 * (a - (q - x)) + 1)
  have hS : ∀ p ∈ S1 ∪ S2, p < 3 * a + 2 + 3 * b + 1 - r := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
      have hx1 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hx2 := (Finset.mem_filter.mp hx).2; omega
    · rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
      have hx1 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hx2 := (Finset.mem_filter.mp hx).2; omega
  have hsurv : ∑ p ∈ Finset.range (3 * a + 2 + 3 * b + 1 - r),
        cutTerm r .zero (List.replicate c .zero ++ w) .pos (c + p) =
      ∑ p ∈ S1 ∪ S2, cutTerm r .zero (List.replicate c .zero ++ w) .pos (c + p) := by
    refine sum_range_eq_sum_survivors _ _ (S1 ∪ S2) hS id fun p hp hpS ↦ Or.inl ?_
    have hp_le : p + r ≤ 3 * a + 2 + 3 * b := by have := Finset.mem_range.mp hp; omega
    refine cutTerm_shift_eq_zero_of_same_end hodd_r.pos (by rw [hlen]; exact hp_le) ?_
    by_cases hpre : p + r ≤ 3 * a
    · rw [cutLeft_word323_le (by omega), cutRight_word323_le hpre]
      rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
      · simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 0 by omega]
      · simp [show p ≠ 0 by omega, hp3, show (p + r) % 3 = 0 by omega]
      · simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 0 by omega]
    · by_cases hpost : 3 * a + 2 ≤ p
      · rw [cutLeft_word323_gt hpost (by omega), cutRight_word323_gt (by omega) hp_le]
        rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
        · simp [hp3, show (p + r) % 3 = 2 by omega]
        · simp [hp3, show (p + r) % 3 ≠ 2 by omega]
        · simp [hp3, show (p + r) % 3 ≠ 2 by omega]
      · rcases eq_or_lt_of_le (by omega : 3 * a + 1 ≤ p + r) with hEq | hgt
        · rw [cutLeft_word323_le (by omega), cutRight_word323_mid1 hEq.symm]
          simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega]
        · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
          · exfalso; apply hpS; refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
            refine ⟨a - p / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              by omega, by omega⟩, by omega⟩
          · exfalso; apply hpS; refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
            refine ⟨q - (a - p / 3), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              by omega, by omega⟩, by omega⟩
          · rw [cutLeft_word323_le (by omega), cutRight_word323_gt (by omega) hp_le]
            simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 2 by omega]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y, _, hEq⟩; omega
  have hL_eq : ∀ x ≤ q, motivicIterInt .zero (word323 x (q - x)) .pos =
      motivicMZV 0 (threeTwoThreeList q x) (pos_threeTwoThreeList q x) := fun x hx ↦ by
    simpa only [List.replicate_zero, List.nil_append, Nat.add_sub_of_le hx] using
      iterInt_word323 0 x (q - x)
  rw [hsurv, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.sum_image (fun x hx y hy h ↦ by
      have := (Finset.mem_filter.mp hx).2.1; have := (Finset.mem_filter.mp hy).2.1; omega)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    have ⟨hxa, hxb⟩ := (Finset.mem_filter.mp hx).2
    rw [cutTerm_def, cutLeft_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
      cutRight_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
      cutSub_replicate_zero_append_add, cutQuot_replicate_zero_append_add,
      cutLeft_word323_le (by omega), cutRight_word323_gt (by omega) (by omega),
      word323_cutSub_mod_five_even hx1 hxa hxb,
      word323_cutQuot_mod_five (by omega) (by omega) (by omega)]
    simp only [show ¬ (3 * (a - x) ≠ 0 ∧ (3 * (a - x)) % 3 = 1) by omega, ↓reduceIte,
      show (3 * (a - x) + r) % 3 = 2 by omega]
    rw [hL_eq x hx1, iterInt_word3]
  · rw [Finset.sum_image (fun x hx y hy h ↦ by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have := (Finset.mem_filter.mp hx).2.1; have := (Finset.mem_filter.mp hy).2.1; omega)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    have ⟨hxa, hxb⟩ := (Finset.mem_filter.mp hx).2
    rw [cutTerm_def, cutLeft_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
      cutRight_replicate_zero_append_add c w .pos (by rw [hlen]; omega),
      cutSub_replicate_zero_append_add, cutQuot_replicate_zero_append_add,
      cutRight_word323_gt (by omega) (by omega),
      word323_cutQuot_mod_five (by omega) (by omega) (by omega)]
    have hcl : cutLeft .zero w .pos (3 * (a - (q - x)) + 1) = .pos := by
      rcases eq_or_lt_of_le (by omega : 3 * (a - (q - x)) + 1 ≤ 3 * a + 1) with hEq | hlt
      · rw [hEq, cutLeft_word323_mid1]
      · rw [cutLeft_word323_le (by omega)]; simp [show (3 * (a - (q - x)) + 1) % 3 = 1 by omega]
    rw [hcl]
    simp only [show (3 * (a - (q - x)) + 1 + r) % 3 ≠ 2 by omega, ↓reduceIte]
    rw [motivicIterInt_pos_zero, length_cutSub_of_add_le (by rw [hlen]; omega), hodd_r.neg_one_pow,
      word323_rev_slice_eq hx1 hxa hxb, neg_one_smul, map_neg, neg_tmul, hL_eq x hx1, iterInt_word3]

private lemma alt_geom_sum_pair (M : ℕ) :
    (∑ t ∈ Finset.range (M + 1), (-1 : ℚ) ^ t) + (∑ t ∈ Finset.range M, (-1 : ℚ) ^ t) = 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ (n := M + 1), Finset.sum_range_succ (n := M), pow_succ]
    rw [Finset.sum_range_succ] at ih; linarith

/-- Unified alternating sum of shifted $D_{3q+2}$ cuts ($q$ odd, $q \le m$) for every $c \in
\mathbb{N}$. -/
theorem sum_alt_cutSumShift_mod_five_word323 (c : ℕ) {m q : ℕ} (hq : Odd q) (hqm : q ≤ m) :
    ∑ a ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ a) • cutSumShift c (3 * q + 2) (word323 a (m - a)) =
      sumAltLieThreeTwoThree q ⊗ₜ[ℚ]
        motivicMZV c (List.replicate (m - q) 3) (pos_replicate_three (m - q)) := by
  set r := 3 * q + 2
  set R := motivicMZV c (List.replicate (m - q) 3) (pos_replicate_three (m - q))
  let g : ℕ → TensorProduct ℚ (motivicLiePiece r) MotivicEulerSum := fun x ↦
    motivicProjLie r (motivicMZV 0 (threeTwoThreeList q x) (pos_threeTwoThreeList q x)) ⊗ₜ[ℚ] R
  have hrewrite : ∀ a ∈ Finset.range (m + 1),
      ((-1 : ℚ) ^ a) • cutSumShift c r (word323 a (m - a)) =
        (∑ x ∈ Finset.range (q + 1), if x ≤ a ∧ q - x ≤ m - a then ((-1 : ℚ) ^ a) • g x else 0) -
        (∑ x ∈ Finset.range (q + 1),
          if q - x ≤ a ∧ x + 1 ≤ m - a then ((-1 : ℚ) ^ a) • g x else 0) := by
    intro a ha; have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [cutSumShift_mod_five_word323 c a (m - a) q hq (by omega),
      show a + (m - a) - q = m - q by omega, smul_sub, Finset.smul_sum, Finset.smul_sum,
      Finset.sum_filter, Finset.sum_filter]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.range (m + 1)), ← Finset.sum_sub_distrib,
    sumAltLieThreeTwoThree_def, sum_tmul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxq : x ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [← smul_tmul', ← Finset.sum_filter, ← Finset.sum_filter]
  have hS1 : ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ x ≤ a ∧ q - x ≤ m - a),
        ((-1 : ℚ) ^ a) • g x =
      (∑ t ∈ Finset.range (m - q + 1), (-1 : ℚ) ^ t) • (((-1 : ℚ) ^ x) • g x) := by
    rw [Finset.sum_smul]
    refine Finset.sum_bij (fun a _ ↦ a - x)
      (fun a ha ↦ Finset.mem_range.mpr (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have := (Finset.mem_filter.mp ha).2; omega))
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have := (Finset.mem_filter.mp ha₁).2.1; have := (Finset.mem_filter.mp ha₂).2.1; omega)
      (fun t ht ↦ ⟨t + x, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by omega,
          by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
      (fun a ha ↦ by rw [smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.mem_filter.mp ha).2.1])
  have hS2 : ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ q - x ≤ a ∧ x + 1 ≤ m - a),
        ((-1 : ℚ) ^ a) • g x =
      -(∑ t ∈ Finset.range (m - q), (-1 : ℚ) ^ t) • (((-1 : ℚ) ^ x) • g x) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_smul]
    refine Finset.sum_bij (fun a _ ↦ a - (q - x))
      (fun a ha ↦ Finset.mem_range.mpr (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have := (Finset.mem_filter.mp ha).2; omega))
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have := (Finset.mem_filter.mp ha₁).2.1; have := (Finset.mem_filter.mp ha₂).2.1; omega)
      (fun t ht ↦ ⟨t + (q - x), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by omega,
          by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
      (fun a ha ↦ by
        have hqa := (Finset.mem_filter.mp ha).2.1
        have hpar : (-1 : ℚ) ^ (q - x) = -((-1 : ℚ) ^ x) := by
          have hmul : (-1 : ℚ) ^ (q - x) * (-1 : ℚ) ^ x = -1 := by
            rw [← pow_add, Nat.sub_add_cancel hxq, hq.neg_one_pow]
          have hsq : (-1 : ℚ) ^ x * (-1 : ℚ) ^ x = 1 := by
            rw [← pow_add, ← two_mul, (even_two_mul x).neg_pow, one_pow]
          calc (-1 : ℚ) ^ (q - x)
              = ((-1 : ℚ) ^ (q - x) * (-1 : ℚ) ^ x) * (-1 : ℚ) ^ x := by
                rw [mul_assoc, hsq, mul_one]
            _ = -((-1 : ℚ) ^ x) := by rw [hmul, neg_one_mul]
        rw [smul_smul]; congr 1
        rw [show (-1 : ℚ) ^ a = (-1 : ℚ) ^ (a - (q - x)) * (-1 : ℚ) ^ (q - x) by
          rw [← pow_add, Nat.sub_add_cancel hqa], hpar]; ring)
  rw [hS1, hS2, neg_smul, sub_neg_eq_add, ← add_smul, alt_geom_sum_pair (m - q), one_smul]

/-- Exact $D_{3q+2}$ ($q$ odd, $q \le k$) on `sumAltMotivicThreeTwoThree k`. -/
theorem deriv_mod_five_sumAltMotivicThreeTwoThree {k q : ℕ} (hq : Odd q) (hqk : q ≤ k) :
    motivicDeriv (3 * q + 2) (sumAltMotivicThreeTwoThree k) =
      sumAltLieThreeTwoThree q ⊗ₜ[ℚ]
        motivicMZV 0 (List.replicate (k - q) 3) (pos_replicate_three (k - q)) := by
  have hodd : Odd (3 * q + 2) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t + 2, by omega⟩
  rw [sumAltMotivicThreeTwoThree_def, map_sum, ← sum_alt_cutSumShift_mod_five_word323 0 hq hqk]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeTwoThree,
    List.replicate_zero, List.nil_append, motivicDeriv_iterInt_eq_cutSumShift_zero hodd]

private lemma cutTerm_zero_cons_mod_five {a b q : ℕ} (hqab : q ≤ a + b) :
    cutTerm (3 * q + 2) .zero (.zero :: word323 a b) .pos 0 = 0 := by
  set w := word323 a b
  have hlen : (.zero :: w).length = 3 * a + 3 + 3 * b := by simp [w, length_word323]; omega
  refine cutTerm_eq_zero_of_same_end (by omega) (by omega) ?_
  have hright : cutRight .zero (.zero :: w) .pos (3 * q + 2) 0 =
      w[3 * q + 1]'(by rw [length_word323]; omega) := by
    rw [cutRight_of_add_lt_length (by omega)]; simp only [zero_add, List.getElem_cons_succ]
  rw [cutLeft_zero, hright]
  rcases lt_or_ge q a with h1 | h1
  · rw [word323_getElem_lt (by omega)]; simp
  · rcases eq_or_lt_of_le h1 with rfl | h2
    · exact (word323_getElem_mid1 _ b).symm
    · rw [word323_getElem_gt (by omega) (by omega)]; simp

/-- Exact $D_{3q+2}$ ($q$ odd, $q < k$) on `sumAltMotivicOneThreeTwoThree k`. -/
theorem deriv_mod_five_sumAltMotivicOneThreeTwoThree {k q : ℕ} (hq : Odd q) (hqk : q < k) :
    motivicDeriv (3 * q + 2) (sumAltMotivicOneThreeTwoThree k) =
      sumAltLieThreeTwoThree q ⊗ₜ[ℚ]
        motivicMZV 1 (List.replicate (k - 1 - q) 3) (pos_replicate_three (k - 1 - q)) := by
  have hodd : Odd (3 * q + 2) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t + 2, by omega⟩
  rw [sumAltMotivicOneThreeTwoThree_def, map_sum,
    show k = (k - 1) + 1 by omega, ← sum_alt_cutSumShift_mod_five_word323 1 hq (by omega)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hak : a ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [map_smul, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeTwoThree,
    List.replicate_one, List.singleton_append,
    motivicDeriv_iterInt_zero_cons_eq_cutSumShift hodd (by rw [length_word323]; omega),
    cutTerm_zero_cons_mod_five (by omega), zero_add, show k - 1 + 1 - 1 = k - 1 by omega]

/-- Exact $D_{3q+2}$ derivation ($q$ odd, $q < k$) on
$\zeta^{\mathfrak{m}}(3_k) - 2\sum_{\alpha+\beta=k-1}(-1)^\alpha
\zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$. -/
theorem deriv_mod_five_rhs_bar21 {k q : ℕ} (hq : Odd q) (hqk : q < k) :
    motivicDeriv (3 * q + 2)
        (motivicMZV 0 (List.replicate k 3) (pos_replicate_three k) -
          (2 : ℚ) • sumAltMotivicOneThreeTwoThree k) =
      (-2 : ℚ) •
        (sumAltLieThreeTwoThree q ⊗ₜ[ℚ]
          motivicMZV 1 (List.replicate (k - 1 - q) 3) (pos_replicate_three (k - 1 - q))) := by
  have hodd : Odd (3 * q + 2) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t + 2, by omega⟩
  have hr5 : (3 * q + 2) % 6 = 5 := by obtain ⟨t, rfl⟩ := hq; omega
  rw [map_sub, map_smul, deriv_mod_five_replicate_three hodd (by omega) hr5, zero_sub,
    deriv_mod_five_sumAltMotivicOneThreeTwoThree hq hqk, neg_smul]

end DerivModFive

end Papers.arxiv_2309_06925
