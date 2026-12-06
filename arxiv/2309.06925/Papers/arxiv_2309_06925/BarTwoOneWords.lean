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

public import Papers.arxiv_2309_06925.BarTwoOneUnramified
public import Papers.arxiv_2309_06925.ThreeOneThreeWords
public import Papers.arxiv_2309_06925.ZhaoLift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 5 Words, Leading-Zero Cut Shift, and LHS Derivations (`arXiv:2309.06925v1`)

This module develops the word encodings, alternating motivic sums, leading-zero Goncharov cut
factorization, and period-6 left-hand side derivation formulas for Section 5 of Ce Xu and Jianqiang
Zhao, *On some unramified families of motivic Euler sums* (`arXiv:2309.06925v1`).

## Main declarations

- `Papers.arxiv_2309_06925.threeTwoThreeList`, `Papers.arxiv_2309_06925.word323`,
  `Papers.arxiv_2309_06925.cutSumShift`: $(3_\alpha, 2, 3_\beta)$ words and leading-zero cut
  factorization.
- `Papers.arxiv_2309_06925.sumAltMotivicThreeTwoThree`,
  `Papers.arxiv_2309_06925.sumAltMotivicOneThreeTwoThree`,
  `Papers.arxiv_2309_06925.sumAltLieThreeTwoThree`,
  `Papers.arxiv_2309_06925.sumAltLieOneThreeTwoThree`: alternating motivic and Lie-coalgebra sums
  on $(3_\alpha, 2, 3_\beta)$.
- `Papers.arxiv_2309_06925.deriv_mod_three_idxBar21Bar2`,
  `Papers.arxiv_2309_06925.deriv_mod_five_idxBar21Bar2`,
  `Papers.arxiv_2309_06925.deriv_mod_one_idxBar21Bar2`,
  `Papers.arxiv_2309_06925.deriv_mod_three_idxBar21`,
  `Papers.arxiv_2309_06925.deriv_mod_five_idxBar21`,
  `Papers.arxiv_2309_06925.deriv_mod_one_idxBar21`: exact $D_r$ formulas on
  $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k, \overline{2})$ and
  $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k)$.

## Source correspondence

Corresponds to Section 5 (`\label{equ:D_rbar21bar2}`, `\label{equ:D_rbar21k}`) of
`main.tex` (`arXiv:2309.06925v1`):
- Equations `(5.5)` (`\label{equ:D_rbar21bar2}`), `(5.7)` (`\label{equ:inductUsebar21bar2}`),
  `(5.11)` (`\label{equ:D_rbar21k}`), and `(5.13)` (`\label{equ:D_6n+3-bar21k}`):
  `deriv_mod_three_idxBar21Bar2`, `deriv_mod_five_idxBar21Bar2`, `deriv_mod_three_idxBar21`,
  `deriv_mod_five_idxBar21`, `deriv_mod_one_idxBar21`

## Formalization notes

In Subsubsections 5.2.2 (`main.tex:1837–1893`) and 5.3.2 (`main.tex:2004–2006`), the $p = 0$
boundary cuts of `deriv_mod_five_idxBar21Bar2` and `deriv_mod_five_idxBar21` have distinct
endpoints and evaluate to explicit boundary pure tensors rather than $0$; see `BarTwoOne.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

/-! ### Section 5 Compositions and Words -/

section BarTwoOneWords

/-- Composition $(3_a, 2, 3_{m - a})$ of weight $3m + 2$ for $a \le m$. -/
def threeTwoThreeList (m a : ℕ) : List ℕ :=
  List.replicate a 3 ++ [2] ++ List.replicate (m - a) 3

theorem threeTwoThreeList_def (m a : ℕ) :
    threeTwoThreeList m a = List.replicate a 3 ++ [2] ++ List.replicate (m - a) 3 := rfl

theorem pos_threeTwoThreeList (m a : ℕ) : ∀ c ∈ threeTwoThreeList m a, 1 ≤ c := by
  intro c hc
  simp only [threeTwoThreeList_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hc
  rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega

theorem weight_ofPosList_threeTwoThree {m a : ℕ} (ha : a ≤ m) :
    SignedIndex.weight (SignedIndex.ofPosList (threeTwoThreeList m a)
      (pos_threeTwoThreeList m a)) = 3 * m + 2 := by
  have h2 : ∀ c ∈ ([2] : List ℕ), 1 ≤ c := by decide
  have hpre : ∀ c ∈ List.replicate a 3 ++ [2], 1 ≤ c := fun c hc ↦
    pos_threeTwoThreeList m a c (List.mem_append_left _ hc)
  have hsplit : SignedIndex.ofPosList (threeTwoThreeList m a) (pos_threeTwoThreeList m a) =
      SignedIndex.ofPosList (List.replicate a 3) (pos_replicate_three a) ++
        SignedIndex.ofPosList [2] h2 ++
        SignedIndex.ofPosList (List.replicate (m - a) 3) (pos_replicate_three (m - a)) := by
    change SignedIndex.ofPosList (List.replicate a 3 ++ [2] ++ List.replicate (m - a) 3) _ = _
    rw [ofPosList_append _ _ hpre (pos_replicate_three _),
      ofPosList_append (List.replicate a 3) [2] (pos_replicate_three a) h2]
  rw [hsplit, SignedIndex.weight_append, SignedIndex.weight_append,
    weight_ofPosList_replicate_three, weight_ofPosList_replicate_three]
  have hw2 : SignedIndex.weight (SignedIndex.ofPosList [2] h2) = 2 := by
    simp only [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil, SignedIndex.weight_cons,
      SignedIndex.weight_nil, SignedIndex.ofPos_abs]
  rw [hw2]
  omega

private lemma two_le_abs_of_mem_ofPosList :
    ∀ (L : List ℕ), (∀ c ∈ L, 2 ≤ c) → ∀ (h1 : ∀ c ∈ L, 1 ≤ c)
      (x : SignedIndex), x ∈ SignedIndex.ofPosList L h1 → 2 ≤ (x.abs : ℕ)
  | [], _, _, _, hx => by simp [SignedIndex.ofPosList_nil] at hx
  | y :: ys, h2, h1, x, hx => by
    simp only [SignedIndex.ofPosList_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · simpa only [SignedIndex.ofPos_abs] using h2 y List.mem_cons_self
    · exact two_le_abs_of_mem_ofPosList ys (fun c hc ↦ h2 c (List.mem_cons_of_mem y hc))
        (fun c hc ↦ h1 c (List.mem_cons_of_mem y hc)) x hx'

theorem isAdmissible_threeTwoThreeList (m a : ℕ) :
    IsAdmissibleEuler (SignedIndex.ofPosList (threeTwoThreeList m a)
      (pos_threeTwoThreeList m a)) := by
  have hge2 : ∀ c ∈ threeTwoThreeList m a, 2 ≤ c := by
    intro c hc
    simp only [threeTwoThreeList_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hc
    rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
  rw [isAdmissibleEuler_iff]
  intro hlast
  have hmem : SignedIndex.pos 1 ∈
      SignedIndex.ofPosList (threeTwoThreeList m a) (pos_threeTwoThreeList m a) :=
    List.mem_of_getLast? hlast
  have h1 := two_le_abs_of_mem_ofPosList (threeTwoThreeList m a) hge2
    (pos_threeTwoThreeList m a) (.pos 1) hmem
  have habs : ((SignedIndex.pos 1).abs : ℕ) = 1 := rfl
  omega

/-- Level-two word $(1, 0, 0)_a \cdot (1, 0) \cdot (1, 0, 0)_b$ representing
$\zeta(3_a, 2, 3_b)$. -/
def word323 (a b : ℕ) : List LevelTwoLetter :=
  word3 a ++ [.pos, .zero] ++ word3 b

theorem word323_def (a b : ℕ) :
    word323 a b = word3 a ++ [.pos, .zero] ++ word3 b := rfl

theorem length_word323 (a b : ℕ) : (word323 a b).length = 3 * a + 2 + 3 * b := by
  simp [word323_def, length_word3]; ring

theorem eulerWord_threeTwoThree (c m a : ℕ) :
    eulerWord c (SignedIndex.ofPosList (threeTwoThreeList m a) (pos_threeTwoThreeList m a)) =
      List.replicate c .zero ++ word323 a (m - a) := by
  rw [eulerWord_eq_replicate_append]
  congr 1
  have h2 : ∀ x ∈ ([2] : List ℕ), 1 ≤ x := by decide
  have hpre : ∀ x ∈ List.replicate a 3 ++ [2], 1 ≤ x := fun x hx ↦
    pos_threeTwoThreeList m a x (List.mem_append_left _ hx)
  have hsplit : SignedIndex.ofPosList (threeTwoThreeList m a) (pos_threeTwoThreeList m a) =
      SignedIndex.ofPosList (List.replicate a 3) (pos_replicate_three a) ++
        SignedIndex.ofPosList [2] h2 ++
        SignedIndex.ofPosList (List.replicate (m - a) 3) (pos_replicate_three (m - a)) := by
    change SignedIndex.ofPosList (List.replicate a 3 ++ [2] ++ List.replicate (m - a) 3) _ = _
    rw [ofPosList_append _ _ hpre (pos_replicate_three _),
      ofPosList_append (List.replicate a 3) [2] (pos_replicate_three a) h2]
  rw [hsplit, eulerWord_append, eulerWord_append, eulerSignProd_ofPosList,
    eulerSignProd_ofPosList]
  simp only [↓reduceIte]
  have hw_a : eulerWord 0 (SignedIndex.ofPosList (List.replicate a 3)
      (pos_replicate_three a)) = word3 a := by
    simpa using eulerWord_replicate_three 0 a
  have hw_b : eulerWord 0 (SignedIndex.ofPosList (List.replicate (m - a) 3)
      (pos_replicate_three (m - a))) = word3 (m - a) := by
    simpa using eulerWord_replicate_three 0 (m - a)
  have hw2 : eulerWord 0 (SignedIndex.ofPosList [2] h2) = [.pos, .zero] := by
    rw [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil,
      ← zetaWord_eq_eulerWord (by omega), zetaWord_of_pos (by omega)]
    rfl
  rw [hw_a, hw2, hw_b, word323_def]

theorem word323_getElem_lt {a b i : ℕ} (hi : i < 3 * a) :
    (word323 a b)[i]'(by rw [length_word323]; omega) =
      if i % 3 = 0 then .pos else .zero := by
  have hlen : (word3 a ++ [LevelTwoLetter.pos, .zero]).length = 3 * a + 2 := by
    simp [length_word3]
  simp only [word323_def]
  rw [List.getElem_append_left (by rw [hlen]; omega),
    List.getElem_append_left (by rw [length_word3]; exact hi)]
  exact word3_getElem hi

theorem word323_getElem_mid0 (a b : ℕ) :
    (word323 a b)[3 * a]'(by rw [length_word323]; omega) = .pos := by
  have hlen : (word3 a ++ [LevelTwoLetter.pos, .zero]).length = 3 * a + 2 := by
    simp [length_word3]
  simp only [word323_def]
  rw [List.getElem_append_left (by rw [hlen]; omega),
    List.getElem_append_right (by rw [length_word3])]
  simp [length_word3]

theorem word323_getElem_mid1 (a b : ℕ) :
    (word323 a b)[3 * a + 1]'(by rw [length_word323]; omega) = .zero := by
  have hlen : (word3 a ++ [LevelTwoLetter.pos, .zero]).length = 3 * a + 2 := by
    simp [length_word3]
  simp only [word323_def]
  rw [List.getElem_append_left (by rw [hlen]; omega),
    List.getElem_append_right (by rw [length_word3]; omega)]
  simp [length_word3]

theorem word323_getElem_gt {a b i : ℕ} (hi1 : 3 * a + 2 ≤ i) (hi2 : i < 3 * a + 2 + 3 * b) :
    (word323 a b)[i]'(by rw [length_word323]; exact hi2) =
      if i % 3 = 2 then .pos else .zero := by
  have hlen : (word3 a ++ [LevelTwoLetter.pos, .zero]).length = 3 * a + 2 := by
    simp [length_word3]
  simp only [word323_def]
  rw [List.getElem_append_right (by rw [hlen]; exact hi1)]
  have hidx : (word3 b)[i - (word3 a ++ [LevelTwoLetter.pos, .zero]).length]'(by
      rw [hlen, length_word3]; omega) =
      (word3 b)[i - (3 * a + 2)]'(by rw [length_word3]; omega) := by
    congr 1; rw [hlen]
  rw [hidx, word3_getElem (by omega)]
  simp only [show ((i - (3 * a + 2)) % 3 = 0) ↔ (i % 3 = 2) by omega]

theorem cutLeft_word323_le {a b p : ℕ} (hp : p ≤ 3 * a) :
    cutLeft .zero (word323 a b) .pos p =
      if p ≠ 0 ∧ p % 3 = 1 then .pos else .zero := by
  rcases eq_or_ne p 0 with rfl | hpos
  · simp [cutLeft_zero]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hpos
    have hlt : p - 1 < (word323 a b).length := by rw [length_word323]; omega
    conv_lhs => rw [← Nat.sub_add_cancel hp1]
    rw [cutLeft_succ_of_lt hlt, word323_getElem_lt (by omega)]
    simp [hpos, show ((p - 1) % 3 = 0) ↔ (p % 3 = 1) by omega]

theorem cutLeft_word323_mid1 (a b : ℕ) :
    cutLeft .zero (word323 a b) .pos (3 * a + 1) = .pos := by
  have hlt : 3 * a < (word323 a b).length := by rw [length_word323]; omega
  rw [cutLeft_succ_of_lt hlt, word323_getElem_mid0]

theorem cutLeft_word323_gt {a b p : ℕ} (hp1 : 3 * a + 2 ≤ p) (hp2 : p ≤ 3 * a + 2 + 3 * b) :
    cutLeft .zero (word323 a b) .pos p = if p % 3 = 0 then .pos else .zero := by
  rcases eq_or_lt_of_le hp1 with rfl | hgt
  · have hlt : 3 * a + 1 < (word323 a b).length := by rw [length_word323]; omega
    rw [cutLeft_succ_of_lt hlt, word323_getElem_mid1]
    simp
  · have hlt : p - 1 < (word323 a b).length := by rw [length_word323]; omega
    conv_lhs => rw [show p = (p - 1) + 1 by omega]
    rw [cutLeft_succ_of_lt hlt, word323_getElem_gt (by omega) (by omega)]
    simp only [show ((p - 1) % 3 = 2) ↔ (p % 3 = 0) by omega]

theorem cutRight_word323_le {a b r p : ℕ} (hp : p + r ≤ 3 * a) :
    cutRight .zero (word323 a b) .pos r p =
      if (p + r) % 3 = 0 then .pos else .zero := by
  have hlt : p + r < (word323 a b).length := by rw [length_word323]; omega
  rw [cutRight_of_add_lt_length hlt]
  rcases eq_or_lt_of_le hp with hEq | hLt
  · have hget : (word323 a b)[p + r]'hlt =
        (word323 a b)[3 * a]'(by rw [length_word323]; omega) := by congr 1
    rw [hget, word323_getElem_mid0, show (p + r) % 3 = 0 by omega]
    simp
  · exact word323_getElem_lt hLt

theorem cutRight_word323_mid1 {a b r p : ℕ} (hp : p + r = 3 * a + 1) :
    cutRight .zero (word323 a b) .pos r p = .zero := by
  have hlt : p + r < (word323 a b).length := by rw [length_word323]; omega
  rw [cutRight_of_add_lt_length hlt]
  have hget : (word323 a b)[p + r]'hlt =
      (word323 a b)[3 * a + 1]'(by rw [length_word323]; omega) := by congr 1
  rw [hget, word323_getElem_mid1]

theorem cutRight_word323_gt {a b r p : ℕ} (hp1 : 3 * a + 2 ≤ p + r)
    (hp2 : p + r ≤ 3 * a + 2 + 3 * b) :
    cutRight .zero (word323 a b) .pos r p =
      if (p + r) % 3 = 2 then .pos else .zero := by
  have hlen : (word323 a b).length = 3 * a + 2 + 3 * b := length_word323 a b
  rcases eq_or_lt_of_le hp2 with hEq | hLt
  · rw [cutRight_of_add_eq_length (hEq.trans hlen.symm), hEq,
      show (3 * a + 2 + 3 * b) % 3 = 2 by omega]
    simp
  · rw [cutRight_of_add_lt_length (hlen ▸ hLt), word323_getElem_gt hp1 hLt]

end BarTwoOneWords

/-! ### Leading-Zero Cut Shift Factorization -/

section LeadingZeroShift

theorem cutLeft_replicate_zero_append_add (c : ℕ) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) {p : ℕ} (hp : p ≤ w.length) :
    cutLeft .zero (List.replicate c .zero ++ w) a₁ (c + p) = cutLeft .zero w a₁ p := by
  rcases eq_or_ne p 0 with rfl | hpos
  · rw [add_zero, cutLeft_zero]
    cases c with
    | zero => exact cutLeft_zero _ _ _
    | succ c =>
      have hlt : c < (List.replicate (c + 1) LevelTwoLetter.zero ++ w).length := by simp; omega
      rw [cutLeft_succ_of_lt hlt, List.getElem_append_left (by simp), List.getElem_replicate]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hpos
    have hlt1 : c + p - 1 < (List.replicate c LevelTwoLetter.zero ++ w).length := by simp; omega
    have hlt2 : p - 1 < w.length := by omega
    conv_lhs => rw [show c + p = (c + p - 1) + 1 by omega, cutLeft_succ_of_lt hlt1]
    conv_rhs => rw [show p = (p - 1) + 1 by omega, cutLeft_succ_of_lt hlt2]
    rw [List.getElem_append_right (by simp; omega)]
    congr 1
    simp; omega

theorem cutSub_replicate_zero_append_add (c r p : ℕ) (w : List LevelTwoLetter) :
    cutSub (List.replicate c .zero ++ w) r (c + p) = cutSub w r p := by
  rw [cutSub_def, cutSub_def, List.drop_append, List.drop_of_length_le (by simp),
    List.nil_append, List.length_replicate, Nat.add_sub_cancel_left]

theorem cutRight_replicate_zero_append_add (c : ℕ) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) {r p : ℕ} (hp : p + r ≤ w.length) :
    cutRight .zero (List.replicate c .zero ++ w) a₁ r (c + p) = cutRight .zero w a₁ r p := by
  rcases eq_or_lt_of_le hp with hEq | hLt
  · rw [cutRight_of_add_eq_length (by simp; omega), cutRight_of_add_eq_length hEq]
  · rw [cutRight_of_add_lt_length (by simp; omega), cutRight_of_add_lt_length hLt,
      List.getElem_append_right (by simp; omega)]
    congr 1
    simp; omega

theorem cutQuot_replicate_zero_append_add (c r p : ℕ) (w : List LevelTwoLetter) :
    cutQuot (List.replicate c .zero ++ w) r (c + p) =
      List.replicate c .zero ++ cutQuot w r p := by
  rw [cutQuot_def, cutQuot_def, List.take_append, List.take_of_length_le (by simp),
    List.length_replicate, Nat.add_sub_cancel_left, List.drop_append,
    List.drop_of_length_le (by simp; omega), List.length_replicate,
    show c + p + r - c = p + r by omega, List.nil_append, List.append_assoc]

/-- Shifted Goncharov cut sum on `List.replicate c .zero ++ w` over cuts starting at positions
`c + p` (`p < w.length + 1 - r`). -/
noncomputable def cutSumShift (c r : ℕ) (w : List LevelTwoLetter) :
    TensorProduct ℚ (motivicLiePiece r) MotivicEulerSum :=
  ∑ p ∈ Finset.range (w.length + 1 - r),
    cutTerm r .zero (List.replicate c .zero ++ w) .pos (c + p)

theorem cutSumShift_def (c r : ℕ) (w : List LevelTwoLetter) :
    cutSumShift c r w =
      ∑ p ∈ Finset.range (w.length + 1 - r),
        cutTerm r .zero (List.replicate c .zero ++ w) .pos (c + p) := rfl

theorem motivicDeriv_iterInt_eq_cutSumShift_zero {r : ℕ} (hr : Odd r)
    (w : List LevelTwoLetter) :
    motivicDeriv r (motivicIterInt .zero w .pos) = cutSumShift 0 r w := by
  rw [motivicDeriv_iterInt_eq_sum hr, cutSumShift_def]
  simp only [List.replicate_zero, List.nil_append, zero_add]

theorem motivicDeriv_iterInt_zero_cons_eq_cutSumShift {r : ℕ} (hr : Odd r)
    {w : List LevelTwoLetter} (hrw : r ≤ w.length) :
    motivicDeriv r (motivicIterInt .zero (.zero :: w) .pos) =
      cutTerm r .zero (.zero :: w) .pos 0 + cutSumShift 1 r w := by
  rw [motivicDeriv_iterInt_eq_sum hr, cutSumShift_def, List.length_cons,
    show w.length + 1 + 1 - r = (w.length + 1 - r) + 1 by omega, Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [List.replicate_one, List.singleton_append, show 1 + p = p + 1 by omega]

theorem cutTerm_shift_eq_zero_of_same_end {c r : ℕ} (hr : 1 ≤ r) {w : List LevelTwoLetter}
    {p : ℕ} (hp : p + r ≤ w.length) (hend : cutLeft .zero w .pos p = cutRight .zero w .pos r p) :
    cutTerm r .zero (List.replicate c .zero ++ w) .pos (c + p) = 0 := by
  refine cutTerm_eq_zero_of_same_end hr (by simp; omega) ?_
  rw [cutLeft_replicate_zero_append_add c w .pos (by omega),
    cutRight_replicate_zero_append_add c w .pos hp, hend]

theorem cutTerm_shift_add_eq_zero_of_reverse {c r : ℕ} (hr : Odd r) {w : List LevelTwoLetter}
    {p q : ℕ} (hp : p + r ≤ w.length) (hq : q + r ≤ w.length)
    (hquot : cutQuot w r p = cutQuot w r q)
    (hl : cutLeft .zero w .pos q = cutRight .zero w .pos r p)
    (hr' : cutRight .zero w .pos r q = cutLeft .zero w .pos p)
    (hsub : cutSub w r q = (cutSub w r p).reverse) :
    cutTerm r .zero (List.replicate c .zero ++ w) .pos (c + p) +
      cutTerm r .zero (List.replicate c .zero ++ w) .pos (c + q) = 0 := by
  refine cutTerm_add_eq_zero_of_reverse hr (by simp; omega) ?_ ?_ ?_ ?_
  · rw [cutQuot_replicate_zero_append_add, cutQuot_replicate_zero_append_add, hquot]
  · rw [cutLeft_replicate_zero_append_add c w .pos (by omega),
      cutRight_replicate_zero_append_add c w .pos hp, hl]
  · rw [cutRight_replicate_zero_append_add c w .pos hq,
      cutLeft_replicate_zero_append_add c w .pos (by omega), hr']
  · rw [cutSub_replicate_zero_append_add, cutSub_replicate_zero_append_add, hsub]

end LeadingZeroShift

/-! ### Section 5 Alternating Sums, Weight, $D_1$, and Period Evaluations -/

section AlternatingSums

/-- Alternating motivic sum $\sum_{\alpha+\beta=\ell} (-1)^\alpha
\zeta^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$ of weight $3\ell + 2$. -/
noncomputable def sumAltMotivicThreeTwoThree (l : ℕ) : MotivicEulerSum :=
  ∑ a ∈ Finset.range (l + 1),
    ((-1 : ℚ) ^ a) • motivicMZV 0 (threeTwoThreeList l a) (pos_threeTwoThreeList l a)

/-- Shifted alternating motivic sum $\sum_{\alpha+\beta=k-1} (-1)^\alpha
\zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$ of weight $3k$ (vanishing at $k = 0$). -/
noncomputable def sumAltMotivicOneThreeTwoThree (k : ℕ) : MotivicEulerSum :=
  ∑ a ∈ Finset.range k,
    ((-1 : ℚ) ^ a) • motivicMZV 1 (threeTwoThreeList (k - 1) a) (pos_threeTwoThreeList (k - 1) a)

/-- Lie-projected alternating sum $\sum_{\alpha+\beta=q} (-1)^\alpha
\zeta^{\mathfrak{l}}(3_\alpha, 2, 3_\beta)$ in degree $3q + 2$. -/
noncomputable def sumAltLieThreeTwoThree (q : ℕ) : motivicLiePiece (3 * q + 2) :=
  ∑ a ∈ Finset.range (q + 1),
    ((-1 : ℚ) ^ a) •
      motivicProjLie (3 * q + 2) (motivicMZV 0 (threeTwoThreeList q a) (pos_threeTwoThreeList q a))

/-- Lie-projected shifted alternating sum $\sum_{\alpha+\beta=q-1} (-1)^\alpha
\zeta_1^{\mathfrak{l}}(3_\alpha, 2, 3_\beta)$ in degree $3q$. -/
noncomputable def sumAltLieOneThreeTwoThree (q : ℕ) : motivicLiePiece (3 * q) :=
  ∑ a ∈ Finset.range q,
    ((-1 : ℚ) ^ a) •
      motivicProjLie (3 * q)
        (motivicMZV 1 (threeTwoThreeList (q - 1) a) (pos_threeTwoThreeList (q - 1) a))

theorem sumAltMotivicThreeTwoThree_def (l : ℕ) :
    sumAltMotivicThreeTwoThree l =
      ∑ a ∈ Finset.range (l + 1),
        ((-1 : ℚ) ^ a) • motivicMZV 0 (threeTwoThreeList l a) (pos_threeTwoThreeList l a) := rfl

theorem sumAltMotivicOneThreeTwoThree_def (k : ℕ) :
    sumAltMotivicOneThreeTwoThree k =
      ∑ a ∈ Finset.range k,
        ((-1 : ℚ) ^ a) •
          motivicMZV 1 (threeTwoThreeList (k - 1) a) (pos_threeTwoThreeList (k - 1) a) := rfl

theorem sumAltLieThreeTwoThree_def (q : ℕ) :
    sumAltLieThreeTwoThree q =
      ∑ a ∈ Finset.range (q + 1),
        ((-1 : ℚ) ^ a) •
          motivicProjLie (3 * q + 2)
            (motivicMZV 0 (threeTwoThreeList q a) (pos_threeTwoThreeList q a)) := rfl

theorem sumAltLieOneThreeTwoThree_def (q : ℕ) :
    sumAltLieOneThreeTwoThree q =
      ∑ a ∈ Finset.range q,
        ((-1 : ℚ) ^ a) •
          motivicProjLie (3 * q)
            (motivicMZV 1 (threeTwoThreeList (q - 1) a) (pos_threeTwoThreeList (q - 1) a)) := rfl

theorem sumAltMotivicThreeTwoThree_zero :
    sumAltMotivicThreeTwoThree 0 = motivicZeta 2 := by
  rw [sumAltMotivicThreeTwoThree_def, Finset.sum_range_one, pow_zero, one_smul,
    motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeTwoThree,
    motivicZeta_eq_iterInt]
  have h1 : List.replicate 0 LevelTwoLetter.zero ++ word323 0 (0 - 0) = [.pos, .zero] := by
    simp [word323_def, word3_zero]
  have h2 : zetaWord 2 = [.pos, .zero] := by rw [zetaWord_of_pos (by omega)]; rfl
  rw [h1, h2]

theorem sumAltMotivicOneThreeTwoThree_zero :
    sumAltMotivicOneThreeTwoThree 0 = 0 := by
  simp [sumAltMotivicOneThreeTwoThree_def]

theorem motivicProjLie_sumAltMotivicThreeTwoThree (q : ℕ) :
    motivicProjLie (3 * q + 2) (sumAltMotivicThreeTwoThree q) = sumAltLieThreeTwoThree q := by
  rw [sumAltMotivicThreeTwoThree_def, sumAltLieThreeTwoThree_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul]

theorem motivicProjLie_sumAltMotivicOneThreeTwoThree (q : ℕ) :
    motivicProjLie (3 * q) (sumAltMotivicOneThreeTwoThree q) = sumAltLieOneThreeTwoThree q := by
  rw [sumAltMotivicOneThreeTwoThree_def, sumAltLieOneThreeTwoThree_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul]

theorem sumAltMotivicThreeTwoThree_mem_weightPiece (l : ℕ) :
    sumAltMotivicThreeTwoThree l ∈ motivicWeightPiece (3 * l + 2) := by
  refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
  rw [motivicMZV_eq_eulerSum]
  have ha' : a ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have h := motivicEulerSum_mem_weightPiece 0
    (SignedIndex.ofPosList (threeTwoThreeList l a) (pos_threeTwoThreeList l a))
  rwa [zero_add, weight_ofPosList_threeTwoThree ha'] at h

theorem sumAltMotivicOneThreeTwoThree_mem_weightPiece (k : ℕ) :
    sumAltMotivicOneThreeTwoThree k ∈ motivicWeightPiece (3 * k) := by
  cases k with
  | zero =>
    rw [sumAltMotivicOneThreeTwoThree_zero]
    exact Submodule.zero_mem _
  | succ m =>
    refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
    rw [motivicMZV_eq_eulerSum]
    have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h := motivicEulerSum_mem_weightPiece 1
      (SignedIndex.ofPosList (threeTwoThreeList m a) (pos_threeTwoThreeList m a))
    rwa [weight_ofPosList_threeTwoThree ha', show 1 + (3 * m + 2) = 3 * (m + 1) by omega] at h

theorem deriv_one_sumAltMotivicThreeTwoThree (l : ℕ) :
    motivicDeriv 1 (sumAltMotivicThreeTwoThree l) = 0 := by
  rw [sumAltMotivicThreeTwoThree_def, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_smul, motivicMZV_eq_eulerSum, lem_D1 (not_mem_neg_one_ofPosList _ _), smul_zero]

theorem deriv_one_sumAltMotivicOneThreeTwoThree (k : ℕ) :
    motivicDeriv 1 (sumAltMotivicOneThreeTwoThree k) = 0 := by
  rw [sumAltMotivicOneThreeTwoThree_def, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_smul, motivicMZV_eq_eulerSum, lem_D1 (not_mem_neg_one_ofPosList _ _), smul_zero]

theorem motivicPeriod_sumAltMotivicThreeTwoThree (l : ℕ) :
    motivicPeriod (sumAltMotivicThreeTwoThree l) =
      ∑ a ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ a * mzv (List.replicate a 3 ++ [2] ++ List.replicate (l - a) 3) := by
  rw [sumAltMotivicThreeTwoThree_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, Rat.smul_def, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, motivicMZV_eq_eulerSum,
    motivicPeriod_eulerSum, ascEulerSumReg_zero_of_admissible (isAdmissible_threeTwoThreeList l a)]
  have hall2 : ∀ c ∈ threeTwoThreeList l a, 2 ≤ c := by
    intro c hc
    simp only [threeTwoThreeList_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hc
    rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
  have hge2 : ∀ hne : threeTwoThreeList l a ≠ [], 2 ≤ (threeTwoThreeList l a).getLast hne :=
    fun hne ↦ hall2 _ (List.getLast_mem hne)
  rw [ascEulerSum_ofPosList (pos_threeTwoThreeList l a) hge2, threeTwoThreeList_def]

theorem motivicPeriod_sumAltMotivicOneThreeTwoThree (k : ℕ) :
    motivicPeriod (sumAltMotivicOneThreeTwoThree k) =
      ∑ a ∈ Finset.range k,
        (-1 : ℝ) ^ a *
          ascEulerSumReg 1
            (SignedIndex.ofPosList (threeTwoThreeList (k - 1) a)
              (pos_threeTwoThreeList (k - 1) a)) := by
  rw [sumAltMotivicOneThreeTwoThree_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, Rat.smul_def, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, motivicMZV_eq_eulerSum,
    motivicPeriod_eulerSum]

end AlternatingSums

/-! ### Exact Left-Hand Side Period-6 Derivations -/

section LeftHandSideDerivations

private lemma parity_mod_six (s₀ s₁ c d k : ℕ)
    (h0 : (s₀ + c) % 6 = d) (h1 : (s₁ + 3 + c) % 6 = d) :
    ((if Even k then s₀ else s₁) + (3 * k + c)) % 6 = d := by
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hk
    omega
  · simp only [hk, ↓reduceIte]
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk
    omega

private lemma isValidEnd6_bar21 (k : ℕ) :
    IsValidEnd6 ((if Even k then 1 else 4) + 3 * k) := by
  rw [isValidEnd6_iff]
  exact Or.inr (by simpa only [add_zero] using parity_mod_six 1 4 0 1 k (by decide) (by decide))

private lemma isValidEnd6_bar21Bar2 (k : ℕ) :
    IsValidEnd6 ((if Even k then 4 else 1) + (3 * k + 2)) := by
  rw [isValidEnd6_iff]
  exact Or.inl (parity_mod_six 4 1 2 0 k (by decide) (by decide))

private lemma isValidEnd6_oneBar2 (k : ℕ) :
    IsValidEnd6 ((if Even k then 0 else 3) + 3 * k) := by
  rw [isValidEnd6_iff]
  exact Or.inl (by simpa only [add_zero] using parity_mod_six 0 3 0 0 k (by decide) (by decide))

private lemma even_sub_of_odd {k q : ℕ} (hq : Odd q) (h : q ≤ k) :
    Even (k - q) ↔ ¬ Even k := by
  obtain ⟨t, rfl⟩ := hq
  rw [Nat.even_iff, Nat.even_iff]
  omega

private lemma even_sub_one_sub_of_odd {k q : ℕ} (hq : Odd q) (h : q < k) :
    Even (k - 1 - q) ↔ Even k := by
  obtain ⟨t, rfl⟩ := hq
  rw [Nat.even_iff, Nat.even_iff]
  omega

private lemma even_sub_one_sub_of_even {k q : ℕ} (hq : Even q) (h : q < k) :
    Even (k - 1 - q) ↔ ¬ Even k := by
  obtain ⟨t, rfl⟩ := hq
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- Exact $D_{3q}$ ($q$ odd, $q \le k$) on
$\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k, \overline{2})$. -/
theorem deriv_mod_three_idxBar21Bar2 {k q : ℕ} (hq : Odd q) (hqk : q ≤ k) :
    motivicDeriv (3 * q) (motivicEulerSum 0 (idxBar21Bar2 k)) =
      motivicProjLie (3 * q) (motivicEulerSum 0 (idxBar21 q)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxBar21Bar2 (k - q)) := by
  have hodd : Odd (3 * q) := (by decide : Odd 3).mul hq
  have hr3 : (3 * q) % 6 = 3 := by obtain ⟨t, rfl⟩ := hq; omega
  have hs₀ : IsValidStart6 (if Even k then 4 else 1) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxBar21Bar2, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_three (a := 0) hs₀ (isValidEnd6_bar21Bar2 k) hodd
    (by omega : 3 * q ≤ 3 * k + 2) hr3
  simp only [zero_add] at hsum
  rw [hsum]
  have hq_not_ev : ¬ Even q := Nat.not_even_iff_odd.mpr hq
  have hL : pWord6 0 (if (if Even k then 4 else 1) = 0 ∨ (if Even k then 4 else 1) = 3
      then 3 else 4) (3 * q) = eulerWord 0 (idxBar21 q) := by
    rw [eulerWord_idxBar21]
    by_cases hk : Even k <;> simp [hk, hq_not_ev]
  have hR : pWord6 0 (((if Even k then 4 else 1) + 3) % 6) (3 * k + 2 - 3 * q) =
      eulerWord 0 (idxBar21Bar2 (k - q)) := by
    rw [eulerWord_idxBar21Bar2, show 3 * k + 2 - 3 * q = 3 * (k - q) + 2 by omega]
    by_cases hk : Even k
    · have hodd' : ¬ Even (k - q) := by rw [even_sub_of_odd hq hqk]; exact not_not.mpr hk
      simp [hk, hodd']
    · have hev' : Even (k - q) := (even_sub_of_odd hq hqk).mpr hk
      simp [hk, hev']
  rw [hL, hR, ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt]

/-- Exact $D_{3q+2}$ ($q$ odd, $q < k$) on
$\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k, \overline{2})$. -/
theorem deriv_mod_five_idxBar21Bar2 {k q : ℕ} (hq : Odd q) (hqk : q < k) :
    motivicDeriv (3 * q + 2) (motivicEulerSum 0 (idxBar21Bar2 k)) =
      motivicProjLie (3 * q + 2) (motivicEulerSum 0 (idxBar21Bar2 q)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxOneBar2 (k - q)) := by
  have hodd : Odd (3 * q + 2) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t + 2, by omega⟩
  have hr5 : (3 * q + 2) % 6 = 5 := by obtain ⟨t, rfl⟩ := hq; omega
  have hs₀ : IsValidStart6 (if Even k then 4 else 1) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxBar21Bar2, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_five (a := 0) hs₀ (isValidEnd6_bar21Bar2 k) hodd
    (by omega : 3 * q + 2 ≤ 3 * k + 2) hr5
  simp only [zero_add] at hsum
  rw [hsum]
  have hq_not_ev : ¬ Even q := Nat.not_even_iff_odd.mpr hq
  have hL : pWord6 0 1 (3 * q + 2) = eulerWord 0 (idxBar21Bar2 q) := by
    rw [eulerWord_idxBar21Bar2]; simp [hq_not_ev]
  have hsub : 3 * k + 2 - (3 * q + 2) = 3 * (k - q) := by omega
  by_cases hk : Even k
  · have hodd' : ¬ Even (k - q) := by rw [even_sub_of_odd hq hqk.le]; exact not_not.mpr hk
    have hR : pWord6 0 3 (3 * k + 2 - (3 * q + 2)) = eulerWord 0 (idxOneBar2 (k - q)) := by
      rw [hsub, eulerWord_idxOneBar2]; simp [hodd']
    simp only [hk, ↓reduceIte, show (4 : ℕ) ≠ 1 by decide, hL, hR, ← motivicEulerSum_eq_iterInt]
  · have hev' : Even (k - q) := (even_sub_of_odd hq hqk.le).mpr hk
    have hR : pWord6 0 0 (3 * k + 2 - (3 * q + 2)) = eulerWord 0 (idxOneBar2 (k - q)) := by
      rw [hsub, eulerWord_idxOneBar2]; simp [hev']
    simp only [hk, ↓reduceIte, hL, hR, ← motivicEulerSum_eq_iterInt]

/-- Exact vanishing of $D_r$ ($r \equiv 1 \pmod 6$) on
$\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k, \overline{2})$. -/
theorem deriv_mod_one_idxBar21Bar2 {k r : ℕ} (hodd : Odd r) (hr : r ≤ 3 * k + 2)
    (hr1 : r % 6 = 1) :
    motivicDeriv r (motivicEulerSum 0 (idxBar21Bar2 k)) = 0 := by
  have hs₀ : IsValidStart6 (if Even k then 4 else 1) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxBar21Bar2, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_one (a := 0) hs₀ (isValidEnd6_bar21Bar2 k) hodd hr hr1
  simp only [zero_add] at hsum
  rw [hsum]
  have h0 : ((if Even k then 4 else 1) + (3 * k + 2)) % 6 = 0 :=
    parity_mod_six 4 1 2 0 k (by decide) (by decide)
  simp [h0]

/-- Exact $D_{3q}$ ($q$ odd, $q < k$) on $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k)$. -/
theorem deriv_mod_three_idxBar21 {k q : ℕ} (hq : Odd q) (hqk : q < k) :
    motivicDeriv (3 * q) (motivicEulerSum 0 (idxBar21 k)) =
      motivicProjLie (3 * q) (motivicEulerSum 0 (idxBar21 q)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxBar21 (k - q)) := by
  have hodd : Odd (3 * q) := (by decide : Odd 3).mul hq
  have hr3 : (3 * q) % 6 = 3 := by obtain ⟨t, rfl⟩ := hq; omega
  have hs₀ : IsValidStart6 (if Even k then 1 else 4) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxBar21, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_three (a := 0) hs₀ (isValidEnd6_bar21 k) hodd
    (by omega : 3 * q ≤ 3 * k) hr3
  simp only [zero_add] at hsum
  rw [hsum]
  have hq_not_ev : ¬ Even q := Nat.not_even_iff_odd.mpr hq
  have hL : pWord6 0 (if (if Even k then 1 else 4) = 0 ∨ (if Even k then 1 else 4) = 3
      then 3 else 4) (3 * q) = eulerWord 0 (idxBar21 q) := by
    rw [eulerWord_idxBar21]
    by_cases hk : Even k <;> simp [hk, hq_not_ev]
  have hR : pWord6 0 (((if Even k then 1 else 4) + 3) % 6) (3 * k - 3 * q) =
      eulerWord 0 (idxBar21 (k - q)) := by
    rw [eulerWord_idxBar21, show 3 * k - 3 * q = 3 * (k - q) by omega]
    by_cases hk : Even k
    · have hodd' : ¬ Even (k - q) := by rw [even_sub_of_odd hq hqk.le]; exact not_not.mpr hk
      simp [hk, hodd']
    · have hev' : Even (k - q) := (even_sub_of_odd hq hqk.le).mpr hk
      simp [hk, hev']
  rw [hL, hR, ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt]

/-- Exact $D_{3q+2}$ ($q$ odd, $q < k$) on $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k)$. -/
theorem deriv_mod_five_idxBar21 {k q : ℕ} (hq : Odd q) (hqk : q < k) :
    motivicDeriv (3 * q + 2) (motivicEulerSum 0 (idxBar21 k)) =
      motivicProjLie (3 * q + 2) (motivicEulerSum 0 (idxBar21Bar2 q)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxOneBar2One (k - 1 - q)) := by
  have hodd : Odd (3 * q + 2) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t + 2, by omega⟩
  have hr5 : (3 * q + 2) % 6 = 5 := by obtain ⟨t, rfl⟩ := hq; omega
  have hs₀ : IsValidStart6 (if Even k then 1 else 4) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxBar21, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_five (a := 0) hs₀ (isValidEnd6_bar21 k) hodd
    (by omega : 3 * q + 2 ≤ 3 * k) hr5
  simp only [zero_add] at hsum
  rw [hsum]
  have hq_not_ev : ¬ Even q := Nat.not_even_iff_odd.mpr hq
  have hL : pWord6 0 1 (3 * q + 2) = eulerWord 0 (idxBar21Bar2 q) := by
    rw [eulerWord_idxBar21Bar2]; simp [hq_not_ev]
  have hsub : 3 * k - (3 * q + 2) = 3 * (k - 1 - q) + 1 := by omega
  by_cases hk : Even k
  · have hev' : Even (k - 1 - q) := (even_sub_one_sub_of_odd hq hqk).mpr hk
    have hR : pWord6 0 0 (3 * k - (3 * q + 2)) = eulerWord 0 (idxOneBar2One (k - 1 - q)) := by
      rw [hsub, eulerWord_idxOneBar2One]; simp [hev']
    simp only [hk, ↓reduceIte, hL, hR, ← motivicEulerSum_eq_iterInt]
  · have hodd' : ¬ Even (k - 1 - q) := by rw [even_sub_one_sub_of_odd hq hqk]; exact hk
    have hR : pWord6 0 3 (3 * k - (3 * q + 2)) = eulerWord 0 (idxOneBar2One (k - 1 - q)) := by
      rw [hsub, eulerWord_idxOneBar2One]; simp [hodd']
    simp only [hk, ↓reduceIte, show (4 : ℕ) ≠ 1 by decide, hL, hR, ← motivicEulerSum_eq_iterInt]

/-- Exact $D_{3q+1}$ ($q$ even, $q < k$) on $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k)$. -/
theorem deriv_mod_one_idxBar21 {k q : ℕ} (hq : Even q) (hqk : q < k) :
    motivicDeriv (3 * q + 1) (motivicEulerSum 0 (idxBar21 k)) =
      motivicProjLie (3 * q + 1) (motivicEulerSum 0 (idxOneBar2One q)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxBar21Bar2 (k - 1 - q)) := by
  have hodd : Odd (3 * q + 1) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t, by omega⟩
  have hr1 : (3 * q + 1) % 6 = 1 := by obtain ⟨t, rfl⟩ := hq; omega
  have hs₀ : IsValidStart6 (if Even k then 1 else 4) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxBar21, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_one (a := 0) hs₀ (isValidEnd6_bar21 k) hodd
    (by omega : 3 * q + 1 ≤ 3 * k) hr1
  simp only [zero_add] at hsum
  rw [hsum]
  have h1 : ((if Even k then 1 else 4) + 3 * k) % 6 = 1 := by
    simpa only [add_zero] using parity_mod_six 1 4 0 1 k (by decide) (by decide)
  simp only [h1, ↓reduceIte]
  have hL : pWord6 0 0 (3 * q + 1) = eulerWord 0 (idxOneBar2One q) := by
    rw [eulerWord_idxOneBar2One]; simp [hq]
  have hsub : 3 * k - (3 * q + 1) = 3 * (k - 1 - q) + 2 := by omega
  have hR : pWord6 0 (if Even k then 1 else 4) (3 * k - (3 * q + 1)) =
      eulerWord 0 (idxBar21Bar2 (k - 1 - q)) := by
    rw [hsub, eulerWord_idxBar21Bar2]
    by_cases hk : Even k
    · have hodd' : ¬ Even (k - 1 - q) := by
        rw [even_sub_one_sub_of_even hq hqk]; exact not_not.mpr hk
      simp [hk, hodd']
    · have hev' : Even (k - 1 - q) := (even_sub_one_sub_of_even hq hqk).mpr hk
      simp [hk, hev']
  rw [hL, hR, ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt]

/-- Exact $D_{3q}$ ($q$ odd, $q < k$) on $\zeta^{\mathfrak{m}}(3_k)$, deduced from Zhao's identity
`zhao_one_neg_two_motivic` and `pWord6_cutSum_mod_three`. -/
theorem deriv_mod_three_replicate_three {k q : ℕ} (hq : Odd q) (hqk : q < k) :
    motivicDeriv (3 * q) (motivicMZV 0 (List.replicate k 3) (pos_replicate_three k)) =
      motivicProjLie (3 * q) (motivicMZV 0 (List.replicate q 3) (pos_replicate_three q)) ⊗ₜ[ℚ]
        motivicMZV 0 (List.replicate (k - q) 3) (pos_replicate_three (k - q)) := by
  have hodd : Odd (3 * q) := (by decide : Odd 3).mul hq
  have hr3 : (3 * q) % 6 = 3 := by obtain ⟨t, rfl⟩ := hq; omega
  have hs₀ : IsValidStart6 (if Even k then 0 else 3) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [← zhao_one_neg_two_motivic k, ← idxOneBar2_def, map_smul, motivicEulerSum_eq_iterInt,
    eulerWord_idxOneBar2, motivicDeriv_iterInt_eq_sum hodd, length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_three (a := 0) hs₀ (isValidEnd6_oneBar2 k) hodd
    (by omega : 3 * q ≤ 3 * k) hr3
  simp only [zero_add] at hsum
  rw [hsum]
  have hq_not_ev : ¬ Even q := Nat.not_even_iff_odd.mpr hq
  have hL : pWord6 0 (if (if Even k then 0 else 3) = 0 ∨ (if Even k then 0 else 3) = 3
      then 3 else 4) (3 * q) = eulerWord 0 (idxOneBar2 q) := by
    rw [eulerWord_idxOneBar2]
    by_cases hk : Even k <;> simp [hk, hq_not_ev]
  have hR : pWord6 0 (((if Even k then 0 else 3) + 3) % 6) (3 * k - 3 * q) =
      eulerWord 0 (idxOneBar2 (k - q)) := by
    rw [eulerWord_idxOneBar2, show 3 * k - 3 * q = 3 * (k - q) by omega]
    by_cases hk : Even k
    · have hodd' : ¬ Even (k - q) := by rw [even_sub_of_odd hq hqk.le]; exact not_not.mpr hk
      simp [hk, hodd']
    · have hev' : Even (k - q) := (even_sub_of_odd hq hqk.le).mpr hk
      simp [hk, hev']
  rw [hL, hR, ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt,
    ← zhao_one_neg_two_motivic q, ← zhao_one_neg_two_motivic (k - q),
    ← idxOneBar2_def, ← idxOneBar2_def, map_smul, smul_tmul_smul, ← pow_add,
    show 3 * q + 3 * (k - q) = 3 * k by omega]

/-- Exact vanishing of $D_r$ ($r \equiv 5 \pmod 6$) on $\zeta^{\mathfrak{m}}(3_k)$. -/
theorem deriv_mod_five_replicate_three {k r : ℕ} (hodd : Odd r) (hr : r ≤ 3 * k)
    (hr5 : r % 6 = 5) :
    motivicDeriv r (motivicMZV 0 (List.replicate k 3) (pos_replicate_three k)) = 0 := by
  have hs₀ : IsValidStart6 (if Even k then 0 else 3) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [← zhao_one_neg_two_motivic k, ← idxOneBar2_def, map_smul, motivicEulerSum_eq_iterInt,
    eulerWord_idxOneBar2, motivicDeriv_iterInt_eq_sum hodd, length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_five (a := 0) hs₀ (isValidEnd6_oneBar2 k) hodd hr hr5
  simp only [zero_add] at hsum
  rw [hsum]
  by_cases hk : Even k <;> simp [hk]

/-- Exact vanishing of $D_r$ ($r \equiv 1 \pmod 6$) on $\zeta^{\mathfrak{m}}(3_k)$. -/
theorem deriv_mod_one_replicate_three {k r : ℕ} (hodd : Odd r) (hr : r ≤ 3 * k)
    (hr1 : r % 6 = 1) :
    motivicDeriv r (motivicMZV 0 (List.replicate k 3) (pos_replicate_three k)) = 0 := by
  have hs₀ : IsValidStart6 (if Even k then 0 else 3) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [← zhao_one_neg_two_motivic k, ← idxOneBar2_def, map_smul, motivicEulerSum_eq_iterInt,
    eulerWord_idxOneBar2, motivicDeriv_iterInt_eq_sum hodd, length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_one (a := 0) hs₀ (isValidEnd6_oneBar2 k) hodd hr hr1
  simp only [zero_add] at hsum
  rw [hsum]
  have h0 : ((if Even k then 0 else 3) + 3 * k) % 6 = 0 := by
    simpa only [add_zero] using parity_mod_six 0 3 0 0 k (by decide) (by decide)
  simp [h0]

end LeftHandSideDerivations

end Papers.arxiv_2309_06925
