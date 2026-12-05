module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Miaokun Wang, "A lower bound
   for the beta function", arXiv:2305.02754, https://arxiv.org/abs/2305.02754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02754.PosNegPolynomial

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Positivity

/-!
# Auxiliary PN/NP Polynomials and Case 1 Bivariate Polynomial Estimates

Formalizes Examples 2.1–2.2 (`p₀..p₄`, `q₀..q₅`, root isolation, and sign-implication chain) and
the Case 1 bivariate polynomial `Q(x, y)` with its Alzer partial-fraction identity from Tiehong
Zhao and Miaokun Wang, *A lower bound for the beta function* (`arXiv:2305.02754v1`), Section 2 and
Section 3 (Case 1), strictly inside `namespace Papers.arxiv_2305_02754`.

## Main declarations

- `zhaoWangP0`–`zhaoWangP4`, `_def`, exact evaluations, and `zhaoWangP0_pos`–`zhaoWangP4_pos`:
  strict positivity of the five PN-type auxiliary polynomials `p₀..p₄` on their respective
  intervals (Example 2.1).
- `zhaoWangQ0`–`zhaoWangQ5`, `_def`, evaluations at `1 / 2`, `zhaoWangQ0_neg`,
  `zhaoWangQ0_neg_of_mem_Ioo`, `zhaoWangQRoot1`–`zhaoWangQRoot5`, `zhaoWangQRoot_strict_chain`, and
  `zhaoWangQ1_le_imp_Q2_neg`–`zhaoWangQ4_neg_imp_Q5_neg`: root isolation and sequential negativity
  implications for `q₀..q₅` on `(0, 1 / 2]` (Example 2.2).
- `zhaoWangBigQ`, `zhaoWangBigQ_def`, `zhaoWangBigQ_one_sub`, `zhaoWangBigQ_pos`,
  `case_one_alzer_rational_eq`: bivariate polynomial `Q(x, y) > 0` on
  `[1 / 5, 1 / 2] × [0, 1 - x]` and partial-fraction combination for Case 1.

## Source correspondence

- `main.tex`:
  - Section 2, Example 2.1 (`\label{example-1}`, `\label{exp1-1}`–`\label{exp1-5}`, lines 273–299):
    `zhaoWangP0`–`zhaoWangP4` and `zhaoWangP0_pos`–`zhaoWangP4_pos`.
  - Section 2, Example 2.2 (`\label{example-2}`, lines 301–309): `zhaoWangQ0`–`zhaoWangQ5`,
    `zhaoWangQRoot1`–`zhaoWangQRoot5`, `zhaoWangQRoot_strict_chain`, and
    `zhaoWangQ1_le_imp_Q2_neg`–`zhaoWangQ4_neg_imp_Q5_neg`.
  - Section 3, Case 1 (`lines 337–346`): `zhaoWangBigQ`, `zhaoWangBigQ_one_sub`,
    `zhaoWangBigQ_pos`, `case_one_alzer_rational_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02754

open Polynomial

private lemma sum_Icc_eq_sum_range_sub {m n : ℕ} (hmn : m ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (m + 1) n, f k =
      (∑ k ∈ Finset.range (n + 1), f k) - ∑ k ∈ Finset.range (m + 1), f k := by
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_range] at hk₁
    rw [Finset.mem_Icc] at hk₂
    omega
  have hunion : Finset.range (m + 1) ∪ Finset.Icc (m + 1) n = Finset.range (n + 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hsum := Finset.sum_union hdisj (f := f)
  rw [hunion] at hsum
  linarith

private lemma pos_on_Icc_of_natCoeffList {m n : ℕ} (L : List ℕ)
    (h0 : 0 < L.getD 0 0) (hmn : m + 1 ≤ n) (hlast : 0 < L.getD n 0) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, f x =
      2 * (∑ k ∈ Finset.range (m + 1), (L.getD k 0 : ℝ) * x ^ k) -
        ∑ k ∈ Finset.range (n + 1), (L.getD k 0 : ℝ) * x ^ k)
    {x₁ : ℝ} (hx₁ : 0 < x₁) (heval : 0 < f x₁) {x : ℝ} (hx : x ∈ Set.Icc 0 x₁) : 0 < f x := by
  let a : ℕ → ℝ := fun k ↦ (L.getD k 0 : ℝ)
  have heq : ∀ t : ℝ, f t = (posNegPoly m n a).eval t := fun t ↦ by
    rw [eval_posNegPoly, sum_Icc_eq_sum_range_sub (by omega : m ≤ n), hf t]; ring
  have ha : ∀ k, 0 ≤ a k := fun k ↦ Nat.cast_nonneg _
  have ha₀ : 0 < a 0 := Nat.cast_pos.mpr h0
  have hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ n ∧ a k₂ ≠ 0 :=
    ⟨n, hmn, le_rfl, Nat.cast_ne_zero.mpr hlast.ne'⟩
  rw [heq] at heval ⊢
  exact posNegPoly_pos_on_Icc_of_pos ha ha₀ hk₂ hx₁ heval x hx

/-- Degree-`4` Positive-Negative auxiliary polynomial
`p₀(x) = 1802 + 51043 x - 183763 x² - 789936 x³ - 613605 x⁴`. -/
def zhaoWangP0 (x : ℝ) : ℝ :=
  1802 + 51043 * x - 183763 * x ^ 2 - 789936 * x ^ 3 - 613605 * x ^ 4

lemma zhaoWangP0_def (x : ℝ) :
    zhaoWangP0 x = 1802 + 51043 * x - 183763 * x ^ 2 - 789936 * x ^ 3 - 613605 * x ^ 4 := rfl

/-- Degree-`11` Positive-Negative auxiliary polynomial `p₁(x)` used in the beta lower-bound
concavity estimate on `(1 / 10, 1 / 5)`. -/
def zhaoWangP1 (x : ℝ) : ℝ :=
  158486648 + 11733123789 * x + 31469130662 * x ^ 2 + 40356637167 * x ^ 3 +
    19492784598 * x ^ 4 - 25810079475 * x ^ 5 - 68587238430 * x ^ 6 -
    84246205050 * x ^ 7 - 76169872800 * x ^ 8 - 54370440000 * x ^ 9 -
    28066500000 * x ^ 10 - 9112500000 * x ^ 11

lemma zhaoWangP1_def (x : ℝ) :
    zhaoWangP1 x =
      158486648 + 11733123789 * x + 31469130662 * x ^ 2 + 40356637167 * x ^ 3 +
        19492784598 * x ^ 4 - 25810079475 * x ^ 5 - 68587238430 * x ^ 6 -
        84246205050 * x ^ 7 - 76169872800 * x ^ 8 - 54370440000 * x ^ 9 -
        28066500000 * x ^ 10 - 9112500000 * x ^ 11 := rfl

/-- Degree-`9` Positive-Negative auxiliary polynomial `p₂(x)` used on `[0, 1]`. -/
def zhaoWangP2 (x : ℝ) : ℝ :=
  9221 + 85665 * x + 368643 * x ^ 2 + 918717 * x ^ 3 + 1422360 * x ^ 4 +
    1354842 * x ^ 5 + 652860 * x ^ 6 - 76140 * x ^ 7 - 291600 * x ^ 8 - 145800 * x ^ 9

lemma zhaoWangP2_def (x : ℝ) :
    zhaoWangP2 x =
      9221 + 85665 * x + 368643 * x ^ 2 + 918717 * x ^ 3 + 1422360 * x ^ 4 +
        1354842 * x ^ 5 + 652860 * x ^ 6 - 76140 * x ^ 7 - 291600 * x ^ 8 - 145800 * x ^ 9 := rfl

/-- Degree-`8` Positive-Negative auxiliary polynomial `p₃(x)` used on `[0, 1]`. -/
def zhaoWangP3 (x : ℝ) : ℝ :=
  3699375712 + 26523455964 * x + 60608029362 * x ^ 2 + 68646948321 * x ^ 3 +
    32033337786 * x ^ 4 - 25862152266 * x ^ 5 - 50136084000 * x ^ 6 -
    35657677440 * x ^ 7 - 11393978400 * x ^ 8

lemma zhaoWangP3_def (x : ℝ) :
    zhaoWangP3 x =
      3699375712 + 26523455964 * x + 60608029362 * x ^ 2 + 68646948321 * x ^ 3 +
        32033337786 * x ^ 4 - 25862152266 * x ^ 5 - 50136084000 * x ^ 6 -
        35657677440 * x ^ 7 - 11393978400 * x ^ 8 := rfl

/-- Degree-`5` Positive-Negative auxiliary polynomial
`p₄(x) = 37 + 90 x - 93 x² - 636 x³ - 810 x⁴ - 540 x⁵`. -/
def zhaoWangP4 (x : ℝ) : ℝ :=
  37 + 90 * x - 93 * x ^ 2 - 636 * x ^ 3 - 810 * x ^ 4 - 540 * x ^ 5

lemma zhaoWangP4_def (x : ℝ) :
    zhaoWangP4 x = 37 + 90 * x - 93 * x ^ 2 - 636 * x ^ 3 - 810 * x ^ 4 - 540 * x ^ 5 := rfl

/-- Exact value `p₀(3 / 20) = 75107551 / 32000`. -/
theorem zhaoWangP0_eval_three_div_twenty : zhaoWangP0 (3 / 20) = 75107551 / 32000 := by
  rw [zhaoWangP0_def]; norm_num

/-- Exact value `p₁(1 / 5) = 64124455182553 / 15625`. -/
theorem zhaoWangP1_eval_one_div_five : zhaoWangP1 (1 / 5) = 64124455182553 / 15625 := by
  rw [zhaoWangP1_def]; norm_num

/-- Exact value `p₂(1) = 4298768`. -/
theorem zhaoWangP2_eval_one : zhaoWangP2 1 = 4298768 := by rw [zhaoWangP2_def]; norm_num

/-- Exact value `p₃(1) = 68461255039`. -/
theorem zhaoWangP3_eval_one : zhaoWangP3 1 = 68461255039 := by rw [zhaoWangP3_def]; norm_num

/-- Exact value `p₄(9 / 25) = 21101408 / 1953125`. -/
theorem zhaoWangP4_eval_nine_div_twentyFive : zhaoWangP4 (9 / 25) = 21101408 / 1953125 := by
  rw [zhaoWangP4_def]; norm_num

/-- Strict positivity of `p₀` on `[0, 3 / 20]`. -/
theorem zhaoWangP0_pos {x : ℝ} (hx : x ∈ Set.Icc 0 (3 / 20)) : 0 < zhaoWangP0 x :=
  pos_on_Icc_of_natCoeffList (m := 1) (n := 4)
    [1802, 51043, 183763, 789936, 613605] (by decide) (by decide) (by decide) zhaoWangP0
    (fun t ↦ by
      simp only [zhaoWangP0_def, Finset.sum_range_succ, Finset.sum_range_zero,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat]; ring)
    (by norm_num) (by rw [zhaoWangP0_eval_three_div_twenty]; norm_num) hx

/-- Strict positivity of `p₁` on `[0, 1 / 5]`. -/
theorem zhaoWangP1_pos {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / 5)) : 0 < zhaoWangP1 x :=
  pos_on_Icc_of_natCoeffList (m := 4) (n := 11)
    [158486648, 11733123789, 31469130662, 40356637167, 19492784598, 25810079475,
      68587238430, 84246205050, 76169872800, 54370440000, 28066500000, 9112500000]
    (by decide) (by decide) (by decide) zhaoWangP1
    (fun t ↦ by
      simp only [zhaoWangP1_def, Finset.sum_range_succ, Finset.sum_range_zero,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat]; ring)
    (by norm_num) (by rw [zhaoWangP1_eval_one_div_five]; norm_num) hx

/-- Strict positivity of `p₂` on `[0, 1]`. -/
theorem zhaoWangP2_pos {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < zhaoWangP2 x :=
  pos_on_Icc_of_natCoeffList (m := 6) (n := 9)
    [9221, 85665, 368643, 918717, 1422360, 1354842, 652860, 76140, 291600, 145800]
    (by decide) (by decide) (by decide) zhaoWangP2
    (fun t ↦ by
      simp only [zhaoWangP2_def, Finset.sum_range_succ, Finset.sum_range_zero,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat]; ring)
    (by norm_num) (by rw [zhaoWangP2_eval_one]; norm_num) hx

/-- Strict positivity of `p₃` on `[0, 1]`. -/
theorem zhaoWangP3_pos {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < zhaoWangP3 x :=
  pos_on_Icc_of_natCoeffList (m := 4) (n := 8)
    [3699375712, 26523455964, 60608029362, 68646948321, 32033337786,
      25862152266, 50136084000, 35657677440, 11393978400]
    (by decide) (by decide) (by decide) zhaoWangP3
    (fun t ↦ by
      simp only [zhaoWangP3_def, Finset.sum_range_succ, Finset.sum_range_zero,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat]; ring)
    (by norm_num) (by rw [zhaoWangP3_eval_one]; norm_num) hx

/-- Strict positivity of `p₄` on `[0, 9 / 25]`. -/
theorem zhaoWangP4_pos {x : ℝ} (hx : x ∈ Set.Icc 0 (9 / 25)) : 0 < zhaoWangP4 x :=
  pos_on_Icc_of_natCoeffList (m := 1) (n := 5)
    [37, 90, 93, 636, 810, 540] (by decide) (by decide) (by decide) zhaoWangP4
    (fun t ↦ by
      simp only [zhaoWangP4_def, Finset.sum_range_succ, Finset.sum_range_zero,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat]; ring)
    (by norm_num) (by rw [zhaoWangP4_eval_nine_div_twentyFive]; norm_num) hx

/-- Negative-Positive cubic polynomial `q₀(x) = -11 - 5 x + 11 x² + 5 x³`. -/
def zhaoWangQ0 (x : ℝ) : ℝ := -11 - 5 * x + 11 * x ^ 2 + 5 * x ^ 3

lemma zhaoWangQ0_def (x : ℝ) : zhaoWangQ0 x = -11 - 5 * x + 11 * x ^ 2 + 5 * x ^ 3 := rfl

/-- Negative-Positive cubic polynomial `q₁(x) = -5 + 129 x + 131 x² + 33 x³`. -/
def zhaoWangQ1 (x : ℝ) : ℝ := -5 + 129 * x + 131 * x ^ 2 + 33 * x ^ 3

lemma zhaoWangQ1_def (x : ℝ) : zhaoWangQ1 x = -5 + 129 * x + 131 * x ^ 2 + 33 * x ^ 3 := rfl

/-- Negative-Positive cubic polynomial `q₂(x) = -65 + 254 x + 242 x² + 49 x³`. -/
def zhaoWangQ2 (x : ℝ) : ℝ := -65 + 254 * x + 242 * x ^ 2 + 49 * x ^ 3

lemma zhaoWangQ2_def (x : ℝ) : zhaoWangQ2 x = -65 + 254 * x + 242 * x ^ 2 + 49 * x ^ 3 := rfl

/-- Negative-Positive cubic polynomial `q₃(x) = -84 + 222 x + 157 x² + 19 x³`. -/
def zhaoWangQ3 (x : ℝ) : ℝ := -84 + 222 * x + 157 * x ^ 2 + 19 * x ^ 3

lemma zhaoWangQ3_def (x : ℝ) : zhaoWangQ3 x = -84 + 222 * x + 157 * x ^ 2 + 19 * x ^ 3 := rfl

/-- Negative-Positive cubic polynomial `q₄(x) = -45 + 101 x + 43 x² + 2 x³`. -/
def zhaoWangQ4 (x : ℝ) : ℝ := -45 + 101 * x + 43 * x ^ 2 + 2 * x ^ 3

lemma zhaoWangQ4_def (x : ℝ) : zhaoWangQ4 x = -45 + 101 * x + 43 * x ^ 2 + 2 * x ^ 3 := rfl

/-- Negative-Positive quadratic polynomial `q₅(x) = -11 + 23 x + 4 x²`. -/
def zhaoWangQ5 (x : ℝ) : ℝ := -11 + 23 * x + 4 * x ^ 2

lemma zhaoWangQ5_def (x : ℝ) : zhaoWangQ5 x = -11 + 23 * x + 4 * x ^ 2 := rfl

/-- Exact value `q₀(1 / 2) = -81 / 8`. -/
theorem zhaoWangQ0_eval_one_half : zhaoWangQ0 (1 / 2) = -81 / 8 := by rw [zhaoWangQ0_def]; norm_num

/-- Exact value `q₁(1 / 2) = 771 / 8`. -/
theorem zhaoWangQ1_eval_one_half : zhaoWangQ1 (1 / 2) = 771 / 8 := by rw [zhaoWangQ1_def]; norm_num

/-- Exact value `q₂(1 / 2) = 1029 / 8`. -/
theorem zhaoWangQ2_eval_one_half : zhaoWangQ2 (1 / 2) = 1029 / 8 := by rw [zhaoWangQ2_def]; norm_num

/-- Exact value `q₃(1 / 2) = 549 / 8`. -/
theorem zhaoWangQ3_eval_one_half : zhaoWangQ3 (1 / 2) = 549 / 8 := by rw [zhaoWangQ3_def]; norm_num

/-- Exact value `q₄(1 / 2) = 33 / 2`. -/
theorem zhaoWangQ4_eval_one_half : zhaoWangQ4 (1 / 2) = 33 / 2 := by rw [zhaoWangQ4_def]; norm_num

/-- Exact value `q₅(1 / 2) = 3 / 2`. -/
theorem zhaoWangQ5_eval_one_half : zhaoWangQ5 (1 / 2) = 3 / 2 := by rw [zhaoWangQ5_def]; norm_num

/-- Strict negativity of `q₀` on the closed interval `[0, 1 / 2]`. -/
theorem zhaoWangQ0_neg {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / 2)) : zhaoWangQ0 x < 0 := by
  have hpos : 0 < (fun t ↦ -zhaoWangQ0 t) x :=
    pos_on_Icc_of_natCoeffList (m := 1) (n := 3)
      [11, 5, 11, 5] (by decide) (by decide) (by decide) (fun t ↦ -zhaoWangQ0 t)
      (fun t ↦ by
        simp only [zhaoWangQ0_def, Finset.sum_range_succ, Finset.sum_range_zero,
          List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat]; ring)
      (by norm_num) (by rw [zhaoWangQ0_eval_one_half]; norm_num) hx
  linarith

/-- Strict negativity of `q₀` on the open interval `(0, 1 / 2)`. -/
theorem zhaoWangQ0_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (1 / 2)) : zhaoWangQ0 x < 0 :=
  zhaoWangQ0_neg (Set.Ioo_subset_Icc_self hx)

private noncomputable def intListPoly (L : List ℤ) : Polynomial ℝ :=
  (Polynomial.ofCoeffList L).map (Int.castRingHom ℝ)

private lemma hasSingleSignChange_intListPoly {L : List ℤ} {k : ℕ}
    (h : Polynomial.isSingleSignChangeList L k = true) :
    (intListPoly L).HasSingleSignChange k :=
  (Polynomial.isSingleSignChangeList_eq_true_iff L k).mp h

private lemma eval_intListPoly (L : List ℤ) (x : ℝ) :
    (intListPoly L).eval x = L.foldr (fun (c : ℤ) (acc : ℝ) ↦ (c : ℝ) + x * acc) 0 :=
  Polynomial.eval_ofCoeffList_eq_foldr L x

private lemma q1_eq_eval_intListPoly (x : ℝ) :
    zhaoWangQ1 x = (intListPoly [-5, 129, 131, 33]).eval x := by
  rw [zhaoWangQ1_def, eval_intListPoly]; norm_num; ring

private lemma q2_eq_eval_intListPoly (x : ℝ) :
    zhaoWangQ2 x = (intListPoly [-65, 254, 242, 49]).eval x := by
  rw [zhaoWangQ2_def, eval_intListPoly]; norm_num; ring

private lemma q3_eq_eval_intListPoly (x : ℝ) :
    zhaoWangQ3 x = (intListPoly [-84, 222, 157, 19]).eval x := by
  rw [zhaoWangQ3_def, eval_intListPoly]; norm_num; ring

private lemma q4_eq_eval_intListPoly (x : ℝ) :
    zhaoWangQ4 x = (intListPoly [-45, 101, 43, 2]).eval x := by
  rw [zhaoWangQ4_def, eval_intListPoly]; norm_num; ring

private lemma q5_eq_eval_intListPoly (x : ℝ) :
    zhaoWangQ5 x = (intListPoly [-11, 23, 4]).eval x := by
  rw [zhaoWangQ5_def, eval_intListPoly]; norm_num; ring

private lemma existsUnique_root_Ioo_of_intList {L : List ℤ} {f : ℝ → ℝ}
    (hf : ∀ x, f x = (intListPoly L).eval x)
    (hsign : Polynomial.isSingleSignChangeList L 1 = true)
    {b : ℝ} (hb : 0 < b) (hfb : 0 < f b) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 b ∧ f x = 0 := by
  have hp := hasSingleSignChange_intListPoly hsign
  obtain ⟨r, ⟨hr0, hr_eval⟩, hr_uniq⟩ := hp.existsUnique_pos_root
  have hrb : r < b := (hp.eval_pos_iff_root_lt hr0 hr_eval hb).mp (by rwa [← hf b])
  refine ⟨r, ⟨⟨hr0, hrb⟩, by rw [hf r, hr_eval]⟩, ?_⟩
  rintro x ⟨hx_mem, hx_eval⟩
  exact hr_uniq x ⟨hx_mem.1, by rwa [← hf x]⟩

private lemma pos_root_eq_of_intList {L : List ℤ} {f : ℝ → ℝ}
    (hf : ∀ x, f x = (intListPoly L).eval x)
    (hsign : Polynomial.isSingleSignChangeList L 1 = true)
    {r x : ℝ} (hr0 : 0 < r) (hr : f r = 0) (hx0 : 0 < x) (hx : f x = 0) : x = r := by
  have hp := hasSingleSignChange_intListPoly hsign
  obtain ⟨u, _, hu_uniq⟩ := hp.existsUnique_pos_root
  exact (hu_uniq x ⟨hx0, by rwa [← hf x]⟩).trans (hu_uniq r ⟨hr0, by rwa [← hf r]⟩).symm

private lemma sep_le_imp_neg_of_intList {L₁ L₂ : List ℤ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ x, f₁ x = (intListPoly L₁).eval x) (hf₂ : ∀ x, f₂ x = (intListPoly L₂).eval x)
    (hsign₁ : Polynomial.isSingleSignChangeList L₁ 1 = true)
    (hsign₂ : Polynomial.isSingleSignChangeList L₂ 1 = true)
    {s : ℝ} (hs : 0 < s) (hs₁ : 0 < f₁ s) (hs₂ : f₂ s < 0)
    {x : ℝ} (hx : 0 < x) (hfx : f₁ x ≤ 0) : f₂ x < 0 := by
  have hp₁ := hasSingleSignChange_intListPoly hsign₁
  have hp₂ := hasSingleSignChange_intListPoly hsign₂
  rw [hf₁] at hs₁ hfx; rw [hf₂] at hs₂ ⊢
  exact hp₁.eval_neg_of_eval_le_zero_of_separator hp₂ hs hs₁ hs₂ hx hfx

private lemma lt_pos_root_of_neg_intList {L : List ℤ} {f : ℝ → ℝ}
    (hf : ∀ x, f x = (intListPoly L).eval x)
    (hsign : Polynomial.isSingleSignChangeList L 1 = true)
    {r x : ℝ} (hr0 : 0 < r) (hr : f r = 0) (hx0 : 0 < x) (hfx : f x < 0) : x < r := by
  have hp := hasSingleSignChange_intListPoly hsign
  rw [hf] at hr hfx
  exact (hp.eval_neg_iff_lt_root hr0 hr hx0).mp hfx

/-- Existence and uniqueness of a root of `q₁` in `(0, 1 / 2)`. -/
theorem existsUnique_root_zhaoWangQ1 : ∃! x : ℝ, x ∈ Set.Ioo 0 (1 / 2) ∧ zhaoWangQ1 x = 0 :=
  existsUnique_root_Ioo_of_intList q1_eq_eval_intListPoly (by decide)
    (by norm_num) (by rw [zhaoWangQ1_eval_one_half]; norm_num)

/-- Existence and uniqueness of a root of `q₂` in `(0, 1 / 2)`. -/
theorem existsUnique_root_zhaoWangQ2 : ∃! x : ℝ, x ∈ Set.Ioo 0 (1 / 2) ∧ zhaoWangQ2 x = 0 :=
  existsUnique_root_Ioo_of_intList q2_eq_eval_intListPoly (by decide)
    (by norm_num) (by rw [zhaoWangQ2_eval_one_half]; norm_num)

/-- Existence and uniqueness of a root of `q₃` in `(0, 1 / 2)`. -/
theorem existsUnique_root_zhaoWangQ3 : ∃! x : ℝ, x ∈ Set.Ioo 0 (1 / 2) ∧ zhaoWangQ3 x = 0 :=
  existsUnique_root_Ioo_of_intList q3_eq_eval_intListPoly (by decide)
    (by norm_num) (by rw [zhaoWangQ3_eval_one_half]; norm_num)

/-- Existence and uniqueness of a root of `q₄` in `(0, 1 / 2)`. -/
theorem existsUnique_root_zhaoWangQ4 : ∃! x : ℝ, x ∈ Set.Ioo 0 (1 / 2) ∧ zhaoWangQ4 x = 0 :=
  existsUnique_root_Ioo_of_intList q4_eq_eval_intListPoly (by decide)
    (by norm_num) (by rw [zhaoWangQ4_eval_one_half]; norm_num)

/-- Existence and uniqueness of a root of `q₅` in `(0, 1 / 2)`. -/
theorem existsUnique_root_zhaoWangQ5 : ∃! x : ℝ, x ∈ Set.Ioo 0 (1 / 2) ∧ zhaoWangQ5 x = 0 :=
  existsUnique_root_Ioo_of_intList q5_eq_eval_intListPoly (by decide)
    (by norm_num) (by rw [zhaoWangQ5_eval_one_half]; norm_num)

/-- The unique positive root `x₁` of `q₁`, lying in `(0, 1 / 2)`. -/
noncomputable def zhaoWangQRoot1 : ℝ := existsUnique_root_zhaoWangQ1.choose

/-- The unique positive root `x₂` of `q₂`, lying in `(0, 1 / 2)`. -/
noncomputable def zhaoWangQRoot2 : ℝ := existsUnique_root_zhaoWangQ2.choose

/-- The unique positive root `x₃` of `q₃`, lying in `(0, 1 / 2)`. -/
noncomputable def zhaoWangQRoot3 : ℝ := existsUnique_root_zhaoWangQ3.choose

/-- The unique positive root `x₄` of `q₄`, lying in `(0, 1 / 2)`. -/
noncomputable def zhaoWangQRoot4 : ℝ := existsUnique_root_zhaoWangQ4.choose

/-- The unique positive root `x₅` of `q₅`, lying in `(0, 1 / 2)`. -/
noncomputable def zhaoWangQRoot5 : ℝ := existsUnique_root_zhaoWangQ5.choose

/-- Membership `zhaoWangQRoot1 ∈ (0, 1 / 2)`. -/
theorem zhaoWangQRoot1_mem_Ioo : zhaoWangQRoot1 ∈ Set.Ioo 0 (1 / 2) :=
  existsUnique_root_zhaoWangQ1.choose_spec.1.1

/-- Membership `zhaoWangQRoot2 ∈ (0, 1 / 2)`. -/
theorem zhaoWangQRoot2_mem_Ioo : zhaoWangQRoot2 ∈ Set.Ioo 0 (1 / 2) :=
  existsUnique_root_zhaoWangQ2.choose_spec.1.1

/-- Membership `zhaoWangQRoot3 ∈ (0, 1 / 2)`. -/
theorem zhaoWangQRoot3_mem_Ioo : zhaoWangQRoot3 ∈ Set.Ioo 0 (1 / 2) :=
  existsUnique_root_zhaoWangQ3.choose_spec.1.1

/-- Membership `zhaoWangQRoot4 ∈ (0, 1 / 2)`. -/
theorem zhaoWangQRoot4_mem_Ioo : zhaoWangQRoot4 ∈ Set.Ioo 0 (1 / 2) :=
  existsUnique_root_zhaoWangQ4.choose_spec.1.1

/-- Membership `zhaoWangQRoot5 ∈ (0, 1 / 2)`. -/
theorem zhaoWangQRoot5_mem_Ioo : zhaoWangQRoot5 ∈ Set.Ioo 0 (1 / 2) :=
  existsUnique_root_zhaoWangQ5.choose_spec.1.1

@[simp, grind =] theorem zhaoWangQRoot1_eval : zhaoWangQ1 zhaoWangQRoot1 = 0 :=
  existsUnique_root_zhaoWangQ1.choose_spec.1.2

@[simp, grind =] theorem zhaoWangQRoot2_eval : zhaoWangQ2 zhaoWangQRoot2 = 0 :=
  existsUnique_root_zhaoWangQ2.choose_spec.1.2

@[simp, grind =] theorem zhaoWangQRoot3_eval : zhaoWangQ3 zhaoWangQRoot3 = 0 :=
  existsUnique_root_zhaoWangQ3.choose_spec.1.2

@[simp, grind =] theorem zhaoWangQRoot4_eval : zhaoWangQ4 zhaoWangQRoot4 = 0 :=
  existsUnique_root_zhaoWangQ4.choose_spec.1.2

@[simp, grind =] theorem zhaoWangQRoot5_eval : zhaoWangQ5 zhaoWangQRoot5 = 0 :=
  existsUnique_root_zhaoWangQ5.choose_spec.1.2

/-- Uniqueness of `zhaoWangQRoot1` among all positive roots of `q₁`. -/
theorem zhaoWangQRoot1_unique {x : ℝ} (hx : 0 < x) (heval : zhaoWangQ1 x = 0) :
    x = zhaoWangQRoot1 :=
  pos_root_eq_of_intList q1_eq_eval_intListPoly (by decide)
    zhaoWangQRoot1_mem_Ioo.1 zhaoWangQRoot1_eval hx heval

/-- Uniqueness of `zhaoWangQRoot2` among all positive roots of `q₂`. -/
theorem zhaoWangQRoot2_unique {x : ℝ} (hx : 0 < x) (heval : zhaoWangQ2 x = 0) :
    x = zhaoWangQRoot2 :=
  pos_root_eq_of_intList q2_eq_eval_intListPoly (by decide)
    zhaoWangQRoot2_mem_Ioo.1 zhaoWangQRoot2_eval hx heval

/-- Uniqueness of `zhaoWangQRoot3` among all positive roots of `q₃`. -/
theorem zhaoWangQRoot3_unique {x : ℝ} (hx : 0 < x) (heval : zhaoWangQ3 x = 0) :
    x = zhaoWangQRoot3 :=
  pos_root_eq_of_intList q3_eq_eval_intListPoly (by decide)
    zhaoWangQRoot3_mem_Ioo.1 zhaoWangQRoot3_eval hx heval

/-- Uniqueness of `zhaoWangQRoot4` among all positive roots of `q₄`. -/
theorem zhaoWangQRoot4_unique {x : ℝ} (hx : 0 < x) (heval : zhaoWangQ4 x = 0) :
    x = zhaoWangQRoot4 :=
  pos_root_eq_of_intList q4_eq_eval_intListPoly (by decide)
    zhaoWangQRoot4_mem_Ioo.1 zhaoWangQRoot4_eval hx heval

/-- Uniqueness of `zhaoWangQRoot5` among all positive roots of `q₅`. -/
theorem zhaoWangQRoot5_unique {x : ℝ} (hx : 0 < x) (heval : zhaoWangQ5 x = 0) :
    x = zhaoWangQRoot5 :=
  pos_root_eq_of_intList q5_eq_eval_intListPoly (by decide)
    zhaoWangQRoot5_mem_Ioo.1 zhaoWangQRoot5_eval hx heval

/-- On `(0, 1 / 2]`, `q₁(x) ≤ 0` implies `q₂(x) < 0` (separated by `s = 1 / 10`). -/
theorem zhaoWangQ1_le_imp_Q2_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (1 / 2)) (hq : zhaoWangQ1 x ≤ 0) :
    zhaoWangQ2 x < 0 :=
  sep_le_imp_neg_of_intList q1_eq_eval_intListPoly q2_eq_eval_intListPoly (by decide) (by decide)
    (s := 1 / 10) (by norm_num) (by rw [zhaoWangQ1_def]; norm_num)
    (by rw [zhaoWangQ2_def]; norm_num) hx.1 hq

/-- On `(0, 1 / 2]`, `q₂(x) ≤ 0` implies `q₃(x) < 0` (separated by `s = 1 / 4`). -/
theorem zhaoWangQ2_le_imp_Q3_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (1 / 2)) (hq : zhaoWangQ2 x ≤ 0) :
    zhaoWangQ3 x < 0 :=
  sep_le_imp_neg_of_intList q2_eq_eval_intListPoly q3_eq_eval_intListPoly (by decide) (by decide)
    (s := 1 / 4) (by norm_num) (by rw [zhaoWangQ2_def]; norm_num)
    (by rw [zhaoWangQ3_def]; norm_num) hx.1 hq

/-- On `(0, 1 / 2]`, `q₃(x) ≤ 0` implies `q₄(x) < 0` (separated by `s = 7 / 20`). -/
theorem zhaoWangQ3_le_imp_Q4_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (1 / 2)) (hq : zhaoWangQ3 x ≤ 0) :
    zhaoWangQ4 x < 0 :=
  sep_le_imp_neg_of_intList q3_eq_eval_intListPoly q4_eq_eval_intListPoly (by decide) (by decide)
    (s := 7 / 20) (by norm_num) (by rw [zhaoWangQ3_def]; norm_num)
    (by rw [zhaoWangQ4_def]; norm_num) hx.1 hq

/-- On `(0, 1 / 2]`, `q₄(x) ≤ 0` implies `q₅(x) < 0` (separated by `s = 2 / 5`). -/
theorem zhaoWangQ4_le_imp_Q5_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (1 / 2)) (hq : zhaoWangQ4 x ≤ 0) :
    zhaoWangQ5 x < 0 :=
  sep_le_imp_neg_of_intList q4_eq_eval_intListPoly q5_eq_eval_intListPoly (by decide) (by decide)
    (s := 2 / 5) (by norm_num) (by rw [zhaoWangQ4_def]; norm_num)
    (by rw [zhaoWangQ5_def]; norm_num) hx.1 hq

/-- On `(0, 1 / 2]`, `q₁(x) < 0` implies `q₂(x) < 0`. -/
theorem zhaoWangQ1_neg_imp_Q2_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (1 / 2)) (hq : zhaoWangQ1 x < 0) :
    zhaoWangQ2 x < 0 :=
  zhaoWangQ1_le_imp_Q2_neg hx hq.le

/-- On `(0, 1 / 2]`, `q₂(x) < 0` implies `q₃(x) < 0`. -/
theorem zhaoWangQ2_neg_imp_Q3_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (1 / 2)) (hq : zhaoWangQ2 x < 0) :
    zhaoWangQ3 x < 0 :=
  zhaoWangQ2_le_imp_Q3_neg hx hq.le

/-- On `(0, 1 / 2]`, `q₃(x) < 0` implies `q₄(x) < 0`. -/
theorem zhaoWangQ3_neg_imp_Q4_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (1 / 2)) (hq : zhaoWangQ3 x < 0) :
    zhaoWangQ4 x < 0 :=
  zhaoWangQ3_le_imp_Q4_neg hx hq.le

/-- On `(0, 1 / 2]`, `q₄(x) < 0` implies `q₅(x) < 0`. -/
theorem zhaoWangQ4_neg_imp_Q5_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (1 / 2)) (hq : zhaoWangQ4 x < 0) :
    zhaoWangQ5 x < 0 :=
  zhaoWangQ4_le_imp_Q5_neg hx hq.le

/-- Strict ordering `zhaoWangQRoot1 < zhaoWangQRoot2` between the positive roots of `q₁` and
`q₂`. -/
theorem zhaoWangQRoot1_lt_QRoot2 : zhaoWangQRoot1 < zhaoWangQRoot2 :=
  lt_pos_root_of_neg_intList q2_eq_eval_intListPoly (by decide)
    zhaoWangQRoot2_mem_Ioo.1 zhaoWangQRoot2_eval zhaoWangQRoot1_mem_Ioo.1
    (zhaoWangQ1_le_imp_Q2_neg (Set.Ioo_subset_Ioc_self zhaoWangQRoot1_mem_Ioo)
      zhaoWangQRoot1_eval.le)

/-- Strict ordering `zhaoWangQRoot2 < zhaoWangQRoot3` between the positive roots of `q₂` and
`q₃`. -/
theorem zhaoWangQRoot2_lt_QRoot3 : zhaoWangQRoot2 < zhaoWangQRoot3 :=
  lt_pos_root_of_neg_intList q3_eq_eval_intListPoly (by decide)
    zhaoWangQRoot3_mem_Ioo.1 zhaoWangQRoot3_eval zhaoWangQRoot2_mem_Ioo.1
    (zhaoWangQ2_le_imp_Q3_neg (Set.Ioo_subset_Ioc_self zhaoWangQRoot2_mem_Ioo)
      zhaoWangQRoot2_eval.le)

/-- Strict ordering `zhaoWangQRoot3 < zhaoWangQRoot4` between the positive roots of `q₃` and
`q₄`. -/
theorem zhaoWangQRoot3_lt_QRoot4 : zhaoWangQRoot3 < zhaoWangQRoot4 :=
  lt_pos_root_of_neg_intList q4_eq_eval_intListPoly (by decide)
    zhaoWangQRoot4_mem_Ioo.1 zhaoWangQRoot4_eval zhaoWangQRoot3_mem_Ioo.1
    (zhaoWangQ3_le_imp_Q4_neg (Set.Ioo_subset_Ioc_self zhaoWangQRoot3_mem_Ioo)
      zhaoWangQRoot3_eval.le)

/-- Strict ordering `zhaoWangQRoot4 < zhaoWangQRoot5` between the positive roots of `q₄` and
`q₅`. -/
theorem zhaoWangQRoot4_lt_QRoot5 : zhaoWangQRoot4 < zhaoWangQRoot5 :=
  lt_pos_root_of_neg_intList q5_eq_eval_intListPoly (by decide)
    zhaoWangQRoot5_mem_Ioo.1 zhaoWangQRoot5_eval zhaoWangQRoot4_mem_Ioo.1
    (zhaoWangQ4_le_imp_Q5_neg (Set.Ioo_subset_Ioc_self zhaoWangQRoot4_mem_Ioo)
      zhaoWangQRoot4_eval.le)

/-- Complete strict ordering `0 < x₁ < x₂ < x₃ < x₄ < x₅ < 1 / 2` of the positive roots of
`q₁..q₅`. -/
theorem zhaoWangQRoot_strict_chain :
    0 < zhaoWangQRoot1 ∧ zhaoWangQRoot1 < zhaoWangQRoot2 ∧
      zhaoWangQRoot2 < zhaoWangQRoot3 ∧ zhaoWangQRoot3 < zhaoWangQRoot4 ∧
      zhaoWangQRoot4 < zhaoWangQRoot5 ∧ zhaoWangQRoot5 < 1 / 2 :=
  ⟨zhaoWangQRoot1_mem_Ioo.1, zhaoWangQRoot1_lt_QRoot2, zhaoWangQRoot2_lt_QRoot3,
    zhaoWangQRoot3_lt_QRoot4, zhaoWangQRoot4_lt_QRoot5, zhaoWangQRoot5_mem_Ioo.2⟩

/-- The bivariate polynomial
`Q(x, y) = -q₀(x) + ∑_{k=1}^5 q_k(x) y^k - (1 - 2x) y^6` governing Case 1 (`1 / 5 ≤ x ≤ 1 / 2`,
`x ≤ y ≤ 1 - x`) of the beta lower-bound proof. -/
def zhaoWangBigQ (x y : ℝ) : ℝ :=
  -zhaoWangQ0 x + zhaoWangQ1 x * y + zhaoWangQ2 x * y ^ 2 + zhaoWangQ3 x * y ^ 3 +
    zhaoWangQ4 x * y ^ 4 + zhaoWangQ5 x * y ^ 5 - (1 - 2 * x) * y ^ 6

lemma zhaoWangBigQ_def (x y : ℝ) :
    zhaoWangBigQ x y =
      -zhaoWangQ0 x + zhaoWangQ1 x * y + zhaoWangQ2 x * y ^ 2 + zhaoWangQ3 x * y ^ 3 +
        zhaoWangQ4 x * y ^ 4 + zhaoWangQ5 x * y ^ 5 - (1 - 2 * x) * y ^ 6 := rfl

/-- Factored positivity representation of `Q(x, 1 - x)` along the upper boundary `y = 1 - x`. -/
theorem zhaoWangBigQ_one_sub (x : ℝ) :
    zhaoWangBigQ x (1 - x) =
      (4 / 625) * (1 - x) *
        (252 + (5 * x - 1) * (7137 + (1 - x) * (24365 + 375 * x ^ 2) + 5300 * x ^ 2)) := by
  simp only [zhaoWangBigQ_def, zhaoWangQ0_def, zhaoWangQ1_def, zhaoWangQ2_def, zhaoWangQ3_def,
    zhaoWangQ4_def, zhaoWangQ5_def]
  ring

private lemma exists_sign_split_deg_six {c : ℕ → ℝ}
    (hc0 : 0 < c 0) (hc6 : c 6 < 0)
    (h12 : c 1 ≤ 0 → c 2 ≤ 0) (h23 : c 2 ≤ 0 → c 3 ≤ 0)
    (h34 : c 3 ≤ 0 → c 4 ≤ 0) (h45 : c 4 ≤ 0 → c 5 ≤ 0) :
    ∃ m ≤ 5, (∀ k ≤ m, 0 ≤ c k) ∧ (∀ k, m + 1 ≤ k → k ≤ 6 → c k ≤ 0) := by
  by_cases h1 : 0 ≤ c 1
  · by_cases h2 : 0 ≤ c 2
    · by_cases h3 : 0 ≤ c 3
      · by_cases h4 : 0 ≤ c 4
        · by_cases h5 : 0 ≤ c 5
          · refine ⟨5, le_rfl, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩ <;>
              (rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | linarith)
          · have hc5 : c 5 ≤ 0 := le_of_not_ge h5
            refine ⟨4, by decide, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩ <;>
              (rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | linarith)
        · have hc4 := le_of_not_ge h4; have hc5 := h45 hc4
          refine ⟨3, by decide, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩ <;>
            (rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | linarith)
      · have hc3 := le_of_not_ge h3; have hc4 := h34 hc3; have hc5 := h45 hc4
        refine ⟨2, by decide, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩ <;>
          (rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | linarith)
    · have hc2 := le_of_not_ge h2; have hc3 := h23 hc2; have hc4 := h34 hc3; have hc5 := h45 hc4
      refine ⟨1, by decide, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩ <;>
        (rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | linarith)
  · have hc1 := le_of_not_ge h1; have hc2 := h12 hc1; have hc3 := h23 hc2
    have hc4 := h34 hc3; have hc5 := h45 hc4
    refine ⟨0, by decide, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩ <;>
      (rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | linarith)

/-- Strict positivity `Q(x, y) > 0` for all `x ∈ [1 / 5, 1 / 2]` and `y ∈ [0, 1 - x]`. -/
theorem zhaoWangBigQ_pos {x y : ℝ}
    (hx : x ∈ Set.Icc (1 / 5) (1 / 2)) (hy : y ∈ Set.Icc 0 (1 - x)) :
    0 < zhaoWangBigQ x y := by
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · rw [zhaoWangBigQ_def, zhaoWangQ0_eval_one_half, zhaoWangQ1_eval_one_half,
      zhaoWangQ2_eval_one_half, zhaoWangQ3_eval_one_half, zhaoWangQ4_eval_one_half,
      zhaoWangQ5_eval_one_half]
    have hy0 : 0 ≤ y := hy.1
    have hsub : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
    rw [hsub, zero_mul, sub_zero]; positivity
  · have hx_pos : 0 < x := by linarith [hx.1]
    have h1x_pos : 0 < 1 - x := by linarith
    have hx_Ioc : x ∈ Set.Ioc 0 (1 / 2) := ⟨hx_pos, hx_lt.le⟩
    have hbound : 0 < zhaoWangBigQ x (1 - x) := by
      rw [zhaoWangBigQ_one_sub]
      have h5x : 0 ≤ 5 * x - 1 := by linarith [hx.1]
      have hinter : 0 ≤ 7137 + (1 - x) * (24365 + 375 * x ^ 2) + 5300 * x ^ 2 := by positivity
      have hfac : 0 < 252 + (5 * x - 1) *
          (7137 + (1 - x) * (24365 + 375 * x ^ 2) + 5300 * x ^ 2) := by nlinarith
      positivity
    let c : ℕ → ℝ := fun
      | 0 => -zhaoWangQ0 x | 1 => zhaoWangQ1 x | 2 => zhaoWangQ2 x | 3 => zhaoWangQ3 x
      | 4 => zhaoWangQ4 x | 5 => zhaoWangQ5 x | 6 => -(1 - 2 * x) | _ + 7 => 0
    have hc0 : 0 < c 0 := neg_pos.mpr (zhaoWangQ0_neg ⟨hx_pos.le, hx_lt.le⟩)
    have hc6 : c 6 < 0 := by change -(1 - 2 * x) < 0; linarith
    obtain ⟨m, hm_le, hc_nonneg, hc_nonpos⟩ := exists_sign_split_deg_six (c := c) hc0 hc6
      (fun h ↦ (zhaoWangQ1_le_imp_Q2_neg hx_Ioc h).le)
      (fun h ↦ (zhaoWangQ2_le_imp_Q3_neg hx_Ioc h).le)
      (fun h ↦ (zhaoWangQ3_le_imp_Q4_neg hx_Ioc h).le)
      (fun h ↦ (zhaoWangQ4_le_imp_Q5_neg hx_Ioc h).le)
    let a : ℕ → ℝ := fun k ↦ |c k|
    have heval_eq : ∀ t : ℝ, (posNegPoly m 6 a).eval t = zhaoWangBigQ x t := by
      intro t; rw [eval_posNegPoly]
      have hpos_part : ∑ k ∈ Finset.range (m + 1), a k * t ^ k =
          ∑ k ∈ Finset.range (m + 1), c k * t ^ k :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range, Nat.lt_succ_iff] at hk; simp [a, abs_of_nonneg (hc_nonneg k hk)]
      have hneg_part : ∑ k ∈ Finset.Icc (m + 1) 6, a k * t ^ k =
          -∑ k ∈ Finset.Icc (m + 1) 6, c k * t ^ k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk; simp [a, abs_of_nonpos (hc_nonpos k hk.1 hk.2)]
      rw [hpos_part, hneg_part, sub_neg_eq_add, sum_Icc_eq_sum_range_sub (by omega : m ≤ 6)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, zhaoWangBigQ_def]; ring
    have ha : ∀ k, 0 ≤ a k := fun k ↦ abs_nonneg _
    have ha₀ : 0 < a 0 := abs_pos.mpr hc0.ne'
    have hk₂ : ∃ k₂, m + 1 ≤ k₂ ∧ k₂ ≤ 6 ∧ a k₂ ≠ 0 :=
      ⟨6, by omega, le_rfl, abs_ne_zero.mpr hc6.ne⟩
    rw [← heval_eq y]; rw [← heval_eq (1 - x)] at hbound
    exact posNegPoly_pos_on_Icc_of_pos ha ha₀ hk₂ h1x_pos hbound y hy

/-- Partial-fraction combination identity expressing the Case 1 (`n = 3`) Alzer lower-bound
expression in terms of `x * zhaoWangBigQ x y`. -/
theorem case_one_alzer_rational_eq {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hden : 1 + x + y - 2 * x * y ≠ 0) :
    (1 - x) * (1 / (x + y + 3) +
        ∑ i ∈ Finset.range 3, 1 / ((y + i + 1) * (y + i + x))) -
      1 / (x + y) +
      2 * x * (1 + x) / ((1 + x + y) * (1 + x + y - 2 * x * y)) =
      x * zhaoWangBigQ x y /
        ((1 + x + y - 2 * x * y) *
          ((y + 1) * (x + y + 1) * ((y + 2) * (x + y + 2)) * ((y + 3) * (x + y + 3)))) := by
  set d := 1 + x + y - 2 * x * y with hd_def
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hd0 : (y + (0 : ℕ) + 1) * (y + (0 : ℕ) + x) = (y + 1) * (x + y) := by push_cast; ring
  have hd1 : (y + (1 : ℕ) + 1) * (y + (1 : ℕ) + x) = (y + 2) * (x + y + 1) := by push_cast; ring
  have hd2 : (y + (2 : ℕ) + 1) * (y + (2 : ℕ) + x) = (y + 3) * (x + y + 2) := by push_cast; ring
  have hd3 : (1 + x + y) * d = (x + y + 1) * d := by ring
  rw [hd0, hd1, hd2, hd3]
  simp only [zhaoWangBigQ_def, zhaoWangQ0_def, zhaoWangQ1_def, zhaoWangQ2_def, zhaoWangQ3_def,
    zhaoWangQ4_def, zhaoWangQ5_def]
  field_simp
  rw [hd_def]
  ring

end Papers.arxiv_2305_02754
