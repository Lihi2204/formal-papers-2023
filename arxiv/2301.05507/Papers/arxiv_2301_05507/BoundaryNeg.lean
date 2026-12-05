module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, Vladik Kreinovich, Olga Kosheleva, "Correlation-Based And-Operations
   Can Be Copulas: A Proof", arXiv:2301.05507 (v1), https://arxiv.org/abs/2301.05507v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05507.InteriorCalculus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Boundary Crossing Analysis and Two-Increasingness for `-1 ≤ ρ < 0`

This module formalizes Part 7° of Miralles-Dolz, Gray, Patelli, Ferson, Kreinovich, and Kosheleva
(`arXiv:2301.05507v1`): the two boundary curves separating the untruncated region from the lower
Fréchet region `max (a + b - 1) 0` when `-1 ≤ ρ < 0`, their involutivity and strict
antitonicity, their separation across the anti-diagonal `a + b = 1`, two-increasingness across
lower and upper boundary-crossing boxes, and full two-increasingness of `corrAnd ρ` on `[0, 1]²`
for all `-1 ≤ ρ < 0`.

## Main declarations

* `Papers.arxiv_2301_05507.negLowerBdry`,
  `Papers.arxiv_2301_05507.negUpperBdry`: lower and upper boundary curves (83) and (84).
* `Papers.arxiv_2301_05507.rawCorrAnd_le_frechetUpper_of_neg`,
  `Papers.arxiv_2301_05507.frechetLower_le_rawCorrAnd_iff`: Part 7.1°–7.2° region
  characterization for `ρ < 0`.
* `Papers.arxiv_2301_05507.add_negLowerBdry_le_one`,
  `Papers.arxiv_2301_05507.one_le_add_negUpperBdry`,
  `Papers.arxiv_2301_05507.negLowerBdry_gap`,
  `Papers.arxiv_2301_05507.negUpperBdry_gap`: Part 7.3° separation from the anti-diagonal.
* `Papers.arxiv_2301_05507.rectVolOn_corrAnd_neg_lower_crossing_box`,
  `Papers.arxiv_2301_05507.rawCorrAndDerivA_le_one_of_le_negUpperBdry`,
  `Papers.arxiv_2301_05507.rectVolOn_corrAnd_neg_upper_crossing_box`: Part 7.4° crossing-box
  inequalities.
* `Papers.arxiv_2301_05507.rectVolOn_corrAnd_neg_small_box`,
  `Papers.arxiv_2301_05507.rectVolOn_corrAnd_nonneg_of_neg`: uniform small-box argument and
  full two-increasingness on `[0, 1]²` for `-1 ≤ ρ < 0`.

## Source correspondence

* Section 2, Part 7.1° (`main.tex:374-381`, `arXiv:2301.05507v1`): impossibility of exceeding
  `min a b` when `ρ ≤ 0`.
* Section 2, Part 7.2° (`main.tex:384-433`): inequalities (66)–(84) characterizing the
  untruncated region and boundary curves.
* Section 2, Part 7.3° (`main.tex:435-461`): inequalities (85)–(90) locating the two boundary
  curves relative to `a + b = 1`.
* Section 2, Part 7.4° (`main.tex:464-539`): inequalities (91)–(95) for lower and upper
  boundary-crossing boxes and uniform-mesh extension to `[0, 1]²`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05507

open Set ProbabilityTheory

/-! ### 1. Boundary Curves for `ρ < 0` -/

/-- Lower boundary curve `(83)` separating the `0`-truncated region from the untruncated lens
for `-1 < ρ < 0`. -/
def negLowerBdry (ρ a : ℝ) : ℝ := (ρ ^ 2 * (1 - a)) / (ρ ^ 2 * (1 - a) + a)

/-- Definitional unfolding of `negLowerBdry`. -/
theorem negLowerBdry_def (ρ a : ℝ) :
    negLowerBdry ρ a = (ρ ^ 2 * (1 - a)) / (ρ ^ 2 * (1 - a) + a) := (rfl)

/-- Upper boundary curve `(84)` separating the untruncated lens from the `(a + b - 1)`-truncated
region for `-1 < ρ < 0`. -/
def negUpperBdry (ρ a : ℝ) : ℝ := (1 - a) / (ρ ^ 2 * a + (1 - a))

/-- Definitional unfolding of `negUpperBdry`. -/
theorem negUpperBdry_def (ρ a : ℝ) :
    negUpperBdry ρ a = (1 - a) / (ρ ^ 2 * a + (1 - a)) := (rfl)

private lemma negLowerDenom_pos {ρ a : ℝ} (hρ : ρ ≠ 0) (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < ρ ^ 2 * (1 - a) + a := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · simpa using hρ2
  · have hnonneg : 0 ≤ ρ ^ 2 * (1 - a) := mul_nonneg hρ2.le (sub_nonneg.mpr ha.2)
    linarith

private lemma negUpperBdry_eq_one_sub {ρ a : ℝ} (hρ : ρ ≠ 0) (ha : a ∈ Icc (0 : ℝ) 1) :
    negUpperBdry ρ a = 1 - negLowerBdry ρ (1 - a) := by
  have ha' : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
  have hden : 0 < ρ ^ 2 * (1 - (1 - a)) + (1 - a) := negLowerDenom_pos hρ ha'
  rw [negLowerBdry_def, one_sub_div hden.ne', negUpperBdry_def]
  have hnum : ρ ^ 2 * (1 - (1 - a)) + (1 - a) - ρ ^ 2 * (1 - (1 - a)) = 1 - a := by ring
  have hden' : ρ ^ 2 * (1 - (1 - a)) + (1 - a) = ρ ^ 2 * a + (1 - a) := by ring
  rw [hnum, hden']

/-- For `ρ ≠ 0` and `a ∈ (0, 1)`, `negLowerBdry ρ a ∈ (0, 1)`. -/
theorem negLowerBdry_mem_Ioo {ρ a : ℝ} (hρ : ρ ≠ 0) (ha : a ∈ Ioo (0 : ℝ) 1) :
    negLowerBdry ρ a ∈ Ioo (0 : ℝ) 1 := by
  have hnum : 0 < ρ ^ 2 * (1 - a) := mul_pos (sq_pos_of_ne_zero hρ) (sub_pos.mpr ha.2)
  have hden : ρ ^ 2 * (1 - a) < ρ ^ 2 * (1 - a) + a := lt_add_of_pos_right _ ha.1
  rw [negLowerBdry_def]
  exact ⟨div_pos hnum (hnum.trans hden), (div_lt_one (hnum.trans hden)).mpr hden⟩

/-- For `ρ ≠ 0` and `a ∈ [0, 1]`, `negLowerBdry ρ a ∈ [0, 1]`. -/
theorem negLowerBdry_mem_Icc {ρ a : ℝ} (hρ : ρ ≠ 0) (ha : a ∈ Icc (0 : ℝ) 1) :
    negLowerBdry ρ a ∈ Icc (0 : ℝ) 1 := by
  have hden_pos : 0 < ρ ^ 2 * (1 - a) + a := negLowerDenom_pos hρ ha
  have hnum : 0 ≤ ρ ^ 2 * (1 - a) := mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr ha.2)
  rw [negLowerBdry_def]
  exact ⟨div_nonneg hnum hden_pos.le, (div_le_one hden_pos).mpr (le_add_of_nonneg_right ha.1)⟩

/-- For `ρ ≠ 0` and `a ∈ (0, 1)`, `negUpperBdry ρ a ∈ (0, 1)`. -/
theorem negUpperBdry_mem_Ioo {ρ a : ℝ} (hρ : ρ ≠ 0) (ha : a ∈ Ioo (0 : ℝ) 1) :
    negUpperBdry ρ a ∈ Ioo (0 : ℝ) 1 := by
  rw [negUpperBdry_eq_one_sub hρ (Ioo_subset_Icc_self ha)]
  have h := negLowerBdry_mem_Ioo hρ ⟨sub_pos.mpr ha.2, sub_lt_self 1 ha.1⟩
  exact ⟨sub_pos.mpr h.2, sub_lt_self 1 h.1⟩

/-- For `ρ ≠ 0` and `a ∈ [0, 1]`, `negUpperBdry ρ a ∈ [0, 1]`. -/
theorem negUpperBdry_mem_Icc {ρ a : ℝ} (hρ : ρ ≠ 0) (ha : a ∈ Icc (0 : ℝ) 1) :
    negUpperBdry ρ a ∈ Icc (0 : ℝ) 1 := by
  rw [negUpperBdry_eq_one_sub hρ ha]
  have h := negLowerBdry_mem_Icc hρ ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩

/-- Involutivity of `negLowerBdry ρ` on `[0, 1]` for `ρ ≠ 0`. -/
theorem negLowerBdry_invol {ρ a : ℝ} (hρ : ρ ≠ 0) (ha : a ∈ Icc (0 : ℝ) 1) :
    negLowerBdry ρ (negLowerBdry ρ a) = a := by
  have hden_pos : 0 < ρ ^ 2 * (1 - a) + a := negLowerDenom_pos hρ ha
  have h1sub : 1 - negLowerBdry ρ a = a / (ρ ^ 2 * (1 - a) + a) := by
    rw [negLowerBdry_def, one_sub_div hden_pos.ne']
    congr 1; ring
  have hden2 : ρ ^ 2 * (1 - negLowerBdry ρ a) + negLowerBdry ρ a =
      ρ ^ 2 / (ρ ^ 2 * (1 - a) + a) := by
    rw [h1sub, negLowerBdry_def, mul_div_assoc', ← add_div]
    congr 1; ring
  nth_rw 1 [negLowerBdry_def]
  rw [hden2, h1sub, mul_div_assoc', div_div_div_cancel_right₀ hden_pos.ne']
  exact mul_div_cancel_left₀ a (sq_pos_of_ne_zero hρ).ne'

/-- Involutivity of `negUpperBdry ρ` on `[0, 1]` for `ρ ≠ 0`. -/
theorem negUpperBdry_invol {ρ a : ℝ} (hρ : ρ ≠ 0) (ha : a ∈ Icc (0 : ℝ) 1) :
    negUpperBdry ρ (negUpperBdry ρ a) = a := by
  have hmem := negUpperBdry_mem_Icc hρ ha
  rw [negUpperBdry_eq_one_sub hρ hmem, negUpperBdry_eq_one_sub hρ ha, sub_sub_cancel]
  have ha' : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
  rw [negLowerBdry_invol hρ ha']
  ring

/-- Strict antitonicity of `negLowerBdry ρ` on `[0, 1]` for `ρ ≠ 0`. -/
theorem strictAntiOn_negLowerBdry {ρ : ℝ} (hρ : ρ ≠ 0) :
    StrictAntiOn (negLowerBdry ρ) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hdx : 0 < ρ ^ 2 * (1 - x) + x := negLowerDenom_pos hρ hx
  have hdy : 0 < ρ ^ 2 * (1 - y) + y := negLowerDenom_pos hρ hy
  have hdiff : negLowerBdry ρ x - negLowerBdry ρ y =
      (ρ ^ 2 * (y - x)) / ((ρ ^ 2 * (1 - x) + x) * (ρ ^ 2 * (1 - y) + y)) := by
    rw [negLowerBdry_def, negLowerBdry_def, div_sub_div _ _ hdx.ne' hdy.ne']
    congr 1; ring
  have hpos : 0 < negLowerBdry ρ x - negLowerBdry ρ y := by
    rw [hdiff]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hρ) (sub_pos.mpr hxy)) (mul_pos hdx hdy)
  linarith

/-- Strict antitonicity of `negUpperBdry ρ` on `[0, 1]` for `ρ ≠ 0`. -/
theorem strictAntiOn_negUpperBdry {ρ : ℝ} (hρ : ρ ≠ 0) :
    StrictAntiOn (negUpperBdry ρ) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [negUpperBdry_eq_one_sub hρ hx, negUpperBdry_eq_one_sub hρ hy]
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
  linarith [strictAntiOn_negLowerBdry hρ hy' hx' (sub_lt_sub_left hxy 1)]

/-! ### 2. Parts 7.1°–7.2°: Region Characterization for `ρ < 0` -/

/-- Part 7.1° (`main.tex:374-381`): when `ρ ≤ 0` and `a, b ∈ [0, 1]`, `rawCorrAnd ρ a b` never
exceeds the Fréchet upper bound `min a b`. -/
theorem rawCorrAnd_le_frechetUpper_of_neg {ρ a b : ℝ} (hρ : ρ ≤ 0)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    rawCorrAnd ρ a b ≤ min a b := by
  have hterm : ρ * Real.sqrt (a * (1 - a) * b * (1 - b)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hρ (Real.sqrt_nonneg _)
  have hle_mul : rawCorrAnd ρ a b ≤ a * b := by rw [rawCorrAnd_def]; linarith
  exact hle_mul.trans (mul_le_frechetUpper ha hb)

private lemma rawCorrAnd_symm_one_sub (ρ a b : ℝ) :
    rawCorrAnd ρ (1 - a) (1 - b) = rawCorrAnd ρ a b - (a + b - 1) := by
  simp only [rawCorrAnd_def]
  have hprod : (1 - a) * (1 - (1 - a)) * (1 - b) * (1 - (1 - b)) =
      a * (1 - a) * b * (1 - b) := by ring
  rw [hprod]; ring

private lemma negLower_sq_diff (ρ : ℝ) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    (a * b) ^ 2 - ((-ρ) * Real.sqrt (a * (1 - a) * b * (1 - b))) ^ 2 =
      a * b * (b * (ρ ^ 2 * (1 - a) + a) - ρ ^ 2 * (1 - a)) := by
  have hprod_nonneg : 0 ≤ a * (1 - a) * b * (1 - b) := by
    rw [mul_assoc (a * (1 - a)) b (1 - b)]
    exact mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le))
      (mul_nonneg hb.1.le (sub_nonneg.mpr hb.2.le))
  rw [mul_pow, mul_pow, neg_sq, Real.sq_sqrt hprod_nonneg]
  ring

/-- Part 7.2.1° (`main.tex:395-408`): for `ρ < 0` and `a, b ∈ (0, 1)`, `0 ≤ rawCorrAnd ρ a b`
iff `negLowerBdry ρ a ≤ b`. -/
theorem zero_le_rawCorrAnd_iff_negLowerBdry_le {ρ a b : ℝ} (hρ : ρ < 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    0 ≤ rawCorrAnd ρ a b ↔ negLowerBdry ρ a ≤ b := by
  have hden_pos : 0 < ρ ^ 2 * (1 - a) + a := negLowerDenom_pos hρ.ne (Ioo_subset_Icc_self ha)
  set S : ℝ := Real.sqrt (a * (1 - a) * b * (1 - b))
  have h1 : 0 ≤ rawCorrAnd ρ a b ↔ (-ρ) * S ≤ a * b := by
    rw [rawCorrAnd_def]; constructor <;> intro h <;> linarith
  have h2 : (-ρ) * S ≤ a * b ↔ ((-ρ) * S) ^ 2 ≤ (a * b) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg (neg_nonneg.mpr hρ.le) (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg ha.1.le hb.1.le)]
  have hid := negLower_sq_diff ρ ha hb
  have hab_pos : 0 < a * b := mul_pos ha.1 hb.1
  have h3 : ((-ρ) * S) ^ 2 ≤ (a * b) ^ 2 ↔ ρ ^ 2 * (1 - a) ≤ b * (ρ ^ 2 * (1 - a) + a) := by
    constructor <;> intro h
    · have hmul : 0 ≤ a * b * (b * (ρ ^ 2 * (1 - a) + a) - ρ ^ 2 * (1 - a)) := by linarith
      linarith [(mul_nonneg_iff_of_pos_left hab_pos).mp hmul]
    · have hmul : 0 ≤ a * b * (b * (ρ ^ 2 * (1 - a) + a) - ρ ^ 2 * (1 - a)) :=
        mul_nonneg hab_pos.le (sub_nonneg.mpr h)
      linarith
  have h4 : ρ ^ 2 * (1 - a) ≤ b * (ρ ^ 2 * (1 - a) + a) ↔ negLowerBdry ρ a ≤ b := by
    rw [negLowerBdry_def, div_le_iff₀ hden_pos]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Dual inequality to `zero_le_rawCorrAnd_iff_negLowerBdry_le`: for `ρ < 0` and `a, b ∈ (0, 1)`,
`rawCorrAnd ρ a b ≤ 0 ↔ b ≤ negLowerBdry ρ a`. -/
theorem rawCorrAnd_le_zero_iff_le_negLowerBdry {ρ a b : ℝ} (hρ : ρ < 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    rawCorrAnd ρ a b ≤ 0 ↔ b ≤ negLowerBdry ρ a := by
  have hden_pos : 0 < ρ ^ 2 * (1 - a) + a := negLowerDenom_pos hρ.ne (Ioo_subset_Icc_self ha)
  set S : ℝ := Real.sqrt (a * (1 - a) * b * (1 - b))
  have h1 : rawCorrAnd ρ a b ≤ 0 ↔ a * b ≤ (-ρ) * S := by
    rw [rawCorrAnd_def]; constructor <;> intro h <;> linarith
  have h2 : a * b ≤ (-ρ) * S ↔ (a * b) ^ 2 ≤ ((-ρ) * S) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg ha.1.le hb.1.le),
      abs_of_nonneg (mul_nonneg (neg_nonneg.mpr hρ.le) (Real.sqrt_nonneg _))]
  have hid := negLower_sq_diff ρ ha hb
  have hab_pos : 0 < a * b := mul_pos ha.1 hb.1
  have h3 : (a * b) ^ 2 ≤ ((-ρ) * S) ^ 2 ↔ b * (ρ ^ 2 * (1 - a) + a) ≤ ρ ^ 2 * (1 - a) := by
    constructor <;> intro h
    · have hmul : 0 ≤ a * b * (ρ ^ 2 * (1 - a) - b * (ρ ^ 2 * (1 - a) + a)) := by linarith
      linarith [(mul_nonneg_iff_of_pos_left hab_pos).mp hmul]
    · have hmul : 0 ≤ a * b * (ρ ^ 2 * (1 - a) - b * (ρ ^ 2 * (1 - a) + a)) :=
        mul_nonneg hab_pos.le (sub_nonneg.mpr h)
      linarith
  have h4 : b * (ρ ^ 2 * (1 - a) + a) ≤ ρ ^ 2 * (1 - a) ↔ b ≤ negLowerBdry ρ a := by
    rw [negLowerBdry_def, le_div_iff₀ hden_pos]
  exact h1.trans (h2.trans (h3.trans h4))

/-- On the lower boundary curve `(83)`, `rawCorrAnd ρ a (negLowerBdry ρ a) = 0`. -/
theorem rawCorrAnd_negLowerBdry {ρ a : ℝ} (hρ : ρ < 0) (ha : a ∈ Ioo (0 : ℝ) 1) :
    rawCorrAnd ρ a (negLowerBdry ρ a) = 0 := by
  have hb := negLowerBdry_mem_Ioo hρ.ne ha
  exact le_antisymm ((rawCorrAnd_le_zero_iff_le_negLowerBdry hρ ha hb).mpr le_rfl)
    ((zero_le_rawCorrAnd_iff_negLowerBdry_le hρ ha hb).mpr le_rfl)

/-- Part 7.2.2° (`main.tex:411-424`): for `ρ < 0` and `a, b ∈ (0, 1)`,
`a + b - 1 ≤ rawCorrAnd ρ a b ↔ b ≤ negUpperBdry ρ a`. -/
theorem add_sub_one_le_rawCorrAnd_iff_le_negUpperBdry {ρ a b : ℝ} (hρ : ρ < 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    a + b - 1 ≤ rawCorrAnd ρ a b ↔ b ≤ negUpperBdry ρ a := by
  have ha' : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self 1 ha.1⟩
  have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩
  have h0 := zero_le_rawCorrAnd_iff_negLowerBdry_le hρ ha' hb'
  rw [rawCorrAnd_symm_one_sub, sub_nonneg] at h0
  rw [negUpperBdry_eq_one_sub hρ.ne (Ioo_subset_Icc_self ha)]
  exact h0.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Dual inequality to `add_sub_one_le_rawCorrAnd_iff_le_negUpperBdry`: for `ρ < 0` and
`a, b ∈ (0, 1)`, `rawCorrAnd ρ a b ≤ a + b - 1 ↔ negUpperBdry ρ a ≤ b`. -/
theorem rawCorrAnd_le_add_sub_one_iff_negUpperBdry_le {ρ a b : ℝ} (hρ : ρ < 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    rawCorrAnd ρ a b ≤ a + b - 1 ↔ negUpperBdry ρ a ≤ b := by
  have ha' : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self 1 ha.1⟩
  have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩
  have h0 := rawCorrAnd_le_zero_iff_le_negLowerBdry hρ ha' hb'
  rw [rawCorrAnd_symm_one_sub, sub_nonpos] at h0
  rw [negUpperBdry_eq_one_sub hρ.ne (Ioo_subset_Icc_self ha)]
  exact h0.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On the upper boundary curve `(84)`,
`rawCorrAnd ρ a (negUpperBdry ρ a) = a + negUpperBdry ρ a - 1`. -/
theorem rawCorrAnd_negUpperBdry {ρ a : ℝ} (hρ : ρ < 0) (ha : a ∈ Ioo (0 : ℝ) 1) :
    rawCorrAnd ρ a (negUpperBdry ρ a) = a + negUpperBdry ρ a - 1 := by
  have hb := negUpperBdry_mem_Ioo hρ.ne ha
  exact le_antisymm ((rawCorrAnd_le_add_sub_one_iff_negUpperBdry_le hρ ha hb).mpr le_rfl)
    ((add_sub_one_le_rawCorrAnd_iff_le_negUpperBdry hρ ha hb).mpr le_rfl)

/-- Part 7.2.3° (`main.tex:427-433`): for `ρ < 0` and `(a, b) ∈ (0, 1)²`, `rawCorrAnd ρ a b`
satisfies the Fréchet lower bound iff `negLowerBdry ρ a ≤ b ≤ negUpperBdry ρ a`. -/
theorem frechetLower_le_rawCorrAnd_iff {ρ a b : ℝ} (hρ : ρ < 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    max (a + b - 1) 0 ≤ rawCorrAnd ρ a b ↔
      negLowerBdry ρ a ≤ b ∧ b ≤ negUpperBdry ρ a := by
  rw [max_le_iff, zero_le_rawCorrAnd_iff_negLowerBdry_le hρ ha hb,
    add_sub_one_le_rawCorrAnd_iff_le_negUpperBdry hρ ha hb, and_comm]

/-! ### 3. Part 7.3°: Separation from the Anti-Diagonal `a + b = 1` -/

/-- Explicit separation gap between the anti-diagonal `1 - a` and `negLowerBdry ρ a` on
`[ε, 1 - ε]`. -/
theorem negLowerBdry_gap {ρ ε a : ℝ} (hρ_lo : -1 ≤ ρ) (hρ_hi : ρ ≤ 1) (hε : 0 ≤ ε)
    (ha : a ∈ Icc ε (1 - ε)) :
    ε ^ 2 * (1 - ρ ^ 2) ≤ (1 - a) - negLowerBdry ρ a := by
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨hε.trans ha.1, ha.2.trans (sub_le_self 1 hε)⟩
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr (by nlinarith)
  have hεa : ε ^ 2 ≤ a * (1 - a) := by nlinarith [ha.1, ha.2, hε]
  set d : ℝ := ρ ^ 2 * (1 - a) + a
  have hd_nonneg : 0 ≤ d := add_nonneg (mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr ha01.2)) ha01.1
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have ha0 : a = 0 := by
      have h1 : 0 ≤ ρ ^ 2 * (1 - a) := mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr ha01.2)
      linarith [ha01.1]
    have hε0 : ε = 0 := le_antisymm (ha0 ▸ ha.1) hε
    rw [hε0, ha0, negLowerBdry_def]
    simpa using div_self_le_one (ρ ^ 2)
  · have hid : (1 - a) - negLowerBdry ρ a = (a * (1 - a) * (1 - ρ ^ 2)) / d := by
      rw [negLowerBdry_def, sub_div' hd_pos.ne']; congr 1; ring
    have hd_le : d ≤ 1 := by nlinarith [ha01.2]
    have hnum_nonneg : 0 ≤ a * (1 - a) * (1 - ρ ^ 2) :=
      mul_nonneg (mul_nonneg ha01.1 (sub_nonneg.mpr ha01.2)) h1ρ
    rw [hid]
    refine (mul_le_mul_of_nonneg_right hεa h1ρ).trans ?_
    rw [le_div_iff₀ hd_pos]
    exact mul_le_of_le_one_right hnum_nonneg hd_le

/-- Explicit separation gap between `negUpperBdry ρ a` and the anti-diagonal `1 - a` on
`[ε, 1 - ε]`. -/
theorem negUpperBdry_gap {ρ ε a : ℝ} (hρ_lo : -1 ≤ ρ) (hρ_hi : ρ ≤ 1) (hε : 0 ≤ ε)
    (ha : a ∈ Icc ε (1 - ε)) :
    ε ^ 2 * (1 - ρ ^ 2) ≤ negUpperBdry ρ a - (1 - a) := by
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨hε.trans ha.1, ha.2.trans (sub_le_self 1 hε)⟩
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr (by nlinarith)
  have hεa : ε ^ 2 ≤ a * (1 - a) := by nlinarith [ha.1, ha.2, hε]
  set d : ℝ := ρ ^ 2 * a + (1 - a)
  have hd_nonneg : 0 ≤ d := add_nonneg (mul_nonneg (sq_nonneg ρ) ha01.1) (sub_nonneg.mpr ha01.2)
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have ha1 : a = 1 := by
      have h1 : 0 ≤ ρ ^ 2 * a := mul_nonneg (sq_nonneg ρ) ha01.1
      linarith [ha01.2]
    have hε0 : ε = 0 := le_antisymm (by linarith [ha.2]) hε
    rw [hε0, ha1, negUpperBdry_def]; simp
  · have hid : negUpperBdry ρ a - (1 - a) = (a * (1 - a) * (1 - ρ ^ 2)) / d := by
      rw [negUpperBdry_def, div_sub' hd_pos.ne']; congr 1; ring
    have hd_le : d ≤ 1 := by nlinarith [ha01.1]
    have hnum_nonneg : 0 ≤ a * (1 - a) * (1 - ρ ^ 2) :=
      mul_nonneg (mul_nonneg ha01.1 (sub_nonneg.mpr ha01.2)) h1ρ
    rw [hid]
    refine (mul_le_mul_of_nonneg_right hεa h1ρ).trans ?_
    rw [le_div_iff₀ hd_pos]
    exact mul_le_of_le_one_right hnum_nonneg hd_le

/-- Part 7.3.1° (`main.tex:442-450`): for `-1 ≤ ρ ≤ 1` and `a ∈ [0, 1]`, the lower boundary
curve `(83)` satisfies `a + negLowerBdry ρ a ≤ 1`. -/
theorem add_negLowerBdry_le_one {ρ a : ℝ} (hρ_lo : -1 ≤ ρ) (hρ_hi : ρ ≤ 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    a + negLowerBdry ρ a ≤ 1 := by
  linarith [negLowerBdry_gap hρ_lo hρ_hi le_rfl (by simpa using ha)]

/-- Part 7.3.2° (`main.tex:453-461`): for `-1 ≤ ρ ≤ 1` and `a ∈ [0, 1]`, the upper boundary
curve `(84)` satisfies `1 ≤ a + negUpperBdry ρ a`. -/
theorem one_le_add_negUpperBdry {ρ a : ℝ} (hρ_lo : -1 ≤ ρ) (hρ_hi : ρ ≤ 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    1 ≤ a + negUpperBdry ρ a := by
  linarith [negUpperBdry_gap hρ_lo hρ_hi le_rfl (by simpa using ha)]

/-! ### 4. Part 7.4°: Lower and Upper Crossing Boxes -/

/-- Part 7.4.1° (`main.tex:472-499`): on a crossing box with `(a₁, b₂)` and `(a₂, b₁)` on
`negLowerBdry ρ` and `a₂ + b₂ ≤ 1`, three vertices evaluate to `0` and the top-right vertex is
nonnegative, giving `0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_corrAnd_neg_lower_crossing_box {ρ a₁ a₂ b₁ b₂ : ℝ} (hρ : ρ < 0)
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (ha₂ : a₂ < 1)
    (hb₁ : b₁ = negLowerBdry ρ a₂) (hb₂ : b₂ = negLowerBdry ρ a₁)
    (hsum : a₂ + b₂ ≤ 1) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  have ha₁_oo : a₁ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁, ha.trans_lt ha₂⟩
  have ha₂_oo : a₂ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans_le ha, ha₂⟩
  have hb₁_oo : b₁ ∈ Ioo (0 : ℝ) 1 := hb₁ ▸ negLowerBdry_mem_Ioo hρ.ne ha₂_oo
  have hb₂_oo : b₂ ∈ Ioo (0 : ℝ) 1 := hb₂ ▸ negLowerBdry_mem_Ioo hρ.ne ha₁_oo
  have ha₁_cc := Ioo_subset_Icc_self ha₁_oo
  have ha₂_cc := Ioo_subset_Icc_self ha₂_oo
  have hb₁_cc := Ioo_subset_Icc_self hb₁_oo
  have hb₂_cc := Ioo_subset_Icc_self hb₂_oo
  have hb₁₂ : b₁ ≤ b₂ := by
    rw [hb₁, hb₂]
    exact (strictAntiOn_negLowerBdry hρ.ne).antitoneOn ha₁_cc ha₂_cc ha
  have h12 : corrAnd ρ a₁ b₂ = 0 := by
    have hraw : rawCorrAnd ρ a₁ b₂ = 0 := hb₂ ▸ rawCorrAnd_negLowerBdry hρ ha₁_oo
    have hlo : max (a₁ + b₂ - 1) 0 = 0 := max_eq_right (by linarith)
    rw [corrAnd_def, truncOp_of_le_lower (frechetLower_le_frechetUpper ha₁_cc hb₂_cc)
      (by rw [hraw, hlo]), hlo]
  have h21 : corrAnd ρ a₂ b₁ = 0 := by
    have hraw : rawCorrAnd ρ a₂ b₁ = 0 := hb₁ ▸ rawCorrAnd_negLowerBdry hρ ha₂_oo
    have hlo : max (a₂ + b₁ - 1) 0 = 0 := max_eq_right (by linarith)
    rw [corrAnd_def, truncOp_of_le_lower (frechetLower_le_frechetUpper ha₂_cc hb₁_cc)
      (by rw [hraw, hlo]), hlo]
  have h11 : corrAnd ρ a₁ b₁ = 0 := by
    have hraw : rawCorrAnd ρ a₁ b₁ ≤ 0 :=
      (rawCorrAnd_le_zero_iff_le_negLowerBdry hρ ha₁_oo hb₁_oo).mpr (hb₂ ▸ hb₁₂)
    have hlo : max (a₁ + b₁ - 1) 0 = 0 := max_eq_right (by linarith)
    rw [corrAnd_def, truncOp_of_le_lower (frechetLower_le_frechetUpper ha₁_cc hb₁_cc)
      (hraw.trans_eq hlo.symm), hlo]
  have h22 : 0 ≤ corrAnd ρ a₂ b₂ := (corrAnd_mem_Icc ρ ha₂_cc hb₂_cc).1
  rw [rectVolOn_def, h12, h21, h11]
  linarith

/-- Part 7.4.2° (`main.tex:530-538`, inequalities (92)–(95)): for `ρ < 0` and `(a, b) ∈ (0, 1)²`
with `b ≤ negUpperBdry ρ a`, the first partial derivative `rawCorrAndDerivA ρ a b ≤ 1`. -/
theorem rawCorrAndDerivA_le_one_of_le_negUpperBdry {ρ a b : ℝ} (hρ : ρ < 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hle : b ≤ negUpperBdry ρ a) :
    rawCorrAndDerivA ρ a b ≤ 1 := by
  have hden_pos : 0 < ρ ^ 2 * a + (1 - a) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg ρ) ha.1.le) (sub_pos.mpr ha.2)
  set sa : ℝ := Real.sqrt (a * (1 - a))
  set sb : ℝ := Real.sqrt (b * (1 - b))
  have hsa_pos : 0 < sa := Real.sqrt_pos.mpr (mul_pos ha.1 (sub_pos.mpr ha.2))
  have hsb_pos : 0 < sb := Real.sqrt_pos.mpr (mul_pos hb.1 (sub_pos.mpr hb.2))
  have hm_pos : 0 < -ρ := neg_pos.mpr hρ
  have hmul : ρ ^ 2 * a * b ≤ (1 - a) * (1 - b) := by
    rw [negUpperBdry_def, le_div_iff₀ hden_pos] at hle; linarith
  have h77_sq : ((-ρ) * Real.sqrt (a / (1 - a))) ^ 2 ≤ (Real.sqrt ((1 - b) / b)) ^ 2 := by
    rw [mul_pow, neg_sq, Real.sq_sqrt (div_nonneg ha.1.le (sub_nonneg.mpr ha.2.le)),
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hb.2.le) hb.1.le),
      ← mul_div_assoc, div_le_div_iff₀ (sub_pos.mpr ha.2) hb.1]
    linarith
  have h77 : (-ρ) * Real.sqrt (a / (1 - a)) ≤ Real.sqrt ((1 - b) / b) := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg hm_pos.le (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.sqrt_nonneg _)] at h77_sq
    exact h77_sq
  have hsqrt_a : Real.sqrt (a / (1 - a)) * sa = a := by
    calc
      Real.sqrt (a / (1 - a)) * sa
          = Real.sqrt ((a / (1 - a)) * (a * (1 - a))) :=
              (Real.sqrt_mul (div_nonneg ha.1.le (sub_nonneg.mpr ha.2.le)) _).symm
      _ = Real.sqrt (a ^ 2) := by congr 1; field_simp [(sub_pos.mpr ha.2).ne']
      _ = a := Real.sqrt_sq ha.1.le
  have h95 : ρ * ((1 - 2 * a) / (2 * sa)) ≤ (-ρ) * Real.sqrt (a / (1 - a)) := by
    have hstep : (-ρ) * (2 * a - 1) ≤ (-ρ) * (2 * a) := by nlinarith
    have hid1 : ρ * ((1 - 2 * a) / (2 * sa)) = ((-ρ) * (2 * a - 1)) / (2 * sa) := by
      field_simp [hsa_pos.ne']; ring
    have hid2 : (-ρ) * Real.sqrt (a / (1 - a)) = ((-ρ) * (2 * a)) / (2 * sa) := by
      calc
        (-ρ) * Real.sqrt (a / (1 - a))
            = ((-ρ) * Real.sqrt (a / (1 - a)) * sa) / sa :=
                (mul_div_cancel_right₀ _ hsa_pos.ne').symm
        _ = ((-ρ) * a) / sa := by rw [mul_assoc, hsqrt_a]
        _ = ((-ρ) * (2 * a)) / (2 * sa) := by
            rw [show (-ρ) * (2 * a) = 2 * ((-ρ) * a) by ring,
              mul_div_mul_left _ _ (by norm_num)]
    rw [hid1, hid2]
    exact div_le_div_of_nonneg_right hstep (by positivity)
  have hsqrt_b : Real.sqrt ((1 - b) / b) * sb = 1 - b := by
    calc
      Real.sqrt ((1 - b) / b) * sb
          = Real.sqrt (((1 - b) / b) * (b * (1 - b))) :=
              (Real.sqrt_mul (div_nonneg (sub_nonneg.mpr hb.2.le) hb.1.le) _).symm
      _ = Real.sqrt ((1 - b) ^ 2) := by congr 1; field_simp [hb.1.ne']
      _ = 1 - b := Real.sqrt_sq (sub_nonneg.mpr hb.2.le)
  have h93 : ρ * ((1 - 2 * a) / (2 * sa)) * sb ≤ 1 - b :=
    (mul_le_mul_of_nonneg_right (h95.trans h77) hsb_pos.le).trans_eq hsqrt_b
  rw [rawCorrAndDerivA_def]
  linarith

/-- Part 7.4.2° (`main.tex:502-539`): on a crossing box with `(a₁, b₂)` and `(a₂, b₁)` on
`negUpperBdry ρ` and `1 ≤ a₁ + b₁`, the top edge evaluates to `a + b₂ - 1` and the bottom edge
has `a`-derivative `≤ 1`, giving `0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_corrAnd_neg_upper_crossing_box {ρ a₁ a₂ b₁ b₂ : ℝ} (hρ : ρ < 0)
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (ha₂ : a₂ < 1)
    (hb₁ : b₁ = negUpperBdry ρ a₂) (hb₂ : b₂ = negUpperBdry ρ a₁)
    (hsum : 1 ≤ a₁ + b₁) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  have ha₁_oo : a₁ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁, ha.trans_lt ha₂⟩
  have ha₂_oo : a₂ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans_le ha, ha₂⟩
  have hb₁_oo : b₁ ∈ Ioo (0 : ℝ) 1 := hb₁ ▸ negUpperBdry_mem_Ioo hρ.ne ha₂_oo
  have hb₂_oo : b₂ ∈ Ioo (0 : ℝ) 1 := hb₂ ▸ negUpperBdry_mem_Ioo hρ.ne ha₁_oo
  have ha₁_cc := Ioo_subset_Icc_self ha₁_oo
  have ha₂_cc := Ioo_subset_Icc_self ha₂_oo
  have hb₁_cc := Ioo_subset_Icc_self hb₁_oo
  have hb₂_cc := Ioo_subset_Icc_self hb₂_oo
  have hb₁₂ : b₁ ≤ b₂ := by
    rw [hb₁, hb₂]
    exact (strictAntiOn_negUpperBdry hρ.ne).antitoneOn ha₁_cc ha₂_cc ha
  have htop1 : corrAnd ρ a₁ b₂ = a₁ + b₂ - 1 := by
    have hraw : rawCorrAnd ρ a₁ b₂ = a₁ + b₂ - 1 := hb₂ ▸ rawCorrAnd_negUpperBdry hρ ha₁_oo
    have hlo : max (a₁ + b₂ - 1) 0 = a₁ + b₂ - 1 := max_eq_left (by linarith)
    rw [corrAnd_def, truncOp_of_le_lower (frechetLower_le_frechetUpper ha₁_cc hb₂_cc)
      (by rw [hraw, hlo]), hlo]
  have htop2 : corrAnd ρ a₂ b₂ = a₂ + b₂ - 1 := by
    have hraw : rawCorrAnd ρ a₂ b₂ ≤ a₂ + b₂ - 1 :=
      (rawCorrAnd_le_add_sub_one_iff_negUpperBdry_le hρ ha₂_oo hb₂_oo).mpr (hb₁ ▸ hb₁₂)
    have hlo : max (a₂ + b₂ - 1) 0 = a₂ + b₂ - 1 := max_eq_left (by linarith)
    rw [corrAnd_def, truncOp_of_le_lower (frechetLower_le_frechetUpper ha₂_cc hb₂_cc)
      (hraw.trans_eq hlo.symm), hlo]
  have hbot_eq : ∀ a ∈ Icc a₁ a₂, corrAnd ρ a b₁ = rawCorrAnd ρ a b₁ := by
    intro a ha_cc
    have ha_oo : a ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans_le ha_cc.1, ha_cc.2.trans_lt ha₂⟩
    have hle_ub : b₁ ≤ negUpperBdry ρ a := by
      rw [hb₁]
      exact (strictAntiOn_negUpperBdry hρ.ne).antitoneOn (Ioo_subset_Icc_self ha_oo)
        ha₂_cc ha_cc.2
    have h1 : a + b₁ - 1 ≤ rawCorrAnd ρ a b₁ :=
      (add_sub_one_le_rawCorrAnd_iff_le_negUpperBdry hρ ha_oo hb₁_oo).mpr hle_ub
    have hlo : max (a + b₁ - 1) 0 ≤ rawCorrAnd ρ a b₁ :=
      max_le h1 (by linarith [hsum, ha_cc.1, h1])
    rw [corrAnd_def]
    exact truncOp_of_mem hlo (rawCorrAnd_le_frechetUpper_of_neg hρ.le
      (Ioo_subset_Icc_self ha_oo) hb₁_cc)
  have htop : a₂ - a₁ ≤ corrAnd ρ a₂ b₂ - corrAnd ρ a₁ b₂ := by linarith
  refine rectVolOn_nonneg_of_deriv_le_one (dC := fun a ↦ rawCorrAndDerivA ρ a b₁) ha htop
    ((continuousOn_rawCorrAnd_left ρ b₁ a₁ a₂).congr fun a ha_cc ↦ hbot_eq a ha_cc) ?_ ?_
  · intro a ha_oo
    have ha_int : a ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans ha_oo.1, ha_oo.2.trans ha₂⟩
    have hev : (fun x ↦ corrAnd ρ x b₁) =ᶠ[nhds a] (fun x ↦ rawCorrAnd ρ x b₁) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ha_oo.1 ha_oo.2) fun x hx ↦
        hbot_eq x ⟨hx.1.le, hx.2.le⟩
    exact (hasDerivAt_rawCorrAnd_left ρ ha_int hb₁_oo).congr_of_eventuallyEq hev
  · intro a ha_oo
    have ha_int : a ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans ha_oo.1, ha_oo.2.trans ha₂⟩
    have hle_ub : b₁ ≤ negUpperBdry ρ a := by
      rw [hb₁]
      exact (strictAntiOn_negUpperBdry hρ.ne).antitoneOn (Ioo_subset_Icc_self ha_int)
        ha₂_cc ha_oo.2.le
    exact rawCorrAndDerivA_le_one_of_le_negUpperBdry hρ ha_int hb₁_oo hle_ub

/-! ### 5. Grid Reduction and Two-Increasingness for `-1 ≤ ρ < 0` -/

private lemma rectVolOn_corrAnd_zero_box {ρ x₁ x₂ y₁ y₂ : ℝ} (hρ : ρ < 0)
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ < 1)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ < 1)
    (hbelow : ∀ a ∈ Icc x₁ x₂, ∀ b ∈ Icc y₁ y₂, b ≤ negLowerBdry ρ a ∧ a + b ≤ 1) :
    0 ≤ rectVolOn (corrAnd ρ) x₁ x₂ y₁ y₂ := by
  have hval : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
      a ∈ Icc x₁ x₂ → b ∈ Icc y₁ y₂ → corrAnd ρ a b = 0 := by
    intro a b ha_oo hb_oo ha_cc hb_cc
    obtain ⟨hb_le, hab_le⟩ := hbelow a ha_cc b hb_cc
    have hraw := (rawCorrAnd_le_zero_iff_le_negLowerBdry hρ ha_oo hb_oo).mpr hb_le
    have hlo : max (a + b - 1) 0 = 0 := max_eq_right (by linarith)
    rw [corrAnd_def, truncOp_of_le_lower
      (frechetLower_le_frechetUpper (Ioo_subset_Icc_self ha_oo) (Ioo_subset_Icc_self hb_oo))
      (hraw.trans_eq hlo.symm), hlo]
  rw [rectVolOn_def,
    hval ⟨hx₁.trans_le hx, hx₂⟩ ⟨hy₁.trans_le hy, hy₂⟩
      (right_mem_Icc.mpr hx) (right_mem_Icc.mpr hy),
    hval ⟨hx₁.trans_le hx, hx₂⟩ ⟨hy₁, hy.trans_lt hy₂⟩
      (right_mem_Icc.mpr hx) (left_mem_Icc.mpr hy),
    hval ⟨hx₁, hx.trans_lt hx₂⟩ ⟨hy₁.trans_le hy, hy₂⟩
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hy),
    hval ⟨hx₁, hx.trans_lt hx₂⟩ ⟨hy₁, hy.trans_lt hy₂⟩
      (left_mem_Icc.mpr hx) (left_mem_Icc.mpr hy)]
  norm_num

private lemma rectVolOn_corrAnd_linear_box {ρ x₁ x₂ y₁ y₂ : ℝ} (hρ : ρ < 0)
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ < 1)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ < 1)
    (habove : ∀ a ∈ Icc x₁ x₂, ∀ b ∈ Icc y₁ y₂, negUpperBdry ρ a ≤ b ∧ 1 ≤ a + b) :
    0 ≤ rectVolOn (corrAnd ρ) x₁ x₂ y₁ y₂ := by
  have hval : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
      a ∈ Icc x₁ x₂ → b ∈ Icc y₁ y₂ → corrAnd ρ a b = a + b - 1 := by
    intro a b ha_oo hb_oo ha_cc hb_cc
    obtain ⟨hb_ge, hab_ge⟩ := habove a ha_cc b hb_cc
    have hraw := (rawCorrAnd_le_add_sub_one_iff_negUpperBdry_le hρ ha_oo hb_oo).mpr hb_ge
    have hlo : max (a + b - 1) 0 = a + b - 1 := max_eq_left (by linarith)
    rw [corrAnd_def, truncOp_of_le_lower
      (frechetLower_le_frechetUpper (Ioo_subset_Icc_self ha_oo) (Ioo_subset_Icc_self hb_oo))
      (hraw.trans_eq hlo.symm), hlo]
  rw [rectVolOn_def,
    hval ⟨hx₁.trans_le hx, hx₂⟩ ⟨hy₁.trans_le hy, hy₂⟩
      (right_mem_Icc.mpr hx) (right_mem_Icc.mpr hy),
    hval ⟨hx₁.trans_le hx, hx₂⟩ ⟨hy₁, hy.trans_lt hy₂⟩
      (right_mem_Icc.mpr hx) (left_mem_Icc.mpr hy),
    hval ⟨hx₁, hx.trans_lt hx₂⟩ ⟨hy₁.trans_le hy, hy₂⟩
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hy),
    hval ⟨hx₁, hx.trans_lt hx₂⟩ ⟨hy₁, hy.trans_lt hy₂⟩
      (left_mem_Icc.mpr hx) (left_mem_Icc.mpr hy)]
  linarith

private lemma rectVolOn_corrAnd_lens_box {ρ x₁ x₂ y₁ y₂ : ℝ} (hρ : ρ < 0)
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ < 1)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ < 1)
    (hlens : ∀ a ∈ Icc x₁ x₂, ∀ b ∈ Icc y₁ y₂,
      negLowerBdry ρ a ≤ b ∧ b ≤ negUpperBdry ρ a) :
    0 ≤ rectVolOn (corrAnd ρ) x₁ x₂ y₁ y₂ := by
  refine rectVolOn_corrAnd_nonneg_of_interior hx₁ hx hx₂ hy₁ hy hy₂ fun a ha b hb ↦ ?_
  have ha_oo : a ∈ Ioo (0 : ℝ) 1 := ⟨hx₁.trans_le ha.1, ha.2.trans_lt hx₂⟩
  have hb_oo : b ∈ Ioo (0 : ℝ) 1 := ⟨hy₁.trans_le hb.1, hb.2.trans_lt hy₂⟩
  exact ⟨(frechetLower_le_rawCorrAnd_iff hρ ha_oo hb_oo).mpr (hlens a ha b hb),
    rawCorrAnd_le_frechetUpper_of_neg hρ.le (Ioo_subset_Icc_self ha_oo)
      (Ioo_subset_Icc_self hb_oo)⟩

private lemma rectVolOn_nonneg_of_crossing_grid {C : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hanti : StrictAntiOn γ (Icc (0 : ℝ) 1))
    (hinvol : ∀ x ∈ Icc (0 : ℝ) 1, γ (γ x) = x)
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1, γ x ∈ Icc (0 : ℝ) 1)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha : a₁ ≤ a₂) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Icc (0 : ℝ) 1) (hb : b₁ ≤ b₂) (hb₂ : b₂ ∈ Icc (0 : ℝ) 1)
    (hcross₁ : b₁ < γ a₁) (hcross₂ : γ a₂ < b₂)
    (hbelow : ∀ x₁ x₂ y₁ y₂, a₁ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ a₂ → b₁ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ b₂ →
      (∀ a ∈ Icc x₁ x₂, ∀ b ∈ Icc y₁ y₂, b ≤ γ a) → 0 ≤ rectVolOn C x₁ x₂ y₁ y₂)
    (habove : ∀ x₁ x₂ y₁ y₂, a₁ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ a₂ → b₁ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ b₂ →
      (∀ a ∈ Icc x₁ x₂, ∀ b ∈ Icc y₁ y₂, γ a ≤ b) → 0 ≤ rectVolOn C x₁ x₂ y₁ y₂)
    (hcenter : ∀ p₁ p₂, a₁ ≤ p₁ → p₁ ≤ p₂ → p₂ ≤ a₂ → b₁ ≤ γ p₂ → γ p₁ ≤ b₂ →
      0 ≤ rectVolOn C p₁ p₂ (γ p₂) (γ p₁)) :
    0 ≤ rectVolOn C a₁ a₂ b₁ b₂ := by
  set p₁ : ℝ := max a₁ (γ b₂)
  set p₂ : ℝ := min a₂ (γ b₁)
  set q₁ : ℝ := γ p₂
  set q₂ : ℝ := γ p₁
  have ha₁_p₁ : a₁ ≤ p₁ := le_max_left _ _
  have hp₂_a₂ : p₂ ≤ a₂ := min_le_left _ _
  have ha₁_gb₁ : a₁ ≤ γ b₁ := by
    have h := hanti hb₁ (hmem a₁ ha₁) hcross₁; rw [hinvol a₁ ha₁] at h; exact h.le
  have hgb₂_a₂ : γ b₂ ≤ a₂ := by
    have h := hanti (hmem a₂ ha₂) hb₂ hcross₂; rw [hinvol a₂ ha₂] at h; exact h.le
  have hp₁_p₂ : p₁ ≤ p₂ :=
    max_le (le_min ha ha₁_gb₁) (le_min hgb₂_a₂ (hanti.antitoneOn hb₁ hb₂ hb))
  have hp₁_cc : p₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁.1.trans ha₁_p₁, (hp₁_p₂.trans hp₂_a₂).trans ha₂.2⟩
  have hp₂_cc : p₂ ∈ Icc (0 : ℝ) 1 := ⟨(ha₁.1.trans ha₁_p₁).trans hp₁_p₂, hp₂_a₂.trans ha₂.2⟩
  have hb₁_q₁ : b₁ ≤ q₁ := by
    have h := hanti.antitoneOn hp₂_cc (hmem b₁ hb₁) (min_le_right _ _)
    rwa [hinvol b₁ hb₁] at h
  have hq₁_q₂ : q₁ ≤ q₂ := hanti.antitoneOn hp₁_cc hp₂_cc hp₁_p₂
  have hq₂_b₂ : q₂ ≤ b₂ := by
    have h := hanti.antitoneOn (hmem b₂ hb₂) hp₁_cc (le_max_right _ _)
    rwa [hinvol b₂ hb₂] at h
  have hsub : ∀ {x y : ℝ}, a₁ ≤ x → y ≤ a₂ → Icc x y ⊆ Icc (0 : ℝ) 1 :=
    fun hx hy a ha_cc ↦ ⟨ha₁.1.trans (hx.trans ha_cc.1), (ha_cc.2.trans hy).trans ha₂.2⟩
  let xs : Fin 4 → ℝ := ![a₁, p₁, p₂, a₂]
  let ys : Fin 4 → ℝ := ![b₁, q₁, q₂, b₂]
  have hxs0 : xs 0 = a₁ := rfl
  have hxsl : xs (Fin.last 3) = a₂ := rfl
  have hys0 : ys 0 = b₁ := rfl
  have hysl : ys (Fin.last 3) = b₂ := rfl
  rw [← hxs0, ← hxsl, ← hys0, ← hysl, ← rectVolOn_sum_grid]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [xs, ys]
  · refine hbelow a₁ p₁ b₁ q₁ le_rfl ha₁_p₁ (hp₁_p₂.trans hp₂_a₂)
      le_rfl hb₁_q₁ (hq₁_q₂.trans hq₂_b₂) fun a ha_cc b hb_cc ↦
        hb_cc.2.trans (hq₁_q₂.trans (hanti.antitoneOn
          (hsub le_rfl (hp₁_p₂.trans hp₂_a₂) ha_cc) hp₁_cc ha_cc.2))
  · refine hbelow a₁ p₁ q₁ q₂ le_rfl ha₁_p₁ (hp₁_p₂.trans hp₂_a₂)
      hb₁_q₁ hq₁_q₂ hq₂_b₂ fun a ha_cc b hb_cc ↦
        hb_cc.2.trans (hanti.antitoneOn
          (hsub le_rfl (hp₁_p₂.trans hp₂_a₂) ha_cc) hp₁_cc ha_cc.2)
  · rcases le_total a₁ (γ b₂) with h | h
    · have hq₂_eq : q₂ = b₂ := by
        have hp₁_eq : p₁ = γ b₂ := max_eq_right h
        dsimp [q₂]; rw [hp₁_eq, hinvol b₂ hb₂]
      rw [hq₂_eq, rectVolOn_self_right]
    · dsimp [p₁]; rw [max_eq_left h, rectVolOn_self_left]
  · refine hbelow p₁ p₂ b₁ q₁ ha₁_p₁ hp₁_p₂ hp₂_a₂
      le_rfl hb₁_q₁ (hq₁_q₂.trans hq₂_b₂) fun a ha_cc b hb_cc ↦
        hb_cc.2.trans (hanti.antitoneOn (hsub ha₁_p₁ hp₂_a₂ ha_cc) hp₂_cc ha_cc.2)
  · exact hcenter p₁ p₂ ha₁_p₁ hp₁_p₂ hp₂_a₂ hb₁_q₁ hq₂_b₂
  · refine habove p₁ p₂ q₂ b₂ ha₁_p₁ hp₁_p₂ hp₂_a₂
      (hb₁_q₁.trans hq₁_q₂) hq₂_b₂ le_rfl fun a ha_cc b hb_cc ↦
        (hanti.antitoneOn hp₁_cc (hsub ha₁_p₁ hp₂_a₂ ha_cc) ha_cc.1).trans hb_cc.1
  · rcases le_total a₂ (γ b₁) with h | h
    · dsimp [p₂]; rw [min_eq_left h, rectVolOn_self_left]
    · have hq₁_eq : q₁ = b₁ := by
        have hp₂_eq : p₂ = γ b₁ := min_eq_right h
        dsimp [q₁]; rw [hp₂_eq, hinvol b₁ hb₁]
      rw [hq₁_eq, rectVolOn_self_right]
  · refine habove p₂ a₂ q₁ q₂ (ha₁_p₁.trans hp₁_p₂) hp₂_a₂ le_rfl
      hb₁_q₁ hq₁_q₂ hq₂_b₂ fun a ha_cc b hb_cc ↦
        (hanti.antitoneOn hp₂_cc (hsub (ha₁_p₁.trans hp₁_p₂) le_rfl ha_cc) ha_cc.1).trans hb_cc.1
  · refine habove p₂ a₂ q₂ b₂ (ha₁_p₁.trans hp₁_p₂) hp₂_a₂ le_rfl
      (hb₁_q₁.trans hq₁_q₂) hq₂_b₂ le_rfl fun a ha_cc b hb_cc ↦
        (hanti.antitoneOn hp₂_cc (hsub (ha₁_p₁.trans hp₁_p₂) le_rfl ha_cc) ha_cc.1).trans
          (hq₁_q₂.trans hb_cc.1)

/-- For `-1 < ρ < 0` and `0 < ε`, any sub-rectangle `[a₁, a₂] × [b₁, b₂] ⊆ [ε, 1 - ε]²` of
width and height strictly less than `ε ^ 2 * (1 - ρ ^ 2) / 2` satisfies
`0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_corrAnd_neg_small_box {ρ ε a₁ a₂ b₁ b₂ : ℝ}
    (hρ_lo : -1 < ρ) (hρ_hi : ρ < 0) (hε_lo : 0 < ε)
    (ha₁ : ε ≤ a₁) (ha : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1 - ε)
    (had : a₂ - a₁ < ε ^ 2 * (1 - ρ ^ 2) / 2)
    (hb₁ : ε ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ 1 - ε)
    (hbd : b₂ - b₁ < ε ^ 2 * (1 - ρ ^ 2) / 2) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  have hρ_le1 : ρ ≤ 1 := hρ_hi.le.trans zero_le_one
  have ha₁_pos : 0 < a₁ := hε_lo.trans_le ha₁
  have ha₂_lt : a₂ < 1 := ha₂.trans_lt (by linarith)
  have hb₁_pos : 0 < b₁ := hε_lo.trans_le hb₁
  have hb₂_lt : b₂ < 1 := hb₂.trans_lt (by linarith)
  have ha₁_cc : a₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁_pos.le, ha.trans ha₂_lt.le⟩
  have ha₂_cc : a₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₁_pos.le.trans ha, ha₂_lt.le⟩
  have hb₁_cc : b₁ ∈ Icc (0 : ℝ) 1 := ⟨hb₁_pos.le, hb.trans hb₂_lt.le⟩
  have hb₂_cc : b₂ ∈ Icc (0 : ℝ) 1 := ⟨hb₁_pos.le.trans hb, hb₂_lt.le⟩
  rcases le_or_gt b₂ (negLowerBdry ρ a₂) with hbelow_lo | hnot_below_lo
  · refine rectVolOn_corrAnd_zero_box hρ_hi ha₁_pos ha ha₂_lt hb₁_pos hb hb₂_lt
      fun a ha_cc b hb_cc ↦ ?_
    have ha_01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha₁_cc.1.trans ha_cc.1, ha_cc.2.trans ha₂_cc.2⟩
    have h1 : b ≤ negLowerBdry ρ a := hb_cc.2.trans (hbelow_lo.trans
      ((strictAntiOn_negLowerBdry hρ_hi.ne).antitoneOn ha_01 ha₂_cc ha_cc.2))
    exact ⟨h1, by linarith [add_negLowerBdry_le_one hρ_lo.le hρ_le1 ha_01]⟩
  · rcases lt_or_ge b₁ (negLowerBdry ρ a₁) with hcross_lo | habove_lo
    · have hgap := negLowerBdry_gap hρ_lo.le hρ_le1 hε_lo.le ⟨ha₁, ha.trans ha₂⟩
      have hsum : a₂ + b₂ < 1 := by linarith [hgap, had, hbd]
      refine rectVolOn_nonneg_of_crossing_grid (strictAntiOn_negLowerBdry hρ_hi.ne)
        (fun x hx ↦ negLowerBdry_invol hρ_hi.ne hx)
        (fun x hx ↦ negLowerBdry_mem_Icc hρ_hi.ne hx)
        ha₁_cc ha ha₂_cc hb₁_cc hb hb₂_cc hcross_lo hnot_below_lo ?_ ?_ ?_
      · intro x₁ x₂ y₁ y₂ hx₁ hx hx₂ hy₁ hy hy₂ hsub
        refine rectVolOn_corrAnd_zero_box hρ_hi (ha₁_pos.trans_le hx₁) hx (hx₂.trans_lt ha₂_lt)
          (hb₁_pos.trans_le hy₁) hy (hy₂.trans_lt hb₂_lt) fun a ha_cc b hb_cc ↦
            ⟨hsub a ha_cc b hb_cc, by linarith [ha_cc.2.trans hx₂, hb_cc.2.trans hy₂]⟩
      · intro x₁ x₂ y₁ y₂ hx₁ hx hx₂ hy₁ hy hy₂ hsub
        refine rectVolOn_corrAnd_lens_box hρ_hi (ha₁_pos.trans_le hx₁) hx (hx₂.trans_lt ha₂_lt)
          (hb₁_pos.trans_le hy₁) hy (hy₂.trans_lt hb₂_lt) fun a ha_cc b hb_cc ↦ ?_
        have ha_01 : a ∈ Icc (0 : ℝ) 1 :=
          ⟨(ha₁_cc.1.trans hx₁).trans ha_cc.1, (ha_cc.2.trans hx₂).trans ha₂_cc.2⟩
        have hdiag := one_le_add_negUpperBdry hρ_lo.le hρ_le1 ha_01
        exact ⟨hsub a ha_cc b hb_cc, by linarith [ha_cc.2.trans hx₂, hb_cc.2.trans hy₂]⟩
      · intro p₁ p₂ hp₁ hp hp₂ _ _
        exact rectVolOn_corrAnd_neg_lower_crossing_box hρ_hi (ha₁_pos.trans_le hp₁) hp
          (hp₂.trans_lt ha₂_lt) rfl rfl (by linarith [hsum])
    · rcases le_or_gt (negUpperBdry ρ a₁) b₁ with habove_hi | hnot_above_hi
      · refine rectVolOn_corrAnd_linear_box hρ_hi ha₁_pos ha ha₂_lt hb₁_pos hb hb₂_lt
          fun a ha_cc b hb_cc ↦ ?_
        have ha_01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha₁_cc.1.trans ha_cc.1, ha_cc.2.trans ha₂_cc.2⟩
        have h1 : negUpperBdry ρ a ≤ b :=
          ((strictAntiOn_negUpperBdry hρ_hi.ne).antitoneOn ha₁_cc ha_01 ha_cc.1).trans
            (habove_hi.trans hb_cc.1)
        exact ⟨h1, by linarith [one_le_add_negUpperBdry hρ_lo.le hρ_le1 ha_01]⟩
      · rcases le_or_gt b₂ (negUpperBdry ρ a₂) with hlens | hcross_hi
        · refine rectVolOn_corrAnd_lens_box hρ_hi ha₁_pos ha ha₂_lt hb₁_pos hb hb₂_lt
            fun a ha_cc b hb_cc ↦ ?_
          have ha_01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha₁_cc.1.trans ha_cc.1, ha_cc.2.trans ha₂_cc.2⟩
          exact ⟨((strictAntiOn_negLowerBdry hρ_hi.ne).antitoneOn ha₁_cc ha_01 ha_cc.1).trans
            (habove_lo.trans hb_cc.1), (hb_cc.2.trans hlens).trans
            ((strictAntiOn_negUpperBdry hρ_hi.ne).antitoneOn ha_01 ha₂_cc ha_cc.2)⟩
        · have hgap := negUpperBdry_gap hρ_lo.le hρ_le1 hε_lo.le ⟨ha₁.trans ha, ha₂⟩
          have hsum : 1 < a₁ + b₁ := by linarith [hgap, had, hbd]
          refine rectVolOn_nonneg_of_crossing_grid (strictAntiOn_negUpperBdry hρ_hi.ne)
            (fun x hx ↦ negUpperBdry_invol hρ_hi.ne hx)
            (fun x hx ↦ negUpperBdry_mem_Icc hρ_hi.ne hx)
            ha₁_cc ha ha₂_cc hb₁_cc hb hb₂_cc hnot_above_hi hcross_hi ?_ ?_ ?_
          · intro x₁ x₂ y₁ y₂ hx₁ hx hx₂ hy₁ hy hy₂ hsub
            refine rectVolOn_corrAnd_lens_box hρ_hi (ha₁_pos.trans_le hx₁) hx
              (hx₂.trans_lt ha₂_lt) (hb₁_pos.trans_le hy₁) hy (hy₂.trans_lt hb₂_lt)
              fun a ha_cc b hb_cc ↦ ?_
            have ha_01 : a ∈ Icc (0 : ℝ) 1 :=
              ⟨(ha₁_cc.1.trans hx₁).trans ha_cc.1, (ha_cc.2.trans hx₂).trans ha₂_cc.2⟩
            have hdiag := add_negLowerBdry_le_one hρ_lo.le hρ_le1 ha_01
            exact ⟨by linarith [hx₁.trans ha_cc.1, hy₁.trans hb_cc.1], hsub a ha_cc b hb_cc⟩
          · intro x₁ x₂ y₁ y₂ hx₁ hx hx₂ hy₁ hy hy₂ hsub
            refine rectVolOn_corrAnd_linear_box hρ_hi (ha₁_pos.trans_le hx₁) hx
              (hx₂.trans_lt ha₂_lt) (hb₁_pos.trans_le hy₁) hy (hy₂.trans_lt hb₂_lt)
              fun a ha_cc b hb_cc ↦
                ⟨hsub a ha_cc b hb_cc, by linarith [hx₁.trans ha_cc.1, hy₁.trans hb_cc.1]⟩
          · intro p₁ p₂ hp₁ hp hp₂ _ _
            exact rectVolOn_corrAnd_neg_upper_crossing_box hρ_hi (ha₁_pos.trans_le hp₁) hp
              (hp₂.trans_lt ha₂_lt) rfl rfl (by linarith [hsum])

/-- Full Part 7° (`main.tex:370-539`): for all `-1 ≤ ρ < 0`, `corrAnd ρ` is two-increasing on
all of `[0, 1]²`. -/
theorem rectVolOn_corrAnd_nonneg_of_neg {ρ a₁ a₂ b₁ b₂ : ℝ}
    (hρ_lo : -1 ≤ ρ) (hρ_hi : ρ < 0)
    (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha : a₁ ≤ a₂) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Icc (0 : ℝ) 1) (hb : b₁ ≤ b₂) (hb₂ : b₂ ∈ Icc (0 : ℝ) 1) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  rcases eq_or_lt_of_le hρ_lo with rfl | hρ_gt
  · have heq : rectVolOn (corrAnd (-1)) a₁ a₂ b₁ b₂ =
        rectVolOn Copula.frechetLower ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ := by
      simp only [rectVolOn_def, Copula.frechetLower_apply,
        corrAnd_eq_frechetLower ha₁ hb₁, corrAnd_eq_frechetLower ha₁ hb₂,
        corrAnd_eq_frechetLower ha₂ hb₁, corrAnd_eq_frechetLower ha₂ hb₂]
    rw [heq, rectVolOn_eq_rectVol]
    exact Copula.frechetLower.rectVol_nonneg (Subtype.mk_le_mk.mpr ha) (Subtype.mk_le_mk.mpr hb)
  · refine rectVolOn_nonneg_of_interior_eps (continuousOn_corrAnd ρ) ?_ ha₁ ha ha₂ hb₁ hb hb₂
    intro ε hε_lo _ x₁ x₂ y₁ y₂ hx₁ hx hx₂ hy₁ hy hy₂
    have hδ : 0 < ε ^ 2 * (1 - ρ ^ 2) / 2 := by
      have hρ2 : ρ ^ 2 < 1 := by nlinarith
      positivity
    refine rectVolOn_nonneg_of_uniform_grid hδ ?_ hx₁ hx hx₂ hy₁ hy hy₂
    intro p₁ p₂ q₁ q₂ hp₁ hp hp₂ hpd hq₁ hq hq₂ hqd
    exact rectVolOn_corrAnd_neg_small_box hρ_gt hρ_hi hε_lo hp₁ hp hp₂ hpd hq₁ hq hq₂ hqd

end Papers.arxiv_2301_05507
