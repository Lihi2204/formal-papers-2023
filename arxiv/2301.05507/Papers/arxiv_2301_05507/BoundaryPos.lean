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

import Mathlib.Analysis.Real.Sqrt

/-!
# Positive-Correlation Boundary Geometry and Two-Increasingness (`0 < ρ ≤ 1`)

This module formalizes Parts 5°–6° of Miralles-Dolz, Gray, Patelli, Ferson, Kreinovich, and
Kosheleva (`arXiv:2301.05507v1`), establishing two-increasingness of the correlation-based
and-operation `corrAnd ρ` on `[0, 1]²` for all `ρ ∈ (0, 1]`.

## Main declarations

* `Papers.arxiv_2301_05507.posUpperBdry`, `Papers.arxiv_2301_05507.posLowerBdry`: upper and
  lower boundary curves of the untruncated interior lens for `ρ > 0`.
* `Papers.arxiv_2301_05507.frechetLower_le_rawCorrAnd_of_pos`,
  `Papers.arxiv_2301_05507.rawCorrAnd_le_min_iff`: characterization of the untruncated lens and
  Fréchet upper-truncation region for `ρ > 0`.
* `Papers.arxiv_2301_05507.strictMonoOn_posUpperBdry`,
  `Papers.arxiv_2301_05507.strictMonoOn_posLowerBdry`,
  `Papers.arxiv_2301_05507.posUpperBdry_eq_self_iff`: strict monotonicity, inverse relation,
  and diagonal separation of the boundary curves for `0 < ρ < 1`.
* `Papers.arxiv_2301_05507.rawCorrAndDerivA_le_one_of_le_posUpperBdry`,
  `Papers.arxiv_2301_05507.rectVolOn_corrAnd_pos_crossing_box`,
  `Papers.arxiv_2301_05507.rectVolOn_corrAnd_pos_small_box`,
  `Papers.arxiv_2301_05507.rectVolOn_corrAnd_nonneg_of_pos`: top-edge slope bound, crossing-box
  nonnegativity, small-box 3 × 3 grid decomposition on `[ε, 1 - ε]²`, and full two-increasingness
  of `corrAnd ρ` on `[0, 1]²` for `0 < ρ ≤ 1`.

## Source correspondence

* Section 2, Parts 5° and 6.1°–6.7° (`main.tex:227-368`, `arXiv:2301.05507v1`): formulas
  (39)–(65) and the positive-correlation boundary analysis.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05507

open Set ProbabilityTheory

/-! ### 1. Boundary Curves for Positive Correlation (Parts 6.2°–6.4°, 6.6°) -/

/-- Upper boundary curve `b = a / (a + ρ² (1 - a))` of the untruncated interior lens for
`ρ > 0`. -/
def posUpperBdry (ρ a : ℝ) : ℝ :=
  a / (a + ρ ^ 2 * (1 - a))

/-- Definitional unfolding of `posUpperBdry`. -/
theorem posUpperBdry_def (ρ a : ℝ) :
    posUpperBdry ρ a = a / (a + ρ ^ 2 * (1 - a)) := (rfl)

/-- Lower boundary curve `b = (ρ² a) / (ρ² a + (1 - a))` of the untruncated interior lens for
`ρ > 0`. -/
def posLowerBdry (ρ a : ℝ) : ℝ :=
  (ρ ^ 2 * a) / (ρ ^ 2 * a + (1 - a))

/-- Definitional unfolding of `posLowerBdry`. -/
theorem posLowerBdry_def (ρ a : ℝ) :
    posLowerBdry ρ a = (ρ ^ 2 * a) / (ρ ^ 2 * a + (1 - a)) := (rfl)

private lemma posUpperDenom_pos {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < a + ρ ^ 2 * (1 - a) := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · simp [sq_pos_of_pos hρ]
  · have h2 : 0 ≤ ρ ^ 2 * (1 - a) := mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr ha.2)
    linarith

private lemma posLowerDenom_pos {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < ρ ^ 2 * a + (1 - a) := by
  rcases eq_or_lt_of_le ha.2 with rfl | ha_lt
  · simp [sq_pos_of_pos hρ]
  · have h1 : 0 ≤ ρ ^ 2 * a := mul_nonneg (sq_nonneg ρ) ha.1
    linarith

/-- Value of `posUpperBdry` at `a = 0`. -/
theorem posUpperBdry_zero (ρ : ℝ) : posUpperBdry ρ 0 = 0 := by
  rw [posUpperBdry_def, zero_div]

/-- Value of `posUpperBdry` at `a = 1`. -/
theorem posUpperBdry_one (ρ : ℝ) : posUpperBdry ρ 1 = 1 := by
  rw [posUpperBdry_def]
  norm_num

/-- Value of `posLowerBdry` at `a = 0`. -/
theorem posLowerBdry_zero (ρ : ℝ) : posLowerBdry ρ 0 = 0 := by
  rw [posLowerBdry_def]
  norm_num

/-- Value of `posLowerBdry` at `a = 1` when `ρ ≠ 0`. -/
theorem posLowerBdry_one {ρ : ℝ} (hρ : ρ ≠ 0) : posLowerBdry ρ 1 = 1 := by
  rw [posLowerBdry_def, mul_one, sub_self, add_zero, div_self (pow_ne_zero 2 hρ)]

/-- For `ρ > 0`, `posUpperBdry ρ` maps `(0, 1)` into `(0, 1)`. -/
theorem posUpperBdry_mem_Ioo {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    posUpperBdry ρ a ∈ Ioo (0 : ℝ) 1 := by
  rw [posUpperBdry_def]
  have hden : 0 < a + ρ ^ 2 * (1 - a) := posUpperDenom_pos hρ (Ioo_subset_Icc_self ha)
  have hterm : 0 < ρ ^ 2 * (1 - a) := mul_pos (sq_pos_of_pos hρ) (sub_pos.mpr ha.2)
  exact ⟨div_pos ha.1 hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For `ρ > 0`, `posLowerBdry ρ` maps `(0, 1)` into `(0, 1)`. -/
theorem posLowerBdry_mem_Ioo {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    posLowerBdry ρ a ∈ Ioo (0 : ℝ) 1 := by
  rw [posLowerBdry_def]
  have hden : 0 < ρ ^ 2 * a + (1 - a) := posLowerDenom_pos hρ (Ioo_subset_Icc_self ha)
  have hnum : 0 < ρ ^ 2 * a := mul_pos (sq_pos_of_pos hρ) ha.1
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For `ρ > 0`, `posUpperBdry ρ` maps `[0, 1]` into `[0, 1]`. -/
theorem posUpperBdry_mem_Icc {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ Icc (0 : ℝ) 1) :
    posUpperBdry ρ a ∈ Icc (0 : ℝ) 1 := by
  rw [posUpperBdry_def]
  have hden : 0 < a + ρ ^ 2 * (1 - a) := posUpperDenom_pos hρ ha
  have hterm : 0 ≤ ρ ^ 2 * (1 - a) := mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr ha.2)
  exact ⟨div_nonneg ha.1 hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- For `ρ > 0`, `posLowerBdry ρ` maps `[0, 1]` into `[0, 1]`. -/
theorem posLowerBdry_mem_Icc {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ Icc (0 : ℝ) 1) :
    posLowerBdry ρ a ∈ Icc (0 : ℝ) 1 := by
  rw [posLowerBdry_def]
  have hden : 0 < ρ ^ 2 * a + (1 - a) := posLowerDenom_pos hρ ha
  have hnum : 0 ≤ ρ ^ 2 * a := mul_nonneg (sq_nonneg ρ) ha.1
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- `posLowerBdry ρ` is a left inverse to `posUpperBdry ρ` on `[0, 1]` for `ρ > 0`. -/
theorem posLowerBdry_posUpperBdry {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ∈ Icc (0 : ℝ) 1) :
    posLowerBdry ρ (posUpperBdry ρ a) = a := by
  have hden1 : 0 < a + ρ ^ 2 * (1 - a) := posUpperDenom_pos hρ ha
  have hden2 : 0 < ρ ^ 2 * posUpperBdry ρ a + (1 - posUpperBdry ρ a) :=
    posLowerDenom_pos hρ (posUpperBdry_mem_Icc hρ ha)
  rw [posLowerBdry_def, div_eq_iff hden2.ne', posUpperBdry_def]
  have hρ2 : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ).ne'
  field_simp [hden1.ne', hρ.ne']
  ring

/-- `posLowerBdry ρ` is a right inverse to `posUpperBdry ρ` on `[0, 1]` for `ρ > 0`. -/
theorem posUpperBdry_posLowerBdry {ρ b : ℝ} (hρ : 0 < ρ) (hb : b ∈ Icc (0 : ℝ) 1) :
    posUpperBdry ρ (posLowerBdry ρ b) = b := by
  have hden1 : 0 < ρ ^ 2 * b + (1 - b) := posLowerDenom_pos hρ hb
  have hden2 : 0 < posLowerBdry ρ b + ρ ^ 2 * (1 - posLowerBdry ρ b) :=
    posUpperDenom_pos hρ (posLowerBdry_mem_Icc hρ hb)
  rw [posUpperBdry_def, div_eq_iff hden2.ne', posLowerBdry_def]
  field_simp [hden1.ne', hρ.ne']
  ring

/-- Part 6.4°: for `ρ > 0`, `posUpperBdry ρ` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_posUpperBdry {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (posUpperBdry ρ) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [posUpperBdry_def, posUpperBdry_def]
  have hx_den : 0 < x + ρ ^ 2 * (1 - x) := posUpperDenom_pos hρ hx
  have hy_den : 0 < y + ρ ^ 2 * (1 - y) := posUpperDenom_pos hρ hy
  rw [div_lt_div_iff₀ hx_den hy_den]
  have hdiff : y * (x + ρ ^ 2 * (1 - x)) - x * (y + ρ ^ 2 * (1 - y)) =
      ρ ^ 2 * (y - x) := by ring
  have hpos : 0 < ρ ^ 2 * (y - x) := mul_pos (sq_pos_of_pos hρ) (sub_pos.mpr hxy)
  linarith

/-- For `ρ > 0`, `posLowerBdry ρ` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_posLowerBdry {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (posLowerBdry ρ) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [posLowerBdry_def, posLowerBdry_def]
  have hx_den : 0 < ρ ^ 2 * x + (1 - x) := posLowerDenom_pos hρ hx
  have hy_den : 0 < ρ ^ 2 * y + (1 - y) := posLowerDenom_pos hρ hy
  rw [div_lt_div_iff₀ hx_den hy_den]
  have hdiff : ρ ^ 2 * y * (ρ ^ 2 * x + (1 - x)) - ρ ^ 2 * x * (ρ ^ 2 * y + (1 - y)) =
      ρ ^ 2 * (y - x) := by ring
  have hpos : 0 < ρ ^ 2 * (y - x) := mul_pos (sq_pos_of_pos hρ) (sub_pos.mpr hxy)
  linarith

/-- Part 6.3° (weak form): for `0 < ρ ≤ 1` and `a ∈ [0, 1]`, `a ≤ posUpperBdry ρ a`. -/
theorem le_posUpperBdry {ρ a : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    a ≤ posUpperBdry ρ a := by
  rw [posUpperBdry_def]
  have hden : 0 < a + ρ ^ 2 * (1 - a) := posUpperDenom_pos hρ₀ ha
  rw [le_div_iff₀ hden]
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have hnonneg : 0 ≤ a * (1 - a) * (1 - ρ ^ 2) :=
    mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (sub_nonneg.mpr hρ2)
  linarith

/-- Part 6.3° (strict interior form): for `0 < ρ < 1` and `a ∈ (0, 1)`, `a < posUpperBdry ρ a`. -/
theorem lt_posUpperBdry {ρ a : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (ha : a ∈ Ioo (0 : ℝ) 1) :
    a < posUpperBdry ρ a := by
  rw [posUpperBdry_def]
  have hden : 0 < a + ρ ^ 2 * (1 - a) := posUpperDenom_pos hρ₀ (Ioo_subset_Icc_self ha)
  rw [lt_div_iff₀ hden]
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hpos : 0 < a * (1 - a) * (1 - ρ ^ 2) :=
    mul_pos (mul_pos ha.1 (sub_pos.mpr ha.2)) (sub_pos.mpr hρ2)
  linarith

/-- Strict lower-boundary comparison: for `0 < ρ < 1` and `a ∈ (0, 1)`,
`posLowerBdry ρ a < a`. -/
theorem posLowerBdry_lt {ρ a : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (ha : a ∈ Ioo (0 : ℝ) 1) :
    posLowerBdry ρ a < a := by
  rw [posLowerBdry_def]
  have hden : 0 < ρ ^ 2 * a + (1 - a) := posLowerDenom_pos hρ₀ (Ioo_subset_Icc_self ha)
  rw [div_lt_iff₀ hden]
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hpos : 0 < a * (1 - a) * (1 - ρ ^ 2) :=
    mul_pos (mul_pos ha.1 (sub_pos.mpr ha.2)) (sub_pos.mpr hρ2)
  linarith

/-- Part 6.6°: for `0 < ρ < 1`, the only points `a ∈ [0, 1]` satisfying `posUpperBdry ρ a = a` are
`a = 0` and `a = 1`. -/
theorem posUpperBdry_eq_self_iff {ρ a : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    posUpperBdry ρ a = a ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro heq
    by_contra hnot
    rw [not_or] at hnot
    have ha_oo : a ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ha.1 (Ne.symm hnot.1), lt_of_le_of_ne ha.2 hnot.2⟩
    exact (lt_posUpperBdry hρ₀ hρ₁ ha_oo).ne' heq
  · rintro (rfl | rfl)
    · exact posUpperBdry_zero ρ
    · exact posUpperBdry_one ρ

/-- Explicit quantitative separation `ε² (1 - ρ²) ≤ posUpperBdry ρ a - a` on `[ε, 1 - ε]` for
`0 < ε` and `0 < ρ ≤ 1`. -/
theorem gap_le_posUpperBdry_sub {ρ ε a : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hε : 0 < ε)
    (ha : a ∈ Icc ε (1 - ε)) :
    ε ^ 2 * (1 - ρ ^ 2) ≤ posUpperBdry ρ a - a := by
  have ha0 : a ∈ Icc (0 : ℝ) 1 := ⟨le_trans hε.le ha.1, le_trans ha.2 (by linarith)⟩
  have hden_pos : 0 < a + ρ ^ 2 * (1 - a) := posUpperDenom_pos hρ₀ ha0
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha0.2
  have hden_le : a + ρ ^ 2 * (1 - a) ≤ 1 := by
    have hmul : ρ ^ 2 * (1 - a) ≤ 1 * (1 - a) := mul_le_mul_of_nonneg_right hρ2 h1a
    linarith
  have hprod : ε ^ 2 ≤ a * (1 - a) := by
    have hle1 : ε ≤ a := ha.1
    have hle2 : ε ≤ 1 - a := by linarith [ha.2]
    nlinarith
  have hnum : ε ^ 2 * (1 - ρ ^ 2) ≤ a * (1 - a) * (1 - ρ ^ 2) :=
    mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hρ2)
  have hdiv : a * (1 - a) * (1 - ρ ^ 2) ≤
      (a * (1 - a) * (1 - ρ ^ 2)) / (a + ρ ^ 2 * (1 - a)) :=
    (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg ha0.1 h1a) (sub_nonneg.mpr hρ2)) hden_le)
  have hid : posUpperBdry ρ a - a = (a * (1 - a) * (1 - ρ ^ 2)) / (a + ρ ^ 2 * (1 - a)) := by
    rw [posUpperBdry_def, eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']
    ring
  rw [hid]
  exact hnum.trans hdiv

/-- Explicit quantitative separation `ε² (1 - ρ²) ≤ a - posLowerBdry ρ a` on `[ε, 1 - ε]` for
`0 < ε` and `0 < ρ ≤ 1`. -/
theorem gap_le_sub_posLowerBdry {ρ ε a : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hε : 0 < ε)
    (ha : a ∈ Icc ε (1 - ε)) :
    ε ^ 2 * (1 - ρ ^ 2) ≤ a - posLowerBdry ρ a := by
  have ha0 : a ∈ Icc (0 : ℝ) 1 := ⟨le_trans hε.le ha.1, le_trans ha.2 (by linarith)⟩
  have hden_pos : 0 < ρ ^ 2 * a + (1 - a) := posLowerDenom_pos hρ₀ ha0
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha0.2
  have hden_le : ρ ^ 2 * a + (1 - a) ≤ 1 := by
    have hmul : ρ ^ 2 * a ≤ 1 * a := mul_le_mul_of_nonneg_right hρ2 ha0.1
    linarith
  have hprod : ε ^ 2 ≤ a * (1 - a) := by
    have hle1 : ε ≤ a := ha.1
    have hle2 : ε ≤ 1 - a := by linarith [ha.2]
    nlinarith
  have hnum : ε ^ 2 * (1 - ρ ^ 2) ≤ a * (1 - a) * (1 - ρ ^ 2) :=
    mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hρ2)
  have hdiv : a * (1 - a) * (1 - ρ ^ 2) ≤
      (a * (1 - a) * (1 - ρ ^ 2)) / (ρ ^ 2 * a + (1 - a)) :=
    (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg ha0.1 h1a) (sub_nonneg.mpr hρ2)) hden_le)
  have hid : a - posLowerBdry ρ a = (a * (1 - a) * (1 - ρ ^ 2)) / (ρ ^ 2 * a + (1 - a)) := by
    rw [posLowerBdry_def, eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']
    ring
  rw [hid]
  exact hnum.trans hdiv

/-! ### 2. Region Classification for `ρ > 0` (Parts 6.1°–6.2°) -/

/-- Part 6.1°: for `ρ ≥ 0` and `a, b ∈ [0, 1]`, the untruncated value `rawCorrAnd ρ a b` always
satisfies the Fréchet lower bound `max (a + b - 1) 0 ≤ rawCorrAnd ρ a b`. -/
theorem frechetLower_le_rawCorrAnd_of_pos {ρ a b : ℝ} (hρ : 0 ≤ ρ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    max (a + b - 1) 0 ≤ rawCorrAnd ρ a b := by
  have h1 : max (a + b - 1) 0 ≤ a * b := frechetLower_le_mul ha hb
  have h2 : 0 ≤ ρ * Real.sqrt (a * (1 - a) * b * (1 - b)) :=
    mul_nonneg hρ (Real.sqrt_nonneg _)
  rw [rawCorrAnd_def]
  linarith

private lemma rawCorrAnd_sub_left_iff {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    (rawCorrAnd ρ a b ≤ a ↔ b ≤ posUpperBdry ρ a) ∧
      (a ≤ rawCorrAnd ρ a b ↔ posUpperBdry ρ a ≤ b) := by
  have hprod : 0 ≤ a * (1 - a) * b * (1 - b) := by
    rw [mul_assoc (a * (1 - a)) b (1 - b)]
    exact mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le))
      (mul_nonneg hb.1.le (sub_nonneg.mpr hb.2.le))
  have hS_sq : Real.sqrt (a * (1 - a) * b * (1 - b)) ^ 2 = a * (1 - a) * b * (1 - b) :=
    Real.sq_sqrt hprod
  have hden : 0 < a + ρ ^ 2 * (1 - a) := posUpperDenom_pos hρ (Ioo_subset_Icc_self ha)
  have hdiv : (a + ρ ^ 2 * (1 - a)) * (b - a / (a + ρ ^ 2 * (1 - a))) =
      b * (a + ρ ^ 2 * (1 - a)) - a := by
    rw [mul_sub, mul_div_cancel₀ _ hden.ne']
    ring
  have hid : (ρ * Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b)) *
      (rawCorrAnd ρ a b - a) =
      a * (1 - b) * (a + ρ ^ 2 * (1 - a)) * (b - posUpperBdry ρ a) := by
    rw [rawCorrAnd_def, posUpperBdry_def]
    calc
      (ρ * Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b)) *
          (a * b + ρ * Real.sqrt (a * (1 - a) * b * (1 - b)) - a)
          = ρ ^ 2 * Real.sqrt (a * (1 - a) * b * (1 - b)) ^ 2 - a ^ 2 * (1 - b) ^ 2 := by ring
      _ = ρ ^ 2 * (a * (1 - a) * b * (1 - b)) - a ^ 2 * (1 - b) ^ 2 := by rw [hS_sq]
      _ = a * (1 - b) * (b * (a + ρ ^ 2 * (1 - a)) - a) := by ring
      _ = a * (1 - b) * (a + ρ ^ 2 * (1 - a)) * (b - a / (a + ρ ^ 2 * (1 - a))) := by
          rw [mul_assoc (a * (1 - b)), hdiv]
  have hK : 0 < ρ * Real.sqrt (a * (1 - a) * b * (1 - b)) + a * (1 - b) := by
    have h1 : 0 ≤ ρ * Real.sqrt (a * (1 - a) * b * (1 - b)) :=
      mul_nonneg hρ.le (Real.sqrt_nonneg _)
    have h2 : 0 < a * (1 - b) := mul_pos ha.1 (sub_pos.mpr hb.2)
    linarith
  have hCD : 0 < a * (1 - b) * (a + ρ ^ 2 * (1 - a)) :=
    mul_pos (mul_pos ha.1 (sub_pos.mpr hb.2)) hden
  refine ⟨?_, ?_⟩
  · rw [← sub_nonpos, ← sub_nonpos (a := b)]
    constructor <;> intro h
    · exact nonpos_of_mul_nonpos_right
        (hid ▸ mul_nonpos_of_nonneg_of_nonpos hK.le h) hCD
    · exact nonpos_of_mul_nonpos_right
        (hid.symm ▸ mul_nonpos_of_nonneg_of_nonpos hCD.le h) hK
  · rw [← sub_nonneg (a := rawCorrAnd ρ a b), ← sub_nonneg (a := b)]
    constructor <;> intro h
    · have hm := mul_nonneg hK.le h
      rw [hid] at hm
      exact nonneg_of_mul_nonneg_right hm hCD
    · have hm := mul_nonneg hCD.le h
      rw [← hid] at hm
      exact nonneg_of_mul_nonneg_right hm hK

/-- Equivalence between `rawCorrAnd ρ a b ≤ a` and `b ≤ posUpperBdry ρ a` on `(0, 1)²` for
`ρ > 0`. -/
theorem rawCorrAnd_le_left_iff_le_posUpperBdry {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    rawCorrAnd ρ a b ≤ a ↔ b ≤ posUpperBdry ρ a :=
  (rawCorrAnd_sub_left_iff hρ ha hb).1

/-- Equivalence between `a ≤ rawCorrAnd ρ a b` and `posUpperBdry ρ a ≤ b` on `(0, 1)²` for
`ρ > 0`. -/
theorem left_le_rawCorrAnd_iff_posUpperBdry_le {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    a ≤ rawCorrAnd ρ a b ↔ posUpperBdry ρ a ≤ b :=
  (rawCorrAnd_sub_left_iff hρ ha hb).2

/-- Part 6.2°: for `ρ > 0` and `(a, b) ∈ (0, 1)²`, `rawCorrAnd ρ a b ≤ min a b` if and only if
`(a, b)` lies in the closed lens `posLowerBdry ρ a ≤ b ≤ posUpperBdry ρ a`. -/
theorem rawCorrAnd_le_min_iff {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    rawCorrAnd ρ a b ≤ min a b ↔ posLowerBdry ρ a ≤ b ∧ b ≤ posUpperBdry ρ a := by
  have h1 : rawCorrAnd ρ a b ≤ min a b ↔ rawCorrAnd ρ a b ≤ a ∧ rawCorrAnd ρ a b ≤ b :=
    le_min_iff
  have hswap : rawCorrAnd ρ a b ≤ b ↔ posLowerBdry ρ a ≤ b := by
    rw [rawCorrAnd_comm, rawCorrAnd_le_left_iff_le_posUpperBdry hρ hb ha]
    have hmono := (strictMonoOn_posUpperBdry hρ).le_iff_le
      (posLowerBdry_mem_Icc hρ (Ioo_subset_Icc_self ha)) (Ioo_subset_Icc_self hb)
    rw [posUpperBdry_posLowerBdry hρ (Ioo_subset_Icc_self ha)] at hmono
    exact hmono
  rw [h1, and_comm, hswap, rawCorrAnd_le_left_iff_le_posUpperBdry hρ ha hb, and_comm]

/-! ### 3. Slope Bound, Crossing Box, and Two-Increasingness (Parts 6.5°, 6.7°) -/

/-- Part 6.7°: for `ρ > 0` and `(a, b) ∈ (0, 1)²` with `b ≤ posUpperBdry ρ a`, the first partial
derivative satisfies `rawCorrAndDerivA ρ a b ≤ 1`. -/
theorem rawCorrAndDerivA_le_one_of_le_posUpperBdry {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hle : b ≤ posUpperBdry ρ a) :
    rawCorrAndDerivA ρ a b ≤ 1 := by
  rw [rawCorrAndDerivA_def]
  have ha0 : 0 < a := ha.1
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have hb0 : 0 < b := hb.1
  have h1b : 0 < 1 - b := sub_pos.mpr hb.2
  have hden : 0 < a + ρ ^ 2 * (1 - a) := posUpperDenom_pos hρ (Ioo_subset_Icc_self ha)
  rw [posUpperBdry_def, le_div_iff₀ hden] at hle
  have hbd : ρ ^ 2 * (1 - a) * b ≤ a * (1 - b) := by linarith
  set Sa : ℝ := Real.sqrt (a * (1 - a))
  set Sb : ℝ := Real.sqrt (b * (1 - b))
  have hSa_pos : 0 < Sa := Real.sqrt_pos.mpr (mul_pos ha0 h1a)
  have hSb_pos : 0 < Sb := Real.sqrt_pos.mpr (mul_pos hb0 h1b)
  have hSa_sq : Sa ^ 2 = a * (1 - a) := Real.sq_sqrt (mul_pos ha0 h1a).le
  have hSb_sq : Sb ^ 2 = b * (1 - b) := Real.sq_sqrt (mul_pos hb0 h1b).le
  have hsq : (ρ * (1 - a) * Sb) ^ 2 ≤ (Sa * (1 - b)) ^ 2 := by
    calc
      (ρ * (1 - a) * Sb) ^ 2 = (1 - a) * (ρ ^ 2 * (1 - a) * b) * (1 - b) := by
        rw [mul_pow, mul_pow, hSb_sq]; ring
      _ ≤ (1 - a) * (a * (1 - b)) * (1 - b) := by
        have h1 : 0 ≤ 1 - a := h1a.le
        have h2 : 0 ≤ 1 - b := h1b.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd h1) h2
      _ = (Sa * (1 - b)) ^ 2 := by
        rw [mul_pow, hSa_sq]; ring
  have hlin_X : ρ * (1 - a) * Sb ≤ Sa * (1 - b) :=
    le_of_sq_le_sq hsq (mul_nonneg hSa_pos.le h1b.le)
  have hstep1 : ρ * ((1 - 2 * a) / (2 * Sa)) * Sb ≤ ρ * ((1 - a) / Sa) * Sb := by
    have hcoeff : (1 - 2 * a) / (2 * Sa) ≤ (1 - a) / Sa := by
      rw [div_le_div_iff₀ (by positivity) hSa_pos]
      have hmul : (1 - 2 * a) * Sa ≤ (1 - a) * (2 * Sa) := by nlinarith
      exact hmul
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hρ.le) hSb_pos.le
  have hstep2 : ρ * ((1 - a) / Sa) * Sb ≤ 1 - b := by
    have heq : ρ * ((1 - a) / Sa) * Sb = (ρ * (1 - a) * Sb) / Sa := by ring
    rw [heq, div_le_iff₀ hSa_pos]
    linarith
  linarith

/-- Part 6.7° (crossing box): if `0 < ρ < 1` and `[a₁, a₂] × [b₁, b₂]` lies above the diagonal
(`a₂ < b₁`) with bottom-left and top-right corners `(a₁, b₁)` and `(a₂, b₂)` on `posUpperBdry ρ`
and `b₂ < 1`, then `0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_corrAnd_pos_crossing_box {ρ a₁ a₂ b₁ b₂ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (ha₂b₁ : a₂ < b₁)
    (hb₁_eq : b₁ = posUpperBdry ρ a₁) (hb₂_eq : b₂ = posUpperBdry ρ a₂) (hb₂_lt : b₂ < 1) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  have ha₁_lt : a₁ < 1 := by
    by_contra hnot
    have h1le : 1 ≤ a₁ := not_lt.mp hnot
    have hρ2 : ρ ^ 2 < 1 := by nlinarith
    have hden_ge : 1 ≤ a₁ + ρ ^ 2 * (1 - a₁) := by nlinarith
    have hle : posUpperBdry ρ a₁ ≤ a₁ := by
      rw [posUpperBdry_def]
      exact div_le_self ha₁.le hden_ge
    linarith
  have ha₁_oo : a₁ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁, ha₁_lt⟩
  have hb₁_oo : b₁ ∈ Ioo (0 : ℝ) 1 := hb₁_eq ▸ posUpperBdry_mem_Ioo hρ₀ ha₁_oo
  have ha₂_oo : a₂ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans_le ha, ha₂b₁.trans hb₁_oo.2⟩
  have hb₁_le_b₂ : b₁ ≤ b₂ := by
    rw [hb₁_eq, hb₂_eq]
    exact (strictMonoOn_posUpperBdry hρ₀).monotoneOn
      (Ioo_subset_Icc_self ha₁_oo) (Ioo_subset_Icc_self ha₂_oo) ha
  have hb₂_oo : b₂ ∈ Ioo (0 : ℝ) 1 := ⟨hb₁_oo.1.trans_le hb₁_le_b₂, hb₂_lt⟩
  have hcorr_top : ∀ a ∈ Ioo (0 : ℝ) 1, a ≤ b₂ → posUpperBdry ρ a ≤ b₂ →
      corrAnd ρ a b₂ = a := by
    intro a ha_oo hab hbd
    rw [corrAnd_def]
    have hmin : min a b₂ = a := min_eq_left hab
    have hle : min a b₂ ≤ rawCorrAnd ρ a b₂ := by
      rw [hmin]
      exact (left_le_rawCorrAnd_iff_posUpperBdry_le hρ₀ ha_oo hb₂_oo).mpr hbd
    rw [truncOp_of_upper_le
      (frechetLower_le_frechetUpper (Ioo_subset_Icc_self ha_oo) (Ioo_subset_Icc_self hb₂_oo))
      hle, hmin]
  have htop : a₂ - a₁ ≤ corrAnd ρ a₂ b₂ - corrAnd ρ a₁ b₂ := by
    rw [hcorr_top a₂ ha₂_oo (ha₂b₁.le.trans hb₁_le_b₂) (hb₂_eq ▸ le_rfl),
      hcorr_top a₁ ha₁_oo (ha.trans (ha₂b₁.le.trans hb₁_le_b₂)) (hb₁_eq ▸ hb₁_le_b₂)]
  have heq_bot : ∀ a ∈ Icc a₁ a₂, corrAnd ρ a b₁ = rawCorrAnd ρ a b₁ := by
    intro a ha_cc
    have ha_oo : a ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans_le ha_cc.1, ha_cc.2.trans_lt ha₂_oo.2⟩
    have hbd : b₁ ≤ posUpperBdry ρ a := by
      rw [hb₁_eq]
      exact (strictMonoOn_posUpperBdry hρ₀).monotoneOn
        (Ioo_subset_Icc_self ha₁_oo) (Ioo_subset_Icc_self ha_oo) ha_cc.1
    have hle_raw := (rawCorrAnd_le_left_iff_le_posUpperBdry hρ₀ ha_oo hb₁_oo).mpr hbd
    have hmin : min a b₁ = a := min_eq_left (ha_cc.2.trans_lt ha₂b₁).le
    rw [corrAnd_def]
    exact truncOp_of_mem
      (frechetLower_le_rawCorrAnd_of_pos hρ₀.le
        (Ioo_subset_Icc_self ha_oo) (Ioo_subset_Icc_self hb₁_oo))
      (by rwa [hmin])
  have hc : ContinuousOn (fun a ↦ corrAnd ρ a b₁) (Icc a₁ a₂) :=
    (continuousOn_rawCorrAnd_left ρ b₁ a₁ a₂).congr fun a ha_cc ↦ heq_bot a ha_cc
  have hd : ∀ a ∈ Ioo a₁ a₂, HasDerivAt (fun x ↦ corrAnd ρ x b₁) (rawCorrAndDerivA ρ a b₁) a := by
    intro a ha_oo
    have ha_in : a ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans ha_oo.1, ha_oo.2.trans ha₂_oo.2⟩
    have hev : (fun x ↦ corrAnd ρ x b₁) =ᶠ[nhds a] fun x ↦ rawCorrAnd ρ x b₁ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ha_oo.1 ha_oo.2)
        fun x hx ↦ heq_bot x (Ioo_subset_Icc_self hx)
    exact (hasDerivAt_rawCorrAnd_left ρ ha_in hb₁_oo).congr_of_eventuallyEq hev
  have hle : ∀ a ∈ Ioo a₁ a₂, rawCorrAndDerivA ρ a b₁ ≤ 1 := by
    intro a ha_oo
    have ha_in : a ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans ha_oo.1, ha_oo.2.trans ha₂_oo.2⟩
    have hbd : b₁ ≤ posUpperBdry ρ a := by
      rw [hb₁_eq]
      exact (strictMonoOn_posUpperBdry hρ₀).monotoneOn
        (Ioo_subset_Icc_self ha₁_oo) (Ioo_subset_Icc_self ha_in) ha_oo.1.le
    exact rawCorrAndDerivA_le_one_of_le_posUpperBdry hρ₀ ha_in hb₁_oo hbd
  exact rectVolOn_nonneg_of_deriv_le_one ha htop hc hd hle

private lemma rectVolOn_corrAnd_pos_of_inside_lens {ρ u₁ u₂ v₁ v₂ : ℝ} (hρ₀ : 0 < ρ)
    (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) (hu₂ : u₂ < 1)
    (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂) (hv₂ : v₂ < 1)
    (hlo : posLowerBdry ρ u₂ ≤ v₁) (hhi : v₂ ≤ posUpperBdry ρ u₁) :
    0 ≤ rectVolOn (corrAnd ρ) u₁ u₂ v₁ v₂ := by
  refine rectVolOn_corrAnd_nonneg_of_interior hu₁ hu hu₂ hv₁ hv hv₂ fun a ha_cc b hb_cc ↦ ?_
  have ha_oo : a ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.trans_le ha_cc.1, ha_cc.2.trans_lt hu₂⟩
  have hb_oo : b ∈ Ioo (0 : ℝ) 1 := ⟨hv₁.trans_le hb_cc.1, hb_cc.2.trans_lt hv₂⟩
  have hu₂_cc : u₂ ∈ Icc (0 : ℝ) 1 := ⟨(hu₁.trans_le hu).le, hu₂.le⟩
  have hu₁_cc : u₁ ∈ Icc (0 : ℝ) 1 := ⟨hu₁.le, (hu.trans_lt hu₂).le⟩
  have hlow_b : posLowerBdry ρ a ≤ b :=
    ((strictMonoOn_posLowerBdry hρ₀).monotoneOn (Ioo_subset_Icc_self ha_oo) hu₂_cc
      ha_cc.2).trans (hlo.trans hb_cc.1)
  have hup_b : b ≤ posUpperBdry ρ a :=
    (hb_cc.2.trans hhi).trans ((strictMonoOn_posUpperBdry hρ₀).monotoneOn hu₁_cc
      (Ioo_subset_Icc_self ha_oo) ha_cc.1)
  exact ⟨frechetLower_le_rawCorrAnd_of_pos hρ₀.le
      (Ioo_subset_Icc_self ha_oo) (Ioo_subset_Icc_self hb_oo),
    (rawCorrAnd_le_min_iff hρ₀ ha_oo hb_oo).mpr ⟨hlow_b, hup_b⟩⟩

private lemma rectVolOn_corrAnd_pos_of_above {ρ u₁ u₂ v₁ v₂ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) (hu₂ : u₂ < 1)
    (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂) (hv₂ : v₂ < 1)
    (habove : posUpperBdry ρ u₂ ≤ v₁) :
    0 ≤ rectVolOn (corrAnd ρ) u₁ u₂ v₁ v₂ := by
  have hval : ∀ u ∈ Icc u₁ u₂, ∀ v ∈ Icc v₁ v₂, corrAnd ρ u v = u := by
    intro u hu_cc v hv_cc
    have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.trans_le hu_cc.1, hu_cc.2.trans_lt hu₂⟩
    have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv₁.trans_le hv_cc.1, hv_cc.2.trans_lt hv₂⟩
    have hup_u : posUpperBdry ρ u ≤ v :=
      ((strictMonoOn_posUpperBdry hρ₀).monotoneOn (Ioo_subset_Icc_self hu_oo)
        ⟨(hu₁.trans_le hu).le, hu₂.le⟩ hu_cc.2).trans (habove.trans hv_cc.1)
    have hu_le_v : u ≤ v := (le_posUpperBdry hρ₀ hρ₁ (Ioo_subset_Icc_self hu_oo)).trans hup_u
    have hraw : min u v ≤ rawCorrAnd ρ u v := by
      rw [min_eq_left hu_le_v]
      exact (left_le_rawCorrAnd_iff_posUpperBdry_le hρ₀ hu_oo hv_oo).mpr hup_u
    rw [corrAnd_def, truncOp_of_upper_le
      (frechetLower_le_frechetUpper (Ioo_subset_Icc_self hu_oo) (Ioo_subset_Icc_self hv_oo))
      hraw, min_eq_left hu_le_v]
  rw [rectVolOn_def,
    hval u₂ (right_mem_Icc.mpr hu) v₂ (right_mem_Icc.mpr hv),
    hval u₂ (right_mem_Icc.mpr hu) v₁ (left_mem_Icc.mpr hv),
    hval u₁ (left_mem_Icc.mpr hu) v₂ (right_mem_Icc.mpr hv),
    hval u₁ (left_mem_Icc.mpr hu) v₁ (left_mem_Icc.mpr hv)]
  ring_nf
  exact le_rfl

private lemma rectVolOn_corrAnd_pos_of_crossing_upper {ρ a₁ a₂ b₁ b₂ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (ha₂b₁ : a₂ < b₁)
    (hb : b₁ ≤ b₂) (hb₂ : b₂ < 1)
    (hcross₁ : b₁ < posUpperBdry ρ a₂) (hcross₂ : posUpperBdry ρ a₁ < b₂) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  have ha₁_oo : a₁ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁, ha.trans_lt (ha₂b₁.trans (hb.trans_lt hb₂))⟩
  have ha₂_oo : a₂ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans_le ha, ha₂b₁.trans (hb.trans_lt hb₂)⟩
  have hb₁_oo : b₁ ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans (ha.trans_lt ha₂b₁), hb.trans_lt hb₂⟩
  have hb₂_oo : b₂ ∈ Ioo (0 : ℝ) 1 := ⟨hb₁_oo.1.trans_le hb, hb₂⟩
  have ha₁_cc := Ioo_subset_Icc_self ha₁_oo
  have ha₂_cc := Ioo_subset_Icc_self ha₂_oo
  have hb₁_cc := Ioo_subset_Icc_self hb₁_oo
  have hb₂_cc := Ioo_subset_Icc_self hb₂_oo
  set p₁ : ℝ := max a₁ (posLowerBdry ρ b₁)
  set p₂ : ℝ := min a₂ (posLowerBdry ρ b₂)
  have hpb₁_lt_a₂ : posLowerBdry ρ b₁ < a₂ := by
    have hm := (strictMonoOn_posLowerBdry hρ₀) hb₁_cc (posUpperBdry_mem_Icc hρ₀ ha₂_cc) hcross₁
    rwa [posLowerBdry_posUpperBdry hρ₀ ha₂_cc] at hm
  have ha₁_lt_pb₂ : a₁ < posLowerBdry ρ b₂ := by
    have hm := (strictMonoOn_posLowerBdry hρ₀) (posUpperBdry_mem_Icc hρ₀ ha₁_cc) hb₂_cc hcross₂
    rwa [posLowerBdry_posUpperBdry hρ₀ ha₁_cc] at hm
  have hpb₁_le_pb₂ : posLowerBdry ρ b₁ ≤ posLowerBdry ρ b₂ :=
    (strictMonoOn_posLowerBdry hρ₀).monotoneOn hb₁_cc hb₂_cc hb
  have ha₁_p₁ : a₁ ≤ p₁ := le_max_left _ _
  have hp₁_p₂ : p₁ ≤ p₂ := max_le (le_min ha ha₁_lt_pb₂.le) (le_min hpb₁_lt_a₂.le hpb₁_le_pb₂)
  have hp₂_a₂ : p₂ ≤ a₂ := min_le_left _ _
  have hp₁_oo : p₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨ha₁.trans_le ha₁_p₁, (hp₁_p₂.trans hp₂_a₂).trans_lt ha₂_oo.2⟩
  have hp₂_oo : p₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨ha₁.trans_le (ha₁_p₁.trans hp₁_p₂), hp₂_a₂.trans_lt ha₂_oo.2⟩
  have hp₁_cc := Ioo_subset_Icc_self hp₁_oo
  have hp₂_cc := Ioo_subset_Icc_self hp₂_oo
  set q₁ : ℝ := posUpperBdry ρ p₁
  set q₂ : ℝ := posUpperBdry ρ p₂
  have hb₁_q₁ : b₁ ≤ q₁ := by
    have h := (strictMonoOn_posUpperBdry hρ₀).monotoneOn
      (posLowerBdry_mem_Icc hρ₀ hb₁_cc) hp₁_cc (le_max_right a₁ (posLowerBdry ρ b₁))
    rwa [posUpperBdry_posLowerBdry hρ₀ hb₁_cc] at h
  have hq₁_q₂ : q₁ ≤ q₂ := (strictMonoOn_posUpperBdry hρ₀).monotoneOn hp₁_cc hp₂_cc hp₁_p₂
  have hq₂_b₂ : q₂ ≤ b₂ := by
    have h := (strictMonoOn_posUpperBdry hρ₀).monotoneOn
      hp₂_cc (posLowerBdry_mem_Icc hρ₀ hb₂_cc) (min_le_right a₂ (posLowerBdry ρ b₂))
    rwa [posUpperBdry_posLowerBdry hρ₀ hb₂_cc] at h
  have hq₁_oo : q₁ ∈ Ioo (0 : ℝ) 1 := posUpperBdry_mem_Ioo hρ₀ hp₁_oo
  have hq₂_oo : q₂ ∈ Ioo (0 : ℝ) 1 := posUpperBdry_mem_Ioo hρ₀ hp₂_oo
  let xs : Fin 4 → ℝ := fun | 0 => a₁ | 1 => p₁ | 2 => p₂ | 3 => a₂
  let ys : Fin 4 → ℝ := fun | 0 => b₁ | 1 => q₁ | 2 => q₂ | 3 => b₂
  rw [show a₁ = xs 0 from rfl, show a₂ = xs (Fin.last 3) from rfl,
    show b₁ = ys 0 from rfl, show b₂ = ys (Fin.last 3) from rfl, ← rectVolOn_sum_grid]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hcell : ∀ i j : Fin 3,
      0 ≤ rectVolOn (corrAnd ρ) (xs i.castSucc) (xs i.succ) (ys j.castSucc) (ys j.succ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [xs, ys]
    · rcases le_total a₁ (posLowerBdry ρ b₁) with h | h
      · have hq : q₁ = b₁ := by
          dsimp [q₁, p₁]; rw [max_eq_right h, posUpperBdry_posLowerBdry hρ₀ hb₁_cc]
        rw [hq, rectVolOn_self_right]
      · have hp : p₁ = a₁ := max_eq_left h
        rw [hp, rectVolOn_self_left]
    · exact rectVolOn_corrAnd_pos_of_above hρ₀ hρ₁.le ha₁ ha₁_p₁ hp₁_oo.2
        hq₁_oo.1 hq₁_q₂ hq₂_oo.2 le_rfl
    · exact rectVolOn_corrAnd_pos_of_above hρ₀ hρ₁.le ha₁ ha₁_p₁ hp₁_oo.2
        hq₂_oo.1 hq₂_b₂ hb₂ hq₁_q₂
    · exact rectVolOn_corrAnd_pos_of_inside_lens hρ₀ hp₁_oo.1 hp₁_p₂ hp₂_oo.2
        hb₁_oo.1 hb₁_q₁ hq₁_oo.2
        ((posLowerBdry_lt hρ₀ hρ₁ hp₂_oo).le.trans (hp₂_a₂.trans ha₂b₁.le)) le_rfl
    · exact rectVolOn_corrAnd_pos_crossing_box hρ₀ hρ₁ hp₁_oo.1 hp₁_p₂
        (hp₂_a₂.trans_lt (ha₂b₁.trans_le hb₁_q₁)) rfl rfl hq₂_oo.2
    · exact rectVolOn_corrAnd_pos_of_above hρ₀ hρ₁.le hp₁_oo.1 hp₁_p₂ hp₂_oo.2
        hq₂_oo.1 hq₂_b₂ hb₂ le_rfl
    · exact rectVolOn_corrAnd_pos_of_inside_lens hρ₀ hp₂_oo.1 hp₂_a₂ ha₂_oo.2
        hb₁_oo.1 hb₁_q₁ hq₁_oo.2
        ((posLowerBdry_lt hρ₀ hρ₁ ha₂_oo).le.trans ha₂b₁.le) hq₁_q₂
    · exact rectVolOn_corrAnd_pos_of_inside_lens hρ₀ hp₂_oo.1 hp₂_a₂ ha₂_oo.2
        hq₁_oo.1 hq₁_q₂ hq₂_oo.2
        ((posLowerBdry_lt hρ₀ hρ₁ ha₂_oo).le.trans (ha₂b₁.le.trans hb₁_q₁)) le_rfl
    · rcases le_total a₂ (posLowerBdry ρ b₂) with h | h
      · have hp : p₂ = a₂ := min_eq_left h
        rw [hp, rectVolOn_self_left]
      · have hq : q₂ = b₂ := by
          dsimp [q₂, p₂]; rw [min_eq_right h, posUpperBdry_posLowerBdry hρ₀ hb₂_cc]
        rw [hq, rectVolOn_self_right]
  exact hcell i j

/-- Part 6.7° (small-box decomposition on `[ε, 1 - ε]²`): for `0 < ρ < 1` and `0 < ε`, any box
`[a₁, a₂] × [b₁, b₂] ⊆ [ε, 1 - ε]²` with width and height `< ε² (1 - ρ²) / 2` satisfies
`0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_corrAnd_pos_small_box {ρ ε a₁ a₂ b₁ b₂ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hε₀ : 0 < ε) (ha₁ : ε ≤ a₁) (ha : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1 - ε)
    (ha_diff : a₂ - a₁ < ε ^ 2 * (1 - ρ ^ 2) / 2)
    (hb₁ : ε ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ 1 - ε)
    (hb_diff : b₂ - b₁ < ε ^ 2 * (1 - ρ ^ 2) / 2) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  have ha₁_oo : a₁ ∈ Ioo (0 : ℝ) 1 := ⟨hε₀.trans_le ha₁, (ha.trans ha₂).trans_lt (by linarith)⟩
  have ha₂_oo : a₂ ∈ Ioo (0 : ℝ) 1 := ⟨hε₀.trans_le (ha₁.trans ha), ha₂.trans_lt (by linarith)⟩
  have hb₁_oo : b₁ ∈ Ioo (0 : ℝ) 1 := ⟨hε₀.trans_le hb₁, (hb.trans hb₂).trans_lt (by linarith)⟩
  have hb₂_oo : b₂ ∈ Ioo (0 : ℝ) 1 := ⟨hε₀.trans_le (hb₁.trans hb), hb₂.trans_lt (by linarith)⟩
  have ha₁_eps : a₁ ∈ Icc ε (1 - ε) := ⟨ha₁, ha.trans ha₂⟩
  have ha₂_eps : a₂ ∈ Icc ε (1 - ε) := ⟨ha₁.trans ha, ha₂⟩
  have hb₁_eps : b₁ ∈ Icc ε (1 - ε) := ⟨hb₁, hb.trans hb₂⟩
  have hb₂_eps : b₂ ∈ Icc ε (1 - ε) := ⟨hb₁.trans hb, hb₂⟩
  by_cases h1 : posUpperBdry ρ a₂ ≤ b₁
  · exact rectVolOn_corrAnd_pos_of_above hρ₀ hρ₁.le ha₁_oo.1 ha ha₂_oo.2
      hb₁_oo.1 hb hb₂_oo.2 h1
  · by_cases h2 : b₂ ≤ posLowerBdry ρ a₁
    · have h2' : posUpperBdry ρ b₂ ≤ a₁ := by
        have hm := (strictMonoOn_posUpperBdry hρ₀).monotoneOn
          (Ioo_subset_Icc_self hb₂_oo) (posLowerBdry_mem_Icc hρ₀ (Ioo_subset_Icc_self ha₁_oo)) h2
        rwa [posUpperBdry_posLowerBdry hρ₀ (Ioo_subset_Icc_self ha₁_oo)] at hm
      rw [← rectVolOn_swap]
      have hcomm : (fun y x ↦ corrAnd ρ x y) = corrAnd ρ := by
        ext y x; exact corrAnd_comm ρ x y
      rw [hcomm]
      exact rectVolOn_corrAnd_pos_of_above hρ₀ hρ₁.le hb₁_oo.1 hb hb₂_oo.2
        ha₁_oo.1 ha ha₂_oo.2 h2'
    · by_cases h3 : b₂ ≤ posUpperBdry ρ a₁ ∧ posLowerBdry ρ a₂ ≤ b₁
      · exact rectVolOn_corrAnd_pos_of_inside_lens hρ₀ ha₁_oo.1 ha ha₂_oo.2
          hb₁_oo.1 hb hb₂_oo.2 h3.2 h3.1
      · push Not at h1 h2 h3
        rcases lt_or_ge (posUpperBdry ρ a₁) b₂ with hup | hup
        · have hgap := gap_le_posUpperBdry_sub hρ₀ hρ₁.le hε₀ ha₁_eps
          have ha₂b₁ : a₂ < b₁ := by linarith
          exact rectVolOn_corrAnd_pos_of_crossing_upper hρ₀ hρ₁ ha₁_oo.1 ha ha₂b₁
            hb hb₂_oo.2 h1 hup
        · have hlo : b₁ < posLowerBdry ρ a₂ := h3 hup
          have hgap := gap_le_sub_posLowerBdry hρ₀ hρ₁.le hε₀ ha₂_eps
          have hb₂a₁ : b₂ < a₁ := by linarith
          have hcross₁ : a₁ < posUpperBdry ρ b₂ := by
            have hm := (strictMonoOn_posUpperBdry hρ₀)
              (posLowerBdry_mem_Icc hρ₀ (Ioo_subset_Icc_self ha₁_oo))
              (Ioo_subset_Icc_self hb₂_oo) h2
            rwa [posUpperBdry_posLowerBdry hρ₀ (Ioo_subset_Icc_self ha₁_oo)] at hm
          have hcross₂ : posUpperBdry ρ b₁ < a₂ := by
            have hm := (strictMonoOn_posUpperBdry hρ₀)
              (Ioo_subset_Icc_self hb₁_oo)
              (posLowerBdry_mem_Icc hρ₀ (Ioo_subset_Icc_self ha₂_oo)) hlo
            rwa [posUpperBdry_posLowerBdry hρ₀ (Ioo_subset_Icc_self ha₂_oo)] at hm
          rw [← rectVolOn_swap]
          have hcomm : (fun y x ↦ corrAnd ρ x y) = corrAnd ρ := by
            ext y x; exact corrAnd_comm ρ x y
          rw [hcomm]
          exact rectVolOn_corrAnd_pos_of_crossing_upper hρ₀ hρ₁ hb₁_oo.1 hb hb₂a₁
            ha ha₂_oo.2 hcross₁ hcross₂

/-- Parts 5°–6°: for `0 < ρ ≤ 1`, `corrAnd ρ` is two-increasing on `[0, 1]²`. -/
theorem rectVolOn_corrAnd_nonneg_of_pos {ρ a₁ a₂ b₁ b₂ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha : a₁ ≤ a₂) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Icc (0 : ℝ) 1) (hb : b₁ ≤ b₂) (hb₂ : b₂ ∈ Icc (0 : ℝ) 1) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  rcases eq_or_lt_of_le hρ₁ with rfl | hρ_lt
  · rw [rectVolOn_def,
      corrAnd_eq_frechetUpper ha₂ hb₂, corrAnd_eq_frechetUpper ha₂ hb₁,
      corrAnd_eq_frechetUpper ha₁ hb₂, corrAnd_eq_frechetUpper ha₁ hb₁]
    have hvol := Copula.frechetUpper.rectVol_nonneg
      (show (⟨a₁, ha₁⟩ : unitInterval) ≤ ⟨a₂, ha₂⟩ from ha)
      (show (⟨b₁, hb₁⟩ : unitInterval) ≤ ⟨b₂, hb₂⟩ from hb)
    rw [Copula.rectVol_def, Copula.frechetUpper_apply, Copula.frechetUpper_apply,
      Copula.frechetUpper_apply, Copula.frechetUpper_apply] at hvol
    exact hvol
  · refine rectVolOn_nonneg_of_interior_eps (continuousOn_corrAnd ρ) ?_ ha₁ ha ha₂ hb₁ hb hb₂
    intro ε hε₀ _ x₁ x₂ y₁ y₂ hx₁ hx hx₂ hy₁ hy hy₂
    have hδ : 0 < ε ^ 2 * (1 - ρ ^ 2) / 2 := by
      have hρ2 : ρ ^ 2 < 1 := by nlinarith
      positivity
    exact rectVolOn_nonneg_of_uniform_grid hδ
      (fun u₁ u₂ v₁ v₂ hu₁ hu hu₂ hu_diff hv₁ hv hv₂ hv_diff ↦
        rectVolOn_corrAnd_pos_small_box hρ₀ hρ_lt hε₀ hu₁ hu hu₂ hu_diff hv₁ hv hv₂ hv_diff)
      hx₁ hx hx₂ hy₁ hy hy₂

end Papers.arxiv_2301_05507
