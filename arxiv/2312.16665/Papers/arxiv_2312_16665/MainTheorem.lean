module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James D. Currie, Narad Rampersad, "A small
   morphism giving Abelian repetition threshold less than 2", arXiv:2312.16665v1,
   https://arxiv.org/abs/2312.16665v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16665.AbelianPowerPreimage
public import Papers.arxiv_2312_16665.FiniteSearch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Abelian Power Avoidance Bound for `crWord` and `ART(8) < 9 / 5` (`arXiv:2312.16665v1`)

Formalizes the main theorem of Section 6 (`Search result and bound`) and the Introduction threshold
corollary of James D. Currie and Narad Rampersad, *"A small morphism giving Abelian repetition
threshold less than 2"* (`main.tex`, `arXiv:2312.16665v1`):

1. **Main Theorem (`avoidsAbelianPowerAbove_crWord` / `avoidsAbelianPowerGt_crWord`)**:
   combining the verified Section 6 bound `abelianExponent X_1 Y X_2 ≤ 841 / 491` for all Abelian
   factors of `crWord` with `|X_1| ≤ 1000` (`FiniteSearch.lean`) with Corollary 1
   (`avoidsAbelianPowerAbove_crWord_of_bounded` in `AbelianPowerPreimage.lean`) at
   `n = 1000 / 24` and `c = 841 / 491` establishes that `crWord` contains no factor `X_1 Y X_2`
   with `X_1 ~ X_2` and `|X_1 Y X_2| / |X_1 Y| > 876775 / 489527` (and avoids Abelian powers above
   the exact rational value `438808 / 245009`).
2. **Abelian Repetition Threshold on `8` Letters (`abelianRepetitionThreshold_eight_le`,
   `abelianRepetitionThreshold_eight_lt_nine_fifths`,
   `nine_eighths_le_abelianRepetitionThreshold_eight`)**:
   instantiating `List.abelianRepetitionThreshold 8` with `crWord : ℕ → Fin 8` proves
   `9 / 8 ≤ ART(8) ≤ 438808 / 245009 < 876775 / 489527 < 9 / 5` (`1.8`), and hence
   `ART(n) ≤ 876775 / 489527` for all `n ≥ 8`.

## Main declarations

- `Papers.arxiv_2312_16665.avoidsAbelianPowerAbove_crWord_exact`.
- `Papers.arxiv_2312_16665.avoidsAbelianPowerAbove_crWord`.
- `Papers.arxiv_2312_16665.avoidsAbelianPowerGt_crWord`.
- `Papers.arxiv_2312_16665.not_exists_abelianFactor_crWord_gt_main`.
- `Papers.arxiv_2312_16665.abelianRepetitionThreshold_eight_le_exact`.
- `Papers.arxiv_2312_16665.abelianRepetitionThreshold_eight_le`.
- `Papers.arxiv_2312_16665.abelianRepetitionThreshold_eight_lt_nine_fifths`.
- `Papers.arxiv_2312_16665.nine_eighths_le_abelianRepetitionThreshold_eight`.
- `Papers.arxiv_2312_16665.abelianRepetitionThreshold_le_of_eight_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.16665v1`):
- Section 6 (`Search result and bound`), Theorem 1:
  `avoidsAbelianPowerAbove_crWord`, `avoidsAbelianPowerGt_crWord`,
  `not_exists_abelianFactor_crWord_gt_main`, `avoidsAbelianPowerAbove_crWord_exact`.
- Abstract and Section 1 (`Introduction`), `ART(8) < 1.8`:
  `abelianRepetitionThreshold_eight_le`, `abelianRepetitionThreshold_eight_lt_nine_fifths`,
  `nine_eighths_le_abelianRepetitionThreshold_eight`,
  `abelianRepetitionThreshold_le_of_eight_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16665

section MainBound

/-- Exact evaluation of Corollary 1 on `crWord` at `n = 1000 / 24` and `c = 841 / 491`: `crWord`
avoids Abelian powers above `438808 / 245009`. -/
theorem avoidsAbelianPowerAbove_crWord_exact :
    List.AvoidsAbelianPowerAbove crWord (438808 / 245009) := by
  have hn : (1 : ℝ) < (1000 / 24 : ℝ) := by norm_num
  have hbase : ∀ x₁ y x₂ : List (Fin 8),
      List.IsFactorOfInf (x₁ ++ y ++ x₂) crWord → List.IsAbelianFactor x₁ y x₂ →
      (x₁.length : ℝ) ≤ 24 * (1000 / 24 : ℝ) → List.abelianExponent x₁ y x₂ ≤ 841 / 491 := by
    intro x₁ y x₂ hfac hab hle
    have h1000_r : (x₁.length : ℝ) ≤ (1000 : ℕ) := by norm_num at hle ⊢; exact hle
    exact abelianExponent_le_crWord_of_le_1000 hfac hab (Nat.cast_le.mp h1000_r)
  have hav := avoidsAbelianPowerAbove_crWord_of_bounded hn hbase (by norm_num)
  have hval : (841 / 491 : ℝ) + (3 / (1000 / 24 : ℝ)) /
      (1 - ((1000 / 24 : ℝ) + 1) / (13 * (1000 / 24 : ℝ))) = 438808 / 245009 := by norm_num
  rwa [hval] at hav

/-- Main Theorem of `arXiv:2312.16665v1`: `crWord` avoids Abelian powers above `876775 / 489527`. -/
theorem avoidsAbelianPowerAbove_crWord :
    List.AvoidsAbelianPowerAbove crWord (876775 / 489527) :=
  avoidsAbelianPowerAbove_crWord_exact.mono (by norm_num)

/-- Strict-inequality formulation of the Main Theorem: `crWord` avoids Abelian powers strictly
greater than `876775 / 489527`. -/
theorem avoidsAbelianPowerGt_crWord :
    List.AvoidsAbelianPowerGt crWord (876775 / 489527) :=
  List.avoidsAbelianPowerGt_iff_above.mpr avoidsAbelianPowerAbove_crWord

/-- Explicit factor-negation statement of Theorem 1 in Section 6: `crWord` contains no factor
`X_1 ++ Y ++ X_2` with `X_1.IsAnagram X_2` and `abelianExponent X_1 Y X_2 > 876775 / 489527`. -/
theorem not_exists_abelianFactor_crWord_gt_main :
    ¬ ∃ X₁ Y X₂ : List (Fin 8),
        List.IsFactorOfInf (X₁ ++ Y ++ X₂) crWord ∧
        X₁.IsAnagram X₂ ∧
        (876775 / 489527 : ℝ) < List.abelianExponent X₁ Y X₂ := by
  rintro ⟨X₁, Y, X₂, hfac, hAna, hgt⟩
  have hXY_pos : 0 < X₁.length + Y.length := by
    by_contra h0
    have hXY_eq0 : X₁.length + Y.length = 0 := by omega
    rw [List.abelianExponent_def, hXY_eq0, Nat.cast_zero, div_zero] at hgt
    linarith
  have hX₁_pos : 0 < X₁.length := by
    by_contra h0
    have hX₁_eq0 : X₁.length = 0 := by omega
    have hX₂_eq0 : X₂.length = 0 := hAna.length_eq.symm.trans hX₁_eq0
    have hexp_one : List.abelianExponent X₁ Y X₂ = 1 := by
      rw [List.abelianExponent_def, hX₁_eq0, hX₂_eq0, Nat.zero_add, Nat.add_zero, div_self]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hexp_one] at hgt
    linarith
  exact avoidsAbelianPowerGt_crWord.not_lt_of_isAbelianFactor hfac ⟨hAna, hX₁_pos⟩ hgt

/-- Sharp rational upper bound on the 8-letter Abelian repetition threshold:
`ART(8) ≤ 438808 / 245009`. -/
theorem abelianRepetitionThreshold_eight_le_exact :
    List.abelianRepetitionThreshold 8 ≤ 438808 / 245009 :=
  List.abelianRepetitionThreshold_le_of_avoidsAbelianPowerAbove avoidsAbelianPowerAbove_crWord_exact

/-- Upper bound `ART(8) ≤ 876775 / 489527` on the 8-letter Abelian repetition threshold. -/
theorem abelianRepetitionThreshold_eight_le :
    List.abelianRepetitionThreshold 8 ≤ 876775 / 489527 :=
  List.abelianRepetitionThreshold_le_of_avoidsAbelianPowerAbove avoidsAbelianPowerAbove_crWord

/-- Headline threshold inequality from the Abstract and Introduction: the Abelian repetition
threshold on an 8-letter alphabet is strictly less than `9 / 5` (`1.8`). -/
theorem abelianRepetitionThreshold_eight_lt_nine_fifths :
    List.abelianRepetitionThreshold 8 < 9 / 5 :=
  lt_of_le_of_lt abelianRepetitionThreshold_eight_le (by norm_num)

/-- Pigeonhole lower bound on the 8-letter Abelian repetition threshold: `9 / 8 ≤ ART(8)`. -/
theorem nine_eighths_le_abelianRepetitionThreshold_eight :
    (9 / 8 : ℝ) ≤ List.abelianRepetitionThreshold 8 := by
  have hle := List.one_add_inv_le_abelianRepetitionThreshold (n := 8)
    ⟨876775 / 489527, crWord, avoidsAbelianPowerAbove_crWord⟩
  linarith

/-- For every alphabet size `n ≥ 8`, `ART(n) ≤ 876775 / 489527`. -/
theorem abelianRepetitionThreshold_le_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    List.abelianRepetitionThreshold n ≤ 876775 / 489527 :=
  (List.abelianRepetitionThreshold_anti hn
    ⟨876775 / 489527, crWord, avoidsAbelianPowerAbove_crWord⟩).trans
    abelianRepetitionThreshold_eight_le

end MainBound

end Papers.arxiv_2312_16665
