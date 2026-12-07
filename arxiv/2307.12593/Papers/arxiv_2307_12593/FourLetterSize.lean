module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v2),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_12593.BlackburnOptimal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Size and Count of Four-Letter Non-Overlapping Codes

This module formalizes Theorem 6 (`\label{theorem:fourletter}`, `lines 930–983`) and Theorem 7
(`\label{theorem:fourletter_n}`, `lines 985–996`) of Stanovnik, Moškon, and Mraz
(`arXiv:2307.12593v2`), establishing the exact maximum size `S(q, 4) = [3q / 4]^3 (q - [3q / 4])`
and exact number of maximum codes `N(q, 4)` for all `q ≥ 2`.

## Main declarations

- `Papers.arxiv_2307_12593.roundHalfDownThreeQuarter`: rounding half down `[3q / 4]`.
- `Papers.arxiv_2307_12593.maxNonOverlappingSize_four`: Theorem 6 (`S(q, 4)`).
- `Papers.arxiv_2307_12593.numMaximumNonOverlappingCodes_four_of_three_le`,
  `Papers.arxiv_2307_12593.numMaximumNonOverlappingCodes_two_four`: Theorem 7 (`N(q, 4)`).

## Source correspondence

- `main.tex`:
  - Theorem 6 (`lines 930–983`) — `maxNonOverlappingSize_four`.
  - Theorem 7 (`lines 985–996`) —
    `numMaximumNonOverlappingCodes_four_of_three_le`, `numMaximumNonOverlappingCodes_two_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords IsNonOverlappingCode isNonOverlappingCode_empty
  IsMaximalNonOverlappingCode IsMaximumNonOverlappingCode
  isMaximumNonOverlappingCode_iff_card_eq nonOverlappingCodes mem_nonOverlappingCodes_iff
  maxNonOverlappingSize maxNonOverlappingSize_def card_le_maxNonOverlappingSize
  numMaximumNonOverlappingCodes numMaximumNonOverlappingCodes_def
  wordConcat mem_wordConcat_iff card_wordConcat_of_length_eq wordSetPow
  isNonOverlappingCode_blackburnCode card_blackburnCode_top)

section FourLetterSizeAndCount

private lemma exists_maximal_superset_isNonOverlappingCode {q n : ℕ}
    {Y : Finset (List (Fin q))} (hY : IsNonOverlappingCode n Y) :
    ∃ C : Finset (List (Fin q)), Y ⊆ C ∧ IsMaximalNonOverlappingCode n C := by
  let S := (nonOverlappingCodes q n).filter (Y ⊆ ·)
  have hYS : Y ∈ S := Finset.mem_filter.mpr ⟨mem_nonOverlappingCodes_iff.mpr hY, le_rfl⟩
  obtain ⟨C, hCS, hCmax⟩ := Finset.exists_max_image S Finset.card ⟨Y, hYS⟩
  rcases Finset.mem_filter.mp hCS with ⟨hCno, hYC⟩
  refine ⟨C, hYC, mem_nonOverlappingCodes_iff.mp hCno, fun Z hZ hCZ ↦ ?_⟩
  have hZS : Z ∈ S :=
    Finset.mem_filter.mpr ⟨mem_nonOverlappingCodes_iff.mpr hZ, hYC.trans hCZ⟩
  exact (Finset.eq_of_subset_of_card_le hCZ (hCmax Z hZS)).symm

/-- Rounding `[3q / 4]` to the nearest natural number that rounds half down (`Theorem 6`,
`lines 931–933`): `[3q / 4] = (3q + 1) / 4`. -/
def roundHalfDownThreeQuarter (q : ℕ) : ℕ :=
  (3 * q + 1) / 4

private lemma eight_q_pow4_le_81_opt {q : ℕ} (hq : 3 ≤ q) :
    let m := roundHalfDownThreeQuarter q
    8 * (q : ℤ) ^ 4 ≤ 81 * ((m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ))) := by
  set m := roundHalfDownThreeQuarter q
  have hmod := Nat.div_add_mod (3 * q + 1) 4
  have hrem : (3 * q + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
  set r := (3 * q + 1) % 4
  have h4m : 4 * (m : ℤ) + (r : ℤ) = 3 * (q : ℤ) + 1 := by
    dsimp [m, roundHalfDownThreeQuarter]
    exact_mod_cast hmod
  interval_cases r <;> norm_num at h4m
  · have hq4 : 4 ≤ q := by omega
    have hqm : 4 * (m : ℤ) = 3 * (q : ℤ) + 1 := by linarith
    set d : ℤ := (q : ℤ) - 4
    have hd : 0 ≤ d := by
      have : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq4
      linarith
    have hq_eq : (q : ℤ) = d + 4 := by ring
    have hid : 256 * (81 * ((m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ))) - 8 * (q : ℤ) ^ 4) =
        81 * (4 * (m : ℤ)) ^ 3 * (4 * (q : ℤ) - 4 * (m : ℤ)) - 2048 * (q : ℤ) ^ 4 := by ring
    rw [hqm] at hid
    have hid2 : 81 * (3 * (q : ℤ) + 1) ^ 3 * (4 * (q : ℤ) - (3 * (q : ℤ) + 1)) -
        2048 * (q : ℤ) ^ 4 =
        139 * d ^ 4 + 2224 * d ^ 3 + 11886 * d ^ 2 + 23272 * d + 9583 := by
      rw [hq_eq]; ring
    have hnn : 0 ≤ 139 * d ^ 4 + 2224 * d ^ 3 + 11886 * d ^ 2 + 23272 * d + 9583 := by positivity
    linarith
  · have hqm : 4 * (m : ℤ) = 3 * (q : ℤ) := by linarith
    have hid : 256 * (81 * ((m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ))) - 8 * (q : ℤ) ^ 4) =
        81 * (4 * (m : ℤ)) ^ 3 * (4 * (q : ℤ) - 4 * (m : ℤ)) - 2048 * (q : ℤ) ^ 4 := by ring
    rw [hqm] at hid
    have hq4_nn : 0 ≤ (q : ℤ) ^ 4 := by positivity
    linarith [show 81 * (3 * (q : ℤ)) ^ 3 * (4 * (q : ℤ) - 3 * (q : ℤ)) - 2048 * (q : ℤ) ^ 4 =
      139 * (q : ℤ) ^ 4 by ring]
  · have hqm : 4 * (m : ℤ) = 3 * (q : ℤ) - 1 := by linarith
    set d : ℤ := (q : ℤ) - 3
    have hd : 0 ≤ d := by
      have : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      linarith
    have hq_eq : (q : ℤ) = d + 3 := by ring
    have hid : 256 * (81 * ((m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ))) - 8 * (q : ℤ) ^ 4) =
        81 * (4 * (m : ℤ)) ^ 3 * (4 * (q : ℤ) - 4 * (m : ℤ)) - 2048 * (q : ℤ) ^ 4 := by ring
    rw [hqm] at hid
    have hid2 : 81 * (3 * (q : ℤ) - 1) ^ 3 * (4 * (q : ℤ) - (3 * (q : ℤ) - 1)) -
        2048 * (q : ℤ) ^ 4 =
        139 * d ^ 4 + 1668 * d ^ 3 + 6048 * d ^ 2 + 6912 * d := by
      rw [hq_eq]; ring
    have hnn : 0 ≤ 139 * d ^ 4 + 1668 * d ^ 3 + 6048 * d ^ 2 + 6912 * d := by positivity
    linarith
  · have hq6 : 6 ≤ q := by omega
    have hqm : 4 * (m : ℤ) = 3 * (q : ℤ) - 2 := by linarith
    set d : ℤ := (q : ℤ) - 6
    have hd : 0 ≤ d := by
      have : (6 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6
      linarith
    have hq_eq : (q : ℤ) = d + 6 := by ring
    have hid : 256 * (81 * ((m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ))) - 8 * (q : ℤ) ^ 4) =
        81 * (4 * (m : ℤ)) ^ 3 * (4 * (q : ℤ) - 4 * (m : ℤ)) - 2048 * (q : ℤ) ^ 4 := by ring
    rw [hqm] at hid
    have hid2 : 81 * (3 * (q : ℤ) - 2) ^ 3 * (4 * (q : ℤ) - (3 * (q : ℤ) - 2)) -
        2048 * (q : ℤ) ^ 4 =
        139 * d ^ 4 + 3336 * d ^ 3 + 24192 * d ^ 2 + 55296 * d := by
      rw [hq_eq]; ring
    have hnn : 0 ≤ 139 * d ^ 4 + 3336 * d ^ 3 + 24192 * d ^ 2 + 55296 * d := by positivity
    linarith

private lemma fourLetter_sqn_bound {q x₁ y₁ x₂ y₂ x₃ y₃ : ℕ}
    (h1 : x₁ + y₁ = q) (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁)
    (h2 : x₂ + y₂ = x₁ * y₁) (h3 : x₃ + y₃ = x₁ * y₂ + x₂ * y₁) :
    x₁ * y₃ + x₂ * y₂ + x₃ * y₁ ≤
      (roundHalfDownThreeQuarter q) ^ 3 * (q - roundHalfDownThreeQuarter q) := by
  suffices hsymm : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
      a₁ + b₁ = q → 1 ≤ a₁ → a₁ ≤ b₁ →
      a₂ + b₂ = a₁ * b₁ → a₃ + b₃ = a₁ * b₂ + a₂ * b₁ →
      a₁ * b₃ + a₂ * b₂ + a₃ * b₁ ≤
        (roundHalfDownThreeQuarter q) ^ 3 * (q - roundHalfDownThreeQuarter q) by
    rcases le_or_gt x₁ y₁ with hle | hgt
    · exact hsymm x₁ y₁ x₂ y₂ x₃ y₃ h1 hx₁ hle h2 h3
    · have hswap : x₁ * y₃ + x₂ * y₂ + x₃ * y₁ = y₁ * x₃ + y₂ * x₂ + y₃ * x₁ := by ring
      rw [hswap]
      exact hsymm y₁ x₁ y₂ x₂ y₃ x₃ (by omega) hy₁ (by omega)
        (by rw [Nat.add_comm y₂ x₂, h2]; ring)
        (by rw [Nat.add_comm y₃ x₃, h3]; ring)
  intro a₁ b₁ a₂ b₂ a₃ b₃ h1 ha₁ ha₁b₁ h2 h3
  set m := roundHalfDownThreeQuarter q
  have hobj_le : a₁ * b₃ + a₂ * b₂ + a₃ * b₁ ≤ a₂ * b₂ + b₁ * (a₁ * b₂ + a₂ * b₁) := by
    have h1' : a₁ * b₃ + a₃ * b₁ ≤ b₁ * (a₃ + b₃) := by
      have hm : a₁ * b₃ ≤ b₁ * b₃ := Nat.mul_le_mul_right b₃ ha₁b₁
      linarith [show b₁ * (a₃ + b₃) = b₁ * b₃ + a₃ * b₁ by ring]
    rw [h3] at h1'
    linarith
  have hquad_id : (a₂ * b₂ + b₁ * (a₁ * b₂ + a₂ * b₁) : ℤ) =
      (a₂ : ℤ) * ((b₁ : ℤ) ^ 2 - (a₂ : ℤ)) + (a₁ : ℤ) ^ 2 * (b₁ : ℤ) ^ 2 := by
    have hb₂ : (b₂ : ℤ) = (a₁ : ℤ) * (b₁ : ℤ) - (a₂ : ℤ) := by
      have : (a₂ : ℤ) + (b₂ : ℤ) = (a₁ : ℤ) * (b₁ : ℤ) := by exact_mod_cast h2
      linarith
    rw [hb₂]; ring
  by_cases hb₁_le : b₁ ≤ 2 * a₁
  · have h4obj : 4 * (a₂ * b₂ + b₁ * (a₁ * b₂ + a₂ * b₁) : ℤ) ≤
        (b₁ : ℤ) ^ 4 + 4 * (a₁ : ℤ) ^ 2 * (b₁ : ℤ) ^ 2 := by
      rw [hquad_id]
      have hsq : 0 ≤ (2 * (a₂ : ℤ) - (b₁ : ℤ) ^ 2) ^ 2 := sq_nonneg _
      linarith [show 4 * ((a₂ : ℤ) * ((b₁ : ℤ) ^ 2 - (a₂ : ℤ)) +
        (a₁ : ℤ) ^ 2 * (b₁ : ℤ) ^ 2) =
        (b₁ : ℤ) ^ 4 + 4 * (a₁ : ℤ) ^ 2 * (b₁ : ℤ) ^ 2 -
          (2 * (a₂ : ℤ) - (b₁ : ℤ) ^ 2) ^ 2 by ring]
    have h81 : 81 * ((b₁ : ℤ) ^ 4 + 4 * (a₁ : ℤ) ^ 2 * (b₁ : ℤ) ^ 2) ≤ 32 * (q : ℤ) ^ 4 := by
      have ha₁_z : (a₁ : ℤ) = (q : ℤ) - (b₁ : ℤ) := by
        have : (a₁ : ℤ) + (b₁ : ℤ) = (q : ℤ) := by exact_mod_cast h1
        linarith
      rw [ha₁_z]
      have h3b : 0 ≤ 2 * (q : ℤ) - 3 * (b₁ : ℤ) := by
        have : (b₁ : ℤ) ≤ 2 * (a₁ : ℤ) := by exact_mod_cast hb₁_le
        linarith
      have h80q : 0 ≤ 80 * (q : ℤ) - 27 * (b₁ : ℤ) := by linarith
      have hsos : 5 * (32 * (q : ℤ) ^ 4 -
          81 * ((b₁ : ℤ) ^ 4 + 4 * ((q : ℤ) - (b₁ : ℤ)) ^ 2 * (b₁ : ℤ) ^ 2)) =
          (2 * (q : ℤ) - 3 * (b₁ : ℤ)) *
            (3 * (b₁ : ℤ) * (15 * (b₁ : ℤ) - 7 * (q : ℤ)) ^ 2 +
              (q : ℤ) ^ 2 * (80 * (q : ℤ) - 27 * (b₁ : ℤ))) := by ring
      have hb₁_nn : (0 : ℤ) ≤ (b₁ : ℤ) := by positivity
      have hsq : 0 ≤ 3 * (b₁ : ℤ) * (15 * (b₁ : ℤ) - 7 * (q : ℤ)) ^ 2 +
          (q : ℤ) ^ 2 * (80 * (q : ℤ) - 27 * (b₁ : ℤ)) :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb₁_nn) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) h80q)
      linarith [mul_nonneg h3b hsq]
    rcases eq_or_lt_of_le (show 2 ≤ q by omega) with rfl | hq2_lt
    · have : a₁ = 1 ∧ b₁ = 1 := by omega
      rcases this with ⟨rfl, rfl⟩
      have ha₂ : a₂ ≤ 1 := by omega
      interval_cases a₂ <;> simp_all [m, roundHalfDownThreeQuarter]
    · have hpoly : 8 * (q : ℤ) ^ 4 ≤ 81 * ((m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ))) :=
        eight_q_pow4_le_81_opt hq2_lt
      have hfin : (a₁ * b₃ + a₂ * b₂ + a₃ * b₁ : ℤ) ≤
          (m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ)) := by
        have hobj_z : (a₁ * b₃ + a₂ * b₂ + a₃ * b₁ : ℤ) ≤
            (a₂ * b₂ + b₁ * (a₁ * b₂ + a₂ * b₁) : ℤ) := by exact_mod_cast hobj_le
        linarith
      have hm_le_q : m ≤ q := by dsimp [m, roundHalfDownThreeQuarter]; omega
      have hsub_z : ((m ^ 3 * (q - m) : ℕ) : ℤ) = (m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm_le_q]
      exact_mod_cast (hsub_z ▸ hfin)
  · have ha₂_le : a₂ ≤ a₁ * b₁ := by omega
    have hmon : (a₂ : ℤ) * ((b₁ : ℤ) ^ 2 - (a₂ : ℤ)) ≤
        ((a₁ : ℤ) * (b₁ : ℤ)) * ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) * (b₁ : ℤ)) := by
      have ha₂_z : (a₂ : ℤ) ≤ (a₁ : ℤ) * (b₁ : ℤ) := by exact_mod_cast ha₂_le
      have hb₁_z : 2 * (a₁ : ℤ) + 1 ≤ (b₁ : ℤ) := by exact_mod_cast (show 2 * a₁ + 1 ≤ b₁ by omega)
      have hb₁_nn : (0 : ℤ) ≤ (b₁ : ℤ) := by positivity
      have hnonneg1 : 0 ≤ (a₁ : ℤ) * (b₁ : ℤ) - (a₂ : ℤ) := by linarith
      have h2prod : 2 * ((a₁ : ℤ) * (b₁ : ℤ)) ≤ (b₁ : ℤ) ^ 2 := by
        nlinarith only [hb₁_z, hb₁_nn]
      have hnonneg2 : 0 ≤ (b₁ : ℤ) ^ 2 - (a₁ : ℤ) * (b₁ : ℤ) - (a₂ : ℤ) := by
        linarith only [ha₂_z, h2prod]
      have hid : ((a₁ : ℤ) * (b₁ : ℤ)) * ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) * (b₁ : ℤ)) -
          (a₂ : ℤ) * ((b₁ : ℤ) ^ 2 - (a₂ : ℤ)) =
          ((a₁ : ℤ) * (b₁ : ℤ) - (a₂ : ℤ)) *
            ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) * (b₁ : ℤ) - (a₂ : ℤ)) := by ring
      linarith [mul_nonneg hnonneg1 hnonneg2]
    have hle_blackburn : a₁ * b₃ + a₂ * b₂ + a₃ * b₁ ≤ blackburnMaxFunc q 4 b₁ := by
      have hobj_z : (a₁ * b₃ + a₂ * b₂ + a₃ * b₁ : ℤ) ≤
          (a₂ * b₂ + b₁ * (a₁ * b₂ + a₂ * b₁) : ℤ) := by exact_mod_cast hobj_le
      rw [hquad_id] at hobj_z
      have h1_z : (a₁ : ℤ) * (b₁ : ℤ) ^ 3 = (((q - b₁) * b₁ ^ 3 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : b₁ ≤ q)]
        have ha₁_z : (a₁ : ℤ) = (q : ℤ) - (b₁ : ℤ) := by
          have : (a₁ : ℤ) + (b₁ : ℤ) = (q : ℤ) := by exact_mod_cast h1
          linarith
        rw [ha₁_z]
      have hcomb : (a₁ * b₃ + a₂ * b₂ + a₃ * b₁ : ℤ) ≤ (a₁ : ℤ) * (b₁ : ℤ) ^ 3 := by
        have : (a₁ : ℤ) * (b₁ : ℤ) * ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) * (b₁ : ℤ)) +
            (a₁ : ℤ) ^ 2 * (b₁ : ℤ) ^ 2 = (a₁ : ℤ) * (b₁ : ℤ) ^ 3 := by ring
        linarith [hobj_z, hmon]
      have hnat : a₁ * b₃ + a₂ * b₂ + a₃ * b₁ ≤ (q - b₁) * b₁ ^ 3 := by
        exact_mod_cast (h1_z ▸ hcomb)
      rw [blackburnMaxFunc_def, show 4 - 1 = 3 by decide]
      exact hnat
    have hq2 : 2 ≤ q := by omega
    have hb₁_mem : b₁ ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hopt := blackburnMaxFunc_optimal_cases hq2 (n := 4) (by decide)
    have hmod_cases : 4 ∣ q ∨ 3 * q % 4 = 3 ∨ 3 * q % 4 ≤ 2 := by omega
    have hm_eq_cases : blackburnMaxFunc q 4 b₁ ≤ blackburnMaxFunc q 4 m := by
      rcases hmod_cases with hdvd | hmod3 | hmod2
      · have hval : (4 - 1) * q / 4 = m := by
          dsimp [m, roundHalfDownThreeQuarter]
          rcases hdvd with ⟨k, rfl⟩
          omega
        rw [← hval]
        exact hopt.1 hdvd b₁ hb₁_mem
      · have hval : ((4 - 1) * q + 4 - 1) / 4 = m := by
          dsimp [m, roundHalfDownThreeQuarter]; omega
        rw [← hval]
        exact hopt.2.1 (by simpa using hmod3) b₁ hb₁_mem
      · have hval : (4 - 1) * q / 4 = m := by
          have hdiv1 := Nat.div_add_mod (3 * q) 4
          have hdiv2 := Nat.div_add_mod (3 * q + 1) 4
          dsimp [m, roundHalfDownThreeQuarter]
          omega
        rw [← hval]
        exact hopt.2.2 (by simpa using hmod2) b₁ hb₁_mem
    have hres := hle_blackburn.trans hm_eq_cases
    rw [blackburnMaxFunc_def, show 4 - 1 = 3 by decide, Nat.mul_comm (q - m)] at hres
    exact hres

/-- Theorem 6 (`\label{theorem:fourletter}`, `lines 930–983`):
the maximum size `S(q, 4)` of a four-letter `q`-ary non-overlapping code equals
`[3q / 4]^3 (q - [3q / 4])`, where `[x]` rounds half down. -/
theorem maxNonOverlappingSize_four (q : ℕ) :
    maxNonOverlappingSize q 4 =
      (roundHalfDownThreeQuarter q) ^ 3 * (q - roundHalfDownThreeQuarter q) := by
  by_cases hq2 : q < 2
  · interval_cases q
    · have hemp : nonOverlappingCodes 0 4 = {∅} := by
        ext X
        simp only [mem_nonOverlappingCodes_iff, Finset.mem_singleton]
        constructor
        · intro hX
          ext w
          simp only [Finset.notMem_empty, iff_false]
          intro hw
          have hlen := hX.1 w hw
          cases w with
          | nil => simp at hlen
          | cons a _ => exact Fin.elim0 a
        · rintro rfl; exact isNonOverlappingCode_empty 4
      rw [maxNonOverlappingSize_def, hemp]
      simp [roundHalfDownThreeQuarter]
    · have hsub : nonOverlappingCodes 1 4 = {∅} := by
        ext X
        simp only [mem_nonOverlappingCodes_iff, Finset.mem_singleton]
        constructor
        · intro hX
          ext w
          simp only [Finset.notMem_empty, iff_false]
          intro hw
          have hlen := hX.1 w hw
          have hno := hX.2 w hw w hw 1 (by rw [hlen]; decide)
          have h1 : w.drop (w.length - 1) = [0] := by
            cases w with
            | nil => simp at hlen
            | cons a0 w1 =>
              cases w1 with
              | nil => simp at hlen
              | cons a1 w2 =>
                cases w2 with
                | nil => simp at hlen
                | cons a2 w3 =>
                  cases w3 with
                  | nil => simp at hlen
                  | cons a3 w4 =>
                    cases w4 with
                    | cons _ _ => simp at hlen
                    | nil => fin_cases a3; rfl
          have h2 : w.take 1 = [0] := by
            cases w with
            | nil => simp at hlen
            | cons a0 w1 => fin_cases a0; rfl
          exact hno.1 (h1.trans h2.symm)
        · rintro rfl; exact isNonOverlappingCode_empty 4
      rw [maxNonOverlappingSize_def, hsub]
      simp [roundHalfDownThreeQuarter]
  · push Not at hq2
    set m := roundHalfDownThreeQuarter q
    have hm1 : 1 ≤ m := by dsimp [m, roundHalfDownThreeQuarter]; omega
    have hmq : m ≤ q - 1 := by dsimp [m, roundHalfDownThreeQuarter]; omega
    apply le_antisymm
    · refine Finset.sup_le fun Y hY ↦ ?_
      have hYno := mem_nonOverlappingCodes_iff.mp hY
      obtain ⟨C, hCY, hCmax⟩ := exists_maximal_superset_isNonOverlappingCode hYno
      obtain ⟨L, R, hLR, rfl⟩ :=
        IsMaximalNonOverlappingCode.inFimmelClass (by decide) (by simpa using hq2) hCmax
      have hcard_le : Y.card ≤ (fimmelCode 4 L R).card := Finset.card_le_card hCY
      rw [card_fimmelCode hLR] at hcard_le
      have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at hcard_le
      simp only [Nat.reduceSubDiff] at hcard_le
      have h1 : (L 1).card + (R 1).card = q := by
        rw [← Finset.card_union_of_disjoint hLR.2.1.2.1, hLR.2.1.1,
          List.card_wordsOfLength, pow_one, Fintype.card_fin]
      have h2 : (L 2).card + (R 2).card = (L 1).card * (R 1).card := by
        have h := hLR.2.2 2 (by decide)
        have hI : Finset.Icc 1 (2 - 1) = {1} := by decide
        simp only [hI, Finset.singleton_biUnion, Nat.reduceSubDiff] at h
        rw [← Finset.card_union_of_disjoint h.2, h.1,
          card_wordConcat_of_length_eq (fun l hl ↦ length_eq_of_mem_left hLR le_rfl (by decide) hl)]
      have h3 : (L 3).card + (R 3).card = (L 1).card * (R 2).card + (L 2).card * (R 1).card := by
        have h := hLR.2.2 3 (by decide)
        have hI : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
        simp only [hI, Finset.biUnion_insert, Finset.singleton_biUnion, Nat.reduceSubDiff] at h
        rw [← Finset.card_union_of_disjoint h.2, h.1, Finset.card_union_of_disjoint]
        · rw [card_wordConcat_of_length_eq
                (fun l hl ↦ length_eq_of_mem_left hLR le_rfl (by decide) hl),
            card_wordConcat_of_length_eq
                (fun l hl ↦ length_eq_of_mem_left hLR (by decide) (by decide) hl)]
        · rw [Finset.disjoint_left]
          intro w hw1 hw2
          rcases mem_wordConcat_iff.mp hw1 with ⟨a1, ha1, w', hw', rfl⟩
          rcases mem_wordConcat_iff.mp hw2 with ⟨a2, ha2, b2, _, heq⟩
          have h2_eq := (hLR.2.2 2 (by decide)).1
          have hI2 : Finset.Icc 1 (2 - 1) = {1} := by decide
          simp only [hI2, Finset.singleton_biUnion, Nat.reduceSubDiff] at h2_eq
          have ha2' : a2 ∈ wordConcat (L 1) (R 1) := h2_eq ▸ Finset.mem_union_left _ ha2
          have hw'' : w' ∈ wordConcat (L 1) (R 1) := h2_eq ▸ Finset.mem_union_right _ hw'
          rcases mem_wordConcat_iff.mp ha2' with ⟨l', hl', r', hr', rfl⟩
          rcases mem_wordConcat_iff.mp hw'' with ⟨l'', hl'', r'', _, rfl⟩
          have ha1len := length_eq_of_mem_left hLR le_rfl (by decide) ha1
          have hl'len := length_eq_of_mem_left hLR le_rfl (by decide) hl'
          have hr'len := length_eq_of_mem_right hLR le_rfl (by decide) hr'
          have hl''len := length_eq_of_mem_left hLR le_rfl (by decide) hl''
          have h2len : (l' ++ r').length = 2 := by simp [hl'len, hr'len]
          have h2len' : (a1 ++ l'').length = 2 := by simp [ha1len, hl''len]
          have heq' : (l' ++ r') ++ b2 = (a1 ++ l'') ++ r'' := by
            simpa only [List.append_assoc] using heq
          have htake2 := congrArg (List.take 2) heq'
          conv_lhs at htake2 => rw [← h2len, List.take_left]
          conv_rhs at htake2 => rw [← h2len', List.take_left]
          have hdrop1 := congrArg (List.drop 1) htake2
          conv_lhs at hdrop1 => rw [← hl'len, List.drop_left]
          conv_rhs at hdrop1 => rw [← ha1len, List.drop_left]
          exact Finset.disjoint_left.mp hLR.2.1.2.1 hl'' (hdrop1 ▸ hr')
      have hbound : (L 1).card * (R 3).card + (L 2).card * (R 2).card +
          (L 3).card * (R 1).card ≤ m ^ 3 * (q - m) :=
        fourLetter_sqn_bound h1 (Finset.card_pos.mpr hLR.2.1.2.2.1)
          (Finset.card_pos.mpr hLR.2.1.2.2.2) h2 h3
      omega
    · obtain ⟨I, hIsub, hIcard⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
          (by simp; omega : m ≤ (Finset.univ : Finset (Fin q)).card)
      set J := (Finset.univ : Finset (Fin q)) \ I
      have hJcard : J.card = q - m := by
        rw [Finset.card_sdiff_of_subset hIsub, Finset.card_univ, Fintype.card_fin, hIcard]
      set S := wordSetPow (I.image fun a ↦ [a]) 3
      have hS_spec : ∀ s ∈ S, s.length = 3 ∧ ∀ a ∈ s, a ∈ I := by
        intro s hs
        simp only [S, List.wordSetPow_succ, List.wordSetPow_zero, mem_wordConcat_iff,
          Finset.mem_image] at hs
        rcases hs with
          ⟨_, ⟨a1, ha1, rfl⟩, _, ⟨_, ⟨a2, ha2, rfl⟩, _, ⟨_, ⟨a3, ha3, rfl⟩, _, hnil, rfl⟩, rfl⟩,
            rfl⟩
        rw [Finset.mem_singleton] at hnil
        subst hnil
        refine ⟨rfl, fun x hx ↦ ?_⟩
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcode := isNonOverlappingCode_blackburnCode (n := 4) (k := 3) (I := I) (J := J)
        (by decide) disjoint_sdiff_self_right hS_spec
      have hcard := card_blackburnCode_top (n := 4) (by decide) I J
      rw [hIcard, hJcard, Nat.mul_comm] at hcard
      exact hcard ▸ card_le_maxNonOverlappingSize hcode

/-- Theorem 7 (`\label{theorem:fourletter_n}`, `lines 985–996`, binary case `q = 2`):
`N(2, 4) = 6`. -/
theorem numMaximumNonOverlappingCodes_two_four :
    numMaximumNonOverlappingCodes 2 4 = 6 := by
  have hS : maxNonOverlappingSize 2 4 = 1 := by
    rw [maxNonOverlappingSize_four]; decide
  have hset :
      ((nonOverlappingCodes 2 4).filter (IsMaximumNonOverlappingCode 4)) =
      ((List.wordsOfLength (Fin 2) 4).filter (fun w ↦ NonOverlappingWords w w)).image
        (fun w ↦ ({w} : Finset (List (Fin 2)))) := by
    ext X
    simp only [Finset.mem_filter, mem_nonOverlappingCodes_iff, Finset.mem_image,
      List.mem_wordsOfLength]
    constructor
    · rintro ⟨hno, hmax⟩
      have hcard : X.card = 1 := by
        rw [(isMaximumNonOverlappingCode_iff_card_eq hno).mp hmax, hS]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
      subst hw
      exact ⟨w, ⟨hno.1 w (Finset.mem_singleton_self w),
        hno.2 w (Finset.mem_singleton_self w) w (Finset.mem_singleton_self w)⟩, rfl⟩
    · rintro ⟨w, ⟨hlen, hww⟩, rfl⟩
      have hno : IsNonOverlappingCode 4 ({w} : Finset (List (Fin 2))) := by
        refine ⟨fun c hc ↦ ?_, fun c1 hc1 c2 hc2 ↦ ?_⟩
        · rw [Finset.mem_singleton] at hc; subst hc; exact hlen
        · rw [Finset.mem_singleton] at hc1 hc2; subst hc1; subst hc2; exact hww
      refine ⟨hno, (isMaximumNonOverlappingCode_iff_card_eq hno).mpr ?_⟩
      simp [hS]
  rw [numMaximumNonOverlappingCodes_def, hset,
    Finset.card_image_of_injective _ Finset.singleton_injective]
  decide

private lemma fourLetter_opt_of_lt {q : ℕ} (hq : 3 ≤ q) {x y : ℕ → ℕ}
    (hopt : IsSQNOptimal q 4 x y)
    (hobj_eq : sqnObj 4 x y =
      (roundHalfDownThreeQuarter q) ^ 3 * (q - roundHalfDownThreeQuarter q))
    (hlt : x 1 < y 1) :
    x 1 = q - roundHalfDownThreeQuarter q ∧ y 1 = roundHalfDownThreeQuarter q ∧
    x 2 = x 1 * y 1 ∧ y 2 = 0 ∧ x 3 = x 2 * y 1 ∧ y 3 = 0 := by
  set m := roundHalfDownThreeQuarter q
  have hfeas := hopt.1
  have h1 := hfeas.1
  have hx1 := hfeas.2.1
  have hy1 := hfeas.2.2.1
  have hobj : x 1 * y 3 + x 2 * y 2 + x 3 * y 1 = m ^ 3 * (q - m) := by
    rw [sqnObj_def, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hobj_eq
    simp only [Nat.reduceSubDiff] at hobj_eq
    linarith
  have h2 := hfeas.2.2.2.1 2 (by decide)
  rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton] at h2
  simp only [Nat.reduceSubDiff] at h2
  have h3 := hfeas.2.2.2.1 3 (by decide)
  rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton] at h3
  simp only [Nat.reduceSubDiff] at h3
  have hlt_strict : x 1 * y 3 + x 2 * y 2 + x 3 * y 1 ≤
      x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) := by nlinarith
  have hquad_le : x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) ≤ m ^ 3 * (q - m) := by
    rw [show x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) =
      x 1 * 0 + x 2 * y 2 + (x 1 * y 2 + x 2 * y 1) * y 1 by ring]
    exact fourLetter_sqn_bound h1 hx1 hy1 h2 rfl
  have hquad_eq : x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) = m ^ 3 * (q - m) :=
    le_antisymm hquad_le (by linarith)
  have hy3_zero : y 3 = 0 := by nlinarith
  have hx3_eq : x 3 = x 1 * y 2 + x 2 * y 1 := by omega
  have hx1z : (x 1 : ℤ) = (q : ℤ) - (y 1 : ℤ) := by
    have : (x 1 : ℤ) + (y 1 : ℤ) = (q : ℤ) := by exact_mod_cast h1
    linarith
  have hx2z : (x 2 : ℤ) = (x 1 : ℤ) * (y 1 : ℤ) - (y 2 : ℤ) := by
    have : (x 2 : ℤ) + (y 2 : ℤ) = (x 1 : ℤ) * (y 1 : ℤ) := by exact_mod_cast h2
    linarith
  have hm_le_q : m ≤ q := by dsimp [m, roundHalfDownThreeQuarter]; omega
  have hsub_z : ((m ^ 3 * (q - m) : ℕ) : ℤ) = (m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm_le_q]
  have hquad_z : (x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) : ℤ) =
      (m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ)) := by
    exact_mod_cast (hsub_z ▸ congrArg Nat.cast hquad_eq)
  have hy2_zero : y 2 = 0 := by
    by_cases hy1_le : y 1 ≤ 2 * x 1
    · have hquad_sq : 4 * (x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) : ℤ) =
          (y 1 : ℤ) ^ 4 + 4 * (x 1 : ℤ) ^ 2 * (y 1 : ℤ) ^ 2 -
            (2 * (y 2 : ℤ) - (2 * (x 1 : ℤ) * (y 1 : ℤ) - (y 1 : ℤ) ^ 2)) ^ 2 := by
        rw [hx2z]; ring
      have h3y_nn : 0 ≤ 2 * (q : ℤ) - 3 * (y 1 : ℤ) := by
        have : (y 1 : ℤ) ≤ 2 * (x 1 : ℤ) := by exact_mod_cast hy1_le
        linarith
      have h80q : 0 ≤ 80 * (q : ℤ) - 27 * (y 1 : ℤ) := by linarith
      have hsos : 5 * (32 * (q : ℤ) ^ 4 -
          81 * ((y 1 : ℤ) ^ 4 + 4 * (x 1 : ℤ) ^ 2 * (y 1 : ℤ) ^ 2)) =
          (2 * (q : ℤ) - 3 * (y 1 : ℤ)) *
            (3 * (y 1 : ℤ) * (15 * (y 1 : ℤ) - 7 * (q : ℤ)) ^ 2 +
              (q : ℤ) ^ 2 * (80 * (q : ℤ) - 27 * (y 1 : ℤ))) := by
        rw [hx1z]; ring
      have hopt_z := eight_q_pow4_le_81_opt hq
      by_cases hy1_lt : y 1 < 2 * x 1
      · exfalso
        have hpos_lin : 1 ≤ 2 * (q : ℤ) - 3 * (y 1 : ℤ) := by
          have : (y 1 : ℤ) < 2 * (x 1 : ℤ) := by exact_mod_cast hy1_lt
          linarith
        have hpos_q : 0 < (q : ℤ) ^ 2 * (80 * (q : ℤ) - 27 * (y 1 : ℤ)) := by
          have hq3 : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
          have : 62 * (q : ℤ) ≤ 80 * (q : ℤ) - 27 * (y 1 : ℤ) := by linarith
          nlinarith
        have hy1_nn : (0 : ℤ) ≤ (y 1 : ℤ) := by positivity
        have hpos_rhs : 0 < 3 * (y 1 : ℤ) * (15 * (y 1 : ℤ) - 7 * (q : ℤ)) ^ 2 +
            (q : ℤ) ^ 2 * (80 * (q : ℤ) - 27 * (y 1 : ℤ)) := by
          have hsq : 0 ≤ 3 * (y 1 : ℤ) * (15 * (y 1 : ℤ) - 7 * (q : ℤ)) ^ 2 := by positivity
          linarith
        have hprod_pos : 0 < (2 * (q : ℤ) - 3 * (y 1 : ℤ)) *
            (3 * (y 1 : ℤ) * (15 * (y 1 : ℤ) - 7 * (q : ℤ)) ^ 2 +
              (q : ℤ) ^ 2 * (80 * (q : ℤ) - 27 * (y 1 : ℤ))) :=
          mul_pos (by linarith) hpos_rhs
        have hsq_nn : 0 ≤ (2 * (y 2 : ℤ) - (2 * (x 1 : ℤ) * (y 1 : ℤ) - (y 1 : ℤ) ^ 2)) ^ 2 :=
          sq_nonneg _
        have h81_lt : 81 * ((y 1 : ℤ) ^ 4 + 4 * (x 1 : ℤ) ^ 2 * (y 1 : ℤ) ^ 2) <
            32 * (q : ℤ) ^ 4 := by
          linarith only [hsos, hprod_pos]
        linarith only [hquad_sq, hquad_z, h81_lt, hopt_z, hsq_nn]
      · have hy1_eq : y 1 = 2 * x 1 := by omega
        have hzero : 2 * (x 1 : ℤ) * (y 1 : ℤ) - (y 1 : ℤ) ^ 2 = 0 := by
          have : (y 1 : ℤ) = 2 * (x 1 : ℤ) := by exact_mod_cast hy1_eq
          rw [this]; ring
        rw [hzero, sub_zero] at hquad_sq
        have hy2_4 : (2 * (y 2 : ℤ)) ^ 2 = 4 * (y 2 : ℤ) ^ 2 := by ring
        rw [hy2_4] at hquad_sq
        have hy1_nn : (0 : ℤ) ≤ (y 1 : ℤ) := by positivity
        have hsq_rhs : 0 ≤ 3 * (y 1 : ℤ) * (15 * (y 1 : ℤ) - 7 * (q : ℤ)) ^ 2 +
            (q : ℤ) ^ 2 * (80 * (q : ℤ) - 27 * (y 1 : ℤ)) :=
          add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hy1_nn) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) h80q)
        have h81_le : 81 * ((y 1 : ℤ) ^ 4 + 4 * (x 1 : ℤ) ^ 2 * (y 1 : ℤ) ^ 2) ≤
            32 * (q : ℤ) ^ 4 := by
          linarith only [hsos, mul_nonneg h3y_nn hsq_rhs]
        have hy2_sq : 324 * (y 2 : ℤ) ^ 2 ≤ 0 := by
          linarith only [hquad_sq, hquad_z, h81_le, hopt_z]
        nlinarith only [hy2_sq]
    · have hquad_y2 : (x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) : ℤ) =
          (x 1 : ℤ) * (y 1 : ℤ) ^ 3 -
            (y 2 : ℤ) * ((y 1 : ℤ) * ((y 1 : ℤ) - 2 * (x 1 : ℤ)) + (y 2 : ℤ)) := by
        rw [hx2z]; ring
      have hb_le : (x 1 * y 1 ^ 3 : ℕ) ≤ m ^ 3 * (q - m) := by
        have hy1_mem : y 1 ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hopt_b := blackburnMaxFunc_optimal_cases (by omega : 2 ≤ q) (n := 4) (by decide)
        have hmod_cases : 4 ∣ q ∨ 3 * q % 4 = 3 ∨ 3 * q % 4 ≤ 2 := by omega
        have hx1_eq : x 1 = q - y 1 := by omega
        rw [hx1_eq]
        rcases hmod_cases with hdvd | hmod3 | hmod2
        · have hval : (4 - 1) * q / 4 = m := by
            dsimp [m, roundHalfDownThreeQuarter]
            rcases hdvd with ⟨k, rfl⟩
            omega
          have h := hopt_b.1 hdvd (y 1) hy1_mem
          rw [hval, blackburnMaxFunc_def, blackburnMaxFunc_def, show 4 - 1 = 3 by decide,
            Nat.mul_comm (q - m)] at h
          exact h
        · have hval : ((4 - 1) * q + 4 - 1) / 4 = m := by
            dsimp [m, roundHalfDownThreeQuarter]; omega
          have h := hopt_b.2.1 (by simpa using hmod3) (y 1) hy1_mem
          rw [hval, blackburnMaxFunc_def, blackburnMaxFunc_def, show 4 - 1 = 3 by decide,
            Nat.mul_comm (q - m)] at h
          exact h
        · have hval : (4 - 1) * q / 4 = m := by
            have hdiv1 := Nat.div_add_mod (3 * q) 4
            have hdiv2 := Nat.div_add_mod (3 * q + 1) 4
            dsimp [m, roundHalfDownThreeQuarter]; omega
          have h := hopt_b.2.2 (by simpa using hmod2) (y 1) hy1_mem
          rw [hval, blackburnMaxFunc_def, blackburnMaxFunc_def, show 4 - 1 = 3 by decide,
            Nat.mul_comm (q - m)] at h
          exact h
      have hb_z : (x 1 : ℤ) * (y 1 : ℤ) ^ 3 ≤ (m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ)) := by
        have h' : ((x 1 * y 1 ^ 3 : ℕ) : ℤ) ≤ ((m ^ 3 * (q - m) : ℕ) : ℤ) := by exact_mod_cast hb_le
        rw [hsub_z] at h'
        exact_mod_cast h'
      have hgt_z : 2 * (x 1 : ℤ) + 1 ≤ (y 1 : ℤ) := by exact_mod_cast (show 2 * x 1 < y 1 by omega)
      by_contra hy2_ne
      have hy2_pos : (1 : ℤ) ≤ (y 2 : ℤ) := by exact_mod_cast (show 1 ≤ y 2 by omega)
      have hy1_pos : (1 : ℤ) ≤ (y 1 : ℤ) := by exact_mod_cast hy1
      have hinner_pos : 0 < (y 1 : ℤ) * ((y 1 : ℤ) - 2 * (x 1 : ℤ)) + (y 2 : ℤ) := by
        nlinarith only [hgt_z, hy2_pos, hy1_pos]
      have hdrop_pos : 0 < (y 2 : ℤ) * ((y 1 : ℤ) * ((y 1 : ℤ) - 2 * (x 1 : ℤ)) + (y 2 : ℤ)) :=
        mul_pos (by linarith only [hy2_pos]) hinner_pos
      linarith only [hquad_y2, hquad_z, hb_z, hdrop_pos]
  have hx2_eq : x 2 = x 1 * y 1 := by omega
  have hy1_eq_m : y 1 = m := by
    have hprod_eq : (q - y 1) * y 1 ^ 3 = m ^ 3 * (q - m) := by
      have hx1_eq : x 1 = q - y 1 := by omega
      rw [← hx1_eq, ← hquad_eq, hy2_zero, hx2_eq]
      ring
    by_contra hy1_ne
    have hy1_mem : y 1 ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hstrict := blackburnMaxFunc_strict_optimal_cases (by omega : 2 ≤ q) (n := 4) (by decide)
    have hmod_cases : 4 ∣ q ∨ 3 * q % 4 = 3 ∨ 3 * q % 4 ≤ 2 := by omega
    have hlt_opt : blackburnMaxFunc q 4 (y 1) < blackburnMaxFunc q 4 m := by
      rcases hmod_cases with hdvd | hmod3 | hmod2
      · have hval : (4 - 1) * q / 4 = m := by
          dsimp [m, roundHalfDownThreeQuarter]
          rcases hdvd with ⟨k, rfl⟩
          omega
        rw [← hval]
        exact (hstrict.1 hdvd).2 (y 1) hy1_mem (by rwa [hval])
      · have hval : ((4 - 1) * q + 4 - 1) / 4 = m := by
          dsimp [m, roundHalfDownThreeQuarter]; omega
        rw [← hval]
        exact (hstrict.2.1 (by simpa using hmod3)).2 (y 1) hy1_mem (by rwa [hval])
      · have hval : (4 - 1) * q / 4 = m := by
          have hdiv1 := Nat.div_add_mod (3 * q) 4
          have hdiv2 := Nat.div_add_mod (3 * q + 1) 4
          dsimp [m, roundHalfDownThreeQuarter]; omega
        rw [← hval]
        exact (hstrict.2.2 (by simpa using hmod2)).2 (y 1) hy1_mem (by rwa [hval])
    rw [blackburnMaxFunc_def, blackburnMaxFunc_def, show 4 - 1 = 3 by decide,
      Nat.mul_comm (q - m)] at hlt_opt
    omega
  refine ⟨by omega, hy1_eq_m, hx2_eq, hy2_zero, ?_, hy3_zero⟩
  rw [hx3_eq, hy2_zero, mul_zero, zero_add]

/-- Theorem 7 (`\label{theorem:fourletter_n}`, `lines 985–996`, general case `q ≥ 3`):
`N(q, 4) = 2 \binom{q}{[3q / 4]}`. -/
theorem numMaximumNonOverlappingCodes_four_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    numMaximumNonOverlappingCodes q 4 = 2 * q.choose (roundHalfDownThreeQuarter q) := by
  set m := roundHalfDownThreeQuarter q
  have hS : maxNonOverlappingSize q 4 = m ^ 3 * (q - m) := maxNonOverlappingSize_four q
  have hm_gt : q - m < m := by dsimp [m, roundHalfDownThreeQuarter]; omega
  have hqm_pos : 1 ≤ q - m := by dsimp [m, roundHalfDownThreeQuarter]; omega
  have hm_le_q : m ≤ q := by dsimp [m, roundHalfDownThreeQuarter]; omega
  have hopt_sqn : ∀ x y : ℕ → ℕ, IsSQNOptimal q 4 x y ↔
      IsSQNFeasible q 4 x y ∧
      ((x 1 = m ∧ y 1 = q - m ∧ x 2 = 0 ∧ y 2 = x 1 * y 1 ∧ x 3 = 0 ∧ y 3 = x 1 * y 2) ∨
       (x 1 = q - m ∧ y 1 = m ∧ x 2 = x 1 * y 1 ∧ y 2 = 0 ∧ x 3 = x 2 * y 1 ∧ y 3 = 0)) := by
    intro x y
    obtain ⟨_, x0, y0, hopt0, hS0⟩ :=
      maxNonOverlappingSize_eq_sqnOpt (by omega : 2 ≤ q) (by decide : 3 ≤ 4)
    have hopt_val : sqnObj 4 x0 y0 = m ^ 3 * (q - m) := by linarith
    constructor
    · rintro ⟨hfeas, hmax⟩
      refine ⟨hfeas, ?_⟩
      have hobj_eq : sqnObj 4 x y = m ^ 3 * (q - m) :=
        le_antisymm (hopt_val ▸ hopt0.2 x y hfeas) (hopt_val ▸ hmax x0 y0 hopt0.1)
      rcases lt_trichotomy (x 1) (y 1) with hlt | heq | hgt
      · right
        exact fourLetter_opt_of_lt hq ⟨hfeas, hmax⟩ hobj_eq hlt
      · exfalso
        have hobj : x 1 * y 3 + x 2 * y 2 + x 3 * y 1 = m ^ 3 * (q - m) := by
          rw [sqnObj_def, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton] at hobj_eq
          simp only [Nat.reduceSubDiff] at hobj_eq
          linarith
        have h1 := hfeas.1
        have hx1 := hfeas.2.1
        have h2 := hfeas.2.2.2.1 2 (by decide)
        rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton] at h2
        simp only [Nat.reduceSubDiff] at h2
        have h3 := hfeas.2.2.2.1 3 (by decide)
        rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_insert (by decide),
          Finset.sum_singleton] at h3
        simp only [Nat.reduceSubDiff] at h3
        have hle_quad : x 1 * y 3 + x 2 * y 2 + x 3 * y 1 ≤
            x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) := by nlinarith
        have hx2z : (x 2 : ℤ) + (y 2 : ℤ) = (x 1 : ℤ) * (y 1 : ℤ) := by exact_mod_cast h2
        have h4obj : 4 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1 : ℤ) ≤
            (y 1 : ℤ) ^ 4 + 4 * (x 1 : ℤ) ^ 2 * (y 1 : ℤ) ^ 2 := by
          have hobj_le_z : (x 1 * y 3 + x 2 * y 2 + x 3 * y 1 : ℤ) ≤
              (x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) : ℤ) := by exact_mod_cast hle_quad
          have h4_eq : 4 * (x 2 * y 2 + y 1 * (x 1 * y 2 + x 2 * y 1) : ℤ) =
              (y 1 : ℤ) ^ 4 + 4 * (x 1 : ℤ) ^ 2 * (y 1 : ℤ) ^ 2 -
                (2 * (y 2 : ℤ) - (2 * (x 1 : ℤ) * (y 1 : ℤ) - (y 1 : ℤ) ^ 2)) ^ 2 := by
            have : (y 2 : ℤ) = (x 1 : ℤ) * (y 1 : ℤ) - (x 2 : ℤ) := by linarith
            rw [this]; ring
          linarith [hobj_le_z, h4_eq,
            sq_nonneg (2 * (y 2 : ℤ) - (2 * (x 1 : ℤ) * (y 1 : ℤ) - (y 1 : ℤ) ^ 2))]
        have hq_even : (q : ℤ) = 2 * (x 1 : ℤ) := by exact_mod_cast (by omega : q = 2 * x 1)
        have hy1_eq : (y 1 : ℤ) = (x 1 : ℤ) := by exact_mod_cast heq.symm
        have hrhs : (y 1 : ℤ) ^ 4 + 4 * (x 1 : ℤ) ^ 2 * (y 1 : ℤ) ^ 2 =
            5 * (x 1 : ℤ) ^ 4 := by
          rw [hy1_eq]; ring
        have h5x4 : 4 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1 : ℤ) ≤ 5 * (x 1 : ℤ) ^ 4 := by
          linarith only [h4obj, hrhs]
        have hx1_pos : (0 : ℤ) < (x 1 : ℤ) ^ 4 := by
          have : (1 : ℤ) ≤ (x 1 : ℤ) := by exact_mod_cast hx1
          positivity
        have hopt_z := eight_q_pow4_le_81_opt hq
        rw [hq_even] at hopt_z
        have hsub_z : ((m ^ 3 * (q - m) : ℕ) : ℤ) = (m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm_le_q]
        have hobj_z : (x 1 * y 3 + x 2 * y 2 + x 3 * y 1 : ℤ) =
            (m : ℤ) ^ 3 * (2 * (x 1 : ℤ) - (m : ℤ)) := by
          have h' : ((x 1 * y 3 + x 2 * y 2 + x 3 * y 1 : ℕ) : ℤ) =
              (m : ℤ) ^ 3 * ((q : ℤ) - (m : ℤ)) := by
            exact_mod_cast (hsub_z ▸ congrArg Nat.cast hobj)
          rwa [hq_even] at h'
        have h128 : 128 * (x 1 : ℤ) ^ 4 ≤ 81 * ((m : ℤ) ^ 3 * (2 * (x 1 : ℤ) - (m : ℤ))) := by
          linarith only [hopt_z, show (2 * (x 1 : ℤ)) ^ 4 = 16 * (x 1 : ℤ) ^ 4 by ring]
        linarith only [h5x4, hobj_z, h128, hx1_pos]
      · left
        have hswap_opt : IsSQNOptimal q 4 y x :=
          (isSQNOptimal_swap_iff (by decide : 1 ≤ 4)).mp ⟨hfeas, hmax⟩
        have hswap_obj : sqnObj 4 y x = m ^ 3 * (q - m) := by
          rw [sqnObj_swap (by decide : 1 ≤ 4), hobj_eq]
        rcases fourLetter_opt_of_lt hq hswap_opt hswap_obj hgt with
          ⟨hy1, hx1, hy2, hx2, hy3, hx3⟩
        refine ⟨hx1, hy1, hx2, ?_, hx3, ?_⟩
        · rw [hy2, mul_comm]
        · rw [hy3, mul_comm]
    · rintro ⟨hfeas, hcases⟩
      refine ⟨hfeas, fun x' y' hfeas' ↦ ?_⟩
      have h2' := hfeas'.2.2.2.1 2 (by decide)
      rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton] at h2'
      simp only [Nat.reduceSubDiff] at h2'
      have h3' := hfeas'.2.2.2.1 3 (by decide)
      rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_insert (by decide),
        Finset.sum_singleton] at h3'
      simp only [Nat.reduceSubDiff] at h3'
      have hbound := fourLetter_sqn_bound hfeas'.1 hfeas'.2.1 hfeas'.2.2.1 h2' h3'
      have hobj_eq : sqnObj 4 x y = m ^ 3 * (q - m) := by
        rw [sqnObj_def, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Nat.reduceSubDiff]
        rcases hcases with ⟨hx1, hy1, hx2, hy2, hx3, hy3⟩ | ⟨hx1, hy1, hx2, hy2, hx3, hy3⟩
        · simp only [hx1, hy1, hx2, hy2, hx3, hy3]; ring
        · simp only [hx1, hy1, hx2, hy2, hx3, hy3]; ring
      have hobj_eq' : sqnObj 4 x' y' ≤ m ^ 3 * (q - m) := by
        rw [sqnObj_def, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Nat.reduceSubDiff]
        linarith [hbound]
      omega
  rw [numMaximumNonOverlappingCodes_eq_sum_sqnOptimal (by omega : 2 ≤ q) (by decide : 3 ≤ 4)
    (Or.inl hq)]
  let xA : ℕ → ℕ := fun i ↦ if i = 1 then m else 0
  let yA : ℕ → ℕ := fun i ↦
    if i = 1 then q - m else if i = 2 then m * (q - m) else if i = 3 then m ^ 2 * (q - m) else 0
  let xB : ℕ → ℕ := fun i ↦
    if i = 1 then q - m else if i = 2 then (q - m) * m else if i = 3 then (q - m) * m ^ 2 else 0
  let yB : ℕ → ℕ := fun i ↦ if i = 1 then m else 0
  have hfeasA : IsSQNFeasible q 4 xA yA := by
    refine ⟨by simp [xA, yA]; omega, by simp [xA]; omega, by simp [yA]; omega,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases Finset.mem_Icc.mp hi with ⟨hi2, hi3⟩
      interval_cases i
      · rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton]
        simp [xA, yA]
      · rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_insert (by decide),
          Finset.sum_singleton]
        simp only [xA, yA, Nat.reduceSubDiff, OfNat.ofNat_ne_one, ↓reduceIte,
          Nat.reduceEqDiff, zero_add]
        ring
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [xA, yA]
      · simp [xA, yA, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
  have hfeasB : IsSQNFeasible q 4 xB yB := by
    have hyA_eq : yA = xB := by
      funext i; simp only [yA, xB]; split_ifs <;> ring
    have hxA_eq : xA = yB := rfl
    rw [← hyA_eq, ← hxA_eq]
    exact isSQNFeasible_swap_iff.mp hfeasA
  have hoptA : IsSQNOptimal q 4 xA yA :=
    (hopt_sqn xA yA).mpr ⟨hfeasA, Or.inl ⟨by simp [xA], by simp [yA], by simp [xA],
      by simp [xA, yA], by simp [xA], by simp [xA, yA]; ring⟩⟩
  have hoptB : IsSQNOptimal q 4 xB yB :=
    (hopt_sqn xB yB).mpr ⟨hfeasB, Or.inr ⟨by simp [xB], by simp [yB], by simp [xB, yB],
      by simp [yB], by simp [xB, yB]; ring, by simp [yB]⟩⟩
  have hAB_ne : (xA, yA) ≠ (xB, yB) := by
    intro h
    have h1 := congrFun (congrArg Prod.fst h) 1
    simp only [xA, xB, ↓reduceIte] at h1
    omega
  have hmem_opt_iff : ∀ l : List (ℕ × ℕ), l ∈ sqnOptimalLists q 4 ↔
      l ∈ sqnFeasibleLists q 4 ∧ IsSQNOptimal q 4 (sqnListToFns l).1 (sqnListToFns l).2 := by
    intro l
    rw [sqnOptimalLists_def, Finset.mem_filter, decide_eq_true_eq, Finset.filter_eq_empty_iff]
    simp only [decide_eq_true_eq, not_lt]
    constructor
    · rintro ⟨hl, hall⟩
      obtain ⟨_, hfeas_l⟩ := (mem_sqnFeasibleLists_iff (by decide : 3 ≤ 4)).mp hl
      refine ⟨hl, hfeas_l, fun x' y' hfeas' ↦ ?_⟩
      have hl' : fnsToSQNList 4 x' y' ∈ sqnFeasibleLists q 4 := by
        rw [mem_sqnFeasibleLists_iff (by decide : 3 ≤ 4),
          sqnListToFns_fnsToSQNList hfeas'.2.2.2.2]
        exact ⟨length_fnsToSQNList 4 x' y', hfeas'⟩
      have hle := hall hl'
      rwa [sqnListToFns_fnsToSQNList hfeas'.2.2.2.2] at hle
    · rintro ⟨hl, _, hmax_l⟩
      refine ⟨hl, fun l' hl' ↦ ?_⟩
      obtain ⟨_, hfeas'⟩ := (mem_sqnFeasibleLists_iff (by decide : 3 ≤ 4)).mp hl'
      exact hmax_l _ _ hfeas'
  have hsupp : sqnOptimalLists q 4 = {fnsToSQNList 4 xA yA, fnsToSQNList 4 xB yB} := by
    ext l
    rw [hmem_opt_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hl_feas, hopt_l⟩
      obtain ⟨hlen, hfeas_l⟩ := (mem_sqnFeasibleLists_iff (by decide : 3 ≤ 4)).mp hl_feas
      obtain ⟨_, hcases⟩ := (hopt_sqn (sqnListToFns l).1 (sqnListToFns l).2).mp hopt_l
      rcases hcases with ⟨hx1, hy1, hx2, hy2, hx3, hy3⟩ | ⟨hx1, hy1, hx2, hy2, hx3, hy3⟩
      · left
        refine sqnListToFns_injective (by rw [hlen, length_fnsToSQNList]) ?_
        rw [sqnListToFns_fnsToSQNList hfeasA.2.2.2.2]
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · by_cases hi : i ∈ Finset.Icc 1 (4 - 1)
          · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
            interval_cases i <;> simp [xA, hx1, hx2, hx3]
          · simp only [(hfeas_l.2.2.2.2 i hi).1, (hfeasA.2.2.2.2 i hi).1]
        · by_cases hi : i ∈ Finset.Icc 1 (4 - 1)
          · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
            interval_cases i <;> simp [yA, hy1, hy2, hy3, hx1, pow_two, mul_assoc]
          · simp only [(hfeas_l.2.2.2.2 i hi).2, (hfeasA.2.2.2.2 i hi).2]
      · right
        refine sqnListToFns_injective (by rw [hlen, length_fnsToSQNList]) ?_
        rw [sqnListToFns_fnsToSQNList hfeasB.2.2.2.2]
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · by_cases hi : i ∈ Finset.Icc 1 (4 - 1)
          · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
            interval_cases i <;> simp [xB, hx1, hx2, hx3, hy1, pow_two, mul_assoc]
          · simp only [(hfeas_l.2.2.2.2 i hi).1, (hfeasB.2.2.2.2 i hi).1]
        · by_cases hi : i ∈ Finset.Icc 1 (4 - 1)
          · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
            interval_cases i <;> simp [yB, hy1, hy2, hy3]
          · simp only [(hfeas_l.2.2.2.2 i hi).2, (hfeasB.2.2.2.2 i hi).2]
    · rintro (rfl | rfl)
      · have hfn := sqnListToFns_fnsToSQNList hfeasA.2.2.2.2
        have hmem : fnsToSQNList 4 xA yA ∈ sqnFeasibleLists q 4 :=
          (mem_sqnFeasibleLists_iff (by decide : 3 ≤ 4)).mpr
            ⟨length_fnsToSQNList 4 xA yA, hfn ▸ hfeasA⟩
        exact ⟨hmem, hfn ▸ hoptA⟩
      · have hfn := sqnListToFns_fnsToSQNList hfeasB.2.2.2.2
        have hmem : fnsToSQNList 4 xB yB ∈ sqnFeasibleLists q 4 :=
          (mem_sqnFeasibleLists_iff (by decide : 3 ≤ 4)).mpr
            ⟨length_fnsToSQNList 4 xB yB, hfn ▸ hfeasB⟩
        exact ⟨hmem, hfn ▸ hoptB⟩
  have hlist_ne : fnsToSQNList 4 xA yA ≠ fnsToSQNList 4 xB yB := by
    intro h
    have := congrArg sqnListToFns h
    rw [sqnListToFns_fnsToSQNList hfeasA.2.2.2.2,
      sqnListToFns_fnsToSQNList hfeasB.2.2.2.2] at this
    exact hAB_ne this
  rw [hsupp, Finset.sum_pair hlist_ne,
    sqnListToFns_fnsToSQNList hfeasA.2.2.2.2,
    sqnListToFns_fnsToSQNList hfeasB.2.2.2.2]
  have hIcc23 : Finset.Icc 2 (4 - 1) = {2, 3} := by decide
  have hsum2A : Finset.Icc 1 (2 - 1) = {1} := by decide
  have hsum3A : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  simp_rw [sqnSolutionWeight_def, hIcc23,
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton,
    hsum2A, Finset.sum_singleton, hsum3A,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  simp only [xA, yA, xB, yB, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.reduceSubDiff,
    Nat.choose_zero_right, mul_zero, zero_add, mul_one]
  have hch2B : Nat.choose ((q - m) * m) ((q - m) * m) = 1 := Nat.choose_self _
  have hch3B : Nat.choose ((q - m) * m * m) ((q - m) * m ^ 2) = 1 := by
    rw [show (q - m) * m * m = (q - m) * m ^ 2 by ring, Nat.choose_self]
  rw [hch2B, hch3B, Nat.choose_symm hm_le_q]
  ring

end FourLetterSizeAndCount

end Papers.arxiv_2307_12593
