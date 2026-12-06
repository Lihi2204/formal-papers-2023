module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilizimbeye Edjeou, Bernadette Faye, "Pell
   and Pell-Lucas numbers as difference of two repdigits", arXiv:2310.08422,
   https://arxiv.org/abs/2310.08422v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08422/README.md.
-/

public import Papers.arxiv_2310_08422.LogBounds

import PaperLib.NumberTheory.Height.PolyEval
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField

/-!
# Proof of Theorem `\label{Main}`: Pell Numbers as Differences of Two Repdigits (`arXiv:2310.08422`)

This module proves Section 3 of Bilizimbéyé Edjeou and Bernadette Faye, *"Pell and Pell-Lucas
Numbers as difference of two repdigits"* (`arXiv:2310.08422v1`): for every positive integer
`k ≥ 1`, `P_k` is expressible as a difference of two base-`10` repdigits
`a₁ · (10^n - 1) / 9 - a₂ · (10^m - 1) / 9` (`n ≥ 2`, `m ≥ 1`, `1 ≤ a₁, a₂ ≤ 9`) if and only if
`k ∈ {2, 3, 4, 5, 6}`, equivalently `P_k ∈ {2, 5, 12, 29, 70}`.

Following Section 3, the proof combines two applications of Matveev's linear-forms theorem
(`Papers.arxiv_2310_08422.pellField_matveev_three`) giving `k < 1.5 · 10^30`, two
Dujella–Pethő reductions against convergents `q₇₀(τ₁)` (`n - m ≤ 35`, bootstrapping
`k < 3 · 10^16`) and `q₄₂(τ₁)` (`n - m ≤ 19`), a final Dujella–Pethő reduction against
`q₄₆(τ₂)` (`k < 65`), and the exhaustive verification
`Papers.arxiv_2310_08422.isPellRepdigitDiff_iff_of_le_65`.

## Main declarations

* `Papers.arxiv_2310_08422.pell_repdigit_diff_iff`: exact index characterization
  `IsPellRepdigitDiff k ↔ k ∈ ({2, 3, 4, 5, 6} : Finset ℕ)` for `1 ≤ k`.
* `Papers.arxiv_2310_08422.pell_mem_of_isPellRepdigitDiff`: value classification
  `IsPellRepdigitDiff k → Nat.pell k ∈ ({2, 5, 12, 29, 70} : Finset ℕ)` for `1 ≤ k`.
* `Papers.arxiv_2310_08422.pell_repdigit_diff_witnesses`: explicit repdigit-difference
  identities for `P_2, P_3, P_4, P_5, P_6`.

## Source correspondence

* `main.tex`, Section 3:
  `Papers.arxiv_2310_08422.pell_repdigit_diff_iff`,
  `Papers.arxiv_2310_08422.pell_mem_of_isPellRepdigitDiff`,
  `Papers.arxiv_2310_08422.pell_repdigit_diff_witnesses`.

## Formalization Notes

* Section 3 contains three minor intermediate slips handled directly without changing
  `\label{Main}`: the missing factor `2 √2` vs `1 / (2 √2)` in `\label{eq:7}`/`\label{eq:10}`,
  the `a = 0.1` vs `0.981` parameter slip before `\label{eq:9}`, and the `q_{67}/q_{68}`,
  `q_{42}/q_{44}` convergent index shift in Section 3. The final reduction `k < 65` joins smoothly
  with the verified `k ≤ 65` check in `LogBounds`.
-/

public section

namespace Papers.arxiv_2310_08422

/-! ### Common Algebraic Setup and Matveev Prefactor Helpers -/

/-- Linearized real identity `9 * N = a₁ * 10^n - a₂ * 10^m - (a₁ - a₂)` for a difference of two
base-`10` repdigits. -/
theorem repdigit_diff_real_eq {N a₁ a₂ n m : ℕ}
    (heq : (N : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    9 * (N : ℝ) = (a₁ : ℝ) * (10 : ℝ) ^ n - (a₂ : ℝ) * (10 : ℝ) ^ m - ((a₁ : ℝ) - a₂) := by
  have hZ : 9 * (N : ℤ) =
      (9 * (a₁ * Nat.repunit 10 n) : ℤ) - (9 * (a₂ * Nat.repunit 10 m) : ℤ) := by omega
  have hr1 : 9 * (a₁ * Nat.repunit 10 n) = a₁ * (10 ^ n - 1) := by
    calc 9 * (a₁ * Nat.repunit 10 n) = a₁ * ((10 - 1) * Nat.repunit 10 n) := by ring
      _ = a₁ * (10 ^ n - 1) := by rw [Nat.sub_one_mul_repunit]
  have hr2 : 9 * (a₂ * Nat.repunit 10 m) = a₂ * (10 ^ m - 1) := by
    calc 9 * (a₂ * Nat.repunit 10 m) = a₂ * ((10 - 1) * Nat.repunit 10 m) := by ring
      _ = a₂ * (10 ^ m - 1) := by rw [Nat.sub_one_mul_repunit]
  have h1 : (9 * (a₁ * Nat.repunit 10 n) : ℤ) = (a₁ : ℤ) * ((10 : ℤ) ^ n - 1) := by
    zify [Nat.one_le_pow n 10 (by decide)] at hr1; exact_mod_cast hr1
  have h2 : (9 * (a₂ * Nat.repunit 10 m) : ℤ) = (a₂ : ℤ) * ((10 : ℤ) ^ m - 1) := by
    zify [Nat.one_le_pow m 10 (by decide)] at hr2; exact_mod_cast hr2
  have hR : (9 * (N : ℤ) : ℝ) =
      (((a₁ : ℤ) * ((10 : ℤ) ^ n - 1) - (a₂ : ℤ) * ((10 : ℤ) ^ m - 1) : ℤ) : ℝ) := by
    have hZ' : 9 * (N : ℤ) = (a₁ : ℤ) * ((10 : ℤ) ^ n - 1) - (a₂ : ℤ) * ((10 : ℤ) ^ m - 1) := by
      linarith
    exact_mod_cast hZ'
  push_cast at hR
  linarith

/-- Certified numerical bound on Matveev's `t = 3`, `D = 2` prefactor times `A₁ * A₂`. -/
theorem matveev_prefactor_le :
    1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 4 * (1 + Real.log 2) *
        (8814 / 10000) * (46052 / 10000) ≤
      ((3936437295666 : ℕ) : ℝ) := by
  have h3_eq : (3 : ℝ) ^ (4.5 : ℝ) = 81 * Real.sqrt 3 := by
    rw [show (4.5 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
    norm_num
  have hs3rt : Real.sqrt 3 < 17321 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3 : (3 : ℝ) ^ (4.5 : ℝ) < 81 * (17321 / 10000 : ℝ) := by
    rw [h3_eq]; nlinarith
  have hl2 : 1 + Real.log 2 ≤ 1 + 6932 / 10000 := by linarith [log_two_bounds.2]
  have hmul1 : 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 4 * (1 + Real.log 2) ≤
      1.4 * 30 ^ 6 * (81 * (17321 / 10000)) * 4 * (1 + 6932 / 10000) := by
    refine mul_le_mul ?_ hl2 (by positivity) (by positivity)
    gcongr
  nlinarith

/-- Certified `A₁`, `A₂` bounds for `pellAlpha` and `10` over `pellField`. -/
theorem pellField_heights_alpha_ten :
    max (2 * NumberField.absLogHeight₁ pellAlpha) (max |Real.log pellAlpha| 0.16) ≤
        8814 / 10000 ∧
      max (2 * NumberField.absLogHeight₁ (10 : ℝ)) (max |Real.log (10 : ℝ)| 0.16) ≤
        46052 / 10000 := by
  have hlα_pos : 0 ≤ Real.log pellAlpha := Real.log_nonneg one_lt_pellAlpha.le
  have hlα_hi := log_pellAlpha_bounds.2
  have hl10_pos : 0 ≤ Real.log (10 : ℝ) := Real.log_nonneg (by norm_num)
  have hl10_hi := log_ten_bounds.2
  have h10_ht : NumberField.absLogHeight₁ (10 : ℝ) = Real.log 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, NumberField.absLogHeight₁_natCast]
  refine ⟨max_le ?_ (max_le ?_ (by norm_num)), max_le ?_ (max_le ?_ (by norm_num))⟩
  · rw [absLogHeight₁_pellAlpha]; linarith
  · rw [abs_of_nonneg hlα_pos]; exact hlα_hi
  · rw [h10_ht]; linarith
  · rw [abs_of_nonneg hl10_pos]; linarith

private theorem pell_lambda1_bound {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hm : 1 ≤ m) (hmn : m < n)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    let γ₃ : ℝ := 9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))
    γ₃ ∈ pellField ∧ 0 < γ₃ ∧ pellAlpha ^ (k : ℤ) * (10 : ℝ) ^ (-(n : ℤ)) * γ₃ ^ (1 : ℤ) - 1 ≠ 0 ∧
      |pellAlpha ^ (k : ℤ) * (10 : ℝ) ^ (-(n : ℤ)) * γ₃ ^ (1 : ℤ) - 1| ≤
        (981 / 100 : ℝ) * (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) ∧
      max (2 * NumberField.absLogHeight₁ γ₃) (max |Real.log γ₃| 0.16) ≤ 648 / 100 := by
  have ha₁R : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁1
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h2s2 : 2 < 2 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  set γ₃ : ℝ := 9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))
  have hmem : γ₃ ∈ pellField :=
    pellField.div_mem (natCast_mem_pellField 9)
      (pellField.mul_mem (natCast_mem_pellField a₁)
        (pellField.mul_mem (natCast_mem_pellField 2) sqrt_two_mem_pellField))
  have hpos : 0 < γ₃ := by positivity
  have hne : pellAlpha ^ (k : ℤ) * (10 : ℝ) ^ (-(n : ℤ)) * γ₃ ^ (1 : ℤ) - 1 ≠ 0 := by
    intro h0
    have hpow : pellAlpha ^ k = ((a₁ : ℝ) * (10 : ℝ) ^ n * (2 * Real.sqrt 2)) / 9 := by
      rw [sub_eq_zero, zpow_natCast, zpow_one, zpow_neg, zpow_natCast] at h0
      have h10n : (10 : ℝ) ^ n ≠ 0 := by positivity
      have h2s2_ne : 2 * Real.sqrt 2 ≠ 0 := by positivity
      have h1 := congrArg (fun t ↦ t * ((10 : ℝ) ^ n * ((a₁ : ℝ) * (2 * Real.sqrt 2) / 9))) h0
      dsimp [γ₃] at h1
      field_simp [h10n, ha₁R.ne', h2s2_ne] at h1
      linarith
    have hirr : pellAlpha ^ k / Real.sqrt 2 =
        ((((2 * a₁ * 10 ^ n : ℕ) : ℚ) / 9 : ℚ) : ℝ) := by
      rw [hpow]
      push_cast
      field_simp [hs2.ne']
    exact pellAlpha_pow_div_sqrt_two_irrat k _ hirr
  have hbinet := pell_eq_binet k
  rw [pellAlpha_sub_pellBeta] at hbinet
  have h9 := repdigit_diff_real_eq heq
  have hlam_eq : pellAlpha ^ (k : ℤ) * (10 : ℝ) ^ (-(n : ℤ)) * γ₃ ^ (1 : ℤ) - 1 =
      (9 * pellBeta ^ k / (2 * Real.sqrt 2) - (a₂ : ℝ) * (10 : ℝ) ^ m - ((a₁ : ℝ) - a₂)) /
        ((a₁ : ℝ) * (10 : ℝ) ^ n) := by
    have hmain : 9 * pellAlpha ^ k / (2 * Real.sqrt 2) - (a₁ : ℝ) * (10 : ℝ) ^ n =
        9 * pellBeta ^ k / (2 * Real.sqrt 2) - (a₂ : ℝ) * (10 : ℝ) ^ m - ((a₁ : ℝ) - a₂) := by
      have hP : 9 * (Nat.pell k : ℝ) =
          9 * pellAlpha ^ k / (2 * Real.sqrt 2) - 9 * pellBeta ^ k / (2 * Real.sqrt 2) := by
        rw [hbinet]; ring
      linarith
    rw [zpow_natCast, zpow_one, zpow_neg, zpow_natCast]
    dsimp [γ₃]
    have h10n : (10 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h10n, ha₁R.ne', hs2.ne']
    have hmain' := congrArg (fun t ↦ t * (2 * Real.sqrt 2)) hmain
    have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hs2_ne : Real.sqrt 2 ≠ 0 := hs2.ne'
    have h1' : 9 * pellAlpha ^ k - 2 * Real.sqrt 2 * ((a₁ : ℝ) * (10 : ℝ) ^ n) =
        9 * pellBeta ^ k - 2 * Real.sqrt 2 * ((a₂ : ℝ) * (10 : ℝ) ^ m + ((a₁ : ℝ) - a₂)) := by
      field_simp [hs2_ne] at hmain'
      linarith
    linarith
  set d : ℕ := n - m
  have hn_eq : n = m + d := by omega
  have h10d_pos : (0 : ℝ) < (10 : ℝ) ^ d := by positivity
  have h10n_eq : (10 : ℝ) ^ n = (10 : ℝ) ^ d * (10 : ℝ) ^ m := by rw [hn_eq, add_comm, pow_add]
  have h10m_ge : (10 : ℝ) ≤ (10 : ℝ) ^ m := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hm)
  have hden_ge : 10 * (10 : ℝ) ^ d ≤ (a₁ : ℝ) * (10 : ℝ) ^ n := by
    rw [h10n_eq]
    have ha₁_ge : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁1
    have hmul_m : 10 ≤ (a₁ : ℝ) * (10 : ℝ) ^ m := by nlinarith
    nlinarith
  have hα66 : (2 : ℝ) ^ 66 ≤ pellAlpha ^ k := by
    calc (2 : ℝ) ^ 66 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      _ ≤ pellAlpha ^ k := pow_le_pow_left₀ (by norm_num) two_lt_pellAlpha.le k
  have hβ : |pellBeta ^ k| = pellAlpha⁻¹ ^ k := by
    rw [abs_pow, abs_pellBeta_eq_inv_pellAlpha]
  have hterm1 : |9 * pellBeta ^ k / (2 * Real.sqrt 2)| / ((a₁ : ℝ) * (10 : ℝ) ^ n) ≤
      (1 / 100 : ℝ) / (10 : ℝ) ^ d := by
    have habs :
        |9 * pellBeta ^ k / (2 * Real.sqrt 2)| = 9 * (pellAlpha ^ k)⁻¹ / (2 * Real.sqrt 2) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9),
        abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2), hβ, inv_pow]
    rw [habs, div_le_div_iff₀ (by positivity) h10d_pos]
    have hdiv1 : 9 * (pellAlpha ^ k)⁻¹ / (2 * Real.sqrt 2) ≤ 9 / (2 * (2 : ℝ) ^ 66) := by
      have h1 : (pellAlpha ^ k)⁻¹ ≤ ((2 : ℝ) ^ 66)⁻¹ := inv_anti₀ (by positivity) hα66
      have h2 : 9 * (pellAlpha ^ k)⁻¹ ≤ 9 * ((2 : ℝ) ^ 66)⁻¹ := by nlinarith
      calc 9 * (pellAlpha ^ k)⁻¹ / (2 * Real.sqrt 2)
          ≤ (9 * ((2 : ℝ) ^ 66)⁻¹) / 2 := div_le_div₀ (by positivity) h2 (by norm_num) h2s2.le
        _ = 9 / (2 * (2 : ℝ) ^ 66) := by rw [div_eq_mul_inv, inv_eq_one_div]; ring
    have hmul_lt : 9 / (2 * (2 : ℝ) ^ 66) ≤ (1 / 10 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; norm_num
    nlinarith
  have hterm2 : |(a₂ : ℝ) * (10 : ℝ) ^ m| / ((a₁ : ℝ) * (10 : ℝ) ^ n) ≤ 9 / (10 : ℝ) ^ d := by
    rw [abs_of_nonneg (by positivity), h10n_eq, div_le_div_iff₀ (by positivity) h10d_pos]
    have ha₁_ge : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁1
    have ha₂_le : (a₂ : ℝ) ≤ 9 := by exact_mod_cast ha₂9
    have hm_pos : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
    have h1 : (a₂ : ℝ) * (10 : ℝ) ^ m ≤ 9 * ((a₁ : ℝ) * (10 : ℝ) ^ m) := by nlinarith
    nlinarith
  have hterm3 : |(a₁ : ℝ) - a₂| / ((a₁ : ℝ) * (10 : ℝ) ^ n) ≤ (8 / 10 : ℝ) / (10 : ℝ) ^ d := by
    have ha12 : |(a₁ : ℝ) - a₂| ≤ 8 := by
      have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁1
      have h2 : (a₁ : ℝ) ≤ 9 := by exact_mod_cast ha₁9
      have h3 : (1 : ℝ) ≤ a₂ := by exact_mod_cast ha₂1
      have h4 : (a₂ : ℝ) ≤ 9 := by exact_mod_cast ha₂9
      rw [abs_le]
      exact ⟨by linarith, sub_le_iff_le_add.mpr (by linarith)⟩
    rw [div_le_div_iff₀ (by positivity) h10d_pos]
    nlinarith
  have hub : |pellAlpha ^ (k : ℤ) * (10 : ℝ) ^ (-(n : ℤ)) * γ₃ ^ (1 : ℤ) - 1| ≤
      (981 / 100 : ℝ) * (10 : ℝ) ^ (-(d : ℝ)) := by
    rw [hlam_eq, abs_div, abs_of_pos (by positivity : 0 < (a₁ : ℝ) * (10 : ℝ) ^ n)]
    have htri : |9 * pellBeta ^ k / (2 * Real.sqrt 2) - (a₂ : ℝ) * (10 : ℝ) ^ m -
        ((a₁ : ℝ) - a₂)| ≤
        |9 * pellBeta ^ k / (2 * Real.sqrt 2)| + |(a₂ : ℝ) * (10 : ℝ) ^ m| +
          |(a₁ : ℝ) - a₂| := by
      calc |9 * pellBeta ^ k / (2 * Real.sqrt 2) - (a₂ : ℝ) * (10 : ℝ) ^ m - ((a₁ : ℝ) - a₂)|
          ≤ |9 * pellBeta ^ k / (2 * Real.sqrt 2) - (a₂ : ℝ) * (10 : ℝ) ^ m| +
              |(a₁ : ℝ) - a₂| := abs_sub _ _
        _ ≤ (|9 * pellBeta ^ k / (2 * Real.sqrt 2)| + |(a₂ : ℝ) * (10 : ℝ) ^ m|) +
              |(a₁ : ℝ) - a₂| := by gcongr; exact abs_sub _ _
    have hdiv_tri := div_le_div_of_nonneg_right htri (by positivity : 0 ≤ (a₁ : ℝ) * (10 : ℝ) ^ n)
    rw [add_div, add_div] at hdiv_tri
    have hsum : |9 * pellBeta ^ k / (2 * Real.sqrt 2)| / ((a₁ : ℝ) * (10 : ℝ) ^ n) +
        |(a₂ : ℝ) * (10 : ℝ) ^ m| / ((a₁ : ℝ) * (10 : ℝ) ^ n) +
        |(a₁ : ℝ) - a₂| / ((a₁ : ℝ) * (10 : ℝ) ^ n) ≤
        (981 / 100 : ℝ) / (10 : ℝ) ^ d := by
      have hsum3 : (1 / 100 : ℝ) / (10 : ℝ) ^ d + 9 / (10 : ℝ) ^ d + (8 / 10 : ℝ) / (10 : ℝ) ^ d =
          (981 / 100 : ℝ) / (10 : ℝ) ^ d := by ring
      linarith
    have hrpow : (10 : ℝ) ^ (-(d : ℝ)) = ((10 : ℝ) ^ d)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv]
    exact hdiv_tri.trans hsum
  have hht : 2 * NumberField.absLogHeight₁ γ₃ ≤ 648 / 100 := by
    have hq_alg : IsAlgebraic ℚ ((9 : ℝ) / a₁) := isAlgebraic_of_mem_pellField
      (pellField.div_mem (natCast_mem_pellField 9) (natCast_mem_pellField a₁))
    have hs_inv_alg : IsAlgebraic ℚ (2 * Real.sqrt 2)⁻¹ := isAlgebraic_of_mem_pellField
      (pellField.inv_mem (pellField.mul_mem (natCast_mem_pellField 2) sqrt_two_mem_pellField))
    have hγ_eq : γ₃ = ((9 : ℝ) / a₁) * (2 * Real.sqrt 2)⁻¹ := by dsimp [γ₃]; ring
    have hdiv : NumberField.absLogHeight₁ γ₃ ≤
        NumberField.absLogHeight₁ ((9 : ℝ) / a₁) + NumberField.absLogHeight₁ (2 * Real.sqrt 2) := by
      rw [hγ_eq, ← NumberField.absLogHeight₁_inv (2 * Real.sqrt 2)]
      exact NumberField.absLogHeight₁_mul_le hq_alg hs_inv_alg
    have hq_ht : NumberField.absLogHeight₁ ((9 : ℝ) / a₁) ≤ 2 * Real.log 3 := by
      have hnat := absLogHeight₁_nat_div_le (a := 9) ha₁1
      have hmax : max 9 a₁ = 9 := max_eq_left ha₁9
      rw [hmax, show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow] at hnat
      norm_num at hnat
      exact hnat
    have hs_ht : NumberField.absLogHeight₁ (2 * Real.sqrt 2) ≤ 3 * Real.log 2 / 2 := by
      have h2_alg : IsAlgebraic ℚ (2 : ℝ) := isAlgebraic_of_mem_pellField (natCast_mem_pellField 2)
      have hs2_alg : IsAlgebraic ℚ (Real.sqrt 2) :=
        isAlgebraic_of_mem_pellField sqrt_two_mem_pellField
      have hm := NumberField.absLogHeight₁_mul_le h2_alg hs2_alg
      rw [absLogHeight₁_sqrt_two] at hm
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, NumberField.absLogHeight₁_natCast] at hm
      linarith
    linarith [log_three_bounds.2, log_two_bounds.2]
  have hlog : |Real.log γ₃| ≤ 648 / 100 := by
    have ha₁_le : (a₁ : ℝ) ≤ 9 := by exact_mod_cast ha₁9
    have ha₁_ge : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁1
    have h2s2_lt : 2 * Real.sqrt 2 ≤ 3 := by
      have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hlo : 1 / 27 ≤ γ₃ := by
      dsimp [γ₃]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (a₁ : ℝ) * (2 * Real.sqrt 2) ≤ 9 * 3 := by nlinarith
      linarith
    have hhi : γ₃ ≤ 27 := by
      dsimp [γ₃]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hl1 : -Real.log 27 ≤ Real.log γ₃ := by
      rw [← Real.log_inv, show (27 : ℝ)⁻¹ = 1 / 27 by norm_num]
      exact Real.log_le_log (by norm_num) hlo
    have hl2 : Real.log γ₃ ≤ Real.log 27 := Real.log_le_log hpos hhi
    have hl27 : Real.log 27 ≤ 648 / 100 := by
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
      norm_num; linarith [log_three_bounds.2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hmem, hpos, hne, hub, max_le hht (max_le hlog (by norm_num))⟩

private theorem pell_lambda2_bound {k a₁ a₂ n m : ℕ} (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hmn : m ≤ n) (hd0 : m = n → a₂ < a₁)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    let d : ℕ := n - m
    let γ₃ : ℝ := 2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9
    γ₃ ∈ pellField ∧ 0 < γ₃ ∧ pellAlpha ^ (-(k : ℤ)) * (10 : ℝ) ^ (n : ℤ) * γ₃ ^ (1 : ℤ) - 1 ≠ 0 ∧
      |pellAlpha ^ (-(k : ℤ)) * (10 : ℝ) ^ (n : ℤ) * γ₃ ^ (1 : ℤ) - 1| ≤
        4 * pellAlpha ^ (-(k : ℝ)) ∧
      max (2 * NumberField.absLogHeight₁ γ₃) (max |Real.log γ₃| 0.16) ≤
        648 / 100 + 2 * (d : ℝ) * Real.log 10 := by
  set d : ℕ := n - m
  have hn_eq : n = m + d := by omega
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h10d_pos : (0 : ℝ) < (10 : ℝ) ^ d := by positivity
  have hsubN_lt : a₂ < a₁ * 10 ^ d := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · have hdd : d = 0 := by omega
      have ha : a₂ < a₁ := hd0 rfl
      rw [hdd, pow_zero, mul_one]; exact ha
    · have hd1 : 1 ≤ d := by omega
      have h10d : 10 ≤ 10 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 10) hd1
      nlinarith
  have hnumN : 1 ≤ 2 * (a₁ * 10 ^ d - a₂) := by omega
  have hrat_eq : ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9 =
      ((a₁ * 10 ^ d - a₂ : ℕ) : ℝ) / ((9 * 10 ^ d : ℕ) : ℝ) := by
    rw [zpow_neg, zpow_natCast]
    push_cast [Nat.cast_sub hsubN_lt.le]
    field_simp [h10d_pos.ne']
  set γ₃ : ℝ := 2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9
  have hγ_rat :
      γ₃ = (((2 * (a₁ * 10 ^ d - a₂) : ℕ) : ℝ) / ((9 * 10 ^ d : ℕ) : ℝ)) * Real.sqrt 2 := by
    dsimp [γ₃]
    rw [show 2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9 =
        (2 * (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9)) * Real.sqrt 2 by ring,
      hrat_eq]
    push_cast; ring
  have hmem : γ₃ ∈ pellField := by
    rw [hγ_rat]
    exact pellField.mul_mem
      (pellField.div_mem (natCast_mem_pellField _) (natCast_mem_pellField _))
      sqrt_two_mem_pellField
  have hpos : 0 < γ₃ := by
    rw [hγ_rat]
    have hnum_pos : (0 : ℝ) < (2 * (a₁ * 10 ^ d - a₂) : ℕ) := Nat.cast_pos.mpr hnumN
    have hden_pos : (0 : ℝ) < (9 * 10 ^ d : ℕ) := by positivity
    positivity
  have hne : pellAlpha ^ (-(k : ℤ)) * (10 : ℝ) ^ (n : ℤ) * γ₃ ^ (1 : ℤ) - 1 ≠ 0 := by
    intro h0
    have hpow : pellAlpha ^ k / Real.sqrt 2 =
        ((((2 * (a₁ * 10 ^ d - a₂) * 10 ^ m : ℕ) : ℚ) / (9 : ℚ) : ℚ) : ℝ) := by
      rw [sub_eq_zero, zpow_neg, zpow_natCast, zpow_natCast, zpow_one, hγ_rat] at h0
      have hαk : pellAlpha ^ k ≠ 0 := (pow_pos pellAlpha_pos k).ne'
      have h10n_eq : (10 : ℝ) ^ n = (10 : ℝ) ^ d * (10 : ℝ) ^ m := by rw [hn_eq, add_comm, pow_add]
      have h1 := congrArg (fun t ↦ t * (pellAlpha ^ k / Real.sqrt 2)) h0
      rw [h10n_eq] at h1
      push_cast at h1 ⊢
      field_simp [hαk, hs2.ne', h10d_pos.ne'] at h1 ⊢
      linarith
    exact pellAlpha_pow_div_sqrt_two_irrat k _ hpow
  have hbinet := pell_eq_binet k
  rw [pellAlpha_sub_pellBeta] at hbinet
  have h9 := repdigit_diff_real_eq heq
  have hlam_eq : pellAlpha ^ (-(k : ℤ)) * (10 : ℝ) ^ (n : ℤ) * γ₃ ^ (1 : ℤ) - 1 =
      -(pellBeta / pellAlpha) ^ k +
        (2 * Real.sqrt 2 * ((a₁ : ℝ) - a₂) / 9) * pellAlpha ^ (-(k : ℝ)) := by
    have hP : (Nat.pell k : ℝ) =
        pellAlpha ^ k / (2 * Real.sqrt 2) - pellBeta ^ k / (2 * Real.sqrt 2) := by
      rw [hbinet]; ring
    have hmain :
        pellAlpha ^ k / (2 * Real.sqrt 2) - ((a₁ : ℝ) * (10 : ℝ) ^ n - (a₂ : ℝ) * (10 : ℝ) ^ m) /
            9 =
          pellBeta ^ k / (2 * Real.sqrt 2) - ((a₁ : ℝ) - a₂) / 9 := by
      linarith
    have hpow10 : (10 : ℝ) ^ n * (10 : ℝ) ^ (-(d : ℤ)) = (10 : ℝ) ^ m := by
      rw [hn_eq, pow_add, zpow_neg, zpow_natCast, mul_assoc,
        mul_inv_cancel₀ h10d_pos.ne', mul_one]
    have hprod : (10 : ℝ) ^ (n : ℤ) * γ₃ ^ (1 : ℤ) =
        2 * Real.sqrt 2 * ((a₁ : ℝ) * (10 : ℝ) ^ n - (a₂ : ℝ) * (10 : ℝ) ^ m) / 9 := by
      rw [zpow_natCast, zpow_one]
      have hsub_eq : (10 : ℝ) ^ n * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) =
          (a₁ : ℝ) * (10 : ℝ) ^ n - (a₂ : ℝ) * (10 : ℝ) ^ m := by
        calc (10 : ℝ) ^ n * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ)))
            = (a₁ : ℝ) * (10 : ℝ) ^ n - (a₂ : ℝ) * ((10 : ℝ) ^ n * (10 : ℝ) ^ (-(d : ℤ))) := by ring
          _ = (a₁ : ℝ) * (10 : ℝ) ^ n - (a₂ : ℝ) * (10 : ℝ) ^ m := by rw [hpow10]
      dsimp [γ₃]
      calc (10 : ℝ) ^ n * (2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9)
          = 2 * Real.sqrt 2 *
              ((10 : ℝ) ^ n * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ)))) / 9 := by
              ring
        _ = 2 * Real.sqrt 2 * ((a₁ : ℝ) * (10 : ℝ) ^ n - (a₂ : ℝ) * (10 : ℝ) ^ m) / 9 := by
              rw [hsub_eq]
    rw [zpow_neg, zpow_natCast, mul_assoc, hprod, Real.rpow_neg pellAlpha_pos.le,
      Real.rpow_natCast, div_pow]
    have hαk : pellAlpha ^ k ≠ 0 := (pow_pos pellAlpha_pos k).ne'
    have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hmain' := congrArg (fun t ↦ t * (2 * Real.sqrt 2)) hmain
    have hs2_ne : Real.sqrt 2 ≠ 0 := hs2.ne'
    have hmain'' :
        pellAlpha ^ k - 2 * Real.sqrt 2 * (((a₁ : ℝ) * (10 : ℝ) ^ n - (a₂ : ℝ) * (10 : ℝ) ^ m) /
            9) =
          pellBeta ^ k - 2 * Real.sqrt 2 * (((a₁ : ℝ) - a₂) / 9) := by
      field_simp [hs2_ne] at hmain'
      linarith
    field_simp [hαk]
    linarith
  have hub : |pellAlpha ^ (-(k : ℤ)) * (10 : ℝ) ^ (n : ℤ) * γ₃ ^ (1 : ℤ) - 1| ≤
      4 * pellAlpha ^ (-(k : ℝ)) := by
    rw [hlam_eq]
    have htri : |-(pellBeta / pellAlpha) ^ k +
        (2 * Real.sqrt 2 * ((a₁ : ℝ) - a₂) / 9) * pellAlpha ^ (-(k : ℝ))| ≤
        |(pellBeta / pellAlpha) ^ k| +
          |(2 * Real.sqrt 2 * ((a₁ : ℝ) - a₂) / 9) * pellAlpha ^ (-(k : ℝ))| := by
      simpa using abs_add_le (-(pellBeta / pellAlpha) ^ k)
        ((2 * Real.sqrt 2 * ((a₁ : ℝ) - a₂) / 9) * pellAlpha ^ (-(k : ℝ)))
    have hba : |(pellBeta / pellAlpha) ^ k| ≤ pellAlpha ^ (-(k : ℝ)) := by
      rw [abs_pow, abs_div, abs_pellBeta_eq_inv_pellAlpha, abs_of_pos pellAlpha_pos,
        div_eq_mul_inv, Real.rpow_neg pellAlpha_pos.le, Real.rpow_natCast, ← inv_pow]
      have hnn : 0 ≤ pellAlpha⁻¹ * pellAlpha⁻¹ :=
        mul_nonneg (inv_pos.mpr pellAlpha_pos).le (inv_pos.mpr pellAlpha_pos).le
      refine pow_le_pow_left₀ hnn ?_ k
      have h1 : pellAlpha⁻¹ ≤ 1 := by
        rw [inv_eq_one_div, div_le_one pellAlpha_pos]; exact one_lt_pellAlpha.le
      nlinarith [inv_pos.mpr pellAlpha_pos]
    have ha12 : |(a₁ : ℝ) - a₂| ≤ 8 := by
      have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁1
      have h2 : (a₁ : ℝ) ≤ 9 := by exact_mod_cast ha₁9
      have h3 : (1 : ℝ) ≤ a₂ := by exact_mod_cast ha₂1
      have h4 : (a₂ : ℝ) ≤ 9 := by exact_mod_cast ha₂9
      rw [abs_le]
      exact ⟨by linarith, sub_le_iff_le_add.mpr (by linarith)⟩
    have hcoeff : |2 * Real.sqrt 2 * ((a₁ : ℝ) - a₂) / 9| ≤ 3 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      nlinarith
    have hterm2 : |(2 * Real.sqrt 2 * ((a₁ : ℝ) - a₂) / 9) * pellAlpha ^ (-(k : ℝ))| ≤
        3 * pellAlpha ^ (-(k : ℝ)) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos pellAlpha_pos _)]
      exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_pos_of_pos pellAlpha_pos _).le
    linarith
  have hht : 2 * NumberField.absLogHeight₁ γ₃ ≤ 648 / 100 + 2 * (d : ℝ) * Real.log 10 := by
    have hrat_alg :
        IsAlgebraic ℚ (((2 * (a₁ * 10 ^ d - a₂) : ℕ) : ℝ) / ((9 * 10 ^ d : ℕ) : ℝ)) :=
      isAlgebraic_of_mem_pellField
        (pellField.div_mem (natCast_mem_pellField _) (natCast_mem_pellField _))
    have hs_alg : IsAlgebraic ℚ (Real.sqrt 2) := isAlgebraic_of_mem_pellField sqrt_two_mem_pellField
    have hmul := NumberField.absLogHeight₁_mul_le hrat_alg hs_alg
    rw [← hγ_rat] at hmul
    have hden_posN : 0 < 9 * 10 ^ d := Nat.mul_pos (by decide) (pow_pos (by decide) d)
    have hnat := absLogHeight₁_nat_div_le (a := 2 * (a₁ * 10 ^ d - a₂)) hden_posN
    have hmax_le : max (2 * (a₁ * 10 ^ d - a₂)) (9 * 10 ^ d) ≤ 18 * 10 ^ d := by
      refine max_le ?_ (by omega)
      have h1 : a₁ * 10 ^ d - a₂ ≤ a₁ * 10 ^ d := Nat.sub_le _ _
      have h2 : a₁ * 10 ^ d ≤ 9 * 10 ^ d := Nat.mul_le_mul_right _ ha₁9
      omega
    have hlog_max : Real.log (max (2 * (a₁ * 10 ^ d - a₂)) (9 * 10 ^ d) : ℕ) ≤
        Real.log 18 + (d : ℝ) * Real.log 10 := by
      have hpos_m : (0 : ℝ) < (max (2 * (a₁ * 10 ^ d - a₂)) (9 * 10 ^ d) : ℕ) := by positivity
      calc Real.log (max (2 * (a₁ * 10 ^ d - a₂)) (9 * 10 ^ d) : ℕ)
          ≤ Real.log ((18 * 10 ^ d : ℕ) : ℝ) := Real.log_le_log hpos_m (Nat.cast_le.mpr hmax_le)
        _ = Real.log 18 + (d : ℝ) * Real.log 10 := by
            push_cast
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
      rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]; ring
    rw [absLogHeight₁_sqrt_two] at hmul
    linarith [log_two_bounds.2, log_three_bounds.2]
  have hlog : |Real.log γ₃| ≤ 648 / 100 + 2 * (d : ℝ) * Real.log 10 := by
    have hlo : 1 / 45 ≤ γ₃ := by
      dsimp [γ₃]
      have h2_lt : (2 : ℝ) ≤ 2 * Real.sqrt 2 := by
        have h1 : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
        linarith
      have hdiff_ge : 1 / 10 ≤ (a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ)) := by
        rcases eq_or_lt_of_le hmn with rfl | hlt
        · have hdd : d = 0 := by omega
          have ha : a₂ < a₁ := hd0 rfl
          rw [hdd]; simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
          have : (1 : ℝ) ≤ (a₁ : ℝ) - a₂ := by
            have h1 : (a₂ + 1 : ℝ) ≤ a₁ := by exact_mod_cast ha
            linarith
          linarith
        · have hd1 : 1 ≤ d := by omega
          have h10d : (10 : ℝ) ≤ (10 : ℝ) ^ d := by
            simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hd1)
          have hinv : (10 : ℝ) ^ (-(d : ℤ)) ≤ 1 / 10 := by
            rw [zpow_neg_coe_of_pos 10 (by positivity), one_div]
            exact inv_anti₀ (by norm_num) h10d
          have : (a₂ : ℝ) ≤ 9 := by exact_mod_cast ha₂9
          have : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁1
          nlinarith
      nlinarith
    have hhi : γ₃ ≤ 3 := by
      dsimp [γ₃]
      have hdiff_le : (a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ)) ≤ 9 := by
        have : (a₁ : ℝ) ≤ 9 := by exact_mod_cast ha₁9
        have : 0 ≤ (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ)) := by positivity
        linarith
      nlinarith
    have hl1 : -Real.log 45 ≤ Real.log γ₃ := by
      rw [← Real.log_inv, show (45 : ℝ)⁻¹ = 1 / 45 by norm_num]
      exact Real.log_le_log (by norm_num) hlo
    have hl2 : Real.log γ₃ ≤ Real.log 3 := Real.log_le_log hpos hhi
    have hl45 : Real.log 45 ≤ 648 / 100 := by
      rw [show (45 : ℝ) = 5 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      have hl5 : Real.log 5 ≤ 23026 / 10000 - 693 / 1000 := by
        have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        linarith [log_ten_bounds.2, log_two_bounds.1]
      linarith [log_three_bounds.2]
    have hl3 : Real.log 3 ≤ 648 / 100 := by linarith [log_three_bounds.2]
    have hd_nn : 0 ≤ 2 * (d : ℝ) * Real.log 10 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hmem, hpos, hne, hub, max_le hht (max_le hlog ?_)⟩
  have hd_nn : 0 ≤ 2 * (d : ℝ) * Real.log 10 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  linarith

/-! ### Matveev Upper Bounds and Baker–Davenport Elimination for `Nat.pell` -/

private theorem pell_matveev_step1 {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hm : 1 ≤ m) (hmn : m < n) (hnk : n < k)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    ((n - m : ℕ) : ℝ) * Real.log 10 <
      23026 / 10000 + (3936437295666 : ℝ) * (648 / 100) * (1 + Real.log k) := by
  obtain ⟨hmem, hpos, hne, hub, hA₃⟩ := pell_lambda1_bound hk ha₁1 ha₁9 ha₂1 ha₂9 hm hmn heq
  obtain ⟨hA₁, hA₂⟩ := pellField_heights_alpha_ten
  have hB1 : |((k : ℤ) : ℝ)| ≤ (k : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  have hB2 : |((-(n : ℤ) : ℤ) : ℝ)| ≤ (k : ℝ) := by
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    exact Nat.cast_le.mpr hnk.le
  have hB3 : |((1 : ℤ) : ℝ)| ≤ (k : ℝ) := by
    norm_num; exact_mod_cast (by omega : 1 ≤ k)
  have hmat := pellField_matveev_three pellAlpha_mem_pellField (natCast_mem_pellField 10) hmem
    pellAlpha_pos (by norm_num) hpos hne hB1 hB2 hB3 hA₁ hA₂ hA₃
    (by norm_num : (0 : ℝ) < 981 / 100) (by norm_num : (0 : ℝ) < 10) hub
  have hlog981 : Real.log (981 / 100 : ℝ) ≤ 23026 / 10000 :=
    (Real.log_le_log (by norm_num) (by norm_num)).trans log_ten_bounds.2
  have hk_log : 0 ≤ 1 + Real.log k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith [Real.log_nonneg hk1]
  have hrhs_le : 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 4 * (1 + Real.log 2) *
      (1 + Real.log k) * (8814 / 10000 * (46052 / 10000) * (648 / 100)) ≤
      (3936437295666 : ℝ) * (648 / 100) * (1 + Real.log k) := by
    have hpref := matveev_prefactor_le
    nlinarith
  linarith

private theorem pell_matveev_step2 {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hmn : m ≤ n) (hnk : n < k) (hd0 : m = n → a₂ < a₁)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    (k : ℝ) * Real.log pellAlpha <
      13864 / 10000 +
        (3936437295666 : ℝ) * (1 + Real.log k) *
          (648 / 100 + 2 * ((n - m : ℕ) : ℝ) * Real.log 10) := by
  obtain ⟨hmem, hpos, hne, hub, hA₃⟩ := pell_lambda2_bound ha₁1 ha₁9 ha₂1 ha₂9 hmn hd0 heq
  obtain ⟨hA₁, hA₂⟩ := pellField_heights_alpha_ten
  have hB1 : |((-(k : ℤ) : ℤ) : ℝ)| ≤ (k : ℝ) := by
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  have hB2 : |((n : ℤ) : ℝ)| ≤ (k : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]; exact Nat.cast_le.mpr hnk.le
  have hB3 : |((1 : ℤ) : ℝ)| ≤ (k : ℝ) := by
    norm_num; exact_mod_cast (by omega : 1 ≤ k)
  have hmat := pellField_matveev_three pellAlpha_mem_pellField (natCast_mem_pellField 10) hmem
    pellAlpha_pos (by norm_num) hpos hne hB1 hB2 hB3 hA₁ hA₂ hA₃
    (by norm_num : (0 : ℝ) < 4) pellAlpha_pos hub
  have hlog4 : Real.log 4 ≤ 13864 / 10000 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith [log_two_bounds.2]
  have hk_log : 0 ≤ 1 + Real.log k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith [Real.log_nonneg hk1]
  have hA3_nn : 0 ≤ 648 / 100 + 2 * ((n - m : ℕ) : ℝ) * Real.log 10 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)
    positivity
  have hrhs_le : 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 4 * (1 + Real.log 2) *
      (1 + Real.log k) *
      (8814 / 10000 * (46052 / 10000) * (648 / 100 + 2 * ((n - m : ℕ) : ℝ) * Real.log 10)) ≤
      (3936437295666 : ℝ) * (1 + Real.log k) *
        (648 / 100 + 2 * ((n - m : ℕ) : ℝ) * Real.log 10) := by
    have hpref := matveev_prefactor_le
    nlinarith [mul_nonneg hk_log hA3_nn]
  linarith

private theorem pell_initial_k_lt {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hm : 1 ≤ m) (hmn : m ≤ n) (hnk : n < k)
    (hd0 : m = n → a₂ < a₁)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    k < 15 * 10 ^ 29 := by
  by_contra! hk_big
  have hstep2 := pell_matveev_step2 hk ha₁1 ha₁9 ha₂1 ha₂9 hmn hnk hd0 heq
  have hdl10 : ((n - m : ℕ) : ℝ) * Real.log 10 ≤
      23026 / 10000 + (3936437295666 : ℝ) * (648 / 100) * (1 + Real.log k) := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have := Real.log_nonneg hk1
      positivity
    · exact (pell_matveev_step1 hk ha₁1 ha₁9 ha₂1 ha₂9 hm hlt hnk heq).le
  have hcomb : (k : ℝ) * (8813 / 10000 : ℝ) <
      13864 / 10000 +
        (3936437295666 : ℝ) * (648 / 100 + 2 * (23026 / 10000)) * (1 + Real.log k) +
        (2 * (3936437295666 : ℝ) ^ 2 * (648 / 100)) * (1 + Real.log k) ^ 2 := by
    have hkl : (k : ℝ) * (8813 / 10000 : ℝ) ≤ (k : ℝ) * Real.log pellAlpha :=
      mul_le_mul_of_nonneg_left log_pellAlpha_bounds.1 (Nat.cast_nonneg k)
    have h1 : (3936437295666 : ℝ) * (1 + Real.log k) *
        (648 / 100 + 2 * ((n - m : ℕ) : ℝ) * Real.log 10) ≤
        (3936437295666 : ℝ) * (1 + Real.log k) *
          (648 / 100 + 2 * (23026 / 10000 +
            (3936437295666 : ℝ) * (648 / 100) * (1 + Real.log k))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    linarith
  set k0 : ℝ := ((15 * 10 ^ 29 : ℕ) : ℝ)
  have hk0_pos : 0 < k0 := by positivity
  have hk0_ge_e : Real.exp 1 ≤ k0 := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    exact he3.trans (by dsimp [k0]; norm_num)
  have hk0_le_k : k0 ≤ (k : ℝ) := by dsimp [k0]; exact_mod_cast hk_big
  have hlin := one_add_log_le_mul_div (by dsimp [k0]; norm_num : 1 ≤ k0) hk0_le_k
  have hsq := one_add_log_sq_le_mul_div hk0_ge_e hk0_le_k
  have hlogk0 : 1 + Real.log k0 ≤ 70484 / 1000 := by
    have hk0_eq : k0 = 3 * (10 : ℝ) ^ 30 / 2 := by dsimp [k0]; norm_num
    rw [hk0_eq, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [log_three_bounds.2, log_ten_bounds.2, log_two_bounds.1]
  have hlin' : 1 + Real.log k ≤ (70484 / 1000 / k0) * k := by
    have hdiv : (1 + Real.log k0) / k0 ≤ (70484 / 1000) / k0 :=
      div_le_div_of_nonneg_right hlogk0 hk0_pos.le
    exact hlin.trans (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg k))
  have hsq' : (1 + Real.log k) ^ 2 ≤ ((70484 / 1000) ^ 2 / k0) * k := by
    have h0 : 0 ≤ 1 + Real.log k0 := by
      have : 1 ≤ k0 := by dsimp [k0]; norm_num
      linarith [Real.log_nonneg this]
    have hpow : (1 + Real.log k0) ^ 2 ≤ (70484 / 1000) ^ 2 := pow_le_pow_left₀ h0 hlogk0 2
    have hdiv : (1 + Real.log k0) ^ 2 / k0 ≤ (70484 / 1000) ^ 2 / k0 :=
      div_le_div_of_nonneg_right hpow hk0_pos.le
    exact hsq.trans (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg k))
  have hcontr : (k : ℝ) * (8813 / 10000 : ℝ) <
      13864 / 10000 +
        ((3936437295666 : ℝ) * (648 / 100 + 2 * (23026 / 10000)) * (70484 / 1000 / k0) +
          (2 * (3936437295666 : ℝ) ^ 2 * (648 / 100)) * ((70484 / 1000) ^ 2 / k0)) * k := by
    nlinarith
  have hnum_lt :
      13864 / 10000 +
        ((3936437295666 : ℝ) * (648 / 100 + 2 * (23026 / 10000)) * (70484 / 1000 / k0) +
          (2 * (3936437295666 : ℝ) ^ 2 * (648 / 100)) * ((70484 / 1000) ^ 2 / k0)) * k ≤
        (k : ℝ) * (8813 / 10000 : ℝ) := by
    have hcoef_lt :
        (3936437295666 : ℝ) * (648 / 100 + 2 * (23026 / 10000)) * (70484 / 1000 / k0) +
          (2 * (3936437295666 : ℝ) ^ 2 * (648 / 100)) * ((70484 / 1000) ^ 2 / k0) ≤
          7 / 10 := by
      dsimp [k0]; norm_num
    have hconst : (13864 / 10000 : ℝ) ≤ (k : ℝ) * (1 / 10) := by
      dsimp [k0] at hk0_le_k; nlinarith
    nlinarith
  linarith

private theorem pell_bd1_ineq {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hm : 1 ≤ m) (hmn : 2 ≤ n - m)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    |(k : ℝ) * (Real.log pellAlpha / Real.log 10) - n +
        Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))) / Real.log 10| <
      (45 / 10 : ℝ) * (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) := by
  have hm_lt : m < n := by omega
  obtain ⟨_, hpos, _, hub, _⟩ := pell_lambda1_bound hk ha₁1 ha₁9 ha₂1 ha₂9 hm hm_lt heq
  set γ₃ : ℝ := 9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))
  set z₁ : ℝ := (k : ℝ) * Real.log pellAlpha - n * Real.log 10 + Real.log γ₃
  have hexp : Real.exp z₁ = pellAlpha ^ (k : ℤ) * (10 : ℝ) ^ (-(n : ℤ)) * γ₃ ^ (1 : ℤ) := by
    dsimp [z₁]
    rw [Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log pellAlpha_pos,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10), Real.exp_log hpos]
    rw [zpow_natCast, zpow_neg, zpow_natCast, zpow_one, div_eq_mul_inv]
  have hd_ge2 : (100 : ℝ) ≤ (10 : ℝ) ^ (n - m) := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hmn
  have hz_small : |Real.exp z₁ - 1| < 1 / 10 := by
    rw [hexp]
    have hlt : (981 / 100 : ℝ) * (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) < 1 / 10 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv,
        div_lt_iff₀ (by positivity)]
      linarith
    exact hub.trans_lt hlt
  have hweb' : |z₁| ≤ (-Real.log (1 - 1 / 10 : ℝ) / (1 / 10 : ℝ)) * |Real.exp z₁ - 1| :=
    abs_le_mul_abs_exp_sub_one_of_lt (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) hz_small
  have hl10_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  have hlog910 : -Real.log (1 - 1 / 10 : ℝ) = Real.log 10 - 2 * Real.log 3 := by
    rw [show (1 - 1 / 10 : ℝ) = (3 : ℝ) ^ 2 / 10 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast; ring
  have hcoef : (-Real.log (1 - 1 / 10 : ℝ) / (1 / 10 : ℝ)) * (981 / 100 : ℝ) / Real.log 10 <
      45 / 10 := by
    rw [hlog910]
    have hbound : (Real.log 10 - 2 * Real.log 3) / (1 / 10 : ℝ) * (981 / 100 : ℝ) ≤
        (23026 / 10000 - 2 * (10986 / 10000)) * 10 * (981 / 100) := by
      have h1 : Real.log 10 - 2 * Real.log 3 ≤ 23026 / 10000 - 2 * (10986 / 10000) := by
        linarith [log_ten_bounds.2, log_three_bounds.1]
      linarith
    rw [div_lt_iff₀ hl10_pos]
    have hl10_lo : (23025 / 10000 : ℝ) ≤ Real.log 10 := log_ten_bounds.1
    linarith
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) := by positivity
  have hdiv : |z₁| / Real.log 10 < (45 / 10 : ℝ) * (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) := by
    calc |z₁| / Real.log 10
        ≤ ((-Real.log (1 - 1 / 10 : ℝ) / (1 / 10 : ℝ)) * |Real.exp z₁ - 1|) / Real.log 10 :=
          div_le_div_of_nonneg_right hweb' hl10_pos.le
      _ ≤ ((-Real.log (1 - 1 / 10 : ℝ) / (1 / 10 : ℝ)) *
            ((981 / 100 : ℝ) * (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)))) / Real.log 10 := by
          refine div_le_div_of_nonneg_right ?_ hl10_pos.le
          refine mul_le_mul_of_nonneg_left ?_ ?_
          · exact hexp ▸ hub
          · rw [hlog910]; have : 0 ≤ Real.log 10 - 2 * Real.log 3 := by
              rw [← hlog910]; exact neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
            positivity
      _ = ((-Real.log (1 - 1 / 10 : ℝ) / (1 / 10 : ℝ)) * (981 / 100 : ℝ) / Real.log 10) *
            (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) := by ring
      _ < (45 / 10 : ℝ) * (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_right hcoef hpow_pos
  have hrew : |(k : ℝ) * (Real.log pellAlpha / Real.log 10) - n + Real.log γ₃ / Real.log 10| =
      |z₁| / Real.log 10 := by
    conv_rhs => rw [← abs_of_pos hl10_pos, ← abs_div]
    congr 1
    dsimp [z₁]
    field_simp [hl10_pos.ne']
  rwa [hrew]

private theorem pell_d_le_35 {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hm : 1 ≤ m) (hk_lt : k < 15 * 10 ^ 29)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    n - m ≤ 35 := by
  by_cases h2 : n - m < 2
  · omega
  · have hmn : 2 ≤ n - m := by omega
    have hineq := pell_bd1_ineq hk ha₁1 ha₁9 ha₂1 ha₂9 hm hmn heq
    set τ₁ : ℝ := Real.log pellAlpha / Real.log 10
    set μ₁ : ℝ := Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))) / Real.log 10
    set M : ℕ := 15 * 10 ^ 29
    have htau_q : distInt (τ₁ * qConvTau1Big) ≤ 27 / (10 : ℝ) ^ 34 := tau1_q70_approx.2.1
    have hmu_q : 6 / (1000 : ℝ) ≤ distInt (μ₁ * qConvTau1Big) :=
      distInt_mu1Pell_q70_ge ha₁1 ha₁9
    have heps : 1 / (1000 : ℝ) ≤
        distInt (μ₁ * qConvTau1Big) - (M : ℝ) * distInt (τ₁ * qConvTau1Big) := by
      have hM : (M : ℝ) * distInt (τ₁ * qConvTau1Big) ≤
          (15 * 10 ^ 29 : ℝ) * (27 / (10 : ℝ) ^ 34) := by
        have hM_eq : (M : ℝ) = 15 * 10 ^ 29 := by dsimp [M]; norm_num
        rw [hM_eq]
        exact mul_le_mul_of_nonneg_left htau_q (by norm_num)
      norm_num at hM
      linarith
    have hq_pos : 0 < qConvTau1Big := by decide
    have hε_pos :
        0 < distInt (μ₁ * qConvTau1Big) - (M : ℝ) * distInt (τ₁ * qConvTau1Big) :=
      lt_of_lt_of_le (by norm_num) heps
    have hk_leM : ((k : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_lt.le
    have hineq' : |((k : ℤ) : ℝ) * τ₁ - ((n : ℤ) : ℝ) + μ₁| <
        (45 / 10 : ℝ) * (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) := hineq
    have hdp := dujellaPetho_of_pos hq_pos (by norm_num : (0 : ℝ) < 45 / 10)
      (by norm_num : (1 : ℝ) < 10) (Int.natCast_nonneg k) hk_leM (n : ℤ) hε_pos hineq'
    set ε : ℝ := distInt (μ₁ * qConvTau1Big) - (M : ℝ) * distInt (τ₁ * qConvTau1Big)
    have hq_posR : 0 < (45 / 10 : ℝ) * qConvTau1Big :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr hq_pos)
    have hlog_lt : Real.log ((45 / 10 : ℝ) * qConvTau1Big / ε) ≤ Real.log ((10 : ℝ) ^ 36) := by
      refine Real.log_le_log (div_pos hq_posR (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]
      have hcmpZ : 45 * (qConvTau1Big : ℤ) * 100 ≤ (10 : ℤ) ^ 36 := by decide
      have hcmp : (45 / 10 : ℝ) * qConvTau1Big ≤ (10 : ℝ) ^ 36 * (1 / 1000 : ℝ) := by
        have hcmpR : 45 * (qConvTau1Big : ℝ) * 100 ≤ (10 : ℝ) ^ 36 := by exact_mod_cast hcmpZ
        linarith
      exact hcmp.trans (mul_le_mul_of_nonneg_left heps (by positivity))
    have hl10_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
    have hdp' : ((n - m : ℕ) : ℝ) < 36 := by
      calc ((n - m : ℕ) : ℝ) < Real.log ((45 / 10 : ℝ) * qConvTau1Big / ε) / Real.log 10 := hdp
        _ ≤ Real.log ((10 : ℝ) ^ 36) / Real.log 10 :=
            div_le_div_of_nonneg_right hlog_lt hl10_pos.le
        _ = 36 := by rw [Real.log_pow]; field_simp [hl10_pos.ne']; ring
    have hnat : n - m < 36 := by exact_mod_cast hdp'
    omega

private theorem pell_bootstrapped_k_lt {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁)
    (ha₁9 : a₁ ≤ 9) (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hmn : m ≤ n) (hnk : n < k)
    (hd0 : m = n → a₂ < a₁) (hd35 : n - m ≤ 35)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    k < 3 * 10 ^ 16 := by
  by_contra! hk_big
  have hstep2 := pell_matveev_step2 hk ha₁1 ha₁9 ha₂1 ha₂9 hmn hnk hd0 heq
  have hd_le : ((n - m : ℕ) : ℝ) * Real.log 10 ≤ 35 * (23026 / 10000 : ℝ) := by
    have hdR : ((n - m : ℕ) : ℝ) ≤ 35 := by exact_mod_cast hd35
    exact mul_le_mul hdR log_ten_bounds.2 (Real.log_nonneg (by norm_num)) (by norm_num)
  have hcomb : (k : ℝ) * (8813 / 10000 : ℝ) <
      13864 / 10000 +
        (3936437295666 : ℝ) * (648 / 100 + 2 * 35 * (23026 / 10000)) * (1 + Real.log k) := by
    have hkl : (k : ℝ) * (8813 / 10000 : ℝ) ≤ (k : ℝ) * Real.log pellAlpha :=
      mul_le_mul_of_nonneg_left log_pellAlpha_bounds.1 (Nat.cast_nonneg k)
    have h1 : (3936437295666 : ℝ) * (1 + Real.log k) *
        (648 / 100 + 2 * ((n - m : ℕ) : ℝ) * Real.log 10) ≤
        (3936437295666 : ℝ) * (1 + Real.log k) *
          (648 / 100 + 2 * 35 * (23026 / 10000)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    linarith
  set k1 : ℝ := ((3 * 10 ^ 16 : ℕ) : ℝ)
  have hk1_pos : 0 < k1 := by positivity
  have hk1_le : k1 ≤ (k : ℝ) := by dsimp [k1]; exact_mod_cast hk_big
  have hlin := one_add_log_le_mul_div (by dsimp [k1]; norm_num) hk1_le
  have hlogk1 : 1 + Real.log k1 ≤ 38941 / 1000 := by
    have hk1_eq : k1 = 3 * (10 : ℝ) ^ 16 := by dsimp [k1]; norm_num
    rw [hk1_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [log_three_bounds.2, log_ten_bounds.2]
  have hlin' : 1 + Real.log k ≤ (38941 / 1000 / k1) * k := by
    have hdiv : (1 + Real.log k1) / k1 ≤ (38941 / 1000) / k1 :=
      div_le_div_of_nonneg_right hlogk1 hk1_pos.le
    exact hlin.trans (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg k))
  have hcontr : (k : ℝ) * (8813 / 10000 : ℝ) <
      13864 / 10000 +
        ((3936437295666 : ℝ) * (648 / 100 + 2 * 35 * (23026 / 10000)) *
          (38941 / 1000 / k1)) * k := by
    nlinarith
  have hnum_lt :
      13864 / 10000 +
        ((3936437295666 : ℝ) * (648 / 100 + 2 * 35 * (23026 / 10000)) *
          (38941 / 1000 / k1)) * k ≤
        (k : ℝ) * (8813 / 10000 : ℝ) := by
    have hcoef_lt :
        (3936437295666 : ℝ) * (648 / 100 + 2 * 35 * (23026 / 10000)) * (38941 / 1000 / k1) ≤
          86 / 100 := by
      dsimp [k1]; norm_num
    have hconst : (13864 / 10000 : ℝ) ≤ (k : ℝ) * (2 / 100) := by
      dsimp [k1] at hk1_le; nlinarith
    nlinarith
  linarith

private theorem pell_d_le_19 {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hm : 1 ≤ m) (hk_lt : k < 3 * 10 ^ 16)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    n - m ≤ 19 := by
  by_cases h2 : n - m < 2
  · omega
  · have hmn : 2 ≤ n - m := by omega
    have hineq := pell_bd1_ineq hk ha₁1 ha₁9 ha₂1 ha₂9 hm hmn heq
    set τ₁ : ℝ := Real.log pellAlpha / Real.log 10
    set μ₁ : ℝ := Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))) / Real.log 10
    set M : ℕ := 3 * 10 ^ 16
    have htau_q : distInt (τ₁ * qConvTau1Small) ≤ 45 / (10 : ℝ) ^ 20 := tau1_q42_approx.2.1
    have hmu_q : 26 / (1000 : ℝ) ≤ distInt (μ₁ * qConvTau1Small) :=
      distInt_mu1Pell_q42_ge ha₁1 ha₁9
    have heps : 12 / (1000 : ℝ) ≤
        distInt (μ₁ * qConvTau1Small) - (M : ℝ) * distInt (τ₁ * qConvTau1Small) := by
      have hM : (M : ℝ) * distInt (τ₁ * qConvTau1Small) ≤
          (3 * 10 ^ 16 : ℝ) * (45 / (10 : ℝ) ^ 20) := by
        have hM_eq : (M : ℝ) = 3 * 10 ^ 16 := by dsimp [M]; norm_num
        rw [hM_eq]
        exact mul_le_mul_of_nonneg_left htau_q (by norm_num)
      norm_num at hM
      linarith
    have hq_pos : 0 < qConvTau1Small := by decide
    have hε_pos :
        0 < distInt (μ₁ * qConvTau1Small) - (M : ℝ) * distInt (τ₁ * qConvTau1Small) :=
      lt_of_lt_of_le (by norm_num) heps
    have hk_leM : ((k : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_lt.le
    have hineq' : |((k : ℤ) : ℝ) * τ₁ - ((n : ℤ) : ℝ) + μ₁| <
        (45 / 10 : ℝ) * (10 : ℝ) ^ (-((n - m : ℕ) : ℝ)) := hineq
    have hdp := dujellaPetho_of_pos hq_pos (by norm_num : (0 : ℝ) < 45 / 10)
      (by norm_num : (1 : ℝ) < 10) (Int.natCast_nonneg k) hk_leM (n : ℤ) hε_pos hineq'
    set ε : ℝ := distInt (μ₁ * qConvTau1Small) - (M : ℝ) * distInt (τ₁ * qConvTau1Small)
    have hq_posR : 0 < (45 / 10 : ℝ) * qConvTau1Small :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr hq_pos)
    have hlog_lt : Real.log ((45 / 10 : ℝ) * qConvTau1Small / ε) ≤ Real.log ((10 : ℝ) ^ 20) := by
      refine Real.log_le_log (div_pos hq_posR (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]
      have hcmpZ : 45 * (qConvTau1Small : ℤ) * 100 ≤ (10 : ℤ) ^ 20 * 12 := by decide
      have hcmp : (45 / 10 : ℝ) * qConvTau1Small ≤ (10 : ℝ) ^ 20 * (12 / 1000 : ℝ) := by
        have hcmpR : 45 * (qConvTau1Small : ℝ) * 100 ≤ (10 : ℝ) ^ 20 * 12 := by exact_mod_cast hcmpZ
        linarith
      exact hcmp.trans (mul_le_mul_of_nonneg_left heps (by positivity))
    have hl10_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
    have hdp' : ((n - m : ℕ) : ℝ) < 20 := by
      calc ((n - m : ℕ) : ℝ) < Real.log ((45 / 10 : ℝ) * qConvTau1Small / ε) / Real.log 10 := hdp
        _ ≤ Real.log ((10 : ℝ) ^ 20) / Real.log 10 :=
            div_le_div_of_nonneg_right hlog_lt hl10_pos.le
        _ = 20 := by rw [Real.log_pow]; field_simp [hl10_pos.ne']; ring
    have hnat : n - m < 20 := by exact_mod_cast hdp'
    omega

private theorem pell_k_lt_65 {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9) (hmn : m ≤ n) (hnk : n < k) (hd0 : m = n → a₂ < a₁)
    (hd19 : n - m ≤ 19) (hk_lt : k < 3 * 10 ^ 16)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    False := by
  obtain ⟨_, hpos, _, hub, _⟩ := pell_lambda2_bound ha₁1 ha₁9 ha₂1 ha₂9 hmn hd0 heq
  set d : ℕ := n - m
  set γ₃ : ℝ := 2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9
  set z₂ : ℝ := (n : ℝ) * Real.log 10 - k * Real.log pellAlpha + Real.log γ₃
  have hexp : Real.exp z₂ = pellAlpha ^ (-(k : ℤ)) * (10 : ℝ) ^ (n : ℤ) * γ₃ ^ (1 : ℤ) := by
    dsimp [z₂]
    rw [Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10),
      Real.exp_nat_mul, Real.exp_log pellAlpha_pos, Real.exp_log hpos]
    rw [zpow_neg, zpow_natCast, zpow_natCast, zpow_one, div_eq_mul_inv, mul_comm (pellAlpha ^ k)⁻¹]
  have hα5 : 82 < pellAlpha ^ 5 := by
    have h5 : Nat.pell 5 = 29 := by decide
    have hQ5 : Nat.pellLucas 5 = 82 := by decide
    have hex := pellAlpha_pow_eq_add_mul_sqrt_two 5
    rw [h5, hQ5] at hex
    have hrt : (41 : ℝ) < 29 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    norm_num at hex
    linarith
  have hα65 : (82 : ℝ) ^ 13 < pellAlpha ^ 65 := by
    rw [show (65 : ℕ) = 5 * 13 from rfl, pow_mul]
    exact pow_lt_pow_left₀ hα5 (by positivity) (by decide)
  have hαk_ge : (82 : ℝ) ^ 13 ≤ pellAlpha ^ k := by
    have h65 : pellAlpha ^ 65 ≤ pellAlpha ^ k := pow_le_pow_right₀ one_lt_pellAlpha.le (by omega)
    exact hα65.le.trans h65
  have hz_small : |Real.exp z₂ - 1| < 1 / 20 := by
    rw [hexp]
    have hpow : pellAlpha ^ (-(k : ℝ)) ≤ ((82 : ℝ) ^ 13)⁻¹ := by
      rw [Real.rpow_neg pellAlpha_pos.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) hαk_ge
    have h82inv : ((82 : ℝ) ^ 13)⁻¹ < 1 / 80 := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      norm_num
    exact hub.trans_lt (by linarith)
  have hweb := abs_le_mul_abs_exp_sub_one_of_lt (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num) hz_small
  have hlα_pos : 0 < Real.log pellAlpha := Real.log_pos one_lt_pellAlpha
  have hlog_1920 : -Real.log (1 - 1 / 20 : ℝ) ≤ 1 / 19 := by
    rw [show (1 - 1 / 20 : ℝ) = (20 / 19 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 19)
    linarith
  have hcoef : (-Real.log (1 - 1 / 20 : ℝ) / (1 / 20 : ℝ)) * 4 / Real.log pellAlpha < 48 / 10 := by
    have hnum : (-Real.log (1 - 1 / 20 : ℝ) / (1 / 20 : ℝ)) * 4 ≤ 80 / 19 := by linarith
    rw [div_lt_iff₀ hlα_pos]
    linarith [log_pellAlpha_bounds.1]
  have hrpow_pos : 0 < pellAlpha ^ (-(k : ℝ)) := Real.rpow_pos_of_pos pellAlpha_pos _
  have hdiv : |z₂| / Real.log pellAlpha < (48 / 10 : ℝ) * pellAlpha ^ (-(k : ℝ)) := by
    calc |z₂| / Real.log pellAlpha
        ≤ ((-Real.log (1 - 1 / 20 : ℝ) / (1 / 20 : ℝ)) * |Real.exp z₂ - 1|) / Real.log pellAlpha :=
          div_le_div_of_nonneg_right hweb hlα_pos.le
      _ ≤ ((-Real.log (1 - 1 / 20 : ℝ) / (1 / 20 : ℝ)) * (4 * pellAlpha ^ (-(k : ℝ)))) /
            Real.log pellAlpha := by
          refine div_le_div_of_nonneg_right ?_ hlα_pos.le
          refine mul_le_mul_of_nonneg_left (hexp ▸ hub) ?_
          have hlog_nn : 0 ≤ -Real.log (1 - 1 / 20 : ℝ) :=
            neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
          positivity
      _ = ((-Real.log (1 - 1 / 20 : ℝ) / (1 / 20 : ℝ)) * 4 / Real.log pellAlpha) *
            pellAlpha ^ (-(k : ℝ)) := by ring
      _ < (48 / 10 : ℝ) * pellAlpha ^ (-(k : ℝ)) := mul_lt_mul_of_pos_right hcoef hrpow_pos
  have hineq : |(n : ℝ) * (Real.log 10 / Real.log pellAlpha) - k +
      Real.log γ₃ / Real.log pellAlpha| < (48 / 10 : ℝ) * pellAlpha ^ (-(k : ℝ)) := by
    have hrew : |(n : ℝ) * (Real.log 10 / Real.log pellAlpha) - k +
        Real.log γ₃ / Real.log pellAlpha| = |z₂| / Real.log pellAlpha := by
      conv_rhs => rw [← abs_of_pos hlα_pos, ← abs_div]
      congr 1; dsimp [z₂]; field_simp [hlα_pos.ne']
    rwa [hrew]
  set τ₂ : ℝ := Real.log 10 / Real.log pellAlpha
  set μ₂ : ℝ := Real.log γ₃ / Real.log pellAlpha
  set M : ℕ := 3 * 10 ^ 16
  have htau_q : distInt (τ₂ * qConvTau2) ≤ 7 / (10 : ℝ) ^ 22 := distInt_tau2_q46_le
  have hmu_q : 215 / (1000000 : ℝ) ≤ distInt (μ₂ * qConvTau2) :=
    distInt_mu2Pell_q46_ge hd19 ha₁1 ha₁9 ha₂1 ha₂9 (fun h ↦ hd0 (by omega))
  have heps : 19 / (100000 : ℝ) ≤
      distInt (μ₂ * qConvTau2) - (M : ℝ) * distInt (τ₂ * qConvTau2) := by
    have hM : (M : ℝ) * distInt (τ₂ * qConvTau2) ≤
        (3 * 10 ^ 16 : ℝ) * (7 / (10 : ℝ) ^ 22) := by
      have hM_eq : (M : ℝ) = 3 * 10 ^ 16 := by dsimp [M]; norm_num
      rw [hM_eq]
      exact mul_le_mul_of_nonneg_left htau_q (by norm_num)
    norm_num at hM
    linarith
  have hq_pos : 0 < qConvTau2 := by decide
  have hε_pos :
      0 < distInt (μ₂ * qConvTau2) - (M : ℝ) * distInt (τ₂ * qConvTau2) :=
    lt_of_lt_of_le (by norm_num) heps
  have hn_leM : ((n : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hnk.trans hk_lt).le
  have hineq' : |((n : ℤ) : ℝ) * τ₂ - ((k : ℤ) : ℝ) + μ₂| <
      (48 / 10 : ℝ) * pellAlpha ^ (-(k : ℝ)) := hineq
  have hdp := dujellaPetho_of_pos hq_pos (by norm_num : (0 : ℝ) < 48 / 10)
    one_lt_pellAlpha (Int.natCast_nonneg n) hn_leM (k : ℤ) hε_pos hineq'
  set ε : ℝ := distInt (μ₂ * qConvTau2) - (M : ℝ) * distInt (τ₂ * qConvTau2)
  have hq_posR : 0 < (48 / 10 : ℝ) * qConvTau2 :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr hq_pos)
  have hlog_lt : Real.log ((48 / 10 : ℝ) * qConvTau2 / ε) < Real.log (pellAlpha ^ 65) := by
    refine Real.log_lt_log (div_pos hq_posR (by linarith)) ?_
    rw [div_lt_iff₀ (by linarith)]
    have hcmpZ : 48 * (qConvTau2 : ℤ) * 10000 < (82 : ℤ) ^ 13 * 19 := by decide
    have hcmp : (48 / 10 : ℝ) * qConvTau2 < (82 : ℝ) ^ 13 * (19 / 100000 : ℝ) := by
      have hcmpR : 48 * (qConvTau2 : ℝ) * 10000 < (82 : ℝ) ^ 13 * 19 := by exact_mod_cast hcmpZ
      linarith
    have h2 : (82 : ℝ) ^ 13 * (19 / 100000 : ℝ) < pellAlpha ^ 65 * (19 / 100000 : ℝ) := by
      nlinarith
    have h3 : pellAlpha ^ 65 * (19 / 100000 : ℝ) ≤ pellAlpha ^ 65 * ε :=
      mul_le_mul_of_nonneg_left heps (by positivity)
    linarith
  have hdp' : (k : ℝ) < 65 := by
    calc (k : ℝ) < Real.log ((48 / 10 : ℝ) * qConvTau2 / ε) / Real.log pellAlpha := hdp
      _ < Real.log (pellAlpha ^ 65) / Real.log pellAlpha :=
          div_lt_div_of_pos_right hlog_lt hlα_pos
      _ = 65 := by rw [Real.log_pow]; field_simp [hlα_pos.ne']; ring
  have hk65 : k < 65 := by exact_mod_cast hdp'
  omega

/-! ### Main Theorem `\label{Main}` and Concrete Witnesses -/

/-- **Characterization of Pell numbers expressible as differences of two repdigits**: for every
positive integer `k ≥ 1`, `P_k` is expressible as a difference of two base-`10` repdigits
`a₁ · (10^n - 1) / 9 - a₂ · (10^m - 1) / 9` (`n ≥ 2`, `m ≥ 1`, `1 ≤ a₁, a₂ ≤ 9`) if and only if
`k ∈ {2, 3, 4, 5, 6}`. -/
theorem pell_repdigit_diff_iff {k : ℕ} (hk : 1 ≤ k) :
    IsPellRepdigitDiff k ↔ k ∈ ({2, 3, 4, 5, 6} : Finset ℕ) := by
  by_cases hk65 : k ≤ 65
  · exact isPellRepdigitDiff_iff_of_le_65 hk hk65
  · have hk66 : 66 ≤ k := by omega
    refine ⟨fun hdiff ↦ False.elim ?_, fun hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hmem <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at * <;> omega⟩
    obtain ⟨a₁, a₂, n, m, ha₁1, ha₁9, ha₂1, ha₂9, _, hm, heq⟩ := hdiff
    obtain ⟨hmn, hd0⟩ := isPellRepdigitDiff_m_le_n hk ha₁9 ha₂1 heq
    have hnk : n < k := (two_mul_lt_add_three_of_pell_eq_diff hk66 hm hmn ha₁1 ha₂9 heq).2
    have hk_init := pell_initial_k_lt hk66 ha₁1 ha₁9 ha₂1 ha₂9 hm hmn hnk hd0 heq
    have hd35 := pell_d_le_35 hk66 ha₁1 ha₁9 ha₂1 ha₂9 hm hk_init heq
    have hk_boot := pell_bootstrapped_k_lt hk66 ha₁1 ha₁9 ha₂1 ha₂9 hmn hnk hd0 hd35 heq
    have hd19 := pell_d_le_19 hk66 ha₁1 ha₁9 ha₂1 ha₂9 hm hk_boot heq
    exact pell_k_lt_65 hk66 ha₁1 ha₁9 ha₂1 ha₂9 hmn hnk hd0 hd19 hk_boot heq

/-- **Value classification of Pell numbers expressible as differences of two repdigits**: for every
positive integer `k ≥ 1`, if `P_k` is expressible as a difference of two base-`10` repdigits
(`n ≥ 2`, `m ≥ 1`, `1 ≤ a₁, a₂ ≤ 9`), then `P_k ∈ {2, 5, 12, 29, 70}`. -/
theorem pell_mem_of_isPellRepdigitDiff {k : ℕ} (hk : 1 ≤ k) (h : IsPellRepdigitDiff k) :
    Nat.pell k ∈ ({2, 5, 12, 29, 70} : Finset ℕ) := by
  have hk_mem := (pell_repdigit_diff_iff hk).mp h
  fin_cases hk_mem <;> decide

/-- Explicit base-`10` repdigit-difference identities for the five solutions `P_2 = 2 = 11 - 9`,
`P_3 = 5 = 11 - 6`, `P_4 = 12 = 111 - 99`, `P_5 = 29 = 33 - 4`, and `P_6 = 70 = 77 - 7`. -/
theorem pell_repdigit_diff_witnesses :
    (Nat.pell 2 : ℤ) = (1 * Nat.repunit 10 2 : ℤ) - (9 * Nat.repunit 10 1 : ℤ) ∧
    (Nat.pell 3 : ℤ) = (1 * Nat.repunit 10 2 : ℤ) - (6 * Nat.repunit 10 1 : ℤ) ∧
    (Nat.pell 4 : ℤ) = (1 * Nat.repunit 10 3 : ℤ) - (9 * Nat.repunit 10 2 : ℤ) ∧
    (Nat.pell 5 : ℤ) = (3 * Nat.repunit 10 2 : ℤ) - (4 * Nat.repunit 10 1 : ℤ) ∧
    (Nat.pell 6 : ℤ) = (7 * Nat.repunit 10 2 : ℤ) - (7 * Nat.repunit 10 1 : ℤ) := by
  decide

end Papers.arxiv_2310_08422
