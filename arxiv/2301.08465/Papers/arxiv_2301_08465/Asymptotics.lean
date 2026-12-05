module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Tang, "Hinged-rulers fold in
   $2-\Theta(\frac{1}{2^{n/4}})$", arXiv:2301.08465 (v1), https://arxiv.org/abs/2301.08465v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2301_08465.LowerBound
public import Papers.arxiv_2301_08465.UpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tight Exponential Asymptotics of the Hinged-Ruler Fit

Combines the random-walk upper bound (`fit_le_upper_general`) and the explicit palindromic lower
bound (`le_fit_of_ge_three`) to establish the two-sided quantitative estimates
`1 / (16 * 2^(n / 4)) ≤ 2 - fit n ≤ 2 / 2^(n / 4)` for `n ≥ 3` and the asymptotic relation
`(fun n ↦ 2 - fit n) =Θ[Filter.atTop] (fun n ↦ 1 / 2^(n / 4))` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_08465.div_sixteen_mul_two_rpow_le_two_sub_fit`: explicit lower bound
  `1 / (16 * 2^(n / 4)) ≤ 2 - fit n` for every `n : ℕ`.
- `Papers.arxiv_2301_08465.two_sub_fit_le_two_div_two_rpow`: explicit upper bound
  `2 - fit n ≤ 2 / 2^(n / 4)` for `n ≥ 3`.
- `Papers.arxiv_2301_08465.two_sub_fit_isTheta`: asymptotic equivalence
  `(fun n : ℕ ↦ 2 - fit n) =Θ[Filter.atTop] (fun n : ℕ ↦ 1 / 2^(n / 4))`.

## Source correspondence

Formalizes the headline asymptotic bound `p_n = 2 - Θ(1 / 2^(n / 4))` stated in the title,
abstract, and Section 1 (`stepcover.tex:22, 29, 87-95`) of Colin Tang (`arXiv:2301.08465v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08465

/-- For every `n : ℕ`, the gap `2 - p_n` satisfies `1 / (16 * 2^(n / 4)) ≤ 2 - fit n`. -/
theorem div_sixteen_mul_two_rpow_le_two_sub_fit (n : ℕ) :
    1 / (16 * (2 : ℝ) ^ ((n : ℝ) / 4)) ≤ 2 - fit n := by
  have hfit := fit_le_upper_general n
  set q : ℕ := (n + 3) / 4
  have hq_nat : 4 * q ≤ n + 3 := Nat.mul_div_le (n + 3) 4
  have hq_real : ((q + 3 : ℕ) : ℝ) ≤ (n : ℝ) / 4 + 4 := by
    have h1 : (4 : ℝ) * (q : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast hq_nat
    push_cast
    linarith
  have hrpow_le : (2 : ℝ) ^ (q + 3) ≤ 16 * (2 : ℝ) ^ ((n : ℝ) / 4) := by
    calc
      (2 : ℝ) ^ (q + 3) = (2 : ℝ) ^ (((q + 3 : ℕ) : ℝ)) := (Real.rpow_natCast 2 (q + 3)).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 4 + 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_real
      _ = (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_add (by norm_num) ((n : ℝ) / 4) 4
      _ = 16 * (2 : ℝ) ^ ((n : ℝ) / 4) := by
        have h4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        rw [h4]
        ring
  have hpow_ge : (8 : ℝ) ≤ (2 : ℝ) ^ (q + 3) := by
    have h3 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (q + 3) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 3 q)
    norm_num at h3
    exact h3
  have hden_pos : 0 < (2 : ℝ) ^ (q + 3) - 7 := by linarith
  have hdiv : 1 / (16 * (2 : ℝ) ^ ((n : ℝ) / 4)) ≤ 1 / ((2 : ℝ) ^ (q + 3) - 7) :=
    one_div_le_one_div_of_le hden_pos (by linarith)
  linarith

/-- For every `n ≥ 3`, the gap `2 - p_n` satisfies `2 - fit n ≤ 2 / 2^(n / 4)`. -/
theorem two_sub_fit_le_two_div_two_rpow {n : ℕ} (hn : 3 ≤ n) :
    2 - fit n ≤ 2 / (2 : ℝ) ^ ((n : ℝ) / 4) := by
  have hfit := le_fit_of_ge_three hn
  set k : ℕ := (n + 1) / 4
  have hk1 : 1 ≤ k := by omega
  have hnk_nat : n ≤ 4 * (k + 1) := by omega
  have hnk_real : (n : ℝ) / 4 ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnk_nat
    linarith
  have hrpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by norm_num) ((n : ℝ) / 4)
  have hrpow_le : (2 : ℝ) ^ ((n : ℝ) / 4) ≤ 2 * (3 * (2 : ℝ) ^ (k - 1) - 1) := by
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    have hpow_k1 : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
      have hk_eq : k + 1 = (k - 1) + 2 := by omega
      rw [hk_eq, pow_add]
      ring
    calc
      (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hnk_real
      _ = (2 : ℝ) ^ (k + 1) := Real.rpow_natCast 2 (k + 1)
      _ = 4 * (2 : ℝ) ^ (k - 1) := hpow_k1
      _ ≤ 2 * (3 * (2 : ℝ) ^ (k - 1) - 1) := by linarith
  have hden_pos : 0 < 3 * (2 : ℝ) ^ (k - 1) - 1 := by
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hdiv : 1 / (3 * (2 : ℝ) ^ (k - 1) - 1) ≤ 2 / (2 : ℝ) ^ ((n : ℝ) / 4) := by
    rw [div_le_div_iff₀ hden_pos hrpow_pos]
    linarith
  linarith

/-- Tight asymptotic behavior of the worst-case hinged-ruler fit:
`2 - p_n = Θ(1 / 2^(n / 4))` as `n → ∞`. -/
theorem two_sub_fit_isTheta :
    (fun n : ℕ ↦ 2 - fit n) =Θ[Filter.atTop] (fun n : ℕ ↦ 1 / (2 : ℝ) ^ ((n : ℝ) / 4)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 2 ?_, Asymptotics.IsBigO.of_bound 16 ?_⟩
  · refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
    have hgap_nn : 0 ≤ 2 - fit n := sub_nonneg.mpr (fit_le_two n)
    have hrpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / 4) :=
      Real.rpow_pos_of_pos (by norm_num) ((n : ℝ) / 4)
    have hinv_nn : 0 ≤ 1 / (2 : ℝ) ^ ((n : ℝ) / 4) := one_div_nonneg.mpr hrpow_pos.le
    rw [Real.norm_of_nonneg hgap_nn, Real.norm_of_nonneg hinv_nn]
    calc
      2 - fit n ≤ 2 / (2 : ℝ) ^ ((n : ℝ) / 4) := two_sub_fit_le_two_div_two_rpow hn
      _ = 2 * (1 / (2 : ℝ) ^ ((n : ℝ) / 4)) := by ring
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hgap_nn : 0 ≤ 2 - fit n := sub_nonneg.mpr (fit_le_two n)
    have hrpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / 4) :=
      Real.rpow_pos_of_pos (by norm_num) ((n : ℝ) / 4)
    have hinv_nn : 0 ≤ 1 / (2 : ℝ) ^ ((n : ℝ) / 4) := one_div_nonneg.mpr hrpow_pos.le
    rw [Real.norm_of_nonneg hinv_nn, Real.norm_of_nonneg hgap_nn]
    have hlow := div_sixteen_mul_two_rpow_le_two_sub_fit n
    have h16_pos : 0 < 16 * (2 : ℝ) ^ ((n : ℝ) / 4) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 16)
    have hlhs : 16 * (1 / (16 * (2 : ℝ) ^ ((n : ℝ) / 4))) = 1 / (2 : ℝ) ^ ((n : ℝ) / 4) := by
      have hne : (2 : ℝ) ^ ((n : ℝ) / 4) ≠ 0 := hrpow_pos.ne'
      field_simp [hne]
    linarith

end Papers.arxiv_2301_08465
