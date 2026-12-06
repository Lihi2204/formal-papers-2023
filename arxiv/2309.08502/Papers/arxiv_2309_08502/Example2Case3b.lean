module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2309_08502.Example2Structure
public import Papers.arxiv_2309_08502.Examples

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_08502.Example2GeneralCases
import Papers.arxiv_2309_08502.Example2Resultant

/-!
# Case 3b (`E + 1 ≤ m - ℓ`) Archimedean Closure for Example 2

This internal support module proves `contra_subcase_E_add_one_le` (split into `p = 2`, `p = 3`, and
`5 ≤ p`) for `Papers.arxiv_2309_08502.Example2General`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

private lemma pow_three_le_pow_two_sub6 : ∀ v : ℕ, 2 ≤ v → 3 ^ v ≤ 2 ^ (6 * v - 6)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | v + 3, _ => by
    have ih := pow_three_le_pow_two_sub6 (v + 2) (by omega)
    have hexp : 6 * (v + 3) - 6 = (6 * (v + 2) - 6) + 6 := by omega
    calc
      3 ^ (v + 3) = 3 ^ (v + 2) * 3 := pow_succ _ _
      _ ≤ 2 ^ (6 * (v + 2) - 6) * 64 := Nat.mul_le_mul ih (by decide)
      _ = 2 ^ (6 * (v + 3) - 6) := by rw [hexp, pow_add]; norm_num

private lemma pow_three_le_pow_two_sub24 : ∀ v : ℕ, 2 ≤ v → 3 ^ (5 * v) ≤ 2 ^ (20 * v - 24)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | v + 3, _ => by
    have ih := pow_three_le_pow_two_sub24 (v + 2) (by omega)
    have hexp1 : 5 * (v + 3) = 5 * (v + 2) + 5 := by omega
    have hexp2 : 20 * (v + 3) - 24 = (20 * (v + 2) - 24) + 20 := by omega
    rw [hexp1, hexp2, pow_add, pow_add]
    exact Nat.mul_le_mul ih (by decide)

private lemma contra_subcase_E_add_one_le_p2 {ℓ j m k d aP aX vX dX : ℕ} {ε : ℤ}
    (hp : Nat.Prime 2) (hℓ4 : 4 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m)
    (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (haX1 : 1 ≤ aX) (haXℓ : aX < ℓ) (haX_le : aX ≤ dX) (hvX1 : 1 ≤ vX) (hv_le : 2 * vX ≤ aX)
    {P Q X hX hY : ℤ[X]} (hmulPQ : example2Poly 2 ℓ j m k d ε = P * Q)
    (hXP : (X = P ∧ aX = aP ∧ (hX.coeff 0).natAbs = 1 ∧
        |((X.eval 0 : ℤ) : ℝ)| = (2 : ℝ) ^ aP) ∨
      (X = Q ∧ aX = ℓ - aP ∧ 1 ≤ m - aP - aX ∧
        |((X.eval 0 : ℤ) : ℝ)| = (2 : ℝ) ^ (m - aP)))
    (hX_deg : X.natDegree = dX) (hdX_pos : 0 < dX) (hhX_deg : hX.natDegree = dX)
    (hXlc : X.leadingCoeff.natAbs = 1) (hX0_ne : X.eval 0 ≠ 0)
    (hX0_ge : (2 : ℝ) ^ aX ≤ |((X.eval 0 : ℤ) : ℝ)|)
    (hevX_p_r : |((X.eval (2 : ℤ) : ℤ) : ℝ)| = (2 : ℝ) ^ (aX + vX))
    (hXp : (X.eval (2 : ℤ)).natAbs = 2 ^ (aX + vX))
    (hcomp : X.comp (C (2 : ℤ) * Polynomial.X) = C ((2 : ℤ) ^ aX) * hX)
    (hhXY : hX * hY = example2ScaledPoly 2 ℓ j m k d ε)
    (hgt : ∀ i, aX < i → (2 : ℤ) ∣ hX.coeff i) (hfa : ¬ (2 : ℤ) ∣ hX.coeff aX)
    (hsepX : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < (1 / 2 : ℝ) ∨ (4 : ℝ) < ‖θ‖)
    (hsepFX : ∀ θ : ℂ, aeval θ X = 0 → aeval θ (example2Poly 2 ℓ j m k d ε) = 0) :
    False := by
  have hsepX_p : ∀ θ : ℂ, aeval θ X = 0 →
      ‖θ‖ < 1 / ((2 : ℕ) : ℝ) ∨ ((2 : ℕ) : ℝ) ^ 2 < ‖θ‖ := fun θ hθ ↦ by
    have := hsepX θ hθ; norm_num at this ⊢; exact this
  by_cases hm2j : m ≤ 2 * j
  · have hc_out_sep : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < (1 / 2 : ℝ) ∨ (16 : ℝ) < ‖θ‖ := by
      intro θ hθ
      rcases hsepX θ hθ with hin | hout
      · exact Or.inl hin
      · right
        have := norm_gt_p_pow_four_of_le_two_mul_j hp (by omega) hj (by omega) hk hd1 hε hm2j
          (hsepFX θ hθ) (by norm_num at hout ⊢; exact hout)
        norm_num at this ⊢; exact this
    obtain ⟨r, s, hrs, hf2, hf1, _, _, _⟩ :=
      factor_root_product_bounds (by omega) hXlc hX0_ne hp hsepX_p
        (c_in := 1 / 2) (c_out := 16) (by norm_num) (by norm_num) (by norm_num) hc_out_sep
    norm_num at hf1 hf2 hevX_p_r
    rw [hevX_p_r] at hf1 hf2
    have hf1' : (3 : ℝ) ^ r * (7 / 8 : ℝ) ^ s < (2 : ℝ) ^ vX := by
      have hle : (3 : ℝ) ^ r * (7 / 8 : ℝ) ^ s * (2 : ℝ) ^ aX < (2 : ℝ) ^ (aX + vX) := by
        calc
          (3 : ℝ) ^ r * (7 / 8 : ℝ) ^ s * (2 : ℝ) ^ aX
              ≤ (3 : ℝ) ^ r * (7 / 8 : ℝ) ^ s * |((X.eval 0 : ℤ) : ℝ)| := by gcongr
          _ < (2 : ℝ) ^ (aX + vX) := hf1
      rw [pow_add, mul_comm ((2 : ℝ) ^ aX) ((2 : ℝ) ^ vX)] at hle
      exact lt_of_mul_lt_mul_right hle (by positivity)
    have hr1 : 1 ≤ r := by
      by_contra hr0_neg
      have hr_eq : r = 0 := by omega
      subst hr_eq
      simp only [pow_zero, one_mul] at hf2
      have h1 : (2 : ℝ) ^ (2 * s) ≤ (14 : ℝ) ^ s := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ^ 2 ≤ 14) s
      have h2 : (2 : ℝ) ^ (aX + vX) ≤ (2 : ℝ) ^ (2 * s) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hprod : (3 : ℝ) ^ (2 * r) * (7 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s <
        (2 : ℝ) ^ (3 * r + 5 * s) := by
      have hf1_c : (3 : ℝ) ^ r * (7 : ℝ) ^ s < (2 : ℝ) ^ (vX + 3 * s) := by
        rw [div_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_div_assoc',
          div_lt_iff₀ (by positivity)] at hf1'
        rw [pow_add]; linarith
      have hf2_c : (3 : ℝ) ^ r * (7 : ℝ) ^ s * (2 : ℝ) ^ s < (2 : ℝ) ^ (r + aX + vX) := by
        rw [div_pow, show (14 : ℝ) = 7 * 2 by norm_num, mul_pow, div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)] at hf2
        calc
          (3 : ℝ) ^ r * (7 : ℝ) ^ s * (2 : ℝ) ^ s
              = (3 : ℝ) ^ r * ((7 : ℝ) ^ s * (2 : ℝ) ^ s) := by ring
          _ < (2 : ℝ) ^ (aX + vX) * (2 : ℝ) ^ r := hf2
          _ = (2 : ℝ) ^ (r + aX + vX) := by rw [← pow_add]; congr 1; ring
      have hmul := mul_lt_mul'' hf1_c hf2_c (by positivity) (by positivity)
      have hpow_le : (2 : ℝ) ^ (vX + 3 * s) * (2 : ℝ) ^ (r + aX + vX) ≤
          (2 : ℝ) ^ (3 * r + 5 * s) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc
        (3 : ℝ) ^ (2 * r) * (7 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s
            = ((3 : ℝ) ^ r * (7 : ℝ) ^ s) * ((3 : ℝ) ^ r * (7 : ℝ) ^ s * (2 : ℝ) ^ s) := by
          rw [two_mul r, two_mul s, pow_add, pow_add]; ring
        _ < (2 : ℝ) ^ (vX + 3 * s) * (2 : ℝ) ^ (r + aX + vX) := hmul
        _ ≤ (2 : ℝ) ^ (3 * r + 5 * s) := hpow_le
    have hlhs_ge : (2 : ℝ) ^ (3 * r + 5 * s) ≤
        (3 : ℝ) ^ (2 * r) * (7 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s := by
      have h98 : (2 : ℝ) ^ (3 * r) ≤ (3 : ℝ) ^ (2 * r) := by
        rw [pow_mul, pow_mul]; gcongr; norm_num
      have h98s : (2 : ℝ) ^ (5 * s) ≤ (7 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s := by
        calc
          (2 : ℝ) ^ (5 * s) = (2 : ℝ) ^ (4 * s) * (2 : ℝ) ^ s := by rw [← pow_add]; congr 1; omega
          _ ≤ (7 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s := by
            rw [pow_mul, pow_mul]; gcongr; norm_num
      rw [pow_add]
      simpa [mul_assoc] using mul_le_mul h98 h98s (by positivity) (by positivity)
    linarith
  · push Not at hm2j
    by_cases hk3 : 3 * (m - j) ≤ k - j - 1
    · have hc_sep : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < (1 / 4 : ℝ) ∨ (8 : ℝ) < ‖θ‖ := by
        intro θ hθ
        rcases hsepX θ hθ with hin | hout
        · left
          have := norm_lt_c_in_of_two_mul_j_lt hp (by omega) hj (by omega) hk hd1 hε hm2j
            (hsepFX θ hθ) (by norm_num at hin ⊢; exact hin)
          norm_num at this ⊢; exact this
        · right
          exact norm_gt_eight_of_p_two (by omega) hj (by omega) hk hd1 hε hk3 (hsepFX θ hθ) hout
      obtain ⟨r, s, hrs, hf2, hf1, _, _, _⟩ :=
        factor_root_product_bounds (by omega) hXlc hX0_ne hp hsepX_p
          (c_in := 1 / 4) (c_out := 8) (by norm_num) (by norm_num) (by norm_num) hc_sep
      norm_num at hf1 hf2 hevX_p_r
      rw [hevX_p_r] at hf1 hf2
      have hf1_c : (7 : ℝ) ^ r * (3 : ℝ) ^ s < (2 : ℝ) ^ (vX + 2 * s) := by
        have hle : (7 : ℝ) ^ r * (3 / 4 : ℝ) ^ s * (2 : ℝ) ^ aX < (2 : ℝ) ^ (aX + vX) := by
          calc
            (7 : ℝ) ^ r * (3 / 4 : ℝ) ^ s * (2 : ℝ) ^ aX
                ≤ (7 : ℝ) ^ r * (3 / 4 : ℝ) ^ s * |((X.eval 0 : ℤ) : ℝ)| := by gcongr
            _ < (2 : ℝ) ^ (aX + vX) := hf1
        rw [pow_add, mul_comm ((2 : ℝ) ^ aX) ((2 : ℝ) ^ vX)] at hle
        have h0 := lt_of_mul_lt_mul_right hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ aX)
        rw [div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_div_assoc',
          div_lt_iff₀ (by positivity)] at h0
        rw [pow_add]; exact h0
      have hf2_c : (7 : ℝ) ^ r * (3 : ℝ) ^ s * (2 : ℝ) ^ s < (2 : ℝ) ^ (2 * r + aX + vX) := by
        rw [div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)] at hf2
        rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow] at hf2
        calc
          (7 : ℝ) ^ r * (3 : ℝ) ^ s * (2 : ℝ) ^ s = (7 : ℝ) ^ r * ((3 : ℝ) ^ s * (2 : ℝ) ^ s) := by
            ring
          _ < (2 : ℝ) ^ (aX + vX) * (2 : ℝ) ^ (2 * r) := hf2
          _ = (2 : ℝ) ^ (2 * r + aX + vX) := by rw [← pow_add]; congr 1; ring
      by_cases hr0 : r = 0
      · subst hr0
        simp only [pow_zero, one_mul, mul_zero, zero_add] at hf2_c
        have h36 : (2 : ℝ) ^ (4 * s) < (2 : ℝ) ^ (2 * aX + 2 * vX) := by
          have h1 : (2 : ℝ) ^ (4 * s) ≤ ((3 : ℝ) ^ s * (2 : ℝ) ^ s) ^ 2 := by
            rw [← mul_pow, ← pow_mul, show s * 2 = 2 * s by ring,
              show (4 : ℕ) * s = 2 * (2 * s) by ring, pow_mul]
            exact pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) ^ 2 ≤ 3 * 2) (2 * s)
          have h2 : ((3 : ℝ) ^ s * (2 : ℝ) ^ s) ^ 2 < ((2 : ℝ) ^ (aX + vX)) ^ 2 :=
            pow_lt_pow_left₀ hf2_c (by positivity) (by decide : 2 ≠ 0)
          rw [← pow_mul, show (aX + vX) * 2 = 2 * aX + 2 * vX by ring] at h2
          exact h1.trans_lt h2
        have : 4 * s < 2 * aX + 2 * vX :=
          (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h36
        omega
      · have hprod : (7 : ℝ) ^ (2 * r) * (3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s <
            (2 : ℝ) ^ (4 * r + 4 * s) := by
          have hmul := mul_lt_mul'' hf1_c hf2_c (by positivity) (by positivity)
          have hpow : (2 : ℝ) ^ (vX + 2 * s) * (2 : ℝ) ^ (2 * r + aX + vX) ≤
              (2 : ℝ) ^ (4 * r + 4 * s) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc
            (7 : ℝ) ^ (2 * r) * (3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s
                = ((7 : ℝ) ^ r * (3 : ℝ) ^ s) * ((7 : ℝ) ^ r * (3 : ℝ) ^ s * (2 : ℝ) ^ s) := by
              rw [two_mul r, two_mul s, pow_add, pow_add]; ring
            _ < (2 : ℝ) ^ (vX + 2 * s) * (2 : ℝ) ^ (2 * r + aX + vX) := hmul
            _ ≤ (2 : ℝ) ^ (4 * r + 4 * s) := hpow
        have hlhs : (2 : ℝ) ^ (4 * r + 4 * s) ≤
            (7 : ℝ) ^ (2 * r) * (3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s := by
          have h1 : (2 : ℝ) ^ (4 * r) ≤ (7 : ℝ) ^ (2 * r) := by
            rw [show 4 * r = 2 * (2 * r) by ring, pow_mul]
            exact pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) ^ 2 ≤ 7) (2 * r)
          have h2 : (2 : ℝ) ^ (4 * s) ≤ (3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s := by
            calc
              (2 : ℝ) ^ (4 * s) = (2 : ℝ) ^ (3 * s) * (2 : ℝ) ^ s := by
                rw [← pow_add]; congr 1; omega
              _ ≤ (3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ s := by
                have h32 : (2 : ℝ) ^ (3 * s) ≤ (3 : ℝ) ^ (2 * s) := by
                  rw [pow_mul, pow_mul]; gcongr; norm_num
                gcongr
          rw [pow_add]
          simpa [mul_assoc] using mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
    · push Not at hk3
      have hc_sep : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < (1 / 8 : ℝ) ∨ (4 : ℝ) < ‖θ‖ := by
        intro θ hθ
        rcases hsepX θ hθ with hin | hout
        · left
          exact norm_lt_one_eighth_of_p_two (by omega) hj (by omega) hk hd1 hε hm2j hk3
            (hsepFX θ hθ) (by norm_num at hin ⊢; exact hin)
        · right; exact hout
      obtain ⟨r, s, hrs, hf2, hf1, _, _, _⟩ :=
        factor_root_product_bounds (by omega) hXlc hX0_ne hp hsepX_p
          (c_in := 1 / 8) (c_out := 4) (by norm_num) (by norm_num) (by norm_num) hc_sep
      norm_num at hf1 hf2 hevX_p_r
      rw [hevX_p_r] at hf1 hf2
      have hM_lb : 4 * ℓ + 3 ≤ m - ℓ := by omega
      rcases hXP with ⟨rfl, rfl, hhX0, _⟩ | ⟨rfl, haX_eq, hm_sub, hX0_eq⟩
      · have hf2_4 : ((15 / 8 : ℝ) ^ 4) ^ r * ((2 : ℝ) ^ 4) ^ s < (2 : ℝ) ^ (4 * (aX + vX)) := by
          have hpow4 := pow_lt_pow_left₀ hf2 (by positivity) (by decide : 4 ≠ 0)
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r 4, pow_mul, mul_comm s 4,
            pow_mul] at hpow4
          rw [mul_comm 4 (aX + vX)]; exact hpow4
        have h3d : 3 * dX < 4 * (aX + vX) := by
          have h15 : (2 : ℝ) ^ 3 ≤ (15 / 8 : ℝ) ^ 4 := by norm_num
          have h16 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 4 := by norm_num
          have hlhs_lt : (2 : ℝ) ^ (3 * dX) < (2 : ℝ) ^ (4 * (aX + vX)) := by
            calc
              (2 : ℝ) ^ (3 * dX) = ((2 : ℝ) ^ 3) ^ r * ((2 : ℝ) ^ 3) ^ s := by
                rw [← hX_deg, ← hrs, mul_add, pow_add, pow_mul, pow_mul]
              _ ≤ ((15 / 8 : ℝ) ^ 4) ^ r * ((2 : ℝ) ^ 4) ^ s := by gcongr
              _ < (2 : ℝ) ^ (4 * (aX + vX)) := hf2_4
          exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlhs_lt
        exact contradiction_resultant_p_two (M := m - ℓ) (vP := vX) (dP := dX)
          hℓ4 hj (by omega) hk (by omega) le_rfl hM_lb haX1 haXℓ haX_le
          h3d hv_le hXlc hhX0 hhX_deg hcomp hhXY hgt hfa
          (by simpa using hXp) hc_sep
      · have hs_lt : s < aX + vX := by
          have h1 : (1 : ℝ) ≤ (15 / 8 : ℝ) ^ r := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ^ s ≤ (15 / 8 : ℝ) ^ r * (2 : ℝ) ^ s :=
            calc
              (2 : ℝ) ^ s = 1 * (2 : ℝ) ^ s := (one_mul _).symm
              _ ≤ (15 / 8 : ℝ) ^ r * (2 : ℝ) ^ s := mul_le_mul_of_nonneg_right h1 (by positivity)
          exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (h2.trans_lt hf2)
        have hm_lt : m - aP < aX + vX + s := by
          rw [hX0_eq] at hf1
          have h1 : (1 : ℝ) ≤ (15 : ℝ) ^ r := one_le_pow₀ (by norm_num)
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ s * (2 : ℝ) ^ (m - aP) := by positivity
          have h2 : (1 / 2 : ℝ) ^ s * (2 : ℝ) ^ (m - aP) ≤
              (15 : ℝ) ^ r * (1 / 2 : ℝ) ^ s * (2 : ℝ) ^ (m - aP) := by
            have := mul_le_mul_of_nonneg_right h1 hnn
            linarith
          have h3 := h2.trans_lt hf1
          rw [div_pow, one_pow, one_div, mul_comm ((2 : ℝ) ^ s)⁻¹, ← div_eq_mul_inv,
            div_lt_iff₀ (by positivity), ← pow_add] at h3
          exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h3
        omega

private lemma contra_subcase_E_add_one_le_p3 {ℓ j m k d aP aX vX dX δX : ℕ} {ε : ℤ}
    (hp : Nat.Prime 3) (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m)
    (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (haX1 : 1 ≤ aX) (_haXℓ : aX < ℓ) (haX_le : aX ≤ dX) (hvX1 : 1 ≤ vX) (hv_le : 6 * vX ≤ aX + 5)
    (hδX_le : δX ≤ 2) {P Q X : ℤ[X]} (hmulPQ : example2Poly 3 ℓ j m k d ε = P * Q)
    (hXP : (X = P ∧ aX = aP ∧ |((X.eval 0 : ℤ) : ℝ)| = (3 : ℝ) ^ aP) ∨
      (X = Q ∧ aX = ℓ - aP ∧ 1 ≤ m - aP - aX ∧
        |((X.eval 0 : ℤ) : ℝ)| = (3 : ℝ) ^ (m - aP)))
    (hX_deg : X.natDegree = dX) (hdX_pos : 0 < dX) (hXlc : X.leadingCoeff.natAbs = 1)
    (hX0_ne : X.eval 0 ≠ 0) (hX0_ge : (3 : ℝ) ^ aX ≤ |((X.eval 0 : ℤ) : ℝ)|)
    (hevX_p_r : |((X.eval (3 : ℤ) : ℤ) : ℝ)| = (3 : ℝ) ^ (aX + vX) * (δX : ℝ))
    (hsepX : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < 1 / (3 : ℝ) ∨ (3 : ℝ) ^ 2 < ‖θ‖)
    (hsepFX : ∀ θ : ℂ, aeval θ X = 0 → aeval θ (example2Poly 3 ℓ j m k d ε) = 0) :
    False := by
  have hδX_le_r : (δX : ℝ) ≤ 2 := by exact_mod_cast hδX_le
  by_cases hm2j : m ≤ 2 * j
  · have hc_out_sep : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < 1 / (3 : ℝ) ∨ (81 : ℝ) < ‖θ‖ := by
      intro θ hθ
      rcases hsepX θ hθ with hin | hout
      · exact Or.inl hin
      · right
        have := norm_gt_p_pow_four_of_le_two_mul_j hp hℓ hj (by omega) hk hd1 hε hm2j
          (hsepFX θ hθ) hout
        norm_num at this ⊢; exact this
    obtain ⟨r, s, hrs, hf2, hf1, _, _, _⟩ :=
      factor_root_product_bounds (by omega) hXlc hX0_ne hp hsepX
        (by norm_num) le_rfl (by norm_num) hc_out_sep
    norm_num at hf1 hf2 hevX_p_r
    rw [hevX_p_r] at hf1 hf2
    have ha_le : aX ≤ r + s := by omega
    have hf1_c : (8 : ℝ) ^ r * (26 : ℝ) ^ s < (3 : ℝ) ^ (vX + 3 * s) * 2 := by
      have hle : (8 : ℝ) ^ r * (26 / 27 : ℝ) ^ s * (3 : ℝ) ^ aX <
          (3 : ℝ) ^ (aX + vX) * 2 := by
        calc
          (8 : ℝ) ^ r * (26 / 27 : ℝ) ^ s * (3 : ℝ) ^ aX
              ≤ (8 : ℝ) ^ r * (26 / 27 : ℝ) ^ s * |((X.eval 0 : ℤ) : ℝ)| := by gcongr
          _ < (3 : ℝ) ^ (aX + vX) * (δX : ℝ) := hf1
          _ ≤ (3 : ℝ) ^ (aX + vX) * 2 := by gcongr
      rw [pow_add, mul_assoc ((3 : ℝ) ^ aX), mul_comm ((3 : ℝ) ^ aX)] at hle
      have h0 := lt_of_mul_lt_mul_right hle (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ aX)
      rw [div_pow, show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_div_assoc',
        div_lt_iff₀ (by positivity)] at h0
      rw [pow_add]; linarith
    have hf2_c : (8 : ℝ) ^ r * (26 : ℝ) ^ s * (3 : ℝ) ^ s <
        (3 : ℝ) ^ (r + aX + vX) * 2 := by
      have h2 : (8 / 3 : ℝ) ^ r * (78 : ℝ) ^ s < (3 : ℝ) ^ (aX + vX) * 2 := by
        have : (3 : ℝ) ^ (aX + vX) * (δX : ℝ) ≤ (3 : ℝ) ^ (aX + vX) * 2 := by gcongr
        exact hf2.trans_le this
      rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h2
      rw [show (78 : ℝ) = 26 * 3 by norm_num, mul_pow] at h2
      calc
        (8 : ℝ) ^ r * (26 : ℝ) ^ s * (3 : ℝ) ^ s = (8 : ℝ) ^ r * ((26 : ℝ) ^ s * (3 : ℝ) ^ s) := by
          ring
        _ < (3 : ℝ) ^ (aX + vX) * 2 * (3 : ℝ) ^ r := h2
        _ = (3 : ℝ) ^ (r + aX + vX) * 2 := by rw [mul_right_comm, ← pow_add]; congr 2; ring
    by_cases hr0 : r = 0
    · subst hr0
      simp only [pow_zero, one_mul] at hf2
      have h3s_lt : (3 : ℝ) ^ (3 * s) < (3 : ℝ) ^ (aX + vX) := by
        have h1 : (2 : ℝ) * (3 : ℝ) ^ (3 * s) ≤ (78 : ℝ) ^ s := by
          have h2s : (2 : ℝ) ≤ (2 : ℝ) ^ s := le_self_pow₀ (by norm_num) (by omega)
          calc
            (2 : ℝ) * (3 : ℝ) ^ (3 * s) ≤ (2 : ℝ) ^ s * (3 : ℝ) ^ (3 * s) := by gcongr
            _ = (54 : ℝ) ^ s := by rw [pow_mul, ← mul_pow]; congr 1; norm_num
            _ ≤ (78 : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
        have h2 : (78 : ℝ) ^ s < (3 : ℝ) ^ (aX + vX) * 2 := by
          have : (3 : ℝ) ^ (aX + vX) * (δX : ℝ) ≤ (3 : ℝ) ^ (aX + vX) * 2 := by gcongr
          exact hf2.trans_le this
        linarith
      have : 3 * s < aX + vX := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h3s_lt
      omega
    · have hprod : (8 : ℝ) ^ (2 * r) * (26 : ℝ) ^ (2 * s) <
          (3 : ℝ) ^ (r + aX + 2 * vX + 2 * s) * 4 := by
        have hmul := mul_lt_mul'' hf1_c hf2_c (by positivity) (by positivity)
        have hlhs : ((8 : ℝ) ^ r * (26 : ℝ) ^ s) * ((8 : ℝ) ^ r * (26 : ℝ) ^ s * (3 : ℝ) ^ s) =
            (8 : ℝ) ^ (2 * r) * (26 : ℝ) ^ (2 * s) * (3 : ℝ) ^ s := by
          rw [two_mul r, two_mul s, pow_add, pow_add]; ring
        have hrhs : (3 : ℝ) ^ (vX + 3 * s) * 2 * ((3 : ℝ) ^ (r + aX + vX) * 2) =
            ((3 : ℝ) ^ (r + aX + 2 * vX + 2 * s) * 4) * (3 : ℝ) ^ s := by
          have hexp : vX + 3 * s + (r + aX + vX) = (r + aX + 2 * vX + 2 * s) + s := by ring
          rw [mul_mul_mul_comm, ← pow_add, hexp, pow_add]; ring
        rw [hlhs, hrhs] at hmul
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      have hsq : (8 : ℝ) ^ (4 * r) * (26 : ℝ) ^ (4 * s) <
          (3 : ℝ) ^ (2 * r + 2 * aX + 4 * vX + 4 * s + 3) := by
        have h2 := pow_lt_pow_left₀ hprod (by positivity) (by decide : 2 ≠ 0)
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
        have hl : (8 : ℝ) ^ (2 * r * 2) * (26 : ℝ) ^ (2 * s * 2) =
            (8 : ℝ) ^ (4 * r) * (26 : ℝ) ^ (4 * s) := by congr 2 <;> ring
        have hr : (3 : ℝ) ^ ((r + aX + 2 * vX + 2 * s) * 2) * (4 : ℝ) ^ 2 <
            (3 : ℝ) ^ (2 * r + 2 * aX + 4 * vX + 4 * s + 3) := by
          rw [pow_add, show (3 : ℝ) ^ 3 = 27 by norm_num,
            show (r + aX + 2 * vX + 2 * s) * 2 = 2 * r + 2 * aX + 4 * vX + 4 * s by ring]
          have : (16 : ℝ) < 27 := by norm_num
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (2 * r + 2 * aX + 4 * vX + 4 * s)]
        rw [hl] at h2; exact h2.trans hr
      have hlhs : (3 : ℝ) ^ (7 * r + 11 * s) ≤ (8 : ℝ) ^ (4 * r) * (26 : ℝ) ^ (4 * s) := by
        have h1 : (3 : ℝ) ^ (7 * r) ≤ (8 : ℝ) ^ (4 * r) := by
          rw [pow_mul, pow_mul]; gcongr; norm_num
        have h2 : (3 : ℝ) ^ (11 * s) ≤ (26 : ℝ) ^ (4 * s) := by
          rw [pow_mul, pow_mul]; gcongr; norm_num
        rw [pow_add]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hexp_lt : 7 * r + 11 * s < 2 * r + 2 * aX + 4 * vX + 4 * s + 3 :=
        (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp (hlhs.trans_lt hsq)
      have hs0 : s = 0 := by omega
      have hr_le2 : r ≤ 2 := by omega
      have hv1 : vX = 1 := by omega
      subst hs0 hv1
      simp only [pow_zero, mul_one, mul_zero, add_zero, pow_one] at hf1_c
      have h8_le : (8 : ℝ) ≤ (8 : ℝ) ^ r := le_self_pow₀ (by norm_num) (by omega)
      linarith
  · push Not at hm2j
    have hc_sep : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < (1 / 9 : ℝ) ∨ (9 : ℝ) < ‖θ‖ := by
      intro θ hθ
      rcases hsepX θ hθ with hin | hout
      · left
        have := norm_lt_c_in_of_two_mul_j_lt hp hℓ hj (by omega) hk hd1 hε hm2j
          (hsepFX θ hθ) hin
        norm_num at this ⊢; exact this
      · right; norm_num at hout ⊢; exact hout
    obtain ⟨r, s, hrs, hf2, hf1, _, _, hr0_fn⟩ :=
      factor_root_product_bounds (by omega) hXlc hX0_ne hp hsepX
        (c_in := 1 / 9) (c_out := 9) (by norm_num) (by norm_num) (by norm_num) hc_sep
    norm_num at hf1 hf2 hevX_p_r
    rw [hevX_p_r] at hf1 hf2
    have ha_le : aX ≤ r + s := by omega
    have hf1_c : (26 : ℝ) ^ r * (2 : ℝ) ^ s < (3 : ℝ) ^ (vX + s) * 2 := by
      have hle : (26 : ℝ) ^ r * (2 / 3 : ℝ) ^ s * (3 : ℝ) ^ aX <
          (3 : ℝ) ^ (aX + vX) * 2 := by
        calc
          (26 : ℝ) ^ r * (2 / 3 : ℝ) ^ s * (3 : ℝ) ^ aX
              ≤ (26 : ℝ) ^ r * (2 / 3 : ℝ) ^ s * |((X.eval 0 : ℤ) : ℝ)| := by gcongr
          _ < (3 : ℝ) ^ (aX + vX) * (δX : ℝ) := hf1
          _ ≤ (3 : ℝ) ^ (aX + vX) * 2 := by gcongr
      rw [pow_add, mul_assoc ((3 : ℝ) ^ aX), mul_comm ((3 : ℝ) ^ aX)] at hle
      have h0 := lt_of_mul_lt_mul_right hle (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ aX)
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)] at h0
      rw [pow_add]; linarith
    have hf2_c : (26 : ℝ) ^ r * (2 : ℝ) ^ s * (3 : ℝ) ^ s <
        (3 : ℝ) ^ (2 * r + aX + vX) * 2 := by
      have h2 : (26 / 9 : ℝ) ^ r * (6 : ℝ) ^ s < (3 : ℝ) ^ (aX + vX) * 2 := by
        have : (3 : ℝ) ^ (aX + vX) * (δX : ℝ) ≤ (3 : ℝ) ^ (aX + vX) * 2 := by gcongr
        exact hf2.trans_le this
      rw [div_pow, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)] at h2
      rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow] at h2
      calc
        (26 : ℝ) ^ r * (2 : ℝ) ^ s * (3 : ℝ) ^ s = (26 : ℝ) ^ r * ((2 : ℝ) ^ s * (3 : ℝ) ^ s) := by
          ring
        _ < (3 : ℝ) ^ (aX + vX) * 2 * (3 : ℝ) ^ (2 * r) := h2
        _ = (3 : ℝ) ^ (2 * r + aX + vX) * 2 := by rw [mul_right_comm, ← pow_add]; congr 2; ring
    by_cases hr0 : r = 0
    · subst hr0
      simp only [pow_zero, one_mul, mul_zero, zero_add] at hf2_c
      have h2s_lt : 2 ^ (s - 1) < 3 ^ vX := by
        have h1 : (2 : ℝ) ^ s * (3 : ℝ) ^ s < (3 : ℝ) ^ (s + vX) * 2 := by
          have h3_le : (3 : ℝ) ^ (aX + vX) ≤ (3 : ℝ) ^ (s + vX) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        have h2eq : (2 : ℝ) ^ (s - 1) * 2 = (2 : ℝ) ^ s := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s), pow_succ]
        have h2 : ((2 : ℝ) ^ (s - 1) * 2) * (3 : ℝ) ^ s < ((3 : ℝ) ^ vX * 2) * (3 : ℝ) ^ s := by
          rw [h2eq]
          rw [pow_add] at h1
          linarith [h1]
        have h2' := lt_of_mul_lt_mul_right h2 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ s)
        have h2'' := lt_of_mul_lt_mul_right h2' (by norm_num : (0 : ℝ) ≤ 2)
        exact_mod_cast h2''
      by_cases hv1 : vX = 1
      · subst hv1
        have hs_le2 : s ≤ 2 := by
          by_contra hlt3
          have hpow : 2 ^ 2 ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rcases hXP with ⟨rfl, rfl, hX0_eq⟩ | ⟨rfl, haX_eq, hm_sub, hX0_eq⟩
        · have hr0_lt := hr0_fn rfl
          rw [hX0_eq] at hr0_lt
          have hpow : (3 : ℝ) ^ aX ≤ (9 : ℝ) ^ s := by
            rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        · rw [hX0_eq] at hf1
          have hle : (2 / 3 : ℝ) ^ s * (3 : ℝ) ^ (m - aP) < (3 : ℝ) ^ (aX + 1) * 2 := by
            have : (3 : ℝ) ^ (aX + 1) * (δX : ℝ) ≤ (3 : ℝ) ^ (aX + 1) * 2 := by gcongr
            simpa using hf1.trans_le this
          rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hle
          have hm_eq : m - aP = (m - ℓ) + aX := by omega
          rw [hm_eq, pow_add, ← mul_assoc, show (3 : ℝ) ^ (aX + 1) * 2 * (3 : ℝ) ^ s =
              (3 : ℝ) ^ (1 + s) * 2 * (3 : ℝ) ^ aX by rw [pow_add, pow_add]; ring] at hle
          have hcancel : (2 : ℝ) ^ s * (3 : ℝ) ^ (m - ℓ) < (3 : ℝ) ^ (1 + s) * 2 :=
            lt_of_mul_lt_mul_right hle (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ aX)
          have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
            have : 2 ≤ 2 ^ s := le_self_pow₀ (by decide) (by omega)
            exact_mod_cast this
          have h3_lt : (3 : ℝ) ^ (m - ℓ) < (3 : ℝ) ^ (1 + s) := by nlinarith
          have : m - ℓ < 1 + s := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h3_lt
          omega
      · have h3le2 := pow_three_le_pow_two_sub6 vX (by omega)
        have hpow_le : 2 ^ (6 * vX - 6) ≤ 2 ^ (s - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · have hprod : (26 : ℝ) ^ (2 * r) * (4 : ℝ) ^ s < (3 : ℝ) ^ (2 * r + aX + 2 * vX) * 4 := by
        have hmul := mul_lt_mul'' hf1_c hf2_c (by positivity) (by positivity)
        have hlhs : ((26 : ℝ) ^ r * (2 : ℝ) ^ s) * ((26 : ℝ) ^ r * (2 : ℝ) ^ s * (3 : ℝ) ^ s) =
            ((26 : ℝ) ^ (2 * r) * (4 : ℝ) ^ s) * (3 : ℝ) ^ s := by
          rw [two_mul r, pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
        have hrhs : (3 : ℝ) ^ (vX + s) * 2 * ((3 : ℝ) ^ (2 * r + aX + vX) * 2) =
            ((3 : ℝ) ^ (2 * r + aX + 2 * vX) * 4) * (3 : ℝ) ^ s := by
          have hexp : vX + s + (2 * r + aX + vX) = (2 * r + aX + 2 * vX) + s := by ring
          rw [mul_mul_mul_comm, ← pow_add, hexp, pow_add]; ring
        rw [hlhs, hrhs] at hmul
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      have hsq : (26 : ℝ) ^ (4 * r) * (16 : ℝ) ^ s < (3 : ℝ) ^ (4 * r + 2 * aX + 4 * vX + 3) := by
        have h2 := pow_lt_pow_left₀ hprod (by positivity) (by decide : 2 ≠ 0)
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
        have hl : (26 : ℝ) ^ (2 * r * 2) * (4 : ℝ) ^ (s * 2) =
            (26 : ℝ) ^ (4 * r) * (16 : ℝ) ^ s := by
          rw [show (4 : ℝ) ^ (s * 2) = ((4 : ℝ) ^ 2) ^ s by rw [mul_comm, pow_mul],
            show (4 : ℝ) ^ 2 = 16 by norm_num]; congr 2; ring
        have hr : (3 : ℝ) ^ ((2 * r + aX + 2 * vX) * 2) * (4 : ℝ) ^ 2 <
            (3 : ℝ) ^ (4 * r + 2 * aX + 4 * vX + 3) := by
          rw [pow_add, show (3 : ℝ) ^ 3 = 27 by norm_num,
            show (2 * r + aX + 2 * vX) * 2 = 4 * r + 2 * aX + 4 * vX by ring]
          have : (16 : ℝ) < 27 := by norm_num
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (4 * r + 2 * aX + 4 * vX)]
        rw [hl] at h2; exact h2.trans hr
      have hlhs : (3 : ℝ) ^ (11 * r + 2 * s) ≤ (26 : ℝ) ^ (4 * r) * (16 : ℝ) ^ s := by
        have h1 : (3 : ℝ) ^ (11 * r) ≤ (26 : ℝ) ^ (4 * r) := by
          rw [pow_mul, pow_mul]; gcongr; norm_num
        have h2 : (3 : ℝ) ^ (2 * s) ≤ (16 : ℝ) ^ s := by
          rw [pow_mul]; gcongr; norm_num
        rw [pow_add]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hexp1 : 11 * r + 2 * s < 4 * r + 2 * aX + 4 * vX + 3 :=
        (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp (hlhs.trans_lt hsq)
      have h5r : 5 * r ≤ 4 * vX + 2 := by omega
      have hf2_4 : (26 : ℝ) ^ (4 * r) * (2 : ℝ) ^ (4 * s) * (3 : ℝ) ^ (4 * s) <
          (3 : ℝ) ^ (8 * r + 4 * aX + 4 * vX) * 16 := by
        have h4 := pow_lt_pow_left₀ hf2_c (by positivity) (by decide : 4 ≠ 0)
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h4
        rw [show r * 4 = 4 * r by ring, show s * 4 = 4 * s by ring,
          show (2 * r + aX + vX) * 4 = 8 * r + 4 * aX + 4 * vX by ring,
          show (2 : ℝ) ^ 4 = 16 by norm_num] at h4
        exact h4
      have hpow_24 : 2 ^ (4 * s - 4) < 3 ^ (r + 4 * vX) := by
        by_cases hs0 : s = 0
        · subst hs0; simp only [mul_zero, zero_tsub, pow_zero]
          exact one_lt_pow₀ (by decide) (by omega)
        · have hs1 : 1 ≤ s := by omega
          have hl : (3 : ℝ) ^ (11 * r + 4 * s) * (2 : ℝ) ^ (4 * s - 4) * 16 ≤
              (26 : ℝ) ^ (4 * r) * (2 : ℝ) ^ (4 * s) * (3 : ℝ) ^ (4 * s) := by
            have h1 : (3 : ℝ) ^ (11 * r) ≤ (26 : ℝ) ^ (4 * r) := by
              rw [pow_mul, pow_mul]; gcongr; norm_num
            have h2eq : (2 : ℝ) ^ (4 * s - 4) * 16 = (2 : ℝ) ^ (4 * s) := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add,
                Nat.sub_add_cancel (by omega)]
            calc
              (3 : ℝ) ^ (11 * r + 4 * s) * (2 : ℝ) ^ (4 * s - 4) * 16
                  = (3 : ℝ) ^ (11 * r) * ((3 : ℝ) ^ (4 * s) * ((2 : ℝ) ^ (4 * s - 4) * 16)) := by
                rw [pow_add]; ring
              _ = (3 : ℝ) ^ (11 * r) * ((3 : ℝ) ^ (4 * s) * (2 : ℝ) ^ (4 * s)) := by rw [h2eq]
              _ ≤ (26 : ℝ) ^ (4 * r) * ((3 : ℝ) ^ (4 * s) * (2 : ℝ) ^ (4 * s)) := by gcongr
              _ = (26 : ℝ) ^ (4 * r) * (2 : ℝ) ^ (4 * s) * (3 : ℝ) ^ (4 * s) := by ring
          have hr_rhs : (3 : ℝ) ^ (8 * r + 4 * aX + 4 * vX) * 16 ≤
              (3 : ℝ) ^ (11 * r + 4 * s) * (3 : ℝ) ^ (r + 4 * vX) * 16 := by
            rw [← pow_add]
            have hpow3 : (3 : ℝ) ^ (8 * r + 4 * aX + 4 * vX) ≤
                (3 : ℝ) ^ (11 * r + 4 * s + (r + 4 * vX)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            gcongr
          have hlt3 : (3 : ℝ) ^ (11 * r + 4 * s) * (2 : ℝ) ^ (4 * s - 4) * 16 <
              (3 : ℝ) ^ (11 * r + 4 * s) * (3 : ℝ) ^ (r + 4 * vX) * 16 :=
            hl.trans_lt (hf2_4.trans_le hr_rhs)
          have hlt2 := lt_of_mul_lt_mul_right hlt3 (by norm_num : (0 : ℝ) ≤ 16)
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ (11 * r + 4 * s) := by positivity
          have hlt1 := lt_of_mul_lt_mul_left hlt2 h3pos.le
          exact_mod_cast hlt1
      by_cases hv1 : vX = 1
      · subst hv1
        have hr1 : r = 1 := by omega
        subst hr1
        by_cases hs_le2 : s ≤ 2
        · interval_cases s <;> norm_num at hf1_c
        · have h28 : 2 ^ 8 ≤ 2 ^ (4 * s - 4) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · have h3le5 := pow_three_le_pow_two_sub24 vX (by omega)
        have hr_le_v : r ≤ vX := by omega
        have hs_ge : 5 * vX - 5 ≤ s := by omega
        have hexp_20 : 20 * vX - 24 ≤ 4 * s - 4 := by omega
        have hpow_20 : 2 ^ (20 * vX - 24) ≤ 2 ^ (4 * s - 4) :=
          Nat.pow_le_pow_right (by decide) hexp_20
        have hpow_3 : 3 ^ (r + 4 * vX) ≤ 3 ^ (5 * vX) := Nat.pow_le_pow_right (by decide) (by omega)
        omega

private lemma contra_subcase_E_add_one_le_p5 {p ℓ j m k d aX vX dX δX : ℕ} {ε : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m)
    (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p) (hε : ε = 1 ∨ ε = -1)
    (haX1 : 1 ≤ aX) (haX_le : aX ≤ dX) (hvX1 : 1 ≤ vX) (hv_le : (p - 2) * vX ≤ aX)
    (hδX_d : δX ∣ d) (_hδX1 : 1 ≤ δX)
    {X : ℤ[X]} (hX_deg : X.natDegree = dX) (hdX_pos : 0 < dX)
    (hXlc : X.leadingCoeff.natAbs = 1) (hX0_ne : X.eval 0 ≠ 0)
    (hX0_ge : (p : ℝ) ^ aX ≤ |((X.eval 0 : ℤ) : ℝ)|)
    (hevX_p_r : |((X.eval (p : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ (aX + vX) * (δX : ℝ))
    (hsepX : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖)
    (hsepFX : ∀ θ : ℂ, aeval θ X = 0 → aeval θ (example2Poly p ℓ j m k d ε) = 0) :
    False := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hpr : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  set t : ℝ := (p : ℝ) - 5
  have ht_nn : 0 ≤ t := by dsimp [t]; linarith
  have hp_t : (p : ℝ) = t + 5 := by dsimp [t]; ring
  have hδX_le : δX ≤ p - 1 := (Nat.le_of_dvd hd1 hδX_d).trans (by omega)
  have hδX_le_r : (δX : ℝ) ≤ (p : ℝ) - 1 := by
    have : (δX : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : δX + 1 ≤ p)
    linarith
  have hv3 : 3 * vX ≤ aX := by
    have : 3 * vX ≤ (p - 2) * vX := Nat.mul_le_mul_right vX (by omega)
    omega
  by_cases hm2j : m ≤ 2 * j
  · have hc_out_sep : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 4 < ‖θ‖ := by
      intro θ hθ
      rcases hsepX θ hθ with hin | hout
      · exact Or.inl hin
      · right; exact norm_gt_p_pow_four_of_le_two_mul_j hp hℓ hj (by omega) hk hd1 hε hm2j
          (hsepFX θ hθ) hout
    have hpsq_p4 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)
    obtain ⟨r, s, hrs, hf2, hf1, _, _, _⟩ :=
      factor_root_product_bounds (by omega) hXlc hX0_ne hp hsepX
        (by positivity) le_rfl hpsq_p4 hc_out_sep
    rw [hevX_p_r] at hf1 hf2
    have hp2_nn : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by nlinarith only [hpr]
    have hp3_nn : (0 : ℝ) ≤ (p : ℝ) ^ 3 - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have hpm1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsub_in : ((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ)) = (p : ℝ) ^ 2 - 1 := by field_simp
    have hsub_in2 : (p : ℝ) - 1 / (p : ℝ) = ((p : ℝ) ^ 2 - 1) / (p : ℝ) := by field_simp
    have hsub_out : ((p : ℝ) ^ 4 - (p : ℝ)) / (p : ℝ) ^ 4 = ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3 := by
      field_simp
    have hsub_out2 : (p : ℝ) ^ 4 - (p : ℝ) = (p : ℝ) * ((p : ℝ) ^ 3 - 1) := by ring
    have hf1_c : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ 3 - 1) ^ s <
        (p : ℝ) ^ (vX + 3 * s) * ((p : ℝ) - 1) := by
      rw [hsub_in, hsub_out] at hf1
      have h0 : ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) ^ s * (p : ℝ) ^ aX <
          (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) := by
        have hnn_f1 : 0 ≤ ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) ^ s :=
          mul_nonneg (pow_nonneg hp2_nn r) (pow_nonneg (div_nonneg hp3_nn (by positivity)) s)
        calc
          ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) ^ s * (p : ℝ) ^ aX
              ≤ ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) ^ s *
                  |((X.eval 0 : ℤ) : ℝ)| := mul_le_mul_of_nonneg_left hX0_ge hnn_f1
          _ < (p : ℝ) ^ (aX + vX) * (δX : ℝ) := hf1
          _ ≤ (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) := by gcongr
      rw [pow_add, mul_assoc ((p : ℝ) ^ aX), mul_comm ((p : ℝ) ^ aX)] at h0
      have h1 := lt_of_mul_lt_mul_right h0 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ aX)
      rw [div_pow, ← pow_mul, mul_div_assoc', div_lt_iff₀ (by positivity)] at h1
      rw [pow_add]; linarith
    have hf2_c : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ 3 - 1) ^ s * (p : ℝ) ^ s <
        (p : ℝ) ^ (r + aX + vX) * ((p : ℝ) - 1) := by
      rw [hsub_in2, hsub_out2, div_pow, mul_pow, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)] at hf2
      have h0 : ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ s * ((p : ℝ) ^ 3 - 1) ^ s) <
          (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) * (p : ℝ) ^ r := by
        calc
          ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ s * ((p : ℝ) ^ 3 - 1) ^ s)
              < (p : ℝ) ^ (aX + vX) * (δX : ℝ) * (p : ℝ) ^ r := hf2
          _ ≤ (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) * (p : ℝ) ^ r := by gcongr
      calc
        ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ 3 - 1) ^ s * (p : ℝ) ^ s
            = ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ s * ((p : ℝ) ^ 3 - 1) ^ s) := by ring
        _ < (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) * (p : ℝ) ^ r := h0
        _ = (p : ℝ) ^ (r + aX + vX) * ((p : ℝ) - 1) := by
          rw [mul_right_comm, ← pow_add]; congr 2; ring
    by_cases hr0 : r = 0
    · subst hr0
      simp only [pow_zero, one_mul] at hf2
      have h1 : (p : ℝ) ^ (3 * s) * ((p : ℝ) - 1) ≤ ((p : ℝ) ^ 4 - (p : ℝ)) ^ s := by
        have hbase : (p : ℝ) ^ 3 * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 4 - (p : ℝ) := by
          have : (p : ℝ) ^ 4 - (p : ℝ) - (p : ℝ) ^ 3 * ((p : ℝ) - 1) =
              t ^ 3 + 15 * t ^ 2 + 74 * t + 120 := by rw [hp_t]; ring
          linarith [show (0 : ℝ) ≤ t ^ 3 + 15 * t ^ 2 + 74 * t + 120 by positivity]
        have hpm1_pow : (p : ℝ) - 1 ≤ ((p : ℝ) - 1) ^ s :=
          le_self_pow₀ (by linarith) (by omega)
        calc
          (p : ℝ) ^ (3 * s) * ((p : ℝ) - 1)
              ≤ (p : ℝ) ^ (3 * s) * ((p : ℝ) - 1) ^ s := by gcongr
          _ = ((p : ℝ) ^ 3 * ((p : ℝ) - 1)) ^ s := by rw [pow_mul, ← mul_pow]
          _ ≤ ((p : ℝ) ^ 4 - (p : ℝ)) ^ s :=
            pow_le_pow_left₀ (mul_nonneg (by positivity) hpm1_nn) hbase s
      have h2 : (p : ℝ) ^ (3 * s) * ((p : ℝ) - 1) < (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) := by
        calc
          (p : ℝ) ^ (3 * s) * ((p : ℝ) - 1) ≤ ((p : ℝ) ^ 4 - (p : ℝ)) ^ s := h1
          _ < (p : ℝ) ^ (aX + vX) * (δX : ℝ) := hf2
          _ ≤ (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) := by gcongr
      have h3 := lt_of_mul_lt_mul_right h2 (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1)
      have : 3 * s < aX + vX := (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp h3
      omega
    · have hprod : ((p : ℝ) ^ 2 - 1) ^ (2 * r) * ((p : ℝ) ^ 3 - 1) ^ (2 * s) * (p : ℝ) ^ s <
          (p : ℝ) ^ (r + aX + 2 * vX + 3 * s + 2) := by
        have h1_nn : 0 ≤ ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ 3 - 1) ^ s :=
          mul_nonneg (pow_nonneg hp2_nn r) (pow_nonneg hp3_nn s)
        have h2_nn : 0 ≤ ((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ 3 - 1) ^ s * (p : ℝ) ^ s :=
          mul_nonneg h1_nn (by positivity)
        have hmul := mul_lt_mul'' hf1_c hf2_c h1_nn h2_nn
        have hlt_rhs : (p : ℝ) ^ (vX + 3 * s) * ((p : ℝ) - 1) *
              ((p : ℝ) ^ (r + aX + vX) * ((p : ℝ) - 1)) <
            (p : ℝ) ^ (r + aX + 2 * vX + 3 * s + 2) := by
          have hp_sq : ((p : ℝ) - 1) ^ 2 < (p : ℝ) ^ 2 := by nlinarith only [hpr]
          have heq : (p : ℝ) ^ (vX + 3 * s) * ((p : ℝ) - 1) *
                ((p : ℝ) ^ (r + aX + vX) * ((p : ℝ) - 1)) =
              (p : ℝ) ^ (r + aX + 2 * vX + 3 * s) * ((p : ℝ) - 1) ^ 2 := by
            have hexp : vX + 3 * s + (r + aX + vX) = r + aX + 2 * vX + 3 * s := by ring
            calc
              (p : ℝ) ^ (vX + 3 * s) * ((p : ℝ) - 1) *
                    ((p : ℝ) ^ (r + aX + vX) * ((p : ℝ) - 1))
                  = ((p : ℝ) ^ (vX + 3 * s) * (p : ℝ) ^ (r + aX + vX)) * ((p : ℝ) - 1) ^ 2 := by
                    ring
              _ = (p : ℝ) ^ (r + aX + 2 * vX + 3 * s) * ((p : ℝ) - 1) ^ 2 := by
                    rw [← pow_add, hexp]
          rw [heq, pow_add (p : ℝ) (r + aX + 2 * vX + 3 * s) 2]
          exact mul_lt_mul_of_pos_left hp_sq (pow_pos hp_pos _)
        calc
          ((p : ℝ) ^ 2 - 1) ^ (2 * r) * ((p : ℝ) ^ 3 - 1) ^ (2 * s) * (p : ℝ) ^ s
              = (((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ 3 - 1) ^ s) *
                  (((p : ℝ) ^ 2 - 1) ^ r * ((p : ℝ) ^ 3 - 1) ^ s * (p : ℝ) ^ s) := by
                rw [two_mul r, two_mul s, pow_add, pow_add]; ring
          _ < _ := hmul
          _ < _ := hlt_rhs
      have hp2_sq : (p : ℝ) ^ 3 ≤ ((p : ℝ) ^ 2 - 1) ^ 2 := by
        have : ((p : ℝ) ^ 2 - 1) ^ 2 - (p : ℝ) ^ 3 =
            t ^ 4 + 19 * t ^ 3 + 133 * t ^ 2 + 405 * t + 451 := by rw [hp_t]; ring
        linarith [show (0 : ℝ) ≤ t ^ 4 + 19 * t ^ 3 + 133 * t ^ 2 + 405 * t + 451 by positivity]
      have hp3_sq : (p : ℝ) ^ 5 ≤ ((p : ℝ) ^ 3 - 1) ^ 2 := by
        have : ((p : ℝ) ^ 3 - 1) ^ 2 - (p : ℝ) ^ 5 =
            t ^ 6 + 29 * t ^ 5 + 350 * t ^ 4 + 2248 * t ^ 3 +
              8095 * t ^ 2 + 15475 * t + 12251 := by rw [hp_t]; ring
        linarith [show (0 : ℝ) ≤ t ^ 6 + 29 * t ^ 5 + 350 * t ^ 4 + 2248 * t ^ 3 +
          8095 * t ^ 2 + 15475 * t + 12251 by positivity]
      have hlhs : (p : ℝ) ^ (3 * r + 6 * s) ≤
          ((p : ℝ) ^ 2 - 1) ^ (2 * r) * ((p : ℝ) ^ 3 - 1) ^ (2 * s) * (p : ℝ) ^ s := by
        have h1 : (p : ℝ) ^ (3 * r) ≤ ((p : ℝ) ^ 2 - 1) ^ (2 * r) := by
          rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hp2_sq r
        have h2 : (p : ℝ) ^ (5 * s) ≤ ((p : ℝ) ^ 3 - 1) ^ (2 * s) := by
          rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hp3_sq s
        have h12 : (p : ℝ) ^ (3 * r) * (p : ℝ) ^ (5 * s) ≤
            ((p : ℝ) ^ 2 - 1) ^ (2 * r) * ((p : ℝ) ^ 3 - 1) ^ (2 * s) :=
          mul_le_mul h1 h2 (by positivity) (pow_nonneg hp2_nn (2 * r))
        rw [show 3 * r + 6 * s = (3 * r + 5 * s) + s by ring, pow_add, pow_add]
        exact mul_le_mul_of_nonneg_right h12 (by positivity)
      have hpow_lt : (p : ℝ) ^ (3 * r + 6 * s) < (p : ℝ) ^ (r + aX + 2 * vX + 3 * s + 2) :=
        hlhs.trans_lt hprod
      have hexp_lt : 3 * r + 6 * s < r + aX + 2 * vX + 3 * s + 2 :=
        (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp hpow_lt
      have hs0 : s = 0 := by omega
      have hr3 : r = 3 := by omega
      have hv1 : vX = 1 := by omega
      subst hs0 hr3 hv1
      simp only [pow_zero, mul_one, mul_zero, add_zero, pow_one] at hf1_c
      have hbad : (p : ℝ) * ((p : ℝ) - 1) ≤ ((p : ℝ) ^ 2 - 1) ^ 3 := by
        have h1 : (p : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by nlinarith only [hpr]
        have h2 : (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 3 := by
          have : (p : ℝ) ^ 3 - (p : ℝ) * ((p : ℝ) - 1) =
              t ^ 3 + 14 * t ^ 2 + 66 * t + 105 := by rw [hp_t]; ring
          linarith [show (0 : ℝ) ≤ t ^ 3 + 14 * t ^ 2 + 66 * t + 105 by positivity]
        calc
          (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 3 := h2
          _ ≤ ((p : ℝ) ^ 2 - 1) ^ 3 := pow_le_pow_left₀ hp_pos.le h1 3
      linarith
  · push Not at hm2j
    have hc_sep : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < 1 / (p : ℝ) ^ 2 ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
      intro θ hθ
      rcases hsepX θ hθ with hin | hout
      · left; exact norm_lt_c_in_of_two_mul_j_lt hp hℓ hj (by omega) hk hd1 hε hm2j
          (hsepFX θ hθ) hin
      · right; exact hout
    obtain ⟨r, s, hrs, hf2, hf1, _, _, _⟩ :=
      factor_root_product_bounds (by omega) hXlc hX0_ne hp hsepX
        (by positivity) (by rw [one_div, one_div]; exact inv_anti₀ hp_pos (by nlinarith only [hpr]))
        le_rfl hc_sep
    rw [hevX_p_r] at hf1 hf2
    have hp3_nn : (0 : ℝ) ≤ (p : ℝ) ^ 3 - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have hpm1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsub_in : ((p : ℝ) - 1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2) = (p : ℝ) ^ 3 - 1 := by
      field_simp
    have hsub_in2 : (p : ℝ) - 1 / (p : ℝ) ^ 2 = ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 2 := by
      field_simp
    have hsub_out : ((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2 = ((p : ℝ) - 1) / (p : ℝ) := by
      field_simp
    have hsub_out2 : (p : ℝ) ^ 2 - (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by ring
    have hf1_c : ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ s <
        (p : ℝ) ^ (vX + s) * ((p : ℝ) - 1) := by
      rw [hsub_in, hsub_out] at hf1
      have h0 : ((p : ℝ) ^ 3 - 1) ^ r * (((p : ℝ) - 1) / (p : ℝ)) ^ s * (p : ℝ) ^ aX <
          (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) := by
        have hnn_f1 : 0 ≤ ((p : ℝ) ^ 3 - 1) ^ r * (((p : ℝ) - 1) / (p : ℝ)) ^ s :=
          mul_nonneg (pow_nonneg hp3_nn r) (pow_nonneg (div_nonneg hpm1_nn hp_pos.le) s)
        calc
          ((p : ℝ) ^ 3 - 1) ^ r * (((p : ℝ) - 1) / (p : ℝ)) ^ s * (p : ℝ) ^ aX
              ≤ ((p : ℝ) ^ 3 - 1) ^ r * (((p : ℝ) - 1) / (p : ℝ)) ^ s *
                  |((X.eval 0 : ℤ) : ℝ)| := mul_le_mul_of_nonneg_left hX0_ge hnn_f1
          _ < (p : ℝ) ^ (aX + vX) * (δX : ℝ) := hf1
          _ ≤ (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) := by gcongr
      rw [pow_add, mul_assoc ((p : ℝ) ^ aX), mul_comm ((p : ℝ) ^ aX)] at h0
      have h1 := lt_of_mul_lt_mul_right h0 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ aX)
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)] at h1
      rw [pow_add]; linarith
    have hf2_c : ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ s * (p : ℝ) ^ s <
        (p : ℝ) ^ (2 * r + aX + vX) * ((p : ℝ) - 1) := by
      rw [hsub_in2, hsub_out2, div_pow, ← pow_mul, mul_pow, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)] at hf2
      have h0 : ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) ^ s * ((p : ℝ) - 1) ^ s) <
          (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) * (p : ℝ) ^ (2 * r) := by
        calc
          ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) ^ s * ((p : ℝ) - 1) ^ s)
              < (p : ℝ) ^ (aX + vX) * (δX : ℝ) * (p : ℝ) ^ (2 * r) := hf2
          _ ≤ (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) * (p : ℝ) ^ (2 * r) := by gcongr
      calc
        ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ s * (p : ℝ) ^ s
            = ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) ^ s * ((p : ℝ) - 1) ^ s) := by ring
        _ < (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) * (p : ℝ) ^ (2 * r) := h0
        _ = (p : ℝ) ^ (2 * r + aX + vX) * ((p : ℝ) - 1) := by
          rw [mul_right_comm, ← pow_add]; congr 2; ring
    by_cases hr0 : r = 0
    · subst hr0
      simp only [pow_zero, one_mul] at hf2_c
      have hpow_s : ((p : ℝ) - 1) ^ s = ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s), pow_succ]
      have hf2_d : ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s * ((p : ℝ) - 1) <
          (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) := by
        calc
          ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s * ((p : ℝ) - 1)
              = ((p : ℝ) - 1) ^ s * (p : ℝ) ^ s := by rw [hpow_s]; ring
          _ < (p : ℝ) ^ (2 * 0 + aX + vX) * ((p : ℝ) - 1) := hf2_c
          _ = (p : ℝ) ^ (aX + vX) * ((p : ℝ) - 1) := by simp
      have hcancel : ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s < (p : ℝ) ^ (aX + vX) :=
        lt_of_mul_lt_mul_right hf2_d (by linarith)
      have hps_le : (p : ℝ) ^ aX ≤ (p : ℝ) ^ s := pow_le_pow_right₀ (by linarith) (by omega)
      have hlt_vX : ((p : ℝ) - 1) ^ (s - 1) < (p : ℝ) ^ vX := by
        rw [pow_add, mul_comm ((p : ℝ) ^ aX)] at hcancel
        have h1 : ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ aX ≤
            ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s := by gcongr
        exact lt_of_mul_lt_mul_right (h1.trans_lt hcancel) (by positivity)
      have hge_vX : (p : ℝ) ^ vX ≤ ((p : ℝ) - 1) ^ (s - 1) := by
        have hp_lt : (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hpr]
        calc
          (p : ℝ) ^ vX ≤ (((p : ℝ) - 1) ^ 2) ^ vX := pow_le_pow_left₀ (by positivity) hp_lt vX
          _ = ((p : ℝ) - 1) ^ (2 * vX) := by rw [← pow_mul]
          _ ≤ ((p : ℝ) - 1) ^ (s - 1) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    · by_cases hs0 : s = 0
      · subst hs0
        simp only [pow_zero, mul_one, add_zero] at hf1_c
        have h1 : (p : ℝ) ^ (2 * r) ≤ ((p : ℝ) ^ 3 - 1) ^ r := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity)
            (by nlinarith only [hpr] : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 - 1) r
        have h2 : (p : ℝ) ^ vX * ((p : ℝ) - 1) < (p : ℝ) ^ (vX + 1) := by
          rw [pow_succ]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
        have : 2 * r < vX + 1 :=
          (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp
            ((h1.trans_lt hf1_c).trans h2)
        omega
      · have hs1 : 1 ≤ s := by omega
        have hpow_s : ((p : ℝ) - 1) ^ s = ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ]
        have hf1_d : ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) < (p : ℝ) ^ (vX + s) := by
          have hf1_d' : ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1) <
              (p : ℝ) ^ (vX + s) * ((p : ℝ) - 1) := by
            calc
              ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * ((p : ℝ) - 1)
                  = ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ s := by rw [hpow_s]; ring
              _ < (p : ℝ) ^ (vX + s) * ((p : ℝ) - 1) := hf1_c
          exact lt_of_mul_lt_mul_right hf1_d' (by linarith)
        have hf2_d : ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s <
            (p : ℝ) ^ (2 * r + aX + vX) := by
          rw [hpow_s, mul_comm (((p : ℝ) - 1) ^ (s - 1)),
            show ((p : ℝ) ^ 3 - 1) ^ r * (((p : ℝ) - 1) * ((p : ℝ) - 1) ^ (s - 1)) * (p : ℝ) ^ s =
              (((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s) *
                ((p : ℝ) - 1) by ring] at hf2_c
          exact lt_of_mul_lt_mul_right hf2_c (by linarith)
        have hp3_3 : (p : ℝ) ^ 8 ≤ ((p : ℝ) ^ 3 - 1) ^ 3 := by
          have hA : 0 ≤ (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - 3 := by
            have : (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - 3 = t ^ 3 + 14 * t ^ 2 + 65 * t + 97 := by
              rw [hp_t]; ring
            linarith [show (0 : ℝ) ≤ t ^ 3 + 14 * t ^ 2 + 65 * t + 97 by positivity]
          have hB : 0 ≤ 3 * (p : ℝ) ^ 3 - 1 := by nlinarith only [hp3_nn]
          have hfac : ((p : ℝ) ^ 3 - 1) ^ 3 - (p : ℝ) ^ 8 =
              (p : ℝ) ^ 6 * ((p : ℝ) ^ 3 - (p : ℝ) ^ 2 - 3) + (3 * (p : ℝ) ^ 3 - 1) := by ring
          linarith [add_nonneg (mul_nonneg (pow_nonneg hp_pos.le 6) hA) hB]
        have hpm1_3 : (p : ℝ) ^ 2 ≤ ((p : ℝ) - 1) ^ 3 := by
          have : ((p : ℝ) - 1) ^ 3 - (p : ℝ) ^ 2 = t ^ 3 + 11 * t ^ 2 + 38 * t + 39 := by
            rw [hp_t]; ring
          linarith [show (0 : ℝ) ≤ t ^ 3 + 11 * t ^ 2 + 38 * t + 39 by positivity]
        have hf1_nn : 0 ≤ ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) :=
          mul_nonneg (pow_nonneg hp3_nn r) (pow_nonneg hpm1_nn (s - 1))
        have hexp1 : 8 * r + 2 * (s - 1) < 3 * vX + 3 * s := by
          have hcube := pow_lt_pow_left₀ hf1_d hf1_nn (by decide : 3 ≠ 0)
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hcube
          have hl : (p : ℝ) ^ (8 * r + 2 * (s - 1)) ≤
              ((p : ℝ) ^ 3 - 1) ^ (r * 3) * ((p : ℝ) - 1) ^ ((s - 1) * 3) := by
            have h1 : (p : ℝ) ^ (8 * r) ≤ ((p : ℝ) ^ 3 - 1) ^ (r * 3) := by
              rw [mul_comm r 3, pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hp3_3 r
            have h2 : (p : ℝ) ^ (2 * (s - 1)) ≤ ((p : ℝ) - 1) ^ ((s - 1) * 3) := by
              rw [mul_comm (s - 1) 3, pow_mul, pow_mul]
              exact pow_le_pow_left₀ (by positivity) hpm1_3 (s - 1)
            rw [pow_add]
            exact mul_le_mul h1 h2 (by positivity) (pow_nonneg hp3_nn (r * 3))
          have hlt := hl.trans_lt hcube
          rw [show (vX + s) * 3 = 3 * vX + 3 * s by ring] at hlt
          exact (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp hlt
        have hexp2 : 8 * r + 2 * (s - 1) + 3 * s < 6 * r + 3 * aX + 3 * vX := by
          have hf2_nn : 0 ≤ ((p : ℝ) ^ 3 - 1) ^ r * ((p : ℝ) - 1) ^ (s - 1) * (p : ℝ) ^ s :=
            mul_nonneg hf1_nn (by positivity)
          have hcube := pow_lt_pow_left₀ hf2_d hf2_nn (by decide : 3 ≠ 0)
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hcube
          have hl : (p : ℝ) ^ (8 * r + 2 * (s - 1) + 3 * s) ≤
              ((p : ℝ) ^ 3 - 1) ^ (r * 3) * ((p : ℝ) - 1) ^ ((s - 1) * 3) * (p : ℝ) ^ (s * 3) := by
            have h1 : (p : ℝ) ^ (8 * r) ≤ ((p : ℝ) ^ 3 - 1) ^ (r * 3) := by
              rw [mul_comm r 3, pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hp3_3 r
            have h2 : (p : ℝ) ^ (2 * (s - 1)) ≤ ((p : ℝ) - 1) ^ ((s - 1) * 3) := by
              rw [mul_comm (s - 1) 3, pow_mul, pow_mul]
              exact pow_le_pow_left₀ (by positivity) hpm1_3 (s - 1)
            have h12 : (p : ℝ) ^ (8 * r) * (p : ℝ) ^ (2 * (s - 1)) ≤
                ((p : ℝ) ^ 3 - 1) ^ (r * 3) * ((p : ℝ) - 1) ^ ((s - 1) * 3) :=
              mul_le_mul h1 h2 (by positivity) (pow_nonneg hp3_nn (r * 3))
            rw [pow_add, pow_add, mul_comm s 3]
            exact mul_le_mul_of_nonneg_right h12 (by positivity)
          have hlt := hl.trans_lt hcube
          rw [show (2 * r + aX + vX) * 3 = 6 * r + 3 * aX + 3 * vX by ring] at hlt
          exact (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp hlt
        omega

lemma contra_subcase_E_add_one_le {p ℓ j m k d aP aX vX dX δX : ℕ} {ε : ℤ}
    (hp : p.Prime) (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k)
    (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p) (hε : ε = 1 ∨ ε = -1)
    (haX1 : 1 ≤ aX) (haXℓ : aX < ℓ) (haX_le : aX ≤ dX) (hvX1 : 1 ≤ vX)
    (hδX_d : δX ∣ d) (hδX1 : 1 ≤ δX) (hp2_four : p = 2 → 4 ≤ ℓ)
    {P Q X hX hY : ℤ[X]} (hmulPQ : example2Poly p ℓ j m k d ε = P * Q)
    (hXP : (X = P ∧ aX = aP ∧ (hX.coeff 0).natAbs = 1 ∧
        |((X.eval 0 : ℤ) : ℝ)| = (p : ℝ) ^ aP) ∨
      (X = Q ∧ aX = ℓ - aP ∧ 1 ≤ m - aP - aX ∧
        |((X.eval 0 : ℤ) : ℝ)| = (p : ℝ) ^ (m - aP)))
    (hX_deg : X.natDegree = dX) (hdX_pos : 0 < dX) (hhX_deg : hX.natDegree = dX)
    (hXlc : X.leadingCoeff.natAbs = 1) (hX0_ne : X.eval 0 ≠ 0)
    (hX0_ge : (p : ℝ) ^ aX ≤ |((X.eval 0 : ℤ) : ℝ)|)
    (hXp : (X.eval (p : ℤ)).natAbs = p ^ (aX + vX) * δX)
    (hcomp : X.comp (C (p : ℤ) * Polynomial.X) = C ((p : ℤ) ^ aX) * hX)
    (hhXY : hX * hY = example2ScaledPoly p ℓ j m k d ε)
    (hgt : ∀ i, aX < i → (p : ℤ) ∣ hX.coeff i) (hfa : ¬ (p : ℤ) ∣ hX.coeff aX)
    (hp2_b : p = 2 → 2 * vX ≤ aX) (hp3_b : p = 3 → 6 * vX ≤ aX + 5)
    (hp5_b : 5 ≤ p → (p - 2) * vX ≤ aX)
    (hsepF : ∀ θ : ℂ, aeval θ (example2Poly p ℓ j m k d ε) = 0 →
      ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖) : False := by
  have hsepX : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
    intro θ hθ
    apply hsepF θ
    rcases hXP with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [hmulPQ, map_mul, hθ, zero_mul]
    · rw [hmulPQ, map_mul, hθ, mul_zero]
  have hsepFX : ∀ θ : ℂ, aeval θ X = 0 → aeval θ (example2Poly p ℓ j m k d ε) = 0 := by
    intro θ hθ
    rcases hXP with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [hmulPQ, map_mul, hθ, zero_mul]
    · rw [hmulPQ, map_mul, hθ, mul_zero]
  have hevX_p_r : |((X.eval (p : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ (aX + vX) * (δX : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hXp]; push_cast; rfl
  by_cases hp2_eq : p = 2
  · subst hp2_eq
    have hd1_eq : d = 1 := by omega
    subst hd1_eq
    have hδX_1 : δX = 1 := Nat.eq_one_of_dvd_one hδX_d
    subst hδX_1
    have hev2 : |((X.eval (2 : ℤ) : ℤ) : ℝ)| = (2 : ℝ) ^ (aX + vX) := by simpa using hevX_p_r
    have hsepX2 : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < (1 / 2 : ℝ) ∨ (4 : ℝ) < ‖θ‖ := fun θ hθ ↦ by
      have := hsepX θ hθ; norm_num at this ⊢; exact this
    exact contra_subcase_E_add_one_le_p2 hp (hp2_four rfl) hj hm hk (by decide) hε haX1 haXℓ
      haX_le hvX1 (hp2_b rfl) hmulPQ hXP hX_deg hdX_pos hhX_deg hXlc hX0_ne hX0_ge hev2
      (by simpa using hXp) (by simpa using hcomp) hhXY hgt hfa hsepX2 hsepFX
  · by_cases hp3_eq : p = 3
    · subst hp3_eq
      have hδX_le : δX ≤ 2 := (Nat.le_of_dvd hd1 hδX_d).trans (by omega)
      have hXP3 : (X = P ∧ aX = aP ∧ |((X.eval 0 : ℤ) : ℝ)| = (3 : ℝ) ^ aP) ∨
          (X = Q ∧ aX = ℓ - aP ∧ 1 ≤ m - aP - aX ∧ |((X.eval 0 : ℤ) : ℝ)| = (3 : ℝ) ^ (m - aP)) :=
        hXP.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩) id
      exact contra_subcase_E_add_one_le_p3 hp hℓ hj hm hk hd1 hε haX1 haXℓ haX_le hvX1
        (hp3_b rfl) hδX_le hmulPQ hXP3 hX_deg hdX_pos hXlc hX0_ne hX0_ge
        (by simpa using hevX_p_r) hsepX hsepFX
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have hne4 : p ≠ 4 := fun h ↦ by
          have : ¬ Nat.Prime 4 := by decide
          exact this (h ▸ hp)
        omega
      exact contra_subcase_E_add_one_le_p5 hp hp5 hℓ hj hm hk hd1 hpd hε haX1 haX_le hvX1
        (hp5_b hp5) hδX_d hδX1 hX_deg hdX_pos hXlc hX0_ne hX0_ge hevX_p_r hsepX hsepFX

end Papers.arxiv_2309_08502
