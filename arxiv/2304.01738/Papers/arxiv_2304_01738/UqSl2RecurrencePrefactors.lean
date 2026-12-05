module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaz Ahmed, P. Ramadevi, Shoaib Akhtar,
   "Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$", arXiv:2304.01738,
   https://arxiv.org/abs/2304.01738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01738.UqSl2ClebschGordan

import Mathlib.Tactic

/-!
# Prefactor Transition Identities for $U_q(\mathfrak{sl}_2)$ Contiguous Recurrences

This module establishes square-root factorization and two-term prefactor ratio identities for
`uqSl2QCGPrefactor` needed in the three-term $E^-$-lowering recurrence
(`uqSl2QCG_lowering_step`) of `Papers.arxiv_2304_01738`.

## Main declarations

- `Papers.arxiv_2304_01738.uqSl2QCGPrefactor_lowering_left`: prefactor ratio linking
  $(2m_1 + 2, 2m_2, 2m)$ to $(2m_1, 2m_2, 2m - 2)$.
- `Papers.arxiv_2304_01738.uqSl2QCGPrefactor_lowering_right`: prefactor ratio linking
  $(2m_1, 2m_2 + 2, 2m)$ to $(2m_1, 2m_2, 2m - 2)$.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 148--190):
  - Prefactor identities for Kirillov--Reshetikhin's closed-form $3j$-symbol

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### `PosQParam` square-root factorization and prefactor shift ratios -/

private lemma complex_sqrt_mul_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Complex.sqrt ((x : ℂ) * (y : ℂ)) = Complex.sqrt (x : ℂ) * Complex.sqrt (y : ℂ) := by
  rw [← Complex.ofReal_mul, Complex.sqrt_of_nonneg (by exact_mod_cast mul_nonneg hx hy),
    Complex.sqrt_of_nonneg (by exact_mod_cast hx),
    Complex.sqrt_of_nonneg (by exact_mod_cast hy),
    Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    ← Complex.ofReal_mul, Real.sqrt_mul hx]

private lemma complex_sqrt_div_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Complex.sqrt ((x : ℂ) / (y : ℂ)) = Complex.sqrt (x : ℂ) / Complex.sqrt (y : ℂ) := by
  rw [← Complex.ofReal_div, Complex.sqrt_of_nonneg (by exact_mod_cast div_nonneg hx hy.le),
    Complex.sqrt_of_nonneg (by exact_mod_cast hx),
    Complex.sqrt_of_nonneg (by exact_mod_cast hy.le),
    Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    ← Complex.ofReal_div, Real.sqrt_div hx]

private lemma complex_sqrt_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) * Complex.sqrt (x : ℂ) = (x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx)]
  exact_mod_cast Real.mul_self_sqrt hx

private lemma sqrt_qFactorial_succ {s : ℂ} {N : ℕ} (hs : PosQParam s N) (n : ℕ)
    (hn : n + 1 ≤ N) :
    Complex.sqrt (qFactorial s (n + 1)) =
      Complex.sqrt (qFactorial s n) * Complex.sqrt (qNumber s ((n + 1 : ℕ) : ℤ)) := by
  have hcast : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; rfl
  rw [qFactorial_succ, ← hcast, hs.qFactorial_eq_re (Nat.le_of_succ_le hn), hs.qNumber_eq_re hn]
  exact complex_sqrt_mul_nonneg (hs.qFactorial_re_pos (Nat.le_of_succ_le hn)).le
    (hs.qNumber_re_pos (Nat.succ_pos n) hn).le

/-- Factor the square-root prefactor in `uqSl2QCGPrefactor` into individual `Complex.sqrt`
factors of quantum factorials under `PosQParam`. -/
private lemma uqSl2QCGPrefactor_factored {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ)
    (h2j : twoJ + 1 ≤ N)
    (hc0 : (((twoJ1 : ℤ) + twoJ2 - twoJ) / 2).toNat ≤ N)
    (ha1 : (((twoJ1 : ℤ) - twoM1) / 2).toNat ≤ N)
    (ha2 : (((twoJ2 : ℤ) - twoM2) / 2).toNat ≤ N)
    (hb : (((twoJ : ℤ) + twoM) / 2).toNat ≤ N)
    (ha : (((twoJ : ℤ) - twoM) / 2).toNat ≤ N)
    (hcsum : (((twoJ : ℤ) + twoJ1 + twoJ2) / 2).toNat + 1 ≤ N)
    (hc1 : (((twoJ : ℤ) + twoJ1 - twoJ2) / 2).toNat ≤ N)
    (hc2 : (((twoJ : ℤ) + twoJ2 - twoJ1) / 2).toNat ≤ N)
    (hb1 : (((twoJ1 : ℤ) + twoM1) / 2).toNat ≤ N)
    (hb2 : (((twoJ2 : ℤ) + twoM2) / 2).toNat ≤ N) :
    let a1 := (((twoJ1 : ℤ) - twoM1) / 2).toNat
    let b1 := (((twoJ1 : ℤ) + twoM1) / 2).toNat
    let a2 := (((twoJ2 : ℤ) - twoM2) / 2).toNat
    let b2 := (((twoJ2 : ℤ) + twoM2) / 2).toNat
    let a := (((twoJ : ℤ) - twoM) / 2).toNat
    let b := (((twoJ : ℤ) + twoM) / 2).toNat
    let c0 := (((twoJ1 : ℤ) + twoJ2 - twoJ) / 2).toNat
    let c1 := (((twoJ : ℤ) + twoJ1 - twoJ2) / 2).toNat
    let c2 := (((twoJ : ℤ) + twoJ2 - twoJ1) / 2).toNat
    let csum := (((twoJ : ℤ) + twoJ1 + twoJ2) / 2).toNat + 1
    let expo : ℂ :=
      (((twoJ2 : ℂ) * (twoJ2 + 2) - (twoJ1 : ℂ) * (twoJ1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
        ((twoM : ℂ) + 2) * (twoM1 : ℂ) / 8
    uqSl2QCGPrefactor (s ^ 2) s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM =
      (-1 : ℂ) ^ a1 * (s ^ 2) ^ expo *
        (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
          Complex.sqrt (qFactorial s c0) * Complex.sqrt (qFactorial s a1) *
          Complex.sqrt (qFactorial s a2) * Complex.sqrt (qFactorial s b) *
          Complex.sqrt (qFactorial s a) /
          (Complex.sqrt (qFactorial s csum) * Complex.sqrt (qFactorial s c1) *
            Complex.sqrt (qFactorial s c2) * Complex.sqrt (qFactorial s b1) *
            Complex.sqrt (qFactorial s b2))) := by
  intro a1 b1 a2 b2 a b c0 c1 c2 csum expo
  rw [uqSl2QCGPrefactor_def]
  dsimp only
  congr 1
  have h2j_re : qNumber s ((twoJ : ℤ) + 1) =
      ((qNumber s ((twoJ + 1 : ℕ) : ℤ)).re : ℂ) := by
    rw [show (twoJ : ℤ) + 1 = ((twoJ + 1 : ℕ) : ℤ) by omega]
    exact hs.qNumber_eq_re h2j
  have hq2j := hs.qNumber_re_pos (Nat.succ_pos twoJ) h2j
  have hc0_p := hs.qFactorial_re_pos hc0
  have ha1_p := hs.qFactorial_re_pos ha1
  have ha2_p := hs.qFactorial_re_pos ha2
  have hb_p := hs.qFactorial_re_pos hb
  have ha_p := hs.qFactorial_re_pos ha
  have hcsum_p := hs.qFactorial_re_pos hcsum
  have hc1_p := hs.qFactorial_re_pos hc1
  have hc2_p := hs.qFactorial_re_pos hc2
  have hb1_p := hs.qFactorial_re_pos hb1
  have hb2_p := hs.qFactorial_re_pos hb2
  rw [h2j_re, hs.qFactorial_eq_re hc0, hs.qFactorial_eq_re ha1, hs.qFactorial_eq_re ha2,
    hs.qFactorial_eq_re hb, hs.qFactorial_eq_re ha, hs.qFactorial_eq_re hcsum,
    hs.qFactorial_eq_re hc1, hs.qFactorial_eq_re hc2, hs.qFactorial_eq_re hb1,
    hs.qFactorial_eq_re hb2]
  set qj_r : ℝ := (qNumber s ((twoJ + 1 : ℕ) : ℤ)).re
  set fc0_r : ℝ := (qFactorial s c0).re
  set fa1_r : ℝ := (qFactorial s a1).re
  set fa2_r : ℝ := (qFactorial s a2).re
  set fb_r : ℝ := (qFactorial s b).re
  set fa_r : ℝ := (qFactorial s a).re
  set fcsum_r : ℝ := (qFactorial s csum).re
  set fc1_r : ℝ := (qFactorial s c1).re
  set fc2_r : ℝ := (qFactorial s c2).re
  set fb1_r : ℝ := (qFactorial s b1).re
  set fb2_r : ℝ := (qFactorial s b2).re
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  have hnum_nn : 0 ≤ qj_r * fc0_r * fa1_r * fa2_r * fb_r * fa_r :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq2j.le hc0_p.le) ha1_p.le)
      ha2_p.le) hb_p.le) ha_p.le
  have hden_pos : 0 < fcsum_r * fc1_r * fc2_r * fb1_r * fb2_r :=
    mul_pos (mul_pos (mul_pos (mul_pos hcsum_p hc1_p) hc2_p) hb1_p) hb2_p
  rw [complex_sqrt_div_nonneg hnum_nn hden_pos]
  have h1 := complex_sqrt_mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    hq2j.le hc0_p.le) ha1_p.le) ha2_p.le) hb_p.le) ha_p.le
  have h2 := complex_sqrt_mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    hq2j.le hc0_p.le) ha1_p.le) ha2_p.le) hb_p.le
  have h3 := complex_sqrt_mul_nonneg (mul_nonneg (mul_nonneg hq2j.le hc0_p.le) ha1_p.le) ha2_p.le
  have h4 := complex_sqrt_mul_nonneg (mul_nonneg hq2j.le hc0_p.le) ha1_p.le
  have h5 := complex_sqrt_mul_nonneg hq2j.le hc0_p.le
  have hd1 := complex_sqrt_mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    hcsum_p.le hc1_p.le) hc2_p.le) hb1_p.le) hb2_p.le
  have hd2 := complex_sqrt_mul_nonneg (mul_nonneg (mul_nonneg hcsum_p.le hc1_p.le) hc2_p.le)
    hb1_p.le
  have hd3 := complex_sqrt_mul_nonneg (mul_nonneg hcsum_p.le hc1_p.le) hc2_p.le
  have hd4 := complex_sqrt_mul_nonneg hcsum_p.le hc1_p.le
  push_cast at h1 h2 h3 h4 h5 hd1 hd2 hd3 hd4 ⊢
  rw [h1, h2, h3, h4, h5, hd1, hd2, hd3, hd4]

/-! ### Two-term prefactor ratio identities -/

private lemma c0_le_max_add_one (n1 n2 twoJ : ℕ) :
    (((n1 : ℤ) + n2 - twoJ) / 2).toNat ≤ max twoJ (n1 + n2) + 1 := by omega

private lemma c1_le_max_add_one (n1 n2 twoJ : ℕ) :
    (((twoJ : ℤ) + n1 - n2) / 2).toNat ≤ max twoJ (n1 + n2) + 1 := by omega

private lemma csum_le_max_add_one (n1 n2 twoJ : ℕ) :
    (((twoJ : ℤ) + n1 + n2) / 2).toNat + 1 ≤ max twoJ (n1 + n2) + 1 := by omega

private lemma two_mul_toNat_le_add_one {n X : ℕ} {m : ℤ} (h : (n : ℤ) - m = 2 * X)
    (h2 : (n : ℤ) + m = 2 * (((n : ℤ) + m) / 2).toNat ∨ ∃ y : ℕ, (n : ℤ) + m = 2 * y) :
    X ≤ n + 1 := by
  rcases h2 with h2 | ⟨y, h2⟩ <;> omega

/-- Left-shift prefactor ratio for the $E^-$-lowering recurrence of `uqSl2QCGPrefactor`. -/
theorem uqSl2QCGPrefactor_lowering_left {s : ℂ} (n1 n2 twoJ a b a1 b1 a2 b2 : ℕ)
    (hs : PosQParam s (max twoJ (n1 + n2) + 1)) (twoM1 twoM2 twoM : ℤ)
    (hsum : twoM - 2 = twoM1 + twoM2)
    (ha : (twoJ : ℤ) - twoM = 2 * a) (hb : (twoJ : ℤ) + twoM = 2 * b)
    (ha1 : (n1 : ℤ) - twoM1 = 2 * a1) (hb1 : (n1 : ℤ) + twoM1 = 2 * b1)
    (ha2 : (n2 : ℤ) - twoM2 = 2 * a2) (hb2 : (n2 : ℤ) + twoM2 = 2 * b2)
    (ha1_pos : 1 ≤ a1) (hb_pos : 1 ≤ b) :
    s ^ ((twoM2 : ℂ) / 2) *
      Complex.sqrt (qNumber s ((b1 : ℤ) + 1) * qNumber s (a1 : ℤ)) *
      uqSl2QCGPrefactor (s ^ 2) s n1 n2 twoJ (twoM1 + 2) twoM2 twoM =
    Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
      uqSl2QCGPrefactor (s ^ 2) s n1 n2 twoJ twoM1 twoM2 (twoM - 2) *
      (-s ^ twoM) / qNumber s ((a : ℤ) + 1) := by
  have hs0 : s ≠ 0 := hs.ne_zero
  have hq0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have ha1_0 : (((n1 : ℤ) - twoM1) / 2).toNat = a1 := by omega
  have hb1_0 : (((n1 : ℤ) + twoM1) / 2).toNat = b1 := by omega
  have ha2_0 : (((n2 : ℤ) - twoM2) / 2).toNat = a2 := by omega
  have hb2_0 : (((n2 : ℤ) + twoM2) / 2).toNat = b2 := by omega
  have ha_0 : (((twoJ : ℤ) - twoM) / 2).toNat = a := by omega
  have hb_0 : (((twoJ : ℤ) + twoM) / 2).toNat = b := by omega
  have ha1_1 : (((n1 : ℤ) - (twoM1 + 2)) / 2).toNat = a1 - 1 := by omega
  have hb1_1 : (((n1 : ℤ) + (twoM1 + 2)) / 2).toNat = b1 + 1 := by omega
  have ha_L : (((twoJ : ℤ) - (twoM - 2)) / 2).toNat = a + 1 := by omega
  have hb_L : (((twoJ : ℤ) + (twoM - 2)) / 2).toNat = b - 1 := by omega
  have hc0_le := c0_le_max_add_one n1 n2 twoJ
  have hc1_le := c1_le_max_add_one n1 n2 twoJ
  have hc2_le : (((twoJ : ℤ) + n2 - n1) / 2).toNat ≤ max twoJ (n1 + n2) + 1 := by
    simpa [Nat.add_comm n2 n1] using c1_le_max_add_one n2 n1 twoJ
  have hcsum_le := csum_le_max_add_one n1 n2 twoJ
  have hm_n1 : n1 ≤ max twoJ (n1 + n2) := le_trans (Nat.le_add_right n1 n2) (le_max_right _ _)
  have hm_n2 : n2 ≤ max twoJ (n1 + n2) := le_trans (Nat.le_add_left n2 n1) (le_max_right _ _)
  have hm_2j : twoJ ≤ max twoJ (n1 + n2) := le_max_left _ _
  have ha_ub : a ≤ twoJ := by clear hs hsum hs0 hq0; omega
  have hb_ub : b ≤ twoJ := by clear hs hsum hs0 hq0; omega
  have ha1_ub : a1 ≤ n1 := by clear hs hsum hs0 hq0; omega
  have hb1_ub : b1 ≤ n1 := by clear hs hsum hs0 hq0; omega
  have ha2_ub : a2 ≤ n2 := by clear hs hsum hs0 hq0; omega
  have hb2_ub : b2 ≤ n2 := by clear hs hsum hs0 hq0; omega
  have hm_top := Nat.le_succ (max twoJ (n1 + n2))
  have haN : a ≤ max twoJ (n1 + n2) + 1 := ha_ub.trans (hm_2j.trans hm_top)
  have ha1_top : a + 1 ≤ max twoJ (n1 + n2) + 1 := Nat.add_le_add_right (ha_ub.trans hm_2j) 1
  have hbN : b ≤ max twoJ (n1 + n2) + 1 := hb_ub.trans (hm_2j.trans hm_top)
  have ha1N : a1 ≤ max twoJ (n1 + n2) + 1 := ha1_ub.trans (hm_n1.trans hm_top)
  have hb1N : b1 ≤ max twoJ (n1 + n2) + 1 := hb1_ub.trans (hm_n1.trans hm_top)
  have hb1_top : b1 + 1 ≤ max twoJ (n1 + n2) + 1 := Nat.add_le_add_right (hb1_ub.trans hm_n1) 1
  have ha2N : a2 ≤ max twoJ (n1 + n2) + 1 := ha2_ub.trans (hm_n2.trans hm_top)
  have hb2N : b2 ≤ max twoJ (n1 + n2) + 1 := hb2_ub.trans (hm_n2.trans hm_top)
  have hsign_rel : (-1 : ℂ) ^ (a1 - 1) = -((-1 : ℂ) ^ a1) := by
    have hsub : (a1 - 1) + 1 = a1 := Nat.sub_add_cancel ha1_pos
    conv_rhs => rw [← hsub, pow_succ]
    ring
  have hq_rel :
      (s ^ 2) ^ ((twoM2 : ℂ) / 4) *
        (s ^ 2) ^
          ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
            ((twoM : ℂ) + 2) * ((twoM1 + 2 : ℤ) : ℂ) / 8) =
      (s ^ 2) ^
          ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
            (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) *
        s ^ twoM := by
    rw [← Complex.cpow_add _ _ hq0, ← hs.sq_cpow_div_two twoM, ← Complex.cpow_add _ _ hq0]
    congr 1
    have hsum_c : (twoM : ℂ) - 2 = (twoM1 : ℂ) + (twoM2 : ℂ) := by exact_mod_cast hsum
    push_cast
    linear_combination -((1 : ℂ) / 4) * hsum_c
  have hsq_b_a1 : Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) =
      Complex.sqrt (qNumber s (b : ℤ)) * Complex.sqrt (qNumber s ((a : ℤ) + 1)) := by
    rw [← Nat.cast_succ a, hs.qNumber_eq_re hbN, hs.qNumber_eq_re ha1_top]
    exact complex_sqrt_mul_nonneg (hs.qNumber_re_pos hb_pos hbN).le
      (hs.qNumber_re_pos (Nat.succ_pos a) ha1_top).le
  have hsq_b1_a1 :
      Complex.sqrt (qNumber s ((b1 : ℤ) + 1) * qNumber s (a1 : ℤ)) =
      Complex.sqrt (qNumber s ((b1 : ℤ) + 1)) * Complex.sqrt (qNumber s (a1 : ℤ)) := by
    rw [← Nat.cast_succ b1, hs.qNumber_eq_re hb1_top, hs.qNumber_eq_re ha1N]
    exact complex_sqrt_mul_nonneg (hs.qNumber_re_pos (Nat.succ_pos b1) hb1_top).le
      (hs.qNumber_re_pos ha1_pos ha1N).le
  have hfac_a1 : Complex.sqrt (qFactorial s a1) =
      Complex.sqrt (qFactorial s (a1 - 1)) * Complex.sqrt (qNumber s (a1 : ℤ)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ha1_pos)
    rw [hk, Nat.succ_sub_one, Nat.cast_succ]
    exact sqrt_qFactorial_succ hs k (by rw [← Nat.succ_eq_add_one, ← hk]; exact ha1N)
  have hfac_b1 : Complex.sqrt (qFactorial s (b1 + 1)) =
      Complex.sqrt (qFactorial s b1) * Complex.sqrt (qNumber s ((b1 : ℤ) + 1)) :=
    sqrt_qFactorial_succ hs b1 hb1_top
  have hfac_a : Complex.sqrt (qFactorial s (a + 1)) =
      Complex.sqrt (qFactorial s a) * Complex.sqrt (qNumber s ((a : ℤ) + 1)) :=
    sqrt_qFactorial_succ hs a ha1_top
  have hfac_b : Complex.sqrt (qFactorial s b) =
      Complex.sqrt (qFactorial s (b - 1)) * Complex.sqrt (qNumber s (b : ℤ)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hb_pos)
    rw [hk, Nat.succ_sub_one, Nat.cast_succ]
    exact sqrt_qFactorial_succ hs k (by rw [← Nat.succ_eq_add_one, ← hk]; exact hbN)
  have hne_b1s : Complex.sqrt (qNumber s ((b1 : ℤ) + 1)) ≠ 0 := by
    rw [← Nat.cast_succ b1, hs.qNumber_eq_re hb1_top,
      Complex.sqrt_of_nonneg (by exact_mod_cast (hs.qNumber_re_pos (Nat.succ_pos b1) hb1_top).le)]
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (hs.qNumber_re_pos (Nat.succ_pos b1) hb1_top)).ne'
  have hne_a1s : Complex.sqrt (qNumber s ((a : ℤ) + 1)) ≠ 0 := by
    rw [← Nat.cast_succ a, hs.qNumber_eq_re ha1_top,
      Complex.sqrt_of_nonneg (by exact_mod_cast (hs.qNumber_re_pos (Nat.succ_pos a) ha1_top).le)]
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (hs.qNumber_re_pos (Nat.succ_pos a) ha1_top)).ne'
  have hsq_a1 : qNumber s ((a : ℤ) + 1) =
      Complex.sqrt (qNumber s ((a : ℤ) + 1)) * Complex.sqrt (qNumber s ((a : ℤ) + 1)) := by
    rw [← Nat.cast_succ a, hs.qNumber_eq_re ha1_top,
      complex_sqrt_sq_of_nonneg (hs.qNumber_re_pos (Nat.succ_pos a) ha1_top).le]
  rw [← hs.sq_cpow_div_four twoM2,
    uqSl2QCGPrefactor_factored hs n1 n2 twoJ (twoM1 + 2) twoM2 twoM (Nat.add_le_add_right hm_2j 1)
      hc0_le (ha1_1.symm ▸ le_trans (Nat.sub_le _ 1) ha1N) (ha2_0.symm ▸ ha2N)
      (hb_0.symm ▸ hbN) (ha_0.symm ▸ haN) hcsum_le hc1_le hc2_le
      (hb1_1.symm ▸ hb1_top) (hb2_0.symm ▸ hb2N),
    uqSl2QCGPrefactor_factored hs n1 n2 twoJ twoM1 twoM2 (twoM - 2) (Nat.add_le_add_right hm_2j 1)
      hc0_le (ha1_0.symm ▸ ha1N) (ha2_0.symm ▸ ha2N)
      (hb_L.symm ▸ le_trans (Nat.sub_le _ 1) hbN) (ha_L.symm ▸ ha1_top)
      hcsum_le hc1_le hc2_le (hb1_0.symm ▸ hb1N) (hb2_0.symm ▸ hb2N)]
  rw [ha1_0, hb1_0, ha2_0, hb2_0, ha_0, hb_0, ha1_1, hb1_1, ha_L, hb_L,
    hsign_rel, hsq_b_a1, hsq_b1_a1, hfac_a1, hfac_b1, hfac_a, hfac_b]
  calc ((s ^ 2) ^ ((twoM2 : ℂ) / 4) *
          (Complex.sqrt (qNumber s ((b1 : ℤ) + 1)) * Complex.sqrt (qNumber s (a1 : ℤ)))) *
        ((-((-1 : ℂ) ^ a1)) *
          (s ^ 2) ^
            ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
              ((twoM : ℂ) + 2) * ((twoM1 + 2 : ℤ) : ℂ) / 8) *
          (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
            Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
            Complex.sqrt (qFactorial s (a1 - 1)) * Complex.sqrt (qFactorial s a2) *
            (Complex.sqrt (qFactorial s (b - 1)) * Complex.sqrt (qNumber s (b : ℤ))) *
            Complex.sqrt (qFactorial s a) /
            (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
              Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
              Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
              (Complex.sqrt (qFactorial s b1) * Complex.sqrt (qNumber s ((b1 : ℤ) + 1))) *
              Complex.sqrt (qFactorial s b2))))
      = (-1 : ℂ) ^ a1 *
          ((s ^ 2) ^ ((twoM2 : ℂ) / 4) *
            (s ^ 2) ^
              ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                ((twoM : ℂ) + 2) * ((twoM1 + 2 : ℤ) : ℂ) / 8)) *
          (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
            Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
            (Complex.sqrt (qFactorial s (a1 - 1)) * Complex.sqrt (qNumber s (a1 : ℤ))) *
            Complex.sqrt (qFactorial s a2) * Complex.sqrt (qFactorial s (b - 1)) *
            Complex.sqrt (qFactorial s a) /
            (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
              Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
              Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
              Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2))) *
          (-Complex.sqrt (qNumber s (b : ℤ))) *
          (Complex.sqrt (qNumber s ((b1 : ℤ) + 1)) /
            Complex.sqrt (qNumber s ((b1 : ℤ) + 1))) := by ring
    _ = Complex.sqrt (qNumber s (b : ℤ)) * Complex.sqrt (qNumber s ((a : ℤ) + 1)) *
          ((-1 : ℂ) ^ a1 *
            (s ^ 2) ^
              ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) *
            (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
              Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
              (Complex.sqrt (qFactorial s (a1 - 1)) * Complex.sqrt (qNumber s (a1 : ℤ))) *
              Complex.sqrt (qFactorial s a2) * Complex.sqrt (qFactorial s (b - 1)) *
              (Complex.sqrt (qFactorial s a) * Complex.sqrt (qNumber s ((a : ℤ) + 1))) /
              (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
                Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
                Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
                Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2)))) *
          (-s ^ twoM) / qNumber s ((a : ℤ) + 1) := by
        rw [hq_rel, div_self hne_b1s, mul_one]
        conv_rhs => enter [2]; rw [hsq_a1]
        have halg : ∀ (X sb sa sm : ℂ), sa ≠ 0 →
            (X * sm) * (-sb) = (sb * sa * (X * sa) * (-sm)) / (sa * sa) := by
          intro X sb sa sm hsa
          field_simp [hsa]
        have hpull_lhs :
            (-1 : ℂ) ^ a1 *
              ((s ^ 2) ^
                  ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                    (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) * s ^ twoM) *
              (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
                Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
                (Complex.sqrt (qFactorial s (a1 - 1)) * Complex.sqrt (qNumber s (a1 : ℤ))) *
                Complex.sqrt (qFactorial s a2) * Complex.sqrt (qFactorial s (b - 1)) *
                Complex.sqrt (qFactorial s a) /
                (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
                  Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2))) =
            ((-1 : ℂ) ^ a1 *
              (s ^ 2) ^
                ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                  (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) *
              (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
                Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
                (Complex.sqrt (qFactorial s (a1 - 1)) * Complex.sqrt (qNumber s (a1 : ℤ))) *
                Complex.sqrt (qFactorial s a2) * Complex.sqrt (qFactorial s (b - 1)) *
                Complex.sqrt (qFactorial s a) /
                (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
                  Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2)))) *
              s ^ twoM := by ring
        have hpull_rhs :
            (-1 : ℂ) ^ a1 *
              (s ^ 2) ^
                ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                  (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) *
              (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
                Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
                (Complex.sqrt (qFactorial s (a1 - 1)) * Complex.sqrt (qNumber s (a1 : ℤ))) *
                Complex.sqrt (qFactorial s a2) * Complex.sqrt (qFactorial s (b - 1)) *
                (Complex.sqrt (qFactorial s a) * Complex.sqrt (qNumber s ((a : ℤ) + 1))) /
                (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
                  Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2))) =
            ((-1 : ℂ) ^ a1 *
              (s ^ 2) ^
                ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                  (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) *
              (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
                Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
                (Complex.sqrt (qFactorial s (a1 - 1)) * Complex.sqrt (qNumber s (a1 : ℤ))) *
                Complex.sqrt (qFactorial s a2) * Complex.sqrt (qFactorial s (b - 1)) *
                Complex.sqrt (qFactorial s a) /
                (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
                  Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2)))) *
              Complex.sqrt (qNumber s ((a : ℤ) + 1)) := by ring
        rw [hpull_lhs, hpull_rhs]
        exact halg _ _ _ _ hne_a1s

/-- Right-shift prefactor ratio for the $E^-$-lowering recurrence of `uqSl2QCGPrefactor`. -/
theorem uqSl2QCGPrefactor_lowering_right {s : ℂ} (n1 n2 twoJ a b a1 b1 a2 b2 : ℕ)
    (hs : PosQParam s (max twoJ (n1 + n2) + 1)) (twoM1 twoM2 twoM : ℤ)
    (ha : (twoJ : ℤ) - twoM = 2 * a) (hb : (twoJ : ℤ) + twoM = 2 * b)
    (ha1 : (n1 : ℤ) - twoM1 = 2 * a1) (hb1 : (n1 : ℤ) + twoM1 = 2 * b1)
    (ha2 : (n2 : ℤ) - twoM2 = 2 * a2) (hb2 : (n2 : ℤ) + twoM2 = 2 * b2)
    (ha2_pos : 1 ≤ a2) (hb_pos : 1 ≤ b) :
    s ^ (-(twoM1 : ℂ) / 2) *
      Complex.sqrt (qNumber s ((b2 : ℤ) + 1) * qNumber s (a2 : ℤ)) *
      uqSl2QCGPrefactor (s ^ 2) s n1 n2 twoJ twoM1 (twoM2 + 2) twoM =
    Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
      uqSl2QCGPrefactor (s ^ 2) s n1 n2 twoJ twoM1 twoM2 (twoM - 2) /
      qNumber s ((a : ℤ) + 1) := by
  have hs0 : s ≠ 0 := hs.ne_zero
  have hq0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hc0_le := c0_le_max_add_one n1 n2 twoJ
  have hc1_le := c1_le_max_add_one n1 n2 twoJ
  have hc2_le : (((twoJ : ℤ) + n2 - n1) / 2).toNat ≤ max twoJ (n1 + n2) + 1 := by
    simpa [Nat.add_comm n2 n1] using c1_le_max_add_one n2 n1 twoJ
  have hcsum_le := csum_le_max_add_one n1 n2 twoJ
  have hm_n1 : n1 ≤ max twoJ (n1 + n2) := le_trans (Nat.le_add_right n1 n2) (le_max_right _ _)
  have hm_n2 : n2 ≤ max twoJ (n1 + n2) := le_trans (Nat.le_add_left n2 n1) (le_max_right _ _)
  have hm_2j : twoJ ≤ max twoJ (n1 + n2) := le_max_left _ _
  have ha_ub : a ≤ twoJ := by clear hs hs0 hq0; omega
  have hb_ub : b ≤ twoJ := by clear hs hs0 hq0; omega
  have ha1_ub : a1 ≤ n1 := by clear hs hs0 hq0; omega
  have hb1_ub : b1 ≤ n1 := by clear hs hs0 hq0; omega
  have ha2_ub : a2 ≤ n2 := by clear hs hs0 hq0; omega
  have hb2_ub : b2 ≤ n2 := by clear hs hs0 hq0; omega
  have hm_top := Nat.le_succ (max twoJ (n1 + n2))
  have haN : a ≤ max twoJ (n1 + n2) + 1 := ha_ub.trans (hm_2j.trans hm_top)
  have ha1_top : a + 1 ≤ max twoJ (n1 + n2) + 1 := Nat.add_le_add_right (ha_ub.trans hm_2j) 1
  have hbN : b ≤ max twoJ (n1 + n2) + 1 := hb_ub.trans (hm_2j.trans hm_top)
  have ha1N : a1 ≤ max twoJ (n1 + n2) + 1 := ha1_ub.trans (hm_n1.trans hm_top)
  have hb1N : b1 ≤ max twoJ (n1 + n2) + 1 := hb1_ub.trans (hm_n1.trans hm_top)
  have ha2N : a2 ≤ max twoJ (n1 + n2) + 1 := ha2_ub.trans (hm_n2.trans hm_top)
  have hb2N : b2 ≤ max twoJ (n1 + n2) + 1 := hb2_ub.trans (hm_n2.trans hm_top)
  have hb2_top : b2 + 1 ≤ max twoJ (n1 + n2) + 1 := Nat.add_le_add_right (hb2_ub.trans hm_n2) 1
  have ha1_0 : (((n1 : ℤ) - twoM1) / 2).toNat = a1 := by clear hs hs0 hq0; omega
  have hb1_0 : (((n1 : ℤ) + twoM1) / 2).toNat = b1 := by clear hs hs0 hq0; omega
  have ha2_0 : (((n2 : ℤ) - twoM2) / 2).toNat = a2 := by clear hs hs0 hq0; omega
  have hb2_0 : (((n2 : ℤ) + twoM2) / 2).toNat = b2 := by clear hs hs0 hq0; omega
  have ha_0 : (((twoJ : ℤ) - twoM) / 2).toNat = a := by clear hs hs0 hq0; omega
  have hb_0 : (((twoJ : ℤ) + twoM) / 2).toNat = b := by clear hs hs0 hq0; omega
  have ha2_2 : (((n2 : ℤ) - (twoM2 + 2)) / 2).toNat = a2 - 1 := by clear hs hs0 hq0; omega
  have hb2_2 : (((n2 : ℤ) + (twoM2 + 2)) / 2).toNat = b2 + 1 := by clear hs hs0 hq0; omega
  have ha_L : (((twoJ : ℤ) - (twoM - 2)) / 2).toNat = a + 1 := by clear hs hs0 hq0; omega
  have hb_L : (((twoJ : ℤ) + (twoM - 2)) / 2).toNat = b - 1 := by clear hs hs0 hq0; omega
  have hs_m1 : s ^ (-(twoM1 : ℂ) / 2) = (s ^ 2) ^ (-(twoM1 : ℂ) / 4) := by
    have hneg4 : -(twoM1 : ℂ) / 4 = (((-twoM1 : ℤ) : ℂ) / 4) := by push_cast; ring
    have hneg2 : -(twoM1 : ℂ) / 2 = (((-twoM1 : ℤ) : ℂ) / 2) := by push_cast; ring
    rw [hneg4, hneg2, hs.sq_cpow_div_four (-twoM1)]
  have hq_rel :
      (s ^ 2) ^ (-(twoM1 : ℂ) / 4) *
        (s ^ 2) ^
          ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
            ((twoM : ℂ) + 2) * (twoM1 : ℂ) / 8) =
      (s ^ 2) ^
        ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
          (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1
    push_cast
    ring
  have hsq_b_a1 : Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) =
      Complex.sqrt (qNumber s (b : ℤ)) * Complex.sqrt (qNumber s ((a : ℤ) + 1)) := by
    rw [← Nat.cast_succ a, hs.qNumber_eq_re hbN, hs.qNumber_eq_re ha1_top]
    exact complex_sqrt_mul_nonneg (hs.qNumber_re_pos hb_pos hbN).le
      (hs.qNumber_re_pos (Nat.succ_pos a) ha1_top).le
  have hsq_b2_a2 :
      Complex.sqrt (qNumber s ((b2 : ℤ) + 1) * qNumber s (a2 : ℤ)) =
      Complex.sqrt (qNumber s ((b2 : ℤ) + 1)) * Complex.sqrt (qNumber s (a2 : ℤ)) := by
    rw [← Nat.cast_succ b2, hs.qNumber_eq_re hb2_top, hs.qNumber_eq_re ha2N]
    exact complex_sqrt_mul_nonneg (hs.qNumber_re_pos (Nat.succ_pos b2) hb2_top).le
      (hs.qNumber_re_pos ha2_pos ha2N).le
  have hfac_a2 : Complex.sqrt (qFactorial s a2) =
      Complex.sqrt (qFactorial s (a2 - 1)) * Complex.sqrt (qNumber s (a2 : ℤ)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ha2_pos)
    rw [hk, Nat.succ_sub_one, Nat.cast_succ]
    exact sqrt_qFactorial_succ hs k (by rw [← Nat.succ_eq_add_one, ← hk]; exact ha2N)
  have hfac_b2 : Complex.sqrt (qFactorial s (b2 + 1)) =
      Complex.sqrt (qFactorial s b2) * Complex.sqrt (qNumber s ((b2 : ℤ) + 1)) :=
    sqrt_qFactorial_succ hs b2 hb2_top
  have hfac_a : Complex.sqrt (qFactorial s (a + 1)) =
      Complex.sqrt (qFactorial s a) * Complex.sqrt (qNumber s ((a : ℤ) + 1)) :=
    sqrt_qFactorial_succ hs a ha1_top
  have hfac_b : Complex.sqrt (qFactorial s b) =
      Complex.sqrt (qFactorial s (b - 1)) * Complex.sqrt (qNumber s (b : ℤ)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hb_pos)
    rw [hk, Nat.succ_sub_one, Nat.cast_succ]
    exact sqrt_qFactorial_succ hs k (by rw [← Nat.succ_eq_add_one, ← hk]; exact hbN)
  have hne_b2s : Complex.sqrt (qNumber s ((b2 : ℤ) + 1)) ≠ 0 := by
    rw [← Nat.cast_succ b2, hs.qNumber_eq_re hb2_top,
      Complex.sqrt_of_nonneg (by exact_mod_cast (hs.qNumber_re_pos (Nat.succ_pos b2) hb2_top).le)]
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (hs.qNumber_re_pos (Nat.succ_pos b2) hb2_top)).ne'
  have hne_a1s : Complex.sqrt (qNumber s ((a : ℤ) + 1)) ≠ 0 := by
    rw [← Nat.cast_succ a, hs.qNumber_eq_re ha1_top,
      Complex.sqrt_of_nonneg (by exact_mod_cast (hs.qNumber_re_pos (Nat.succ_pos a) ha1_top).le)]
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (hs.qNumber_re_pos (Nat.succ_pos a) ha1_top)).ne'
  have hsq_a1 : qNumber s ((a : ℤ) + 1) =
      Complex.sqrt (qNumber s ((a : ℤ) + 1)) * Complex.sqrt (qNumber s ((a : ℤ) + 1)) := by
    rw [← Nat.cast_succ a, hs.qNumber_eq_re ha1_top,
      complex_sqrt_sq_of_nonneg (hs.qNumber_re_pos (Nat.succ_pos a) ha1_top).le]
  rw [hs_m1,
    uqSl2QCGPrefactor_factored hs n1 n2 twoJ twoM1 (twoM2 + 2) twoM (Nat.add_le_add_right hm_2j 1)
      hc0_le (ha1_0.symm ▸ ha1N) (ha2_2.symm ▸ le_trans (Nat.sub_le _ 1) ha2N)
      (hb_0.symm ▸ hbN) (ha_0.symm ▸ haN) hcsum_le hc1_le hc2_le
      (hb1_0.symm ▸ hb1N) (hb2_2.symm ▸ hb2_top),
    uqSl2QCGPrefactor_factored hs n1 n2 twoJ twoM1 twoM2 (twoM - 2) (Nat.add_le_add_right hm_2j 1)
      hc0_le (ha1_0.symm ▸ ha1N) (ha2_0.symm ▸ ha2N)
      (hb_L.symm ▸ le_trans (Nat.sub_le _ 1) hbN) (ha_L.symm ▸ ha1_top)
      hcsum_le hc1_le hc2_le (hb1_0.symm ▸ hb1N) (hb2_0.symm ▸ hb2N)]
  rw [ha1_0, hb1_0, ha2_0, hb2_0, ha_0, hb_0, ha2_2, hb2_2, ha_L, hb_L,
    hsq_b_a1, hsq_b2_a2, hfac_a2, hfac_b2, hfac_a, hfac_b]
  calc (s ^ 2) ^ (-(twoM1 : ℂ) / 4) *
        (Complex.sqrt (qNumber s ((b2 : ℤ) + 1)) * Complex.sqrt (qNumber s (a2 : ℤ))) *
        ((-1 : ℂ) ^ a1 *
          (s ^ 2) ^
            ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
              ((twoM : ℂ) + 2) * (twoM1 : ℂ) / 8) *
          (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
            Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
            Complex.sqrt (qFactorial s a1) * Complex.sqrt (qFactorial s (a2 - 1)) *
            (Complex.sqrt (qFactorial s (b - 1)) * Complex.sqrt (qNumber s (b : ℤ))) *
            Complex.sqrt (qFactorial s a) /
            (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
              Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
              Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
              Complex.sqrt (qFactorial s b1) *
              (Complex.sqrt (qFactorial s b2) * Complex.sqrt (qNumber s ((b2 : ℤ) + 1))))))
      = (-1 : ℂ) ^ a1 *
          ((s ^ 2) ^ (-(twoM1 : ℂ) / 4) *
            (s ^ 2) ^
              ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                ((twoM : ℂ) + 2) * (twoM1 : ℂ) / 8)) *
          (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
            Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
            Complex.sqrt (qFactorial s a1) *
            (Complex.sqrt (qFactorial s (a2 - 1)) * Complex.sqrt (qNumber s (a2 : ℤ))) *
            Complex.sqrt (qFactorial s (b - 1)) * Complex.sqrt (qFactorial s a) /
            (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
              Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
              Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
              Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2))) *
          Complex.sqrt (qNumber s (b : ℤ)) *
          (Complex.sqrt (qNumber s ((b2 : ℤ) + 1)) /
            Complex.sqrt (qNumber s ((b2 : ℤ) + 1))) := by ring
    _ = Complex.sqrt (qNumber s (b : ℤ)) * Complex.sqrt (qNumber s ((a : ℤ) + 1)) *
          ((-1 : ℂ) ^ a1 *
            (s ^ 2) ^
              ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) *
            (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
              Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
              Complex.sqrt (qFactorial s a1) *
              (Complex.sqrt (qFactorial s (a2 - 1)) * Complex.sqrt (qNumber s (a2 : ℤ))) *
              Complex.sqrt (qFactorial s (b - 1)) *
              (Complex.sqrt (qFactorial s a) * Complex.sqrt (qNumber s ((a : ℤ) + 1))) /
              (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
                Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
                Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
                Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2)))) /
          qNumber s ((a : ℤ) + 1) := by
        rw [hq_rel, div_self hne_b2s, mul_one]
        conv_rhs => enter [2]; rw [hsq_a1]
        have halg : ∀ (X sb sa : ℂ), sa ≠ 0 →
            X * sb = (sb * sa * (X * sa)) / (sa * sa) := by
          intro X sb sa hsa
          calc X * sb
              = (X * sb * sa) / sa := by rw [mul_div_cancel_right₀ _ hsa]
            _ = (X * sb * sa * sa) / (sa * sa) := by rw [mul_div_mul_right _ _ hsa]
            _ = (sb * sa * (X * sa)) / (sa * sa) := by ring
        have hpull :
            (-1 : ℂ) ^ a1 *
              (s ^ 2) ^
                ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                  (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) *
              (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
                Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
                Complex.sqrt (qFactorial s a1) *
                (Complex.sqrt (qFactorial s (a2 - 1)) * Complex.sqrt (qNumber s (a2 : ℤ))) *
                Complex.sqrt (qFactorial s (b - 1)) *
                (Complex.sqrt (qFactorial s a) * Complex.sqrt (qNumber s ((a : ℤ) + 1))) /
                (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
                  Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2))) =
            ((-1 : ℂ) ^ a1 *
              (s ^ 2) ^
                ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                  (((twoM - 2 : ℤ) : ℂ) + 2) * (twoM1 : ℂ) / 8) *
              (Complex.sqrt (qNumber s ((twoJ : ℤ) + 1)) *
                Complex.sqrt (qFactorial s (((n1 : ℤ) + n2 - twoJ) / 2).toNat) *
                Complex.sqrt (qFactorial s a1) *
                (Complex.sqrt (qFactorial s (a2 - 1)) * Complex.sqrt (qNumber s (a2 : ℤ))) *
                Complex.sqrt (qFactorial s (b - 1)) * Complex.sqrt (qFactorial s a) /
                (Complex.sqrt (qFactorial s ((((twoJ : ℤ) + n1 + n2) / 2).toNat + 1)) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n1 - n2) / 2).toNat) *
                  Complex.sqrt (qFactorial s (((twoJ : ℤ) + n2 - n1) / 2).toNat) *
                  Complex.sqrt (qFactorial s b1) * Complex.sqrt (qFactorial s b2)))) *
              Complex.sqrt (qNumber s ((a : ℤ) + 1)) := by ring
        rw [hpull]
        exact halg _ _ _ hne_a1s


end Papers.arxiv_2304_01738
