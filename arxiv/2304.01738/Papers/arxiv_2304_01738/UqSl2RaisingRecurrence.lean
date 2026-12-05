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

public import Papers.arxiv_2304_01738.UqSl2CoprodAlgebra

import Mathlib.Tactic
import Papers.arxiv_2304_01738.UqSl2Recurrence

/-!
# Highest-Weight Annihilation and $E^+$-Raising Recurrence for $U_q(\mathfrak{sl}_2)$

This module proves that the Kirillov--Reshetikhin $U_q(\mathfrak{sl}_2)$ q-CG symbols obey
the discrete coproduct lowering action (`uqSl2QCG_coprodLowering`), highest-weight annihilation
$\Delta(E^+) C^j_{\cdot; j} = 0$ (`uqSl2QCG_highest_weight_annihilated`), and the resulting
three-term $E^+$-raising recurrence (`uqSl2QCG_raising_step`, Eqs. (6)--(11))
for arbitrary spins $(j_1, j_2, j)$ at complex deformation parameter $q = s^2$ under
`PosQParam s (2j_1 + 2j_2 + 1)`, covering both real $q = e^\hbar$ ($s > 0, s \neq 1$) and
$k$-th roots of unity $s = e^{i\pi/k}$ ($k > 2j_1 + 2j_2 + 1$, `main.tex:157`).

## Main declarations

- `Papers.arxiv_2304_01738.uqSl2QCG_coprodLowering`: coproduct lowering action
  $\Delta(E^-) C^{j_1, j_2, j}_{\cdot; m} = \sqrt{[j+m][j-m+1]}\,C^{j_1, j_2, j}_{\cdot; m-1}$.
- `Papers.arxiv_2304_01738.uqSl2QCG_highest_weight_annihilated`: highest-weight annihilation
  $\Delta(E^+) C^{j_1, j_2, j}_{\cdot; j} = 0$.
- `Papers.arxiv_2304_01738.uqSl2QCG_raising_step`: three-term $E^+$-raising recurrence of
  $U_q(\mathfrak{sl}_2)$ q-CG symbols.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 148--212):
  - Eq. (6), Eqs. (7)--(8), Eq. (11):
    `uqSl2QCG_coprodLowering`, `uqSl2QCG_highest_weight_annihilated`, `uqSl2QCG_raising_step`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_01738

/-! ### Helper identities under `PosQParam` -/

private lemma sqrt_mul_sqrt_mul_div_nonneg_raise {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) :
    Complex.sqrt (a : ℂ) * Complex.sqrt (b : ℂ) * ((c : ℂ) / (d : ℂ)) =
      ((Real.sqrt (a * b * (c / d) ^ 2) : ℝ) : ℂ) := by
  have hcd : 0 ≤ c / d := div_nonneg hc hd.le
  have hreal : Real.sqrt a * Real.sqrt b * (c / d) = Real.sqrt (a * b * (c / d) ^ 2) := by
    calc Real.sqrt a * Real.sqrt b * (c / d)
        = Real.sqrt (a * b) * Real.sqrt ((c / d) ^ 2) := by
          rw [Real.sqrt_mul ha, Real.sqrt_sq hcd]
      _ = Real.sqrt (a * b * (c / d) ^ 2) := (Real.sqrt_mul (mul_nonneg ha hb) _).symm
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast ha), Complex.sqrt_of_nonneg (by exact_mod_cast hb),
    Complex.ofReal_re, Complex.ofReal_re, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, hreal]

/-! ### Action of $\Delta(E^-)$ and $\Delta(E^+)$ on $U_q(\mathfrak{sl}_2)$ q-CG symbols -/

/-- Coproduct lowering action on a $U_q(\mathfrak{sl}_2)$ q-CG row across the entire weight
grid: $\Delta(E^-) C^{j_1, j_2, j}_{\cdot; m} = \sqrt{[j+m][j-m+1]}\,C^{j_1, j_2, j}_{\cdot; m-1}$
for all $m \in \{-j + 1, \dots, j\}$ and all $(m_1, m_2)$ in the tensor grid under
`PosQParam s (n1 + n2 + 1)`. -/
theorem uqSl2QCG_coprodLowering {s : ℂ} (n1 n2 twoJ : ℕ) (hs : PosQParam s (n1 + n2 + 1))
    (twoM1 twoM2 twoM : ℤ)
    (htri1 : Int.natAbs ((n1 : ℤ) - n2) ≤ twoJ) (htri2 : twoJ ≤ n1 + n2)
    (hpar : (2 : ℤ) ∣ ((twoJ : ℤ) - twoM))
    (hm_lo : -(twoJ : ℤ) ≤ twoM - 2) (hm_hi : twoM ≤ (twoJ : ℤ))
    (hm1 : twoM1 ∈ sl2WeightGrid n1) (hm2 : twoM2 ∈ sl2WeightGrid n2) :
    let q : ℂ := s ^ 2
    sl2CoprodLowering s n1 n2
      (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM) (twoM1, twoM2) =
    sl2LowerCoeff s twoJ (twoM - 2) *
      uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) := by
  intro q
  obtain ⟨hm1_lo, hm1_hi, hpar1⟩ := (mem_sl2WeightGrid_iff n1 twoM1).mp hm1
  obtain ⟨hm2_lo, hm2_hi, hpar2⟩ := (mem_sl2WeightGrid_iff n2 twoM2).mp hm2
  by_cases hsum : twoM - 2 = twoM1 + twoM2
  · have hstep := uqSl2QCG_lowering_step n1 n2 twoJ hs twoM1 twoM2 twoM
      hsum htri1 htri2 hpar1 hpar2 hpar hm_lo hm_hi hm1_lo hm1_hi hm2_lo hm2_hi
    dsimp only at hstep
    have hcondJ : -(twoJ : ℤ) ≤ twoM - 2 ∧ (twoM - 2) + 2 ≤ twoJ ∧
        (2 : ℤ) ∣ ((twoJ : ℤ) - (twoM - 2)) := by
      refine ⟨hm_lo, by clear hs; omega, ?_⟩
      rw [show (twoJ : ℤ) - (twoM - 2) = (twoJ : ℤ) - twoM + 2 by ring]
      exact dvd_add hpar (dvd_refl 2)
    have hlowJ : sl2LowerCoeff s twoJ (twoM - 2) =
        Complex.sqrt
          (qNumber s (((((twoJ : ℤ) + twoM) / 2).toNat : ℤ)) *
            qNumber s (((((twoJ : ℤ) - twoM) / 2).toNat : ℤ) + 1)) := by
      rw [sl2LowerCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hcondJ h]
      congr 3 <;> clear hs <;> omega
    have hlow1 : sl2LowerCoeff s n1 twoM1 =
        Complex.sqrt
          (qNumber s (((((n1 : ℤ) + twoM1) / 2).toNat : ℤ) + 1) *
            qNumber s (((((n1 : ℤ) - twoM1) / 2).toNat : ℤ))) := by
      rcases eq_or_lt_of_le hm1_hi with rfl | hlt
      · have h0 : (((n1 : ℤ) - (n1 : ℤ)) / 2).toNat = 0 := by simp
        rw [sl2LowerCoeff_top, h0]
        simp
      · have hcond1 : -(n1 : ℤ) ≤ twoM1 ∧ twoM1 + 2 ≤ n1 ∧ (2 : ℤ) ∣ ((n1 : ℤ) - twoM1) :=
          ⟨hm1_lo, by clear hs; omega, hpar1⟩
        rw [sl2LowerCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond1 h]
        congr 3 <;> clear hs <;> omega
    have hlow2 : sl2LowerCoeff s n2 twoM2 =
        Complex.sqrt
          (qNumber s (((((n2 : ℤ) + twoM2) / 2).toNat : ℤ) + 1) *
            qNumber s (((((n2 : ℤ) - twoM2) / 2).toNat : ℤ))) := by
      rcases eq_or_lt_of_le hm2_hi with rfl | hlt
      · have h0 : (((n2 : ℤ) - (n2 : ℤ)) / 2).toNat = 0 := by simp
        rw [sl2LowerCoeff_top, h0]
        simp
      · have hcond2 : -(n2 : ℤ) ≤ twoM2 ∧ twoM2 + 2 ≤ n2 ∧ (2 : ℤ) ∣ ((n2 : ℤ) - twoM2) :=
          ⟨hm2_lo, by clear hs; omega, hpar2⟩
        rw [sl2LowerCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond2 h]
        congr 3 <;> clear hs <;> omega
    rw [sl2CoprodLowering_def, hlowJ, hlow1, hlow2, hstep]
  · rw [sl2CoprodLowering_def]
    have hv0 : ¬ IsValidSl2QCGArgs n1 n2 twoJ twoM1 twoM2 (twoM - 2) := fun h ↦ hsum h.1
    have hv1 : ¬ IsValidSl2QCGArgs n1 n2 twoJ (twoM1 + 2) twoM2 twoM := fun h ↦ by
      have := h.1; omega
    have hv2 : ¬ IsValidSl2QCGArgs n1 n2 twoJ twoM1 (twoM2 + 2) twoM := fun h ↦ by
      have := h.1; omega
    rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv0,
      uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv1,
      uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv2]
    simp

private lemma hw_annihilation_mag {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    (twoJ r csum c1 c2 a b n_other k_other : ℕ) (hb : b + 1 ≤ a)
    (h2jN : twoJ + 1 ≤ N) (hrN : r ≤ N) (hcsumN : csum ≤ N) (hc1N : c1 ≤ N) (hc2N : c2 ≤ N)
    (haN : a ≤ N) (hnN : n_other ≤ N) (hkN : k_other ≤ N) :
    Complex.sqrt
        (qNumber s ((a - b : ℕ) : ℤ) * qNumber s ((b + 1 : ℕ) : ℤ)) *
      Complex.sqrt
        (qNumber s ((twoJ : ℤ) + 1) * qFactorial s r * qFactorial s (b + 1) *
          qFactorial s k_other * qFactorial s twoJ * 1 /
          (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
            qFactorial s (a - (b + 1)) * qFactorial s (n_other - k_other))) *
      (qFactorial s (n_other - k_other) * qFactorial s (a - (b + 1)) /
        (qFactorial s k_other * qFactorial s (b + 1))) =
    ((Real.sqrt
        ((qNumber s ((twoJ + 1 : ℕ) : ℤ)).re *
          (qFactorial s r).re * (qFactorial s twoJ).re *
          (qFactorial s (a - b)).re * (qFactorial s (n_other - k_other)).re /
          ((qFactorial s csum).re * (qFactorial s c1).re *
            (qFactorial s c2).re * (qFactorial s b).re *
            (qFactorial s k_other).re)) : ℝ) : ℂ) := by
  have hbN : b ≤ N := le_trans (Nat.le_succ b) (le_trans hb haN)
  have hb1N : b + 1 ≤ N := le_trans hb haN
  have habN : a - b ≤ N := le_trans (Nat.sub_le a b) haN
  have hab1N : a - (b + 1) ≤ N := le_trans (Nat.sub_le a (b + 1)) haN
  have h2j0N : twoJ ≤ N := le_trans (Nat.le_succ twoJ) h2jN
  have hnkN : n_other - k_other ≤ N := le_trans (Nat.sub_le n_other k_other) hnN
  have hab_pos : 1 ≤ a - b := Nat.le_sub_of_add_le (by clear hs; omega)
  have h2j_re : qNumber s ((twoJ : ℤ) + 1) = ((qNumber s ((twoJ + 1 : ℕ) : ℤ)).re : ℂ) := by
    rw [← Nat.cast_succ twoJ]
    exact hs.qNumber_eq_re h2jN
  have hqab_p := hs.qNumber_re_pos hab_pos habN
  have hqb1_p := hs.qNumber_re_pos (Nat.succ_pos b) hb1N
  have hq2j_p := hs.qNumber_re_pos (Nat.succ_pos twoJ) h2jN
  have hfr_p := hs.qFactorial_re_pos hrN
  have hfb_p := hs.qFactorial_re_pos hbN
  have hfb1_p := hs.qFactorial_re_pos hb1N
  have hfk_p := hs.qFactorial_re_pos hkN
  have hf2j_p := hs.qFactorial_re_pos h2j0N
  have hfcsum_p := hs.qFactorial_re_pos hcsumN
  have hfc1_p := hs.qFactorial_re_pos hc1N
  have hfc2_p := hs.qFactorial_re_pos hc2N
  have hfab_p := hs.qFactorial_re_pos habN
  have hfab1_p := hs.qFactorial_re_pos hab1N
  have hfnk_p := hs.qFactorial_re_pos hnkN
  set qab_r := (qNumber s ((a - b : ℕ) : ℤ)).re
  set qb1_r := (qNumber s ((b + 1 : ℕ) : ℤ)).re
  set q2j_r := (qNumber s ((twoJ + 1 : ℕ) : ℤ)).re
  set fr_r := (qFactorial s r).re
  set fb_r := (qFactorial s b).re
  set fb1_r := (qFactorial s (b + 1)).re
  set fk_r := (qFactorial s k_other).re
  set f2j_r := (qFactorial s twoJ).re
  set fcsum_r := (qFactorial s csum).re
  set fc1_r := (qFactorial s c1).re
  set fc2_r := (qFactorial s c2).re
  set fab_r := (qFactorial s (a - b)).re
  set fab1_r := (qFactorial s (a - (b + 1))).re
  set fnk_r := (qFactorial s (n_other - k_other)).re
  have ha_nn : 0 ≤ qab_r * qb1_r := mul_nonneg hqab_p.le hqb1_p.le
  have hb_nn : 0 ≤ q2j_r * fr_r * fb1_r * fk_r * f2j_r * 1 /
      (fcsum_r * fc1_r * fc2_r * fab1_r * fnk_r) :=
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        hq2j_p.le hfr_p.le) hfb1_p.le) hfk_p.le) hf2j_p.le) zero_le_one)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hfcsum_p.le hfc1_p.le)
        hfc2_p.le) hfab1_p.le) hfnk_p.le)
  have hc_nn : 0 ≤ fnk_r * fab1_r := mul_nonneg hfnk_p.le hfab1_p.le
  have hd_pos : 0 < fk_r * fb1_r := mul_pos hfk_p hfb1_p
  trans ((Real.sqrt (qab_r * qb1_r *
      (q2j_r * fr_r * fb1_r * fk_r * f2j_r * 1 /
        (fcsum_r * fc1_r * fc2_r * fab1_r * fnk_r)) *
      (fnk_r * fab1_r / (fk_r * fb1_r)) ^ 2) : ℝ) : ℂ)
  · conv_lhs =>
      rw [hs.qNumber_eq_re habN, hs.qNumber_eq_re hb1N, h2j_re,
        hs.qFactorial_eq_re hrN, hs.qFactorial_eq_re hb1N, hs.qFactorial_eq_re hkN,
        hs.qFactorial_eq_re h2j0N, hs.qFactorial_eq_re hcsumN, hs.qFactorial_eq_re hc1N,
        hs.qFactorial_eq_re hc2N, hs.qFactorial_eq_re hab1N, hs.qFactorial_eq_re hnkN,
        ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_div]
    exact sqrt_mul_sqrt_mul_div_nonneg_raise ha_nn hb_nn hc_nn hd_pos
  · have hFb : fb1_r = fb_r * qb1_r := hs.qFactorial_re_succ hb1N
    have hFa : fab_r = fab1_r * qab_r := by
      have hsub : a - b = (a - (b + 1)) + 1 := by clear hs; omega
      dsimp only [fab_r, fab1_r, qab_r]
      rw [hsub, hs.qFactorial_re_succ (by rw [← hsub]; exact habN)]
    have hreal_alg (x_qab x_qb1 x_q2j x_fr x_fb x_fk x_f2j x_fcsum x_fc1 x_fc2 x_fab1 x_fnk : ℝ)
        (h1 : x_fcsum ≠ 0) (h2 : x_fc1 ≠ 0) (h3 : x_fc2 ≠ 0) (h4 : x_fb ≠ 0)
        (h5 : x_fk ≠ 0) (h6 : x_qb1 ≠ 0) (h7 : x_fab1 ≠ 0) (h8 : x_fnk ≠ 0) :
        x_qab * x_qb1 * (x_q2j * x_fr * (x_fb * x_qb1) * x_fk * x_f2j * 1 /
          (x_fcsum * x_fc1 * x_fc2 * x_fab1 * x_fnk)) *
          (x_fnk * x_fab1 / (x_fk * (x_fb * x_qb1))) ^ 2 =
        x_q2j * x_fr * x_f2j * (x_fab1 * x_qab) * x_fnk /
          (x_fcsum * x_fc1 * x_fc2 * x_fb * x_fk) := by field_simp
    congr 2
    rw [hFb, hFa]
    exact hreal_alg qab_r qb1_r q2j_r fr_r fb_r fk_r f2j_r fcsum_r fc1_r fc2_r fab1_r fnk_r
      hfcsum_p.ne' hfc1_p.ne' hfc2_p.ne' hfb_p.ne' hfk_p.ne' hqb1_p.ne' hfab1_p.ne' hfnk_p.ne'

/-- Highest-weight annihilation: $\Delta(E^+) C^{j_1, j_2, j}_{\cdot; j} = 0$ identically on
`sl2WeightGrid n1 ×ˢ sl2WeightGrid n2` under `PosQParam s (n1 + n2 + 1)`. -/
theorem uqSl2QCG_highest_weight_annihilated {s : ℂ} (n1 n2 twoJ : ℕ)
    (hs : PosQParam s (n1 + n2 + 1))
    (htri1 : Int.natAbs ((n1 : ℤ) - n2) ≤ twoJ) (htri2 : twoJ ≤ n1 + n2)
    (hparJ : (2 : ℤ) ∣ ((n1 : ℤ) + n2 - twoJ))
    (twoM1 twoM2 : ℤ) (hm1 : twoM1 ∈ sl2WeightGrid n1) (hm2 : twoM2 ∈ sl2WeightGrid n2) :
    let q : ℂ := s ^ 2
    sl2CoprodRaising s n1 n2
      (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoJ : ℤ)) (twoM1, twoM2) = 0 := by
  intro q
  obtain ⟨hm1_lo, hm1_hi, hpar1⟩ := (mem_sl2WeightGrid_iff n1 twoM1).mp hm1
  obtain ⟨hm2_lo, hm2_hi, hpar2⟩ := (mem_sl2WeightGrid_iff n2 twoM2).mp hm2
  rw [sl2CoprodRaising_def]
  by_cases hsum : twoM1 + twoM2 = (twoJ : ℤ) + 2
  · have htri1' : (n2 : ℤ) - n1 ≤ twoJ := by cases abs_cases ((n1 : ℤ) - n2) <;> omega
    have htri1'' : (n1 : ℤ) - n2 ≤ twoJ := by cases abs_cases ((n1 : ℤ) - n2) <;> omega
    set k1 := (((n1 : ℤ) - twoM1) / 2).toNat
    set k2 := (((n2 : ℤ) - twoM2) / 2).toNat
    set r := (((n1 : ℤ) + n2 - twoJ) / 2).toNat
    have hk1_eq : (n1 : ℤ) - twoM1 = 2 * (k1 : ℤ) := by dsimp [k1]; clear hs; omega
    have hk2_eq : (n2 : ℤ) - twoM2 = 2 * (k2 : ℤ) := by dsimp [k2]; clear hs; omega
    have hr_eq : (n1 : ℤ) + n2 - twoJ = 2 * (r : ℤ) := by dsimp [r]; clear hs; omega
    have hr_sum : k1 + k2 + 1 = r := by clear hs; omega
    have hr_min : r ≤ min n1 n2 := by clear hs; omega
    have h2j_eq : twoJ = n1 + n2 - 2 * r := by clear hs; omega
    have hm1_eq : twoM1 = (n1 : ℤ) - 2 * (k1 : ℤ) := by clear hs; omega
    have hm2_eq : twoM2 = (n2 : ℤ) - 2 * (k2 : ℤ) := by clear hs; omega
    have hm1_sub : twoM1 - 2 = (n1 : ℤ) - 2 * ((k1 + 1 : ℕ) : ℤ) := by clear hs; omega
    have hm2_sub : twoM2 - 2 = (n2 : ℤ) - 2 * ((k2 + 1 : ℕ) : ℤ) := by clear hs; omega
    have hs0_c : s ≠ 0 := hs.ne_zero
    have hraise1 : sl2RaiseCoeff s n1 twoM1 =
        Complex.sqrt
          (qNumber s ((n1 - k1 : ℕ) : ℤ) * qNumber s ((k1 + 1 : ℕ) : ℤ)) := by
      have hcond : -(n1 : ℤ) ≤ twoM1 - 2 ∧ (twoM1 - 2) + 2 ≤ n1 ∧
          (2 : ℤ) ∣ ((n1 : ℤ) - (twoM1 - 2)) := by
        refine ⟨by clear hs; omega, by clear hs; omega, ?_⟩
        rw [show (n1 : ℤ) - (twoM1 - 2) = (n1 : ℤ) - twoM1 + 2 by ring]
        exact dvd_add hpar1 (dvd_refl 2)
      rw [sl2RaiseCoeff_def, sl2LowerCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      congr 3 <;> clear hs <;> omega
    have hraise2 : sl2RaiseCoeff s n2 twoM2 =
        Complex.sqrt
          (qNumber s ((n2 - k2 : ℕ) : ℤ) * qNumber s ((k2 + 1 : ℕ) : ℤ)) := by
      have hcond : -(n2 : ℤ) ≤ twoM2 - 2 ∧ (twoM2 - 2) + 2 ≤ n2 ∧
          (2 : ℤ) ∣ ((n2 : ℤ) - (twoM2 - 2)) := by
        refine ⟨by clear hs; omega, by clear hs; omega, ?_⟩
        rw [show (n2 : ℤ) - (twoM2 - 2) = (n2 : ℤ) - twoM2 + 2 by ring]
        exact dvd_add hpar2 (dvd_refl 2)
      rw [sl2RaiseCoeff_def, sl2LowerCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      congr 3 <;> clear hs <;> omega
    have hw1 := uqSl2QCG_highest_weight q s n1 n2 r (k1 + 1) k2
      hr_min (by clear hs; omega) (by clear hs; omega) (by clear hs; omega)
    have hw2 := uqSl2QCG_highest_weight q s n1 n2 r k1 (k2 + 1)
      hr_min (by clear hs; omega) (by clear hs; omega) (by clear hs; omega)
    dsimp only at hw1 hw2
    rw [← h2j_eq, ← hm1_sub, ← hm2_eq] at hw1
    rw [← h2j_eq, ← hm1_eq, ← hm2_sub] at hw2
    have ha1_1 : (((n1 : ℤ) - (twoM1 - 2)) / 2).toNat = k1 + 1 := by clear hs; omega
    have hb1_1 : (((n1 : ℤ) + (twoM1 - 2)) / 2).toNat = n1 - (k1 + 1) := by clear hs; omega
    have ha2_1 : (((n2 : ℤ) - twoM2) / 2).toNat = k2 := by clear hs; omega
    have hb2_1 : (((n2 : ℤ) + twoM2) / 2).toNat = n2 - k2 := by clear hs; omega
    have ha1_2 : (((n1 : ℤ) - twoM1) / 2).toNat = k1 := by clear hs; omega
    have hb1_2 : (((n1 : ℤ) + twoM1) / 2).toNat = n1 - k1 := by clear hs; omega
    have ha2_2 : (((n2 : ℤ) - (twoM2 - 2)) / 2).toNat = k2 + 1 := by clear hs; omega
    have hb2_2 : (((n2 : ℤ) + (twoM2 - 2)) / 2).toNat = n2 - (k2 + 1) := by clear hs; omega
    have haJ : (((twoJ : ℤ) - twoJ) / 2).toNat = 0 := by simp
    have hbJ : (((twoJ : ℤ) + twoJ) / 2).toNat = twoJ := by
      have : ((twoJ : ℤ) + twoJ) / 2 = (twoJ : ℤ) := by clear hs; omega
      rw [this, Int.toNat_natCast]
    have hc0 : (((n1 : ℤ) + n2 - twoJ) / 2).toNat = r := by
      rw [hr_eq]; clear hs; omega
    have hq_exp :
        s ^ ((twoM2 : ℂ) / 2) *
            q ^ ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
              ((twoJ : ℂ) + 2) * ((twoM1 - 2 : ℤ) : ℂ) / 8) =
          s ^ (-(twoM1 : ℂ) / 2) *
            q ^ ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
              ((twoJ : ℂ) + 2) * (twoM1 : ℂ) / 8) := by
      have hq0 : q ≠ 0 := pow_ne_zero 2 hs0_c
      have hm1_c : -(twoM1 : ℂ) / 2 = (((-twoM1 : ℤ) : ℂ) / 2) := by push_cast; ring
      have hm1_4 : -(twoM1 : ℂ) / 4 = (((-twoM1 : ℤ) : ℂ) / 4) := by push_cast; ring
      dsimp only [q]
      rw [← hs.sq_cpow_div_four twoM2, hm1_c, ← hs.sq_cpow_div_four (-twoM1), ← hm1_4,
        ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
      congr 1
      have hsum_c : (twoM1 : ℂ) + (twoM2 : ℂ) = (twoJ : ℂ) + 2 := by exact_mod_cast hsum
      push_cast
      linear_combination (1 / 4 : ℂ) * hsum_c
    set c1 := (((twoJ : ℤ) + n1 - n2) / 2).toNat
    set c2 := (((twoJ : ℤ) + n2 - n1) / 2).toNat
    set csum := (((twoJ : ℤ) + n1 + n2) / 2).toNat + 1
    have h2jN : twoJ + 1 ≤ n1 + n2 + 1 := Nat.add_le_add_right htri2 1
    have hrN : r ≤ n1 + n2 + 1 := by clear hs hw1 hw2; omega
    have hcsumN : csum ≤ n1 + n2 + 1 := by dsimp [csum]; clear hs hw1 hw2; omega
    have hc1N : c1 ≤ n1 + n2 + 1 := by dsimp [c1]; clear hs hw1 hw2; omega
    have hc2N : c2 ≤ n1 + n2 + 1 := by dsimp [c2]; clear hs hw1 hw2; omega
    have hn1N : n1 ≤ n1 + n2 + 1 := by omega
    have hn2N : n2 ≤ n1 + n2 + 1 := by omega
    have hk1N : k1 ≤ n1 + n2 + 1 := by clear hs hw1 hw2; omega
    have hk2N : k2 ≤ n1 + n2 + 1 := by clear hs hw1 hw2; omega
    have hmag1 := hw_annihilation_mag hs twoJ r csum c1 c2 n1 k1 n2 k2
      (by clear hs hw1 hw2; omega) h2jN hrN hcsumN hc1N hc2N hn1N hn2N hk2N
    have hmag2_raw := hw_annihilation_mag hs twoJ r csum c1 c2 n2 k2 n1 k1
      (by clear hs hw1 hw2; omega) h2jN hrN hcsumN hc1N hc2N hn2N hn1N hk1N
    have hmag2 :
        Complex.sqrt
            (qNumber s ((n2 - k2 : ℕ) : ℤ) * qNumber s ((k2 + 1 : ℕ) : ℤ)) *
          Complex.sqrt
            (qNumber s ((twoJ : ℤ) + 1) * qFactorial s r * qFactorial s k1 *
              qFactorial s (k2 + 1) * qFactorial s twoJ * 1 /
              (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
                qFactorial s (n1 - k1) * qFactorial s (n2 - (k2 + 1)))) *
          (qFactorial s (n2 - (k2 + 1)) * qFactorial s (n1 - k1) /
            (qFactorial s (k2 + 1) * qFactorial s k1)) =
        ((Real.sqrt
            ((qNumber s ((twoJ + 1 : ℕ) : ℤ)).re *
              (qFactorial s r).re * (qFactorial s twoJ).re *
              (qFactorial s (n1 - k1)).re * (qFactorial s (n2 - k2)).re /
              ((qFactorial s csum).re * (qFactorial s c1).re *
                (qFactorial s c2).re * (qFactorial s k1).re *
                (qFactorial s k2).re)) : ℝ) : ℂ) := by
      have hR2 :
          Complex.sqrt
            (qNumber s ((twoJ : ℤ) + 1) * qFactorial s r * qFactorial s k1 *
              qFactorial s (k2 + 1) * qFactorial s twoJ * 1 /
              (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
                qFactorial s (n1 - k1) * qFactorial s (n2 - (k2 + 1)))) =
          Complex.sqrt
            (qNumber s ((twoJ : ℤ) + 1) * qFactorial s r * qFactorial s (k2 + 1) *
              qFactorial s k1 * qFactorial s twoJ * 1 /
              (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
                qFactorial s (n2 - (k2 + 1)) * qFactorial s (n1 - k1))) := by
        congr 1; ring
      have hD2 :
          qFactorial s (n2 - (k2 + 1)) * qFactorial s (n1 - k1) /
            (qFactorial s (k2 + 1) * qFactorial s k1) =
          qFactorial s (n1 - k1) * qFactorial s (n2 - (k2 + 1)) /
            (qFactorial s k1 * qFactorial s (k2 + 1)) := by
        ring
      have hRHS2 :
          Real.sqrt
            ((qNumber s ((twoJ + 1 : ℕ) : ℤ)).re *
              (qFactorial s r).re * (qFactorial s twoJ).re *
              (qFactorial s (n2 - k2)).re * (qFactorial s (n1 - k1)).re /
              ((qFactorial s csum).re * (qFactorial s c1).re *
                (qFactorial s c2).re * (qFactorial s k2).re *
                (qFactorial s k1).re)) =
          Real.sqrt
            ((qNumber s ((twoJ + 1 : ℕ) : ℤ)).re *
              (qFactorial s r).re * (qFactorial s twoJ).re *
              (qFactorial s (n1 - k1)).re * (qFactorial s (n2 - k2)).re /
              ((qFactorial s csum).re * (qFactorial s c1).re *
                (qFactorial s c2).re * (qFactorial s k1).re *
                (qFactorial s k2).re)) := by
        congr 1; ring
      rw [hR2, hD2, hmag2_raw, hRHS2]
    rw [hraise1, hraise2, hw1, hw2, uqSl2QCGPrefactor_def, uqSl2QCGPrefactor_def]
    dsimp only
    rw [ha1_1, hb1_1, ha2_1, hb2_1, ha1_2, hb1_2, ha2_2, hb2_2, haJ, hbJ, hc0, qFactorial_zero]
    set S1 := Complex.sqrt
      (qNumber s ((n1 - k1 : ℕ) : ℤ) * qNumber s ((k1 + 1 : ℕ) : ℤ))
    set R1 := Complex.sqrt
      (qNumber s ((twoJ : ℤ) + 1) * qFactorial s r * qFactorial s (k1 + 1) *
        qFactorial s k2 * qFactorial s twoJ * 1 /
        (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
          qFactorial s (n1 - (k1 + 1)) * qFactorial s (n2 - k2)))
    set D1 := qFactorial s (n2 - k2) * qFactorial s (n1 - (k1 + 1)) /
      (qFactorial s k2 * qFactorial s (k1 + 1))
    set S2 := Complex.sqrt
      (qNumber s ((n2 - k2 : ℕ) : ℤ) * qNumber s ((k2 + 1 : ℕ) : ℤ))
    set R2 := Complex.sqrt
      (qNumber s ((twoJ : ℤ) + 1) * qFactorial s r * qFactorial s k1 *
        qFactorial s (k2 + 1) * qFactorial s twoJ * 1 /
        (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
          qFactorial s (n1 - k1) * qFactorial s (n2 - (k2 + 1))))
    set D2 := qFactorial s (n2 - (k2 + 1)) * qFactorial s (n1 - k1) /
      (qFactorial s (k2 + 1) * qFactorial s k1)
    have hreassoc :
        s ^ ((twoM2 : ℂ) / 2) * S1 *
            ((-1 : ℂ) ^ (k1 + 1) *
              q ^ ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                ((twoJ : ℂ) + 2) * ((twoM1 - 2 : ℤ) : ℂ) / 8) * R1 * D1) +
          s ^ (-(twoM1 : ℂ) / 2) * S2 *
            ((-1 : ℂ) ^ k1 *
              q ^ ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                ((twoJ : ℂ) + 2) * (twoM1 : ℂ) / 8) * R2 * D2) =
        (-1 : ℂ) ^ (k1 + 1) *
            (s ^ ((twoM2 : ℂ) / 2) *
              q ^ ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                ((twoJ : ℂ) + 2) * ((twoM1 - 2 : ℤ) : ℂ) / 8)) * (S1 * R1 * D1) +
          (-1 : ℂ) ^ k1 *
            (s ^ (-(twoM1 : ℂ) / 2) *
              q ^ ((((n2 : ℂ) * (n2 + 2) - (n1 : ℂ) * (n1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
                ((twoJ : ℂ) + 2) * (twoM1 : ℂ) / 8)) * (S2 * R2 * D2) := by ring
    simp only [Int.cast_natCast]
    rw [hreassoc, hmag1, hmag2, hq_exp, pow_succ]
    ring
  · have hv1 : ¬ IsValidSl2QCGArgs n1 n2 twoJ (twoM1 - 2) twoM2 (twoJ : ℤ) := fun h ↦ by
      have := h.1; omega
    have hv2 : ¬ IsValidSl2QCGArgs n1 n2 twoJ twoM1 (twoM2 - 2) (twoJ : ℤ) := fun h ↦ by
      have := h.1; omega
    rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv1,
      uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv2]
    simp

/-- **Three-term $E^+$-raising recurrence (`\label{su2ladder}`, Eqs. (6)--(11))**:
for any admissible doubled spins $(n_1, n_2, \mathrm{twoJ})$ and doubled weight $\mathrm{twoM}$ with
$-2j \le \mathrm{twoM} \le 2j - 2$ under `PosQParam s (n1 + n2 + 1)`,
$$\begin{aligned}
\sqrt{[j-m][j+m+1]}\,\begin{bmatrix} j_1 & j_2 & j \\ m_1 & m_2 & m + 1 \end{bmatrix}
  &= s^{m_2}\sqrt{[j_1+m_1][j_1-m_1+1]}\,
    \begin{bmatrix} j_1 & j_2 & j \\ m_1 - 1 & m_2 & m \end{bmatrix} \\
  &\quad + s^{-m_1}\sqrt{[j_2+m_2][j_2-m_2+1]}\,
    \begin{bmatrix} j_1 & j_2 & j \\ m_1 & m_2 - 1 & m \end{bmatrix},
\end{aligned}$$
derived inductively from `uqSl2QCG_lowering_step` via the quantum Lie commutator
$[\Delta(E^+), \Delta(E^-)] = [2H]_s$ and highest-weight annihilation. -/
theorem uqSl2QCG_raising_step {s : ℂ} (n1 n2 twoJ : ℕ) (hs : PosQParam s (n1 + n2 + 1))
    (htri1 : Int.natAbs ((n1 : ℤ) - n2) ≤ twoJ) (htri2 : twoJ ≤ n1 + n2)
    (hparJ : (2 : ℤ) ∣ ((n1 : ℤ) + n2 - twoJ))
    (twoM1 twoM2 twoM : ℤ)
    (hm1 : twoM1 ∈ sl2WeightGrid n1) (hm2 : twoM2 ∈ sl2WeightGrid n2)
    (hpar : (2 : ℤ) ∣ ((twoJ : ℤ) - twoM))
    (hm_lo : -(twoJ : ℤ) ≤ twoM) (hm_hi : twoM + 2 ≤ (twoJ : ℤ)) :
    let q : ℂ := s ^ 2
    sl2CoprodRaising s n1 n2
      (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM) (twoM1, twoM2) =
    sl2RaiseCoeff s twoJ (twoM + 2) *
      uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM + 2) := by
  intro q
  have hs_max : PosQParam s (max n1 n2) := hs.mono (by omega)
  have hs_twoJ : PosQParam s twoJ := hs.mono (by omega)
  have hmain : ∀ (l : ℕ) (twoM : ℤ) (twoM1 twoM2 : ℤ),
      twoM1 ∈ sl2WeightGrid n1 → twoM2 ∈ sl2WeightGrid n2 →
      (2 : ℤ) ∣ ((twoJ : ℤ) - twoM) → -(twoJ : ℤ) ≤ twoM → twoM + 2 ≤ (twoJ : ℤ) →
      (((twoJ : ℤ) - twoM) / 2).toNat = l →
      sl2CoprodRaising s n1 n2
        (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM) (twoM1, twoM2) =
      sl2RaiseCoeff s twoJ (twoM + 2) *
        uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM + 2) := by
    intro l
    induction l with
    | zero =>
      intro twoM _ _ _ _ _ _ hm_hi hl0
      clear hs hs_max hs_twoJ; omega
    | succ l ih =>
      intro twoM twoM1 twoM2 hm1 hm2 hpar hm_lo hm_hi hl
      have hpar_next : (2 : ℤ) ∣ ((twoJ : ℤ) - (twoM + 2)) := by
        rw [show (twoJ : ℤ) - (twoM + 2) = (twoJ : ℤ) - twoM - 2 by ring]
        exact dvd_sub hpar (dvd_refl 2)
      have hlow_rel :
          sl2LowerCoeff s twoJ twoM *
            sl2CoprodRaising s n1 n2
              (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM) (twoM1, twoM2) =
          sl2CoprodRaising s n1 n2
            (sl2CoprodLowering s n1 n2
              (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2))) (twoM1, twoM2) := by
        have hstep_fn :
            sl2CoprodLowering s n1 n2
              (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2)) (twoM1, twoM2) =
            sl2LowerCoeff s twoJ twoM *
              uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 twoM := by
          simpa [show twoM + 2 - 2 = twoM by omega] using uqSl2QCG_coprodLowering n1 n2 twoJ hs
            twoM1 twoM2 (twoM + 2) htri1 htri2 hpar_next (by clear hs; omega) hm_hi hm1 hm2
        rw [sl2CoprodRaising_def, sl2CoprodRaising_def]
        dsimp only
        have h1m : twoM1 - 2 ∈ sl2WeightGrid n1 ∨ sl2RaiseCoeff s n1 twoM1 = 0 := by
          obtain ⟨hlo1, hhi1, hp1⟩ := (mem_sl2WeightGrid_iff n1 twoM1).mp hm1
          rcases eq_or_lt_of_le hlo1 with rfl | hgt1
          · exact Or.inr (sl2RaiseCoeff_bot s n1)
          · refine Or.inl ((mem_sl2WeightGrid_iff n1 (twoM1 - 2)).mpr
              ⟨by clear hs; omega, by clear hs; omega, ?_⟩)
            rw [show (n1 : ℤ) - (twoM1 - 2) = (n1 : ℤ) - twoM1 + 2 by ring]
            exact dvd_add hp1 (dvd_refl 2)
        have h2m : twoM2 - 2 ∈ sl2WeightGrid n2 ∨ sl2RaiseCoeff s n2 twoM2 = 0 := by
          obtain ⟨hlo2, hhi2, hp2⟩ := (mem_sl2WeightGrid_iff n2 twoM2).mp hm2
          rcases eq_or_lt_of_le hlo2 with rfl | hgt2
          · exact Or.inr (sl2RaiseCoeff_bot s n2)
          · refine Or.inl ((mem_sl2WeightGrid_iff n2 (twoM2 - 2)).mpr
              ⟨by clear hs; omega, by clear hs; omega, ?_⟩)
            rw [show (n2 : ℤ) - (twoM2 - 2) = (n2 : ℤ) - twoM2 + 2 by ring]
            exact dvd_add hp2 (dvd_refl 2)
        have ht1 :
            s ^ ((twoM2 : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 *
                sl2CoprodLowering s n1 n2
                  (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2)) (twoM1 - 2, twoM2) =
              sl2LowerCoeff s twoJ twoM *
                (s ^ ((twoM2 : ℂ) / 2) * sl2RaiseCoeff s n1 twoM1 *
                  uqSl2QCG q s n1 n2 twoJ (twoM1 - 2) twoM2 twoM) := by
          rcases h1m with hm1' | hr0
          · have hst := uqSl2QCG_coprodLowering n1 n2 twoJ hs (twoM1 - 2) twoM2
              (twoM + 2) htri1 htri2 hpar_next (by clear hs; omega) hm_hi hm1' hm2
            dsimp only at hst
            have hsub2 : twoM + 2 - 2 = twoM := by omega
            rw [hsub2] at hst
            rw [hst]
            ring
          · simp [hr0]
        have ht2 :
            s ^ (-(twoM1 : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 *
                sl2CoprodLowering s n1 n2
                  (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2)) (twoM1, twoM2 - 2) =
              sl2LowerCoeff s twoJ twoM *
                (s ^ (-(twoM1 : ℂ) / 2) * sl2RaiseCoeff s n2 twoM2 *
                  uqSl2QCG q s n1 n2 twoJ twoM1 (twoM2 - 2) twoM) := by
          rcases h2m with hm2' | hr0
          · have hst := uqSl2QCG_coprodLowering n1 n2 twoJ hs twoM1 (twoM2 - 2)
              (twoM + 2) htri1 htri2 hpar_next (by clear hs; omega) hm_hi hm1 hm2'
            dsimp only at hst
            have hsub2 : twoM + 2 - 2 = twoM := by omega
            rw [hsub2] at hst
            rw [hst]
            ring
          · simp [hr0]
        rw [ht1, ht2]
        ring
      have hcomm := sl2Coprod_commutator n1 n2 hs_max
        (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2)) twoM1 twoM2 hm1 hm2
      have hcomm_apply :
          sl2CoprodRaising s n1 n2
            (sl2CoprodLowering s n1 n2
              (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2))) (twoM1, twoM2) =
          sl2CoprodLowering s n1 n2
            (sl2CoprodRaising s n1 n2
              (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2))) (twoM1, twoM2) +
            qNumber s (twoM1 + twoM2) *
              uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM + 2) := by
        linear_combination hcomm
      have hlow_raise :
          sl2CoprodLowering s n1 n2
            (sl2CoprodRaising s n1 n2
              (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2))) (twoM1, twoM2) =
          sl2LowerCoeff s twoJ (twoM + 2) * sl2LowerCoeff s twoJ (twoM + 2) *
            uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM + 2) := by
        rcases eq_or_lt_of_le hm_hi with htop | hlt_next
        · have htop_eq : twoM + 2 = (twoJ : ℤ) := by clear hs; omega
          rw [htop_eq, sl2LowerCoeff_top]
          simp only [zero_mul]
          rw [sl2CoprodLowering_def]
          dsimp only
          have h1p : twoM1 + 2 ∈ sl2WeightGrid n1 ∨ sl2LowerCoeff s n1 twoM1 = 0 := by
            obtain ⟨hlo1, hhi1, hp1⟩ := (mem_sl2WeightGrid_iff n1 twoM1).mp hm1
            rcases eq_or_lt_of_le hhi1 with rfl | hlt1
            · exact Or.inr (sl2LowerCoeff_top s n1)
            · refine Or.inl ((mem_sl2WeightGrid_iff n1 (twoM1 + 2)).mpr
                ⟨by clear hs; omega, by clear hs; omega, ?_⟩)
              rw [show (n1 : ℤ) - (twoM1 + 2) = (n1 : ℤ) - twoM1 - 2 by ring]
              exact dvd_sub hp1 (dvd_refl 2)
          have h2p : twoM2 + 2 ∈ sl2WeightGrid n2 ∨ sl2LowerCoeff s n2 twoM2 = 0 := by
            obtain ⟨hlo2, hhi2, hp2⟩ := (mem_sl2WeightGrid_iff n2 twoM2).mp hm2
            rcases eq_or_lt_of_le hhi2 with rfl | hlt2
            · exact Or.inr (sl2LowerCoeff_top s n2)
            · refine Or.inl ((mem_sl2WeightGrid_iff n2 (twoM2 + 2)).mpr
                ⟨by clear hs; omega, by clear hs; omega, ?_⟩)
              rw [show (n2 : ℤ) - (twoM2 + 2) = (n2 : ℤ) - twoM2 - 2 by ring]
              exact dvd_sub hp2 (dvd_refl 2)
          have ha1 :
              s ^ ((twoM2 : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
                sl2CoprodRaising s n1 n2
                  (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoJ : ℤ))
                  (twoM1 + 2, twoM2) = 0 := by
            rcases h1p with hm1' | hl0
            · have hhw := uqSl2QCG_highest_weight_annihilated n1 n2 twoJ hs
                htri1 htri2 hparJ (twoM1 + 2) twoM2 hm1' hm2
              dsimp only at hhw
              rw [hhw, mul_zero]
            · simp [hl0]
          have ha2 :
              s ^ (-(twoM1 : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
                sl2CoprodRaising s n1 n2
                  (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoJ : ℤ))
                  (twoM1, twoM2 + 2) = 0 := by
            rcases h2p with hm2' | hl0
            · have hhw := uqSl2QCG_highest_weight_annihilated n1 n2 twoJ hs
                htri1 htri2 hparJ twoM1 (twoM2 + 2) hm1 hm2'
              dsimp only at hhw
              rw [hhw, mul_zero]
            · simp [hl0]
          rw [ha1, ha2, add_zero]
        · have hl_next : (((twoJ : ℤ) - (twoM + 2)) / 2).toNat = l := by clear hs; omega
          have h1p : twoM1 + 2 ∈ sl2WeightGrid n1 ∨ sl2LowerCoeff s n1 twoM1 = 0 := by
            obtain ⟨hlo1, hhi1, hp1⟩ := (mem_sl2WeightGrid_iff n1 twoM1).mp hm1
            rcases eq_or_lt_of_le hhi1 with rfl | hlt1
            · exact Or.inr (sl2LowerCoeff_top s n1)
            · refine Or.inl ((mem_sl2WeightGrid_iff n1 (twoM1 + 2)).mpr
                ⟨by clear hs; omega, by clear hs; omega, ?_⟩)
              rw [show (n1 : ℤ) - (twoM1 + 2) = (n1 : ℤ) - twoM1 - 2 by ring]
              exact dvd_sub hp1 (dvd_refl 2)
          have h2p : twoM2 + 2 ∈ sl2WeightGrid n2 ∨ sl2LowerCoeff s n2 twoM2 = 0 := by
            obtain ⟨hlo2, hhi2, hp2⟩ := (mem_sl2WeightGrid_iff n2 twoM2).mp hm2
            rcases eq_or_lt_of_le hhi2 with rfl | hlt2
            · exact Or.inr (sl2LowerCoeff_top s n2)
            · refine Or.inl ((mem_sl2WeightGrid_iff n2 (twoM2 + 2)).mpr
                ⟨by clear hs; omega, by clear hs; omega, ?_⟩)
              rw [show (n2 : ℤ) - (twoM2 + 2) = (n2 : ℤ) - twoM2 - 2 by ring]
              exact dvd_sub hp2 (dvd_refl 2)
          have ha1 :
              s ^ ((twoM2 : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
                sl2CoprodRaising s n1 n2
                  (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2))
                  (twoM1 + 2, twoM2) =
              sl2RaiseCoeff s twoJ (twoM + 4) *
                (s ^ ((twoM2 : ℂ) / 2) * sl2LowerCoeff s n1 twoM1 *
                  uqSl2QCG q s n1 n2 twoJ (twoM1 + 2) twoM2 (twoM + 4)) := by
            rcases h1p with hm1' | hl0
            · have hih := ih (twoM + 2) (twoM1 + 2) twoM2 hm1' hm2 hpar_next
                (by clear hs; omega) (by clear hs; omega) hl_next
              rw [show twoM + 2 + 2 = twoM + 4 by ring] at hih
              rw [hih]
              ring
            · simp [hl0]
          have ha2 :
              s ^ (-(twoM1 : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
                sl2CoprodRaising s n1 n2
                  (fun p ↦ uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2))
                  (twoM1, twoM2 + 2) =
              sl2RaiseCoeff s twoJ (twoM + 4) *
                (s ^ (-(twoM1 : ℂ) / 2) * sl2LowerCoeff s n2 twoM2 *
                  uqSl2QCG q s n1 n2 twoJ twoM1 (twoM2 + 2) (twoM + 4)) := by
            rcases h2p with hm2' | hl0
            · have hih := ih (twoM + 2) twoM1 (twoM2 + 2) hm1 hm2' hpar_next
                (by clear hs; omega) (by clear hs; omega) hl_next
              rw [show twoM + 2 + 2 = twoM + 4 by ring] at hih
              rw [hih]
              ring
            · simp [hl0]
          rw [sl2CoprodLowering_def]
          dsimp only
          rw [ha1, ha2, ← mul_add]
          have hpar4 : (2 : ℤ) ∣ ((twoJ : ℤ) - (twoM + 4)) := by
            rw [show (twoJ : ℤ) - (twoM + 4) = (twoJ : ℤ) - twoM - 4 by ring]
            exact dvd_sub hpar (⟨2, by ring⟩ : (2 : ℤ) ∣ 4)
          have hcop4 := uqSl2QCG_coprodLowering n1 n2 twoJ hs twoM1 twoM2 (twoM + 4)
            htri1 htri2 hpar4 (by clear hs; omega) (by clear hs; omega) hm1 hm2
          dsimp only at hcop4
          rw [sl2CoprodLowering_def] at hcop4
          dsimp only at hcop4
          rw [show s ^ 2 = q from rfl, show twoM + 4 - 2 = twoM + 2 by ring] at hcop4
          rw [hcop4, show twoM + 4 = (twoM + 2) + 2 by ring, sl2RaiseCoeff_add_two]
          ring
      have hquad :
          sl2LowerCoeff s twoJ (twoM + 2) * sl2LowerCoeff s twoJ (twoM + 2) *
              uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM + 2) +
            qNumber s (twoM1 + twoM2) *
              uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM + 2) =
          sl2LowerCoeff s twoJ twoM *
            (sl2RaiseCoeff s twoJ (twoM + 2) *
              uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM + 2)) := by
        by_cases hsum2 : twoM + 2 = twoM1 + twoM2
        · have hmem2 : (twoM + 2) ∈ sl2WeightGrid twoJ :=
            (mem_sl2WeightGrid_iff twoJ (twoM + 2)).mpr ⟨by clear hs; omega, hm_hi, hpar_next⟩
          have hcas := sl2RaiseCoeff_sq_sub_sl2LowerCoeff_sq twoJ hs_twoJ (twoM + 2) hmem2
          rw [sl2RaiseCoeff_add_two] at hcas
          rw [← hsum2, sl2RaiseCoeff_add_two]
          linear_combination -hcas * uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM + 2)
        · have hnotv : ¬ IsValidSl2QCGArgs n1 n2 twoJ twoM1 twoM2 (twoM + 2) := fun h ↦ hsum2 h.1
          rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hnotv]
          simp
      have hne_low := sl2LowerCoeff_ne_zero twoJ hs_twoJ twoM hm_lo hm_hi hpar
      apply mul_left_cancel₀ hne_low
      rw [hlow_rel, hcomm_apply, hlow_raise, hquad]
  exact hmain (((twoJ : ℤ) - twoM) / 2).toNat twoM twoM1 twoM2 hm1 hm2 hpar hm_lo hm_hi rfl

end Papers.arxiv_2304_01738
