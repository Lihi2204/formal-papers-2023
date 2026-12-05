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

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2304_01738.UqSl2ClebschGordan

import Mathlib.Tactic
import TauCeti.QuantumGroups.QuantumInteger.Basic
import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Spin-$1/2$ $U_q(\mathfrak{sl}_2)$ q-CG Evaluations ($j = j_1 - 1/2$)

This module proves the closed-form evaluations of the spin-$1/2$ $U_q(\mathfrak{sl}_2)$ quantum
Clebsch--Gordan (q-CG) symbols in the $j = j_1 - 1/2$ channel (`\label{ortho2}`, Eq. (12),
Section 2) of Ayaz Ahmed, P. Ramadevi, and Shoaib Akhtar,
*Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$* (`arXiv:2304.01738`).

## Main declarations

- `Papers.arxiv_2304_01738.uqSl2QCG_spin_half_minus_up`: closed-form evaluation of
  $\begin{bmatrix} n/2 & 1/2 & (n-1)/2 \\ n/2 - r & 1/2 & (n+1)/2 - r \end{bmatrix}$.
- `Papers.arxiv_2304_01738.uqSl2QCG_spin_half_minus_down`: closed-form evaluation of
  $\begin{bmatrix} n/2 & 1/2 & (n-1)/2 \\ n/2 - r & -1/2 & (n-1)/2 - r \end{bmatrix}$.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 178--212):
  - Spin-$1/2$ specialization of Eq. (11) for Eq. (12)
- `Papers/arxiv_2304_01738/UqSl2Orthogonality.lean`: consumes these closed forms for spin-$1/2$
  row and column orthogonality.

## Formalization Notes

None for the spin-$1/2$ q-CG evaluations.
-/

public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Helper identities under `PosQParam` -/

private lemma complex_sqrt_of_real_nonneg_ortho {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx)]
  simp

private lemma qNumber_add_decomp {s : ℂ} (hs0 : s ≠ 0) (n r : ℕ) (hr : r ≤ n) :
    s ^ (r : ℤ) * qNumber s ((n - r : ℕ) : ℤ) +
      s ^ (-((n - r : ℕ) : ℤ)) * qNumber s (r : ℤ) = qNumber s (n : ℤ) := by
  rw [qNumber_def, qNumber_def, qNumber_def]
  have h1 : s ^ (r : ℤ) * s ^ ((n - r : ℕ) : ℤ) = s ^ (n : ℤ) := by
    rw [← zpow_add₀ hs0]
    congr 1
    omega
  have h2 : s ^ (r : ℤ) * s ^ (-((n - r : ℕ) : ℤ)) =
      s ^ (-((n - r : ℕ) : ℤ)) * s ^ (r : ℤ) := mul_comm _ _
  have h3 : s ^ (-((n - r : ℕ) : ℤ)) * s ^ (-(r : ℤ)) = s ^ (-(n : ℤ)) := by
    rw [← zpow_add₀ hs0]
    congr 1
    omega
  field_simp
  congr 1
  calc s ^ (r : ℤ) * (s ^ ((n - r : ℕ) : ℤ) - s ^ (-((n - r : ℕ) : ℤ))) +
        s ^ (-((n - r : ℕ) : ℤ)) * (s ^ (r : ℤ) - s ^ (-(r : ℤ)))
      = s ^ (r : ℤ) * s ^ ((n - r : ℕ) : ℤ) -
          s ^ (r : ℤ) * s ^ (-((n - r : ℕ) : ℤ)) +
          s ^ (-((n - r : ℕ) : ℤ)) * s ^ (r : ℤ) -
          s ^ (-((n - r : ℕ) : ℤ)) * s ^ (-(r : ℤ)) := by ring
    _ = s ^ (n : ℤ) - s ^ (-(n : ℤ)) := by rw [h1, h2, h3]; ring

private lemma complex_sqrt_mul_sq_mul_inv {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    Complex.sqrt ((a * w ^ 2 : ℝ) : ℂ) * ((w⁻¹ : ℝ) : ℂ) = Complex.sqrt (a : ℂ) := by
  rw [complex_sqrt_of_real_nonneg_ortho (mul_nonneg ha.le (sq_nonneg w)),
    complex_sqrt_of_real_nonneg_ortho ha.le, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_mul ha.le, Real.sqrt_sq hw.le, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]

private lemma uqSl2QCG_spin_half_unfold (q s : ℂ) (n twoJ : ℕ) (twoM1 twoM2 twoM : ℤ)
    (hm_eq : twoM = twoM1 + twoM2)
    (htri1 : ((n : ℤ) - 1).natAbs ≤ twoJ) (htri2 : twoJ ≤ n + 1)
    (hm1_lo : -(n : ℤ) ≤ twoM1) (hm1_hi : twoM1 ≤ n)
    (hm2_lo : (-1 : ℤ) ≤ twoM2) (hm2_hi : twoM2 ≤ 1)
    (hm_lo : -(twoJ : ℤ) ≤ twoM) (hm_hi : twoM ≤ twoJ)
    (a1 a2 a : ℕ) (ha1 : (n : ℤ) - twoM1 = 2 * a1)
    (ha2 : (1 : ℤ) - twoM2 = 2 * a2) (ha : (twoJ : ℤ) - twoM = 2 * a) :
    uqSl2QCG q s n 1 twoJ twoM1 twoM2 twoM =
      uqSl2QCGPrefactor q s n 1 twoJ twoM1 twoM2 twoM *
        uqSl2QCGSum s n 1 twoJ twoM1 twoM := by
  have hvalid : IsValidSl2QCGArgs n 1 twoJ twoM1 twoM2 twoM :=
    ⟨hm_eq, htri1, htri2, hm1_lo, hm1_hi, hm2_lo, hm2_hi, hm_lo, hm_hi,
      ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a, ha⟩⟩
  rw [uqSl2QCG_def, ite_eq_left_iff.mpr fun h ↦ absurd hvalid h]

private lemma spin_half_a1 (n r : ℕ) :
    (((n : ℤ) - ((n : ℤ) - 2 * r)) / 2).toNat = r := by
  have : ((n : ℤ) - ((n : ℤ) - 2 * r)) / 2 = (r : ℤ) := by omega
  rw [this, Int.toNat_natCast]

private lemma spin_half_b1 (n r : ℕ) (hr : r ≤ n) :
    (((n : ℤ) + ((n : ℤ) - 2 * r)) / 2).toNat = n - r := by
  have : ((n : ℤ) + ((n : ℤ) - 2 * r)) / 2 = ((n - r : ℕ) : ℤ) := by omega
  rw [this, Int.toNat_natCast]

/-! ### Closed-form spin-$1/2$ $U_q(\mathfrak{sl}_2)$ q-CG evaluations ($j = j_1 - 1/2$) -/

/-- Closed-form $U_q(\mathfrak{sl}_2)$ q-CG symbol for $j_1 = n/2, j_2 = 1/2, j = (n-1)/2$,
$m_2 = 1/2$ ($m_1 = n/2 - r$, $1 \le r \le n$):
$$\begin{bmatrix} n/2 & 1/2 & (n-1)/2 \\ n/2 - r & 1/2 & (n+1)/2 - r \end{bmatrix} =
  -q^{-(n + 1 - r)/4}\sqrt{\frac{[r]}{[n + 1]}}.$$ -/
theorem uqSl2QCG_spin_half_minus_up {s : ℂ} (n r : ℕ) (hs : PosQParam s (n + 1))
    (hr1 : 1 ≤ r) (hr : r ≤ n) :
    let q : ℂ := s ^ 2
    uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * r) 1 ((n : ℤ) + 1 - 2 * r) =
      -q ^ (-((n + 1 - r : ℕ) : ℂ) / 4) *
        Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
  intro q
  have hq : q ≠ 0 := pow_ne_zero 2 hs.ne_zero
  have hd : s - s⁻¹ ≠ 0 := hs.sub_inv_ne_zero
  rw [uqSl2QCG_spin_half_unfold q s n (n - 1) ((n : ℤ) - 2 * r) 1 ((n : ℤ) + 1 - 2 * r)
    (by omega) (by cases abs_cases ((n : ℤ) - 1) <;> omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    r 0 (r - 1) (by omega) (by omega) (by omega),
    uqSl2QCGPrefactor_def, uqSl2QCGSum_def]
  dsimp only
  have ha1 := spin_half_a1 n r
  have hb1 := spin_half_b1 n r (by omega)
  have ha2 : (((1 : ℕ) - (1 : ℤ)) / 2).toNat = 0 := rfl
  have hb2 : (((1 : ℕ) + (1 : ℤ)) / 2).toNat = 1 := rfl
  have ha : ((((n - 1 : ℕ) : ℤ) - ((n : ℤ) + 1 - 2 * r)) / 2).toNat = r - 1 := by
    have : (((n - 1 : ℕ) : ℤ) - ((n : ℤ) + 1 - 2 * r)) / 2 = ((r - 1 : ℕ) : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hb : ((((n - 1 : ℕ) : ℤ) + ((n : ℤ) + 1 - 2 * r)) / 2).toNat = n - r := by
    have : (((n - 1 : ℕ) : ℤ) + ((n : ℤ) + 1 - 2 * r)) / 2 = ((n - r : ℕ) : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hc0 : (((n : ℤ) + (1 : ℕ) - ((n - 1 : ℕ) : ℤ)) / 2).toNat = 1 := by
    have : ((n : ℤ) + (1 : ℕ) - ((n - 1 : ℕ) : ℤ)) / 2 = 1 := by omega
    rw [this]; rfl
  have hc1 : ((((n - 1 : ℕ) : ℤ) + (n : ℤ) - (1 : ℕ)) / 2).toNat = n - 1 := by
    have : (((n - 1 : ℕ) : ℤ) + (n : ℤ) - (1 : ℕ)) / 2 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hc2 : ((((n - 1 : ℕ) : ℤ) + (1 : ℕ) - (n : ℤ)) / 2).toNat = 0 := by
    have : (((n - 1 : ℕ) : ℤ) + (1 : ℕ) - (n : ℤ)) / 2 = 0 := by omega
    rw [this]; rfl
  have hcsum : ((((n - 1 : ℕ) : ℤ) + (n : ℤ) + (1 : ℕ)) / 2).toNat + 1 = n + 1 := by
    have : (((n - 1 : ℕ) : ℤ) + (n : ℤ) + (1 : ℕ)) / 2 = (n : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hkMin : ((((n - 1 : ℕ) : ℤ) - (1 : ℕ) - ((n : ℤ) - 2 * r)) / 2).toNat = r - 1 := by
    have : (((n - 1 : ℕ) : ℤ) - (1 : ℕ) - ((n : ℤ) - 2 * r)) / 2 = ((r - 1 : ℕ) : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  rw [ha1, hb1, ha2, hb2, ha, hb, hc0, hc1, hc2, hcsum, hkMin,
    show min (r - 1) r = r - 1 by omega, Finset.Icc_self, Finset.sum_singleton]
  have hnum1 : (((1 : ℕ) + ((n - 1 : ℕ) : ℤ) - ((n : ℤ) - 2 * r)) / 2 - ((r - 1 : ℕ) : ℤ)).toNat =
      1 := by
    have : ((1 : ℕ) + ((n - 1 : ℕ) : ℤ) - ((n : ℤ) - 2 * r)) / 2 - ((r - 1 : ℕ) : ℤ) = 1 := by
      omega
    rw [this]; rfl
  have hden3 : (((1 : ℕ) - ((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 2 * r)) / 2 + ((r - 1 : ℕ) : ℤ)).toNat =
      0 := by
    have : ((1 : ℕ) - ((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 2 * r)) / 2 + ((r - 1 : ℕ) : ℤ) = 0 := by
      omega
    rw [this]; rfl
  have hb1_k : (n - r) + (r - 1) = n - 1 := by omega
  have ha1_k : r - (r - 1) = 1 := by omega
  rw [hnum1, hden3, hb1_k, ha1_k, Nat.sub_self, qFactorial_zero, qFactorial_one hd]
  have hrad : qNumber s (((n - 1 : ℕ) : ℤ) + 1) * 1 * qFactorial s r * 1 *
        qFactorial s (n - r) * qFactorial s (r - 1) /
        (qFactorial s (n + 1) * qFactorial s (n - 1) * 1 *
          qFactorial s (n - r) * 1) =
      (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) *
        ((qFactorial s (r - 1) / qFactorial s (n - 1)) ^ 2) := by
    have hnum_n : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
    have hfac_n : qFactorial s n = qFactorial s (n - 1) * qNumber s (n : ℤ) := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      rw [h1, qFactorial_succ]
      push_cast
      rw [h2]
    have hfac_n1 : qFactorial s (n + 1) =
        qFactorial s n * qNumber s ((n + 1 : ℕ) : ℤ) := by
      rw [qFactorial_succ]; push_cast; ring
    have hfac_r : qFactorial s r = qFactorial s (r - 1) * qNumber s (r : ℤ) := by
      have h1 : r = (r - 1) + 1 := by omega
      have h2 : ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) := by omega
      rw [h1, qFactorial_succ]
      push_cast
      rw [h2]
    rw [hnum_n, hfac_n1, hfac_n, hfac_r]
    have hne1 := hs.qFactorial_ne_zero (n := n - 1) (by omega)
    have hne2 := hs.qFactorial_ne_zero (n := n - r) (by omega)
    have hne3 : qNumber s (n : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) (by omega)
    have hne4 : qNumber s ((n + 1 : ℕ) : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) le_rfl
    field_simp [hne1, hne2, hne3, hne4]
  have hsum_simp : (-1 : ℂ) ^ (r - 1) *
        s ^ (((r - 1 : ℕ) : ℤ) * (((n - 1 : ℕ) : ℤ) + ((n : ℤ) + 1 - 2 * r) + 2) / 2) *
        1 * qFactorial s (n - 1) / (qFactorial s (r - 1) * 1 * 1 * 1) =
      (-1 : ℂ) ^ (r - 1) * s ^ (((r - 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - r)) *
        (qFactorial s (n - 1) / qFactorial s (r - 1)) := by
    have hexp : ((r - 1 : ℕ) : ℤ) * (((n - 1 : ℕ) : ℤ) + ((n : ℤ) + 1 - 2 * r) + 2) / 2 =
        ((r - 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - r) := by
      have hsub_n : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hsub_n]
      have : ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - 1 + ((n : ℤ) + 1 - 2 * r) + 2) =
          2 * (((r - 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - r)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    rw [hexp]
    have hne_r1 := hs.qFactorial_ne_zero (n := r - 1) (by omega)
    field_simp [hne_r1]
  rw [hsum_simp, ← hs.sq_cpow_div_two]
  have hne_r1 : (qFactorial s (r - 1)).re ≠ 0 :=
    (hs.qFactorial_re_pos (n := r - 1) (by omega)).ne'
  have hne_n1 : (qFactorial s (n - 1)).re ≠ 0 :=
    (hs.qFactorial_re_pos (n := n - 1) (by omega)).ne'
  have hn1 : 1 ≤ n := le_trans hr1 hr
  have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ (r - 1) = -1 := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => lhs; rw [hr_eq, pow_succ]
    calc (-1 : ℂ) ^ (r - 1) * (-1) * (-1 : ℂ) ^ (r - 1)
        = ((-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ (r - 1)) * (-1) := by ring
      _ = 1 * (-1) := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      _ = -1 := by ring
  have hcast_n1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn1]; push_cast; rfl
  have hcast_r1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by rw [Nat.cast_sub hr1]; push_cast; rfl
  have hcast_n1r : ((n + 1 - r : ℕ) : ℂ) = (n : ℂ) + 1 - (r : ℂ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  dsimp only [q]
  set P := (s ^ 2) ^
    ((((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + 2) - (n : ℂ) * ((n : ℂ) + 2) -
      ((n - 1 : ℕ) : ℂ) * (((n - 1 : ℕ) : ℂ) + 2)) / 16 +
      ((((n : ℤ) + 1 - 2 * r : ℤ) : ℂ) + 2) * (((n : ℤ) - 2 * r : ℤ) : ℂ) / 8)
  have hpow :
      P * (s ^ 2) ^ (((((r - 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - r) : ℤ) : ℂ) / 2) =
      (s ^ 2) ^ (-((n + 1 - r : ℕ) : ℂ) / 4) := by
    dsimp only [P]
    rw [← Complex.cpow_add _ _ hq]
    push_cast
    rw [hcast_n1, hcast_r1, hcast_n1r]
    congr 1
    ring
  have hsqrt_factor :
      Complex.sqrt
          (qNumber s (((n - 1 : ℕ) : ℤ) + 1) * 1 * qFactorial s r * 1 *
            qFactorial s (n - r) * qFactorial s (r - 1) /
            (qFactorial s (n + 1) * qFactorial s (n - 1) * 1 *
              qFactorial s (n - r) * 1)) *
        (qFactorial s (n - 1) / qFactorial s (r - 1)) =
      Complex.sqrt (qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
    set a_r : ℝ := (qNumber s (r : ℤ)).re / (qNumber s ((n + 1 : ℕ) : ℤ)).re
    set w_r : ℝ := (qFactorial s (r - 1)).re / (qFactorial s (n - 1)).re
    have ha_pos : 0 < a_r := div_pos (hs.qNumber_re_pos (by omega) (by omega))
      (hs.qNumber_re_pos (by omega) (by omega))
    have hw_pos : 0 < w_r := div_pos (hs.qFactorial_re_pos (by omega))
      (hs.qFactorial_re_pos (by omega))
    have ha_eq : qNumber s (r : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ) = (a_r : ℂ) := by
      dsimp only [a_r]
      rw [Complex.ofReal_div]
      congr 1
      · exact hs.qNumber_eq_re (by omega)
      · exact hs.qNumber_eq_re (by omega)
    have hw_eq : qFactorial s (r - 1) / qFactorial s (n - 1) = (w_r : ℂ) := by
      dsimp only [w_r]
      rw [Complex.ofReal_div]
      congr 1
      · exact hs.qFactorial_eq_re (by omega)
      · exact hs.qFactorial_eq_re (by omega)
    have hwinv_eq : qFactorial s (n - 1) / qFactorial s (r - 1) = ((w_r⁻¹ : ℝ) : ℂ) := by
      dsimp only [w_r]
      rw [inv_div, Complex.ofReal_div]
      congr 1
      · exact hs.qFactorial_eq_re (by omega)
      · exact hs.qFactorial_eq_re (by omega)
    rw [hrad, ha_eq, hw_eq, hwinv_eq, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      complex_sqrt_mul_sq_mul_inv ha_pos hw_pos]
  set S := Complex.sqrt
    (qNumber s (((n - 1 : ℕ) : ℤ) + 1) * 1 * qFactorial s r * 1 *
      qFactorial s (n - r) * qFactorial s (r - 1) /
      (qFactorial s (n + 1) * qFactorial s (n - 1) * 1 *
        qFactorial s (n - r) * 1))
  have hrearr :
      ((-1 : ℂ) ^ r * P * S) *
        ((-1 : ℂ) ^ (r - 1) *
          (s ^ 2) ^ (((((r - 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - r) : ℤ) : ℂ) / 2) *
          (qFactorial s (n - 1) / qFactorial s (r - 1))) =
      ((-1 : ℂ) ^ r * (-1 : ℂ) ^ (r - 1)) *
        (P * (s ^ 2) ^ (((((r - 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - r) : ℤ) : ℂ) / 2)) *
        (S * (qFactorial s (n - 1) / qFactorial s (r - 1))) := by ring
  rw [hrearr, hsign, hpow, hsqrt_factor]
  ring

/-- Closed-form $U_q(\mathfrak{sl}_2)$ q-CG symbol for $j_1 = n/2, j_2 = 1/2, j = (n-1)/2$,
$m_2 = -1/2$ ($m_1 = n/2 - r$, $0 \le r < n$):
$$\begin{bmatrix} n/2 & 1/2 & (n-1)/2 \\ n/2 - r & -1/2 & (n-1)/2 - r \end{bmatrix} =
  q^{(r + 1)/4}\sqrt{\frac{[n - r]}{[n + 1]}}.$$ -/
theorem uqSl2QCG_spin_half_minus_down {s : ℂ} (n r : ℕ) (hs : PosQParam s (n + 1)) (hr : r < n) :
    let q : ℂ := s ^ 2
    uqSl2QCG q s n 1 (n - 1) ((n : ℤ) - 2 * r) (-1) ((n : ℤ) - 1 - 2 * r) =
      q ^ (((r + 1 : ℕ) : ℂ) / 4) *
        Complex.sqrt (qNumber s ((n - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
  intro q
  have hq : q ≠ 0 := pow_ne_zero 2 hs.ne_zero
  have hs_ne : s ≠ 0 := hs.ne_zero
  have hd : s - s⁻¹ ≠ 0 := hs.sub_inv_ne_zero
  rw [uqSl2QCG_spin_half_unfold q s n (n - 1) ((n : ℤ) - 2 * r) (-1) ((n : ℤ) - 1 - 2 * r)
    (by omega) (by cases abs_cases ((n : ℤ) - 1) <;> omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    r 1 r (by omega) (by omega) (by omega),
    uqSl2QCGPrefactor_def, uqSl2QCGSum_def]
  dsimp only
  have ha1 := spin_half_a1 n r
  have hb1 := spin_half_b1 n r (by omega)
  have ha2 : (((1 : ℕ) - (-1 : ℤ)) / 2).toNat = 1 := rfl
  have hb2 : (((1 : ℕ) + (-1 : ℤ)) / 2).toNat = 0 := rfl
  have ha : ((((n - 1 : ℕ) : ℤ) - ((n : ℤ) - 1 - 2 * r)) / 2).toNat = r := by
    have : (((n - 1 : ℕ) : ℤ) - ((n : ℤ) - 1 - 2 * r)) / 2 = (r : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hb : ((((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 1 - 2 * r)) / 2).toNat = n - 1 - r := by
    have : (((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 1 - 2 * r)) / 2 = ((n - 1 - r : ℕ) : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hc0 : (((n : ℤ) + (1 : ℕ) - ((n - 1 : ℕ) : ℤ)) / 2).toNat = 1 := by
    have : ((n : ℤ) + (1 : ℕ) - ((n - 1 : ℕ) : ℤ)) / 2 = 1 := by omega
    rw [this]; rfl
  have hc1 : ((((n - 1 : ℕ) : ℤ) + (n : ℤ) - (1 : ℕ)) / 2).toNat = n - 1 := by
    have : (((n - 1 : ℕ) : ℤ) + (n : ℤ) - (1 : ℕ)) / 2 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hc2 : ((((n - 1 : ℕ) : ℤ) + (1 : ℕ) - (n : ℤ)) / 2).toNat = 0 := by
    have : (((n - 1 : ℕ) : ℤ) + (1 : ℕ) - (n : ℤ)) / 2 = 0 := by omega
    rw [this]; rfl
  have hcsum : ((((n - 1 : ℕ) : ℤ) + (n : ℤ) + (1 : ℕ)) / 2).toNat + 1 = n + 1 := by
    have : (((n - 1 : ℕ) : ℤ) + (n : ℤ) + (1 : ℕ)) / 2 = (n : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hkMin : ((((n - 1 : ℕ) : ℤ) - (1 : ℕ) - ((n : ℤ) - 2 * r)) / 2).toNat = r - 1 := by
    have : (((n - 1 : ℕ) : ℤ) - (1 : ℕ) - ((n : ℤ) - 2 * r)) / 2 = (r : ℤ) - 1 := by omega
    rw [this]
    cases r <;> simp [Int.toNat_natCast]
  rw [ha1, hb1, ha2, hb2, ha, hb, hc0, hc1, hc2, hcsum, hkMin, Nat.min_self,
    qFactorial_zero, qFactorial_one hd]
  have hrad : qNumber s (((n - 1 : ℕ) : ℤ) + 1) * 1 * qFactorial s r * 1 *
        qFactorial s (n - 1 - r) * qFactorial s r /
        (qFactorial s (n + 1) * qFactorial s (n - 1) * 1 *
          qFactorial s (n - r) * 1) =
      (qNumber s ((n - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) *
        ((qFactorial s r / (qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ))) ^ 2) := by
    have hnum_n : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
    have hfac_n : qFactorial s n = qFactorial s (n - 1) * qNumber s (n : ℤ) := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      rw [h1, qFactorial_succ]
      push_cast
      rw [h2]
    have hfac_n1 : qFactorial s (n + 1) =
        qFactorial s n * qNumber s ((n + 1 : ℕ) : ℤ) := by
      rw [qFactorial_succ]; push_cast; ring
    have hfac_nr : qFactorial s (n - r) =
        qFactorial s (n - 1 - r) * qNumber s ((n - r : ℕ) : ℤ) := by
      have h1 : n - r = (n - 1 - r) + 1 := by omega
      have h2 : ((n - 1 - r : ℕ) : ℤ) + 1 = ((n - r : ℕ) : ℤ) := by omega
      rw [h1, qFactorial_succ]
      push_cast
      rw [h2]
    rw [hnum_n, hfac_n1, hfac_n, hfac_nr]
    have hne1 := hs.qFactorial_ne_zero (n := n - 1) (by omega)
    have hne2 := hs.qFactorial_ne_zero (n := n - 1 - r) (by omega)
    have hne3 : qNumber s (n : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) (by omega)
    have hne4 : qNumber s ((n + 1 : ℕ) : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) le_rfl
    have hne5 : qNumber s ((n - r : ℕ) : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) (by omega)
    field_simp [hne1, hne2, hne3, hne4, hne5]
  have hsum_val :
      (∑ k ∈ Finset.Icc (r - 1) r,
        (-1 : ℂ) ^ k *
          s ^ ((k : ℤ) * (((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 1 - 2 * r) + 2) / 2) *
          qFactorial s
            ((((1 : ℕ) + ((n - 1 : ℕ) : ℤ) - ((n : ℤ) - 2 * r)) / 2 - k).toNat) *
          qFactorial s ((n - r) + k) /
          (qFactorial s k * qFactorial s (r - k) *
            qFactorial s
              ((((1 : ℕ) - ((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 2 * r)) / 2 + k).toNat) *
            qFactorial s (r - k))) =
      (-1 : ℂ) ^ r * s ^ ((r : ℤ) * ((n + 1 - r : ℕ) : ℤ)) *
        (qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ) / qFactorial s r) := by
    have hexp_k (k : ℕ) : (k : ℤ) * (((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 1 - 2 * r) + 2) / 2 =
        (k : ℤ) * ((n - r : ℕ) : ℤ) := by
      have hsub_n : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hsub_nr : ((n - r : ℕ) : ℤ) = (n : ℤ) - r := by omega
      rw [hsub_n, hsub_nr]
      have : (k : ℤ) * ((n : ℤ) - 1 + ((n : ℤ) - 1 - 2 * r) + 2) =
          2 * ((k : ℤ) * ((n : ℤ) - r)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    have hn1_sub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hnum_k (k : ℕ) (hk_hi : k ≤ r) :
        (((1 : ℕ) + ((n - 1 : ℕ) : ℤ) - ((n : ℤ) - 2 * r)) / 2 - (k : ℕ)).toNat = r - k := by
      have : ((1 : ℕ) + ((n - 1 : ℕ) : ℤ) - ((n : ℤ) - 2 * r)) / 2 - (k : ℕ) =
          ((r - k : ℕ) : ℤ) := by omega
      rw [this, Int.toNat_natCast]
    cases r with
    | zero =>
      have hden0 :
          (((1 : ℕ) - ((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 2 * (0 : ℕ))) / 2 + (0 : ℕ)).toNat = 1 := by
        have : ((1 : ℕ) - ((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 2 * (0 : ℕ))) / 2 + (0 : ℕ) = 1 := by
          omega
        rw [this]; rfl
      rw [Nat.zero_sub, Finset.Icc_self, Finset.sum_singleton, hexp_k 0,
        hnum_k 0 le_rfl, hden0]
      simp only [Nat.sub_zero, Nat.add_zero, pow_zero, Nat.cast_zero, zero_mul, zpow_zero,
        qFactorial_zero, qFactorial_one hd, one_mul, mul_one, div_one]
      have hfac_n :
          qFactorial s n = qFactorial s (n - 1) * qNumber s (n : ℤ) := by
        have h1 : n = (n - 1) + 1 := by omega
        have h2 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
        rw [h1, qFactorial_succ]
        push_cast
        rw [h2]
      rw [hfac_n]
    | succ r' =>
      have hden_k (k : ℕ) (hk_lo : r' ≤ k) :
          (((1 : ℕ) - ((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 2 * (r' + 1 : ℕ))) / 2 + (k : ℕ)).toNat =
            k - r' := by
        have : ((1 : ℕ) - ((n - 1 : ℕ) : ℤ) + ((n : ℤ) - 2 * (r' + 1 : ℕ))) / 2 + (k : ℕ) =
            ((k - r' : ℕ) : ℤ) := by omega
        rw [this, Int.toNat_natCast]
      have hIcc : Finset.Icc r' (r' + 1) = {r', r' + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
        hexp_k r', hnum_k r' (Nat.le_succ r'), hden_k r' le_rfl,
        hexp_k (r' + 1), hnum_k (r' + 1) le_rfl, hden_k (r' + 1) (Nat.le_succ r')]
      have h1 : (r' + 1) - r' = 1 := by omega
      have h2 : r' - r' = 0 := Nat.sub_self r'
      have h0 : (r' + 1) - (r' + 1) = 0 := Nat.sub_self _
      have h3 : (n - (r' + 1)) + r' = n - 1 := by omega
      have h4 : (n - (r' + 1)) + (r' + 1) = n := by omega
      rw [h1, h2, h0, h3, h4, qFactorial_zero, qFactorial_one hd]
      have hfac_n :
          qFactorial s n = qFactorial s (n - 1) * qNumber s (n : ℤ) := by
        have ha' : n = (n - 1) + 1 := by omega
        have hb' : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
        rw [ha', qFactorial_succ]
        push_cast
        rw [hb']
      have hfac_r : qFactorial s (r' + 1) =
          qFactorial s r' * qNumber s ((r' + 1 : ℕ) : ℤ) := by
        rw [qFactorial_succ]; push_cast; ring
      have hadd := qNumber_add_decomp hs_ne n (r' + 1) (by omega)
      have hne_r' := hs.qFactorial_ne_zero (n := r') (by omega)
      have hne_r'1 : qNumber s ((r' + 1 : ℕ) : ℤ) ≠ 0 := hs.qNumber_ne_zero (by omega) (by omega)
      have hpow_s : s ^ ((r' : ℤ) * ((n - (r' + 1) : ℕ) : ℤ)) =
          s ^ (((r' + 1 : ℕ) : ℤ) * ((n - (r' + 1) : ℕ) : ℤ)) *
            s ^ (-((n - (r' + 1) : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hs_ne]
        congr 1
        push_cast
        ring
      have hpow_s2 : s ^ (((r' + 1 : ℕ) : ℤ) * ((n + 1 - (r' + 1) : ℕ) : ℤ)) =
          s ^ (((r' + 1 : ℕ) : ℤ) * ((n - (r' + 1) : ℕ) : ℤ)) * s ^ ((r' + 1 : ℕ) : ℤ) := by
        rw [← zpow_add₀ hs_ne]
        congr 1
        have hsub1 : ((n + 1 - (r' + 1) : ℕ) : ℤ) = ((n - (r' + 1) : ℕ) : ℤ) + 1 := by omega
        rw [hsub1]
        ring
      rw [hfac_n, hfac_r, hpow_s, hpow_s2, pow_succ (-1 : ℂ) r']
      field_simp [hne_r', hne_r'1]
      linear_combination qFactorial s (n - 1) * hadd
  rw [hsum_val, ← hs.sq_cpow_div_two]
  have hne_r : (qFactorial s r).re ≠ 0 := (hs.qFactorial_re_pos (n := r) (by omega)).ne'
  have hne_n1 : (qFactorial s (n - 1)).re ≠ 0 :=
    (hs.qFactorial_re_pos (n := n - 1) (by omega)).ne'
  have hne_nr : (qNumber s ((n - r : ℕ) : ℤ)).re ≠ 0 :=
    (hs.qNumber_re_pos (by omega) (by omega)).ne'
  have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hr
  have hcast_n1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn1]; push_cast; rfl
  have hcast_n1r : ((n + 1 - r : ℕ) : ℂ) = (n : ℂ) + 1 - (r : ℂ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  dsimp only [q]
  set P := (s ^ 2) ^
    ((((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + 2) - (n : ℂ) * ((n : ℂ) + 2) -
      ((n - 1 : ℕ) : ℂ) * (((n - 1 : ℕ) : ℂ) + 2)) / 16 +
      ((((n : ℤ) - 1 - 2 * r : ℤ) : ℂ) + 2) * (((n : ℤ) - 2 * r : ℤ) : ℂ) / 8)
  have hpow :
      P * (s ^ 2) ^ ((((r : ℤ) * ((n + 1 - r : ℕ) : ℤ) : ℤ) : ℂ) / 2) =
      (s ^ 2) ^ (((r + 1 : ℕ) : ℂ) / 4) := by
    dsimp only [P]
    rw [← Complex.cpow_add _ _ hq]
    push_cast
    rw [hcast_n1, hcast_n1r]
    congr 1
    ring
  have hsqrt_factor :
      Complex.sqrt
          (qNumber s (((n - 1 : ℕ) : ℤ) + 1) * 1 * qFactorial s r * 1 *
            qFactorial s (n - 1 - r) * qFactorial s r /
            (qFactorial s (n + 1) * qFactorial s (n - 1) * 1 *
              qFactorial s (n - r) * 1)) *
        (qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ) / qFactorial s r) =
      Complex.sqrt (qNumber s ((n - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ)) := by
    set a_r : ℝ := (qNumber s ((n - r : ℕ) : ℤ)).re / (qNumber s ((n + 1 : ℕ) : ℤ)).re
    set w_r : ℝ := (qFactorial s r).re /
      ((qFactorial s (n - 1)).re * (qNumber s ((n - r : ℕ) : ℤ)).re)
    have ha_pos : 0 < a_r := div_pos (hs.qNumber_re_pos (by omega) (by omega))
      (hs.qNumber_re_pos (by omega) (by omega))
    have hw_pos : 0 < w_r := div_pos (hs.qFactorial_re_pos (by omega))
      (mul_pos (hs.qFactorial_re_pos (by omega)) (hs.qNumber_re_pos (by omega) (by omega)))
    have ha_eq : qNumber s ((n - r : ℕ) : ℤ) / qNumber s ((n + 1 : ℕ) : ℤ) = (a_r : ℂ) := by
      dsimp only [a_r]
      rw [Complex.ofReal_div]
      congr 1
      · exact hs.qNumber_eq_re (by omega)
      · exact hs.qNumber_eq_re (by omega)
    have hw_eq : qFactorial s r / (qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ)) =
        (w_r : ℂ) := by
      dsimp only [w_r]
      rw [Complex.ofReal_div, Complex.ofReal_mul]
      congr 1
      · exact hs.qFactorial_eq_re (by omega)
      · congr 1
        · exact hs.qFactorial_eq_re (by omega)
        · exact hs.qNumber_eq_re (by omega)
    have hwinv_eq : qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ) / qFactorial s r =
        ((w_r⁻¹ : ℝ) : ℂ) := by
      rw [show qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ) / qFactorial s r =
        (qFactorial s r / (qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ)))⁻¹ by
          rw [inv_div],
        hw_eq, Complex.ofReal_inv]
    rw [hrad, ha_eq, hw_eq, hwinv_eq, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      complex_sqrt_mul_sq_mul_inv ha_pos hw_pos]
  set S := Complex.sqrt
    (qNumber s (((n - 1 : ℕ) : ℤ) + 1) * 1 * qFactorial s r * 1 *
      qFactorial s (n - 1 - r) * qFactorial s r /
      (qFactorial s (n + 1) * qFactorial s (n - 1) * 1 *
        qFactorial s (n - r) * 1))
  have hrearr :
      ((-1 : ℂ) ^ r * P * S) *
        ((-1 : ℂ) ^ r * (s ^ 2) ^ ((((r : ℤ) * ((n + 1 - r : ℕ) : ℤ) : ℤ) : ℂ) / 2) *
          (qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ) / qFactorial s r)) =
      ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) *
        (P * (s ^ 2) ^ ((((r : ℤ) * ((n + 1 - r : ℕ) : ℤ) : ℤ) : ℂ) / 2)) *
        (S * (qFactorial s (n - 1) * qNumber s ((n - r : ℕ) : ℤ) / qFactorial s r)) := by ring
  rw [hrearr, hsign, hpow, hsqrt_factor]
  ring

end Papers.arxiv_2304_01738
