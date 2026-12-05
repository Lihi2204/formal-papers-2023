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
# Highest-Weight Row Normalization of $U_q(\mathfrak{sl}_2)$ Quantum $3j$-Symbols

This module proves the $q$-Chu--Vandermonde summation identity and derives the unit row
normalization $\sum_{m_1 + m_2 = j} \left[\begin{smallmatrix} j_1 & j_2 & j \\ m_1 & m_2 & j
\end{smallmatrix}\right]^2 = 1$ for highest-weight $U_q(\mathfrak{sl}_2)$ quantum
Clebsch--Gordan (q-CG) symbols at arbitrary constituent spins $(j_1, j_2)$ and parameter
`PosQParam s (2j_1 + 2j_2 + 1)` ($q = s^2$), covering both real $q = e^\hbar$ ($s > 0, s \neq 1$)
and $k$-th roots of unity $s = e^{i\pi/k}$ ($k > 2j_1 + 2j_2 + 1$, `main.tex:157`).

## Main declarations

- `Papers.arxiv_2304_01738.uqSl2QCG_highest_weight_norm`: unit normalization of highest-weight
  $U_q(\mathfrak{sl}_2)$ q-CG rows ($m = j = j_1 + j_2 - r$, $0 \le r \le \min(2j_1, 2j_2)$).

## Source correspondence

- `main.tex` (`\label{sec2}`, Eq. (12),
  lines 192--212):
  - Highest-weight case of Eq. (12)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Helper identities for $q$-numbers under `PosQParam` -/

private lemma complex_sqrt_sq_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) * Complex.sqrt (x : ℂ) = (x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx)]
  exact_mod_cast Real.mul_self_sqrt hx

private lemma qNumber_add_left_shift {s : ℂ} (hs0 : s ≠ 0) (A B : ℕ) :
    s ^ (-(B : ℤ)) * qNumber s (A : ℤ) + s ^ (A : ℤ) * qNumber s (B : ℤ) =
      qNumber s ((A + B : ℕ) : ℤ) := by
  rw [qNumber_def, qNumber_def, qNumber_def]
  have h1 : s ^ (-(B : ℤ)) * s ^ (A : ℤ) = s ^ (A : ℤ) * s ^ (-(B : ℤ)) := mul_comm _ _
  have h2 : s ^ (-(B : ℤ)) * s ^ (-(A : ℤ)) = s ^ (-((A + B : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hs0]; congr 1; push_cast; ring
  have h3 : s ^ (A : ℤ) * s ^ (B : ℤ) = s ^ ((A + B : ℕ) : ℤ) := by
    rw [← zpow_add₀ hs0]; congr 1
  rw [mul_div_assoc', mul_div_assoc', ← add_div, mul_sub, mul_sub, h1, h2, h3]
  ring

private lemma qNumber_add_right_shift {s : ℂ} (hs0 : s ≠ 0) (A B : ℕ) :
    s ^ (B : ℤ) * qNumber s (A : ℤ) + s ^ (-(A : ℤ)) * qNumber s (B : ℤ) =
      qNumber s ((A + B : ℕ) : ℤ) := by
  have h := qNumber_add_left_shift hs0 B A
  rw [Nat.add_comm, add_comm] at h
  exact h

/-! ### $q$-Chu--Vandermonde identity and highest-weight row normalization -/

private lemma qChuVandermonde_sum {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) (hmnN : m + n - r + 1 ≤ N) :
    (∑ k ∈ Finset.Icc 0 r,
      s ^ (-((k : ℤ) * ((m : ℤ) + n - 2 * r + 2))) *
        (qFactorial s (m - k) / qFactorial s k) *
        (qFactorial s (n - (r - k)) / qFactorial s (r - k))) =
      s ^ (-((r : ℤ) * ((n : ℤ) + 1 - r))) *
        (qFactorial s (m + n - r + 1) * qFactorial s (m - r) * qFactorial s (n - r) /
          (qFactorial s (m + n - 2 * r + 1) * qFactorial s r)) := by
  have hs0 : s ≠ 0 := hs.ne_zero
  induction r generalizing m n with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, zero_mul, neg_zero, zpow_zero,
      one_mul, Nat.mul_zero, Nat.sub_zero, qFactorial_zero, div_one, mul_one]
    have hne := hs.qFactorial_ne_zero (by omega : m + n + 1 ≤ N)
    field_simp [hne]
  | succ r ih =>
    have hr1N : r + 1 ≤ N := by omega
    have hqr1 : qNumber s ((r + 1 : ℕ) : ℤ) ≠ 0 :=
      hs.qNumber_ne_zero (Nat.succ_pos r) hr1N
    apply mul_left_cancel₀ hqr1
    rw [Finset.mul_sum]
    have hsplit (k : ℕ) (hk : k ≤ r + 1) :
        qNumber s ((r + 1 : ℕ) : ℤ) *
          (s ^ (-((k : ℤ) * ((m : ℤ) + n - 2 * (r + 1 : ℕ) + 2))) *
            (qFactorial s (m - k) / qFactorial s k) *
            (qFactorial s (n - (r + 1 - k)) / qFactorial s (r + 1 - k))) =
        (if k ≤ r then
          s ^ (-((k : ℤ) * ((m : ℤ) + (n - 1 : ℕ) - 2 * r + 2))) *
            (qFactorial s (m - k) / qFactorial s k) *
            (qFactorial s ((n - 1) - (r - k)) / qFactorial s (r - k))
        else 0) +
        (if 1 ≤ k then
          s ^ (-((m : ℤ) + n - 3 * r)) *
            (s ^ (-(((k - 1 : ℕ) : ℤ) * (((m - 1 : ℕ) : ℤ) + n - 2 * r + 2))) *
              (qFactorial s ((m - 1) - (k - 1)) / qFactorial s (k - 1)) *
              (qFactorial s (n - (r - (k - 1))) / qFactorial s (r - (k - 1))))
        else 0) := by
      have hdecomp : qNumber s ((r + 1 : ℕ) : ℤ) =
          s ^ (-(k : ℤ)) * qNumber s ((r + 1 - k : ℕ) : ℤ) +
            s ^ ((r + 1 - k : ℕ) : ℤ) * qNumber s (k : ℤ) := by
        have h := qNumber_add_left_shift hs0 (r + 1 - k) k
        rw [Nat.sub_add_cancel hk] at h
        exact h.symm
      rw [hdecomp, add_mul]
      congr 1
      · rcases eq_or_ne k (r + 1) with rfl | hkne
        · simp [qNumber_zero]
        · have hkr : k ≤ r := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hkr h]
          have hfac1 : qFactorial s (r + 1 - k) =
              qFactorial s (r - k) * qNumber s ((r + 1 - k : ℕ) : ℤ) := by
            rw [show r + 1 - k = (r - k) + 1 by omega, qFactorial_succ]; push_cast; ring
          have hsub_n : n - (r + 1 - k) = (n - 1) - (r - k) := by omega
          have hpow : s ^ (-(k : ℤ)) *
              s ^ (-((k : ℤ) * ((m : ℤ) + n - 2 * (r + 1 : ℕ) + 2))) =
              s ^ (-((k : ℤ) * ((m : ℤ) + (n - 1 : ℕ) - 2 * r + 2))) := by
            rw [← zpow_add₀ hs0]
            congr 1
            have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            rw [hn1]; push_cast; ring
          have hne_rk := hs.qFactorial_ne_zero (by omega : r - k ≤ N)
          have hne_nrk : qNumber s ((r + 1 - k : ℕ) : ℤ) ≠ 0 :=
            hs.qNumber_ne_zero (by omega) (by omega)
          rw [hfac1, hsub_n]
          calc s ^ (-(k : ℤ)) * qNumber s ((r + 1 - k : ℕ) : ℤ) *
                (s ^ (-((k : ℤ) * ((m : ℤ) + n - 2 * (r + 1 : ℕ) + 2))) *
                  (qFactorial s (m - k) / qFactorial s k) *
                  (qFactorial s ((n - 1) - (r - k)) /
                    (qFactorial s (r - k) * qNumber s ((r + 1 - k : ℕ) : ℤ))))
              = (s ^ (-(k : ℤ)) * s ^ (-((k : ℤ) * ((m : ℤ) + n - 2 * (r + 1 : ℕ) + 2)))) *
                  (qFactorial s (m - k) / qFactorial s k) *
                  (qFactorial s ((n - 1) - (r - k)) / qFactorial s (r - k)) *
                  (qNumber s ((r + 1 - k : ℕ) : ℤ) / qNumber s ((r + 1 - k : ℕ) : ℤ)) := by ring
            _ = _ := by rw [hpow, div_self hne_nrk, mul_one]
      · cases k with
        | zero => simp [qNumber_zero]
        | succ j =>
          simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
          have hfac2 : qFactorial s (j + 1) =
              qFactorial s j * qNumber s ((j + 1 : ℕ) : ℤ) := by
            rw [qFactorial_succ]; push_cast; ring
          have hsub_m : m - (j + 1) = (m - 1) - j := by omega
          have hsub_r : r + 1 - (j + 1) = r - j := by omega
          have hpow : s ^ ((r - j : ℕ) : ℤ) *
              s ^ (-(((j + 1 : ℕ) : ℤ) * ((m : ℤ) + n - 2 * (r + 1 : ℕ) + 2))) =
              s ^ (-((m : ℤ) + n - 3 * r)) *
                s ^ (-((j : ℤ) * (((m - 1 : ℕ) : ℤ) + n - 2 * r + 2))) := by
            rw [← zpow_add₀ hs0, ← zpow_add₀ hs0]
            congr 1
            have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
            have hrj : ((r - j : ℕ) : ℤ) = (r : ℤ) - j := by omega
            rw [hm1, hrj]; push_cast; ring
          have hne_nj1 : qNumber s ((j + 1 : ℕ) : ℤ) ≠ 0 :=
            hs.qNumber_ne_zero (Nat.succ_pos j) (by omega)
          rw [hfac2, hsub_m, hsub_r]
          calc s ^ ((r - j : ℕ) : ℤ) * qNumber s ((j + 1 : ℕ) : ℤ) *
                (s ^ (-(((j + 1 : ℕ) : ℤ) * ((m : ℤ) + n - 2 * (r + 1 : ℕ) + 2))) *
                  (qFactorial s ((m - 1) - j) /
                    (qFactorial s j * qNumber s ((j + 1 : ℕ) : ℤ))) *
                  (qFactorial s (n - (r - j)) / qFactorial s (r - j)))
              = (s ^ ((r - j : ℕ) : ℤ) *
                  s ^ (-(((j + 1 : ℕ) : ℤ) * ((m : ℤ) + n - 2 * (r + 1 : ℕ) + 2)))) *
                  (qFactorial s ((m - 1) - j) / qFactorial s j) *
                  (qFactorial s (n - (r - j)) / qFactorial s (r - j)) *
                  (qNumber s ((j + 1 : ℕ) : ℤ) / qNumber s ((j + 1 : ℕ) : ℤ)) := by ring
            _ = _ := by rw [hpow, div_self hne_nj1, mul_one]; ring
    have hsum_eq :
        (∑ k ∈ Finset.Icc 0 (r + 1),
          qNumber s ((r + 1 : ℕ) : ℤ) *
            (s ^ (-((k : ℤ) * ((m : ℤ) + n - 2 * (r + 1 : ℕ) + 2))) *
              (qFactorial s (m - k) / qFactorial s k) *
              (qFactorial s (n - (r + 1 - k)) / qFactorial s (r + 1 - k)))) =
        (∑ k ∈ Finset.Icc 0 r,
          s ^ (-((k : ℤ) * ((m : ℤ) + (n - 1 : ℕ) - 2 * r + 2))) *
            (qFactorial s (m - k) / qFactorial s k) *
            (qFactorial s ((n - 1) - (r - k)) / qFactorial s (r - k))) +
        s ^ (-((m : ℤ) + n - 3 * r)) *
          (∑ j ∈ Finset.Icc 0 r,
            s ^ (-((j : ℤ) * (((m - 1 : ℕ) : ℤ) + n - 2 * r + 2))) *
              (qFactorial s ((m - 1) - j) / qFactorial s j) *
              (qFactorial s (n - (r - j)) / qFactorial s (r - j))) := by
      rw [Finset.sum_congr rfl fun k hk ↦ hsplit k (Finset.mem_Icc.mp hk).2,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ite_eq_right_iff.mpr (by omega), add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_Icc.mp hk).2 hnot
      · have hIcc1 : Finset.Icc 0 (r + 1) = insert 0 (Finset.Icc 1 (r + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp), ite_eq_right_iff.mpr (by omega), zero_add,
          Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_Icc] at hk1 hk2; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk.1 hnot]
    rw [hsum_eq, ih m (n - 1) (by omega) (by omega) (by omega),
      ih (m - 1) n (by omega) (by omega) (by omega)]
    have hidx1 : m + (n - 1) - r + 1 = m + n - r := by omega
    have hidx2 : m + (n - 1) - 2 * r + 1 = m + n - 2 * r := by omega
    have hidx3 : (m - 1) + n - r + 1 = m + n - r := by omega
    have hidx4 : (m - 1) + n - 2 * r + 1 = m + n - 2 * r := by omega
    have hidx5 : m + n - (r + 1) + 1 = m + n - r := by omega
    have hidx6 : m + n - 2 * (r + 1) + 1 = m + n - 2 * r - 1 := by omega
    rw [hidx1, hidx2, hidx3, hidx4, hidx5, hidx6]
    have hfac_mr : qFactorial s (m - r) =
        qFactorial s (m - (r + 1)) * qNumber s ((m - r : ℕ) : ℤ) := by
      rw [show m - r = (m - (r + 1)) + 1 by omega, qFactorial_succ]; push_cast; ring
    have hfac_nr : qFactorial s (n - r) =
        qFactorial s (n - (r + 1)) * qNumber s ((n - r : ℕ) : ℤ) := by
      rw [show n - r = (n - (r + 1)) + 1 by omega, qFactorial_succ]; push_cast; ring
    have hfac_mn2r : qFactorial s (m + n - 2 * r) =
        qFactorial s (m + n - 2 * r - 1) * qNumber s ((m + n - 2 * r : ℕ) : ℤ) := by
      rw [show m + n - 2 * r = (m + n - 2 * r - 1) + 1 by omega, qFactorial_succ]; push_cast; ring
    have hfac_r1 : qFactorial s (r + 1) = qFactorial s r * qNumber s ((r + 1 : ℕ) : ℤ) := by
      rw [qFactorial_succ]; push_cast; ring
    have hsub_m1r : (m - 1) - r = m - (r + 1) := by omega
    have hsub_n1r : (n - 1) - r = n - (r + 1) := by omega
    rw [hsub_m1r, hsub_n1r, hfac_mr, hfac_nr, hfac_mn2r, hfac_r1]
    have hq_comb :
        s ^ (-((r : ℤ) * (((n - 1 : ℕ) : ℤ) + 1 - r))) * qNumber s ((m - r : ℕ) : ℤ) +
          s ^ (-((m : ℤ) + n - 3 * r)) * s ^ (-((r : ℤ) * ((n : ℤ) + 1 - r))) *
            qNumber s ((n - r : ℕ) : ℤ) =
        s ^ (-(((r + 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - (r + 1 : ℕ)))) *
          qNumber s ((m + n - 2 * r : ℕ) : ℤ) := by
      have hp1 : s ^ (-((r : ℤ) * (((n - 1 : ℕ) : ℤ) + 1 - r))) =
          s ^ (-(((r + 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - (r + 1 : ℕ)))) *
            s ^ ((n - r : ℕ) : ℤ) := by
        rw [← zpow_add₀ hs0]
        congr 1
        have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have hnr : ((n - r : ℕ) : ℤ) = (n : ℤ) - r := by omega
        rw [hn1, hnr]; push_cast; ring
      have hp2 : s ^ (-((m : ℤ) + n - 3 * r)) * s ^ (-((r : ℤ) * ((n : ℤ) + 1 - r))) =
          s ^ (-(((r + 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - (r + 1 : ℕ)))) *
            s ^ (-((m - r : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hs0, ← zpow_add₀ hs0]
        congr 1
        have hmr : ((m - r : ℕ) : ℤ) = (m : ℤ) - r := by omega
        rw [hmr]; push_cast; ring
      rw [hp1, hp2]
      have hdecomp_mn := qNumber_add_right_shift hs0 (m - r) (n - r)
      rw [show (m - r) + (n - r) = m + n - 2 * r by omega] at hdecomp_mn
      linear_combination
        s ^ (-(((r + 1 : ℕ) : ℤ) * ((n : ℤ) + 1 - (r + 1 : ℕ)))) * hdecomp_mn
    have hne_den1 := hs.qFactorial_ne_zero (by omega : m + n - 2 * r - 1 ≤ N)
    have hne_den2 : qNumber s ((m + n - 2 * r : ℕ) : ℤ) ≠ 0 :=
      hs.qNumber_ne_zero (by omega) (by omega)
    have hne_r := hs.qFactorial_ne_zero (by omega : r ≤ N)
    field_simp [hne_den1, hne_den2, hne_r, hqr1]
    linear_combination
      qFactorial s (m + n - r) * qFactorial s (m - (r + 1)) * qFactorial s (n - (r + 1)) * hq_comb

/-- **Highest-weight row normalization** of $U_q(\mathfrak{sl}_2)$ q-CG symbols:
for any $2j_1 = m, 2j_2 = n$, and $2j = m + n - 2r$ ($0 \le r \le \min(m, n)$) under
`PosQParam s (m + n + 1)`, the highest-weight row ($2m = 2j$) satisfies
$\sum_{m_1 + m_2 = j} \left[\begin{smallmatrix} j_1 & j_2 & j \\ m_1 & m_2 & j
\end{smallmatrix}\right]^2 = 1$. -/
theorem uqSl2QCG_highest_weight_norm {s : ℂ} (m n r : ℕ)
    (hs : PosQParam s (m + n + 1)) (hr : r ≤ min m n) :
    let q : ℂ := s ^ 2
    let twoJ := m + n - 2 * r
    ∑ k1 ∈ Finset.Icc 0 r,
      (uqSl2QCG q s m n twoJ ((m : ℤ) - 2 * k1)
        ((n : ℤ) - 2 * ((r - k1 : ℕ) : ℤ)) twoJ) ^ 2 = 1 := by
  intro q twoJ
  have hs0 : s ≠ 0 := hs.ne_zero
  have hr_m : r ≤ m := hr.trans (Nat.min_le_left m n)
  have hr_n : r ≤ n := hr.trans (Nat.min_le_right m n)
  have h2j_le : twoJ ≤ m + n + 1 := by
    dsimp only [twoJ]; clear hs q; omega
  have hmnr_le : m + n - r + 1 ≤ m + n + 1 :=
    Nat.add_le_add_right (Nat.sub_le (m + n) r) 1
  have hmn2r_le : m + n - 2 * r + 1 ≤ m + n + 1 :=
    Nat.add_le_add_right (Nat.sub_le (m + n) (2 * r)) 1
  have hr_leN : r ≤ m + n + 1 :=
    hr_m.trans (Nat.le_trans (Nat.le_add_right m n) (Nat.le_succ _))
  have hmr_le : m - r ≤ m + n + 1 :=
    (Nat.sub_le m r).trans (Nat.le_trans (Nat.le_add_right m n) (Nat.le_succ _))
  have hnr_le : n - r ≤ m + n + 1 :=
    (Nat.sub_le n r).trans (Nat.le_trans (Nat.le_add_left n m) (Nat.le_succ _))
  have hterm (k1 : ℕ) (hk1 : k1 ≤ r) :
      (uqSl2QCG q s m n twoJ ((m : ℤ) - 2 * k1)
          ((n : ℤ) - 2 * ((r - k1 : ℕ) : ℤ)) twoJ) ^ 2 =
        (s ^ ((r : ℤ) * ((n : ℤ) + 1 - r)) *
          (qFactorial s (twoJ + 1) * qFactorial s r /
            (qFactorial s (m + n - r + 1) * qFactorial s (m - r) * qFactorial s (n - r)))) *
          (s ^ (-((k1 : ℤ) * ((m : ℤ) + n - 2 * r + 2))) *
            (qFactorial s (m - k1) / qFactorial s k1) *
            (qFactorial s (n - (r - k1)) / qFactorial s (r - k1))) := by
    have hk1_m : k1 ≤ m := hk1.trans hr_m
    have hrk1_n : r - k1 ≤ n := (Nat.sub_le r k1).trans hr_n
    have hk1_leN : k1 ≤ m + n + 1 := hk1.trans hr_leN
    have hrk1_leN : r - k1 ≤ m + n + 1 := (Nat.sub_le r k1).trans hr_leN
    have hmk1_le : m - k1 ≤ m + n + 1 :=
      (Nat.sub_le m k1).trans (Nat.le_trans (Nat.le_add_right m n) (Nat.le_succ _))
    have hnrk1_le : n - (r - k1) ≤ m + n + 1 :=
      (Nat.sub_le n (r - k1)).trans (Nat.le_trans (Nat.le_add_left n m) (Nat.le_succ _))
    have h2j_lt : twoJ ≤ m + n := Nat.sub_le (m + n) (2 * r)
    have h2j1_le : twoJ + 1 ≤ m + n + 1 := Nat.add_le_add_right h2j_lt 1
    dsimp only [twoJ]
    rw [uqSl2QCG_highest_weight q s m n r k1 (r - k1) hr (by omega) (by omega) (by omega),
      uqSl2QCGPrefactor_def]
    dsimp only
    have ha1 : (((m : ℤ) - ((m : ℤ) - 2 * k1)) / 2).toNat = k1 := by
      have : ((m : ℤ) - ((m : ℤ) - 2 * k1)) / 2 = (k1 : ℤ) := by omega
      rw [this, Int.toNat_natCast]
    have hb1 : (((m : ℤ) + ((m : ℤ) - 2 * k1)) / 2).toNat = m - k1 := by
      have : ((m : ℤ) + ((m : ℤ) - 2 * k1)) / 2 = ((m - k1 : ℕ) : ℤ) := by omega
      rw [this, Int.toNat_natCast]
    have ha2 : (((n : ℤ) - ((n : ℤ) - 2 * (r - k1 : ℕ))) / 2).toNat = r - k1 := by
      have : ((n : ℤ) - ((n : ℤ) - 2 * (r - k1 : ℕ))) / 2 = ((r - k1 : ℕ) : ℤ) := by omega
      rw [this, Int.toNat_natCast]
    have hb2 : (((n : ℤ) + ((n : ℤ) - 2 * (r - k1 : ℕ))) / 2).toNat = n - (r - k1) := by
      have : ((n : ℤ) + ((n : ℤ) - 2 * (r - k1 : ℕ))) / 2 = ((n - (r - k1) : ℕ) : ℤ) := by omega
      rw [this, Int.toNat_natCast]
    have ha : (((twoJ : ℤ) - twoJ) / 2).toNat = 0 := by simp
    have hb : (((twoJ : ℤ) + twoJ) / 2).toNat = twoJ := by
      have : ((twoJ : ℤ) + twoJ) / 2 = (twoJ : ℤ) := by omega
      rw [this, Int.toNat_natCast]
    have h2j_cast : ((twoJ : ℕ) : ℤ) = (m : ℤ) + n - 2 * r := by
      dsimp [twoJ]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hc0 : (((m : ℤ) + n - twoJ) / 2).toNat = r := by
      have : ((m : ℤ) + n - twoJ) / 2 = (r : ℤ) := by rw [h2j_cast]; omega
      rw [this, Int.toNat_natCast]
    have hc1 : (((twoJ : ℤ) + m - n) / 2).toNat = m - r := by
      have : ((twoJ : ℤ) + m - n) / 2 = ((m - r : ℕ) : ℤ) := by
        rw [h2j_cast, Nat.cast_sub (by omega)]; omega
      rw [this, Int.toNat_natCast]
    have hc2 : (((twoJ : ℤ) + n - m) / 2).toNat = n - r := by
      have : ((twoJ : ℤ) + n - m) / 2 = ((n - r : ℕ) : ℤ) := by
        rw [h2j_cast, Nat.cast_sub (by omega)]; omega
      rw [this, Int.toNat_natCast]
    have hcsum : (((twoJ : ℤ) + m + n) / 2).toNat + 1 = m + n - r + 1 := by
      have : ((twoJ : ℤ) + m + n) / 2 = ((m + n - r : ℕ) : ℤ) := by
        rw [h2j_cast, Nat.cast_sub (by omega)]; omega
      rw [this, Int.toNat_natCast]
    rw [ha1, hb1, ha2, hb2, ha, hb, hc0, hc1, hc2, hcsum, qFactorial_zero]
    set S := Complex.sqrt
      (qNumber s ((twoJ : ℤ) + 1) * qFactorial s r * qFactorial s k1 *
        qFactorial s (r - k1) * qFactorial s twoJ * 1 /
        (qFactorial s (m + n - r + 1) * qFactorial s (m - r) *
          qFactorial s (n - r) * qFactorial s (m - k1) *
          qFactorial s (n - (r - k1))))
    have hS_sq : S * S =
        qNumber s ((twoJ : ℤ) + 1) * qFactorial s r * qFactorial s k1 *
          qFactorial s (r - k1) * qFactorial s twoJ * 1 /
          (qFactorial s (m + n - r + 1) * qFactorial s (m - r) *
            qFactorial s (n - r) * qFactorial s (m - k1) *
            qFactorial s (n - (r - k1))) := by
      dsimp only [S]
      have hq2j_re : qNumber s ((twoJ : ℤ) + 1) =
          ((qNumber s ((twoJ + 1 : ℕ) : ℤ)).re : ℂ) := by
        rw [← Nat.cast_succ twoJ]
        exact hs.qNumber_eq_re h2j1_le
      have hq2j_nn := (hs.qNumber_re_pos (Nat.succ_pos twoJ) h2j1_le).le
      have hfr_nn := (hs.qFactorial_re_pos hr_leN).le
      have hfk1_nn := (hs.qFactorial_re_pos hk1_leN).le
      have hfrk_nn := (hs.qFactorial_re_pos hrk1_leN).le
      have hf2j_nn := (hs.qFactorial_re_pos h2j_le).le
      have hfmnr_nn := (hs.qFactorial_re_pos hmnr_le).le
      have hfmr_nn := (hs.qFactorial_re_pos hmr_le).le
      have hfnr_nn := (hs.qFactorial_re_pos hnr_le).le
      have hfmk_nn := (hs.qFactorial_re_pos hmk1_le).le
      have hfnrk_nn := (hs.qFactorial_re_pos hnrk1_le).le
      rw [hq2j_re, hs.qFactorial_eq_re hr_leN, hs.qFactorial_eq_re hk1_leN,
        hs.qFactorial_eq_re hrk1_leN, hs.qFactorial_eq_re h2j_le,
        hs.qFactorial_eq_re hmnr_le, hs.qFactorial_eq_re hmr_le,
        hs.qFactorial_eq_re hnr_le, hs.qFactorial_eq_re hmk1_le,
        hs.qFactorial_eq_re hnrk1_le,
        ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_div]
      refine complex_sqrt_sq_nonneg (div_nonneg ?_ ?_)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq2j_nn hfr_nn)
          hfk1_nn) hfrk_nn) hf2j_nn) zero_le_one
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hfmnr_nn hfmr_nn) hfnr_nn)
          hfmk_nn) hfnrk_nn
    have hsign_sq : ((-1 : ℂ) ^ k1) * ((-1 : ℂ) ^ k1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hq_sq :
        q ^ (((n : ℂ) * (n + 2) - (m : ℂ) * (m + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16 +
              ((twoJ : ℂ) + 2) * ((m : ℤ) - 2 * k1 : ℤ) / 8) *
          q ^ (((n : ℂ) * (n + 2) - (m : ℂ) * (m + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16 +
                ((twoJ : ℂ) + 2) * ((m : ℤ) - 2 * k1 : ℤ) / 8) =
        s ^ ((r : ℤ) * ((n : ℤ) + 1 - r)) *
          s ^ (-((k1 : ℤ) * ((m : ℤ) + n - 2 * r + 2))) := by
      dsimp only [q]
      set M : ℤ := (r : ℤ) * ((n : ℤ) + 1 - r) - (k1 : ℤ) * ((m : ℤ) + n - 2 * r + 2)
      have hre :
          (((n : ℂ) * (n + 2) - (m : ℂ) * (m + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16 +
            ((twoJ : ℂ) + 2) * ((m : ℤ) - 2 * k1 : ℤ) / 8) =
          (M : ℂ) / 4 := by
        have h2j_c : (twoJ : ℂ) = (m : ℂ) + (n : ℂ) - 2 * (r : ℂ) := by exact_mod_cast h2j_cast
        dsimp only [M]
        rw [h2j_c]; push_cast; ring
      rw [hre, hs.sq_cpow_div_four M, hs.cpow_half_sq M, ← zpow_add₀ hs0]
      congr 1
    have hfac_2j1 : qFactorial s (twoJ + 1) =
        qFactorial s twoJ * qNumber s ((twoJ : ℤ) + 1) := by
      rw [qFactorial_succ]
    have hne1 := hs.qFactorial_ne_zero hmnr_le
    have hne2 := hs.qFactorial_ne_zero hmr_le
    have hne3 := hs.qFactorial_ne_zero hnr_le
    have hne4 := hs.qFactorial_ne_zero hmk1_le
    have hne5 := hs.qFactorial_ne_zero hnrk1_le
    have hne6 := hs.qFactorial_ne_zero hk1_leN
    have hne7 := hs.qFactorial_ne_zero hrk1_leN
    dsimp only [twoJ] at hS_sq hq_sq hfac_2j1 ⊢
    simp only [Int.cast_natCast] at hq_sq ⊢
    rw [sq,
      show (((-1 : ℂ) ^ k1 * q ^ (((n : ℂ) * (n + 2) - (m : ℂ) * (m + 2) -
            ((m + n - 2 * r : ℕ) : ℂ) * (((m + n - 2 * r : ℕ) : ℂ) + 2)) / 16 +
            (((m + n - 2 * r : ℕ) : ℂ) + 2) * ((m : ℤ) - 2 * k1 : ℤ) / 8) * S) *
          (qFactorial s (n - (r - k1)) * qFactorial s (m - k1) /
            (qFactorial s (r - k1) * qFactorial s k1))) *
        (((-1 : ℂ) ^ k1 * q ^ (((n : ℂ) * (n + 2) - (m : ℂ) * (m + 2) -
            ((m + n - 2 * r : ℕ) : ℂ) * (((m + n - 2 * r : ℕ) : ℂ) + 2)) / 16 +
            (((m + n - 2 * r : ℕ) : ℂ) + 2) * ((m : ℤ) - 2 * k1 : ℤ) / 8) * S) *
          (qFactorial s (n - (r - k1)) * qFactorial s (m - k1) /
            (qFactorial s (r - k1) * qFactorial s k1))) =
        ((-1 : ℂ) ^ k1 * (-1 : ℂ) ^ k1) *
          (q ^ (((n : ℂ) * (n + 2) - (m : ℂ) * (m + 2) -
              ((m + n - 2 * r : ℕ) : ℂ) * (((m + n - 2 * r : ℕ) : ℂ) + 2)) / 16 +
              (((m + n - 2 * r : ℕ) : ℂ) + 2) * ((m : ℤ) - 2 * k1 : ℤ) / 8) *
            q ^ (((n : ℂ) * (n + 2) - (m : ℂ) * (m + 2) -
              ((m + n - 2 * r : ℕ) : ℂ) * (((m + n - 2 * r : ℕ) : ℂ) + 2)) / 16 +
              (((m + n - 2 * r : ℕ) : ℂ) + 2) * ((m : ℤ) - 2 * k1 : ℤ) / 8)) *
          (S * S) *
          ((qFactorial s (n - (r - k1)) * qFactorial s (m - k1) /
            (qFactorial s (r - k1) * qFactorial s k1)) ^ 2) by ring,
      hsign_sq, hq_sq, hS_sq, hfac_2j1]
    field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7]
  rw [Finset.sum_congr rfl fun k1 hk1 ↦ hterm k1 (Finset.mem_Icc.mp hk1).2,
    ← Finset.mul_sum, qChuVandermonde_sum hs r m n hr_m hr_n hmnr_le,
    mul_mul_mul_comm, ← zpow_add₀ hs0, add_neg_cancel, zpow_zero, one_mul]
  dsimp only [twoJ]
  have hne1 := hs.qFactorial_ne_zero hmnr_le
  have hne2 := hs.qFactorial_ne_zero hmr_le
  have hne3 := hs.qFactorial_ne_zero hnr_le
  have hne4 := hs.qFactorial_ne_zero hmn2r_le
  have hne5 := hs.qFactorial_ne_zero hr_leN
  field_simp [hne1, hne2, hne3, hne4, hne5]

end Papers.arxiv_2304_01738
