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
import Papers.arxiv_2304_01738.UqSl2RecurrencePrefactors

/-!
# Three-Term $E^-$-Lowering Recurrence for $U_q(\mathfrak{sl}_2)$ Quantum $3j$-Symbols

This module proves the three-term $E^-$-lowering contiguous recurrence of the Kirillov--Reshetikhin
$U_q(\mathfrak{sl}_2)$ quantum Clebsch--Gordan (q-CG) symbols `uqSl2QCG` with respect to the
coupled projection $m$ at complex deformation parameter
$q = s^2$ under `PosQParam s (2j_1 + 2j_2 + 1)`, covering both real $q = e^\hbar$ ($s > 0,
s \neq 1$) and $k$-th roots of unity $s = e^{i\pi/k}$ ($k > 2j_1 + 2j_2 + 1$, `main.tex:157`).

## Main declarations

- `Papers.arxiv_2304_01738.uqSl2QCG_lowering_step`: three-term $E^-$-lowering recurrence
  expressing $\sqrt{[j+m][j-m+1]}\,\left[\begin{smallmatrix} j_1 & j_2 & j \\ m_1 & m_2 & m - 1
  \end{smallmatrix}\right]$ as a linear combination of $(m_1 + 1, m_2, m)$ and $(m_1, m_2 + 1, m)$.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 148--212):
  - Ladder actions (`\label{su2ladder}`, Eq. (6)) and coproduct $\Delta E^-_{\alpha_1}$
    (Eqs. (7)--(8)) applied to Kirillov--Reshetikhin's closed-form $3j$-symbol
    (`\label{su2qcg}`, Eq. (11))

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Helper identities and boundary-extended $q$-factorial sum -/

private lemma qNumber_shift_left {s : ℂ} (hs0 : s ≠ 0) (A B : ℕ) :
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

private lemma qNumber_shift_right {s : ℂ} (hs0 : s ≠ 0) (A B : ℕ) :
    s ^ (B : ℤ) * qNumber s (A : ℤ) + s ^ (-(A : ℤ)) * qNumber s (B : ℤ) =
      qNumber s ((A + B : ℕ) : ℤ) := by
  have h := qNumber_shift_left hs0 B A
  rw [Nat.add_comm, add_comm] at h
  exact h


/-! ### Boundary-extended $q$-factorial and range form of `uqSl2QCGSum` -/

private noncomputable def qFactZ (s : ℂ) (z : ℤ) : ℂ :=
  if 0 ≤ z then qFactorial s z.toNat else 0

private lemma qFactZ_of_nonneg (s : ℂ) {z : ℤ} (hz : 0 ≤ z) :
    qFactZ s z = qFactorial s z.toNat :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

private lemma qFactZ_of_neg (s : ℂ) {z : ℤ} (hz : z < 0) :
    qFactZ s z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hz (not_lt.mpr h)

private lemma qFactZ_ne_zero {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    {z : ℤ} (hz : 0 ≤ z) (hzN : z.toNat ≤ N) : qFactZ s z ≠ 0 := by
  rw [qFactZ_of_nonneg s hz]
  exact hs.qFactorial_ne_zero hzN

private lemma qFactZ_succ (s : ℂ) {z : ℤ} (hz : 0 ≤ z) :
    qFactZ s (z + 1) = qFactZ s z * qNumber s (z + 1) := by
  rw [qFactZ_of_nonneg s (by omega), qFactZ_of_nonneg s hz]
  have htoNat : (z + 1).toNat = z.toNat + 1 := by omega
  have hcast : ((z.toNat : ℕ) : ℤ) + 1 = z + 1 := by omega
  rw [htoNat, qFactorial_succ, hcast]

private noncomputable def qcgSummandZ (s : ℂ) (twoJ1 twoJ2 twoJ : ℕ)
    (twoM1 twoM : ℤ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
    qFactZ s (((twoJ2 : ℤ) + twoJ - twoM1) / 2 - k) *
    qFactZ s (((twoJ1 : ℤ) + twoM1) / 2 + k) /
    (qFactorial s k *
      qFactZ s (((twoJ : ℤ) - twoM) / 2 - k) *
      qFactZ s (((twoJ2 : ℤ) - twoJ + twoM1) / 2 + k) *
      qFactZ s (((twoJ1 : ℤ) - twoM1) / 2 - k))

private lemma uqSl2QCGSum_eq_range (s : ℂ) (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM : ℤ)
    (N : ℕ) (hN : (((twoJ : ℤ) - twoM) / 2).toNat < N)
    (ha : 0 ≤ ((twoJ : ℤ) - twoM) / 2)
    (ha1 : 0 ≤ ((twoJ1 : ℤ) - twoM1) / 2)
    (hd_ge_a : ((twoJ : ℤ) - twoM) / 2 ≤ ((twoJ2 : ℤ) + twoJ - twoM1) / 2)
    (hb1 : 0 ≤ ((twoJ1 : ℤ) + twoM1) / 2)
    (hpar_e : (2 : ℤ) ∣ ((twoJ : ℤ) - twoJ2 - twoM1)) :
    uqSl2QCGSum s twoJ1 twoJ2 twoJ twoM1 twoM =
      ∑ k ∈ Finset.range N, qcgSummandZ s twoJ1 twoJ2 twoJ twoM1 twoM k := by
  rw [uqSl2QCGSum_def]
  dsimp only
  let a := (((twoJ : ℤ) - twoM) / 2).toNat
  let a1 := (((twoJ1 : ℤ) - twoM1) / 2).toNat
  let kMin := (((twoJ : ℤ) - twoJ2 - twoM1) / 2).toNat
  let kMax := min a a1
  have hsub : Finset.Icc kMin kMax ⊆ Finset.range N := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range, kMax] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc, kMin, kMax, a, a1] at hk
    have hk_ge : ((twoJ : ℤ) - twoJ2 - twoM1) / 2 ≤ (k : ℤ) := Int.toNat_le.mp hk.1
    have hk_le_a : (k : ℤ) ≤ ((twoJ : ℤ) - twoM) / 2 := by
      have h1 : (k : ℤ) ≤ ((((twoJ : ℤ) - twoM) / 2).toNat : ℤ) :=
        Int.ofNat_le.mpr (le_trans hk.2 (Nat.min_le_left _ _))
      rwa [Int.ofNat_toNat, max_eq_left ha] at h1
    have hk_le_a1 : (k : ℤ) ≤ ((twoJ1 : ℤ) - twoM1) / 2 := by
      have h1 : (k : ℤ) ≤ ((((twoJ1 : ℤ) - twoM1) / 2).toNat : ℤ) :=
        Int.ofNat_le.mpr (le_trans hk.2 (Nat.min_le_right _ _))
      rwa [Int.ofNat_toNat, max_eq_left ha1] at h1
    have hz1 : 0 ≤ ((twoJ2 : ℤ) + twoJ - twoM1) / 2 - k := by omega
    have hz2 : 0 ≤ ((twoJ1 : ℤ) + twoM1) / 2 + k := by omega
    have hz3 : 0 ≤ ((twoJ : ℤ) - twoM) / 2 - k := by omega
    have hz4 : 0 ≤ ((twoJ2 : ℤ) - twoJ + twoM1) / 2 + k := by omega
    have hz5 : 0 ≤ ((twoJ1 : ℤ) - twoM1) / 2 - k := by omega
    dsimp only [qcgSummandZ]
    rw [qFactZ_of_nonneg s hz1, qFactZ_of_nonneg s hz2, qFactZ_of_nonneg s hz3,
      qFactZ_of_nonneg s hz4, qFactZ_of_nonneg s hz5]
    have htoNat2 : (((twoJ1 : ℤ) + twoM1) / 2 + k).toNat =
        (((twoJ1 : ℤ) + twoM1) / 2).toNat + k := by omega
    have htoNat3 : (((twoJ : ℤ) - twoM) / 2 - k).toNat =
        (((twoJ : ℤ) - twoM) / 2).toNat - k := by omega
    have htoNat5 : (((twoJ1 : ℤ) - twoM1) / 2 - k).toNat =
        (((twoJ1 : ℤ) - twoM1) / 2).toNat - k := by omega
    rw [htoNat2, htoNat3, htoNat5]
  · intro k hk hnot
    simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le, kMin, kMax, a, a1] at hk hnot
    dsimp only [qcgSummandZ]
    rcases hnot with hlt | hgt
    · have hk_lt : (k : ℤ) < ((twoJ : ℤ) - twoJ2 - twoM1) / 2 := (Int.lt_toNat).mp hlt
      have hz4 : ((twoJ2 : ℤ) - twoJ + twoM1) / 2 + k < 0 := by omega
      rw [qFactZ_of_neg s hz4]; simp
    · rcases not_and_or.mp (le_min_iff.not.mp (not_le.mpr hgt)) with hgt_a | hgt_a1
      · have h1 : ((((twoJ : ℤ) - twoM) / 2).toNat : ℤ) < (k : ℤ) :=
          Int.ofNat_lt.mpr (Nat.lt_of_not_ge hgt_a)
        have hz3 : ((twoJ : ℤ) - twoM) / 2 - k < 0 := by omega
        rw [qFactZ_of_neg s hz3]; simp
      · have h1 : ((((twoJ1 : ℤ) - twoM1) / 2).toNat : ℤ) < (k : ℤ) :=
          Int.ofNat_lt.mpr (Nat.lt_of_not_ge hgt_a1)
        have hz5 : ((twoJ1 : ℤ) - twoM1) / 2 - k < 0 := by omega
        rw [qFactZ_of_neg s hz5]; simp


/-! ### Three-term $E^-$-lowering recurrence (`uqSl2QCG_lowering_step`) -/

private lemma qcgSummandZ_lowering_step {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    (n1 n2 twoJ a b1 : ℕ) (twoM1 twoM : ℤ)
    (h2j_sub : (twoJ : ℤ) - twoM = 2 * (a : ℤ))
    (hn1_add : (n1 : ℤ) + twoM1 = 2 * (b1 : ℤ))
    (haN : a + 1 ≤ N) (hn1N : n1 ≤ N)
    (hdN : (((n2 : ℤ) + twoJ - twoM1) / 2).toNat ≤ N)
    (heN : (((n2 : ℤ) - twoJ + twoM1) / 2 + ((a + 1 : ℕ) : ℤ)).toNat ≤ N)
    (k : ℕ) (hk_lt : k < a + 2) :
    (if k = 0 then 0 else
      -s ^ twoM * qcgSummandZ s n1 n2 twoJ (twoM1 + 2) twoM (k - 1)) +
      qcgSummandZ s n1 n2 twoJ twoM1 twoM k =
    qNumber s ((a : ℤ) + 1) * qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k := by
  have hs0_c : s ≠ 0 := hs.ne_zero
  dsimp only [qcgSummandZ]
  have ha_div : ((twoJ : ℤ) - twoM) / 2 = (a : ℤ) := by clear hs; omega
  have haL_div : ((twoJ : ℤ) - (twoM - 2)) / 2 = (a : ℤ) + 1 := by clear hs; omega
  by_cases hz_d : ((n2 : ℤ) + twoJ - twoM1) / 2 - (k : ℤ) < 0
  · rw [qFactZ_of_neg s hz_d]
    split_ifs with hk0
    · simp only [mul_zero, zero_mul, zero_div, zero_add]
    · have hd_eq1 : ((n2 : ℤ) + twoJ - (twoM1 + 2)) / 2 - ((k - 1 : ℕ) : ℤ) =
          ((n2 : ℤ) + twoJ - twoM1) / 2 - (k : ℤ) := by clear hs; omega
      rw [hd_eq1, qFactZ_of_neg s hz_d]
      simp only [zero_mul, zero_div, mul_zero, add_zero]
  by_cases hz_e : ((n2 : ℤ) - twoJ + twoM1) / 2 + (k : ℤ) < 0
  · rw [qFactZ_of_neg s hz_e]
    split_ifs with hk0
    · simp only [zero_mul, div_zero, zero_add, mul_zero]
    · have he_eq1 : ((n2 : ℤ) - twoJ + (twoM1 + 2)) / 2 + ((k - 1 : ℕ) : ℤ) =
          ((n2 : ℤ) - twoJ + twoM1) / 2 + (k : ℤ) := by clear hs; omega
      rw [he_eq1, qFactZ_of_neg s hz_e]
      simp only [zero_mul, div_zero, mul_zero, add_zero]
  by_cases hz_a1 : ((n1 : ℤ) - twoM1) / 2 - (k : ℤ) < 0
  · rw [qFactZ_of_neg s hz_a1]
    split_ifs with hk0
    · simp only [mul_zero, div_zero, zero_add]
    · have ha1_eq1 : ((n1 : ℤ) - (twoM1 + 2)) / 2 - ((k - 1 : ℕ) : ℤ) =
          ((n1 : ℤ) - twoM1) / 2 - (k : ℤ) := by clear hs; omega
      rw [ha1_eq1, qFactZ_of_neg s hz_a1]
      simp only [mul_zero, div_zero, add_zero]
  push Not at hz_d hz_e hz_a1
  have hz_b1 : 0 ≤ ((n1 : ℤ) + twoM1) / 2 + (k : ℤ) := by
    rw [hn1_add, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    clear hs; omega
  have hz_aL : 0 ≤ ((twoJ : ℤ) - (twoM - 2)) / 2 - (k : ℤ) := by
    rw [haL_div]; clear hs; omega
  have hd_leN : (((n2 : ℤ) + twoJ - twoM1) / 2 - (k : ℤ)).toNat ≤ N := by
    clear hs; omega
  have hb1_leN : (((n1 : ℤ) + twoM1) / 2 + (k : ℤ)).toNat ≤ N := by
    clear hs; omega
  have he_leN : (((n2 : ℤ) - twoJ + twoM1) / 2 + (k : ℤ)).toNat ≤ N := by
    clear hs; omega
  have ha1_leN : (((n1 : ℤ) - twoM1) / 2 - (k : ℤ)).toNat ≤ N := by
    clear hs; omega
  have hk_leN : k ≤ N := by clear hs; omega
  have ha_leN : a ≤ N := by clear hs; omega
  have hne_d := qFactZ_ne_zero hs hz_d hd_leN
  have hne_b1 := qFactZ_ne_zero hs hz_b1 hb1_leN
  have hne_e := qFactZ_ne_zero hs hz_e he_leN
  have hne_a1 := qFactZ_ne_zero hs hz_a1 ha1_leN
  have hne_k := hs.qFactorial_ne_zero hk_leN
  have hq_expL : s ^ ((k : ℤ) * ((twoJ : ℤ) + (twoM - 2) + 2) / 2) =
      s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) * s ^ (-(k : ℤ)) := by
    have hdivL : (k : ℤ) * ((twoJ : ℤ) + (twoM - 2) + 2) / 2 =
        (k : ℤ) * ((a : ℤ) + twoM) := by
      have : (twoJ : ℤ) + (twoM - 2) + 2 = 2 * ((a : ℤ) + twoM) := by clear hs; omega
      rw [this, mul_left_comm, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    have hdivR : (k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2 =
        (k : ℤ) * ((a : ℤ) + twoM + 1) := by
      have : (twoJ : ℤ) + twoM + 2 = 2 * ((a : ℤ) + twoM + 1) := by clear hs; omega
      rw [this, mul_left_comm, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    rw [hdivL, hdivR, ← zpow_add₀ hs0_c]
    congr 1
    ring
  have hne_qa1 : qNumber s ((a : ℤ) + 1) ≠ 0 := by
    rw [← Nat.cast_succ a]
    exact hs.qNumber_ne_zero (Nat.succ_pos a) haN
  rcases eq_or_ne k 0 with rfl | hkne
  · simp only [↓reduceIte, Nat.cast_zero, zero_mul, Int.zero_ediv, zpow_zero, one_mul,
      qFactorial_zero, sub_zero, add_zero, zero_add]
    rw [ha_div, haL_div, qFactZ_succ s (Int.natCast_nonneg a)]
    have hne_a0 : qFactZ s (a : ℤ) ≠ 0 :=
      qFactZ_ne_zero hs (Int.natCast_nonneg a) (by simpa using ha_leN)
    field_simp [hne_a0, hne_qa1, hne_e, hne_a1, hne_d, hne_b1]
  · have hd_eq1 : ((n2 : ℤ) + twoJ - (twoM1 + 2)) / 2 - ((k - 1 : ℕ) : ℤ) =
        ((n2 : ℤ) + twoJ - twoM1) / 2 - (k : ℤ) := by clear hs; omega
    have hb1_eq1 : ((n1 : ℤ) + (twoM1 + 2)) / 2 + ((k - 1 : ℕ) : ℤ) =
        ((n1 : ℤ) + twoM1) / 2 + (k : ℤ) := by clear hs; omega
    have ha_eq1 : ((twoJ : ℤ) - twoM) / 2 - ((k - 1 : ℕ) : ℤ) =
        ((twoJ : ℤ) - (twoM - 2)) / 2 - (k : ℤ) := by clear hs; omega
    have he_eq1 : ((n2 : ℤ) - twoJ + (twoM1 + 2)) / 2 + ((k - 1 : ℕ) : ℤ) =
        ((n2 : ℤ) - twoJ + twoM1) / 2 + (k : ℤ) := by clear hs; omega
    have ha1_eq1 : ((n1 : ℤ) - (twoM1 + 2)) / 2 - ((k - 1 : ℕ) : ℤ) =
        ((n1 : ℤ) - twoM1) / 2 - (k : ℤ) := by clear hs; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkne]
    rw [hd_eq1, hb1_eq1, ha_eq1, he_eq1, ha1_eq1]
    have hq_exp1 : -s ^ twoM *
        ((-1 : ℂ) ^ (k - 1) *
          s ^ (((k - 1 : ℕ) : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2)) =
        (-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
          s ^ (-((a : ℤ) + 1)) := by
      have hdivR : (k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2 =
          (k : ℤ) * ((a : ℤ) + twoM + 1) := by
        have : (twoJ : ℤ) + twoM + 2 = 2 * ((a : ℤ) + twoM + 1) := by clear hs; omega
        rw [this, mul_left_comm, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
      have hdiv1 : ((k - 1 : ℕ) : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2 =
          ((k : ℤ) - 1) * ((a : ℤ) + twoM + 1) := by
        have : (twoJ : ℤ) + twoM + 2 = 2 * ((a : ℤ) + twoM + 1) := by clear hs; omega
        have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by clear hs; omega
        rw [this, hk1, mul_left_comm, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
      have hsignk : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k - 1)) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
        simp only [Nat.succ_sub_one, pow_succ]
        ring
      rw [hdivR, hdiv1, hsignk]
      calc -s ^ twoM *
            ((-1 : ℂ) ^ (k - 1) * s ^ (((k : ℤ) - 1) * ((a : ℤ) + twoM + 1)))
          = -((-1 : ℂ) ^ (k - 1)) *
              (s ^ twoM * s ^ (((k : ℤ) - 1) * ((a : ℤ) + twoM + 1))) := by ring
        _ = -((-1 : ℂ) ^ (k - 1)) *
              s ^ ((k : ℤ) * ((a : ℤ) + twoM + 1) + -((a : ℤ) + 1)) := by
            rw [← zpow_add₀ hs0_c]
            congr 2
            ring
        _ = _ := by rw [zpow_add₀ hs0_c]; ring
    have hfac_k : qFactorial s k =
        qFactorial s (k - 1) * qNumber s (k : ℤ) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      exact qFactorial_succ s k'
    have hne_qk : qNumber s (k : ℤ) ≠ 0 :=
      hs.qNumber_ne_zero (Nat.pos_of_ne_zero hkne) hk_leN
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk_lt) with rfl | hk_le_a
    · have hz_aR : ((twoJ : ℤ) - twoM) / 2 - ((a + 1 : ℕ) : ℤ) < 0 := by clear hs; omega
      rw [qFactZ_of_neg s hz_aR, haL_div]
      have h0 : (a : ℤ) + 1 - ((a + 1 : ℕ) : ℤ) = 0 := by clear hs; omega
      rw [h0, qFactZ_of_nonneg s le_rfl, Int.toNat_zero, qFactorial_zero, hq_expL, hfac_k]
      simp only [mul_zero, zero_mul, div_zero, add_zero, Nat.succ_sub_one, Nat.cast_add,
        Nat.cast_one]
      have hq_exp1' :
          -s ^ twoM *
            ((-1 : ℂ) ^ a * s ^ ((a : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2)) =
          (-1 : ℂ) ^ (a + 1) * s ^ ((((a : ℤ) + 1) * ((twoJ : ℤ) + twoM + 2)) / 2) *
            s ^ (-((a : ℤ) + 1)) := by
        simpa [Nat.cast_add, Nat.cast_one] using hq_exp1
      set C : ℂ :=
        qFactZ s (((n2 : ℤ) + twoJ - twoM1) / 2 - ((a : ℤ) + 1)) *
          qFactZ s (((n1 : ℤ) + twoM1) / 2 + ((a : ℤ) + 1)) /
          (qFactorial s a *
            qFactZ s (((n2 : ℤ) - twoJ + twoM1) / 2 + ((a : ℤ) + 1)) *
            qFactZ s (((n1 : ℤ) - twoM1) / 2 - ((a : ℤ) + 1)))
      calc -s ^ twoM *
            ((-1 : ℂ) ^ a * s ^ ((a : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
              qFactZ s (((n2 : ℤ) + twoJ - twoM1) / 2 - ((a : ℤ) + 1)) *
              qFactZ s (((n1 : ℤ) + twoM1) / 2 + ((a : ℤ) + 1)) /
              (qFactorial s a * 1 *
                qFactZ s (((n2 : ℤ) - twoJ + twoM1) / 2 + ((a : ℤ) + 1)) *
                qFactZ s (((n1 : ℤ) - twoM1) / 2 - ((a : ℤ) + 1))))
          = (-s ^ twoM *
              ((-1 : ℂ) ^ a * s ^ ((a : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2))) * C := by
            dsimp only [C]; ring
        _ = ((-1 : ℂ) ^ (a + 1) *
              s ^ ((((a : ℤ) + 1) * ((twoJ : ℤ) + twoM + 2)) / 2) *
              s ^ (-((a : ℤ) + 1))) * C := by rw [hq_exp1']
        _ = qNumber s ((a : ℤ) + 1) *
              ((-1 : ℂ) ^ (a + 1) *
                (s ^ ((((a : ℤ) + 1) * ((twoJ : ℤ) + twoM + 2)) / 2) *
                  s ^ (-((a : ℤ) + 1))) *
                qFactZ s (((n2 : ℤ) + twoJ - twoM1) / 2 - ((a : ℤ) + 1)) *
                qFactZ s (((n1 : ℤ) + twoM1) / 2 + ((a : ℤ) + 1)) /
                (qFactorial s a * qNumber s ((a : ℤ) + 1) * 1 *
                  qFactZ s (((n2 : ℤ) - twoJ + twoM1) / 2 + ((a : ℤ) + 1)) *
                  qFactZ s (((n1 : ℤ) - twoM1) / 2 - ((a : ℤ) + 1)))) := by
            dsimp only [C]; field_simp [hne_qa1]
    · have hk_le_a' : k ≤ a := Nat.lt_succ_iff.mp hk_le_a
      have hz_aR : 0 ≤ ((twoJ : ℤ) - twoM) / 2 - (k : ℤ) := by
        rw [ha_div]; exact sub_nonneg.mpr (Int.ofNat_le.mpr hk_le_a')
      have hne_qR : qNumber s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1) ≠ 0 := by
        have hr_eq : ((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1 = ((a - k + 1 : ℕ) : ℤ) := by
          rw [ha_div, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk_le_a']
        rw [hr_eq]
        exact hs.qNumber_ne_zero (Nat.succ_pos (a - k)) (by clear hs; omega)
      have hq_id : qNumber s ((a : ℤ) + 1) * s ^ (-(k : ℤ)) =
          qNumber s (k : ℤ) * s ^ (-((a : ℤ) + 1)) +
            qNumber s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1) := by
        have h1 := qNumber_shift_right hs0_c (a + 1 - k) k
        have hsum_ak : (a + 1 - k) + k = a + 1 :=
          Nat.sub_add_cancel (hk_le_a'.trans (Nat.le_succ a))
        have hcast_ak : ((a + 1 - k : ℕ) : ℤ) = ((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1 := by
          clear hs; omega
        rw [hsum_ak, hcast_ak, Nat.cast_add, Nat.cast_one] at h1
        have hm := congr_arg (fun z ↦ s ^ (-(k : ℤ)) * z) h1
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hs0_c, ← zpow_add₀ hs0_c] at hm
        have he1 : -(k : ℤ) + (k : ℤ) = 0 := by ring
        have he2 : -(k : ℤ) + -(((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1) = -((a : ℤ) + 1) := by
          clear hs; omega
        rw [he1, he2, zpow_zero, one_mul] at hm
        linear_combination hm.symm
      rw [haL_div,
        show (a : ℤ) + 1 - (k : ℤ) = (((twoJ : ℤ) - twoM) / 2 - (k : ℤ)) + 1 by clear hs; omega,
        qFactZ_succ s hz_aR, hq_expL, hfac_k]
      set C : ℂ :=
        qFactZ s (((n2 : ℤ) + twoJ - twoM1) / 2 - (k : ℤ)) *
          qFactZ s (((n1 : ℤ) + twoM1) / 2 + (k : ℤ)) /
          (qFactorial s (k - 1) *
            qFactZ s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ)) *
            qFactZ s (((n2 : ℤ) - twoJ + twoM1) / 2 + (k : ℤ)) *
            qFactZ s (((n1 : ℤ) - twoM1) / 2 - (k : ℤ)))
      have hscalar :
          (-s ^ twoM *
              ((-1 : ℂ) ^ (k - 1) *
                s ^ (((k - 1 : ℕ) : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2))) /
              qNumber s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1) +
            ((-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2)) /
              qNumber s (k : ℤ) =
          (qNumber s ((a : ℤ) + 1) *
              ((-1 : ℂ) ^ k *
                (s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) * s ^ (-(k : ℤ))))) /
              (qNumber s (k : ℤ) *
                qNumber s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1)) := by
        rw [hq_exp1]
        rw [← mul_assoc ((-1 : ℂ) ^ k) (s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2))
          (s ^ (-(k : ℤ)))]
        set P : ℂ := (-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2)
        field_simp [hne_qk, hne_qR]
        rw [mul_assoc P]
        congr 1
        rw [mul_comm (s ^ (-((a : ℤ) + 1))), ← hq_id]
      calc -s ^ twoM *
              ((-1 : ℂ) ^ (k - 1) *
                s ^ (((k - 1 : ℕ) : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
                qFactZ s (((n2 : ℤ) + twoJ - twoM1) / 2 - (k : ℤ)) *
                qFactZ s (((n1 : ℤ) + twoM1) / 2 + (k : ℤ)) /
                (qFactorial s (k - 1) *
                  (qFactZ s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ)) *
                    qNumber s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1)) *
                  qFactZ s (((n2 : ℤ) - twoJ + twoM1) / 2 + (k : ℤ)) *
                  qFactZ s (((n1 : ℤ) - twoM1) / 2 - (k : ℤ)))) +
            (-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
              qFactZ s (((n2 : ℤ) + twoJ - twoM1) / 2 - (k : ℤ)) *
              qFactZ s (((n1 : ℤ) + twoM1) / 2 + (k : ℤ)) /
              (qFactorial s (k - 1) * qNumber s (k : ℤ) *
                qFactZ s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ)) *
                qFactZ s (((n2 : ℤ) - twoJ + twoM1) / 2 + (k : ℤ)) *
                qFactZ s (((n1 : ℤ) - twoM1) / 2 - (k : ℤ)))
          = ((-s ^ twoM *
                ((-1 : ℂ) ^ (k - 1) *
                  s ^ (((k - 1 : ℕ) : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2))) /
                qNumber s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1) +
              ((-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2)) /
                qNumber s (k : ℤ)) * C := by
            dsimp only [C]; ring
        _ = (qNumber s ((a : ℤ) + 1) *
              ((-1 : ℂ) ^ k *
                (s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) * s ^ (-(k : ℤ))))) /
              (qNumber s (k : ℤ) *
                qNumber s (((twoJ : ℤ) - twoM) / 2 - (k : ℤ) + 1)) * C := by
            rw [hscalar]
        _ = _ := by dsimp only [C]; ring

/-- **Three-term $E^-$-lowering recurrence** of $U_q(\mathfrak{sl}_2)$ q-CG symbols:
for any doubled spins $n_1 = 2j_1, n_2 = 2j_2, \mathrm{twoJ} = 2j$ and doubled weights
$\mathrm{twoM} - 2 = \mathrm{twoM}_1 + \mathrm{twoM}_2$ under `PosQParam s (n1 + n2 + 1)`,
$$\sqrt{[b][a+1]}\,\begin{bmatrix} j_1 & j_2 & j \\ m_1 & m_2 & m - 1 \end{bmatrix}
  = s^{m_2}\sqrt{[b_1+1][a_1]}\,\begin{bmatrix} j_1 & j_2 & j \\ m_1 + 1 & m_2 & m \end{bmatrix}
  + s^{-m_1}\sqrt{[b_2+1][a_2]}\,
    \begin{bmatrix} j_1 & j_2 & j \\ m_1 & m_2 + 1 & m \end{bmatrix}.$$ -/
theorem uqSl2QCG_lowering_step {s : ℂ} (n1 n2 twoJ : ℕ)
    (hs : PosQParam s (n1 + n2 + 1)) (twoM1 twoM2 twoM : ℤ)
    (hsum : twoM - 2 = twoM1 + twoM2)
    (htri1 : Int.natAbs ((n1 : ℤ) - n2) ≤ twoJ) (htri2 : twoJ ≤ n1 + n2)
    (hpar1 : (2 : ℤ) ∣ ((n1 : ℤ) - twoM1))
    (hpar2 : (2 : ℤ) ∣ ((n2 : ℤ) - twoM2))
    (hpar : (2 : ℤ) ∣ ((twoJ : ℤ) - twoM))
    (hm_lo : -(twoJ : ℤ) ≤ twoM - 2) (hm_hi : twoM ≤ (twoJ : ℤ))
    (hm1_lo : -(n1 : ℤ) ≤ twoM1) (hm1_hi : twoM1 ≤ (n1 : ℤ))
    (hm2_lo : -(n2 : ℤ) ≤ twoM2) (hm2_hi : twoM2 ≤ (n2 : ℤ)) :
    let q : ℂ := s ^ 2
    let a := (((twoJ : ℤ) - twoM) / 2).toNat
    let b := (((twoJ : ℤ) + twoM) / 2).toNat
    let a1 := (((n1 : ℤ) - twoM1) / 2).toNat
    let b1 := (((n1 : ℤ) + twoM1) / 2).toNat
    let a2 := (((n2 : ℤ) - twoM2) / 2).toNat
    let b2 := (((n2 : ℤ) + twoM2) / 2).toNat
    Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
        uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) =
      s ^ ((twoM2 : ℂ) / 2) *
          Complex.sqrt (qNumber s ((b1 : ℤ) + 1) * qNumber s (a1 : ℤ)) *
          uqSl2QCG q s n1 n2 twoJ (twoM1 + 2) twoM2 twoM +
        s ^ (-(twoM1 : ℂ) / 2) *
          Complex.sqrt (qNumber s ((b2 : ℤ) + 1) * qNumber s (a2 : ℤ)) *
          uqSl2QCG q s n1 n2 twoJ twoM1 (twoM2 + 2) twoM := by
  have htri1' : (n2 : ℤ) - n1 ≤ twoJ := by cases abs_cases ((n1 : ℤ) - n2) <;> omega
  intro q a b a1 b1 a2 b2
  have hs0_c : s ≠ 0 := hs.ne_zero
  have hs_max : PosQParam s (max twoJ (n1 + n2) + 1) := by
    rwa [max_eq_right htri2]
  have hparL : (2 : ℤ) ∣ ((twoJ : ℤ) - (twoM - 2)) := by
    rw [show (twoJ : ℤ) - (twoM - 2) = (twoJ : ℤ) - twoM + 2 by ring]
    exact dvd_add hpar (dvd_refl 2)
  have hvalidL : IsValidSl2QCGArgs n1 n2 twoJ twoM1 twoM2 (twoM - 2) :=
    ⟨hsum, htri1, htri2, hm1_lo, hm1_hi, hm2_lo, hm2_hi, hm_lo, by omega, hpar1, hpar2, hparL⟩
  rw [uqSl2QCG_def, ite_eq_left_iff.mpr fun h ↦ absurd hvalidL h]
  have h2j_sub : (twoJ : ℤ) - twoM = 2 * (a : ℤ) := by dsimp [a]; clear hs; omega
  have h2j_add : (twoJ : ℤ) + twoM = 2 * (b : ℤ) := by dsimp [b]; clear hs; omega
  have hn1_sub : (n1 : ℤ) - twoM1 = 2 * (a1 : ℤ) := by dsimp [a1]; clear hs; omega
  have hn1_add : (n1 : ℤ) + twoM1 = 2 * (b1 : ℤ) := by dsimp [b1]; clear hs; omega
  have hn2_sub : (n2 : ℤ) - twoM2 = 2 * (a2 : ℤ) := by dsimp [a2]; clear hs; omega
  have hn2_add : (n2 : ℤ) + twoM2 = 2 * (b2 : ℤ) := by dsimp [b2]; clear hs; omega
  have hb_pos : 1 ≤ b := by clear hs; omega
  have haN : a + 1 ≤ n1 + n2 + 1 := by clear hs; omega
  have hn1N : n1 ≤ n1 + n2 + 1 := by omega
  have hdN : (((n2 : ℤ) + twoJ - twoM1) / 2).toNat ≤ n1 + n2 + 1 := by clear hs; omega
  have heN : (((n2 : ℤ) - twoJ + twoM1) / 2 + ((a + 1 : ℕ) : ℤ)).toNat ≤ n1 + n2 + 1 := by
    clear hs; omega
  have hd_nonneg : 0 ≤ ((n2 : ℤ) + twoJ - twoM1) / 2 := by clear hs; omega
  have hb1_nonneg : 0 ≤ ((n1 : ℤ) + twoM1) / 2 := by clear hs; omega
  have hsumL : uqSl2QCGSum s n1 n2 twoJ twoM1 (twoM - 2) =
      ∑ k ∈ Finset.range (a + 2), qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k := by
    apply uqSl2QCGSum_eq_range s n1 n2 twoJ twoM1 (twoM - 2) (a + 2)
      (by clear hs; omega) (by clear hs; omega) (by clear hs; omega) _ hb1_nonneg
      ⟨((twoJ : ℤ) - n2 - twoM1) / 2, by clear hs; omega⟩
    have : ((twoJ : ℤ) - (twoM - 2)) / 2 = (a : ℤ) + 1 := by clear hs; omega
    have : ((n2 : ℤ) + twoJ - twoM1) / 2 = (a : ℤ) + (b2 : ℤ) + 1 := by clear hs; omega
    clear hs; omega
  have hterm1 :
      s ^ ((twoM2 : ℂ) / 2) *
          Complex.sqrt (qNumber s ((b1 : ℤ) + 1) * qNumber s (a1 : ℤ)) *
          uqSl2QCG q s n1 n2 twoJ (twoM1 + 2) twoM2 twoM =
        (Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
          uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) /
          qNumber s ((a : ℤ) + 1)) *
          ∑ k ∈ Finset.range (a + 2),
            (if k = 0 then 0 else
              -s ^ twoM * qcgSummandZ s n1 n2 twoJ (twoM1 + 2) twoM (k - 1)) := by
    rcases eq_or_lt_of_le hm1_hi with rfl | hm1_lt
    · have ha1_zero : a1 = 0 := by clear hs; omega
      have hnotv : ¬ IsValidSl2QCGArgs n1 n2 twoJ ((n1 : ℤ) + 2) twoM2 twoM := fun h ↦ by
        rcases h with ⟨_, _, _, _, hle, _⟩; omega
      rw [uqSl2QCG_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnotv, ha1_zero]
      simp only [Nat.cast_zero, qNumber_zero, mul_zero, Complex.sqrt_zero]
      have hzero_sum :
          (∑ k ∈ Finset.range (a + 2),
            (if k = 0 then 0 else
              -s ^ twoM *
                qcgSummandZ s n1 n2 twoJ ((n1 : ℤ) + 2) twoM (k - 1))) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk0
        · rfl
        · dsimp only [qcgSummandZ]
          have hz5 : ((n1 : ℤ) - ((n1 : ℤ) + 2)) / 2 - ((k - 1 : ℕ) : ℤ) < 0 := by
            clear hs; omega
          rw [qFactZ_of_neg s hz5]; simp
      rw [hzero_sum, mul_zero]
    · have hvalid1 : IsValidSl2QCGArgs n1 n2 twoJ (twoM1 + 2) twoM2 twoM :=
        ⟨by omega, htri1, htri2, by omega, by omega, hm2_lo, hm2_hi, by omega, hm_hi,
          ⟨((n1 : ℤ) - twoM1) / 2 - 1, by omega⟩, hpar2, hpar⟩
      rw [uqSl2QCG_def, ite_eq_left_iff.mpr fun h ↦ absurd hvalid1 h]
      have hb1_1_nonneg : 0 ≤ ((n1 : ℤ) + (twoM1 + 2)) / 2 := by clear hs; omega
      have hsum1 : uqSl2QCGSum s n1 n2 twoJ (twoM1 + 2) twoM =
          ∑ k ∈ Finset.range (a + 2),
            (if k = 0 then 0 else qcgSummandZ s n1 n2 twoJ (twoM1 + 2) twoM (k - 1)) := by
        rw [uqSl2QCGSum_eq_range s n1 n2 twoJ (twoM1 + 2) twoM (a + 1)
          (by clear hs; omega) (by clear hs; omega) (by clear hs; omega) _ hb1_1_nonneg
          ⟨((twoJ : ℤ) - n2 - (twoM1 + 2)) / 2, by clear hs; omega⟩,
          Finset.sum_range_succ' _ (a + 1)]
        · simp
        · have : ((n2 : ℤ) + twoJ - (twoM1 + 2)) / 2 = (a : ℤ) + (b2 : ℤ) := by clear hs; omega
          clear hs; omega
      rw [hsum1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk0
      · simp
      · have hpref1 := uqSl2QCGPrefactor_lowering_left n1 n2 twoJ a b a1 b1 a2 b2 hs_max
          twoM1 twoM2 twoM hsum h2j_sub h2j_add hn1_sub hn1_add hn2_sub hn2_add
          (by clear hs; omega) hb_pos
        calc s ^ ((twoM2 : ℂ) / 2) *
              Complex.sqrt (qNumber s ((b1 : ℤ) + 1) * qNumber s (a1 : ℤ)) *
              (uqSl2QCGPrefactor q s n1 n2 twoJ (twoM1 + 2) twoM2 twoM *
                qcgSummandZ s n1 n2 twoJ (twoM1 + 2) twoM (k - 1))
            = (s ^ ((twoM2 : ℂ) / 2) *
                Complex.sqrt (qNumber s ((b1 : ℤ) + 1) * qNumber s (a1 : ℤ)) *
                uqSl2QCGPrefactor q s n1 n2 twoJ (twoM1 + 2) twoM2 twoM) *
                qcgSummandZ s n1 n2 twoJ (twoM1 + 2) twoM (k - 1) := by ring
          _ = _ := by dsimp only [q] at *; rw [hpref1]; ring
  have hterm2 :
      s ^ (-(twoM1 : ℂ) / 2) *
          Complex.sqrt (qNumber s ((b2 : ℤ) + 1) * qNumber s (a2 : ℤ)) *
          uqSl2QCG q s n1 n2 twoJ twoM1 (twoM2 + 2) twoM =
        (Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
          uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) /
          qNumber s ((a : ℤ) + 1)) *
          ∑ k ∈ Finset.range (a + 2), qcgSummandZ s n1 n2 twoJ twoM1 twoM k := by
    rcases eq_or_lt_of_le hm2_hi with rfl | hm2_lt
    · have ha2_zero : a2 = 0 := by clear hs; omega
      have hnotv : ¬ IsValidSl2QCGArgs n1 n2 twoJ twoM1 ((n2 : ℤ) + 2) twoM := fun h ↦ by
        rcases h with ⟨_, _, _, _, _, _, hle, _⟩; omega
      rw [uqSl2QCG_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnotv, ha2_zero]
      simp only [Nat.cast_zero, qNumber_zero, mul_zero, Complex.sqrt_zero]
      have hzero_sum :
          (∑ k ∈ Finset.range (a + 2), qcgSummandZ s n1 n2 twoJ twoM1 twoM k) = 0 := by
        have ha_eq : ((twoJ : ℤ) - twoM) / 2 = (a : ℤ) := by clear hs; omega
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_lt : k < a + 2 := Finset.mem_range.mp hk
        dsimp only [qcgSummandZ]
        rcases le_or_gt k a with hka | hka
        · have hz4 : ((n2 : ℤ) - twoJ + twoM1) / 2 + k < 0 := by clear hs; omega
          rw [qFactZ_of_neg s hz4]; simp
        · have hz_aR : ((twoJ : ℤ) - twoM) / 2 - k < 0 := by clear hs; omega
          rw [qFactZ_of_neg s hz_aR]; simp
      rw [hzero_sum, mul_zero]
    · have hvalid2 : IsValidSl2QCGArgs n1 n2 twoJ twoM1 (twoM2 + 2) twoM :=
        ⟨by omega, htri1, htri2, hm1_lo, hm1_hi, by omega, by omega, by omega, hm_hi,
          hpar1, ⟨((n2 : ℤ) - twoM2) / 2 - 1, by omega⟩, hpar⟩
      rw [uqSl2QCG_def, ite_eq_left_iff.mpr fun h ↦ absurd hvalid2 h]
      rw [uqSl2QCGSum_eq_range s n1 n2 twoJ twoM1 twoM (a + 2)
        (by clear hs; omega) (by clear hs; omega) (by clear hs; omega) _ hb1_nonneg
        ⟨((twoJ : ℤ) - n2 - twoM1) / 2, by clear hs; omega⟩,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpref2 := uqSl2QCGPrefactor_lowering_right n1 n2 twoJ a b a1 b1 a2 b2 hs_max
          twoM1 twoM2 twoM h2j_sub h2j_add hn1_sub hn1_add hn2_sub hn2_add
          (by clear hs; omega) hb_pos
        calc s ^ (-(twoM1 : ℂ) / 2) *
              Complex.sqrt (qNumber s ((b2 : ℤ) + 1) * qNumber s (a2 : ℤ)) *
              (uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 (twoM2 + 2) twoM *
                qcgSummandZ s n1 n2 twoJ twoM1 twoM k)
            = (s ^ (-(twoM1 : ℂ) / 2) *
                Complex.sqrt (qNumber s ((b2 : ℤ) + 1) * qNumber s (a2 : ℤ)) *
                uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 (twoM2 + 2) twoM) *
                qcgSummandZ s n1 n2 twoJ twoM1 twoM k := by ring
          _ = _ := by dsimp only [q] at *; rw [hpref2]
      · have : ((n2 : ℤ) + twoJ - twoM1) / 2 = (a : ℤ) + (b2 : ℤ) + 1 := by clear hs; omega
        clear hs; omega
  have hne_qa1 : qNumber s ((a : ℤ) + 1) ≠ 0 := by
    rw [← Nat.cast_succ a]
    exact hs.qNumber_ne_zero (Nat.succ_pos a) haN
  have hlhs_adj :
      Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
        (uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) *
          ∑ k ∈ Finset.range (a + 2), qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k) =
      (Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
        uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) /
        qNumber s ((a : ℤ) + 1)) *
        ∑ k ∈ Finset.range (a + 2),
          qNumber s ((a : ℤ) + 1) * qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k := by
    calc Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
          (uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) *
            ∑ k ∈ Finset.range (a + 2), qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k)
        = (Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
            uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2)) *
            ∑ k ∈ Finset.range (a + 2), qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k := by
          ring
      _ = ((Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
            uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2)) *
            qNumber s ((a : ℤ) + 1) / qNumber s ((a : ℤ) + 1)) *
            ∑ k ∈ Finset.range (a + 2), qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k := by
          rw [mul_div_cancel_right₀ _ hne_qa1]
      _ = (Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
            uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) /
            qNumber s ((a : ℤ) + 1)) *
            (qNumber s ((a : ℤ) + 1) *
              ∑ k ∈ Finset.range (a + 2), qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k) := by
          ring
      _ = (Complex.sqrt (qNumber s (b : ℤ) * qNumber s ((a : ℤ) + 1)) *
            uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 (twoM - 2) /
            qNumber s ((a : ℤ) + 1)) *
            ∑ k ∈ Finset.range (a + 2),
              qNumber s ((a : ℤ) + 1) *
                qcgSummandZ s n1 n2 twoJ twoM1 (twoM - 2) k := by
          rw [Finset.mul_sum]
  rw [hsumL, hlhs_adj, hterm1, hterm2, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk_lt : k < a + 2 := Finset.mem_range.mp hk
  exact (qcgSummandZ_lowering_step hs n1 n2 twoJ a b1 twoM1 twoM
    h2j_sub hn1_add haN hn1N hdN heN k hk_lt).symm

end Papers.arxiv_2304_01738
