module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kızıldere Mutlu, Maohua Le, Gökhan
   Soydan, "An elementary approach to the generalized Ramanujan-Nagell equation",
   arXiv:2301.05431, https://arxiv.org/abs/2301.05431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_05431/README.md.
-/

public import Papers.arxiv_2301_05431.Defs

import Papers.arxiv_2301_05431.PolyBounds
import Papers.arxiv_2301_05431.PolyEquations
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Oddness of the Exponent `z` for `y ∈ {3, 5}` (Lemma 2.4) for `arXiv:2301.05431`

This module formalizes Lemma 2.4 of the paper, proving that any positive
integer solution `(x, y, z)` to $x^2 + (2k - 1)^y = k^z$ with $k > 1$ and $y \in \{3, 5\}$
must have odd $z$, closing the small-$k$ gap in `main.tex:305` for $y = 5$.

## Main declarations

- `Papers.arxiv_2301_05431.lemma2_4`: if `1 < k`, `IsSol k x y z`, and `y = 3 ∨ y = 5`, then
  `Odd z`.
- `Papers.arxiv_2301_05431.not_even_z_of_isSol`,
  `Papers.arxiv_2301_05431.two_not_dvd_z_of_isSol`: equivalent parity forms `¬ Even z` and
  `¬ 2 ∣ z`.

## Source correspondence

- `main.tex` lines 256–307 (,
  –).
-/

public section

namespace Papers.arxiv_2301_05431

section Helpers

private lemma coprime_self_two_mul_sub_one {k : ℕ} (hk : 1 < k) :
    Nat.Coprime k (2 * k - 1) := by
  refine Nat.coprime_of_dvd' fun p hp hpk hp2k ↦ ?_
  have hdvd1 : p ∣ 2 * k - (2 * k - 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hpk 2) hp2k
  have heq1 : 2 * k - (2 * k - 1) = 1 := by omega
  rw [heq1] at hdvd1
  exact hdvd1

private lemma odd_two_mul_sub_one {k : ℕ} (hk : 1 < k) : Odd (2 * k - 1) :=
  ⟨k - 1, by omega⟩

private lemma int_odd_pow_nonpos {a : ℤ} {n : ℕ} (hn : Odd n) (ha : a ≤ 0) : a ^ n ≤ 0 := by
  rcases hn with ⟨m, rfl⟩
  rw [pow_add, pow_one, mul_comm 2 m, pow_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ha

private lemma factor_pow_sub_sq {k x y m : ℕ} (hk : 1 < k) (hx : 0 < x)
    (hy : Odd y) (hy_pos : 0 < y) (heq : x ^ 2 + (2 * k - 1) ^ y = k ^ (2 * m)) :
    ∃ f g : ℕ, 0 < g ∧ g < f ∧ f * g = 2 * k - 1 ∧ Nat.Coprime f g ∧ Odd (f * g) ∧
      2 * k ^ m = f ^ y + g ^ y := by
  have hsq_eq : k ^ (2 * m) = (k ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
  have hpow_pos : 0 < (2 * k - 1) ^ y := pow_pos (by omega) y
  have hx_sq_lt : x ^ 2 < (k ^ m) ^ 2 := by omega
  have hx_lt : x < k ^ m := lt_of_pow_lt_pow_left' 2 hx_sq_lt
  set A : ℕ := k ^ m + x
  set B : ℕ := k ^ m - x
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hBA : B < A := by dsimp only [A, B]; omega
  have hsum : A + B = 2 * k ^ m := by dsimp only [A, B]; omega
  have hmul : A * B = (2 * k - 1) ^ y := by
    have heq' : x ^ 2 + (2 * k - 1) ^ y = (k ^ m) ^ 2 := by rw [← hsq_eq]; exact heq
    have hmul_z : (A : ℤ) * (B : ℤ) = ((2 * k - 1 : ℕ) : ℤ) ^ y := by
      dsimp only [A, B]
      have hz : ((x ^ 2 + (2 * k - 1) ^ y : ℕ) : ℤ) = (((k ^ m) ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast heq'
      zify [le_of_lt hx_lt, show 1 ≤ 2 * k by omega] at hz ⊢
      nlinarith
    exact_mod_cast hmul_z
  have hcop_k : Nat.Coprime k (2 * k - 1) := coprime_self_two_mul_sub_one hk
  have hodd_d : Odd (2 * k - 1) := odd_two_mul_sub_one hk
  have hcop_AB : Nat.Coprime A B := by
    refine Nat.coprime_of_dvd' fun p hp hpA hpB ↦ ?_
    have hp_sum : p ∣ 2 * k ^ m := hsum ▸ dvd_add hpA hpB
    have hp_prod : p ∣ (2 * k - 1) ^ y := hmul ▸ dvd_mul_of_dvd_left hpA B
    have hp_d : p ∣ 2 * k - 1 := hp.dvd_of_dvd_pow hp_prod
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd_d) (even_iff_two_dvd.mpr hp_d)
    have hp_km : p ∣ k ^ m := by
      rcases (Nat.Prime.dvd_mul hp).mp hp_sum with hp2 | hpkm
      · have : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
        exact absurd this hp_ne2
      · exact hpkm
    have hp_k : p ∣ k := hp.dvd_of_dvd_pow hp_km
    exact hcop_k ▸ Nat.dvd_gcd hp_k hp_d
  have hcop_z : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_AB
  have hmul_z : (A : ℤ) * (B : ℤ) = ((2 * k - 1 : ℕ) : ℤ) ^ y := by exact_mod_cast hmul
  obtain ⟨⟨fz, hfz⟩, ⟨gz, hgz⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop_z hy hmul_z
  have hfz_pos : 0 < fz := by
    by_contra hle
    have hpow_le := int_odd_pow_nonpos hy (not_lt.mp hle)
    have hA_pos : (0 : ℤ) < (A : ℤ) := by positivity
    linarith
  have hgz_pos : 0 < gz := by
    by_contra hle
    have hpow_le := int_odd_pow_nonpos hy (not_lt.mp hle)
    have hB_pos_z : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB_pos
    linarith
  set f : ℕ := fz.toNat
  set g : ℕ := gz.toNat
  have hf_eq : A = f ^ y := by
    have hz : (A : ℤ) = ((f ^ y : ℕ) : ℤ) := by
      rw [hfz]
      push_cast
      rw [Int.toNat_of_nonneg hfz_pos.le]
    exact_mod_cast hz
  have hg_eq : B = g ^ y := by
    have hz : (B : ℤ) = ((g ^ y : ℕ) : ℤ) := by
      rw [hgz]
      push_cast
      rw [Int.toNat_of_nonneg hgz_pos.le]
    exact_mod_cast hz
  have hg_pos : 0 < g := by
    by_contra h0
    have : g = 0 := by omega
    rw [this, zero_pow hy_pos.ne'] at hg_eq
    omega
  have hg_lt_f : g < f := by
    apply lt_of_pow_lt_pow_left' y
    rw [← hg_eq, ← hf_eq]
    exact hBA
  have hfg_mul : f * g = 2 * k - 1 := by
    apply Nat.pow_left_injective hy_pos.ne'
    dsimp only
    rw [mul_pow, ← hf_eq, ← hg_eq, hmul]
  have hcop_fg : Nat.Coprime f g :=
    (hcop_AB.coprime_dvd_left (hf_eq ▸ dvd_pow_self f hy_pos.ne')).coprime_dvd_right
      (hg_eq ▸ dvd_pow_self g hy_pos.ne')
  refine ⟨f, g, hg_pos, hg_lt_f, hfg_mul, hcop_fg, hfg_mul ▸ hodd_d, ?_⟩
  rw [← hsum, hf_eq, hg_eq]

private lemma lemma2_4_y3 {k x z : ℕ} (hk : 1 < k) (hsol : IsSol k x 3 z) (hz : 2 ∣ z) :
    False := by
  rcases (isSol_iff_nat hk).mp hsol with ⟨hx, _, _, heq⟩
  rcases hz with ⟨m, rfl⟩
  have hpow_gt : k ^ 2 < (2 * k - 1) ^ 3 := by
    obtain ⟨r, hr⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    subst hr
    zify [show 1 ≤ 2 * (r + 2) by omega]
    have hid :
        (2 * ((r : ℤ) + 2) - 1) ^ 3 - ((r : ℤ) + 2) ^ 2 =
          8 * (r : ℤ) ^ 3 + 35 * (r : ℤ) ^ 2 + 50 * (r : ℤ) + 23 := by ring
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have h3 : 0 ≤ (r : ℤ) ^ 3 := pow_nonneg hr0 3
    have h2 : 0 ≤ (r : ℤ) ^ 2 := sq_nonneg (r : ℤ)
    linarith
  have hm_gt1 : 1 < m := by
    have hlt_pow : k ^ 2 < k ^ (2 * m) := by omega
    have hlt_exp : 2 < 2 * m := (Nat.pow_lt_pow_iff_right hk).mp hlt_pow
    omega
  obtain ⟨f, g, hg_pos, hg_lt_f, hfg_mul, _, _, hsum⟩ :=
    factor_pow_sub_sq hk hx (by decide) (by decide) heq
  have hle_lem21 : f ^ 3 + g ^ 3 ≤ (2 * k - 1) ^ 3 + 1 := by
    have ha : (1 : ℝ) < (((2 * k - 1 : ℕ) : ℝ) ^ 3) := by
      have hk3 : (3 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 ≤ 2 * k - 1 by omega)
      have hk9 : (9 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith
    have ht_ge1 : (1 : ℝ) ≤ (g : ℝ) ^ 3 := by
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      exact one_le_pow₀ hg1
    have hgsq : g ^ 2 < 2 * k - 1 := by
      rw [← hfg_mul]
      calc g ^ 2 = g * g := sq g
        _ < f * g := Nat.mul_lt_mul_of_pos_right hg_lt_f hg_pos
    have ht_lt_sqrt : (g : ℝ) ^ 3 < Real.sqrt (((2 * k - 1 : ℕ) : ℝ) ^ 3) := by
      apply Real.lt_sqrt_of_sq_lt
      have hsq_nat : (g ^ 3) ^ 2 < (2 * k - 1) ^ 3 := by
        calc (g ^ 3) ^ 2 = (g ^ 2) ^ 3 := by ring
          _ < (2 * k - 1) ^ 3 := Nat.pow_lt_pow_left hgsq (by decide)
      exact_mod_cast hsq_nat
    have hbound := lemma2_1_le_one_add ha ht_ge1 ht_lt_sqrt
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hfg_r : (f : ℝ) * (g : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast hfg_mul
    have hdiv : (((2 * k - 1 : ℕ) : ℝ) ^ 3) / (g : ℝ) ^ 3 = (f : ℝ) ^ 3 := by
      rw [← hfg_r, mul_pow]
      field_simp [hg_ne]
    rw [hdiv] at hbound
    have hsum_r : (f : ℝ) ^ 3 + (g : ℝ) ^ 3 ≤ ((2 * k - 1 : ℕ) : ℝ) ^ 3 + 1 := by linarith
    exact_mod_cast hsum_r
  have hlt_pow4 : (2 * k - 1) ^ 3 + 1 < 2 * k ^ 4 := by
    obtain ⟨r, hr⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    subst hr
    zify [show 1 ≤ 2 * (r + 2) by omega]
    have hid :
        2 * ((r : ℤ) + 2) ^ 4 - ((2 * ((r : ℤ) + 2) - 1) ^ 3 + 1) =
          2 * (r : ℤ) ^ 4 + 8 * (r : ℤ) ^ 3 + 12 * (r : ℤ) ^ 2 + 10 * (r : ℤ) + 4 := by ring
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have h4 : 0 ≤ (r : ℤ) ^ 4 := pow_nonneg hr0 4
    have h3 : 0 ≤ (r : ℤ) ^ 3 := pow_nonneg hr0 3
    have h2 : 0 ≤ (r : ℤ) ^ 2 := sq_nonneg (r : ℤ)
    linarith
  have hm_lt4 : m < 4 := by
    have hlt_km : k ^ m < k ^ 4 := by omega
    exact (Nat.pow_lt_pow_iff_right hk).mp hlt_km
  have hm_cases : m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl
  · refine eq2_15_no_sol (X := x) (Y := k) hx (by omega) ?_
    have hz : ((x ^ 2 + (2 * k - 1) ^ 3 : ℕ) : ℤ) = ((k ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast heq
    zify [show 1 ≤ 2 * k by omega] at hz
    have hid :
        (k : ℤ) ^ 4 - (2 * (k : ℤ) - 1) ^ 3 =
          (k : ℤ) ^ 4 - 8 * (k : ℤ) ^ 3 + 12 * (k : ℤ) ^ 2 - 6 * (k : ℤ) + 1 := by ring
    linarith
  · refine eq2_16_no_sol (X := x) (Y := k) hx (by omega) ?_
    have hz : ((x ^ 2 + (2 * k - 1) ^ 3 : ℕ) : ℤ) = ((k ^ 6 : ℕ) : ℤ) := by
      exact_mod_cast heq
    zify [show 1 ≤ 2 * k by omega] at hz
    have hid :
        (k : ℤ) ^ 6 - (2 * (k : ℤ) - 1) ^ 3 =
          (k : ℤ) ^ 6 - 8 * (k : ℤ) ^ 3 + 12 * (k : ℤ) ^ 2 - 6 * (k : ℤ) + 1 := by ring
    linarith

private lemma lemma2_4_y5 {k x z : ℕ} (hk : 1 < k) (hsol : IsSol k x 5 z) (hz : 2 ∣ z) :
    False := by
  rcases (isSol_iff_nat hk).mp hsol with ⟨hx, _, _, heq⟩
  rcases hz with ⟨m, rfl⟩
  have hpow_gt : k ^ 4 < (2 * k - 1) ^ 5 := by
    have hlt1 : k < 2 * k - 1 := by omega
    have h4 : k ^ 4 < (2 * k - 1) ^ 4 := Nat.pow_lt_pow_left hlt1 (by decide)
    have h5 : (2 * k - 1) ^ 4 ≤ (2 * k - 1) ^ 5 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hm_ge3 : 3 ≤ m := by
    have hlt_pow : k ^ 4 < k ^ (2 * m) := by omega
    have hlt_exp : 4 < 2 * m := (Nat.pow_lt_pow_iff_right hk).mp hlt_pow
    omega
  obtain ⟨f, g, hg_pos, hg_lt_f, hfg_mul, _, hodd_fg, hsum⟩ :=
    factor_pow_sub_sq hk hx (by decide) (by decide) heq
  by_cases hg1 : g = 1
  · subst hg1
    rw [mul_one] at hfg_mul
    subst hfg_mul
    have hz_eq : (2 * (k : ℤ) ^ m) =
        2 * (k : ℤ) * (16 * (k : ℤ) ^ 4 - 40 * (k : ℤ) ^ 3 + 40 * (k : ℤ) ^ 2 -
          20 * (k : ℤ) + 5) := by
      have hnat : ((2 * k ^ m : ℕ) : ℤ) = (((2 * k - 1) ^ 5 + 1 ^ 5 : ℕ) : ℤ) := by
        exact_mod_cast hsum
      zify [show 1 ≤ 2 * k by omega] at hnat
      rw [hnat]
      ring
    have hpow_split : (k : ℤ) ^ m = (k : ℤ) * ((k : ℤ) ^ 2 * (k : ℤ) ^ (m - 3)) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have hdiv5_eq :
        (k : ℤ) * ((k : ℤ) * (k : ℤ) ^ (m - 3) -
          (16 * (k : ℤ) ^ 3 - 40 * (k : ℤ) ^ 2 + 40 * (k : ℤ) - 20)) = 5 := by
      have hcancel : (k : ℤ) ^ m =
          (k : ℤ) * (16 * (k : ℤ) ^ 4 - 40 * (k : ℤ) ^ 3 + 40 * (k : ℤ) ^ 2 -
            20 * (k : ℤ) + 5) := by
        rw [mul_assoc] at hz_eq
        exact mul_left_cancel₀ (by norm_num) hz_eq
      rw [hpow_split] at hcancel
      have hcancel' := mul_left_cancel₀ (show (k : ℤ) ≠ 0 by positivity) hcancel
      have hid :
          (k : ℤ) * ((k : ℤ) * (k : ℤ) ^ (m - 3) -
              (16 * (k : ℤ) ^ 3 - 40 * (k : ℤ) ^ 2 + 40 * (k : ℤ) - 20)) =
            (k : ℤ) ^ 2 * (k : ℤ) ^ (m - 3) -
              (16 * (k : ℤ) ^ 4 - 40 * (k : ℤ) ^ 3 + 40 * (k : ℤ) ^ 2 - 20 * (k : ℤ)) := by
        ring
      rw [hid]
      linarith
    have hk_dvd5 : k ∣ 5 := by
      exact Int.ofNat_dvd.mp ⟨(k : ℤ) * (k : ℤ) ^ (m - 3) -
        (16 * (k : ℤ) ^ 3 - 40 * (k : ℤ) ^ 2 + 40 * (k : ℤ) - 20), hdiv5_eq.symm⟩
    have hk_le5 : k ≤ 5 := Nat.le_of_dvd (by decide) hk_dvd5
    have hk5 : k = 5 := by
      interval_cases k <;> omega
    subst hk5
    have hmod_eq : 2 * 5 ^ m = 59050 := by
      simpa using hsum
    have hdvd125 : 5 ^ 3 ∣ 5 ^ m := Nat.pow_dvd_pow 5 hm_ge3
    have hdvd250 : 250 ∣ 59050 := by
      rw [← hmod_eq]
      exact Nat.mul_dvd_mul_left 2 hdvd125
    exact absurd hdvd250 (by decide)
  · have hodd_g : Odd g := (Nat.odd_mul.mp hodd_fg).2
    have hg_ge3 : 3 ≤ g := by
      rcases hodd_g with ⟨t, rfl⟩
      omega
    have hf_lt_k : f < k := by
      have h3f : 3 * f ≤ f * g := by nlinarith
      omega
    have hg_lt_k : g < k := lt_trans hg_lt_f hf_lt_k
    have hf5 : f ^ 5 < k ^ 5 := Nat.pow_lt_pow_left hf_lt_k (by decide)
    have hg5 : g ^ 5 < k ^ 5 := Nat.pow_lt_pow_left hg_lt_k (by decide)
    have hm_lt5 : m < 5 := by
      have hlt_km : k ^ m < k ^ 5 := by omega
      exact (Nat.pow_lt_pow_iff_right hk).mp hlt_km
    have hm_cases : m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl
    · refine eq2_17_no_sol (X := x) (Y := k) hx (by omega) ?_
      have hz : ((x ^ 2 + (2 * k - 1) ^ 5 : ℕ) : ℤ) = ((k ^ 6 : ℕ) : ℤ) := by
        exact_mod_cast heq
      zify [show 1 ≤ 2 * k by omega] at hz
      have hid :
          (k : ℤ) ^ 6 - (2 * (k : ℤ) - 1) ^ 5 =
            (k : ℤ) ^ 6 - 32 * (k : ℤ) ^ 5 + 80 * (k : ℤ) ^ 4 - 80 * (k : ℤ) ^ 3 +
              40 * (k : ℤ) ^ 2 - 10 * (k : ℤ) + 1 := by ring
      linarith
    · refine eq2_18_no_sol (X := x) (Y := k) hx (by omega) ?_
      have hz : ((x ^ 2 + (2 * k - 1) ^ 5 : ℕ) : ℤ) = ((k ^ 8 : ℕ) : ℤ) := by
        exact_mod_cast heq
      zify [show 1 ≤ 2 * k by omega] at hz
      have hid :
          (k : ℤ) ^ 8 - (2 * (k : ℤ) - 1) ^ 5 =
            (k : ℤ) ^ 8 - 32 * (k : ℤ) ^ 5 + 80 * (k : ℤ) ^ 4 - 80 * (k : ℤ) ^ 3 +
              40 * (k : ℤ) ^ 2 - 10 * (k : ℤ) + 1 := by ring
      linarith

end Helpers

section Main

/-- Lemma 2.4 (`lem.2.4`): if `(x, y, z)` is a positive integer solution of
$x^2 + (2k - 1)^y = k^z$ with `k > 1` and `y ∈ {3, 5}`, then `z` is odd. -/
theorem lemma2_4 {k x y z : ℕ} (hk : 1 < k) (hsol : IsSol k x y z) (hy : y = 3 ∨ y = 5) :
    Odd z := by
  by_contra hnot
  have hdvd : 2 ∣ z := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
  rcases hy with rfl | rfl
  · exact lemma2_4_y3 hk hsol hdvd
  · exact lemma2_4_y5 hk hsol hdvd

/-- Parity corollary of `lemma2_4`: `¬ Even z`. -/
theorem not_even_z_of_isSol {k x y z : ℕ} (hk : 1 < k) (hsol : IsSol k x y z)
    (hy : y = 3 ∨ y = 5) : ¬ Even z :=
  Nat.not_even_iff_odd.mpr (lemma2_4 hk hsol hy)

/-- Divisibility corollary of `lemma2_4`: `¬ 2 ∣ z` (`2 ∤ z`). -/
theorem two_not_dvd_z_of_isSol {k x y z : ℕ} (hk : 1 < k) (hsol : IsSol k x y z)
    (hy : y = 3 ∨ y = 5) : ¬ 2 ∣ z :=
  fun hdvd ↦ not_even_z_of_isSol hk hsol hy (even_iff_two_dvd.mpr hdvd)

end Main

end Papers.arxiv_2301_05431
