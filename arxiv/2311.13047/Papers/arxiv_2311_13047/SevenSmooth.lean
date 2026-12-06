module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs

import Mathlib.Tactic
import Papers.arxiv_2311_13047.UpperBoundN

/-!
# Certified 7-Smooth Search for $2 \le k \le 58$ and $k + 1 \le n \le 620$

This module performs the complete certified finite search over $2 \le k \le 58$ and
$k + 1 \le n \le 620$ for $7$-smooth $k$-generalized Lucas numbers $L_n^{(k)}$, using a
certified two-stack sliding-window recurrence matching `genLucasNat k n` and a sound prime-stripping
checker `isSevenSmoothNat`.

## Main declarations

- `Papers.arxiv_2311_13047.pow_two_three_five_seven_inj`: uniqueness of prime exponents in
  $2^a 3^b 5^c 7^d$.
- `Papers.arxiv_2311_13047.seven_smooth_solutions_small_k`: complete classification of all
  $(k, n)$ with $2 \le k \le 58$, $k + 1 \le n \le 620$, and $P(L_n^{(k)}) \le 7$.
- `Papers.arxiv_2311_13047.seven_smooth_iff_small_k`: exact equivalence giving all $10$
  solutions with their exponents $L_n^{(k)} = 2^a 3^b 5^c 7^d$.
- `Papers.arxiv_2311_13047.genLucasNat_seven_smooth_of_le`: uniqueness of the $7$-smooth
  factorization $L_n^{(k)} = 3 \cdot 2^{n - 2}$ in the initial range $2 \le n \le k$.

## Source correspondence

- Section 4 (`2 ≤ k ≤ 58`, `k + 1 ≤ n ≤ 620`, Theorem 1.2 finite search):
  `seven_smooth_solutions_small_k`, `seven_smooth_iff_small_k`, `genLucasNat_seven_smooth_of_le`.
-/

public section

namespace Papers.arxiv_2311_13047

/-! ### 1. Prime-Exponent Uniqueness and 7-Smooth Representation -/

private lemma fac_pow_nd {p q e : ℕ} (hnd : ¬ p ∣ q) : (q ^ e).factorization p = 0 := by
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hnd, mul_zero]

private lemma fac_pow_self {p e : ℕ} (hp : p.Prime) : (p ^ e).factorization p = e := by
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    hp.factorization_self, mul_one]

private lemma factorization_2357 (a b c d : ℕ) :
    (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization 2 = a ∧
      (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization 3 = b ∧
      (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization 5 = c ∧
      (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization 7 = d := by
  have hmul (p : ℕ) : (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization p =
      (2 ^ a).factorization p + (3 ^ b).factorization p +
        (5 ^ c).factorization p + (7 ^ d).factorization p := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hmul,
    fac_pow_self Nat.prime_two, fac_pow_self Nat.prime_three,
    fac_pow_self Nat.prime_five, fac_pow_self Nat.prime_seven,
    fac_pow_nd (by decide : ¬ 2 ∣ 3), fac_pow_nd (by decide : ¬ 2 ∣ 5),
    fac_pow_nd (by decide : ¬ 2 ∣ 7), fac_pow_nd (by decide : ¬ 3 ∣ 2),
    fac_pow_nd (by decide : ¬ 3 ∣ 5), fac_pow_nd (by decide : ¬ 3 ∣ 7),
    fac_pow_nd (by decide : ¬ 5 ∣ 2), fac_pow_nd (by decide : ¬ 5 ∣ 3),
    fac_pow_nd (by decide : ¬ 5 ∣ 7), fac_pow_nd (by decide : ¬ 7 ∣ 2),
    fac_pow_nd (by decide : ¬ 7 ∣ 3), fac_pow_nd (by decide : ¬ 7 ∣ 5)] <;> omega

/-- Uniqueness of prime exponents in $2^a 3^b 5^c 7^d$. -/
theorem pow_two_three_five_seven_inj {a b c d a' b' c' d' : ℕ}
    (h : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d = 2 ^ a' * 3 ^ b' * 5 ^ c' * 7 ^ d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hL := factorization_2357 a b c d
  have hR := factorization_2357 a' b' c' d'
  have h2 := congrArg (fun n ↦ n.factorization 2) h
  have h3 := congrArg (fun n ↦ n.factorization 3) h
  have h5 := congrArg (fun n ↦ n.factorization 5) h
  have h7 := congrArg (fun n ↦ n.factorization 7) h
  omega

private lemma eq_pow_2357_of_lpf_le {x : ℕ} (hx : x ≠ 0)
    (hp : largestPrimeFactorNat x ≤ 7) :
    ∃ a b c d : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  refine ⟨x.factorization 2, x.factorization 3, x.factorization 5, x.factorization 7, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx]
  rw [Finsupp.prod]
  have hsub : x.factorization.support ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp_mem
    rw [Nat.support_factorization] at hp_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_le : p ≤ 7 := (primeFactors_subset_Iic_largestPrimeFactorNat x p hp_mem).trans hp
    interval_cases p <;> first | exact absurd hp_prime (by decide) | simp
  rw [Finset.prod_subset hsub]
  · simp [Finset.prod_insert, Finset.prod_singleton]; ring
  · intro p _ hp_not
    rw [Finsupp.notMem_support_iff.mp hp_not, pow_zero]

private lemma lpf_le_seven_of_eq_pow_2357 {x a b c d : ℕ}
    (hx : x = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    largestPrimeFactorNat x ≤ 7 := by
  rw [largestPrimeFactorNat_le_iff (by rw [hx]; positivity) (by decide)]
  intro p hp hd
  rw [hx] at hd
  rcases hp.dvd_mul.mp hd with h235 | h7
  · rcases hp.dvd_mul.mp h235 with h23 | h5
    · rcases hp.dvd_mul.mp h23 with h2 | h3
      · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).le.trans
          (by decide)
      · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          (hp.dvd_of_dvd_pow h3)).le.trans (by decide)
    · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h5)).le.trans
        (by decide)
  · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp (hp.dvd_of_dvd_pow h7)).le

/-! ### 2. Fast Prime-Stripping Checker and 1-Way Soundness -/

private def badModProd : ℕ :=
  11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 *
    71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 *
    137 * 139 * 149 * 151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 *
    197 * 199

private lemma coprime_badModProd_210 : Nat.Coprime badModProd 210 := by decide

private def strip2 : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    if x % 2 == 0 then
      if x % 65536 == 0 then strip2 fuel (x / 65536)
      else if x % 256 == 0 then strip2 fuel (x / 256)
      else if x % 16 == 0 then strip2 fuel (x / 16)
      else if x % 4 == 0 then strip2 fuel (x / 4)
      else x / 2
    else x

private def stripPrime (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % p == 0 then stripPrime p fuel (x / p) else x

private def isSevenSmoothNat (x : ℕ) : Bool :=
  if Nat.gcd x badModProd != 1 then false
  else
    let x1 := strip2 50 x
    let x2 := stripPrime 3 400 x1
    let x3 := stripPrime 5 270 x2
    let x4 := stripPrime 7 225 x3
    x4 == 1

private def cap2 (fuel : ℕ) : ℕ :=
  if fuel = 0 then 0
  else if fuel = 1 then 1
  else if fuel = 2 then 3
  else if fuel = 3 then 7
  else 16 * (fuel - 4) + 15

private lemma two_pow_mul_mod_eq_zero_iff {a j m : ℕ} (hm : ¬ 2 ∣ m) :
    ((2 ^ a * m) % 2 ^ j == 0) = true ↔ j ≤ a := by
  rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  have hcop : Nat.Coprime (2 ^ j) m :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm).pow_left j
  rw [hcop.dvd_mul_right, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]

private lemma two_pow_mul_div {a j m : ℕ} (hj : j ≤ a) :
    (2 ^ a * m) / 2 ^ j = 2 ^ (a - j) * m := by
  have heq : 2 ^ a * m = (2 ^ (a - j) * m) * 2 ^ j := by
    calc 2 ^ a * m = 2 ^ (a - j + j) * m := by rw [Nat.sub_add_cancel hj]
      _ = (2 ^ (a - j) * m) * 2 ^ j := by rw [pow_add]; ring
  rw [heq, Nat.mul_div_cancel _ (by positivity)]

private lemma strip2_two_pow_mul (fuel : ℕ) :
    ∀ a m : ℕ, ¬ 2 ∣ m → a ≤ cap2 fuel → strip2 fuel (2 ^ a * m) = m := by
  induction fuel with
  | zero =>
    intro a m _ ha
    have ha0 : a = 0 := by simpa [cap2] using ha
    subst ha0; simp [strip2]
  | succ fuel ih =>
    intro a m hm ha
    rcases eq_or_ne a 0 with rfl | ha0
    · have hm2 : ¬ ((m % 2 == 0) = true) := by
        simpa [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] using hm
      rw [pow_zero, one_mul, strip2, ite_eq_right hm2]
    · have h2 : ((2 ^ a * m) % 2 == 0) = true := by
        simpa [pow_one] using (two_pow_mul_mod_eq_zero_iff (j := 1) hm).mpr (by omega)
      have h16 : ((2 ^ a * m) % 65536 == 0) = true ↔ 16 ≤ a := by
        simpa [show (65536 : ℕ) = 2 ^ 16 by norm_num] using
          two_pow_mul_mod_eq_zero_iff (a := a) (j := 16) hm
      have h8 : ((2 ^ a * m) % 256 == 0) = true ↔ 8 ≤ a := by
        simpa [show (256 : ℕ) = 2 ^ 8 by norm_num] using
          two_pow_mul_mod_eq_zero_iff (a := a) (j := 8) hm
      have h4 : ((2 ^ a * m) % 16 == 0) = true ↔ 4 ≤ a := by
        simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using
          two_pow_mul_mod_eq_zero_iff (a := a) (j := 4) hm
      have h2' : ((2 ^ a * m) % 4 == 0) = true ↔ 2 ≤ a := by
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using
          two_pow_mul_mod_eq_zero_iff (a := a) (j := 2) hm
      rw [strip2, ite_eq_left h2]
      by_cases ha16 : 16 ≤ a
      · rw [ite_eq_left (h16.mpr ha16), show (65536 : ℕ) = 2 ^ 16 by norm_num,
          two_pow_mul_div ha16]
        apply ih (a - 16) m hm
        simp only [cap2] at ha ⊢; split_ifs at ha ⊢ <;> omega
      · rw [ite_eq_right (mt h16.mp ha16)]
        by_cases ha8 : 8 ≤ a
        · rw [ite_eq_left (h8.mpr ha8), show (256 : ℕ) = 2 ^ 8 by norm_num,
            two_pow_mul_div ha8]
          apply ih (a - 8) m hm
          simp only [cap2] at ha ⊢; split_ifs at ha ⊢ <;> omega
        · rw [ite_eq_right (mt h8.mp ha8)]
          by_cases ha4 : 4 ≤ a
          · rw [ite_eq_left (h4.mpr ha4), show (16 : ℕ) = 2 ^ 4 by norm_num,
              two_pow_mul_div ha4]
            apply ih (a - 4) m hm
            simp only [cap2] at ha ⊢; split_ifs at ha ⊢ <;> omega
          · rw [ite_eq_right (mt h4.mp ha4)]
            by_cases ha2 : 2 ≤ a
            · rw [ite_eq_left (h2'.mpr ha2), show (4 : ℕ) = 2 ^ 2 by norm_num,
                two_pow_mul_div ha2]
              apply ih (a - 2) m hm
              simp only [cap2] at ha ⊢; split_ifs at ha ⊢ <;> omega
            · rw [ite_eq_right (mt h2'.mp ha2)]
              have ha1 : a = 1 := by omega
              subst ha1; simp

private lemma stripPrime_pow_mul {p : ℕ} (hp : p.Prime) (fuel : ℕ) :
    ∀ b m : ℕ, ¬ p ∣ m → b ≤ fuel → stripPrime p fuel (p ^ b * m) = m := by
  induction fuel with
  | zero =>
    intro b m _ hb
    have hb0 : b = 0 := by omega
    subst hb0; simp [stripPrime]
  | succ fuel ih =>
    intro b m hm hb
    rcases b with _ | b'
    · have hnd : ¬ ((p ^ 0 * m) % p == 0) = true := by
        simpa [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] using hm
      rw [stripPrime, ite_eq_right hnd, pow_zero, one_mul]
    · have hd : ((p ^ (b' + 1) * m) % p == 0) = true := by
        rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right p _) m
      have hdiv : (p ^ (b' + 1) * m) / p = p ^ b' * m := by
        have heq : p ^ (b' + 1) * m = (p ^ b' * m) * p := by rw [pow_succ]; ring
        rw [heq, Nat.mul_div_cancel _ hp.pos]
      rw [stripPrime, ite_eq_left hd, hdiv]
      exact ih b' m hm (by omega)

private lemma pow_2_625_lt_3_400 : 2 ^ 625 < 3 ^ 400 := by
  have h2 := pow_lt_pow_left₀ (by decide : 2 ^ 25 < 3 ^ 16) (Nat.zero_le _) (by decide : 25 ≠ 0)
  rw [← pow_mul, ← pow_mul] at h2; convert h2

private lemma pow_2_625_lt_5_270 : 2 ^ 625 < 5 ^ 270 := by
  have h2 := pow_lt_pow_left₀ (by decide : 2 ^ 125 < 5 ^ 54) (Nat.zero_le _) (by decide : 5 ≠ 0)
  rw [← pow_mul, ← pow_mul] at h2; convert h2

private lemma pow_2_625_lt_7_225 : 2 ^ 625 < 7 ^ 225 := by
  have h2 := pow_lt_pow_left₀ (by decide : 2 ^ 25 < 7 ^ 9) (Nat.zero_le _) (by decide : 25 ≠ 0)
  rw [← pow_mul, ← pow_mul] at h2; convert h2

private lemma isSevenSmoothNat_of_lpf_le {x : ℕ} (hx : x ≠ 0) (hx_lt : x < 2 ^ 625)
    (hp : largestPrimeFactorNat x ≤ 7) : isSevenSmoothNat x = true := by
  obtain ⟨a, b, c, d, hx_eq⟩ := eq_pow_2357_of_lpf_le hx hp
  have hpow_le : 2 ^ a ≤ x ∧ 3 ^ b ≤ x ∧ 5 ^ c ≤ x ∧ 7 ^ d ≤ x := by
    rw [hx_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
    · calc 3 ^ b = 1 * 3 ^ b * 1 * 1 := by ring
        _ ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by gcongr <;> exact Nat.one_le_pow _ _ (by decide)
    · calc 5 ^ c = 1 * 1 * 5 ^ c * 1 := by ring
        _ ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by gcongr <;> exact Nat.one_le_pow _ _ (by decide)
    · calc 7 ^ d = 1 * 1 * 1 * 7 ^ d := by ring
        _ ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by gcongr <;> exact Nat.one_le_pow _ _ (by decide)
  have ha_lt : a < 625 := (pow_lt_pow_iff_right₀ (by decide : 1 < 2)).mp (hpow_le.1.trans_lt hx_lt)
  have hb_le : b ≤ 400 := ((pow_lt_pow_iff_right₀ (by decide : 1 < 3)).mp
    (hpow_le.2.1.trans_lt (hx_lt.trans pow_2_625_lt_3_400))).le
  have hc_le : c ≤ 270 := ((pow_lt_pow_iff_right₀ (by decide : 1 < 5)).mp
    (hpow_le.2.2.1.trans_lt (hx_lt.trans pow_2_625_lt_5_270))).le
  have hd_le : d ≤ 225 := ((pow_lt_pow_iff_right₀ (by decide : 1 < 7)).mp
    (hpow_le.2.2.2.trans_lt (hx_lt.trans pow_2_625_lt_7_225))).le
  have hgcd1 : Nat.gcd x badModProd = 1 := by
    have hc2 := coprime_badModProd_210.coprime_dvd_right (by decide : 2 ∣ 210)
    have hc3 := coprime_badModProd_210.coprime_dvd_right (by decide : 3 ∣ 210)
    have hc5 := coprime_badModProd_210.coprime_dvd_right (by decide : 5 ∣ 210)
    have hc7 := coprime_badModProd_210.coprime_dvd_right (by decide : 7 ∣ 210)
    have hcx : Nat.Coprime badModProd x := by
      rw [hx_eq]
      exact (((hc2.pow_right a).mul_right (hc3.pow_right b)).mul_right
        (hc5.pow_right c)).mul_right (hc7.pow_right d)
    exact hcx.symm.gcd_eq_one
  have hm3_odd : ¬ 2 ∣ 3 ^ b * 5 ^ c * 7 ^ d := fun h ↦ by
    rcases Nat.prime_two.dvd_mul.mp h with h35 | h7
    · rcases Nat.prime_two.dvd_mul.mp h35 with h3 | h5
      · exact absurd (Nat.prime_two.dvd_of_dvd_pow h3) (by decide)
      · exact absurd (Nat.prime_two.dvd_of_dvd_pow h5) (by decide)
    · exact absurd (Nat.prime_two.dvd_of_dvd_pow h7) (by decide)
  have hm5_nd : ¬ 3 ∣ 5 ^ c * 7 ^ d := fun h ↦ by
    rcases Nat.prime_three.dvd_mul.mp h with h5 | h7
    · exact absurd (Nat.prime_three.dvd_of_dvd_pow h5) (by decide)
    · exact absurd (Nat.prime_three.dvd_of_dvd_pow h7) (by decide)
  have hm7_nd : ¬ 5 ∣ 7 ^ d := fun h ↦ absurd (Nat.prime_five.dvd_of_dvd_pow h) (by decide)
  have hcap50 : cap2 50 = 751 := by decide
  have hs2 : strip2 50 x = 3 ^ b * 5 ^ c * 7 ^ d := by
    rw [show x = 2 ^ a * (3 ^ b * 5 ^ c * 7 ^ d) by rw [hx_eq]; ring]
    exact strip2_two_pow_mul 50 a _ hm3_odd (by rw [hcap50]; omega)
  have hs3 : stripPrime 3 400 (strip2 50 x) = 5 ^ c * 7 ^ d := by
    rw [hs2, show 3 ^ b * 5 ^ c * 7 ^ d = 3 ^ b * (5 ^ c * 7 ^ d) by ring]
    exact stripPrime_pow_mul Nat.prime_three 400 b _ hm5_nd hb_le
  have hs5 : stripPrime 5 270 (stripPrime 3 400 (strip2 50 x)) = 7 ^ d := by
    rw [hs3]
    exact stripPrime_pow_mul Nat.prime_five 270 c _ hm7_nd hc_le
  have hs7 : stripPrime 7 225 (stripPrime 5 270 (stripPrime 3 400 (strip2 50 x))) = 1 := by
    rw [hs5, show 7 ^ d = 7 ^ d * 1 by ring]
    exact stripPrime_pow_mul Nat.prime_seven 225 d 1 (by decide) hd_le
  simp [isSevenSmoothNat, hgcd1, hs7]

/-! ### 3. Two-Stack Sliding Window Recurrence and Invariant -/

private def initTail : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, v => v :: initTail m (2 * v)

private def initWin (k : ℕ) : List ℕ :=
  1 :: initTail (k - 1) 3

private def checkLoop (k : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, _, _, acc => acc.reverse
  | rem + 1, n, cur, front, back, acc =>
    let acc' := if isSevenSmoothNat cur then (n, cur) :: acc else acc
    match front with
    | oldest :: front' =>
      checkLoop k rem (n + 1) (2 * cur - oldest) front' (cur :: back) acc'
    | [] =>
      match back.reverse with
      | oldest :: front' =>
        checkLoop k rem (n + 1) (2 * cur - oldest) front' [cur] acc'
      | [] => acc'.reverse

private def checkRangeQ (k nMax : ℕ) : List (ℕ × ℕ) :=
  checkLoop k (nMax - k) (k + 1) (3 * 2 ^ (k - 1) - 2) (initWin k) [] []

private def expectedSols : ℕ → List (ℕ × ℕ)
  | 2 => [(3, 4), (4, 7), (6, 18)]
  | 3 => [(4, 10), (6, 35), (7, 64), (12, 1350), (15, 8400)]
  | 4 => [(8, 160)]
  | 10 => [(15, 24500)]
  | _ => []

private def windowList (k n : ℕ) : List ℕ :=
  (List.range k).map (fun j ↦ genLucasNat k (n - k + j))

private lemma initTail_eq (m : ℕ) :
    ∀ v : ℕ, initTail m v = (List.range m).map (fun i ↦ v * 2 ^ i) := by
  induction m with
  | zero => intro v; simp [initTail]
  | succ m ih =>
    intro v
    rw [initTail, List.range_succ_eq_map, List.map_cons, List.map_map, ih (2 * v)]
    simp only [Function.comp_def, pow_zero, mul_one, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ ↦ ?_
    rw [Nat.succ_eq_add_one, pow_succ']; ring

private lemma initWin_eq_windowList {k : ℕ} (hk : 2 ≤ k) :
    initWin k = windowList k (k + 1) := by
  rw [initWin, initTail_eq, windowList]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_sub_cancel_left, Nat.add_zero, genLucasNat_one, Function.comp_def,
    List.cons.injEq, true_and]
  refine List.map_congr_left fun i hi ↦ ?_
  have hi_lt : i < m := List.mem_range.mp hi
  rw [genLucasNat_eq_three_mul_two_pow (by omega : 2 ≤ 1 + i.succ) (by omega : 1 + i.succ ≤ m + 1)]
  rw [show 1 + i.succ - 2 = i by omega]

private lemma windowList_cons {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    windowList k n =
      genLucasNat k (n - k) ::
        (List.range (k - 1)).map (fun j ↦ genLucasNat k (n - k + (j + 1))) := by
  rw [windowList]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  conv_lhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def]

private lemma windowList_step {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (List.range (k - 1)).map (fun j ↦ genLucasNat k (n - k + (j + 1))) ++ [genLucasNat k n] =
      windowList k (n + 1) := by
  rw [windowList]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · exact List.map_congr_left fun j _ ↦ by congr 1; omega
  · congr 2; omega

private lemma genLucasNat_succ_eq_two_mul_sub' {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    genLucasNat k (n + 1) = 2 * genLucasNat k n - genLucasNat k (n - k) := by
  have hrec := genLucasNat_succ_eq_two_mul_sub (by omega : 1 ≤ k) (by omega : 2 ≤ n)
  rw [ite_eq_left (by omega : k ≤ n)] at hrec; omega

private lemma checkLoop_cons (k rem n cur oldest : ℕ) (front' back : List ℕ)
    (acc : List (ℕ × ℕ)) :
    checkLoop k (rem + 1) n cur (oldest :: front') back acc =
      checkLoop k rem (n + 1) (2 * cur - oldest) front' (cur :: back)
        (if isSevenSmoothNat cur then (n, cur) :: acc else acc) := rfl

private lemma checkLoop_nil_cons {k rem n cur oldest : ℕ} {front' back : List ℕ}
    {acc : List (ℕ × ℕ)} (hrev : back.reverse = oldest :: front') :
    checkLoop k (rem + 1) n cur [] back acc =
      checkLoop k rem (n + 1) (2 * cur - oldest) front' [cur]
        (if isSevenSmoothNat cur then (n, cur) :: acc else acc) := by
  rw [checkLoop.eq_def]; simp [hrev]

private lemma window_step_cons {k n cur oldest : ℕ} {front' back : List ℕ}
    (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hcur : cur = genLucasNat k n)
    (hwin : (oldest :: front') ++ back.reverse = windowList k n) :
    2 * cur - oldest = genLucasNat k (n + 1) ∧
      front' ++ (cur :: back).reverse = windowList k (n + 1) := by
  rw [List.cons_append] at hwin
  have hinj := List.cons.inj (hwin.trans (windowList_cons hk hn))
  refine ⟨by rw [hcur, hinj.1, genLucasNat_succ_eq_two_mul_sub' hk hn], ?_⟩
  rw [List.reverse_cons, ← List.append_assoc, hinj.2, hcur, windowList_step hk hn]

private lemma window_step_nil {k n cur : ℕ} {back : List ℕ}
    (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hcur : cur = genLucasNat k n)
    (hwin : [] ++ back.reverse = windowList k n) :
    ∃ oldest front', back.reverse = oldest :: front' ∧
      2 * cur - oldest = genLucasNat k (n + 1) ∧
      front' ++ [cur].reverse = windowList k (n + 1) := by
  rw [List.nil_append] at hwin
  have hcons := windowList_cons hk hn
  cases hrev : back.reverse with
  | nil =>
    exfalso; rw [hrev] at hwin
    have hlen := congrArg List.length (hwin.trans hcons); simp at hlen
  | cons oldest front' =>
    rw [hrev] at hwin
    have hinj := List.cons.inj (hwin.trans hcons)
    refine ⟨oldest, front', rfl, by rw [hcur, hinj.1, genLucasNat_succ_eq_two_mul_sub' hk hn], ?_⟩
    rw [List.reverse_singleton, hinj.2, hcur, windowList_step hk hn]

private lemma checkLoop_complete {k : ℕ} (hk : 2 ≤ k) :
    ∀ (rem n cur : ℕ) (front back : List ℕ) (acc : List (ℕ × ℕ)),
      k + 1 ≤ n →
      cur = genLucasNat k n →
      front ++ back.reverse = windowList k n →
      ∀ m : ℕ,
        ((n ≤ m ∧ m < n + rem ∧ isSevenSmoothNat (genLucasNat k m) = true) ∨
          (m, genLucasNat k m) ∈ acc) →
        (m, genLucasNat k m) ∈ checkLoop k rem n cur front back acc := by
  intro rem
  induction rem with
  | zero =>
    intro n cur front back acc _ _ _ m hm
    rcases hm with ⟨h1, h2, _⟩ | hmem
    · omega
    · simp [checkLoop, List.mem_reverse, hmem]
  | succ rem ih =>
    intro n cur front back acc hn hcur hwin m hm
    set acc' := if isSevenSmoothNat cur then (n, cur) :: acc else acc
    have hacc' : ((n + 1 ≤ m ∧ m < n + 1 + rem ∧
          isSevenSmoothNat (genLucasNat k m) = true) ∨
          (m, genLucasNat k m) ∈ acc') := by
      rcases hm with ⟨hnm, hmlt, hs⟩ | hmem
      · rcases eq_or_lt_of_le hnm with rfl | hlt
        · right; dsimp [acc']; rw [hcur, ite_eq_left hs]; exact List.mem_cons_self
        · left; exact ⟨hlt, by omega, hs⟩
      · right; dsimp [acc']; split_ifs
        · exact List.mem_cons_of_mem _ hmem
        · exact hmem
    cases front with
    | cons oldest front' =>
      obtain ⟨hcur', hwin'⟩ := window_step_cons hk hn hcur hwin
      rw [checkLoop_cons]
      exact ih (n + 1) (2 * cur - oldest) front' (cur :: back) acc'
        (by omega) hcur' hwin' m hacc'
    | nil =>
      obtain ⟨oldest, front', hrev, hcur', hwin'⟩ := window_step_nil hk hn hcur hwin
      rw [checkLoop_nil_cons hrev]
      exact ih (n + 1) (2 * cur - oldest) front' [cur] acc' (by omega) hcur' hwin' m hacc'

private lemma checkLoop_sound {k : ℕ} (hk : 2 ≤ k) :
    ∀ (rem n cur : ℕ) (front back : List ℕ) (acc : List (ℕ × ℕ)),
      k + 1 ≤ n →
      cur = genLucasNat k n →
      front ++ back.reverse = windowList k n →
      (∀ p ∈ acc, p.2 = genLucasNat k p.1) →
      ∀ p ∈ checkLoop k rem n cur front back acc, p.2 = genLucasNat k p.1 := by
  intro rem
  induction rem with
  | zero =>
    intro n cur front back acc _ _ _ hacc p hp
    simp only [checkLoop, List.mem_reverse] at hp
    exact hacc p hp
  | succ rem ih =>
    intro n cur front back acc hn hcur hwin hacc p hp
    set acc' := if isSevenSmoothNat cur then (n, cur) :: acc else acc
    have hacc' : ∀ q ∈ acc', q.2 = genLucasNat k q.1 := by
      intro q hq
      dsimp [acc'] at hq
      split_ifs at hq
      · rcases List.mem_cons.mp hq with rfl | hq_mem
        · exact hcur
        · exact hacc q hq_mem
      · exact hacc q hq
    cases front with
    | cons oldest front' =>
      obtain ⟨hcur', hwin'⟩ := window_step_cons hk hn hcur hwin
      rw [checkLoop_cons] at hp
      exact ih (n + 1) (2 * cur - oldest) front' (cur :: back) acc'
        (by omega) hcur' hwin' hacc' p hp
    | nil =>
      obtain ⟨oldest, front', hrev, hcur', hwin'⟩ := window_step_nil hk hn hcur hwin
      rw [checkLoop_nil_cons hrev] at hp
      exact ih (n + 1) (2 * cur - oldest) front' [cur] acc'
        (by omega) hcur' hwin' hacc' p hp

private lemma mem_checkRangeQ_of_lpf_le {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hn620 : n ≤ 620)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    (n, genLucasNat k n) ∈ checkRangeQ k 620 := by
  have hne : genLucasNat k n ≠ 0 := by have := genLucasNat_ge_four hk hn; omega
  have hlt : genLucasNat k n < 2 ^ 625 := by
    have h1 := genLucasNat_lt_three_mul_two_pow hk hn
    have h2 : 2 ^ (n - 2) ≤ 2 ^ 618 := pow_le_pow_right₀ (by decide : 1 ≤ 2) (by omega)
    have h3 : 3 * 2 ^ 618 < 2 ^ 625 := by
      calc 3 * 2 ^ 618 < 2 ^ 7 * 2 ^ 618 :=
          Nat.mul_lt_mul_of_pos_right (by decide : 3 < 2 ^ 7) (by positivity)
        _ = 2 ^ 625 := by rw [← pow_add]
    exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left 3 h2) h3.le)
  have hs : isSevenSmoothNat (genLucasNat k n) = true := isSevenSmoothNat_of_lpf_le hne hlt hp
  rw [checkRangeQ]
  refine checkLoop_complete hk (620 - k) (k + 1) (3 * 2 ^ (k - 1) - 2) (initWin k) [] []
    le_rfl (genLucasNat_succ_self hk).symm ?_ n (Or.inl ⟨hn, by omega, hs⟩)
  rw [List.reverse_nil, List.append_nil, initWin_eq_windowList hk]

private lemma checkRangeQ_sound {k : ℕ} (hk : 2 ≤ k) :
    ∀ p ∈ checkRangeQ k 620, p.2 = genLucasNat k p.1 := by
  rw [checkRangeQ]
  refine checkLoop_sound hk (620 - k) (k + 1) (3 * 2 ^ (k - 1) - 2) (initWin k) [] []
    le_rfl (genLucasNat_succ_self hk).symm ?_ (fun _ h ↦ absurd h (List.not_mem_nil))
  rw [List.reverse_nil, List.append_nil, initWin_eq_windowList hk]

/-! ### 4. Kernel Certification of $2 \le k \le 58$ up to $n = 620$ -/

private theorem cert_checkRangeQ_small_k :
    (List.range 57).all (fun i ↦ checkRangeQ (i + 2) 620 == expectedSols (i + 2)) = true := by
  decide +kernel

private lemma checkRangeQ_eq_expectedSols {k : ℕ} (hk : 2 ≤ k) (hk58 : k ≤ 58) :
    checkRangeQ k 620 = expectedSols k := by
  have hall := cert_checkRangeQ_small_k
  rw [List.all_eq_true] at hall
  have heq := hall (k - 2) (List.mem_range.mpr (by omega))
  rw [show k - 2 + 2 = k by omega, beq_iff_eq] at heq
  exact heq

/-! ### 5. Main Classification Theorems -/

/-- Complete classification of $7$-smooth $k$-generalized Lucas numbers $L_n^{(k)}$ in the range
$2 \le k \le 58$ and $k + 1 \le n \le 620$. -/
theorem seven_smooth_solutions_small_k {k n : ℕ} (hk : 2 ≤ k) (hk58 : k ≤ 58)
    (hn : k + 1 ≤ n) (hn620 : n ≤ 620)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) :
    (k = 2 ∧ n = 3) ∨ (k = 2 ∧ n = 4) ∨ (k = 2 ∧ n = 6) ∨
      (k = 3 ∧ n = 4) ∨ (k = 3 ∧ n = 6) ∨ (k = 3 ∧ n = 7) ∨
      (k = 3 ∧ n = 12) ∨ (k = 3 ∧ n = 15) ∨ (k = 4 ∧ n = 8) ∨
      (k = 10 ∧ n = 15) := by
  have hmem : (n, genLucasNat k n) ∈ expectedSols k := by
    rw [← checkRangeQ_eq_expectedSols hk hk58]
    exact mem_checkRangeQ_of_lpf_le hk hn hn620 hp
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 10 ∨
      (k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ 11 ≤ k)) with
      rfl | rfl | rfl | rfl | hother
  · simp only [expectedSols, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · simp only [expectedSols, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · simp only [expectedSols, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩; simp
  · simp only [expectedSols, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩; simp
  · rcases hother with rfl | rfl | rfl | rfl | rfl | hk11
    · simp [expectedSols] at hmem
    · simp [expectedSols] at hmem
    · simp [expectedSols] at hmem
    · simp [expectedSols] at hmem
    · simp [expectedSols] at hmem
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 11 := ⟨k - 11, by omega⟩
      simp [expectedSols] at hmem

private lemma genLucas_sol_val {k n val : ℕ} (hk : 2 ≤ k) (hk58 : k ≤ 58)
    (hmem : (n, val) ∈ expectedSols k) : genLucasNat k n = val := by
  rw [← checkRangeQ_eq_expectedSols hk hk58] at hmem
  exact (checkRangeQ_sound hk (n, val) hmem).symm

private lemma sol_pow {k n a₀ b₀ c₀ d₀ : ℕ} (val : ℕ) (hk : 2 ≤ k) (hk58 : k ≤ 58)
    (hmem : (n, val) ∈ expectedSols k) (hval : val = 2 ^ a₀ * 3 ^ b₀ * 5 ^ c₀ * 7 ^ d₀) :
    genLucasNat k n = 2 ^ a₀ * 3 ^ b₀ * 5 ^ c₀ * 7 ^ d₀ :=
  (genLucas_sol_val hk hk58 hmem).trans hval

/-- Exact equivalence for $7$-smooth $k$-generalized Lucas numbers $L_n^{(k)} = 2^a 3^b 5^c 7^d$
in the range $2 \le k \le 58$ and $k + 1 \le n \le 620$. -/
theorem seven_smooth_iff_small_k {k n a b c d : ℕ} (hk : 2 ≤ k) (hk58 : k ≤ 58)
    (hn : k + 1 ≤ n) (hn620 : n ≤ 620) :
    genLucasNat k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ↔
      (k = 2 ∧ n = 3 ∧ a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (k = 2 ∧ n = 4 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
        (k = 2 ∧ n = 6 ∧ a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨
        (k = 3 ∧ n = 4 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
        (k = 3 ∧ n = 6 ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
        (k = 3 ∧ n = 7 ∧ a = 6 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (k = 3 ∧ n = 12 ∧ a = 1 ∧ b = 3 ∧ c = 2 ∧ d = 0) ∨
        (k = 3 ∧ n = 15 ∧ a = 4 ∧ b = 1 ∧ c = 2 ∧ d = 1) ∨
        (k = 4 ∧ n = 8 ∧ a = 5 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
        (k = 10 ∧ n = 15 ∧ a = 2 ∧ b = 0 ∧ c = 3 ∧ d = 2) := by
  have h23 : genLucasNat 2 3 = 2 ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 :=
    sol_pow 4 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h24 : genLucasNat 2 4 = 2 ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 :=
    sol_pow 7 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h26 : genLucasNat 2 6 = 2 ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 :=
    sol_pow 18 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h34 : genLucasNat 3 4 = 2 ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 :=
    sol_pow 10 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h36 : genLucasNat 3 6 = 2 ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 :=
    sol_pow 35 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h37 : genLucasNat 3 7 = 2 ^ 6 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 :=
    sol_pow 64 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h312 : genLucasNat 3 12 = 2 ^ 1 * 3 ^ 3 * 5 ^ 2 * 7 ^ 0 :=
    sol_pow 1350 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h315 : genLucasNat 3 15 = 2 ^ 4 * 3 ^ 1 * 5 ^ 2 * 7 ^ 1 :=
    sol_pow 8400 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h48 : genLucasNat 4 8 = 2 ^ 5 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 :=
    sol_pow 160 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  have h1015 : genLucasNat 10 15 = 2 ^ 2 * 3 ^ 0 * 5 ^ 3 * 7 ^ 2 :=
    sol_pow 24500 (by decide) (by decide) (by simp [expectedSols]) (by norm_num)
  constructor
  · intro h
    have hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7 := lpf_le_seven_of_eq_pow_2357 h
    rcases seven_smooth_solutions_small_k hk hk58 hn hn620 hp with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h23); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h24); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h26); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h34); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h36); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h37); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h312); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h315); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h48); simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pow_two_three_five_seven_inj (h.symm.trans h1015); simp
  · rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) <;>
      first | exact h23 | exact h24 | exact h26 | exact h34 | exact h36 |
        exact h37 | exact h312 | exact h315 | exact h48 | exact h1015

/-- For $2 \le n \le k$, the unique $7$-smooth factorization of $L_n^{(k)}$ is
$2^{n-2} \cdot 3^1 \cdot 5^0 \cdot 7^0$. -/
theorem genLucasNat_seven_smooth_of_le {k n a b c d : ℕ} (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    genLucasNat k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ↔
      a = n - 2 ∧ b = 1 ∧ c = 0 ∧ d = 0 := by
  rw [genLucasNat_eq_three_mul_two_pow hn2 hnk]
  constructor
  · intro h
    have heq : 2 ^ (n - 2) * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
      simpa [mul_comm] using h
    have hinj := pow_two_three_five_seven_inj heq
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ring

end Papers.arxiv_2311_13047
