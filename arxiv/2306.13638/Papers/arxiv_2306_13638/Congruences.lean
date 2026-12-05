module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "Some new primality
   criteria based on Lucas sequences", arXiv:2306.13638 (v1), https://arxiv.org/abs/2306.13638.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13638.Basic

/-!
# General Quotients Modulo `U_n` and Specializations to Fibonacci and Mersenne Numbers

Formalizes Section 4 (Theorems 4.1 and 4.2) of Konstantinos Gaitanas, *Some new primality criteria
based on Lucas sequences* (`arXiv:2306.13638v1`):

- **Theorem 4.1** (`\label{theor}`, `lucasU_mul_div_modEq_lucasU`): for coprime `P, Q : ℤ`,
  `1 ≤ k`, `1 ≤ n`, `U_k ≠ 0`, `U_n ≠ 0`, and `d = Nat.gcd n k`, determines `U_{k n} / U_k`
  modulo `U_n` in the two parity regimes (`n, k` even with `n / d, k / d` odd vs. otherwise).
- **Theorem 4.2**: specializes the congruences of Section 3 and
  Theorem 4.1 to the Fibonacci sequence `F_n = U_n(1, -1)` (`fib_mul_add_one_modEq`,
  `fib_mul_div_modEq`, `fib_mul_div_modEq_fib`) and the Mersenne numbers `2^n - 1 = U_n(3, 2)`
  (`mersenne_mul_div_modEq`).
-/

public section

namespace Papers.arxiv_2306_13638

open LinearRecurrence

/-! ### Auxiliary Coprimality and Exponent Lemmas for Theorem 4.1 -/

private lemma isCoprime_lucasU_pow_succ_mul_pow_Q {P Q : ℤ} (hPQ : IsCoprime P Q)
    {d : ℕ} (hd : 1 ≤ d) (a b : ℕ) :
    IsCoprime (lucasU P Q (d + 1) ^ a * Q ^ b) (lucasU P Q d) := by
  have h1 : IsCoprime (lucasU P Q (d + 1)) (lucasU P Q d) := (isCoprime_lucasU_succ hPQ d).symm
  have h2 : IsCoprime Q (lucasU P Q d) := (isCoprime_lucasU_Q hPQ hd).symm
  exact h1.pow_left.mul_left h2.pow_left

private lemma modEq_cancel_right_of_isCoprime {x y z m : ℤ} (hz : IsCoprime z m)
    (h : x * z ≡ y * z [ZMOD m]) : x ≡ y [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have h' : m ∣ (y - x) * z := by
    convert h using 1
    ring
  exact hz.symm.dvd_of_dvd_mul_right h'

private lemma div_two_eq_of_eq_two_mul {x y : ℕ} (h : x = 2 * y) : x / 2 = y := by
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

private lemma even_add_parityBit_sub_one {x : ℕ} (hx : 1 ≤ x) :
    Even (x + parityBit x - 1) := by
  rcases Nat.even_or_odd x with heven | hodd
  · rw [parityBit_of_even heven, Nat.add_sub_cancel]
    exact heven
  · rw [parityBit_of_odd hodd, add_zero]
    obtain ⟨u, rfl⟩ := hodd
    exact ⟨u, by omega⟩

private lemma even_sub_parityBit_sub_one {x : ℕ} (hx : 1 ≤ x) :
    Even (x - parityBit x - 1) := by
  rcases Nat.even_or_odd x with heven | hodd
  · rw [parityBit_of_even heven]
    obtain ⟨u, rfl⟩ := heven
    exact ⟨u - 1, by omega⟩
  · rw [parityBit_of_odd hodd, tsub_zero]
    obtain ⟨u, rfl⟩ := hodd
    exact ⟨u, by omega⟩

private lemma exp_case_even_odd {d a b : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdb : Even (d * b)) (hb_odd : Odd b) (ha_odd : Odd a) :
    parityBit (d * b) * (1 - parityBit a) = 1 ∧
      parityBit b = 0 ∧
      parityBit (d * b) * (d * (a + parityBit a - 1) / 2) +
        d * a * (d * b - parityBit (d * b) - 1) / 2 =
        d * (b - parityBit b - 1) / 2 + (d * b * (d * a) - d * a - d * b) / 2 ∧
      d ∣ (d * b * (d * a) - d * a - d * b) / 2 := by
  have hd_even : Even d :=
    (Nat.even_mul.mp hdb).resolve_right (Nat.not_even_iff_odd.mpr hb_odd)
  have hd2 : 2 ≤ d := by
    obtain ⟨m, rfl⟩ := hd_even
    omega
  set W := d * a * b - a - b
  have hW_eq : d * a * b = W + a + b := by
    have hle : a + b ≤ d * a * b := by
      calc a + b ≤ 2 * a * b := by nlinarith
        _ ≤ d * a * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd2)
    omega
  have hW_even : Even W := by
    rw [Nat.even_iff] at hd_even ⊢
    rw [Nat.odd_iff] at ha_odd hb_odd
    have hmod : (d * a * b) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.mul_mod d a, hd_even]
      simp
    omega
  obtain ⟨w, hw⟩ := hW_even
  have hdiv : d * b * (d * a) - d * a - d * b = 2 * (d * w) := by
    have h1 : d * b * (d * a) = d * (W + a + b) := by rw [← hW_eq]; ring
    have h2 : d * (W + a + b) = d * a + d * b + 2 * (d * w) := by rw [hw]; ring
    omega
  have h4 : (d * b * (d * a) - d * a - d * b) / 2 = d * w :=
    div_two_eq_of_eq_two_mul hdiv
  obtain ⟨r1, hr1⟩ := even_add_parityBit_sub_one ha
  obtain ⟨r2, hr2⟩ := even_sub_parityBit_sub_one (Nat.mul_pos hd hb)
  obtain ⟨r3, hr3⟩ := even_sub_parityBit_sub_one hb
  have hq1 : d * (a + parityBit a - 1) / 2 = d * r1 :=
    div_two_eq_of_eq_two_mul (by rw [hr1]; ring)
  have hq2 : d * a * (d * b - parityBit (d * b) - 1) / 2 = d * a * r2 :=
    div_two_eq_of_eq_two_mul (by rw [hr2]; ring)
  have hq3 : d * (b - parityBit b - 1) / 2 = d * r3 :=
    div_two_eq_of_eq_two_mul (by rw [hr3]; ring)
  rw [hq1, hq2, hq3, h4]
  rw [parityBit_of_odd ha_odd] at hr1 ⊢
  rw [parityBit_of_even hdb] at hr2 ⊢
  rw [parityBit_of_odd hb_odd] at hr3 ⊢
  refine ⟨by decide, rfl, ?_, dvd_mul_right _ _⟩
  rw [one_mul]
  have h2eq : 2 * (d * r1 + d * a * r2) = 2 * (d * r3 + d * w) := by
    calc 2 * (d * r1 + d * a * r2)
      _ = d * (r1 + r1) + d * a * (r2 + r2) := by ring
      _ = d * (a + 0 - 1) + d * a * (d * b - 1 - 1) := by rw [← hr1, ← hr2]
      _ = d * ((a + 0 - 1) + a * (d * b - 1 - 1)) := by ring
      _ = d * ((b - 0 - 1) + (w + w)) := by
          congr 1
          have hsub2 : d * b - 1 - 1 + 2 = d * b := by
            have : 2 ≤ d * b := by nlinarith
            omega
          have hprod : a * (d * b) = a * (d * b - 1 - 1) + 2 * a := by
            calc a * (d * b) = a * (d * b - 1 - 1 + 2) := by rw [hsub2]
              _ = a * (d * b - 1 - 1) + 2 * a := by ring
          have hW_a : a * (d * b) = W + a + b := by
            linarith [hW_eq, show a * (d * b) = d * a * b by ring]
          omega
      _ = d * ((r3 + r3) + (w + w)) := by rw [hr3]
      _ = 2 * (d * r3 + d * w) := by ring
  omega

private lemma exp_case_other {d a b : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime b a)
    (hnot : ¬ (Even (d * b) ∧ Even (d * a) ∧ Odd b ∧ Odd a)) :
    parityBit (d * b) * (1 - parityBit a) = parityBit b ∧
      parityBit (d * b) * (d * (a + parityBit a - 1) / 2) +
        d * a * (d * b - parityBit (d * b) - 1) / 2 =
        d * (b - parityBit b - 1) / 2 + (d * b * (d * a) - d * a - d * b + d) / 2 ∧
      d ∣ (d * b * (d * a) - d * a - d * b + d) / 2 := by
  have hbit : parityBit (d * b) * (1 - parityBit a) = parityBit b := by
    rcases Nat.even_or_odd (d * b) with hdb | hdb
    · rcases Nat.even_or_odd a with ha_even | ha_odd
      · have hb_odd : Odd b := by
          refine (Nat.even_or_odd b).resolve_left fun hb_even ↦ ?_
          obtain ⟨u, rfl⟩ := hb_even
          obtain ⟨v, rfl⟩ := ha_even
          have h2 : 2 ∣ Nat.gcd (u + u) (v + v) := Nat.dvd_gcd ⟨u, by ring⟩ ⟨v, by ring⟩
          rw [hcop.gcd_eq_one] at h2
          omega
        simp [parityBit_of_even hdb, parityBit_of_even ha_even, parityBit_of_odd hb_odd]
      · have hb_even : Even b :=
          (Nat.even_or_odd b).resolve_right fun hb_odd ↦
            hnot ⟨hdb, ((Nat.even_mul.mp hdb).resolve_right
              (Nat.not_even_iff_odd.mpr hb_odd)).mul_right a, hb_odd, ha_odd⟩
        simp [parityBit_of_even hdb, parityBit_of_odd ha_odd, parityBit_of_even hb_even]
    · obtain ⟨_, hb_odd⟩ := Nat.odd_mul.mp hdb
      simp [parityBit_of_odd hdb, parityBit_of_odd hb_odd]
  set W := d * a * b + 1 - a - b
  have hW_eq : d * a * b + 1 = W + a + b := by
    have hle : a + b ≤ d * a * b + 1 := by
      calc a + b ≤ 1 * a * b + 1 := by nlinarith
        _ ≤ d * a * b + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)) 1
    omega
  have hW_even : Even W := by
    have hnot_cop : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
      rintro ⟨ha0, hb0⟩
      have h2 : 2 ∣ Nat.gcd b a :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hb0) (Nat.dvd_of_mod_eq_zero ha0)
      rw [hcop.gcd_eq_one] at h2
      omega
    have hnot_case : ¬ (d % 2 = 0 ∧ a % 2 = 1 ∧ b % 2 = 1) := by
      rintro ⟨hd0, ha1, hb1⟩
      exact hnot ⟨Nat.even_iff.mpr (by rw [Nat.mul_mod, hd0]; simp),
        Nat.even_iff.mpr (by rw [Nat.mul_mod, hd0]; simp),
        Nat.odd_iff.mpr hb1, Nat.odd_iff.mpr ha1⟩
    have hprod_mod : (d * a * b) % 2 = ((d % 2) * (a % 2) % 2 * (b % 2)) % 2 := by
      rw [Nat.mul_mod, Nat.mul_mod d a]
    have hd_lt : d % 2 < 2 := Nat.mod_lt d (by decide)
    have ha_lt : a % 2 < 2 := Nat.mod_lt a (by decide)
    have hb_lt : b % 2 < 2 := Nat.mod_lt b (by decide)
    rw [Nat.even_iff]
    interval_cases hd2 : d % 2 <;> interval_cases ha2 : a % 2 <;> interval_cases hb2 : b % 2 <;>
      simp_all <;> omega
  obtain ⟨w, hw⟩ := hW_even
  have h4 : (d * b * (d * a) - d * a - d * b + d) / 2 = d * w := by
    have h1 : d * b * (d * a) + d = d * (W + a + b) := by
      calc d * b * (d * a) + d = d * (d * a * b + 1) := by ring
        _ = d * (W + a + b) := by rw [hW_eq]
    have h2 : d * (W + a + b) = d * a + d * b + 2 * (d * w) := by rw [hw]; ring
    by_cases hle : d * a + d * b ≤ d * b * (d * a)
    · have hdiv : d * b * (d * a) - d * a - d * b + d = 2 * (d * w) := by omega
      exact div_two_eq_of_eq_two_mul hdiv
    · have hd1 : d = 1 := by
        by_contra hd_ne
        have hd2 : 2 ≤ d := by omega
        have : d * a + d * b ≤ d * b * (d * a) := by
          have hab : a + b ≤ 2 * (a * b) := by nlinarith
          calc d * a + d * b = d * (a + b) := by ring
            _ ≤ d * (2 * (a * b)) := Nat.mul_le_mul_left d hab
            _ ≤ d * (d * (a * b)) :=
                Nat.mul_le_mul_left d (Nat.mul_le_mul_right (a * b) hd2)
            _ = d * b * (d * a) := by ring
        exact hle this
      subst hd1
      have hw0 : w = 0 := by omega
      subst hw0
      omega
  obtain ⟨r1, hr1⟩ := even_add_parityBit_sub_one ha
  obtain ⟨r2, hr2⟩ := even_sub_parityBit_sub_one (Nat.mul_pos hd hb)
  obtain ⟨r3, hr3⟩ := even_sub_parityBit_sub_one hb
  have hq1 : d * (a + parityBit a - 1) / 2 = d * r1 :=
    div_two_eq_of_eq_two_mul (by rw [hr1]; ring)
  have hq2 : d * a * (d * b - parityBit (d * b) - 1) / 2 = d * a * r2 :=
    div_two_eq_of_eq_two_mul (by rw [hr2]; ring)
  have hq3 : d * (b - parityBit b - 1) / 2 = d * r3 :=
    div_two_eq_of_eq_two_mul (by rw [hr3]; ring)
  refine ⟨hbit, ?_, by rw [h4]; exact dvd_mul_right _ _⟩
  rw [hq1, hq2, hq3, h4]
  have h2eq : 2 * (parityBit (d * b) * (d * r1) + d * a * r2) = 2 * (d * r3 + d * w) := by
    calc 2 * (parityBit (d * b) * (d * r1) + d * a * r2)
      _ = d * (parityBit (d * b) * (r1 + r1) + a * (r2 + r2)) := by ring
      _ = d * (parityBit (d * b) * (a + parityBit a - 1) +
            a * (d * b - parityBit (d * b) - 1)) := by rw [← hr1, ← hr2]
      _ = d * ((b - parityBit b - 1) + (w + w)) := by
          congr 1
          have hsub_id : ∀ {x : ℕ}, 1 ≤ x → x - parityBit x - 1 + (parityBit x + 1) = x := by
            intro x hx
            rcases Nat.even_or_odd x with hx_e | hx_o
            · obtain ⟨m, rfl⟩ := hx_e
              rw [parityBit_of_even ⟨m, rfl⟩]
              omega
            · rw [parityBit_of_odd hx_o]
              omega
          have hsub1 : a + parityBit a - 1 + 1 = a + parityBit a := by
            have := parityBit_le_one a
            omega
          have hsub2 : d * b - parityBit (d * b) - 1 + (parityBit (d * b) + 1) = d * b :=
            hsub_id (Nat.mul_pos hd hb)
          have hsub3 : b - parityBit b - 1 + (parityBit b + 1) = b := hsub_id hb
          have hprod_a : a * (d * b) = a * (d * b - parityBit (d * b) - 1) +
              a * parityBit (d * b) + a := by
            calc a * (d * b)
              _ = a * (d * b - parityBit (d * b) - 1 + (parityBit (d * b) + 1)) := by rw [hsub2]
              _ = a * (d * b - parityBit (d * b) - 1) + a * parityBit (d * b) + a := by ring
          have hprod_p : parityBit (d * b) * (a + parityBit a) =
              parityBit (d * b) * (a + parityBit a - 1) + parityBit (d * b) := by
            calc parityBit (d * b) * (a + parityBit a)
              _ = parityBit (d * b) * (a + parityBit a - 1 + 1) := by rw [hsub1]
              _ = parityBit (d * b) * (a + parityBit a - 1) + parityBit (d * b) := by ring
          have hexp_p : parityBit (d * b) * (a + parityBit a) =
              parityBit (d * b) * a + parityBit (d * b) * parityBit a := by ring
          have hbit_sum : parityBit (d * b) * (1 - parityBit a) +
              parityBit (d * b) * parityBit a = parityBit (d * b) := by
            have : 1 - parityBit a + parityBit a = 1 := by
              have := parityBit_le_one a
              omega
            calc parityBit (d * b) * (1 - parityBit a) + parityBit (d * b) * parityBit a
              _ = parityBit (d * b) * (1 - parityBit a + parityBit a) := by ring
              _ = parityBit (d * b) := by rw [this, mul_one]
          have hcomm_p : a * parityBit (d * b) = parityBit (d * b) * a := mul_comm _ _
          have hW_a : a * (d * b) + 1 = W + a + b := by
            linarith [hW_eq, show a * (d * b) = d * a * b by ring]
          omega
      _ = d * ((r3 + r3) + (w + w)) := by rw [hr3]
      _ = 2 * (d * r3 + d * w) := by ring
  omega

private lemma lucasU_congr_step {P Q : ℤ} (hPQ : IsCoprime P Q)
    {d a' b' : ℕ} (hd : 1 ≤ d) (ha' : 1 ≤ a') (hb' : 1 ≤ b')
    (hUd : lucasU P Q d ≠ 0) (hcop : Nat.Coprime b' a')
    {q c : ℤ}
    (hq_c : q ≡ c * (lucasU P Q (d * b') / lucasU P Q d) [ZMOD lucasU P Q d])
    (hq_u : q ≡ ((d * b' : ℕ) : ℤ) * lucasU P Q (d * a' + 1) ^ parityBit (d * b') *
      Q ^ (d * a' * (d * b' - parityBit (d * b') - 1) / 2) [ZMOD lucasU P Q d]) :
    let a := d * a'
    let b := d * b'
    if Even b ∧ Even a ∧ Odd b' ∧ Odd a' then
      (b : ℤ) * lucasU P Q (d + 1) * Q ^ ((a * b - a - b) / 2) ≡ c * (b' : ℤ) [ZMOD lucasU P Q d]
    else
      (b : ℤ) * Q ^ ((a * b - a - b + d) / 2) ≡ c * (b' : ℤ) [ZMOD lucasU P Q d] := by
  dsimp only
  have h1 : lucasU P Q (d * a' + 1) ^ parityBit (d * b') ≡
      lucasU P Q (d + 1) ^ (parityBit (d * b') * (1 - parityBit a')) *
        Q ^ (parityBit (d * b') * (d * (a' + parityBit a' - 1) / 2)) [ZMOD lucasU P Q d] := by
    have hstep := (lucasU_mul_add_one_modEq_parityBit P Q d a').pow (parityBit (d * b'))
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (1 - parityBit a'),
      mul_comm (d * (a' + parityBit a' - 1) / 2)] at hstep
    exact hstep
  have h2 : q ≡ ((d * b' : ℕ) : ℤ) *
      lucasU P Q (d + 1) ^ (parityBit (d * b') * (1 - parityBit a')) *
      Q ^ (parityBit (d * b') * (d * (a' + parityBit a' - 1) / 2) +
        d * a' * (d * b' - parityBit (d * b') - 1) / 2) [ZMOD lucasU P Q d] := by
    refine hq_u.trans ?_
    rw [pow_add, ← mul_assoc]
    simpa only [mul_assoc] using (h1.mul_left (((d * b' : ℕ) : ℤ))).mul_right
      (Q ^ (d * a' * (d * b' - parityBit (d * b') - 1) / 2))
  have h3 : c * (lucasU P Q (d * b') / lucasU P Q d) ≡
      c * (b' : ℤ) * lucasU P Q (d + 1) ^ parityBit b' *
        Q ^ (d * (b' - parityBit b' - 1) / 2) [ZMOD lucasU P Q d] := by
    have hstep := (lucasU_mul_div_modEq_parityBit P Q d hUd b').mul_left c
    have hring : c * ((b' : ℤ) * lucasU P Q (d + 1) ^ parityBit b' *
        Q ^ (d * (b' - parityBit b' - 1) / 2)) =
        c * (b' : ℤ) * lucasU P Q (d + 1) ^ parityBit b' *
          Q ^ (d * (b' - parityBit b' - 1) / 2) := by ring
    rwa [hring] at hstep
  have hcomb : ((d * b' : ℕ) : ℤ) *
      lucasU P Q (d + 1) ^ (parityBit (d * b') * (1 - parityBit a')) *
      Q ^ (parityBit (d * b') * (d * (a' + parityBit a' - 1) / 2) +
        d * a' * (d * b' - parityBit (d * b') - 1) / 2) ≡
      c * (b' : ℤ) * lucasU P Q (d + 1) ^ parityBit b' *
        Q ^ (d * (b' - parityBit b' - 1) / 2) [ZMOD lucasU P Q d] :=
    (h2.symm.trans hq_c).trans h3
  split_ifs with hcase
  · obtain ⟨hdb, _, hb'_odd, ha'_odd⟩ := hcase
    obtain ⟨he1, he2, he3, _⟩ := exp_case_even_odd hd ha' hb' hdb hb'_odd ha'_odd
    simp only [he1, he2, he3, pow_one, pow_zero, mul_one, pow_add] at hcomb
    have hrew : ((d * b' : ℕ) : ℤ) * lucasU P Q (d + 1) *
        (Q ^ (d * (b' - 0 - 1) / 2) * Q ^ ((d * b' * (d * a') - d * a' - d * b') / 2)) =
        (((d * b' : ℕ) : ℤ) * lucasU P Q (d + 1) *
          Q ^ ((d * a' * (d * b') - d * a' - d * b') / 2)) *
          (lucasU P Q (d + 1) ^ 0 * Q ^ (d * (b' - 0 - 1) / 2)) := by
      rw [pow_zero, one_mul, Nat.mul_comm (d * a') (d * b')]
      ring
    have hrew2 : c * (b' : ℤ) * Q ^ (d * (b' - 0 - 1) / 2) =
        (c * (b' : ℤ)) * (lucasU P Q (d + 1) ^ 0 * Q ^ (d * (b' - 0 - 1) / 2)) := by
      rw [pow_zero, one_mul]
    rw [hrew, hrew2] at hcomb
    exact modEq_cancel_right_of_isCoprime (isCoprime_lucasU_pow_succ_mul_pow_Q hPQ hd _ _) hcomb
  · obtain ⟨he1, he3, _⟩ := exp_case_other hd ha' hb' hcop hcase
    simp only [he1, he3, pow_add] at hcomb
    have hrew : ((d * b' : ℕ) : ℤ) * lucasU P Q (d + 1) ^ parityBit b' *
        (Q ^ (d * (b' - parityBit b' - 1) / 2) *
          Q ^ ((d * b' * (d * a') - d * a' - d * b' + d) / 2)) =
        (((d * b' : ℕ) : ℤ) * Q ^ ((d * a' * (d * b') - d * a' - d * b' + d) / 2)) *
          (lucasU P Q (d + 1) ^ parityBit b' * Q ^ (d * (b' - parityBit b' - 1) / 2)) := by
      rw [Nat.mul_comm (d * a') (d * b')]
      ring
    rw [hrew, mul_assoc (c * (b' : ℤ))] at hcomb
    exact modEq_cancel_right_of_isCoprime
      (isCoprime_lucasU_pow_succ_mul_pow_Q hPQ hd (parityBit b') (d * (b' - parityBit b' - 1) / 2))
      hcomb

/-! ### Theorem 4.1 -/

/-- **Theorem 4.1** of `arXiv:2306.13638v1`: for coprime `P, Q : ℤ`, `1 ≤ k`,
`1 ≤ n`, `U_k ≠ 0`, `U_n ≠ 0`, and `d = Nat.gcd n k`,
- if `n` and `k` are even and `n / d` and `k / d` are odd, then
  `U_{k n} / U_k ≡ d * U_{d+1} * (U_n / U_d) * Q^{(k n - k - n) / 2} [ZMOD U_n]`;
- otherwise,
  `U_{k n} / U_k ≡ d * (U_n / U_d) * Q^{(k n - k - n + d) / 2} [ZMOD U_n]`. -/
theorem lucasU_mul_div_modEq_lucasU {P Q : ℤ} (hPQ : IsCoprime P Q) {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hUk : lucasU P Q k ≠ 0) (hUn : lucasU P Q n ≠ 0) :
    let d := Nat.gcd n k
    if Even n ∧ Even k ∧ Odd (n / d) ∧ Odd (k / d) then
      lucasU P Q (k * n) / lucasU P Q k ≡
        (d : ℤ) * lucasU P Q (d + 1) * (lucasU P Q n / lucasU P Q d) *
          Q ^ ((k * n - k - n) / 2) [ZMOD lucasU P Q n]
    else
      lucasU P Q (k * n) / lucasU P Q k ≡
        (d : ℤ) * (lucasU P Q n / lucasU P Q d) *
          Q ^ ((k * n - k - n + d) / 2) [ZMOD lucasU P Q n] := by
  dsimp only
  set d := Nat.gcd n k
  set n' := n / d
  set k' := k / d
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k hn
  have hd_n : d ∣ n := Nat.gcd_dvd_left n k
  have hd_k : d ∣ k := Nat.gcd_dvd_right n k
  have hn_eq : d * n' = n := Nat.mul_div_cancel' hd_n
  have hk_eq : d * k' = k := Nat.mul_div_cancel' hd_k
  have hcop_nk : Nat.Coprime n' k' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hUd_dvd_Un : lucasU P Q d ∣ lucasU P Q n := lucasU_dvd_of_dvd P Q hd_n
  have hUd_dvd_Uk : lucasU P Q d ∣ lucasU P Q k := lucasU_dvd_of_dvd P Q hd_k
  have hUd : lucasU P Q d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hUd_dvd_Un
    exact hUn hUd_dvd_Un
  set q := lucasU P Q (k * n) / lucasU P Q k
  set r := q % lucasU P Q n
  set M := q / lucasU P Q n
  have hq_rem : q = r + M * lucasU P Q n := by
    have h := Int.emod_add_mul_ediv q (lucasU P Q n)
    linarith
  have hq_mul : lucasU P Q k * q = lucasU P Q (k * n) :=
    Int.mul_ediv_cancel' (lucasU_dvd_lucasU_mul P Q k n)
  have hUn_dvd_rUk : lucasU P Q n ∣ r * lucasU P Q k := by
    have hUn_dvd_Ukn : lucasU P Q n ∣ lucasU P Q (k * n) :=
      lucasU_dvd_of_dvd P Q ⟨k, Nat.mul_comm k n⟩
    have heq : r * lucasU P Q k = lucasU P Q (k * n) - M * lucasU P Q n * lucasU P Q k := by
      rw [← hq_mul, hq_rem]
      ring
    rw [heq]
    exact dvd_sub hUn_dvd_Ukn (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  set u_n := lucasU P Q n / lucasU P Q d
  set u_k := lucasU P Q k / lucasU P Q d
  have hUn_fac : lucasU P Q d * u_n = lucasU P Q n := Int.mul_ediv_cancel' hUd_dvd_Un
  have hUk_fac : lucasU P Q d * u_k = lucasU P Q k := Int.mul_ediv_cancel' hUd_dvd_Uk
  have hun_dvd_r : u_n ∣ r := by
    have hdvd : lucasU P Q d * u_n ∣ lucasU P Q d * (r * u_k) := by
      rw [hUn_fac, ← mul_assoc, mul_comm (lucasU P Q d) r, mul_assoc, hUk_fac]
      exact hUn_dvd_rUk
    have hun_dvd_ruk : u_n ∣ r * u_k := (Int.mul_dvd_mul_iff_left hUd).mp hdvd
    exact (isCoprime_lucasU_div_gcd hPQ n k hUd).dvd_of_dvd_mul_right hun_dvd_ruk
  obtain ⟨c, hc⟩ := hun_dvd_r
  have hq_eq : q = c * u_n + M * lucasU P Q n := by
    rw [hq_rem, hc]
    ring
  set q' := lucasU P Q (n * k) / lucasU P Q n
  have hq'_mul : lucasU P Q n * q' = lucasU P Q (n * k) :=
    Int.mul_ediv_cancel' (lucasU_dvd_lucasU_mul P Q n k)
  have hq'_eq : q' = c * u_k + M * lucasU P Q k := by
    apply Int.eq_of_mul_eq_mul_left hUn
    rw [hq'_mul, Nat.mul_comm n k, ← hq_mul, hq_eq, ← hUn_fac, ← hUk_fac]
    ring
  have hq_c : q ≡ c * (lucasU P Q (d * n') / lucasU P Q d) [ZMOD lucasU P Q d] := by
    rw [hn_eq, ← hUn_fac, Int.mul_ediv_cancel_left _ hUd, Int.modEq_iff_dvd]
    refine ⟨-M * u_n, ?_⟩
    rw [hq_eq, ← hUn_fac]
    ring
  have hq'_c : q' ≡ c * (lucasU P Q (d * k') / lucasU P Q d) [ZMOD lucasU P Q d] := by
    rw [hk_eq, ← hUk_fac, Int.mul_ediv_cancel_left _ hUd, Int.modEq_iff_dvd]
    refine ⟨-M * u_k, ?_⟩
    rw [hq'_eq, ← hUk_fac]
    ring
  have hq_u : q ≡ ((d * n' : ℕ) : ℤ) * lucasU P Q (d * k' + 1) ^ parityBit (d * n') *
      Q ^ (d * k' * (d * n' - parityBit (d * n') - 1) / 2) [ZMOD lucasU P Q d] := by
    rw [hn_eq, hk_eq]
    exact (lucasU_mul_div_modEq_parityBit P Q k hUk n).of_dvd hUd_dvd_Uk
  have hq'_u : q' ≡ ((d * k' : ℕ) : ℤ) * lucasU P Q (d * n' + 1) ^ parityBit (d * k') *
      Q ^ (d * n' * (d * k' - parityBit (d * k') - 1) / 2) [ZMOD lucasU P Q d] := by
    rw [hn_eq, hk_eq]
    exact (lucasU_mul_div_modEq_parityBit P Q n hUn k).of_dvd hUd_dvd_Un
  have hn'_pos : 1 ≤ n' := Nat.div_pos (Nat.le_of_dvd hn hd_n) hd_pos
  have hk'_pos : 1 ≤ k' := Nat.div_pos (Nat.le_of_dvd hk hd_k) hd_pos
  have hstep_n := lucasU_congr_step hPQ hd_pos hk'_pos hn'_pos hUd hcop_nk hq_c hq_u
  have hstep_k := lucasU_congr_step hPQ hd_pos hn'_pos hk'_pos hUd hcop_nk.symm hq'_c hq'_u
  rw [hn_eq, hk_eq] at hstep_n hstep_k
  have hbezout : ∀ X : ℤ,
      (n : ℤ) * X ≡ c * (n' : ℤ) [ZMOD lucasU P Q d] →
      (k : ℤ) * X ≡ c * (k' : ℤ) [ZMOD lucasU P Q d] →
      q ≡ (d : ℤ) * X * u_n [ZMOD lucasU P Q n] := by
    intro X hXn hXk
    have h1' : (n' : ℤ) * ((d : ℤ) * X - c) ≡ 0 [ZMOD lucasU P Q d] := by
      rw [Int.modEq_zero_iff_dvd]
      obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hXn
      refine ⟨-w, ?_⟩
      rw [← hn_eq, Nat.cast_mul] at hw
      linear_combination -hw
    have h2' : (k' : ℤ) * ((d : ℤ) * X - c) ≡ 0 [ZMOD lucasU P Q d] := by
      rw [Int.modEq_zero_iff_dvd]
      obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hXk
      refine ⟨-w, ?_⟩
      rw [← hk_eq, Nat.cast_mul] at hw
      linear_combination -hw
    have hbez := Nat.gcd_eq_gcd_ab n' k'
    rw [hcop_nk.gcd_eq_one, Nat.cast_one] at hbez
    have hXc : (d : ℤ) * X - c ≡ 0 [ZMOD lucasU P Q d] := by
      have hlin : (n' : ℤ) * ((d : ℤ) * X - c) * Nat.gcdA n' k' +
          (k' : ℤ) * ((d : ℤ) * X - c) * Nat.gcdB n' k' = (d : ℤ) * X - c := by
        calc (n' : ℤ) * ((d : ℤ) * X - c) * Nat.gcdA n' k' +
            (k' : ℤ) * ((d : ℤ) * X - c) * Nat.gcdB n' k'
          _ = ((n' : ℤ) * Nat.gcdA n' k' + (k' : ℤ) * Nat.gcdB n' k') *
              ((d : ℤ) * X - c) := by ring
          _ = 1 * ((d : ℤ) * X - c) := by rw [← hbez]
          _ = (d : ℤ) * X - c := one_mul _
      rw [← hlin]
      simpa using (h1'.mul_right (Nat.gcdA n' k')).add (h2'.mul_right (Nat.gcdB n' k'))
    rw [Int.modEq_zero_iff_dvd] at hXc
    obtain ⟨w, hw⟩ := hXc
    have hcu : c * u_n ≡ (d : ℤ) * X * u_n [ZMOD lucasU P Q n] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨w, ?_⟩
      calc (d : ℤ) * X * u_n - c * u_n = ((d : ℤ) * X - c) * u_n := by ring
        _ = lucasU P Q d * w * u_n := by rw [hw]
        _ = (lucasU P Q d * u_n) * w := by ring
        _ = lucasU P Q n * w := by rw [hUn_fac]
    have hqc : q ≡ c * u_n [ZMOD lucasU P Q n] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-M, by rw [hq_eq]; ring⟩
    exact hqc.trans hcu
  split_ifs with hcase
  · have hcase' : Even k ∧ Even n ∧ Odd k' ∧ Odd n' :=
      ⟨hcase.2.1, hcase.1, hcase.2.2.2, hcase.2.2.1⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcase h] at hstep_n
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcase' h, Nat.mul_comm n k,
      show k * n - n - k = k * n - k - n by omega] at hstep_k
    have hstep_n' : (n : ℤ) * (lucasU P Q (d + 1) * Q ^ ((k * n - k - n) / 2)) ≡
        c * (n' : ℤ) [ZMOD lucasU P Q d] := by
      simpa only [mul_assoc] using hstep_n
    have hstep_k' : (k : ℤ) * (lucasU P Q (d + 1) * Q ^ ((k * n - k - n) / 2)) ≡
        c * (k' : ℤ) [ZMOD lucasU P Q d] := by
      simpa only [mul_assoc] using hstep_k
    have hres := hbezout _ hstep_n' hstep_k'
    have hring : (d : ℤ) * (lucasU P Q (d + 1) * Q ^ ((k * n - k - n) / 2)) * u_n =
        (d : ℤ) * lucasU P Q (d + 1) * u_n * Q ^ ((k * n - k - n) / 2) := by ring
    rwa [hring] at hres
  · have hcase' : ¬ (Even k ∧ Even n ∧ Odd k' ∧ Odd n') :=
      fun h ↦ hcase ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcase] at hstep_n
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcase', Nat.mul_comm n k,
      show k * n - n - k + d = k * n - k - n + d by omega] at hstep_k
    have hres := hbezout _ hstep_n hstep_k
    have hring : (d : ℤ) * Q ^ ((k * n - k - n + d) / 2) * u_n =
        (d : ℤ) * u_n * Q ^ ((k * n - k - n + d) / 2) := by ring
    rwa [hring] at hres

/-! ### Theorem 4.2 -/

/-- Closed form for Mersenne Lucas numbers `U_n(3, 2) = 2^n - 1`. -/
theorem lucasU_three_two_eq_two_pow_sub_one (n : ℕ) :
    lucasU 3 2 n = (2 : ℤ) ^ n - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more n ih0 ih1 =>
    rw [lucasU_add_two, ih0, ih1, pow_succ', pow_succ']
    ring

/-- **Theorem 4.2, Equation (19)** of `arXiv:2306.13638v1`:
- if `n` is odd, `F_{k n + 1} ≡ F_{k + 1} (-1)^{k(n-1)/2} [ZMOD F_k]`,
- if `n` is even, `F_{k n + 1} ≡ (-1)^{k n / 2} [ZMOD F_k]`. -/
theorem fib_mul_add_one_modEq (k n : ℕ) :
    (Odd n → (Nat.fib (k * n + 1) : ℤ) ≡
      (Nat.fib (k + 1) : ℤ) * (-1 : ℤ) ^ (k * (n - 1) / 2) [ZMOD (Nat.fib k : ℤ)]) ∧
    (Even n → (Nat.fib (k * n + 1) : ℤ) ≡
      (-1 : ℤ) ^ (k * n / 2) [ZMOD (Nat.fib k : ℤ)]) := by
  have h := lucasU_mul_add_one_modEq (1 : ℤ) (-1) k n
  simpa only [lucasU_one_neg_one_eq_fib] using h

/-- **Theorem 4.2, Equation (20)** of `arXiv:2306.13638v1`: for `1 ≤ k`,
- if `n` is odd, `F_{k n} / F_k ≡ n * (-1)^{k(n-1)/2} [ZMOD F_k]`,
- if `n` is even, `F_{k n} / F_k ≡ n * F_{k + 1} * (-1)^{k(n-2)/2} [ZMOD F_k]`. -/
theorem fib_mul_div_modEq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Odd n → ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡
      (n : ℤ) * (-1 : ℤ) ^ (k * (n - 1) / 2) [ZMOD (Nat.fib k : ℤ)]) ∧
    (Even n → ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡
      (n : ℤ) * (Nat.fib (k + 1) : ℤ) * (-1 : ℤ) ^ (k * (n - 2) / 2) [ZMOD (Nat.fib k : ℤ)]) := by
  have hFk : (Nat.fib k : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  have hUk : lucasU (1 : ℤ) (-1) k ≠ 0 := by
    rwa [lucasU_one_neg_one_eq_fib]
  have h := lucasU_mul_div_modEq (1 : ℤ) (-1) k hUk n
  simpa only [lucasU_one_neg_one_eq_fib, Int.natCast_ediv] using h

/-- **Theorem 4.2, Equation (21)** of `arXiv:2306.13638v1`: for `1 ≤ k`,
`1 ≤ n`, and `d = Nat.gcd n k`,
- if `n, k` are even and `n / d, k / d` are odd, then
  `F_{k n} / F_k ≡ d * (F_n / F_d) * F_{d + 1} * (-1)^{(k n - k - n) / 2} [ZMOD F_n]`;
- otherwise,
  `F_{k n} / F_k ≡ d * (F_n / F_d) * (-1)^{(k n - k - n + d) / 2} [ZMOD F_n]`. -/
theorem fib_mul_div_modEq_fib {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    let d := Nat.gcd n k
    if Even n ∧ Even k ∧ Odd (n / d) ∧ Odd (k / d) then
      ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡
        (d : ℤ) * ((Nat.fib n / Nat.fib d : ℕ) : ℤ) * (Nat.fib (d + 1) : ℤ) *
          (-1 : ℤ) ^ ((k * n - k - n) / 2) [ZMOD (Nat.fib n : ℤ)]
    else
      ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡
        (d : ℤ) * ((Nat.fib n / Nat.fib d : ℕ) : ℤ) *
          (-1 : ℤ) ^ ((k * n - k - n + d) / 2) [ZMOD (Nat.fib n : ℤ)] := by
  have hUk : lucasU (1 : ℤ) (-1) k ≠ 0 := by
    rw [lucasU_one_neg_one_eq_fib]
    exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  have hUn : lucasU (1 : ℤ) (-1) n ≠ 0 := by
    rw [lucasU_one_neg_one_eq_fib]
    exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  have h := lucasU_mul_div_modEq_lucasU (isCoprime_one_left (x := (-1 : ℤ))) hk hn hUk hUn
  dsimp only at h ⊢
  simp only [lucasU_one_neg_one_eq_fib, ← Int.natCast_ediv] at h
  split_ifs at h ⊢ with hcase
  · have hring : (Nat.gcd n k : ℤ) * (Nat.fib (Nat.gcd n k + 1) : ℤ) *
        ((Nat.fib n / Nat.fib (Nat.gcd n k) : ℕ) : ℤ) * (-1 : ℤ) ^ ((k * n - k - n) / 2) =
        (Nat.gcd n k : ℤ) * ((Nat.fib n / Nat.fib (Nat.gcd n k) : ℕ) : ℤ) *
          (Nat.fib (Nat.gcd n k + 1) : ℤ) * (-1 : ℤ) ^ ((k * n - k - n) / 2) := by ring
    rwa [hring] at h
  · exact h

private lemma two_pow_modEq_one_of_dvd {d m : ℕ} (hdm : d ∣ m) :
    (2 : ℤ) ^ m ≡ 1 [ZMOD (2 : ℤ) ^ d - 1] := by
  obtain ⟨t, rfl⟩ := hdm
  rw [pow_mul]
  have hbase : (2 : ℤ) ^ d ≡ 1 [ZMOD (2 : ℤ) ^ d - 1] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  simpa only [one_pow] using hbase.pow t

/-- **Theorem 4.2, Equation (22)** of `arXiv:2306.13638v1`: for `1 ≤ k`,
`1 ≤ n`, and `d = Nat.gcd n k`,
`(2^{k n} - 1) / (2^k - 1) ≡ d * ((2^n - 1) / (2^d - 1)) [MOD 2^n - 1]`. -/
theorem mersenne_mul_div_modEq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (2 ^ (k * n) - 1) / (2 ^ k - 1) ≡
      Nat.gcd n k * ((2 ^ n - 1) / (2 ^ Nat.gcd n k - 1)) [MOD 2 ^ n - 1] := by
  rw [← Int.natCast_modEq_iff (a := (2 ^ (k * n) - 1) / (2 ^ k - 1))
    (b := Nat.gcd n k * ((2 ^ n - 1) / (2 ^ Nat.gcd n k - 1))) (n := 2 ^ n - 1),
    Nat.cast_mul, Int.natCast_ediv, Int.natCast_ediv]
  set d := Nat.gcd n k
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k hn
  have hcast : ∀ m : ℕ, 1 ≤ m → (((2 ^ m - 1 : ℕ) : ℤ)) = lucasU (3 : ℤ) 2 m := by
    intro m hm
    have hle : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      lucasU_three_two_eq_two_pow_sub_one]
  have hne : ∀ m : ℕ, 1 ≤ m → lucasU (3 : ℤ) 2 m ≠ 0 := by
    intro m hm
    rw [lucasU_three_two_eq_two_pow_sub_one]
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ m := by
      calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    omega
  rw [hcast (k * n) (Nat.mul_pos hk hn), hcast k hk, hcast n hn, hcast d hd_pos]
  have hPQ : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have h := lucasU_mul_div_modEq_lucasU hPQ hk hn (hne k hk) (hne n hn)
  dsimp only at h
  have hUd_dvd_Un : lucasU (3 : ℤ) 2 d ∣ lucasU (3 : ℤ) 2 n :=
    lucasU_dvd_of_dvd (3 : ℤ) 2 (Nat.gcd_dvd_left n k)
  have hUn_fac : lucasU (3 : ℤ) 2 d * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) =
      lucasU (3 : ℤ) 2 n :=
    Int.mul_ediv_cancel' hUd_dvd_Un
  have hlift : ∀ X : ℤ, X ≡ 1 [ZMOD lucasU (3 : ℤ) 2 d] →
      (d : ℤ) * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) * X ≡
        (d : ℤ) * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) [ZMOD lucasU (3 : ℤ) 2 n] := by
    intro X hX
    rw [Int.modEq_iff_dvd] at hX ⊢
    obtain ⟨t, ht⟩ := hX
    refine ⟨(d : ℤ) * t, ?_⟩
    calc (d : ℤ) * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) -
          (d : ℤ) * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) * X
      _ = (d : ℤ) * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) * (1 - X) := by ring
      _ = (d : ℤ) * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) * (lucasU (3 : ℤ) 2 d * t) := by
          rw [ht]
      _ = lucasU (3 : ℤ) 2 n * ((d : ℤ) * t) := by
          conv_rhs => rw [← hUn_fac]
          ring
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_eq : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hn'_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)) hd_pos
  have hk'_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)) hd_pos
  have hd_eq : Nat.gcd n k = d := rfl
  rw [hd_eq] at h
  split_ifs at h with hcase
  · have hrear : (d : ℤ) * lucasU (3 : ℤ) 2 (d + 1) * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) *
        (2 : ℤ) ^ ((k * n - k - n) / 2) =
        (d : ℤ) * (lucasU (3 : ℤ) 2 n / lucasU (3 : ℤ) 2 d) *
          (lucasU (3 : ℤ) 2 (d + 1) * (2 : ℤ) ^ ((k * n - k - n) / 2)) := by ring
    rw [hrear] at h
    refine h.trans (hlift _ ?_)
    obtain ⟨hdb, _, hb_odd, ha_odd⟩ := hcase
    have hdb' : Even (d * (n / d)) := by rwa [hn_eq]
    obtain ⟨_, _, _, hdvd_exp⟩ := exp_case_even_odd hd_pos hk'_pos hn'_pos hdb' hb_odd ha_odd
    rw [hn_eq, hk_eq, Nat.mul_comm n k] at hdvd_exp
    rw [lucasU_three_two_eq_two_pow_sub_one]
    have hU_succ : lucasU (3 : ℤ) 2 (d + 1) ≡ 1 [ZMOD (2 : ℤ) ^ d - 1] := by
      rw [lucasU_three_two_eq_two_pow_sub_one, pow_succ', Int.modEq_iff_dvd]
      exact ⟨-2, by ring⟩
    simpa only [one_mul] using hU_succ.mul (two_pow_modEq_one_of_dvd hdvd_exp)
  · refine h.trans (hlift _ ?_)
    have hcop_nk : Nat.Coprime (n / d) (k / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcase' : ¬ (Even (d * (n / d)) ∧ Even (d * (k / d)) ∧ Odd (n / d) ∧ Odd (k / d)) := by
      rwa [hn_eq, hk_eq]
    obtain ⟨_, _, hdvd_exp⟩ := exp_case_other hd_pos hk'_pos hn'_pos hcop_nk hcase'
    rw [hn_eq, hk_eq, Nat.mul_comm n k] at hdvd_exp
    rw [lucasU_three_two_eq_two_pow_sub_one]
    exact two_pow_modEq_one_of_dvd hdvd_exp

end Papers.arxiv_2306_13638
