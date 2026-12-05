module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On power basis of a class of number fields", arXiv:2303.03138,
   https://arxiv.org/abs/2303.03138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_03138.Quadrinomial

/-!
# Double-Root Factorization of Quadrinomials Modulo Prime Divisors

This file establishes the modulo-`p` double-root factorization of a quadrinomial
`f(x) = x^n + a x^2 + b x + c ∈ ℤ[x]` with `b^2 = 4ac` at a prime `p ∣ D_f` with `p ∤ b`,
used in Case (5) of Theorem 1.1 of Jakhar, Kaur, and Kumar (`arXiv:2303.03138`).

## Main results

* `Papers.«arxiv-2303.03138».quadrinomial_mod_prime_double_root_factor`: when `p ∤ b` and
  `p ∣ D_f` (with `n ≥ 3` and `b^2 = 4ac`), `p` is odd, `p ∤ n(n - 2)`, and `f(x) mod p`
  factors as `(x - u)^2 * h̄(x)` with `h̄` monic, separable, and `h̄(u) ≠ 0`, where
  `u = -nb / (2(n - 2)a) mod p`.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace Papers.arxiv_2303_03138

/-- When `p ∤ b` and `p ∣ D_f` (with `n ≥ 3` and `b^2 = 4ac`), `p` is odd, `p ∤ n(n - 2)`, and
`f(x) mod p` factors as `(x - u)^2 * h̄(x)` with `h̄` monic, separable, and `h̄(u) ≠ 0`, where
`u = -nb / (2(n - 2)a) mod p`. -/
theorem quadrinomial_mod_prime_double_root_factor {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) {p : ℕ} [Fact p.Prime]
    (hpD : (p : ℤ) ∣ (quadrinomial a b c n).discr) (hpb : ¬ (p : ℤ) ∣ b) :
    p ≠ 2 ∧ ¬ p ∣ n ∧ ¬ (p : ℤ) ∣ (n - 2 : ℤ) ∧
      ∃ (u : ZMod p) (hbar : (ZMod p)[X]),
        u = -((n : ZMod p) * (b : ZMod p)) / (2 * ((n : ZMod p) - 2) * (a : ZMod p)) ∧
        hbar.Monic ∧ Separable hbar ∧ hbar.eval u ≠ 0 ∧
        (quadrinomial a b c n).map (Int.castRingHom (ZMod p)) = (X - C u) ^ 2 * hbar := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    apply hpb
    exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n := 2)
      (by rw [hb]; exact ⟨2 * a * c, by ring⟩)
  have hp2_ndvd : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) h2)
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hpa : ¬ (p : ℤ) ∣ a := fun h =>
    hpb (hp_prime.dvd_of_dvd_pow (n := 2)
      (by rw [hb]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 4) c))
  have hpc : ¬ (p : ℤ) ∣ c := fun h =>
    hpb (hp_prime.dvd_of_dvd_pow (n := 2) (by rw [hb]; exact dvd_mul_of_dvd_right h _))
  have hpn : ¬ p ∣ n := by
    intro hpn
    rw [discr_quadrinomial a b c hn hb] at hpD
    have hunit : IsUnit ((-1 : ℤ) ^ (n * (n - 1) / 2)) := isUnit_one.neg.pow _
    have hpD' := hunit.dvd_mul_left.mp hpD
    have hterm1 : (p : ℤ) ∣ (n : ℤ) ^ n * c ^ (n - 1) :=
      dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.mpr hpn) (by omega)) _
    have hterm2 : (p : ℤ) ∣ (-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n :=
      (dvd_add_right hterm1).mp hpD'
    have h2b : (2 : ℤ) ∣ b :=
      (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n := 2)
        (by rw [hb]; exact ⟨2 * a * c, by ring⟩)
    have h2b_eq : 2 * (b / 2) = b := Int.mul_ediv_cancel' h2b
    have hp_bhalf : ¬ (p : ℤ) ∣ b / 2 := fun h => hpb (h2b_eq ▸ dvd_mul_of_dvd_right h 2)
    have h4 : (p : ℤ) ∣ (2 : ℤ) ^ 2 * ((n - 2 : ℤ) ^ (n - 2) * (b / 2) ^ n) := by
      have : (-1 : ℤ) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n =
          (-1) ^ n * ((2 : ℤ) ^ 2 * ((n - 2 : ℤ) ^ (n - 2) * (b / 2) ^ n)) := by ring
      rw [this] at hterm2
      exact (IsUnit.dvd_mul_left (isUnit_one.neg.pow n)).mp hterm2
    rcases hp_prime.dvd_or_dvd h4 with h2 | hrest
    · exact hp2_ndvd (hp_prime.dvd_of_dvd_pow h2)
    · rcases hp_prime.dvd_or_dvd hrest with hn2 | hbn
      · have hn2_nat : p ∣ n - 2 := by
          have hdvd : (p : ℤ) ∣ ((n - 2 : ℕ) : ℤ) := by
            have := hp_prime.dvd_of_dvd_pow hn2
            rwa [Nat.cast_sub (by omega)]
          exact Int.natCast_dvd_natCast.mp hdvd
        have hp_sub : p ∣ n - (n - 2) := Nat.dvd_sub hpn hn2_nat
        rw [show n - (n - 2) = 2 by omega] at hp_sub
        exact hp2_ndvd (Int.natCast_dvd_natCast.mpr hp_sub)
      · exact hp_bhalf (hp_prime.dvd_of_dvd_pow hbn)
  have hpn2 : ¬ (p : ℤ) ∣ (n - 2 : ℤ) := by
    intro hpn2
    rw [discr_quadrinomial a b c hn hb] at hpD
    have hunit : IsUnit ((-1 : ℤ) ^ (n * (n - 1) / 2)) := isUnit_one.neg.pow _
    have hpD' := hunit.dvd_mul_left.mp hpD
    have hn2_ne0 : n - 2 ≠ 0 := by omega
    have hterm2 : (p : ℤ) ∣ (-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hpn2 hn2_ne0) ((-1 : ℤ) ^ n * 4)) _
    have hterm1 : (p : ℤ) ∣ (n : ℤ) ^ n * c ^ (n - 1) := (dvd_add_left hterm2).mp hpD'
    rcases hp_prime.dvd_or_dvd hterm1 with h1 | h2
    · exact hpn (Int.natCast_dvd_natCast.mp (hp_prime.dvd_of_dvd_pow h1))
    · exact hpc (hp_prime.dvd_of_dvd_pow h2)
  refine ⟨hp_ne2, hpn, hpn2, ?_⟩
  have ha_mod : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hb_mod : (b : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc_mod : (c : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2_mod : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by exact_mod_cast h0))
  have hn_mod : (n : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have hn2_mod : ((n : ZMod p) - 2) ≠ 0 := by
    intro h0
    apply hpn2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h0
  let u : ZMod p := -((n : ZMod p) * (b : ZMod p)) / (2 * ((n : ZMod p) - 2) * (a : ZMod p))
  have hu_ne : u ≠ 0 := by
    dsimp only [u]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn_mod hb_mod))
      (mul_ne_zero (mul_ne_zero h2_mod hn2_mod) ha_mod)
  set fbar : (ZMod p)[X] := (quadrinomial a b c n).map (Int.castRingHom (ZMod p))
  have hfbar_eq : fbar = X ^ n + C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p) := by
    simp [fbar, map_quadrinomial]
  have hb_mod_sq : (b : ZMod p) ^ 2 = 4 * (a : ZMod p) * (c : ZMod p) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hb
  have heval_u : fbar.eval u = 0 := by
    have hnum0 : (quadrinomialEvalNum a b c n : ZMod p) = 0 := by
      have hrel := congrArg (Int.cast : ℤ → ZMod p) (c_pow_mul_quadrinomialEvalNum_eq a b c hn hb)
      push_cast at hrel
      have hpD_mod : ((quadrinomial a b c n).discr : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpD
      rw [hpD_mod, mul_zero] at hrel
      rcases mul_eq_zero.mp hrel with h1 | h2
      · exact absurd (eq_zero_of_pow_eq_zero h1) hc_mod
      · exact h2
    have hden : (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ n ≠ 0 :=
      pow_ne_zero n (mul_ne_zero (mul_ne_zero h2_mod ha_mod) hn2_mod)
    have hnum_eval : (quadrinomialEvalNum a b c n : ZMod p) =
        (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ n * fbar.eval u := by
      have hn1 : n - 1 + 1 = n := by omega
      have hn2' : n - 2 + 2 = n := by omega
      simp only [quadrinomialEvalNum_def, hfbar_eq, eval_add, eval_mul, eval_C, eval_pow, eval_X,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_sub,
        Int.cast_natCast, Int.cast_ofNat]
      have hpow2 : (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ n =
          (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ (n - 2) *
            (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ 2 := by
        rw [← pow_add, hn2']
      have hpow1 : (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ n =
          (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ (n - 1) *
            (2 * (a : ZMod p) * ((n : ZMod p) - 2)) := by
        rw [← pow_succ, hn1]
      have hu_mul : 2 * (a : ZMod p) * ((n : ZMod p) - 2) * u = -(n : ZMod p) * (b : ZMod p) := by
        simp only [u]
        field_simp
      rw [mul_add, mul_add, mul_add]
      have ht2 : (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ n * ((a : ZMod p) * u ^ 2) =
          (a : ZMod p) * (-(n : ZMod p) * (b : ZMod p)) ^ 2 *
            (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ (n - 2) := by
        rw [hpow2, ← hu_mul]
        ring
      have ht1 : (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ n * ((b : ZMod p) * u) =
          (b : ZMod p) * (-(n : ZMod p) * (b : ZMod p)) *
            (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ (n - 1) := by
        rw [hpow1, ← hu_mul]
        ring
      have hu_pow : (2 * (a : ZMod p) * ((n : ZMod p) - 2)) ^ n * u ^ n =
          (-(n : ZMod p) * (b : ZMod p)) ^ n := by
        rw [← mul_pow, hu_mul]
      rw [ht2, ht1, hu_pow, mul_comm (c : ZMod p)]
    rw [hnum_eval] at hnum0
    exact (mul_eq_zero.mp hnum0).resolve_left hden
  have hfbar_deriv : fbar.derivative =
      C (n : ZMod p) * X ^ (n - 1) + C (2 * (a : ZMod p)) * X + C (b : ZMod p) := by
    simp only [hfbar_eq, derivative_add, derivative_X_pow, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_X, mul_one, C_eq_natCast, C_ofNat, C_mul]
    ring
  have hderiv_u : fbar.derivative.eval u = 0 := by
    have hn1 : n - 1 + 1 = n := by omega
    have hun_eq :
        u ^ n = -(C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)).eval u := by
      have h0 := heval_u
      simp only [hfbar_eq, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0 ⊢
      linear_combination h0
    have hun_mul : u * ((n : ZMod p) * u ^ (n - 1)) = (n : ZMod p) * u ^ n := by
      calc u * ((n : ZMod p) * u ^ (n - 1))
          = (n : ZMod p) * (u ^ (n - 1) * u) := by ring
        _ = (n : ZMod p) * u ^ n := by rw [← pow_succ, hn1]
    have hquad_val : (C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)).eval u =
        (b : ZMod p) ^ 2 / (((n : ZMod p) - 2) ^ 2 * (a : ZMod p)) := by
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, u]
      field_simp
      linear_combination -(((n : ZMod p) - 2) ^ 2) * hb_mod_sq
    apply mul_left_cancel₀ hu_ne
    simp only [hfbar_deriv, eval_add, eval_mul, eval_C, eval_pow, eval_X, mul_zero]
    rw [mul_add, mul_add, hun_mul, hun_eq, hquad_val]
    simp only [u]
    field_simp
    ring
  obtain ⟨qbar, hqbar⟩ := dvd_iff_isRoot.mpr heval_u
  have hqbar_u : qbar.eval u = 0 := by
    have hd := congrArg (Polynomial.eval u) (congrArg Polynomial.derivative hqbar)
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, hderiv_u] at hd
    exact hd.symm
  obtain ⟨hbar, hhbar⟩ := dvd_iff_isRoot.mpr hqbar_u
  have hfbar_fac : fbar = (X - C u) ^ 2 * hbar := by
    rw [hqbar, hhbar, sq]
    ring
  have hmon_hbar : hbar.Monic := by
    have hmon_f : fbar.Monic := by
      rw [hfbar_eq]
      have hlt : (C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)).degree <
          (X ^ n : (ZMod p)[X]).degree := by
        rw [degree_X_pow]
        have hd2 : (C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)).degree ≤ 2 := by
          refine (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le ?_ ?_)) ?_)
          · exact degree_C_mul_X_pow_le 2 _
          · exact (degree_C_mul_X_le _).trans (WithBot.coe_le_coe.mpr (by decide))
          · exact degree_C_le.trans (WithBot.coe_le_coe.mpr (by decide))
        exact lt_of_le_of_lt hd2 (by exact_mod_cast (by omega : 2 < n))
      rw [add_assoc (X ^ n), add_assoc (X ^ n)]
      exact (monic_X_pow n).add_of_left hlt
    rw [hfbar_fac] at hmon_f
    exact ((monic_X_sub_C u).pow 2).of_mul_monic_left hmon_f
  have hhbar_u : hbar.eval u ≠ 0 := by
    intro hu0
    have hd2_fac : (Polynomial.derivative (Polynomial.derivative fbar)).eval u = 0 := by
      have hd1 : fbar.derivative = (X - C u) * (2 * hbar + (X - C u) * hbar.derivative) := by
        rw [hfbar_fac, sq]
        simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
        ring
      have hd2 : Polynomial.derivative (Polynomial.derivative fbar) =
          (2 * hbar + (X - C u) * hbar.derivative) +
            (X - C u) * (2 * hbar + (X - C u) * hbar.derivative).derivative := by
        rw [hd1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      rw [hd2]
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_ofNat,
        sub_self, zero_mul, add_zero, hu0, mul_zero]
    have hn1 : n - 1 + 1 = n := by omega
    have hn2' : n - 2 + 1 = n - 1 := by omega
    have hdd : Polynomial.derivative (Polynomial.derivative fbar) =
        C ((n : ZMod p) * ((n - 1 : ℕ) : ZMod p)) * X ^ (n - 2) + C (2 * (a : ZMod p)) := by
      have hsub : n - 1 - 1 = n - 2 := by omega
      simp only [hfbar_deriv, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X_pow, hsub, derivative_X, mul_one, add_zero, C_mul]
      ring
    have hun1 : (n : ZMod p) * u ^ (n - 1) = 2 * (b : ZMod p) / ((n : ZMod p) - 2) := by
      have h0 := hderiv_u
      simp only [hfbar_deriv, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0
      have hlin_u : 2 * (a : ZMod p) * u + (b : ZMod p) =
          -2 * (b : ZMod p) / ((n : ZMod p) - 2) := by
        simp only [u]
        field_simp
        ring
      linear_combination h0 - hlin_u
    have hu_mul_dd : u * (Polynomial.derivative (Polynomial.derivative fbar)).eval u =
        (b : ZMod p) := by
      simp only [hdd, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      have hpow : u * u ^ (n - 2) = u ^ (n - 1) := by
        conv_rhs => rw [← hn2', pow_succ']
      have hn1_cast : ((n - 1 : ℕ) : ZMod p) = (n : ZMod p) - 1 := by
        have : ((n - 1 + 1 : ℕ) : ZMod p) = (n : ZMod p) := by rw [hn1]
        push_cast at this
        linear_combination this
      calc u * ((n : ZMod p) * ((n - 1 : ℕ) : ZMod p) * u ^ (n - 2) + 2 * (a : ZMod p))
          = ((n - 1 : ℕ) : ZMod p) * ((n : ZMod p) * (u * u ^ (n - 2))) +
              2 * (a : ZMod p) * u := by ring
        _ = ((n : ZMod p) - 1) * (2 * (b : ZMod p) / ((n : ZMod p) - 2)) +
              2 * (a : ZMod p) * u := by rw [hpow, hn1_cast, hun1]
        _ = (b : ZMod p) := by
            simp only [u]
            field_simp
            ring
    rw [hd2_fac, mul_zero] at hu_mul_dd
    exact hb_mod hu_mul_dd.symm
  have hrem_id : C (n : ZMod p) * fbar - fbar.derivative * X =
      C ((a : ZMod p) * ((n : ZMod p) - 2)) * X ^ 2 +
        C ((b : ZMod p) * ((n : ZMod p) - 1)) * X + C ((n : ZMod p) * (c : ZMod p)) := by
    have hn1 : n - 1 + 1 = n := by omega
    have hXn : X ^ (n - 1) * (X : (ZMod p)[X]) = X ^ n := by
      conv_rhs => rw [← hn1, pow_succ]
    calc C (n : ZMod p) * fbar - fbar.derivative * X
        = C (n : ZMod p) * (X ^ n + C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)) -
            (C (n : ZMod p) * X ^ (n - 1) + C (2 * (a : ZMod p)) * X + C (b : ZMod p)) * X := by
          rw [hfbar_deriv, hfbar_eq]
      _ = C (n : ZMod p) * (X ^ n - X ^ (n - 1) * X) +
            C ((a : ZMod p) * ((n : ZMod p) - 2)) * X ^ 2 +
            C ((b : ZMod p) * ((n : ZMod p) - 1)) * X + C ((n : ZMod p) * (c : ZMod p)) := by
          simp only [C_mul, C_sub, C_ofNat, C_1]
          ring
      _ = C ((a : ZMod p) * ((n : ZMod p) - 2)) * X ^ 2 +
            C ((b : ZMod p) * ((n : ZMod p) - 1)) * X + C ((n : ZMod p) * (c : ZMod p)) := by
          rw [hXn, sub_self, mul_zero, zero_add]
  have hrem_fac : C ((a : ZMod p) * ((n : ZMod p) - 2)) * X ^ 2 +
      C ((b : ZMod p) * ((n : ZMod p) - 1)) * X + C ((n : ZMod p) * (c : ZMod p)) =
      C ((a : ZMod p) * ((n : ZMod p) - 2)) *
        (X - C (-(b : ZMod p) / (2 * (a : ZMod p)))) * (X - C u) := by
    have h1 : (n : ZMod p) * (c : ZMod p) =
        ((a : ZMod p) * ((n : ZMod p) - 2)) * (-(b : ZMod p) / (2 * (a : ZMod p))) * u := by
      simp only [u]
      field_simp
      rw [hb_mod_sq]
      ring
    have h2 : (b : ZMod p) * ((n : ZMod p) - 1) =
        -((a : ZMod p) * ((n : ZMod p) - 2)) * (-(b : ZMod p) / (2 * (a : ZMod p)) + u) := by
      simp only [u]
      field_simp
      ring
    simp only [h1, h2, C_mul, C_neg, C_add]
    ring
  have hbar_sep : Separable hbar := by
    rw [Polynomial.separable_def]
    set g := EuclideanDomain.gcd hbar hbar.derivative
    have hg_unit : IsUnit g := by
      by_contra hg_nu
      have hg_ne0 : g ≠ 0 := fun h0 =>
        hmon_hbar.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      obtain ⟨q, hq, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne0
      have hq_h : q ∣ hbar := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_left _ _)
      have hq_hd : q ∣ hbar.derivative := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_right _ _)
      have hq_f : q ∣ fbar := by
        rw [hfbar_fac]
        exact dvd_mul_of_dvd_right hq_h _
      have hq_fd : q ∣ fbar.derivative := by
        have hd_fac : fbar.derivative =
            (X - C u) * (2 * hbar + (X - C u) * hbar.derivative) := by
          rw [hfbar_fac, sq]
          simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
          ring
        rw [hd_fac]
        exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hq_h 2)
          (dvd_mul_of_dvd_right hq_hd _)) _
      have hq_rem : q ∣ C ((a : ZMod p) * ((n : ZMod p) - 2)) *
          (X - C (-(b : ZMod p) / (2 * (a : ZMod p)))) * (X - C u) := by
        rw [← hrem_fac, ← hrem_id]
        exact dvd_sub (dvd_mul_of_dvd_right hq_f _) (dvd_mul_of_dvd_left hq_fd _)
      have hlead_unit : IsUnit (C ((a : ZMod p) * ((n : ZMod p) - 2))) :=
        isUnit_C.mpr (Ne.isUnit (mul_ne_zero ha_mod hn2_mod))
      rcases hq.prime.dvd_or_dvd hq_rem with hq1 | hq_u
      · rcases hq.prime.dvd_or_dvd hq1 with hq_c | hq_g1
        · exact hq.not_isUnit (isUnit_of_dvd_unit hq_c hlead_unit)
        · have hg1_dvd_q : X - C (-(b : ZMod p) / (2 * (a : ZMod p))) ∣ q :=
            (hq.associated_of_dvd (irreducible_X_sub_C _) hq_g1).symm.dvd
          have hroot : fbar.derivative.eval (-(b : ZMod p) / (2 * (a : ZMod p))) = 0 :=
            dvd_iff_isRoot.mp (dvd_trans hg1_dvd_q hq_fd)
          have hfd_ne : fbar.derivative.eval (-(b : ZMod p) / (2 * (a : ZMod p))) ≠ 0 := by
            simp only [hfbar_deriv, eval_add, eval_mul, eval_C, eval_pow, eval_X]
            have hlin0 :
                2 * (a : ZMod p) * (-(b : ZMod p) / (2 * (a : ZMod p))) + (b : ZMod p) = 0 := by
              field_simp
              ring
            rw [add_assoc, hlin0, add_zero]
            refine mul_ne_zero hn_mod (pow_ne_zero _ ?_)
            exact div_ne_zero (neg_ne_zero.mpr hb_mod) (mul_ne_zero h2_mod ha_mod)
          exact hfd_ne hroot
      · have hu_dvd_q : X - C u ∣ q :=
          (hq.associated_of_dvd (irreducible_X_sub_C u) hq_u).symm.dvd
        exact hhbar_u (dvd_iff_isRoot.mp (dvd_trans hu_dvd_q hq_h))
    obtain ⟨u_g, hu_g⟩ := hg_unit
    have huv := EuclideanDomain.gcd_eq_gcd_ab hbar hbar.derivative
    refine ⟨((u_g⁻¹ : (ZMod p)[X]ˣ) : (ZMod p)[X]) * EuclideanDomain.gcdA hbar hbar.derivative,
      ((u_g⁻¹ : (ZMod p)[X]ˣ) : (ZMod p)[X]) * EuclideanDomain.gcdB hbar hbar.derivative, ?_⟩
    calc ↑u_g⁻¹ * EuclideanDomain.gcdA hbar hbar.derivative * hbar +
            ↑u_g⁻¹ * EuclideanDomain.gcdB hbar hbar.derivative * hbar.derivative
        = ↑u_g⁻¹ * (hbar * EuclideanDomain.gcdA hbar hbar.derivative +
            hbar.derivative * EuclideanDomain.gcdB hbar hbar.derivative) := by ring
      _ = ↑u_g⁻¹ * g := by rw [← huv]
      _ = ↑u_g⁻¹ * (u_g : (ZMod p)[X]) := by rw [hu_g]
      _ = 1 := Units.inv_mul u_g
  exact ⟨u, hbar, rfl, hmon_hbar, hbar_sep, hhbar_u, hfbar_fac⟩

end Papers.arxiv_2303_03138
