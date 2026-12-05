module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Huang, "Privacy-Preserving Online
   Sharing Charging Pile Scheme with Different Needs Matching", arXiv:2301.13511,
   https://arxiv.org/abs/2301.13511, DOI: https://doi.org/10.5121/csit.2023.130212. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Foundations.Data.ZMod.SquareModulus
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import CslibFrontier.Foundations.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Paillier Cryptosystem and Parameter Optimization (Sections 2.1, 2.2, 3.2, 3.3, 4.2)

Formalizes the standard Paillier homomorphic cryptosystem with arbitrary valid generator `g` and
Carmichael exponent `λ = lcm (p - 1) (q - 1)` (Equations (1)–(2), (6)–(9), (17)–(18), (23)),
together with the parameter-optimized Paillier scheme taking `g = n + 1` and decryption exponent
`κ = τ * λ` with `τ * λ ≡ 1 [MOD n]` (Equations (3)–(5), (21)–(22), (24)) from
Zhiyu Huang, *Privacy-Preserving Online Sharing Charging Pile Scheme with Different Needs Matching*
(`arXiv:2301.13511`), built directly on `CslibFrontier.Crypto.Computational.Paillier.*` and
`CslibFrontier.Foundations.Data.ZMod.SquareModulus` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2301_13511.PaillierKey`: a valid Paillier key `(p, q, g)` satisfying the
  Section 2.1 `KeyGen` condition `gcd(L(g ^ λ mod n ^ 2), n) = 1`.
* `Papers.arxiv_2301_13511.PaillierKey.encrypt`, `Papers.arxiv_2301_13511.PaillierKey.decrypt`:
  general Paillier encryption (Eq. (1)) and decryption (Eq. (2)).
* `Papers.arxiv_2301_13511.optEncrypt`, `Papers.arxiv_2301_13511.optDecryptNat`:
  parameter-optimized Paillier encryption (Eq. (4), (21)) and decryption (Eq. (5), (22)).

## Main results

* `Papers.arxiv_2301_13511.PaillierKey.coprime_modulus_lambda`,
  `Papers.arxiv_2301_13511.PaillierKey.coprime_modulus_totient`: the `KeyGen` validity
  condition automatically forces `gcd(n, λ) = 1`, `gcd(n, φ(n)) = 1`, and `p, q > 2`.
* `Papers.arxiv_2301_13511.PaillierKey.decrypt_encrypt`: correctness of general Paillier
  decryption (Eqs. (1)–(2)).
* `Papers.arxiv_2301_13511.PaillierKey.decrypt_mul`,
  `Papers.arxiv_2301_13511.PaillierKey.decrypt_div`,
  `Papers.arxiv_2301_13511.PaillierKey.valMinAbs_decrypt_encrypt_div`: full additive,
  subtractive, and signed-integer subtractive homomorphisms (Eqs. (8)–(9), (17)–(18)).
* `Papers.arxiv_2301_13511.PaillierKey.encrypt_bijective`: bijectivity of encryption on
  `ZMod n × (ZMod n)ˣ`, yielding distinct ciphertexts for distinct randomness (Section 4.3).
* `Papers.arxiv_2301_13511.binomial_one_add_modulus_pow`: binomial simplification (Eq. (3)).
* `Papers.arxiv_2301_13511.optDecryptNat_optEncrypt`: correctness proof of the
  parameter-optimized scheme (Section 4.2, Eq. (24)).
* `Papers.arxiv_2301_13511.optDecrypt_mul_preserves_add`: demonstrates that parameter
  optimization (`g = n + 1`) preserves additive and subtractive homomorphism, clarifying the
  prose remark in Section 1 (line 41).
-/

public section

namespace Papers.arxiv_2301_13511

open Cslib.Crypto.Paillier

/-! ### Key Generation and Carmichael Arithmetic (Section 2.1) -/

/-- A valid Paillier key pair generated as in Section 2.1 (`KeyGen`): two distinct primes `p, q`
with modulus `n = p * q`, Carmichael exponent `λ = lcm (p - 1) (q - 1)`, and a generator
`g ∈ (ZMod (n ^ 2))ˣ` such that `L(g ^ λ mod n ^ 2)` is invertible modulo `n`, where
`L(x) = (x - 1) / n` is `Cslib.Crypto.Paillier.logOneAdd n`. -/
structure PaillierKey where
  /-- First prime factor `p`. -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- Primality of `p`. -/
  p_prime : p.Prime
  /-- Primality of `q`. -/
  q_prime : q.Prime
  /-- Distinctness `p ≠ q`. -/
  p_ne_q : p ≠ q
  /-- Public generator `g ∈ (ZMod ((p * q) ^ 2))ˣ`. -/
  g : (ZMod ((p * q) ^ 2))ˣ
  /-- Invertibility condition `gcd(L(g ^ λ mod n ^ 2), n) = 1` from Section 2.1. -/
  g_valid : IsUnit (logOneAdd (p * q)
    ((g ^ Nat.lcm (p - 1) (q - 1) : (ZMod ((p * q) ^ 2))ˣ) : ZMod ((p * q) ^ 2)))

namespace PaillierKey

/-- The RSA-type modulus `n = p * q` (Section 2.1). -/
abbrev modulus (k : PaillierKey) : ℕ := k.p * k.q

/-- The Carmichael private exponent `λ = lcm (p - 1) (q - 1)` (Section 2.1). -/
abbrev lambda (k : PaillierKey) : ℕ := Nat.lcm (k.p - 1) (k.q - 1)

/-- The Paillier function `L(x) = (x - 1) / n` on `ZMod (n ^ 2)`, directly reusing
`Cslib.Crypto.Paillier.logOneAdd`. -/
abbrev logL (k : PaillierKey) (x : ZMod (k.modulus ^ 2)) : ZMod k.modulus :=
  logOneAdd k.modulus x

/-- The private decryption multiplier `μ = L(g ^ λ mod n ^ 2)⁻¹ mod n` (Section 2.1). -/
@[expose] def mu (k : PaillierKey) : ZMod k.modulus :=
  (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)))⁻¹

/-- The prime factors `p` and `q` are coprime. -/
theorem coprime_p_q (k : PaillierKey) : k.p.Coprime k.q :=
  (Nat.coprime_primes k.p_prime k.q_prime).mpr k.p_ne_q

/-- The modulus `n = p * q` is strictly greater than `1`. -/
theorem one_lt_modulus (k : PaillierKey) : 1 < k.modulus := by
  have hp := k.p_prime.two_le
  have hq := k.q_prime.two_le
  nlinarith

/-- `NeZero` instance for the modulus `k.modulus`. -/
instance instNeZeroModulus (k : PaillierKey) : NeZero k.modulus :=
  ⟨by have := k.one_lt_modulus; omega⟩

/-- `NeZero` instance for the squared modulus `k.modulus ^ 2`. -/
instance instNeZeroModulusSq (k : PaillierKey) : NeZero (k.modulus ^ 2) :=
  ⟨pow_ne_zero 2 (NeZero.ne k.modulus)⟩

/-- `NeZero` instance for the first prime factor `k.p`. -/
instance instNeZeroP (k : PaillierKey) : NeZero k.p := ⟨k.p_prime.ne_zero⟩

/-- `NeZero` instance for the second prime factor `k.q`. -/
instance instNeZeroQ (k : PaillierKey) : NeZero k.q := ⟨k.q_prime.ne_zero⟩

/-- `NeZero` instance for `k.p ^ 2`. -/
instance instNeZeroPSq (k : PaillierKey) : NeZero (k.p ^ 2) :=
  ⟨pow_ne_zero 2 k.p_prime.ne_zero⟩

/-- `NeZero` instance for `k.q ^ 2`. -/
instance instNeZeroQSq (k : PaillierKey) : NeZero (k.q ^ 2) :=
  ⟨pow_ne_zero 2 k.q_prime.ne_zero⟩

/-- The private exponent `λ = lcm (p - 1) (q - 1)` is positive. -/
theorem lambda_pos (k : PaillierKey) : 0 < k.lambda :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero
    (Nat.sub_ne_zero_of_lt k.p_prime.one_lt) (Nat.sub_ne_zero_of_lt k.q_prime.one_lt))

/-- For distinct primes `p, q`, the Carmichael function `carmichael (p * q)` equals
`λ = lcm (p - 1) (q - 1)`. -/
theorem carmichael_modulus_eq_lambda (k : PaillierKey) :
    ArithmeticFunction.carmichael k.modulus = k.lambda := by
  rw [ArithmeticFunction.carmichael_mul k.coprime_p_q,
    ArithmeticFunction.carmichael_of_prime k.p_prime,
    ArithmeticFunction.carmichael_of_prime k.q_prime]

/-- For every prime `r`, `carmichael (r ^ 2) = r * (r - 1)`. -/
private theorem carmichael_prime_sq {r : ℕ} (hr : r.Prime) :
    ArithmeticFunction.carmichael (r ^ 2) = r * (r - 1) := by
  by_cases h2 : r = 2
  · subst h2
    rw [ArithmeticFunction.carmichael_two_pow_of_le_two_eq_totient le_rfl]
    decide
  · rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 hr h2, Nat.totient_sq,
      Nat.totient_prime hr]

/-- The Carmichael exponent of `n ^ 2` divides `n * λ`. -/
theorem carmichael_modulus_sq_dvd_mul_lambda (k : PaillierKey) :
    ArithmeticFunction.carmichael (k.modulus ^ 2) ∣ k.modulus * k.lambda := by
  have hcop : (k.p ^ 2).Coprime (k.q ^ 2) := k.coprime_p_q.pow 2 2
  have hsq : k.modulus ^ 2 = k.p ^ 2 * k.q ^ 2 := by ring
  rw [hsq, ArithmeticFunction.carmichael_mul hcop, carmichael_prime_sq k.p_prime,
    carmichael_prime_sq k.q_prime]
  refine Nat.lcm_dvd ?_ ?_
  · exact mul_dvd_mul (dvd_mul_right k.p k.q) (Nat.dvd_lcm_left (k.p - 1) (k.q - 1))
  · exact mul_dvd_mul (dvd_mul_left k.q k.p) (Nat.dvd_lcm_right (k.p - 1) (k.q - 1))

/-- Every unit `u ∈ (ZMod (n ^ 2))ˣ` satisfies `u ^ (n * λ) = 1`. -/
theorem unit_pow_modulus_mul_lambda (k : PaillierKey) (u : (ZMod (k.modulus ^ 2))ˣ) :
    u ^ (k.modulus * k.lambda) = 1 := by
  obtain ⟨m, hm⟩ := k.carmichael_modulus_sq_dvd_mul_lambda
  rw [hm, pow_mul, ArithmeticFunction.pow_carmichael, one_pow]

/-- Every unit `u ∈ (ZMod n)ˣ` satisfies `u ^ λ = 1`. -/
theorem unit_pow_lambda_mod_n (k : PaillierKey) (u : (ZMod k.modulus)ˣ) :
    u ^ k.lambda = 1 := by
  rw [← k.carmichael_modulus_eq_lambda]
  exact ArithmeticFunction.pow_carmichael u

/-- Raising any unit `u ∈ (ZMod (n ^ 2))ˣ` to `λ` lands in the `(1 + n)`-subgroup, and is
represented explicitly by `oneAddPowHom n (.ofAdd (k.logL (u ^ λ)))`. -/
theorem pow_lambda_eq_oneAddPowHom (k : PaillierKey) (u : (ZMod (k.modulus ^ 2))ˣ) :
    u ^ k.lambda = oneAddPowHom k.modulus
      (.ofAdd (k.logL ((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)))) := by
  have hred : ZMod.unitsMap (dvd_pow_self k.modulus two_ne_zero) (u ^ k.lambda) = 1 := by
    rw [map_pow, k.unit_pow_lambda_mod_n]
  have hcast : (((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val :
      ZMod k.modulus) = 1 := by
    have hval := congrArg Units.val hred
    rw [ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val] at hval
    exact hval
  have hmod : ((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val %
      k.modulus = 1 := by
    have h1 := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt k.one_lt_modulus] at h1
    exact h1
  have hv_lt : ((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val <
      k.modulus ^ 2 := ZMod.val_lt _
  have hdiv : ((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val =
      1 + (((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val - 1) /
        k.modulus * k.modulus := by
    set v := ((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val
    have hdm := Nat.div_add_mod v k.modulus
    have hv_sub : v - 1 = k.modulus * (v / k.modulus) := by omega
    have hquot : (v - 1) / k.modulus = v / k.modulus := by
      rw [hv_sub, Nat.mul_div_right _ (by have := k.one_lt_modulus; omega)]
    rw [hquot, mul_comm]
    omega
  have hquot_lt : (((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val - 1) /
      k.modulus < k.modulus := by
    have hmul : (((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val - 1) /
        k.modulus * k.modulus < k.modulus * k.modulus := by
      rw [← sq]; omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  ext
  simp only [oneAddPowHom_apply, toAdd_ofAdd, Units.val_pow_eq_pow_val, coe_oneAddUnit,
    ZMod.one_add_natCast_pow, logOneAdd]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa [Units.val_pow_eq_pow_val] using hquot_lt)]
  have hv_cast : ((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) =
      (((u ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)).val : ZMod _) :=
    (ZMod.natCast_zmod_val _).symm
  conv_lhs => rw [← Units.val_pow_eq_pow_val, hv_cast, hdiv]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Units.val_pow_eq_pow_val]

/-- Generalization of `ZMod.one_add_natCast_pow`: `(1 + a * n) ^ m = 1 + (m * a) * n`
in `ZMod (n ^ 2)`. -/
theorem one_add_mul_natCast_pow (n : ℕ) (a : ZMod (n ^ 2)) (m : ℕ) :
    (1 + a * (n : ZMod (n ^ 2))) ^ m = 1 + (m : ZMod (n ^ 2)) * a * (n : ZMod (n ^ 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (1 + a * (n : ZMod (n ^ 2))) m, ih]
    push_cast
    linear_combination ((m : ZMod (n ^ 2)) * a * a) * ZMod.natCast_mul_self_eq_zero n

/-- Auxiliary lemma: if a prime factor `r` of `n = r * s` divides `λ`, then `r` divides
`logOneAdd n (u ^ λ)` for every unit `u ∈ (ZMod (n ^ 2))ˣ`. -/
private theorem prime_dvd_logOneAdd_of_dvd_lambda {n r s lam : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) (hn : n = r * s)
    (hsub : r - 1 ∣ lam) (hrlam : r ∣ lam) (hlam_mod : ∀ u : (ZMod n)ˣ, u ^ lam = 1)
    (u : (ZMod (n ^ 2))ˣ) :
    ¬ IsUnit (logOneAdd n ((u ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2))) := by
  have : NeZero n := ⟨by rw [hn]; exact mul_ne_zero hr.ne_zero hs.ne_zero⟩
  have : NeZero (n ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne n)⟩
  have : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  have h1lt : 1 < n := by
    have := hr.two_le; have := hs.two_le; rw [hn]; nlinarith
  have hcop_sub : r.Coprime (r - 1) :=
    hr.coprime_iff_not_dvd.mpr fun hd => by
      have := hr.two_le
      have := Nat.le_of_dvd (by omega) hd
      omega
  have htot_dvd : (r ^ 2).totient ∣ lam := by
    rw [Nat.totient_sq, Nat.totient_prime hr]
    exact hcop_sub.mul_dvd_of_dvd_of_dvd hrlam hsub
  have hdvd_n : r ∣ n := hn ▸ dvd_mul_right r s
  have hdvd_sq : r ^ 2 ∣ n ^ 2 := pow_dvd_pow_of_dvd hdvd_n 2
  have hrpow : (ZMod.unitsMap hdvd_sq u) ^ lam = 1 := by
    obtain ⟨t, ht⟩ := htot_dvd
    rw [ht, pow_mul, ZMod.pow_totient, one_pow]
  have hcast_r2 : (((u ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)).val : ZMod (r ^ 2)) = 1 := by
    have hval := congrArg Units.val hrpow
    rw [← map_pow, ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val] at hval
    exact hval
  have hcast_n : (((u ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)).val : ZMod n) = 1 := by
    have hred : ZMod.unitsMap (dvd_pow_self n two_ne_zero) (u ^ lam) = 1 := by
      rw [map_pow, hlam_mod]
    have hval := congrArg Units.val hred
    rw [ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val] at hval
    exact hval
  set v : ℕ := ((u ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)).val
  have hmod_n : v % n = 1 := by
    have h1 := congrArg ZMod.val hcast_n
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt] at h1
    exact h1
  have hv_ge : 1 ≤ v := by
    have hdm := Nat.div_add_mod v n
    omega
  have hv_eq : v - 1 = (v - 1) / n * n := by
    have hdm := Nat.div_add_mod v n
    have hv_sub : v - 1 = n * (v / n) := by omega
    have hquot : (v - 1) / n = v / n := by
      rw [hv_sub, Nat.mul_div_right _ (by omega)]
    rw [hquot, mul_comm]
    exact hv_sub
  have hr2_dvd : r ^ 2 ∣ v - 1 := by
    have hsub_zero : ((v - 1 : ℕ) : ZMod (r ^ 2)) = 0 := by
      rw [Nat.cast_sub hv_ge, Nat.cast_one, hcast_r2, sub_self]
    exact (ZMod.natCast_eq_zero_iff (v - 1) (r ^ 2)).mp hsub_zero
  rw [hv_eq] at hr2_dvd
  have hr_dvd_mul : r ∣ (v - 1) / n * s := by
    rw [sq] at hr2_dvd
    have : r * r ∣ r * ((v - 1) / n * s) := by
      have hrw : r * ((v - 1) / n * s) = (v - 1) / n * n := by rw [hn]; ring
      rwa [hrw]
    exact (Nat.mul_dvd_mul_iff_left hr.pos).mp this
  have hr_dvd_quot : r ∣ (v - 1) / n := by
    rcases hr.dvd_mul.mp hr_dvd_mul with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hs).mp h) hne
  intro hunit
  rw [logOneAdd, ZMod.isUnit_iff_coprime] at hunit
  have hdvd_gcd : r ∣ Nat.gcd ((v - 1) / n) n := Nat.dvd_gcd hr_dvd_quot hdvd_n
  rw [hunit.gcd_eq_one] at hdvd_gcd
  exact hr.not_dvd_one hdvd_gcd

/-- The `KeyGen` validity condition `IsUnit (logOneAdd n (g ^ λ))` automatically implies
`gcd(n, λ) = 1`. -/
theorem coprime_modulus_lambda (k : PaillierKey) : k.modulus.Coprime k.lambda := by
  have hp_not_dvd : ¬ k.p ∣ k.lambda := fun hdiv =>
    prime_dvd_logOneAdd_of_dvd_lambda k.p_prime k.q_prime k.p_ne_q rfl
      (Nat.dvd_lcm_left (k.p - 1) (k.q - 1)) hdiv k.unit_pow_lambda_mod_n k.g k.g_valid
  have hq_not_dvd : ¬ k.q ∣ k.lambda := fun hdiv =>
    prime_dvd_logOneAdd_of_dvd_lambda k.q_prime k.p_prime k.p_ne_q.symm (mul_comm k.p k.q)
      (Nat.dvd_lcm_right (k.p - 1) (k.q - 1)) hdiv k.unit_pow_lambda_mod_n k.g k.g_valid
  exact Nat.Coprime.mul_left
    (k.p_prime.coprime_iff_not_dvd.mpr hp_not_dvd)
    (k.q_prime.coprime_iff_not_dvd.mpr hq_not_dvd)

/-- The `KeyGen` validity condition automatically implies `gcd(n, φ(n)) = 1`. -/
theorem coprime_modulus_totient (k : PaillierKey) : k.modulus.Coprime k.modulus.totient := by
  have hcl := k.coprime_modulus_lambda
  have h1 : k.modulus.Coprime (k.p - 1) :=
    hcl.coprime_dvd_right (Nat.dvd_lcm_left (k.p - 1) (k.q - 1))
  have h2 : k.modulus.Coprime (k.q - 1) :=
    hcl.coprime_dvd_right (Nat.dvd_lcm_right (k.p - 1) (k.q - 1))
  rw [Nat.totient_mul k.coprime_p_q, Nat.totient_prime k.p_prime, Nat.totient_prime k.q_prime]
  exact h1.mul_right h2

/-- Both prime factors of a valid Paillier key are odd (`2 < p` and `2 < q`). -/
theorem two_lt_p_and_q (k : PaillierKey) : 2 < k.p ∧ 2 < k.q := by
  have hcl := k.coprime_modulus_lambda
  have hp2 : k.p ≠ 2 := by
    intro hp
    have hq_odd : Odd k.q := k.q_prime.odd_of_ne_two (fun hq => k.p_ne_q (hp.trans hq.symm))
    have h2dvd_q1 : 2 ∣ k.q - 1 := by
      obtain ⟨t, ht⟩ := hq_odd
      exact ⟨t, by omega⟩
    have h2dvd_n : 2 ∣ k.modulus := hp ▸ dvd_mul_right 2 k.q
    have h2dvd_l : 2 ∣ k.lambda := dvd_trans h2dvd_q1 (Nat.dvd_lcm_right (k.p - 1) (k.q - 1))
    have h2dvd_1 : 2 ∣ Nat.gcd k.modulus k.lambda := Nat.dvd_gcd h2dvd_n h2dvd_l
    rw [hcl.gcd_eq_one] at h2dvd_1
    omega
  have hq2 : k.q ≠ 2 := by
    intro hq
    have hp_odd : Odd k.p := k.p_prime.odd_of_ne_two (fun hp => k.p_ne_q (hp.trans hq.symm))
    have h2dvd_p1 : 2 ∣ k.p - 1 := by
      obtain ⟨t, ht⟩ := hp_odd
      exact ⟨t, by omega⟩
    have h2dvd_n : 2 ∣ k.modulus := hq ▸ dvd_mul_left 2 k.p
    have h2dvd_l : 2 ∣ k.lambda := dvd_trans h2dvd_p1 (Nat.dvd_lcm_left (k.p - 1) (k.q - 1))
    have h2dvd_1 : 2 ∣ Nat.gcd k.modulus k.lambda := Nat.dvd_gcd h2dvd_n h2dvd_l
    rw [hcl.gcd_eq_one] at h2dvd_1
    omega
  exact ⟨lt_of_le_of_ne k.p_prime.two_le (Ne.symm hp2),
    lt_of_le_of_ne k.q_prime.two_le (Ne.symm hq2)⟩

/-- `L(g ^ λ mod n ^ 2) * μ = 1` in `ZMod n`. -/
theorem logL_g_pow_lambda_mul_mu (k : PaillierKey) :
    k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) * k.mu = 1 :=
  ZMod.mul_inv_of_unit _ k.g_valid

/-! ### Standard Paillier Encryption, Decryption, and Homomorphisms (Sections 2.1, 3.2, 3.3) -/

/-- General Paillier encryption (Eq. (1), (6), (7)): for plaintext `m ∈ ZMod n` and randomness
`r ∈ (ZMod n)ˣ`, compute `c = g ^ m * r ^ n mod n ^ 2` in `(ZMod (n ^ 2))ˣ`. -/
@[expose] def encrypt (k : PaillierKey) (m : ZMod k.modulus) (r : (ZMod k.modulus)ˣ) :
    (ZMod (k.modulus ^ 2))ˣ :=
  k.g ^ m.val * powSelfHom k.modulus r

/-- Explicit residue representation of Equation (1): `c = g ^ m * r ^ n mod n ^ 2`. -/
theorem coe_encrypt (k : PaillierKey) (m : ZMod k.modulus) (r : (ZMod k.modulus)ˣ) :
    ((k.encrypt m r : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) =
      (k.g : ZMod (k.modulus ^ 2)) ^ m.val *
        ((r : ZMod k.modulus).val : ZMod (k.modulus ^ 2)) ^ k.modulus := by
  simp only [encrypt, Units.val_mul, Units.val_pow_eq_pow_val, powSelfHom_apply, coe_liftUnit]

/-- General Paillier decryption (Eq. (2), (23)): `m = L(c ^ λ mod n ^ 2) * μ mod n`. -/
@[expose] def decrypt (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) : ZMod k.modulus :=
  k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) * k.mu

/-- Equation (2) formula relating `k.decrypt c` to `k.logL` and `k.mu`. -/
theorem decrypt_eq_logL_mul_mu (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) :
    k.decrypt c =
      k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) * k.mu :=
  rfl

/-- **Multiplicativity of `logL` on `λ`-th powers**: for all units `c₁, c₂ ∈ (ZMod (n ^ 2))ˣ`,
`L((c₁ * c₂) ^ λ) = L(c₁ ^ λ) + L(c₂ ^ λ)` in `ZMod n`. -/
theorem logL_mul_pow_lambda (k : PaillierKey) (c₁ c₂ : (ZMod (k.modulus ^ 2))ˣ) :
    k.logL (((c₁ * c₂) ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) =
      k.logL ((c₁ ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) +
      k.logL ((c₂ ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) := by
  have h1 := k.pow_lambda_eq_oneAddPowHom c₁
  have h2 := k.pow_lambda_eq_oneAddPowHom c₂
  have hprod : (c₁ * c₂) ^ k.lambda = oneAddPowHom k.modulus (.ofAdd
      (k.logL ((c₁ ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) +
        k.logL ((c₂ ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)))) := by
    conv_lhs => rw [mul_pow c₁ c₂ k.lambda, h1, h2, ← map_mul, ← ofAdd_add]
  rw [hprod]
  exact logOneAdd_oneAddPowHom k.one_lt_modulus _

/-- `logL` sends `1` to `0`. -/
theorem logL_one (k : PaillierKey) : k.logL (1 : ZMod (k.modulus ^ 2)) = 0 := by
  have h := logOneAdd_oneAddPowHom k.one_lt_modulus (Multiplicative.ofAdd (0 : ZMod k.modulus))
  simpa only [ofAdd_zero, map_one, Units.val_one, toAdd_one] using h

/-- **Additive homomorphism of general Paillier decryption (Eqs. (8), (17))**: for any two
ciphertexts `c₁, c₂ ∈ (ZMod (n ^ 2))ˣ`, `Dec(c₁ * c₂) = Dec(c₁) + Dec(c₂)`. -/
theorem decrypt_mul (k : PaillierKey) (c₁ c₂ : (ZMod (k.modulus ^ 2))ˣ) :
    k.decrypt (c₁ * c₂) = k.decrypt c₁ + k.decrypt c₂ := by
  unfold decrypt
  rw [k.logL_mul_pow_lambda, add_mul]

/-- Decryption of the identity ciphertext `1` is `0`. -/
theorem decrypt_one (k : PaillierKey) : k.decrypt 1 = 0 := by
  unfold decrypt
  rw [one_pow, Units.val_one, k.logL_one, zero_mul]

/-- **Negation homomorphism of general Paillier decryption**: `Dec(c⁻¹) = -Dec(c)`. -/
theorem decrypt_inv (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) :
    k.decrypt c⁻¹ = -k.decrypt c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← k.decrypt_mul, inv_mul_cancel, k.decrypt_one]

/-- **Subtractive homomorphism of general Paillier decryption (Eqs. (9), (18))**:
`Dec(c₁ / c₂) = Dec(c₁) - Dec(c₂)` for all units `c₁, c₂ ∈ (ZMod (n ^ 2))ˣ`. -/
theorem decrypt_div (k : PaillierKey) (c₁ c₂ : (ZMod (k.modulus ^ 2))ˣ) :
    k.decrypt (c₁ / c₂) = k.decrypt c₁ - k.decrypt c₂ := by
  rw [div_eq_mul_inv, k.decrypt_mul, k.decrypt_inv, sub_eq_add_neg]

/-- Decryption of `k.g` is `1`. -/
theorem decrypt_g (k : PaillierKey) : k.decrypt k.g = 1 :=
  k.logL_g_pow_lambda_mul_mu

/-- Decryption of any `n`-th power `powSelfHom n r` is `0`. -/
theorem decrypt_powSelfHom (k : PaillierKey) (r : (ZMod k.modulus)ˣ) :
    k.decrypt (powSelfHom k.modulus r) = 0 := by
  unfold decrypt
  rw [powSelfHom_apply, ← pow_mul, k.unit_pow_modulus_mul_lambda, Units.val_one, k.logL_one,
    zero_mul]

/-- Decryption commutes with natural-number exponentiation: `Dec(c ^ m) = m * Dec(c)`. -/
theorem decrypt_pow (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) (m : ℕ) :
    k.decrypt (c ^ m) = (m : ZMod k.modulus) * k.decrypt c := by
  induction m with
  | zero => simp [k.decrypt_one]
  | succ m ih =>
    rw [pow_succ, k.decrypt_mul, ih]
    push_cast
    ring

/-- **Correctness of general Paillier encryption and decryption (Section 2.1, Eqs. (1)–(2))**:
for every message `m : ZMod n` and randomness `r : (ZMod n)ˣ`,
`k.decrypt (k.encrypt m r) = m`. -/
theorem decrypt_encrypt (k : PaillierKey) (m : ZMod k.modulus) (r : (ZMod k.modulus)ˣ) :
    k.decrypt (k.encrypt m r) = m := by
  rw [encrypt, k.decrypt_mul, k.decrypt_pow, k.decrypt_g, k.decrypt_powSelfHom, mul_one,
    add_zero, ZMod.natCast_zmod_val]

/-- **Equation (8) and Equation (17) (homomorphic addition on encrypted plaintexts)**:
multiplying encryptions of `m₁` and `m₂` decrypts to `m₁ + m₂` modulo `n`. -/
theorem decrypt_encrypt_mul (k : PaillierKey) (m₁ m₂ : ZMod k.modulus)
    (r₁ r₂ : (ZMod k.modulus)ˣ) :
    k.decrypt (k.encrypt m₁ r₁ * k.encrypt m₂ r₂) = m₁ + m₂ := by
  rw [k.decrypt_mul, k.decrypt_encrypt, k.decrypt_encrypt]

/-- **Equation (9) and Equation (18) (homomorphic subtraction on encrypted plaintexts)**:
dividing an encryption of `m₁` by an encryption of `m₂` decrypts to `m₁ - m₂` modulo `n`. -/
theorem decrypt_encrypt_div (k : PaillierKey) (m₁ m₂ : ZMod k.modulus)
    (r₁ r₂ : (ZMod k.modulus)ˣ) :
    k.decrypt (k.encrypt m₁ r₁ / k.encrypt m₂ r₂) = m₁ - m₂ := by
  rw [k.decrypt_div, k.decrypt_encrypt, k.decrypt_encrypt]

/-- **Signed integer homomorphic subtraction (Sections 3.3 and 3.5)**: when integers `a, b` satisfy
`2 * |a - b| < n`, centered decoding `ZMod.valMinAbs` of `Dec(Enc(a) / Enc(b))` recovers the exact
signed difference `a - b : ℤ`. -/
theorem valMinAbs_decrypt_encrypt_div (k : PaillierKey) {a b : ℤ}
    (hrange : 2 * (a - b).natAbs < k.modulus) (r₁ r₂ : (ZMod k.modulus)ˣ) :
    (k.decrypt (k.encrypt (a : ZMod k.modulus) r₁ / k.encrypt (b : ZMod k.modulus) r₂)).valMinAbs =
      a - b := by
  rw [k.decrypt_encrypt_div, ← Int.cast_sub]
  exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hrange

/-- **Bijectivity of general Paillier encryption**: the map `(m, r) ↦ k.encrypt m r` from
`ZMod n × (ZMod n)ˣ` to `(ZMod (n ^ 2))ˣ` is bijective. -/
theorem encrypt_bijective (k : PaillierKey) :
    Function.Bijective (fun x : ZMod k.modulus × (ZMod k.modulus)ˣ ↦ k.encrypt x.1 x.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ heq
    have hm : m₁ = m₂ := by
      have hd := congrArg k.decrypt heq
      rwa [k.decrypt_encrypt, k.decrypt_encrypt] at hd
    subst hm
    dsimp only [encrypt] at heq
    have hr_pow : powSelfHom k.modulus r₁ = powSelfHom k.modulus r₂ :=
      mul_left_cancel heq
    have hbij := bijective_coprod k.modulus k.coprime_modulus_totient
    have hr_eq : ((1 : Multiplicative (ZMod k.modulus)), r₁) =
        ((1 : Multiplicative (ZMod k.modulus)), r₂) := hbij.1 (by
      simp only [MonoidHom.coprod_apply, map_one, one_mul, hr_pow])
    exact Prod.ext rfl (Prod.mk.inj hr_eq).2
  · rw [Fintype.card_prod, ZMod.card, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_sq]

/-- **Distinct randomness yields distinct ciphertexts (Section 4.3, line 292)**: for any fixed
plaintext `m : ZMod n`, if `r₁ ≠ r₂` in `(ZMod n)ˣ`, then `k.encrypt m r₁ ≠ k.encrypt m r₂`. -/
theorem encrypt_ne_of_randomness_ne (k : PaillierKey) (m : ZMod k.modulus)
    {r₁ r₂ : (ZMod k.modulus)ˣ} (hne : r₁ ≠ r₂) :
    k.encrypt m r₁ ≠ k.encrypt m r₂ := fun heq =>
  hne (Prod.mk.inj (k.encrypt_bijective.1 heq)).2

/-! ### Parameter-Optimized Paillier Scheme (Sections 2.2, 3.6, 4.2 Eq. (24)) -/

/-- Construct a parameter-optimized `PaillierKey` with generator `g = n + 1 = oneAddUnit n`
(Section 2.2) from distinct primes `p, q` with `gcd(p * q, lcm (p - 1) (q - 1)) = 1`. -/
@[expose] def optimized (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcop : (p * q).Coprime (Nat.lcm (p - 1) (q - 1))) : PaillierKey where
  p := p
  q := q
  p_prime := hp
  q_prime := hq
  p_ne_q := hne
  g :=
    let : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    oneAddUnit (p * q)
  g_valid := by
    have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have h1lt : 1 < p * q := by
      have := hp.two_le; have := hq.two_le; nlinarith
    have hlog : logOneAdd (p * q)
        ((oneAddUnit (p * q) ^ Nat.lcm (p - 1) (q - 1) : (ZMod ((p * q) ^ 2))ˣ) :
          ZMod ((p * q) ^ 2)) = (Nat.lcm (p - 1) (q - 1) : ZMod (p * q)) := by
      rw [Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow,
        logOneAdd_one_add_natCast_mul h1lt]
    rw [hlog, ZMod.isUnit_iff_coprime]
    exact hcop.symm

/-- Construct a parameter-optimized `PaillierKey` directly from a `CslibFrontier` balanced RSA
modulus description `d : Cslib.Crypto.BalancedModulus.Desc`. -/
@[expose] def ofBalancedDesc (d : Cslib.Crypto.BalancedModulus.Desc) : PaillierKey :=
  optimized d.p d.q d.property.prime_fst d.property.prime_snd d.property.fst_ne_snd (by
    have htot := d.coprime_totient
    rw [← d.totient_eq] at htot
    exact htot.coprime_dvd_right (Nat.lcm_dvd_mul (d.p - 1) (d.q - 1)))

/-- For an optimized key `k` with `g = 1 + n`, standard Paillier decryption `k.decrypt` coincides
pointwise with `Cslib.Crypto.paillierDecrypt k.modulus k.modulus.totient` on every unit
ciphertext `c ∈ (ZMod (n ^ 2))ˣ`. -/
theorem decrypt_eq_cslib_paillierDecrypt (k : PaillierKey)
    (hg : k.g = oneAddUnit k.modulus) (c : (ZMod (k.modulus ^ 2))ˣ) :
    k.decrypt c = Cslib.Crypto.paillierDecrypt k.modulus k.modulus.totient c := by
  have hdvd : k.lambda ∣ k.modulus.totient := by
    rw [← k.carmichael_modulus_eq_lambda]
    exact ArithmeticFunction.carmichael_dvd_totient k.modulus
  obtain ⟨d, hd⟩ := hdvd
  have hpow_c := k.pow_lambda_eq_oneAddPowHom c
  set w : ZMod k.modulus :=
    k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))
  have hlog_tot : logOneAdd k.modulus
      ((c ^ k.modulus.totient : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) =
      w * (d : ZMod k.modulus) := by
    rw [hd, pow_mul, hpow_c, ← map_pow, logOneAdd_oneAddPowHom k.one_lt_modulus, toAdd_pow,
      toAdd_ofAdd, nsmul_eq_mul, mul_comm]
  have hlog_g : k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) =
      (k.lambda : ZMod k.modulus) := by
    rw [hg, Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow]
    exact logOneAdd_one_add_natCast_mul k.one_lt_modulus k.lambda
  have hmu : k.mu = (k.lambda : ZMod k.modulus)⁻¹ := by
    unfold mu
    rw [hlog_g]
  have hcop_tot : k.modulus.totient.Coprime k.modulus := k.coprime_modulus_totient.symm
  have hcop_lam : k.lambda.Coprime k.modulus := k.coprime_modulus_lambda.symm
  have hcop_d : d.Coprime k.modulus := hcop_tot.coprime_dvd_left ⟨k.lambda, by rw [hd, mul_comm]⟩
  unfold decrypt Cslib.Crypto.paillierDecrypt
  rw [hmu, hlog_tot]
  have hu_lam : IsUnit (k.lambda : ZMod k.modulus) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_lam
  have hu_d : IsUnit (d : ZMod k.modulus) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_d
  have hmul_tot : (k.modulus.totient : ZMod k.modulus) * (k.modulus.totient : ZMod k.modulus)⁻¹ =
      1 := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hcop_tot)
  have hmul_lam : (k.lambda : ZMod k.modulus) * (k.lambda : ZMod k.modulus)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu_lam
  have hmul_d : (d : ZMod k.modulus) * (d : ZMod k.modulus)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu_d
  have hinv_tot : (k.modulus.totient : ZMod k.modulus)⁻¹ =
      (k.lambda : ZMod k.modulus)⁻¹ * (d : ZMod k.modulus)⁻¹ := by
    have heq : (k.modulus.totient : ZMod k.modulus) *
        ((k.lambda : ZMod k.modulus)⁻¹ * (d : ZMod k.modulus)⁻¹) = 1 := by
      rw [hd, Nat.cast_mul]
      calc ((k.lambda : ZMod k.modulus) * (d : ZMod k.modulus)) *
            ((k.lambda : ZMod k.modulus)⁻¹ * (d : ZMod k.modulus)⁻¹)
          = ((k.lambda : ZMod k.modulus) * (k.lambda : ZMod k.modulus)⁻¹) *
            ((d : ZMod k.modulus) * (d : ZMod k.modulus)⁻¹) := by ring
        _ = 1 * 1 := by rw [hmul_lam, hmul_d]
        _ = 1 := one_mul 1
    calc (k.modulus.totient : ZMod k.modulus)⁻¹
        = 1 * (k.modulus.totient : ZMod k.modulus)⁻¹ := (one_mul _).symm
      _ = ((k.modulus.totient : ZMod k.modulus) *
            ((k.lambda : ZMod k.modulus)⁻¹ * (d : ZMod k.modulus)⁻¹)) *
            (k.modulus.totient : ZMod k.modulus)⁻¹ := by rw [heq]
      _ = ((k.modulus.totient : ZMod k.modulus) * (k.modulus.totient : ZMod k.modulus)⁻¹) *
            ((k.lambda : ZMod k.modulus)⁻¹ * (d : ZMod k.modulus)⁻¹) := by ring
      _ = (k.lambda : ZMod k.modulus)⁻¹ * (d : ZMod k.modulus)⁻¹ := by rw [hmul_tot, one_mul]
  rw [hinv_tot]
  calc w * (k.lambda : ZMod k.modulus)⁻¹
      = w * (k.lambda : ZMod k.modulus)⁻¹ * 1 := (mul_one _).symm
    _ = w * (k.lambda : ZMod k.modulus)⁻¹ * ((d : ZMod k.modulus) * (d : ZMod k.modulus)⁻¹) := by
        rw [hmul_d]
    _ = w * (d : ZMod k.modulus) * ((k.lambda : ZMod k.modulus)⁻¹ * (d : ZMod k.modulus)⁻¹) := by
        ring

end PaillierKey

/-- **Equation (3) (binomial simplification for `g = n + 1`)**: in `ZMod (n ^ 2)`,
`(n + 1) ^ m = 1 + m * n`, directly reusing `ZMod.one_add_natCast_pow`. -/
theorem binomial_one_add_modulus_pow (n m : ℕ) :
    ((n + 1 : ℕ) : ZMod (n ^ 2)) ^ m = 1 + (m : ZMod (n ^ 2)) * n := by
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using ZMod.one_add_natCast_pow n m

/-- **Equation (4) and Equation (21) (parameter-optimized Paillier encryption)**:
`c = (1 + m * n) * r ^ n mod n ^ 2`. -/
@[expose] def optEncrypt (n m r : ℕ) : ℕ :=
  (1 + m * n) * r ^ n % n ^ 2

/-- **Equation (5) and Equation (22) (parameter-optimized Paillier decryption)**:
`m = ((c ^ κ mod n ^ 2) - 1) / n`. -/
@[expose] def optDecryptNat (n kappa c : ℕ) : ℕ :=
  (c ^ kappa % n ^ 2 - 1) / n

/-- Alternate parenthesization of Equation (5) / (22): `((c ^ κ - 1) mod n ^ 2) / n`. -/
@[expose] def optDecryptNatAlt (n kappa c : ℕ) : ℕ :=
  (c ^ kappa - 1) % n ^ 2 / n

/-- Unit-level parameter-optimized decryption `L(c ^ κ mod n ^ 2)` in `ZMod n`. -/
@[expose] def optDecryptUnit (n kappa : ℕ) (c : (ZMod (n ^ 2))ˣ) : ZMod n :=
  logOneAdd n ((c ^ kappa : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2))

/-- The optimized encryption formula (Eq. (4)) equals `(1 + n) ^ m * r ^ n` modulo `n ^ 2` and
matches `Cslib.Crypto.Paillier.ciphertext n m r`. -/
theorem optEncrypt_eq_cslib_ciphertext {n : ℕ} (hn : n ≠ 0) (m r : ℕ) :
    optEncrypt n m r = Cslib.Crypto.Paillier.ciphertext n m r := by
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  refine Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
    (Nat.mod_lt _ (Nat.pos_of_ne_zero hn2)) ?_
  · rw [natCast_ciphertext hn, optEncrypt, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_mul, Nat.cast_pow, ZMod.one_add_natCast_pow]
  · unfold Cslib.Crypto.Paillier.ciphertext
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn2)

/-- For `g = 1 + n`, parameter-optimized encryption `optEncrypt` agrees with `PaillierKey.encrypt`
modulo `n ^ 2`. -/
theorem natCast_optEncrypt_eq_encrypt (k : PaillierKey) (hg : k.g = oneAddUnit k.modulus)
    (m : ZMod k.modulus) (r : (ZMod k.modulus)ˣ) :
    (optEncrypt k.modulus m.val (r : ZMod k.modulus).val : ZMod (k.modulus ^ 2)) =
      (k.encrypt m r : (ZMod (k.modulus ^ 2))ˣ) := by
  rw [k.coe_encrypt, hg, coe_oneAddUnit, optEncrypt, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, ZMod.one_add_natCast_pow]

/-- For `κ = τ * λ` with `τ * λ ≡ 1 [MOD n]`, unit-level optimized decryption
`optDecryptUnit n κ` equals `k.decrypt` (when `g = 1 + n`) and `Cslib.Crypto.paillierDecrypt` on
every unit `c ∈ (ZMod (n ^ 2))ˣ`. -/
theorem optDecryptUnit_eq_decrypt (k : PaillierKey) (hg : k.g = oneAddUnit k.modulus)
    {tau : ℕ} (htau : tau * k.lambda ≡ 1 [MOD k.modulus]) (c : (ZMod (k.modulus ^ 2))ˣ) :
    optDecryptUnit k.modulus (tau * k.lambda) c = k.decrypt c := by
  have hpow := k.pow_lambda_eq_oneAddPowHom c
  set w : ZMod k.modulus :=
    k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))
  have hlog_g : k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)) =
      (k.lambda : ZMod k.modulus) := by
    rw [hg, Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow]
    exact logOneAdd_one_add_natCast_mul k.one_lt_modulus k.lambda
  have htau_cast : (tau : ZMod k.modulus) * (k.lambda : ZMod k.modulus) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr htau
    simpa only [Nat.cast_mul, Nat.cast_one] using h
  have htau_eq_mu : (tau : ZMod k.modulus) = k.mu := by
    unfold PaillierKey.mu
    rw [hlog_g]
    have hmul : (k.lambda : ZMod k.modulus) * (k.lambda : ZMod k.modulus)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr k.coprime_modulus_lambda.symm)
    calc (tau : ZMod k.modulus)
        = (tau : ZMod k.modulus) * 1 := (mul_one _).symm
      _ = (tau : ZMod k.modulus) * ((k.lambda : ZMod k.modulus) *
            (k.lambda : ZMod k.modulus)⁻¹) := by rw [hmul]
      _ = ((tau : ZMod k.modulus) * (k.lambda : ZMod k.modulus)) *
            (k.lambda : ZMod k.modulus)⁻¹ := by ring
      _ = (k.lambda : ZMod k.modulus)⁻¹ := by rw [htau_cast, one_mul]
  unfold optDecryptUnit PaillierKey.decrypt
  conv_lhs => rw [mul_comm tau k.lambda, pow_mul, hpow, ← map_pow]
  rw [logOneAdd_oneAddPowHom k.one_lt_modulus, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_comm,
    htau_eq_mu]

/-- **Section 4.2, Equation (24) (correctness of parameter-optimized Paillier decryption)**:
for any distinct primes `p, q` with `n = p * q`, `λ = lcm (p - 1) (q - 1)`, `τ * λ ≡ 1 [MOD n]`,
`κ = τ * λ`, plaintext `m < n`, and randomness `r` coprime to `n`, decrypting
`c = optEncrypt n m r = (1 + m * n) * r ^ n mod n ^ 2` via Equation (5) / (22) returns `m`
under both `optDecryptNat` and `optDecryptNatAlt`. -/
theorem optDecryptNat_optEncrypt (k : PaillierKey) {tau m r : ℕ}
    (htau : tau * k.lambda ≡ 1 [MOD k.modulus]) (hm : m < k.modulus) (hr : r.Coprime k.modulus) :
    optDecryptNat k.modulus (tau * k.lambda) (optEncrypt k.modulus m r) = m ∧
      optDecryptNatAlt k.modulus (tau * k.lambda) (optEncrypt k.modulus m r) = m := by
  have hn0 : k.modulus ≠ 0 := NeZero.ne k.modulus
  have h1lt : 1 < k.modulus := k.one_lt_modulus
  set c := optEncrypt k.modulus m r
  set kap := tau * k.lambda
  have hr_unit : r.Coprime (k.modulus ^ 2) := hr.pow_right 2
  have hpow_r : (r : ZMod (k.modulus ^ 2)) ^ (k.modulus * k.lambda) = 1 := by
    have h := congrArg Units.val (k.unit_pow_modulus_mul_lambda (ZMod.unitOfCoprime r hr_unit))
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using h
  have hc_cast : (c : ZMod (k.modulus ^ 2)) =
      (1 + (k.modulus : ZMod (k.modulus ^ 2))) ^ m * (r : ZMod (k.modulus ^ 2)) ^ k.modulus := by
    dsimp only [c]
    rw [optEncrypt_eq_cslib_ciphertext hn0, natCast_ciphertext hn0]
  have hc_pow : (c ^ kap : ZMod (k.modulus ^ 2)) =
      1 + ((m * kap : ℕ) : ZMod (k.modulus ^ 2)) * k.modulus := by
    calc (c ^ kap : ZMod (k.modulus ^ 2))
        = ((1 + (k.modulus : ZMod (k.modulus ^ 2))) ^ m *
            (r : ZMod (k.modulus ^ 2)) ^ k.modulus) ^ kap := by rw [hc_cast]
      _ = (1 + (k.modulus : ZMod (k.modulus ^ 2))) ^ (m * kap) *
            ((r : ZMod (k.modulus ^ 2)) ^ (k.modulus * k.lambda)) ^ tau := by
          conv_lhs => rw [mul_pow, ← pow_mul, ← pow_mul]
          conv_rhs => rw [← pow_mul]
          congr 2
          dsimp only [kap]
          ring
      _ = (1 + (k.modulus : ZMod (k.modulus ^ 2))) ^ (m * kap) := by
          rw [hpow_r, one_pow, mul_one]
      _ = 1 + ((m * kap : ℕ) : ZMod (k.modulus ^ 2)) * k.modulus :=
          ZMod.one_add_natCast_pow k.modulus (m * kap)
  have hmkap_mod : m * kap % k.modulus = m := by
    have hcong : m * kap ≡ m * 1 [MOD k.modulus] := Nat.ModEq.mul_left m htau
    rw [mul_one, Nat.ModEq, Nat.mod_eq_of_lt hm] at hcong
    exact hcong
  have hmod_val : c ^ kap % k.modulus ^ 2 = 1 + m * k.modulus := by
    have hval := congrArg ZMod.val hc_pow
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_add_natCast_mul h1lt, hmkap_mod] at hval
    exact hval
  have h1 : optDecryptNat k.modulus kap c = m := by
    unfold optDecryptNat
    rw [hmod_val, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega)]
  have hc_pow_pos : 1 ≤ c ^ kap := by
    by_contra h0
    have hz : c ^ kap = 0 := by omega
    rw [hz, Nat.zero_mod] at hmod_val
    omega
  have hmod_alt : (c ^ kap - 1) % k.modulus ^ 2 = m * k.modulus := by
    have hsub_cast : ((c ^ kap - 1 : ℕ) : ZMod (k.modulus ^ 2)) =
        ((m * k.modulus : ℕ) : ZMod (k.modulus ^ 2)) := by
      have h1_cast : ((c ^ kap : ℕ) : ZMod (k.modulus ^ 2)) =
          ((1 + m * k.modulus : ℕ) : ZMod (k.modulus ^ 2)) := by
        rw [← ZMod.natCast_mod, hmod_val]
      rw [Nat.cast_sub hc_pow_pos, Nat.cast_one, h1_cast, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_left]
    have hlt : m * k.modulus < k.modulus ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_right hm (by omega)
    have hval := congrArg ZMod.val hsub_cast
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
  have h2 : optDecryptNatAlt k.modulus kap c = m := by
    unfold optDecryptNatAlt
    rw [hmod_alt, Nat.mul_div_cancel _ (by omega)]
  exact ⟨h1, h2⟩

/-- **Formalization note on Section 1, Contribution 3 (line 41)**: contrary to the brief prose
remark that parameter optimization (`g = n + 1`) loses homomorphism, the optimized scheme retains
full additive and subtractive homomorphism on `(ZMod (n ^ 2))ˣ` (matching
`Cslib.Crypto.paillierDecrypt_mul`). -/
theorem optDecrypt_mul_preserves_add (k : PaillierKey) (hg : k.g = oneAddUnit k.modulus)
    {tau : ℕ} (htau : tau * k.lambda ≡ 1 [MOD k.modulus])
    (c₁ c₂ : (ZMod (k.modulus ^ 2))ˣ) :
    optDecryptUnit k.modulus (tau * k.lambda) (c₁ * c₂) =
        optDecryptUnit k.modulus (tau * k.lambda) c₁ +
        optDecryptUnit k.modulus (tau * k.lambda) c₂ ∧
      optDecryptUnit k.modulus (tau * k.lambda) (c₁ / c₂) =
        optDecryptUnit k.modulus (tau * k.lambda) c₁ -
        optDecryptUnit k.modulus (tau * k.lambda) c₂ := by
  rw [optDecryptUnit_eq_decrypt k hg htau, optDecryptUnit_eq_decrypt k hg htau,
    optDecryptUnit_eq_decrypt k hg htau, optDecryptUnit_eq_decrypt k hg htau]
  exact ⟨k.decrypt_mul c₁ c₂, k.decrypt_div c₁ c₂⟩

end Papers.arxiv_2301_13511
