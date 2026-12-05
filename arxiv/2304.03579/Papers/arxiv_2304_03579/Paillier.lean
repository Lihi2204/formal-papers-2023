module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Kazemian, Markus Helfert, "A
   lightweight Encryption Method For Privacy-Preserving in Process Mining", arXiv:2304.03579,
   https://arxiv.org/abs/2304.03579, DOI:
   https://doi.org/10.1109/DASC/PiCom/CBDCom/Cy59711.2023.10361442. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Data.ZMod.SquareModulus
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paillier Homomorphic Encryption (PHE) and Additive-Error Vulnerability

This module formalizes Definition 3 (Equation (8), `main.tex:172-184`), Algorithm 1
(`main.tex:185-206`), the concrete parameters `(j, k, g) = (3, 5, 22)` (`main.tex:351`), and
Section 5.3.1 (Equation and Proof 3, `main.tex:386-400`) of Kazemian and
Helfert (`arXiv:2304.03579`), while also bridging to `CslibFrontier.Crypto.Computational.Paillier`.

## Main definitions

* `Papers.arxiv_2304_03579.paillierL`: the Paillier quotient map `L(u) = (u - 1) / n`
  (`main.tex:178`).
* `Papers.arxiv_2304_03579.PaillierKey`: general Paillier key `(j, k, g)` with distinct primes
  `j ≠ k`, `gcd(jk, (j - 1)(k - 1)) = 1`, `g ∈ ℤ_{n^2}^*`, and `gcd(L(g^λ mod n²), n) = 1`.
* `Papers.arxiv_2304_03579.PaillierKey.encrypt` and
  `Papers.arxiv_2304_03579.PaillierKey.decrypt`: general Paillier encryption and decryption.
* `Papers.arxiv_2304_03579.paperPaillierKey`: concrete non-vacuity witness
  `(j, k, g) = (3, 5, 22)` from `main.tex:351`.
* `Papers.arxiv_2304_03579.binomialErrorTerms`,
  `Papers.arxiv_2304_03579.binomialInteriorTerms`, and
  `Papers.arxiv_2304_03579.phePerturbedRemainder`: explicit binomial additive-error expansion
  terms for Proof 3 (`main.tex:389-397`).

## Main results

* `Papers.arxiv_2304_03579.PaillierKey.decrypt_encrypt` and
  `Papers.arxiv_2304_03579.PaillierKey.decrypt_mul_mod`: exact correctness `D(E(x, r)) = x mod n`
  and additive homomorphism `D(E(x₁, r₁) * E(x₂, r₂) mod n²) = (x₁ + x₂) mod n` (`main.tex:182`).
* `Papers.arxiv_2304_03579.paillier_fails_equal_primes` and
  `Papers.arxiv_2304_03579.algorithm1_until_condition_inverted`: counterexamples showing the
  necessity of distinct primes `j ≠ k` and documenting the inverted `until` condition
  `gcd(L(g^λ mod n²), n) ≠ 1` in Algorithm 1 (`main.tex:197`).
* `Papers.arxiv_2304_03579.paillier_cslib_decrypt_encrypt`,
  `Papers.arxiv_2304_03579.paillier_cslib_decrypt_addCiphertexts`,
  `Papers.arxiv_2304_03579.paillier_cslib_finite_addHom`,
  `Papers.arxiv_2304_03579.paillier_cslib_computableInPolyTime_ciphertext`, and
  `Papers.arxiv_2304_03579.paillier_cslib_isPPTOn_encrypt`: direct recalls of the upstream
  `CslibFrontier` Paillier correctness, homomorphism, and polynomial-time theorems.
* `Papers.arxiv_2304_03579.phe_perturbed_product_mod` and
  `Papers.arxiv_2304_03579.add_pow_split_pos`: Equation and the binomial
  expansion of Proof 3 (`main.tex:389-397`), together with the `k = 0` boundary counterexample
  `add_pow_split_zero_false`.
-/

public section

namespace Papers.arxiv_2304_03579

/-! ### General Paillier cryptosystem (Definition 3, `main.tex:172-184`) -/

/-- The Paillier quotient function `L(u) = (u - 1) / n` (`main.tex:178`). -/
def paillierL (n u : ℕ) : ℕ := (u - 1) / n

/-- A valid general Paillier key `(j, k, g)` (`main.tex:177-179`): distinct primes `j ≠ k` with
`gcd(jk, (j - 1)(k - 1)) = 1`, base `g ∈ ℤ_{n^2}^*`, and `L(g^λ mod n²)` invertible modulo
`n = j * k` where `λ = lcm(j - 1, k - 1)`. -/
@[ext]
structure PaillierKey where
  /-- First prime factor `j`. -/
  j : ℕ
  /-- Second prime factor `k`. -/
  k : ℕ
  /-- Generator/base `g ∈ ℤ_{n^2}^*`. -/
  g : ℕ
  /-- Primality of `j`. -/
  j_prime : j.Prime
  /-- Primality of `k`. -/
  k_prime : k.Prime
  /-- Distinctness of `j` and `k`. -/
  j_ne_k : j ≠ k
  /-- Coprimality `gcd(jk, (j - 1)(k - 1)) = 1`. -/
  coprime_totient : (j * k).Coprime ((j - 1) * (k - 1))
  /-- Base `g` is a unit modulo `n ^ 2`. -/
  coprime_g : g.Coprime ((j * k) ^ 2)
  /-- `L(g ^ λ mod n ^ 2)` is coprime to `n`, ensuring `ν = L(g ^ λ mod n ^ 2)⁻¹ mod n` exists. -/
  coprime_mu : (paillierL (j * k) (g ^ Nat.lcm (j - 1) (k - 1) % (j * k) ^ 2)).Coprime (j * k)

namespace PaillierKey

/-- The public modulus `n = j * k` (`main.tex:177`). -/
def n (pk : PaillierKey) : ℕ := pk.j * pk.k

/-- The private Carmichael exponent `λ = lcm(j - 1, k - 1)` (`main.tex:177`). -/
def lam (pk : PaillierKey) : ℕ := Nat.lcm (pk.j - 1) (pk.k - 1)

/-- The value `μ = L(g ^ λ mod n ^ 2)` (`main.tex:178`). -/
def mu (pk : PaillierKey) : ℕ := paillierL pk.n (pk.g ^ pk.lam % pk.n ^ 2)

/-- The private decryption multiplier `ν = μ⁻¹ mod n` (`main.tex:178`). -/
def nu (pk : PaillierKey) : ℕ := ((pk.mu : ZMod pk.n)⁻¹).val

/-- The modulus `n = j * k` satisfies `1 < n`. -/
theorem one_lt_n (pk : PaillierKey) : 1 < pk.n := by
  have hj := pk.j_prime.two_le
  have hk := pk.k_prime.two_le
  dsimp [n]
  nlinarith

/-- The modulus `n = j * k` is positive. -/
theorem n_pos (pk : PaillierKey) : 0 < pk.n := lt_trans Nat.zero_lt_one pk.one_lt_n

/-- **General Paillier encryption** (`main.tex:180`): `E(x, r) = g ^ x * r ^ n mod n ^ 2`. -/
def encrypt (pk : PaillierKey) (x r : ℕ) : ℕ :=
  pk.g ^ x * r ^ pk.n % pk.n ^ 2

/-- **General Paillier decryption** (`main.tex:180`):
`D(c) = L(c ^ λ mod n ^ 2) * ν mod n`. -/
def decrypt (pk : PaillierKey) (c : ℕ) : ℕ :=
  paillierL pk.n (c ^ pk.lam % pk.n ^ 2) * pk.nu % pk.n

/-- Every ciphertext `E(x, r)` with `r ∈ ℤ_n^*` lies in `ℤ_{n^2}^*` (`main.tex:180`). -/
theorem encrypt_coprime_sq (pk : PaillierKey) (x : ℕ) {r : ℕ} (hr : r.Coprime pk.n) :
    (pk.encrypt x r).Coprime (pk.n ^ 2) := by
  dsimp [encrypt]
  have hr2 : r.Coprime (pk.n ^ 2) := hr.pow_right 2
  have hprod : (pk.g ^ x * r ^ pk.n).Coprime (pk.n ^ 2) :=
    (pk.coprime_g.pow_left x).mul_left (hr2.pow_left pk.n)
  rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hprod

/-- Binomial power identity `(1 + a * N) ^ x = 1 + (x * a) * N` in `ZMod (N ^ 2)`. -/
private theorem one_add_mul_natCast_pow (N a x : ℕ) :
    (1 + (a : ZMod (N ^ 2)) * (N : ZMod (N ^ 2))) ^ x =
      1 + ((x * a : ℕ) : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ _ x, ih]
    push_cast
    linear_combination ((x : ZMod (N ^ 2)) * (a : ZMod (N ^ 2)) ^ 2) *
      ZMod.natCast_mul_self_eq_zero N

/-- Carmichael's exponent theorem modulo `n ^ 2`: for any `u` coprime to `n = j * k`,
`u ^ (n * λ) ≡ 1 [MOD n ^ 2]`. -/
private theorem pow_n_mul_lam_modEq_one (pk : PaillierKey) {u : ℕ} (hu : u.Coprime pk.n) :
    u ^ (pk.n * pk.lam) ≡ 1 [MOD pk.n ^ 2] := by
  have hjk : pk.j.Coprime pk.k := (Nat.coprime_primes pk.j_prime pk.k_prime).mpr pk.j_ne_k
  have hjk2 : (pk.j ^ 2).Coprime (pk.k ^ 2) := hjk.pow 2 2
  have hsq : pk.n ^ 2 = pk.j ^ 2 * pk.k ^ 2 := mul_pow pk.j pk.k 2
  rw [hsq, ← Nat.modEq_and_modEq_iff_modEq_mul hjk2]
  have hprime_branch : ∀ (p : ℕ), p.Prime → u.Coprime p → p ∣ pk.n → (p - 1) ∣ pk.lam →
      u ^ (pk.n * pk.lam) ≡ 1 [MOD p ^ 2] := fun p hp hup hpn hplam ↦ by
    have htot : (p ^ 2).totient = p * (p - 1) := by
      rw [Nat.totient_prime_pow hp two_pos]
      simp
    have hdvd : (p ^ 2).totient ∣ pk.n * pk.lam := by
      rw [htot]
      exact mul_dvd_mul hpn hplam
    rcases hdvd with ⟨q', hq'⟩
    rw [hq', pow_mul]
    have heul : u ^ (p ^ 2).totient ≡ 1 [MOD p ^ 2] :=
      Nat.ModEq.pow_totient (hup.pow_right 2)
    simpa [one_pow] using heul.pow q'
  refine ⟨hprime_branch pk.j pk.j_prime (hu.coprime_dvd_right (dvd_mul_right pk.j pk.k))
      (dvd_mul_right pk.j pk.k) (Nat.dvd_lcm_left _ _),
    hprime_branch pk.k pk.k_prime (hu.coprime_dvd_right (dvd_mul_left pk.k pk.j))
      (dvd_mul_left pk.k pk.j) (Nat.dvd_lcm_right _ _)⟩

/-- `g ^ λ ≡ 1 [MOD n]`, so `g ^ λ mod n ^ 2 = 1 + μ * n`. -/
private theorem g_pow_lam_mod_eq (pk : PaillierKey) :
    pk.g ^ pk.lam % pk.n ^ 2 = 1 + pk.mu * pk.n := by
  have hjk : pk.j.Coprime pk.k := (Nat.coprime_primes pk.j_prime pk.k_prime).mpr pk.j_ne_k
  have hgn : pk.g.Coprime pk.n := pk.coprime_g.coprime_dvd_right (dvd_pow_self pk.n two_ne_zero)
  have hmod_p : ∀ (p : ℕ), p.Prime → pk.g.Coprime p → (p - 1) ∣ pk.lam →
      pk.g ^ pk.lam ≡ 1 [MOD p] := fun p hp hgp hdvd ↦ by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, pow_mul]
    have heul : pk.g ^ p.totient ≡ 1 [MOD p] := Nat.ModEq.pow_totient hgp
    rw [Nat.totient_prime hp] at heul
    simpa [one_pow] using heul.pow q
  have hmod_n : pk.g ^ pk.lam ≡ 1 [MOD pk.n] := by
    dsimp [n]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hjk]
    exact ⟨hmod_p pk.j pk.j_prime (hgn.coprime_dvd_right (dvd_mul_right _ _))
        (Nat.dvd_lcm_left _ _),
      hmod_p pk.k pk.k_prime (hgn.coprime_dvd_right (dvd_mul_left _ _))
        (Nat.dvd_lcm_right _ _)⟩
  have hrem : (pk.g ^ pk.lam % pk.n ^ 2) % pk.n = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self pk.n two_ne_zero)]
    exact Eq.trans hmod_n (Nat.mod_eq_of_lt pk.one_lt_n)
  set w := pk.g ^ pk.lam % pk.n ^ 2
  have hw_pos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with hw0 | hwpos
    · rw [hw0, Nat.zero_mod] at hrem
      omega
    · exact hwpos
  have hdiv_w : pk.n * (w / pk.n) + w % pk.n = w := Nat.div_add_mod w pk.n
  rw [hrem] at hdiv_w
  have hw_sub : w - 1 = pk.n * (w / pk.n) := by omega
  have hmu_eq : pk.mu = w / pk.n := by
    dsimp [mu, paillierL]
    rw [hw_sub, Nat.mul_div_right _ pk.n_pos]
  rw [hmu_eq]
  linarith

/-- **Exact correctness of general Paillier decryption** (Definition 3, `main.tex:180-184`):
for any plaintext `x` and randomness `r` coprime to `n`, `D(E(x, r)) = x mod n`. -/
theorem decrypt_encrypt (pk : PaillierKey) (x : ℕ) {r : ℕ} (hr : r.Coprime pk.n) :
    pk.decrypt (pk.encrypt x r) = x % pk.n := by
  have hn_pos : 0 < pk.n := pk.n_pos
  have hn1 : 1 < pk.n := pk.one_lt_n
  have : NeZero pk.n := ⟨hn_pos.ne'⟩
  have hg_zmod : (pk.g : ZMod (pk.n ^ 2)) ^ pk.lam =
      1 + (pk.mu : ZMod (pk.n ^ 2)) * (pk.n : ZMod (pk.n ^ 2)) := by
    have h1 : ((pk.g ^ pk.lam % pk.n ^ 2 : ℕ) : ZMod (pk.n ^ 2)) =
        ((1 + pk.mu * pk.n : ℕ) : ZMod (pk.n ^ 2)) :=
      congrArg (Nat.cast : ℕ → ZMod (pk.n ^ 2)) pk.g_pow_lam_mod_eq
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using h1
  have hr_zmod : (r : ZMod (pk.n ^ 2)) ^ (pk.n * pk.lam) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ (pk.n ^ 2)).mpr (pk.pow_n_mul_lam_modEq_one hr)
    simpa only [Nat.cast_pow, Nat.cast_one] using h
  have hc_zmod : ((pk.encrypt x r : ℕ) : ZMod (pk.n ^ 2)) ^ pk.lam =
      1 + ((x * pk.mu : ℕ) : ZMod (pk.n ^ 2)) * (pk.n : ZMod (pk.n ^ 2)) := by
    dsimp [encrypt]
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_pow,
      ← pow_mul, mul_comm x pk.lam, pow_mul, hg_zmod, ← pow_mul, hr_zmod, mul_one,
      one_add_mul_natCast_pow]
  have hpow : pk.encrypt x r ^ pk.lam % pk.n ^ 2 = 1 + x * pk.mu % pk.n * pk.n := by
    have hv := congrArg ZMod.val hc_zmod
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_add_natCast_mul hn1] at hv
    exact hv
  have hmu_nu : (pk.mu : ZMod pk.n) * (pk.nu : ZMod pk.n) = 1 := by
    dsimp [nu]
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one pk.mu pk.coprime_mu
  dsimp [decrypt, paillierL]
  rw [hpow, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hn_pos,
    ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_mul, ZMod.natCast_mod]
  rw [mul_assoc, hmu_nu, mul_one]

/-- For `x < n` and `r` coprime to `n`, `D(E(x, r)) = x` (`main.tex:184`). -/
theorem decrypt_encrypt_of_lt (pk : PaillierKey) {x r : ℕ} (hx : x < pk.n) (hr : r.Coprime pk.n) :
    pk.decrypt (pk.encrypt x r) = x := by
  rw [pk.decrypt_encrypt x hr, Nat.mod_eq_of_lt hx]

/-- **Additive homomorphism of general Paillier** (Equation (8), `main.tex:182`):
`D(E(x₁, r₁) · E(x₂, r₂) mod n²) = (x₁ + x₂) mod n`. -/
theorem decrypt_mul_mod (pk : PaillierKey) (x₁ x₂ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime pk.n) (hr₂ : r₂.Coprime pk.n) :
    pk.decrypt (pk.encrypt x₁ r₁ * pk.encrypt x₂ r₂ % pk.n ^ 2) = (x₁ + x₂) % pk.n := by
  have hprod : pk.encrypt x₁ r₁ * pk.encrypt x₂ r₂ % pk.n ^ 2 =
      pk.encrypt (x₁ + x₂) (r₁ * r₂) := by
    dsimp [encrypt]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, pow_add, mul_pow]
    congr 1
    ring
  rw [hprod]
  exact pk.decrypt_encrypt (x₁ + x₂) (hr₁.mul_left hr₂)

end PaillierKey

/-! ### Concrete paper witness (`main.tex:351`) and counterexamples (`main.tex:177, 197`) -/

/-- **Non-vacuity witness using the paper's exact parameters** (`main.tex:351`):
`j = 3`, `k = 5`, `g = 22` (`n = 15`, `λ = 4`, `μ = 2`, `ν = 8`). -/
def paperPaillierKey : PaillierKey where
  j := 3
  k := 5
  g := 22
  j_prime := by decide
  k_prime := by decide
  j_ne_k := by decide
  coprime_totient := by decide
  coprime_g := by decide
  coprime_mu := by decide

/-- Verification of the derived parameters of `paperPaillierKey`: `n = 15`, `λ = 4`, `μ = 2`. -/
theorem paperPaillierKey_params :
    paperPaillierKey.n = 15 ∧ paperPaillierKey.lam = 4 ∧ paperPaillierKey.mu = 2 := by
  decide

/-- **Counterexample to equal primes `j = k = 3`** (`main.tex:177`):
`j = k = 3` satisfies `j.Prime`, `k.Prime`, and `gcd(jk, (j - 1)(k - 1)) = 1` (`gcd(9, 4) = 1`),
yet for `r = 2` (coprime to `n = 9`), `2 ^ (9 * 2) % 81 = 28 ≠ 1` and decryption of `E(0, 2)`
fails to return `0`. -/
theorem paillier_fails_equal_primes :
    Nat.Prime 3 ∧ (3 * 3).Coprime ((3 - 1) * (3 - 1)) ∧ Nat.Coprime 2 (3 * 3) ∧
      2 ^ (9 * Nat.lcm (3 - 1) (3 - 1)) % (9 ^ 2) = 28 ∧
      paillierL 9 ((10 ^ 0 * 2 ^ 9 % 81) ^ Nat.lcm 2 2 % 81) * 5 % 9 ≠ 0 := by
  decide

/-- **Counterexample documenting the inverted `until` condition in Algorithm 1**
(`main.tex:197`): for `(j, k) = (3, 5)` (`n = 15, λ = 4`) and `g = 46 ∈ ℤ_{225}^*`,
`gcd(L(g ^ λ mod n²), n) = 3 ≠ 1` (triggering termination of Algorithm 1 line 197), yet
`L(g ^ λ mod n²) = 12` has no modular inverse modulo `15`, and plaintexts `x = 0` and `x = 5`
encrypt to the identical ciphertext `1` (making decryption impossible). -/
theorem algorithm1_until_condition_inverted :
    Nat.Coprime 46 (15 ^ 2) ∧
      Nat.gcd (paillierL 15 (46 ^ 4 % 15 ^ 2)) 15 = 3 ∧
      (∀ nu : ℕ, paillierL 15 (46 ^ 4 % 15 ^ 2) * nu % 15 ≠ 1) ∧
      46 ^ 0 * 1 ^ 15 % 15 ^ 2 = 46 ^ 5 * 1 ^ 15 % 15 ^ 2 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro nu h
  have h12 : paillierL 15 (46 ^ 4 % 15 ^ 2) = 12 := by decide
  rw [h12] at h
  omega

/-! ### Direct bridge to `CslibFrontier.Crypto.Computational.Paillier` -/

/-- Upstream recall of `Cslib.Crypto.Paillier.decrypt_encrypt`: perfect correctness of the
canonical `g = 1 + N` Paillier scheme on binary words. -/
theorem paillier_cslib_decrypt_encrypt {gen : ℕ → Cslib.ProbComp
      Cslib.Crypto.BalancedModulus.Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (Cslib.ProbComp.eval
      (Cslib.Crypto.Paillier.keyGen gen n)).support)
    {m : ℕ} (hm : m < Turing.MultiTapeTM.ofBits keys.1)
    {ct : List Bool}
    (hct : ct ∈ (Cslib.ProbComp.eval
      (Cslib.Crypto.Paillier.encrypt n keys.1 m)).support) :
    Cslib.Crypto.Paillier.decrypt keys.2 ct = Turing.MultiTapeTM.encNat m :=
  Cslib.Crypto.Paillier.decrypt_encrypt hkeys hm hct

/-- Upstream recall of `Cslib.Crypto.Paillier.decrypt_addCiphertexts`: additive homomorphism of
Paillier encryption on binary words (Equation (8), `main.tex:182`). -/
theorem paillier_cslib_decrypt_addCiphertexts {gen : ℕ → Cslib.ProbComp
      Cslib.Crypto.BalancedModulus.Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (Cslib.ProbComp.eval
      (Cslib.Crypto.Paillier.keyGen gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (Cslib.ProbComp.eval
      (Cslib.Crypto.Paillier.encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (Cslib.ProbComp.eval
      (Cslib.Crypto.Paillier.encrypt n keys.1 m₂)).support) :
    Cslib.Crypto.Paillier.decrypt keys.2
        (Cslib.Crypto.Paillier.addCiphertexts keys.1 ct₁ ct₂) =
      Turing.MultiTapeTM.encNat ((m₁ + m₂) % Turing.MultiTapeTM.ofBits keys.1) :=
  Cslib.Crypto.Paillier.decrypt_addCiphertexts hkeys hct₁ hct₂

/-- Upstream recall of `Cslib.Crypto.paillierDecrypt_mul`: additive homomorphism at a fixed
modulus `N` (`CslibFrontier.Crypto.Computational.Paillier.Finite`). -/
theorem paillier_cslib_finite_addHom {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m₁ m₂ : ZMod N} {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (Cslib.ProbComp.eval (Cslib.Crypto.paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (Cslib.ProbComp.eval (Cslib.Crypto.paillierEncrypt N m₂)).support) :
    Cslib.Crypto.paillierDecrypt N N.totient (c₁ * c₂) = m₁ + m₂ :=
  Cslib.Crypto.paillierDecrypt_mul hcop hc₁ hc₂

/-- Upstream recall of `Cslib.Crypto.Paillier.computableInPolyTime_ciphertext`: Paillier
ciphertext computation is polynomial-time in the binary input encodings. -/
theorem paillier_cslib_computableInPolyTime_ciphertext {α : Type} {input : α ↪ List Bool}
    {N m r : α → ℕ}
    (hN : Turing.MultiTapeTM.ComputableInPolyTime N input Turing.MultiTapeTM.encNat)
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m input Turing.MultiTapeTM.encNat)
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r input Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ Cslib.Crypto.Paillier.ciphertext (N a) (m a) (r a))
      input Turing.MultiTapeTM.encNat :=
  Cslib.Crypto.Paillier.computableInPolyTime_ciphertext hN hm hr

/-- Upstream recall of `Cslib.Crypto.Paillier.isPPTOn_encrypt`: Paillier encryption is uniformly
strict probabilistic polynomial-time. -/
theorem paillier_cslib_isPPTOn_encrypt :
    Cslib.Probability.IsPPTOn
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat))
      Turing.MultiTapeTM.encBits
      (fun ⟨n, pk, m⟩ ↦ Cslib.Crypto.Paillier.encrypt n pk m) :=
  Cslib.Crypto.Paillier.isPPTOn_encrypt

/-! ### Section 5.3.1: Additive-error vulnerability of PHE (Equation, Proof 3) -/

/-- Sum of all binomial expansion terms of `(a + a') ^ k` containing at least one factor of `a'`. -/
def binomialErrorTerms (a a' k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 k, k.choose i * a ^ (k - i) * a' ^ i

/-- Sum of strictly interior binomial expansion terms (`1 ≤ i ≤ k - 1`), corresponding to
`¨g` / `¨r` in Proof 3 (`main.tex:395-397`). -/
def binomialInteriorTerms (a a' k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ioo 0 k, k.choose i * a ^ (k - i) * a' ^ i

/-- Every binomial error term vanishes when the additive base error `a' = 0`. -/
@[simp]
theorem binomialErrorTerms_zero_right (a k : ℕ) : binomialErrorTerms a 0 k = 0 := by
  unfold binomialErrorTerms
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [zero_pow (by omega), mul_zero]

/-- **Exact binomial decomposition**: `(a + a') ^ k = a ^ k + binomialErrorTerms a a' k`
for every `k : ℕ`. -/
theorem add_pow_eq_add_binomialErrorTerms (a a' k : ℕ) :
    (a + a') ^ k = a ^ k + binomialErrorTerms a a' k := by
  rw [add_comm a a', add_pow]
  have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  rw [← Finset.add_sum_erase _ _ h0, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one]
  congr 1
  unfold binomialErrorTerms
  have herase : (Finset.range (k + 1)).erase 0 = Finset.Icc 1 k := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [herase]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.cast_id]
  ring

/-- **Proof 3 binomial split for positive exponents** (`main.tex:395-397`):
for `1 ≤ k`, `(a + a') ^ k = a ^ k + a' ^ k + binomialInteriorTerms a a' k`. -/
theorem add_pow_split_pos (a a' : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (a + a') ^ k = a ^ k + a' ^ k + binomialInteriorTerms a a' k := by
  rw [add_pow_eq_add_binomialErrorTerms]
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  unfold binomialErrorTerms binomialInteriorTerms
  rw [← Finset.add_sum_erase _ _ hk_mem]
  have htermk : k.choose k * a ^ (k - k) * a' ^ k = a' ^ k := by simp
  rw [htermk]
  have herase : (Finset.Icc 1 k).erase k = Finset.Ioo 0 k := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioo]
    omega
  rw [herase, add_assoc]

/-- **Boundary counterexample for Proof 3 at `k = 0`**: the split
`(a + a') ^ k = a ^ k + a' ^ k + …` fails when `k = 0` because
`(a + a') ^ 0 = 1 < 2 = a ^ 0 + a' ^ 0`. -/
theorem add_pow_split_zero_false (a a' : ℕ) : (a + a') ^ 0 ≠ a ^ 0 + a' ^ 0 := by
  norm_num

/-- Explicit additive-error remainder `ℜ` in Equation (`main.tex:389-397`),
collecting every cross-term containing at least one additive base error (`g'`, `r₁'`, or `r₂'`). -/
def phePerturbedRemainder (g g' r₁ r₁' r₂ r₂' x₁ x₁' x₂ x₂' n n' : ℕ) : ℕ :=
  let E := x₁ + x₁' + x₂ + x₂'
  let M := n + n'
  let G₀ := g ^ E
  let G_err := binomialErrorTerms g g' E
  let R₀ := (r₁ * r₂) ^ M
  let R_err := r₁ ^ M * binomialErrorTerms r₂ r₂' M +
    binomialErrorTerms r₁ r₁' M * (r₂ + r₂') ^ M
  G₀ * R_err + G_err * (R₀ + R_err)

/-- When all base additive errors vanish (`g' = r₁' = r₂' = 0`), the remainder `ℜ` is zero. -/
theorem phePerturbedRemainder_eq_zero_of_no_base_error (g r₁ r₂ x₁ x₁' x₂ x₂' n n' : ℕ) :
    phePerturbedRemainder g 0 r₁ 0 r₂ 0 x₁ x₁' x₂ x₂' n n' = 0 := by
  simp [phePerturbedRemainder]

/-- **Equation and Proof 3** (`main.tex:389-397`):
the product of two additive-error-perturbed Paillier ciphertexts splits modulo `(n + n') ^ 2` into
the error-free-base term `g ^ (x₁ + x₁' + x₂ + x₂') · (r₁ · r₂) ^ (n + n')` plus the explicit
error-base remainder `ℜ = phePerturbedRemainder …`. -/
theorem phe_perturbed_product_mod (g g' r₁ r₁' r₂ r₂' x₁ x₁' x₂ x₂' n n' : ℕ) :
    ((g + g') ^ (x₁ + x₁') * (r₁ + r₁') ^ (n + n') *
        ((g + g') ^ (x₂ + x₂') * (r₂ + r₂') ^ (n + n'))) % (n + n') ^ 2 =
      (g ^ (x₁ + x₁' + x₂ + x₂') * (r₁ * r₂) ^ (n + n') +
        phePerturbedRemainder g g' r₁ r₁' r₂ r₂' x₁ x₁' x₂ x₂' n n') % (n + n') ^ 2 := by
  congr 1
  have hcombine :
      (g + g') ^ (x₁ + x₁') * (r₁ + r₁') ^ (n + n') *
        ((g + g') ^ (x₂ + x₂') * (r₂ + r₂') ^ (n + n')) =
      (g + g') ^ (x₁ + x₁' + x₂ + x₂') * ((r₁ + r₁') ^ (n + n') * (r₂ + r₂') ^ (n + n')) := by
    have hexp : x₁ + x₁' + x₂ + x₂' = (x₁ + x₁') + (x₂ + x₂') := by omega
    rw [hexp, pow_add]
    ring
  rw [hcombine, add_pow_eq_add_binomialErrorTerms g g' (x₁ + x₁' + x₂ + x₂'),
    add_pow_eq_add_binomialErrorTerms r₁ r₁' (n + n'),
    add_pow_eq_add_binomialErrorTerms r₂ r₂' (n + n')]
  dsimp only [phePerturbedRemainder]
  rw [mul_pow, add_pow_eq_add_binomialErrorTerms r₂ r₂' (n + n')]
  ring

/-- **Additive plaintext-error propagation under Paillier decryption** (`main.tex:399`):
even with zero base/modulus errors, plaintext additive errors `x₁'`, `x₂'` additively corrupt the
decrypted sum modulo `n`. -/
theorem phe_plaintext_error_propagation (pk : PaillierKey) (x₁ x₁' x₂ x₂' : ℕ)
    {r₁ r₂ : ℕ} (hr₁ : r₁.Coprime pk.n) (hr₂ : r₂.Coprime pk.n) :
    pk.decrypt (pk.encrypt (x₁ + x₁') r₁ * pk.encrypt (x₂ + x₂') r₂ % pk.n ^ 2) =
      (x₁ + x₁' + x₂ + x₂') % pk.n := by
  rw [pk.decrypt_mul_mod (x₁ + x₁') (x₂ + x₂') hr₁ hr₂]
  congr 1
  omega

end Papers.arxiv_2304_03579
