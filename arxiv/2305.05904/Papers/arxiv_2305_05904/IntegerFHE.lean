module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nimish Jain, Aswani Kumar Cherukuri,
   "Revisiting Fully Homomorphic Encryption Schemes", arXiv:2305.05904,
   https://arxiv.org/abs/2305.05904. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Somewhat Homomorphic Encryption over Integers (DGHV, Section 3.2)

Formalizes the symmetric somewhat homomorphic encryption (SWHE) scheme over the integers
presented in Section 3.2 (`paper.md:208-253`) of *Revisiting Fully Homomorphic Encryption
Schemes* (`arXiv:2305.05904`), originally due to van Dijk, Gentry, Halevi, and Vaikuntanathan
(EUROCRYPT 2010, [11]).

For an odd positive private key `p : ℕ`, a plaintext bit `m ∈ {0, 1}`, integer noise `r : ℤ`,
and integer multiple `q : ℤ`, encryption is `c = E(m) = m + 2 * r + p * q` and decryption is
`D(c) = (c mod_centered p) mod 2`, realized canonically via Mathlib's `ZMod.valMinAbs`.

## Main definitions

* `Papers.arxiv_2305_05904.dghvEncrypt`: integer ciphertext `m + 2 * r + p * q`.
* `Papers.arxiv_2305_05904.dghvDecrypt`: centered-residue parity decryption
  `(c : ZMod p).valMinAbs % 2`.
* `Papers.arxiv_2305_05904.dghvMulNoise`: multiplicative noise term
  `m₁ * m₂ + 2 * (m₁ * r₂ + m₂ * r₁ + 2 * r₁ * r₂)`.
* `Papers.arxiv_2305_05904.dghvMulQuotient`: integer quotient `k` in `E(m₁) * E(m₂) = N + k * p`.

## Main results

* `Papers.arxiv_2305_05904.valMinAbs_intCast_eq_of_two_mul_abs_lt`:
  for odd `p`, `((y : ℤ) : ZMod p).valMinAbs = y` whenever `2 * |y| < p`.
* `Papers.arxiv_2305_05904.dghvDecrypt_encrypt` and `dghvDecrypt_encrypt_real`:
  correctness of fresh DGHV encryption under `|m + 2 * r| < p / 2`.
* `Papers.arxiv_2305_05904.dghvEncrypt_add`, `dghvDecrypt_add`, `dghvDecrypt_add_real`, and
  `dghvDecrypt_sum`: additive homomorphism and finite-sum noise bound (`paper.md:233-240`).
* `Papers.arxiv_2305_05904.dghvEncrypt_mul`, `dghvDecrypt_mul`, `dghvDecrypt_mul_real`,
  `dghvDecrypt_mul_nonneg`, and `dghvDecrypt_prod`: multiplicative homomorphism and exponential
  multiplicative noise growth (`paper.md:242-252`).
* `Papers.arxiv_2305_05904.dghvDecrypt_mvPolynomial`: general multivariate integer polynomial
  evaluation on ciphertexts.
* `Papers.arxiv_2305_05904.dghv_nonvacuity_witness`: concrete non-degenerate joint witness
  (`p = 101`, `m₁ = 1`, `m₂ = 1`, `r₁ = 2`, `r₂ = -1`, `q₁ = 7`, `q₂ = 13`).
-/

public section

namespace Papers.arxiv_2305_05904

/-- Encryption in the symmetric SWHE scheme over integers (`paper.md:222-225`):
`c = E(m) = m + 2 * r + p * q`. -/
def dghvEncrypt (p : ℕ) (q r m : ℤ) : ℤ :=
  m + 2 * r + (p : ℤ) * q

/-- Decryption in the symmetric SWHE scheme over integers (`paper.md:228-231`):
`D(c) = (c mod p) mod 2`, where `c mod p` is the centered residue `(c : ZMod p).valMinAbs`
in `(-p/2, p/2)`. -/
def dghvDecrypt (p : ℕ) (c : ℤ) : ℤ :=
  (c : ZMod p).valMinAbs % 2

/-- Multiplicative noise term `N = m₁ * m₂ + 2 * (m₁ * r₂ + m₂ * r₁ + 2 * r₁ * r₂)`
(`paper.md:250`). -/
def dghvMulNoise (m₁ m₂ r₁ r₂ : ℤ) : ℤ :=
  m₁ * m₂ + 2 * (m₁ * r₂ + m₂ * r₁ + 2 * r₁ * r₂)

/-- Explicit integer quotient `k` satisfying `E(m₁) * E(m₂) = N + k * p` (`paper.md:246`). -/
def dghvMulQuotient (p : ℕ) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ) : ℤ :=
  q₁ * (m₂ + 2 * r₂) + q₂ * (m₁ + 2 * r₁) + (p : ℤ) * q₁ * q₂

/-- Reducing `dghvEncrypt p q r m` modulo the private key `p` eliminates the random multiple
`p * q`, leaving the plaintext-plus-noise term `m + 2 * r`. -/
theorem dghvEncrypt_intCast_eq (p : ℕ) (q r m : ℤ) :
    ((dghvEncrypt p q r m : ℤ) : ZMod p) = ((m + 2 * r : ℤ) : ZMod p) := by
  unfold dghvEncrypt
  push_cast
  simp

/-- When the quotient `q = 0`, `dghvEncrypt p 0 r m` reduces to `m + 2 * r`. -/
@[simp]
theorem dghvEncrypt_zero_quotient (p : ℕ) (r m : ℤ) :
    dghvEncrypt p 0 r m = m + 2 * r := by
  unfold dghvEncrypt
  ring

/-- Exact equivalence between the integer bound `2 * |y| < p` and the real inequality
`|(y : ℝ)| < (p : ℝ) / 2` written in Section 3.2 (`paper.md:240, 252`). -/
theorem two_mul_abs_lt_iff_abs_lt_half (p : ℕ) (y : ℤ) :
    2 * |y| < (p : ℤ) ↔ |(y : ℝ)| < (p : ℝ) / 2 := by
  have hcast : (2 * |y| : ℤ) < (p : ℤ) ↔ ((2 * |y| : ℤ) : ℝ) < ((p : ℤ) : ℝ) :=
    Int.cast_lt.symm
  rw [hcast]
  push_cast
  constructor <;> intro h <;> linarith

/-- For an odd positive modulus `p`, any integer `y` with `2 * |y| < p` is its own centered
residue modulo `p`. -/
theorem valMinAbs_intCast_eq_of_two_mul_abs_lt {p : ℕ} (hp : Odd p) {y : ℤ}
    (hy : 2 * |y| < (p : ℤ)) : ((y : ℤ) : ZMod p).valMinAbs = y := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩
  · have hneg : -|y| ≤ y := neg_abs_le y
    linarith
  · have hpos : y ≤ |y| := le_abs_self y
    linarith

/-- Any ciphertext congruent to `y` modulo an odd modulus `p` with `2 * |y| < p` decrypts to
`y % 2`. -/
theorem dghvDecrypt_of_intCast_eq {p : ℕ} (hp : Odd p) {c y : ℤ}
    (hc : (c : ZMod p) = (y : ZMod p)) (hy : 2 * |y| < (p : ℤ)) :
    dghvDecrypt p c = y % 2 := by
  unfold dghvDecrypt
  rw [hc, valMinAbs_intCast_eq_of_two_mul_abs_lt hp hy]

/-- Adding any multiple of `p` does not change `dghvDecrypt p`. -/
theorem dghvDecrypt_add_mul_key (p : ℕ) (y k : ℤ) :
    dghvDecrypt p (y + (p : ℤ) * k) = dghvDecrypt p y := by
  unfold dghvDecrypt
  have hcast : ((y + (p : ℤ) * k : ℤ) : ZMod p) = (y : ZMod p) := by
    push_cast
    simp
  rw [hcast]

/-- Decryption correctness for any integer message `m` (modulo 2) whenever `2 * |m + 2 * r| < p`. -/
theorem dghvDecrypt_encrypt_mod_two {p : ℕ} (hp : Odd p) (q r m : ℤ)
    (hnoise : 2 * |m + 2 * r| < (p : ℤ)) :
    dghvDecrypt p (dghvEncrypt p q r m) = m % 2 := by
  rw [dghvDecrypt_of_intCast_eq hp (dghvEncrypt_intCast_eq p q r m) hnoise]
  omega

/-- Decryption correctness for binary plaintexts `m ∈ {0, 1}` (`paper.md:222-231`):
`D(E(m)) = m` whenever `p` is odd and `2 * |m + 2 * r| < p`. -/
theorem dghvDecrypt_encrypt {p : ℕ} (hp : Odd p) (q r m : ℤ) (hm : m = 0 ∨ m = 1)
    (hnoise : 2 * |m + 2 * r| < (p : ℤ)) :
    dghvDecrypt p (dghvEncrypt p q r m) = m := by
  rw [dghvDecrypt_encrypt_mod_two hp q r m hnoise]
  rcases hm with rfl | rfl <;> norm_num

/-- Real-valued threshold form of fresh decryption correctness (`|(m + 2 * r : ℝ)| < p / 2`). -/
theorem dghvDecrypt_encrypt_real {p : ℕ} (hp : Odd p) (q r m : ℤ) (hm : m = 0 ∨ m = 1)
    (hnoise : |(m + 2 * r : ℝ)| < (p : ℝ) / 2) :
    dghvDecrypt p (dghvEncrypt p q r m) = m := by
  refine dghvDecrypt_encrypt hp q r m hm ?_
  rw [two_mul_abs_lt_iff_abs_lt_half]
  simpa using hnoise

/-- When the noise `m + 2 * r` is nonnegative and strictly less than `p`, standard Euclidean
`(c % p) % 2` also recovers `m % 2` (`paper.md:230`). -/
theorem dghvDecrypt_euclidean_encrypt {p : ℕ} (q r m : ℤ)
    (hlo : 0 ≤ m + 2 * r) (hhi : m + 2 * r < (p : ℤ)) :
    (dghvEncrypt p q r m % (p : ℤ)) % 2 = m % 2 := by
  unfold dghvEncrypt
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  omega

/-! ### Homomorphism over Addition (`paper.md:233-240`) -/

/-- Exact algebraic sum of two DGHV ciphertexts (`paper.md:235-238`, with the corrected key
factor `p` in place of the typographical `q` on `paper.md:237`):
`E(m₁) + E(m₂) = (m₁ + m₂) + 2 * (r₁ + r₂) + p * (q₁ + q₂)`. -/
theorem dghvEncrypt_add (p : ℕ) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ) :
    dghvEncrypt p q₁ r₁ m₁ + dghvEncrypt p q₂ r₂ m₂ =
      dghvEncrypt p (q₁ + q₂) (r₁ + r₂) (m₁ + m₂) := by
  unfold dghvEncrypt
  ring

/-- Homomorphism over addition (`paper.md:233-240`):
the sum of two ciphertexts decrypts to `(m₁ + m₂) % 2` (XOR on `{0, 1}`) whenever
`2 * |(m₁ + m₂) + 2 * (r₁ + r₂)| < p`. -/
theorem dghvDecrypt_add {p : ℕ} (hp : Odd p) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ)
    (hnoise : 2 * |(m₁ + m₂) + 2 * (r₁ + r₂)| < (p : ℤ)) :
    dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ + dghvEncrypt p q₂ r₂ m₂) = (m₁ + m₂) % 2 := by
  rw [dghvEncrypt_add]
  exact dghvDecrypt_encrypt_mod_two hp (q₁ + q₂) (r₁ + r₂) (m₁ + m₂) hnoise

/-- Real-valued threshold form of additive homomorphism matching `paper.md:240`:
`|(m₁ + m₂) + 2 * (r₁ + r₂)| < p / 2`. -/
theorem dghvDecrypt_add_real {p : ℕ} (hp : Odd p) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ)
    (hnoise : |((m₁ + m₂) + 2 * (r₁ + r₂) : ℝ)| < (p : ℝ) / 2) :
    dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ + dghvEncrypt p q₂ r₂ m₂) = (m₁ + m₂) % 2 := by
  refine dghvDecrypt_add hp q₁ q₂ r₁ r₂ m₁ m₂ ?_
  rw [two_mul_abs_lt_iff_abs_lt_half]
  simpa using hnoise

/-- Iterated additive homomorphism (`paper.md:240`): any finite sum of ciphertexts decrypts to
the sum of plaintexts modulo 2 while the summed noise stays strictly below `p / 2`. -/
theorem dghvDecrypt_sum {ι : Type*} {p : ℕ} (hp : Odd p) (s : Finset ι)
    (q r m : ι → ℤ)
    (hnoise : 2 * |∑ i ∈ s, (m i + 2 * r i)| < (p : ℤ)) :
    dghvDecrypt p (∑ i ∈ s, dghvEncrypt p (q i) (r i) (m i)) = (∑ i ∈ s, m i) % 2 := by
  have hsum : ∑ i ∈ s, dghvEncrypt p (q i) (r i) (m i) =
      (∑ i ∈ s, (m i + 2 * r i)) + (p : ℤ) * (∑ i ∈ s, q i) := by
    simp only [dghvEncrypt, Finset.sum_add_distrib, Finset.mul_sum]
  have hcast : ((∑ i ∈ s, dghvEncrypt p (q i) (r i) (m i) : ℤ) : ZMod p) =
      ((∑ i ∈ s, (m i + 2 * r i) : ℤ) : ZMod p) := by
    rw [hsum]
    push_cast
    simp
  rw [dghvDecrypt_of_intCast_eq hp hcast hnoise]
  have hpar : ∑ i ∈ s, (m i + 2 * r i) = (∑ i ∈ s, m i) + 2 * (∑ i ∈ s, r i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hpar]
  omega

/-! ### Homomorphism over Multiplication (`paper.md:242-252`) -/

/-- The multiplicative noise term factors as the product of the individual noise terms:
`N = (m₁ + 2 * r₁) * (m₂ + 2 * r₂)`. -/
theorem dghvMulNoise_eq_mul (m₁ m₂ r₁ r₂ : ℤ) :
    dghvMulNoise m₁ m₂ r₁ r₂ = (m₁ + 2 * r₁) * (m₂ + 2 * r₂) := by
  unfold dghvMulNoise
  ring

/-- Exact algebraic product of two DGHV ciphertexts (`paper.md:245-250`):
`E(m₁) * E(m₂) = m₁ * m₂ + 2 * (m₁ * r₂ + m₂ * r₁ + 2 * r₁ * r₂) + k * p`. -/
theorem dghvEncrypt_mul (p : ℕ) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ) :
    dghvEncrypt p q₁ r₁ m₁ * dghvEncrypt p q₂ r₂ m₂ =
      dghvMulNoise m₁ m₂ r₁ r₂ + dghvMulQuotient p q₁ q₂ r₁ r₂ m₁ m₂ * (p : ℤ) := by
  unfold dghvEncrypt dghvMulNoise dghvMulQuotient
  ring

/-- Homomorphism over multiplication (`paper.md:242-252`):
the product of two ciphertexts decrypts to `(m₁ * m₂) % 2` whenever `p` is odd and
`2 * |N| < p`. -/
theorem dghvDecrypt_mul {p : ℕ} (hp : Odd p) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ)
    (hnoise : 2 * |dghvMulNoise m₁ m₂ r₁ r₂| < (p : ℤ)) :
    dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ * dghvEncrypt p q₂ r₂ m₂) = (m₁ * m₂) % 2 := by
  have hcast : ((dghvEncrypt p q₁ r₁ m₁ * dghvEncrypt p q₂ r₂ m₂ : ℤ) : ZMod p) =
      ((dghvMulNoise m₁ m₂ r₁ r₂ : ℤ) : ZMod p) := by
    rw [dghvEncrypt_mul]
    push_cast
    simp
  rw [dghvDecrypt_of_intCast_eq hp hcast hnoise]
  unfold dghvMulNoise
  omega

/-- Multiplicative homomorphism for binary plaintexts `m₁, m₂ ∈ {0, 1}` recovers `m₁ * m₂`
exactly (`paper.md:242-252`). -/
theorem dghvDecrypt_mul_bit {p : ℕ} (hp : Odd p) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ)
    (hm₁ : m₁ = 0 ∨ m₁ = 1) (hm₂ : m₂ = 0 ∨ m₂ = 1)
    (hnoise : 2 * |dghvMulNoise m₁ m₂ r₁ r₂| < (p : ℤ)) :
    dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ * dghvEncrypt p q₂ r₂ m₂) = m₁ * m₂ := by
  rw [dghvDecrypt_mul hp q₁ q₂ r₁ r₂ m₁ m₂ hnoise]
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;> norm_num

/-- Real-valued threshold form of multiplicative homomorphism (`|(N : ℝ)| < p / 2`). -/
theorem dghvDecrypt_mul_real {p : ℕ} (hp : Odd p) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ)
    (hnoise : |(dghvMulNoise m₁ m₂ r₁ r₂ : ℝ)| < (p : ℝ) / 2) :
    dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ * dghvEncrypt p q₂ r₂ m₂) = (m₁ * m₂) % 2 := by
  refine dghvDecrypt_mul hp q₁ q₂ r₁ r₂ m₁ m₂ ?_
  rw [two_mul_abs_lt_iff_abs_lt_half]
  simpa using hnoise

/-- Under nonnegative ciphertext noise (`0 ≤ m₁ + 2 * r₁` and `0 ≤ m₂ + 2 * r₂`), the one-sided
bound `N < p / 2` written on `paper.md:252` is sufficient for multiplicative decryption. -/
theorem dghvDecrypt_mul_nonneg {p : ℕ} (hp : Odd p) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ)
    (h1 : 0 ≤ m₁ + 2 * r₁) (h2 : 0 ≤ m₂ + 2 * r₂)
    (hnoise : (dghvMulNoise m₁ m₂ r₁ r₂ : ℝ) < (p : ℝ) / 2) :
    dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ * dghvEncrypt p q₂ r₂ m₂) = (m₁ * m₂) % 2 := by
  have hnonneg : 0 ≤ dghvMulNoise m₁ m₂ r₁ r₂ := by
    rw [dghvMulNoise_eq_mul]
    exact mul_nonneg h1 h2
  have hnonnegR : (0 : ℝ) ≤ (dghvMulNoise m₁ m₂ r₁ r₂ : ℝ) := by exact_mod_cast hnonneg
  refine dghvDecrypt_mul_real hp q₁ q₂ r₁ r₂ m₁ m₂ ?_
  rw [abs_of_nonneg hnonnegR]
  exact hnoise

/-- Iterated multiplicative homomorphism: a finite product of ciphertexts has multiplicative
noise `∏ i ∈ s, (m i + 2 * r i)` (demonstrating the exponential noise growth noted on
`paper.md:252`) and decrypts to `(∏ i ∈ s, m i) % 2` while `2 * |∏ i ∈ s, (m i + 2 * r i)| < p`. -/
theorem dghvDecrypt_prod {ι : Type*} {p : ℕ} (hp : Odd p) (s : Finset ι)
    (q r m : ι → ℤ)
    (hnoise : 2 * |∏ i ∈ s, (m i + 2 * r i)| < (p : ℤ)) :
    dghvDecrypt p (∏ i ∈ s, dghvEncrypt p (q i) (r i) (m i)) = (∏ i ∈ s, m i) % 2 := by
  have hcast : ((∏ i ∈ s, dghvEncrypt p (q i) (r i) (m i) : ℤ) : ZMod p) =
      ((∏ i ∈ s, (m i + 2 * r i) : ℤ) : ZMod p) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    unfold dghvEncrypt
    push_cast
    simp
  rw [dghvDecrypt_of_intCast_eq hp hcast hnoise]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hmod2 : ((∏ i ∈ s, (m i + 2 * r i) : ℤ) : ZMod 2) = ((∏ i ∈ s, m i : ℤ) : ZMod 2) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [h2]
  have hEq := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hmod2
  rcases hEq with ⟨t, ht⟩
  have hsub : ∏ i ∈ s, (m i + 2 * r i) = (∏ i ∈ s, m i) - 2 * t := by
    norm_num at ht
    linarith
  rw [hsub]
  omega

/-- Exponential vs. linear noise comparison (`paper.md:240, 252`): multiplying `k` ciphertexts
with identical noise `n = m + 2 * r` yields noise `n ^ k`, whereas adding `k` copies yields
noise `k * n`. -/
theorem dghvEncrypt_pow_and_nsmul_mod_key (p : ℕ) (q r m : ℤ) (k : ℕ) :
    (((dghvEncrypt p q r m) ^ k : ℤ) : ZMod p) = (((m + 2 * r) ^ k : ℤ) : ZMod p) ∧
    (((k : ℤ) * dghvEncrypt p q r m : ℤ) : ZMod p) = (((k : ℤ) * (m + 2 * r) : ℤ) : ZMod p) := by
  have h1 : ((dghvEncrypt p q r m : ℤ) : ZMod p) = ((m + 2 * r : ℤ) : ZMod p) := by
    unfold dghvEncrypt
    push_cast
    simp
  constructor
  · rw [Int.cast_pow, Int.cast_pow, h1]
  · rw [Int.cast_mul, Int.cast_mul, h1]

/-- General multivariate integer polynomial evaluation in the DGHV SWHE scheme: evaluating any
polynomial `P : MvPolynomial σ ℤ` on ciphertexts `c i = dghvEncrypt p (q i) (r i) (m i)`
decrypts to `P(m) % 2` whenever the evaluated noise `P(m + 2 * r)` satisfies
`2 * |P(m + 2 * r)| < p`. -/
theorem dghvDecrypt_mvPolynomial {σ : Type*} {p : ℕ} (hp : Odd p)
    (P : MvPolynomial σ ℤ) (q r m : σ → ℤ)
    (hnoise : 2 * |MvPolynomial.eval (fun i ↦ m i + 2 * r i) P| < (p : ℤ)) :
    dghvDecrypt p (MvPolynomial.eval (fun i ↦ dghvEncrypt p (q i) (r i) (m i)) P) =
      (MvPolynomial.eval m P) % 2 := by
  have hcast : ((MvPolynomial.eval (fun i ↦ dghvEncrypt p (q i) (r i) (m i)) P : ℤ) : ZMod p) =
      ((MvPolynomial.eval (fun i ↦ m i + 2 * r i) P : ℤ) : ZMod p) := by
    have hmap := MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod p))
      (fun i ↦ dghvEncrypt p (q i) (r i) (m i))
    have hmap' := MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod p))
      (fun i ↦ m i + 2 * r i)
    change Int.castRingHom (ZMod p) (MvPolynomial.eval₂ (RingHom.id ℤ) _ P) =
      Int.castRingHom (ZMod p) (MvPolynomial.eval₂ (RingHom.id ℤ) _ P)
    rw [hmap, hmap']
    congr 1
    funext i
    change ((dghvEncrypt p (q i) (r i) (m i) : ℤ) : ZMod p) = ((m i + 2 * r i : ℤ) : ZMod p)
    unfold dghvEncrypt
    push_cast
    simp
  rw [dghvDecrypt_of_intCast_eq hp hcast hnoise]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hmod2 : ((MvPolynomial.eval (fun i ↦ m i + 2 * r i) P : ℤ) : ZMod 2) =
      ((MvPolynomial.eval m P : ℤ) : ZMod 2) := by
    have hmap := MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod 2))
      (fun i ↦ m i + 2 * r i)
    have hmap' := MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod 2)) m
    change Int.castRingHom (ZMod 2) (MvPolynomial.eval₂ (RingHom.id ℤ) _ P) =
      Int.castRingHom (ZMod 2) (MvPolynomial.eval₂ (RingHom.id ℤ) _ P)
    rw [hmap, hmap']
    congr 1
    funext i
    change ((m i + 2 * r i : ℤ) : ZMod 2) = ((m i : ℤ) : ZMod 2)
    push_cast
    simp [h2]
  have hEq := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hmod2
  rcases hEq with ⟨t, ht⟩
  have hsub : MvPolynomial.eval (fun i ↦ m i + 2 * r i) P = MvPolynomial.eval m P - 2 * t := by
    norm_num at ht
    linarith
  rw [hsub]
  omega

/-- Concrete non-degenerate joint witness for DGHV SWHE (`p = 101`, `m₁ = 1`, `m₂ = 1`,
`r₁ = 2`, `r₂ = -1`, `q₁ = 7`, `q₂ = 13`): fresh encryption, additive homomorphism, and
multiplicative homomorphism all hold simultaneously with nontrivial nonzero noise and quotients. -/
theorem dghv_nonvacuity_witness :
    ∃ (p : ℕ) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ),
      Odd p ∧ p = 101 ∧ (m₁ = 0 ∨ m₁ = 1) ∧ (m₂ = 0 ∨ m₂ = 1) ∧ r₁ ≠ 0 ∧ r₂ ≠ 0 ∧
      dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁) = m₁ ∧
      dghvDecrypt p (dghvEncrypt p q₂ r₂ m₂) = m₂ ∧
      dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ + dghvEncrypt p q₂ r₂ m₂) = (m₁ + m₂) % 2 ∧
      dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ * dghvEncrypt p q₂ r₂ m₂) = m₁ * m₂ := by
  refine ⟨101, 7, 13, 2, -1, 1, 1, ⟨50, rfl⟩, rfl, Or.inr rfl, Or.inr rfl, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · exact dghvDecrypt_encrypt ⟨50, rfl⟩ 7 2 1 (Or.inr rfl) (by norm_num)
  · exact dghvDecrypt_encrypt ⟨50, rfl⟩ 13 (-1) 1 (Or.inr rfl) (by norm_num)
  · exact dghvDecrypt_add ⟨50, rfl⟩ 7 13 2 (-1) 1 1 (by norm_num)
  · exact dghvDecrypt_mul_bit ⟨50, rfl⟩ 7 13 2 (-1) 1 1 (Or.inr rfl) (Or.inr rfl) (by
      unfold dghvMulNoise; norm_num)

/-! ### Formalization-Note Counterexample Witnesses (§3.2) -/

/-- Witness for the typographical factor `(q₁ + q₂) * q` on `paper.md:237`: for `p = 11`,
`q₁ = 2`, `q₂ = 3`, `q = 5`, the printed RHS `(m₁ + m₂) + 2(r₁ + r₂) + (q₁ + q₂) q` differs
from `E(m₁) + E(m₂)`. -/
theorem dghv_add_typo_counterexample :
    ∃ (p : ℕ) (q q₁ q₂ r₁ r₂ m₁ m₂ : ℤ),
      Odd p ∧ (m₁ = 0 ∨ m₁ = 1) ∧ (m₂ = 0 ∨ m₂ = 1) ∧
      dghvEncrypt p q₁ r₁ m₁ + dghvEncrypt p q₂ r₂ m₂ ≠
        (m₁ + m₂) + 2 * (r₁ + r₂) + (q₁ + q₂) * q := by
  refine ⟨11, 5, 2, 3, 1, 0, 1, 0, ⟨5, rfl⟩, Or.inr rfl, Or.inl rfl, ?_⟩
  unfold dghvEncrypt
  norm_num

/-- Witness that the one-sided bound `N < p / 2` written on `paper.md:252` (without absolute
value) is insufficient when `r_i` can be negative: for `p = 7`, `m₁ = m₂ = 1`, `r₁ = 1`,
`r₂ = -2`, `N = -9 < 7 / 2` yet `dghvDecrypt 7 (E(1) * E(1)) = 0 ≠ 1`. -/
theorem dghv_mul_one_sided_bound_counterexample :
    ∃ (p : ℕ) (q₁ q₂ r₁ r₂ m₁ m₂ : ℤ),
      Odd p ∧ (m₁ = 0 ∨ m₁ = 1) ∧ (m₂ = 0 ∨ m₂ = 1) ∧
      (dghvMulNoise m₁ m₂ r₁ r₂ : ℝ) < (p : ℝ) / 2 ∧
      dghvDecrypt p (dghvEncrypt p q₁ r₁ m₁ * dghvEncrypt p q₂ r₂ m₂) ≠ m₁ * m₂ := by
  refine ⟨7, 0, 0, 1, -2, 1, 1, ⟨3, rfl⟩, Or.inr rfl, Or.inr rfl, ?_, ?_⟩
  · unfold dghvMulNoise
    norm_num
  · unfold dghvDecrypt dghvEncrypt
    decide

/-- Witness that the `|m + 2 * r| < p / 2` criterion (`paper.md:240`) requires centered
reduction `ZMod.valMinAbs` rather than nonnegative Euclidean `Int.emod`: for `p = 7`, `m = 0`,
`r = -1`, `q = 0`, we have `|0 + 2 * (-1)| = 2 < 7 / 2`, yet `((-2) % 7) % 2 = 1 ≠ 0`. -/
theorem dghv_euclidean_mod_neg_noise_counterexample :
    ∃ (p : ℕ) (q r m : ℤ),
      Odd p ∧ (m = 0 ∨ m = 1) ∧ |(m + 2 * r : ℝ)| < (p : ℝ) / 2 ∧
      (dghvEncrypt p q r m % (p : ℤ)) % 2 ≠ m := by
  refine ⟨7, 0, -1, 0, ⟨3, rfl⟩, Or.inl rfl, by norm_num, ?_⟩
  unfold dghvEncrypt
  norm_num

end Papers.arxiv_2305_05904
