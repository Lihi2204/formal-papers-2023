module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Jason Shi, Thotsaporn Aek
   Thanatipanonda, Andrew Tu, "Two Games on Arithmetic Functions: SALIQUANT and NONTOTIENT",
   arXiv:2309.01231v1, https://arxiv.org/abs/2309.01231. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01231.Defs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.NormNum.Prime

/-!
# NONTOTIENT Analysis and Interval Structure of the Class Function

This module formalizes the NONTOTIENT theory of `Games_Crew.tex`
(Section 4) under standard Lean axioms, building on `nontotientStep`, `nontotientClass`, and
`nontotientSG` from `Papers.arxiv_2309_01231.Defs`:

1. **Parity preservation**:
   - For every `n > 2`, `n.totient` is even and `nontotientStep n` has the same parity as `n`
     (`even_totient_and_nontotientStep_parity`, `nontotientStep_even_iff`,
     `nontotientStep_mod_two`).
2. **Prime powers and two-prime products**:
   - Exact evaluations `nontotientStep_prime_pow`, `nontotientClass_prime_pow`,
     `nontotientSG_prime_pow_eq_zero_iff`, and `nontotientStep_prime_pow_mul`.
   - Repaired parity classification for primes `p, q` with `q = p ^ b - p + 1` and `1 ≤ k`
     (`nontotientClass_prime_pow_mul_of_eq`, `nontotientSG_prime_pow_mul_of_even_repaired`,
     `nontotientSG_prime_pow_mul_of_odd_repaired`), concrete prime-pair instances, odd Mersenne
     prime pairs (`nontotientSG_two_pow_mul_mersenne_pow`), and the `2 ^ k * 5` corollary
     (`nontotientSG_two_pow_mul_five`).
3. **Doubling identity, lower bound, and odd-prime neighbor rule**:
   - `nontotientStep_four_mul`, `nontotientClass_four_mul`, and `nontotientSG_four_mul`.
   - `totient_two_mul_le`, `le_nontotientClass_of_two_pow_lt`, and the sharpness verification
     below `30` (`nontotientClass_eq_of_even_lt_30`, `nontotientClass_30_strict`).
   - `nontotientClass_two_mul_prime` for odd primes `p`, and failure at `p = 15`
     (`nontotientClass_two_mul_15_ne`).
4. **Interval structure of `nontotientInterval`**:
   - For every `i ≥ 1`, `nontotientInterval i` (values `nontotientClass n` for even
     `2 ^ (i - 1) ≤ n ≤ 2 ^ i`) is a finite closed interval of `ℕ` with exact lower endpoint
     `if i = 1 then 1 else i - 1` (`nontotientClass_two_pow`, `nontotientInterval_eq_Icc`,
     `nontotientInterval_ordConnected`).

## Main declarations

- `even_totient_and_nontotientStep_parity`, `nontotientStep_even_iff`, `nontotientStep_mod_two`
- `nontotientStep_prime_pow`, `nontotientClass_prime_pow`, `nontotientSG_prime_pow_eq_zero_iff`,
  `nontotientStep_prime_pow_mul`
- `nontotientClass_prime_pow_mul_of_eq`, `nontotientSG_prime_pow_mul_of_even_repaired`,
  `nontotientSG_prime_pow_mul_of_odd_repaired`, `nontotientSG_two_pow_mul_mersenne_pow`,
  `nontotientSG_two_pow_mul_five`
- `nontotientStep_four_mul`, `nontotientClass_four_mul`, `nontotientSG_four_mul`,
  `le_nontotientClass_of_two_pow_lt`, `nontotientClass_two_mul_prime`
- `nontotientInterval`, `nontotientInterval_eq_Icc`, `nontotientInterval_ordConnected`

## Source correspondence

- `Games_Crew.tex` (Section 4, NONTOTIENT):
  - Parity of `φ(n)` and `g(n)` for `n > 2`: `even_totient_and_nontotientStep_parity`,
    `nontotientStep_even_iff`, `nontotientStep_mod_two`.
  - Formulas for `g(p ^ k)`, `C(p ^ k)`, `SG(p ^ k)`, `g(p ^ k * q)`, and `g(p ^ k * q ^ l)`:
    `nontotientStep_prime_pow`, `nontotientClass_prime_pow`,
    `nontotientSG_prime_pow_eq_zero_iff`, `nontotientStep_prime_pow_mul_prime`,
    `nontotientStep_prime_pow_mul`.
  - Parity of `SG(p ^ k * q ^ l)` when `q = p ^ b - p + 1`, concrete prime pairs, and Mersenne
    prime pairs: `nontotientClass_prime_pow_mul_of_eq`,
    `nontotientSG_prime_pow_mul_of_even_repaired`,
    `nontotientSG_prime_pow_mul_of_odd_repaired`, `nontotientSG_two_pow_mul_mersenne_pow`.
  - Formula for `SG(2 ^ k * 5)`: `nontotientSG_two_pow_mul_five`.
  - Doubling formulas `C(4n) = C(2n) + 1` and `SG(4n) = 1 - SG(2n)`: `nontotientStep_four_mul`,
    `nontotientClass_four_mul`, `nontotientSG_four_mul`.
  - Dyadic lower bound `C(n) ≥ i` and sharpness at `30`: `le_nontotientClass_of_two_pow_lt`,
    `nontotientClass_eq_of_even_lt_30`, `nontotientClass_30_strict`.
  - Odd-prime identity `C(2p) = C(2(p + 1))` and failure at `15`: `nontotientClass_two_mul_prime`,
    `nontotientClass_two_mul_15_ne`.
  - Interval theorem for `S_i` (Theorem 4.8): `nontotientInterval`, `nontotientInterval_eq_Icc`,
    `nontotientInterval_ordConnected`.
  - See `README.md` for formalization notes on Theorem 4.2, the composite pair `(11, 14631)`,
    and the lower endpoint of `S_i` in Theorem 4.8.
-/

@[expose] public section

namespace Papers.arxiv_2309_01231

/-! ### 1. Parity Preservation -/

section Parity

/-- For `n > 2`, Euler's totient `n.totient` is even and `nontotientStep n` has the same parity
as `n`. -/
theorem even_totient_and_nontotientStep_parity {n : ℕ} (hn : 2 < n) :
    Even n.totient ∧ (Even (nontotientStep n) ↔ Even n) := by
  have he : Even n.totient := Nat.totient_even hn
  refine ⟨he, ?_⟩
  have hle : n.totient ≤ n := Nat.totient_le n
  rw [nontotientStep_def]
  have hadd : n - n.totient + n.totient = n := Nat.sub_add_cancel hle
  calc
    Even (n - n.totient)
      ↔ (Even (n - n.totient) ↔ Even n.totient) := by simp [he]
    _ ↔ Even (n - n.totient + n.totient) := Nat.even_add.symm
    _ ↔ Even n := by rw [hadd]

/-- For `n > 2`, `nontotientStep n` is even if and only if `n` is even. -/
theorem nontotientStep_even_iff {n : ℕ} (hn : 2 < n) :
    Even (nontotientStep n) ↔ Even n :=
  (even_totient_and_nontotientStep_parity hn).2

/-- For `n > 2`, `nontotientStep n` and `n` are congruent modulo `2`. -/
theorem nontotientStep_mod_two {n : ℕ} (hn : 2 < n) :
    nontotientStep n % 2 = n % 2 := by
  have hiff := nontotientStep_even_iff hn
  simp only [Nat.even_iff] at hiff
  omega

end Parity

/-! ### 2. Prime Powers and Two-Prime Products -/

section PrimePowers

/-- For a prime `p` and `k ≥ 1`, `nontotientStep (p ^ k) = p ^ (k - 1)`. -/
theorem nontotientStep_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    nontotientStep (p ^ k) = p ^ (k - 1) := by
  rw [nontotientStep_def, Nat.totient_prime_pow hp hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hsub : p - (p - 1) = 1 := by
    have := hp.pos
    omega
  rw [pow_succ, ← Nat.mul_sub_left_distrib, hsub, mul_one]

/-- For a prime `p` and any `k : ℕ`, `nontotientClass (p ^ k) = k`. -/
theorem nontotientClass_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nontotientClass (p ^ k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgt : 1 < p ^ (k + 1) := by
      calc
        1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_add_left 1 k)
    rw [nontotientClass_eq_succ hgt, nontotientStep_prime_pow hp (Nat.succ_pos k),
      Nat.succ_sub_one, ih]

/-- For a prime `p` and `k : ℕ`, `nontotientSG (p ^ k) = 0` if and only if `k` is even. -/
theorem nontotientSG_prime_pow_eq_zero_iff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nontotientSG (p ^ k) = 0 ↔ Even k := by
  rw [nontotientSG_eq_zero_iff, nontotientClass_prime_pow hp k]

/-- For distinct primes `p ≠ q` and `k, l ≥ 1`,
`nontotientStep (p ^ k * q ^ l) = p ^ (k - 1) * q ^ (l - 1) * (p + q - 1)`. -/
theorem nontotientStep_prime_pow_mul {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    nontotientStep (p ^ k * q ^ l) = p ^ (k - 1) * q ^ (l - 1) * (p + q - 1) := by
  have hcop : Nat.Coprime (p ^ k) (q ^ l) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow k l
  rw [nontotientStep_def, Nat.totient_mul hcop, Nat.totient_prime_pow hp hk,
    Nat.totient_prime_pow hq hl]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hl
  simp only [Nat.add_sub_cancel]
  have hpow : p ^ (a + 1) * q ^ (b + 1) = p ^ a * q ^ b * (p * q) := by
    rw [pow_succ, pow_succ]
    ring
  have htot : p ^ a * (p - 1) * (q ^ b * (q - 1)) = p ^ a * q ^ b * ((p - 1) * (q - 1)) := by
    ring
  have hp1 : 1 ≤ p := hp.pos
  have hq1 : 1 ≤ q := hq.pos
  have hpq_le : (p - 1) * (q - 1) ≤ p * q := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)
  have hsub : p * q - (p - 1) * (q - 1) = p + q - 1 := by
    zify [hp1, hq1, hpq_le, show 1 ≤ p + q from by omega]
    ring
  rw [hpow, htot, ← Nat.mul_sub_left_distrib, hsub]

/-- Specialization of `nontotientStep_prime_pow_mul` at `l = 1`:
`nontotientStep (p ^ k * q) = p ^ (k - 1) * (q + p - 1)`. -/
theorem nontotientStep_prime_pow_mul_prime {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 1 ≤ k) :
    nontotientStep (p ^ k * q) = p ^ (k - 1) * (q + p - 1) := by
  simpa [Nat.add_comm] using nontotientStep_prime_pow_mul hp hq hpq hk le_rfl

end PrimePowers

/-! ### 3. Two-Prime Parity Theorem and Concrete Pairs -/

section TwoPrimeParity

private lemma two_le_and_ne_of_prime_eq_pow_sub {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hb : q = p ^ b - p + 1) : 2 ≤ b ∧ p ≠ q := by
  have hb2 : 2 ≤ b := by
    by_contra! hlt
    rcases b with _ | _ | b
    · have hp2 : 2 ≤ p := hp.two_le
      have h1 : p ^ 0 - p + 1 = 1 := by
        simp only [pow_zero]
        omega
      rw [h1] at hb
      exact hq.ne_one hb
    · simp only [pow_one, Nat.sub_self, zero_add] at hb
      exact hq.ne_one hb
    · omega
  have hple : p ≤ p ^ b := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos (by omega)
  have hpq : p ≠ q := by
    intro heq
    subst heq
    have h2p : 2 * p = p ^ b + 1 := by omega
    have hdvd : p ∣ p ^ b := dvd_pow_self p (by omega)
    have h1 : p ∣ 1 := by
      have hdvd2 : p ∣ 2 * p := dvd_mul_left p 2
      rw [h2p] at hdvd2
      exact (Nat.dvd_add_right hdvd).mp hdvd2
    exact hp.ne_one (Nat.dvd_one.mp h1)
  exact ⟨hb2, hpq⟩

/-- If `p` and `q` are primes satisfying `q = p ^ b - p + 1` and `k ≥ 1`, then
`nontotientClass (p ^ k * q ^ l) = k + l * b`. -/
theorem nontotientClass_prime_pow_mul_of_eq {p q b k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hb : q = p ^ b - p + 1) (hk : 1 ≤ k) :
    nontotientClass (p ^ k * q ^ l) = k + l * b := by
  obtain ⟨hb2, hpq⟩ := two_le_and_ne_of_prime_eq_pow_sub hp hq hb
  have hple : p ≤ p ^ b := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos (by omega)
  have hadd : p + q - 1 = p ^ b := by omega
  induction l generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, zero_mul, add_zero]
    exact nontotientClass_prime_pow hp k
  | succ l ih =>
    have hgt : 1 < p ^ k * q ^ (l + 1) := by
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have h2 : 1 < q ^ (l + 1) := by
        calc
          1 < q := hq.one_lt
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (l + 1) := Nat.pow_le_pow_right hq.pos (Nat.le_add_left 1 l)
      calc
        1 < q ^ (l + 1) := h2
        _ = 1 * q ^ (l + 1) := (one_mul _).symm
        _ ≤ p ^ k * q ^ (l + 1) := Nat.mul_le_mul_right _ h1
    have hstep : nontotientStep (p ^ k * q ^ (l + 1)) = p ^ (k + b - 1) * q ^ l := by
      rw [nontotientStep_prime_pow_mul hp hq hpq hk (Nat.succ_pos l), Nat.succ_sub_one, hadd]
      have hpow : p ^ (k - 1) * p ^ b = p ^ (k + b - 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        p ^ (k - 1) * q ^ l * p ^ b = p ^ (k - 1) * p ^ b * q ^ l := by ring
        _ = p ^ (k + b - 1) * q ^ l := by rw [hpow]
    rw [nontotientClass_eq_succ hgt, hstep, ih (by omega), Nat.succ_mul]
    omega

/-- Repaired even-exponent case of the two-prime parity theorem: if `p, q` are primes with
`q = p ^ b - p + 1`, `b` is even, and `k ≥ 1`, then `nontotientSG (p ^ k * q ^ l) = 0` if and
only if `k` is even. -/
theorem nontotientSG_prime_pow_mul_of_even_repaired {p q b k l : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hb : q = p ^ b - p + 1) (he : Even b) (hk : 1 ≤ k) :
    nontotientSG (p ^ k * q ^ l) = 0 ↔ Even k := by
  rw [nontotientSG_eq_zero_iff, nontotientClass_prime_pow_mul_of_eq hp hq hb hk, Nat.even_add]
  simp [he.mul_left l]

/-- Repaired odd-exponent case of the two-prime parity theorem: if `p, q` are primes with
`q = p ^ b - p + 1`, `b` is odd, and `k ≥ 1`, then `nontotientSG (p ^ k * q ^ l) = 0` if and
only if `k + l` is even. -/
theorem nontotientSG_prime_pow_mul_of_odd_repaired {p q b k l : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hb : q = p ^ b - p + 1) (ho : Odd b) (hk : 1 ≤ k) :
    nontotientSG (p ^ k * q ^ l) = 0 ↔ Even (k + l) := by
  rw [nontotientSG_eq_zero_iff, nontotientClass_prime_pow_mul_of_eq hp hq hb hk,
    Nat.even_add, Nat.even_add, Nat.even_mul]
  simp [Nat.not_even_iff_odd.mpr ho]

/-- Concrete prime pair `(2, 3)` (`b = 2` even): `nontotientSG (2 ^ k * 3 ^ l) = 0 ↔ Even k`
for `k ≥ 1`. -/
theorem nontotientSG_two_pow_mul_three_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (2 ^ k * 3 ^ l) = 0 ↔ Even k :=
  nontotientSG_prime_pow_mul_of_even_repaired (b := 2) Nat.prime_two (by norm_num) (by decide)
    (by decide) hk

/-- Concrete prime pair `(3, 7)` (`b = 2` even): `nontotientSG (3 ^ k * 7 ^ l) = 0 ↔ Even k`
for `k ≥ 1`. -/
theorem nontotientSG_three_pow_mul_seven_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (3 ^ k * 7 ^ l) = 0 ↔ Even k :=
  nontotientSG_prime_pow_mul_of_even_repaired (b := 2) (by norm_num) (by norm_num) (by decide)
    (by decide) hk

/-- Concrete prime pair `(7, 43)` (`b = 2` even): `nontotientSG (7 ^ k * 43 ^ l) = 0 ↔ Even k`
for `k ≥ 1`. -/
theorem nontotientSG_seven_pow_mul_43_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (7 ^ k * 43 ^ l) = 0 ↔ Even k :=
  nontotientSG_prime_pow_mul_of_even_repaired (b := 2) (by norm_num) (by norm_num) (by decide)
    (by decide) hk

/-- Concrete prime pair `(13, 157)` (`b = 2` even):
`nontotientSG (13 ^ k * 157 ^ l) = 0 ↔ Even k` for `k ≥ 1`. -/
theorem nontotientSG_13_pow_mul_157_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (13 ^ k * 157 ^ l) = 0 ↔ Even k :=
  nontotientSG_prime_pow_mul_of_even_repaired (b := 2) (by norm_num) (by norm_num) (by decide)
    (by decide) hk

/-- Concrete prime pair `(3, 79)` (`b = 4` even): `nontotientSG (3 ^ k * 79 ^ l) = 0 ↔ Even k`
for `k ≥ 1`. -/
theorem nontotientSG_three_pow_mul_79_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (3 ^ k * 79 ^ l) = 0 ↔ Even k :=
  nontotientSG_prime_pow_mul_of_even_repaired (b := 4) (by norm_num) (by norm_num) (by decide)
    (by decide) hk

/-- Concrete prime pair `(3, 727)` (`b = 6` even):
`nontotientSG (3 ^ k * 727 ^ l) = 0 ↔ Even k` for `k ≥ 1`. -/
theorem nontotientSG_three_pow_mul_727_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (3 ^ k * 727 ^ l) = 0 ↔ Even k :=
  nontotientSG_prime_pow_mul_of_even_repaired (b := 6) (by norm_num) (by norm_num) (by decide)
    (by decide) hk

/-- Concrete prime pair `(2, 7)` (`b = 3` odd):
`nontotientSG (2 ^ k * 7 ^ l) = 0 ↔ Even (k + l)` for `k ≥ 1`. -/
theorem nontotientSG_two_pow_mul_seven_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (2 ^ k * 7 ^ l) = 0 ↔ Even (k + l) :=
  nontotientSG_prime_pow_mul_of_odd_repaired (b := 3) Nat.prime_two (by norm_num) (by decide)
    (by decide) hk

/-- Concrete prime pair `(7, 337)` (`b = 3` odd):
`nontotientSG (7 ^ k * 337 ^ l) = 0 ↔ Even (k + l)` for `k ≥ 1`. -/
theorem nontotientSG_seven_pow_mul_337_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (7 ^ k * 337 ^ l) = 0 ↔ Even (k + l) :=
  nontotientSG_prime_pow_mul_of_odd_repaired (b := 3) (by norm_num) (by norm_num) (by decide)
    (by decide) hk

/-- Concrete prime pair `(19, 2476081)` (`b = 5` odd):
`nontotientSG (19 ^ k * 2476081 ^ l) = 0 ↔ Even (k + l)` for `k ≥ 1`. -/
theorem nontotientSG_19_pow_mul_2476081_pow {k l : ℕ} (hk : 1 ≤ k) :
    nontotientSG (19 ^ k * 2476081 ^ l) = 0 ↔ Even (k + l) :=
  nontotientSG_prime_pow_mul_of_odd_repaired (b := 5) (by norm_num) (by norm_num) (by decide)
    (by decide) hk

/-- For every odd Mersenne prime `2 ^ p - 1` (`p ≠ 2`) and `k ≥ 1`,
`nontotientSG (2 ^ k * (2 ^ p - 1) ^ l) = 0 ↔ Even (k + l)`. -/
theorem nontotientSG_two_pow_mul_mersenne_pow {p k l : ℕ} (hp : (2 ^ p - 1).Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) :
    nontotientSG (2 ^ k * (2 ^ p - 1) ^ l) = 0 ↔ Even (k + l) := by
  have ho : Odd p := by
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    obtain ⟨m, rfl⟩ := hne
    rcases m with _ | _ | m
    · simp only [add_zero, pow_zero, Nat.sub_self] at hp
      exact Nat.not_prime_zero hp
    · exact hp2 rfl
    · have hle1 : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
      have hle2 : 1 ≤ 2 ^ (m + 2 + (m + 2)) := Nat.one_le_two_pow
      have hfac :
          2 ^ (m + 2 + (m + 2)) - 1 = (2 ^ (m + 2) - 1) * (2 ^ (m + 2) + 1) := by
        zify [hle1, hle2]
        rw [pow_add]
        ring
      have h4 : 4 ≤ 2 ^ (m + 2) := by
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 1 < 2 ^ (m + 2) - 1 := by omega
      have h2 : 1 < 2 ^ (m + 2) + 1 := by omega
      have hnp := Nat.not_prime_mul h1.ne' h2.ne'
      rw [← hfac] at hnp
      exact hnp hp
  have hp_pos : 1 ≤ p := ho.pos
  have h2le : 2 ≤ 2 ^ p := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp_pos
  have hb : 2 ^ p - 1 = 2 ^ p - 2 + 1 := by omega
  exact nontotientSG_prime_pow_mul_of_odd_repaired Nat.prime_two hp hb ho hk

/-- For `k ≥ 1`, `nontotientStep (2 ^ k * 5) = 2 ^ k * 3`. -/
theorem nontotientStep_two_pow_mul_five {k : ℕ} (hk : 1 ≤ k) :
    nontotientStep (2 ^ k * 5) = 2 ^ k * 3 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have h := nontotientStep_prime_pow_mul Nat.prime_two hp5 (by decide) hk le_rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, pow_one, mul_one] at h
  rw [h, pow_succ]
  ring

/-- For `k ≥ 1`, `nontotientClass (2 ^ k * 5) = k + 3`. -/
theorem nontotientClass_two_pow_mul_five {k : ℕ} (hk : 1 ≤ k) :
    nontotientClass (2 ^ k * 5) = k + 3 := by
  have hgt : 1 < 2 ^ k * 5 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  rw [nontotientClass_eq_succ hgt, nontotientStep_two_pow_mul_five hk]
  have hc := nontotientClass_prime_pow_mul_of_eq (k := k) (l := 1)
    Nat.prime_two (by norm_num : Nat.Prime 3) (by decide : (3 : ℕ) = 2 ^ 2 - 2 + 1) hk
  simp only [pow_one, one_mul] at hc
  rw [hc]

/-- For every `k : ℕ`, `nontotientSG (2 ^ k * 5) = 0` if and only if `k` is odd. -/
theorem nontotientSG_two_pow_mul_five (k : ℕ) :
    nontotientSG (2 ^ k * 5) = 0 ↔ Odd k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h5 : (2 ^ 0 * 5 : ℕ) = 5 ^ 1 := by decide
    rw [h5, nontotientSG_prime_pow_eq_zero_iff (by norm_num : Nat.Prime 5) 1]
    decide
  · rw [nontotientSG_eq_zero_iff, nontotientClass_two_pow_mul_five hk,
      show k + 3 = k + 2 + 1 by omega, Nat.even_add_one, Nat.even_add]
    simp [Nat.not_even_iff_odd]

end TwoPrimeParity

/-! ### 4. Doubling Identities, Dyadic Lower Bound, and Odd-Prime Neighbor Rule -/

section ClassProperties

/-- For every `n : ℕ`, `nontotientStep (4 * n) = 2 * nontotientStep (2 * n)`. -/
theorem nontotientStep_four_mul (n : ℕ) :
    nontotientStep (4 * n) = 2 * nontotientStep (2 * n) := by
  rw [nontotientStep_def, nontotientStep_def, show 4 * n = 2 * (2 * n) by ring,
    Nat.totient_two_mul_of_even (even_two_mul n), ← Nat.mul_sub_left_distrib]

/-- For every `n ≥ 1`, `nontotientClass (4 * n) = nontotientClass (2 * n) + 1`. -/
theorem nontotientClass_four_mul {n : ℕ} (hn : 1 ≤ n) :
    nontotientClass (4 * n) = nontotientClass (2 * n) + 1 := by
  refine Nat.strongRecOn n (fun n ih hn ↦ ?_) hn
  rcases eq_or_lt_of_le hn with rfl | hn1
  · rw [mul_one, mul_one, nontotientClass_4, nontotientClass_two]
  · have h2n : 2 < 2 * n := by omega
    have h4n : 1 < 4 * n := by omega
    have he : Even (nontotientStep (2 * n)) :=
      (nontotientStep_even_iff h2n).mpr (even_two_mul n)
    obtain ⟨m, hm⟩ := he
    have hm_eq : nontotientStep (2 * n) = 2 * m := by omega
    have hpos : 1 ≤ nontotientStep (2 * n) := one_le_nontotientStep (by omega)
    have hlt : nontotientStep (2 * n) < 2 * n := nontotientStep_lt (by omega)
    have hm1 : 1 ≤ m := by omega
    have hmn : m < n := by omega
    have ihm := ih m hmn hm1
    rw [nontotientClass_eq_succ h4n, nontotientStep_four_mul, hm_eq,
      show 2 * (2 * m) = 4 * m by ring, ihm, ← hm_eq, ← nontotientClass_eq_succ (by omega)]

/-- For every `n ≥ 1`, `nontotientSG (4 * n) = 1 - nontotientSG (2 * n)`. -/
theorem nontotientSG_four_mul {n : ℕ} (hn : 1 ≤ n) :
    nontotientSG (4 * n) = 1 - nontotientSG (2 * n) := by
  rw [nontotientSG_def, nontotientSG_def, nontotientClass_four_mul hn]
  omega

/-- For every `k : ℕ`, `(2 * k).totient ≤ k`. -/
theorem totient_two_mul_le (k : ℕ) : (2 * k).totient ≤ k := by
  refine Nat.strongRecOn k fun k ih ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
    · have hk_eq : m + m = 2 * m := by ring
      rw [hk_eq, Nat.totient_two_mul_of_even (even_two_mul m)]
      exact Nat.mul_le_mul_left 2 (ih m (by omega))
    · rw [Nat.totient_two_mul_of_odd hodd]
      exact Nat.totient_le k

/-- For every `k : ℕ`, `k ≤ nontotientStep (2 * k)`. -/
theorem le_nontotientStep_two_mul (k : ℕ) : k ≤ nontotientStep (2 * k) := by
  rw [nontotientStep_def]
  have hle := totient_two_mul_le k
  omega

/-- Dyadic lower bound: for every `i ≥ 1` and even `n > 2 ^ (i - 1)`,
we have `i ≤ nontotientClass n` (without needing the upper bound `n ≤ 2 ^ i`). -/
theorem le_nontotientClass_of_two_pow_lt {i n : ℕ} (hi : 1 ≤ i) (he : Even n)
    (hlo : 2 ^ (i - 1) < n) : i ≤ nontotientClass n := by
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
    · simp only [Nat.add_sub_cancel, pow_zero] at hlo
      have := nontotientClass_pos hlo
      omega
    · simp only [Nat.add_sub_cancel] at hlo
      obtain ⟨k, hk⟩ := he
      have hn_eq : n = 2 * k := by omega
      have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi0
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
      have hk_gt : 2 ^ (i - 1) < k := by
        rw [hn_eq, hpow] at hlo
        omega
      have hk_ge2 : 2 ≤ k := by
        have : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
        omega
      have hn2 : 2 < n := by omega
      have hs_even : Even (nontotientStep n) :=
        (nontotientStep_even_iff hn2).mpr (hn_eq ▸ even_two_mul k)
      have hs_gt : 2 ^ (i - 1) < nontotientStep n := by
        have hle : k ≤ nontotientStep (2 * k) := le_nontotientStep_two_mul k
        rw [← hn_eq] at hle
        omega
      have hih := ih hi0 hs_even hs_gt
      rw [nontotientClass_eq_succ (by omega)]
      omega

private lemma nontotientClass_24 : nontotientClass 24 = 5 := by
  rw [show (24 : ℕ) = 4 * 6 by decide, nontotientClass_four_mul (by decide),
    show (2 * 6 : ℕ) = 12 by decide, nontotientClass_12]

private lemma nontotientClass_28 : nontotientClass 28 = 5 := by
  rw [show (28 : ℕ) = 4 * 7 by decide, nontotientClass_four_mul (by decide),
    show (2 * 7 : ℕ) = 14 by decide, nontotientClass_14]

private lemma nontotientClass_26 : nontotientClass 26 = 5 := by
  rw [nontotientClass_eq_succ (by decide), nontotientStep_def,
    show (26 : ℕ) = 2 * 13 by decide,
    Nat.totient_two_mul_of_odd (by decide : Odd 13),
    Nat.totient_prime (by norm_num : Nat.Prime 13),
    show (2 * 13 - (13 - 1) : ℕ) = 14 by decide, nontotientClass_14]

/-- Equality holds in `le_nontotientClass_of_two_pow_lt` for all even `n < 30` with
`2 ^ (i - 1) < n ≤ 2 ^ i`. -/
theorem nontotientClass_eq_of_even_lt_30 {i n : ℕ} (hi : 1 ≤ i) (he : Even n)
    (hlo : 2 ^ (i - 1) < n) (hhi : n ≤ 2 ^ i) (hn30 : n < 30) :
    nontotientClass n = i := by
  obtain ⟨m, hm⟩ := he
  have hmeq : n = 2 * m := by omega
  subst hmeq
  rcases i with _ | _ | _ | _ | _ | _ | i
  · omega
  · norm_num at hlo hhi
    have : m = 1 := by omega
    subst this
    exact nontotientClass_two
  · norm_num at hlo hhi
    have : m = 2 := by omega
    subst this
    exact nontotientClass_4
  · norm_num at hlo hhi
    rcases show m = 3 ∨ m = 4 by omega with rfl | rfl
    · exact nontotientClass_6
    · exact nontotientClass_8
  · norm_num at hlo hhi
    rcases show m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega with rfl | rfl | rfl | rfl
    · exact nontotientClass_10
    · exact nontotientClass_12
    · exact nontotientClass_14
    · exact nontotientClass_16
  · norm_num at hlo hhi
    rcases show m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact nontotientClass_18
    · exact nontotientClass_20
    · exact nontotientClass_22
    · exact nontotientClass_24
    · exact nontotientClass_26
    · exact nontotientClass_28
  · have hpow : 32 ≤ 2 ^ (i + 5) := by
      calc
        32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ (i + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.succ_sub_one] at hlo
    omega

/-- Strict inequality holds in `le_nontotientClass_of_two_pow_lt` at `n = 30`, `i = 5`. -/
theorem nontotientClass_30_strict :
    2 ^ (5 - 1) < (30 : ℕ) ∧ (30 : ℕ) ≤ 2 ^ 5 ∧ 5 < nontotientClass 30 := by
  rw [nontotientClass_30]
  decide

/-- For an odd prime `p`, `nontotientStep (2 * p) = p + 1`. -/
theorem nontotientStep_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    nontotientStep (2 * p) = p + 1 := by
  have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  rw [nontotientStep_def, Nat.totient_two_mul_of_odd hodd, Nat.totient_prime hp]
  have hp1 : 1 ≤ p := hp.pos
  omega

/-- For an odd prime `p`, `nontotientClass (2 * p) = nontotientClass (2 * (p + 1))`. -/
theorem nontotientClass_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    nontotientClass (2 * p) = nontotientClass (2 * (p + 1)) := by
  have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  have heven : Even (p + 1) := hodd.add_one
  obtain ⟨n, hn⟩ := heven
  have hpn : p + 1 = 2 * n := by omega
  have hn1 : 1 ≤ n := by
    have := hp.two_le
    omega
  have hgt : 1 < 2 * p := by
    have := hp.two_le
    omega
  rw [nontotientClass_eq_succ hgt, nontotientStep_two_mul_prime hp hp2, hpn,
    show 2 * (2 * n) = 4 * n by ring, nontotientClass_four_mul hn1]

/-- At `p = 15` (composite), the odd-prime neighbor identity fails:
`nontotientClass (2 * 15) ≠ nontotientClass (2 * (15 + 1))`. -/
theorem nontotientClass_two_mul_15_ne :
    nontotientClass (2 * 15) ≠ nontotientClass (2 * (15 + 1)) := by
  rw [show (2 * 15 : ℕ) = 30 by decide, show (2 * (15 + 1) : ℕ) = 32 by decide,
    nontotientClass_30, nontotientClass_32]
  decide

end ClassProperties

/-! ### 5. Interval Structure of the Dyadic Class Sets -/

section IntervalTheorem

/-- The set of `nontotientClass n` values attained by even integers `n` in `[2 ^ (i - 1), 2 ^ i]`.
-/
def nontotientInterval (i : ℕ) : Set ℕ :=
  {k : ℕ | ∃ n : ℕ, Even n ∧ 2 ^ (i - 1) ≤ n ∧ n ≤ 2 ^ i ∧ nontotientClass n = k}

/-- Definitional unfolding of `nontotientInterval`. -/
lemma nontotientInterval_def (i : ℕ) :
    nontotientInterval i =
      {k : ℕ | ∃ n : ℕ, Even n ∧ 2 ^ (i - 1) ≤ n ∧ n ≤ 2 ^ i ∧ nontotientClass n = k} := rfl

/-- Membership characterization for `nontotientInterval`. -/
@[simp, grind =]
theorem mem_nontotientInterval {i k : ℕ} :
    k ∈ nontotientInterval i ↔
      ∃ n : ℕ, Even n ∧ 2 ^ (i - 1) ≤ n ∧ n ≤ 2 ^ i ∧ nontotientClass n = k := .rfl

/-- For every `k : ℕ`, `nontotientClass (2 ^ k) = k`. -/
theorem nontotientClass_two_pow (k : ℕ) : nontotientClass (2 ^ k) = k :=
  nontotientClass_prime_pow Nat.prime_two k

private lemma lowerBound_le_of_mem_nontotientInterval {i k : ℕ} (hi : 1 ≤ i)
    (hk : k ∈ nontotientInterval i) : (if i = 1 then 1 else i - 1) ≤ k := by
  obtain ⟨n, he, hlo, hhi, rfl⟩ := hk
  rcases eq_or_lt_of_le hi with rfl | hi1
  · simp only [↓reduceIte, Nat.sub_self, pow_zero, pow_one] at hlo hhi ⊢
    obtain ⟨m, hm⟩ := he
    have hn2 : n = 2 := by omega
    rw [hn2, nontotientClass_two]
  · simp only [show i ≠ 1 by omega, ↓reduceIte]
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · rw [nontotientClass_two_pow]
    · exact le_trans (Nat.sub_le i 1) (le_nontotientClass_of_two_pow_lt hi he hlt)

/-- For every `i ≥ 1`, `nontotientInterval i` equals the closed interval
`Set.Icc (if i = 1 then 1 else i - 1) M` for some `M ≥ if i = 1 then 1 else i - 1`. -/
theorem nontotientInterval_eq_Icc {i : ℕ} (hi : 1 ≤ i) :
    ∃ M : ℕ, (if i = 1 then 1 else i - 1) ≤ M ∧
      nontotientInterval i = Set.Icc (if i = 1 then 1 else i - 1) M := by
  refine Nat.strongRecOn i (fun i ih hi ↦ ?_) hi
  rcases eq_or_lt_of_le hi with rfl | hi1
  · refine ⟨1, le_rfl, ?_⟩
    ext k
    simp only [↓reduceIte, mem_nontotientInterval, Nat.sub_self, pow_zero, pow_one, Set.mem_Icc]
    constructor
    · rintro ⟨n, ⟨m, hm⟩, hlo, hhi, rfl⟩
      have hn2 : n = 2 := by omega
      rw [hn2, nontotientClass_two]
      exact ⟨le_rfl, le_rfl⟩
    · intro hk
      have hk1 : k = 1 := by omega
      subst hk1
      exact ⟨2, even_two_mul 1, by decide, by decide, nontotientClass_two⟩
  · obtain ⟨p, rfl, hp1⟩ : ∃ p, i = p + 1 ∧ 1 ≤ p := ⟨i - 1, by omega, by omega⟩
    obtain ⟨M', hM'_ge, hI_prev⟩ := ih p (Nat.lt_succ_self p) hp1
    have hp_eq : (if p + 1 = 1 then 1 else p + 1 - 1) = p := by
      simp only [show p + 1 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    have hp_mem : p ∈ nontotientInterval (p + 1) := by
      refine ⟨2 ^ p, ?_, ?_, ?_, nontotientClass_two_pow p⟩
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hp1
        rw [hr, pow_succ']
        exact even_two_mul (2 ^ r)
      · simp only [Nat.add_sub_cancel, le_rfl]
      · exact Nat.pow_le_pow_right (by decide) (Nat.le_succ p)
    have hsucc_mem : ∀ c ∈ nontotientInterval p, c + 1 ∈ nontotientInterval (p + 1) := by
      intro c hc
      obtain ⟨n, ⟨m, hm⟩, hlo, hhi, rfl⟩ := hc
      have hm1 : 1 ≤ m := by
        have : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
        omega
      have hn_eq : n = 2 * m := by omega
      refine ⟨2 * n, even_two_mul n, ?_, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]
        have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp1
          simp only [Nat.add_sub_cancel, pow_succ']
        omega
      · rw [pow_succ']
        exact Nat.mul_le_mul_left 2 hhi
      · rw [hn_eq, show 2 * (2 * m) = 4 * m by ring, nontotientClass_four_mul hm1]
    have hsub : Set.Icc p (M' + 1) ⊆ nontotientInterval (p + 1) := by
      intro k hk
      rcases eq_or_lt_of_le hk.1 with rfl | hpk
      · exact hp_mem
      · have hk1 : k - 1 ∈ Set.Icc (if p = 1 then 1 else p - 1) M' := by
          refine ⟨?_, ?_⟩
          · split_ifs <;> omega
          · have := hk.2
            omega
        rw [← hI_prev] at hk1
        have hmem := hsucc_mem (k - 1) hk1
        rwa [Nat.sub_add_cancel (by omega)] at hmem
    have hstep : ∀ k ∈ nontotientInterval (p + 1), M' + 1 < k →
        k - 1 ∈ nontotientInterval (p + 1) := by
      intro k hk hgt
      obtain ⟨y, hy_even, hy_lo, hy_hi, rfl⟩ := hk
      simp only [Nat.add_sub_cancel] at hy_lo
      have hM'1 : 1 ≤ M' := by
        have : 1 ≤ if p = 1 then 1 else p - 1 := by
          split_ifs <;> omega
        exact le_trans this hM'_ge
      have hy_gt2 : 2 < y := by
        have hy_ge2 : 2 ≤ y := by
          have : 2 ≤ 2 ^ p := by
            calc
              2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp1
          omega
        rcases eq_or_lt_of_le hy_ge2 with rfl | hgt2
        · rw [nontotientClass_two] at hgt
          omega
        · exact hgt2
      obtain ⟨m, hm⟩ := hy_even
      have hym : y = 2 * m := by omega
      have hs_even : Even (nontotientStep y) :=
        (nontotientStep_even_iff hy_gt2).mpr (hym ▸ even_two_mul m)
      have hs_lt : nontotientStep y < y := nontotientStep_lt (by omega)
      have hs_class : nontotientClass (nontotientStep y) = nontotientClass y - 1 :=
        nontotientClass_nontotientStep (by omega)
      have hs_ge_prev : 2 ^ (p - 1) ≤ nontotientStep y := by
        have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp1
          simp only [Nat.add_sub_cancel, pow_succ']
        have hm_ge : 2 ^ (p - 1) ≤ m := by omega
        exact le_trans hm_ge (hym ▸ le_nontotientStep_two_mul m)
      have hs_ge : 2 ^ p ≤ nontotientStep y := by
        by_contra! hs_lt_pow
        have hmem_prev : nontotientClass (nontotientStep y) ∈ nontotientInterval p :=
          ⟨nontotientStep y, hs_even, hs_ge_prev, hs_lt_pow.le, rfl⟩
        rw [hI_prev] at hmem_prev
        have hle_M' := hmem_prev.2
        omega
      refine ⟨nontotientStep y, hs_even, ?_, le_trans hs_lt.le hy_hi, hs_class⟩
      simpa only [Nat.add_sub_cancel] using hs_ge
    have hdown : ∀ k, k ∈ nontotientInterval (p + 1) →
        Set.Icc p k ⊆ nontotientInterval (p + 1) := by
      intro k hk
      induction k with
      | zero =>
        rintro x ⟨hx1, hx2⟩
        omega
      | succ k ih_k =>
        intro x hx
        rcases le_or_gt (k + 1) (M' + 1) with hle | hgt
        · exact hsub ⟨hx.1, le_trans hx.2 hle⟩
        · have hk_mem : k ∈ nontotientInterval (p + 1) := by
            simpa only [Nat.add_sub_cancel] using hstep (k + 1) hk hgt
          rcases eq_or_lt_of_le hx.2 with rfl | hxk
          · exact hk
          · exact ih_k hk_mem ⟨hx.1, Nat.lt_succ_iff.mp hxk⟩
    classical
    let F : Finset ℕ := ((Finset.Icc (2 ^ p) (2 ^ (p + 1))).filter Even).image nontotientClass
    have hF_mem : ∀ k, k ∈ F ↔ k ∈ nontotientInterval (p + 1) := by
      intro k
      simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
        mem_nontotientInterval, Nat.add_sub_cancel]
      constructor
      · rintro ⟨n, ⟨⟨hlo, hhi⟩, he⟩, rfl⟩
        exact ⟨n, he, hlo, hhi, rfl⟩
      · rintro ⟨n, he, hlo, hhi, rfl⟩
        exact ⟨n, ⟨⟨hlo, hhi⟩, he⟩, rfl⟩
    have hFne : F.Nonempty := ⟨p, (hF_mem p).mpr hp_mem⟩
    let M := F.max' hFne
    have hM_mem : M ∈ nontotientInterval (p + 1) := (hF_mem M).mp (Finset.max'_mem F hFne)
    have hM_ge : p ≤ M := by
      have hpF : p ∈ F := (hF_mem p).mpr hp_mem
      exact Finset.le_max' F p hpF
    refine ⟨M, ?_, ?_⟩
    · rwa [hp_eq]
    · rw [hp_eq]
      refine Set.Subset.antisymm ?_ (hdown M hM_mem)
      intro k hk
      refine ⟨?_, Finset.le_max' F k ((hF_mem k).mpr hk)⟩
      simpa only [hp_eq] using lowerBound_le_of_mem_nontotientInterval (by omega) hk

/-- For every `i ≥ 1`, `nontotientInterval i` is an order-connected set (an interval) in `ℕ`. -/
theorem nontotientInterval_ordConnected {i : ℕ} (hi : 1 ≤ i) :
    (nontotientInterval i).OrdConnected := by
  obtain ⟨M, _, hEq⟩ := nontotientInterval_eq_Icc hi
  rw [hEq]
  exact Set.ordConnected_Icc

end IntervalTheorem

end Papers.arxiv_2309_01231
