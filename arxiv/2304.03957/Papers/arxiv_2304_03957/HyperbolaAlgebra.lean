module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilda Rech Bansimba, Regis Freguin
   Babindamana, Basile Guy R. Bossoto, "A Continued Fraction-Hyperbola based Attack on RSA
   cryptosystem", arXiv:2304.03957 (v1), https://arxiv.org/abs/2304.03957v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2304_03957.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbola Divisor Enumeration, Orthogonality, and Factor Identities

This module establishes the divisor-enumeration and linear-orthogonality structure of the integer
hyperbola upper branch $\mathcal{B}_n(x, y)|_{x \ge 4n}$ for prime-square parameters and RSA
moduli $n = pq$:

* Coprime fraction reduction of $(p + 1) / (p - 1)$ when $\gcd(p + 1, p - 1) \ne 1$, giving
  $\alpha_i - \alpha_j = 1$, $\alpha_i + \alpha_j = p$, and the power-difference formulas for
  $\alpha_i^a - \alpha_j^a$.
* Three-point enumeration and cardinality of $\mathcal{B}_\delta(x, y)|_{x \ge 4\delta}$ when
  $\delta = t^2$ is the square of a prime $t$, constructed via divisor-scaling morphisms from
  $\mathcal{B}_1$ and $\mathcal{B}_t$.
* Five-point enumeration $\mathcal{B}_n(x, y)|_{x \ge 4n} = \{P_0, P_1, P_2, P_3, P_4\}$ for an
  RSA modulus $n = pq$, covector orthogonality $\langle X_{\alpha_i}, P_i \rangle = 0$ on
  $\{P_0, P_2, P_3, P_4\}$, non-existence of an integer orthogonal covector for $P_1$ at $n = 15$,
  coordinate ratio of $P_1$, factor and totient recovery from $(\alpha_2, \alpha_3, \alpha_4)$,
  and ordinate-to-abscissa slope decompositions.

Polynomial expansions in $(\alpha_2, \alpha_3, \alpha_4)$, hyperbola group addition $P_2 + P_3 =
P_4$, coupled polynomial systems, ratio monotonicity, divisor parametrization, and unconditional
reduced-fraction sum identities are proved in `Papers.arxiv_2304_03957.HyperbolaSystem`.

## Main declarations

* `Papers.arxiv_2304_03957.coprime_ratio_sub_eq_one`,
  `Papers.arxiv_2304_03957.coprime_ratio_add_eq`,
  `Papers.arxiv_2304_03957.coprime_ratio_pow_sub_even`: irreducible fraction structure and
  even-exponent factorizations of $(p + 1) / (p - 1)$.
* `Papers.arxiv_2304_03957.hyperbolaUpperFinset_one`,
  `Papers.arxiv_2304_03957.hyperbolaUpperFinset_prime`,
  `Papers.arxiv_2304_03957.hyperbolaUpperFinset_prime_sq`,
  `Papers.arxiv_2304_03957.card_hyperbolaUpperFinset_prime_sq`: explicit enumerations and
  prime-square cardinality $3$.
* `Papers.arxiv_2304_03957.rsaPointSeq`,
  `Papers.arxiv_2304_03957.hyperbolaUpperFinset_of_isRSAModulus`,
  `Papers.arxiv_2304_03957.card_hyperbolaUpperFinset_of_isRSAModulus`: five-point RSA
  enumeration and cardinality $5$.
* `Papers.arxiv_2304_03957.dotProd_orthogVec_rsaPointSeq_eq_zero`,
  `Papers.arxiv_2304_03957.pointRatio_rsaPoint1_eq_alpha`,
  `Papers.arxiv_2304_03957.rsaFactors_and_totient_eq_alpha`,
  `Papers.arxiv_2304_03957.rsaPoint1_snd_eq_fst_mul_alpha`,
  `Papers.arxiv_2304_03957.rsaPointSeq_snd_eq_fst_mul_alpha`: orthogonality, $P_1$ ratio,
  factor/totient recovery, and slope decompositions.

## Source correspondence

* `Attack_Hyperbola_RSA.tex`, Section 1 (lines 112–179 and 216–252) of `arXiv:2304.03957v1`:
  Theorem 1.1 (lines 116–147), Theorem 1.2 (lines 148–163), and Theorem 1.3 items (1)–(4)
  (lines 165–179 and 218–252).

## Formalization Notes

* None in Theorem 1.1, Theorem 1.2, or the statements of Theorem 1.3(1)–(4) (in the proof of
  Theorem 1.3(2) on line 238, an intermediate step writes $p^2 - q^2$ before returning to
  $(\alpha_3 - \alpha_2) / (\alpha_3 + \alpha_2 + 1)$ in item (4); the statement of item (2) on
  line 169 holds verbatim for $y_{P_1} = q^2 - p^2 > 0$). Statement discrepancies in
  Theorem 1.3(5)–(6) are formalized in `Papers.arxiv_2304_03957.HyperbolaSystem` and documented
  in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_03957

/-! ### Coprime reduction and power differences of $(p + 1) / (p - 1)$ -/

private lemma two_dvd_sub_and_add_of_gcd_ne_one {p : ℕ} (hp : 1 < p)
    (hgcd : Nat.gcd (p + 1) (p - 1) ≠ 1) : 2 ∣ p - 1 ∧ 2 ∣ p + 1 := by
  set g := Nat.gcd (p + 1) (p - 1)
  have hg1 : g ∣ p + 1 := Nat.gcd_dvd_left (p + 1) (p - 1)
  have hg2 : g ∣ p - 1 := Nat.gcd_dvd_right (p + 1) (p - 1)
  have hsub : p + 1 - (p - 1) = 2 := by omega
  have hdvd2 : g ∣ 2 := hsub ▸ Nat.dvd_sub hg1 hg2
  have hg_eq : g = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with hg_one | hg_two
    · exact absurd hg_one hgcd
    · exact hg_two
  rw [hg_eq] at hg1 hg2
  exact ⟨hg2, hg1⟩

private lemma sub_pow_eq_sub_mul_sum (x y : ℤ) (m : ℕ) :
    x ^ m - y ^ m = (x - y) * ∑ k ∈ Finset.range m, x ^ (m - 1 - k) * y ^ k := by
  induction m with
  | zero => simp
  | succ n ih =>
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, mul_add]
    have hsum_eq :
        ∑ k ∈ Finset.range n, x ^ (n - k) * y ^ k =
          x * ∑ k ∈ Finset.range n, x ^ (n - 1 - k) * y ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have htop : x ^ (n - n) * y ^ n = y ^ n := by simp
    rw [htop, hsum_eq]
    calc
      x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
      _ = x * ((x - y) * ∑ k ∈ Finset.range n, x ^ (n - 1 - k) * y ^ k) + (x - y) * y ^ n := by
        rw [ih]
      _ = (x - y) * (x * ∑ k ∈ Finset.range n, x ^ (n - 1 - k) * y ^ k) + (x - y) * y ^ n := by
        ring

/-- If $1 < p$, $\gcd(p + 1, p - 1) \ne 1$, and $\alpha_i / \alpha_j$ is the reduced-fraction
representation of $(p + 1) / (p - 1)$ in nonnegative integers, then $\alpha_i = (p + 1) / 2$,
$\alpha_j = (p - 1) / 2$, and $\alpha_i - \alpha_j = 1$. -/
theorem coprime_ratio_sub_eq_one {p αi αj : ℕ} (hp : 1 < p)
    (hgcd : Nat.gcd (p + 1) (p - 1) ≠ 1) (hcop : Nat.Coprime αi αj)
    (hrat : ((p : ℚ) + 1) / ((p : ℚ) - 1) = (αi : ℚ) / (αj : ℚ)) :
    αi = (p + 1) / 2 ∧ αj = (p - 1) / 2 ∧ (αi : ℤ) - (αj : ℤ) = 1 := by
  obtain ⟨hdvd_sub, hdvd_add⟩ := two_dvd_sub_and_add_of_gcd_ne_one hp hgcd
  set u := (p + 1) / 2
  set v := (p - 1) / 2
  have hu : 2 * u = p + 1 := Nat.mul_div_cancel' hdvd_add
  have hv : 2 * v = p - 1 := Nat.mul_div_cancel' hdvd_sub
  have huv_succ : u = v + 1 := by omega
  have hp_sub_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    linarith
  have hαj_ne : (αj : ℚ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hrat
    have hlhs_pos : (0 : ℚ) < ((p : ℚ) + 1) / ((p : ℚ) - 1) := by positivity
    linarith
  have hmul_q : ((p : ℚ) + 1) * (αj : ℚ) = (αi : ℚ) * ((p : ℚ) - 1) :=
    (div_eq_div_iff hp_sub_pos.ne' hαj_ne).mp hrat
  have hsub_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub hp.le, Nat.cast_one]
  have hmul_nat : (p + 1) * αj = αi * (p - 1) := by
    have hq : (((p + 1) * αj : ℕ) : ℚ) = ((αi * (p - 1) : ℕ) : ℚ) := by
      push_cast
      rw [hsub_cast]
      exact hmul_q
    exact_mod_cast hq
  have huv_mul : u * αj = αi * v := by
    have h2 : 2 * (u * αj) = 2 * (αi * v) := by
      calc
        2 * (u * αj) = (2 * u) * αj := by ring
        _ = (p + 1) * αj := by rw [hu]
        _ = αi * (p - 1) := hmul_nat
        _ = αi * (2 * v) := by rw [hv]
        _ = 2 * (αi * v) := by ring
    omega
  have hcop_uv : Nat.Coprime u v := by
    rw [huv_succ]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left v)
  have hu_dvd : u ∣ αi := hcop_uv.dvd_of_dvd_mul_right (huv_mul ▸ dvd_mul_right u αj)
  have hαi_dvd : αi ∣ u := hcop.dvd_of_dvd_mul_right (huv_mul.symm ▸ dvd_mul_right αi v)
  have hαi_eq : αi = u := Nat.dvd_antisymm hαi_dvd hu_dvd
  have hu_pos : 0 < u := by omega
  have hαj_eq : αj = v := by
    rw [hαi_eq] at huv_mul
    exact Nat.eq_of_mul_eq_mul_left hu_pos huv_mul
  refine ⟨hαi_eq, hαj_eq, ?_⟩
  omega

/-- If $1 < p$, $\gcd(p + 1, p - 1) \ne 1$, and $\alpha_i / \alpha_j$ is the reduced-fraction
representation of $(p + 1) / (p - 1)$ in nonnegative integers, then $\alpha_i + \alpha_j = p$. -/
theorem coprime_ratio_add_eq {p αi αj : ℕ} (hp : 1 < p)
    (hgcd : Nat.gcd (p + 1) (p - 1) ≠ 1) (hcop : Nat.Coprime αi αj)
    (hrat : ((p : ℚ) + 1) / ((p : ℚ) - 1) = (αi : ℚ) / (αj : ℚ)) :
    αi + αj = p := by
  obtain ⟨hdvd_sub, hdvd_add⟩ := two_dvd_sub_and_add_of_gcd_ne_one hp hgcd
  obtain ⟨hαi, hαj, _⟩ := coprime_ratio_sub_eq_one hp hgcd hcop hrat
  have hu : 2 * ((p + 1) / 2) = p + 1 := Nat.mul_div_cancel' hdvd_add
  have hv : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' hdvd_sub
  omega

/-- Power difference $\alpha_i^a - \alpha_j^a = 1$ at exponent $a = 1$ for the reduced fraction of
$(p + 1) / (p - 1)$ when $1 < p$ and $\gcd(p + 1, p - 1) \ne 1$. -/
theorem coprime_ratio_pow_sub_one {p a αi αj : ℕ} (hp : 1 < p)
    (hgcd : Nat.gcd (p + 1) (p - 1) ≠ 1) (hcop : Nat.Coprime αi αj)
    (hrat : ((p : ℚ) + 1) / ((p : ℚ) - 1) = (αi : ℚ) / (αj : ℚ)) (ha : a = 1) :
    (αi : ℤ) ^ a - (αj : ℤ) ^ a = 1 := by
  obtain ⟨_, _, hsub⟩ := coprime_ratio_sub_eq_one hp hgcd hcop hrat
  subst ha
  simpa using hsub

/-- Power difference $\alpha_i^a - \alpha_j^a = p$ at exponent $a = 2$ for the reduced fraction of
$(p + 1) / (p - 1)$ when $1 < p$ and $\gcd(p + 1, p - 1) \ne 1$. -/
theorem coprime_ratio_pow_sub_two {p a αi αj : ℕ} (hp : 1 < p)
    (hgcd : Nat.gcd (p + 1) (p - 1) ≠ 1) (hcop : Nat.Coprime αi αj)
    (hrat : ((p : ℚ) + 1) / ((p : ℚ) - 1) = (αi : ℚ) / (αj : ℚ)) (ha : a = 2) :
    (αi : ℤ) ^ a - (αj : ℤ) ^ a = (p : ℤ) := by
  obtain ⟨_, _, hsub⟩ := coprime_ratio_sub_eq_one hp hgcd hcop hrat
  have hadd : (αi : ℤ) + (αj : ℤ) = (p : ℤ) := by
    exact_mod_cast coprime_ratio_add_eq hp hgcd hcop hrat
  subst ha
  calc
    (αi : ℤ) ^ 2 - (αj : ℤ) ^ 2 = ((αi : ℤ) - (αj : ℤ)) * ((αi : ℤ) + (αj : ℤ)) := by ring
    _ = 1 * (p : ℤ) := by rw [hsub, hadd]
    _ = (p : ℤ) := one_mul (p : ℤ)

/-- Even-exponent factorization $\alpha_i^a - \alpha_j^a =
p \sum_{k=0}^{a/2 - 1} \alpha_i^{2(a/2 - 1 - k)} \alpha_j^{2k}$ when $2 \mid a$, $1 < p$, and
$\gcd(p + 1, p - 1) \ne 1$. -/
theorem coprime_ratio_pow_sub_even {p a αi αj : ℕ} (hp : 1 < p)
    (hgcd : Nat.gcd (p + 1) (p - 1) ≠ 1) (hcop : Nat.Coprime αi αj)
    (hrat : ((p : ℚ) + 1) / ((p : ℚ) - 1) = (αi : ℚ) / (αj : ℚ)) (ha : 2 ∣ a) :
    (αi : ℤ) ^ a - (αj : ℤ) ^ a =
      (p : ℤ) *
        ∑ k ∈ Finset.range (a / 2), (αi : ℤ) ^ (2 * (a / 2 - 1 - k)) * (αj : ℤ) ^ (2 * k) := by
  have hsq : (αi : ℤ) ^ 2 - (αj : ℤ) ^ 2 = (p : ℤ) :=
    coprime_ratio_pow_sub_two hp hgcd hcop hrat rfl
  set β := a / 2
  have ha_eq : a = 2 * β := (Nat.mul_div_cancel' ha).symm
  calc
    (αi : ℤ) ^ a - (αj : ℤ) ^ a = ((αi : ℤ) ^ 2) ^ β - ((αj : ℤ) ^ 2) ^ β := by
      rw [ha_eq, pow_mul, pow_mul]
    _ = ((αi : ℤ) ^ 2 - (αj : ℤ) ^ 2) *
          ∑ k ∈ Finset.range β, ((αi : ℤ) ^ 2) ^ (β - 1 - k) * ((αj : ℤ) ^ 2) ^ k :=
      sub_pow_eq_sub_mul_sum ((αi : ℤ) ^ 2) ((αj : ℤ) ^ 2) β
    _ = (p : ℤ) *
          ∑ k ∈ Finset.range β, (αi : ℤ) ^ (2 * (β - 1 - k)) * (αj : ℤ) ^ (2 * k) := by
      rw [hsq]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul]

/-- Divisibility $p \mid (\alpha_i^a - \alpha_j^a)$ for every even exponent $a$ when $1 < p$,
$\gcd(p + 1, p - 1) \ne 1$, and $\alpha_i / \alpha_j$ is the reduced fraction of
$(p + 1) / (p - 1)$. -/
theorem coprime_ratio_dvd_pow_sub_of_even {p a αi αj : ℕ} (hp : 1 < p)
    (hgcd : Nat.gcd (p + 1) (p - 1) ≠ 1) (hcop : Nat.Coprime αi αj)
    (hrat : ((p : ℚ) + 1) / ((p : ℚ) - 1) = (αi : ℚ) / (αj : ℚ)) (ha : 2 ∣ a) :
    (p : ℤ) ∣ (αi : ℤ) ^ a - (αj : ℤ) ^ a := by
  rw [coprime_ratio_pow_sub_even hp hgcd hcop hrat ha]
  exact dvd_mul_right (p : ℤ) _

/-! ### Prime-square hyperbola enumeration and cardinality -/

/-- The upper-branch integer hyperbola $\mathcal{B}_1(x, y)|_{x \ge 4}$ consists solely of
$(4, 0)$. -/
theorem hyperbolaUpperFinset_one : hyperbolaUpperFinset 1 = {(4, 0)} := by
  rw [hyperbolaUpperFinset_eq_image_divisors le_rfl]
  have hdiv : (Nat.divisors (1 ^ 2)).filter (· ≤ 1) = {1} := by decide
  have hp1 : sqDivisorPoint 1 1 = (4, 0) := Prod.ext (by simp) (by simp)
  rw [hdiv, Finset.image_singleton, hp1]

private lemma divisors_sq_filter_le_prime {t : ℕ} (ht : t.Prime) :
    (Nat.divisors (t ^ 2)).filter (· ≤ t) = {1, t} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd_dvd, _⟩, hd_le⟩
    obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow ht).mp hd_dvd
    have ht1 : 1 < t := ht.one_lt
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · left; rfl
    · right; exact pow_one t
    · exfalso; nlinarith
  · have ht_pos : 0 < t := ht.pos
    rintro (rfl | hd)
    · exact ⟨⟨one_dvd _, pow_ne_zero 2 ht_pos.ne'⟩, ht.one_lt.le⟩
    · rw [hd]
      exact ⟨⟨⟨t, by ring⟩, pow_ne_zero 2 ht_pos.ne'⟩, le_rfl⟩

/-- For a prime $t$, the upper-branch integer hyperbola $\mathcal{B}_t(x, y)|_{x \ge 4t}$ has
exact two-point enumeration $\{(4t, 0), ((t + 1)^2, t^2 - 1)\}$. -/
theorem hyperbolaUpperFinset_prime {t : ℕ} (ht : t.Prime) :
    hyperbolaUpperFinset t = {(4 * (t : ℤ), 0), (((t : ℤ) + 1) ^ 2, (t : ℤ) ^ 2 - 1)} := by
  rw [hyperbolaUpperFinset_eq_image_divisors ht.pos, divisors_sq_filter_le_prime ht]
  rw [Finset.image_insert, Finset.image_singleton]
  have hp1 : sqDivisorPoint t 1 = (((t : ℤ) + 1) ^ 2, (t : ℤ) ^ 2 - 1) := by
    refine Prod.ext ?_ ?_
    · simp; ring
    · simp
  have hpt : sqDivisorPoint t t = (4 * (t : ℤ), 0) := by
    have hdiv : t ^ 2 / t = t := by
      rw [sq, Nat.mul_div_right t ht.pos]
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, hdiv]; ring
    · rw [sqDivisorPoint_snd, hdiv]; ring
  rw [hp1, hpt, Finset.pair_comm]

/-- Divisor-scaling homomorphisms $f_{1 \to \delta}$, $f_{t \to \delta}$, and
$f_{\delta \to \delta}$ map the points of $\mathcal{B}_1$ and $\mathcal{B}_t$ onto the three
upper-branch lattice points of $\mathcal{B}_\delta$ when $\delta = t^2$ with $t$ prime. -/
theorem hyperbolaScale_prime_sq_points {t δ : ℕ} (ht : t.Prime) (hδ : δ = t ^ 2) :
    hyperbolaScale 1 δ (4, 0) = (4 * (δ : ℤ), 0) ∧
      hyperbolaScale t δ (4 * (t : ℤ), 0) = (4 * (δ : ℤ), 0) ∧
      hyperbolaScale t δ (((t : ℤ) + 1) ^ 2, (t : ℤ) ^ 2 - 1) =
        ((t : ℤ) * ((t : ℤ) + 1) ^ 2, (t : ℤ) * ((t : ℤ) ^ 2 - 1)) ∧
      hyperbolaScale δ δ (((δ : ℤ) + 1) ^ 2, (δ : ℤ) ^ 2 - 1) =
        (((δ : ℤ) + 1) ^ 2, (δ : ℤ) ^ 2 - 1) := by
  subst hδ
  have ht_pos : 0 < t := ht.pos
  have hdiv_t : t ^ 2 / t = t := by rw [sq, Nat.mul_div_right t ht_pos]
  have hdiv_sq : t ^ 2 / t ^ 2 = 1 := Nat.div_self (pow_pos ht_pos 2)
  refine ⟨Prod.ext (by simp) (by simp), ?_, ?_, Prod.ext (by simp [hdiv_sq]) (by simp [hdiv_sq])⟩
  · refine Prod.ext ?_ ?_
    · rw [hyperbolaScale_fst, hdiv_t]; push_cast; ring
    · rw [hyperbolaScale_snd, hdiv_t]; ring
  · refine Prod.ext ?_ ?_
    · rw [hyperbolaScale_fst, hdiv_t]; ring
    · rw [hyperbolaScale_snd, hdiv_t]; ring

private lemma divisors_pow_four_filter_le_prime_sq {t : ℕ} (ht : t.Prime) :
    (Nat.divisors ((t ^ 2) ^ 2)).filter (· ≤ t ^ 2) = {1, t, t ^ 2} := by
  have hpow4 : (t ^ 2) ^ 2 = t ^ 4 := by ring
  rw [hpow4]
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd_dvd, _⟩, hd_le⟩
    obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow ht).mp hd_dvd
    have ht1 : 1 < t := ht.one_lt
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · right; left; exact pow_one t
    · right; right; rfl
    · exfalso; nlinarith [pow_pos ht.pos 2]
    · exfalso; nlinarith [pow_pos ht.pos 2]
  · have ht1 : 1 < t := ht.one_lt
    have ht4_ne : t ^ 4 ≠ 0 := pow_ne_zero 4 ht.pos.ne'
    rintro (rfl | hd | hd)
    · exact ⟨⟨one_dvd _, ht4_ne⟩, by nlinarith⟩
    · rw [hd]; exact ⟨⟨⟨t ^ 3, by ring⟩, ht4_ne⟩, by nlinarith⟩
    · rw [hd]; exact ⟨⟨⟨t ^ 2, by ring⟩, ht4_ne⟩, le_rfl⟩

/-- Explicit three-point enumeration of $\mathcal{B}_\delta(x, y)|_{x \ge 4\delta}$ when
$\delta = t^2$ for a prime $t$. -/
theorem hyperbolaUpperFinset_prime_sq {t δ : ℕ} (ht : t.Prime) (hδ : δ = t ^ 2) :
    hyperbolaUpperFinset δ =
      {(4 * (δ : ℤ), 0), ((t : ℤ) * ((t : ℤ) + 1) ^ 2, (t : ℤ) * ((t : ℤ) ^ 2 - 1)),
        (((δ : ℤ) + 1) ^ 2, (δ : ℤ) ^ 2 - 1)} := by
  subst hδ
  have hpos : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht.pos
  rw [hyperbolaUpperFinset_eq_image_divisors hpos, divisors_pow_four_filter_le_prime_sq ht]
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have hp1 :
      sqDivisorPoint (t ^ 2) 1 = (((t ^ 2 : ℕ) + 1 : ℤ) ^ 2, ((t ^ 2 : ℕ) : ℤ) ^ 2 - 1) := by
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, Nat.div_one]; push_cast; ring
    · rw [sqDivisorPoint_snd, Nat.div_one]; push_cast; ring
  have hpt :
      sqDivisorPoint (t ^ 2) t =
        ((t : ℤ) * ((t : ℤ) + 1) ^ 2, (t : ℤ) * ((t : ℤ) ^ 2 - 1)) := by
    have hdiv : (t ^ 2) ^ 2 / t = t ^ 3 := by
      have : (t ^ 2) ^ 2 = t * t ^ 3 := by ring
      rw [this, Nat.mul_div_right (t ^ 3) ht.pos]
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, hdiv]; push_cast; ring
    · rw [sqDivisorPoint_snd, hdiv]; push_cast; ring
  have hpt2 : sqDivisorPoint (t ^ 2) (t ^ 2) = (4 * ((t ^ 2 : ℕ) : ℤ), 0) := by
    have hdiv : (t ^ 2) ^ 2 / t ^ 2 = t ^ 2 := by
      rw [sq (t ^ 2), Nat.mul_div_right (t ^ 2) (pow_pos ht.pos 2)]
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, hdiv]; ring
    · rw [sqDivisorPoint_snd, hdiv]; ring
  rw [hp1, hpt, hpt2]
  ext P
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- If $\delta = t^2$ for a prime $t$, then `hyperbolaUpperFinset δ` has cardinality $3$. -/
theorem card_hyperbolaUpperFinset_prime_sq {t δ : ℕ} (ht : t.Prime) (hδ : δ = t ^ 2) :
    (hyperbolaUpperFinset δ).card = 3 := by
  subst hδ
  have hpos : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht.pos
  rw [card_hyperbolaUpperFinset hpos, divisors_pow_four_filter_le_prime_sq ht]
  have ht1 : 1 < t := ht.one_lt
  have ht2 : 1 < t ^ 2 := by nlinarith
  have h1_mem : (1 : ℕ) ∉ ({t, t ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have ht_ne : t ≠ t ^ 2 := by nlinarith
  rw [Finset.card_insert_of_notMem h1_mem, Finset.card_pair ht_ne]

/-- If $\delta = t^2$ for a prime $t$, then $\mathcal{B}_\delta(x, y)|_{x \ge 4\delta}$ has
cardinality $3$. -/
theorem ncard_hyperbolaUpperSet_prime_sq {t δ : ℕ} (ht : t.Prime) (hδ : δ = t ^ 2) :
    (hyperbolaUpperSet (δ : ℤ)).ncard = 3 := by
  have hpos : 1 ≤ δ := by subst hδ; exact Nat.one_le_pow 2 t ht.pos
  rw [ncard_hyperbolaUpperSet hpos, card_hyperbolaUpperFinset_prime_sq ht hδ]

/-! ### Five-point enumeration, orthogonality, and coordinate formulas for RSA moduli -/

/-- Indexed sequence $P_0, P_1, P_2, P_3, P_4$ of upper-branch hyperbola lattice points for an RSA
modulus $n = pq$ (defaulting to $P_0$ outside $\{0, \dots, 4\}$). -/
def rsaPointSeq (n p q : ℕ) : ℕ → ℤ × ℤ
  | 0 => rsaPoint0 n
  | 1 => rsaPoint1 p q
  | 2 => rsaPoint2 p q
  | 3 => rsaPoint3 p q
  | 4 => rsaPoint4 n
  | _ => rsaPoint0 n

theorem rsaPointSeq_def (n p q i : ℕ) :
    rsaPointSeq n p q i =
      match i with
      | 0 => rsaPoint0 n
      | 1 => rsaPoint1 p q
      | 2 => rsaPoint2 p q
      | 3 => rsaPoint3 p q
      | 4 => rsaPoint4 n
      | _ => rsaPoint0 n := by
  rfl

@[simp] theorem rsaPointSeq_zero (n p q : ℕ) : rsaPointSeq n p q 0 = rsaPoint0 n := by rfl
@[simp] theorem rsaPointSeq_one (n p q : ℕ) : rsaPointSeq n p q 1 = rsaPoint1 p q := by rfl
@[simp] theorem rsaPointSeq_two (n p q : ℕ) : rsaPointSeq n p q 2 = rsaPoint2 p q := by rfl
@[simp] theorem rsaPointSeq_three (n p q : ℕ) : rsaPointSeq n p q 3 = rsaPoint3 p q := by rfl
@[simp] theorem rsaPointSeq_four (n p q : ℕ) : rsaPointSeq n p q 4 = rsaPoint4 n := by rfl

private lemma odd_mod_of_prime_gt_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact hodd

/-- Odd-prime factor identities $p = 2\alpha_2 + 1$, $q = 2\alpha_3 + 1$, and $n = 2\alpha_4 + 1$
for any unordered RSA modulus $n = pq$. -/
theorem rsaUnorderedFactors_eq_alpha {n p q : ℕ} (h : IsUnorderedRSAModulus n p q) :
    (p : ℤ) = 2 * rsaAlphaSeq n p q 2 + 1 ∧
      (q : ℤ) = 2 * rsaAlphaSeq n p q 3 + 1 ∧
      (n : ℤ) = 2 * rsaAlphaSeq n p q 4 + 1 := by
  rw [isUnorderedRSAModulus_iff] at h
  rcases h with ⟨hp, hq, hp2, hq2, _, hn_eq⟩
  have hp_odd : p % 2 = 1 := odd_mod_of_prime_gt_two hp hp2
  have hq_odd : q % 2 = 1 := odd_mod_of_prime_gt_two hq hq2
  have hn_odd : n % 2 = 1 := by
    rw [hn_eq, Nat.mul_mod, hp_odd, hq_odd]
  have hp_z : (p : ℤ) % 2 = 1 := by exact_mod_cast hp_odd
  have hq_z : (q : ℤ) % 2 = 1 := by exact_mod_cast hq_odd
  have hn_z : (n : ℤ) % 2 = 1 := by exact_mod_cast hn_odd
  simp only [rsaAlphaSeq_two, rsaAlphaSeq_three, rsaAlphaSeq_four]
  omega

/-- For an ordered RSA modulus $n = pq$ ($2 < p < q$), the divisors of $n^2$ bounded above by $n$
are $\{1, p, q, p^2, pq\}$. -/
theorem divisors_sq_filter_le_of_isRSAModulus {n p q : ℕ} (h : IsRSAModulus n p q) :
    (Nat.divisors (n ^ 2)).filter (· ≤ n) = {1, p, q, p ^ 2, p * q} := by
  rw [isRSAModulus_iff] at h
  rcases h with ⟨hp, hq, hp2, hpq, rfl⟩
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hn2_ne : (p * q) ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨⟨hd_dvd, _⟩, hd_le⟩
    have hmul_sq : (p * q) ^ 2 = p ^ 2 * q ^ 2 := by ring
    rw [hmul_sq, Nat.dvd_mul] at hd_dvd
    rcases hd_dvd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    obtain ⟨i, hi_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
    obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp
    · simp
    · exfalso; nlinarith
    · simp
    · simp
    · exfalso; nlinarith
    · simp
    · exfalso; nlinarith [mul_pos hp_pos hq_pos]
    · exfalso; nlinarith [mul_pos hp_pos hq_pos, sq_nonneg (p * q)]
  · rintro (rfl | hd | hd | hd | hd)
    · exact ⟨⟨one_dvd _, hn2_ne⟩, by nlinarith⟩
    · rw [hd]; exact ⟨⟨⟨p * q ^ 2, by ring⟩, hn2_ne⟩, by nlinarith⟩
    · rw [hd]; exact ⟨⟨⟨p ^ 2 * q, by ring⟩, hn2_ne⟩, by nlinarith⟩
    · rw [hd]; exact ⟨⟨⟨q ^ 2, by ring⟩, hn2_ne⟩, by nlinarith⟩
    · rw [hd]; exact ⟨⟨⟨p * q, by ring⟩, hn2_ne⟩, le_rfl⟩

/-- For an ordered RSA modulus $n = pq$, the upper-branch integer hyperbola
$\mathcal{B}_n(x, y)|_{x \ge 4n}$ equals $\{P_0, P_1, P_2, P_3, P_4\}$. -/
theorem hyperbolaUpperFinset_of_isRSAModulus {n p q : ℕ} (h : IsRSAModulus n p q) :
    hyperbolaUpperFinset n =
      {rsaPoint0 n, rsaPoint1 p q, rsaPoint2 p q, rsaPoint3 p q, rsaPoint4 n} := by
  have h1 := h
  rw [isRSAModulus_iff] at h1
  rcases h1 with ⟨_, _, hp2, hpq, hn_eq⟩
  have hn_pos : 1 ≤ n := by nlinarith
  rw [hyperbolaUpperFinset_eq_image_divisors hn_pos, divisors_sq_filter_le_of_isRSAModulus h]
  simp only [Finset.image_insert, Finset.image_singleton]
  have hd1 : sqDivisorPoint n 1 = rsaPoint4 n := by
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, rsaPoint4_fst, Nat.div_one]; push_cast; ring
    · rw [sqDivisorPoint_snd, rsaPoint4_snd, Nat.div_one]; push_cast; ring
  have hdp : sqDivisorPoint n p = rsaPoint3 p q := by
    have hdiv : n ^ 2 / p = p * q ^ 2 := by
      have hsq : n ^ 2 = p * (p * q ^ 2) := by rw [hn_eq]; ring
      rw [hsq, Nat.mul_div_right _ (by omega)]
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, rsaPoint3_fst, hdiv, hn_eq]; push_cast; ring
    · rw [sqDivisorPoint_snd, rsaPoint3_snd, hdiv]; push_cast; ring
  have hdq : sqDivisorPoint n q = rsaPoint2 p q := by
    have hdiv : n ^ 2 / q = p ^ 2 * q := by
      have hsq : n ^ 2 = q * (p ^ 2 * q) := by rw [hn_eq]; ring
      rw [hsq, Nat.mul_div_right _ (by omega)]
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, rsaPoint2_fst, hdiv, hn_eq]; push_cast; ring
    · rw [sqDivisorPoint_snd, rsaPoint2_snd, hdiv]; push_cast; ring
  have hdp2 : sqDivisorPoint n (p ^ 2) = rsaPoint1 p q := by
    have hdiv : n ^ 2 / p ^ 2 = q ^ 2 := by
      have hsq : n ^ 2 = p ^ 2 * q ^ 2 := by rw [hn_eq]; ring
      rw [hsq, Nat.mul_div_right _ (pow_pos (by omega : 0 < p) 2)]
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, rsaPoint1_fst, hdiv, hn_eq]; push_cast; ring
    · rw [sqDivisorPoint_snd, rsaPoint1_snd, hdiv]; push_cast; ring
  have hdn : sqDivisorPoint n (p * q) = rsaPoint0 n := by
    rw [← hn_eq]
    have hdiv : n ^ 2 / n = n := by rw [sq, Nat.mul_div_right n (by omega)]
    refine Prod.ext ?_ ?_
    · rw [sqDivisorPoint_fst, rsaPoint0_fst, hdiv]; ring
    · rw [sqDivisorPoint_snd, rsaPoint0_snd, hdiv]; ring
  rw [hd1, hdp, hdq, hdp2, hdn]
  ext P
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- For an ordered RSA modulus $n = pq$, $\mathcal{B}_n(x, y)|_{x \ge 4n}$ has exact cardinality
$5$. -/
theorem card_hyperbolaUpperFinset_of_isRSAModulus {n p q : ℕ} (h : IsRSAModulus n p q) :
    (hyperbolaUpperFinset n).card = 5 ∧ (hyperbolaUpperSet (n : ℤ)).ncard = 5 := by
  have h1 := h
  rw [isRSAModulus_iff] at h1
  rcases h1 with ⟨hp, hq, hp2, hpq, hn_eq⟩
  have hn_pos : 1 ≤ n := by nlinarith
  have hp2_ne_q : p ^ 2 ≠ q := by
    intro heq
    have hdvd : p ∣ q := ⟨p, by linarith [sq p]⟩
    rcases hq.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega
  have hcard : (hyperbolaUpperFinset n).card = 5 := by
    rw [card_hyperbolaUpperFinset hn_pos, divisors_sq_filter_le_of_isRSAModulus h]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    · nlinarith
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨hp2_ne_q.symm, by nlinarith⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by omega, by nlinarith, by nlinarith⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by omega, by omega, by nlinarith, by nlinarith⟩
  exact ⟨hcard, (ncard_hyperbolaUpperSet hn_pos).trans hcard⟩

/-- For each $i \in \{0, 2, 3, 4\}$ of an RSA modulus $n = pq$, the covector
$X_{\alpha_i} = (-\alpha_i, \alpha_i + 1)$ is orthogonal to $P_i$, the odd integer $2\alpha_i + 1$
belongs to $\{1, p, q, n\}$, and $2\alpha_i + 1 = x_{P_i} / (2n) + y_{P_i} / (2n) - 1$. -/
theorem dotProd_orthogVec_rsaPointSeq_eq_zero {n p q i : ℕ} (h : IsRSAModulus n p q)
    (hi : i ∈ ({0, 2, 3, 4} : Finset ℕ)) :
    dotProd (orthogVec (rsaAlphaSeq n p q i)) (rsaPointSeq n p q i) = 0 ∧
      2 * rsaAlphaSeq n p q i + 1 ∈ ({1, (p : ℤ), (q : ℤ), (n : ℤ)} : Finset ℤ) ∧
      2 * (rsaAlphaSeq n p q i : ℚ) + 1 =
        ((rsaPointSeq n p q i).1 : ℚ) / (2 * (n : ℚ)) +
          ((rsaPointSeq n p q i).2 : ℚ) / (2 * (n : ℚ)) - 1 := by
  obtain ⟨hp_eq, hq_eq, hn_eq⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  have h1 := h
  rw [isRSAModulus_iff] at h1
  rcases h1 with ⟨_, _, hp2, hpq, hn_mul⟩
  have hn_ne : (n : ℚ) ≠ 0 := by
    have : 0 < n := by nlinarith
    positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · refine ⟨by simp, by simp, ?_⟩
    simp only [rsaAlphaSeq_zero, rsaPointSeq_zero, rsaPoint0_fst, rsaPoint0_snd]
    push_cast
    field_simp [hn_ne]
    ring
  · refine ⟨?_, ?_, ?_⟩
    · simp only [rsaPointSeq_two, dotProd_apply, orthogVec_fst, orthogVec_snd, rsaPoint2_fst,
        rsaPoint2_snd, hp_eq]
      ring
    · rw [← hp_eq]
      simp
    · have hp_q : (p : ℚ) = 2 * (rsaAlphaSeq n p q 2 : ℚ) + 1 := by exact_mod_cast hp_eq
      have hn_q : (n : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hn_mul
      simp only [rsaPointSeq_two, rsaPoint2_fst, rsaPoint2_snd]
      push_cast
      rw [← hp_q]
      field_simp [hn_ne]
      rw [hn_q]
      ring
  · refine ⟨?_, ?_, ?_⟩
    · simp only [rsaPointSeq_three, dotProd_apply, orthogVec_fst, orthogVec_snd, rsaPoint3_fst,
        rsaPoint3_snd, hq_eq]
      ring
    · rw [← hq_eq]
      simp
    · have hq_q : (q : ℚ) = 2 * (rsaAlphaSeq n p q 3 : ℚ) + 1 := by exact_mod_cast hq_eq
      have hn_q : (n : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hn_mul
      simp only [rsaPointSeq_three, rsaPoint3_fst, rsaPoint3_snd]
      push_cast
      rw [← hq_q]
      field_simp [hn_ne]
      rw [hn_q]
      ring
  · refine ⟨?_, ?_, ?_⟩
    · simp only [rsaPointSeq_four, dotProd_apply, orthogVec_fst, orthogVec_snd, rsaPoint4_fst,
        rsaPoint4_snd, hn_eq]
      ring
    · rw [← hn_eq]
      simp
    · have hn_q : (n : ℚ) = 2 * (rsaAlphaSeq n p q 4 : ℚ) + 1 := by exact_mod_cast hn_eq
      simp only [rsaPointSeq_four, rsaPoint4_fst, rsaPoint4_snd]
      push_cast
      rw [← hn_q]
      field_simp [hn_ne]
      ring

/-- At the RSA modulus $n = 15 = 3 \times 5$, the fifth hyperbola point $P_1 = (64, 16)$ admits no
integer parameter $\alpha \in \mathbb{Z}$ satisfying $\langle X_\alpha, P_1 \rangle = 0$. -/
theorem dotProd_orthogVec_rsaPoint1_ne_zero_fifteen :
    IsRSAModulus 15 3 5 ∧ ∀ α : ℤ, dotProd (orthogVec α) (rsaPoint1 3 5) ≠ 0 := by
  refine ⟨by rw [isRSAModulus_iff]; norm_num, fun α h0 ↦ ?_⟩
  simp only [dotProd_apply, orthogVec_fst, orthogVec_snd, rsaPoint1_fst, rsaPoint1_snd] at h0
  omega

/-- For an ordered RSA modulus $n = pq$, the coordinate ratio of $P_1 = ((p + q)^2, q^2 - p^2)$
equals $(\alpha_3 + \alpha_2 + 1) / (\alpha_3 - \alpha_2)$. -/
theorem pointRatio_rsaPoint1_eq_alpha {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatio (rsaPoint1 p q) =
      ((rsaAlphaSeq n p q 3 : ℚ) + (rsaAlphaSeq n p q 2 : ℚ) + 1) /
        ((rsaAlphaSeq n p q 3 : ℚ) - (rsaAlphaSeq n p q 2 : ℚ)) := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  have hpq : (p : ℤ) < (q : ℤ) := by
    rw [isRSAModulus_iff] at h
    exact_mod_cast h.2.2.2.1
  have hα_lt : rsaAlphaSeq n p q 2 < rsaAlphaSeq n p q 3 := by omega
  have hα_pos : 0 ≤ rsaAlphaSeq n p q 2 := by
    rw [isRSAModulus_iff] at h
    have hp2 : (2 : ℤ) < (p : ℤ) := by exact_mod_cast h.2.2.1
    omega
  have hsub_ne : ((rsaAlphaSeq n p q 3 : ℚ) - (rsaAlphaSeq n p q 2 : ℚ)) ≠ 0 := by
    have : (rsaAlphaSeq n p q 2 : ℚ) < (rsaAlphaSeq n p q 3 : ℚ) := by exact_mod_cast hα_lt
    linarith
  have hy_pos : (0 : ℤ) < (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
    have hp_pos : (0 : ℤ) < (p : ℤ) := by linarith
    nlinarith
  have hy_ne : (((q : ℤ) ^ 2 - (p : ℤ) ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hy_pos.ne'
  rw [pointRatio_apply, rsaPoint1_fst, rsaPoint1_snd]
  have hp_q : (p : ℚ) = 2 * (rsaAlphaSeq n p q 2 : ℚ) + 1 := by exact_mod_cast hp_eq
  have hq_q : (q : ℚ) = 2 * (rsaAlphaSeq n p q 3 : ℚ) + 1 := by exact_mod_cast hq_eq
  rw [div_eq_div_iff hy_ne hsub_ne]
  push_cast
  rw [hp_q, hq_q]
  ring

/-- Recovery of the prime factors $p = 2\alpha_2 + 1$, $q = 2\alpha_3 + 1$, modulus
$n = 2\alpha_4 + 1$, and Euler totient $\varphi(n) = 4\alpha_2\alpha_3$ for an RSA modulus
$n = pq$. -/
theorem rsaFactors_and_totient_eq_alpha {n p q : ℕ} (h : IsRSAModulus n p q) :
    (p : ℤ) = 2 * rsaAlphaSeq n p q 2 + 1 ∧
      (q : ℤ) = 2 * rsaAlphaSeq n p q 3 + 1 ∧
      (n : ℤ) = 2 * rsaAlphaSeq n p q 4 + 1 ∧
      (Nat.totient n : ℤ) = 4 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 := by
  obtain ⟨hp_eq, hq_eq, hn_eq⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  refine ⟨hp_eq, hq_eq, hn_eq, ?_⟩
  rw [isRSAModulus_iff] at h
  rcases h with ⟨hp, hq, hp2, hpq, rfl⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have htot : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  rw [htot]
  zify [hp.one_lt.le, hq.one_lt.le]
  rw [hp_eq, hq_eq]
  ring

/-- Ordinate-to-abscissa decomposition $y_{P_1} = x_{P_1} (\alpha_3 - \alpha_2) /
(\alpha_3 + \alpha_2 + 1)$ for the fifth hyperbola point $P_1$. -/
theorem rsaPoint1_snd_eq_fst_mul_alpha {n p q : ℕ} (h : IsRSAModulus n p q) :
    ((rsaPoint1 p q).2 : ℚ) =
      ((rsaPoint1 p q).1 : ℚ) *
        (((rsaAlphaSeq n p q 3 : ℚ) - (rsaAlphaSeq n p q 2 : ℚ)) /
          ((rsaAlphaSeq n p q 3 : ℚ) + (rsaAlphaSeq n p q 2 : ℚ) + 1)) := by
  have hrat := pointRatio_rsaPoint1_eq_alpha h
  rw [pointRatio_apply] at hrat
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, _⟩
  have hy_pos : (0 : ℤ) < (rsaPoint1 p q).2 := by
    rw [rsaPoint1_snd]
    have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
    have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
    nlinarith
  have hy_ne : ((rsaPoint1 p q).2 : ℚ) ≠ 0 := by exact_mod_cast hy_pos.ne'
  have hα2_pos : (0 : ℤ) < rsaAlphaSeq n p q 2 := by
    have : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
    omega
  have hα3_pos : (0 : ℤ) < rsaAlphaSeq n p q 3 := by
    have : (2 : ℤ) < (q : ℤ) := by exact_mod_cast lt_trans hp2 hpq
    omega
  have hsum_pos : (0 : ℚ) < (rsaAlphaSeq n p q 3 : ℚ) + (rsaAlphaSeq n p q 2 : ℚ) + 1 := by
    have : (0 : ℚ) < (rsaAlphaSeq n p q 2 : ℚ) := by exact_mod_cast hα2_pos
    have : (0 : ℚ) < (rsaAlphaSeq n p q 3 : ℚ) := by exact_mod_cast hα3_pos
    linarith
  have hdiff_ne : ((rsaAlphaSeq n p q 3 : ℚ) - (rsaAlphaSeq n p q 2 : ℚ)) ≠ 0 := by
    have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
    have hlt : rsaAlphaSeq n p q 2 < rsaAlphaSeq n p q 3 := by omega
    have hlt_q : (rsaAlphaSeq n p q 2 : ℚ) < (rsaAlphaSeq n p q 3 : ℚ) := by exact_mod_cast hlt
    linarith
  have hcross := (div_eq_div_iff hy_ne hdiff_ne).mp hrat
  rw [mul_div, eq_div_iff hsum_pos.ne']
  linarith

/-- Ordinate-to-abscissa decomposition $y_{P_i} = x_{P_i} \alpha_i / (\alpha_i + 1)$ for each
divisor-generated point $P_i$ with $i \in \{0, 2, 3, 4\}$. -/
theorem rsaPointSeq_snd_eq_fst_mul_alpha {n p q i : ℕ} (h : IsRSAModulus n p q)
    (hi : i ∈ ({0, 2, 3, 4} : Finset ℕ)) :
    ((rsaPointSeq n p q i).2 : ℚ) =
      ((rsaPointSeq n p q i).1 : ℚ) *
        ((rsaAlphaSeq n p q i : ℚ) / ((rsaAlphaSeq n p q i : ℚ) + 1)) := by
  have horth := (dotProd_orthogVec_rsaPointSeq_eq_zero h hi).1
  rw [dotProd_apply, orthogVec_fst, orthogVec_snd] at horth
  have horth_q :
      -(rsaAlphaSeq n p q i : ℚ) * ((rsaPointSeq n p q i).1 : ℚ) +
        ((rsaAlphaSeq n p q i : ℚ) + 1) * ((rsaPointSeq n p q i).2 : ℚ) = 0 := by
    exact_mod_cast horth
  obtain ⟨hp_eq, hq_eq, hn_eq⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, hn_mul⟩
  have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
  have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hn_z : (0 : ℤ) < (n : ℤ) := by
    have : 0 < n := by rw [hn_mul]; nlinarith
    exact_mod_cast this
  have hα_nonneg : 0 ≤ rsaAlphaSeq n p q i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp
    · omega
    · omega
    · omega
  have hden_pos : (0 : ℚ) < (rsaAlphaSeq n p q i : ℚ) + 1 := by
    have : (0 : ℚ) ≤ (rsaAlphaSeq n p q i : ℚ) := by exact_mod_cast hα_nonneg
    linarith
  rw [mul_div, eq_div_iff hden_pos.ne']
  linarith

end Papers.arxiv_2304_03957

end
