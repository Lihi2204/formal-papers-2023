module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Blau, Joshua Harrington, Sarah Lohrey,
   Eliel Sosis, Tony W. H. Wong, "Arithmetic progressions of integers that are relatively prime
   to their digital sums", arXiv:2308.05228 (v1), https://arxiv.org/abs/2308.05228v1, DOI:
   https://doi.org/10.1216/rmj.2026.56.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2308_05228.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Maximum Lengths of $b$-Anti-Niven Progressions of Small Common Difference

Sharp maximum lengths, infinite-occurrence constructions, and parity-carry upper bounds for
$b$-anti-Niven arithmetic progressions with small common difference $d$ (in Lean with standard
axioms):

1. **Consecutive $b$-anti-Niven numbers ($d = 1$, $b > 2$)**: when $p$ is the least prime divisor
   of $b - 1$, infinitely many exponents $m \ge 2$ yield sequences $\{b^m + j : 0 \le j < p - 1\}$
   of $p - 1$ consecutive $b$-anti-Niven integers, establishing that $p - 1$ is the exact maximum
   length of a $b$-anti-Niven $1$-AP.
2. **Step-$2$ $b$-anti-Niven progressions ($d = 2$, $b > 2$, $b \ne 2^r + 1$)**: when $b - 1$ is
   not a power of $2$ and $p$ is the least odd prime divisor of $b - 1$, infinitely many starting
   terms ($b^m + 1$ for even $b$, and $b^m + b - p$ for odd $b$) produce $b$-anti-Niven $2$-APs of
   length $p - 1$, matching the prime-divisor upper bound $p - 1$ (with complete digit-sum carry
   analysis when $2 j + 1 \ge b$ for even bases $b$).
3. **Improved upper bound for even bases and odd steps ($b \ge 6$ even, $3 \le d \le b / 2$ odd)**:
   whenever two consecutive terms of a $b$-anti-Niven $d$-AP lie in $[a b, a b + b - 1]$, $s_b(a)$
   must be odd; hence no $b$-anti-Niven $d$-AP can have length $\lceil 2 b / d \rceil + 3$ (which
   would force $s_b(a)$, $s_b(a + 1)$, and $s_b(a + 2)$ to be simultaneously odd), giving the upper
   bound $\lceil 2 b / d \rceil + 2$, which is strictly smaller than $b - 2$ whenever $b > 15$.

## Main declarations

- **Consecutive $b$-anti-Niven progressions ($d = 1$)**: `isLeast_minFac_sub_one`,
  `infinite_isAntiNivenAP_one`, `maxAntiNivenAPLength_one`, `isGreatest_isAntiNivenAP_one`,
  `maxAntiNivenAPLength_one_and_infinite`.
- **Step-$2$ $b$-anti-Niven progressions ($d = 2$)**: `forall_int_ne_two_zpow_add_one_iff`,
  `exists_isLeast_odd_prime_dvd_sub_one`, `infinite_isAntiNivenAP_two`,
  `maxAntiNivenAPLength_two`, `isGreatest_isAntiNivenAP_two`,
  `maxAntiNivenAPLength_two_and_infinite`.
- **Even-base odd-step upper bound ($3 \le d \le b / 2$)**:
  `isAntiNivenAP_length_le_ceil_add_two`, `maxAntiNivenAPLength_le_ceil_add_two`,
  `ceil_two_mul_div_add_two_lt_sub_two`.

## Source correspondence

- `main.tex` (`arXiv:2308.05228v1`), Theorem 3.2: `isLeast_minFac_sub_one`,
  `infinite_isAntiNivenAP_one`,
  `maxAntiNivenAPLength_one`, `isGreatest_isAntiNivenAP_one`,
  `maxAntiNivenAPLength_one_and_infinite`.
- `main.tex`, Theorem 3.3:
  `forall_int_ne_two_zpow_add_one_iff`, `exists_isLeast_odd_prime_dvd_sub_one`,
  `infinite_isAntiNivenAP_two`, `maxAntiNivenAPLength_two`, `isGreatest_isAntiNivenAP_two`,
  `maxAntiNivenAPLength_two_and_infinite`.
- `main.tex`, Theorem 3.4 and
  following remark: `isAntiNivenAP_length_le_ceil_add_two`,
  `maxAntiNivenAPLength_le_ceil_add_two`, `ceil_two_mul_div_add_two_lt_sub_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_05228

private lemma dvd_finset_prod_of_mem {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) :
    q ∣ ∏ r ∈ S, r :=
  ⟨∏ r ∈ S.erase q, r, (Finset.mul_prod_erase S id hq).symm⟩

/-! ### 1. Consecutive $b$-anti-Niven numbers for $b > 2$ -/

/-- For every integer $b > 2$, `(b - 1).minFac` is the least prime divisor of $b - 1$. -/
theorem isLeast_minFac_sub_one {b : ℕ} (hb : 2 < b) :
    IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1} (b - 1).minFac := by
  have hb1 : b - 1 ≠ 1 := by omega
  exact ⟨⟨Nat.minFac_prime hb1, Nat.minFac_dvd (b - 1)⟩,
    fun q ⟨hq, hdvd⟩ ↦ Nat.minFac_le_of_dvd hq.two_le hdvd⟩

private lemma isAntiNivenAP_pow_one_of_modEq {b p m : ℕ} (hb : 2 < b)
    (hp : IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1} p) (hm : 2 ≤ m)
    (hmod : b ^ m ≡ b [MOD ∏ q ∈ (Finset.range p).filter Nat.Prime, q]) :
    IsAntiNivenAP b (b ^ m) 1 (p - 1) := by
  have hp_prime : p.Prime := hp.1.1
  have hp_gt1 : 1 < p := hp_prime.one_lt
  have hpb_le : p ≤ b - 1 := Nat.le_of_dvd (by omega) hp.1.2
  have hbm_pos : 0 < b ^ m := Nat.pow_pos (by omega)
  have hb_le_bm : b ≤ b ^ m := by
    calc
      b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  rw [isAntiNivenAP_iff]
  refine ⟨hbm_pos, Nat.one_pos, by omega, fun j hj ↦ ?_⟩
  rw [mul_one, isAntiNiven_iff]
  have hj_lt_b : j < b := by omega
  have hj_lt_bm : j < b ^ m := lt_of_lt_of_le hj_lt_b hb_le_bm
  have hdig : digitSum b (b ^ m + j) = 1 + j := by
    calc
      digitSum b (b ^ m + j) = digitSum b (1 * b ^ m + j) := by rw [one_mul]
      _ = digitSum b 1 + digitSum b j := digitSum_mul_pow_add (by omega) hj_lt_bm
      _ = 1 + j := by rw [digitSum_one (by omega), digitSum_of_lt (by omega) hj_lt_b]
  refine ⟨by omega, ?_⟩
  rw [hdig]
  refine Nat.coprime_of_dvd fun q hq hq_dig hq_term ↦ ?_
  have hq_lt_p : q < p := by
    have hq_le : q ≤ 1 + j := Nat.le_of_dvd (by omega) hq_dig
    omega
  have hq_mem : q ∈ (Finset.range p).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt_p, hq⟩
  have hbm_q : b ^ m ≡ b [MOD q] := hmod.of_dvd (dvd_finset_prod_of_mem hq_mem)
  have hterm_q : b ^ m + j ≡ b + j [MOD q] := hbm_q.add_right j
  have hbj_dvd : q ∣ b + j := (hterm_q.dvd_iff (Nat.dvd_refl q)).mp hq_term
  have hbj_eq : b + j = (b - 1) + (1 + j) := by omega
  rw [hbj_eq] at hbj_dvd
  have hq_b1 : q ∣ b - 1 := (Nat.dvd_add_left hq_dig).mp hbj_dvd
  have hp_le_q : p ≤ q := hp.2 ⟨hq, hq_b1⟩
  omega

/-- For every integer $b > 2$, if $p$ is the least prime divisor of $b - 1$, there exist infinitely
many starting integers $n$ such that $\{n + j : 0 \le j < p - 1\}$ is a sequence of $p - 1$
consecutive $b$-anti-Niven numbers. -/
theorem infinite_isAntiNivenAP_one {b p : ℕ} (hb : 2 < b)
    (hp : IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1} p) :
    {n : ℕ | IsAntiNivenAP b n 1 (p - 1)}.Infinite := by
  let Q := (Finset.range p).filter Nat.Prime
  have hQ : ∀ q ∈ Q, q.Prime := fun _ hq ↦ (Finset.mem_filter.mp hq).2
  have hinf := infinite_two_le_pow_modEq_self_prod_primes (b := b) (by omega) hQ
  refine Set.infinite_of_injOn_mapsTo (f := fun m : ℕ ↦ b ^ m) ?_ ?_ hinf
  · intro x _ y _ hxy
    exact Nat.pow_right_injective (by omega) hxy
  · rintro m ⟨hm2, hmod⟩
    exact isAntiNivenAP_pow_one_of_modEq hb hp hm2 hmod

/-- For every integer $b > 2$, if $p$ is the least prime divisor of $b - 1$, then the supremum of
lengths of consecutive $b$-anti-Niven progressions equals $p - 1$. -/
theorem maxAntiNivenAPLength_one {b p : ℕ} (hb : 2 < b)
    (hp : IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1} p) :
    maxAntiNivenAPLength b 1 = (p - 1 : ℕ) := by
  obtain ⟨n, hn⟩ := (infinite_isAntiNivenAP_one hb hp).nonempty
  refine maxAntiNivenAPLength_eq_coe_of_exists_and_le ⟨n, hn⟩ fun n' t' hap ↦ ?_
  have hp_not_dvd : ¬ p ∣ 1 := by
    intro hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    have hgt : 1 < p := hp.1.1.one_lt
    omega
  exact isAntiNivenAP_length_le_pred_of_prime hb Nat.one_pos hp.1.1 hp.1.2 hp_not_dvd hap

/-- For every integer $b > 2$, if $p$ is the least prime divisor of $b - 1$, then $p - 1$ is the
greatest length of a sequence of consecutive $b$-anti-Niven numbers. -/
theorem isGreatest_isAntiNivenAP_one {b p : ℕ} (hb : 2 < b)
    (hp : IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1} p) :
    IsGreatest {t : ℕ | ∃ n, IsAntiNivenAP b n 1 t} (p - 1) := by
  have hp_gt1 : 1 < p := hp.1.1.one_lt
  exact (maxAntiNivenAPLength_eq_coe_iff_isGreatest (by omega)).mp
    (maxAntiNivenAPLength_one hb hp)

/-- Combined maximum-length and infinitude theorem for consecutive $b$-anti-Niven numbers ($b > 2$):
when $p$ is the least prime dividing $b - 1$, the maximum length of a $b$-anti-Niven $1$-AP is
$p - 1$ and infinitely many such progressions of length $p - 1$ exist. -/
theorem maxAntiNivenAPLength_one_and_infinite {b p : ℕ} (hb : 2 < b)
    (hp : IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1} p) :
    maxAntiNivenAPLength b 1 = (p - 1 : ℕ) ∧
      {n : ℕ | IsAntiNivenAP b n 1 (p - 1)}.Infinite :=
  ⟨maxAntiNivenAPLength_one hb hp, infinite_isAntiNivenAP_one hb hp⟩

/-! ### 2. Step-$2$ $b$-anti-Niven progressions for $b > 2$, $b \ne 2^r + 1$ -/

/-- For any integer $b > 2$, saying that $b \ne 2^r + 1$ in $\mathbb{Q}$ for all integers
$r \in \mathbb{Z}$ is equivalent to saying that $b \ne 2^r + 1$ in $\mathbb{N}$ for all natural
numbers $r \in \mathbb{N}$ (since $2^r + 1 \le 2 < b$ whenever $r < 0$). -/
theorem forall_int_ne_two_zpow_add_one_iff {b : ℕ} (hb : 2 < b) :
    (∀ r : ℤ, (b : ℚ) ≠ (2 : ℚ) ^ r + 1) ↔ ∀ r : ℕ, b ≠ 2 ^ r + 1 := by
  constructor
  · intro h r hbr
    apply h (r : ℤ)
    rw [zpow_natCast]
    exact_mod_cast hbr
  · intro h r hbr
    rcases le_or_gt 0 r with hr | hr
    · lift r to ℕ using hr
      rw [zpow_natCast] at hbr
      exact h r (by exact_mod_cast hbr)
    · have hr_neg : r ≤ -1 := by omega
      have hzpow_le : (2 : ℚ) ^ r ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hb_gt : (2 : ℚ) < (b : ℚ) := by exact_mod_cast hb
      linarith

private lemma exists_odd_prime_dvd_of_ne_pow_two {m : ℕ} (hm : 0 < m)
    (hpow : ∀ r : ℕ, m ≠ 2 ^ r) : ∃ q, q.Prime ∧ Odd q ∧ q ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · exact False.elim (hpow 0 (by simp [hm1]))
    · by_cases heven : 2 ∣ m
      · rcases heven with ⟨k, rfl⟩
        have hk_pos : 0 < k := by omega
        have hk_lt : k < 2 * k := by omega
        have hk_pow : ∀ r : ℕ, k ≠ 2 ^ r := by
          intro r hkr
          exact hpow (r + 1) (by rw [hkr, pow_succ'])
        obtain ⟨q, hq_prime, hq_odd, hq_dvd⟩ := ih k hk_lt hk_pos hk_pow
        exact ⟨q, hq_prime, hq_odd, dvd_mul_of_dvd_right hq_dvd 2⟩
      · let q := m.minFac
        have hq_prime : q.Prime := Nat.minFac_prime hm1
        have hq_dvd : q ∣ m := Nat.minFac_dvd m
        have hq_ne2 : q ≠ 2 := fun hq2 ↦ heven (hq2 ▸ hq_dvd)
        exact ⟨q, hq_prime, hq_prime.odd_of_ne_two hq_ne2, hq_dvd⟩

/-- Whenever $b > 2$ is not of the form $2^r + 1$ ($r \in \mathbb{N}$), there exists a least odd
prime dividing $b - 1$. -/
theorem exists_isLeast_odd_prime_dvd_sub_one {b : ℕ} (hb : 2 < b)
    (hpow : ∀ r : ℕ, b ≠ 2 ^ r + 1) :
    ∃ p, IsLeast {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1} p := by
  have hb1_pow : ∀ r : ℕ, b - 1 ≠ 2 ^ r := by
    intro r hbr
    exact hpow r (by omega)
  have hne : {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1}.Nonempty := by
    obtain ⟨q, hqp, hqo, hqd⟩ := exists_odd_prime_dvd_of_ne_pow_two (by omega) hb1_pow
    exact ⟨q, hqp, hqo, hqd⟩
  exact ⟨sInf {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1}, Nat.sInf_mem hne,
    fun _ hq ↦ Nat.sInf_le hq⟩

private lemma isAntiNivenAP_two_even_of_modEq {b p m : ℕ} (hb : 2 < b) (heven : Even b)
    (hp : IsLeast {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1} p) (hm : 2 ≤ m)
    (hmod : b ^ m ≡ b [MOD ∏ q ∈ (Finset.range (b + 1)).filter Nat.Prime, q]) :
    IsAntiNivenAP b (b ^ m + 1) 2 (p - 1) := by
  have hp_prime : p.Prime := hp.1.1
  have hp_odd : Odd p := hp.1.2.1
  have hp_dvd : p ∣ b - 1 := hp.1.2.2
  have hp_ge3 : 3 ≤ p := by
    have hgt1 : 1 < p := hp_prime.one_lt
    rcases hp_odd with ⟨u, hu⟩
    omega
  have hp_le_b1 : p ≤ b - 1 := Nat.le_of_dvd (by omega) hp_dvd
  have hbm_pos : 0 < b ^ m := Nat.pow_pos (by omega)
  have hbm1_gt1 : 1 < b ^ (m - 1) := Nat.one_lt_pow (by omega) (by omega)
  have hbm_split : b ^ m = b * b ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ']
  rw [isAntiNivenAP_iff]
  refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
  have hterm_eq : (b ^ m + 1) + j * 2 = b ^ m + (2 * j + 1) := by ring
  rw [hterm_eq, isAntiNiven_iff]
  refine ⟨by omega, ?_⟩
  by_cases hlt_b : 2 * j + 1 < b
  · have hb_le_bm : b ≤ b ^ m := by
      calc
        b = b * 1 := (mul_one b).symm
        _ ≤ b * b ^ (m - 1) := Nat.mul_le_mul_left b (by omega)
        _ = b ^ m := hbm_split.symm
    have hlt_bm : 2 * j + 1 < b ^ m := lt_of_lt_of_le hlt_b hb_le_bm
    have hdig : digitSum b (b ^ m + (2 * j + 1)) = 2 * (j + 1) := by
      calc
        digitSum b (b ^ m + (2 * j + 1)) = digitSum b (1 * b ^ m + (2 * j + 1)) := by rw [one_mul]
        _ = digitSum b 1 + digitSum b (2 * j + 1) := digitSum_mul_pow_add (by omega) hlt_bm
        _ = 1 + (2 * j + 1) := by rw [digitSum_one (by omega), digitSum_of_lt (by omega) hlt_b]
        _ = 2 * (j + 1) := by ring
    rw [hdig]
    refine Nat.coprime_of_dvd fun q hq hq_dig hq_term ↦ ?_
    rcases hq.dvd_mul.mp hq_dig with hq2 | hqj
    · have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      subst hq_eq2
      rcases heven with ⟨k, hkb⟩
      have h2_bm : 2 ∣ b ^ m := by
        rw [hbm_split, hkb]
        exact ⟨k * (k + k) ^ (m - 1), by ring⟩
      have h2_odd : 2 ∣ 2 * j + 1 := (Nat.dvd_add_right h2_bm).mp hq_term
      omega
    · have hq_ne2 : q ≠ 2 := by
        rintro rfl
        rcases heven with ⟨k, hkb⟩
        have h2_bm : 2 ∣ b ^ m := by
          rw [hbm_split, hkb]
          exact ⟨k * (k + k) ^ (m - 1), by ring⟩
        have h2_odd : 2 ∣ 2 * j + 1 := (Nat.dvd_add_right h2_bm).mp hq_term
        omega
      have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
      have hq_lt_p : q < p := by
        have hq_le : q ≤ j + 1 := Nat.le_of_dvd (by omega) hqj
        omega
      have hq_mem : q ∈ (Finset.range (b + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
      have hbm_q : b ^ m ≡ b [MOD q] := hmod.of_dvd (dvd_finset_prod_of_mem hq_mem)
      have hterm_q : b ^ m + (2 * j + 1) ≡ b + (2 * j + 1) [MOD q] := hbm_q.add_right _
      have hbj_dvd : q ∣ b + (2 * j + 1) := (hterm_q.dvd_iff (Nat.dvd_refl q)).mp hq_term
      have hbj_eq : b + (2 * j + 1) = (b - 1) + 2 * (j + 1) := by omega
      rw [hbj_eq] at hbj_dvd
      have hq_b1 : q ∣ b - 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqj 2)).mp hbj_dvd
      have hp_le_q : p ≤ q := hp.2 ⟨hq, hq_odd, hq_b1⟩
      omega
  · have hb_le : b ≤ 2 * j + 1 := not_lt.mp hlt_b
    let a₀ := 2 * j + 1 - b
    have ha₀_lt : a₀ < b := by omega
    have hrewrite : b ^ m + (2 * j + 1) = a₀ + b * (1 + b ^ (m - 1)) := by
      have h2j : 2 * j + 1 = a₀ + b := by omega
      rw [hbm_split, h2j]
      ring
    have h1_lt : 1 < b ^ (m - 1) := hbm1_gt1
    have hdig_inner : digitSum b (1 + b ^ (m - 1)) = 2 := by
      calc
        digitSum b (1 + b ^ (m - 1)) = digitSum b (1 + b ^ (m - 1) * 1) := by rw [mul_one]
        _ = digitSum b 1 + digitSum b 1 := digitSum_add_mul_pow (by omega) h1_lt
        _ = 2 := by rw [digitSum_one (by omega)]
    have hdig : digitSum b (b ^ m + (2 * j + 1)) = a₀ + 2 := by
      rw [hrewrite, digitSum_add_base_mul (by omega) ha₀_lt, hdig_inner]
    rw [hdig]
    have ha₀2_odd : Odd (a₀ + 2) := by
      rcases heven with ⟨k, hk⟩
      refine ⟨j + 1 - k, ?_⟩
      omega
    have ha₀2_lt_p : a₀ + 2 < p := by omega
    refine Nat.coprime_of_dvd fun q hq hq_dig hq_term ↦ ?_
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      rcases ha₀2_odd with ⟨u, hu⟩
      omega
    have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
    have hq_lt_p : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq_dig) ha₀2_lt_p
    have hq_mem : q ∈ (Finset.range (b + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hbm_q : b ^ m ≡ b [MOD q] := hmod.of_dvd (dvd_finset_prod_of_mem hq_mem)
    have hterm_q : b ^ m + (2 * j + 1) ≡ b + (2 * j + 1) [MOD q] := hbm_q.add_right _
    have hbj_dvd : q ∣ b + (2 * j + 1) := (hterm_q.dvd_iff (Nat.dvd_refl q)).mp hq_term
    have hbj_eq : b + (2 * j + 1) = (a₀ + 2) + 2 * (b - 1) := by omega
    rw [hbj_eq] at hbj_dvd
    have hq_2b1 : q ∣ 2 * (b - 1) := (Nat.dvd_add_right hq_dig).mp hbj_dvd
    rcases hq.dvd_mul.mp hq_2b1 with hq2 | hq_b1
    · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
    · have hp_le_q : p ≤ q := hp.2 ⟨hq, hq_odd, hq_b1⟩
      omega

private lemma isAntiNivenAP_two_odd_of_modEq {b p m : ℕ} (hb : 2 < b) (hodd : Odd b)
    (hp : IsLeast {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1} p) (hm : 2 ≤ m)
    (hmod : b ^ m ≡ b [MOD ∏ q ∈ (Finset.range (b + 1)).filter Nat.Prime, q]) :
    IsAntiNivenAP b (b ^ m + b - p) 2 (p - 1) := by
  have hp_prime : p.Prime := hp.1.1
  have hp_odd : Odd p := hp.1.2.1
  have hp_dvd : p ∣ b - 1 := hp.1.2.2
  have hp_ge3 : 3 ≤ p := by
    have hgt1 : 1 < p := hp_prime.one_lt
    rcases hp_odd with ⟨u, hu⟩
    omega
  have h2_dvd_b1 : 2 ∣ b - 1 := by
    rcases hodd with ⟨u, hu⟩
    exact ⟨u, by omega⟩
  have hcop_2p : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp_prime).mpr (by omega)
  have h2p_dvd : 2 * p ∣ b - 1 := hcop_2p.mul_dvd_of_dvd_of_dvd h2_dvd_b1 hp_dvd
  have h2p_le : 2 * p ≤ b - 1 := Nat.le_of_dvd (by omega) h2p_dvd
  have hbm_pos : 0 < b ^ m := Nat.pow_pos (by omega)
  have hbm1_gt1 : 1 < b ^ (m - 1) := Nat.one_lt_pow (by omega) (by omega)
  have hbm_split : b ^ m = b * b ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ']
  have hb_le_bm : b ≤ b ^ m := by
    calc
      b = b * 1 := (mul_one b).symm
      _ ≤ b * b ^ (m - 1) := Nat.mul_le_mul_left b (by omega)
      _ = b ^ m := hbm_split.symm
  rw [isAntiNivenAP_iff]
  refine ⟨by omega, by omega, by omega, fun k hk ↦ ?_⟩
  have hterm_eq : (b ^ m + b - p) + k * 2 = b ^ m + (b - p + 2 * k) := by omega
  rw [hterm_eq, isAntiNiven_iff]
  refine ⟨by omega, ?_⟩
  by_cases hrange1 : 2 * k ≤ p - 1
  · have hrem_lt_b : b - p + 2 * k < b := by omega
    have hrem_lt_bm : b - p + 2 * k < b ^ m := lt_of_lt_of_le hrem_lt_b hb_le_bm
    have hdig : digitSum b (b ^ m + (b - p + 2 * k)) = 1 + b - p + 2 * k := by
      calc
        digitSum b (b ^ m + (b - p + 2 * k)) =
            digitSum b (1 * b ^ m + (b - p + 2 * k)) := by rw [one_mul]
        _ = digitSum b 1 + digitSum b (b - p + 2 * k) :=
            digitSum_mul_pow_add (by omega) hrem_lt_bm
        _ = 1 + (b - p + 2 * k) := by
            rw [digitSum_one (by omega), digitSum_of_lt (by omega) hrem_lt_b]
        _ = 1 + b - p + 2 * k := by omega
    rw [hdig]
    have hdig_odd : Odd (1 + b - p + 2 * k) := by
      rcases hodd with ⟨u, hu⟩
      rcases hp_odd with ⟨v, hv⟩
      refine ⟨u - v + k, ?_⟩
      omega
    have hdig_le_b : 1 + b - p + 2 * k ≤ b := by omega
    refine Nat.coprime_of_dvd fun q hq hq_dig hq_term ↦ ?_
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      rcases hdig_odd with ⟨w, hw⟩
      omega
    have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
    have hq_le_b : q ≤ b := le_trans (Nat.le_of_dvd (by omega) hq_dig) hdig_le_b
    have hq_mem : q ∈ (Finset.range (b + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hbm_q : b ^ m ≡ b [MOD q] := hmod.of_dvd (dvd_finset_prod_of_mem hq_mem)
    have hterm_q : b ^ m + (b - p + 2 * k) ≡ b + (b - p + 2 * k) [MOD q] := hbm_q.add_right _
    have hsum_dvd : q ∣ b + (b - p + 2 * k) :=
      (hterm_q.dvd_iff (Nat.dvd_refl q)).mp hq_term
    by_cases htop : 2 * k = p - 1
    · have h1_eq : 2 * (1 + b - p + 2 * k) = b + (b - p + 2 * k) + 1 := by omega
      have h2dig_dvd : q ∣ 2 * (1 + b - p + 2 * k) := dvd_mul_of_dvd_right hq_dig 2
      rw [h1_eq] at h2dig_dvd
      have hq1 : q ∣ 1 := (Nat.dvd_add_right hsum_dvd).mp h2dig_dvd
      have hle1 : q ≤ 1 := Nat.le_of_dvd Nat.one_pos hq1
      have hgt1 : 1 < q := hq.one_lt
      omega
    · have h2k3_le_p : 2 * k + 3 ≤ p := by
        rcases hp_odd with ⟨v, hv⟩
        omega
      let c := p - 2 * k - 2
      have hc_pos : 0 < c := by omega
      have hc_lt_p : c < p := by omega
      have hlin : b + (b - p + 2 * k) = 2 * (1 + b - p + 2 * k) + c := by omega
      rw [hlin] at hsum_dvd
      have hq_c : q ∣ c := (Nat.dvd_add_right (dvd_mul_of_dvd_right hq_dig 2)).mp hsum_dvd
      have hq_lt_p : q < p := lt_of_le_of_lt (Nat.le_of_dvd hc_pos hq_c) hc_lt_p
      have hb1_eq : b - 1 = (1 + b - p + 2 * k) + c := by omega
      have hq_b1 : q ∣ b - 1 := hb1_eq ▸ dvd_add hq_dig hq_c
      have hp_le_q : p ≤ q := hp.2 ⟨hq, hq_odd, hq_b1⟩
      omega
  · have h2k_ge : p + 1 ≤ 2 * k := by
      rcases hp_odd with ⟨v, hv⟩
      omega
    let a₀ := 2 * k - p
    have ha₀_odd : Odd a₀ := by
      rcases hp_odd with ⟨v, hv⟩
      refine ⟨k - v - 1, ?_⟩
      omega
    have ha₀_lt_b : a₀ < b := by omega
    have hrewrite : b ^ m + (b - p + 2 * k) = a₀ + b * (1 + b ^ (m - 1)) := by
      have hbp : b - p + 2 * k = b + a₀ := by omega
      rw [hbm_split, hbp]
      ring
    have hdig_inner : digitSum b (1 + b ^ (m - 1)) = 2 := by
      calc
        digitSum b (1 + b ^ (m - 1)) = digitSum b (1 + b ^ (m - 1) * 1) := by rw [mul_one]
        _ = digitSum b 1 + digitSum b 1 := digitSum_add_mul_pow (by omega) hbm1_gt1
        _ = 2 := by rw [digitSum_one (by omega)]
    have hdig : digitSum b (b ^ m + (b - p + 2 * k)) = a₀ + 2 := by
      rw [hrewrite, digitSum_add_base_mul (by omega) ha₀_lt_b, hdig_inner]
    rw [hdig]
    have ha₀2_odd : Odd (a₀ + 2) := by
      rcases ha₀_odd with ⟨w, hw⟩
      exact ⟨w + 1, by omega⟩
    have ha₀2_lt_p : a₀ + 2 < p := by omega
    refine Nat.coprime_of_dvd fun q hq hq_dig hq_term ↦ ?_
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      rcases ha₀2_odd with ⟨w, hw⟩
      omega
    have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
    have hq_lt_p : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq_dig) ha₀2_lt_p
    have hq_mem : q ∈ (Finset.range (b + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hbm_q : b ^ m ≡ b [MOD q] := hmod.of_dvd (dvd_finset_prod_of_mem hq_mem)
    have hterm_q : b ^ m + (b - p + 2 * k) ≡ b + (b - p + 2 * k) [MOD q] := hbm_q.add_right _
    have hsum_dvd : q ∣ b + (b - p + 2 * k) :=
      (hterm_q.dvd_iff (Nat.dvd_refl q)).mp hq_term
    have hlin : b + (b - p + 2 * k) = (a₀ + 2) + 2 * (b - 1) := by omega
    rw [hlin] at hsum_dvd
    have hq_2b1 : q ∣ 2 * (b - 1) := (Nat.dvd_add_right hq_dig).mp hsum_dvd
    rcases hq.dvd_mul.mp hq_2b1 with hq2 | hq_b1
    · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
    · have hp_le_q : p ≤ q := hp.2 ⟨hq, hq_odd, hq_b1⟩
      omega

/-- For any integer $b > 2$ with $b \ne 2^r + 1$ ($r \in \mathbb{N}$), if $p$ is the least odd
prime dividing $b - 1$, then there exist infinitely many starting integers $n$ such that
$\{n + 2 j : 0 \le j < p - 1\}$ is a $b$-anti-Niven $2$-AP of length $p - 1$. -/
theorem infinite_isAntiNivenAP_two {b p : ℕ} (hb : 2 < b) (hpow : ∀ r : ℕ, b ≠ 2 ^ r + 1)
    (hp : IsLeast {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1} p) :
    {n : ℕ | IsAntiNivenAP b n 2 (p - 1)}.Infinite := by
  obtain ⟨p₀, hp₀⟩ := exists_isLeast_odd_prime_dvd_sub_one hb hpow
  have hp_eq : p₀ = p := hp₀.unique hp
  subst hp_eq
  let Q := (Finset.range (b + 1)).filter Nat.Prime
  have hQ : ∀ q ∈ Q, q.Prime := fun _ hq ↦ (Finset.mem_filter.mp hq).2
  have hinf := infinite_two_le_pow_modEq_self_prod_primes (b := b) (by omega) hQ
  rcases Nat.even_or_odd b with heven | hodd
  · refine Set.infinite_of_injOn_mapsTo (f := fun m : ℕ ↦ b ^ m + 1) ?_ ?_ hinf
    · intro x _ y _ hxy
      exact Nat.pow_right_injective (by omega) (Nat.add_right_cancel hxy)
    · rintro m ⟨hm2, hmod⟩
      exact isAntiNivenAP_two_even_of_modEq hb heven hp₀ hm2 hmod
  · have hp_le_b : p₀ ≤ b := le_trans (Nat.le_of_dvd (by omega) hp₀.1.2.2) (by omega)
    refine Set.infinite_of_injOn_mapsTo (f := fun m : ℕ ↦ b ^ m + b - p₀) ?_ ?_ hinf
    · intro x _ y _ hxy
      have hx_eq : b ^ x + b - p₀ = b ^ x + (b - p₀) := Nat.add_sub_assoc hp_le_b (b ^ x)
      have hy_eq : b ^ y + b - p₀ = b ^ y + (b - p₀) := Nat.add_sub_assoc hp_le_b (b ^ y)
      have hxy' : b ^ x + (b - p₀) = b ^ y + (b - p₀) := hx_eq.symm.trans (hxy.trans hy_eq)
      exact Nat.pow_right_injective (by omega) (Nat.add_right_cancel hxy')
    · rintro m ⟨hm2, hmod⟩
      exact isAntiNivenAP_two_odd_of_modEq hb hodd hp₀ hm2 hmod

/-- For any integer $b > 2$ with $b \ne 2^r + 1$ ($r \in \mathbb{N}$), if $p$ is the least odd
prime dividing $b - 1$, then the supremum of lengths of $b$-anti-Niven $2$-APs equals $p - 1$. -/
theorem maxAntiNivenAPLength_two {b p : ℕ} (hb : 2 < b) (hpow : ∀ r : ℕ, b ≠ 2 ^ r + 1)
    (hp : IsLeast {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1} p) :
    maxAntiNivenAPLength b 2 = (p - 1 : ℕ) := by
  obtain ⟨n, hn⟩ := (infinite_isAntiNivenAP_two hb hpow hp).nonempty
  refine maxAntiNivenAPLength_eq_coe_of_exists_and_le ⟨n, hn⟩ fun n' t' hap ↦ ?_
  have hp_not_dvd : ¬ p ∣ 2 := by
    intro hdvd
    have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.1.1 Nat.prime_two).mp hdvd
    rcases hp.1.2.1 with ⟨u, hu⟩
    omega
  exact isAntiNivenAP_length_le_pred_of_prime hb (by omega) hp.1.1 hp.1.2.2 hp_not_dvd hap

/-- For any integer $b > 2$ with $b \ne 2^r + 1$ ($r \in \mathbb{N}$), if $p$ is the least odd
prime dividing $b - 1$, then $p - 1$ is the greatest length of a $b$-anti-Niven $2$-AP. -/
theorem isGreatest_isAntiNivenAP_two {b p : ℕ} (hb : 2 < b) (hpow : ∀ r : ℕ, b ≠ 2 ^ r + 1)
    (hp : IsLeast {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1} p) :
    IsGreatest {t : ℕ | ∃ n, IsAntiNivenAP b n 2 t} (p - 1) := by
  have hp_gt1 : 1 < p := hp.1.1.one_lt
  exact (maxAntiNivenAPLength_eq_coe_iff_isGreatest (by omega)).mp
    (maxAntiNivenAPLength_two hb hpow hp)

/-- Combined maximum-length and infinitude theorem for $b$-anti-Niven $2$-APs ($b > 2$,
$b \ne 2^r + 1$): when $p$ is the least odd prime dividing $b - 1$, the maximum length of a
$b$-anti-Niven $2$-AP is $p - 1$ and infinitely many such progressions of length $p - 1$ exist. -/
theorem maxAntiNivenAPLength_two_and_infinite {b p : ℕ} (hb : 2 < b)
    (hpow : ∀ r : ℕ, b ≠ 2 ^ r + 1)
    (hp : IsLeast {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ b - 1} p) :
    maxAntiNivenAPLength b 2 = (p - 1 : ℕ) ∧
      {n : ℕ | IsAntiNivenAP b n 2 (p - 1)}.Infinite :=
  ⟨maxAntiNivenAPLength_two hb hpow hp, infinite_isAntiNivenAP_two hb hpow hp⟩

/-! ### 3. Improved upper bound for even $b \ge 6$ and odd $3 \le d \le b / 2$ -/

private lemma odd_digitSum_of_even_rem_isAntiNiven {b a r : ℕ} (hb : 2 ≤ b) (heven : Even b)
    (hr : r < b) (hr_even : Even r) (han : IsAntiNiven b (a * b + r)) :
    Odd (digitSum b a) := by
  rw [isAntiNiven_iff, digitSum_base_mul_add hb hr] at han
  have hcop := han.2
  have heven_term : 2 ∣ a * b + r := by
    rcases heven with ⟨kb, hkb⟩
    rcases hr_even with ⟨kr, hkr⟩
    exact ⟨a * kb + kr, by rw [hkb, hkr]; ring⟩
  rcases Nat.even_or_odd (digitSum b a) with hdig_even | hdig_odd
  · exfalso
    have heven_dig : 2 ∣ digitSum b a + r := by
      rcases hdig_even with ⟨kd, hkd⟩
      rcases hr_even with ⟨kr, hkr⟩
      exact ⟨kd + kr, by omega⟩
    have hdvd1 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd heven_dig heven_term
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd1) (by omega)
  · exact hdig_odd

private lemma odd_digitSum_of_two_terms_in_block {b d n t a j : ℕ} (hb : 2 ≤ b) (heven : Even b)
    (hodd : Odd d) (hap : IsAntiNivenAP b n d t) (hj1 : j + 1 < t)
    (hlo : a * b ≤ n + j * d) (hhi : n + (j + 1) * d ≤ a * b + b - 1) :
    Odd (digitSum b a) := by
  rw [isAntiNivenAP_iff] at hap
  let a₀ := n + j * d - a * b
  have hstep : (j + 1) * d = j * d + d := Nat.succ_mul j d
  rcases Nat.even_or_odd a₀ with ha₀_even | ha₀_odd
  · have ha₀_lt : a₀ < b := by omega
    have hterm_eq : n + j * d = a * b + a₀ := by omega
    have han : IsAntiNiven b (a * b + a₀) := hterm_eq ▸ hap.2.2.2 j (by omega)
    exact odd_digitSum_of_even_rem_isAntiNiven hb heven ha₀_lt ha₀_even han
  · have ha₀d_lt : a₀ + d < b := by omega
    have hterm_eq : n + (j + 1) * d = a * b + (a₀ + d) := by omega
    have han : IsAntiNiven b (a * b + (a₀ + d)) := hterm_eq ▸ hap.2.2.2 (j + 1) hj1
    exact odd_digitSum_of_even_rem_isAntiNiven hb heven ha₀d_lt (ha₀_odd.add_odd hodd) han

/-- For every even integer $b \ge 6$ and every odd integer $3 \le d \le b / 2$, any $b$-anti-Niven
$d$-AP has length at most $\lceil 2 b / d \rceil + 2$. -/
theorem isAntiNivenAP_length_le_ceil_add_two {b d n t : ℕ} (hb : 6 ≤ b) (heven : Even b)
    (hd3 : 3 ≤ d) (hd_le : d ≤ b / 2) (hodd : Odd d) (hap : IsAntiNivenAP b n d t) :
    t ≤ ⌈(2 * (b : ℚ)) / (d : ℚ)⌉₊ + 2 := by
  by_contra hgt
  let C := ⌈(2 * (b : ℚ)) / (d : ℚ)⌉₊
  have ht_ge : C + 3 ≤ t := by omega
  have h2d_le_b : 2 * d ≤ b := by omega
  have h2b_le_Cd : 2 * b ≤ C * d := by
    have hd_pos_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
    have hceil_q : (2 * (b : ℚ)) / (d : ℚ) ≤ (C : ℚ) := Nat.le_ceil _
    have hmul_q : 2 * (b : ℚ) ≤ (C : ℚ) * (d : ℚ) := (div_le_iff₀ hd_pos_q).mp hceil_q
    exact_mod_cast hmul_q
  let a := (n + d) / b
  have ha_lo : a * b ≤ n + 1 * d := by
    rw [one_mul]
    exact Nat.div_mul_le_self (n + d) b
  have ha_hi : n + 1 * d ≤ a * b + b - 1 := by
    have hlt : n + d < b * (a + 1) := Nat.lt_mul_div_succ (n + d) (by omega)
    have hmul : b * (a + 1) = a * b + b := by ring
    omega
  have hC1_ge : (a + 2) * b ≤ n + (C + 1) * d := by
    have hstep : (C + 1) * d = 1 * d + C * d := by ring
    have hmul : (a + 2) * b = a * b + 2 * b := by ring
    omega
  have hodd_a : Odd (digitSum b a) := by
    by_cases hn_ge : a * b ≤ n
    · exact odd_digitSum_of_two_terms_in_block (by omega) heven hodd hap (j := 0)
        (by omega) (by simpa using hn_ge) ha_hi
    · have hn2_hi : n + 2 * d ≤ a * b + b - 1 := by omega
      exact odd_digitSum_of_two_terms_in_block (by omega) heven hodd hap (j := 1)
        (by omega) ha_lo hn2_hi
  have hodd_shift : ∀ k : ℕ, k = 1 ∨ k = 2 → Odd (digitSum b (a + k)) := by
    intro k hk
    have hne : {i : ℕ | (a + k) * b ≤ n + i * d}.Nonempty :=
      ⟨C + 1, le_trans (Nat.mul_le_mul_right b (by omega)) hC1_ge⟩
    let i := sInf {i : ℕ | (a + k) * b ≤ n + i * d}
    have hi_mem : (a + k) * b ≤ n + i * d := Nat.sInf_mem hne
    have hi_le_C1 : i ≤ C + 1 :=
      Nat.sInf_le (le_trans (Nat.mul_le_mul_right b (by omega)) hC1_ge)
    have hi_ge2 : 2 ≤ i := by
      by_contra hlt2
      have hi_le1 : i ≤ 1 := by omega
      have hni_le : n + i * d ≤ n + 1 * d :=
        Nat.add_le_add_left (Nat.mul_le_mul_right d hi_le1) n
      have hak_ge : (a + 1) * b ≤ (a + k) * b := Nat.mul_le_mul_right b (by omega)
      have ha1_eq : (a + 1) * b = a * b + b := by ring
      omega
    have hprev_not : ¬ (a + k) * b ≤ n + (i - 1) * d := fun hprev ↦ by
      have hle : i ≤ i - 1 := Nat.sInf_le hprev
      omega
    have hi1_hi : n + (i + 1) * d ≤ (a + k) * b + b - 1 := by
      have hprev_lt : n + (i - 1) * d < (a + k) * b := not_le.mp hprev_not
      have hstep : (i + 1) * d = (i - 1) * d + 2 * d := by
        have hi_eq : i + 1 = (i - 1) + 2 := by omega
        rw [hi_eq, add_mul]
      omega
    exact odd_digitSum_of_two_terms_in_block (by omega) heven hodd hap (j := i)
      (by omega) hi_mem hi1_hi
  exact not_all_three_digitSum_odd (by omega) a
    ⟨hodd_a, hodd_shift 1 (Or.inl rfl), hodd_shift 2 (Or.inr rfl)⟩

/-- Supremum form of the even-base odd-step length bound: for every even integer $b \ge 6$ and
every odd integer $3 \le d \le b / 2$, `maxAntiNivenAPLength b d` is at most
$\lceil 2 b / d \rceil + 2$. -/
theorem maxAntiNivenAPLength_le_ceil_add_two {b d : ℕ} (hb : 6 ≤ b) (heven : Even b)
    (hd3 : 3 ≤ d) (hd_le : d ≤ b / 2) (hodd : Odd d) :
    maxAntiNivenAPLength b d ≤ (⌈(2 * (b : ℚ)) / (d : ℚ)⌉₊ + 2 : ℕ) :=
  maxAntiNivenAPLength_le_coe_iff.mpr fun _ _ hap ↦
    isAntiNivenAP_length_le_ceil_add_two hb heven hd3 hd_le hodd hap

/-- Whenever $b > 15$ is even and $d \ge 3$ is odd, the bound $\lceil 2 b / d \rceil + 2$ is
strictly smaller than the prime-divisor bound $b - 2$ attained when $b - 1$ is an odd prime. -/
theorem ceil_two_mul_div_add_two_lt_sub_two {b d : ℕ} (hb : 15 < b) (heven : Even b)
    (hd3 : 3 ≤ d) (hodd : Odd d) :
    ⌈(2 * (b : ℚ)) / (d : ℚ)⌉₊ + 2 < b - 2 := by
  rcases heven with ⟨k, rfl⟩
  rcases hodd with ⟨u, rfl⟩
  have hk8 : 8 ≤ k := by omega
  have hu1 : 1 ≤ u := by omega
  have hceil_le : ⌈(2 * ((k + k : ℕ) : ℚ)) / ((2 * u + 1 : ℕ) : ℚ)⌉₊ ≤ (k + k) - 5 := by
    rw [Nat.ceil_le]
    have hd_pos : (0 : ℚ) < ((2 * u + 1 : ℕ) : ℚ) := by positivity
    rw [div_le_iff₀ hd_pos]
    have hnat : 2 * (k + k) ≤ ((k + k) - 5) * (2 * u + 1) := by
      calc
        2 * (k + k) ≤ ((k + k) - 5) * 3 := by omega
        _ ≤ ((k + k) - 5) * (2 * u + 1) :=
          Nat.mul_le_mul_left ((k + k) - 5) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hu1))
    exact_mod_cast hnat
  omega

end Papers.arxiv_2308_05228

end
