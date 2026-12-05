module

public import PaperLib.NumberTheory.ExponentialEquation.YuanHan

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_12094.PowerMinusOne

/-!
# Prime-Power Bases in the Ternary Exponential Equation $(ak)^x + (bk)^y = ((a + b)k)^z$

This module formalizes Lemma 13, Section 3, Theorem 2, Corollary 3, and the abstract's
$\min\{a, b\} > 2$ uniqueness result from M. Le and G. Soydan, *On the Ternary Purely Exponential
Diophantine Equation $(ak)^x + (bk)^y = ((a + b)k)^z$ with Prime Powers $a$ and $b$*
(`arXiv:2308.12094v1`, *Journal of Integer Sequences*, 2023).

## Foundational scope and dependencies

All theorems in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). In Section 3, the paper's two appeals to Mihăilescu's theorem
(Lemma 5) are replaced by elementary arguments: Birkhoff–Vandiver lifting-the-exponent in Subcase
(iii)-1 (ruling out $X^u - 1 = B^n$ for $X > 2$, $u > 1$, and odd prime $B$), and a direct size
comparison on $q^t (p^r)^x = (q^t + 1)^z - 1$ in Case (ii) and Subcase (iii)-5.

## Main declarations

- `Papers.arxiv_2308_12094.pow_eq_and_add_one_eq_of_isPrimePow_of_isTernaryExpSol`: prime-power
  specialization of Sun–Tang radical splitting showing $b^y = k^{z - y}$ and
  $a^x k^{x - z} + 1 = (a + b)^z$ when $y < z < x$ and $b$ is a prime power.
- `Papers.arxiv_2308_12094.not_isTernaryExpSol_two_pow_odd_prime_pow`: impossibility of solutions
  with $y < z < x$ for $(a, b) = (2^r, p^s)$ with $r > 1$ and odd prime $p$.
- `Papers.arxiv_2308_12094.not_isTernaryExpSol_odd_prime_pow_two_pow`: impossibility of solutions
  with $y < z < x$ for $(a, b) = (p^r, 2^s)$ with $s > 1$ and odd prime $p$.
- `Papers.arxiv_2308_12094.not_isTernaryExpSol_odd_prime_pow_odd_prime_pow`: impossibility of
  solutions with $y < z < x$ for $(a, b) = (p^r, q^s)$ with distinct odd primes $p, q$.
- `Papers.arxiv_2308_12094.not_isTernaryExpSol_of_prime_pow_cases`: combined impossibility of
  solutions with $y < z < x$ across all three prime-power base families.
- `Papers.arxiv_2308_12094.yuanHanConjectureFor_of_isPrimePow_of_two_lt`,
  `Papers.arxiv_2308_12094.eq_one_of_isTernaryExpSol_of_isPrimePow`: absence of exceptional
  solutions and uniqueness of $(x, y, z) = (1, 1, 1)$ for coprime prime powers $a, b$ with
  $\min\{a, b\} > 2$ and $k > 1$.
- `Papers.arxiv_2308_12094.yuanHanConjectureFor_of_isPrimePow`: verification of
  `Nat.YuanHanConjectureFor a b k` for coprime prime powers $a, b$ with $\min\{a, b\} > 3$ and
  $k > 1$.
- `Papers.arxiv_2308_12094.yuanHanConjectureFor_four_nine`,
  `Papers.arxiv_2308_12094.yuanHanConjectureFor_five_eight`,
  `Papers.arxiv_2308_12094.yuanHanConjectureFor_three_five`,
  `Papers.arxiv_2308_12094.yuanHanConjectureFor_five_seven`,
  `Papers.arxiv_2308_12094.isExceptionalTernaryExpSol_four_four_two`: concrete intended-domain
  witnesses and sharpness of `a.Coprime b`.

## Source correspondence

- `main.tex` (`arXiv:2308.12094v1`):
  - Abstract (line 80): `Papers.arxiv_2308_12094.yuanHanConjectureFor_of_isPrimePow_of_two_lt`,
    `Papers.arxiv_2308_12094.eq_one_of_isTernaryExpSol_of_isPrimePow`.
  - Section 1, Theorem 2 (lines 103–111):
    `Papers.arxiv_2308_12094.not_isTernaryExpSol_of_prime_pow_cases`.
  - Section 1, Corollary 3 (lines 113–115):
    `Papers.arxiv_2308_12094.yuanHanConjectureFor_of_isPrimePow`.
  - Section 2, Lemma 13 (lines 352–357):
    `Papers.arxiv_2308_12094.pow_eq_and_add_one_eq_of_isPrimePow_of_isTernaryExpSol`.
  - Section 3.1, Case (i) (lines 364–426):
    `Papers.arxiv_2308_12094.not_isTernaryExpSol_two_pow_odd_prime_pow`.
  - Section 3.2, Case (ii) (lines 430–544):
    `Papers.arxiv_2308_12094.not_isTernaryExpSol_odd_prime_pow_two_pow`.
  - Section 3.3, Case (iii) (lines 547–753):
    `Papers.arxiv_2308_12094.not_isTernaryExpSol_odd_prime_pow_odd_prime_pow`.
-/

public section

namespace Papers.arxiv_2308_12094

section PrimePowerSplit

/-- If $k > 1$, $\gcd(a, b) = 1$, $a > 1$, $b$ is a prime power, and $(x, y, z)$ is a positive
integer solution to $(ak)^x + (bk)^y = ((a + b)k)^z$ with $y < z < x$, then $b^y = k^{z - y}$ and
$a^x k^{x - z} + 1 = (a + b)^z$. -/
theorem pow_eq_and_add_one_eq_of_isPrimePow_of_isTernaryExpSol {a b k x y z : ℕ}
    (hk : 1 < k) (hcop : a.Coprime b) (ha : 1 < a) (hb : IsPrimePow b)
    (hsol : Nat.IsTernaryExpSol a b k x y z) (hyz : y < z) (hzx : z < x) :
    b ^ y = k ^ (z - y) ∧ a ^ x * k ^ (x - z) + 1 = (a + b) ^ z := by
  obtain ⟨_, b₁, b₂, _, _, hb_mul, hb₁_gt, hb_cop, hb₁_pow, heq⟩ :=
    Nat.radical_dvd_and_exists_split_of_isTernaryExpSol hk hcop ha hb.one_lt hsol hyz hzx
  obtain ⟨q, n, hq, _, rfl⟩ := (isPrimePow_nat_iff b).mp hb
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp ⟨b₂, hb_mul⟩
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp ⟨q ^ i, hb_mul.trans (mul_comm _ _)⟩
  have hi_pos : 0 < i := by rcases Nat.eq_zero_or_pos i with rfl | hi <;> [simp at hb₁_gt; exact hi]
  have hj0 : j = 0 := by
    by_contra hj_ne
    exact hq.not_dvd_one (hb_cop.gcd_eq_one ▸ Nat.dvd_gcd
      (dvd_pow_self q hi_pos.ne') (dvd_pow_self q hj_ne))
  subst hj0
  simp only [pow_zero, mul_one, one_pow] at hb_mul heq
  exact ⟨hb_mul ▸ hb₁_pow, heq⟩

end PrimePowerSplit

section Helpers

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le
  obtain ⟨u, rfl⟩ := hp_odd
  omega

private lemma exists_pow_of_prime_pow_eq_pow {q m k e : ℕ} (hq : q.Prime) (hk : 1 < k)
    (he : 0 < e) (heq : q ^ m = k ^ e) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ k = q ^ k₀ ∧ m = k₀ * e := by
  obtain ⟨k₀, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp (heq ▸ dvd_pow_self k he.ne')
  have hk₀_pos : 0 < k₀ := by rcases Nat.eq_zero_or_pos k₀ with rfl | h <;> [simp at hk; exact h]
  rw [← pow_mul] at heq
  exact ⟨k₀, hk₀_pos, rfl, Nat.pow_right_injective hq.one_lt heq⟩

private lemma exists_pow_sub_one_of_isTernaryExpSol {p q r s k x y z : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 1 < k) (hyz : y < z) (hzx : z < x)
    (hsol : Nat.IsTernaryExpSol (p ^ r) (q ^ s) k x y z) :
    0 < y ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ k = q ^ k₀ ∧ s * y = k₀ * (z - y) ∧
      (p ^ r + q ^ s) ^ z - 1 = p ^ (r * x) * q ^ (k₀ * (x - z)) := by
  obtain ⟨_, hy, _, _⟩ := (Nat.isTernaryExpSol_iff _ _ _ _ _ _).mp hsol
  have hcop : (p ^ r).Coprime (q ^ s) := ((Nat.coprime_primes hp hq).mpr hpq).pow r s
  have ha : 1 < p ^ r := Nat.one_lt_pow hr.ne' hp.one_lt
  have hb : IsPrimePow (q ^ s) := hq.isPrimePow.pow hs.ne'
  obtain ⟨hby, hadd⟩ :=
    pow_eq_and_add_one_eq_of_isPrimePow_of_isTernaryExpSol hk hcop ha hb hsol hyz hzx
  rw [← pow_mul] at hby hadd
  obtain ⟨k₀, hk₀_pos, rfl, hsy⟩ :=
    exists_pow_of_prime_pow_eq_pow hq hk (Nat.sub_pos_of_lt hyz) hby
  rw [← pow_mul] at hadd
  exact ⟨hy, k₀, hk₀_pos, rfl, hsy, by omega⟩

private lemma exists_factor_of_prime_z {s y z x k₀ t : ℕ} (hs : 0 < s) (hy : 0 < y)
    (hyz : y < z) (hz : z.Prime) (hsy : s * y = k₀ * (z - y)) (ht : t = k₀ * (x - z)) :
    y.Coprime (z - y) ∧
      ∃ s₁ : ℕ, 0 < s₁ ∧ s = (z - y) * s₁ ∧ k₀ = s₁ * y ∧ t = s₁ * y * (x - z) := by
  have hcop : y.Coprime (z - y) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd_y := Nat.gcd_dvd_left y (z - y)
    have hd_z : Nat.gcd y (z - y) ∣ z := by
      simpa [Nat.add_sub_of_le hyz.le] using Nat.dvd_add hd_y (Nat.gcd_dvd_right y (z - y))
    rcases (Nat.dvd_prime hz).mp hd_z with h1 | hz_eq
    · exact h1
    · exfalso
      have hle := Nat.le_of_dvd hy (hz_eq ▸ hd_y)
      omega
  have hzy_dvd_s : z - y ∣ s :=
    hcop.symm.dvd_of_dvd_mul_left ⟨k₀, by rw [mul_comm y s, hsy, mul_comm]⟩
  obtain ⟨s₁, hs_eq⟩ := hzy_dvd_s
  have hs₁_pos : 0 < s₁ := by
    rcases Nat.eq_zero_or_pos s₁ with rfl | hpos <;> [simp [hs_eq] at hs; exact hpos]
  have hk₀_eq : k₀ = s₁ * y :=
    Nat.mul_left_cancel (Nat.sub_pos_of_lt hyz) (by rw [mul_comm _ k₀, ← hsy, hs_eq, mul_assoc])
  exact ⟨hcop, s₁, hs₁_pos, hs_eq, hk₀_eq, by rw [ht, hk₀_eq]⟩

private lemma geomSum_add_modEq (A B z : ℕ) :
    (∑ i ∈ Finset.range z, (A + B) ^ i) ≡ (∑ i ∈ Finset.range z, A ^ i) [MOD B] := by
  induction z with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hmod : A + B ≡ A [MOD B] := Nat.add_mod_right A B
    exact ih.add (hmod.pow n)

private lemma not_repunit_eq_mul_prime_pow_of_add_sub_one {A q s z c t P : ℕ}
    (hA : 3 ≤ A) (hq : 1 < q) (hz : 3 ≤ z) (hc : c ≤ A) (hP : A ^ z ≤ P)
    (hAB : A + q ^ s - 1 = P)
    (hrep : ((A + q ^ s) ^ z - 1) / (A + q ^ s - 1) = c * q ^ t) : False := by
  set B := q ^ s
  have hB_pos : 1 ≤ B := Nat.one_le_pow s q (by omega)
  rcases le_or_gt s t with hst | hts
  · have hB_dvd_rep : B ∣ ((A + B) ^ z - 1) / (A + B - 1) :=
      hrep ▸ dvd_mul_of_dvd_right (Nat.pow_dvd_pow q hst) c
    have hmod : ((A + B) ^ z - 1) / (A + B - 1) ≡ (A ^ z - 1) / (A - 1) [MOD B] := by
      rw [← Nat.geomSum_eq_pow_sub_one_div (by omega) z,
        ← Nat.geomSum_eq_pow_sub_one_div (by omega) z]
      exact geomSum_add_modEq A B z
    have hB_dvd_Az : B ∣ (A ^ z - 1) / (A - 1) :=
      Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hB_dvd_rep))
    have hB_le : B ≤ (A ^ z - 1) / (A - 1) :=
      Nat.le_of_dvd (Nat.pow_sub_one_div_pos (by omega) (by omega)) hB_dvd_Az
    have h2B_le : 2 * B ≤ A ^ z - 1 := by
      rw [← Nat.mul_pow_sub_one_div (by omega : 1 < A) z]
      exact le_trans (Nat.mul_le_mul_right B (by omega)) (Nat.mul_le_mul_left _ hB_le)
    have h9A : 9 * A ≤ A ^ z := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by omega) hz)
      rw [show A ^ 3 = A ^ 2 * A by ring]
      exact Nat.mul_le_mul_right A (by nlinarith)
    omega
  · have hqt_le : q ^ t ≤ B := Nat.pow_le_pow_right (by omega) hts.le
    have hct_le : c * q ^ t ≤ A * B := Nat.mul_le_mul hc hqt_le
    have hsum_ge : 1 + (A + B) + (A + B) ^ 2 ≤ ((A + B) ^ z - 1) / (A + B - 1) := by
      rw [← Nat.geomSum_eq_pow_sub_one_div (by omega) z]
      have hsub := Finset.sum_le_sum_of_subset (f := fun i ↦ (A + B) ^ i) (Finset.range_mono hz)
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one] using hsub
    have hsq_gt : A * B < (A + B) ^ 2 := by nlinarith
    omega

private lemma not_pow_sub_one_eq_odd_prime_pow {X l p n : ℕ} (hX : 2 < X) (hl : 1 < l)
    (hp : p.Prime) (hp_odd : Odd p) (heq : X ^ l - 1 = p ^ n) : False := by
  have hdiv_eq : (X - 1) * ((X ^ l - 1) / (X - 1)) = p ^ n := by
    rw [Nat.mul_pow_sub_one_div (by omega) l, heq]
  have hX1_dvd : X - 1 ∣ p ^ n := ⟨_, hdiv_eq.symm⟩
  have hrep_dvd : (X ^ l - 1) / (X - 1) ∣ p ^ n := ⟨_, by rw [← hdiv_eq, mul_comm]⟩
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hX1_dvd
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hrep_dvd
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | hap
    · simp at ha; omega
    · exact hap
  have hp_dvd_X1 : p ∣ X - 1 := ha ▸ dvd_pow_self p ha_pos.ne'
  have hX1_mod : X ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hp_dvd_X1).symm
  have hval := Nat.padicValNat_pow_sub_one_div_of_modEq_one (by omega : 1 < X) (by omega : 0 < l)
    hp hp_odd hX1_mod
  rw [hb] at hval
  have : Fact p.Prime := ⟨hp⟩
  have hpb_dvd_l : p ^ b ∣ l := by
    rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow, Nat.padicValNat_def] at hval
    rw [hval]
    exact pow_multiplicity_dvd p l
  have hle : (X ^ l - 1) / (X - 1) ≤ l := hb ▸ Nat.le_of_dvd (by omega : 0 < l) hpb_dvd_l
  have hlt := Nat.lt_pow_sub_one_div (by omega : 1 < X) hl
  omega

private lemma not_prime_z_repunit_eq_prime_pow {p q r s x y z k₀ t : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hy : 0 < y) (hyz : y < z) (hzx : z < x)
    (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hz : z.Prime)
    (hsy : s * y = k₀ * (z - y)) (ht : t = k₀ * (x - z))
    (hX_sub : p ^ r + q ^ s - 1 = q ^ t)
    (hrep : ((p ^ r + q ^ s) ^ z - 1) / (p ^ r + q ^ s - 1) = p ^ (r * x)) : False := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hp_odd
  have hpr3 : 3 ≤ p ^ r := le_trans hp3 (Nat.le_self_pow hr.ne' p)
  have hqs2 : 2 ≤ q ^ s := le_trans hq.two_le (Nat.le_self_pow hs.ne' q)
  have hst : s < t := by
    by_contra hle
    have hqt_le : q ^ t ≤ q ^ s := Nat.pow_le_pow_right hq.pos (by omega)
    omega
  obtain ⟨_, s₁, hs₁_pos, hs_eq, _, ht_eq⟩ :=
    exists_factor_of_prime_z hs hy hyz hz hsy ht
  have ht_ge_zy : z - y + 1 ≤ t := by
    have : z - y ≤ s := by
      rw [hs_eq]
      exact Nat.le_mul_of_pos_right (z - y) hs₁_pos
    omega
  have ht_ge_y : y ≤ t := by
    rw [ht_eq]
    calc
      y = 1 * y * 1 := by ring
      _ ≤ s₁ * y * (x - z) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right y hs₁_pos) (Nat.sub_pos_of_lt hzx)
  have h2t_ge : z + 1 ≤ 2 * t := by omega
  have h2qs_le : 2 * q ^ s ≤ q ^ t := by
    calc
      2 * q ^ s ≤ q * q ^ s := Nat.mul_le_mul_right _ hq.two_le
      _ = q ^ (s + 1) := (_root_.pow_succ' q s).symm
      _ ≤ q ^ t := Nat.pow_le_pow_right hq.pos hst
  have hX_eq : p ^ r + q ^ s = q ^ t + 1 := by omega
  have hqt1_lt : q ^ t + 1 < 2 * p ^ r := by omega
  have hmul : q ^ t * (p ^ r) ^ x = (q ^ t + 1) ^ z - 1 := by
    have h := Nat.mul_pow_sub_one_div (by omega : 1 < p ^ r + q ^ s) z
    rw [hrep, hX_sub, hX_eq, pow_mul] at h
    exact h
  have hlt_pow : q ^ t * (p ^ r) ^ x < 2 ^ z * (p ^ r) ^ z := by
    have h1 : (q ^ t + 1) ^ z - 1 < (q ^ t + 1) ^ z :=
      Nat.sub_lt (Nat.pow_pos (by omega)) zero_lt_one
    have h2 : (q ^ t + 1) ^ z < (2 * p ^ r) ^ z := Nat.pow_lt_pow_left hqt1_lt hz.ne_zero
    rw [mul_pow] at h2
    omega
  have hlt_rem : q ^ t * (p ^ r) ^ (x - z) < 2 ^ z := by
    have hsplit : (p ^ r) ^ x = (p ^ r) ^ z * (p ^ r) ^ (x - z) := by
      rw [← pow_add, Nat.add_sub_of_le hzx.le]
    rw [hsplit, mul_left_comm] at hlt_pow
    rw [mul_comm (2 ^ z)] at hlt_pow
    exact Nat.lt_of_mul_lt_mul_left hlt_pow
  have hlt_one : q ^ t * p ^ r < 2 ^ z :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.sub_ne_zero_of_lt hzx) (p ^ r)))
      hlt_rem
  have h2pow_lt : 2 ^ (2 * t) < 2 ^ (z + 1) := by
    have h2t_le : 2 ^ t ≤ q ^ t := Nat.pow_le_pow_left hq.two_le t
    have hqt_pos : 0 < q ^ t := Nat.pow_pos hq.pos
    calc
      2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
      _ ≤ q ^ t * q ^ t := Nat.mul_le_mul h2t_le h2t_le
      _ < q ^ t * (2 * p ^ r) := Nat.mul_lt_mul_of_pos_left (by omega) hqt_pos
      _ = 2 * (q ^ t * p ^ r) := by ring
      _ < 2 * 2 ^ z := Nat.mul_lt_mul_of_pos_left hlt_one zero_lt_two
      _ = 2 ^ (z + 1) := (_root_.pow_succ' 2 z).symm
  have h2t_lt : 2 * t < z + 1 := by
    by_contra hle
    have := Nat.pow_le_pow_right zero_lt_two (show z + 1 ≤ 2 * t by omega)
    omega
  omega

private lemma not_subcase_iii_3 {p q r s x y k₀ t : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hy : 0 < y) (hyq : y < q)
    (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hq_odd : Odd q)
    (hsy : s * y = k₀ * (q - y)) (ht : t = k₀ * (x - q)) (ht1 : 1 < t)
    (hX_sub : p ^ r + q ^ s - 1 = q ^ (t - 1))
    (hrep : ((p ^ r + q ^ s) ^ q - 1) / (p ^ r + q ^ s - 1) = p ^ (r * x) * q) : False := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hp_odd
  have hq3 : 3 ≤ q := odd_prime_ge_three hq hq_odd
  have hpr3 : 3 ≤ p ^ r := le_trans hp3 (Nat.le_self_pow hr.ne' p)
  have hs_lt : s < t - 1 := by
    by_contra hle
    have hqt_le : q ^ (t - 1) ≤ q ^ s := Nat.pow_le_pow_right hq.pos (by omega)
    omega
  have ht3 : 3 ≤ t := by omega
  set X := p ^ r + q ^ s
  have hXq_eq : (q ^ (t - 1) + 1) ^ q = 1 + q ^ t + (p ^ (r * x) - 1) * q ^ t := by
    have hmul := Nat.mul_pow_sub_one_div (by omega : 1 < X) q
    rw [hrep, hX_sub] at hmul
    have hqt_mul : q ^ (t - 1) * (p ^ (r * x) * q) = p ^ (r * x) * q ^ t := by
      calc
        q ^ (t - 1) * (p ^ (r * x) * q) = p ^ (r * x) * (q ^ (t - 1) * q) := by ring
        _ = p ^ (r * x) * q ^ t := by rw [← pow_succ, show t - 1 + 1 = t by omega]
    rw [hqt_mul, show X = q ^ (t - 1) + 1 by omega] at hmul
    have hprx_pos : 1 ≤ p ^ (r * x) := Nat.one_le_pow _ _ hp.pos
    have h1_le : 1 ≤ (q ^ (t - 1) + 1) ^ q := Nat.one_le_pow _ _ (by omega)
    rw [Nat.sub_mul, one_mul]
    have hqt_le_prx : q ^ t ≤ p ^ (r * x) * q ^ t := Nat.le_mul_of_pos_left _ hprx_pos
    omega
  have hqt1_dvd : q ^ (t - 1) ∣ p ^ (r * x) - 1 := by
    have hbin := add_pow (q ^ (t - 1)) 1 q
    rw [show q + 1 = 2 + (q - 1) by omega, Finset.sum_range_add] at hbin
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_id] at hbin
    have hterm1 : q ^ (t - 1) * q = q ^ t := by
      rw [← pow_succ, show t - 1 + 1 = t by omega]
    rw [hterm1, hXq_eq] at hbin
    have hrem_eq : (p ^ (r * x) - 1) * q ^ t =
        ∑ j ∈ Finset.range (q - 1), (q ^ (t - 1)) ^ (2 + j) * q.choose (2 + j) := by
      omega
    have hdvd_sum : q ^ (2 * t - 1) ∣
        ∑ j ∈ Finset.range (q - 1), (q ^ (t - 1)) ^ (2 + j) * q.choose (2 + j) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [← pow_mul]
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp only [add_zero]
        have hq_ch : q ∣ q.choose 2 := hq.dvd_choose_self (by decide) (by omega)
        have hmul_dvd : q ^ ((t - 1) * 2) * q ∣ q ^ ((t - 1) * 2) * q.choose 2 :=
          Nat.mul_dvd_mul_left _ hq_ch
        rwa [← pow_succ, show (t - 1) * 2 + 1 = 2 * t - 1 by omega] at hmul_dvd
      · have hexp_ge : 2 * t - 1 ≤ (t - 1) * (2 + j) := by
          calc
            2 * t - 1 ≤ (t - 1) * 3 := by omega
            _ ≤ (t - 1) * (2 + j) := Nat.mul_le_mul_left _ (by omega)
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow q hexp_ge) _
    rw [← hrem_eq, show 2 * t - 1 = (t - 1) + t by omega, pow_add] at hdvd_sum
    exact (Nat.mul_dvd_mul_iff_right (Nat.pow_pos hq.pos)).mp hdvd_sum
  have hq_dvd_x : q ∣ x := by
    have hpr_sub : p ^ r - 1 = q ^ s * (q ^ (t - 1 - s) - 1) := by
      have hsplit : q ^ (t - 1) = q ^ s * q ^ (t - 1 - s) := by
        rw [← pow_add, Nat.add_sub_cancel' hs_lt.le]
      have hpos : 1 ≤ q ^ (t - 1 - s) := Nat.one_le_pow _ _ hq.pos
      rw [Nat.mul_sub_one, ← hsplit]; omega
    have hq_not_u : ¬ q ∣ q ^ (t - 1 - s) - 1 := fun hd ↦ hq.not_dvd_one <| by
      have hpos : 1 ≤ q ^ (t - 1 - s) := Nat.one_le_pow _ _ hq.pos
      have hd1 := Nat.dvd_sub (dvd_pow_self q (Nat.sub_ne_zero_of_lt hs_lt)) hd
      rwa [show q ^ (t - 1 - s) - (q ^ (t - 1 - s) - 1) = 1 by omega] at hd1
    have hpr_mod : p ^ r ≡ 1 [MOD q] := by
      refine ((Nat.modEq_iff_dvd' (by omega)).mpr ?_).symm
      rw [hpr_sub]
      exact dvd_mul_of_dvd_left (dvd_pow_self q hs.ne') _
    have hqs1_dvd :
        q ^ s * q ∣ q ^ s * ((q ^ (t - 1 - s) - 1) * (((p ^ r) ^ x - 1) / (p ^ r - 1))) := by
      have hprod : p ^ (r * x) - 1 =
          q ^ s * ((q ^ (t - 1 - s) - 1) * (((p ^ r) ^ x - 1) / (p ^ r - 1))) := by
        calc
          p ^ (r * x) - 1 = (p ^ r) ^ x - 1 := by rw [pow_mul]
          _ = (p ^ r - 1) * (((p ^ r) ^ x - 1) / (p ^ r - 1)) :=
              (Nat.mul_pow_sub_one_div (by omega) x).symm
          _ = q ^ s * ((q ^ (t - 1 - s) - 1) * (((p ^ r) ^ x - 1) / (p ^ r - 1))) := by
              rw [hpr_sub, mul_assoc]
      rw [← hprod, ← pow_succ]
      exact dvd_trans (Nat.pow_dvd_pow q (by omega : s + 1 ≤ t - 1)) hqt1_dvd
    have hq_rep : q ∣ ((p ^ r) ^ x - 1) / (p ^ r - 1) :=
      (hq.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hq.pos)).mp hqs1_dvd)).resolve_left
        hq_not_u
    exact Nat.modEq_zero_iff_dvd.mp
      ((Nat.pow_sub_one_div_modEq_of_modEq_one (by omega) hpr_mod x).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr hq_rep))
  obtain ⟨_, s₁, _, _, _, ht_eq⟩ := exists_factor_of_prime_z hs hy hyq hq hsy ht
  have hq_dvd_t : q ∣ t := by
    rw [ht_eq]
    exact dvd_mul_of_dvd_right (Nat.dvd_sub hq_dvd_x (dvd_refl q)) _
  set Y := p ^ (r * (x / q)) * q ^ (t / q)
  have hY_pos : 1 ≤ Y :=
    Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
  have hYq : Y ^ q = p ^ (r * x) * q ^ t := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc r, Nat.div_mul_cancel hq_dvd_x,
      Nat.div_mul_cancel hq_dvd_t]
  have hdiff1 : X ^ q - Y ^ q = 1 := by
    have hmul := Nat.mul_pow_sub_one_div (by omega : 1 < X) q
    have hqt_mul : q ^ (t - 1) * (p ^ (r * x) * q) = p ^ (r * x) * q ^ t := by
      rw [mul_left_comm, ← mul_assoc (p ^ (r * x)), mul_assoc, ← pow_succ,
        show t - 1 + 1 = t by omega]
    rw [hrep, hX_sub, hqt_mul, ← hYq] at hmul
    have := Nat.one_le_pow q Y hY_pos
    omega
  have hYX : Y < X := by
    by_contra hle
    have : X ^ q ≤ Y ^ q := Nat.pow_le_pow_left (by omega) q
    omega
  have hpow_ge : ∀ n : ℕ, 2 ≤ n → Y ^ n + 2 ≤ (Y + 1) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
      · simp only [pow_succ]
        nlinarith
      · rw [pow_succ, pow_succ]
        calc
          Y ^ n * Y + 2 ≤ (Y ^ n + 2) * Y := by rw [add_mul]; omega
          _ ≤ (Y + 1) ^ n * Y := Nat.mul_le_mul_right Y (ih hn2)
          _ ≤ (Y + 1) ^ n * (Y + 1) := Nat.mul_le_mul_left _ (Nat.le_succ Y)
  have hle : (Y + 1) ^ q ≤ X ^ q := Nat.pow_le_pow_left hYX q
  have := hpow_ge q hq.two_le
  omega

end Helpers

section CaseAnalysis

/-- For $r > 1$, $s > 0$, odd prime $p$, and $k > 1$, the equation
$(2^r k)^x + (p^s k)^y = ((2^r + p^s) k)^z$ has no positive integer solutions with
$y < z < x$. -/
theorem not_isTernaryExpSol_two_pow_odd_prime_pow {r s p k x y z : ℕ}
    (hr : 1 < r) (hs : 0 < s) (hp : p.Prime) (hp_odd : Odd p) (hk : 1 < k)
    (hyz : y < z) (hzx : z < x) :
    ¬ Nat.IsTernaryExpSol (2 ^ r) (p ^ s) k x y z := by
  intro hsol
  have hp2 : 2 ≠ p := fun h ↦ (Nat.not_odd_iff_even.mpr even_two) (h ▸ hp_odd)
  obtain ⟨hy, k₀, hk₀_pos, rfl, hsy, hsub⟩ :=
    exists_pow_sub_one_of_isTernaryExpSol (by omega) hs Nat.prime_two hp hp2 hk hyz hzx hsol
  let t := k₀ * (x - z)
  have ht_pos : 0 < t := Nat.mul_pos hk₀_pos (Nat.sub_pos_of_lt hzx)
  have hrx6 : 6 ≤ r * x := by nlinarith
  have h2r4 : 4 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right zero_lt_two hr
  rcases pow_sub_one_eq_two_pow_mul_prime_pow (by omega) (by omega) (by omega) ht_pos hp hp_odd hsub
      with h | h | h | h | h | h | ⟨rfl, _, ht1, ζ, _, hX_eq, hp_eq⟩ |
        ⟨hz_p, hz_odd, hX_sub, hrep, _⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hy1 : y = 1 := by omega
    subst hy1
    have hk₀1 : k₀ = 1 := Nat.eq_one_of_mul_eq_one_right ht1
    have hx3 : x = 3 := by have := Nat.eq_one_of_mul_eq_one_left ht1; omega
    subst hx3; subst hk₀1
    have hs1 : s = 1 := by omega
    subst hs1
    rw [pow_one] at hX_eq
    have hpow_step : (2 : ℤ) ^ (r * 3 - 1) = 2 * (2 : ℤ) ^ (r * 3 - 2) := by
      rw [← _root_.pow_succ', show r * 3 - 2 + 1 = r * 3 - 1 by omega]
    have h2r_eqZ : ((2 ^ r : ℕ) : ℤ) = ((2 ^ (r * 3 - 2) : ℕ) : ℤ) := by
      push_cast at hX_eq ⊢; linarith
    have hr_eq := Nat.pow_right_injective le_rfl (Int.ofNat.inj h2r_eqZ)
    omega
  · exact not_repunit_eq_mul_prime_pow_of_add_sub_one (c := 1) (by omega) hp.one_lt
      (odd_prime_ge_three hz_p hz_odd) (by omega)
      (by rw [pow_mul]; exact Nat.pow_le_pow_right (by omega) hzx.le) hX_sub (by simpa using hrep)

/-- For $r > 0$, $s > 1$, odd prime $p$, and $k > 1$, the equation
$(p^r k)^x + (2^s k)^y = ((p^r + 2^s) k)^z$ has no positive integer solutions with
$y < z < x$. -/
theorem not_isTernaryExpSol_odd_prime_pow_two_pow {r s p k x y z : ℕ}
    (hr : 0 < r) (hs : 1 < s) (hp : p.Prime) (hp_odd : Odd p) (hk : 1 < k)
    (hyz : y < z) (hzx : z < x) :
    ¬ Nat.IsTernaryExpSol (p ^ r) (2 ^ s) k x y z := by
  intro hsol
  have hp2 : p ≠ 2 := fun h ↦ (Nat.not_odd_iff_even.mpr even_two) (h ▸ hp_odd)
  obtain ⟨hy, k₀, hk₀_pos, rfl, hsy, hsub⟩ :=
    exists_pow_sub_one_of_isTernaryExpSol hr (by omega) hp Nat.prime_two hp2 hk hyz hzx hsol
  let t := k₀ * (x - z)
  have ht_pos : 0 < t := Nat.mul_pos hk₀_pos (Nat.sub_pos_of_lt hzx)
  have hsub' : (p ^ r + 2 ^ s) ^ z - 1 = 2 ^ t * p ^ (r * x) := by rw [mul_comm]; exact hsub
  have hrx3 : 3 ≤ r * x := by nlinarith
  have hX_gt1 : 1 < p ^ r + 2 ^ s := lt_add_of_lt_of_pos (Nat.one_lt_pow hr.ne' hp.one_lt)
    (by positivity)
  have hbranch := pow_sub_one_eq_two_pow_mul_prime_pow hX_gt1 (by omega) ht_pos (by omega) hp
    hp_odd hsub'
  rcases hbranch with (h | h | h | h | h | h | h | ⟨hz_p, _, hX_sub, hrep, _⟩) <;>
    try omega
  exact not_prime_z_repunit_eq_prime_pow hr (by omega) hy hyz hzx hp hp_odd Nat.prime_two
    hz_p hsy rfl hX_sub hrep

/-- For $r > 0$, $s > 0$, distinct odd primes $p, q$, and $k > 1$, the equation
$(p^r k)^x + (q^s k)^y = ((p^r + q^s) k)^z$ has no positive integer solutions with
$y < z < x$. -/
theorem not_isTernaryExpSol_odd_prime_pow_odd_prime_pow {r s p q k x y z : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hq_odd : Odd q) (hpq : p ≠ q) (hk : 1 < k)
    (hyz : y < z) (hzx : z < x) :
    ¬ Nat.IsTernaryExpSol (p ^ r) (q ^ s) k x y z := by
  intro hsol
  obtain ⟨hy, k₀, hk₀_pos, rfl, hsy, hsub⟩ :=
    exists_pow_sub_one_of_isTernaryExpSol hr hs hp hq hpq hk hyz hzx hsol
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hp_odd
  have hq3 : 3 ≤ q := odd_prime_ge_three hq hq_odd
  have hpr3 : 3 ≤ p ^ r := le_trans hp3 (Nat.le_self_pow hr.ne' p)
  have hqs3 : 3 ≤ q ^ s := le_trans hq3 (Nat.le_self_pow hs.ne' q)
  let t := k₀ * (x - z)
  have ht_pos : 0 < t := Nat.mul_pos hk₀_pos (Nat.sub_pos_of_lt hzx)
  have hrx3 : 3 ≤ r * x := by nlinarith
  rcases pow_sub_one_eq_prime_pow_mul_prime_pow (by omega) (by omega) (by omega) ht_pos hp hp_odd
      hq hq_odd hsub with
    ⟨hz_ev, ζ, hζ, h1, h2⟩ | ⟨_, hX2, _⟩ |
    ⟨hzp, _, hX_sub, hrep, _⟩ | ⟨hzq, ht1, hX_sub, hrep, _⟩ |
    ⟨hz_p, hz_odd, hX_sub, hrep, _⟩ | ⟨hz_p, _, hX_sub, hrep, _⟩
  · have hz2 : z / 2 = 1 := by
      by_contra hne
      obtain ⟨u, rfl⟩ := hz_ev
      have hu_gt1 : 1 < u := by omega
      rw [Nat.mul_div_cancel_left u zero_lt_two] at h1 h2
      rcases hζ with rfl | rfl
      · have hsub_q : (p ^ r + q ^ s) ^ u - 1 = q ^ t := by
          have h1_le : 1 ≤ (p ^ r + q ^ s) ^ u := Nat.one_le_pow u _ (by omega)
          have hcast : (((p ^ r + q ^ s) ^ u - 1 : ℕ) : ℤ) = ((q ^ t : ℕ) : ℤ) := by
            rw [Nat.cast_sub h1_le]; push_cast at h2 ⊢; linarith
          exact Int.ofNat.inj hcast
        exact not_pow_sub_one_eq_odd_prime_pow (by omega) hu_gt1 hq hq_odd hsub_q
      · have hsub_p : (p ^ r + q ^ s) ^ u - 1 = p ^ (r * x) := by
          have h1_le : 1 ≤ (p ^ r + q ^ s) ^ u := Nat.one_le_pow u _ (by omega)
          have hcast : (((p ^ r + q ^ s) ^ u - 1 : ℕ) : ℤ) = ((p ^ (r * x) : ℕ) : ℤ) := by
            rw [Nat.cast_sub h1_le]; push_cast at h1 ⊢; linarith
          exact Int.ofNat.inj hcast
        exact not_pow_sub_one_eq_odd_prime_pow (by omega) hu_gt1 hp hp_odd hsub_p
    rw [hz2, pow_one] at h1 h2
    have hprx_ge : 9 * p ^ r ≤ p ^ (r * x) := by
      calc
        9 * p ^ r ≤ (p ^ r) ^ 2 * p ^ r := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (p ^ r) ^ 3 := by ring
        _ ≤ (p ^ r) ^ x := Nat.pow_le_pow_right (by omega) (by omega)
        _ = p ^ (r * x) := (pow_mul p r x).symm
    have hpr_lt : p ^ r < q ^ s := by
      have hZ : ((p ^ r + p ^ r : ℕ) : ℤ) < ((p ^ r + q ^ s : ℕ) : ℤ) := by
        push_cast at h1 ⊢; rcases hζ with rfl | rfl <;> linarith
      have := Int.ofNat_lt.mp hZ; omega
    have hqs_lt : q ^ s < p ^ r := by
      have h2_ge : p ^ r + q ^ s ≤ q ^ t + 1 :=
        Int.ofNat_le.mp (by push_cast at h2 ⊢; rcases hζ with rfl | rfl <;> linarith)
      have hst : s < t := by
        by_contra hle
        have := Nat.pow_le_pow_right hq.pos (by omega : t ≤ s); omega
      have hqt_ge : 3 * q ^ s ≤ q ^ t := le_trans (Nat.mul_le_mul_right _ hq3)
        ((_root_.pow_succ' q s).symm ▸ Nat.pow_le_pow_right hq.pos hst)
      have hZ : ((q ^ s + q ^ s : ℕ) : ℤ) < ((p ^ r + q ^ s : ℕ) : ℤ) := by
        push_cast at h2 ⊢; rcases hζ with rfl | rfl <;> linarith
      have := Int.ofNat_lt.mp hZ; omega
    omega
  · omega
  · subst z
    have hP : (p ^ r) ^ p ≤ p ^ (r * x - 1) := by
      rw [← pow_mul]
      have hle : r * p + r ≤ r * x := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left r hzx
      exact Nat.pow_le_pow_right hp.pos (by omega)
    exact not_repunit_eq_mul_prime_pow_of_add_sub_one hpr3 hq.one_lt hp3
      (Nat.le_self_pow hr.ne' p) hP hX_sub hrep
  · subst z
    exact not_subcase_iii_3 hr hs hy hyz hp hp_odd hq hq_odd hsy rfl ht1 hX_sub hrep
  · have hz3 : 3 ≤ z := odd_prime_ge_three hz_p hz_odd
    have hP : (p ^ r) ^ z ≤ p ^ (r * x) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left r hzx.le)
    exact not_repunit_eq_mul_prime_pow_of_add_sub_one (c := 1) hpr3 hq.one_lt hz3
      (by omega) hP hX_sub (by simpa using hrep)
  · exact not_prime_z_repunit_eq_prime_pow hr hs hy hyz hzx hp hp_odd hq hz_p
      hsy rfl hX_sub hrep

/-- Let $r, s$ be positive integers, $p, q$ be distinct odd primes, and $k > 1$. If $(a, b)$ is
$(2^r, p^s)$ with $r > 1$, or $(p^r, 2^s)$ with $s > 1$, or $(p^r, q^s)$, then the equation
$(ak)^x + (bk)^y = ((a + b)k)^z$ has no positive integer solutions $(x, y, z)$ with
$y < z < x$. -/
theorem not_isTernaryExpSol_of_prime_pow_cases {r s p q k a b x y z : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hq_odd : Odd q) (hpq : p ≠ q) (hk : 1 < k)
    (hab : (a = 2 ^ r ∧ b = p ^ s ∧ 1 < r) ∨
      (a = p ^ r ∧ b = 2 ^ s ∧ 1 < s) ∨
      (a = p ^ r ∧ b = q ^ s))
    (hyz : y < z) (hzx : z < x) :
    ¬ Nat.IsTernaryExpSol a b k x y z := by
  rcases hab with ⟨rfl, rfl, hr1⟩ | ⟨rfl, rfl, hs1⟩ | ⟨rfl, rfl⟩
  · exact not_isTernaryExpSol_two_pow_odd_prime_pow hr1 hs hp hp_odd hk hyz hzx
  · exact not_isTernaryExpSol_odd_prime_pow_two_pow hr hs1 hp hp_odd hk hyz hzx
  · exact not_isTernaryExpSol_odd_prime_pow_odd_prime_pow hr hs hp hp_odd hq hq_odd hpq hk hyz hzx

end CaseAnalysis

section MainConsequences

private lemma not_isTernaryExpSol_of_isPrimePow_of_two_lt {a b k x y z : ℕ} (hk : 1 < k)
    (hcop : a.Coprime b) (ha : IsPrimePow a) (hb : IsPrimePow b)
    (ha2 : 2 < a) (hb2 : 2 < b) (hyz : y < z) (hzx : z < x) :
    ¬ Nat.IsTernaryExpSol a b k x y z := by
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff a).mp ha
  obtain ⟨q, s, hq, hs, rfl⟩ := (isPrimePow_nat_iff b).mp hb
  have hpq : p ≠ q := fun heq ↦ by
    subst heq
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
      (dvd_pow_self p hr.ne') (dvd_pow_self p hs.ne'))
  by_cases hp2 : p = 2
  · subst hp2
    have hr1 : 1 < r := by
      rcases eq_or_ne r 1 with rfl | hne <;> omega
    exact not_isTernaryExpSol_two_pow_odd_prime_pow hr1 hs hq (hq.odd_of_ne_two hpq.symm)
      hk hyz hzx
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    by_cases hq2 : q = 2
    · subst hq2
      have hs1 : 1 < s := by
        rcases eq_or_ne s 1 with rfl | hne <;> omega
      exact not_isTernaryExpSol_odd_prime_pow_two_pow hr hs1 hp hp_odd hk hyz hzx
    · exact not_isTernaryExpSol_odd_prime_pow_odd_prime_pow hr hs hp hp_odd hq
        (hq.odd_of_ne_two hq2) hpq hk hyz hzx

/-- If $k > 1$ and $a, b$ are coprime prime powers with $\min\{a, b\} > 2$, then the ternary
exponential Diophantine equation $(ak)^x + (bk)^y = ((a + b)k)^z$ has no exceptional positive
integer solutions. -/
theorem yuanHanConjectureFor_of_isPrimePow_of_two_lt {a b k : ℕ} (hk : 1 < k)
    (hcop : a.Coprime b) (ha : IsPrimePow a) (hb : IsPrimePow b) (hmin : 2 < min a b) :
    Nat.YuanHanConjectureFor a b k := by
  rw [Nat.yuanHanConjectureFor_iff]
  intro x y z hsol
  obtain ⟨ha2, hb2⟩ := lt_min_iff.mp hmin
  have hord := Nat.ordering_of_isExceptionalTernaryExpSol hk hcop ha2 hb2 hsol
  obtain ⟨hsol_base, _⟩ := (Nat.isExceptionalTernaryExpSol_iff _ _ _ _ _ _).mp hsol
  rcases hord with ⟨hyz, hzx⟩ | ⟨hxz, hzy⟩
  · exact not_isTernaryExpSol_of_isPrimePow_of_two_lt hk hcop ha hb ha2 hb2 hyz hzx hsol_base
  · exact not_isTernaryExpSol_of_isPrimePow_of_two_lt hk hcop.symm hb ha hb2 ha2 hxz hzy
      hsol_base.symm

/-- If $k > 1$ and $a, b$ are coprime prime powers with $\min\{a, b\} > 2$, then every positive
integer solution $(x, y, z)$ to $(ak)^x + (bk)^y = ((a + b)k)^z$ satisfies
$(x, y, z) = (1, 1, 1)$. -/
theorem eq_one_of_isTernaryExpSol_of_isPrimePow {a b k x y z : ℕ} (hk : 1 < k)
    (hcop : a.Coprime b) (ha : IsPrimePow a) (hb : IsPrimePow b) (hmin : 2 < min a b)
    (hsol : Nat.IsTernaryExpSol a b k x y z) :
    x = 1 ∧ y = 1 ∧ z = 1 :=
  (Nat.yuanHanConjectureFor_iff_eq_one a b k).mp
    (yuanHanConjectureFor_of_isPrimePow_of_two_lt hk hcop ha hb hmin) x y z hsol

/-- If $k > 1$ and $a, b$ are coprime prime powers with $\min\{a, b\} > 3$, then
`Nat.YuanHanConjectureFor a b k` holds. -/
theorem yuanHanConjectureFor_of_isPrimePow {a b k : ℕ} (hk : 1 < k)
    (hcop : a.Coprime b) (ha : IsPrimePow a) (hb : IsPrimePow b) (hmin : 3 < min a b) :
    Nat.YuanHanConjectureFor a b k :=
  yuanHanConjectureFor_of_isPrimePow_of_two_lt hk hcop ha hb (by omega)

end MainConsequences

section Witnesses

/-- Concrete prime-power witness $(a, b) = (4, 9) = (2^2, 3^2)$: for every $k > 1$,
$(4k)^x + (9k)^y = (13k)^z$ has no exceptional positive integer solutions. -/
theorem yuanHanConjectureFor_four_nine {k : ℕ} (hk : 1 < k) : Nat.YuanHanConjectureFor 4 9 k :=
  yuanHanConjectureFor_of_isPrimePow hk (by decide)
    (Nat.prime_two.isPrimePow.pow (by decide : 2 ≠ 0))
    (Nat.prime_three.isPrimePow.pow (by decide : 2 ≠ 0)) (by decide)

/-- Concrete prime-power witness $(a, b) = (5, 8) = (5^1, 2^3)$: for every $k > 1$,
$(5k)^x + (8k)^y = (13k)^z$ has no exceptional positive integer solutions. -/
theorem yuanHanConjectureFor_five_eight {k : ℕ} (hk : 1 < k) : Nat.YuanHanConjectureFor 5 8 k :=
  yuanHanConjectureFor_of_isPrimePow hk (by decide)
    ((by decide : Nat.Prime 5).isPrimePow)
    (Nat.prime_two.isPrimePow.pow (by decide : 3 ≠ 0)) (by decide)

/-- Concrete prime-power witness $(a, b) = (3, 5) = (3^1, 5^1)$ with $\min\{a, b\} = 3 > 2$: for
every $k > 1$, $(3k)^x + (5k)^y = (8k)^z$ has no exceptional positive integer solutions. -/
theorem yuanHanConjectureFor_three_five {k : ℕ} (hk : 1 < k) : Nat.YuanHanConjectureFor 3 5 k :=
  yuanHanConjectureFor_of_isPrimePow_of_two_lt hk (by decide)
    Nat.prime_three.isPrimePow ((by decide : Nat.Prime 5).isPrimePow) (by decide)

/-- Concrete odd-prime-power witness $(a, b) = (5, 7) = (5^1, 7^1)$ with $\min\{a, b\} = 5 > 3$:
for every $k > 1$, $(5k)^x + (7k)^y = (12k)^z$ has no exceptional positive integer solutions. -/
theorem yuanHanConjectureFor_five_seven {k : ℕ} (hk : 1 < k) : Nat.YuanHanConjectureFor 5 7 k :=
  yuanHanConjectureFor_of_isPrimePow hk (by decide)
    ((by decide : Nat.Prime 5).isPrimePow) ((by decide : Nat.Prime 7).isPrimePow) (by decide)

/-- Sharpness of `a.Coprime b` when $a = b = 4 > 3$ are prime powers and $k = 2 > 1$:
$(4 \cdot 2)^5 + (4 \cdot 2)^5 = ((4 + 4) \cdot 2)^4$ is an exceptional positive integer
solution. -/
theorem isExceptionalTernaryExpSol_four_four_two : Nat.IsExceptionalTernaryExpSol 4 4 2 5 5 4 := by
  rw [Nat.isExceptionalTernaryExpSol_iff, Nat.isTernaryExpSol_iff]
  decide

end Witnesses

end Papers.arxiv_2308_12094

end
