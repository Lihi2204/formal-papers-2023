module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11471.ModOneFourValuations
import Papers.arxiv_2304_11471.LagrangeMatrix
import Papers.arxiv_2304_11471.OddPrimesU
import Papers.arxiv_2304_11471.OddPrimesV

/-!
# Divisibility of $\mathbf{R}^{-1}$ and $d(n)$ Modulo Prime Powers with $p \equiv 3 \pmod{4}$

This module formalizes Sections 6 and 7 (`\label{sec:4}` and `\label{sec:5}`) of Krattenthaler and
Müller (`arXiv:2304.11471`), proving prime-power divisibility bounds for the unsigned partition
summands of $R^{-1}(2n, 2k)$, the matrix entries $R^{-1}(2n, 2k)$, and Romik's sequence
$(d(n))_{n \ge 0}$ for primes $p \equiv 3 \pmod{4}$ under standard Lean axioms.

## Main declarations

* `romikRInv_two_mul_eq_sum_romikRInvUnsignedTerm`: explicit partition-sum decomposition of
  $R^{-1}(2n, 2k)$ in terms of `romikRInvUnsignedTerm romikU`.
* `romikRInvUnsignedTerm_mul_pow_dvd_of_mod_four_eq_three`,
  `romikRInvUnsignedTerm_dvd_of_mod_four_eq_three`,
  `romikRInvUnsignedTerm_mul_romikV_dvd_of_mod_four_eq_three`: prime-power divisibility of the
  unsigned summand $F(n, k, m, c)$ by $p^{e - f + 1}$ and, when $2k - 1 < p^2$, of
  $F(n, k, m, c) v(k)$ by $p^{e + 1}$.
* `romikRInv_two_mul_mul_pow_dvd_of_mod_four_eq_three`,
  `romikRInv_two_mul_dvd_of_mod_four_eq_three`,
  `romikRInv_two_mul_mul_romikV_dvd_of_mod_four_eq_three`,
  `exists_romikRInv_mul_romikV_not_dvd_at_zero`: prime-power divisibility of $R^{-1}(2n, 2k)$ and
  $R^{-1}(2n, 2k) v(k)$ modulo powers of primes $p \equiv 3 \pmod{4}$, together with a
  counterexample to the $f = 1$ supplement at $e = 0$.
* `romikD_dvd_prime_pow_of_mod_four_eq_three`,
  `romikD_modEq_zero_prime_pow_of_mod_four_eq_three`: divisibility $p^e \mid d(n)$ and congruence
  $d(n) \equiv 0 \pmod{p^e}$ for primes $p \equiv 3 \pmod{4}$, $e \ge 2$, and
  $n \ge \lceil (e - 1) p^2 / 2 \rceil$.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Sections 6--7):
  * `\eqref{eq:R^(-1)p}`: `romikRInv_two_mul_eq_sum_romikRInvUnsignedTerm`.
  * Proposition `\ref{prop:n-k-m}` (`\eqref{eq:multinom-carries}`--`\eqref{eq:a-b-sum}`):
    `romikRInvUnsignedTerm_mul_pow_dvd_of_mod_four_eq_three`,
    `romikRInvUnsignedTerm_dvd_of_mod_four_eq_three`,
    `romikRInvUnsignedTerm_mul_romikV_dvd_of_mod_four_eq_three`.
  * Theorem `\ref{thm:9}`: `romikRInv_two_mul_mul_pow_dvd_of_mod_four_eq_three`,
    `romikRInv_two_mul_dvd_of_mod_four_eq_three`,
    `romikRInv_two_mul_mul_romikV_dvd_of_mod_four_eq_three`,
    `exists_romikRInv_mul_romikV_not_dvd_at_zero`.
  * Theorem `\ref{thm:10}` (`\eqref{eq:vpR-1}`): `romikD_dvd_prime_pow_of_mod_four_eq_three`,
    `romikD_modEq_zero_prime_pow_of_mod_four_eq_three`.

## Formalization Notes

* In `arXiv:2304.11471` (`main.tex`, lines 2199--2205), Theorem `\ref{thm:9}` relaxes the positive
  integer assumption of Proposition `\ref{prop:n-k-m}` to non-negative integers $n, k, e, f$. While
  the first assertion ($p^{e - f + 1} \mid R^{-1}(2n, 2k)$) holds for all non-negative integers
  $n, k, e, f$, the $f = 1$ supplement ($p^{e + 1} \mid R^{-1}(2n, 2k) v(k)$) requires $e \ge 1$
  (inherited from line 2187 of the proof of Proposition `\ref{prop:n-k-m}`): at
  $(p, n, k, e, f) = (3, 1, 1, 0, 1)$, $R^{-1}(2, 2) v(1) = 1$ is not divisible by $3^{0 + 1} = 3$
  (see `exists_romikRInv_mul_romikV_not_dvd_at_zero`). Theorem `\ref{thm:10}` (`main.tex`, lines
  2224--2242) assumes $e \ge 2$ and invokes Theorem `\ref{thm:9}` with exponent $e - 1 \ge 1$, so
  it is unaffected.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2304_11471

section MultinomialCarriesAndPartitions

private abbrev partIcc (n k : ℕ) : Finset ℕ := Finset.Icc 1 (2 * n - 2 * k + 1)

/-- Explicit partition-sum expansion of $R^{-1}(2n, 2k)$ in terms of `romikRInvUnsignedTerm romikU`
for $1 \le k \le n$. -/
theorem romikRInv_two_mul_eq_sum_romikRInvUnsignedTerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    romikRInv (2 * n) (2 * k) =
      ∑ m ∈ Finset.range (n - k + 1),
        ∑ c ∈ (oddPartitionTuples (2 * n - 2 * k + m) m).filter (fun c ↦ c 1 = 0),
          (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * romikRInvUnsignedTerm romikU n k m c := by
  rw [romikRInv_def]
  exact romikRInvOf_two_mul_eq_sum_romikRInvUnsignedTerm romikU hk hkn

private lemma three_le_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) : 3 ≤ p := by
  have := hp.two_le; omega

private lemma pow_dvd_of_mul_pow_dvd {p a b : ℕ} {z : ℤ} (hp : p.Prime)
    (h : ((p ^ a : ℕ) : ℤ) ∣ ((p ^ b : ℕ) : ℤ) * z) : ((p ^ (a - b) : ℕ) : ℤ) ∣ z := by
  rcases le_or_gt b a with hba | hab
  · rw [← Nat.add_sub_of_le hba, pow_add, Nat.cast_mul] at h
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (pow_ne_zero b hp.ne_zero))).mp h
  · rw [Nat.sub_eq_zero_of_le hab.le, pow_zero, Nat.cast_one]; exact one_dvd z

private lemma oddPartition_coord_info {n k m : ℕ} {c : ℕ →₀ ℕ} (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    c.support ⊆ partIcc n k ∧ ∀ i, c i ≠ 0 → 3 ≤ i ∧ i ≤ 2 * n - 2 * k + 1 ∧ Odd i := by
  have hc' : c ∈ oddPartitionTuples (2 * (n - k) + m) m :=
    (show 2 * n - 2 * k = 2 * (n - k) by omega) ▸ hc
  have hbound := (oddPartitionTuples_zero_one_bound hc' hc1).1
  have hc_mem := hc
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc_mem
  refine ⟨fun i hi ↦ ?_, fun i hci ↦ ?_⟩
  · obtain ⟨hi3, hile⟩ := hbound i (Finsupp.mem_support_iff.mp hi)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · obtain ⟨hi3, hile⟩ := hbound i hci
    have hi_supp := hc_mem.1.1 (Finsupp.mem_support_iff.mpr hci)
    exact ⟨hi3, by omega, Nat.not_even_iff_odd.mp fun hev ↦ hci (hc_mem.2 i hi_supp hev)⟩

private lemma oddPartition_sums_on_Icc {n k m : ℕ} {c : ℕ →₀ ℕ} (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    (∑ i ∈ partIcc n k, c i = m) ∧ (∑ i ∈ partIcc n k, c i * i = 2 * n - 2 * k + m) := by
  obtain ⟨hsub, _⟩ := oddPartition_coord_info hkn hc hc1
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  rcases hc with ⟨⟨hsupp, hsumK, hsumN⟩, _⟩
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_subset hsub (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
      Finset.sum_subset hsupp (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi), hsumK]
  · rw [Finset.sum_congr rfl (fun i _ ↦ mul_comm (c i) i),
      ← Finset.sum_subset hsub (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
      Finset.sum_subset hsupp (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]), hsumN]

private lemma sum_eq_mod_add_div_mul (M : ℕ) {N r₀ : ℕ} (s : Finset ℕ) (c : ℕ → ℕ)
    (hN : N = r₀ + ∑ i ∈ s, c i * i) :
    N = (r₀ % M + ∑ i ∈ s, c i * (i % M)) + (r₀ / M + ∑ i ∈ s, c i * (i / M)) * M := by
  have hterm : ∀ i, c i * i = c i * (i % M) + c i * (i / M) * M := fun i ↦
    (congrArg (c i * ·) (Nat.mod_add_div i M).symm).trans (by ring)
  have hsum : ∑ i ∈ s, c i * i =
      (∑ i ∈ s, c i * (i % M)) + (∑ i ∈ s, c i * (i / M)) * M := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_add_distrib, ← Finset.sum_mul]
  have hr₀ : r₀ = r₀ % M + (r₀ / M) * M := by
    simpa only [mul_comm M] using (Nat.mod_add_div r₀ M).symm
  exact (hN.trans (congrArg₂ (· + ·) hr₀ hsum)).trans (by ring)

private lemma div_sum_eq_add_carry {M N r₀ : ℕ} (hM : 0 < M) (s : Finset ℕ) (c : ℕ → ℕ)
    (hN : N = r₀ + ∑ i ∈ s, c i * i) :
    N / M = r₀ / M + (∑ i ∈ s, c i * (i / M)) + (r₀ % M + ∑ i ∈ s, c i * (i % M)) / M := by
  rw [sum_eq_mod_add_div_mul M s c hN, Nat.add_mul_div_right _ _ hM]; ring

private lemma log_lt_add_three {p x N : ℕ} (hp : 2 ≤ p) (hx : x ≤ N) :
    Nat.log p x < N + 3 :=
  Nat.log_lt_of_lt_pow' (by omega) <|
    (lt_of_le_of_lt hx (by omega : N < N + 3)).trans
      ((N + 3).lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp (N + 3)))

private lemma factorization_prod_pow_mul_factorial (p : ℕ) (s : Finset ℕ) (c : ℕ → ℕ) :
    (∏ i ∈ s, (i ! ^ c i * (c i)!)).factorization p =
      (∑ i ∈ s, c i * (i !).factorization p) + ∑ i ∈ s, ((c i)!).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : a ! ^ c a * (c a)! ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero _)
    have h2 : ∏ i ∈ s, (i ! ^ c i * (c i)!) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero i)) (Nat.factorial_ne_zero _)
    rw [Finset.prod_insert ha, Nat.factorization_mul h1 h2, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, ih, Finset.sum_insert ha, Finset.sum_insert ha]
    ring

private def levelCarry (p n k : ℕ) (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  ((2 * k - 1) % p ^ d + ∑ i ∈ partIcc n k, c i * (i % p ^ d)) / p ^ d

private lemma levelCarry_one_add_two_le {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    levelCarry p n k c 1 + levelCarry p n k c 2 ≤
      ((2 * n + m - 1)! /
        ((2 * k - 1)! * ∏ i ∈ partIcc n k, (i ! ^ c i * (c i)!))).factorization p +
        ∑ i ∈ partIcc n k, ((c i)!).factorization p := by
  obtain ⟨_, hsumN⟩ := oddPartition_sums_on_Icc hkn hc hc1
  let P := ∏ i ∈ partIcc n k, (i ! ^ c i * (c i)!)
  let D := (2 * k - 1)! * P
  let Q := (2 * n + m - 1)! / D
  have hmul_Q : D * Q = (2 * n + m - 1)! :=
    Nat.mul_div_cancel' (romikRInvUnsignedTerm_den_dvd hk hkn hc hc1)
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero i)) (Nat.factorial_ne_zero _)
  have hD_ne : D ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) hP_ne
  have hQ_ne : Q ≠ 0 := fun hQ ↦
    Nat.factorial_ne_zero (2 * n + m - 1) (by rw [← hmul_Q, hQ, mul_zero])
  have hfac_eq : ((2 * n + m - 1)!).factorization p =
      ((2 * k - 1)!).factorization p + (∑ i ∈ partIcc n k, c i * (i !).factorization p) +
        (∑ i ∈ partIcc n k, ((c i)!).factorization p) + Q.factorization p := by
    conv_lhs => rw [← hmul_Q]
    rw [Nat.factorization_mul hD_ne hQ_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_mul (Nat.factorial_ne_zero _) hP_ne, Finsupp.coe_add, Pi.add_apply,
      factorization_prod_pow_mul_factorial p]
    ring
  let B := (2 * n + m - 1) + 3
  have htot : 2 * n + m - 1 = (2 * k - 1) + ∑ i ∈ partIcc n k, c i * i := by omega
  have hN_fac :=
    Nat.factorization_factorial hp (log_lt_add_three hp.two_le (le_refl (2 * n + m - 1)))
  have hk_fac := Nat.factorization_factorial hp
    (log_lt_add_three hp.two_le (by omega : 2 * k - 1 ≤ 2 * n + m - 1))
  have hi_fac : ∑ i ∈ partIcc n k, c i * (i !).factorization p =
      ∑ d ∈ Finset.Ico 1 B, ∑ i ∈ partIcc n k, c i * (i / p ^ d) := by
    have h1 : ∀ i ∈ partIcc n k, c i * (i !).factorization p =
        ∑ d ∈ Finset.Ico 1 B, c i * (i / p ^ d) := fun i hi ↦ by
      have hi_le : i ≤ 2 * n + m - 1 := by have := (Finset.mem_Icc.mp hi).2; omega
      rw [Nat.factorization_factorial hp (log_lt_add_three hp.two_le hi_le), Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hsum_carry : ((2 * n + m - 1)!).factorization p =
      ((2 * k - 1)!).factorization p + (∑ i ∈ partIcc n k, c i * (i !).factorization p) +
        ∑ d ∈ Finset.Ico 1 B, levelCarry p n k c d := by
    rw [hN_fac, hk_fac, hi_fac, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ div_sum_eq_add_carry (pow_pos hp.pos d) _ c htot
  have hsub12 : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 B := fun d hd ↦ by
    rcases Finset.mem_insert.mp hd with rfl | hd <;>
      [skip; rw [Finset.mem_singleton.mp hd]] <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h12 : levelCarry p n k c 1 + levelCarry p n k c 2 ≤
      ∑ d ∈ Finset.Ico 1 B, levelCarry p n k c d := by
    simpa using Finset.sum_le_sum_of_subset (f := levelCarry p n k c) hsub12
  change levelCarry p n k c 1 + levelCarry p n k c 2 ≤
    Q.factorization p + ∑ i ∈ partIcc n k, ((c i)!).factorization p
  omega

end MultinomialCarriesAndPartitions

section UnsignedTermValuationBounds

private def deltaP (p i : ℕ) : ℕ :=
  if p ^ 2 ≤ i ∨ (1 ≤ i / p ∧ i % p < i / p) then 1 else 0

private lemma romikU_pow_dvd_of_odd_three_le {p i : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hi3 : 3 ≤ i) (hodd : Odd i) :
    ((p ^ (i / p ^ 2 + deltaP p i) : ℕ) : ℤ) ∣ romikU ((i - 1) / 2) := by
  have hp2 : p ≠ 2 := by omega
  rcases le_or_gt (p ^ 2) i with hip2 | hip2
  · rw [show deltaP p i = 1 from ite_eq_left (Or.inl hip2)]
    have hdiv_pos : 1 ≤ i / p ^ 2 := Nat.div_pos hip2 (pow_pos hp.pos 2)
    refine romikU_dvd_prime_pow_of_mod_four_eq_three hp hp3 (by omega) ?_
    obtain ⟨j, hj⟩ := hodd
    rw [Nat.add_sub_cancel, show (i - 1) / 2 = i / 2 by omega]
    exact Nat.div_le_div_right (Nat.div_mul_le_self i (p ^ 2))
  · rw [Nat.div_eq_of_lt hip2, zero_add]
    by_cases hcond : 1 ≤ i / p ∧ i % p < i / p
    · rw [show deltaP p i = 1 from ite_eq_left (Or.inr hcond), pow_one]
      set a := i / p
      set b := i % p
      have hab : a * p + b = i := by simpa only [mul_comm p] using Nat.div_add_mod i p
      have ha_lt : a < p := Nat.div_lt_of_lt_mul (by linarith [sq p] : i < p * p)
      obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩
      obtain ⟨j, hj⟩ := hodd
      rcases Nat.even_or_odd a with ⟨a', ha'⟩ | ⟨a', ha'⟩ <;>
        rcases Nat.even_or_odd b with ⟨b', hb'⟩ | ⟨b', hb'⟩
      · exfalso
        have hev : i = 2 * (a' * p + b') := by rw [← hab, ha', hb']; ring
        omega
      · have h1 : i = 2 * (a' * p + b') + 1 := by rw [← hab, ha', hb']; ring
        rw [show (i - 1) / 2 = a' * p + b' by omega]
        exact romikU_klein_first hp hp2 (by omega) (by omega) (by omega)
      · have hpu : (p - 1) / 2 = u := by omega
        have h1 : i = 2 * (a' * p + u + b') + 1 := by
          calc
            i = (2 * a' + 1) * (2 * u + 1) + (b' + b') := by rw [← hab, ha', hu, hb']
            _ = 2 * (a' * (2 * u + 1) + u + b') + 1 := by ring
            _ = 2 * (a' * p + u + b') + 1 := by rw [← hu]
        have hi2 : (i - 1) / 2 = a' * p + (p - 1) / 2 + b' := by rw [hpu]; omega
        rcases eq_or_ne a' 0 with rfl | ha'0
        · rw [hi2, zero_mul, zero_add, show b' = 0 by omega, add_zero]
          exact romikU_klein_zero hp hp3
        · rw [hi2]
          exact romikU_klein_second hp hp2 (by omega) (by omega) (by omega)
      · exfalso
        have hev : i = 2 * (a' * (2 * u + 1) + u + b' + 1) := by rw [← hab, ha', hu, hb']; ring
        omega
    · rw [show deltaP p i = 0 from ite_eq_right (fun h ↦ h.elim (not_le.mpr hip2) hcond),
        pow_zero, Nat.cast_one]
      exact one_dvd _

private def unsignedKnownExp (p n k m : ℕ) (c : ℕ → ℕ) : ℕ :=
  ((2 * n + m - 1)! / ((2 * k - 1)! * ∏ i ∈ partIcc n k, (i ! ^ c i * (c i)!))).factorization p +
    (∑ i ∈ partIcc n k, c i * (i / p ^ 2)) + ∑ i ∈ partIcc n k, c i * deltaP p i

private lemma pow_unsignedKnownExp_dvd {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) :
    ((p ^ unsignedKnownExp p n k m c : ℕ) : ℤ) ∣ romikRInvUnsignedTerm romikU n k m c := by
  obtain ⟨_, hinfo⟩ := oddPartition_coord_info hkn hc hc1
  rw [romikRInvUnsignedTerm_def, unsignedKnownExp, add_assoc, pow_add, Nat.cast_mul]
  refine mul_dvd_mul (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd _ p)) ?_
  rw [← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum, Nat.cast_prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  rcases eq_or_ne (c i) 0 with hci | hci
  · simp [hci]
  · obtain ⟨hi3, _, hodd⟩ := hinfo i hci
    rw [← mul_add, mul_comm (c i), pow_mul, Nat.cast_pow]
    exact pow_dvd_pow_of_dvd (romikU_pow_dvd_of_odd_three_le hp hp3 hi3 hodd) (c i)

private lemma deltaP_eq_one_of_mod_le_one {p i : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hi3 : 3 ≤ i) (hodd : Odd i) (hmod : i % p ≤ 1) : deltaP p i = 1 := by
  have hp_ge3 := three_le_of_mod_four_eq_three hp hp3
  rcases le_or_gt (p ^ 2) i with hip2 | hip2
  · exact ite_eq_left (Or.inl hip2)
  set a := i / p
  set b := i % p
  have hab : a * p + b = i := by simpa only [mul_comm p] using Nat.div_add_mod i p
  have ha1 : 1 ≤ a := by
    rcases eq_or_ne a 0 with ha0 | ha0
    · rw [ha0, zero_mul, zero_add] at hab; omega
    · exact Nat.pos_of_ne_zero ha0
  rcases (by omega : b = 0 ∨ b = 1) with hb0 | hb1
  · exact ite_eq_left (Or.inr ⟨ha1, by omega⟩)
  · have ha2 : 2 ≤ a := by
      rcases eq_or_ne a 1 with ha_one | ha_ne
      · obtain ⟨j, hj⟩ := hodd
        rw [ha_one, one_mul, hb1] at hab; omega
      · exact lt_of_le_of_ne ha1 (Ne.symm ha_ne)
    exact ite_eq_left (Or.inr ⟨ha1, by omega⟩)

private lemma sum_factorization_coord_le_m {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    ∑ i ∈ partIcc n k, ((c i)!).factorization p ≤ (m !).factorization p := by
  obtain ⟨hsumK, _⟩ := oddPartition_sums_on_Icc hkn hc hc1
  simpa only [hsumK] using Nat.sum_factorization_factorial_le hp (partIcc n k) c

private lemma sum_factorization_coord_le {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hm : 1 ≤ m) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) :
    ∑ i ∈ partIcc n k, ((c i)!).factorization p ≤ (m - 1) / (p - 1) := by
  have hleg := Nat.sub_one_mul_factorization_factorial (n := m) hp
  have hpos := Nat.digits_sum_pos_of_pos hp hm
  have hm_fac : (m !).factorization p ≤ (m - 1) / (p - 1) := by
    rw [Nat.le_div_iff_mul_le (by have := hp.two_le; omega), mul_comm]; omega
  exact (sum_factorization_coord_le_m hp hkn hc hc1).trans hm_fac

private lemma sum_factorization_coord_eq_zero_of_lt {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hm_lt : m < p) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) :
    ∑ i ∈ partIcc n k, ((c i)!).factorization p = 0 := by
  have hle := sum_factorization_coord_le_m hp hkn hc hc1
  rw [Nat.factorization_factorial_eq_zero_of_lt hm_lt] at hle; omega

private lemma div_pred_add_one_le_two_mul_div {p m : ℕ} (hp3 : 3 ≤ p) (hmp : p ≤ m) :
    (m - 1) / (p - 1) + 1 ≤ (2 * m) / p := by
  set q := (m - 1) / (p - 1)
  have hqp : q * (p - 1) ≤ m - 1 := Nat.div_mul_le_self (m - 1) (p - 1)
  rw [Nat.le_div_iff_mul_le (by omega)]
  zify [show 1 ≤ p by omega, show 1 ≤ m by omega] at hqp hp3 hmp ⊢
  rcases le_or_gt q 1 with hq1 | hq2
  · have := Int.ofNat_le.mpr hq1; nlinarith
  · have : (2 : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hq2; nlinarith

private lemma two_mul_div_le_levelCarry_one_add_delta {p n k m : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp3 : p % 4 = 3) (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    (2 * m) / p ≤ levelCarry p n k c 1 + ∑ i ∈ partIcc n k, c i * deltaP p i := by
  obtain ⟨_, hinfo⟩ := oddPartition_coord_info hkn hc hc1
  obtain ⟨hsumK, _⟩ := oddPartition_sums_on_Icc hkn hc hc1
  let I₀ := (partIcc n k).filter (fun i ↦ i % p ≤ 1)
  let I₁ := (partIcc n k).filter (fun i ↦ ¬ i % p ≤ 1)
  let t := ∑ i ∈ I₀, c i
  have hpart : t + ∑ i ∈ I₁, c i = m :=
    (Finset.sum_filter_add_sum_filter_not (partIcc n k) (fun i ↦ i % p ≤ 1) (fun i ↦ c i)).trans
      hsumK
  have hdelta_ge : t ≤ ∑ i ∈ partIcc n k, c i * deltaP p i := by
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rcases eq_or_ne (c i) 0 with hci | hci
    · simp [hci]
    · obtain ⟨hi3, _, hodd⟩ := hinfo i hci
      rw [deltaP_eq_one_of_mod_le_one hp hp3 hi3 hodd (Finset.mem_filter.mp hi).2, mul_one]
  have hrem_ge : 2 * (m - t) ≤ ∑ i ∈ partIcc n k, c i * (i % p) := by
    rw [show m - t = ∑ i ∈ I₁, c i by omega, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i hi ↦ by
        simpa only [mul_comm 2] using
          Nat.mul_le_mul_left (c i) (not_le.mp (Finset.mem_filter.mp hi).2)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hcarry1_ge : (2 * (m - t)) / p ≤ levelCarry p n k c 1 := by
    rw [levelCarry, pow_one]; exact Nat.div_le_div_right (hrem_ge.trans (Nat.le_add_left _ _))
  have hle_mul : 2 * m ≤ 2 * (m - t) + t * p := by
    have : 2 * t ≤ t * p := by simpa only [mul_comm p] using Nat.mul_le_mul_right t hp.two_le
    omega
  have hcomb : (2 * m) / p ≤ (2 * (m - t)) / p + t := by
    simpa only [Nat.add_mul_div_right _ _ hp.pos] using Nat.div_le_div_right (c := p) hle_mul
  omega

private lemma carry_one_delta_ge_factorization {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    ∑ i ∈ partIcc n k, ((c i)!).factorization p ≤
      levelCarry p n k c 1 + ∑ i ∈ partIcc n k, c i * deltaP p i := by
  rcases lt_or_ge m p with hmp | hmp
  · rw [sum_factorization_coord_eq_zero_of_lt hp hkn hmp hc hc1]; exact Nat.zero_le _
  · have := sum_factorization_coord_le hp hkn hm hc hc1
    have := div_pred_add_one_le_two_mul_div (three_le_of_mod_four_eq_three hp hp3) hmp
    have := two_mul_div_le_levelCarry_one_add_delta hp hp3 hkn hc hc1
    omega

private lemma carry_two_sum_ge_exp {p n k m e f : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m) (hn : e * p ^ 2 ≤ 2 * n)
    (hk1 : (f - 1) * p ^ 2 ≤ 2 * k - 1) (hk2 : 2 * k - 1 < f * p ^ 2)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    e ≤ (f - 1) + levelCarry p n k c 2 + ∑ i ∈ partIcc n k, c i * (i / p ^ 2) := by
  obtain ⟨_, hsumN⟩ := oddPartition_sums_on_Icc hkn hc hc1
  have htot : 2 * n + m - 1 = (2 * k - 1) + ∑ i ∈ partIcc n k, c i * i := by omega
  have hdiv_eq := div_sum_eq_add_carry (pow_pos hp.pos 2) (partIcc n k) c htot
  have hk_div : (2 * k - 1) / p ^ 2 = f - 1 := by
    apply le_antisymm
    · have : (2 * k - 1) / p ^ 2 < f := Nat.div_lt_of_lt_mul (by linarith [mul_comm f (p ^ 2)])
      omega
    · exact (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr hk1
  have hn_div : e ≤ (2 * n + m - 1) / p ^ 2 :=
    (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr (by omega)
  change e ≤ (f - 1) + ((2 * k - 1) % p ^ 2 + ∑ i ∈ partIcc n k, c i * (i % p ^ 2)) / p ^ 2 +
    ∑ i ∈ partIcc n k, c i * (i / p ^ 2)
  rw [hk_div] at hdiv_eq; omega

/-- Prime-power divisibility (cleared-denominator form) for the unsigned partition summand of
$R^{-1}(2n, 2k)$ modulo powers of a prime $p \equiv 3 \pmod{4}$: under $1 \le k \le n$,
$1 \le m$, $1 \le f$, $e p^2 \le 2n$, $(f - 1) p^2 \le 2k - 1 < f p^2$, and
$c \in \mathcal{P}^o_{2n - 2k + m, m}$ with $c_1 = 0$, $p^{e + 1}$ divides
$p^f F(n, k, m, c)$. -/
theorem romikRInvUnsignedTerm_mul_pow_dvd_of_mod_four_eq_three {p n k m e f : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp3 : p % 4 = 3) (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m) (hf : 1 ≤ f)
    (hn : e * p ^ 2 ≤ 2 * n) (hk1 : (f - 1) * p ^ 2 ≤ 2 * k - 1) (hk2 : 2 * k - 1 < f * p ^ 2)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((p ^ f : ℕ) : ℤ) * romikRInvUnsignedTerm romikU n k m c := by
  have hcarries := levelCarry_one_add_two_le hp hk hkn hm hc hc1
  have hp01 := carry_one_delta_ge_factorization hp hp3 hkn hm hc hc1
  have hCe := carry_two_sum_ge_exp hp hk hkn hm hn hk1 hk2 hc hc1
  have hexp : e + 1 ≤ f + unsignedKnownExp p n k m c := by rw [unsignedKnownExp]; omega
  have hmul : ((p ^ (f + unsignedKnownExp p n k m c) : ℕ) : ℤ) ∣
      ((p ^ f : ℕ) : ℤ) * romikRInvUnsignedTerm romikU n k m c := by
    rw [pow_add, Nat.cast_mul]
    exact mul_dvd_mul_left _ (pow_unsignedKnownExp_dvd hp hp3 hkn hc hc1)
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hexp)).trans hmul

/-- Integer prime-power divisibility for the unsigned partition summand of $R^{-1}(2n, 2k)$ modulo
powers of a prime $p \equiv 3 \pmod{4}$: under $1 \le k \le n$, $1 \le m$, $1 \le f$,
$e p^2 \le 2n$, $(f - 1) p^2 \le 2k - 1 < f p^2$, and $c \in \mathcal{P}^o_{2n - 2k + m, m}$ with
$c_1 = 0$, $p^{e + 1 - f}$ divides $F(n, k, m, c)$. -/
theorem romikRInvUnsignedTerm_dvd_of_mod_four_eq_three {p n k m e f : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp3 : p % 4 = 3) (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m) (hf : 1 ≤ f)
    (hn : e * p ^ 2 ≤ 2 * n) (hk1 : (f - 1) * p ^ 2 ≤ 2 * k - 1) (hk2 : 2 * k - 1 < f * p ^ 2)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    ((p ^ (e + 1 - f) : ℕ) : ℤ) ∣ romikRInvUnsignedTerm romikU n k m c :=
  pow_dvd_of_mul_pow_dvd hp
    (romikRInvUnsignedTerm_mul_pow_dvd_of_mod_four_eq_three
      hp hp3 hk hkn hm hf hn hk1 hk2 hc hc1)

private lemma romikV_dvd_of_two_mul_sub_one_quot_ge {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hk2 : 2 * k - 1 < p ^ 2) (hBA : (2 * k - 1) % p + 2 ≤ (2 * k - 1) / p) :
    (p : ℤ) ∣ romikV k := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  set A := (2 * k - 1) / p
  set B₀ := (2 * k - 1) % p
  have hAB : A * p + B₀ = 2 * k - 1 := by
    simpa only [mul_comm p] using Nat.div_add_mod (2 * k - 1) p
  have hA_lt : A < p := Nat.div_lt_of_lt_mul (by linarith [sq p] : 2 * k - 1 < p * p)
  have h2k : A * p + (B₀ + 1) = 2 * k := by omega
  rcases Nat.even_or_odd A with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd (B₀ + 1) with ⟨b, hb⟩ | ⟨b, hb⟩
  · have h1 : 2 * (a * p + b) = 2 * k := by rw [← h2k, ha, hb]; ring
    rw [show k = a * p + b by omega]
    exact romikV_klein_first hp hp2 (by omega) (by omega) (by omega)
  · exfalso
    have : 2 * (a * p + b) + 1 = 2 * k := by rw [← h2k, ha, hb]; ring
    omega
  · exfalso
    have : 2 * (a * (2 * u + 1) + u + b) + 1 = 2 * k := by rw [← h2k, ha, hu, hb]; ring
    omega
  · have hpu : (p + 1) / 2 = u + 1 := by omega
    have h1 : 2 * (a * p + (u + 1) + b) = 2 * k := by
      calc
        2 * (a * p + (u + 1) + b) = 2 * a * p + (2 * u + 1) + (2 * b + 1) := by ring
        _ = (2 * a + 1) * p + (2 * b + 1) := by rw [← hu]; ring
        _ = 2 * k := by rw [← ha, ← hb, h2k]
    rw [show k = a * p + (p + 1) / 2 + b by rw [hpu]; omega]
    exact romikV_klein_second hp hp2 (by omega) (by omega) (by omega)

private lemma div_lt_mod_of_deltaP_eq_zero {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hodd : Odd i) (hd0 : deltaP p i = 0) : i / p + 1 ≤ i % p := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  obtain ⟨j, hj⟩ := hodd
  have hnot : ¬ (p ^ 2 ≤ i ∨ (1 ≤ i / p ∧ i % p < i / p)) := fun h ↦ by
    have : deltaP p i = 1 := ite_eq_left h; omega
  set a := i / p
  set b := i % p
  have hab : a * p + b = i := by simpa only [mul_comm p] using Nat.div_add_mod i p
  have ha_le_b : a ≤ b := by
    rcases eq_or_ne a 0 with ha0 | ha0
    · omega
    · have : ¬ b < a := fun hlt ↦ hnot (Or.inr ⟨Nat.pos_of_ne_zero ha0, hlt⟩)
      omega
  have hab_ne : a ≠ b := fun heq ↦ by
    have : i = 2 * (a * (u + 1)) := by rw [← hab, hu, ← heq]; ring
    omega
  omega

/-- Strengthened prime-power divisibility when $2k - 1 < p^2$ ($f = 1$): for a prime
$p \equiv 3 \pmod{4}$, positive integers $k \le n$, $m \ge 1$, $e \ge 1$ with $e p^2 \le 2n$ and
$2k - 1 < p^2$, and $c \in \mathcal{P}^o_{2n - 2k + m, m}$ with $c_1 = 0$, $p^{e + 1}$ divides
$F(n, k, m, c) v(k)$. -/
theorem romikRInvUnsignedTerm_mul_romikV_dvd_of_mod_four_eq_three {p n k m e : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp3 : p % 4 = 3) (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m) (he : 1 ≤ e)
    (hn : e * p ^ 2 ≤ 2 * n) (hk2 : 2 * k - 1 < p ^ 2)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    ((p ^ (e + 1) : ℕ) : ℤ) ∣ romikRInvUnsignedTerm romikU n k m c * romikV k := by
  have hp2 : p ≠ 2 := by omega
  have hcarries := levelCarry_one_add_two_le hp hk hkn hm hc hc1
  have hCe := carry_two_sum_ge_exp hp hk hkn hm hn (f := 1) (by simp) (by simpa using hk2) hc hc1
  rw [Nat.sub_self, zero_add] at hCe
  have hdvd_E := pow_unsignedKnownExp_dvd hp hp3 hkn hc hc1
  rcases le_or_gt p m with hpm | hmp
  · have h1 := sum_factorization_coord_le hp hkn hm hc hc1
    have h2 := div_pred_add_one_le_two_mul_div (three_le_of_mod_four_eq_three hp hp3) hpm
    have h3 := two_mul_div_le_levelCarry_one_add_delta hp hp3 hkn hc hc1
    have hexp : e + 1 ≤ unsignedKnownExp p n k m c := by rw [unsignedKnownExp]; omega
    exact dvd_mul_of_dvd_left
      ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hexp)).trans hdvd_E) _
  · have hfac0 := sum_factorization_coord_eq_zero_of_lt hp hkn hmp hc hc1
    have hE_base : e + levelCarry p n k c 1 + ∑ i ∈ partIcc n k, c i * deltaP p i ≤
        unsignedKnownExp p n k m c := by rw [unsignedKnownExp]; omega
    by_cases hdelta_pos : 0 < ∑ i ∈ partIcc n k, c i * deltaP p i
    · exact dvd_mul_of_dvd_left
        ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))).trans hdvd_E) _
    set A := (2 * k - 1) / p
    set B₀ := (2 * k - 1) % p
    rcases le_or_gt (B₀ + 2) A with hBA | hAB_le
    · have hv := romikV_dvd_of_two_mul_sub_one_quot_ge hp hp2 hk hk2 hBA
      have hdvd_e := (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega : e ≤ _))).trans hdvd_E
      rw [pow_succ, Nat.cast_mul]; exact mul_dvd_mul hdvd_e hv
    · obtain ⟨_, hinfo⟩ := oddPartition_coord_info hkn hc hc1
      obtain ⟨hsumK, hsumN⟩ := oddPartition_sums_on_Icc hkn hc hc1
      have hsum_zero : ∀ i ∈ partIcc n k, c i * deltaP p i = 0 :=
        Finset.sum_eq_zero_iff.mp (by omega)
      have hsum_ab : (∑ i ∈ partIcc n k, c i * (i / p)) + m ≤
          ∑ i ∈ partIcc n k, c i * (i % p) := by
        rw [← hsumK, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rcases eq_or_ne (c i) 0 with hci | hci
        · simp [hci]
        · obtain ⟨_, _, hodd⟩ := hinfo i hci
          have hd0 := (Nat.mul_eq_zero.mp (hsum_zero i hi)).resolve_left hci
          simpa only [mul_add, mul_one] using
            Nat.mul_le_mul_left (c i) (div_lt_mod_of_deltaP_eq_zero hp hp2 hodd hd0)
      have htot_decomp := sum_eq_mod_add_div_mul p (partIcc n k) c
        (show 2 * n + m - 1 = (2 * k - 1) + ∑ i ∈ partIcc n k, c i * i by omega)
      have hge_p2 : p ^ 2 ≤ 2 * n + m - 1 := by
        have : 1 * p ^ 2 ≤ e * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) he
        omega
      have hp_le_Bsum : p ≤ B₀ + ∑ i ∈ partIcc n k, c i * (i % p) := by
        by_contra! hlt_p
        have hlt_A : A + ∑ i ∈ partIcc n k, c i * (i / p) ≤ p - 1 := by omega
        have hmul_le := Nat.mul_le_mul_right p hlt_A
        have hp_sq_eq : (p - 1) * p + p = p ^ 2 := by
          rw [← add_one_mul, Nat.sub_add_cancel hp.one_le, sq]
        change 2 * n + m - 1 =
          (B₀ + ∑ i ∈ partIcc n k, c i * (i % p)) + (A + ∑ i ∈ partIcc n k, c i * (i / p)) * p
          at htot_decomp
        omega
      have hK1_pos : 1 ≤ levelCarry p n k c 1 := by
        rw [levelCarry, pow_one]; exact Nat.div_pos hp_le_Bsum hp.pos
      exact dvd_mul_of_dvd_left
        ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))).trans hdvd_E) _

end UnsignedTermValuationBounds

section InverseMatrixDivisibility

private lemma oddPartitionTuples_zero_right_eq_empty {N : ℕ} (hN : 0 < N) :
    oddPartitionTuples N 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rcases (mem_partitionTuples.mp (mem_oddPartitionTuples.mp hc).1) with ⟨_, hsum0, hsumN⟩
  have hc0 := Finset.sum_eq_zero_iff.mp hsum0
  have : ∑ i ∈ Finset.Icc 1 N, i * c i = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hc0 i hi]
  omega

private lemma sq_quot_succ_bounds {p M : ℕ} (hp : p.Prime) :
    (M / p ^ 2) * p ^ 2 ≤ M ∧ M < (M / p ^ 2 + 1) * p ^ 2 := by
  refine ⟨Nat.div_mul_le_self M (p ^ 2), ?_⟩
  have := Nat.div_add_mod M (p ^ 2)
  have := Nat.mod_lt M (pow_pos hp.pos 2)
  nlinarith

/-- Prime-power divisibility (cleared-denominator form) for the inverse matrix entry
$R^{-1}(2n, 2k)$ modulo powers of a prime $p \equiv 3 \pmod{4}$: for all non-negative integers
$n, k, e, f$ with $k \le n$, $\lceil e p^2 / 2 \rceil \le n$, and $k < \lceil f p^2 / 2 \rceil$,
$p^{e + 1}$ divides $p^f R^{-1}(2n, 2k)$. -/
theorem romikRInv_two_mul_mul_pow_dvd_of_mod_four_eq_three {p n k e f : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (hkn : k ≤ n) (hn : (e * p ^ 2 + 1) / 2 ≤ n)
    (hk : k < (f * p ^ 2 + 1) / 2) :
    ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((p ^ f : ℕ) : ℤ) * romikRInv (2 * n) (2 * k) := by
  have h2n : e * p ^ 2 ≤ 2 * n := by generalize e * p ^ 2 = X at hn ⊢; omega
  have h2k : 2 * k < f * p ^ 2 := by generalize f * p ^ 2 = Y at hk ⊢; omega
  have hf_pos : 1 ≤ f := by rcases eq_or_ne f 0 with rfl | hf0 <;> [simp at h2k; omega]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have he0 : e = 0 := by
        rcases eq_or_ne e 0 with he0 | he0
        · exact he0
        · have : 1 ≤ e * p ^ 2 := Nat.mul_pos (Nat.pos_of_ne_zero he0) (pow_pos hp.pos 2)
          omega
      rw [he0, zero_add]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hf_pos)) _
    · rw [mul_zero, show 2 * n = (2 * n - 1) + 1 by omega, romikRInv_succ_zero, mul_zero]
      exact dvd_zero _
  · rcases eq_or_lt_of_le hkn with rfl | hk_lt
    · have hlt_e : e < f := lt_of_mul_lt_mul_right (lt_of_le_of_lt h2n h2k) (Nat.zero_le _)
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))) _
    · rw [romikRInv_two_mul_eq_sum_romikRInvUnsignedTerm hk_pos hkn, Finset.mul_sum]
      refine Finset.dvd_sum fun m _ ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [add_zero, oddPartitionTuples_zero_right_eq_empty (by omega), Finset.filter_empty,
          Finset.sum_empty, mul_zero]; exact dvd_zero _
      · rw [Finset.mul_sum]
        refine Finset.dvd_sum fun c hc ↦ ?_
        rw [Finset.mem_filter] at hc
        set f₀ := (2 * k - 1) / p ^ 2 + 1
        have hf₀_le : f₀ ≤ f := by
          have : (2 * k - 1) / p ^ 2 < f := Nat.div_lt_of_lt_mul
            (lt_of_le_of_lt (Nat.sub_le _ _) (by simpa only [mul_comm] using h2k))
          omega
        obtain ⟨hk1_f₀, hk2_f₀⟩ := sq_quot_succ_bounds (M := 2 * k - 1) hp
        have hbase := romikRInvUnsignedTerm_mul_pow_dvd_of_mod_four_eq_three hp hp3 hk_pos hkn
          hm_pos (Nat.le_add_left 1 _) h2n (by simpa [f₀] using hk1_f₀) hk2_f₀ hc.1 hc.2
        have hf_split : ((p ^ f : ℕ) : ℤ) = ((p ^ (f - f₀) : ℕ) : ℤ) * ((p ^ f₀ : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hf₀_le]
        rw [hf_split, show ((p ^ (f - f₀) : ℕ) : ℤ) * ((p ^ f₀ : ℕ) : ℤ) *
            ((-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * romikRInvUnsignedTerm romikU n k m c) =
          ((p ^ (f - f₀) : ℕ) : ℤ) * (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) *
            (((p ^ f₀ : ℕ) : ℤ) * romikRInvUnsignedTerm romikU n k m c) by ring]
        exact dvd_mul_of_dvd_right hbase _

/-- Integer prime-power divisibility for the inverse matrix entry $R^{-1}(2n, 2k)$ modulo powers
of a prime $p \equiv 3 \pmod{4}$: for all non-negative integers $n, k, e, f$ with $k \le n$,
$\lceil e p^2 / 2 \rceil \le n$, and $k < \lceil f p^2 / 2 \rceil$, $p^{e + 1 - f}$ divides
$R^{-1}(2n, 2k)$. -/
theorem romikRInv_two_mul_dvd_of_mod_four_eq_three {p n k e f : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (hkn : k ≤ n) (hn : (e * p ^ 2 + 1) / 2 ≤ n)
    (hk : k < (f * p ^ 2 + 1) / 2) :
    ((p ^ (e + 1 - f) : ℕ) : ℤ) ∣ romikRInv (2 * n) (2 * k) :=
  pow_dvd_of_mul_pow_dvd hp
    (romikRInv_two_mul_mul_pow_dvd_of_mod_four_eq_three hp hp3 hkn hn hk)

/-- Strengthened prime-power divisibility for $R^{-1}(2n, 2k) v(k)$ when $k < \lceil p^2 / 2 \rceil$
($f = 1$) and $e \ge 1$: for a prime $p \equiv 3 \pmod{4}$ and integers $k \le n$ with $e \ge 1$,
$\lceil e p^2 / 2 \rceil \le n$, and $k < \lceil p^2 / 2 \rceil$, $p^{e + 1}$ divides
$R^{-1}(2n, 2k) v(k)$. -/
theorem romikRInv_two_mul_mul_romikV_dvd_of_mod_four_eq_three {p n k e : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (he : 1 ≤ e) (hkn : k ≤ n) (hn : (e * p ^ 2 + 1) / 2 ≤ n)
    (hk : k < (p ^ 2 + 1) / 2) :
    ((p ^ (e + 1) : ℕ) : ℤ) ∣ romikRInv (2 * n) (2 * k) * romikV k := by
  have h2n : e * p ^ 2 ≤ 2 * n := by generalize e * p ^ 2 = X at hn ⊢; omega
  have h2k : 2 * k < p ^ 2 := by generalize p ^ 2 = Y at hk ⊢; omega
  have hn_pos : 1 ≤ n := by have := Nat.mul_pos he (pow_pos hp.pos 2); omega
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [mul_zero, show 2 * n = (2 * n - 1) + 1 by omega, romikRInv_succ_zero, zero_mul]
    exact dvd_zero _
  · have hk_lt_n : k < n := by have := Nat.le_mul_of_pos_left (p ^ 2) he; omega
    rw [romikRInv_two_mul_eq_sum_romikRInvUnsignedTerm hk_pos hkn, Finset.sum_mul]
    refine Finset.dvd_sum fun m _ ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [add_zero, oddPartitionTuples_zero_right_eq_empty (by omega), Finset.filter_empty,
        Finset.sum_empty, zero_mul]; exact dvd_zero _
    · rw [Finset.sum_mul]
      refine Finset.dvd_sum fun c hc ↦ ?_
      rw [Finset.mem_filter] at hc
      have hterm := romikRInvUnsignedTerm_mul_romikV_dvd_of_mod_four_eq_three
        hp hp3 hk_pos hkn hm_pos he h2n (by omega) hc.1 hc.2
      rw [show (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * romikRInvUnsignedTerm romikU n k m c * romikV k =
          (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) *
            (romikRInvUnsignedTerm romikU n k m c * romikV k) by ring]
      exact dvd_mul_of_dvd_right hterm _

/-- Counterexample showing that the $f = 1$ supplement of the inverse-matrix prime-power
divisibility bound does not extend to $e = 0$: at $(p, n, k, e, f) = (3, 1, 1, 0, 1)$, all
non-negative hypotheses hold while $3^{0 + 1} \nmid R^{-1}(2, 2) v(1) = 1$. -/
theorem exists_romikRInv_mul_romikV_not_dvd_at_zero :
    ∃ p n k : ℕ, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ k ∧ k ≤ n ∧
      (0 * p ^ 2 + 1) / 2 ≤ n ∧ k < (1 * p ^ 2 + 1) / 2 ∧
      ¬ (((p ^ (0 + 1) : ℕ) : ℤ) ∣ romikRInv (2 * n) (2 * k) * romikV k) := by
  refine ⟨3, 1, 1, by decide, by decide, le_rfl, le_rfl, by decide, by decide, ?_⟩
  rw [romikRInv_self, romikV_one]; norm_num

end InverseMatrixDivisibility

section RomikDModThreeFour

/-- Prime-power divisibility of Romik's sequence $(d(n))_{n \ge 0}$ for primes
$p \equiv 3 \pmod{4}$: for every prime $p \equiv 3 \pmod{4}$, integer $e \ge 2$, and
$n \ge \lceil (e - 1) p^2 / 2 \rceil$, $p^e$ divides $d(n)$. -/
theorem romikD_dvd_prime_pow_of_mod_four_eq_three {p e n : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (he : 2 ≤ e) (hn : ((e - 1) * p ^ 2 + 1) / 2 ≤ n) :
    ((p ^ e : ℕ) : ℤ) ∣ romikD n := by
  have hp2 : p ≠ 2 := by omega
  have h2n : (e - 1) * p ^ 2 ≤ 2 * n := by generalize (e - 1) * p ^ 2 = X at hn ⊢; omega
  have hn_pos : 1 ≤ n := by have := Nat.mul_pos (by omega : 0 < e - 1) (pow_pos hp.pos 2); omega
  rw [romikD_eq_sum_romikRInv_mul_romikV n]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [mul_zero, show 2 * n = (2 * n - 1) + 1 by omega, romikRInv_succ_zero, zero_mul]
    exact dvd_zero _
  · set f := (2 * k) / p ^ 2 + 1
    obtain ⟨h2k_ge, h2k_lt⟩ := sq_quot_succ_bounds (M := 2 * k) hp
    have hk_ceil : k < (f * p ^ 2 + 1) / 2 := by
      have h2k_lt' : 2 * k < f * p ^ 2 := h2k_lt
      generalize f * p ^ 2 = Y at h2k_lt' ⊢; omega
    rcases eq_or_lt_of_le (Nat.le_add_left 1 ((2 * k) / p ^ 2) : 1 ≤ f) with hf1 | hf2
    · have hf_eq : f = 1 := hf1.symm
      rw [hf_eq, one_mul] at hk_ceil
      have hdvd := romikRInv_two_mul_mul_romikV_dvd_of_mod_four_eq_three
        hp hp3 (e := e - 1) (by omega) (by omega) hn hk_ceil
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ e)] at hdvd
    · have hR := romikRInv_two_mul_mul_pow_dvd_of_mod_four_eq_three
        hp hp3 (e := e - 1) (f := f) (by omega) hn hk_ceil
      rw [Nat.sub_add_cancel (by omega : 1 ≤ e)] at hR
      have hk_ge_ceil : ((f - 1) * p ^ 2 + 1) / 2 ≤ k := by
        have h2k_ge' : (f - 1) * p ^ 2 ≤ 2 * k := by simpa [f] using h2k_ge
        generalize (f - 1) * p ^ 2 = X at h2k_ge' ⊢; omega
      obtain ⟨q, hq⟩ := romikV_dvd_prime_pow hp hp2 (by omega : 2 ≤ f) hk_ge_ceil
      rw [hq, show romikRInv (2 * n) (2 * k) * (((p ^ f : ℕ) : ℤ) * q) =
          (((p ^ f : ℕ) : ℤ) * romikRInv (2 * n) (2 * k)) * q by ring]
      exact dvd_mul_of_dvd_left hR q

/-- Modular congruence form of `romikD_dvd_prime_pow_of_mod_four_eq_three`: for every prime
$p \equiv 3 \pmod{4}$, integer $e \ge 2$, and $n \ge \lceil (e - 1) p^2 / 2 \rceil$,
$d(n) \equiv 0 \pmod{p^e}$. -/
theorem romikD_modEq_zero_prime_pow_of_mod_four_eq_three {p e n : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (he : 2 ≤ e) (hn : ((e - 1) * p ^ 2 + 1) / 2 ≤ n) :
    romikD n ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (romikD_dvd_prime_pow_of_mod_four_eq_three hp hp3 he hn)

end RomikDModThreeFour

end Papers.arxiv_2304_11471

end
