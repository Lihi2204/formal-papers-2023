module
/-
Source paper attribution (adapted work):
- Title: "Directed graphs of integers with arcs determined by an arithmetic function"
- Authors: Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam
- Source: arXiv:2303.13017 (v1), https://arxiv.org/abs/2303.13017v1
- Copyright © 2023 Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; modifications consist of formalizing definitions, theorems, and proofs in Lean 4.
- Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
  original authors or licensor.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2303_13017.Defs

/-!
# Divisor and Prime-Factor Function Arcs on Positive Integers

This module characterizes the out-neighborhood sets $\mathrm{Out}(g, n)$ of positive integers
(`ℕ+`) for the classical multiplicative and additive prime-factor arithmetic functions studied in
the second half of Section 2 of the source paper, stated on the canonical `PaperLib`
divisibility-arc carrier `ArithmeticFunction.arcOutSet` (recalled as
`Papers.arxiv_2303_13017.arcOutSet`) and proved under standard Lean axioms:

* the divisor-count function $\tau = \sigma_0$ (`ArithmeticFunction.sigma 0`),
* the distinct-prime-factor counting function $\omega$
  (`ArithmeticFunction.cardDistinctFactors`), and
* the prime-factor counting function with multiplicity $\Omega$
  (`ArithmeticFunction.cardFactors`).

## Main declarations

* `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_subset`: $\mathrm{Out}(\tau, n)$ is contained
  in $\{u \in \mathbb{N}^+ \mid \tau(n) \le u\}$.
* `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_eq_univ_iff`:
  $\mathrm{Out}(\tau, n) = \mathbb{N}^+$ if and only if $n = 1$.
* `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_prime_pow`: for every prime $p$ and
  $k \in \mathbb{N}$, $\mathrm{Out}(\tau, p^k) = \{u \in \mathbb{N}^+ \mid k + 1 \le u\}$.
* `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_compl_finite_iff`: $\mathrm{Out}(\tau, n)$ is
  cofinite in $\mathbb{N}^+$ if and only if $n = p^k$ for some prime $p$ and $k \in \mathbb{N}$.
* `Papers.arxiv_2303_13017.two_pow_mul_sigma_zero_mem_arcOutSet`,
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_infinite`:
  $2^\ell \tau(n) \in \mathrm{Out}(\tau, n)$ for every $\ell \in \mathbb{N}$, so
  $\mathrm{Out}(\tau, n)$ is always infinite.
* `Papers.arxiv_2303_13017.sigma_zero_add_one_notMem_arcOutSet`,
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_eq_setOf_ge_iff`: $\tau(n) + 1 \notin
  \mathrm{Out}(\tau, n)$ whenever $n$ is not of the form $p^k$, hence
  $\mathrm{Out}(\tau, n) = \{u \in \mathbb{N}^+ \mid \tau(n) \le u\}$ if and only if $n = p^k$ for
  some prime $p$ and $k \in \mathbb{N}$.
* `Papers.arxiv_2303_13017.arcOutSet_cardDistinctFactors_eq`,
  `Papers.arxiv_2303_13017.arcOutSet_cardDistinctFactors_compl_finite`,
  `Papers.arxiv_2303_13017.arcOutSet_cardDistinctFactors_eq_univ_iff`: exact formula
  $\mathrm{Out}(\omega, n) = \{u \in \mathbb{N}^+ \mid \omega(n) \le u\}$, unconditional
  cofiniteness, and fullness characterization $n = p^k$.
* `Papers.arxiv_2303_13017.arcOutSet_cardFactors_eq`,
  `Papers.arxiv_2303_13017.arcOutSet_cardFactors_compl_finite`,
  `Papers.arxiv_2303_13017.arcOutSet_cardFactors_eq_univ_iff`: exact formula
  $\mathrm{Out}(\Omega, n) = \{u \in \mathbb{N}^+ \mid \Omega(n) \le u\}$, unconditional
  cofiniteness, and fullness characterization $n = 1$ or $n$ prime.
* Concrete composite and prime-square separation benchmarks at $n = 6$ and $n = 4$:
  `Papers.arxiv_2303_13017.five_notMem_arcOutSet_sigma_zero_six`,
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_six_compl_infinite`,
  `Papers.arxiv_2303_13017.arcOutSet_cardDistinctFactors_six`,
  `Papers.arxiv_2303_13017.arcOutSet_cardFactors_six`,
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_four_ne_univ`,
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_four_compl_finite`,
  `Papers.arxiv_2303_13017.arcOutSet_cardDistinctFactors_four`, and
  `Papers.arxiv_2303_13017.arcOutSet_cardFactors_four_ne_univ`.

## Source correspondence

* Source: `arXiv:2303.13017v1` (`main.tex`, Section 2,
  lines 232–311).
* Theorem 6 (`\label{THM6}`, lines 234–266) and Equation (100) (`\label{100}`, line 255):
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_subset`,
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_eq_univ_iff`,
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_prime_pow`,
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_compl_finite_iff`,
  `Papers.arxiv_2303_13017.two_pow_mul_sigma_zero_mem_arcOutSet`, and
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_infinite`.
* Theorem 7 (unlabelled `\begin{theorem}`, lines 270–284):
  `Papers.arxiv_2303_13017.sigma_zero_add_one_notMem_arcOutSet` and
  `Papers.arxiv_2303_13017.arcOutSet_sigma_zero_eq_setOf_ge_iff`.
* Theorem 8 (`\label{thm7}`, lines 288–298) and Equation (31) (`\label{31}`, line 291):
  `Papers.arxiv_2303_13017.arcOutSet_cardDistinctFactors_eq`,
  `Papers.arxiv_2303_13017.arcOutSet_cardDistinctFactors_compl_finite`, and
  `Papers.arxiv_2303_13017.arcOutSet_cardDistinctFactors_eq_univ_iff`.
* Theorem 9 (unlabelled `\begin{theorem}`, lines 300–310) and Equation (32) (`\label{32}`,
  line 303): `Papers.arxiv_2303_13017.arcOutSet_cardFactors_eq`,
  `Papers.arxiv_2303_13017.arcOutSet_cardFactors_compl_finite`, and
  `Papers.arxiv_2303_13017.arcOutSet_cardFactors_eq_univ_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13017

open ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.omega ArithmeticFunction.Omega

section Helpers

private lemma compl_setOf_nat_le_finite (a : ℕ) :
    ({u : ℕ+ | a ≤ (u : ℕ)}ᶜ).Finite := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h : {u : ℕ+ | 0 ≤ (u : ℕ)} = Set.univ := by
      ext u
      simp
    rw [h, Set.compl_univ]
    exact Set.finite_empty
  · exact compl_setOf_le_finite ⟨a, ha⟩

private lemma setOf_nat_le_eq_univ_iff (a : ℕ) :
    {u : ℕ+ | a ≤ (u : ℕ)} = Set.univ ↔ a ≤ 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · let a' : ℕ+ := ⟨a, ha⟩
    have h : {u : ℕ+ | a ≤ (u : ℕ)} = {u : ℕ+ | a' ≤ u} := rfl
    rw [h, setOf_le_eq_univ_iff a', ← PNat.coe_inj]
    change a = 1 ↔ a ≤ 1
    omega

private lemma exists_pnat_eq_prime_pow_iff (n : ℕ+) :
    (∃ (p : ℕ+) (k : ℕ), p.Prime ∧ n = p ^ k) ↔
      ∃ (p : ℕ+) (k : ℕ), p.Prime ∧ p ^ k = n :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

private lemma exists_pnat_eq_prime_pow_iff_nat (n : ℕ+) :
    (∃ (p : ℕ+) (k : ℕ), p.Prime ∧ n = p ^ k) ↔
      ∃ (p k : ℕ), p.Prime ∧ (n : ℕ) = p ^ k := by
  rw [exists_pnat_eq_prime_pow_iff, exists_pnat_prime_pow_iff_nat]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

private lemma exists_pnat_eq_prime_pow_iff_eq_one_or_isPrimePow (n : ℕ+) :
    (∃ (p : ℕ+) (k : ℕ), p.Prime ∧ n = p ^ k) ↔ n = 1 ∨ IsPrimePow (n : ℕ) := by
  rw [exists_pnat_eq_prime_pow_iff, exists_pnat_prime_pow_iff_eq_one_or_isPrimePow]

end Helpers

section DivisorArcs

private lemma sigma_zero_mono_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    σ 0 m ≤ σ 0 n := by
  rw [sigma_zero_apply, sigma_zero_apply]
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd hn hdvd)

private lemma sigma_zero_prime {q : ℕ} (hq : q.Prime) : σ 0 q = 2 := by
  simpa using sigma_zero_apply_prime_pow (i := 1) hq

private lemma two_le_sigma_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) : 2 ≤ σ 0 m := by
  have hpos : 0 < σ 0 m := sigma_pos 0 m (by omega)
  have hne : σ 0 m ≠ 1 := by
    rw [ne_eq, sigma_eq_one_iff]
    omega
  omega

/-- Every element of $\mathrm{Out}(\sigma_0, n)$ is at least $\sigma_0(n)$. -/
theorem arcOutSet_sigma_zero_subset (n : ℕ+) :
    arcOutSet (σ 0) n ⊆ {u : ℕ+ | σ 0 n ≤ (u : ℕ)} := by
  intro u hu
  obtain ⟨N, hN, hdvd, hσ⟩ := mem_arcOutSet_iff_nat.mp hu
  change σ 0 n ≤ (u : ℕ)
  rw [← hσ]
  exact sigma_zero_mono_of_dvd hN.ne' hdvd

/-- The out-neighborhood $\mathrm{Out}(\sigma_0, n)$ equals all of `ℕ+` if and only if `n = 1`. -/
theorem arcOutSet_sigma_zero_eq_univ_iff (n : ℕ+) :
    arcOutSet (σ 0) n = Set.univ ↔ n = 1 := by
  constructor
  · intro h
    have h1 : (1 : ℕ+) ∈ arcOutSet (σ 0) n := by simp [h]
    have hle : σ 0 n ≤ 1 := arcOutSet_sigma_zero_subset n h1
    have hpos : 0 < σ 0 n := sigma_pos 0 n n.ne_zero
    have heq : σ 0 n = 1 := by omega
    exact PNat.coe_eq_one_iff.mp ((sigma_eq_one_iff 0 n).mp heq)
  · rintro rfl
    rw [Set.eq_univ_iff_forall]
    intro u
    refine mem_arcOutSet_iff_nat.mpr ⟨2 ^ ((u : ℕ) - 1), by positivity, one_dvd _, ?_⟩
    rw [sigma_zero_apply_prime_pow Nat.prime_two]
    have hupos : 0 < (u : ℕ) := u.pos
    omega

/-- For any prime `p : ℕ+` and exponent `k : ℕ`, the out-neighborhood
$\mathrm{Out}(\sigma_0, p^k)$ is the upper ray `{u : ℕ+ | k + 1 ≤ (u : ℕ)}`. -/
theorem arcOutSet_sigma_zero_prime_pow {p : ℕ+} (hp : p.Prime) (k : ℕ) :
    arcOutSet (σ 0) (p ^ k) = {u : ℕ+ | k + 1 ≤ (u : ℕ)} := by
  have hp' : (p : ℕ).Prime := hp
  apply Set.Subset.antisymm
  · intro u hu
    have hle := arcOutSet_sigma_zero_subset (p ^ k) hu
    change σ 0 ((p ^ k : ℕ+) : ℕ) ≤ (u : ℕ) at hle
    rwa [PNat.pow_coe, sigma_zero_apply_prime_pow hp'] at hle
  · intro u hu
    change k + 1 ≤ (u : ℕ) at hu
    refine mem_arcOutSet_iff_nat.mpr ⟨(p : ℕ) ^ ((u : ℕ) - 1), pow_pos p.pos _, ?_, ?_⟩
    · rw [PNat.pow_coe]
      exact Nat.pow_dvd_pow (p : ℕ) (by omega)
    · rw [sigma_zero_apply_prime_pow hp']
      omega

/-- The out-neighborhood $\mathrm{Out}(\sigma_0, n)$ is cofinite in `ℕ+` if and only if `n = p ^ k`
for some prime `p : ℕ+` and nonnegative integer `k : ℕ`. -/
theorem arcOutSet_sigma_zero_compl_finite_iff (n : ℕ+) :
    (arcOutSet (σ 0) n)ᶜ.Finite ↔ ∃ (p : ℕ+) (k : ℕ), p.Prime ∧ n = p ^ k := by
  constructor
  · intro hfin
    obtain ⟨B, hB⟩ := (hfin.image PNat.val).bddAbove
    obtain ⟨q, hBq, hq⟩ := Nat.exists_infinite_primes (B + 1)
    let u : ℕ+ := ⟨q, hq.pos⟩
    have hu : u ∈ arcOutSet (σ 0) n := by
      by_contra hnot
      have hle : q ≤ B := hB ⟨u, hnot, rfl⟩
      omega
    obtain ⟨N, hN, hdvd, hσN⟩ := mem_arcOutSet_iff_nat.mp hu
    change σ 0 N = q at hσN
    have hN1 : N ≠ 1 := by
      rintro rfl
      rw [sigma_one] at hσN
      exact hq.ne_one hσN.symm
    let p : ℕ := N.minFac
    let a : ℕ := N.factorization p
    let m : ℕ := ordCompl[p] N
    have hp : p.Prime := Nat.minFac_prime hN1
    have hpN : p ∣ N := Nat.minFac_dvd N
    have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hN.ne').mp hpN
    have hdecomp : p ^ a * m = N := Nat.ordProj_mul_ordCompl_eq_self N p
    have hcop : (p ^ a).Coprime m := (Nat.coprime_ordCompl hp hN.ne').pow_left a
    have hmult : (a + 1) * σ 0 m = q := by
      calc
        (a + 1) * σ 0 m = σ 0 (p ^ a * m) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_zero_apply_prime_pow hp]
        _ = σ 0 N := by rw [hdecomp]
        _ = q := hσN
    have hdvd_q : a + 1 ∣ q := ⟨σ 0 m, hmult.symm⟩
    have heq_q : a + 1 = q := by
      rcases hq.eq_one_or_self_of_dvd _ hdvd_q with h1 | hself
      · omega
      · exact hself
    have hord_sigma : σ 0 m = 1 := by
      rw [heq_q] at hmult
      exact Nat.eq_of_mul_eq_mul_left hq.pos (hmult.trans (mul_one q).symm)
    have hord_one : m = 1 := (sigma_eq_one_iff 0 m).mp hord_sigma
    have hN_pow : N = p ^ a := by
      rw [← hdecomp, hord_one, mul_one]
    rw [hN_pow] at hdvd
    obtain ⟨k, _, hnk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact (exists_pnat_eq_prime_pow_iff_nat n).mpr ⟨p, k, hp, hnk⟩
  · rintro ⟨p, k, hp, rfl⟩
    rw [arcOutSet_sigma_zero_prime_pow hp k]
    exact compl_setOf_nat_le_finite (k + 1)

/-- For every positive integer `n : ℕ+` and `ℓ : ℕ`, the value $2^\ell \sigma_0(n)$ belongs to
$\mathrm{Out}(\sigma_0, n)$. -/
theorem two_pow_mul_sigma_zero_mem_arcOutSet (n : ℕ+) (ℓ : ℕ) :
    (⟨2 ^ ℓ * σ 0 n, by positivity⟩ : ℕ+) ∈ arcOutSet (σ 0) n := by
  induction ℓ with
  | zero =>
    have h0 : (⟨2 ^ 0 * σ 0 n, by positivity⟩ : ℕ+) = ⟨σ 0 n, by positivity⟩ := by
      ext
      simp
    rw [h0]
    exact self_apply_mem_arcOutSet (by positivity)
  | succ ℓ ih =>
    obtain ⟨N, hN, hdvd, hσN⟩ := mem_arcOutSet_iff_nat.mp ih
    change σ 0 N = 2 ^ ℓ * σ 0 n at hσN
    obtain ⟨q, hNq, hq⟩ := Nat.exists_infinite_primes (N + 1)
    have hnotdvd : ¬q ∣ N := fun h ↦ by
      have := Nat.le_of_dvd hN h
      omega
    have hcop : q.Coprime N := hq.coprime_iff_not_dvd.mpr hnotdvd
    refine mem_arcOutSet_iff_nat.mpr
      ⟨q * N, mul_pos hq.pos hN, dvd_mul_of_dvd_right hdvd q, ?_⟩
    change σ 0 (q * N) = 2 ^ (ℓ + 1) * σ 0 n
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_zero_prime hq, hσN, pow_succ',
      mul_assoc]

/-- For every positive integer `n : ℕ+`, the out-neighborhood $\mathrm{Out}(\sigma_0, n)$ is
infinite. -/
theorem arcOutSet_sigma_zero_infinite (n : ℕ+) : (arcOutSet (σ 0) n).Infinite := by
  let f : ℕ → ℕ+ := fun ℓ ↦ ⟨2 ^ ℓ * σ 0 n, by positivity⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : 2 ^ a * σ 0 n = 2 ^ b * σ 0 n := congrArg PNat.val hab
    have hpow : 2 ^ a = 2 ^ b := Nat.eq_of_mul_eq_mul_right (by positivity) hval
    exact Nat.pow_right_injective (by norm_num) hpow
  exact (Set.infinite_range_of_injective hinj).mono
    (Set.range_subset_iff.mpr (two_pow_mul_sigma_zero_mem_arcOutSet n))

/-- Whenever `n : ℕ+` is not of the form `p ^ k` for a prime `p` and `k : ℕ`, the value
$\sigma_0(n) + 1$ does not belong to $\mathrm{Out}(\sigma_0, n)$. -/
theorem sigma_zero_add_one_notMem_arcOutSet {n : ℕ+}
    (hn : ¬∃ (p : ℕ+) (k : ℕ), p.Prime ∧ n = p ^ k) :
    (⟨σ 0 n + 1, by positivity⟩ : ℕ+) ∉ arcOutSet (σ 0) n := by
  rw [exists_pnat_eq_prime_pow_iff_eq_one_or_isPrimePow, not_or] at hn
  obtain ⟨hn_ne1, hnp⟩ := hn
  have hn1 : (n : ℕ) ≠ 1 := mt PNat.coe_eq_one_iff.mp hn_ne1
  have hn2 : 2 ≤ (n : ℕ) := by
    have := n.pos
    omega
  intro hmem
  obtain ⟨N, hN, ⟨q, rfl⟩, hσ⟩ := mem_arcOutSet_iff_nat.mp hmem
  change σ 0 ((n : ℕ) * q) = σ 0 n + 1 at hσ
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hN
  have hq2 : 2 ≤ q := by
    rcases eq_or_ne q 1 with rfl | hq1
    · rw [mul_one] at hσ
      omega
    · omega
  by_cases hcop : (n : ℕ).Coprime q
  · have hmult : σ 0 ((n : ℕ) * q) = σ 0 n * σ 0 q :=
      isMultiplicative_sigma.map_mul_of_coprime hcop
    have hσn : 2 ≤ σ 0 n := two_le_sigma_zero_of_two_le hn2
    have hσq : 2 ≤ σ 0 q := two_le_sigma_zero_of_two_le hq2
    have hge : σ 0 n * 2 ≤ σ 0 n * σ 0 q := Nat.mul_le_mul_left (σ 0 n) hσq
    omega
  · have hgcd_ne1 : Nat.gcd (n : ℕ) q ≠ 1 := hcop
    let r : ℕ := (Nat.gcd (n : ℕ) q).minFac
    have hr : r.Prime := Nat.minFac_prime hgcd_ne1
    have hr_gcd : r ∣ Nat.gcd (n : ℕ) q := Nat.minFac_dvd _
    have hrq : r ∣ q := dvd_trans hr_gcd (Nat.gcd_dvd_right (n : ℕ) q)
    let e : ℕ := (n : ℕ).factorization r
    let m : ℕ := ordCompl[r] (n : ℕ)
    have hdecomp : r ^ e * m = (n : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) r
    have hcop_m : r.Coprime m := Nat.coprime_ordCompl hr n.ne_zero
    have hm_ne1 : m ≠ 1 := fun hm1 ↦
      hnp ((exists_ordCompl_eq_one_iff_isPrimePow hn1).mpr ⟨r, hr, hm1⟩)
    have hm_pos : 0 < m := Nat.ordCompl_pos r n.ne_zero
    have hσm : 2 ≤ σ 0 m := two_le_sigma_zero_of_two_le (by omega)
    have hσn_eq : σ 0 n = (e + 1) * σ 0 m := by
      rw [← hdecomp, isMultiplicative_sigma.map_mul_of_coprime (hcop_m.pow_left e),
        sigma_zero_apply_prime_pow hr]
    have hnr_eq : (n : ℕ) * r = r ^ (e + 1) * m := by
      calc
        (n : ℕ) * r = r ^ e * m * r := by rw [hdecomp]
        _ = r ^ e * r * m := by ring
        _ = r ^ (e + 1) * m := by rw [pow_succ]
    have hσnr_eq : σ 0 ((n : ℕ) * r) = (e + 2) * σ 0 m := by
      rw [hnr_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop_m.pow_left (e + 1)),
        sigma_zero_apply_prime_pow hr]
    have hmono : σ 0 ((n : ℕ) * r) ≤ σ 0 ((n : ℕ) * q) :=
      sigma_zero_mono_of_dvd hN.ne' (mul_dvd_mul_left (n : ℕ) hrq)
    have hstep : (e + 2) * σ 0 m = σ 0 n + σ 0 m := by
      rw [hσn_eq]
      ring
    omega

/-- The inclusion
$\mathrm{Out}(\sigma_0, n) \subseteq \{u \in \mathbb{N}^+ \mid \sigma_0(n) \le u\}$ is an equality
if and only if `n = p ^ k` for some prime `p : ℕ+` and `k : ℕ`. -/
theorem arcOutSet_sigma_zero_eq_setOf_ge_iff (n : ℕ+) :
    arcOutSet (σ 0) n = {u : ℕ+ | σ 0 n ≤ (u : ℕ)} ↔
      ∃ (p : ℕ+) (k : ℕ), p.Prime ∧ n = p ^ k := by
  constructor
  · intro heq
    by_contra hn
    have hmem : (⟨σ 0 n + 1, by positivity⟩ : ℕ+) ∈ {u : ℕ+ | σ 0 n ≤ (u : ℕ)} :=
      Nat.le_succ (σ 0 n)
    rw [← heq] at hmem
    exact sigma_zero_add_one_notMem_arcOutSet hn hmem
  · rintro ⟨p, k, hp, rfl⟩
    have hp' : (p : ℕ).Prime := hp
    rw [arcOutSet_sigma_zero_prime_pow hp k, PNat.pow_coe, sigma_zero_apply_prime_pow hp']

end DivisorArcs

section OmegaArcs

private lemma exists_dvd_cardDistinctFactors_eq_add (n : ℕ+) (d : ℕ) :
    ∃ N : ℕ+, n ∣ N ∧ ω N = ω n + d := by
  induction d with
  | zero => exact ⟨n, dvd_refl n, by simp⟩
  | succ d ih =>
    obtain ⟨N, hdvd, hω⟩ := ih
    obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes ((N : ℕ) + 1)
    have hnotdvd : ¬p ∣ (N : ℕ) := fun h ↦ by
      have := Nat.le_of_dvd N.pos h
      omega
    have hcop : (N : ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr hnotdvd).symm
    let M : ℕ+ := ⟨(N : ℕ) * p, mul_pos N.pos hp.pos⟩
    refine ⟨M, dvd_trans hdvd (PNat.dvd_iff.mpr (dvd_mul_right (N : ℕ) p)), ?_⟩
    change ω ((N : ℕ) * p) = ω n + (d + 1)
    rw [cardDistinctFactors_mul hcop, cardDistinctFactors_apply_prime hp, hω, add_assoc]

/-- For every positive integer `n : ℕ+`, the out-neighborhood $\mathrm{Out}(\omega, n)$ equals the
upper ray `{u : ℕ+ | ω n ≤ (u : ℕ)}`. -/
theorem arcOutSet_cardDistinctFactors_eq (n : ℕ+) :
    arcOutSet ω n = {u : ℕ+ | ω n ≤ (u : ℕ)} := by
  ext u
  constructor
  · intro hu
    obtain ⟨N, hN, hdvd, hω⟩ := mem_arcOutSet_iff_nat.mp hu
    change ω n ≤ (u : ℕ)
    rw [← hω, cardDistinctFactors_eq_card_primeFactors, cardDistinctFactors_eq_card_primeFactors]
    exact Finset.card_le_card (Nat.primeFactors_mono hdvd hN.ne')
  · intro hu
    change ω n ≤ (u : ℕ) at hu
    obtain ⟨N, hdvd, hω⟩ := exists_dvd_cardDistinctFactors_eq_add n ((u : ℕ) - ω n)
    refine mem_arcOutSet_iff.mpr ⟨N, hdvd, ?_⟩
    omega

/-- For every positive integer `n : ℕ+`, the out-neighborhood $\mathrm{Out}(\omega, n)$ is
cofinite in `ℕ+`. -/
theorem arcOutSet_cardDistinctFactors_compl_finite (n : ℕ+) :
    (arcOutSet ω n)ᶜ.Finite := by
  rw [arcOutSet_cardDistinctFactors_eq]
  exact compl_setOf_nat_le_finite (ω n)

/-- The out-neighborhood $\mathrm{Out}(\omega, n)$ equals all of `ℕ+` if and only if `n = p ^ k`
for some prime `p : ℕ+` and `k : ℕ`. -/
theorem arcOutSet_cardDistinctFactors_eq_univ_iff (n : ℕ+) :
    arcOutSet ω n = Set.univ ↔ ∃ (p : ℕ+) (k : ℕ), p.Prime ∧ n = p ^ k := by
  rw [arcOutSet_cardDistinctFactors_eq, setOf_nat_le_eq_univ_iff,
    exists_pnat_eq_prime_pow_iff_eq_one_or_isPrimePow]
  have hle : ω n ≤ 1 ↔ ω n = 0 ∨ ω n = 1 := by omega
  rw [hle, cardDistinctFactors_eq_zero, cardDistinctFactors_eq_one_iff]
  have hn_pos : 0 < (n : ℕ) := n.pos
  have hn_le : (n : ℕ) ≤ 1 ↔ n = 1 := by
    rw [← PNat.coe_eq_one_iff]
    omega
  rw [hn_le]

/-- For every positive integer `n : ℕ+`, the out-neighborhood $\mathrm{Out}(\Omega, n)$ equals the
upper ray `{u : ℕ+ | Ω n ≤ (u : ℕ)}`. -/
theorem arcOutSet_cardFactors_eq (n : ℕ+) :
    arcOutSet Ω n = {u : ℕ+ | Ω n ≤ (u : ℕ)} := by
  ext u
  constructor
  · intro hu
    obtain ⟨N, hN, ⟨q, rfl⟩, hΩ⟩ := mem_arcOutSet_iff_nat.mp hu
    have hq : q ≠ 0 := right_ne_zero_of_mul hN.ne'
    change Ω n ≤ (u : ℕ)
    rw [← hΩ, cardFactors_mul n.ne_zero hq]
    exact Nat.le_add_right _ _
  · intro hu
    change Ω n ≤ (u : ℕ) at hu
    let d : ℕ := (u : ℕ) - Ω n
    refine mem_arcOutSet_iff_nat.mpr ⟨(n : ℕ) * 2 ^ d, by positivity, dvd_mul_right _ _, ?_⟩
    rw [cardFactors_mul n.ne_zero (by positivity), cardFactors_apply_prime_pow Nat.prime_two]
    omega

/-- For every positive integer `n : ℕ+`, the out-neighborhood $\mathrm{Out}(\Omega, n)$ is
cofinite in `ℕ+`. -/
theorem arcOutSet_cardFactors_compl_finite (n : ℕ+) :
    (arcOutSet Ω n)ᶜ.Finite := by
  rw [arcOutSet_cardFactors_eq]
  exact compl_setOf_nat_le_finite (Ω n)

/-- The out-neighborhood $\mathrm{Out}(\Omega, n)$ equals all of `ℕ+` if and only if `n = 1` or
`n` is prime. -/
theorem arcOutSet_cardFactors_eq_univ_iff (n : ℕ+) :
    arcOutSet Ω n = Set.univ ↔ n = 1 ∨ n.Prime := by
  rw [arcOutSet_cardFactors_eq, setOf_nat_le_eq_univ_iff]
  have hle : Ω n ≤ 1 ↔ Ω n = 0 ∨ Ω n = 1 := by omega
  rw [hle, cardFactors_eq_zero_iff_eq_zero_or_one, cardFactors_eq_one_iff_prime]
  simp only [n.ne_zero, false_or, PNat.coe_eq_one_iff]
  rfl

end OmegaArcs

section Benchmarks

private lemma cardDistinctFactors_six : ω 6 = 2 := by
  have hcop : Nat.Coprime 2 3 := by decide
  rw [show (6 : ℕ) = 2 * 3 from rfl, cardDistinctFactors_mul hcop,
    cardDistinctFactors_apply_prime Nat.prime_two, cardDistinctFactors_apply_prime Nat.prime_three]

private lemma six_not_prime_pow : ¬∃ (p : ℕ+) (k : ℕ), p.Prime ∧ (6 : ℕ+) = p ^ k := by
  rw [exists_pnat_eq_prime_pow_iff_eq_one_or_isPrimePow, not_or]
  refine ⟨by decide, ?_⟩
  change ¬IsPrimePow 6
  rw [← cardDistinctFactors_eq_one_iff, cardDistinctFactors_six]
  decide

/-- Concrete gap benchmark for the composite non-prime-power `n = 6`: although `σ 0 6 = 4 ≤ 5`,
`5` does not belong to $\mathrm{Out}(\sigma_0, 6)$. -/
theorem five_notMem_arcOutSet_sigma_zero_six : (5 : ℕ+) ∉ arcOutSet (σ 0) 6 := by
  have hσ6 : σ 0 6 = 4 := by
    have hcop : Nat.Coprime 2 3 := by decide
    rw [show (6 : ℕ) = 2 * 3 from rfl, isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_zero_prime Nat.prime_two, sigma_zero_prime Nat.prime_three]
    rfl
  have h5 : (5 : ℕ+) = ⟨σ 0 (6 : ℕ+) + 1, by positivity⟩ := by
    apply PNat.eq
    change 5 = σ 0 6 + 1
    omega
  rw [h5]
  exact sigma_zero_add_one_notMem_arcOutSet six_not_prime_pow

/-- For the composite non-prime-power `n = 6`, the complement of $\mathrm{Out}(\sigma_0, 6)$ in
`ℕ+` is infinite. -/
theorem arcOutSet_sigma_zero_six_compl_infinite : (arcOutSet (σ 0) 6)ᶜ.Infinite := by
  rw [Set.Infinite, arcOutSet_sigma_zero_compl_finite_iff]
  exact six_not_prime_pow

/-- Exact evaluation $\mathrm{Out}(\omega, 6) = \{u \in \mathbb{N}^+ \mid 2 \le u\}$. -/
theorem arcOutSet_cardDistinctFactors_six :
    arcOutSet ω 6 = {u : ℕ+ | 2 ≤ (u : ℕ)} := by
  rw [arcOutSet_cardDistinctFactors_eq]
  change {u : ℕ+ | ω 6 ≤ (u : ℕ)} = {u : ℕ+ | 2 ≤ (u : ℕ)}
  rw [cardDistinctFactors_six]

/-- Exact evaluation $\mathrm{Out}(\Omega, 6) = \{u \in \mathbb{N}^+ \mid 2 \le u\}$. -/
theorem arcOutSet_cardFactors_six :
    arcOutSet Ω 6 = {u : ℕ+ | 2 ≤ (u : ℕ)} := by
  have hΩ6 : Ω 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, cardFactors_mul (by decide) (by decide),
      cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]
  rw [arcOutSet_cardFactors_eq]
  change {u : ℕ+ | Ω 6 ≤ (u : ℕ)} = {u : ℕ+ | 2 ≤ (u : ℕ)}
  rw [hΩ6]

/-- For the prime square `n = 4`, $\mathrm{Out}(\sigma_0, 4)$ is a proper subset of `ℕ+`. -/
theorem arcOutSet_sigma_zero_four_ne_univ : arcOutSet (σ 0) 4 ≠ Set.univ := by
  rw [ne_eq, arcOutSet_sigma_zero_eq_univ_iff]
  decide

/-- For the prime square `n = 4`, $\mathrm{Out}(\sigma_0, 4)$ is cofinite in `ℕ+`. -/
theorem arcOutSet_sigma_zero_four_compl_finite : (arcOutSet (σ 0) 4)ᶜ.Finite := by
  rw [arcOutSet_sigma_zero_compl_finite_iff]
  exact ⟨2, 2, PNat.prime_two, rfl⟩

/-- For the prime square `n = 4`, $\mathrm{Out}(\omega, 4)$ equals all of `ℕ+`. -/
theorem arcOutSet_cardDistinctFactors_four : arcOutSet ω 4 = Set.univ := by
  rw [arcOutSet_cardDistinctFactors_eq_univ_iff]
  exact ⟨2, 2, PNat.prime_two, rfl⟩

/-- For the prime square `n = 4`, $\mathrm{Out}(\Omega, 4)$ is a proper subset of `ℕ+`,
separating fullness of $\mathrm{Out}(\Omega, n)$ from fullness of $\mathrm{Out}(\omega, n)$. -/
theorem arcOutSet_cardFactors_four_ne_univ : arcOutSet Ω 4 ≠ Set.univ := by
  rw [ne_eq, arcOutSet_cardFactors_eq_univ_iff, not_or]
  refine ⟨by decide, ?_⟩
  change ¬(4 : ℕ).Prime
  decide

end Benchmarks

end Papers.arxiv_2303_13017
