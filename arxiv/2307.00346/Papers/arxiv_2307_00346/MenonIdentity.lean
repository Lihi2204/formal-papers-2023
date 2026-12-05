module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, K Vishnu Namboothiri, "A
   Menon-type Identity derived using Cohen-Ramanujan sum", arXiv:2307.00346 (v1),
   https://arxiv.org/abs/2307.00346v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00346.Preliminaries

import Papers.arxiv_2307_00346.TotientIdentities

/-!
# Menon-Type Identity via Cohen–Ramanujan Sums

This module formalizes the harmonic derivation of the Menon-type generalized GCD identity from
Section 3 (lines 169–246) of Arya Chandran and K Vishnu Namboothiri, *A Menon-type Identity derived
using Cohen-Ramanujan sum* (`arXiv:2307.00346v1`), together with its classical specialization at
$s = 1$ and composite higher-power evaluations at $n = 6, s = 2$:

1. **Additive character orthogonality and exponential generalized GCD sum**: proves full-period
   orthogonality $M^{-1} \sum_{k=1}^M e^{2\pi i n k / M} = \mathbf{1}_{M \mid n}$
   (`sum_Icc_exp_two_pi_I_mul_div`, `inv_mul_sum_Icc_exp_two_pi_I_mul_div`), and derives
   $\sum_{b=1}^{n^s} (b, n^s)_s\,e^{2\pi i b j / n^s} =
   \sum_{d^s \mid (j, n^s)_s} d^s\,\Phi_s(n^s / d^s)$ for all $j \in \mathbb{Z}$
   (`sum_Icc_genGcd_mul_exp_int_eq`), for positive integers $n, s, j$
   (`sum_Icc_genGcd_mul_exp_eq`), and in $s$-th power divisor indexing
   (`sum_Icc_genGcd_mul_exp_eq_sum_powDivisors`).
2. **Cohen–Ramanujan harmonic expansion and divisor-fiber reduction**: expands the Menon-type sum
   $\sum_{1 \le a \le n^s,\, (a, n^s)_s = 1} (a - 1, n^s)_s$ via character orthogonality modulo
   $n^s$ and evenness $c_n^s(-j) = c_n^s(j)$ (`menonTypeSum_eq_sum_cohenRamanujanSum`), then
   partitions $j \in \{1, \dots, n^s\}$ into generalized-GCD fibers $j = t\,\delta^s$
   ($\delta \mid n$, $(t, (n / \delta)^s)_s = 1$) and applies the Cohen–Hölder formula together
   with $c_{n / \delta}^s(1) = \mu(n / \delta)$ to obtain the Möbius-square divisor reduction
   (`menonTypeSum_eq_sum_moebius_sq_divisors`).
3. **Menon-type identity, classical specialization, and composite $s = 2$ witnesses**: completes
   the proof of $\sum_{1 \le a \le n^s,\, (a, n^s)_s = 1} (a - 1, n^s)_s = \Phi_s(n^s)\,\tau_s(n^s)$
   (`sum_intGenGcd_sub_one_eq_kleeTotient_mul_powDivisorCount` and
   `sum_genGcd_sub_one_eq_kleeTotient_mul_powDivisorCount`) by divisor reindexing and the
   reciprocal Klee-totient Möbius-square identity (`pow_div_kleeTotient_pow_eq_sum_moebius_sq`),
   recovers classical Menon's identity at $s = 1$ (`sum_genGcd_sub_one_one_right`), and evaluates
   the composite $s = 2, n = 6$ case to $96$ (`sum_intGenGcd_sub_one_two_six` and
   `sum_genGcd_sub_one_two_six`).

## Main declarations

- `Papers.arxiv_2307_00346.sum_Icc_exp_two_pi_I_mul_div`,
  `Papers.arxiv_2307_00346.inv_mul_sum_Icc_exp_two_pi_I_mul_div`: additive character-sum
  orthogonality modulo $M$.
- `Papers.arxiv_2307_00346.sum_Icc_genGcd_mul_exp_int_eq`,
  `Papers.arxiv_2307_00346.sum_Icc_genGcd_mul_exp_eq`,
  `Papers.arxiv_2307_00346.sum_Icc_genGcd_mul_exp_eq_sum_powDivisors`: evaluation of the
  exponential generalized GCD sum $\sum_{b=1}^{n^s} (b, n^s)_s\,e^{2\pi i b j / n^s}$ in terms of
  Klee's totient $\Phi_s$.
- `Papers.arxiv_2307_00346.menonTypeSum_eq_sum_cohenRamanujanSum`: harmonic representation of the
  Menon-type generalized GCD sum in terms of Cohen–Ramanujan sums $c_n^s(j)$.
- `Papers.arxiv_2307_00346.menonTypeSum_eq_sum_moebius_sq_divisors`: reduction of the Menon-type
  sum to a double divisor sum weighted by $\mu(n / \delta)^2 / \Phi_s((n / \delta)^s)$.
- `Papers.arxiv_2307_00346.sum_intGenGcd_sub_one_eq_kleeTotient_mul_powDivisorCount`,
  `Papers.arxiv_2307_00346.sum_genGcd_sub_one_eq_kleeTotient_mul_powDivisorCount`: Menon-type
  identity $\sum_{1 \le a \le n^s,\, (a, n^s)_s = 1} (a - 1, n^s)_s = \Phi_s(n^s)\,\tau_s(n^s)$
  derived via Cohen–Ramanujan sums.
- `Papers.arxiv_2307_00346.sum_genGcd_sub_one_one_right`,
  `Papers.arxiv_2307_00346.sum_intGenGcd_sub_one_two_six`,
  `Papers.arxiv_2307_00346.sum_genGcd_sub_one_two_six`: recovery of classical Menon's identity at
  $s = 1$ and concrete composite higher-power evaluations at $n = 6, s = 2$.

## Source correspondence

- `main.tex` (`arXiv:2307.00346v1`):
  - Section 1, eq. (1) (`\label{menons-identity}`, lines 53–55):
    `sum_genGcd_sub_one_one_right`.
  - Section 3, `\label{lem3}` (lines 169–193):
    `sum_Icc_exp_two_pi_I_mul_div`, `inv_mul_sum_Icc_exp_two_pi_I_mul_div` (lines 181–183),
    `sum_Icc_genGcd_mul_exp_int_eq`, `sum_Icc_genGcd_mul_exp_eq`,
    `sum_Icc_genGcd_mul_exp_eq_sum_powDivisors`.
  - Section 1, eq. (2) (`\label{this-paper-idn}`, lines 72–74) & Section 3, `\label{theo1}`
    (lines 197–246):
    `menonTypeSum_eq_sum_cohenRamanujanSum` (lines 204–213),
    `menonTypeSum_eq_sum_moebius_sq_divisors` (lines 216–229),
    `sum_intGenGcd_sub_one_eq_kleeTotient_mul_powDivisorCount` (lines 197–243),
    `sum_genGcd_sub_one_eq_kleeTotient_mul_powDivisorCount`,
    `sum_intGenGcd_sub_one_two_six`, `sum_genGcd_sub_one_two_six`.

## Formalization Notes

None for the statements formalized in this module (the proof of `\label{lem3}` invokes the repaired
$\Phi_s(d^s)$ weighted sum `sum_Icc_mul_genGcd_eq_sum_divisors` documented in
`Papers/arxiv_2307_00346/TotientIdentities.lean`).
-/

public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma
open PaperLib

namespace Papers.arxiv_2307_00346

/-! ### Complete character-sum orthogonality modulo $M$ -/

private lemma exp_two_pi_I_mul_div_eq_one_iff {M : ℕ} (hM : 0 < M) (n : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) / (M : ℂ)) = 1 ↔ (M : ℤ) ∣ n := by
  rw [Complex.exp_eq_one_iff]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h2piI : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (n : ℂ) * (2 * ↑Real.pi * Complex.I) =
        ((M : ℤ) * k : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      have h1 : 2 * ↑Real.pi * Complex.I * (n : ℂ) = ↑k * (2 * ↑Real.pi * Complex.I) * (M : ℂ) := by
        rw [← hk, div_mul_cancel₀ _ hM0]
      push_cast; linear_combination h1
    exact ⟨k, Int.cast_injective (mul_right_cancel₀ h2piI hmul)⟩
  · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; push_cast; field_simp

/-- Complete character-sum orthogonality over $\{1, \dots, M\}$: for $M \ge 1$ and
$n \in \mathbb{Z}$, $\sum_{k=1}^M e^{2\pi i n k / M}$ equals $M$ if $M \mid n$ and $0$ otherwise. -/
theorem sum_Icc_exp_two_pi_I_mul_div {M : ℕ} (hM : 0 < M) (n : ℤ) :
    ∑ k ∈ Finset.Icc 1 M, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ n then (M : ℂ) else 0 := by
  set ξ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) / (M : ℂ))
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (M : ℂ)) = ξ ^ k := fun k ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  by_cases hdvd : (M : ℤ) ∣ n
  · have hξ : ξ = 1 := (exp_two_pi_I_mul_div_eq_one_iff hM n).mpr hdvd
    rw [ite_eq_left hdvd, hξ]; simp
  · have hξ : ξ ≠ 1 := mt (exp_two_pi_I_mul_div_eq_one_iff hM n).mp hdvd
    have hξM : ξ ^ M = 1 := by
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * ↑Real.pi * Complex.I * (n : ℂ) / (M : ℂ)) =
          (n : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I n
    have hshift : ∑ k ∈ Finset.Icc 1 M, ξ ^ k = ξ * ∑ b ∈ Finset.range M, ξ ^ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun b hb ↦ ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hb; omega⟩,
          by omega⟩)
        (fun k hk ↦ by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
    have hgeom : (∑ b ∈ Finset.range M, ξ ^ b) * (ξ - 1) = 0 := by rw [geom_sum_mul, hξM, sub_self]
    rw [ite_eq_right hdvd, hshift, (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hξ),
      mul_zero]

/-- Normalized complete character-sum orthogonality over $\{1, \dots, M\}$: for $M \ge 1$ and
$n \in \mathbb{Z}$, $M^{-1} \sum_{k=1}^M e^{2\pi i n k / M}$ equals $1$ if $M \mid n$ and $0$
otherwise. -/
theorem inv_mul_sum_Icc_exp_two_pi_I_mul_div {M : ℕ} (hM : 0 < M) (n : ℤ) :
    (M : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 M,
          Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ n then 1 else 0 := by
  rw [sum_Icc_exp_two_pi_I_mul_div hM n]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
  · exact mul_zero _

/-! ### Exponential generalized GCD sum -/

private lemma pow_div_pow_of_dvd {n d s : ℕ} (hd : d ∣ n) (hd0 : 0 < d) :
    n ^ s / d ^ s = (n / d) ^ s := by
  have hmul : (n / d) ^ s * d ^ s = n ^ s := by rw [← mul_pow, Nat.div_mul_cancel hd]
  rw [← hmul, Nat.mul_div_cancel _ (pow_pos hd0 s)]

private lemma sum_Icc_genGcd_mul_exp_eq_sum_divisors_ite {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (j : ℤ) :
    ∑ b ∈ Finset.Icc 1 (n ^ s),
        (Nat.genGcd s b (n ^ s) : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) =
      ∑ d ∈ n.divisors,
        if ((d ^ s : ℕ) : ℤ) ∣ j then
          ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s (n ^ s / d ^ s) : ℂ)
        else 0 := by
  let ψ : ℕ × ℕ → ℂ := fun p ↦
    Complex.exp (2 * ↑Real.pi * Complex.I * (p.1 : ℂ) * (j : ℂ) / (p.2 : ℂ))
  have hlhs :
      ∑ b ∈ Finset.Icc 1 (n ^ s),
          (Nat.genGcd s b (n ^ s) : ℂ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) =
        ∑ b ∈ Finset.Icc 1 (n ^ s), ψ (b, n ^ s) * (Nat.genGcd s b (n ^ s) : ℂ) :=
    Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  rw [hlhs, sum_Icc_mul_genGcd_eq_sum_divisors ψ hn hs,
    ← Nat.sum_div_divisors n (fun d ↦
      if ((d ^ s : ℕ) : ℤ) ∣ j then
        ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s (n ^ s / d ^ s) : ℂ)
      else 0)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
  have hdiv_d : n ^ s / d ^ s = (n / d) ^ s := pow_div_pow_of_dvd hd_dvd hd_pos
  have hmul : d ^ s * (n / d) ^ s = n ^ s := by rw [← mul_pow, Nat.mul_div_cancel' hd_dvd]
  have hdiv_m : n ^ s / (n / d) ^ s = d ^ s := by
    rw [← hmul, Nat.mul_div_cancel _ (pow_pos hm_pos s)]
  have hdC : (d : ℂ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hd_pos.ne')
  have hinner :
      ∑ k ∈ Finset.Icc 1 ((n / d) ^ s), ψ (d ^ s * k, n ^ s) =
        ∑ k ∈ Finset.Icc 1 ((n / d) ^ s),
          Complex.exp
            (2 * ↑Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (((n / d) ^ s : ℕ) : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [ψ]
    congr 1
    rw [← hmul]
    push_cast
    field_simp
  rw [hdiv_d, hinner, sum_Icc_exp_two_pi_I_mul_div (pow_pos hm_pos s) j, hdiv_m]
  split_ifs <;> ring

/-- For positive integers $n, s \ge 1$ and every integer $j \in \mathbb{Z}$, the exponential
generalized GCD sum $\sum_{b=1}^{n^s} (b, n^s)_s\,e^{2\pi i b j / n^s}$ equals
$\sum_{d \in \mathcal{R}_s((j, n^s)_s)} d^s\,\Phi_s(n^s / d^s)$. -/
theorem sum_Icc_genGcd_mul_exp_int_eq {n s : ℕ} (hn : 0 < n) (hs : 0 < s) (j : ℤ) :
    ∑ b ∈ Finset.Icc 1 (n ^ s),
      (Nat.genGcd s b (n ^ s) : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) =
      ∑ d ∈ powDivisorRoots s (intGenGcd s j (n ^ s : ℤ)),
        ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s (n ^ s / d ^ s) : ℂ) := by
  rw [sum_Icc_genGcd_mul_exp_eq_sum_divisors_ite hn hs j, ← Finset.sum_filter]
  set L := nthRootPart s (Int.gcd j (n ^ s : ℤ))
  have hg_pos : 0 < Int.gcd j (n ^ s : ℤ) :=
    Nat.pos_iff_ne_zero.mpr
      (mt Int.gcd_eq_zero_iff.mp (not_and_of_not_right _ (pow_ne_zero s (by positivity))))
  have hL_pos : 0 < L := nthRootPart_pos hs hg_pos
  have hfilt :
      n.divisors.filter (fun d : ℕ ↦ ((d ^ s : ℕ) : ℤ) ∣ j) =
        powDivisorRoots s (intGenGcd s j (n ^ s : ℤ)) := by
    rw [intGenGcd_eq_nthRootPart_gcd_pow hs, powDivisorRoots_pow hs]
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    have hd_L : d ∣ L ↔ (d : ℤ) ^ s ∣ (intGenGcd s j (n ^ s : ℤ) : ℤ) := by
      rw [intGenGcd_eq_nthRootPart_gcd_pow hs, ← Nat.cast_pow, Int.ofNat_dvd,
        Nat.pow_dvd_pow_iff hs.ne']
    have hd_n : d ∣ n ↔ (d : ℤ) ^ s ∣ (n ^ s : ℤ) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, Int.ofNat_dvd, Nat.pow_dvd_pow_iff hs.ne']
    rw [hd_L, pow_dvd_intGenGcd_iff hs, hd_n, Nat.cast_pow]
    exact ⟨fun ⟨⟨hdn, _⟩, hdj⟩ ↦ ⟨⟨hdj, hdn⟩, hL_pos.ne'⟩,
      fun ⟨⟨hdj, hdn⟩, _⟩ ↦ ⟨⟨hdn, hn.ne'⟩, hdj⟩⟩
  rw [hfilt]

/-- For positive integers $n, s, j \ge 1$, the exponential generalized GCD sum
$\sum_{b=1}^{n^s} (b, n^s)_s\,e^{2\pi i b j / n^s}$ equals
$\sum_{d \in \mathcal{R}_s((j, n^s)_s)} d^s\,\Phi_s(n^s / d^s)$. -/
theorem sum_Icc_genGcd_mul_exp_eq {n s j : ℕ} (hn : 0 < n) (hs : 0 < s) (hj : 0 < j) :
    ∑ b ∈ Finset.Icc 1 (n ^ s),
      (Nat.genGcd s b (n ^ s) : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) =
      ∑ d ∈ powDivisorRoots s (Nat.genGcd s j (n ^ s)),
        ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s (n ^ s / d ^ s) : ℂ) := by
  have hite := sum_Icc_genGcd_mul_exp_eq_sum_divisors_ite hn hs (j : ℤ)
  rw [Int.cast_natCast] at hite
  rw [hite, ← Finset.sum_filter]
  set L := nthRootPart s (j.gcd (n ^ s))
  have hL_pos : 0 < L := nthRootPart_pos hs (Nat.gcd_pos_of_pos_left (n ^ s) hj)
  have hfilt :
      n.divisors.filter (fun d : ℕ ↦ ((d ^ s : ℕ) : ℤ) ∣ (j : ℤ)) =
        powDivisorRoots s (Nat.genGcd s j (n ^ s)) := by
    rw [natGenGcd_eq_nthRootPart_gcd_pow hs, powDivisorRoots_pow hs]
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors, Int.ofNat_dvd,
      ← pow_dvd_iff_dvd_nthRootPart hs, Nat.dvd_gcd_iff, ← Nat.pow_dvd_pow_iff hs.ne']
    exact ⟨fun ⟨⟨hdn, _⟩, hdj⟩ ↦ ⟨⟨hdj, hdn⟩, hL_pos.ne'⟩,
      fun ⟨⟨hdj, hdn⟩, _⟩ ↦ ⟨⟨hdn, hn.ne'⟩, hdj⟩⟩
  rw [hfilt]

/-- Variant of `sum_Icc_genGcd_mul_exp_eq` indexed over the $s$-th power divisor set
$\mathcal{D}_s((j, n^s)_s)$: for positive integers $n, s, j \ge 1$,
$\sum_{b=1}^{n^s} (b, n^s)_s\,e^{2\pi i b j / n^s} =
\sum_{m \in \mathcal{D}_s((j, n^s)_s)} m\,\Phi_s(n^s / m)$. -/
theorem sum_Icc_genGcd_mul_exp_eq_sum_powDivisors {n s j : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hj : 0 < j) :
    ∑ b ∈ Finset.Icc 1 (n ^ s),
      (Nat.genGcd s b (n ^ s) : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) =
      ∑ m ∈ powDivisors s (Nat.genGcd s j (n ^ s)),
        (m : ℂ) * (ArithmeticFunction.kleeTotient s (n ^ s / m) : ℂ) := by
  rw [sum_Icc_genGcd_mul_exp_eq hn hs hj, ← image_pow_powDivisorRoots hs (Nat.genGcd s j (n ^ s)),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_left_injective hs.ne' h)]

/-! ### Cohen–Ramanujan harmonic expansion and divisor-fiber reduction -/

private lemma genGcd_sub_one_eq_sum_Icc_dvd {n s a : ℕ} (hn : 0 < n) (hs : 0 < s)
    (ha : a ∈ Finset.Icc 1 (n ^ s)) :
    (intGenGcd s ((a : ℤ) - 1) (n ^ s : ℤ) : ℂ) =
      ∑ b ∈ Finset.Icc 1 (n ^ s),
        if ((n ^ s : ℕ) : ℤ) ∣ (1 - (a : ℤ) + (b : ℤ)) then
          (Nat.genGcd s b (n ^ s) : ℂ)
        else 0 := by
  set N := n ^ s
  have hN_pos : 0 < N := pow_pos hn s
  rw [Finset.mem_Icc] at ha
  set b₀ : ℕ := if a = 1 then N else a - 1
  have hb₀_mem : b₀ ∈ Finset.Icc 1 N := by
    rw [Finset.mem_Icc]
    by_cases ha1 : a = 1 <;> simp [b₀, ha1] <;> omega
  have hb₀_dvd : ((N : ℕ) : ℤ) ∣ (1 - (a : ℤ) + (b₀ : ℤ)) := by
    by_cases ha1 : a = 1
    · simp [b₀, ha1]
    · have h0 : 1 - (a : ℤ) + (b₀ : ℤ) = 0 := by
        simp only [b₀, ite_eq_right ha1]
        omega
      rw [h0]
      exact dvd_zero _
  have hmod : (a : ℤ) - 1 ≡ (b₀ : ℤ) [ZMOD ((N : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hb₀_dvd
  rw [Finset.sum_eq_single b₀]
  · rw [ite_eq_left hb₀_dvd, ← intGenGcd_natCast, Nat.cast_pow,
      intGenGcd_eq_of_modEq hs (by simpa [N, Nat.cast_pow] using hmod)]
  · intro b hb hne
    rw [Finset.mem_Icc] at hb hb₀_mem
    refine ite_eq_right fun hdvd ↦ hne ?_
    have hsub : ((N : ℕ) : ℤ) ∣ ((b : ℤ) - (b₀ : ℤ)) := by
      have heq : (b : ℤ) - (b₀ : ℤ) =
          (1 - (a : ℤ) + (b : ℤ)) - (1 - (a : ℤ) + (b₀ : ℤ)) := by ring
      rw [heq]
      exact dvd_sub hdvd hb₀_dvd
    have hzero : ((b : ℤ) - (b₀ : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd_left.mp hsub) (by omega)
    omega
  · intro habs
    exact absurd hb₀_mem habs

/-- Harmonic expansion of the Menon-type generalized GCD sum in terms of Cohen–Ramanujan sums: for
positive integers $n, s \ge 1$,
$\sum_{1 \le a \le n^s,\, (a, n^s)_s = 1} (a - 1, n^s)_s =
\frac{1}{n^s} \sum_{j=1}^{n^s} e^{2\pi i j / n^s}
\bigl(\sum_{b=1}^{n^s} (b, n^s)_s\,e^{2\pi i b j / n^s}\bigr)\,c_n^s(j)$. -/
theorem menonTypeSum_eq_sum_cohenRamanujanSum {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    ((∑ a ∈ (Finset.Icc 1 (n ^ s)).filter (fun a ↦ Nat.genGcd s a (n ^ s) = 1),
        intGenGcd s ((a : ℤ) - 1) (n ^ s : ℤ) : ℕ) : ℂ) =
      1 / ((n ^ s : ℕ) : ℂ) *
        ∑ j ∈ Finset.Icc 1 (n ^ s),
          Complex.exp (2 * ↑Real.pi * Complex.I * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) *
            (∑ b ∈ Finset.Icc 1 (n ^ s),
              (Nat.genGcd s b (n ^ s) : ℂ) *
                Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ))) *
            Complex.cohenRamanujanSum s n (j : ℤ) := by
  set S := (Finset.Icc 1 (n ^ s)).filter (fun a ↦ Nat.genGcd s a (n ^ s) = 1)
  have hN_pos : 0 < n ^ s := pow_pos hn s
  rw [Nat.cast_sum]
  have hstep1 :
      ∑ a ∈ S, (intGenGcd s ((a : ℤ) - 1) (n ^ s : ℤ) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ Finset.Icc 1 (n ^ s),
          (Nat.genGcd s b (n ^ s) : ℂ) *
            ((((n ^ s : ℕ) : ℂ))⁻¹ *
              ∑ j ∈ Finset.Icc 1 (n ^ s),
                Complex.exp
                  (2 * ↑Real.pi * Complex.I * ((1 - (a : ℤ) + (b : ℤ) : ℤ) : ℂ) * (j : ℂ) /
                    ((n ^ s : ℕ) : ℂ))) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [genGcd_sub_one_eq_sum_Icc_dvd hn hs (Finset.mem_filter.mp ha).1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inv_mul_sum_Icc_exp_two_pi_I_mul_div hN_pos (1 - (a : ℤ) + (b : ℤ))]
    split_ifs <;> ring
  rw [hstep1]
  have hswap :
      (∑ a ∈ S, ∑ b ∈ Finset.Icc 1 (n ^ s),
          (Nat.genGcd s b (n ^ s) : ℂ) *
            ((((n ^ s : ℕ) : ℂ))⁻¹ *
              ∑ j ∈ Finset.Icc 1 (n ^ s),
                Complex.exp
                  (2 * ↑Real.pi * Complex.I * ((1 - (a : ℤ) + (b : ℤ) : ℤ) : ℂ) * (j : ℂ) /
                    ((n ^ s : ℕ) : ℂ)))) =
        1 / ((n ^ s : ℕ) : ℂ) *
          ∑ j ∈ Finset.Icc 1 (n ^ s),
            ∑ b ∈ Finset.Icc 1 (n ^ s),
              ∑ a ∈ S,
                Complex.exp (2 * ↑Real.pi * Complex.I * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) *
                  ((Nat.genGcd s b (n ^ s) : ℂ) *
                    Complex.exp
                      (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ))) *
                  Complex.exp
                    (2 * ↑Real.pi * Complex.I * ((-(j : ℤ) : ℤ) : ℂ) * (a : ℂ) /
                      ((n ^ s : ℕ) : ℂ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun a _ ↦ ?_
    have hexp :
        Complex.exp
            (2 * ↑Real.pi * Complex.I * ((1 - (a : ℤ) + (b : ℤ) : ℤ) : ℂ) * (j : ℂ) /
              ((n ^ s : ℕ) : ℂ)) =
          Complex.exp (2 * ↑Real.pi * Complex.I * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) *
            Complex.exp
              (2 * ↑Real.pi * Complex.I * ((-(j : ℤ) : ℤ) : ℂ) * (a : ℂ) /
                ((n ^ s : ℕ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, one_div]
    ring
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ∀ b ∈ Finset.Icc 1 (n ^ s),
      (∑ a ∈ S,
          Complex.exp (2 * ↑Real.pi * Complex.I * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) *
            ((Nat.genGcd s b (n ^ s) : ℂ) *
               Complex.exp
                (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ))) *
            Complex.exp
              (2 * ↑Real.pi * Complex.I * ((-(j : ℤ) : ℤ) : ℂ) * (a : ℂ) /
                ((n ^ s : ℕ) : ℂ))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (j : ℂ) / ((n ^ s : ℕ) : ℂ)) *
          ((Nat.genGcd s b (n ^ s) : ℂ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (j : ℂ) / ((n ^ s : ℕ) : ℂ))) *
          Complex.cohenRamanujanSum s n (j : ℤ) := by
    intro b _
    rw [← Finset.mul_sum, ← cohenRamanujanSum_eq_sum_exp hs hn (-(j : ℤ)),
      Complex.cohenRamanujanSum_neg_right]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma sum_Icc_eq_sum_divisors_genGcd_fiber {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (F : ℕ → ℂ) :
    ∑ j ∈ Finset.Icc 1 (n ^ s), F j =
      ∑ δ ∈ n.divisors,
        ∑ t ∈ (Finset.Icc 1 ((n / δ) ^ s)).filter (fun t ↦ Nat.genGcd s t ((n / δ) ^ s) = 1),
          F (t * δ ^ s) := by
  let δ_of : ℕ → ℕ := fun j ↦ nthRootPart s (j.gcd (n ^ s))
  have hmaps : ∀ j ∈ Finset.Icc 1 (n ^ s), δ_of j ∈ n.divisors := fun j _ ↦ by
    have h := nthRootPart_gcd_pow_mem_divisors hs hn (j : ℤ)
    rwa [← Nat.cast_pow, Int.gcd_natCast_natCast] at h
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have hδ_dvd : δ ∣ n := Nat.dvd_of_mem_divisors hδ
  have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hδ
  have hδs_pos : 0 < δ ^ s := pow_pos hδ_pos s
  refine (Finset.sum_bij (fun t _ ↦ t * δ ^ s) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos ht.1.1 hδs_pos, ?_⟩, ?_⟩
    · calc t * δ ^ s ≤ (n / δ) ^ s * δ ^ s := Nat.mul_le_mul_right _ ht.1.2
        _ = n ^ s := by rw [← mul_pow, Nat.div_mul_cancel hδ_dvd]
    · have hgen : Nat.genGcd s (t * δ ^ s) (n ^ s) = δ ^ s := by
        calc Nat.genGcd s (t * δ ^ s) (n ^ s)
            = Nat.genGcd s (δ ^ s * t) (δ ^ s * (n / δ) ^ s) := by
                rw [mul_comm t, ← mul_pow, Nat.mul_div_cancel' hδ_dvd]
          _ = δ ^ s * Nat.genGcd s t ((n / δ) ^ s) := natGenGcd_pow_mul hs δ t _
          _ = δ ^ s := by rw [ht.2, mul_one]
      rw [natGenGcd_eq_nthRootPart_gcd_pow hs] at hgen
      exact Nat.pow_left_injective hs.ne' hgen
  · intro t₁ _ t₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hδs_pos h
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hj_dvd : δ ^ s ∣ j := by
      have h1 : (δ_of j) ^ s ∣ j.gcd (n ^ s) :=
        (pow_dvd_iff_dvd_nthRootPart hs).mpr dvd_rfl
      rw [hj.2] at h1
      exact h1.trans (Nat.gcd_dvd_left j (n ^ s))
    refine ⟨j / δ ^ s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,
      Nat.div_mul_cancel hj_dvd⟩
    · rcases eq_or_ne (j / δ ^ s) 0 with h0 | hne
      · have hj0 : j = 0 := by rw [← Nat.div_mul_cancel hj_dvd, h0, zero_mul]
        omega
      · exact Nat.pos_of_ne_zero hne
    · have hj_le : (j / δ ^ s) * δ ^ s ≤ (n / δ) ^ s * δ ^ s := by
        rw [Nat.div_mul_cancel hj_dvd, ← mul_pow, Nat.div_mul_cancel hδ_dvd]
        exact hj.1.2
      exact Nat.le_of_mul_le_mul_right hj_le hδs_pos
    · have h1 := intGenGcd_div_pow_nthRootPart_eq_one hs hn (j : ℤ)
      have hgcd_j : Int.gcd (j : ℤ) ((n : ℤ) ^ s) = j.gcd (n ^ s) := by
        rw [← Nat.cast_pow, Int.gcd_natCast_natCast]
      have hδ_eq : nthRootPart s (Int.gcd (j : ℤ) ((n : ℤ) ^ s)) = δ := by
        rw [hgcd_j]; exact hj.2
      rw [hδ_eq] at h1
      rw [← intGenGcd_natCast]
      simpa [Int.natCast_ediv, Nat.cast_pow, hj_dvd] using h1

/-- Möbius-square divisor reduction of the Menon-type generalized GCD sum: for positive integers
$n, s \ge 1$,
$\sum_{1 \le a \le n^s,\, (a, n^s)_s = 1} (a - 1, n^s)_s =
\frac{\Phi_s(n^s)}{n^s} \sum_{\delta \mid n} \frac{\mu(n / \delta)^2}{\Phi_s((n / \delta)^s)}
\sum_{d \mid \delta} d^s\,\Phi_s((n / d)^s)$. -/
theorem menonTypeSum_eq_sum_moebius_sq_divisors {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    ((∑ a ∈ (Finset.Icc 1 (n ^ s)).filter (fun a ↦ Nat.genGcd s a (n ^ s) = 1),
        intGenGcd s ((a : ℤ) - 1) (n ^ s : ℤ) : ℕ) : ℂ) =
      (ArithmeticFunction.kleeTotient s (n ^ s) : ℂ) / ((n ^ s : ℕ) : ℂ) *
        ∑ δ ∈ n.divisors,
          (μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ) *
            ∑ d ∈ δ.divisors,
              ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ) := by
  rw [menonTypeSum_eq_sum_cohenRamanujanSum hn hs,
    sum_Icc_eq_sum_divisors_genGcd_fiber hn hs]
  have hrhs_pull :
      (ArithmeticFunction.kleeTotient s (n ^ s) : ℂ) / ((n ^ s : ℕ) : ℂ) *
          ∑ δ ∈ n.divisors,
            (μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ) *
              ∑ d ∈ δ.divisors,
                ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ) =
        1 / ((n ^ s : ℕ) : ℂ) *
          ∑ δ ∈ n.divisors,
            (ArithmeticFunction.kleeTotient s (n ^ s) : ℂ) *
              ((μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ) *
                ∑ d ∈ δ.divisors,
                  ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ)) := by
    rw [← Finset.mul_sum]
    ring
  rw [hrhs_pull]
  congr 1
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have hδ_dvd : δ ∣ n := Nat.dvd_of_mem_divisors hδ
  have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hδ
  have hδs_pos : 0 < δ ^ s := pow_pos hδ_pos s
  have hq_pos : 0 < n / δ := Nat.div_pos (Nat.le_of_dvd hn hδ_dvd) hδ_pos
  have hmul_δ : (n / δ) ^ s * δ ^ s = n ^ s := by rw [← mul_pow, Nat.div_mul_cancel hδ_dvd]
  have hδC : (δ : ℂ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hδ_pos.ne')
  set T := (Finset.Icc 1 ((n / δ) ^ s)).filter (fun t ↦ Nat.genGcd s t ((n / δ) ^ s) = 1)
  set D :=
    ∑ d ∈ δ.divisors, ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ)
  have hterm : ∀ t ∈ T,
      Complex.exp (2 * ↑Real.pi * Complex.I * ((t * δ ^ s : ℕ) : ℂ) / ((n ^ s : ℕ) : ℂ)) *
          (∑ b ∈ Finset.Icc 1 (n ^ s),
            (Nat.genGcd s b (n ^ s) : ℂ) *
              Complex.exp
                (2 * ↑Real.pi * Complex.I * (b : ℂ) * ((t * δ ^ s : ℕ) : ℂ) /
                  ((n ^ s : ℕ) : ℂ))) *
          Complex.cohenRamanujanSum s n ((t * δ ^ s : ℕ) : ℤ) =
        ((ArithmeticFunction.kleeTotient s (n ^ s) : ℂ) * (μ (n / δ) : ℂ) /
            (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ) * D) *
          Complex.exp
            (2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) /
              (((n / δ) ^ s : ℕ) : ℂ)) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hj_pos : 0 < t * δ ^ s := Nat.mul_pos ht.1.1 hδs_pos
    have hgen : Nat.genGcd s (t * δ ^ s) (n ^ s) = δ ^ s := by
      calc Nat.genGcd s (t * δ ^ s) (n ^ s)
          = Nat.genGcd s (δ ^ s * t) (δ ^ s * (n / δ) ^ s) := by
              rw [mul_comm t, ← mul_pow, Nat.mul_div_cancel' hδ_dvd]
        _ = δ ^ s * Nat.genGcd s t ((n / δ) ^ s) := natGenGcd_pow_mul hs δ t _
        _ = δ ^ s := by rw [ht.2, mul_one]
    have hgen_int : intGenGcd s ((t * δ ^ s : ℕ) : ℤ) (n ^ s : ℤ) = δ ^ s := by
      rw [← Nat.cast_pow, intGenGcd_natCast, hgen]
    have hexp :
        Complex.exp (2 * ↑Real.pi * Complex.I * ((t * δ ^ s : ℕ) : ℂ) / ((n ^ s : ℕ) : ℂ)) =
          Complex.exp
            (2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) /
              (((n / δ) ^ s : ℕ) : ℂ)) := by
      congr 1
      rw [← hmul_δ]
      push_cast
      field_simp
    have hlem3 :
        ∑ b ∈ Finset.Icc 1 (n ^ s),
            (Nat.genGcd s b (n ^ s) : ℂ) *
              Complex.exp
                (2 * ↑Real.pi * Complex.I * (b : ℂ) * ((t * δ ^ s : ℕ) : ℂ) /
                  ((n ^ s : ℕ) : ℂ)) = D := by
      rw [sum_Icc_genGcd_mul_exp_eq hn hs hj_pos, hgen, powDivisorRoots_pow hs δ]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [pow_div_pow_of_dvd ((Nat.dvd_of_mem_divisors hd).trans hδ_dvd)
        (Nat.pos_of_mem_divisors hd)]
    have hcrs2 :
        Complex.cohenRamanujanSum s n ((t * δ ^ s : ℕ) : ℤ) =
          (ArithmeticFunction.kleeTotient s (n ^ s) : ℂ) * (μ (n / δ) : ℂ) /
            (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ) := by
      refine cohenRamanujanSum_eq_kleeTotient_mul_moebius_div hs hn _ ?_
      rw [hgen_int, pow_div_pow_of_dvd hδ_dvd hδ_pos]
    rw [hexp, hlem3, hcrs2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← cohenRamanujanSum_eq_sum_exp hs hq_pos 1,
    cohenRamanujanSum_one_right hs (n / δ)]
  ring

/-! ### Menon-type generalized GCD identity, classical specialization, and composite witnesses -/

/-- Menon-type generalized GCD identity (integer-subtraction form) derived via Cohen–Ramanujan
sums: for positive integers $n, s \ge 1$,
$\sum_{1 \le a \le n^s,\, (a, n^s)_s = 1} (a - 1, n^s)_s = \Phi_s(n^s)\,\tau_s(n^s)$. -/
theorem sum_intGenGcd_sub_one_eq_kleeTotient_mul_powDivisorCount {n s : ℕ} (hn : 0 < n)
    (hs : 0 < s) :
    ∑ a ∈ (Finset.Icc 1 (n ^ s)).filter (fun a ↦ Nat.genGcd s a (n ^ s) = 1),
      intGenGcd s ((a : ℤ) - 1) (n ^ s : ℤ) =
      ArithmeticFunction.kleeTotient s (n ^ s) *
        ArithmeticFunction.powDivisorCount s (n ^ s) := by
  apply Nat.cast_injective (R := ℂ)
  rw [menonTypeSum_eq_sum_moebius_sq_divisors hn hs]
  have hdouble :
      (∑ δ ∈ n.divisors,
          (μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ) *
            ∑ d ∈ δ.divisors,
              ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ)) =
        ∑ d ∈ n.divisors,
          ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ) *
            ∑ δ ∈ n.divisors.filter (d ∣ ·),
              (μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ) := by
    have hrew : ∀ δ ∈ n.divisors,
        (μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ) *
            (∑ d ∈ δ.divisors,
              ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ)) =
          ∑ d ∈ n.divisors,
            if d ∣ δ then
              ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ) *
                ((μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ))
            else 0 := by
      intro δ hδ
      have hδ_dvd : δ ∣ n := Nat.dvd_of_mem_divisors hδ
      have hδ_ne : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
      have hsub : δ.divisors = n.divisors.filter (· ∣ δ) := by
        ext d
        rw [Nat.mem_divisors, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨hdδ, _⟩ ↦ ⟨⟨hdδ.trans hδ_dvd, hn.ne'⟩, hdδ⟩,
          fun ⟨_, hdδ⟩ ↦ ⟨hdδ, hδ_ne⟩⟩
      rw [hsub, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  have hinner_eval : ∀ d ∈ n.divisors,
      ((d ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s ((n / d) ^ s) : ℂ) *
          (∑ δ ∈ n.divisors.filter (d ∣ ·),
            (μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ)) =
        ((n ^ s : ℕ) : ℂ) := by
    intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    set m := n / d
    have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
    have hbij :
        (∑ δ ∈ n.divisors.filter (d ∣ ·),
            (μ (n / δ) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((n / δ) ^ s) : ℂ)) =
          ∑ k ∈ m.divisors,
            (μ (m / k) : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s ((m / k) ^ s) : ℂ) := by
      refine (Finset.sum_bij (fun k _ ↦ d * k) ?_ ?_ ?_ ?_).symm
      · intro k hk
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdm ▸ mul_dvd_mul_left d (Nat.dvd_of_mem_divisors hk), hn.ne'⟩,
            dvd_mul_right d k⟩
      · intro k₁ _ k₂ _ h
        exact Nat.eq_of_mul_eq_mul_left hd_pos h
      · intro δ hδ
        rw [Finset.mem_filter] at hδ
        obtain ⟨k, rfl⟩ := hδ.2
        have hkm : k ∣ m :=
          Nat.dvd_of_mul_dvd_mul_left hd_pos (hdm.symm ▸ Nat.dvd_of_mem_divisors hδ.1)
        exact ⟨k, Nat.mem_divisors.mpr ⟨hkm, hm_pos.ne'⟩, rfl⟩
      · intro k _
        have hquot : n / (d * k) = m / k := by
          rw [← hdm, Nat.mul_div_mul_left m k hd_pos]
        rw [hquot]
    have hkt_ne : (ArithmeticFunction.kleeTotient s (m ^ s) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ArithmeticFunction.kleeTotient_pos hs (pow_pos hm_pos s)).ne'
    rw [hbij,
      Nat.sum_div_divisors m
        (fun h ↦ (μ h : ℂ) ^ 2 / (ArithmeticFunction.kleeTotient s (h ^ s) : ℂ)),
      ← pow_div_kleeTotient_pow_eq_sum_moebius_sq (K := ℂ) hm_pos hs,
      mul_assoc, mul_div_cancel₀ _ hkt_ne, ← Nat.cast_mul, ← mul_pow, hdm]
  have hnC : ((n ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hn s).ne'
  have hcard : n.divisors.card = ArithmeticFunction.powDivisorCount s (n ^ s) := by
    rw [powDivisorCount_eq_card_powDivisorRoots hs, powDivisorRoots_pow hs]
  rw [hdouble, Finset.sum_congr rfl hinner_eval, Finset.sum_const, nsmul_eq_mul, hcard,
    Nat.cast_mul]
  field_simp

/-- Menon-type generalized GCD identity derived via Cohen–Ramanujan sums: for positive integers
$n, s \ge 1$,
$\sum_{1 \le a \le n^s,\, (a, n^s)_s = 1} (a - 1, n^s)_s = \Phi_s(n^s)\,\tau_s(n^s)$. -/
theorem sum_genGcd_sub_one_eq_kleeTotient_mul_powDivisorCount {n s : ℕ} (hn : 0 < n)
    (hs : 0 < s) :
    ∑ a ∈ (Finset.Icc 1 (n ^ s)).filter (fun a ↦ Nat.genGcd s a (n ^ s) = 1),
      Nat.genGcd s (a - 1) (n ^ s) =
      ArithmeticFunction.kleeTotient s (n ^ s) *
        ArithmeticFunction.powDivisorCount s (n ^ s) := by
  rw [← sum_intGenGcd_sub_one_eq_kleeTotient_mul_powDivisorCount hn hs]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  rw [show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega, ← Nat.cast_pow, intGenGcd_natCast]

/-- Classical Menon's identity recovered as the $s = 1$ specialization of
`sum_genGcd_sub_one_eq_kleeTotient_mul_powDivisorCount`: for every positive integer $n \ge 1$,
$\sum_{1 \le a \le n,\, \gcd(a, n) = 1} \gcd(a - 1, n) = \varphi(n)\,\sigma_0(n)$. -/
theorem sum_genGcd_sub_one_one_right {n : ℕ} (hn : 0 < n) :
    ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ a.gcd n = 1), (a - 1).gcd n =
      n.totient * σ 0 n := by
  simpa [pow_one, natGenGcd_one_left_all, ArithmeticFunction.kleeTotient_one_left,
    ArithmeticFunction.powDivisorCount_one_left] using
    sum_genGcd_sub_one_eq_kleeTotient_mul_powDivisorCount hn zero_lt_one

/-- Concrete composite higher-power evaluation of
`sum_intGenGcd_sub_one_eq_kleeTotient_mul_powDivisorCount` at $n = 6, s = 2$:
$\sum_{1 \le a \le 36,\, (a, 36)_2 = 1} (a - 1, 36)_2 = \Phi_2(36)\,\tau_2(36) = 24 \cdot 4 =
96$. -/
theorem sum_intGenGcd_sub_one_two_six :
    ∑ a ∈ (Finset.Icc 1 (6 ^ 2)).filter (fun a ↦ Nat.genGcd 2 a (6 ^ 2) = 1),
      intGenGcd 2 ((a : ℤ) - 1) (6 ^ 2 : ℤ) = 96 := by
  have h := sum_intGenGcd_sub_one_eq_kleeTotient_mul_powDivisorCount (n := 6) (s := 2)
    (by omega) (by omega)
  rw [Nat.cast_ofNat] at h
  rw [h, show 6 ^ 2 = 36 by norm_num, kleeTotient_two_thirty_six, powDivisorCount_two_thirty_six]

/-- Natural-number formulation of the composite $n = 6, s = 2$ evaluation:
$\sum_{1 \le a \le 36,\, (a, 36)_2 = 1} (a - 1, 36)_2 = 96$. -/
theorem sum_genGcd_sub_one_two_six :
    ∑ a ∈ (Finset.Icc 1 36).filter (fun a ↦ Nat.genGcd 2 a 36 = 1),
      Nat.genGcd 2 (a - 1) 36 = 96 := by
  have h := sum_genGcd_sub_one_eq_kleeTotient_mul_powDivisorCount (n := 6) (s := 2)
    (by omega) (by omega)
  rw [show 6 ^ 2 = 36 by norm_num, kleeTotient_two_thirty_six, powDivisorCount_two_thirty_six] at h
  exact h

end Papers.arxiv_2307_00346

end
