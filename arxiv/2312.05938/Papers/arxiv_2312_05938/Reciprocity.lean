module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K Vishnu Namboothiri, Vinod Sivadasan, "A
   reciprocity theorem for the Cohen-Ramanujan sums and its application to Cohen-Ramanujan
   expansions in the second variable", arXiv:2312.05938, https://arxiv.org/abs/2312.05938.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05938.Defs

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Multiplicativity, Core Reduction, and Reciprocity for Cohen–Ramanujan Sums

This module formalizes the finite arithmetic identities and reciprocity laws for Cohen–Ramanujan
sums from Section 3 of `arXiv:2312.05938`:

1. Multiplicativity in the second variable for $\mu(k) c_k^{(s)}(n)$ when $k$ is squarefree.
2. Generalized-GCD divisor sum formula for $\mu(k) c_k^{(s)}(n)$.
3. Vanishing of $c_k^{(s)}(n)$ when $(k^*)^s \nmid n$, and core reduction
   $c_k^{(s)}(n (k^*)^s) = (k^*)^s c_{\overline{k}}^{(s)}(n)$.
4. Symmetry $\mu(k) c_k^{(s)}(n^s) = \mu(n) c_n^{(s)}(k^s)$ for squarefree $k, n$ and the full
   reciprocity theorem for all positive integers $k, n \ge 1$.

## Main declarations

- `moebius_mul_intCohenRamanujanSum_mul_coprime`, `moebius_mul_cohenRamanujanSum_mul_coprime`:
  multiplicativity of $n \mapsto \mu(k) c_k^{(s)}(n)$ for squarefree $k$.
- `moebius_mul_intCohenRamanujanSum_eq_sum_genGcd`,
  `moebius_mul_cohenRamanujanSum_eq_sum_genGcd`: generalized-GCD divisor representation.
- `intCohenRamanujanSum_eq_zero_of_not_starPart_pow_dvd`,
  `cohenRamanujanSum_eq_zero_of_not_starPart_pow_dvd`: vanishing off multiples of $(k^*)^s$.
- `intCohenRamanujanSum_mul_starPart_pow`, `cohenRamanujanSum_mul_starPart_pow`: core reduction
  $c_k^{(s)}(n (k^*)^s) = (k^*)^s c_{\overline{k}}^{(s)}(n)$.
- `moebius_mul_intCohenRamanujanSum_pow_symm`, `moebius_mul_cohenRamanujanSum_pow_symm`:
  symmetry for squarefree $k, n$.
- `cohenRamanujanSum_reciprocity`, `cohenRamanujanSum_reciprocity_squarefree`: the reciprocity
  theorem for all $k, n \ge 1$ and its squarefree specialization.

## Source correspondence (`main.tex`)

- `\label{th:mu-ck-mult}` (`main.tex:131-133`): `moebius_mul_cohenRamanujanSum_mul_coprime`.
- `\label{th:mu-ck-sum}` (`main.tex:157-162`): `moebius_mul_cohenRamanujanSum_eq_sum_genGcd`.
- Lemma (`main.tex:176-178`): `cohenRamanujanSum_eq_zero_of_not_starPart_pow_dvd`.
- `\label{th:ck-ck-core}` (`main.tex:181-183`): `cohenRamanujanSum_mul_starPart_pow`.
- `\label{th:rev-k-n-in-ck}` (`main.tex:251-253`): `moebius_mul_cohenRamanujanSum_pow_symm`.
- `\label{th:mu-c-reciprocity}` (`main.tex:259-264`): `cohenRamanujanSum_reciprocity`
  (generalizing the literal squarefree statement `cohenRamanujanSum_reciprocity_squarefree`).

## Formalization Notes

- In `\label{th:mu-c-reciprocity}` (`main.tex:260`), the statement reads "square-free integers $k$
  and $n$", whereas the proof (`main.tex:266-280`) and downstream application (`main.tex:294-305`)
  use arbitrary positive integers $k, n \ge 1$. `cohenRamanujanSum_reciprocity` proves the full
  generalization for all $k, n \ge 1$, and `cohenRamanujanSum_reciprocity_squarefree` provides the
  literal squarefree special case.
-/

public section

namespace Papers.arxiv_2312_05938

open PaperLib
open scoped ArithmeticFunction.Moebius

/-! ### Multiplicativity and Generalized-GCD Formula for $\mu(k) c_k^{(s)}(n)$ -/

section SquarefreeMultiplicativity

private lemma moebius_mul_moebius_div_of_squarefree {k d : ℕ} (hk : Squarefree k) (hd : d ∣ k) :
    μ k * μ (k / d) = μ d := by
  have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hd).symm
  have hcop : Nat.Coprime d (k / d) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hpos : 0 < d.gcd (k / d) :=
      Nat.gcd_pos_of_pos_left _
        (Nat.pos_of_ne_zero fun h0 ↦ hk.ne_zero (by rw [hk_eq, h0, zero_mul]))
    have hgt : 1 < d.gcd (k / d) := by omega
    have hsq : d.gcd (k / d) * d.gcd (k / d) ∣ k := by
      conv_rhs => rw [hk_eq]
      exact mul_dvd_mul (Nat.gcd_dvd_left d (k / d)) (Nat.gcd_dvd_right d (k / d))
    exact hgt.ne' (Nat.isUnit_iff.mp (hk _ hsq))
  have hkd_sq : Squarefree (k / d) := hk.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
  have hmul : μ k = μ d * μ (k / d) := by
    conv_lhs => rw [hk_eq]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  calc
    μ k * μ (k / d) = μ d * (μ (k / d) ^ 2) := by rw [hmul]; ring
    _ = μ d * 1 := by rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hkd_sq]
    _ = μ d := mul_one _

/-- **Generalized-GCD formula for $\mu(k) c_k^{(s)}(n)$** (`main.tex:157-162`), integer version:
for $1 \le s$, squarefree $k$, and $n \in \mathbb{N}$,
$\mu(k) c_k^{(s),\mathbb{Z}}(n) = \sum_{d^s \mid (k^s, n)_s} d^s \mu(d)$. -/
theorem moebius_mul_intCohenRamanujanSum_eq_sum_genGcd {s k : ℕ} (hs : 1 ≤ s)
    (hk : Squarefree k) (n : ℕ) :
    μ k * Int.cohenRamanujanSum s k (n : ℤ) =
      ∑ d ∈ (Nat.genGcd s (k ^ s) n).divisors.filter
        (fun d ↦ d ^ s ∣ Nat.genGcd s (k ^ s) n), ((d ^ s : ℕ) : ℤ) * μ d := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have hks0 : k ^ s ≠ 0 := pow_ne_zero s hk0
  rw [Int.cohenRamanujanSum_def, ite_eq_right (by omega), Finset.mul_sum]
  have hfilt : (Nat.genGcd s (k ^ s) n).divisors.filter
      (fun d ↦ d ^ s ∣ Nat.genGcd s (k ^ s) n) =
      k.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast]
    have hg0 : Nat.genGcd s (k ^ s) n ≠ 0 := (Nat.genGcd_pos hs (Or.inl hks0)).ne'
    refine ⟨fun ⟨⟨_, _⟩, hdg⟩ ↦ ?_, fun ⟨⟨hdk, _⟩, hdn⟩ ↦ ?_⟩
    · have hpair := (Nat.pow_dvd_genGcd_iff hs (Or.inl hks0)).mp hdg
      have hdk : d ∣ k := (Nat.pow_dvd_pow_iff (by omega)).mp hpair.1
      exact ⟨⟨hdk, hk0⟩, hpair.2⟩
    · have hdg : d ^ s ∣ Nat.genGcd s (k ^ s) n :=
        (Nat.pow_dvd_genGcd_iff hs (Or.inl hks0)).mpr ⟨pow_dvd_pow_of_dvd hdk s, hdn⟩
      have hd_dvd_pow : d ∣ d ^ s := dvd_pow_self d (by omega)
      exact ⟨⟨hd_dvd_pow.trans hdg, hg0⟩, hdg⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  calc
    μ k * (μ (k / d) * ((d ^ s : ℕ) : ℤ))
      = (μ k * μ (k / d)) * ((d ^ s : ℕ) : ℤ) := by ring
    _ = μ d * ((d ^ s : ℕ) : ℤ) := by rw [moebius_mul_moebius_div_of_squarefree hk hdk]
    _ = ((d ^ s : ℕ) : ℤ) * μ d := mul_comm _ _

/-- **Generalized-GCD formula for $\mu(k) c_k^{(s)}(n)$** (`main.tex:157-162`), complex version. -/
theorem moebius_mul_cohenRamanujanSum_eq_sum_genGcd {s k : ℕ} (hs : 1 ≤ s)
    (hk : Squarefree k) (n : ℕ) :
    (μ k : ℂ) * Complex.cohenRamanujanSum s k (n : ℤ) =
      ∑ d ∈ (Nat.genGcd s (k ^ s) n).divisors.filter
        (fun d ↦ d ^ s ∣ Nat.genGcd s (k ^ s) n), ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) := by
  rw [Complex.cohenRamanujanSum_eq_int, ← Int.cast_mul,
    moebius_mul_intCohenRamanujanSum_eq_sum_genGcd hs hk n, Int.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  push_cast
  rfl

/-- **Multiplicativity of $\mu(k) c_k^{(s)}(n)$ in $n$** (`main.tex:131-133`), integer version:
for $1 \le s$, squarefree $k$, and coprime
$m, n \in \mathbb{N}$,
$\mu(k) c_k^{(s),\mathbb{Z}}(m n) = \mu(k) c_k^{(s),\mathbb{Z}}(m) \cdot
\mu(k) c_k^{(s),\mathbb{Z}}(n)$. -/
theorem moebius_mul_intCohenRamanujanSum_mul_coprime {s k m n : ℕ} (hs : 1 ≤ s)
    (hk : Squarefree k) (hcop : m.Coprime n) :
    μ k * Int.cohenRamanujanSum s k ((m * n : ℕ) : ℤ) =
      (μ k * Int.cohenRamanujanSum s k (m : ℤ)) *
        (μ k * Int.cohenRamanujanSum s k (n : ℤ)) := by
  let k₁ : ℕ := ∏ p ∈ k.primeFactors.filter (fun p ↦ ¬ p ∣ n), p
  let k₂ : ℕ := ∏ p ∈ k.primeFactors.filter (fun p ↦ p ∣ n), p
  have hk_eq : k = k₁ * k₂ := by
    have hprod := Nat.prod_primeFactors_of_squarefree hk
    have hpart := Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun p ↦ p ∣ n)
      (fun p ↦ p)
    exact hprod.symm.trans (mul_comm k₂ k₁ ▸ hpart.symm)
  have hk₁_cop_k₂ : k₁.Coprime k₂ := by
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    have hpf1 : p ∈ (k.primeFactors.filter (fun p ↦ ¬ p ∣ n)) := by
      have hmem := Nat.mem_primeFactors.mpr ⟨hp, hp1, (Finset.prod_pos fun q hq ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'⟩
      rw [Nat.primeFactors_prod fun q hq ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1] at hmem
      exact hmem
    have hpf2 : p ∈ (k.primeFactors.filter (fun p ↦ p ∣ n)) := by
      have hmem := Nat.mem_primeFactors.mpr ⟨hp, hp2, (Finset.prod_pos fun q hq ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'⟩
      rw [Nat.primeFactors_prod fun q hq ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1] at hmem
      exact hmem
    exact (Finset.mem_filter.mp hpf1).2 (Finset.mem_filter.mp hpf2).2
  have hk₁_cop_n : k₁.Coprime n := by
    refine Nat.coprime_of_dvd fun p hp hp1 hpn ↦ ?_
    have hmem : p ∈ k.primeFactors.filter (fun p ↦ ¬ p ∣ n) := by
      have hmem' := Nat.mem_primeFactors.mpr ⟨hp, hp1, (Finset.prod_pos fun q hq ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'⟩
      rwa [Nat.primeFactors_prod fun q hq ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1] at hmem'
    exact (Finset.mem_filter.mp hmem).2 hpn
  have hk₂_cop_m : k₂.Coprime m := by
    refine Nat.coprime_of_dvd fun p hp hp2 hpm ↦ ?_
    have hmem : p ∈ k.primeFactors.filter (fun p ↦ p ∣ n) := by
      have hmem' := Nat.mem_primeFactors.mpr ⟨hp, hp2, (Finset.prod_pos fun q hq ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'⟩
      rwa [Nat.primeFactors_prod fun q hq ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1] at hmem'
    have hpn := (Finset.mem_filter.mp hmem).2
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  have hk₁0 : k₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at hk_eq; exact hk.ne_zero hk_eq
  have hk₂0 : k₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hk_eq; exact hk.ne_zero hk_eq
  have hsplit : μ k * Int.cohenRamanujanSum s k ((m * n : ℕ) : ℤ) =
      (μ k₁ * Int.cohenRamanujanSum s k₁ ((m * n : ℕ) : ℤ)) *
        (μ k₂ * Int.cohenRamanujanSum s k₂ ((m * n : ℕ) : ℤ)) := by
    conv_lhs => rw [hk_eq]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hk₁_cop_k₂,
      Int.cohenRamanujanSum_mul_of_coprime hk₁_cop_k₂]
    ring
  have h1 : Int.cohenRamanujanSum s k₁ ((m * n : ℕ) : ℤ) =
      ∑ d ∈ k.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (m : ℤ)),
        μ (k₁ / d) * ((d ^ s : ℕ) : ℤ) := by
    rw [Int.cohenRamanujanSum_def, ite_eq_right (by omega)]
    have hfilt : k₁.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ)) =
        k.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (m : ℤ)) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast]
      refine ⟨fun ⟨⟨hdk₁, _⟩, hdmn⟩ ↦ ?_, fun ⟨⟨hdk, _⟩, hdm⟩ ↦ ?_⟩
      · have hdcop : (d ^ s).Coprime n := (hk₁_cop_n.coprime_dvd_left hdk₁).pow_left s
        exact ⟨⟨hdk₁.trans (hk_eq ▸ dvd_mul_right k₁ k₂), hk.ne_zero⟩,
          hdcop.dvd_of_dvd_mul_right hdmn⟩
      · have hdk₁ : d ∣ k₁ := by
          have hd_sq : Squarefree d := hk.squarefree_of_dvd hdk
          rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
          refine Finset.prod_dvd_prod_of_subset _ _ id ?_
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
          have hpk : p ∣ k := hpd.trans hdk
          have hpm : p ∣ m := (hpd.trans (dvd_pow_self d (by omega))).trans hdm
          have hpn : ¬ p ∣ n := fun hpn ↦
            hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
          have hmem : p ∈ k.primeFactors.filter (fun p ↦ ¬ p ∣ n) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpk, hk.ne_zero⟩, hpn⟩
          exact hmem
        exact ⟨⟨hdk₁, hk₁0⟩, hdm.trans (dvd_mul_right m n)⟩
    rw [hfilt]
  have h2 : Int.cohenRamanujanSum s k₂ ((m * n : ℕ) : ℤ) =
      ∑ d ∈ k.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)),
        μ (k₂ / d) * ((d ^ s : ℕ) : ℤ) := by
    rw [Int.cohenRamanujanSum_def, ite_eq_right (by omega)]
    have hfilt : k₂.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ)) =
        k.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ)) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast]
      refine ⟨fun ⟨⟨hdk₂, _⟩, hdmn⟩ ↦ ?_, fun ⟨⟨hdk, _⟩, hdn⟩ ↦ ?_⟩
      · have hdcop : (d ^ s).Coprime m := (hk₂_cop_m.coprime_dvd_left hdk₂).pow_left s
        exact ⟨⟨hdk₂.trans (hk_eq ▸ dvd_mul_left k₂ k₁), hk.ne_zero⟩,
          hdcop.dvd_of_dvd_mul_left hdmn⟩
      · have hdk₂ : d ∣ k₂ := by
          have hd_sq : Squarefree d := hk.squarefree_of_dvd hdk
          rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
          refine Finset.prod_dvd_prod_of_subset _ _ id ?_
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
          have hpk : p ∣ k := hpd.trans hdk
          have hpn : p ∣ n := (hpd.trans (dvd_pow_self d (by omega))).trans hdn
          have hmem : p ∈ k.primeFactors.filter (fun p ↦ p ∣ n) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpk, hk.ne_zero⟩, hpn⟩
          exact hmem
        exact ⟨⟨hdk₂, hk₂0⟩, hdn.trans (dvd_mul_left n m)⟩
    rw [hfilt]
  have hk0 : k ≠ 0 := hk.ne_zero
  have hk₁_mul : μ k₂ * Int.cohenRamanujanSum s k₁ ((m * n : ℕ) : ℤ) =
      Int.cohenRamanujanSum s k (m : ℤ) := by
    rw [h1, Finset.mul_sum, Int.cohenRamanujanSum_def, ite_eq_right (by omega)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast] at hd
    have hdk₁ : d ∣ k₁ := by
      have hd_sq : Squarefree d := hk.squarefree_of_dvd hd.1.1
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      refine Finset.prod_dvd_prod_of_subset _ _ id ?_
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpm : p ∣ m := (hpd.trans (dvd_pow_self d (by omega))).trans hd.2
      have hpn : ¬ p ∣ n := fun hpn ↦
        hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpd.trans hd.1.1, hk.ne_zero⟩,
        hpn⟩
    have hdiv_cop : (k₁ / d).Coprime k₂ := hk₁_cop_k₂.coprime_dvd_left (Nat.div_dvd_of_dvd hdk₁)
    have hdiv_eq : k / d = (k₁ / d) * k₂ := by
      rw [hk_eq, Nat.mul_div_right_comm hdk₁]
    rw [← mul_assoc, mul_comm (μ k₂) (μ (k₁ / d)),
      ← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdiv_cop, ← hdiv_eq]
  have hk₂_mul : μ k₁ * Int.cohenRamanujanSum s k₂ ((m * n : ℕ) : ℤ) =
      Int.cohenRamanujanSum s k (n : ℤ) := by
    rw [h2, Finset.mul_sum, Int.cohenRamanujanSum_def, ite_eq_right (by omega)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd_natCast] at hd
    have hdk₂ : d ∣ k₂ := by
      have hd_sq : Squarefree d := hk.squarefree_of_dvd hd.1.1
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      refine Finset.prod_dvd_prod_of_subset _ _ id ?_
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpn : p ∣ n := (hpd.trans (dvd_pow_self d (by omega))).trans hd.2
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpd.trans hd.1.1, hk.ne_zero⟩,
        hpn⟩
    have hdiv_cop : k₁.Coprime (k₂ / d) := hk₁_cop_k₂.coprime_dvd_right (Nat.div_dvd_of_dvd hdk₂)
    have hdiv_eq : k / d = k₁ * (k₂ / d) := by
      rw [hk_eq, Nat.mul_div_assoc k₁ hdk₂]
    rw [← mul_assoc, ← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdiv_cop,
      ← hdiv_eq]
  have hmu_sq : μ k * μ k = 1 := by
    simpa only [sq] using ArithmeticFunction.moebius_sq_eq_one_of_squarefree hk
  calc
    μ k * Int.cohenRamanujanSum s k ((m * n : ℕ) : ℤ)
      = (μ k₁ * Int.cohenRamanujanSum s k₁ ((m * n : ℕ) : ℤ)) *
          (μ k₂ * Int.cohenRamanujanSum s k₂ ((m * n : ℕ) : ℤ)) := hsplit
    _ = (μ k₂ * Int.cohenRamanujanSum s k₁ ((m * n : ℕ) : ℤ)) *
          (μ k₁ * Int.cohenRamanujanSum s k₂ ((m * n : ℕ) : ℤ)) := by ring
    _ = Int.cohenRamanujanSum s k (m : ℤ) * Int.cohenRamanujanSum s k (n : ℤ) := by
        rw [hk₁_mul, hk₂_mul]
    _ = (μ k * μ k) *
          (Int.cohenRamanujanSum s k (m : ℤ) * Int.cohenRamanujanSum s k (n : ℤ)) := by
        rw [hmu_sq, one_mul]
    _ = (μ k * Int.cohenRamanujanSum s k (m : ℤ)) *
          (μ k * Int.cohenRamanujanSum s k (n : ℤ)) := by ring

/-- **Multiplicativity of $\mu(k) c_k^{(s)}(n)$ in $n$** (`main.tex:131-133`), complex version. -/
theorem moebius_mul_cohenRamanujanSum_mul_coprime {s k m n : ℕ} (hs : 1 ≤ s)
    (hk : Squarefree k) (hcop : m.Coprime n) :
    (μ k : ℂ) * Complex.cohenRamanujanSum s k ((m * n : ℕ) : ℤ) =
      ((μ k : ℂ) * Complex.cohenRamanujanSum s k (m : ℤ)) *
        ((μ k : ℂ) * Complex.cohenRamanujanSum s k (n : ℤ)) := by
  simp only [Complex.cohenRamanujanSum_eq_int]
  exact_mod_cast moebius_mul_intCohenRamanujanSum_mul_coprime hs hk hcop

end SquarefreeMultiplicativity

/-! ### Vanishing Criterion, Core Reduction, and Reciprocity -/

section CoreAndReciprocity

private lemma starPart_dvd_of_dvd_of_squarefree_div {k d : ℕ} (hk : 1 ≤ k) (hdk : d ∣ k)
    (hsq : Squarefree (k / d)) : starPart k ∣ d := by
  have hk0 : k ≠ 0 := by omega
  have hd0 : d ≠ 0 := fun h0 ↦ hk0 (by rw [h0, zero_dvd_iff] at hdk; exact hdk)
  refine (Nat.factorization_le_iff_dvd (starPart_ne_zero hk) hd0).mp
    (Finsupp.le_def.mpr fun p ↦ ?_)
  by_cases hp : p.Prime
  · rw [factorization_starPart hk hp]
    have hdiv := Nat.factorization_div hdk
    have hle1 : (k / d).factorization p ≤ 1 := hsq.natFactorization_le_one p
    have hfac_d : d.factorization p ≤ k.factorization p :=
      (Nat.factorization_le_iff_dvd hd0 hk0).mpr hdk p
    rw [hdiv, Finsupp.tsub_apply] at hle1
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Vanishing off multiples of $(k^*)^s$** (`main.tex:176-178`), integer version:
if $(k^*)^s \nmid n$, then $c_k^{(s),\mathbb{Z}}(n) = 0$. -/
theorem intCohenRamanujanSum_eq_zero_of_not_starPart_pow_dvd {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    {n : ℤ} (hdvd : ¬ (((starPart k ^ s : ℕ) : ℤ) ∣ n)) :
    Int.cohenRamanujanSum s k n = 0 := by
  rw [Int.cohenRamanujanSum_def, ite_eq_right (by omega)]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  by_cases hsq : Squarefree (k / d)
  · have hstar : starPart k ∣ d := starPart_dvd_of_dvd_of_squarefree_div hk hd.1.1 hsq
    have hpow : ((starPart k ^ s : ℕ) : ℤ) ∣ ((d ^ s : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow_of_dvd hstar s)
    exact False.elim (hdvd (hpow.trans hd.2))
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, zero_mul]

/-- **Vanishing off multiples of $(k^*)^s$** (`main.tex:176-178`), complex version. -/
theorem cohenRamanujanSum_eq_zero_of_not_starPart_pow_dvd {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    {n : ℤ} (hdvd : ¬ (((starPart k ^ s : ℕ) : ℤ) ∣ n)) :
    Complex.cohenRamanujanSum s k n = 0 := by
  rw [Complex.cohenRamanujanSum_eq_int,
    intCohenRamanujanSum_eq_zero_of_not_starPart_pow_dvd hs hk hdvd, Int.cast_zero]

/-- **Core reduction lemma** (`main.tex:181-183`), integer version:
for $1 \le s$, $1 \le k$, and $n \in \mathbb{Z}$,
$c_k^{(s),\mathbb{Z}}(n (k^*)^s) = (k^*)^s c_{\overline{k}}^{(s),\mathbb{Z}}(n)$. -/
theorem intCohenRamanujanSum_mul_starPart_pow {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (n : ℤ) :
    Int.cohenRamanujanSum s k (n * ((starPart k ^ s : ℕ) : ℤ)) =
      ((starPart k ^ s : ℕ) : ℤ) * Int.cohenRamanujanSum s (core k) n := by
  have hk0 : k ≠ 0 := by omega
  have hstar_pos : 0 < starPart k := starPart_pos hk
  have hstar_pow_pos : (0 : ℤ) < ((starPart k ^ s : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (pow_pos hstar_pos s)
  rw [Int.cohenRamanujanSum_def, ite_eq_right (by omega), Int.cohenRamanujanSum_def,
    ite_eq_right (by have := core_ne_zero k; omega), Finset.mul_sum]
  have hsplit_left :
      ∑ d ∈ k.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n * ((starPart k ^ s : ℕ) : ℤ)),
        μ (k / d) * ((d ^ s : ℕ) : ℤ) =
      ∑ d ∈ k.divisors.filter (fun d ↦
          ((d ^ s : ℕ) : ℤ) ∣ n * ((starPart k ^ s : ℕ) : ℤ) ∧ starPart k ∣ d),
        μ (k / d) * ((d ^ s : ℕ) : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (k.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n * ((starPart k ^ s : ℕ) : ℤ)))
      (fun d ↦ starPart k ∣ d)]
    have hzero : ∑ d ∈ (k.divisors.filter
          (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n * ((starPart k ^ s : ℕ) : ℤ))).filter
          (fun d ↦ ¬ starPart k ∣ d), μ (k / d) * ((d ^ s : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hnot_sq : ¬ Squarefree (k / d) := fun hsq ↦
        hd.2 (starPart_dvd_of_dvd_of_squarefree_div hk hd.1.1.1 hsq)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq, zero_mul]
    rw [hzero, add_zero, Finset.filter_filter]
  rw [hsplit_left]
  refine Finset.sum_bij (fun d _ ↦ d / starPart k) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdk, _⟩, hdvd, hstar_d⟩ := hd
    have he_dvd : d / starPart k ∣ core k := by
      rw [← Nat.mul_dvd_mul_iff_left hstar_pos, Nat.mul_div_cancel' hstar_d, starPart_mul_core]
      exact hdk
    have he_pow : (((d / starPart k) ^ s : ℕ) : ℤ) ∣ n := by
      rw [← Int.mul_dvd_mul_iff_right hstar_pow_pos.ne']
      calc
        (((d / starPart k) ^ s : ℕ) : ℤ) * ((starPart k ^ s : ℕ) : ℤ)
          = (((d / starPart k * starPart k) ^ s : ℕ) : ℤ) := by
            rw [← Nat.cast_mul, ← mul_pow]
        _ = ((d ^ s : ℕ) : ℤ) := by rw [Nat.div_mul_cancel hstar_d]
        _ ∣ n * ((starPart k ^ s : ℕ) : ℤ) := hdvd
    exact ⟨⟨he_dvd, core_ne_zero k⟩, he_pow⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter] at hd₁ hd₂
    calc
      d₁ = starPart k * (d₁ / starPart k) := (Nat.mul_div_cancel' hd₁.2.2).symm
      _ = starPart k * (d₂ / starPart k) := by rw [heq]
      _ = d₂ := Nat.mul_div_cancel' hd₂.2.2
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    refine ⟨starPart k * e, ?_, Nat.mul_div_right e hstar_pos⟩
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hdk : starPart k * e ∣ k := by
      conv_rhs => rw [← starPart_mul_core k]
      exact Nat.mul_dvd_mul_left _ he.1.1
    have hdvd : (((starPart k * e) ^ s : ℕ) : ℤ) ∣ n * ((starPart k ^ s : ℕ) : ℤ) := by
      rw [mul_pow, Nat.cast_mul, mul_comm ((starPart k ^ s : ℕ) : ℤ) ((e ^ s : ℕ) : ℤ)]
      exact mul_dvd_mul_right he.2 _
    exact ⟨⟨hdk, hk0⟩, hdvd, dvd_mul_right (starPart k) e⟩
  · intro d hd
    simp only [Finset.mem_filter] at hd
    have hdiv_eq : k / d = core k / (d / starPart k) := by
      calc
        k / d = (starPart k * core k) / (starPart k * (d / starPart k)) := by
            rw [starPart_mul_core, Nat.mul_div_cancel' hd.2.2]
        _ = core k / (d / starPart k) := Nat.mul_div_mul_left _ _ hstar_pos
    have hd_pow : ((d ^ s : ℕ) : ℤ) =
        ((starPart k ^ s : ℕ) : ℤ) * (((d / starPart k) ^ s : ℕ) : ℤ) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd.2.2, mul_pow, Nat.cast_mul]
    rw [hdiv_eq, hd_pow]
    ring

/-- **Core reduction lemma** (`main.tex:181-183`), complex version. -/
theorem cohenRamanujanSum_mul_starPart_pow {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (n : ℤ) :
    Complex.cohenRamanujanSum s k (n * ((starPart k ^ s : ℕ) : ℤ)) =
      ((starPart k ^ s : ℕ) : ℂ) * Complex.cohenRamanujanSum s (core k) n := by
  simp only [Complex.cohenRamanujanSum_eq_int]
  exact_mod_cast intCohenRamanujanSum_mul_starPart_pow hs hk n

/-- **Symmetry for squarefree integers** (`main.tex:251-253`),
integer version: for squarefree $k, n$,
$\mu(k) c_k^{(s),\mathbb{Z}}(n^s) = \mu(n) c_n^{(s),\mathbb{Z}}(k^s)$. -/
theorem moebius_mul_intCohenRamanujanSum_pow_symm {s k n : ℕ} (hs : 1 ≤ s)
    (hk : Squarefree k) (hn : Squarefree n) :
    μ k * Int.cohenRamanujanSum s k ((n ^ s : ℕ) : ℤ) =
      μ n * Int.cohenRamanujanSum s n ((k ^ s : ℕ) : ℤ) := by
  rw [moebius_mul_intCohenRamanujanSum_eq_sum_genGcd hs hk (n ^ s),
    moebius_mul_intCohenRamanujanSum_eq_sum_genGcd hs hn (k ^ s),
    Nat.genGcd_comm s (k ^ s) (n ^ s)]

/-- **Symmetry for squarefree integers** (`main.tex:251-253`),
complex version. -/
theorem moebius_mul_cohenRamanujanSum_pow_symm {s k n : ℕ} (hs : 1 ≤ s)
    (hk : Squarefree k) (hn : Squarefree n) :
    (μ k : ℂ) * Complex.cohenRamanujanSum s k ((n ^ s : ℕ) : ℤ) =
      (μ n : ℂ) * Complex.cohenRamanujanSum s n ((k ^ s : ℕ) : ℤ) := by
  simp only [Complex.cohenRamanujanSum_eq_int]
  exact_mod_cast moebius_mul_intCohenRamanujanSum_pow_symm hs hk hn

/-- On a squarefree modulus $r$, $c_r^{(s)}(n^s)$ depends only on $\overline{n}$:
$c_r^{(s)}(n^s) = c_r^{(s)}(\overline{n}^s)$ for $1 \le s$ and $1 \le n$. -/
theorem cohenRamanujanSum_pow_eq_core_pow_of_squarefree {s r n : ℕ} (hs : 1 ≤ s)
    (hr : Squarefree r) (hn : 1 ≤ n) :
    Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ) =
      Complex.cohenRamanujanSum s r ((core n ^ s : ℕ) : ℤ) := by
  simp only [Complex.cohenRamanujanSum_eq_int]
  congr 1
  simp only [Nat.cast_pow, Int.cohenRamanujanSum_pow_right hs]
  have hfilt : r.divisors.filter (· ∣ n) = r.divisors.filter (· ∣ core n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine and_congr_right fun hdr ↦ ?_
    exact (dvd_core_iff_of_squarefree (hr.squarefree_of_dvd hdr.1) hn).symm
  rw [hfilt]

/-- **Cohen–Ramanujan reciprocity theorem** (`main.tex:259-264`),
generalized to all positive integers $k, n \ge 1$ and $s \ge 1$:
$\frac{\mu(\overline{k})}{(k^*)^s} c_k^{(s)}(n^s (k^*)^s) =
\frac{\mu(\overline{n})}{(n^*)^s} c_n^{(s)}(k^s (n^*)^s)$. -/
theorem cohenRamanujanSum_reciprocity {s k n : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (μ (core k) : ℂ) / ((starPart k : ℂ) ^ s) *
        Complex.cohenRamanujanSum s k (((n ^ s * starPart k ^ s : ℕ) : ℤ)) =
      (μ (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
        Complex.cohenRamanujanSum s n (((k ^ s * starPart n ^ s : ℕ) : ℤ)) := by
  have hsk0 : (starPart k : ℂ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr (starPart_ne_zero hk))
  have hsn0 : (starPart n : ℂ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr (starPart_ne_zero hn))
  have hL : (μ (core k) : ℂ) / ((starPart k : ℂ) ^ s) *
      Complex.cohenRamanujanSum s k (((n ^ s * starPart k ^ s : ℕ) : ℤ)) =
      (μ (core k) : ℂ) * Complex.cohenRamanujanSum s (core k) ((core n ^ s : ℕ) : ℤ) := by
    rw [Nat.cast_mul, cohenRamanujanSum_mul_starPart_pow hs hk ((n ^ s : ℕ) : ℤ), Nat.cast_pow,
      ← mul_assoc, div_mul_cancel₀ _ hsk0,
      cohenRamanujanSum_pow_eq_core_pow_of_squarefree hs (squarefree_core k) hn]
  have hR : (μ (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
      Complex.cohenRamanujanSum s n (((k ^ s * starPart n ^ s : ℕ) : ℤ)) =
      (μ (core n) : ℂ) * Complex.cohenRamanujanSum s (core n) ((core k ^ s : ℕ) : ℤ) := by
    rw [Nat.cast_mul, cohenRamanujanSum_mul_starPart_pow hs hn ((k ^ s : ℕ) : ℤ), Nat.cast_pow,
      ← mul_assoc, div_mul_cancel₀ _ hsn0,
      cohenRamanujanSum_pow_eq_core_pow_of_squarefree hs (squarefree_core n) hk]
  rw [hL, hR]
  exact moebius_mul_cohenRamanujanSum_pow_symm hs (squarefree_core k) (squarefree_core n)

/-- Literal squarefree specialization of `\label{th:mu-c-reciprocity}` (`main.tex:259-264`). -/
theorem cohenRamanujanSum_reciprocity_squarefree {s k n : ℕ} (hs : 1 ≤ s)
    (hk : Squarefree k) (hn : Squarefree n) :
    (μ (core k) : ℂ) / ((starPart k : ℂ) ^ s) *
        Complex.cohenRamanujanSum s k (((n ^ s * starPart k ^ s : ℕ) : ℤ)) =
      (μ (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
        Complex.cohenRamanujanSum s n (((k ^ s * starPart n ^ s : ℕ) : ℤ)) :=
  cohenRamanujanSum_reciprocity hs (Nat.pos_of_ne_zero hk.ne_zero) (Nat.pos_of_ne_zero hn.ne_zero)

end CoreAndReciprocity

end Papers.arxiv_2312_05938
