module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly FitzGibbons, Steven J. Miller, Amanda
   Verga, "Dynamics of the Fibonacci Order of Appearance Map", arXiv:2309.14501,
   https://arxiv.org/abs/2309.14501. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14501.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Auxiliary Results for the Fibonacci Order of Appearance

This module establishes the auxiliary number-theoretic properties of the Fibonacci order of
appearance `fibOrder` ($z(n)$) needed for the dynamical analysis in Sections 3–5 of
`arXiv:2309.14501`, proved under standard Lean axioms from `Defs.lean` and the Lehmer rank
theory (`PaperLib.NumberTheory.LehmerSequence`):

1. **Prime-power rank formulas**: exact formulas for $z(2^a)$ ($a \ge 3$), $z(3^b)$ ($b \ge 1$),
   $z(5^k)$, and $z(12 \cdot 5^k)$, together with the odd-prime valuation formula for $z(p^e)$.
2. **Factorization and finite LCM laws**: $z(n) = \mathrm{lcm}_{p \mid n} z(p^{v_p(n)})$, the
   finite prime-power product law, and the finite `Fin`-indexed LCM law.
3. **Prime bounds and coprimality**: $z(p) \mid p - 1$ or $z(p) \mid p + 1$ for primes
   $p \ne 2, 5$, the upper bound $z(p) \le p + 1$, coprimality $\gcd(p, z(p)) = 1$ for $p \ne 5$,
   and the prime-divisor bound $q \mid z(p) \implies q \le p$.
4. **Fixed-point classification and LCM closure**: $n \ge 1$ satisfies $z(n) = n$ if and only if
   $n = 5^k$ or $n = 12 \cdot 5^k$ for some $k \ge 0$, and fixed points are closed under `Nat.lcm`.
5. **Sallé's bound and equality characterization**: $z(n) \le 2 n$ for all $n \ge 1$, with
   equality if and only if $n = 6 \cdot 5^k$.
6. **The `fiveFreePart` API**: $5$-free decomposition
   $n = \mathrm{fiveFreePart}(n) \cdot 5^{v_5(n)}$ and uniqueness of coprime-to-$5$
   decompositions for downstream iteration sections.

## Main declarations

* `Papers.arxiv_2309_14501.fibOrder_two_pow`, `Papers.arxiv_2309_14501.fibOrder_three_pow`,
  `Papers.arxiv_2309_14501.fibOrder_five_pow`,
  `Papers.arxiv_2309_14501.fibOrder_twelve_mul_five_pow`,
  `Papers.arxiv_2309_14501.fibOrder_prime_pow_odd`,
  `Papers.arxiv_2309_14501.fibOrder_prime_pow_odd_exists`.
* `Papers.arxiv_2309_14501.fibOrder_primeFactors_lcm`,
  `Papers.arxiv_2309_14501.fibOrder_prod_prime_pow`,
  `Papers.arxiv_2309_14501.fibOrder_fin_lcm`.
* `Papers.arxiv_2309_14501.fibOrder_prime_dvd_sub_one_or_add_one`,
  `Papers.arxiv_2309_14501.fibOrder_prime_le_succ`,
  `Papers.arxiv_2309_14501.coprime_prime_fibOrder`,
  `Papers.arxiv_2309_14501.prime_le_of_dvd_fibOrder_prime`.
* `Papers.arxiv_2309_14501.isFibFixedPoint_iff_eq_five_pow_or_twelve_mul`,
  `Papers.arxiv_2309_14501.fibOrder_eq_self_iff`,
  `Papers.arxiv_2309_14501.IsFibFixedPoint.lcm`.
* `Papers.arxiv_2309_14501.fibOrder_le_two_mul`,
  `Papers.arxiv_2309_14501.fibOrder_eq_two_mul_iff`.
* `Papers.arxiv_2309_14501.fiveFreePart`, `Papers.arxiv_2309_14501.fiveFreePart_def`,
  `Papers.arxiv_2309_14501.fiveFreePart_pos`,
  `Papers.arxiv_2309_14501.coprime_fiveFreePart_five`,
  `Papers.arxiv_2309_14501.fiveFreePart_mul_five_pow_eq`,
  `Papers.arxiv_2309_14501.fiveFreePart_five_pow_mul`,
  `Papers.arxiv_2309_14501.eq_of_coprime_five_mul_five_pow_eq`,
  `Papers.arxiv_2309_14501.isFibFixedPoint_iff_fiveFreePart`.

## Source correspondence

* `main.tex` (`arXiv:2309.14501`, Section 2):
  * Lemma 2.1:
    `isFibFixedPoint_iff_eq_five_pow_or_twelve_mul`, `fibOrder_eq_self_iff`,
    `IsFibFixedPoint.lcm`.
  * Lemma 2.2: `fibOrder_two_pow`, `fibOrder_three_pow`.
  * Lemma 2.3:
    `fibOrder_primeFactors_lcm`, `fibOrder_prod_prime_pow`.
  * Lemma 2.4: `fibOrder_fin_lcm`.
  * Lemma 2.5: `fibOrder_prime_le_succ`.
  * Lemma 2.6: `fibOrder_le_two_mul`, `fibOrder_eq_two_mul_iff`.
  * Lemma 2.7: `coprime_prime_fibOrder`.
  * Lemma 2.9:
    `fibOrder_prime_pow_odd`, `fibOrder_prime_pow_odd_exists`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2309_14501

/-! ### Prime-power entry values and formulas -/

/-- Dyadic prime-power formula: $z(2^a) = 2^{a - 2} \cdot 3$ for every $a \ge 3$. -/
theorem fibOrder_two_pow {a : ℕ} (ha : 3 ≤ a) : fibOrder (2 ^ a) = 2 ^ (a - 2) * 3 := by
  rw [fibOrder_def, IsLehmerPair.lehmerRank_two_pow fibLehmerZeta fibLehmerEta (by decide)
    (by omega), ← fibOrder_def, fibOrder_four, lehmerSeqInt_one_neg_one_eq_fib,
    padicValInt.of_nat, show Nat.fib 6 = 2 ^ 3 by decide,
    multiplicity_base_pow (by decide : 1 < 2) 3]
  have hpow : 2 ^ (a - 3) * 6 = 2 ^ (a - 3 + 1) * 3 := by
    rw [pow_succ']
    ring
  rw [hpow, show a - 3 + 1 = a - 2 by omega]

/-- Triadic prime-power formula: $z(3^b) = 4 \cdot 3^{b - 1}$ for every $b \ge 1$. -/
theorem fibOrder_three_pow {b : ℕ} (hb : 1 ≤ b) : fibOrder (3 ^ b) = 4 * 3 ^ (b - 1) := by
  rw [fibOrder_def, IsLehmerPair.lehmerRank_prime_pow fibLehmerZeta fibLehmerEta (by decide)
    (by decide) (by decide) hb, lehmerEntryVal_def, ← fibOrder_def, fibOrder_three,
    lehmerSeqInt_one_neg_one_eq_fib, padicValInt.of_nat, show Nat.fib 4 = 3 by decide,
    Nat.multiplicity_self (by decide : 1 < 3), mul_comm]

/-- Exact formula $z(5^k) = 5^k$ for every $k \ge 0$. -/
theorem fibOrder_five_pow (k : ℕ) : fibOrder (5 ^ k) = 5 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [fibOrder_def, IsLehmerPair.lehmerRank_prime_pow fibLehmerZeta fibLehmerEta (by decide)
      (by decide) (by decide) hk, lehmerEntryVal_def, ← fibOrder_def, fibOrder_five,
      lehmerSeqInt_one_neg_one_eq_fib, padicValInt.of_nat, show Nat.fib 5 = 5 by decide,
      Nat.multiplicity_self (by decide : 1 < 5), ← pow_succ]
    congr 1
    omega

/-- Every power $5^k$ ($k \ge 0$) is a Fibonacci fixed point. -/
theorem isFibFixedPoint_five_pow (k : ℕ) : IsFibFixedPoint (5 ^ k) :=
  isFibFixedPoint_iff.mpr ⟨Nat.one_le_pow k 5 (by decide), fibOrder_five_pow k⟩

/-- Exact formula $z(12 \cdot 5^k) = 12 \cdot 5^k$ for every $k \ge 0$. -/
theorem fibOrder_twelve_mul_five_pow (k : ℕ) : fibOrder (12 * 5 ^ k) = 12 * 5 ^ k := by
  have hcop : Nat.Coprime 12 (5 ^ k) := (by decide : Nat.Coprime 12 5).pow_right k
  rw [fibOrder_mul_of_coprime (by decide) (Nat.one_le_pow k 5 (by decide)) hcop,
    fibOrder_twelve, fibOrder_five_pow, hcop.lcm_eq_mul]

/-- Every integer $12 \cdot 5^k$ ($k \ge 0$) is a Fibonacci fixed point. -/
theorem isFibFixedPoint_twelve_mul_five_pow (k : ℕ) : IsFibFixedPoint (12 * 5 ^ k) :=
  isFibFixedPoint_iff.mpr ⟨Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
    fibOrder_twelve_mul_five_pow k⟩

/-- Odd-prime prime-power formula: for an odd prime $p \ne 2$ and $e \ge 1$,
$z(p^e) = p^{e - \nu_p(F_{z(p)})} z(p)$ and $1 \le \nu_p(F_{z(p)})$. -/
theorem fibOrder_prime_pow_odd {p e : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (he : 1 ≤ e) :
    fibOrder (p ^ e) = p ^ (e - padicValNat p (Nat.fib (fibOrder p))) * fibOrder p ∧
      1 ≤ padicValNat p (Nat.fib (fibOrder p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hval : lehmerEntryVal 1 (-1) p = padicValNat p (Nat.fib (fibOrder p)) := by
    rw [lehmerEntryVal_def, ← fibOrder_def, lehmerSeqInt_one_neg_one_eq_fib,
      padicValInt.of_nat, ← Nat.padicValNat_def]
  refine ⟨?_, ?_⟩
  · rw [fibOrder_def, IsLehmerPair.lehmerRank_prime_pow fibLehmerZeta fibLehmerEta hp hp_odd
      (by simp) he, hval, ← fibOrder_def]
  · rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd (Nat.fib_pos.mpr (fibOrder_pos hp.one_lt.le)).ne'
      (dvd_fib_fibOrder hp.one_lt.le)

/-- Existential odd-prime prime-power formula: for an odd prime $p \ne 2$ and $e \ge 1$, there
exists $r \le e - 1$ such that $z(p^e) = p^r z(p)$. -/
theorem fibOrder_prime_pow_odd_exists {p e : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (he : 1 ≤ e) :
    ∃ r : ℕ, r ≤ e - 1 ∧ fibOrder (p ^ e) = p ^ r * fibOrder p := by
  obtain ⟨hform, hge⟩ := fibOrder_prime_pow_odd hp hp_odd he
  exact ⟨e - padicValNat p (Nat.fib (fibOrder p)), by omega, hform⟩

/-! ### Prime-factorization and Fin-LCM laws -/

private lemma finset_prod_eq_lcm_of_pairwise {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) :
    ∏ i ∈ s, f i = s.lcm f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.lcm_insert, lcm_eq_nat_lcm, ← ih]
    · refine (Nat.Coprime.prod_right fun j hj ↦ ?_).lcm_eq_mul.symm
      exact hcop a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj))
    · intro i hi j hj hij
      exact hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

/-- Prime-factorization LCM law: for every $n \ge 1$,
$z(n) = \mathrm{lcm}_{p \in \mathrm{primeFactors}(n)} z(p^{v_p(n)})$. -/
theorem fibOrder_primeFactors_lcm {n : ℕ} (hn : 1 ≤ n) :
    fibOrder n = n.primeFactors.lcm (fun p ↦ fibOrder (p ^ n.factorization p)) := by
  have hn_ne : n ≠ 0 := by omega
  have hprod : n = n.primeFactors.lcm (fun p ↦ p ^ n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn_ne]
    refine finset_prod_eq_lcm_of_pairwise n.primeFactors (fun p ↦ p ^ n.factorization p) ?_
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  conv_lhs => rw [hprod]
  refine fibOrder_finset_lcm n.primeFactors (fun p ↦ p ^ n.factorization p) fun p hp ↦ ?_
  exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos

/-- Finite LCM law on `Fin m`: for any family $(f_i)_{i < m}$ of positive integers,
$z(\mathrm{lcm}_i f_i) = \mathrm{lcm}_i z(f_i)$. -/
theorem fibOrder_fin_lcm {m : ℕ} (f : Fin m → ℕ) (hf : ∀ i, 1 ≤ f i) :
    fibOrder (Finset.univ.lcm f) = Finset.univ.lcm (fun i ↦ fibOrder (f i)) :=
  fibOrder_finset_lcm Finset.univ f fun i _ ↦ hf i

/-- Prime-power product law on `Fin m`: for distinct primes $(p_i)_{i < m}$ and exponents
$e_i \ge 1$, $z(\prod_i p_i^{e_i}) = \mathrm{lcm}_i z(p_i^{e_i})$. -/
theorem fibOrder_prod_prime_pow {m : ℕ} (p e : Fin m → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 1 ≤ e i) :
    fibOrder (∏ i, p i ^ e i) = Finset.univ.lcm (fun i ↦ fibOrder (p i ^ e i)) := by
  have hpos : ∀ i : Fin m, 1 ≤ p i ^ e i := fun i ↦ by
    have hei : 1 ≤ e i := he i
    calc
      1 ≤ p i := (hp i).one_lt.le
      _ ≤ p i ^ e i := Nat.le_self_pow (by omega) (p i)
  have hprod : ∏ i : Fin m, p i ^ e i = Finset.univ.lcm (fun i ↦ p i ^ e i) := by
    refine finset_prod_eq_lcm_of_pairwise Finset.univ (fun i ↦ p i ^ e i) ?_
    intro i _ j _ hij
    exact ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow (e i) (e j)
  rw [hprod]
  exact fibOrder_fin_lcm (fun i ↦ p i ^ e i) hpos

/-! ### Prime bounds and coprimality -/

/-- For every prime $p \notin \{2, 5\}$, $z(p) \mid p - 1$ or $z(p) \mid p + 1$. -/
theorem fibOrder_prime_dvd_sub_one_or_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) :
    fibOrder p ∣ p - 1 ∨ fibOrder p ∣ p + 1 := by
  have hndisc : ¬ (p : ℤ) ∣ (1 : ℤ) - 4 * (-1) := by
    intro hdvd
    have hnat : p ∣ 5 := by exact_mod_cast (Int.dvd_natAbs.mpr hdvd)
    exact hp5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hnat |>.resolve_left hp.ne_one)
  have hnc1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro hdvd
    have hnat : p ∣ 1 := by exact_mod_cast (Int.dvd_natAbs.mpr hdvd)
    exact hp.not_dvd_one hnat
  simpa only [fibOrder_def] using
    IsLehmerPair.lehmerRank_dvd_sub_one_or_add_one fibLehmerZeta fibLehmerEta hp hp2
      (by simp) hndisc hnc1

/-- Prime upper bound: $z(p) \le p + 1$ for every prime $p$. -/
theorem fibOrder_prime_le_succ {p : ℕ} (hp : p.Prime) : fibOrder p ≤ p + 1 := by
  by_cases hp2 : p = 2
  · subst hp2; simp
  · by_cases hp5 : p = 5
    · subst hp5; simp
    · have hp2_le : 2 ≤ p := hp.two_le
      rcases fibOrder_prime_dvd_sub_one_or_add_one hp hp2 hp5 with hd | hd
      · exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
      · exact Nat.le_of_dvd (by omega) hd

/-- Prime coprimality: $\gcd(p, z(p)) = 1$ for every prime $p \ne 5$. -/
theorem coprime_prime_fibOrder {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    Nat.Coprime p (fibOrder p) := by
  by_cases hp2 : p = 2
  · subst hp2; rw [fibOrder_two]; decide
  · refine hp.coprime_iff_not_dvd.mpr fun hpd ↦ ?_
    have hp1 : 1 ≤ p := hp.pos
    rcases fibOrder_prime_dvd_sub_one_or_add_one hp hp2 hp5 with hd | hd
    · have hsub : p ∣ p - 1 := dvd_trans hpd hd
      have h1 : p ∣ p - (p - 1) := Nat.dvd_sub dvd_rfl hsub
      rw [show p - (p - 1) = 1 by omega] at h1
      exact hp.not_dvd_one h1
    · have hadd : p ∣ p + 1 := dvd_trans hpd hd
      have h1 : p ∣ (p + 1) - p := Nat.dvd_sub hadd dvd_rfl
      rw [Nat.add_sub_cancel_left] at h1
      exact hp.not_dvd_one h1

/-- Every prime divisor $q$ of $z(p)$ for an odd prime $p \ne 2$ satisfies $q \le p$. -/
theorem prime_le_of_dvd_fibOrder_prime {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hdvd : q ∣ fibOrder p) : q ≤ p := by
  rw [fibOrder_def] at hdvd
  exact IsLehmerPair.prime_le_of_dvd_lehmerRank fibLehmerZeta fibLehmerEta hp hp2
    (by simp) hq hdvd

/-! ### Fixed-point classification and LCM closure -/

private lemma exists_mem_pow_dvd_of_pow_dvd_finset_lcm {ι : Type*} (s : Finset ι)
    (g : ι → ℕ) (hg : ∀ i ∈ s, 1 ≤ g i) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hdvd : p ^ e ∣ s.lcm g) : ∃ i ∈ s, p ^ e ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    exfalso
    have h1 : p ^ e = 1 := Nat.eq_one_of_dvd_one hdvd
    have hlt : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  | insert a s ha ih =>
    rw [Finset.lcm_insert, lcm_eq_nat_lcm] at hdvd
    have ha_pos : 1 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 1 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hslcm_pos : 1 ≤ s.lcm g :=
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi ↦ by have := hs_pos i hi; omega)
    have hpow_lcm : p ^ e ∣ g a ∨ p ^ e ∣ s.lcm g := by
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (by omega) (by omega)),
        Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply, le_sup_iff,
        ← hp.pow_dvd_iff_le_factorization (by omega),
        ← hp.pow_dvd_iff_le_factorization (by omega)] at hdvd
      exact hdvd
    rcases hpow_lcm with hga | hslcm
    · exact ⟨a, Finset.mem_insert_self a s, hga⟩
    · obtain ⟨i, hi, hgi⟩ := ih hs_pos hslcm
      exact ⟨i, Finset.mem_insert_of_mem hi, hgi⟩

private lemma prime_dvd_fibOrder_two_pow_eq {a q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ fibOrder (2 ^ a)) : q = 2 ∨ q = 3 := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [pow_zero, fibOrder_one, Nat.dvd_one] at hdvd
    exact absurd hdvd hq.ne_one
  · by_cases ha1 : a = 1
    · subst ha1
      simp only [pow_one, fibOrder_two] at hdvd
      exact Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd |>.resolve_left hq.ne_one)
    · by_cases ha2 : a = 2
      · subst ha2; rw [show (2 : ℕ) ^ 2 = 4 by decide, fibOrder_four] at hdvd
        rcases hq.dvd_mul.mp (show q ∣ 2 * 3 from hdvd) with hq2 | hq3
        · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one)
        · exact Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 |>.resolve_left hq.ne_one)
      · rw [fibOrder_two_pow (by omega)] at hdvd
        rcases hq.dvd_mul.mp hdvd with hq2 | hq3
        · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2) |>.resolve_left
            hq.ne_one)
        · exact Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 |>.resolve_left hq.ne_one)

private lemma prime_dvd_fibOrder_three_pow_eq {b q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ fibOrder (3 ^ b)) : q = 2 ∨ q = 3 := by
  by_cases hb0 : b = 0
  · subst hb0
    simp only [pow_zero, fibOrder_one, Nat.dvd_one] at hdvd
    exact absurd hdvd hq.ne_one
  · rw [fibOrder_three_pow (by omega)] at hdvd
    rcases hq.dvd_mul.mp hdvd with hq4 | hq3
    · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hq4)) |>.resolve_left hq.ne_one)
    · exact Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (hq.dvd_of_dvd_pow hq3) |>.resolve_left hq.ne_one)

private lemma primeFactors_le_five_of_isFibFixedPoint {n : ℕ} (hfp : IsFibFixedPoint n) :
    ∀ p ∈ n.primeFactors, p ≤ 5 := by
  obtain ⟨hn, hzn⟩ := hfp
  by_contra! hbig
  obtain ⟨q0, hq0_mem, hq0_gt⟩ := hbig
  have hne : n.primeFactors.Nonempty := ⟨q0, hq0_mem⟩
  set p := n.primeFactors.max' hne
  have hp_mem : p ∈ n.primeFactors := Finset.max'_mem n.primeFactors hne
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_gt5 : 5 < p := lt_of_lt_of_le hq0_gt (Finset.le_max' n.primeFactors q0 hq0_mem)
  have hp_ge7 : 7 ≤ p := by
    by_contra! hlt
    have : p = 6 := by omega
    rw [this] at hp
    exact absurd hp (by decide)
  set e := n.factorization p
  have he : 1 ≤ e :=
    (hp.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp_mem)
  have hpe_dvd_n : p ^ e ∣ n := Nat.ordProj_dvd n p
  rw [← hzn, fibOrder_primeFactors_lcm hn] at hpe_dvd_n
  have hg_pos : ∀ q ∈ n.primeFactors, 1 ≤ fibOrder (q ^ n.factorization q) := fun q hq ↦
    fibOrder_pos (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos)
  obtain ⟨q, hq_mem, hq_dvd⟩ :=
    exists_mem_pow_dvd_of_pow_dvd_finset_lcm n.primeFactors _ hg_pos hp he hpe_dvd_n
  rcases eq_or_ne q p with rfl | hqp
  · obtain ⟨r, hr_le, hform⟩ := fibOrder_prime_pow_odd_exists hp (by omega) he
    rw [hform] at hq_dvd
    have hcop_pow : Nat.Coprime (p ^ e) (fibOrder p) :=
      (coprime_prime_fibOrder hp (by omega)).pow_left e
    have hpow_dvd : p ^ e ∣ p ^ r := hcop_pow.dvd_of_dvd_mul_right hq_dvd
    have he_le_r : e ≤ r := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow_dvd
    omega
  · have hp_dvd_z : p ∣ fibOrder (q ^ n.factorization q) :=
      dvd_trans (dvd_pow_self p (by omega)) hq_dvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_lt_p : q < p :=
      lt_of_le_of_ne (Finset.le_max' n.primeFactors q hq_mem) hqp
    by_cases hq2 : q = 2
    · subst hq2
      rcases prime_dvd_fibOrder_two_pow_eq hp hp_dvd_z with hp2 | hp3 <;> omega
    · have heq : 1 ≤ n.factorization q :=
        (hq_prime.dvd_iff_one_le_factorization (by omega)).mp
          (Nat.dvd_of_mem_primeFactors hq_mem)
      obtain ⟨r, -, hform⟩ := fibOrder_prime_pow_odd_exists hq_prime hq2 heq
      rw [hform] at hp_dvd_z
      rcases hp.dvd_mul.mp hp_dvd_z with hp_qr | hp_zq
      · have hpq : p = q :=
          (Nat.dvd_prime hq_prime).mp (hp.dvd_of_dvd_pow hp_qr) |>.resolve_left hp.ne_one
        omega
      · have hp_le_q : p ≤ q := prime_le_of_dvd_fibOrder_prime hq_prime hq2 hp hp_zq
        omega

private lemma factor_two_three_five_of_primeFactors_le_five {n : ℕ} (hn : 1 ≤ n)
    (hle5 : ∀ p ∈ n.primeFactors, p ≤ 5) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 5 ^ n.factorization 5 := by
  have hn_ne : n ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp5 : p ≤ 5 := hle5 p hp
    interval_cases p
    all_goals try exact absurd hprime (by decide)
    all_goals simp
  have heq : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
      ∏ p ∈ ({2, 3, 5} : Finset ℕ), p ^ n.factorization p :=
    Finset.prod_subset hsub fun p _ hp_not ↦ by
      have hfz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_not
      rw [hfz, pow_zero]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn_ne, heq,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma lcm_fibOrder_two_three_eq_mul_imp {a b : ℕ}
    (h : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) = 2 ^ a * 3 ^ b) :
    (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by
  by_cases ha3 : 3 ≤ a
  · exfalso
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [pow_zero, mul_one, fibOrder_one, Nat.lcm_one_right, fibOrder_two_pow ha3] at h
      have h3_dvd : 3 ∣ 2 ^ a := h ▸ dvd_mul_left 3 (2 ^ (a - 2))
      have h32 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_dvd
      omega
    · have ha_dvd : fibOrder (2 ^ a) ∣ 2 ^ max (a - 2) 2 * 3 ^ max 1 (b - 1) := by
        rw [fibOrder_two_pow ha3]
        exact mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left _ _))
          (pow_one 3 ▸ Nat.pow_dvd_pow 3 (le_max_left _ _))
      have hb_dvd : fibOrder (3 ^ b) ∣ 2 ^ max (a - 2) 2 * 3 ^ max 1 (b - 1) := by
        rw [fibOrder_three_pow hb]
        exact mul_dvd_mul (show 4 ∣ 2 ^ max (a - 2) 2 from
          show 2 ^ 2 ∣ 2 ^ max (a - 2) 2 from Nat.pow_dvd_pow 2 (le_max_right _ _))
          (Nat.pow_dvd_pow 3 (le_max_right _ _))
      have h2a_dvd : 2 ^ a ∣ 2 ^ max (a - 2) 2 * 3 ^ max 1 (b - 1) :=
        dvd_trans (dvd_mul_right (2 ^ a) (3 ^ b)) (h ▸ Nat.lcm_dvd ha_dvd hb_dvd)
      have hcop : Nat.Coprime (2 ^ a) (3 ^ max 1 (b - 1)) :=
        (by decide : Nat.Coprime 2 3).pow _ _
      have hle : a ≤ max (a - 2) 2 :=
        (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
          (hcop.dvd_of_dvd_mul_right h2a_dvd)
      omega
  · by_cases hb2 : 2 ≤ b
    · exfalso
      have ha_dvd_6 : fibOrder (2 ^ a) ∣ 6 := by
        have : a ≤ 2 := by omega
        interval_cases a
        · simp
        · simp [fibOrder_two]
        · rw [show (2 : ℕ) ^ 2 = 4 by decide, fibOrder_four]
      have h6_dvd_zb : 6 ∣ fibOrder (3 ^ b) := by
        rw [fibOrder_three_pow (by omega)]
        have h3_dvd : 3 ∣ 3 ^ (b - 1) := dvd_pow_self 3 (by omega)
        exact dvd_trans (by decide : 6 ∣ 2 * 3) (mul_dvd_mul (by decide : 2 ∣ 4) h3_dvd)
      have hlcm : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) = fibOrder (3 ^ b) :=
        Nat.lcm_eq_right (dvd_trans ha_dvd_6 h6_dvd_zb)
      rw [hlcm, fibOrder_three_pow (by omega)] at h
      have h3b_dvd : 3 ^ b ∣ 4 * 3 ^ (b - 1) :=
        dvd_trans (dvd_mul_left (3 ^ b) (2 ^ a)) h.symm.dvd
      have hcop : Nat.Coprime (3 ^ b) 4 := (by decide : Nat.Coprime 3 4).pow_left b
      have hle : b ≤ b - 1 :=
        (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp (hcop.dvd_of_dvd_mul_left h3b_dvd)
      omega
    · have ha_le : a ≤ 2 := by omega
      have hb_le : b ≤ 1 := by omega
      interval_cases a <;> interval_cases b <;>
        simp only [pow_zero, pow_one, mul_one, one_mul, fibOrder_one, fibOrder_two,
          fibOrder_three, show (2 : ℕ) ^ 2 = 4 by decide, fibOrder_four] at h
      · exact Or.inl ⟨rfl, rfl⟩
      · exfalso; revert h; decide
      · exfalso; revert h; decide
      · exfalso; revert h; decide
      · exfalso; revert h; decide
      · exact Or.inr ⟨rfl, rfl⟩

/-- Fixed-point classification: $n$ is a Fibonacci fixed point if and only if $n = 5^k$ or
$n = 12 \cdot 5^k$ for some $k \ge 0$. -/
theorem isFibFixedPoint_iff_eq_five_pow_or_twelve_mul {n : ℕ} :
    IsFibFixedPoint n ↔ ∃ k : ℕ, n = 5 ^ k ∨ n = 12 * 5 ^ k := by
  constructor
  · intro hfp
    have hn : 1 ≤ n := hfp.1
    have hzn : fibOrder n = n := hfp.2
    have hfac := factor_two_three_five_of_primeFactors_le_five hn
      (primeFactors_le_five_of_isFibFixedPoint hfp)
    set a := n.factorization 2
    set b := n.factorization 3
    set c := n.factorization 5
    have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
    have hcop23_5 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
      (((by decide : Nat.Coprime 2 5).pow_left a).mul_left
        ((by decide : Nat.Coprime 3 5).pow_left b)).pow_right c
    have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have h3b_pos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    have h23_pos : 1 ≤ 2 ^ a * 3 ^ b := Nat.mul_pos h2a_pos h3b_pos
    have h5c_pos : 1 ≤ 5 ^ c := Nat.one_le_pow c 5 (by decide)
    have hz_eq : fibOrder (2 ^ a * 3 ^ b * 5 ^ c) =
        Nat.lcm (Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b))) (5 ^ c) := by
      rw [fibOrder_mul_of_coprime h23_pos h5c_pos hcop23_5,
        fibOrder_mul_of_coprime h2a_pos h3b_pos hcop23, fibOrder_five_pow]
    have hz2_cop5 : Nat.Coprime (fibOrder (2 ^ a)) 5 := by
      refine Nat.Coprime.symm ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h5 ↦ ?_)
      rcases prime_dvd_fibOrder_two_pow_eq (by decide) h5 with h | h <;> omega
    have hz3_cop5 : Nat.Coprime (fibOrder (3 ^ b)) 5 := by
      refine Nat.Coprime.symm ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h5 ↦ ?_)
      rcases prime_dvd_fibOrder_three_pow_eq (by decide) h5 with h | h <;> omega
    have hlcm_cop5c : Nat.Coprime (Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b))) (5 ^ c) := by
      refine Nat.Coprime.pow_right c ?_
      exact Nat.Coprime.symm ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h5 ↦ by
        have h1 : 5 ∣ fibOrder (2 ^ a) * fibOrder (3 ^ b) :=
          dvd_trans h5 (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        rcases (by decide : Nat.Prime 5).dvd_mul.mp h1 with h2 | h3
        · exact (by decide : Nat.Prime 5).not_dvd_one
            (hz2_cop5.gcd_eq_one ▸ Nat.dvd_gcd h2 dvd_rfl)
        · exact (by decide : Nat.Prime 5).not_dvd_one
            (hz3_cop5.gcd_eq_one ▸ Nat.dvd_gcd h3 dvd_rfl))
    have hmul_eq : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) * 5 ^ c =
        (2 ^ a * 3 ^ b) * 5 ^ c := by
      rw [← hlcm_cop5c.lcm_eq_mul, ← hz_eq, ← hfac, hzn]
    have h23_eq : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) = 2 ^ a * 3 ^ b :=
      Nat.eq_of_mul_eq_mul_right h5c_pos hmul_eq
    rcases lcm_fibOrder_two_three_eq_mul_imp h23_eq with ⟨ha0, hb0⟩ | ⟨ha2, hb1⟩
    · refine ⟨c, Or.inl ?_⟩
      rw [ha0, hb0] at hfac
      simpa using hfac
    · refine ⟨c, Or.inr ?_⟩
      rw [ha2, hb1] at hfac
      simpa [show (2 : ℕ) ^ 2 * 3 ^ 1 = 12 by decide] using hfac
  · rintro ⟨k, rfl | rfl⟩
    · exact isFibFixedPoint_five_pow k
    · exact isFibFixedPoint_twelve_mul_five_pow k

/-- Fixed-point equation for $n \ge 1$: $z(n) = n$ if and only if $n = 5^k$ or $n = 12 \cdot 5^k$
for some $k \ge 0$. -/
theorem fibOrder_eq_self_iff {n : ℕ} (hn : 1 ≤ n) :
    fibOrder n = n ↔ ∃ k : ℕ, n = 5 ^ k ∨ n = 12 * 5 ^ k := by
  simpa only [isFibFixedPoint_iff, hn, true_and] using
    (isFibFixedPoint_iff_eq_five_pow_or_twelve_mul (n := n))

/-- Least common multiple closure: if $a$ and $b$ are Fibonacci fixed points, so is
$\mathrm{lcm}(a, b)$. -/
theorem IsFibFixedPoint.lcm {a b : ℕ} (ha : IsFibFixedPoint a) (hb : IsFibFixedPoint b) :
    IsFibFixedPoint (Nat.lcm a b) := by
  have ha0 : a ≠ 0 := by have := ha.1; omega
  have hb0 : b ≠ 0 := by have := hb.1; omega
  refine isFibFixedPoint_iff.mpr ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha0 hb0), ?_⟩
  rw [fibOrder_lcm ha.1 hb.1, ha.2, hb.2]

/-! ### Sallé's upper bound and equality characterization -/

private lemma fibOrder_prime_pow_lt_self {p e : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (he : 1 ≤ e)
    (hne : fibOrder p ≠ p + 1) : fibOrder (p ^ e) < p ^ e := by
  obtain ⟨r, hr, hform⟩ := fibOrder_prime_pow_odd_exists hp (by omega) he
  have hle : fibOrder p ≤ p + 1 := fibOrder_prime_le_succ hp
  have hcop : Nat.Coprime p (fibOrder p) := coprime_prime_fibOrder hp (by omega)
  have hz_ne_p : fibOrder p ≠ p := fun heq ↦
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_of_eq heq.symm))
  have hz_lt_p : fibOrder p < p := by omega
  have hpr_pos : 0 < p ^ r := Nat.pow_pos hp.pos
  calc
    fibOrder (p ^ e) = p ^ r * fibOrder p := hform
    _ < p ^ r * p := Nat.mul_lt_mul_of_pos_left hz_lt_p hpr_pos
    _ = p ^ (r + 1) := (pow_succ p r).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)

private lemma fibOrder_prime_pow_even_and_bound {p e : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (he : 1 ≤ e) (heq : fibOrder p = p + 1) :
    2 ∣ fibOrder (p ^ e) ∧ 7 * (fibOrder (p ^ e) / 2) ≤ 4 * p ^ e := by
  obtain ⟨r, hr, hform⟩ := fibOrder_prime_pow_odd_exists hp (by omega) he
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hk3 : 3 ≤ k := by omega
  have hdiv2_p : fibOrder p = 2 * (k + 1) := by rw [heq]; omega
  have hdiv2 : 2 ∣ fibOrder (p ^ e) := by
    rw [hform, hdiv2_p]
    exact ⟨p ^ r * (k + 1), by ring⟩
  refine ⟨hdiv2, ?_⟩
  have hhalf : fibOrder (p ^ e) / 2 = p ^ r * (k + 1) := by
    rw [hform, hdiv2_p, show p ^ r * (2 * (k + 1)) = 2 * (p ^ r * (k + 1)) by ring,
      Nat.mul_div_right _ (by decide)]
  rw [hhalf]
  have h7_le_4p : 7 * (k + 1) ≤ 4 * p := by omega
  calc
    7 * (p ^ r * (k + 1)) = p ^ r * (7 * (k + 1)) := by ring
    _ ≤ p ^ r * (4 * p) := Nat.mul_le_mul_left _ h7_le_4p
    _ = 4 * p ^ (r + 1) := by rw [pow_succ]; ring
    _ ≤ 4 * p ^ e := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hp.pos (by omega))

private lemma finset_lcm_le_prod {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i ∈ s, 1 ≤ g i) : s.lcm g ≤ ∏ i ∈ s, g i := by
  refine Nat.le_of_dvd (Finset.prod_pos fun i hi ↦ hg i hi) ?_
  exact Finset.lcm_dvd fun i hi ↦ Finset.dvd_prod_of_mem g hi

private lemma lcm_two_mul_le_mul {a T : ℕ} (ha : 1 ≤ a) (hT : 1 ≤ T) (h2 : 2 ∣ a) :
    Nat.lcm a (2 * T) ≤ a * T := by
  obtain ⟨k, rfl⟩ := h2
  refine Nat.le_of_dvd (Nat.mul_pos ha hT) (Nat.lcm_dvd (dvd_mul_right _ _) ⟨k, by ring⟩)

private lemma lcm_le_mul_self {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.lcm a b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))

private lemma seven_mul_four_pow_le_four_mul_seven_pow {k : ℕ} (hk : 1 ≤ k) :
    7 * 4 ^ k ≤ 4 * 7 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  calc
    7 * 4 ^ (m + 1) = 28 * 4 ^ m := by rw [pow_succ']; ring
    _ ≤ 28 * 7 ^ m := Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left (by decide) m)
    _ = 4 * 7 ^ (m + 1) := by rw [pow_succ']; ring

private lemma fibOrder_prod_S1_le {n : ℕ} (hn : 1 ≤ n) (S₁ : Finset ℕ)
    (hS₁ : ∀ p ∈ S₁, p ∈ n.primeFactors ∧ 7 ≤ p ∧ fibOrder p ≠ p + 1) :
    let M₁ := ∏ p ∈ S₁, p ^ n.factorization p
    1 ≤ M₁ ∧ fibOrder M₁ ≤ M₁ ∧ (M₁ ≠ 1 → fibOrder M₁ < M₁) := by
  intro M₁
  have hM₁_pos : 1 ≤ M₁ := Finset.prod_pos fun p hp ↦
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (hS₁ p hp).1).pos
  have hM₁_lcm : M₁ = S₁.lcm (fun p ↦ p ^ n.factorization p) := by
    refine finset_prod_eq_lcm_of_pairwise S₁ (fun p ↦ p ^ n.factorization p) ?_
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS₁ p hp).1)
      (Nat.prime_of_mem_primeFactors (hS₁ q hq).1)).mpr hpq).pow _ _
  have hzM₁ : fibOrder M₁ = S₁.lcm (fun p ↦ fibOrder (p ^ n.factorization p)) := by
    rw [hM₁_lcm]
    exact fibOrder_finset_lcm S₁ (fun p ↦ p ^ n.factorization p) fun p hp ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS₁ p hp).1).pos
  have hz_lt : ∀ p ∈ S₁, fibOrder (p ^ n.factorization p) < p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp_mem, hp7, hp_ne⟩ := hS₁ p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have he : 1 ≤ n.factorization p :=
      (hprime.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp_mem)
    exact fibOrder_prime_pow_lt_self hprime hp7 he hp_ne
  have hle : fibOrder M₁ ≤ M₁ := by
    rw [hzM₁]
    refine (finset_lcm_le_prod S₁ (fun p ↦ fibOrder (p ^ n.factorization p)) fun p hp ↦
      fibOrder_pos (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS₁ p hp).1).pos)).trans ?_
    exact Finset.prod_le_prod fun p hp ↦ (hz_lt p hp).le
  refine ⟨hM₁_pos, hle, fun hM₁_ne ↦ ?_⟩
  have hS₁_ne : S₁.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    apply hM₁_ne
    dsimp [M₁]
    rw [h_empty, Finset.prod_empty]
  obtain ⟨p₀, hp₀⟩ := hS₁_ne
  have hrest_pos : 0 < ∏ p ∈ S₁.erase p₀, fibOrder (p ^ n.factorization p) :=
    Finset.prod_pos fun p hp ↦ fibOrder_pos (Nat.one_le_pow _ _
      (Nat.prime_of_mem_primeFactors (hS₁ p (Finset.mem_of_mem_erase hp)).1).pos)
  have hrest_le : ∏ p ∈ S₁.erase p₀, fibOrder (p ^ n.factorization p) ≤
      ∏ p ∈ S₁.erase p₀, p ^ n.factorization p :=
    Finset.prod_le_prod fun p hp ↦ (hz_lt p (Finset.mem_of_mem_erase hp)).le
  rw [hzM₁]
  refine lt_of_le_of_lt (finset_lcm_le_prod S₁ (fun p ↦ fibOrder (p ^ n.factorization p))
    fun p hp ↦ fibOrder_pos (Nat.one_le_pow _ _
      (Nat.prime_of_mem_primeFactors (hS₁ p hp).1).pos)) ?_
  dsimp [M₁]
  rw [← Finset.mul_prod_erase S₁ (fun p ↦ fibOrder (p ^ n.factorization p)) hp₀,
    ← Finset.mul_prod_erase S₁ (fun p ↦ p ^ n.factorization p) hp₀]
  calc
    fibOrder (p₀ ^ n.factorization p₀) *
        ∏ p ∈ S₁.erase p₀, fibOrder (p ^ n.factorization p)
      < p₀ ^ n.factorization p₀ *
          ∏ p ∈ S₁.erase p₀, fibOrder (p ^ n.factorization p) :=
        Nat.mul_lt_mul_of_pos_right (hz_lt p₀ hp₀) hrest_pos
    _ ≤ p₀ ^ n.factorization p₀ * ∏ p ∈ S₁.erase p₀, p ^ n.factorization p :=
        Nat.mul_le_mul_left _ hrest_le

private lemma fibOrder_prod_S2_props {n : ℕ} (hn : 1 ≤ n) (S₂ : Finset ℕ)
    (hS₂ : ∀ p ∈ S₂, p ∈ n.primeFactors ∧ 7 ≤ p ∧ fibOrder p = p + 1) :
    let M₂ := ∏ p ∈ S₂, p ^ n.factorization p
    1 ≤ M₂ ∧ (M₂ = 1 ∨ (2 ∣ fibOrder M₂ ∧ 7 * (fibOrder M₂ / 2) ≤ 4 * M₂)) := by
  intro M₂
  have hM₂_pos : 1 ≤ M₂ := Finset.prod_pos fun p hp ↦
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (hS₂ p hp).1).pos
  refine ⟨hM₂_pos, ?_⟩
  by_cases hS₂_empty : S₂ = ∅
  · left
    dsimp [M₂]
    rw [hS₂_empty, Finset.prod_empty]
  · right
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS₂_empty
    have hM₂_lcm : M₂ = S₂.lcm (fun p ↦ p ^ n.factorization p) := by
      refine finset_prod_eq_lcm_of_pairwise S₂ (fun p ↦ p ^ n.factorization p) ?_
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS₂ p hp).1)
        (Nat.prime_of_mem_primeFactors (hS₂ q hq).1)).mpr hpq).pow _ _
    have hzM₂ : fibOrder M₂ = S₂.lcm (fun p ↦ fibOrder (p ^ n.factorization p)) := by
      rw [hM₂_lcm]
      exact fibOrder_finset_lcm S₂ (fun p ↦ p ^ n.factorization p) fun p hp ↦
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS₂ p hp).1).pos
    have hprop : ∀ p ∈ S₂,
        2 ∣ fibOrder (p ^ n.factorization p) ∧
          7 * (fibOrder (p ^ n.factorization p) / 2) ≤ 4 * p ^ n.factorization p := by
      intro p hp
      obtain ⟨hp_mem, hp7, hp_eq⟩ := hS₂ p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have he : 1 ≤ n.factorization p :=
        (hprime.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp_mem)
      exact fibOrder_prime_pow_even_and_bound hprime hp7 he hp_eq
    have h2_dvd : 2 ∣ fibOrder M₂ := by
      rw [hzM₂]
      exact dvd_trans (hprop p₀ hp₀).1 (Finset.dvd_lcm hp₀)
    refine ⟨h2_dvd, ?_⟩
    let h : ℕ → ℕ := fun p ↦ fibOrder (p ^ n.factorization p) / 2
    have h_pos : ∀ p ∈ S₂, 1 ≤ h p := fun p hp ↦ by
      have hz_pos : 1 ≤ fibOrder (p ^ n.factorization p) :=
        fibOrder_pos (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS₂ p hp).1).pos)
      obtain ⟨t, ht⟩ := (hprop p hp).1
      dsimp [h]
      omega
    have hz_dvd : fibOrder M₂ ∣ 2 * ∏ p ∈ S₂, h p := by
      rw [hzM₂]
      refine Finset.lcm_dvd fun p hp ↦ ?_
      have hgp : fibOrder (p ^ n.factorization p) = 2 * h p :=
        (Nat.mul_div_cancel' (hprop p hp).1).symm
      rw [hgp]
      exact mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem h hp)
    have hhalf_le : fibOrder M₂ / 2 ≤ ∏ p ∈ S₂, h p := by
      have hle := Nat.le_of_dvd (Nat.mul_pos (by decide) (Finset.prod_pos h_pos)) hz_dvd
      obtain ⟨T, hT⟩ := h2_dvd
      rw [hT] at hle ⊢
      rw [Nat.mul_div_right _ (by decide)]
      exact Nat.le_of_mul_le_mul_left hle (by decide)
    have hprod_le : 7 ^ S₂.card * ∏ p ∈ S₂, h p ≤ 4 ^ S₂.card * M₂ := by
      calc
        7 ^ S₂.card * ∏ p ∈ S₂, h p = ∏ p ∈ S₂, (7 * h p) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ ≤ ∏ p ∈ S₂, (4 * p ^ n.factorization p) :=
          Finset.prod_le_prod fun p hp ↦ (hprop p hp).2
        _ = 4 ^ S₂.card * M₂ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hk1 : 1 ≤ S₂.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
    have hpow7 : 7 ^ S₂.card * (7 * ∏ p ∈ S₂, h p) ≤ 7 ^ S₂.card * (4 * M₂) := by
      calc
        7 ^ S₂.card * (7 * ∏ p ∈ S₂, h p) = 7 * (7 ^ S₂.card * ∏ p ∈ S₂, h p) := by ring
        _ ≤ 7 * (4 ^ S₂.card * M₂) := Nat.mul_le_mul_left 7 hprod_le
        _ = (7 * 4 ^ S₂.card) * M₂ := by ring
        _ ≤ (4 * 7 ^ S₂.card) * M₂ :=
          Nat.mul_le_mul_right M₂ (seven_mul_four_pow_le_four_mul_seven_pow hk1)
        _ = 7 ^ S₂.card * (4 * M₂) := by ring
    have h7prod_le : 7 * ∏ p ∈ S₂, h p ≤ 4 * M₂ :=
      Nat.le_of_mul_le_mul_left hpow7 (Nat.pow_pos (by decide))
    exact (Nat.mul_le_mul_left 7 hhalf_le).trans h7prod_le

private lemma lcm_fibOrder_two_three_le_two_mul {a b : ℕ} :
    Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) ≤ 2 * (2 ^ a * 3 ^ b) ∧
      (¬ (a = 1 ∧ b = 1) →
        Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) < 2 * (2 ^ a * 3 ^ b)) := by
  by_cases ha3 : 3 ≤ a
  · by_cases hb0 : b = 0
    · subst hb0
      have hlt : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ 0)) < 2 * (2 ^ a * 3 ^ 0) := by
        rw [pow_zero, mul_one, fibOrder_one, Nat.lcm_one_right, fibOrder_two_pow ha3]
        have heq : 2 * 2 ^ a = 8 * 2 ^ (a - 2) := by
          conv_lhs => rw [show a = (a - 2) + 2 by omega, pow_add]
          ring
        rw [heq]
        have hpos : 0 < 2 ^ (a - 2) := Nat.pow_pos (by decide)
        nlinarith
      exact ⟨hlt.le, fun _ ↦ hlt⟩
    · have hb1 : 1 ≤ b := by omega
      set A := max (a - 2) 2
      set B := max 1 (b - 1)
      have ha_dvd : fibOrder (2 ^ a) ∣ 2 ^ A * 3 ^ B := by
        rw [fibOrder_two_pow ha3]
        exact mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left _ _))
          (pow_one 3 ▸ Nat.pow_dvd_pow 3 (le_max_left _ _))
      have hb_dvd : fibOrder (3 ^ b) ∣ 2 ^ A * 3 ^ B := by
        rw [fibOrder_three_pow hb1]
        exact mul_dvd_mul (show 4 ∣ 2 ^ A from
          show 2 ^ 2 ∣ 2 ^ A from Nat.pow_dvd_pow 2 (le_max_right _ _))
          (Nat.pow_dvd_pow 3 (le_max_right _ _))
      have hle_AB : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) ≤ 2 ^ A * 3 ^ B :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
          (Nat.lcm_dvd ha_dvd hb_dvd)
      have h3B : 3 ^ B ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      have h2A : 2 ^ A < 2 * 2 ^ a := by
        have hA_le : A ≤ a - 1 := by omega
        calc
          2 ^ A ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) hA_le
          _ < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
          _ = 2 * 2 ^ a := by rw [pow_succ']
      have hlt : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) < 2 * (2 ^ a * 3 ^ b) := by
        calc
          Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) ≤ 2 ^ A * 3 ^ B := hle_AB
          _ ≤ 2 ^ A * 3 ^ b := Nat.mul_le_mul_left _ h3B
          _ < (2 * 2 ^ a) * 3 ^ b := Nat.mul_lt_mul_of_pos_right h2A (Nat.pow_pos (by decide))
          _ = 2 * (2 ^ a * 3 ^ b) := by ring
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  · by_cases hb2 : 2 ≤ b
    · have ha_le : a ≤ 2 := by omega
      have ha_dvd_6 : fibOrder (2 ^ a) ∣ 6 := by
        interval_cases a
        · simp
        · simp [fibOrder_two]
        · rw [show (2 : ℕ) ^ 2 = 4 by decide, fibOrder_four]
      have h6_dvd_zb : 6 ∣ fibOrder (3 ^ b) := by
        rw [fibOrder_three_pow (by omega)]
        exact dvd_trans (by decide : 6 ∣ 2 * 3)
          (mul_dvd_mul (by decide : 2 ∣ 4) (dvd_pow_self 3 (by omega)))
      have hlcm : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) = fibOrder (3 ^ b) :=
        Nat.lcm_eq_right (dvd_trans ha_dvd_6 h6_dvd_zb)
      have hlt : Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b)) < 2 * (2 ^ a * 3 ^ b) := by
        rw [hlcm, fibOrder_three_pow (by omega)]
        have h3b_pos : 0 < 3 ^ (b - 1) := Nat.pow_pos (by decide)
        have h2a_ge : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
        have heq : 3 ^ b = 3 * 3 ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
        rw [heq]
        nlinarith
      exact ⟨hlt.le, fun _ ↦ hlt⟩
    · have ha_le : a ≤ 2 := by omega
      have hb_le : b ≤ 1 := by omega
      interval_cases a <;> interval_cases b <;>
        simp only [pow_zero, pow_one, mul_one, one_mul, fibOrder_one, fibOrder_two,
          fibOrder_three, show (2 : ℕ) ^ 2 = 4 by decide, fibOrder_four] <;> decide

private lemma lcm_fibOrder_two_three_M2_lt {a b M₂ zM₂ : ℕ}
    (h2 : 2 ∣ zM₂) (hz_pos : 1 ≤ zM₂) (hbound : 7 * (zM₂ / 2) ≤ 4 * M₂) :
    Nat.lcm (Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b))) zM₂ < 2 * (2 ^ a * 3 ^ b * M₂) := by
  obtain ⟨T, hT_eq⟩ := h2
  have hT_pos : 1 ≤ T := by omega
  have h7T : 7 * T ≤ 4 * M₂ := by
    rw [hT_eq, Nat.mul_div_right _ (by decide)] at hbound
    exact hbound
  have hT_lt : T < M₂ := by omega
  set E := Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b))
  have hE_pos : 1 ≤ E := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
    (fibOrder_eq_zero_iff.not.mpr (by positivity))
    (fibOrder_eq_zero_iff.not.mpr (by positivity)))
  have h2_E_or : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ 2 ∣ E := by
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · exact Or.inl ⟨ha0, hb0⟩
      · right; right; subst ha0
        dsimp [E]
        rw [fibOrder_three_pow (by omega)]
        exact dvd_trans ⟨2 * 3 ^ (b - 1), by ring⟩ (Nat.dvd_lcm_right _ _)
    · by_cases ha1 : a = 1
      · by_cases hb0 : b = 0
        · right; left; exact ⟨ha1, hb0⟩
        · right; right; subst ha1
          dsimp [E]
          rw [fibOrder_three_pow (by omega)]
          exact dvd_trans ⟨2 * 3 ^ (b - 1), by ring⟩ (Nat.dvd_lcm_right _ _)
      · right; right
        by_cases ha2 : a = 2
        · subst ha2
          dsimp [E]
          rw [fibOrder_four]
          exact dvd_trans ⟨3, rfl⟩ (Nat.dvd_lcm_left _ _)
        · dsimp [E]
          rw [fibOrder_two_pow (by omega)]
          exact dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) 3)
            (Nat.dvd_lcm_left _ _)
  rcases h2_E_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h2E
  · have hE1 : E = 1 := by simp [E]
    rw [hE1, Nat.lcm_one_left, hT_eq]
    nlinarith
  · have hE3 : E = 3 := by simp [E, fibOrder_two]
    rw [hE3, hT_eq]
    have hlcm : Nat.lcm 3 (2 * T) ≤ 6 * T :=
      (lcm_le_mul_self (by decide) (by omega)).trans_eq (by ring)
    nlinarith
  · have hlcm_le : Nat.lcm E zM₂ ≤ E * T := by
      rw [hT_eq]
      exact lcm_two_mul_le_mul hE_pos hT_pos h2E
    have hE_le : E ≤ 2 * (2 ^ a * 3 ^ b) := lcm_fibOrder_two_three_le_two_mul.1
    calc
      Nat.lcm E zM₂ ≤ E * T := hlcm_le
      _ < E * M₂ := Nat.mul_lt_mul_of_pos_left hT_lt hE_pos
      _ ≤ 2 * (2 ^ a * 3 ^ b) * M₂ := Nat.mul_le_mul_right M₂ hE_le
      _ = 2 * (2 ^ a * 3 ^ b * M₂) := by ring

private lemma lcm_four_rearrange (x y z w : ℕ) :
    Nat.lcm (Nat.lcm (Nat.lcm x y) z) w = Nat.lcm (Nat.lcm x w) (Nat.lcm y z) := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_) ?_
    · exact dvd_trans (Nat.dvd_lcm_left x w) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (Nat.dvd_lcm_left y z) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (Nat.dvd_lcm_right y z) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (Nat.dvd_lcm_right x w) (Nat.dvd_lcm_left _ _)
  · refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) (Nat.lcm_dvd ?_ ?_)
    · exact dvd_trans (Nat.dvd_lcm_left x y)
        (dvd_trans (Nat.dvd_lcm_left _ z) (Nat.dvd_lcm_left _ w))
    · exact Nat.dvd_lcm_right _ w
    · exact dvd_trans (Nat.dvd_lcm_right x y)
        (dvd_trans (Nat.dvd_lcm_left _ z) (Nat.dvd_lcm_left _ w))
    · exact dvd_trans (Nat.dvd_lcm_right _ z) (Nat.dvd_lcm_left _ w)

private lemma fibOrder_le_two_mul_and_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    fibOrder n ≤ 2 * n ∧ (fibOrder n = 2 * n ↔ ∃ k : ℕ, n = 6 * 5 ^ k) := by
  set S := n.primeFactors.filter (7 ≤ ·)
  set S₁ := S.filter (fun p ↦ ¬ fibOrder p = p + 1)
  set S₂ := S.filter (fun p ↦ fibOrder p = p + 1)
  set a := n.factorization 2
  set b := n.factorization 3
  set c := n.factorization 5
  set M₁ := ∏ p ∈ S₁, p ^ n.factorization p
  set M₂ := ∏ p ∈ S₂, p ^ n.factorization p
  have hS₁_spec : ∀ p ∈ S₁, p ∈ n.primeFactors ∧ 7 ≤ p ∧ fibOrder p ≠ p + 1 := fun p hp ↦ by
    simp only [S₁, S, Finset.mem_filter] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hS₂_spec : ∀ p ∈ S₂, p ∈ n.primeFactors ∧ 7 ≤ p ∧ fibOrder p = p + 1 := fun p hp ↦ by
    simp only [S₂, S, Finset.mem_filter] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hn_eq : n = 2 ^ a * 3 ^ b * 5 ^ c * M₁ * M₂ := by
    have hS_prod : ∏ p ∈ S, p ^ n.factorization p = M₁ * M₂ := by
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ h1 h2
      have hunion : S₁ ∪ S₂ = S := by
        rw [Finset.union_comm]
        exact Finset.filter_union_filter_not_eq (fun p ↦ fibOrder p = p + 1) S
      rw [← hunion]
      exact Finset.prod_union hdisj
    have hle5_S : Disjoint ({2, 3, 5} : Finset ℕ) S := by
      rw [Finset.disjoint_left]
      intro p hp_small hp_S
      simp only [S, Finset.mem_filter] at hp_S
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_small
      omega
    have hunion_all : n.primeFactors ⊆ {2, 3, 5} ∪ S := by
      intro p hp
      by_cases hp7 : 7 ≤ p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hp7⟩)
      · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_le5 : p ≤ 5 := by
          by_contra! hgt
          have : p = 6 := by omega
          rw [this] at hprime
          exact absurd hprime (by decide)
        refine Finset.mem_union_left _ ?_
        interval_cases p
        all_goals try exact absurd hprime (by decide)
        all_goals simp
    have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        ∏ p ∈ ({2, 3, 5} : Finset ℕ) ∪ S, p ^ n.factorization p :=
      Finset.prod_subset hunion_all fun p _ hp_not ↦ by
        have hfz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_not
        rw [hfz, pow_zero]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0), hprod_eq,
      Finset.prod_union hle5_S, hS_prod, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  obtain ⟨hM₁_pos, hzM₁_le, hzM₁_lt⟩ := fibOrder_prod_S1_le hn S₁ hS₁_spec
  obtain ⟨hM₂_pos, hM₂_cases⟩ := fibOrder_prod_S2_props hn S₂ hS₂_spec
  have h23_pos : 1 ≤ 2 ^ a * 3 ^ b := Nat.mul_pos (Nat.one_le_pow _ _ (by decide))
    (Nat.one_le_pow _ _ (by decide))
  have h5c_pos : 1 ≤ 5 ^ c := Nat.one_le_pow _ _ (by decide)
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
  have hcop23_5 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
    (((by decide : Nat.Coprime 2 5).pow_left a).mul_left
      ((by decide : Nat.Coprime 3 5).pow_left b)).pow_right c
  have hcop_235_M1 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) M₁ := by
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    have hp7 : 7 ≤ p := (hS₁_spec p hp).2.1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS₁_spec p hp).1
    refine Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact ((Nat.coprime_primes (by decide) hp_prime).mpr (by omega)).pow_left a
    · exact ((Nat.coprime_primes (by decide) hp_prime).mpr (by omega)).pow_left b
    · exact ((Nat.coprime_primes (by decide) hp_prime).mpr (by omega)).pow_left c
  have hcop_235M1_M2 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c * M₁) M₂ := by
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    have hp7 : 7 ≤ p := (hS₂_spec p hp).2.1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS₂_spec p hp).1
    refine Nat.Coprime.pow_right _ (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact ((Nat.coprime_primes (by decide) hp_prime).mpr (by omega)).pow_left a
    · exact ((Nat.coprime_primes (by decide) hp_prime).mpr (by omega)).pow_left b
    · exact ((Nat.coprime_primes (by decide) hp_prime).mpr (by omega)).pow_left c
    · refine Nat.Coprime.prod_left fun q hq ↦ ?_
      have hne : q ≠ p := fun heq ↦ by
        have h1 := (hS₁_spec q hq).2.2
        have h2 := (hS₂_spec p hp).2.2
        subst heq
        exact h1 h2
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS₁_spec q hq).1) hp_prime).mpr
        hne).pow_left _
  set E := Nat.lcm (fibOrder (2 ^ a)) (fibOrder (3 ^ b))
  have hE_eq : fibOrder (2 ^ a * 3 ^ b) = E := by
    rw [fibOrder_mul_of_coprime (Nat.one_le_pow _ _ (by decide))
      (Nat.one_le_pow _ _ (by decide)) hcop23]
  have hz_eq : fibOrder n = Nat.lcm (Nat.lcm E (fibOrder M₂)) (Nat.lcm (5 ^ c) (fibOrder M₁)) := by
    conv_lhs => rw [hn_eq]
    rw [fibOrder_mul_of_coprime (Nat.mul_pos (Nat.mul_pos h23_pos h5c_pos) hM₁_pos)
        hM₂_pos hcop_235M1_M2,
      fibOrder_mul_of_coprime (Nat.mul_pos h23_pos h5c_pos) hM₁_pos hcop_235_M1,
      fibOrder_mul_of_coprime h23_pos h5c_pos hcop23_5, hE_eq, fibOrder_five_pow]
    exact lcm_four_rearrange E (5 ^ c) (fibOrder M₁) (fibOrder M₂)
  have hE_pos : 1 ≤ E := hE_eq ▸ fibOrder_pos h23_pos
  have hzM₁_pos : 1 ≤ fibOrder M₁ := fibOrder_pos hM₁_pos
  have hzM₂_pos : 1 ≤ fibOrder M₂ := fibOrder_pos hM₂_pos
  have hlcm_5M1_pos : 1 ≤ Nat.lcm (5 ^ c) (fibOrder M₁) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hlcm_EM2_pos : 1 ≤ Nat.lcm E (fibOrder M₂) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hz_le_prod : fibOrder n ≤ Nat.lcm E (fibOrder M₂) * (5 ^ c * fibOrder M₁) := by
    rw [hz_eq]
    exact (lcm_le_mul_self hlcm_EM2_pos hlcm_5M1_pos).trans
      (Nat.mul_le_mul_left _ (lcm_le_mul_self h5c_pos hzM₁_pos))
  have hmain : Nat.lcm E (fibOrder M₂) ≤ 2 * (2 ^ a * 3 ^ b * M₂) ∧
      (¬ (a = 1 ∧ b = 1 ∧ M₂ = 1) →
        Nat.lcm E (fibOrder M₂) < 2 * (2 ^ a * 3 ^ b * M₂)) := by
    rcases hM₂_cases with hM₂_one | ⟨h2_zM₂, h7_bound⟩
    · have hM₂_one' : M₂ = 1 := hM₂_one
      rw [hM₂_one', fibOrder_one, Nat.lcm_one_right, mul_one]
      refine ⟨lcm_fibOrder_two_three_le_two_mul.1, fun hne ↦ ?_⟩
      exact lcm_fibOrder_two_three_le_two_mul.2 fun hab ↦ hne ⟨hab.1, hab.2, rfl⟩
    · have hlt := lcm_fibOrder_two_three_M2_lt (a := a) (b := b) h2_zM₂ hzM₂_pos h7_bound
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  have hle_2n : fibOrder n ≤ 2 * n := by
    calc
      fibOrder n ≤ Nat.lcm E (fibOrder M₂) * (5 ^ c * fibOrder M₁) := hz_le_prod
      _ ≤ (2 * (2 ^ a * 3 ^ b * M₂)) * (5 ^ c * M₁) :=
        Nat.mul_le_mul hmain.1 (Nat.mul_le_mul_left (5 ^ c) hzM₁_le)
      _ = 2 * n := by (conv_rhs => rw [hn_eq]); ring
  refine ⟨hle_2n, ?_⟩
  constructor
  · intro heq
    have habM₂ : a = 1 ∧ b = 1 ∧ M₂ = 1 := by
      by_contra hne
      have hlt : fibOrder n < 2 * n := calc
        fibOrder n ≤ Nat.lcm E (fibOrder M₂) * (5 ^ c * fibOrder M₁) := hz_le_prod
        _ < (2 * (2 ^ a * 3 ^ b * M₂)) * (5 ^ c * fibOrder M₁) :=
          Nat.mul_lt_mul_of_pos_right (hmain.2 hne) (Nat.mul_pos h5c_pos hzM₁_pos)
        _ ≤ (2 * (2 ^ a * 3 ^ b * M₂)) * (5 ^ c * M₁) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hzM₁_le)
        _ = 2 * n := by (conv_rhs => rw [hn_eq]); ring
      omega
    have hM1_eq : M₁ = 1 := by
      by_contra hne1
      have hlt : fibOrder n < 2 * n := calc
        fibOrder n ≤ Nat.lcm E (fibOrder M₂) * (5 ^ c * fibOrder M₁) := hz_le_prod
        _ ≤ (2 * (2 ^ a * 3 ^ b * M₂)) * (5 ^ c * fibOrder M₁) :=
          Nat.mul_le_mul_right _ hmain.1
        _ < (2 * (2 ^ a * 3 ^ b * M₂)) * (5 ^ c * M₁) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (hzM₁_lt hne1) h5c_pos)
            (by positivity)
        _ = 2 * n := by (conv_rhs => rw [hn_eq]); ring
      omega
    obtain ⟨ha1, hb1, hM2_1⟩ := habM₂
    refine ⟨c, ?_⟩
    rw [ha1, hb1, hM2_1, hM1_eq] at hn_eq
    rw [hn_eq]
    ring
  · rintro ⟨k, rfl⟩
    have hcop65 : Nat.Coprime 6 (5 ^ k) := (by decide : Nat.Coprime 6 5).pow_right k
    rw [fibOrder_mul_of_coprime (by decide) (Nat.one_le_pow k 5 (by decide)) hcop65,
      fibOrder_six, fibOrder_five_pow]
    have hcop12_5 : Nat.Coprime 12 (5 ^ k) := (by decide : Nat.Coprime 12 5).pow_right k
    rw [hcop12_5.lcm_eq_mul]
    ring

/-- Sallé's upper bound: $z(n) \le 2 n$ for every $n \ge 1$. -/
theorem fibOrder_le_two_mul {n : ℕ} (hn : 1 ≤ n) : fibOrder n ≤ 2 * n :=
  (fibOrder_le_two_mul_and_eq_iff hn).1

/-- Equality characterization in Sallé's upper bound: for $n \ge 1$, $z(n) = 2 n$ if and only if
$n = 6 \cdot 5^k$ for some $k \ge 0$. -/
theorem fibOrder_eq_two_mul_iff {n : ℕ} (hn : 1 ≤ n) :
    fibOrder n = 2 * n ↔ ∃ k : ℕ, n = 6 * 5 ^ k :=
  (fibOrder_le_two_mul_and_eq_iff hn).2

/-! ### Helper API for 5-free decomposition (`fiveFreePart`) -/

/-- The $5$-free part of a natural number $n$: $n / 5^{\nu_5(n)}$. -/
def fiveFreePart (n : ℕ) : ℕ :=
  n / 5 ^ padicValNat 5 n

/-- Definitional unfolding of `fiveFreePart`. -/
lemma fiveFreePart_def (n : ℕ) : fiveFreePart n = n / 5 ^ padicValNat 5 n :=
  rfl

/-- Boundary evaluation `fiveFreePart 0 = 0`. -/
@[simp, grind =]
theorem fiveFreePart_zero : fiveFreePart 0 = 0 := by
  simp [fiveFreePart_def]

/-- Base evaluation `fiveFreePart 1 = 1`. -/
@[simp, grind =]
theorem fiveFreePart_one : fiveFreePart 1 = 1 := by
  simp [fiveFreePart_def, Nat.padicValNat_def]

/-- Positivity: `1 ≤ fiveFreePart n` for every $n \ge 1$. -/
theorem fiveFreePart_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ fiveFreePart n := by
  rw [fiveFreePart_def]
  have hdvd : 5 ^ padicValNat 5 n ∣ n := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd 5 n
  exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pow_pos (by decide))

/-- Reconstruction identity: `fiveFreePart n * 5 ^ padicValNat 5 n = n` for every $n \ge 1$. -/
theorem fiveFreePart_mul_five_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    fiveFreePart n * 5 ^ padicValNat 5 n = n := by
  rw [fiveFreePart_def]
  have hdvd : 5 ^ padicValNat 5 n ∣ n := by
    rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)]
  exact Nat.div_mul_cancel hdvd

/-- Coprimality: `Nat.Coprime (fiveFreePart n) 5` for every $n \ge 1$. -/
theorem coprime_fiveFreePart_five {n : ℕ} (hn : 1 ≤ n) : Nat.Coprime (fiveFreePart n) 5 := by
  refine Nat.Coprime.symm ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h5 ↦ ?_)
  have hmul : 5 ^ (padicValNat 5 n + 1) ∣ n := by
    have h1 : 5 * 5 ^ padicValNat 5 n ∣ fiveFreePart n * 5 ^ padicValNat 5 n :=
      Nat.mul_dvd_mul_right h5 _
    rwa [← pow_succ', fiveFreePart_mul_five_pow_eq hn] at h1
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)] at hmul
  omega

/-- Uniqueness of coprime-to-$5$ decompositions: if $\gcd(c_1, 5) = \gcd(c_2, 5) = 1$ and
$c_1 \cdot 5^{k_1} = c_2 \cdot 5^{k_2}$, then $c_1 = c_2$ and $k_1 = k_2$. -/
theorem eq_of_coprime_five_mul_five_pow_eq {c₁ c₂ k₁ k₂ : ℕ}
    (hc₁ : Nat.Coprime c₁ 5) (hc₂ : Nat.Coprime c₂ 5)
    (h : c₁ * 5 ^ k₁ = c₂ * 5 ^ k₂) : c₁ = c₂ ∧ k₁ = k₂ := by
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exfalso
      have hdvd : 5 ^ (k₁ + 1) ∣ c₁ * 5 ^ k₁ :=
        h ▸ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 hlt) c₂
      rw [pow_succ'] at hdvd
      have h5_c1 : 5 ∣ c₁ :=
        (Nat.mul_dvd_mul_iff_right (Nat.pow_pos (by decide : 0 < 5))).mp hdvd
      exact (by decide : Nat.Prime 5).not_dvd_one (hc₁.gcd_eq_one ▸ Nat.dvd_gcd h5_c1 dvd_rfl)
    · exact heq
    · exfalso
      have hdvd : 5 ^ (k₂ + 1) ∣ c₂ * 5 ^ k₂ :=
        h.symm ▸ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 hgt) c₁
      rw [pow_succ'] at hdvd
      have h5_c2 : 5 ∣ c₂ :=
        (Nat.mul_dvd_mul_iff_right (Nat.pow_pos (by decide : 0 < 5))).mp hdvd
      exact (by decide : Nat.Prime 5).not_dvd_one (hc₂.gcd_eq_one ▸ Nat.dvd_gcd h5_c2 dvd_rfl)
  subst hk
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h, rfl⟩

/-- Scaling invariance: multiplying $n \ge 1$ by $5^a$ preserves `fiveFreePart`. -/
theorem fiveFreePart_five_pow_mul {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    fiveFreePart (5 ^ a * n) = fiveFreePart n := by
  have h5an : 1 ≤ 5 ^ a * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
  have heq : fiveFreePart (5 ^ a * n) * 5 ^ padicValNat 5 (5 ^ a * n) =
      fiveFreePart n * 5 ^ (a + padicValNat 5 n) := by
    rw [fiveFreePart_mul_five_pow_eq h5an, pow_add]
    conv_lhs => rw [← fiveFreePart_mul_five_pow_eq hn]
    ring
  exact (eq_of_coprime_five_mul_five_pow_eq (coprime_fiveFreePart_five h5an)
    (coprime_fiveFreePart_five hn) heq).1

/-- Fixed-point characterization in terms of `fiveFreePart`: for $n \ge 1$, $n$ is a Fibonacci
fixed point if and only if `fiveFreePart n = 1` or `fiveFreePart n = 12`. -/
theorem isFibFixedPoint_iff_fiveFreePart {n : ℕ} (hn : 1 ≤ n) :
    IsFibFixedPoint n ↔ fiveFreePart n = 1 ∨ fiveFreePart n = 12 := by
  rw [isFibFixedPoint_iff_eq_five_pow_or_twelve_mul]
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · left
      rw [show (5 : ℕ) ^ k = 5 ^ k * 1 by ring, fiveFreePart_five_pow_mul (by decide) k,
        fiveFreePart_one]
    · right
      rw [mul_comm 12 (5 ^ k), fiveFreePart_five_pow_mul (by decide) k]
      have heq : fiveFreePart 12 * 5 ^ padicValNat 5 12 = 12 * 5 ^ 0 := by
        rw [fiveFreePart_mul_five_pow_eq (by decide), pow_zero, mul_one]
      exact (eq_of_coprime_five_mul_five_pow_eq (coprime_fiveFreePart_five (by decide))
        (by decide) heq).1
  · rintro (h1 | h12)
    · refine ⟨padicValNat 5 n, Or.inl ?_⟩
      calc
        n = fiveFreePart n * 5 ^ padicValNat 5 n := (fiveFreePart_mul_five_pow_eq hn).symm
        _ = 5 ^ padicValNat 5 n := by rw [h1, one_mul]
    · refine ⟨padicValNat 5 n, Or.inr ?_⟩
      calc
        n = fiveFreePart n * 5 ^ padicValNat 5 n := (fiveFreePart_mul_five_pow_eq hn).symm
        _ = 12 * 5 ^ padicValNat 5 n := by rw [h12]

end Papers.arxiv_2309_14501
