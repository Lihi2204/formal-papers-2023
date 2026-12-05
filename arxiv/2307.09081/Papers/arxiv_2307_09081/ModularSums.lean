module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, Aleksandar Ilić, Aleksandar
   Stamenković, "Maximal diameter of integral circulant graphs", arXiv:2307.09081,
   https://arxiv.org/abs/2307.09081v1, DOI: https://doi.org/10.1016/j.ic.2024.105208. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Modular Congruence Systems, Coprime Prime-Power Splitting, and Two/Three-Summand Decompositions

This module formalizes the modular arithmetic machinery underlying congruence-walk diameter bounds
and extremal constructions for integral circulant graphs in Section 3 of Milan Bašić, Aleksandar
Ilić, and Aleksandar Stamenković, *Maximal diameter of integral circulant graphs*
(`arXiv:2307.09081v1`, `arXiv:2307.09081`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.int_gcd_mul_eq_iff_gcd_div_eq_one`,
  `Papers.arxiv_2307_09081.int_gcd_eq_one_iff_forall_primeFactors_not_dvd`,
  `Papers.arxiv_2307_09081.int_gcd_mul_eq_iff_forall_primeFactors`: equivalence between the
  divisor-layer constraint `gcd(d * y, n) = d`, coprimality `gcd(y, n / d) = 1`, and prime-factor
  avoidance `¬ p ∣ y` whenever `padicValNat p d < padicValNat p n`.
* `Papers.arxiv_2307_09081.exists_int_modEq_primeFactors`,
  `Papers.arxiv_2307_09081.int_modEq_iff_forall_primeFactors`,
  `Papers.arxiv_2307_09081.exists_int_modEq_coprime`,
  `Papers.arxiv_2307_09081.int_gcd_mul_coprime_iff`: Chinese remainder lifting over the maximal
  prime-power factors of `n` and across coprime moduli `m` and `n'`.
* `Papers.arxiv_2307_09081.exists_two_not_dvd_add_eq_of_dvd`,
  `Papers.arxiv_2307_09081.exists_two_not_dvd_add_eq_of_odd_prime`,
  `Papers.arxiv_2307_09081.exists_three_not_dvd_two_add_eq_of_odd`,
  `Papers.arxiv_2307_09081.exists_fin_not_dvd_weighted_sum_modEq_of_odd_prime`,
  `Papers.arxiv_2307_09081.exists_fin_not_dvd_two_weighted_sum_modEq_of_parity`: two- and
  three-summand prime-avoiding decompositions and weighted `u`-summand solvers modulo `p ^ β`.
* `Papers.arxiv_2307_09081.exists_two_summands_of_odd_div`,
  `Papers.arxiv_2307_09081.exists_two_summands_of_two_mul_dvd`,
  `Papers.arxiv_2307_09081.exists_three_summands_of_not_two_mul_dvd`,
  `Papers.arxiv_2307_09081.exists_three_summands_of_even_div`,
  `Papers.arxiv_2307_09081.exists_two_or_three_summands_of_dvd`,
  `Papers.arxiv_2307_09081.not_exists_three_summands_six_one_two`: representations of multiples
  of `d` modulo `n` as sums of two or three elements of the divisor layer `gcd(d * y, n) = d`,
  including the sharp parity criterion when `n / d` is even and a concrete counterexample when
  `2 * d ∣ l`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Equation
  `\label{congruence gcd1}` (lines 530–533): `int_gcd_mul_eq_iff_gcd_div_eq_one`,
  `int_gcd_eq_one_iff_forall_primeFactors_not_dvd`, `int_gcd_mul_eq_iff_forall_primeFactors`.
* Section 3, Equations `\label{modulo pj^alphaj}` (lines 520–528, 725–755) and
  `\label{cond1:n'}`–`\label{cond2:n'}` (lines 886–895): `exists_int_modEq_primeFactors`,
  `int_modEq_iff_forall_primeFactors`, `exists_int_modEq_coprime`, `int_gcd_mul_coprime_iff`.
* Section 3, prime-power splitting and multi-summand congruence avoidance (lines 569–574, 631–660,
  938–975, 1128–1131): `exists_two_not_dvd_add_eq_of_dvd`,
  `exists_two_not_dvd_add_eq_of_odd_prime`, `exists_three_not_dvd_two_add_eq_of_odd`,
  `exists_fin_not_dvd_weighted_sum_modEq_of_odd_prime`,
  `exists_fin_not_dvd_two_weighted_sum_modEq_of_parity`.
* Section 3, Lemma `\label{lem:2 and 3 summands}` (lines 816–857):
  `exists_two_summands_of_odd_div`, `exists_two_summands_of_two_mul_dvd`,
  `exists_three_summands_of_not_two_mul_dvd`, `exists_three_summands_of_even_div`,
  `exists_two_or_three_summands_of_dvd`, `not_exists_three_summands_six_one_two`. Note that when
  `Even (n / d)` and `(2 * d : ℤ) ∣ l` (lines 850–851), the two-summand congruence
  `d * (y₁ + y₂) ≡ l [ZMOD n]` holds while the three-summand congruence
  `d * (y₁ + y₂ + 1) ≡ l [ZMOD n]` is obstructed by parity; `exists_three_summands_of_even_div`
  characterizes the three-summand congruence by `¬ (2 * (d : ℤ)) ∣ l`, and
  `not_exists_three_summands_six_one_two` witnesses the parity obstruction at `n = 6`, `d = 1`,
  `l = 2`.
-/

public section

namespace Papers.arxiv_2307_09081

/-! ### GCD and Prime-Valuation Characterizations -/

private theorem padicValNat_eq_factorization_of_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def n hp]

/-- For a divisor `d` of a positive integer `n`, the scaled integer `d * y` has greatest common
divisor `d` with `n` if and only if `y` is coprime to the quotient `n / d`. -/
theorem int_gcd_mul_eq_iff_gcd_div_eq_one {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (y : ℤ) :
    Int.gcd ((d : ℤ) * y) n = d ↔ Int.gcd y (n / d) = 1 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  have h1 : Int.gcd ((d : ℤ) * y) n = d * Nat.gcd y.natAbs (n / d) := by
    calc
      Int.gcd ((d : ℤ) * y) n = Nat.gcd ((d : ℤ) * y).natAbs (n : ℤ).natAbs := rfl
      _ = Nat.gcd (d * y.natAbs) (d * (n / d)) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hmul]
      _ = d * Nat.gcd y.natAbs (n / d) := Nat.gcd_mul_left d y.natAbs (n / d)
  have h2 : Int.gcd y (n / d) = Nat.gcd y.natAbs (n / d) := by
    rw [← Int.natCast_div]
    change Nat.gcd y.natAbs ((n / d : ℕ) : ℤ).natAbs = Nat.gcd y.natAbs (n / d)
    rw [Int.natAbs_natCast]
  rw [h1, h2]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hd_pos (h.trans (mul_one d).symm),
    fun h => by rw [h, mul_one]⟩

/-- An integer `y` is coprime to a positive integer `m` if and only if no prime factor of `m`
divides `y`. -/
theorem int_gcd_eq_one_iff_forall_primeFactors_not_dvd {m : ℕ} (hm : 0 < m) (y : ℤ) :
    Int.gcd y m = 1 ↔ ∀ p ∈ m.primeFactors, ¬ (p : ℤ) ∣ y := by
  have hgcd : Int.gcd y m = Nat.gcd y.natAbs m := by
    change Nat.gcd y.natAbs (m : ℤ).natAbs = Nat.gcd y.natAbs m
    rw [Int.natAbs_natCast]
  rw [hgcd]
  constructor
  · intro h p hp hdvd
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hy : p ∣ y.natAbs := Int.ofNat_dvd_left.mp hdvd
    have h1 : p ∣ 1 := h ▸ Nat.dvd_gcd hy hp_dvd
    exact hp_prime.not_dvd_one h1
  · intro h
    by_contra hne
    set g := Nat.gcd y.natAbs m
    have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right y.natAbs m
    have hp_prime : g.minFac.Prime := Nat.minFac_prime hne
    have hp_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
    have hp_mem : g.minFac ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd_g hg_dvd_m, hm.ne'⟩
    have hp_dvd_y : (g.minFac : ℤ) ∣ y :=
      Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd_g (Nat.gcd_dvd_left y.natAbs m))
    exact h g.minFac hp_mem hp_dvd_y

/-- For a divisor `d` of a positive integer `n`, the scaled integer `d * y` satisfies
`gcd(d * y, n) = d` if and only if no prime factor `p` of `n` with
`padicValNat p d < padicValNat p n` divides `y`. -/
theorem int_gcd_mul_eq_iff_forall_primeFactors {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (y : ℤ) :
    Int.gcd ((d : ℤ) * y) n = d ↔
      ∀ p ∈ n.primeFactors, padicValNat p d < padicValNat p n → ¬ (p : ℤ) ∣ y := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
  rw [int_gcd_mul_eq_iff_gcd_div_eq_one hn hd y, ← Int.natCast_div,
    int_gcd_eq_one_iff_forall_primeFactors_not_dvd hq_pos y]
  have hmem : ∀ p, p ∈ (n / d).primeFactors ↔
      p ∈ n.primeFactors ∧ padicValNat p d < padicValNat p n := by
    intro p
    constructor
    · intro hp
      obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hp_n : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd (Nat.div_dvd_of_dvd hd), hn.ne'⟩
      have hq_fac : 0 < (n / d).factorization p :=
        hp_prime.factorization_pos_of_dvd hq_pos.ne' hp_dvd
      rw [padicValNat_eq_factorization_of_prime hp_prime d,
        padicValNat_eq_factorization_of_prime hp_prime n]
      have hdiv_fac : (n / d).factorization p = n.factorization p - d.factorization p := by
        rw [Nat.factorization_div hd, Finsupp.tsub_apply]
      exact ⟨hp_n, by omega⟩
    · rintro ⟨hp_n, hlt⟩
      obtain ⟨hp_prime, _, _⟩ := Nat.mem_primeFactors.mp hp_n
      rw [padicValNat_eq_factorization_of_prime hp_prime d,
        padicValNat_eq_factorization_of_prime hp_prime n] at hlt
      have hdiv_fac : 0 < (n / d).factorization p := by
        rw [Nat.factorization_div hd, Finsupp.tsub_apply]
        omega
      have hp_dvd : p ∣ n / d := Nat.dvd_of_factorization_pos hdiv_fac.ne'
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hq_pos.ne'⟩
  constructor
  · intro h p hp hlt
    exact h p ((hmem p).mpr ⟨hp, hlt⟩)
  · intro h p hp
    obtain ⟨hp_n, hlt⟩ := (hmem p).mp hp
    exact h p hp_n hlt

/-! ### Chinese Remainder Lifting -/

private theorem ordProj_eq_pow_padicValNat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ordProj[p] n = p ^ padicValNat p n := by
  rw [← padicValNat_eq_factorization_of_prime hp n]

/-- Given a positive integer `n` and target residues `c p` indexed by primes `p`, there exists an
integer `x` simultaneously congruent to `c p` modulo `p ^ padicValNat p n` for every prime factor
`p` of `n`. -/
theorem exists_int_modEq_primeFactors {n : ℕ} (hn : 0 < n) (c : ℕ → ℤ) :
    ∃ x : ℤ, ∀ p ∈ n.primeFactors, x ≡ c p [ZMOD (p ^ padicValNat p n : ℤ)] := by
  let s : ℕ → ℕ := fun p => p ^ padicValNat p n
  let a : ℕ → ℕ := fun p => (c p % (s p : ℤ)).toNat
  have hs_pos : ∀ p ∈ n.primeFactors, 0 < s p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    change 0 < p ^ padicValNat p n
    rw [← ordProj_eq_pow_padicValNat hp_prime n]
    exact Nat.pos_of_dvd_of_pos (Nat.ordProj_dvd n p) hn
  have hs_ne : ∀ p ∈ n.primeFactors, s p ≠ 0 := fun p hp => (hs_pos p hp).ne'
  have hpp : Set.Pairwise (n.primeFactors : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro p hp q hq hpq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
  let k := Nat.chineseRemainderOfFinset a s n.primeFactors hs_ne hpp
  refine ⟨(k.val : ℤ), fun p hp => ?_⟩
  have hk_mod : (k.val : ℤ) ≡ (a p : ℤ) [ZMOD (s p : ℤ)] :=
    Int.natCast_modEq_iff.mpr (k.property p hp)
  have hsp_pos : (0 : ℤ) < (s p : ℤ) := by
    exact_mod_cast hs_pos p hp
  have ha_eq : (a p : ℤ) = c p % (s p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (c p) hsp_pos.ne')
  have ha_mod : (a p : ℤ) ≡ c p [ZMOD (s p : ℤ)] := by
    rw [ha_eq]
    exact Int.mod_modEq (c p) (s p)
  have hres : (k.val : ℤ) ≡ c p [ZMOD (s p : ℤ)] := hk_mod.trans ha_mod
  simpa only [s, Nat.cast_pow] using hres

/-- Two integers `a` and `b` are congruent modulo a positive integer `n` if and only if they are
congruent modulo `p ^ padicValNat p n` for every prime factor `p` of `n`. -/
theorem int_modEq_iff_forall_primeFactors {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    a ≡ b [ZMOD (n : ℤ)] ↔
      ∀ p ∈ n.primeFactors, a ≡ b [ZMOD (p ^ padicValNat p n : ℤ)] := by
  constructor
  · intro hab p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd_nat : p ^ padicValNat p n ∣ n := by
      rw [← ordProj_eq_pow_padicValNat hp_prime n]
      exact Nat.ordProj_dvd n p
    have hdvd_int : (p ^ padicValNat p n : ℤ) ∣ (n : ℤ) := by
      exact_mod_cast hdvd_nat
    exact hab.of_dvd hdvd_int
  · intro hall
    rw [Int.modEq_iff_dvd]
    by_cases hba : b - a = 0
    · rw [hba]
      exact dvd_zero (n : ℤ)
    · have hz_ne : (b - a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hba
      suffices hnat : n ∣ (b - a).natAbs by
        exact Int.ofNat_dvd_left.mpr hnat
      rw [← Nat.ordProj_dvd_ordProj_iff_dvd hn.ne' hz_ne]
      intro p
      by_cases hp : p ∈ n.primeFactors
      · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd_int : (p ^ padicValNat p n : ℤ) ∣ b - a :=
          Int.modEq_iff_dvd.mp (hall p hp)
        have hdvd_nat : p ^ padicValNat p n ∣ (b - a).natAbs := by
          rw [← Int.ofNat_dvd_left, Nat.cast_pow]
          exact hdvd_int
        rw [ordProj_eq_pow_padicValNat hp_prime n]
        exact (hp_prime.pow_dvd_iff_dvd_ordProj hz_ne).mp hdvd_nat
      · by_cases hp_prime : p.Prime
        · have hndvd : ¬ p ∣ n := fun hdvd =>
            hp (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hn.ne'⟩)
          have hfac : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
          change p ^ n.factorization p ∣ ordProj[p] (b - a).natAbs
          rw [hfac, pow_zero]
          exact one_dvd _
        · rw [Nat.ordProj_of_not_prime n p hp_prime]
          exact one_dvd _

/-- For coprime natural numbers `m` and `n'` and arbitrary integer residues `a` and `b`, there
exists an integer `x` with `x ≡ a [ZMOD m]` and `x ≡ b [ZMOD n']`. -/
theorem exists_int_modEq_coprime {m n' : ℕ} (hcop : Nat.Coprime m n') (a b : ℤ) :
    ∃ x : ℤ, x ≡ a [ZMOD (m : ℤ)] ∧ x ≡ b [ZMOD (n' : ℤ)] := by
  have hbez : (m : ℤ) * Nat.gcdA m n' + (n' : ℤ) * Nat.gcdB m n' = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n'
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  refine ⟨a * ((n' : ℤ) * Nat.gcdB m n') + b * ((m : ℤ) * Nat.gcdA m n'), ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨(a - b) * Nat.gcdA m n', ?_⟩
    calc
      a - (a * ((n' : ℤ) * Nat.gcdB m n') + b * ((m : ℤ) * Nat.gcdA m n'))
          = a * (1 - ((m : ℤ) * Nat.gcdA m n' + (n' : ℤ) * Nat.gcdB m n')) +
              (m : ℤ) * ((a - b) * Nat.gcdA m n') := by ring
      _ = (m : ℤ) * ((a - b) * Nat.gcdA m n') := by rw [hbez, sub_self, mul_zero, zero_add]
  · rw [Int.modEq_iff_dvd]
    refine ⟨(b - a) * Nat.gcdB m n', ?_⟩
    calc
      b - (a * ((n' : ℤ) * Nat.gcdB m n') + b * ((m : ℤ) * Nat.gcdA m n'))
          = b * (1 - ((m : ℤ) * Nat.gcdA m n' + (n' : ℤ) * Nat.gcdB m n')) +
              (n' : ℤ) * ((b - a) * Nat.gcdB m n') := by ring
      _ = (n' : ℤ) * ((b - a) * Nat.gcdB m n') := by rw [hbez, sub_self, mul_zero, zero_add]

/-- For coprime positive integers `m` and `n'` and a divisor `d` of `m`, the scaled integer
`d * y` has greatest common divisor `d` with `m * n'` if and only if `gcd(d * y, m) = d` and
`gcd(y, n') = 1`. -/
theorem int_gcd_mul_coprime_iff {m n' d : ℕ} (hm : 0 < m) (hn' : 0 < n')
    (hcop : Nat.Coprime m n') (hd : d ∣ m) (y : ℤ) :
    Int.gcd ((d : ℤ) * y) (m * n') = d ↔ Int.gcd ((d : ℤ) * y) m = d ∧ Int.gcd y n' = 1 := by
  have hmn' : 0 < m * n' := Nat.mul_pos hm hn'
  have hd_mn' : d ∣ m * n' := dvd_mul_of_dvd_left hd n'
  have hdiv : m * n' / d = (m / d) * n' := by
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [Nat.mul_div_cancel' hd_mn', ← mul_assoc, Nat.mul_div_cancel' hd]
  have hcop_q : (m / d).Coprime n' := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd)
  rw [← Nat.cast_mul, int_gcd_mul_eq_iff_gcd_div_eq_one hmn' hd_mn' y, ← Int.natCast_div, hdiv,
    int_gcd_mul_eq_iff_gcd_div_eq_one hm hd y, ← Int.natCast_div]
  change Nat.gcd y.natAbs (((m / d) * n' : ℕ) : ℤ).natAbs = 1 ↔
    Nat.gcd y.natAbs ((m / d : ℕ) : ℤ).natAbs = 1 ∧ Nat.gcd y.natAbs (n' : ℤ).natAbs = 1
  rw [Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, hcop_q.gcd_mul y.natAbs]
  exact mul_eq_one

/-! ### Prime-Power Coprime Splitting and Multi-Summand Avoidance -/

private theorem int_prime_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  exact hp.not_dvd_one (Int.ofNat_dvd.mp h)

/-- Any integer multiple `c` of a prime `p` decomposes as a sum `y₁ + y₂ = c` of two integers
neither of which is divisible by `p`. -/
theorem exists_two_not_dvd_add_eq_of_dvd {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : (p : ℤ) ∣ c) :
    ∃ y₁ y₂ : ℤ, ¬ (p : ℤ) ∣ y₁ ∧ ¬ (p : ℤ) ∣ y₂ ∧ y₁ + y₂ = c := by
  refine ⟨1, c - 1, int_prime_not_dvd_one hp, ?_, by ring⟩
  intro h
  have h1 : (p : ℤ) ∣ c - (c - 1) := dvd_sub hc h
  rw [sub_sub_cancel] at h1
  exact int_prime_not_dvd_one hp h1

/-- For an odd prime `p > 2`, every integer `c` decomposes as a sum `y₁ + y₂ = c` of two integers
neither of which is divisible by `p`. -/
theorem exists_two_not_dvd_add_eq_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (c : ℤ) :
    ∃ y₁ y₂ : ℤ, ¬ (p : ℤ) ∣ y₁ ∧ ¬ (p : ℤ) ∣ y₂ ∧ y₁ + y₂ = c := by
  by_cases h1 : (p : ℤ) ∣ c - 1
  · have hp_not_two : ¬ (p : ℤ) ∣ 2 := by
      intro h2
      have hnat : p ∣ 2 := Int.ofNat_dvd.mp h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
      omega
    refine ⟨2, c - 2, hp_not_two, ?_, by ring⟩
    intro h2
    have hdiff : (p : ℤ) ∣ (c - 1) - (c - 2) := dvd_sub h1 h2
    have hone : (c - 1) - (c - 2) = 1 := by ring
    rw [hone] at hdiff
    exact int_prime_not_dvd_one hp hdiff
  · exact ⟨1, c - 1, int_prime_not_dvd_one hp, h1, by ring⟩

/-- Every odd integer `c` decomposes as a sum `y₁ + y₂ + y₃ = c` of three odd integers. -/
theorem exists_three_not_dvd_two_add_eq_of_odd {c : ℤ} (hc : ¬ (2 : ℤ) ∣ c) :
    ∃ y₁ y₂ y₃ : ℤ, ¬ (2 : ℤ) ∣ y₁ ∧ ¬ (2 : ℤ) ∣ y₂ ∧ ¬ (2 : ℤ) ∣ y₃ ∧ y₁ + y₂ + y₃ = c := by
  have h1 : ¬ (2 : ℤ) ∣ 1 := by decide
  refine ⟨1, 1, c - 2, h1, h1, ?_, by ring⟩
  intro h2
  have hc' : (2 : ℤ) ∣ (c - 2) + 2 := dvd_add h2 (dvd_refl 2)
  rw [sub_add_cancel] at hc'
  exact hc hc'

private theorem exists_inv_prime_pow {p β : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∃ b : ℤ, a * b ≡ 1 [ZMOD (p ^ β : ℤ)] := by
  have hndvd : ¬ p ∣ a.natAbs := fun h => ha (Int.ofNat_dvd_left.mpr h)
  have hcop : Nat.Coprime a.natAbs (p ^ β) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right β
  have hgcd : Int.gcd a (p ^ β) = 1 := by
    change Nat.gcd a.natAbs (p ^ β : ℤ).natAbs = 1
    have hcast : (p ^ β : ℤ).natAbs = p ^ β := by
      rw [← Nat.cast_pow, Int.natAbs_natCast]
    rw [hcast]
    exact hcop.gcd_eq_one
  refine ⟨Int.gcdA a (p ^ β), ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨Int.gcdB a (p ^ β), ?_⟩
  have hab := Int.gcd_eq_gcd_ab a (p ^ β)
  rw [hgcd, Nat.cast_one] at hab
  calc
    1 - a * Int.gcdA a (p ^ β)
        = (1 - (a * Int.gcdA a (p ^ β) + (p ^ β : ℤ) * Int.gcdB a (p ^ β))) +
            (p ^ β : ℤ) * Int.gcdB a (p ^ β) := by ring
    _ = (p ^ β : ℤ) * Int.gcdB a (p ^ β) := by rw [← hab, sub_self, zero_add]

private theorem exists_fin_weighted_sum_of_split {p u β : ℕ} (hp : p.Prime) (hu : 2 ≤ u)
    (a : Fin u → ℤ) (ha : ∀ i, ¬ (p : ℤ) ∣ a i) (c z₀ z₁ : ℤ)
    (hz₀ : ¬ (p : ℤ) ∣ z₀) (hz₁ : ¬ (p : ℤ) ∣ z₁)
    (hsum : z₀ + z₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin u => 2 ≤ i.val), a i = c) :
    ∃ y : Fin u → ℤ, (∀ i, ¬ (p : ℤ) ∣ y i) ∧ (∑ i, a i * y i) ≡ c [ZMOD (p ^ β : ℤ)] := by
  rcases eq_or_ne β 0 with rfl | hβ
  · refine ⟨fun _ => 1, fun _ => int_prime_not_dvd_one hp, ?_⟩
    rw [pow_zero]
    exact Int.modEq_one
  · let i₀ : Fin u := ⟨0, by omega⟩
    let i₁ : Fin u := ⟨1, by omega⟩
    obtain ⟨b₀, hb₀⟩ := exists_inv_prime_pow (β := β) hp (ha i₀)
    obtain ⟨b₁, hb₁⟩ := exists_inv_prime_pow (β := β) hp (ha i₁)
    let y : Fin u → ℤ := fun i =>
      if i.val = 0 then b₀ * z₀ else if i.val = 1 then b₁ * z₁ else 1
    have hp_dvd_pow : (p : ℤ) ∣ (p ^ β : ℤ) := dvd_pow_self (p : ℤ) hβ
    have hy₀_mod : a i₀ * y i₀ ≡ z₀ [ZMOD (p ^ β : ℤ)] := by
      have hy₀_eq : y i₀ = b₀ * z₀ := by simp [y, i₀]
      rw [hy₀_eq, ← mul_assoc]
      simpa only [one_mul] using hb₀.mul_right z₀
    have hy₁_mod : a i₁ * y i₁ ≡ z₁ [ZMOD (p ^ β : ℤ)] := by
      have hy₁_eq : y i₁ = b₁ * z₁ := by simp [y, i₁]
      rw [hy₁_eq, ← mul_assoc]
      simpa only [one_mul] using hb₁.mul_right z₁
    refine ⟨y, ?_, ?_⟩
    · intro i
      by_cases h0 : i.val = 0
      · have hi : i = i₀ := Fin.ext h0
        rw [hi]
        intro hdvd
        have hmod_p : a i₀ * y i₀ ≡ z₀ [ZMOD (p : ℤ)] := hy₀_mod.of_dvd hp_dvd_pow
        have hdvd_z₀ : (p : ℤ) ∣ z₀ := by
          have hsub : (p : ℤ) ∣ z₀ - a i₀ * y i₀ := Int.modEq_iff_dvd.mp hmod_p
          have hmul : (p : ℤ) ∣ a i₀ * y i₀ := dvd_mul_of_dvd_right hdvd (a i₀)
          simpa using dvd_add hsub hmul
        exact hz₀ hdvd_z₀
      · by_cases h1 : i.val = 1
        · have hi : i = i₁ := Fin.ext h1
          rw [hi]
          intro hdvd
          have hmod_p : a i₁ * y i₁ ≡ z₁ [ZMOD (p : ℤ)] := hy₁_mod.of_dvd hp_dvd_pow
          have hdvd_z₁ : (p : ℤ) ∣ z₁ := by
            have hsub : (p : ℤ) ∣ z₁ - a i₁ * y i₁ := Int.modEq_iff_dvd.mp hmod_p
            have hmul : (p : ℤ) ∣ a i₁ * y i₁ := dvd_mul_of_dvd_right hdvd (a i₁)
            simpa using dvd_add hsub hmul
          exact hz₁ hdvd_z₁
        · have hy_eq : y i = 1 := by simp [y, h0, h1]
          rw [hy_eq]
          exact int_prime_not_dvd_one hp
    · let T : Finset (Fin u) := Finset.univ.filter (fun i : Fin u => 2 ≤ i.val)
      have huniv : (Finset.univ : Finset (Fin u)) = insert i₀ (insert i₁ T) := by
        ext ⟨i, hi⟩
        simp [T, i₀, i₁, Fin.ext_iff]
        omega
      have hi₀_not : i₀ ∉ insert i₁ T := by
        simp [Finset.mem_insert, T, Fin.ext_iff, i₀, i₁]
      have hi₁_not : i₁ ∉ T := by
        simp [T, i₁]
      have htail : ∑ i ∈ T, a i * y i = ∑ i ∈ T, a i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
        have h0 : i.val ≠ 0 := by omega
        have h1 : i.val ≠ 1 := by omega
        have hy_eq : y i = 1 := by simp [y, h0, h1]
        rw [hy_eq, mul_one]
      have hsplit_sum : (∑ i : Fin u, a i * y i) =
          a i₀ * y i₀ + a i₁ * y i₁ + ∑ i ∈ T, a i := by
        rw [huniv, Finset.sum_insert hi₀_not, Finset.sum_insert hi₁_not, htail, add_assoc]
      rw [hsplit_sum, ← hsum]
      exact (hy₀_mod.add hy₁_mod).add_right _

/-- For an odd prime `p > 2`, `u ≥ 2` coefficients `a i` not divisible by `p`, and any integer
`c`, there exist integers `y i` not divisible by `p` such that
`∑ i, a i * y i ≡ c [ZMOD p ^ β]`. -/
theorem exists_fin_not_dvd_weighted_sum_modEq_of_odd_prime {p u β : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hu : 2 ≤ u) (a : Fin u → ℤ) (ha : ∀ i, ¬ (p : ℤ) ∣ a i) (c : ℤ) :
    ∃ y : Fin u → ℤ, (∀ i, ¬ (p : ℤ) ∣ y i) ∧ (∑ i, a i * y i) ≡ c [ZMOD (p ^ β : ℤ)] := by
  let S := ∑ i ∈ Finset.univ.filter (fun i : Fin u => 2 ≤ i.val), a i
  obtain ⟨z₀, z₁, hz₀, hz₁, hzsum⟩ := exists_two_not_dvd_add_eq_of_odd_prime hp hp2 (c - S)
  refine exists_fin_weighted_sum_of_split hp hu a ha c z₀ z₁ hz₀ hz₁ ?_
  rw [hzsum, sub_add_cancel]

/-- For `u ≥ 2` odd coefficients `a i` and an integer `c` with `c ≡ u [ZMOD 2]`, there exist odd
integers `y i` such that `∑ i, a i * y i ≡ c [ZMOD 2 ^ β]`. -/
theorem exists_fin_not_dvd_two_weighted_sum_modEq_of_parity {u β : ℕ} (hu : 2 ≤ u)
    (a : Fin u → ℤ) (ha : ∀ i, ¬ (2 : ℤ) ∣ a i) (c : ℤ) (hpar : c ≡ (u : ℤ) [ZMOD 2]) :
    ∃ y : Fin u → ℤ,
      (∀ i, ¬ (2 : ℤ) ∣ y i) ∧ (∑ i, a i * y i) ≡ c [ZMOD ((2 : ℕ) ^ β : ℤ)] := by
  let i₀ : Fin u := ⟨0, by omega⟩
  let i₁ : Fin u := ⟨1, by omega⟩
  let T : Finset (Fin u) := Finset.univ.filter (fun i : Fin u => 2 ≤ i.val)
  have huniv : (Finset.univ : Finset (Fin u)) = insert i₀ (insert i₁ T) := by
    ext ⟨i, hi⟩
    simp [T, i₀, i₁, Fin.ext_iff]
    omega
  have hi₀_not : i₀ ∉ insert i₁ T := by
    simp [Finset.mem_insert, T, Fin.ext_iff, i₀, i₁]
  have hi₁_not : i₁ ∉ T := by
    simp [T, i₁]
  have hcard : T.card + 2 = u := by
    have h1 : (Finset.univ : Finset (Fin u)).card = u := by simp
    rw [huniv, Finset.card_insert_of_notMem hi₀_not, Finset.card_insert_of_notMem hi₁_not] at h1
    omega
  have ha_odd : ∀ i : Fin u, a i ≡ 1 [ZMOD 2] := by
    intro i
    have hnz : a i % 2 ≠ 0 := fun hz => ha i (Int.dvd_of_emod_eq_zero hz)
    rw [Int.modEq_iff_dvd]
    exact ⟨-(a i / 2), by omega⟩
  have hS_mod : (∑ i ∈ T, a i) ≡ (u : ℤ) [ZMOD 2] := by
    have hsum1 : (∑ i ∈ T, a i) ≡ (∑ _i ∈ T, (1 : ℤ)) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ => Int.modEq_iff_dvd.mp (ha_odd i)
    have hsum2 : (∑ _i ∈ T, (1 : ℤ)) = (T.card : ℤ) := by simp
    rw [hsum2] at hsum1
    have hcard_mod : (T.card : ℤ) ≡ (u : ℤ) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by omega⟩
    exact hsum1.trans hcard_mod
  have hc_even : (2 : ℤ) ∣ c - ∑ i ∈ T, a i := by
    have hdiff : c - ∑ i ∈ T, a i ≡ (u : ℤ) - (u : ℤ) [ZMOD 2] := hpar.sub hS_mod
    rw [sub_self] at hdiff
    simpa using hdiff.symm.dvd
  obtain ⟨z₀, z₁, hz₀, hz₁, hzsum⟩ := exists_two_not_dvd_add_eq_of_dvd Nat.prime_two hc_even
  obtain ⟨y, hy_odd, hy_mod⟩ :=
    exists_fin_weighted_sum_of_split (β := β) Nat.prime_two hu a ha c z₀ z₁ hz₀ hz₁
      (by rw [hzsum, sub_add_cancel])
  refine ⟨y, hy_odd, ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hy_mod

/-! ### Two- and Three-Summand Divisor-Layer Representations -/

private theorem exists_two_coprime_summands_of_even_at_two {m : ℕ} (hm : 0 < m) (k : ℤ)
    (hk : 2 ∈ m.primeFactors → (2 : ℤ) ∣ k) :
    ∃ y₁ y₂ : ℤ,
      y₁ + y₂ ≡ k [ZMOD (m : ℤ)] ∧ Int.gcd y₁ m = 1 ∧ Int.gcd y₂ m = 1 := by
  classical
  have hlocal : ∀ p : ℕ, ∃ z : ℤ × ℤ,
      p ∈ m.primeFactors → ¬ (p : ℤ) ∣ z.1 ∧ ¬ (p : ℤ) ∣ z.2 ∧ z.1 + z.2 = k := by
    intro p
    by_cases hp_mem : p ∈ m.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      rcases eq_or_lt_of_le hp.two_le with rfl | hp2
      · obtain ⟨z₁, z₂, hz₁, hz₂, hsum⟩ := exists_two_not_dvd_add_eq_of_dvd hp (hk hp_mem)
        exact ⟨(z₁, z₂), fun _ => ⟨hz₁, hz₂, hsum⟩⟩
      · obtain ⟨z₁, z₂, hz₁, hz₂, hsum⟩ := exists_two_not_dvd_add_eq_of_odd_prime hp hp2 k
        exact ⟨(z₁, z₂), fun _ => ⟨hz₁, hz₂, hsum⟩⟩
    · exact ⟨(0, 0), fun h => False.elim (hp_mem h)⟩
  choose z hz using hlocal
  obtain ⟨y₁, hy₁⟩ := exists_int_modEq_primeFactors hm (fun p => (z p).1)
  obtain ⟨y₂, hy₂⟩ := exists_int_modEq_primeFactors hm (fun p => (z p).2)
  have hp_dvd_pow : ∀ p ∈ m.primeFactors, (p : ℤ) ∣ (p ^ padicValNat p m : ℤ) := by
    intro p hp_mem
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_mem
    have hpos : 0 < padicValNat p m := by
      rw [padicValNat_eq_factorization_of_prime hp_prime m]
      exact hp_prime.factorization_pos_of_dvd hm.ne' hp_dvd
    exact dvd_pow_self (p : ℤ) hpos.ne'
  refine ⟨y₁, y₂, ?_, ?_, ?_⟩
  · rw [int_modEq_iff_forall_primeFactors hm]
    intro p hp_mem
    obtain ⟨_, _, hsum⟩ := hz p hp_mem
    simpa only [hsum] using (hy₁ p hp_mem).add (hy₂ p hp_mem)
  · rw [int_gcd_eq_one_iff_forall_primeFactors_not_dvd hm]
    intro p hp_mem hdvd
    obtain ⟨hz₁, _, _⟩ := hz p hp_mem
    have hmod : y₁ ≡ (z p).1 [ZMOD (p : ℤ)] := (hy₁ p hp_mem).of_dvd (hp_dvd_pow p hp_mem)
    have hsub : (p : ℤ) ∣ (z p).1 - y₁ := Int.modEq_iff_dvd.mp hmod
    exact hz₁ (by simpa using dvd_add hsub hdvd)
  · rw [int_gcd_eq_one_iff_forall_primeFactors_not_dvd hm]
    intro p hp_mem hdvd
    obtain ⟨_, hz₂, _⟩ := hz p hp_mem
    have hmod : y₂ ≡ (z p).2 [ZMOD (p : ℤ)] := (hy₂ p hp_mem).of_dvd (hp_dvd_pow p hp_mem)
    have hsub : (p : ℤ) ∣ (z p).2 - y₂ := Int.modEq_iff_dvd.mp hmod
    exact hz₂ (by simpa using dvd_add hsub hdvd)

private theorem mul_modEq_of_div_modEq {n d : ℕ} (hd : d ∣ n) {a b : ℤ}
    (h : a ≡ b [ZMOD ((n / d : ℕ) : ℤ)]) :
    (d : ℤ) * a ≡ (d : ℤ) * b [ZMOD (n : ℤ)] := by
  have hn_eq : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [hn_eq, ← mul_sub]
  exact mul_dvd_mul_left (d : ℤ) h

/-- If `d` divides `n`, `d` divides `l`, and the quotient `n / d` is odd, then `l` is congruent
modulo `n` to `d * (y₁ + y₂)` for integers `y₁` and `y₂` satisfying `gcd(d * y₁, n) = d` and
`gcd(d * y₂, n) = d`. -/
theorem exists_two_summands_of_odd_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (l : ℤ)
    (hl : (d : ℤ) ∣ l) (hodd : Odd (n / d)) :
    ∃ y₁ y₂ : ℤ,
      (d : ℤ) * (y₁ + y₂) ≡ l [ZMOD (n : ℤ)] ∧
        Int.gcd ((d : ℤ) * y₁) n = d ∧ Int.gcd ((d : ℤ) * y₂) n = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
  obtain ⟨k, rfl⟩ := hl
  have h2_not_mem : 2 ∉ (n / d).primeFactors := by
    intro hmem
    have h2_dvd : 2 ∣ n / d := Nat.dvd_of_mem_primeFactors hmem
    obtain ⟨r, hr⟩ := hodd
    omega
  obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ :=
    exists_two_coprime_summands_of_even_at_two hm_pos k (fun hmem => False.elim (h2_not_mem hmem))
  rw [Int.natCast_div] at hg₁ hg₂
  exact ⟨y₁, y₂, mul_modEq_of_div_modEq hd hmod,
    (int_gcd_mul_eq_iff_gcd_div_eq_one hn hd y₁).mpr hg₁,
    (int_gcd_mul_eq_iff_gcd_div_eq_one hn hd y₂).mpr hg₂⟩

/-- If `d` divides `n` and `2 * d` divides `l`, then `l` is congruent modulo `n` to
`d * (y₁ + y₂)` for integers `y₁` and `y₂` satisfying `gcd(d * y₁, n) = d` and
`gcd(d * y₂, n) = d`. -/
theorem exists_two_summands_of_two_mul_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (l : ℤ)
    (hl : (2 * (d : ℤ)) ∣ l) :
    ∃ y₁ y₂ : ℤ,
      (d : ℤ) * (y₁ + y₂) ≡ l [ZMOD (n : ℤ)] ∧
        Int.gcd ((d : ℤ) * y₁) n = d ∧ Int.gcd ((d : ℤ) * y₂) n = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
  obtain ⟨q, rfl⟩ := hl
  obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ :=
    exists_two_coprime_summands_of_even_at_two hm_pos (2 * q) (fun _ => ⟨q, rfl⟩)
  rw [Int.natCast_div] at hg₁ hg₂
  have hl_eq : 2 * (d : ℤ) * q = (d : ℤ) * (2 * q) := by ring
  rw [hl_eq]
  exact ⟨y₁, y₂, mul_modEq_of_div_modEq hd hmod,
    (int_gcd_mul_eq_iff_gcd_div_eq_one hn hd y₁).mpr hg₁,
    (int_gcd_mul_eq_iff_gcd_div_eq_one hn hd y₂).mpr hg₂⟩

/-- If `d` divides `n`, `d` divides `l`, and `2 * d` does not divide `l`, then `l` is congruent
modulo `n` to `d * (y₁ + y₂ + 1)` for integers `y₁` and `y₂` satisfying `gcd(d * y₁, n) = d` and
`gcd(d * y₂, n) = d`. -/
theorem exists_three_summands_of_not_two_mul_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (l : ℤ)
    (hl : (d : ℤ) ∣ l) (hl2 : ¬ (2 * (d : ℤ)) ∣ l) :
    ∃ y₁ y₂ : ℤ,
      (d : ℤ) * (y₁ + y₂ + 1) ≡ l [ZMOD (n : ℤ)] ∧
        Int.gcd ((d : ℤ) * y₁) n = d ∧ Int.gcd ((d : ℤ) * y₂) n = d := by
  obtain ⟨k, rfl⟩ := hl
  have hk_odd : ¬ (2 : ℤ) ∣ k := by
    rintro ⟨q, rfl⟩
    exact hl2 ⟨q, by ring⟩
  have hk_sub_even : (2 * (d : ℤ)) ∣ (d : ℤ) * k - (d : ℤ) := by
    have hnz : k % 2 ≠ 0 := fun hz => hk_odd (Int.dvd_of_emod_eq_zero hz)
    have hdiv : 2 * ((k - 1) / 2) = k - 1 := by omega
    refine ⟨(k - 1) / 2, ?_⟩
    calc
      (d : ℤ) * k - (d : ℤ) = (d : ℤ) * (k - 1) := by ring
      _ = (d : ℤ) * (2 * ((k - 1) / 2)) := by rw [hdiv]
      _ = 2 * (d : ℤ) * ((k - 1) / 2) := by ring
  obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ :=
    exists_two_summands_of_two_mul_dvd hn hd ((d : ℤ) * k - (d : ℤ)) hk_sub_even
  refine ⟨y₁, y₂, ?_, hg₁, hg₂⟩
  have hadd := hmod.add_right (d : ℤ)
  simpa only [mul_add, mul_one, sub_add_cancel] using hadd

/-- When `d` divides `n`, `d` divides `l`, and `n / d` is even, the three-summand congruence
`d * (y₁ + y₂ + 1) ≡ l [ZMOD n]` with `gcd(d * y₁, n) = d` and `gcd(d * y₂, n) = d` admits a
solution if and only if `2 * d` does not divide `l`. -/
theorem exists_three_summands_of_even_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (l : ℤ)
    (hl : (d : ℤ) ∣ l) (heven : Even (n / d)) :
    (∃ y₁ y₂ : ℤ,
      (d : ℤ) * (y₁ + y₂ + 1) ≡ l [ZMOD (n : ℤ)] ∧
        Int.gcd ((d : ℤ) * y₁) n = d ∧ Int.gcd ((d : ℤ) * y₂) n = d) ↔
      ¬ (2 * (d : ℤ)) ∣ l := by
  constructor
  · rintro ⟨y₁, y₂, hmod, hg₁, hg₂⟩ ⟨q, rfl⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
    obtain ⟨r, hr⟩ := heven
    have h2_mem : 2 ∈ (n / d).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨r, by omega⟩, hm_pos.ne'⟩
    have hy₁_cop : Int.gcd y₁ ((n / d : ℕ) : ℤ) = 1 := by
      rw [Int.natCast_div]
      exact (int_gcd_mul_eq_iff_gcd_div_eq_one hn hd y₁).mp hg₁
    have hy₂_cop : Int.gcd y₂ ((n / d : ℕ) : ℤ) = 1 := by
      rw [Int.natCast_div]
      exact (int_gcd_mul_eq_iff_gcd_div_eq_one hn hd y₂).mp hg₂
    have hy₁_odd : ¬ (2 : ℤ) ∣ y₁ :=
      (int_gcd_eq_one_iff_forall_primeFactors_not_dvd hm_pos y₁).mp hy₁_cop 2 h2_mem
    have hy₂_odd : ¬ (2 : ℤ) ∣ y₂ :=
      (int_gcd_eq_one_iff_forall_primeFactors_not_dvd hm_pos y₂).mp hy₂_cop 2 h2_mem
    obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp hmod
    have hn_eq : (n : ℤ) = (d : ℤ) * (2 * (r : ℤ)) := by
      have h1 : n = d * (2 * r) := by
        calc
          n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
          _ = d * (2 * r) := by rw [hr, two_mul]
      exact_mod_cast h1
    rw [hn_eq] at hs
    have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hpar : 2 * q - (y₁ + y₂ + 1) = 2 * ((r : ℤ) * s) := by
      apply mul_left_cancel₀ hd_ne
      calc
        (d : ℤ) * (2 * q - (y₁ + y₂ + 1)) = 2 * (d : ℤ) * q - (d : ℤ) * (y₁ + y₂ + 1) := by ring
        _ = (d : ℤ) * (2 * (r : ℤ)) * s := hs
        _ = (d : ℤ) * (2 * ((r : ℤ) * s)) := by ring
    have hy1_nz : y₁ % 2 ≠ 0 := fun hz => hy₁_odd (Int.dvd_of_emod_eq_zero hz)
    have hy2_nz : y₂ % 2 ≠ 0 := fun hz => hy₂_odd (Int.dvd_of_emod_eq_zero hz)
    omega
  · exact exists_three_summands_of_not_two_mul_dvd hn hd l hl

/-- For any divisor `d` of a positive integer `n` and any multiple `l` of `d`, there exist
integers `y₁` and `y₂` with `gcd(d * y₁, n) = d` and `gcd(d * y₂, n) = d` such that either
`d * (y₁ + y₂) ≡ l [ZMOD n]` or `d * (y₁ + y₂ + 1) ≡ l [ZMOD n]`. -/
theorem exists_two_or_three_summands_of_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (l : ℤ)
    (hl : (d : ℤ) ∣ l) :
    ∃ y₁ y₂ : ℤ,
      ((d : ℤ) * (y₁ + y₂) ≡ l [ZMOD (n : ℤ)] ∨
        (d : ℤ) * (y₁ + y₂ + 1) ≡ l [ZMOD (n : ℤ)]) ∧
        Int.gcd ((d : ℤ) * y₁) n = d ∧ Int.gcd ((d : ℤ) * y₂) n = d := by
  by_cases hl2 : (2 * (d : ℤ)) ∣ l
  · obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ := exists_two_summands_of_two_mul_dvd hn hd l hl2
    exact ⟨y₁, y₂, Or.inl hmod, hg₁, hg₂⟩
  · obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ :=
      exists_three_summands_of_not_two_mul_dvd hn hd l hl hl2
    exact ⟨y₁, y₂, Or.inr hmod, hg₁, hg₂⟩

/-- For `n = 6`, proper divisor `d = 1`, and `l = 2`, the quotient `n / d = 6` is even and
`d ∣ l`, yet no integers `y₁` and `y₂` satisfy `d * (y₁ + y₂ + 1) ≡ l [ZMOD n]` with
`gcd(d * y₁, n) = d` and `gcd(d * y₂, n) = d` because `2 * d ∣ l`. -/
theorem not_exists_three_summands_six_one_two :
    1 ∈ (6 : ℕ).properDivisors ∧ Even ((6 : ℕ) / 1) ∧ ((1 : ℤ) ∣ (2 : ℤ)) ∧
      ¬ ∃ y₁ y₂ : ℤ,
        (1 : ℤ) * (y₁ + y₂ + 1) ≡ (2 : ℤ) [ZMOD (6 : ℤ)] ∧
          Int.gcd ((1 : ℤ) * y₁) 6 = 1 ∧ Int.gcd ((1 : ℤ) * y₂) 6 = 1 := by
  refine ⟨by decide, by decide, ⟨2, by ring⟩, ?_⟩
  intro h
  have hnot :=
    (exists_three_summands_of_even_div (n := 6) (d := 1) (by decide) (one_dvd 6) 2
      ⟨2, by ring⟩ (by decide)).mp h
  exact hnot ⟨1, by ring⟩

end Papers.arxiv_2307_09081
