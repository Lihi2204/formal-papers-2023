module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sridhar Tamilvanan and Subramani Muthukrishnan,
"A new characterization for the Lucas-Carmichael integers and sums of base-p digits",
arXiv:2311.08012 (v1), https://arxiv.org/abs/2311.08012.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2311_08012/README.md.
-/

public import PaperLib.NumberTheory.CarmichaelNumber.DigitSum
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Simproc.Factors

/-!
# Characterization of Lucas–Carmichael Integers via Base-p Digit Sums

This module formalizes Sections 1–3 and the opening definitions of Section 4 of S. Tamilvanan and
S. Muthukrishnan, *A new characterization for the Lucas-Carmichael integers and sums of base-p
digits* (`arXiv:2311.08012v1`). Every theorem and witness in this file is proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 1 (Classical Carmichael numbers and Definition 1.3)**:
  - `Papers.arxiv_2311_08012.isLeast_isCarmichael_561`: `561` is the smallest Carmichael number.
  - `Papers.arxiv_2311_08012.korselt_criterion`,
    `Papers.arxiv_2311_08012.carmichael_divisor_properties`:
    Korselt's criterion and R. D. Carmichael's divisor theorems.
  - `Papers.arxiv_2311_08012.IsLucasCarmichael`,
    `Papers.arxiv_2311_08012.isLucasCarmichael_def`,
    `Papers.arxiv_2311_08012.isLucasCarmichael_iff`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.one_lt`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.not_prime`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.squarefree`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.prime_add_one_dvd`,
    `Papers.arxiv_2311_08012.not_isLucasCarmichael_zero`,
    `Papers.arxiv_2311_08012.not_isLucasCarmichael_one`,
    `Papers.arxiv_2311_08012.not_isLucasCarmichael_of_prime`,
    `Papers.arxiv_2311_08012.isLucasCarmichael_iff_primeFactorsList`:
    predicate and API for Lucas–Carmichael integers.
  - `Papers.arxiv_2311_08012.isLucasCarmichael_399`,
    `Papers.arxiv_2311_08012.isLeast_isLucasCarmichael_399`:
    `399 = 3 * 7 * 19` is the smallest Lucas–Carmichael integer.
- **Section 2 (Preliminaries)**:
  - `Papers.arxiv_2311_08012.digitSum_succ_modEq_succ` (Lemma 2.1):
    `Nat.digitSum (m + 1) (n + 1) ≡ n + 1 [MOD m]` for `0 < m < n`.
  - `Papers.arxiv_2311_08012.digitSum_succ_modEq_one_of_dvd` (Corollary 2.1):
    `Nat.digitSum (d + 1) (n + 1) ≡ 1 [MOD d]` for `1 ≤ n` and `d ∣ n`.
- **Section 3 (Lucas–Carmichael characterization and divisor bounds)**:
  - `Papers.arxiv_2311_08012.isLucasCarmichael_iff_digitSum`,
    `Papers.arxiv_2311_08012.setOf_isLucasCarmichael_eq` (Proposition 3.1):
    repaired digit-sum characterization and set equality incorporating `¬ n.Prime` and `1 < n`.
  - `Papers.arxiv_2311_08012.prop3_1_counterexample_prime`,
    `Papers.arxiv_2311_08012.prop3_1_counterexample_three`,
    `Papers.arxiv_2311_08012.prop3_1_set_counterexample_one`:
    explicit counterexamples demonstrating why compositeness and `1 < n` are required in
    Proposition 3.1.
  - `Papers.arxiv_2311_08012.IsLucasCarmichael.odd`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.three_le_card_primeFactors`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.one_lt_div_of_prime_dvd`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.prime_add_one_dvd_div_sub_one`,
    `Papers.arxiv_2311_08012.odd_and_three_le_card_primeFactors_and_dvd_div_sub_one`
    (Proposition 3.2): parity, minimum number of prime factors, and `p + 1 ∣ n / p - 1`.
  - `Papers.arxiv_2311_08012.IsLucasCarmichael.prime_sq_lt`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.prime_lt_sqrt`:
    every prime factor `p` of a Lucas–Carmichael integer `n` satisfies `p ^ 2 < n` and `p < √n`.
  - `Papers.arxiv_2311_08012.lt_three_mul_sq_and_lt_three_mul_cube`:
    if `n = m * q * r` is Lucas–Carmichael with primes `q < r`, then `q < 3 * m ^ 2` and
    `r < 3 * m ^ 3`.
- **Section 4 (Primary Lucas–Carmichael integers and degree)**:
  - `Papers.arxiv_2311_08012.IsPrimaryLucasCarmichael`,
    `Papers.arxiv_2311_08012.isPrimaryLucasCarmichael_def`,
    `Papers.arxiv_2311_08012.isPrimaryLucasCarmichael_iff`,
    `Papers.arxiv_2311_08012.IsPrimaryLucasCarmichael.isLucasCarmichael`,
    `Papers.arxiv_2311_08012.IsPrimaryLucasCarmichael.digitSum_eq`,
    `Papers.arxiv_2311_08012.isPrimaryLucasCarmichael_60059`,
    `Papers.arxiv_2311_08012.not_isPrimaryLucasCarmichael_399`:
    primary Lucas–Carmichael integers (`digitSum (p + 2) (n + 2) = p + 2` for every prime `p ∣ n`)
    with positive witness `60059 = 19 * 29 * 109` and non-primary witness `399`.
  - `Papers.arxiv_2311_08012.lucasCarmichaelDegree`,
    `Papers.arxiv_2311_08012.lucasCarmichaelDegree_def`,
    `Papers.arxiv_2311_08012.IsLucasCarmichael.isGreatest_lucasCarmichaelDegree`,
    `Papers.arxiv_2311_08012.IsPrimaryLucasCarmichael.lucasCarmichaelDegree_eq_one`,
    `Papers.arxiv_2311_08012.lucasCarmichaelDegree_399`,
    `Papers.arxiv_2311_08012.lucasCarmichaelDegree_60059`:
    the degree `max_{p ∣ n} (digitSum (p + 2) (n + 2) - 1) / (p + 1)` with exact quotient
    verification, degree `1` for primary Lucas–Carmichael integers, and evaluations at `399` and
    `60059`.

## Source correspondence (`main.tex`)

- Section 1 (`lines 78–94`): `isLeast_isCarmichael_561`, `korselt_criterion`,
  `carmichael_divisor_properties`.
- Definition 1.3 (`lines 127–129`): `IsLucasCarmichael` and API; `isLucasCarmichael_399`,
  `isLeast_isLucasCarmichael_399`.
- Lemma 2.1 (`lines 144–146`): `digitSum_succ_modEq_succ`.
- Corollary 2.1 (`lines 159–163`): `digitSum_succ_modEq_one_of_dvd`.
- Proposition 3.1 (`lines 173–178`): `isLucasCarmichael_iff_digitSum`,
  `setOf_isLucasCarmichael_eq`, and counterexamples (see `README.md#formalization-notes`).
- Proposition 3.2 (`lines 201–203`): `IsLucasCarmichael.odd`,
  `IsLucasCarmichael.three_le_card_primeFactors`,
  `IsLucasCarmichael.one_lt_div_of_prime_dvd`,
  `IsLucasCarmichael.prime_add_one_dvd_div_sub_one`,
  `odd_and_three_le_card_primeFactors_and_dvd_div_sub_one`.
- Corollary 3.1 (`lines 237–239`): `IsLucasCarmichael.prime_sq_lt`,
  `IsLucasCarmichael.prime_lt_sqrt`.
- Proposition 3.3 (`lines 244–246`): `lt_three_mul_sq_and_lt_three_mul_cube`.
- Definition 4.1 (`lines 300–302`): `IsPrimaryLucasCarmichael`,
  `isPrimaryLucasCarmichael_60059`, `not_isPrimaryLucasCarmichael_399`.
- Definition 4.2 and observation (`lines 304–311`): `lucasCarmichaelDegree`,
  `IsLucasCarmichael.isGreatest_lucasCarmichaelDegree`,
  `IsPrimaryLucasCarmichael.lucasCarmichaelDegree_eq_one`,
  `lucasCarmichaelDegree_399`, `lucasCarmichaelDegree_60059`.
-/

public section

namespace Papers.arxiv_2311_08012

private lemma digitSum_eq_of_ofDigits (b n s : ℕ) (L : List ℕ) (hb : 2 ≤ b)
    (hL : ∀ d ∈ L, d < b) (hof : Nat.ofDigits b L = n) (hsum : L.sum = s) :
    Nat.digitSum b n = s := by
  rw [← hof, Nat.digitSum_ofDigits hb hL, hsum]

private lemma odd_prime_add_two_le {p q : ℕ} (hp3 : 3 ≤ p) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : p + 2 ≤ q := by
  by_contra! hlt
  have hq_eq : q = p + 1 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2_q : 2 ∣ q := hq_eq ▸ even_iff_two_dvd.mp hp_odd.add_one
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2_q |>.symm
  omega

private lemma odd_squarefree_three_primeFactors_lt_1001 {m : ℕ} (hm_odd : Odd m)
    (hm_sf : Squarefree m) (hm_card : 3 ≤ m.primeFactors.card) (hm_lt : m < 1001) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      (p₁ = 3 ∨ p₁ = 5) ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ m = p₁ * p₂ * p₃ := by
  have hm_ne : m ≠ 0 := by rintro rfl; exact absurd hm_odd (by decide)
  have hnodup : m.primeFactorsList.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList hm_ne).mp hm_sf
  have hlen : 3 ≤ m.primeFactorsList.length := by
    rw [← List.toFinset_card_of_nodup hnodup, Nat.toFinset_factors]
    exact hm_card
  have hpair_le : m.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted m).pairwise
  have hmem_ge_three : ∀ p ∈ m.primeFactorsList, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hpd)) hm_odd
    exact ⟨hp_prime, by have := hp_prime.two_le; omega⟩
  rcases hL : m.primeFactorsList with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, tail⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · rw [hL] at hnodup hpair_le hmem_ge_three
    have hp₁ := hmem_ge_three p₁ (by simp)
    have hp₂ := hmem_ge_three p₂ (by simp)
    have hp₃ := hmem_ge_three p₃ (by simp)
    have hlt12 : p₁ < p₂ :=
      lt_of_le_of_ne ((List.pairwise_cons.mp hpair_le).1 p₂ (by simp))
        (fun heq ↦ (List.nodup_cons.mp hnodup).1 (by simp [heq]))
    have hlt23 : p₂ < p₃ :=
      lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hpair_le).2).1 p₃ (by simp))
        (fun heq ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [heq]))
    have hprod : p₁ * p₂ * p₃ * tail.prod = m := by
      have hp := Nat.prod_primeFactorsList hm_ne
      rw [hL] at hp
      simpa [List.prod_cons, mul_assoc] using hp
    have hge_5 : 5 ≤ p₂ := by
      have hfin : ∀ y : Fin 5, y.1.Prime → 3 < y.1 → False := by decide
      by_contra! hlt
      exact hfin ⟨p₂, hlt⟩ hp₂.1 (by dsimp; omega)
    have hge_7 : 7 ≤ p₃ := by
      have hfin : ∀ y : Fin 7, y.1.Prime → 5 < y.1 → False := by decide
      by_contra! hlt
      exact hfin ⟨p₃, hlt⟩ hp₃.1 (by dsimp; omega)
    have htail_nil : tail = [] := by
      by_contra hne
      obtain ⟨q, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hq := hmem_ge_three q (by simp)
      have hlt3q : p₃ < q := by
        have hpair₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair_le).2).2
        have hnodup₃ := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2
        exact lt_of_le_of_ne ((List.pairwise_cons.mp hpair₃).1 q (by simp))
          (fun heq ↦ (List.nodup_cons.mp hnodup₃).1 (by simp [heq]))
      have hge_11 : 11 ≤ q := by
        have hfin : ∀ y : Fin 11, y.1.Prime → 7 < y.1 → False := by decide
        by_contra! hlt
        exact hfin ⟨q, hlt⟩ hq.1 (by dsimp; omega)
      have hrest_pos : 1 ≤ rest.prod := List.one_le_prod_of_one_le fun x hx ↦
        (hmem_ge_three x (by simp [hx])).1.one_le
      have hbig : 1155 ≤ m := by
        rw [← hprod, List.prod_cons]
        calc
          1155 = 3 * 5 * 7 * (11 * 1) := by norm_num
          _ ≤ p₁ * p₂ * p₃ * (q * rest.prod) := by
            gcongr
            exact hp₁.2
      omega
    subst htail_nil
    simp only [List.prod_nil, mul_one] at hprod
    have hp₁_lt7 : p₁ < 7 := by
      by_contra! hp₁_ge
      have hp₂_ge11 : 11 ≤ p₂ := by
        have hfin : ∀ y : Fin 11, y.1.Prime → 7 < y.1 → False := by decide
        by_contra! hlt
        exact hfin ⟨p₂, hlt⟩ hp₂.1 (by dsimp; omega)
      have hp₃_ge13 : 13 ≤ p₃ := by
        have hfin : ∀ y : Fin 13, y.1.Prime → 11 < y.1 → False := by decide
        by_contra! hlt
        exact hfin ⟨p₃, hlt⟩ hp₃.1 (by dsimp; omega)
      have hbig : 1001 ≤ m := by
        rw [← hprod]
        calc
          1001 = 7 * 11 * 13 := by norm_num
          _ ≤ p₁ * p₂ * p₃ := by gcongr
      omega
    have hp₁_cases : p₁ = 3 ∨ p₁ = 5 := by
      have hfin : ∀ x : Fin 7, x.1.Prime → 3 ≤ x.1 → x.1 = 3 ∨ x.1 = 5 := by decide
      exact hfin ⟨p₁, hp₁_lt7⟩ hp₁.1 hp₁.2
    exact ⟨p₁, p₂, p₃, hp₁.1, hp₂.1, hp₃.1, hp₁_cases, hlt12, hlt23, hprod.symm⟩

/-! ### 1. Classical Carmichael Bounds and Lucas–Carmichael Integers -/

/-- `561` is the smallest Carmichael number. -/
theorem isLeast_isCarmichael_561 : IsLeast {m : ℕ | m.IsCarmichael} 561 := by
  refine ⟨Nat.isCarmichael_561, fun m hm ↦ ?_⟩
  by_contra! hm_lt
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁_cases, hlt12, hlt23, rfl⟩ :=
    odd_squarefree_three_primeFactors_lt_1001 hm.odd hm.squarefree hm.three_le_card_primeFactors
      (by omega)
  have hdvd₁ : p₁ ∣ p₁ * p₂ * p₃ := ⟨p₂ * p₃, by ring⟩
  have hdvd₂ : p₂ ∣ p₁ * p₂ * p₃ := ⟨p₁ * p₃, by ring⟩
  have hdvd₃ : p₃ ∣ p₁ * p₂ * p₃ := ⟨p₁ * p₂, by ring⟩
  have hnd₁₂ := hm.not_prime_dvd_prime_sub_one hp₁ hp₂ hdvd₁ hdvd₂
  have hnd₁₃ := hm.not_prime_dvd_prime_sub_one hp₁ hp₃ hdvd₁ hdvd₃
  have hnd₂₃ := hm.not_prime_dvd_prime_sub_one hp₂ hp₃ hdvd₂ hdvd₃
  have h₃ := hm.prime_sub_one_dvd hp₃ hdvd₃
  rcases hp₁_cases with rfl | rfl
  · have hp₂_lt13 : p₂ < 13 := by
      have h23 : p₂ + 2 ≤ p₃ := odd_prime_add_two_le (by omega) hp₂ hp₃ hlt23
      have hmul : 3 * p₂ * (p₂ + 2) < 561 := by
        calc
          3 * p₂ * (p₂ + 2) ≤ 3 * p₂ * p₃ := by gcongr
          _ < 561 := hm_lt
      nlinarith
    have hp₂_cases : p₂ = 5 ∨ p₂ = 11 := by
      have hfin : ∀ x : Fin 13, x.1.Prime → 3 < x.1 → ¬ (3 ∣ x.1 - 1) → x.1 = 5 ∨ x.1 = 11 := by
        decide
      exact hfin ⟨p₂, hp₂_lt13⟩ hp₂ hlt12 hnd₁₂
    rcases hp₂_cases with rfl | rfl
    · have hp₃_lt38 : p₃ < 38 := by omega
      have hfin : ∀ x : Fin 38, x.1.Prime → 5 < x.1 → 3 * 5 * x.1 < 561 →
          ¬ (3 ∣ x.1 - 1) → ¬ (5 ∣ x.1 - 1) → ¬ (x.1 - 1 ∣ 3 * 5 * x.1 - 1) := by decide
      exact hfin ⟨p₃, hp₃_lt38⟩ hp₃ hlt23 hm_lt hnd₁₃ hnd₂₃ h₃
    · have hp₃_lt17 : p₃ < 17 := by omega
      have hfin : ∀ x : Fin 17, x.1.Prime → 11 < x.1 →
          ¬ (x.1 - 1 ∣ 3 * 11 * x.1 - 1) := by decide
      exact hfin ⟨p₃, hp₃_lt17⟩ hp₃ hlt23 h₃
  · have hp₂_eq7 : p₂ = 7 := by
      have hp₂_lt10 : p₂ < 10 := by
        have h23 : p₂ + 2 ≤ p₃ := odd_prime_add_two_le (by omega) hp₂ hp₃ hlt23
        have hmul : 5 * p₂ * (p₂ + 2) < 561 := by
          calc
            5 * p₂ * (p₂ + 2) ≤ 5 * p₂ * p₃ := by gcongr
            _ < 561 := hm_lt
        nlinarith
      have hfin : ∀ x : Fin 10, x.1.Prime → 5 < x.1 → x.1 = 7 := by decide
      exact hfin ⟨p₂, hp₂_lt10⟩ hp₂ hlt12
    subst hp₂_eq7
    have hp₃_lt17 : p₃ < 17 := by omega
    have hfin : ∀ x : Fin 17, x.1.Prime → 7 < x.1 →
        ¬ (x.1 - 1 ∣ 5 * 7 * x.1 - 1) := by decide
    exact hfin ⟨p₃, hp₃_lt17⟩ hp₃ hlt23 h₃

/-- **Korselt's criterion** (Section 1): a composite integer `m > 1` is a Carmichael number if and
only if `m` is squarefree and `p - 1 ∣ m - 1` for every prime `p ∣ m`. -/
theorem korselt_criterion {m : ℕ} (hm : 1 < m) (hcomp : ¬ m.Prime) :
    m.IsCarmichael ↔ Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p - 1 ∣ m - 1 := by
  have hm2 : 2 < m := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | h2
    · exact False.elim (hcomp Nat.prime_two)
    · exact h2
  refine ⟨fun hc ↦ ⟨hc.squarefree, fun _ ↦ hc.prime_sub_one_dvd⟩, fun ⟨hsf, hdvd⟩ ↦ ?_⟩
  exact Nat.isCarmichael_iff_korselt.mpr ⟨hm2, hcomp, hsf, hdvd⟩

/-- **R. D. Carmichael's theorem** (Section 1): every Carmichael number `m` is odd, squarefree, has
at least three distinct prime factors, and satisfies `p - 1 ∣ m - 1`, `p - 1 ∣ m / p - 1`, and
`¬ (p ∣ q - 1)` for all prime divisors `p` and `q` of `m`. -/
theorem carmichael_divisor_properties {m : ℕ} (hm : m.IsCarmichael) :
    Odd m ∧ Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ∣ m → q ∣ m →
        (p - 1 ∣ m - 1) ∧ (p - 1 ∣ m / p - 1) ∧ ¬ (p ∣ q - 1) :=
  ⟨hm.odd, hm.squarefree, hm.three_le_card_primeFactors, fun _ _ hp hq hpm hqm ↦
    ⟨hm.prime_sub_one_dvd hp hpm, hm.prime_sub_one_dvd_div_sub_one hp hpm,
      hm.not_prime_dvd_prime_sub_one hp hq hpm hqm⟩⟩

/-- **Definition 1.3**: a natural number `m` is a **Lucas–Carmichael integer** if `1 < m`, `m` is
composite, `m` is squarefree, and `p + 1 ∣ m + 1` for every prime divisor `p` of `m`. -/
@[expose]
def IsLucasCarmichael (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p + 1 ∣ m + 1

/-- Definitional unfolding of `IsLucasCarmichael`. -/
lemma isLucasCarmichael_def (m : ℕ) :
    IsLucasCarmichael m =
      (1 < m ∧ ¬ m.Prime ∧ Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p + 1 ∣ m + 1) :=
  rfl

/-- Unfolding characterization of `IsLucasCarmichael`. -/
@[simp, grind =]
theorem isLucasCarmichael_iff (m : ℕ) :
    IsLucasCarmichael m ↔
      1 < m ∧ ¬ m.Prime ∧ Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p + 1 ∣ m + 1 :=
  Iff.rfl

/-- Every Lucas–Carmichael integer is strictly greater than `1`. -/
theorem IsLucasCarmichael.one_lt {m : ℕ} (hm : IsLucasCarmichael m) : 1 < m :=
  hm.1

/-- Every Lucas–Carmichael integer is composite. -/
theorem IsLucasCarmichael.not_prime {m : ℕ} (hm : IsLucasCarmichael m) : ¬ m.Prime :=
  hm.2.1

/-- Every Lucas–Carmichael integer is squarefree. -/
theorem IsLucasCarmichael.squarefree {m : ℕ} (hm : IsLucasCarmichael m) : Squarefree m :=
  hm.2.2.1

/-- For any prime divisor `p` of a Lucas–Carmichael integer `m`, `p + 1` divides `m + 1`. -/
theorem IsLucasCarmichael.prime_add_one_dvd {m p : ℕ} (hm : IsLucasCarmichael m) (hp : p.Prime)
    (hpm : p ∣ m) : p + 1 ∣ m + 1 :=
  hm.2.2.2 p hp hpm

/-- `0` is not a Lucas–Carmichael integer. -/
theorem not_isLucasCarmichael_zero : ¬ IsLucasCarmichael 0 := by
  intro h
  have := h.one_lt
  omega

/-- `1` is not a Lucas–Carmichael integer. -/
theorem not_isLucasCarmichael_one : ¬ IsLucasCarmichael 1 := by
  intro h
  have := h.one_lt
  omega

/-- No prime number is a Lucas–Carmichael integer. -/
theorem not_isLucasCarmichael_of_prime {m : ℕ} (hm : m.Prime) : ¬ IsLucasCarmichael m := by
  intro h
  exact h.not_prime hm

/-- Characterization of `IsLucasCarmichael` via `primeFactorsList` suitable for concrete
computations. -/
theorem isLucasCarmichael_iff_primeFactorsList {m : ℕ} :
    IsLucasCarmichael m ↔
      1 < m ∧ ¬ m.Prime ∧ m.primeFactorsList.Nodup ∧ ∀ p ∈ m.primeFactorsList, p + 1 ∣ m + 1 := by
  simp only [isLucasCarmichael_iff, Nat.mem_primeFactorsList', ne_eq, and_imp, and_congr_right_iff]
  intro hm
  rw [Nat.squarefree_iff_nodup_primeFactorsList] <;> grind

/-- `399 = 3 * 7 * 19` is a Lucas–Carmichael integer. -/
theorem isLucasCarmichael_399 : IsLucasCarmichael 399 := by
  simp only [isLucasCarmichael_iff_primeFactorsList]
  norm_num

/-! ### 2. Modular Digit-Sum Preliminaries -/

/-- **Lemma 2.1**: for positive integers `0 < m < n`, the base-`(m + 1)`
digit sum of `n + 1` is congruent to `n + 1` modulo `m`. -/
theorem digitSum_succ_modEq_succ {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    Nat.digitSum (m + 1) (n + 1) ≡ n + 1 [MOD m] := by
  have hq : 0 < (n + 1) / (m + 1) := Nat.div_pos (by omega) (by omega)
  have hsplit : n + 1 = (n + 1) % (m + 1) + (m + 1) * ((n + 1) / (m + 1)) :=
    (Nat.mod_add_div (n + 1) (m + 1)).symm
  have hdigits :
      Nat.digits (m + 1) (n + 1) =
        (n + 1) % (m + 1) :: Nat.digits (m + 1) ((n + 1) / (m + 1)) := by
    conv_lhs => rw [hsplit]
    exact Nat.digits_add (m + 1) (by omega) ((n + 1) % (m + 1)) ((n + 1) / (m + 1))
      (Nat.mod_lt _ (by omega)) (Or.inr hq.ne')
  have hsum :
      Nat.digitSum (m + 1) (n + 1) =
        (n + 1) % (m + 1) + Nat.digitSum (m + 1) ((n + 1) / (m + 1)) := by
    rw [Nat.digitSum_def, hdigits, List.sum_cons, Nat.digitSum_def]
  have hq_mod : Nat.digitSum (m + 1) ((n + 1) / (m + 1)) ≡ (n + 1) / (m + 1) [MOD m] :=
    Nat.digitSum_modEq m ((n + 1) / (m + 1)) hm
  have hm_mod : m + 1 ≡ 1 [MOD m] := by simp [Nat.ModEq]
  have hmul_mod : (n + 1) / (m + 1) ≡ (m + 1) * ((n + 1) / (m + 1)) [MOD m] := by
    simpa using (hm_mod.symm.mul_right ((n + 1) / (m + 1)))
  rw [hsum]
  exact ((hq_mod.trans hmul_mod).add_left ((n + 1) % (m + 1))).trans (by rw [← hsplit])

/-- **Corollary 2.1**: for any integer `n ≥ 1` and divisor `d ∣ n`,
`Nat.digitSum (d + 1) (n + 1) ≡ 1 [MOD d]`. -/
theorem digitSum_succ_modEq_one_of_dvd {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n) :
    Nat.digitSum (d + 1) (n + 1) ≡ 1 [MOD d] :=
  Nat.digitSum_succ_modEq_one_of_dvd hn hd

/-! ### 3. Digit-Sum Characterization and Structure of Lucas–Carmichael Integers -/

/-- **Proposition 3.1 (repaired)**: a composite integer `n > 1` is a
Lucas–Carmichael integer if and only if `n` is squarefree and `digitSum (p + 2) (n + 2) ≡ 1
[MOD (p + 1)]` for every prime divisor `p` of `n`. -/
theorem isLucasCarmichael_iff_digitSum {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime) :
    IsLucasCarmichael n ↔
      Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → Nat.digitSum (p + 2) (n + 2) ≡ 1 [MOD (p + 1)] := by
  refine ⟨fun h ↦ ⟨h.squarefree, fun p hp hpn ↦ ?_⟩, ?_⟩
  · have hdvd : p + 1 ∣ n + 1 := h.prime_add_one_dvd hp hpn
    exact Nat.digitSum_succ_modEq_one_of_dvd (by omega) hdvd
  · rintro ⟨hsf, hfor⟩
    refine ⟨hn, hcomp, hsf, fun p hp hpn ↦ ?_⟩
    have hdm : Nat.digitSum (p + 2) (n + 2) ≡ n + 2 [MOD (p + 1)] :=
      Nat.digitSum_modEq (p + 1) (n + 2) (by omega)
    have hmod : 1 ≡ n + 2 [MOD (p + 1)] := (hfor p hp hpn).symm.trans hdm
    have hdvd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n + 2)).mp hmod
    simpa [Nat.add_sub_cancel] using hdvd

/-- Set-equality form of Proposition 3.1 with explicit `1 < n` and compositeness
hypotheses. -/
theorem setOf_isLucasCarmichael_eq :
    {n : ℕ | IsLucasCarmichael n} =
      {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧
        ∀ p : ℕ, p.Prime → p ∣ n → Nat.digitSum (p + 2) (n + 2) ≡ 1 [MOD (p + 1)]} := by
  ext n
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨h.one_lt, h.not_prime,
      (isLucasCarmichael_iff_digitSum h.one_lt h.not_prime).mp h⟩, ?_⟩
  rintro ⟨hn, hcomp, hsf, hfor⟩
  exact (isLucasCarmichael_iff_digitSum hn hcomp).mpr ⟨hsf, hfor⟩

/-- Source-errata counterexample to the un-repaired Proposition 3.1: every prime `q` satisfies
`1 < q`, `Squarefree q`, and `Nat.digitSum (p + 2) (q + 2) ≡ 1 [MOD (p + 1)]` for every prime
`p ∣ q`, yet `¬ IsLucasCarmichael q`. -/
theorem prop3_1_counterexample_prime {q : ℕ} (hq : q.Prime) :
    1 < q ∧ Squarefree q ∧
      (∀ p : ℕ, p.Prime → p ∣ q → Nat.digitSum (p + 2) (q + 2) ≡ 1 [MOD (p + 1)]) ∧
      ¬ IsLucasCarmichael q := by
  refine ⟨hq.one_lt, hq.squarefree, fun p hp hpq ↦ ?_, not_isLucasCarmichael_of_prime hq⟩
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  subst hpeq
  have h1 : Nat.digitSum (p + 2) (p + 2) = 1 := by
    have hpow := Nat.digitSum_pow (by omega : 2 ≤ p + 2) 1
    simpa only [pow_one] using hpow
  rw [h1]

/-- Explicit numerical counterexample `n = 3` to Proposition 3.1 without compositeness. -/
theorem prop3_1_counterexample_three :
    1 < (3 : ℕ) ∧ Squarefree (3 : ℕ) ∧
      (∀ p : ℕ, p.Prime → p ∣ 3 → Nat.digitSum (p + 2) (3 + 2) ≡ 1 [MOD (p + 1)]) ∧
      ¬ IsLucasCarmichael 3 :=
  prop3_1_counterexample_prime Nat.prime_three

/-- Source-errata counterexample to the un-repaired set equality in Proposition 3.1: `n = 1` is a
positive squarefree integer satisfying the prime-divisor implication vacuously, yet
`¬ IsLucasCarmichael 1`. -/
theorem prop3_1_set_counterexample_one :
    0 < (1 : ℕ) ∧ Squarefree (1 : ℕ) ∧
      (∀ p : ℕ, p.Prime → p ∣ 1 → Nat.digitSum (p + 2) (1 + 2) ≡ 1 [MOD (p + 1)]) ∧
      ¬ IsLucasCarmichael 1 :=
  ⟨one_pos, squarefree_one, fun _ hp hp1 ↦ False.elim (hp.not_dvd_one hp1),
    not_isLucasCarmichael_one⟩

/-- Every Lucas–Carmichael integer is odd. -/
theorem IsLucasCarmichael.odd {n : ℕ} (hn : IsLucasCarmichael n) : Odd n := by
  by_contra hnot
  have h2 : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
  have hn_ne2 : n ≠ 2 := fun heq ↦ hn.not_prime (heq ▸ Nat.prime_two)
  have hdiv_gt1 : 1 < n / 2 := by
    have hn1 : 1 < n := hn.one_lt
    have hmul : 2 * (n / 2) = n := Nat.mul_div_cancel' h2
    omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hdiv_gt1.ne'
  have hpn : p ∣ n := dvd_trans hpd (Nat.div_dvd_of_dvd h2)
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have hsq : 2 * 2 ∣ n := by
      have : 2 * 2 ∣ 2 * (n / 2) := mul_dvd_mul_left 2 hpd
      rwa [Nat.mul_div_cancel' h2] at this
    exact Nat.prime_two.not_isUnit (hn.squarefree 2 hsq)
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have h2_p1 : 2 ∣ p + 1 := even_iff_two_dvd.mp hp_odd.add_one
  have h2_n1 : 2 ∣ n + 1 := dvd_trans h2_p1 (hn.prime_add_one_dvd hp hpn)
  have h2_1 : 2 ∣ 1 := by
    have hsub := Nat.dvd_sub h2_n1 h2
    rwa [Nat.add_sub_cancel_left] at hsub
  omega

/-- For every prime divisor `p` of a Lucas–Carmichael integer `n`, `1 < n / p`. -/
theorem IsLucasCarmichael.one_lt_div_of_prime_dvd {n p : ℕ} (hn : IsLucasCarmichael n)
    (hp : p.Prime) (hpn : p ∣ n) : 1 < n / p := by
  have hm_eq : p * (n / p) = n := Nat.mul_div_cancel' hpn
  by_contra! hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0, mul_zero] at hm_eq
    have := hn.one_lt
    omega
  · rw [h1, mul_one] at hm_eq
    exact hn.not_prime (hm_eq ▸ hp)

/-- For every prime divisor `p` of a Lucas–Carmichael integer `n`, `p + 1 ∣ n / p - 1`. -/
theorem IsLucasCarmichael.prime_add_one_dvd_div_sub_one {n p : ℕ} (hn : IsLucasCarmichael n)
    (hp : p.Prime) (hpn : p ∣ n) : p + 1 ∣ n / p - 1 := by
  have h1 : p + 1 ∣ n + 1 := hn.prime_add_one_dvd hp hpn
  set q := n / p
  have hq : 1 ≤ q := (hn.one_lt_div_of_prime_dvd hp hpn).le
  rw [← Int.natCast_dvd_natCast] at h1 ⊢
  have hdiv : ((p + 1 : ℕ) : ℤ) ∣ ((p + 1 : ℕ) : ℤ) * (q : ℤ) - ((n + 1 : ℕ) : ℤ) :=
    dvd_sub (dvd_mul_right ((p + 1 : ℕ) : ℤ) (q : ℤ)) h1
  have hid : ((q - 1 : ℕ) : ℤ) =
      ((p + 1 : ℕ) : ℤ) * (q : ℤ) - ((n + 1 : ℕ) : ℤ) := by
    have hmul : ((p * q : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    rw [Nat.cast_mul] at hmul
    rw [Int.ofNat_sub hq]
    push_cast
    linear_combination -hmul
  rwa [hid]

/-- Every Lucas–Carmichael integer has at least three distinct prime factors. -/
theorem IsLucasCarmichael.three_le_card_primeFactors {n : ℕ} (hn : IsLucasCarmichael n) :
    3 ≤ n.primeFactors.card := by
  have h0 : n.primeFactors.card ≠ 0 := by
    have := hn.one_lt
    grind [Nat.primeFactors_eq_empty]
  have h1 : n.primeFactors.card ≠ 1 := by
    intro hc1
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hnodup : n.primeFactorsList.Nodup := hn.squarefree.nodup_primeFactorsList
    have hlen : n.primeFactorsList.length = 1 := by
      rw [← List.toFinset_card_of_nodup hnodup, Nat.toFinset_factors, hc1]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have ha_mem : a ∈ n.primeFactorsList := ha ▸ List.mem_singleton_self a
    have ha_prime : a.Prime := Nat.prime_of_mem_primeFactorsList ha_mem
    have ha_prod : a = n := by
      have hp := Nat.prod_primeFactorsList (by have := hn.one_lt; omega : n ≠ 0)
      rw [ha, List.prod_singleton] at hp
      exact hp
    exact hn.not_prime (ha_prod ▸ ha_prime)
  by_contra h3
  have h2 : n.primeFactors.card = 2 := by omega
  obtain ⟨q, p, hqp, hq, hp, hnqp⟩ :=
    (Nat.squarefree_and_primeFactors_card_eq_two_iff n).mp ⟨hn.squarefree, h2⟩
  have hdvd : p + 1 ∣ p * q + 1 := by
    have hpn : p ∣ n := ⟨q, by rw [← hnqp, mul_comm]⟩
    simpa [mul_comm, hnqp] using hn.prime_add_one_dvd hp hpn
  have hadd : p * q + 1 = p * (q - 1) + (p + 1) := by
    have hq1 : 1 ≤ q := hq.one_le
    zify [hq1]
    ring
  have hdvd_mul : p + 1 ∣ p * (q - 1) := (Nat.dvd_add_left (dvd_refl (p + 1))).mp (hadd ▸ hdvd)
  have hcop : Nat.Coprime (p + 1) p := by
    refine Nat.coprime_of_dvd fun k hk hk1 hkp ↦ ?_
    exact hk.not_dvd_one ((Nat.dvd_add_right hkp).mp hk1)
  have hdvd_sub : p + 1 ∣ q - 1 := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hq_sub_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hle : p + 1 ≤ q - 1 := Nat.le_of_dvd hq_sub_pos hdvd_sub
  omega

/-- `399` is the smallest Lucas–Carmichael integer. -/
theorem isLeast_isLucasCarmichael_399 : IsLeast {m : ℕ | IsLucasCarmichael m} 399 := by
  refine ⟨isLucasCarmichael_399, fun m hm ↦ ?_⟩
  by_contra! hm_lt
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁_cases, hlt12, hlt23, rfl⟩ :=
    odd_squarefree_three_primeFactors_lt_1001 hm.odd hm.squarefree hm.three_le_card_primeFactors
      (by omega)
  have h₂ := hm.prime_add_one_dvd hp₂ ⟨p₁ * p₃, by ring⟩
  have h₃ := hm.prime_add_one_dvd hp₃ ⟨p₁ * p₂, by ring⟩
  rcases hp₁_cases with rfl | rfl
  · have hp₂_lt11 : p₂ < 11 := by
      have h23 : p₂ + 2 ≤ p₃ := odd_prime_add_two_le (by omega) hp₂ hp₃ hlt23
      have hmul : 3 * p₂ * (p₂ + 2) < 399 := by
        calc
          3 * p₂ * (p₂ + 2) ≤ 3 * p₂ * p₃ := by gcongr
          _ < 399 := hm_lt
      nlinarith
    have hp₂_cases : p₂ = 5 ∨ p₂ = 7 := by
      have hfin : ∀ x : Fin 11, x.1.Prime → 3 < x.1 → x.1 = 5 ∨ x.1 = 7 := by decide
      exact hfin ⟨p₂, hp₂_lt11⟩ hp₂ hlt12
    rcases hp₂_cases with rfl | rfl
    · have h3_6 : 3 ∣ 3 * 5 * p₃ + 1 := dvd_trans (by decide : 3 ∣ 5 + 1) h₂
      omega
    · have hp₃_lt19 : p₃ < 19 := by omega
      have hfin : ∀ x : Fin 19, x.1.Prime → 7 < x.1 →
          ¬ (x.1 + 1 ∣ 3 * 7 * x.1 + 1) := by decide
      exact hfin ⟨p₃, hp₃_lt19⟩ hp₃ hlt23 h₃
  · have hp₂_eq7 : p₂ = 7 := by
      have hp₂_lt10 : p₂ < 10 := by
        have h23 : p₂ + 2 ≤ p₃ := odd_prime_add_two_le (by omega) hp₂ hp₃ hlt23
        have hmul : 5 * p₂ * (p₂ + 2) < 399 := by
          calc
            5 * p₂ * (p₂ + 2) ≤ 5 * p₂ * p₃ := by gcongr
            _ < 399 := hm_lt
        nlinarith
      have hfin : ∀ x : Fin 10, x.1.Prime → 5 < x.1 → x.1 = 7 := by decide
      exact hfin ⟨p₂, hp₂_lt10⟩ hp₂ hlt12
    subst hp₂_eq7
    have hp₃_lt12 : p₃ < 12 := by omega
    have hfin : ∀ x : Fin 12, x.1.Prime → 7 < x.1 →
        ¬ (x.1 + 1 ∣ 5 * 7 * x.1 + 1) := by decide
    exact hfin ⟨p₃, hp₃_lt12⟩ hp₃ hlt23 h₃

/-- Every prime factor `p` of a Lucas–Carmichael integer `n` satisfies `p ^ 2 < n`. -/
theorem IsLucasCarmichael.prime_sq_lt {n p : ℕ} (hn : IsLucasCarmichael n) (hp : p.Prime)
    (hpn : p ∣ n) : p ^ 2 < n := by
  have hq : 1 < n / p := hn.one_lt_div_of_prime_dvd hp hpn
  have hdvd : p + 1 ∣ n / p - 1 := hn.prime_add_one_dvd_div_sub_one hp hpn
  have hle : p + 1 ≤ n / p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq) hdvd
  have hp_lt : p < n / p := by omega
  calc
    p ^ 2 = p * p := pow_two p
    _ < p * (n / p) := Nat.mul_lt_mul_of_pos_left hp_lt hp.pos
    _ = n := Nat.mul_div_cancel' hpn

/-- Every prime factor `p` of a Lucas–Carmichael integer `n` satisfies `p < √n`. -/
theorem IsLucasCarmichael.prime_lt_sqrt {n p : ℕ} (hn : IsLucasCarmichael n) (hp : p.Prime)
    (hpn : p ∣ n) : (p : ℝ) < Real.sqrt (n : ℝ) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  exact_mod_cast hn.prime_sq_lt hp hpn

/-- **Proposition 3.2**: every Lucas–Carmichael integer `n` is odd, has at least
three distinct prime factors, and satisfies `p + 1 ∣ n / p - 1` for every prime `p ∣ n`. -/
theorem odd_and_three_le_card_primeFactors_and_dvd_div_sub_one {n : ℕ} (hn : IsLucasCarmichael n) :
    Odd n ∧ 3 ≤ n.primeFactors.card ∧ ∀ p : ℕ, p.Prime → p ∣ n → p + 1 ∣ n / p - 1 :=
  ⟨hn.odd, hn.three_le_card_primeFactors, fun _ ↦ hn.prime_add_one_dvd_div_sub_one⟩

/-- **Proposition 3.3**: if `n = m * q * r` is a Lucas–Carmichael integer with primes `q < r`,
then `q < 3 * m ^ 2` and `r < 3 * m ^ 3`. -/
theorem lt_three_mul_sq_and_lt_three_mul_cube {n m q r : ℕ} (hn : IsLucasCarmichael n)
    (hfact : n = m * q * r) (hq : q.Prime) (hr : r.Prime) (hqr : q < r) :
    q < 3 * m ^ 2 ∧ r < 3 * m ^ 3 := by
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    have := hn.one_lt
    simp [hfact] at this
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    have hsub : n.primeFactors ⊆ {q, r} := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hp_dvd : p ∣ q * r := by
        rw [hfact, one_mul] at hp
        exact hp.2.1
      rcases hp.1.dvd_mul.mp hp_dvd with hq_d | hr_d
      · simp [(Nat.prime_dvd_prime_iff_eq hp.1 hq).mp hq_d]
      · simp [(Nat.prime_dvd_prime_iff_eq hp.1 hr).mp hr_d]
    have hcard : n.primeFactors.card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    have := hn.three_le_card_primeFactors
    omega
  have hm_ne2 : m ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ n := ⟨q * r, by rw [hfact]; ring⟩
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2)) hn.odd
  have hm_ge3 : 3 ≤ m := by omega
  have hqd : q + 1 ∣ n + 1 := hn.prime_add_one_dvd hq ⟨m * r, by rw [hfact]; ring⟩
  have hrd : r + 1 ∣ n + 1 := hn.prime_add_one_dvd hr ⟨m * q, by rw [hfact]; ring⟩
  have hqd_mr : q + 1 ∣ m * r - 1 := by
    set mr := m * r
    have hmul_mr : 1 ≤ mr := Nat.mul_pos (by omega) hr.pos
    rw [← Int.natCast_dvd_natCast] at hqd ⊢
    have hsub := dvd_sub (dvd_mul_right ((q + 1 : ℕ) : ℤ) (mr : ℤ)) hqd
    have hid : ((mr - 1 : ℕ) : ℤ) =
        ((q + 1 : ℕ) : ℤ) * (mr : ℤ) - ((n + 1 : ℕ) : ℤ) := by
      have hmr_z : (mr : ℤ) = (m : ℤ) * (r : ℤ) := by push_cast [mr]; rfl
      have hn_z : (n : ℤ) = (m : ℤ) * (q : ℤ) * (r : ℤ) := by exact_mod_cast hfact
      rw [Int.ofNat_sub hmul_mr]
      push_cast
      rw [hmr_z, hn_z]
      ring
    rwa [hid]
  have hrd_mq : r + 1 ∣ m * q - 1 := by
    set mq := m * q
    have hmul_mq : 1 ≤ mq := Nat.mul_pos (by omega) hq.pos
    rw [← Int.natCast_dvd_natCast] at hrd ⊢
    have hsub := dvd_sub (dvd_mul_right ((r + 1 : ℕ) : ℤ) (mq : ℤ)) hrd
    have hid : ((mq - 1 : ℕ) : ℤ) =
        ((r + 1 : ℕ) : ℤ) * (mq : ℤ) - ((n + 1 : ℕ) : ℤ) := by
      have hmq_z : (mq : ℤ) = (m : ℤ) * (q : ℤ) := by push_cast [mq]; rfl
      have hn_z : (n : ℤ) = (m : ℤ) * (q : ℤ) * (r : ℤ) := by exact_mod_cast hfact
      rw [Int.ofNat_sub hmul_mq]
      push_cast
      rw [hmq_z, hn_z]
      ring
    rwa [hid]
  obtain ⟨C, hC⟩ := hrd_mq
  obtain ⟨D, hD⟩ := hqd_mr
  have hmq_ge : 1 ≤ m * q := Nat.mul_pos (by omega) hq.pos
  have hmr_ge : 1 ≤ m * r := Nat.mul_pos (by omega) hr.pos
  have hC_pos : 1 ≤ C := by
    have : 1 < m * q := by nlinarith only [hm_ge3, hq.two_le]
    by_contra! hC0
    have hC_zero : C = 0 := by omega
    rw [hC_zero, mul_zero] at hC
    omega
  have hC_lt_m : C < m := by
    have hlt : (r + 1) * C < (r + 1) * m := by
      rw [← hC]
      have : m * q < (r + 1) * m := by nlinarith only [hm_ge3, hqr]
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hCD_eq : ((m : ℤ) ^ 2 - (C : ℤ) * (D : ℤ)) * ((q : ℤ) + 1) =
      (m : ℤ) ^ 2 + (m : ℤ) + (m : ℤ) * (C : ℤ) + (C : ℤ) := by
    have hCz : ((r : ℤ) + 1) * (C : ℤ) = (m : ℤ) * (q : ℤ) - 1 := by
      have := congrArg (Nat.cast (R := ℤ)) hC.symm
      rw [Nat.cast_mul, Int.ofNat_sub hmq_ge] at this
      push_cast at this ⊢
      exact this
    have hDz : ((q : ℤ) + 1) * (D : ℤ) = (m : ℤ) * (r : ℤ) - 1 := by
      have := congrArg (Nat.cast (R := ℤ)) hD.symm
      rw [Nat.cast_mul, Int.ofNat_sub hmr_ge] at this
      push_cast at this ⊢
      exact this
    linear_combination (C : ℤ) * (-hDz) + (m : ℤ) * (-hCz)
  have h_pos_coef : (1 : ℤ) ≤ (m : ℤ) ^ 2 - (C : ℤ) * (D : ℤ) := by
    have h_mul_pos : (0 : ℤ) < ((m : ℤ) ^ 2 - (C : ℤ) * (D : ℤ)) * ((q : ℤ) + 1) := by
      rw [hCD_eq]
      positivity
    have hq1_pos : (0 : ℤ) < (q : ℤ) + 1 := by positivity
    have : (0 : ℤ) < (m : ℤ) ^ 2 - (C : ℤ) * (D : ℤ) :=
      pos_of_mul_pos_left h_mul_pos hq1_pos.le
    omega
  have hq_bound : q + 1 < 3 * m ^ 2 := by
    have hq_z : (q : ℤ) + 1 < 3 * (m : ℤ) ^ 2 := by
      have h1 : (q : ℤ) + 1 ≤ ((m : ℤ) ^ 2 - (C : ℤ) * (D : ℤ)) * ((q : ℤ) + 1) :=
        le_mul_of_one_le_left (by positivity) h_pos_coef
      rw [hCD_eq] at h1
      have hC_le : (C : ℤ) ≤ (m : ℤ) - 1 := by omega
      have hm_z : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge3
      have h2 : (m : ℤ) ^ 2 + (m : ℤ) + (m : ℤ) * (C : ℤ) + (C : ℤ) < 3 * (m : ℤ) ^ 2 := by
        nlinarith only [hC_le, hm_z]
      omega
    exact_mod_cast hq_z
  have hr_bound : r + 1 < 3 * m ^ 3 := by
    have h1 : r + 1 ≤ (r + 1) * C := Nat.le_mul_of_pos_right (r + 1) hC_pos
    have h2 : (r + 1) * C < m * (q + 1) := by
      calc
        (r + 1) * C = m * q - 1 := hC.symm
        _ < m * q + m := by omega
        _ = m * (q + 1) := by ring
    have h3 : m * (q + 1) < m * (3 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hq_bound (by omega)
    have h4 : m * (3 * m ^ 2) = 3 * m ^ 3 := by ring
    omega
  exact ⟨by omega, by omega⟩

/-! ### 4. Primary Lucas–Carmichael Integers and Degree -/

/-- **Definition 4.1**: a Lucas–Carmichael integer `n` is a **primary Lucas–Carmichael integer** if
`Nat.digitSum (p + 2) (n + 2) = p + 2` for every prime divisor `p` of `n`. -/
@[expose]
def IsPrimaryLucasCarmichael (n : ℕ) : Prop :=
  IsLucasCarmichael n ∧ ∀ p : ℕ, p.Prime → p ∣ n → Nat.digitSum (p + 2) (n + 2) = p + 2

/-- Definitional unfolding of `IsPrimaryLucasCarmichael`. -/
lemma isPrimaryLucasCarmichael_def (n : ℕ) :
    IsPrimaryLucasCarmichael n =
      (IsLucasCarmichael n ∧ ∀ p : ℕ, p.Prime → p ∣ n → Nat.digitSum (p + 2) (n + 2) = p + 2) :=
  rfl

/-- Unfolding characterization of `IsPrimaryLucasCarmichael`. -/
@[simp, grind =]
theorem isPrimaryLucasCarmichael_iff (n : ℕ) :
    IsPrimaryLucasCarmichael n ↔
      IsLucasCarmichael n ∧ ∀ p : ℕ, p.Prime → p ∣ n → Nat.digitSum (p + 2) (n + 2) = p + 2 :=
  Iff.rfl

/-- Every primary Lucas–Carmichael integer is a Lucas–Carmichael integer. -/
theorem IsPrimaryLucasCarmichael.isLucasCarmichael {n : ℕ} (hn : IsPrimaryLucasCarmichael n) :
    IsLucasCarmichael n :=
  hn.1

/-- For a primary Lucas–Carmichael integer `n` and any prime divisor `p` of `n`,
`Nat.digitSum (p + 2) (n + 2) = p + 2`. -/
theorem IsPrimaryLucasCarmichael.digitSum_eq {n p : ℕ} (hn : IsPrimaryLucasCarmichael n)
    (hp : p.Prime) (hpn : p ∣ n) : Nat.digitSum (p + 2) (n + 2) = p + 2 :=
  hn.2 p hp hpn

/-- `399 = 3 * 7 * 19` is not a primary Lucas–Carmichael integer because
`Nat.digitSum (7 + 2) (399 + 2) = 17 ≠ 7 + 2`. -/
theorem not_isPrimaryLucasCarmichael_399 : ¬ IsPrimaryLucasCarmichael 399 := by
  intro h
  have h7 : Nat.digitSum 9 401 = 9 := h.digitSum_eq (by norm_num) (by norm_num)
  have h17 : Nat.digitSum 9 401 = 17 :=
    digitSum_eq_of_ofDigits 9 401 17 [5, 8, 4] (by omega) (by decide)
      (by norm_num [Nat.ofDigits]) (by norm_num)
  omega

/-- `60059 = 19 * 29 * 109` is a primary Lucas–Carmichael integer. -/
theorem isPrimaryLucasCarmichael_60059 : IsPrimaryLucasCarmichael 60059 := by
  have hlc : IsLucasCarmichael 60059 := by
    simp only [isLucasCarmichael_iff_primeFactorsList]
    norm_num
  refine ⟨hlc, fun p hp hpm ↦ ?_⟩
  have hfact : 60059 = 19 * (29 * 109) := by norm_num
  rw [hfact] at hpm
  rcases hp.dvd_mul.mp hpm with h19 | h29_109
  · have hp19 : p = 19 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h19
    subst hp19
    exact digitSum_eq_of_ofDigits 21 60061 21 [1, 4, 10, 6] (by omega) (by decide)
      (by norm_num [Nat.ofDigits]) (by norm_num)
  · rcases hp.dvd_mul.mp h29_109 with h29 | h109
    · have hp29 : p = 29 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h29
      subst hp29
      exact digitSum_eq_of_ofDigits 31 60061 31 [14, 15, 0, 2] (by omega) (by decide)
        (by norm_num [Nat.ofDigits]) (by norm_num)
    · have hp109 : p = 109 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h109
      subst hp109
      exact digitSum_eq_of_ofDigits 111 60061 111 [10, 97, 4] (by omega) (by decide)
        (by norm_num [Nat.ofDigits]) (by norm_num)

/-- **Definition 4.2**: the **degree** of a Lucas–Carmichael integer `n`, defined as
`max_{p ∣ n} (Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1)` over the prime factors `p` of `n`. -/
@[expose]
def lucasCarmichaelDegree (n : ℕ) : ℕ :=
  n.primeFactors.sup fun p ↦ (Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1)

/-- Definitional unfolding of `lucasCarmichaelDegree`. -/
lemma lucasCarmichaelDegree_def (n : ℕ) :
    lucasCarmichaelDegree n =
      n.primeFactors.sup fun p ↦ (Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1) :=
  rfl

/-- For any Lucas–Carmichael integer `n`, `n.primeFactors` is nonempty, every prime factor `p`
satisfies exact division `(p + 1) * ((digitSum (p + 2) (n + 2) - 1) / (p + 1)) + 1 =
digitSum (p + 2) (n + 2)`, and `lucasCarmichaelDegree n` is the greatest value over
`n.primeFactors`. -/
theorem IsLucasCarmichael.isGreatest_lucasCarmichaelDegree {n : ℕ} (hn : IsLucasCarmichael n) :
    n.primeFactors.Nonempty ∧
      (∀ p ∈ n.primeFactors,
        (p + 1) * ((Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1)) + 1 =
          Nat.digitSum (p + 2) (n + 2)) ∧
      IsGreatest
        ((fun p ↦ (Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1)) '' (n.primeFactors : Set ℕ))
        (lucasCarmichaelDegree n) := by
  have hne : n.primeFactors.Nonempty := by
    rw [← Finset.card_pos]
    have := hn.three_le_card_primeFactors
    omega
  refine ⟨hne, fun p hp ↦ ?_, ?_⟩
  · rw [Nat.mem_primeFactors] at hp
    have hmod : Nat.digitSum (p + 2) (n + 2) ≡ 1 [MOD (p + 1)] :=
      ((isLucasCarmichael_iff_digitSum hn.one_lt hn.not_prime).mp hn).2 p hp.1 hp.2.1
    have hpos : 1 ≤ Nat.digitSum (p + 2) (n + 2) :=
      (Nat.digitSum_pos_iff (by omega : 2 ≤ p + 2)).mpr (by omega)
    have hdvd : p + 1 ∣ Nat.digitSum (p + 2) (n + 2) - 1 :=
      (Nat.modEq_iff_dvd' hpos).mp hmod.symm
    rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hpos]
  · let f : ℕ → ℕ := fun p ↦ (Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1)
    obtain ⟨p₀, hp₀, hsup⟩ := Finset.exists_mem_eq_sup n.primeFactors hne f
    refine ⟨⟨p₀, hp₀, ?_⟩, ?_⟩
    · rw [lucasCarmichaelDegree_def]
      exact hsup.symm
    · rintro y ⟨p, hp, rfl⟩
      rw [lucasCarmichaelDegree_def]
      exact Finset.le_sup (f := f) hp

/-- Every primary Lucas–Carmichael integer has degree `1`. -/
theorem IsPrimaryLucasCarmichael.lucasCarmichaelDegree_eq_one {n : ℕ}
    (hn : IsPrimaryLucasCarmichael n) : lucasCarmichaelDegree n = 1 := by
  have hne : n.primeFactors.Nonempty := by
    rw [← Finset.card_pos]
    have := hn.isLucasCarmichael.three_le_card_primeFactors
    omega
  have hval : ∀ p ∈ n.primeFactors, (Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1) = 1 := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [hn.digitSum_eq hp.1 hp.2.1, show p + 2 - 1 = p + 1 by omega, Nat.div_self (by omega)]
  rw [lucasCarmichaelDegree_def]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [hval p hp]
  · obtain ⟨p₀, hp₀⟩ := hne
    calc
      1 = (Nat.digitSum (p₀ + 2) (n + 2) - 1) / (p₀ + 1) := (hval p₀ hp₀).symm
      _ ≤ n.primeFactors.sup (fun p ↦ (Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1)) :=
        Finset.le_sup (f := fun p ↦ (Nat.digitSum (p + 2) (n + 2) - 1) / (p + 1)) hp₀

/-- The smallest Lucas–Carmichael integer `399 = 3 * 7 * 19` has degree `2`. -/
theorem lucasCarmichaelDegree_399 : lucasCarmichaelDegree 399 = 2 := by
  have hpf : (399 : ℕ).primeFactors = {3, 7, 19} := by
    have hlist : (399 : ℕ).primeFactorsList = [3, 7, 19] := by simp
    rw [← Nat.toFinset_factors, hlist]
    simp
  have hs3 : Nat.digitSum 5 401 = 5 :=
    digitSum_eq_of_ofDigits 5 401 5 [1, 0, 1, 3] (by omega) (by decide)
      (by norm_num [Nat.ofDigits]) (by norm_num)
  have hs7 : Nat.digitSum 9 401 = 17 :=
    digitSum_eq_of_ofDigits 9 401 17 [5, 8, 4] (by omega) (by decide)
      (by norm_num [Nat.ofDigits]) (by norm_num)
  have hs19 : Nat.digitSum 21 401 = 21 :=
    digitSum_eq_of_ofDigits 21 401 21 [2, 19] (by omega) (by decide)
      (by norm_num [Nat.ofDigits]) (by norm_num)
  rw [lucasCarmichaelDegree_def, hpf]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  norm_num [hs3, hs7, hs19]

/-- The primary Lucas–Carmichael integer `60059 = 19 * 29 * 109` has degree `1`. -/
theorem lucasCarmichaelDegree_60059 : lucasCarmichaelDegree 60059 = 1 :=
  isPrimaryLucasCarmichael_60059.lucasCarmichaelDegree_eq_one

end Papers.arxiv_2311_08012
