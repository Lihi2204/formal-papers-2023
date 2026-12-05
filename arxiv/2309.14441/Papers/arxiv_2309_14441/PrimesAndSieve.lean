module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, "Revisiting Tree
   Isomorphism: An Algorithmic Bric-à-Brac", arXiv:2309.14441, https://arxiv.org/abs/2309.14441.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2309_14441.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prime Indexing, Fundamental Theorem of Arithmetic, and Algorithm 3 (`NextPrime`)

This module formalizes the number-theoretic ingredients of Section 3 of Florian Ingels,
*"Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac"* (`arXiv:2309.14441`):

- 1-indexed prime numbers `p_n` (`nthPrimeOne`), matching `main.tex:455`, with unconditional
  explicit Chebyshev/Bertrand upper bounds `p_n ≤ (2 / log 2) * n * log n` (`n ≥ 3`) and
  uniform bound `p_n ≤ 4 * n * logPos n` (`n ≥ 1`).
- Prime-multiset injectivity (`multiset_prod_eq_iff_of_prime` and
  `multiset_prod_eq_one_iff_of_prime`), expressing the Fundamental Theorem of Arithmetic bijection
  between multisets of primes and positive integers (`main.tex:398, 408`).
- Computable segmented Sieve of Eratosthenes (`sieveStep`) and Algorithm 3 (`nextPrime`,
  `main.tex:443-453`), with complete correctness proofs and sieve-bound guarantees.

## Main definitions

- `Papers.arxiv_2309_14441.nthPrimeOne`: 1-indexed `n`-th prime `p_n` (`p_1 = 2`, `p_6 = 13`).
- `Papers.arxiv_2309_14441.SieveState`, `Papers.arxiv_2309_14441.SieveState.Valid`,
  `Papers.arxiv_2309_14441.initSieveState`: state of the segmented sieve (`N_sieve`, `P`).
- `Papers.arxiv_2309_14441.sieveStep`, `Papers.arxiv_2309_14441.nextPrime`: computable
  segmented Sieve of Eratosthenes and Algorithm 3 (`NextPrime`, `main.tex:443-453`).
- `Papers.arxiv_2309_14441.sieveCost`: segmented sieve cost `N * logPos (logPos N)`.

## Main results

- `Papers.arxiv_2309_14441.nthPrimeOne_le_mul_log`: explicit universal bound
  `p_n ≤ (2 / log 2) * n * log n` for all `n ≥ 3`.
- `Papers.arxiv_2309_14441.nthPrimeOne_le_four_mul_logPos`: uniform bound
  `p_n ≤ 4 * n * logPos n` for all `n ≥ 1`.
- `Papers.arxiv_2309_14441.multiset_prod_eq_iff_of_prime`: two multisets of primes have equal
  product iff they are equal.
- `Papers.arxiv_2309_14441.nextPrime_spec`: Algorithm 3 preserves `SieveState.Valid`, outputs
  the exact next prime `p_{k+1}`, and keeps `N_sieve ≤ max st.nSieve (2 * p_{k+1})`.
-/

public section

namespace Papers.arxiv_2309_14441

/-! ### 1. 1-Indexed Primes `p_n` and Unconditional Upper Bounds -/

section NthPrime

/-- The 1-indexed `n`-th prime number `p_n` (`p_1 = 2, p_2 = 3, p_3 = 5, ...`), matching
`main.tex:455`. For `n = 0`, defaults to `2`. -/
noncomputable def nthPrimeOne (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- `p_1 = 2`. -/
@[simp]
theorem nthPrimeOne_one : nthPrimeOne 1 = 2 := by
  simp [nthPrimeOne, Nat.nth_prime_zero_eq_two]

/-- `p_2 = 3`. -/
@[simp]
theorem nthPrimeOne_two : nthPrimeOne 2 = 3 := by
  simp [nthPrimeOne, Nat.nth_prime_one_eq_three]

/-- `p_3 = 5`. -/
@[simp]
theorem nthPrimeOne_three : nthPrimeOne 3 = 5 := by
  simp [nthPrimeOne, Nat.nth_prime_two_eq_five]

/-- `p_4 = 7`. -/
@[simp]
theorem nthPrimeOne_four : nthPrimeOne 4 = 7 := by
  simp [nthPrimeOne, Nat.nth_prime_three_eq_seven]

/-- `p_5 = 11`. -/
@[simp]
theorem nthPrimeOne_five : nthPrimeOne 5 = 11 := by
  simp [nthPrimeOne, Nat.nth_prime_four_eq_eleven]

/-- Every `nthPrimeOne n` is prime. -/
theorem prime_nthPrimeOne (n : ℕ) : (nthPrimeOne n).Prime :=
  Nat.prime_nth_prime (n - 1)

/-- `2 ≤ nthPrimeOne n` for every `n`. -/
theorem two_le_nthPrimeOne (n : ℕ) : 2 ≤ nthPrimeOne n :=
  (prime_nthPrimeOne n).two_le

/-- `nthPrimeOne` is strictly increasing on `n ≥ 1`. -/
theorem nthPrimeOne_lt_nthPrimeOne {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    nthPrimeOne m < nthPrimeOne n :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- `nthPrimeOne` is monotone on `n ≥ 1`. -/
theorem nthPrimeOne_le_nthPrimeOne {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    nthPrimeOne m ≤ nthPrimeOne n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (nthPrimeOne_lt_nthPrimeOne hm hlt).le

/-- `π(p_n) = n` for all `n ≥ 1`. -/
theorem primeCounting_nthPrimeOne {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting (nthPrimeOne n) = n := by
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
  have h1 : Nat.primeCounting (Nat.nth Nat.Prime (n - 1)) =
      Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) := rfl
  unfold nthPrimeOne
  rw [h1, Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  simp only [hp, ↓reduceIte]
  omega

/-- For `n ≥ 1`, `n + 1 ≤ p_n`. -/
theorem succ_le_nthPrimeOne {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ nthPrimeOne n := by
  have h := Nat.add_two_le_nth_prime (n - 1)
  change (n - 1) + 2 ≤ nthPrimeOne n at h
  omega

/-- By Bertrand's postulate, `p_{n+1} ≤ 2 * p_n` for every `n ≥ 1`. -/
theorem nthPrimeOne_succ_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    nthPrimeOne (n + 1) ≤ 2 * nthPrimeOne n := by
  have hp_pos : nthPrimeOne n ≠ 0 := (prime_nthPrimeOne n).ne_zero
  obtain ⟨q, hq_prime, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrimeOne n) hp_pos
  have hcount_lt : Nat.primeCounting (nthPrimeOne n) < Nat.primeCounting q := by
    have h1 : Nat.primeCounting (nthPrimeOne n) = Nat.count Nat.Prime (nthPrimeOne n + 1) := rfl
    have h2 : Nat.primeCounting q = Nat.count Nat.Prime (q + 1) := rfl
    rw [h1, h2]
    have hstep : Nat.count Nat.Prime (nthPrimeOne n + 1) ≤ Nat.count Nat.Prime q :=
      Nat.count_monotone Nat.Prime (by omega)
    have hsucc : Nat.count Nat.Prime (q + 1) = Nat.count Nat.Prime q + 1 := by
      rw [Nat.count_succ]
      simp only [hq_prime, ↓reduceIte]
    omega
  rw [primeCounting_nthPrimeOne hn] at hcount_lt
  have hge : n ≤ Nat.count Nat.Prime q := by
    have h2 : Nat.primeCounting q = Nat.count Nat.Prime (q + 1) := rfl
    rw [h2, Nat.count_succ] at hcount_lt
    simp only [hq_prime, ↓reduceIte] at hcount_lt
    omega
  have hle_q : nthPrimeOne (n + 1) ≤ q := by
    change Nat.nth Nat.Prime n ≤ q
    by_contra hgt
    push Not at hgt
    have hcnt : Nat.count Nat.Prime q ≤ n := by
      have := Nat.count_monotone Nat.Prime hgt.le
      rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at this
      exact this
    have hq_eq : q = Nat.nth Nat.Prime n := by
      have h1 : Nat.count Nat.Prime q = n := le_antisymm hcnt hge
      have hnth := Nat.nth_count hq_prime
      rw [h1] at hnth
      exact hnth.symm
    omega
  exact hle_q.trans hle

/-- Exponential bound `p_n ≤ 2 ^ n` for all `n ≥ 1`, proved by induction via Bertrand's postulate.
-/
theorem nthPrimeOne_le_two_pow {n : ℕ} (hn : 1 ≤ n) : nthPrimeOne n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc nthPrimeOne (k + 1) ≤ 2 * nthPrimeOne k := nthPrimeOne_succ_le_two_mul hk
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 (ih hk)
        _ = 2 ^ (k + 1) := by ring

/-- Quadratic bound `p_n ≤ n ^ 2` for all `n ≥ 3`, derived from Chebyshev's lower bound on `π(x)`
combined with `p_n ≤ 2 ^ n`. -/
theorem nthPrimeOne_le_sq {n : ℕ} (hn : 3 ≤ n) : nthPrimeOne n ≤ n ^ 2 := by
  have hp4 : 4 ≤ nthPrimeOne n := by
    have h3 : nthPrimeOne 3 ≤ nthPrimeOne n := nthPrimeOne_le_nthPrimeOne (by omega) hn
    rw [nthPrimeOne_three] at h3
    omega
  have hcheb := Chebyshev.pi_ge_of_four_le hp4
  rw [primeCounting_nthPrimeOne (by omega)] at hcheb
  have hlogp_pos : (0 : ℝ) < Real.log (nthPrimeOne n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < nthPrimeOne n))
  have hmul : (nthPrimeOne n : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (nthPrimeOne n : ℝ) :=
    (div_le_iff₀ hlogp_pos).mp hcheb
  have hpow : (nthPrimeOne n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast nthPrimeOne_le_two_pow (by omega)
  have hlog_le : Real.log (nthPrimeOne n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < nthPrimeOne n)) hpow
    simpa [Real.log_pow] using this
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hreal : (nthPrimeOne n : ℝ) * Real.log 2 ≤ ((n : ℝ) ^ 2) * Real.log 2 := by
    calc (nthPrimeOne n : ℝ) * Real.log 2
        ≤ (n : ℝ) * Real.log (nthPrimeOne n : ℝ) := hmul
      _ ≤ (n : ℝ) * ((n : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n)
      _ = ((n : ℝ) ^ 2) * Real.log 2 := by ring
  have hle_real : (nthPrimeOne n : ℝ) ≤ (n : ℝ) ^ 2 := le_of_mul_le_mul_right hreal hlog2_pos
  exact_mod_cast hle_real

/-- Explicit unconditional upper bound `p_n ≤ (2 / log 2) * n * log n` for all `n ≥ 3`, obtained
by bootstrapping `p_n ≤ n ^ 2` into Chebyshev's inequality `p_n * log 2 / log p_n ≤ π(p_n) = n`. -/
theorem nthPrimeOne_le_mul_log {n : ℕ} (hn : 3 ≤ n) :
    (nthPrimeOne n : ℝ) ≤ (2 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) := by
  have hp4 : 4 ≤ nthPrimeOne n := by
    have h3 : nthPrimeOne 3 ≤ nthPrimeOne n := nthPrimeOne_le_nthPrimeOne (by omega) hn
    rw [nthPrimeOne_three] at h3
    omega
  have hcheb := Chebyshev.pi_ge_of_four_le hp4
  rw [primeCounting_nthPrimeOne (by omega)] at hcheb
  have hlogp_pos : (0 : ℝ) < Real.log (nthPrimeOne n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < nthPrimeOne n))
  have hmul : (nthPrimeOne n : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (nthPrimeOne n : ℝ) :=
    (div_le_iff₀ hlogp_pos).mp hcheb
  have hsq : (nthPrimeOne n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast nthPrimeOne_le_sq hn
  have hlog_le : Real.log (nthPrimeOne n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < nthPrimeOne n)) hsq
    simpa [Real.log_pow] using this
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (nthPrimeOne n : ℝ) * Real.log 2 ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
    calc (nthPrimeOne n : ℝ) * Real.log 2
        ≤ (n : ℝ) * Real.log (nthPrimeOne n : ℝ) := hmul
      _ ≤ (n : ℝ) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) * Real.log (n : ℝ) := by ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  linarith

/-- Uniform unconditional upper bound `p_n ≤ 4 * n * logPos n` for all `n ≥ 1`. -/
theorem nthPrimeOne_le_four_mul_logPos {n : ℕ} (hn : 1 ≤ n) :
    (nthPrimeOne n : ℝ) ≤ 4 * (n : ℝ) * logPos (n : ℝ) := by
  rcases lt_or_ge n 3 with hlt | hge
  · interval_cases n
    · rw [nthPrimeOne_one]; norm_num; linarith [one_le_logPos (1 : ℝ)]
    · rw [nthPrimeOne_two]; norm_num; linarith [one_le_logPos (2 : ℝ)]
  · have h := nthPrimeOne_le_mul_log hge
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hcoeff : 2 / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      linarith
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc (nthPrimeOne n : ℝ)
        ≤ (2 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) := h
      _ ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by
          gcongr
      _ ≤ 4 * (n : ℝ) * logPos (n : ℝ) := by
          gcongr
          exact log_le_logPos _

end NthPrime

/-! ### 2. Fundamental Theorem of Arithmetic for Prime Multisets (`main.tex:398, 408`) -/

section PrimeMultisetFTA

/-- Fundamental Theorem of Arithmetic for prime multisets: two multisets of prime numbers have
the same product if and only if they are identical. -/
theorem multiset_prod_eq_iff_of_prime {m₁ m₂ : Multiset ℕ}
    (h₁ : ∀ p ∈ m₁, p.Prime) (h₂ : ∀ p ∈ m₂, p.Prime) :
    m₁.prod = m₂.prod ↔ m₁ = m₂ := by
  constructor
  · intro heq
    have hfact_count : ∀ (m : Multiset ℕ), (∀ p ∈ m, p.Prime) → ∀ q : ℕ,
        m.prod.factorization q = m.count q := by
      intro m hm q
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha : a.Prime := hm a (Multiset.mem_cons_self a s)
        have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hm p (Multiset.mem_cons_of_mem hp)
        have hs_ne : s.prod ≠ 0 := by
          intro h0
          rw [Multiset.prod_eq_zero_iff] at h0
          exact (hs 0 h0).ne_zero rfl
        rw [Multiset.prod_cons, Nat.factorization_mul ha.ne_zero hs_ne, Finsupp.add_apply,
          ha.factorization, Finsupp.single_apply, ih hs, Multiset.count_cons]
        by_cases hqa : a = q
        · subst hqa; simp [add_comm]
        · simp [hqa, Ne.symm hqa]
    ext q
    rw [← hfact_count m₁ h₁ q, ← hfact_count m₂ h₂ q, heq]
  · intro h
    rw [h]

/-- A product of prime numbers equals `1` if and only if the multiset is empty. -/
theorem multiset_prod_eq_one_iff_of_prime {m : Multiset ℕ} (hm : ∀ p ∈ m, p.Prime) :
    m.prod = 1 ↔ m = 0 := by
  simpa using multiset_prod_eq_iff_of_prime (m₁ := m) (m₂ := 0) hm (by simp)

end PrimeMultisetFTA

/-! ### 3. Algorithm 3: Segmented Sieve of Eratosthenes & `NextPrime` (`main.tex:443-460`) -/

section SegmentedSieve

/-- State of the segmented Sieve of Eratosthenes maintained across Algorithm 2 (`PrimesAHU`):
`nSieve` is the largest integer sieved so far, and `primes` is the ascending list of all primes
`≤ nSieve`. -/
@[ext]
structure SieveState where
  /-- Largest integer sieved so far (`N_sieve`). -/
  nSieve : ℕ
  /-- Ascending list `P` of all primes `≤ nSieve`. -/
  primes : List ℕ
  deriving DecidableEq

/-- Validity invariant of a `SieveState` (`main.tex:446`): `16 ≤ nSieve`, `primes` is strictly
increasing, and `primes` contains precisely the primes `≤ nSieve` (which forces `length ≥ 6`). -/
structure SieveState.Valid (st : SieveState) : Prop where
  /-- Lower bound `16 ≤ N_sieve` (ensuring `length(P) ≥ 6` and `√(2 N_sieve) ≤ N_sieve`). -/
  sixteen_le : 16 ≤ st.nSieve
  /-- `P` is strictly increasing. -/
  pairwise_lt : st.primes.Pairwise (· < ·)
  /-- `P` contains exactly all primes `≤ N_sieve`. -/
  mem_iff : ∀ q : ℕ, q ∈ st.primes ↔ q.Prime ∧ q ≤ st.nSieve

/-- Initial sieve state from line 4 of Algorithm 2 (`main.tex:423`):
`P = [2, 3, 5, 7, 11, 13]` and `N_sieve = 16`. -/
def initSieveState : SieveState :=
  ⟨16, [2, 3, 5, 7, 11, 13]⟩

/-- The initial sieve limit `initSieveState.nSieve` equals `16`. -/
@[simp]
theorem initSieveState_nSieve : initSieveState.nSieve = 16 := by rfl

/-- `initSieveState` satisfies `SieveState.Valid`. -/
theorem initSieveState_valid : initSieveState.Valid where
  sixteen_le := le_rfl
  pairwise_lt := by decide
  mem_iff q := by
    constructor
    · intro hq
      simp only [initSieveState, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨hprime, hle⟩
      have : q ≤ 16 := hle
      interval_cases q <;> first | decide | (exfalso; revert hprime; decide)

/-- Any valid `SieveState` has `6 ≤ st.primes.length` (`main.tex:446`). -/
theorem SieveState.Valid.six_le_length {st : SieveState} (h : st.Valid) :
    6 ≤ st.primes.length := by
  have hsub : [2, 3, 5, 7, 11, 13].Subset st.primes := by
    intro q hq
    rw [h.mem_iff]
    have h0 := (initSieveState_valid.mem_iff q).mp hq
    exact ⟨h0.1, h0.2.trans h.sixteen_le⟩
  have hnd : ([2, 3, 5, 7, 11, 13] : List ℕ).Nodup := by decide
  have hcard : ([2, 3, 5, 7, 11, 13] : List ℕ).toFinset.card ≤ st.primes.toFinset.card :=
    Finset.card_le_card (fun q hq ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hq)))
  have hlen1 : ([2, 3, 5, 7, 11, 13] : List ℕ).toFinset.card = 6 := by decide
  have hlen2 : st.primes.toFinset.card ≤ st.primes.length := List.toFinset_card_le st.primes
  omega

/-- For a valid `SieveState`, `st.primes[i]` is the `(i + 1)`-th prime `nthPrimeOne (i + 1)`. -/
theorem SieveState.Valid.getElem_eq_nthPrimeOne {st : SieveState} (h : st.Valid)
    (i : ℕ) (hi : i < st.primes.length) :
    st.primes[i] = nthPrimeOne (i + 1) := by
  have hp : (st.primes[i]).Prime := (h.mem_iff _).mp (List.getElem_mem hi) |>.1
  have hcnt : Nat.count Nat.Prime st.primes[i] = i := by
    have hlt_iff : ∀ q : ℕ, q < st.primes[i] ∧ q.Prime ↔ ∃ j : Fin st.primes.length,
        j.1 < i ∧ st.primes[j.1] = q := by
      intro q
      constructor
      · rintro ⟨hqlt, hqprime⟩
        have hqle : q ≤ st.nSieve := hqlt.le.trans ((h.mem_iff _).mp (List.getElem_mem hi)).2
        have hqmem : q ∈ st.primes := (h.mem_iff q).mpr ⟨hqprime, hqle⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqmem
        refine ⟨⟨j, hj⟩, ?_, rfl⟩
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact lt_irrefl _ hqlt
        · exact lt_asymm hqlt (List.pairwise_iff_getElem.mp h.pairwise_lt i j hi hj hgt)
      · rintro ⟨⟨j, hj⟩, hji, rfl⟩
        exact ⟨List.pairwise_iff_getElem.mp h.pairwise_lt j i hj hi hji,
          ((h.mem_iff _).mp (List.getElem_mem hj)).1⟩
    rw [Nat.count_eq_card_filter_range]
    have hbij : ((Finset.range st.primes[i]).filter Nat.Prime) =
        (Finset.range i).image (fun j ↦ st.primes.getD j 0) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      rw [hlt_iff]
      constructor
      · rintro ⟨⟨j, hj⟩, hji, rfl⟩
        exact ⟨j, hji, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]⟩
      · rintro ⟨j, hji, rfl⟩
        have hj : j < st.primes.length := lt_trans hji hi
        exact ⟨⟨j, hj⟩, hji, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]⟩
    rw [hbij, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha' : a < i := Finset.mem_range.mp ha
      have hb' : b < i := Finset.mem_range.mp hb
      have hal : a < st.primes.length := lt_trans ha' hi
      have hbl : b < st.primes.length := lt_trans hb' hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hal,
        List.getElem?_eq_getElem hbl, Option.getD_some] at hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (ne_of_lt (List.pairwise_iff_getElem.mp h.pairwise_lt a b hal hbl hlt))
      · rfl
      · exact absurd hab (ne_of_gt (List.pairwise_iff_getElem.mp h.pairwise_lt b a hbl hal hgt))
  rw [nthPrimeOne, Nat.add_sub_cancel]
  have hnth := Nat.nth_count hp
  rw [hcnt] at hnth
  exact hnth.symm

/-- Segmented Sieve of Eratosthenes helper: returns all integers in `(nSieve, nNext]` not
divisible by any prime `q ∈ P` with `q * q ≤ m`. -/
def sieveSegment (nSieve : ℕ) (P : List ℕ) (nNext : ℕ) : List ℕ :=
  (List.range' (nSieve + 1) (nNext - nSieve)).filter fun m ↦
    P.all fun q ↦ decide (m < q * q ∨ ¬ q ∣ m)

/-- One segmented sieve extension step (`SieveOfEratosthenes`, `main.tex:448`): resumes the sieve
from `st.nSieve + 1` to `2 * st.nSieve` without overlap. -/
def sieveStep (st : SieveState) : SieveState :=
  let nNext := 2 * st.nSieve
  ⟨nNext, st.primes ++ sieveSegment st.nSieve st.primes nNext⟩

/-- Correctness of `sieveStep`: preserves `SieveState.Valid` and strictly increases `primes.length`
(at least one new prime is added, `main.tex:449`). -/
theorem sieveStep_valid {st : SieveState} (h : st.Valid) :
    (sieveStep st).Valid ∧ st.primes.length < (sieveStep st).primes.length := by
  have hseg_mem : ∀ m : ℕ, m ∈ sieveSegment st.nSieve st.primes (2 * st.nSieve) ↔
      m.Prime ∧ st.nSieve < m ∧ m ≤ 2 * st.nSieve := by
    intro m
    simp only [sieveSegment, List.mem_filter, List.mem_range', List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hall⟩
      simp only [one_mul] at hall ⊢
      have hlo : st.nSieve < st.nSieve + 1 + k := by omega
      have hhi : st.nSieve + 1 + k ≤ 2 * st.nSieve := by omega
      refine ⟨?_, hlo, hhi⟩
      rw [Nat.prime_def_lt']
      refine ⟨by have := h.sixteen_le; omega, fun d hd2 hdlt hdvd ↦ ?_⟩
      -- Every nontrivial divisor implies the smallest prime factor `q = minFac` satisfies
      -- `q^2 ≤ m`.
      set q := (st.nSieve + 1 + k).minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by have := h.sixteen_le; omega)
      have hq_dvd : q ∣ st.nSieve + 1 + k := Nat.minFac_dvd _
      have hq_sq : q * q ≤ st.nSieve + 1 + k := by
        have hcomp : ¬ (st.nSieve + 1 + k).Prime := by
          intro hpr
          rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
        simpa only [sq] using Nat.minFac_sq_le_self (by omega) hcomp
      have hq_le_n : q ≤ st.nSieve := by
        have hsq : q * q ≤ st.nSieve * st.nSieve := by
          have := h.sixteen_le
          nlinarith
        nlinarith
      have hq_mem : q ∈ st.primes := (h.mem_iff q).mpr ⟨hq_prime, hq_le_n⟩
      rcases hall q hq_mem with hlt | hndvd
      · omega
      · exact hndvd hq_dvd
    · rintro ⟨hprime, hlo, hhi⟩
      refine ⟨⟨m - (st.nSieve + 1), by omega, by omega⟩, fun q hq ↦ ?_⟩
      have hq_spec := (h.mem_iff q).mp hq
      right
      intro hdvd
      rcases hprime.eq_one_or_self_of_dvd q hdvd with h1 | hself
      · exact hq_spec.1.ne_one h1
      · omega
  have hseg_pw : (sieveSegment st.nSieve st.primes (2 * st.nSieve)).Pairwise (· < ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range', one_mul]
    omega
  have hvalid : (sieveStep st).Valid := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [sieveStep]; have := h.sixteen_le; omega
    · rw [sieveStep, List.pairwise_append]
      refine ⟨h.pairwise_lt, hseg_pw, fun a ha b hb ↦ ?_⟩
      have ha' := ((h.mem_iff a).mp ha).2
      have hb' := ((hseg_mem b).mp hb).2.1
      omega
    · intro q
      simp only [sieveStep, List.mem_append, h.mem_iff, hseg_mem]
      constructor
      · rintro (⟨hp, hle⟩ | ⟨hp, _, hle⟩)
        · exact ⟨hp, by omega⟩
        · exact ⟨hp, hle⟩
      · rintro ⟨hp, hle⟩
        rcases le_or_gt q st.nSieve with hle' | hgt'
        · exact Or.inl ⟨hp, hle'⟩
        · exact Or.inr ⟨hp, hgt', hle⟩
  refine ⟨hvalid, ?_⟩
  simp only [sieveStep, List.length_append]
  have hne : st.nSieve ≠ 0 := by have := h.sixteen_le; omega
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul st.nSieve hne
  have hq_mem : q ∈ sieveSegment st.nSieve st.primes (2 * st.nSieve) :=
    (hseg_mem q).mpr ⟨hq_prime, hq_gt, hq_le⟩
  have hpos : 0 < (sieveSegment st.nSieve st.primes (2 * st.nSieve)).length :=
    List.length_pos_of_mem hq_mem
  omega

/-- Find the element immediately following `p` in a list `L` (returning `0` if absent or last). -/
def nextAfter : List ℕ → ℕ → ℕ
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: rest, p => if a = p then b else nextAfter (b :: rest) p

private theorem nextAfter_getElem {L : List ℕ} (hnd : L.Nodup) (i : ℕ)
    (hi : i + 1 < L.length) : nextAfter L L[i] = L[i + 1] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b rest =>
      cases i with
      | zero => simp [nextAfter]
      | succ k =>
        simp only [List.getElem_cons_succ, nextAfter]
        have hk : k < (b :: rest).length := by simp at hi ⊢; omega
        have hne : a ≠ (b :: rest)[k]'hk := by
          have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
          intro heq
          exact ha_not (heq ▸ List.getElem_mem hk)
        simp only [hne, ↓reduceIte]
        exact ih (List.nodup_cons.mp hnd).2 k (by simp at hi ⊢; omega)

/-- Algorithm 3 (`NextPrime`, `main.tex:443-453`): given a valid `SieveState` and a prime `p ∈ P`,
extends the segmented sieve if `p` is the last element of `P`, and returns the updated state along
with the next prime `p'` after `p` in `P`. -/
def nextPrime (st : SieveState) (p : ℕ) : SieveState × ℕ :=
  let st' := if st.primes.getLast? = some p then sieveStep st else st
  (st', nextAfter st'.primes p)

/-- Complete correctness specification of Algorithm 3 (`nextPrime`, `main.tex:443-453`):
given a valid sieve state containing `p = p_k` (`k ≥ 1`), `nextPrime` returns a valid state
`st'` and the exact next prime `p_{k+1} ∈ st'.primes`, while keeping
`st'.nSieve ≤ max st.nSieve (2 * p_{k+1})`. -/
theorem nextPrime_spec {st : SieveState} (h : st.Valid) {k : ℕ} (hk : 1 ≤ k)
    (hp : nthPrimeOne k ∈ st.primes) :
    let res := nextPrime st (nthPrimeOne k)
    res.1.Valid ∧ res.2 = nthPrimeOne (k + 1) ∧ res.2 ∈ res.1.primes ∧
      res.1.nSieve ≤ max st.nSieve (2 * nthPrimeOne (k + 1)) := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
  have hi_eq : i + 1 = k := by
    have h1 := h.getElem_eq_nthPrimeOne i hi
    rw [hget] at h1
    rcases lt_trichotomy (i + 1) k with hlt | heq | hgt
    · exact absurd h1 (ne_of_gt (nthPrimeOne_lt_nthPrimeOne (by omega) hlt))
    · exact heq
    · exact absurd h1 (ne_of_lt (nthPrimeOne_lt_nthPrimeOne hk hgt))
  dsimp only [nextPrime]
  split_ifs with hlast
  · obtain ⟨hvalid', hlen'⟩ := sieveStep_valid h
    have hhi' : i + 1 < (sieveStep st).primes.length := by omega
    have hget_i' : (sieveStep st).primes[i] = nthPrimeOne k := by
      rw [hvalid'.getElem_eq_nthPrimeOne i (by omega), hi_eq]
    have hget_succ' : (sieveStep st).primes[i + 1] = nthPrimeOne (k + 1) := by
      rw [hvalid'.getElem_eq_nthPrimeOne (i + 1) hhi', hi_eq]
    have hnd' : (sieveStep st).primes.Nodup :=
      hvalid'.pairwise_lt.imp fun hlt ↦ ne_of_lt hlt
    have hna : nextAfter (sieveStep st).primes (nthPrimeOne k) = nthPrimeOne (k + 1) := by
      rw [← hget_i', nextAfter_getElem hnd' i hhi', hget_succ']
    -- Also `st.nSieve < nthPrimeOne (k + 1)` since `nthPrimeOne k` is the last prime ≤ st.nSieve.
    have hlt_nSieve : st.nSieve < nthPrimeOne (k + 1) := by
      by_contra hle
      push Not at hle
      have hmem_succ : nthPrimeOne (k + 1) ∈ st.primes :=
        (h.mem_iff _).mpr ⟨prime_nthPrimeOne _, hle⟩
      have hne_nil : st.primes ≠ [] := List.ne_nil_of_mem hp
      have hlast_eq : st.primes.getLast hne_nil = nthPrimeOne k := by
        rw [List.getLast?_eq_some_getLast hne_nil] at hlast
        exact Option.some.inj hlast
      have hle_last : nthPrimeOne (k + 1) ≤ st.primes.getLast hne_nil := by
        obtain ⟨j, hj, hjget⟩ := List.getElem_of_mem hmem_succ
        have hjle : j ≤ st.primes.length - 1 := by omega
        rw [List.getLast_eq_getElem]
        rcases eq_or_lt_of_le hjle with rfl | hjlt
        · exact hjget.ge
        · exact hjget ▸ (List.pairwise_iff_getElem.mp h.pairwise_lt j (st.primes.length - 1)
            hj (by omega) hjlt).le
      rw [hlast_eq] at hle_last
      exact absurd hle_last (not_le_of_gt (nthPrimeOne_lt_nthPrimeOne hk (by omega)))
    refine ⟨hvalid', hna, hna ▸ hget_succ' ▸ List.getElem_mem hhi', ?_⟩
    simp only [sieveStep]
    exact le_max_of_le_right (by omega)
  · have hne_nil : st.primes ≠ [] := List.ne_nil_of_mem hp
    have hhi : i + 1 < st.primes.length := by
      by_contra hge
      have hi_last : i = st.primes.length - 1 := by omega
      apply hlast
      have hlast_eq : st.primes[st.primes.length - 1]'(by omega) = nthPrimeOne k := by
        have : st.primes[st.primes.length - 1]'(by omega) = st.primes[i]'hi := by congr 1; omega
        rw [this, hget]
      rw [List.getLast?_eq_some_getLast hne_nil, List.getLast_eq_getElem, hlast_eq]
    have hget_succ : st.primes[i + 1] = nthPrimeOne (k + 1) := by
      rw [h.getElem_eq_nthPrimeOne (i + 1) hhi, hi_eq]
    have hnd : st.primes.Nodup := h.pairwise_lt.imp fun hlt ↦ ne_of_lt hlt
    have hna : nextAfter st.primes (nthPrimeOne k) = nthPrimeOne (k + 1) := by
      rw [← hget, nextAfter_getElem hnd i hhi, hget_succ]
    exact ⟨h, hna, hna ▸ hget_succ ▸ List.getElem_mem hhi, le_max_left _ _⟩

/-- Segmented Sieve of Eratosthenes complexity `O(N log log N)` up to integer `N`
(`main.tex:460, 476`), using `logPos` so the cost is well-defined and monotone for all `N`. -/
noncomputable def sieveCost (N : ℕ) : ℝ :=
  (N : ℝ) * logPos (logPos (N : ℝ))

/-- Semantic API lemma: `sieveCost N = N * logPos (logPos N)`. -/
theorem sieveCost_eq (N : ℕ) : sieveCost N = (N : ℝ) * logPos (logPos (N : ℝ)) := by rfl

/-- `sieveCost` is nonnegative. -/
theorem sieveCost_nonneg (N : ℕ) : 0 ≤ sieveCost N := by
  unfold sieveCost
  exact mul_nonneg (Nat.cast_nonneg _) (logPos_pos _).le

/-- `sieveCost` is monotone in `N`. -/
@[gcongr]
theorem sieveCost_mono {M N : ℕ} (h : M ≤ N) : sieveCost M ≤ sieveCost N := by
  unfold sieveCost
  exact mul_le_mul (Nat.cast_le.mpr h)
    (logPos_le_logPos (logPos_pos _) (logPos_nat_mono h))
    (logPos_pos _).le (Nat.cast_nonneg _)

end SegmentedSieve

end Papers.arxiv_2309_14441
