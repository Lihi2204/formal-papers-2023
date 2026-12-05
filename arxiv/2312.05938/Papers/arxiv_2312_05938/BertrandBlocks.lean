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

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-!
# Bertrand Prime Blocks for the Literal Converse Counterexample (`main.tex:237-239`)

This module constructs disjoint squarefree blocks $N_m = \prod_{j=0}^{2m+2} p_{m,j}$ of primes
using Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), together with block cutoffs
$X_m = p_{m,2m+2}^{m+1} < p_{m,0}^{m+2}$, Möbius divisor-sum oscillations
$\sum_{1 < d \mid N_m,\, d \le X_m} \mu(d) = -1 + (-1)^{m+1} \binom{2m+2}{m+1}$, and central
binomial growth lower bounds used in `Papers.arxiv-2312.05938.ConverseCounterexample` to disprove
the literal Converse Theorem at `main.tex:237-239`.

## Main declarations

- `blockNum`, `blockCutoff`: the $m$-th squarefree prime-block product $N_m$ and cutoff $X_m$.
- `blockNum_pos`, `two_le_blockNum`, `blockNum_squarefree`, `blockNum_strictMono`,
  `blockNum_coprime_of_ne`: structural properties of the blocks $(N_m)_{m \ge 0}$.
- `one_le_blockCutoff`, `not_dvd_blockNum_of_gt`, `dvd_blockNum_lt_cutoff`,
  `sum_divisors_moebius_le_cutoff`, `sum_divisors_moebius_gt_one`: divisor-cutoff localization and
  oscillating Möbius sums.
- `two_pow_le_central_choose`, `cube_le_two_pow`: binomial lower bounds yielding divergence.
-/

public section

namespace Papers.arxiv_2312_05938

open scoped ArithmeticFunction.Moebius

/-! ### Bertrand Prime Chains and Block Construction -/

section BertrandBlocks

private noncomputable def bertrandStep (n : ℕ) : ℕ :=
  if h : n = 0 then 2 else Classical.choose (Nat.exists_prime_lt_and_le_two_mul n h)

private lemma bertrandStep_prime (n : ℕ) : (bertrandStep n).Prime := by
  by_cases h : n = 0
  · simp [bertrandStep, h, Nat.prime_two]
  · simp only [bertrandStep, dite_eq_right h]
    exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul n h)).1

private lemma lt_bertrandStep {n : ℕ} (hn : n ≠ 0) : n < bertrandStep n := by
  simp only [bertrandStep, dite_eq_right hn]
  exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul n hn)).2.1

private lemma bertrandStep_le_two_mul {n : ℕ} (hn : n ≠ 0) : bertrandStep n ≤ 2 * n := by
  simp only [bertrandStep, dite_eq_right hn]
  exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul n hn)).2.2

private noncomputable def bertrandChain (n : ℕ) : ℕ → ℕ
  | 0 => bertrandStep n
  | k + 1 => bertrandStep (bertrandChain n k)

private lemma bertrandChain_prime (n k : ℕ) : (bertrandChain n k).Prime := by
  cases k with
  | zero => exact bertrandStep_prime n
  | succ k => exact bertrandStep_prime (bertrandChain n k)

private lemma lt_bertrandChain_zero {n : ℕ} (hn : n ≠ 0) : n < bertrandChain n 0 :=
  lt_bertrandStep hn

private lemma bertrandChain_lt_succ (n k : ℕ) :
    bertrandChain n k < bertrandChain n (k + 1) :=
  lt_bertrandStep (bertrandChain_prime n k).ne_zero

private lemma bertrandChain_strictMono (n : ℕ) : StrictMono (bertrandChain n) :=
  strictMono_nat_of_lt_succ (bertrandChain_lt_succ n)

private lemma bertrandChain_le_two_pow_mul (n k : ℕ) :
    bertrandChain n k ≤ 2 ^ k * bertrandChain n 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := bertrandStep_le_two_mul (bertrandChain_prime n k).ne_zero
    calc
      bertrandChain n (k + 1) = bertrandStep (bertrandChain n k) := rfl
      _ ≤ 2 * bertrandChain n k := hstep
      _ ≤ 2 * (2 ^ k * bertrandChain n 0) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * bertrandChain n 0 := by ring

private noncomputable def blockStep (m : ℕ) (prev : ℕ × ℕ) : ℕ × ℕ :=
  let start := max (2 ^ (2 * (m + 1) ^ 2)) (max prev.1 prev.2)
  (∏ j ∈ Finset.range (2 * m + 3), bertrandChain start j,
    (bertrandChain start (2 * m + 2)) ^ (m + 1))

private noncomputable def blockTuple : ℕ → ℕ × ℕ
  | 0 => blockStep 0 (1, 1)
  | m + 1 => blockStep (m + 1) (blockTuple m)

private noncomputable def blockStart : ℕ → ℕ
  | 0 => max (2 ^ (2 * (0 + 1) ^ 2)) (max 1 1)
  | m + 1 => max (2 ^ (2 * (m + 2) ^ 2)) (max (blockTuple m).1 (blockTuple m).2)

private noncomputable def blockPrime (m j : ℕ) : ℕ :=
  bertrandChain (blockStart m) j

/-- The $m$-th squarefree prime block $N_m = \prod_{j=0}^{2m+2} p_{m,j}$. -/
noncomputable def blockNum (m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (2 * m + 3), blockPrime m j

/-- The cutoff $X_m = p_{m,2m+2}^{m+1}$ isolating divisors of $N_m$ with at most $m+1$ prime
factors. -/
noncomputable def blockCutoff (m : ℕ) : ℕ :=
  (blockPrime m (2 * m + 2)) ^ (m + 1)

private lemma blockTuple_eq (m : ℕ) : blockTuple m = (blockNum m, blockCutoff m) := by
  cases m with
  | zero => rfl
  | succ m => rfl

private lemma pow_le_blockStart (m : ℕ) : 2 ^ (2 * (m + 1) ^ 2) ≤ blockStart m := by
  cases m with
  | zero => exact le_max_left _ _
  | succ m =>
    change 2 ^ (2 * (m + 2) ^ 2) ≤
      max (2 ^ (2 * (m + 2) ^ 2)) (max (blockTuple m).1 (blockTuple m).2)
    exact le_max_left _ _

private lemma blockStart_pos (m : ℕ) : 1 ≤ blockStart m := by
  calc
    1 ≤ 2 ^ (2 * (m + 1) ^ 2) := Nat.one_le_two_pow
    _ ≤ blockStart m := pow_le_blockStart m

private lemma blockNum_le_blockStart_succ (m : ℕ) : blockNum m ≤ blockStart (m + 1) := by
  change blockNum m ≤ max (2 ^ (2 * (m + 2) ^ 2)) (max (blockTuple m).1 (blockTuple m).2)
  rw [blockTuple_eq m]
  exact (le_max_left (blockNum m) (blockCutoff m)).trans (le_max_right _ _)

private lemma blockCutoff_le_blockStart_succ (m : ℕ) : blockCutoff m ≤ blockStart (m + 1) := by
  change blockCutoff m ≤ max (2 ^ (2 * (m + 2) ^ 2)) (max (blockTuple m).1 (blockTuple m).2)
  rw [blockTuple_eq m]
  exact (le_max_right (blockNum m) (blockCutoff m)).trans (le_max_right _ _)

private lemma blockPrime_prime (m j : ℕ) : (blockPrime m j).Prime :=
  bertrandChain_prime (blockStart m) j

private lemma blockPrime_strictMono (m : ℕ) : StrictMono (blockPrime m) :=
  bertrandChain_strictMono (blockStart m)

private lemma blockStart_lt_blockPrime_zero (m : ℕ) : blockStart m < blockPrime m 0 :=
  lt_bertrandChain_zero (Nat.ne_of_gt (blockStart_pos m))

private lemma blockPrime_zero_le_cutoff (m : ℕ) : blockPrime m 0 ≤ blockCutoff m := by
  have h0 : blockPrime m 0 ≤ blockPrime m (2 * m + 2) :=
    (blockPrime_strictMono m).monotone (Nat.zero_le _)
  exact h0.trans (Nat.le_self_pow (Nat.succ_ne_zero m) _)

private lemma blockStart_strictMono : StrictMono blockStart := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  exact ((blockStart_lt_blockPrime_zero m).trans_le (blockPrime_zero_le_cutoff m)).trans_le
    (blockCutoff_le_blockStart_succ m)

/-- Every block cutoff satisfies $1 \le X_m$. -/
theorem one_le_blockCutoff (m : ℕ) : 1 ≤ blockCutoff m :=
  (blockPrime_prime m 0).one_lt.le.trans (blockPrime_zero_le_cutoff m)

/-- Every block product $N_m$ is positive. -/
theorem blockNum_pos (m : ℕ) : 0 < blockNum m :=
  Finset.prod_pos fun j _ ↦ (blockPrime_prime m j).pos

/-- Every block product satisfies $2 \le N_m$. -/
theorem two_le_blockNum (m : ℕ) : 2 ≤ blockNum m := by
  have hdvd : blockPrime m 0 ∣ blockNum m :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  exact (blockPrime_prime m 0).two_le.trans (Nat.le_of_dvd (blockNum_pos m) hdvd)

private lemma blockPrime_lt_of_lt {m₁ m₂ j₁ j₂ : ℕ} (hm : m₁ < m₂) (hj₁ : j₁ < 2 * m₁ + 3) :
    blockPrime m₁ j₁ < blockPrime m₂ j₂ := by
  have hfirst : blockPrime m₁ j₁ < blockPrime (m₁ + 1) 0 := by
    have hdvd : blockPrime m₁ j₁ ∣ blockNum m₁ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj₁)
    have hle : blockPrime m₁ j₁ ≤ blockNum m₁ := Nat.le_of_dvd (blockNum_pos m₁) hdvd
    exact (hle.trans (blockNum_le_blockStart_succ m₁)).trans_lt
      (blockStart_lt_blockPrime_zero (m₁ + 1))
  have hle_p : blockPrime (m₁ + 1) 0 ≤ blockPrime m₂ 0 := by
    by_cases heq : m₁ + 1 = m₂
    · subst heq; exact le_rfl
    · have hp0 := (blockPrime_zero_le_cutoff (m₁ + 1)).trans (blockCutoff_le_blockStart_succ _)
      exact (hp0.trans (blockStart_strictMono.monotone (by omega))).trans
        (blockStart_lt_blockPrime_zero m₂).le
  exact (hfirst.trans_le hle_p).trans_le ((blockPrime_strictMono m₂).monotone (Nat.zero_le j₂))

/-- Every block product $N_m$ is squarefree. -/
theorem blockNum_squarefree (m : ℕ) : Squarefree (blockNum m) := by
  have hsq : ∀ k : ℕ, Squarefree (∏ j ∈ Finset.range k, blockPrime m j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hp := blockPrime_prime m k
      have hcop : Nat.Coprime (∏ j ∈ Finset.range k, blockPrime m j) (blockPrime m k) := by
        refine Nat.Coprime.prod_left fun j hj ↦ ?_
        have hlt : blockPrime m j < blockPrime m k :=
          blockPrime_strictMono m (Finset.mem_range.mp hj)
        exact (Nat.coprime_primes (blockPrime_prime m j) hp).mpr (by omega)
      exact (Nat.squarefree_mul hcop).mpr ⟨ih, hp.squarefree⟩
  exact hsq (2 * m + 3)

/-- The sequence $m \mapsto N_m$ is strictly increasing. -/
theorem blockNum_strictMono : StrictMono blockNum := by
  intro m₁ m₂ hm
  have hmid : blockNum m₁ < blockPrime (m₁ + 1) 0 :=
    (blockNum_le_blockStart_succ m₁).trans_lt (blockStart_lt_blockPrime_zero (m₁ + 1))
  have hle_p : blockPrime (m₁ + 1) 0 ≤ blockPrime m₂ 0 := by
    by_cases heq : m₁ + 1 = m₂
    · subst heq; exact le_rfl
    · exact (blockPrime_lt_of_lt (m₁ := m₁ + 1) (m₂ := m₂) (j₁ := 0) (j₂ := 0)
        (by omega) (by omega)).le
  have hdvd : blockPrime m₂ 0 ∣ blockNum m₂ :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  exact (hmid.trans_le hle_p).trans_le (Nat.le_of_dvd (blockNum_pos m₂) hdvd)

/-- Distinct blocks $N_{m_1}$ and $N_{m_2}$ are pairwise coprime. -/
theorem blockNum_coprime_of_ne {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Nat.Coprime (blockNum m₁) (blockNum m₂) := by
  refine Nat.Coprime.prod_left fun j₁ hj₁ ↦ Nat.Coprime.prod_right fun j₂ hj₂ ↦ ?_
  refine (Nat.coprime_primes (blockPrime_prime m₁ j₁) (blockPrime_prime m₂ j₂)).mpr fun heq ↦ ?_
  rcases lt_or_gt_of_ne hne with hm | hm
  · have hlt := blockPrime_lt_of_lt hm (Finset.mem_range.mp hj₁) (j₂ := j₂)
    omega
  · have hlt := blockPrime_lt_of_lt hm (Finset.mem_range.mp hj₂) (j₂ := j₁)
    omega

private lemma blockNum_primeFactors (m : ℕ) :
    (blockNum m).primeFactors = (Finset.range (2 * m + 3)).image (blockPrime m) := by
  have hinj : Set.InjOn (blockPrime m) (Finset.range (2 * m + 3) : Set ℕ) :=
    fun _ _ _ _ h ↦ (blockPrime_strictMono m).injective h
  rw [blockNum, ← Finset.prod_image (f := fun p ↦ p) hinj]
  refine Nat.primeFactors_prod fun p hp ↦ ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact blockPrime_prime m j

private lemma blockNum_primeFactors_card (m : ℕ) : (blockNum m).primeFactors.card = 2 * m + 3 := by
  rw [blockNum_primeFactors,
    Finset.card_image_of_injective _ (blockPrime_strictMono m).injective, Finset.card_range]

private lemma blockCutoff_lt_blockPrime_zero_pow (m : ℕ) :
    blockCutoff m < (blockPrime m 0) ^ (m + 2) := by
  have hlast : blockPrime m (2 * m + 2) ≤ 2 ^ (2 * m + 2) * blockPrime m 0 :=
    bertrandChain_le_two_pow_mul (blockStart m) (2 * m + 2)
  have hpow_le : blockCutoff m ≤ (2 ^ (2 * m + 2) * blockPrime m 0) ^ (m + 1) :=
    Nat.pow_le_pow_left hlast (m + 1)
  have hexp : (2 ^ (2 * m + 2) * blockPrime m 0) ^ (m + 1) =
      2 ^ (2 * (m + 1) ^ 2) * (blockPrime m 0) ^ (m + 1) := by
    rw [mul_pow, ← pow_mul]
    congr 1
    ring_nf
  have hlt_start : 2 ^ (2 * (m + 1) ^ 2) < blockPrime m 0 :=
    (pow_le_blockStart m).trans_lt (blockStart_lt_blockPrime_zero m)
  have hpow_pos : 0 < (blockPrime m 0) ^ (m + 1) :=
    pow_pos (blockPrime_prime m 0).pos (m + 1)
  calc
    blockCutoff m ≤ (2 ^ (2 * m + 2) * blockPrime m 0) ^ (m + 1) := hpow_le
    _ = 2 ^ (2 * (m + 1) ^ 2) * (blockPrime m 0) ^ (m + 1) := hexp
    _ < blockPrime m 0 * (blockPrime m 0) ^ (m + 1) :=
        Nat.mul_lt_mul_of_pos_right hlt_start hpow_pos
    _ = (blockPrime m 0) ^ (m + 2) := by rw [← pow_succ']

private lemma dvd_blockNum_le_cutoff_iff {m d : ℕ} (hd : d ∣ blockNum m) :
    d ≤ blockCutoff m ↔ d.primeFactors.card ≤ m + 1 := by
  have hd_sq : Squarefree d := (blockNum_squarefree m).squarefree_of_dvd hd
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
  have hsub : d.primeFactors ⊆ (blockNum m).primeFactors :=
    Nat.primeFactors_mono hd (blockNum_pos m).ne'
  have hrange : ∀ p ∈ d.primeFactors,
      blockPrime m 0 ≤ p ∧ p ≤ blockPrime m (2 * m + 2) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ : ∃ j ∈ Finset.range (2 * m + 3), blockPrime m j = p := by
      have hp' := hsub hp
      rw [blockNum_primeFactors, Finset.mem_image] at hp'
      exact hp'
    rw [Finset.mem_range] at hj
    exact ⟨(blockPrime_strictMono m).monotone (Nat.zero_le j),
      (blockPrime_strictMono m).monotone (by omega)⟩
  refine ⟨fun hle ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra hgt
    have hge : m + 2 ≤ d.primeFactors.card := by omega
    have hpow_le : (blockPrime m 0) ^ (m + 2) ≤ (blockPrime m 0) ^ d.primeFactors.card :=
      Nat.pow_le_pow_right (blockPrime_prime m 0).pos hge
    have hprod_le : (blockPrime m 0) ^ d.primeFactors.card ≤ d := by
      calc
        (blockPrime m 0) ^ d.primeFactors.card = ∏ _ ∈ d.primeFactors, blockPrime m 0 := by
            rw [Finset.prod_const]
        _ ≤ ∏ p ∈ d.primeFactors, p :=
            Finset.prod_le_prod fun p hp ↦ (hrange p hp).1
        _ = d := hd_prod
    have hlt := (blockCutoff_lt_blockPrime_zero_pow m).trans_le (hpow_le.trans hprod_le)
    omega
  · calc
      d = ∏ p ∈ d.primeFactors, p := hd_prod.symm
      _ ≤ ∏ _ ∈ d.primeFactors, blockPrime m (2 * m + 2) :=
          Finset.prod_le_prod fun p hp ↦ (hrange p hp).2
      _ = (blockPrime m (2 * m + 2)) ^ d.primeFactors.card := by rw [Finset.prod_const]
      _ ≤ (blockPrime m (2 * m + 2)) ^ (m + 1) :=
          Nat.pow_le_pow_right (blockPrime_prime m (2 * m + 2)).pos hcard
      _ = blockCutoff m := rfl

private lemma primeFactors_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    (∏ p ∈ A, p).primeFactors = A :=
  Nat.primeFactors_prod hA

private lemma moebius_prod_primes :
    ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → μ (∏ p ∈ A, p) = (-1 : ℤ) ^ A.card := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert p A hpA ih =>
    intro hprimes
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p A)
    have hA : ∀ q ∈ A, q.Prime := fun q hq ↦ hprimes q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ A, q) :=
      Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp (hA q hq)).mpr (fun h ↦ hpA (h ▸ hq))
    rw [Finset.prod_insert hpA, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, ih hA, Finset.card_insert_of_notMem hpA,
      pow_succ']

private lemma sum_powerset_filter_card_le {α : Type*} (S : Finset α) (k : ℕ) :
    ∑ A ∈ S.powerset.filter (fun A ↦ A.card ≤ k), (-1 : ℤ) ^ A.card =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * ((S.card.choose j : ℕ) : ℤ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
    (fun A hA ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hA).2))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hfilt : (S.powerset.filter (fun A ↦ A.card ≤ k)).filter (fun A ↦ A.card = j) =
      S.powersetCard j := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
      Finset.mem_range] at hj ⊢
    constructor
    · rintro ⟨⟨hAS, _⟩, rfl⟩
      exact ⟨hAS, rfl⟩
    · rintro ⟨hAS, rfl⟩
      exact ⟨⟨hAS, Nat.lt_succ_iff.mp hj⟩, rfl⟩
  rw [hfilt]
  calc
    ∑ A ∈ S.powersetCard j, (-1 : ℤ) ^ A.card
      = ∑ _ ∈ S.powersetCard j, (-1 : ℤ) ^ j := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          rw [(Finset.mem_powersetCard.mp hA).2]
    _ = ((S.powersetCard j).card : ℤ) * (-1 : ℤ) ^ j := by simp
    _ = (-1 : ℤ) ^ j * ((S.card.choose j : ℕ) : ℤ) := by
        rw [Finset.card_powersetCard, mul_comm]

private lemma sum_alt_choose_succ (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (((n + 1).choose j : ℕ) : ℤ) =
      (-1 : ℤ) ^ k * ((n.choose k : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ n k]
    push_cast
    rw [pow_succ]
    ring

/-- Sum of $\mu(d)$ over proper divisors $1 < d \mid N_m$ below $X_m$. -/
theorem sum_divisors_moebius_le_cutoff (m : ℕ) :
    ∑ d ∈ (blockNum m).divisors.filter (fun d ↦ 1 < d ∧ d ≤ blockCutoff m), (μ d : ℤ) =
      (-1 : ℤ) + (-1 : ℤ) ^ (m + 1) * (((2 * m + 2).choose (m + 1) : ℕ) : ℤ) := by
  let S := (blockNum m).primeFactors
  have hS_primes : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hbij :
      ∑ d ∈ (blockNum m).divisors.filter (fun d ↦ d ≤ blockCutoff m), (μ d : ℤ) =
        ∑ A ∈ S.powerset.filter (fun A ↦ A.card ≤ m + 1), (-1 : ℤ) ^ A.card := by
    refine Finset.sum_bij (fun d _ ↦ d.primeFactors) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Nat.primeFactors_mono hd.1.1 (blockNum_pos m).ne', ?_⟩
      exact (dvd_blockNum_le_cutoff_iff hd.1.1).mp hd.2
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have hs₁ := (blockNum_squarefree m).squarefree_of_dvd hd₁.1.1
      have hs₂ := (blockNum_squarefree m).squarefree_of_dvd hd₂.1.1
      calc
        d₁ = ∏ p ∈ d₁.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs₁).symm
        _ = ∏ p ∈ d₂.primeFactors, p := by rw [heq]
        _ = d₂ := Nat.prod_primeFactors_of_squarefree hs₂
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      have hA_primes : ∀ p ∈ A, p.Prime := fun p hp ↦ hS_primes p (hA.1 hp)
      have hdvd : (∏ p ∈ A, p) ∣ blockNum m := by
        calc
          (∏ p ∈ A, p) ∣ ∏ p ∈ S, p := Finset.prod_dvd_prod_of_subset A S (fun p ↦ p) hA.1
          _ = blockNum m := Nat.prod_primeFactors_of_squarefree (blockNum_squarefree m)
      have hpf : (∏ p ∈ A, p).primeFactors = A := primeFactors_prod_primes hA_primes
      have hcut : (∏ p ∈ A, p) ≤ blockCutoff m :=
        (dvd_blockNum_le_cutoff_iff hdvd).mpr (by rw [hpf]; exact hA.2)
      refine ⟨∏ p ∈ A, p, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdvd, (blockNum_pos m).ne'⟩, hcut⟩, hpf⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hsq := (blockNum_squarefree m).squarefree_of_dvd hd.1.1
      have hd_primes : ∀ p ∈ d.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
      rw [← Nat.prod_primeFactors_of_squarefree hsq, moebius_prod_primes _ hd_primes,
        Nat.prod_primeFactors_of_squarefree hsq]
  have htotal :
      ∑ d ∈ (blockNum m).divisors.filter (fun d ↦ d ≤ blockCutoff m), (μ d : ℤ) =
        (-1 : ℤ) ^ (m + 1) * (((2 * m + 2).choose (m + 1) : ℕ) : ℤ) := by
    rw [hbij, sum_powerset_filter_card_le, show S.card = (2 * m + 2) + 1 from
      blockNum_primeFactors_card m, sum_alt_choose_succ (2 * m + 2) (m + 1)]
  have h1_mem : 1 ∈ (blockNum m).divisors.filter (fun d ↦ d ≤ blockCutoff m) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, (blockNum_pos m).ne'⟩, one_le_blockCutoff m⟩
  have hsplit :
      ((blockNum m).divisors.filter (fun d ↦ d ≤ blockCutoff m)).erase 1 =
        (blockNum m).divisors.filter (fun d ↦ 1 < d ∧ d ≤ blockCutoff m) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hne, ⟨hdvd, hpos⟩, hcut⟩
      have hd_pos : 0 < d :=
        Nat.pos_of_ne_zero fun h0 ↦ hpos (by rw [h0, zero_dvd_iff] at hdvd; exact hdvd)
      exact ⟨⟨hdvd, hpos⟩, by omega, hcut⟩
    · rintro ⟨⟨hdvd, hpos⟩, h1, hcut⟩
      exact ⟨by omega, ⟨hdvd, hpos⟩, hcut⟩
  have hsum_erase := Finset.add_sum_erase
    ((blockNum m).divisors.filter (fun d ↦ d ≤ blockCutoff m)) (fun d ↦ (μ d : ℤ)) h1_mem
  rw [hsplit, ArithmeticFunction.moebius_apply_one, htotal] at hsum_erase
  omega

/-- Sum of $\mu(d)$ over all divisors $1 < d \mid N_m$. -/
theorem sum_divisors_moebius_gt_one (m : ℕ) :
    ∑ d ∈ (blockNum m).divisors.filter (fun d ↦ 1 < d), (μ d : ℤ) = -1 := by
  have h0 : ∑ d ∈ (blockNum m).divisors, (μ d : ℤ) = 0 := by
    have h1 : (∑ d ∈ (blockNum m).divisors, μ d : ℤ) = (1 : ArithmeticFunction ℤ) (blockNum m) := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
    have h2 := two_le_blockNum m
    rw [h1, ArithmeticFunction.one_apply, ite_eq_right (by omega)]
  have h1_mem : 1 ∈ (blockNum m).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, (blockNum_pos m).ne'⟩
  have hsplit : (blockNum m).divisors.erase 1 = (blockNum m).divisors.filter (fun d ↦ 1 < d) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hne, hdvd, hpos⟩
      have hd_pos : 0 < d :=
        Nat.pos_of_ne_zero fun h ↦ hpos (by rw [h, zero_dvd_iff] at hdvd; exact hdvd)
      exact ⟨⟨hdvd, hpos⟩, by omega⟩
    · rintro ⟨⟨hdvd, hpos⟩, h1⟩
      exact ⟨by omega, hdvd, hpos⟩
  have hsum_erase := Finset.add_sum_erase (blockNum m).divisors (fun d ↦ (μ d : ℤ)) h1_mem
  rw [hsplit, ArithmeticFunction.moebius_apply_one, h0] at hsum_erase
  omega

/-- Any divisor $1 < d \le X_m$ cannot divide a later block $N_j$ ($m < j$). -/
theorem not_dvd_blockNum_of_gt {m j d : ℕ} (hmj : m < j) (hd1 : 1 < d)
    (hdle : d ≤ blockCutoff m) : ¬ d ∣ blockNum j := by
  intro hdvd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hpj : p ∈ (blockNum j).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdvd, (blockNum_pos j).ne'⟩
  rw [blockNum_primeFactors, Finset.mem_image] at hpj
  obtain ⟨r, _, rfl⟩ := hpj
  have hcut_lt : blockCutoff m < blockPrime j r := by
    have h1 : blockCutoff m < blockPrime (m + 1) 0 :=
      (blockCutoff_le_blockStart_succ m).trans_lt (blockStart_lt_blockPrime_zero (m + 1))
    by_cases heq : m + 1 = j
    · subst heq
      exact h1.trans_le ((blockPrime_strictMono (m + 1)).monotone (Nat.zero_le r))
    · have h2 := blockPrime_lt_of_lt (m₁ := m + 1) (m₂ := j) (j₁ := 0) (j₂ := r)
        (by omega) (by omega)
      exact h1.trans h2
  have hpd_le : blockPrime j r ≤ d := Nat.le_of_dvd (by omega) hpd
  omega

/-- Every divisor of an earlier block $N_j$ ($j < m$) lies below $X_m$. -/
theorem dvd_blockNum_lt_cutoff {j m d : ℕ} (hjm : j < m) (hd : d ∣ blockNum j) :
    d ≤ blockCutoff m := by
  have hd_le : d ≤ blockNum j := Nat.le_of_dvd (blockNum_pos j) hd
  have hstart : blockStart (j + 1) ≤ blockStart m := blockStart_strictMono.monotone (by omega)
  exact hd_le.trans ((blockNum_le_blockStart_succ j).trans
    (hstart.trans ((blockStart_lt_blockPrime_zero m).le.trans (blockPrime_zero_le_cutoff m))))

/-- Lower bound $2^n \le \binom{2n}{n}$. -/
theorem two_pow_le_central_choose (n : ℕ) : 2 ^ n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (2 * (n + 1)).choose (n + 1) =
        (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) := by
      simpa only [show 2 * (n + 1) = (2 * n + 1).succ from by omega] using
        Nat.choose_succ_succ (2 * n + 1) n
    have hsymm : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
      simpa only [show 2 * n + 1 - n = n + 1 from by omega] using
        Nat.choose_symm (by omega : n ≤ 2 * n + 1)
    have hle : (2 * n).choose n ≤ (2 * n + 1).choose n := Nat.choose_le_succ (2 * n) n
    calc
      2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      _ ≤ 2 * (2 * n).choose n := Nat.mul_le_mul_left 2 ih
      _ ≤ 2 * (2 * n + 1).choose n := Nat.mul_le_mul_left 2 hle
      _ = (2 * (n + 1)).choose (n + 1) := by rw [h1, hsymm]; ring

/-- Polynomial vs exponential lower bound $n^3 \le 2^n$ for $n \ge 10$. -/
theorem cube_le_two_pow : ∀ n : ℕ, 10 ≤ n → n ^ 3 ≤ 2 ^ n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hih := ih (by omega)
    have hstep : (k + 1 + 10) ^ 3 ≤ 2 * (k + 10) ^ 3 := by
      calc
        (k + 1 + 10) ^ 3 = k ^ 3 + 33 * k ^ 2 + 363 * k + 1331 := by ring
        _ ≤ 2 * k ^ 3 + 60 * k ^ 2 + 600 * k + 2000 := by gcongr <;> omega
        _ = 2 * (k + 10) ^ 3 := by ring
    calc
      (k + 1 + 10) ^ 3 ≤ 2 * (k + 10) ^ 3 := hstep
      _ ≤ 2 * 2 ^ (k + 10) := Nat.mul_le_mul_left 2 hih
      _ = 2 ^ (k + 1 + 10) := by rw [← pow_succ']

end BertrandBlocks

end Papers.arxiv_2312_05938
