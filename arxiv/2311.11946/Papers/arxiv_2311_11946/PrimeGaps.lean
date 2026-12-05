module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "On a Special Case of
   Dirichlet's Theorem", arXiv:2311.11946 (v1), https://arxiv.org/abs/2311.11946v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11946.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Prime Gap Limit Inferior Bounds and Two-Class Pigeonhole Argument

This module formalizes the prime-gap limit inferior properties and the elementary pigeonhole plus
bounded-gap argument from Section 2 of Jhixon Macías, *On a Special Case of Dirichlet's Theorem*
(`arXiv:2311.11946v1`, `main.tex:96, 117–127`):

* `two_le_primeGapLiminf`: $2 \le s := \liminf_{n \to \infty} (p_{n+1} - p_n)$, because consecutive
  primes $p_n < p_{n+1}$ for $n \ge 2$ are both odd and hence satisfy $p_{n+1} - p_n \ge 2$.
* `frequently_primeGap_lt_of_primeGapLiminf_lt`: if $s < k$ in `ℕ∞`, then $p_{n+1} - p_n < k$
  holds for infinitely many $n$.
* `primeGapLiminf_le_of_frequently_gap_le`: if $p_{n+1} - p_n \le B$ holds infinitely often, then
  $s \le B$ in `ℕ∞`.
* `exists_coprime_residue_infinite_primes`: unconditionally, for any modulus $k \ge 2$, there
  exists at least one residue $1 \le h_1 < k$ with $\gcd(h_1, k) = 1$ such that $\mathbf{A}(h_1, k)$
  contains infinitely many primes (`main.tex:117`).
* `exists_two_coprime_residues_infinite_primes`: for any odd modulus $k$ with $s < k$, there exist
  at least two distinct residues $1 \le h_1 < k$ and $1 \le h_2 < k$ coprime to $k$ such that both
  $\mathbf{A}(h_1, k)$ and $\mathbf{A}(h_2, k)$ contain infinitely many primes (`main.tex:119–127`).

## Main declarations

* `Papers.arxiv_2311_11946.two_le_primeGapLiminf`: lower bound `2 ≤ primeGapLiminf`.
* `Papers.arxiv_2311_11946.frequently_primeGap_lt_of_primeGapLiminf_lt`: infinitely many gaps
  `< k` when `primeGapLiminf < k`.
* `Papers.arxiv_2311_11946.primeGapLiminf_le_of_frequently_gap_le`: upper bound
  `primeGapLiminf ≤ B`.
* `Papers.arxiv_2311_11946.exists_coprime_residue_infinite_primes`: existence of a first coprime
  residue class containing infinitely many primes.
* `Papers.arxiv_2311_11946.exists_two_coprime_residues_infinite_primes`: existence of two distinct
  coprime residue classes containing infinitely many primes when `Odd k` and `primeGapLiminf < k`.

## Source correspondence

* `main.tex` (`arXiv:2311.11946v1`):
  * Section 2, line 96: `two_le_primeGapLiminf`, `frequently_primeGap_lt_of_primeGapLiminf_lt`,
    `primeGapLiminf_le_of_frequently_gap_le`.
  * Section 2, line 117: `exists_coprime_residue_infinite_primes`.
  * Section 2, lines 119–127: `exists_two_coprime_residues_infinite_primes`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2311_11946

/-! ### Prime Gap Limit Inferior Bounds -/

/-- For every `n ≥ 2`, consecutive 1-indexed primes satisfy `2 ≤ Nat.nthPrimeOne (n + 1) -
Nat.nthPrimeOne n`. -/
theorem two_le_nthPrimeOne_gap {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n := by
  have hp : (Nat.nthPrimeOne n).Prime := Nat.nthPrimeOne_prime n
  have hq : (Nat.nthPrimeOne (n + 1)).Prime := Nat.nthPrimeOne_prime (n + 1)
  have hlt : Nat.nthPrimeOne n < Nat.nthPrimeOne (n + 1) :=
    Nat.nthPrimeOne_lt_nthPrimeOne (by omega) (by omega)
  have hp_gt2 : 2 < Nat.nthPrimeOne n := by
    have h2 : Nat.nthPrimeOne 1 < Nat.nthPrimeOne n :=
      Nat.nthPrimeOne_lt_nthPrimeOne (by decide) (by omega)
    simpa [Nat.nthPrimeOne_one] using h2
  have hp_odd : Nat.nthPrimeOne n % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd : Nat.nthPrimeOne (n + 1) % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  omega

/-- The prime-gap limit inferior satisfies `2 ≤ primeGapLiminf` in `ℕ∞`. -/
theorem two_le_primeGapLiminf : (2 : ℕ∞) ≤ primeGapLiminf := by
  rw [primeGapLiminf_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  rw [Filter.eventually_atTop]
  refine ⟨2, fun n hn ↦ ?_⟩
  exact Nat.cast_le.mpr (two_le_nthPrimeOne_gap hn)

/-- If `primeGapLiminf < k` in `ℕ∞`, then `Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n < k` holds
for infinitely many `n`. -/
theorem frequently_primeGap_lt_of_primeGapLiminf_lt {k : ℕ} (hk : primeGapLiminf < (k : ℕ∞)) :
    ∃ᶠ n in Filter.atTop, Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n < k := by
  rw [primeGapLiminf_def] at hk
  have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hk
  refine hfreq.mono fun n hn ↦ ?_
  exact Nat.cast_lt.mp hn

/-- If `Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n ≤ B` holds for infinitely many `n`, then
`primeGapLiminf ≤ B` in `ℕ∞`. -/
theorem primeGapLiminf_le_of_frequently_gap_le {B : ℕ}
    (hB : ∃ᶠ n in Filter.atTop, Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n ≤ B) :
    primeGapLiminf ≤ (B : ℕ∞) := by
  rw [primeGapLiminf_def]
  exact Filter.liminf_le_of_frequently_le (hB.mono fun n hn ↦ Nat.cast_le.mpr hn)
    (by isBoundedDefault)

/-! ### Step 1 and Step 2 of Lemma `\ref{l1}` (`main.tex:117–127`) -/

/-- Infinitely many primes belong to $\mathbf{G}(k)$ for every positive integer `1 ≤ k`. -/
theorem infinite_primes_inter_coprimePosSet {k : ℕ} (hk : 1 ≤ k) :
    ({p : ℕ | p.Prime} ∩ coprimePosSet k).Infinite := by
  have hsub : {p : ℕ | p.Prime} \ Set.Iic k ⊆ {p : ℕ | p.Prime} ∩ coprimePosSet k := by
    rintro p ⟨hp_prime, hgt⟩
    simp only [Set.mem_Iic, not_le] at hgt
    refine ⟨hp_prime, hp_prime.pos, ?_⟩
    rw [Nat.coprime_comm]
    exact hp_prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega : 0 < k) hgt)
  exact (Nat.infinite_setOfPred_prime.sdiff (Set.finite_Iic k)).mono hsub

/-- **Step 1 of Lemma `\ref{l1}`** (`main.tex:117`): for every integer `2 ≤ k`, there exists at
least one residue `h₁` with `1 ≤ h₁ < k` and `Nat.Coprime h₁ k` such that $\mathbf{A}(h_1, k)$
contains infinitely many primes. -/
theorem exists_coprime_residue_infinite_primes {k : ℕ} (hk : 2 ≤ k) :
    ∃ h₁ ∈ (Finset.Ico 1 k).filter (fun h ↦ Nat.Coprime h k),
      ({p : ℕ | p.Prime} ∩ arithProg h₁ k).Infinite := by
  by_contra hall
  push Not at hall
  have hfin : (⋃ h ∈ (Finset.Ico 1 k).filter (fun h ↦ Nat.Coprime h k),
      ({p : ℕ | p.Prime} ∩ arithProg h k)).Finite :=
    ((Finset.Ico 1 k).filter (fun h ↦ Nat.Coprime h k)).finite_toSet.biUnion fun h hh ↦ hall h hh
  have heq : {p : ℕ | p.Prime} ∩ coprimePosSet k =
      ⋃ h ∈ (Finset.Ico 1 k).filter (fun h ↦ Nat.Coprime h k),
        ({p : ℕ | p.Prime} ∩ arithProg h k) := by
    rw [coprimePosSet_eq_biUnion hk, Set.inter_iUnion₂]
  have hinf := infinite_primes_inter_coprimePosSet (by omega : 1 ≤ k)
  rw [heq] at hinf
  exact hinf hfin

/-- **Step 2 of Lemma `\ref{l1}`** (`main.tex:119–127`): if `k` is odd and `primeGapLiminf < k`,
then there exist two distinct residues `h₁ ≠ h₂` with `1 ≤ h₁, h₂ < k` and
`Nat.Coprime h₁ k`, `Nat.Coprime h₂ k` such that both $\mathbf{A}(h_1, k)$ and $\mathbf{A}(h_2, k)$
contain infinitely many primes. -/
theorem exists_two_coprime_residues_infinite_primes {k : ℕ}
    (hodd : Odd k) (hks : primeGapLiminf < (k : ℕ∞)) :
    ∃ h₁ ∈ (Finset.Ico 1 k).filter (fun h ↦ Nat.Coprime h k),
      ∃ h₂ ∈ (Finset.Ico 1 k).filter (fun h ↦ Nat.Coprime h k),
        h₁ ≠ h₂ ∧
        ({p : ℕ | p.Prime} ∩ arithProg h₁ k).Infinite ∧
        ({p : ℕ | p.Prime} ∩ arithProg h₂ k).Infinite := by
  have hk2 : 2 ≤ k := by
    have h2 : (2 : ℕ∞) < (k : ℕ∞) := lt_of_le_of_lt two_le_primeGapLiminf hks
    have h2' : 2 < k := Nat.cast_lt.mp h2
    omega
  obtain ⟨h₁, hh₁_mem, hh₁_inf⟩ := exists_coprime_residue_infinite_primes hk2
  refine ⟨h₁, hh₁_mem, ?_⟩
  by_contra hno₂
  push Not at hno₂
  let R := (Finset.Ico 1 k).filter (fun h ↦ Nat.Coprime h k)
  let R' := R.erase h₁
  have hfin_avoid : ({p : ℕ | p.Prime} ∩ coprimePosSetAvoid {h₁} k).Finite := by
    have hsub : {p : ℕ | p.Prime} ∩ coprimePosSetAvoid {h₁} k ⊆
        ⋃ h ∈ R', ({p : ℕ | p.Prime} ∩ arithProg h k) := by
      rintro p ⟨hp_prime, hp_cop, hp_not⟩
      rw [coprimePosSet_eq_biUnion hk2, Set.mem_iUnion₂] at hp_cop
      obtain ⟨h, hhR, hph⟩ := hp_cop
      simp only [Finset.mem_singleton, Set.mem_iUnion, exists_prop] at hp_not
      have hne : h ≠ h₁ := fun heq ↦ hp_not ⟨h, heq, hph⟩
      rw [Set.mem_iUnion₂]
      exact ⟨h, Finset.mem_erase.mpr ⟨hne, hhR⟩, hp_prime, hph⟩
    refine (R'.finite_toSet.biUnion fun h hh ↦ ?_).subset hsub
    obtain ⟨hne, hhR⟩ := Finset.mem_erase.mp hh
    exact hno₂ h hhR hne.symm hh₁_inf
  obtain ⟨B, hB⟩ := hfin_avoid.bddAbove
  let N₀ := max 2 (max k B + 1)
  have hlarge : ∀ n : ℕ, N₀ ≤ n → Nat.nthPrimeOne n ∈ arithProg h₁ k := by
    intro n hn
    have hp_prime : (Nat.nthPrimeOne n).Prime := Nat.nthPrimeOne_prime n
    have hn_le_p : n ≤ Nat.nthPrimeOne n := Nat.le_nthPrimeOne n
    have hp_gt_k : k < Nat.nthPrimeOne n := by omega
    have hp_gt_B : B < Nat.nthPrimeOne n := by omega
    have hp_pos : 0 < Nat.nthPrimeOne n := hp_prime.pos
    have hp_cop : Nat.nthPrimeOne n ∈ coprimePosSet k := by
      refine ⟨hp_pos, ?_⟩
      rw [Nat.coprime_comm]
      exact hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp_gt_k)
    by_contra hnot_h₁
    have hmem_avoid : Nat.nthPrimeOne n ∈ {p : ℕ | p.Prime} ∩ coprimePosSetAvoid {h₁} k := by
      refine ⟨hp_prime, hp_cop, ?_⟩
      simpa using hnot_h₁
    have hle_B : Nat.nthPrimeOne n ≤ B := hB hmem_avoid
    omega
  have hgap_ge : ∀ n : ℕ, N₀ ≤ n → k ≤ Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n := by
    intro n hn
    obtain ⟨m₁, hm₁⟩ := hlarge n hn
    obtain ⟨m₂, hm₂⟩ := hlarge (n + 1) (by omega)
    have hn2 : 2 ≤ n := by omega
    have hlt : Nat.nthPrimeOne n < Nat.nthPrimeOne (n + 1) :=
      Nat.nthPrimeOne_lt_nthPrimeOne (by omega) (by omega)
    have hm_lt : m₁ < m₂ := by
      by_contra hge
      push Not at hge
      have hmul : k * m₂ ≤ k * m₁ := Nat.mul_le_mul_left k hge
      omega
    have hm_ne_succ : m₂ ≠ m₁ + 1 := by
      intro heq
      have hdiff_eq : Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n = k := by
        rw [hm₂, hm₁, heq, Nat.mul_add, Nat.mul_one]
        omega
      have htwo : 2 ≤ Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n := two_le_nthPrimeOne_gap hn2
      have hp_gt2 : 2 < Nat.nthPrimeOne n := by
        have h2 : Nat.nthPrimeOne 1 < Nat.nthPrimeOne n :=
          Nat.nthPrimeOne_lt_nthPrimeOne (by decide) (by omega)
        simpa [Nat.nthPrimeOne_one] using h2
      have hq_gt2 : 2 < Nat.nthPrimeOne (n + 1) := by omega
      have hp_odd : Nat.nthPrimeOne n % 2 = 1 :=
        (Nat.nthPrimeOne_prime n).eq_two_or_odd.resolve_left (by omega)
      have hq_odd : Nat.nthPrimeOne (n + 1) % 2 = 1 :=
        (Nat.nthPrimeOne_prime (n + 1)).eq_two_or_odd.resolve_left (by omega)
      obtain ⟨t, ht⟩ := hodd
      omega
    have hm_ge2 : m₁ + 2 ≤ m₂ := by omega
    have hmul2 : k * m₁ + 2 * k ≤ k * m₂ := by
      have h1 : k * (m₁ + 2) ≤ k * m₂ := Nat.mul_le_mul_left k hm_ge2
      linarith [Nat.mul_add k m₁ 2]
    have h2k : 2 * k ≤ Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n := by
      rw [hm₂, hm₁]
      omega
    omega
  have hfreq := frequently_primeGap_lt_of_primeGapLiminf_lt hks
  have hev : ∀ᶠ n in Filter.atTop, ¬ (Nat.nthPrimeOne (n + 1) - Nat.nthPrimeOne n < k) := by
    rw [Filter.eventually_atTop]
    exact ⟨N₀, fun n hn ↦ not_lt.mpr (hgap_ge n hn)⟩
  exact hfreq (hev.mono fun n hn hlt ↦ hn hlt)

end Papers.arxiv_2311_11946
