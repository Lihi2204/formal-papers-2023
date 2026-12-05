module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2309_00142.BinaryBlocks

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level-Set Decomposition, Dyadic Periodicity, and Existence of Asymptotic Densities

This module formalizes the level sets $A_t(k), B_t(k), C_t(k)$, their parity decomposition
$C_t(k) = E_t(k, k)$, the eight set recurrences, explicit base-case decompositions at $t = 0, 1$,
dyadic periodicity (expressing every level set as a finite union of arithmetic progressions with
power-of-$2$ step), and the existence of asymptotic natural densities via
`ProbabilityTheory.HasAsymptoticDensity` from Bartosz Sobolewski and Lukas Spiegelhofer, *Block
occurrences in the binary expansion* (`arXiv:2309.00142`,
`Block_occurences.tex`, Section 2 and Subsection 3.1).

## Main declarations

* `Papers.arxiv_2309_00142.diffSet`, `Papers.arxiv_2309_00142.evenDiffSet`,
  `Papers.arxiv_2309_00142.oddDiffSet`, `Papers.arxiv_2309_00142.combineEvenOddSet`: level sets
  $C_t(k), A_t(k), B_t(k)$ and parity combination $E_t(k_A, k_B)$.
* `Papers.arxiv_2309_00142.IsDyadicPeriodic`,
  `Papers.arxiv_2309_00142.isDyadicPeriodic_evenDiffSet_and_oddDiffSet`: dyadic periodicity and
  finite arithmetic-progression decomposition.
* `Papers.arxiv_2309_00142.hasAsymptoticDensity_combine`: asymptotic density preservation under
  even/odd interlacing $2 S_A \cup (2 S_B + 1)$.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Section 2 (lines 289–295): `diffSet`, `evenDiffSet`, `oddDiffSet`.
* Proposition `\ref{prop_dens_rec}` proof (lines 600–652): `combineEvenOddSet`, set recurrences,
  base cases at $t = 0, 1$, and finite arithmetic-progression decomposition.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2309_00142

/-! ### Level sets $A_t(k), B_t(k), C_t(k)$ and parity combination $E_t(k_A, k_B)$ -/

/-- Level set $C_t(k) = \{n \in \mathbb{N} \mid d(t, n) = k\}$. -/
def diffSet (t : ℕ) (k : ℤ) : Set ℕ := {n : ℕ | blockDiff t n = k}

/-- Even slice $A_t(k) = \{n \in \mathbb{N} \mid d(t, 2n) = k\}$. -/
def evenDiffSet (t : ℕ) (k : ℤ) : Set ℕ := {n : ℕ | blockDiff t (2 * n) = k}

/-- Odd slice $B_t(k) = \{n \in \mathbb{N} \mid d(t, 2n + 1) = k\}$. -/
def oddDiffSet (t : ℕ) (k : ℤ) : Set ℕ := {n : ℕ | blockDiff t (2 * n + 1) = k}

/-- Parity combination $E_t(k_A, k_B) = (2 \cdot A_t(k_A)) \cup (2 \cdot B_t(k_B) + 1)$. -/
def combineEvenOddSet (t : ℕ) (kA kB : ℤ) : Set ℕ :=
  ((fun n ↦ 2 * n) '' evenDiffSet t kA) ∪ ((fun n ↦ 2 * n + 1) '' oddDiffSet t kB)

/-- Membership characterization for `combineEvenOddSet`. -/
lemma mem_combineEvenOddSet_iff (t : ℕ) (kA kB : ℤ) (n : ℕ) :
    n ∈ combineEvenOddSet t kA kB ↔
      (n % 2 = 0 ∧ n / 2 ∈ evenDiffSet t kA) ∨ (n % 2 = 1 ∧ n / 2 ∈ oddDiffSet t kB) := by
  simp only [combineEvenOddSet, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · left; refine ⟨by omega, ?_⟩; convert hm using 1; omega
    · right; refine ⟨by omega, ?_⟩; convert hm using 1; omega
  · rintro (⟨h0, hm⟩ | ⟨h1, hm⟩)
    · left; exact ⟨n / 2, hm, by omega⟩
    · right; exact ⟨n / 2, hm, by omega⟩

/-- Decomposition $C_t(k) = E_t(k, k) = 2 A_t(k) \cup (2 B_t(k) + 1)$. -/
theorem diffSet_eq_combineEvenOddSet (t : ℕ) (k : ℤ) :
    diffSet t k = combineEvenOddSet t k k := by
  ext n
  rw [mem_combineEvenOddSet_iff]
  simp only [diffSet, evenDiffSet, oddDiffSet, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 2 = 0 := by omega
    have hdiv : (m + m) / 2 = m := by omega
    simp [hmod, hdiv, two_mul]
  · have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [hmod, hdiv]

private lemma evenDiffSet_eq_combineEvenOddSet_of_mod_four
    (t t' : ℕ) (k kA kB : ℤ)
    (heven : ∀ m : ℕ, blockDiff t (4 * m) = k ↔ blockDiff t' (2 * m) = kA)
    (hodd : ∀ m : ℕ, blockDiff t (4 * m + 2) = k ↔ blockDiff t' (2 * m + 1) = kB) :
    evenDiffSet t k = combineEvenOddSet t' kA kB := by
  ext n; rw [mem_combineEvenOddSet_iff]
  simp only [evenDiffSet, oddDiffSet, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : 2 * (m + m) = 4 * m := by omega
    have h2 : (m + m) % 2 = 0 := by omega
    have h3 : (m + m) / 2 = m := by omega
    rw [h1, heven]; simp [h2, h3, two_mul]
  · have h1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    rw [h1, hodd]; simp [h2, h3]

private lemma oddDiffSet_eq_combineEvenOddSet_of_mod_four
    (t t' : ℕ) (k kA kB : ℤ)
    (heven : ∀ m : ℕ, blockDiff t (4 * m + 1) = k ↔ blockDiff t' (2 * m) = kA)
    (hodd : ∀ m : ℕ, blockDiff t (4 * m + 3) = k ↔ blockDiff t' (2 * m + 1) = kB) :
    oddDiffSet t k = combineEvenOddSet t' kA kB := by
  ext n; rw [mem_combineEvenOddSet_iff]
  simp only [evenDiffSet, oddDiffSet, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : 2 * (m + m) + 1 = 4 * m + 1 := by omega
    have h2 : (m + m) % 2 = 0 := by omega
    have h3 : (m + m) / 2 = m := by omega
    rw [h1, heven]; simp [h2, h3, two_mul]
  · have h1 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    rw [h1, hodd]; simp [h2, h3]

/-- Set recurrence $A_{4t}(k) = E_{2t}(k, k)$. -/
theorem evenDiffSet_four_mul_zero (t : ℕ) (k : ℤ) :
    evenDiffSet (4 * t) k = combineEvenOddSet (2 * t) k k :=
  evenDiffSet_eq_combineEvenOddSet_of_mod_four _ _ _ _ _
    (fun m ↦ by rw [blockDiff_four_mul_zero_zero])
    (fun m ↦ by rw [blockDiff_four_mul_zero_two])

/-- Set recurrence $B_{4t}(k) = E_{2t}(k, k)$. -/
theorem oddDiffSet_four_mul_zero (t : ℕ) (k : ℤ) :
    oddDiffSet (4 * t) k = combineEvenOddSet (2 * t) k k :=
  oddDiffSet_eq_combineEvenOddSet_of_mod_four _ _ _ _ _
    (fun m ↦ by rw [blockDiff_four_mul_zero_one])
    (fun m ↦ by rw [blockDiff_four_mul_zero_three])

/-- Set recurrence $A_{4t+1}(k) = E_{2t}(k, k - 1)$. -/
theorem evenDiffSet_four_mul_one (t : ℕ) (k : ℤ) :
    evenDiffSet (4 * t + 1) k = combineEvenOddSet (2 * t) k (k - 1) :=
  evenDiffSet_eq_combineEvenOddSet_of_mod_four _ _ _ _ _
    (fun m ↦ by rw [blockDiff_four_mul_one_zero])
    (fun m ↦ by rw [blockDiff_four_mul_one_two]; omega)

/-- Set recurrence $B_{4t+1}(k) = E_{2t+1}(k, k + 1)$. -/
theorem oddDiffSet_four_mul_one (t : ℕ) (k : ℤ) :
    oddDiffSet (4 * t + 1) k = combineEvenOddSet (2 * t + 1) k (k + 1) :=
  oddDiffSet_eq_combineEvenOddSet_of_mod_four _ _ _ _ _
    (fun m ↦ by rw [blockDiff_four_mul_one_one])
    (fun m ↦ by rw [blockDiff_four_mul_one_three]; omega)

/-- Set recurrence $A_{4t+2}(k) = E_{2t+1}(k, k)$. -/
theorem evenDiffSet_four_mul_two (t : ℕ) (k : ℤ) :
    evenDiffSet (4 * t + 2) k = combineEvenOddSet (2 * t + 1) k k :=
  evenDiffSet_eq_combineEvenOddSet_of_mod_four _ _ _ _ _
    (fun m ↦ by rw [blockDiff_four_mul_two_zero])
    (fun m ↦ by rw [blockDiff_four_mul_two_two])

/-- Set recurrence $B_{4t+2}(k) = E_{2t+1}(k - 1, k + 1)$. -/
theorem oddDiffSet_four_mul_two (t : ℕ) (k : ℤ) :
    oddDiffSet (4 * t + 2) k = combineEvenOddSet (2 * t + 1) (k - 1) (k + 1) :=
  oddDiffSet_eq_combineEvenOddSet_of_mod_four _ _ _ _ _
    (fun m ↦ by rw [blockDiff_four_mul_two_one]; omega)
    (fun m ↦ by rw [blockDiff_four_mul_two_three]; omega)

/-- Set recurrence $A_{4t+3}(k) = E_{2t+1}(k - 1, k)$. -/
theorem evenDiffSet_four_mul_three (t : ℕ) (k : ℤ) :
    evenDiffSet (4 * t + 3) k = combineEvenOddSet (2 * t + 1) (k - 1) k :=
  evenDiffSet_eq_combineEvenOddSet_of_mod_four _ _ _ _ _
    (fun m ↦ by rw [blockDiff_four_mul_three_zero]; omega)
    (fun m ↦ by rw [blockDiff_four_mul_three_two])

/-- Set recurrence $B_{4t+3}(k) = E_{2t+2}(k, k + 1)$. -/
theorem oddDiffSet_four_mul_three (t : ℕ) (k : ℤ) :
    oddDiffSet (4 * t + 3) k = combineEvenOddSet (2 * t + 2) k (k + 1) :=
  oddDiffSet_eq_combineEvenOddSet_of_mod_four _ _ _ _ _
    (fun m ↦ by rw [blockDiff_four_mul_three_one])
    (fun m ↦ by rw [blockDiff_four_mul_three_three]; omega)

/-! ### Initial level sets at $t = 0$ and $t = 1$ -/

lemma evenDiffSet_zero (k : ℤ) : evenDiffSet 0 k = if k = 0 then Set.univ else ∅ := by
  ext n; split_ifs with hk <;> simp [evenDiffSet, hk, eq_comm]

lemma oddDiffSet_zero (k : ℤ) : oddDiffSet 0 k = if k = 0 then Set.univ else ∅ := by
  ext n; split_ifs with hk <;> simp [oddDiffSet, hk, eq_comm]

private lemma blockDiff_one_two_mul (n : ℕ) :
    blockDiff 1 (2 * n) = if n % 2 = 0 then 0 else 1 := by
  rw [blockDiff_def]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : 2 * (m + m) + 1 = 4 * m + 1 := by omega
    have h2 : 2 * (m + m) = 2 * (2 * m) := by omega
    have hmod : (m + m) % 2 = 0 := by omega
    rw [h1, h2, blockOccurrence11_four_mul_add_one, blockOccurrence11_two_mul,
      blockOccurrence11_two_mul]
    simp [hmod]
  · have h1 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, blockOccurrence11_four_mul_add_three, blockOccurrence11_two_mul]
    simp [hmod]

lemma evenDiffSet_one_zero : evenDiffSet 1 0 = {n : ℕ | n % 2 = 0} := by
  ext n
  simp only [evenDiffSet, Set.mem_ofPred_eq, blockDiff_one_two_mul]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma evenDiffSet_one_one : evenDiffSet 1 1 = {n : ℕ | n % 2 = 1} := by
  ext n
  simp only [evenDiffSet, Set.mem_ofPred_eq, blockDiff_one_two_mul]
  split_ifs with h
  · simp [h]
  · simp; omega

lemma evenDiffSet_one_of_ne {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) : evenDiffSet 1 k = ∅ := by
  ext n
  simp only [evenDiffSet, Set.mem_ofPred_eq, blockDiff_one_two_mul,
    Set.mem_empty_iff_false, iff_false]
  split_ifs <;> omega

private lemma blockDiff_one_odd_succ (n : ℕ) :
    blockDiff 1 (2 * (2 * n + 1) + 1) = blockDiff 1 (2 * n + 1) - 1 := by
  rw [blockDiff_def, blockDiff_def]
  have h1 : 2 * (2 * n + 1) + 1 + 1 = 4 * (n + 1) := by omega
  have h2 : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by omega
  have h3 : 4 * (n + 1) = 2 * (2 * (n + 1)) := by omega
  have h4 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  rw [h1, h2, h3, blockOccurrence11_two_mul, blockOccurrence11_four_mul_add_three, h4,
    blockOccurrence11_two_mul]
  push_cast; ring

private lemma blockDiff_one_odd_of_even (m : ℕ) :
    blockDiff 1 (2 * (2 * m) + 1) = if m % 2 = 0 then 0 else 1 := by
  rw [blockDiff_def]
  have h1 : 2 * (2 * m) + 1 + 1 = 2 * (2 * m + 1) := by omega
  have h2 : 2 * (2 * m) + 1 = 4 * m + 1 := by omega
  rw [h1, h2, blockOccurrence11_two_mul, blockOccurrence11_four_mul_add_one]
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h3 : 2 * (q + q) + 1 = 4 * q + 1 := by omega
    have h4 : q + q = 2 * q := by omega
    rw [h3, blockOccurrence11_four_mul_add_one, h4, blockOccurrence11_two_mul]
    simp [show (2 * q) % 2 = 0 by omega]
  · have h3 : 2 * (2 * q + 1) + 1 = 4 * q + 3 := by omega
    rw [h3, blockOccurrence11_four_mul_add_three]
    simp [show (2 * q + 1) % 2 = 1 by omega]

private lemma blockDiff_one_odd_le_one (m : ℕ) : blockDiff 1 (2 * m + 1) ≤ 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show q + q = 2 * q by omega, blockDiff_one_odd_of_even]
      split_ifs <;> omega
    · rw [blockDiff_one_odd_succ]
      have hq := ih q (by omega)
      omega

lemma oddDiffSet_one_one : oddDiffSet 1 1 = {n : ℕ | n % 4 = 2} := by
  ext n
  simp only [oddDiffSet, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, blockDiff_one_odd_of_even]
    split_ifs <;> omega
  · rw [blockDiff_one_odd_succ]
    have hle := blockDiff_one_odd_le_one m
    omega

private lemma oddDiffSet_one_zero :
    oddDiffSet 1 0 = {n : ℕ | n % 4 = 0} ∪ {n : ℕ | n % 8 = 5} := by
  ext n
  simp only [oddDiffSet, Set.mem_ofPred_eq, Set.mem_union]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, blockDiff_one_odd_of_even]
    split_ifs <;> omega
  · rw [blockDiff_one_odd_succ]
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show q + q = 2 * q by omega, blockDiff_one_odd_of_even]
      split_ifs <;> omega
    · rw [blockDiff_one_odd_succ]
      have hle := blockDiff_one_odd_le_one q
      omega

/-- For $k > 1$, $B_1(k) = \emptyset$. -/
lemma oddDiffSet_one_of_one_lt {k : ℤ} (hk : 1 < k) : oddDiffSet 1 k = ∅ := by
  ext n
  simp only [oddDiffSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have hle := blockDiff_one_odd_le_one n
  omega

private lemma two_mul_add_one_mod_two_mul_iff (m M a : ℕ) (hM : 0 < M) :
    (2 * m + 1) % (2 * M) = 2 * a + 1 ↔ m % M = a := by
  have hdm := Nat.div_add_mod m M
  have hrem := Nat.mod_lt m hM
  have hmod : (2 * m + 1) % (2 * M) = 2 * (m % M) + 1 := by
    have hrew : 2 * m + 1 = (2 * (m % M) + 1) + (2 * M) * (m / M) := by linarith
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega

/-- Explicit disjoint residue-class decomposition of $B_1(-j)$ for $j \in \mathbb{N}$:
$B_1(-j) = \{n \mid n \equiv 2^j - 1 \pmod{2^{j+2}}\} \cup
\{n \mid n \equiv 3 \cdot 2^{j+1} - 1 \pmod{2^{j+3}}\}$. -/
lemma oddDiffSet_one_neg_ofNat (j : ℕ) :
    oddDiffSet 1 (-(j : ℤ)) =
      {n : ℕ | n % 2 ^ (j + 2) = (2 ^ j - 1) % 2 ^ (j + 2)} ∪
        {n : ℕ | n % 2 ^ (j + 3) = (3 * 2 ^ (j + 1) - 1) % 2 ^ (j + 3)} := by
  induction j with
  | zero =>
    simpa using oddDiffSet_one_zero
  | succ j ih =>
    ext n
    simp only [oddDiffSet, Set.mem_ofPred_eq, Set.mem_union]
    have hpow1 : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by ring
    have hpow2 : 2 ^ (j + 1 + 3) = 2 * 2 ^ (j + 3) := by ring
    have hpos_j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpos_j1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    have hlt1a : 2 ^ (j + 1) - 1 < 2 ^ (j + 1 + 2) := by
      have : 2 ^ (j + 1) ≤ 2 ^ (j + 1 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlt1b : 2 ^ j - 1 < 2 ^ (j + 2) := by
      have : 2 ^ j ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlt2a : 3 * 2 ^ (j + 1 + 1) - 1 < 2 ^ (j + 1 + 3) := by
      have : 2 ^ (j + 1 + 3) = 4 * 2 ^ (j + 1 + 1) := by ring
      have := Nat.one_le_two_pow (n := j + 1 + 1); omega
    have hlt2b : 3 * 2 ^ (j + 1) - 1 < 2 ^ (j + 3) := by
      have : 2 ^ (j + 3) = 4 * 2 ^ (j + 1) := by ring
      omega
    rw [Nat.mod_eq_of_lt hlt1a, Nat.mod_eq_of_lt hlt2a]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, blockDiff_one_odd_of_even]
      have hlhs : ¬ ((if m % 2 = 0 then (0 : ℤ) else 1) = -((j + 1 : ℕ) : ℤ)) := by
        split_ifs <;> omega
      have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
      have h2j2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := pow_succ' 2 (j + 1)
      refine ⟨fun h ↦ (hlhs h).elim, fun h ↦ ?_⟩
      rcases h with h | h
      · have hmod := congrArg (· % 2) h
        rw [hpow1, Nat.mul_mod_mul_left] at hmod
        omega
      · have hmod := congrArg (· % 2) h
        rw [hpow2, Nat.mul_mod_mul_left] at hmod
        omega
    · rw [blockDiff_one_odd_succ]
      have hiff_lhs : blockDiff 1 (2 * m + 1) - 1 = -((j + 1 : ℕ) : ℤ) ↔
          m ∈ oddDiffSet 1 (-(j : ℤ)) := by
        simp only [oddDiffSet, Set.mem_ofPred_eq]; push_cast; omega
      rw [hiff_lhs, ih, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        Nat.mod_eq_of_lt hlt1b, Nat.mod_eq_of_lt hlt2b, hpow1, hpow2]
      have heq1 : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by rw [pow_succ']; omega
      have heq2 : 3 * 2 ^ (j + 1 + 1) - 1 = 2 * (3 * 2 ^ (j + 1) - 1) + 1 := by
        rw [pow_succ' 2 (j + 1)]; omega
      rw [heq1, heq2, two_mul_add_one_mod_two_mul_iff _ _ _ (Nat.two_pow_pos _),
        two_mul_add_one_mod_two_mul_iff _ _ _ (Nat.two_pow_pos _), hpow1]

/-! ### Dyadic periodicity and existence of asymptotic densities -/

/-- A subset $S \subseteq \mathbb{N}$ is $2^m$-periodic if membership depends only on
$n \bmod 2^m$. -/
def IsDyadicPeriodic (S : Set ℕ) (m : ℕ) : Prop :=
  ∀ n : ℕ, n + 2 ^ m ∈ S ↔ n ∈ S

lemma IsDyadicPeriodic.add_mul {S : Set ℕ} {m : ℕ} (h : IsDyadicPeriodic S m) (k n : ℕ) :
    n + k * 2 ^ m ∈ S ↔ n ∈ S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, h]
    exact ih

lemma IsDyadicPeriodic.mono {S : Set ℕ} {m₁ m₂ : ℕ} (h : IsDyadicPeriodic S m₁) (hm : m₁ ≤ m₂) :
    IsDyadicPeriodic S m₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro n
  have hpow : 2 ^ (m₁ + d) = 2 ^ d * 2 ^ m₁ := by rw [pow_add, mul_comm]
  rw [hpow]
  exact h.add_mul (2 ^ d) n

lemma IsDyadicPeriodic.mod_iff {S : Set ℕ} {m : ℕ} (h : IsDyadicPeriodic S m) (n : ℕ) :
    n % 2 ^ m ∈ S ↔ n ∈ S := by
  have hdm := Nat.div_add_mod n (2 ^ m)
  conv_rhs => rw [← hdm, add_comm, mul_comm]
  exact (h.add_mul (n / 2 ^ m) (n % 2 ^ m)).symm

lemma isDyadicPeriodic_mod_eq (m r : ℕ) :
    IsDyadicPeriodic {n : ℕ | n % 2 ^ m = r % 2 ^ m} m := by
  intro n
  simp

lemma IsDyadicPeriodic.union {S₁ S₂ : Set ℕ} {m : ℕ}
    (h₁ : IsDyadicPeriodic S₁ m) (h₂ : IsDyadicPeriodic S₂ m) :
    IsDyadicPeriodic (S₁ ∪ S₂) m := fun n ↦ by
  simp [h₁ n, h₂ n]

lemma IsDyadicPeriodic.combine {S_A S_B : Set ℕ} {m : ℕ}
    (hA : IsDyadicPeriodic S_A m) (hB : IsDyadicPeriodic S_B m) :
    IsDyadicPeriodic
      (((fun n ↦ 2 * n) '' S_A) ∪ ((fun n ↦ 2 * n + 1) '' S_B)) (m + 1) := by
  intro n
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  rw [hpow]
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨q, hq, hqeq⟩ | ⟨q, hq, hqeq⟩)
    · left; refine ⟨q - 2 ^ m, ?_, by omega⟩
      have hq' : q = (q - 2 ^ m) + 2 ^ m := by omega
      rw [hq'] at hq; exact (hA _).mp hq
    · right; refine ⟨q - 2 ^ m, ?_, by omega⟩
      have hq' : q = (q - 2 ^ m) + 2 ^ m := by omega
      rw [hq'] at hq; exact (hB _).mp hq
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · left; exact ⟨q + 2 ^ m, (hA q).mpr hq, by omega⟩
    · right; exact ⟨q + 2 ^ m, (hB q).mpr hq, by omega⟩

/-- Every $2^m$-periodic subset of $\mathbb{N}$ is a finite disjoint union of arithmetic
progressions modulo $2^m$ and admits an asymptotic natural density. -/
theorem IsDyadicPeriodic.exists_hasAsymptoticDensity {S : Set ℕ} {m : ℕ}
    (h : IsDyadicPeriodic S m) : ∃ d : ℝ, HasAsymptoticDensity S d := by
  classical
  let R : Finset ℕ := (Finset.range (2 ^ m)).filter (· ∈ S)
  have hS : S = ⋃ r ∈ R, {n : ℕ | n % 2 ^ m = r % 2 ^ m} := by
    ext n
    simp only [R, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · intro hn
      refine ⟨n % 2 ^ m, ⟨Nat.mod_lt n (Nat.two_pow_pos m), (h.mod_iff n).mpr hn⟩, ?_⟩
      simp
    · rintro ⟨r, ⟨hrlt, hrS⟩, hmod⟩
      rw [Nat.mod_eq_of_lt hrlt] at hmod
      rw [← h.mod_iff n, hmod]
      exact hrS
  have hdisj : (R : Set ℕ).PairwiseDisjoint fun r ↦ {n : ℕ | n % 2 ^ m = r % 2 ^ m} := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    simp only [Set.mem_ofPred_eq, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hn₁ hn₂
    exact hne (hn₁.symm.trans hn₂)
  refine ⟨∑ r ∈ R, 1 / ((2 ^ m : ℕ) : ℝ), ?_⟩
  rw [hS]
  exact hasAsymptoticDensity_biUnion_disjoint R hdisj fun r _ ↦
    hasAsymptoticDensity_mod (Nat.ne_of_gt (Nat.two_pow_pos m)) r

/-- Every $2^m$-periodic subset of $\mathbb{N}$ is a finite union of arithmetic progressions. -/
theorem IsDyadicPeriodic.isFiniteUnionArithmeticProgressions {S : Set ℕ} {m : ℕ}
    (h : IsDyadicPeriodic S m) :
    ∃ (R : Finset ℕ), S = ⋃ r ∈ R, {n : ℕ | n % 2 ^ m = r % 2 ^ m} := by
  classical
  refine ⟨(Finset.range (2 ^ m)).filter (· ∈ S), ?_⟩
  ext n
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
  constructor
  · intro hn
    refine ⟨n % 2 ^ m, ⟨Nat.mod_lt n (Nat.two_pow_pos m), (h.mod_iff n).mpr hn⟩, by simp⟩
  · rintro ⟨r, ⟨hrlt, hrS⟩, hmod⟩
    rw [Nat.mod_eq_of_lt hrlt] at hmod
    rw [← h.mod_iff n, hmod]; exact hrS

/-- Every $A_t(k)$ and $B_t(k)$ is dyadic periodic (hence a finite union of arithmetic
progressions). -/
theorem isDyadicPeriodic_evenDiffSet_and_oddDiffSet (t : ℕ) (k : ℤ) :
    ∃ m : ℕ, IsDyadicPeriodic (evenDiffSet t k) m ∧ IsDyadicPeriodic (oddDiffSet t k) m := by
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · refine ⟨0, ?_, ?_⟩
      · rw [evenDiffSet_zero]; split_ifs <;> intro n <;> simp
      · rw [oddDiffSet_zero]; split_ifs <;> intro n <;> simp
    rcases eq_or_ne t 1 with rfl | ht1
    · refine ⟨k.natAbs + 3, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0; rw [evenDiffSet_one_zero]
          exact (isDyadicPeriodic_mod_eq 1 0).mono (by omega)
        · by_cases hk1 : k = 1
          · subst hk1; rw [evenDiffSet_one_one]
            exact (isDyadicPeriodic_mod_eq 1 1).mono (by omega)
          · rw [evenDiffSet_one_of_ne hk0 hk1]; intro n; simp
      · by_cases hk1 : 1 < k
        · rw [oddDiffSet_one_of_one_lt hk1]; intro n; simp
        · by_cases hkeq : k = 1
          · subst hkeq; rw [oddDiffSet_one_one]
            exact (isDyadicPeriodic_mod_eq 2 2).mono (by omega)
          · have hk_le : k ≤ 0 := by omega
            have hrepr : k = -((k.natAbs : ℕ) : ℤ) := by omega
            rw [hrepr, oddDiffSet_one_neg_ofNat]
            exact ((isDyadicPeriodic_mod_eq _ _).mono (by omega)).union
              ((isDyadicPeriodic_mod_eq _ _).mono (by omega))
    · have hmod4 : t % 4 < 4 := Nat.mod_lt t (by decide)
      have hdiv4 : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
      rcases eq_or_ne (t % 4) 0 with hr0 | hr0
      · obtain ⟨m, hmA, hmB⟩ := ih (2 * (t / 4)) (by omega) k
        refine ⟨m + 1, ?_, ?_⟩
        · rw [hdiv4, hr0, add_zero, evenDiffSet_four_mul_zero]
          exact hmA.combine hmB
        · rw [hdiv4, hr0, add_zero, oddDiffSet_four_mul_zero]
          exact hmA.combine hmB
      rcases eq_or_ne (t % 4) 1 with hr1 | hr1
      · obtain ⟨m₁, hm1A, hm1B⟩ := ih (2 * (t / 4)) (by omega) k
        obtain ⟨m₂, hm2A, hm2B⟩ := ih (2 * (t / 4)) (by omega) (k - 1)
        obtain ⟨m₃, hm3A, hm3B⟩ := ih (2 * (t / 4) + 1) (by omega) k
        obtain ⟨m₄, hm4A, hm4B⟩ := ih (2 * (t / 4) + 1) (by omega) (k + 1)
        let M := max (max m₁ m₂) (max m₃ m₄)
        refine ⟨M + 1, ?_, ?_⟩
        · rw [hdiv4, hr1, evenDiffSet_four_mul_one]
          exact (hm1A.mono (by omega)).combine (hm2B.mono (by omega))
        · rw [hdiv4, hr1, oddDiffSet_four_mul_one]
          exact (hm3A.mono (by omega)).combine (hm4B.mono (by omega))
      rcases eq_or_ne (t % 4) 2 with hr2 | hr2
      · obtain ⟨m₁, hm1A, hm1B⟩ := ih (2 * (t / 4) + 1) (by omega) k
        obtain ⟨m₂, hm2A, hm2B⟩ := ih (2 * (t / 4) + 1) (by omega) (k - 1)
        obtain ⟨m₃, hm3A, hm3B⟩ := ih (2 * (t / 4) + 1) (by omega) (k + 1)
        let M := max m₁ (max m₂ m₃)
        refine ⟨M + 1, ?_, ?_⟩
        · rw [hdiv4, hr2, evenDiffSet_four_mul_two]
          exact (hm1A.mono (by omega)).combine (hm1B.mono (by omega))
        · rw [hdiv4, hr2, oddDiffSet_four_mul_two]
          exact (hm2A.mono (by omega)).combine (hm3B.mono (by omega))
      · have hr3 : t % 4 = 3 := by omega
        obtain ⟨m₁, hm1A, hm1B⟩ := ih (2 * (t / 4) + 1) (by omega) (k - 1)
        obtain ⟨m₂, hm2A, hm2B⟩ := ih (2 * (t / 4) + 1) (by omega) k
        obtain ⟨m₃, hm3A, hm3B⟩ := ih (2 * (t / 4) + 2) (by omega) k
        obtain ⟨m₄, hm4A, hm4B⟩ := ih (2 * (t / 4) + 2) (by omega) (k + 1)
        let M := max (max m₁ m₂) (max m₃ m₄)
        refine ⟨M + 1, ?_, ?_⟩
        · rw [hdiv4, hr3, evenDiffSet_four_mul_three]
          exact (hm1A.mono (by omega)).combine (hm2B.mono (by omega))
        · rw [hdiv4, hr3, oddDiffSet_four_mul_three]
          exact (hm3A.mono (by omega)).combine (hm4B.mono (by omega))

private lemma tendsto_half_ceil_div :
    Tendsto (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hlo : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
    rw [show (1 : ℝ) / 2 - 0 / 2 = 1 / 2 by norm_num] at h0
    exact h0.congr (fun n ↦ by ring)
  have hhi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ) / 2)).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
    rw [show (1 : ℝ) / 2 + 0 / 2 = 1 / 2 by norm_num] at h0
    exact h0.congr (fun n ↦ by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) - 1 ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * ((n + 1) / 2) := by omega
      have hcast : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hsub : (1 : ℝ) / 2 - 1 / (2 * (n : ℝ)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by field_simp
    rw [hsub, div_le_div_iff₀ (by positivity) hn']
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have hnat : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
      exact_mod_cast hnat
    have hadd : (1 : ℝ) / 2 + 1 / (2 * (n : ℝ)) = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by field_simp
    rw [hadd, div_le_div_iff₀ hn' (by positivity)]
    nlinarith

private lemma tendsto_half_floor_div :
    Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hlo : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
    rw [show (1 : ℝ) / 2 - 0 / 2 = 1 / 2 by norm_num] at h0
    exact h0.congr (fun n ↦ by ring)
  have hhi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n / 2) + 1 := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hsub : (1 : ℝ) / 2 - 1 / (2 * (n : ℝ)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by field_simp
    rw [hsub, div_le_div_iff₀ (by positivity) hn']
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hnat : 2 * (n / 2) ≤ n := by omega
      exact_mod_cast hnat
    rw [div_le_div_iff₀ hn' (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- Helper: asymptotic density of $2 S_A \cup (2 S_B + 1)$ is $(d_A + d_B) / 2$. -/
theorem hasAsymptoticDensity_combine (S_A S_B : Set ℕ) {d_A d_B : ℝ}
    (hA : HasAsymptoticDensity S_A d_A) (hB : HasAsymptoticDensity S_B d_B) :
    HasAsymptoticDensity
      (((fun n ↦ 2 * n) '' S_A) ∪ ((fun n ↦ 2 * n + 1) '' S_B)) ((d_A + d_B) / 2) := by
  have heven : HasAsymptoticDensity ((fun n ↦ 2 * n) '' S_A) (d_A / 2) := by
    rw [hasAsymptoticDensity_iff] at hA ⊢
    have hcomp : Tendsto (fun n : ℕ ↦ natInitialDensity S_A ((n + 1) / 2)) atTop (𝓝 d_A) :=
      hA.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
    have hmul : Tendsto (fun n : ℕ ↦
        natInitialDensity S_A ((n + 1) / 2) * (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 (d_A / 2)) := by
      have h0 := hcomp.mul tendsto_half_ceil_div
      rw [show d_A * (1 / 2) = d_A / 2 by ring] at h0
      exact h0.congr (fun n ↦ by ring)
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hcount_even : natInitialCount ((fun m ↦ 2 * m) '' S_A) n =
        natInitialCount S_A ((n + 1) / 2) := by
      classical
      rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter]
      refine Finset.card_bij (fun x _ ↦ x / 2) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_image] at hx ⊢
        rcases hx with ⟨hxlt, m, hm, rfl⟩
        exact ⟨by omega, by convert hm using 1; omega⟩
      · intro x₁ hx₁ x₂ hx₂ hdiv
        simp only [Finset.mem_filter, Set.mem_image] at hx₁ hx₂
        rcases hx₁.2 with ⟨m₁, _, rfl⟩
        rcases hx₂.2 with ⟨m₂, _, rfl⟩
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_image] at hm ⊢
        exact ⟨2 * m, ⟨by omega, m, hm.2, rfl⟩, by omega⟩
    have hm_ne : (((n + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [natInitialDensity_def, natInitialDensity_def, hcount_even]
    field_simp
  have hodd : HasAsymptoticDensity ((fun n ↦ 2 * n + 1) '' S_B) (d_B / 2) := by
    rw [hasAsymptoticDensity_iff] at hB ⊢
    have hcomp : Tendsto (fun n : ℕ ↦ natInitialDensity S_B (n / 2)) atTop (𝓝 d_B) :=
      hB.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
    have hmul : Tendsto (fun n : ℕ ↦
        natInitialDensity S_B (n / 2) * ((n / 2 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 (d_B / 2)) := by
      have h0 := hcomp.mul tendsto_half_floor_div
      rw [show d_B * (1 / 2) = d_B / 2 by ring] at h0
      exact h0.congr (fun n ↦ by ring)
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hcount_odd : natInitialCount ((fun m ↦ 2 * m + 1) '' S_B) n =
        natInitialCount S_B (n / 2) := by
      classical
      rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter]
      refine Finset.card_bij (fun x _ ↦ x / 2) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_image] at hx ⊢
        rcases hx with ⟨hxlt, m, hm, rfl⟩
        exact ⟨by omega, by convert hm using 1; omega⟩
      · intro x₁ hx₁ x₂ hx₂ hdiv
        simp only [Finset.mem_filter, Set.mem_image] at hx₁ hx₂
        rcases hx₁.2 with ⟨m₁, _, rfl⟩
        rcases hx₂.2 with ⟨m₂, _, rfl⟩
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_image] at hm ⊢
        exact ⟨2 * m + 1, ⟨by omega, m, hm.2, rfl⟩, by omega⟩
    have hm_ne : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [natInitialDensity_def, natInitialDensity_def, hcount_odd]
    field_simp
  have hdisj : Disjoint ((fun n ↦ 2 * n) '' S_A) ((fun n ↦ 2 * n + 1) '' S_B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m₁, _, rfl⟩ ⟨m₂, _, h⟩
    dsimp only at h
    omega
  convert heven.union_disjoint hdisj hodd using 1
  ring

end Papers.arxiv_2309_00142
