module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, "Combinatorial proofs
   of theorems of Merca on the sum of different parts congruent to $r$ modulo $m$ in all
   partitions of $n$", arXiv:2303.06764v2 (arXiv:2303.06764), https://arxiv.org/abs/2303.06764v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Partition.PartMultiplicity
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Partition Statistics, Merca's Theorem 1.3, and Linear Transfer

Core partition statistics, Merca's recurrence relations for congruent and frequent distinct parts,
and finite-support linear transfer identities used throughout the formalization under standard Lean
axioms of `arXiv:2303.06764v2` (`arXiv:2303.06764`).

## Main declarations

- **Partition statistics**: `congruentPartSum` ($a_{r,m}(n)$), `frequentPartSum` ($s_m(n)$),
  `evenLengthPartitionCount` ($p_e(n)$), `oddLengthPartitionCount` ($p_o(n)$),
  `parityDiffPartitionCount` ($p_{e,o}(n)$), `evenLengthOverpartitionCount` ($\overline{p}_e(n)$),
  `oddLengthOverpartitionCount` ($\overline{p}_o(n)$),
  `parityDiffOverpartitionCount` ($\overline{p}_{e,o}(n)$), `distinctsCount` ($q(n)$),
  `oddDistinctsCount` ($q_{\mathrm{odd}}(n)$), `evenDistinctsCount` ($q_{\mathrm{even}}(n)$),
  `dysonRank` ($r(\lambda)$), `nonnegRankCount` ($N(n)$), `posRankCount` ($R(n)$),
  `IsGardenOfEden` and `gardenOfEdenCount` ($G(n)$), `andrewsGarvanCrank` ($cr(\lambda)$),
  `nonnegCrankCount` ($C(n)$), `posCrankCount` ($D(n)$), `negCrankCount`, and upstream
  `Nat.Partition.mex` ($\mathrm{mex}(\lambda)$).
- **Merca's Theorem 1.3**: `singleOverlinedCongruent`, `singleOverlinedCongruentEquiv`,
  `card_singleOverlinedCongruent`, `congruentPartSum_eq_finsum_card_singleOverlinedCongruent`,
  `merc_thm_1_3_i`, `merc_thm_1_3_ii`, and `merc_thm_1_3`, expressing $a_{r,m}(n)$ and $s_m(n)$ as
  weighted sums of partition counts $p(n - mj - r)$ and $p(n - mj)$ via Ballantine's overpartition
  and part-multiplicity bijections.
- **Linear transfer**: `congruentPartSum_linear_transfer` and `frequentPartSum_linear_transfer`,
  lifting finite-support identities on $p(N)$ directly to $a_{r,m}(n)$ and $s_m(n)$.

## Source correspondence

Corresponds to Sections 1, 2, 5, 6, and 7 definitions and Theorem 1.3 of
`main.tex` (`arXiv:2303.06764v2`, `arXiv:2303.06764`).

## Formalization Notes

None in the definitions or Theorem 1.3.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2303_06764

/-! ### Congruent and Frequent Distinct Part Sums -/

/-- Sum $a_{r,m}(n)$ of all distinct parts congruent to `r` modulo `m` across all partitions of
`n`. -/
def congruentPartSum (r m n : ℕ) : ℕ :=
  ∑ p : n.Partition, ∑ a ∈ p.parts.toFinset.filter (· ≡ r [MOD m]), a

theorem congruentPartSum_def (r m n : ℕ) :
    congruentPartSum r m n =
      ∑ p : n.Partition, ∑ a ∈ p.parts.toFinset.filter (· ≡ r [MOD m]), a :=
  rfl

@[simp]
theorem congruentPartSum_zero_right (r m : ℕ) : congruentPartSum r m 0 = 0 := by
  simp [congruentPartSum_def]

/-- When `n < r < m`, no partition of `n` contains a positive part congruent to `r` modulo `m`.
-/
theorem congruentPartSum_of_lt {r m n : ℕ} (hn : n < r) (hrm : r < m) :
    congruentPartSum r m n = 0 := by
  rw [congruentPartSum_def]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun a ha ↦ ?_
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at ha
  have hale : a ≤ n := p.le_of_mem_parts ha.1
  have hmod : a % m = r % m := ha.2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hrm] at hmod
  omega

/-- Sum $s_m(n)$ of all distinct parts occurring at least `m` times across all partitions of `n`.
-/
def frequentPartSum (m n : ℕ) : ℕ :=
  ∑ p : n.Partition, ∑ a ∈ p.parts.toFinset.filter (m ≤ p.parts.count ·), a

theorem frequentPartSum_def (m n : ℕ) :
    frequentPartSum m n =
      ∑ p : n.Partition, ∑ a ∈ p.parts.toFinset.filter (m ≤ p.parts.count ·), a :=
  rfl

@[simp]
theorem frequentPartSum_zero_right (m : ℕ) : frequentPartSum m 0 = 0 := by
  simp [frequentPartSum_def]

/-- When `n < m`, no part can appear `m` times in a partition of `n`. -/
theorem frequentPartSum_of_lt {m n : ℕ} (hnm : n < m) :
    frequentPartSum m n = 0 := by
  rw [frequentPartSum_def]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun a ha ↦ ?_
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at ha
  have hapos : 0 < a := p.parts_pos ha.1
  have hrep : Multiset.replicate (p.parts.count a) a ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
  have hle : m * 1 ≤ p.parts.count a * a := Nat.mul_le_mul ha.2 hapos
  omega

/-! ### Parity-Difference and Restricted Partition Counts -/

/-- Number $p_e(n)$ of partitions of `n` having an even number of parts. -/
def evenLengthPartitionCount (n : ℕ) : ℕ :=
  #{p : n.Partition | Even p.parts.card}

theorem evenLengthPartitionCount_def (n : ℕ) :
    evenLengthPartitionCount n = #{p : n.Partition | Even p.parts.card} :=
  rfl

@[simp]
theorem evenLengthPartitionCount_zero : evenLengthPartitionCount 0 = 1 := by
  rw [evenLengthPartitionCount_def, Finset.filter_true_of_mem (fun p _ ↦ by simp),
    Finset.card_univ]
  exact Fintype.card_unique

/-- Number $p_o(n)$ of partitions of `n` having an odd number of parts. -/
def oddLengthPartitionCount (n : ℕ) : ℕ :=
  #{p : n.Partition | Odd p.parts.card}

theorem oddLengthPartitionCount_def (n : ℕ) :
    oddLengthPartitionCount n = #{p : n.Partition | Odd p.parts.card} :=
  rfl

@[simp]
theorem oddLengthPartitionCount_zero : oddLengthPartitionCount 0 = 0 := by
  rw [oddLengthPartitionCount_def, Finset.filter_false_of_mem (fun p _ ↦ by simp),
    Finset.card_empty]

/-- Parity difference $p_{e,o}(n) = p_e(n) - p_o(n)$ of partitions of `n`. -/
def parityDiffPartitionCount (n : ℕ) : ℤ :=
  (evenLengthPartitionCount n : ℤ) - (oddLengthPartitionCount n : ℤ)

theorem parityDiffPartitionCount_def (n : ℕ) :
    parityDiffPartitionCount n =
      (evenLengthPartitionCount n : ℤ) - (oddLengthPartitionCount n : ℤ) :=
  rfl

@[simp]
theorem parityDiffPartitionCount_zero : parityDiffPartitionCount 0 = 1 := by
  simp [parityDiffPartitionCount_def]

/-- Signed sum formula $p_{e,o}(n) = \sum_{\lambda \vdash n} (-1)^{\ell(\lambda)}$. -/
theorem parityDiffPartitionCount_eq_sum_neg_one_pow (n : ℕ) :
    parityDiffPartitionCount n = ∑ p : n.Partition, (-1 : ℤ) ^ p.parts.card := by
  rw [parityDiffPartitionCount_def, evenLengthPartitionCount_def, oddLengthPartitionCount_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset n.Partition)
      (fun p ↦ Even p.parts.card)]
  have heven : ∑ p ∈ {p : n.Partition | Even p.parts.card}, (-1 : ℤ) ^ p.parts.card =
      (#{p : n.Partition | Even p.parts.card} : ℤ) := by
    calc ∑ p ∈ {p : n.Partition | Even p.parts.card}, (-1 : ℤ) ^ p.parts.card
        = ∑ _ ∈ {p : n.Partition | Even p.parts.card}, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          exact (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = (#{p : n.Partition | Even p.parts.card} : ℤ) := by simp
  have hodd : ∑ p ∈ {p : n.Partition | ¬ Even p.parts.card}, (-1 : ℤ) ^ p.parts.card =
      -(#{p : n.Partition | Odd p.parts.card} : ℤ) := by
    rw [Finset.filter_congr (q := fun p : n.Partition ↦ Odd p.parts.card)
      (fun _ _ ↦ Nat.not_even_iff_odd)]
    calc ∑ p ∈ {p : n.Partition | Odd p.parts.card}, (-1 : ℤ) ^ p.parts.card
        = ∑ _ ∈ {p : n.Partition | Odd p.parts.card}, (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          exact (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = -(#{p : n.Partition | Odd p.parts.card} : ℤ) := by simp
  rw [heven, hodd, sub_eq_add_neg]

/-- Number $\overline{p}_e(n)$ of overpartitions of `n` having an even number of parts. -/
def evenLengthOverpartitionCount (n : ℕ) : ℕ :=
  ((Nat.Partition.overpartitions n).filter fun x ↦ Even x.1.parts.card).card

theorem evenLengthOverpartitionCount_def (n : ℕ) :
    evenLengthOverpartitionCount n =
      ((Nat.Partition.overpartitions n).filter fun x ↦ Even x.1.parts.card).card :=
  rfl

/-- Number $\overline{p}_o(n)$ of overpartitions of `n` having an odd number of parts. -/
def oddLengthOverpartitionCount (n : ℕ) : ℕ :=
  ((Nat.Partition.overpartitions n).filter fun x ↦ Odd x.1.parts.card).card

theorem oddLengthOverpartitionCount_def (n : ℕ) :
    oddLengthOverpartitionCount n =
      ((Nat.Partition.overpartitions n).filter fun x ↦ Odd x.1.parts.card).card :=
  rfl

/-- Parity difference $\overline{p}_{e,o}(n) = \overline{p}_e(n) - \overline{p}_o(n)$ of
overpartitions of `n`. -/
def parityDiffOverpartitionCount (n : ℕ) : ℤ :=
  (evenLengthOverpartitionCount n : ℤ) - (oddLengthOverpartitionCount n : ℤ)

theorem parityDiffOverpartitionCount_def (n : ℕ) :
    parityDiffOverpartitionCount n =
      (evenLengthOverpartitionCount n : ℤ) - (oddLengthOverpartitionCount n : ℤ) :=
  rfl

/-- Signed sum formula $\overline{p}_{e,o}(n) =
\sum_{(\lambda, S) \in \overline{\mathcal{P}}(n)} (-1)^{\ell(\lambda)}$. -/
theorem parityDiffOverpartitionCount_eq_sum_neg_one_pow (n : ℕ) :
    parityDiffOverpartitionCount n =
      ∑ x ∈ Nat.Partition.overpartitions n, (-1 : ℤ) ^ x.1.parts.card := by
  rw [parityDiffOverpartitionCount_def, evenLengthOverpartitionCount_def,
    oddLengthOverpartitionCount_def,
    ← Finset.sum_filter_add_sum_filter_not (Nat.Partition.overpartitions n)
      (fun x ↦ Even x.1.parts.card)]
  have heven : ∑ x ∈ (Nat.Partition.overpartitions n).filter (fun x ↦ Even x.1.parts.card),
      (-1 : ℤ) ^ x.1.parts.card =
      (((Nat.Partition.overpartitions n).filter (fun x ↦ Even x.1.parts.card)).card : ℤ) := by
    calc ∑ x ∈ (Nat.Partition.overpartitions n).filter (fun x ↦ Even x.1.parts.card),
          (-1 : ℤ) ^ x.1.parts.card
        = ∑ _ ∈ (Nat.Partition.overpartitions n).filter (fun x ↦ Even x.1.parts.card),
          (1 : ℤ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          exact (Finset.mem_filter.mp hx).2.neg_one_pow
      _ = (((Nat.Partition.overpartitions n).filter (fun x ↦ Even x.1.parts.card)).card : ℤ) := by
          simp
  have hodd : ∑ x ∈ (Nat.Partition.overpartitions n).filter (fun x ↦ ¬ Even x.1.parts.card),
      (-1 : ℤ) ^ x.1.parts.card =
      -(((Nat.Partition.overpartitions n).filter (fun x ↦ Odd x.1.parts.card)).card : ℤ) := by
    rw [Finset.filter_congr (q := fun x : n.Partition × Finset ℕ ↦ Odd x.1.parts.card)
      (fun _ _ ↦ Nat.not_even_iff_odd)]
    calc ∑ x ∈ (Nat.Partition.overpartitions n).filter (fun x ↦ Odd x.1.parts.card),
          (-1 : ℤ) ^ x.1.parts.card
        = ∑ _ ∈ (Nat.Partition.overpartitions n).filter (fun x ↦ Odd x.1.parts.card),
          (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          exact (Finset.mem_filter.mp hx).2.neg_one_pow
      _ = -(((Nat.Partition.overpartitions n).filter (fun x ↦ Odd x.1.parts.card)).card : ℤ) := by
          simp
  rw [heven, hodd, sub_eq_add_neg]

/-- Number $q(n)$ of partitions of `n` into distinct parts. -/
def distinctsCount (n : ℕ) : ℕ :=
  (Nat.Partition.distincts n).card

theorem distinctsCount_def (n : ℕ) : distinctsCount n = (Nat.Partition.distincts n).card :=
  rfl

@[simp]
theorem distinctsCount_zero : distinctsCount 0 = 1 := by
  rw [distinctsCount_def]
  have huniv : Nat.Partition.distincts 0 = Finset.univ := by
    ext p
    simp [Nat.Partition.distincts]
  rw [huniv, Finset.card_univ]
  exact Fintype.card_unique

/-- Number $q_{\mathrm{odd}}(n)$ of partitions of `n` into distinct odd parts. -/
def oddDistinctsCount (n : ℕ) : ℕ :=
  (Nat.Partition.oddDistincts n).card

theorem oddDistinctsCount_def (n : ℕ) :
    oddDistinctsCount n = (Nat.Partition.oddDistincts n).card :=
  rfl

@[simp]
theorem oddDistinctsCount_zero : oddDistinctsCount 0 = 1 := by
  rw [oddDistinctsCount_def]
  have huniv : Nat.Partition.oddDistincts 0 = Finset.univ := by
    ext p
    simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
      Nat.Partition.distincts]
  rw [huniv, Finset.card_univ]
  exact Fintype.card_unique

/-- Finset of partitions of `n` into distinct even parts. -/
def evenDistincts (n : ℕ) : Finset n.Partition :=
  Nat.Partition.distincts n ∩ Nat.Partition.restricted n Even

theorem evenDistincts_def (n : ℕ) :
    evenDistincts n = Nat.Partition.distincts n ∩ Nat.Partition.restricted n Even :=
  rfl

@[simp, grind =]
theorem mem_evenDistincts {n : ℕ} {p : n.Partition} :
    p ∈ evenDistincts n ↔ p.parts.Nodup ∧ ∀ a ∈ p.parts, Even a := by
  simp [evenDistincts_def, Nat.Partition.distincts, Nat.Partition.restricted]

/-- Number $q_{\mathrm{even}}(n)$ of partitions of `n` into distinct even parts. -/
def evenDistinctsCount (n : ℕ) : ℕ :=
  (evenDistincts n).card

theorem evenDistinctsCount_def (n : ℕ) : evenDistinctsCount n = (evenDistincts n).card :=
  rfl

@[simp]
theorem evenDistinctsCount_zero : evenDistinctsCount 0 = 1 := by
  rw [evenDistinctsCount_def]
  have huniv : evenDistincts 0 = Finset.univ := by
    ext p
    rw [Subsingleton.elim p default]
    simp
  rw [huniv, Finset.card_univ]
  exact Fintype.card_unique

/-! ### Dyson's Rank and Garden of Eden Partitions -/

/-- Dyson's rank $r(\lambda) = \lambda_1 - \ell(\lambda)$ of an integer partition `p`. -/
def dysonRank {n : ℕ} (p : n.Partition) : ℤ :=
  (p.largestPart : ℤ) - (p.parts.card : ℤ)

theorem dysonRank_def {n : ℕ} (p : n.Partition) :
    dysonRank p = (p.largestPart : ℤ) - (p.parts.card : ℤ) :=
  rfl

@[simp]
theorem dysonRank_zero (p : Nat.Partition 0) : dysonRank p = 0 := by
  simp [dysonRank_def]

/-- Conjugation negates Dyson's rank: $r(\lambda') = -r(\lambda)$. -/
@[simp]
theorem dysonRank_conjugate {n : ℕ} (p : n.Partition) :
    dysonRank p.conjugate = -dysonRank p := by
  rw [dysonRank_def, dysonRank_def, Nat.Partition.largestPart_conjugate,
    Nat.Partition.card_conjugate_parts]
  ring

/-- Number $N(n)$ of partitions of `n` with nonnegative Dyson rank ($r(\lambda) \ge 0$). -/
def nonnegRankCount (n : ℕ) : ℕ :=
  #{p : n.Partition | 0 ≤ dysonRank p}

theorem nonnegRankCount_def (n : ℕ) :
    nonnegRankCount n = #{p : n.Partition | 0 ≤ dysonRank p} :=
  rfl

@[simp]
theorem nonnegRankCount_zero : nonnegRankCount 0 = 1 := by
  rw [nonnegRankCount_def, Finset.filter_true_of_mem (fun p _ ↦ by simp), Finset.card_univ]
  exact Fintype.card_unique

/-- Number $R(n)$ of partitions of `n` with strictly positive Dyson rank ($r(\lambda) > 0$). -/
def posRankCount (n : ℕ) : ℕ :=
  #{p : n.Partition | 0 < dysonRank p}

theorem posRankCount_def (n : ℕ) :
    posRankCount n = #{p : n.Partition | 0 < dysonRank p} :=
  rfl

@[simp]
theorem posRankCount_zero : posRankCount 0 = 0 := by
  rw [posRankCount_def, Finset.filter_false_of_mem (fun p _ ↦ by simp), Finset.card_empty]

/-- Number of partitions of `n` with strictly negative Dyson rank ($r(\lambda) < 0$). -/
def negRankCount (n : ℕ) : ℕ :=
  #{p : n.Partition | dysonRank p < 0}

theorem negRankCount_def (n : ℕ) :
    negRankCount n = #{p : n.Partition | dysonRank p < 0} :=
  rfl

/-- Partition conjugation yields $R(n) = |\{\lambda \vdash n \mid r(\lambda) < 0\}|$. -/
theorem posRankCount_eq_negRankCount (n : ℕ) : posRankCount n = negRankCount n := by
  rw [posRankCount_def, negRankCount_def]
  refine Finset.card_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dysonRank_conjugate] at hp ⊢
    omega
  · intro p₁ _ p₂ _ h
    calc p₁ = p₁.conjugate.conjugate := p₁.conjugate_conjugate.symm
      _ = p₂.conjugate.conjugate := congrArg Nat.Partition.conjugate h
      _ = p₂ := p₂.conjugate_conjugate
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨q.conjugate, ?_, q.conjugate_conjugate⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dysonRank_conjugate]
    omega

/-- Total partition count splits as $p(n) = N(n) + R(n)$. -/
theorem nonnegRankCount_add_posRankCount (n : ℕ) :
    (nonnegRankCount n : ℤ) + (posRankCount n : ℤ) = (Fintype.card n.Partition : ℤ) := by
  rw [posRankCount_eq_negRankCount, nonnegRankCount_def, negRankCount_def]
  have hneg : #{p : n.Partition | ¬ (0 ≤ dysonRank p)} = #{p : n.Partition | dysonRank p < 0} :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ not_le)
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n.Partition))
    (fun p ↦ 0 ≤ dysonRank p)
  rw [hneg, Finset.card_univ] at hcard
  exact_mod_cast hcard

/-- A partition `p` is a Garden of Eden partition if it is nonempty and every part `a` of `p`
satisfies $a < \ell(p) - 1$ (in $\mathbb{Z}$). -/
def IsGardenOfEden {n : ℕ} (p : n.Partition) : Prop :=
  p.parts ≠ 0 ∧ ∀ a ∈ p.parts, (a : ℤ) < (p.parts.card : ℤ) - 1

theorem isGardenOfEden_def {n : ℕ} (p : n.Partition) :
    IsGardenOfEden p ↔ p.parts ≠ 0 ∧ ∀ a ∈ p.parts, (a : ℤ) < (p.parts.card : ℤ) - 1 :=
  Iff.rfl

/-- Decidability of `IsGardenOfEden p`. -/
instance instDecidableIsGardenOfEden {n : ℕ} (p : n.Partition) : Decidable (IsGardenOfEden p) :=
  inferInstanceAs (Decidable (p.parts ≠ 0 ∧ ∀ a ∈ p.parts, (a : ℤ) < (p.parts.card : ℤ) - 1))

/-- Characterization of Garden of Eden partitions as those with Dyson rank at most `-2`. -/
theorem isGardenOfEden_iff_dysonRank_le_neg_two {n : ℕ} (p : n.Partition) :
    IsGardenOfEden p ↔ dysonRank p ≤ -2 := by
  rw [isGardenOfEden_def, dysonRank_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : p = default := Subsingleton.elim p default
    simp
  · have hne : p.parts ≠ 0 := fun h0 ↦ by
      have hs := p.parts_sum
      rw [h0, Multiset.sum_zero] at hs
      omega
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hne, ?_⟩⟩
    · have hmem := p.largestPart_mem_parts hn
      have hlt := h.2 p.largestPart hmem
      omega
    · intro a ha
      have hale : a ≤ p.largestPart := p.le_largestPart_of_mem ha
      omega

/-- Number $G(n)$ of Garden of Eden partitions of `n`. -/
def gardenOfEdenCount (n : ℕ) : ℕ :=
  #{p : n.Partition | IsGardenOfEden p}

theorem gardenOfEdenCount_def (n : ℕ) :
    gardenOfEdenCount n = #{p : n.Partition | IsGardenOfEden p} :=
  rfl

@[simp]
theorem gardenOfEdenCount_zero : gardenOfEdenCount 0 = 0 := by
  rw [gardenOfEdenCount_def,
    Finset.filter_false_of_mem (fun p _ ↦ by simp [isGardenOfEden_iff_dysonRank_le_neg_two]),
    Finset.card_empty]

/-! ### Andrews–Garvan Crank and Minimal Excludant -/

/-- Number $w(\lambda)$ of parts in `p` strictly greater than the multiplicity $m_\lambda(1)$ of
`1` in `p`. -/
def crankGtOneCount {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (p.parts.count 1 < ·)).card

theorem crankGtOneCount_def {n : ℕ} (p : n.Partition) :
    crankGtOneCount p = (p.parts.filter (p.parts.count 1 < ·)).card :=
  rfl

@[simp]
theorem crankGtOneCount_zero (p : Nat.Partition 0) : crankGtOneCount p = 0 := by
  simp [crankGtOneCount_def]

/-- Andrews–Garvan crank $cr(\lambda)$ of an integer partition `p`. -/
def andrewsGarvanCrank {n : ℕ} (p : n.Partition) : ℤ :=
  if p.parts.count 1 = 0 then (p.largestPart : ℤ)
  else (crankGtOneCount p : ℤ) - (p.parts.count 1 : ℤ)

theorem andrewsGarvanCrank_def {n : ℕ} (p : n.Partition) :
    andrewsGarvanCrank p =
      if p.parts.count 1 = 0 then (p.largestPart : ℤ)
      else (crankGtOneCount p : ℤ) - (p.parts.count 1 : ℤ) :=
  rfl

@[simp]
theorem andrewsGarvanCrank_zero (p : Nat.Partition 0) : andrewsGarvanCrank p = 0 := by
  simp [andrewsGarvanCrank_def]

/-- Number $C(n)$ of partitions of `n` with nonnegative crank ($cr(\lambda) \ge 0$). -/
def nonnegCrankCount (n : ℕ) : ℕ :=
  #{p : n.Partition | 0 ≤ andrewsGarvanCrank p}

theorem nonnegCrankCount_def (n : ℕ) :
    nonnegCrankCount n = #{p : n.Partition | 0 ≤ andrewsGarvanCrank p} :=
  rfl

@[simp]
theorem nonnegCrankCount_zero : nonnegCrankCount 0 = 1 := by
  rw [nonnegCrankCount_def, Finset.filter_true_of_mem (fun p _ ↦ by simp), Finset.card_univ]
  exact Fintype.card_unique

/-- Number $D(n)$ of partitions of `n` with strictly positive crank ($cr(\lambda) > 0$). -/
def posCrankCount (n : ℕ) : ℕ :=
  #{p : n.Partition | 0 < andrewsGarvanCrank p}

theorem posCrankCount_def (n : ℕ) :
    posCrankCount n = #{p : n.Partition | 0 < andrewsGarvanCrank p} :=
  rfl

@[simp]
theorem posCrankCount_zero : posCrankCount 0 = 0 := by
  rw [posCrankCount_def, Finset.filter_false_of_mem (fun p _ ↦ by simp), Finset.card_empty]

/-- Number of partitions of `n` with strictly negative crank ($cr(\lambda) < 0$). -/
def negCrankCount (n : ℕ) : ℕ :=
  #{p : n.Partition | andrewsGarvanCrank p < 0}

theorem negCrankCount_def (n : ℕ) :
    negCrankCount n = #{p : n.Partition | andrewsGarvanCrank p < 0} :=
  rfl

@[simp]
theorem negCrankCount_zero : negCrankCount 0 = 0 := by
  rw [negCrankCount_def, Finset.filter_false_of_mem (fun p _ ↦ by simp), Finset.card_empty]

/-- Partition count decomposition $p(n) = C(n) + |\{\lambda \vdash n \mid cr(\lambda) < 0\}|$. -/
theorem nonnegCrankCount_add_negCrankCount (n : ℕ) :
    (nonnegCrankCount n : ℤ) + (negCrankCount n : ℤ) = (Fintype.card n.Partition : ℤ) := by
  rw [nonnegCrankCount_def, negCrankCount_def]
  have hneg : #{p : n.Partition | ¬ (0 ≤ andrewsGarvanCrank p)} =
      #{p : n.Partition | andrewsGarvanCrank p < 0} :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ not_le)
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n.Partition))
    (fun p ↦ 0 ≤ andrewsGarvanCrank p)
  rw [hneg, Finset.card_univ] at hcard
  exact_mod_cast hcard

/-! ### Ballantine's Single-Overlined Congruent Overpartition Set $\mathcal{A}_{r,j,m}(n)$ -/

/-- Ballantine's finite set $\mathcal{A}_{r,j,m}(n)$ of overpartitions `(p, S)` of `n` in which
`S` is the singleton `{m * j + r}`. -/
def singleOverlinedCongruent (r j m n : ℕ) : Finset (n.Partition × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦ x.2 = {m * j + r}

theorem singleOverlinedCongruent_def (r j m n : ℕ) :
    singleOverlinedCongruent r j m n =
      (Nat.Partition.overpartitions n).filter fun x ↦ x.2 = {m * j + r} :=
  rfl

@[simp, grind =]
theorem mem_singleOverlinedCongruent {r j m n : ℕ} {x : n.Partition × Finset ℕ} :
    x ∈ singleOverlinedCongruent r j m n ↔ m * j + r ∈ x.1.parts ∧ x.2 = {m * j + r} := by
  simp only [singleOverlinedCongruent_def, Finset.mem_filter, Nat.Partition.mem_overpartitions,
    Nat.Partition.isOverpartition_iff]
  constructor
  · rintro ⟨hsub, hS⟩
    refine ⟨?_, hS⟩
    have hmem : m * j + r ∈ x.2 := by simp [hS]
    exact Multiset.mem_toFinset.mp (hsub hmem)
  · rintro ⟨hmem, hS⟩
    refine ⟨?_, hS⟩
    rw [hS, Finset.singleton_subset_iff, Multiset.mem_toFinset]
    exact hmem

/-- Ballantine's overlined-part removal bijection
$\mathcal{A}_{r,j,m}(n) \simeq \mathcal{P}(n - mj - r)$ for $0 < mj + r \le n$. -/
def singleOverlinedCongruentEquiv {r j m n : ℕ} (hpos : 0 < m * j + r) (hle : m * j + r ≤ n) :
    {x : n.Partition × Finset ℕ // x ∈ singleOverlinedCongruent r j m n} ≃
      (n - (m * j + r)).Partition where
  toFun x :=
    have hmem : m * j + r ∈ x.1.1.parts := (mem_singleOverlinedCongruent.mp x.2).1
    { parts := x.1.1.parts.erase (m * j + r)
      parts_pos := fun ha ↦ x.1.1.parts_pos (Multiset.mem_of_mem_erase ha)
      parts_sum := by
        have h := congrArg Multiset.sum (Multiset.cons_erase hmem)
        rw [Multiset.sum_cons, x.1.1.parts_sum] at h
        omega }
  invFun q :=
    ⟨({ parts := (m * j + r) ::ₘ q.parts
        parts_pos := fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hpos) q.parts_pos
        parts_sum := by rw [Multiset.sum_cons, q.parts_sum]; omega },
      {m * j + r}),
      mem_singleOverlinedCongruent.mpr ⟨Multiset.mem_cons_self _ _, rfl⟩⟩
  left_inv x := by
    obtain ⟨⟨p, S⟩, hx⟩ := x
    obtain ⟨hmem, rfl⟩ := mem_singleOverlinedCongruent.mp hx
    exact Subtype.ext (Prod.ext (Nat.Partition.ext (Multiset.cons_erase hmem)) rfl)
  right_inv q := Nat.Partition.ext (Multiset.erase_cons_head (m * j + r) q.parts)

/-- Cardinality of $\mathcal{A}_{r,j,m}(n)$ equals $p(n - mj - r)$ when $0 < mj + r \le n$. -/
theorem card_singleOverlinedCongruent {r j m n : ℕ} (hpos : 0 < m * j + r)
    (hle : m * j + r ≤ n) :
    (singleOverlinedCongruent r j m n).card = Fintype.card (n - (m * j + r)).Partition := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (singleOverlinedCongruentEquiv hpos hle)

/-- Identification of `#{p : n.Partition | 1 ≤ p.parts.count (m * j + r)}` with the cardinality of
Ballantine's single-overlined overpartition set $\mathcal{A}_{r,j,m}(n)$. -/
theorem card_filter_one_le_count_eq_card_singleOverlinedCongruent (r j m n : ℕ) :
    #{p : n.Partition | 1 ≤ p.parts.count (m * j + r)} =
      (singleOverlinedCongruent r j m n).card := by
  refine Finset.card_nbij (fun p ↦ (p, {m * j + r})) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Multiset.one_le_count_iff_mem] at hp
    exact Finset.mem_coe.mpr (mem_singleOverlinedCongruent.mpr ⟨hp.2, rfl⟩)
  · intro p₁ _ p₂ _ h
    exact (Prod.mk.inj h).1
  · intro x hx
    rw [Finset.mem_coe] at hx
    obtain ⟨hmem, hS⟩ := mem_singleOverlinedCongruent.mp hx
    exact ⟨x.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Multiset.one_le_count_iff_mem.mpr hmem⟩),
      Prod.ext rfl hS.symm⟩

/-- Vanishing of $\mathcal{A}_{r,j,m}(n)$ when $n < m * j + r$. -/
theorem card_singleOverlinedCongruent_of_lt {r j m n : ℕ} (hlt : n < m * j + r) :
    (singleOverlinedCongruent r j m n).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hle := x.1.le_of_mem_parts (mem_singleOverlinedCongruent.mp hx).1
  omega

/-! ### Finite-Support `finsum` Reduction Helpers -/

/-- Reduces `∑ᶠ j ∈ Set.Ici 1, f j` to `∑ j ∈ Finset.Icc 1 N, f j` when `f j = 0` for `N < j`. -/
theorem finsum_ici_one_eq_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N : ℕ}
    (hN : ∀ j, N < j → f j = 0) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), f j = ∑ j ∈ Finset.Icc 1 N, f j := by
  rw [← finsum_mem_finset_eq_sum f (Finset.Icc 1 N)]
  refine finsum_congr fun j ↦ ?_
  simp only [Set.mem_Ici, Finset.mem_Icc]
  by_cases hj1 : 1 ≤ j <;> by_cases hjN : j ≤ N
  · simp [hj1, hjN]
  · simp [hj1, hjN, hN j (by omega)]
  · simp [hj1]
  · simp [hj1]

/-- Reduces a one-sided `finsum` with `Int.extendZero g (n - d j)` to `Finset.range B`. -/
theorem finsum_extendZero_sub_eq_sum_range {M : Type*} [AddCommMonoid M] (c : ℕ → ℤ) (g : ℕ → M)
    [Module ℤ M] {d : ℕ → ℕ} {n B : ℕ} (hB : ∀ j, B ≤ j → n < d j) :
    (∑ᶠ j : ℕ, c j • Int.extendZero g ((n : ℤ) - (d j : ℤ))) =
      ∑ j ∈ Finset.range B, c j • Int.extendZero g ((n : ℤ) - (d j : ℤ)) := by
  refine Int.finsum_eq_sum_range fun j hj ↦ ?_
  rw [Int.extendZero_of_neg _ (by have := hB j hj; omega), smul_zero]

/-- Reduces a `Set.Ici 1` `finsum` with `Int.extendZero g (n - d j)` to `Finset.Icc 1 N`. -/
theorem finsum_ici_one_extendZero_sub_eq_sum_Icc {M : Type*} [AddCommMonoid M] (c : ℕ → ℤ)
    (g : ℕ → M) [Module ℤ M] {d : ℕ → ℕ} {n N : ℕ} (hN : ∀ j, N < j → n < d j) :
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), c j • Int.extendZero g ((n : ℤ) - (d j : ℤ))) =
      ∑ j ∈ Finset.Icc 1 N, c j • Int.extendZero g ((n : ℤ) - (d j : ℤ)) := by
  refine finsum_ici_one_eq_sum_Icc _ fun j hj ↦ ?_
  rw [Int.extendZero_of_neg _ (by have := hN j hj; omega), smul_zero]

/-! ### Merca's Theorem 1.3 and Finite-Support Linear Transfer -/

/-- Ballantine's overpartition decomposition $a_{r,m}(n) = \sum_{j=0}^\infty (mj + r)
|\mathcal{A}_{r,j,m}(n)|$ for $0 \le r < m$. -/
theorem congruentPartSum_eq_finsum_card_singleOverlinedCongruent {m r : ℕ} (hrm : r < m) (n : ℕ) :
    congruentPartSum r m n =
      ∑ᶠ j : ℕ, (m * j + r) * (singleOverlinedCongruent r j m n).card := by
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hrm
  rw [congruentPartSum_def]
  have hpart : ∀ p : n.Partition,
      (∑ a ∈ p.parts.toFinset.filter (· ≡ r [MOD m]), a) =
        ∑ a ∈ Finset.Icc 1 n,
          if 1 ≤ p.parts.count a ∧ a ≡ r [MOD m] then a else 0 := by
    intro p
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_Icc,
      Multiset.one_le_count_iff_mem]
    exact ⟨fun ⟨ha, hmod⟩ ↦ ⟨⟨p.parts_pos ha, p.le_of_mem_parts ha⟩, ⟨ha, hmod⟩⟩,
      fun ⟨_, ha, hmod⟩ ↦ ⟨ha, hmod⟩⟩
  simp_rw [hpart]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.Icc 1 n,
      (∑ p : n.Partition, if 1 ≤ p.parts.count a ∧ a ≡ r [MOD m] then a else 0) =
        if a ≡ r [MOD m] then a * #{p : n.Partition | 1 ≤ p.parts.count a} else 0 := by
    intro a _
    by_cases hmod : a ≡ r [MOD m]
    · simp only [hmod, and_true, ↓reduceIte, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    · simp [hmod]
  rw [Finset.sum_congr rfl hinner]
  have hrange_Icc : (∑ a ∈ Finset.Icc 1 n,
        if a ≡ r [MOD m] then a * #{p : n.Partition | 1 ≤ p.parts.count a} else 0) =
      ∑ a ∈ Finset.range (n + 1),
        if a ≡ r [MOD m] then a * #{p : n.Partition | 1 ≤ p.parts.count a} else 0 := by
    conv_rhs => rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    rw [zero_mul, ite_self, zero_add, ← Finset.Ico_succ_right_eq_Icc]
    rfl
  rw [hrange_Icc]
  let S := (Finset.range (n + 1)).filter fun j ↦ m * j + r ≤ n
  have hbij : (∑ a ∈ Finset.range (n + 1),
        if a ≡ r [MOD m] then a * #{p : n.Partition | 1 ≤ p.parts.count a} else 0) =
      ∑ j ∈ S, (m * j + r) * (singleOverlinedCongruent r j m n).card := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun j ↦ m * j + r) ?_ ?_ ?_ fun j _ ↦ ?_
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.ModEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
    · intro j₁ _ j₂ _ h
      dsimp only at h
      exact Nat.mul_left_cancel hmpos (by omega)
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
      have hmod : a % m = r := by
        have h' : a % m = r % m := ha.2
        rwa [Nat.mod_eq_of_lt hrm] at h'
      have hdiv : m * (a / m) + r = a := by have := Nat.div_add_mod a m; omega
      refine ⟨a / m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩),
        hdiv⟩
      · have := Nat.div_le_self a m; omega
      · omega
    · rw [card_filter_one_le_count_eq_card_singleOverlinedCongruent]
  have hS : (∑ j ∈ Finset.range (n + 1), (m * j + r) * (singleOverlinedCongruent r j m n).card) =
      ∑ j ∈ S, (m * j + r) * (singleOverlinedCongruent r j m n).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j ↦ m * j + r ≤ n)]
    have hzero : ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ m * j + r ≤ n),
        (m * j + r) * (singleOverlinedCongruent r j m n).card = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      rw [card_singleOverlinedCongruent_of_lt (by omega), mul_zero]
    rw [hzero, add_zero]
  rw [hbij, ← hS, Int.finsum_eq_sum_range]
  intro j hj
  have hlt : n < m * j + r :=
    lt_of_lt_of_le (by omega) (le_trans (Nat.le_mul_of_pos_left j hmpos) (Nat.le_add_right _ _))
  rw [card_singleOverlinedCongruent_of_lt hlt, mul_zero]

/-- Weighted partition-count expansion of $a_{r,m}(n)$ for $0 \le r < m$:
$a_{r,m}(n) = \sum_{j=0}^\infty (mj + r) p(n - mj - r)$. -/
theorem merc_thm_1_3_i {m r : ℕ} (hrm : r < m) (n : ℕ) :
    (congruentPartSum r m n : ℤ) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hrm
  rw [congruentPartSum_eq_finsum_card_singleOverlinedCongruent hrm n]
  have hfin : (∑ᶠ j : ℕ, (m * j + r) * (singleOverlinedCongruent r j m n).card) =
      ∑ j ∈ Finset.range (n + 1), (m * j + r) * (singleOverlinedCongruent r j m n).card := by
    refine Int.finsum_eq_sum_range fun j hj ↦ ?_
    have hlt : n < m * j + r :=
      lt_of_lt_of_le (by omega) (le_trans (Nat.le_mul_of_pos_left j hmpos) (Nat.le_add_right _ _))
    rw [card_singleOverlinedCongruent_of_lt hlt, mul_zero]
  rw [hfin, Nat.cast_sum, Int.finsum_eq_sum_range (B := n + 1)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (m * j + r) with hz | hpos
    · rw [hz, zero_mul, Nat.cast_zero, zero_mul]
    · rcases le_or_gt (m * j + r) n with hle | hlt
      · rw [card_singleOverlinedCongruent hpos hle, Nat.cast_mul,
          Int.extendZero_of_nonneg _ (by omega),
          show ((n : ℤ) - ((m * j + r : ℕ) : ℤ)).toNat = n - (m * j + r) by omega]
      · rw [card_singleOverlinedCongruent_of_lt hlt, mul_zero, Nat.cast_zero,
          Int.extendZero_of_neg _ (by omega), mul_zero]
  · intro j hj
    have hlt : n < m * j + r :=
      lt_of_lt_of_le (by omega) (le_trans (Nat.le_mul_of_pos_left j hmpos) (Nat.le_add_right _ _))
    rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-- Weighted partition-count expansion of $s_m(n)$ for $0 < m$:
$s_m(n) = \sum_{j=0}^\infty j p(n - mj)$. -/
theorem merc_thm_1_3_ii {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (frequentPartSum m n : ℤ) =
      ∑ᶠ j : ℕ, (j : ℤ) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  rw [frequentPartSum_def]
  have hpart : ∀ p : n.Partition,
      (∑ a ∈ p.parts.toFinset.filter (m ≤ p.parts.count ·), a) =
        ∑ j ∈ Finset.Icc 1 n, if m ≤ p.parts.count j then j else 0 := by
    intro p
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨hj, hcnt⟩
      exact ⟨⟨p.parts_pos hj, p.le_of_mem_parts hj⟩, hcnt⟩
    · rintro ⟨⟨hj0, _⟩, hcnt⟩
      exact ⟨Multiset.count_pos.mp (lt_of_lt_of_le hm hcnt), hcnt⟩
  simp_rw [hpart, Nat.cast_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      (∑ p : n.Partition, ((if m ≤ p.parts.count j then j else 0 : ℕ) : ℤ)) =
        (j : ℤ) * Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hconst : (∑ p : n.Partition, ((if m ≤ p.parts.count j then j else 0 : ℕ) : ℤ)) =
        (j : ℤ) * ((#{p : n.Partition | m ≤ p.parts.count j} : ℕ) : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    rw [hconst]
    by_cases hmj : m * j ≤ n
    · rw [Nat.Partition.card_filter_count_ge_eq_card_partition hj.1 hmj,
        Int.extendZero_of_nonneg _ (by omega),
        show ((n : ℤ) - ((m * j : ℕ) : ℤ)).toNat = n - m * j by omega]
    · have hzero : #{p : n.Partition | m ≤ p.parts.count j} = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_false_of_mem fun p _ hcnt ↦ ?_)
        have hrep : Multiset.replicate (p.parts.count j) j ≤ p.parts :=
          Multiset.le_count_iff_replicate_le.mp le_rfl
        have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
        have hle : m * j ≤ p.parts.count j * j := Nat.mul_le_mul_right j hcnt
        omega
      rw [hzero, Nat.cast_zero, mul_zero,
        Int.extendZero_of_neg _ (by omega), mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hrange_Icc : (∑ j ∈ Finset.Icc 1 n,
        (j : ℤ) * Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((m * j : ℕ) : ℤ))) =
      ∑ j ∈ Finset.range (n + 1),
        (j : ℤ) * Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
    conv_rhs => rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    rw [Nat.cast_zero, zero_mul, zero_add, ← Finset.Ico_succ_right_eq_Icc]
    rfl
  rw [hrange_Icc, Int.finsum_eq_sum_range]
  intro j hj
  have hlt : n < m * j := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left j hm)
  rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-- Combined weighted partition-count expansions for $0 \le r < m$:
$a_{r,m}(n) = \sum_{j=0}^\infty (mj + r) p(n - mj - r)$ and
$s_m(n) = \sum_{j=0}^\infty j p(n - mj)$. -/
theorem merc_thm_1_3 {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ((congruentPartSum r m n : ℤ) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) ∧
    ((frequentPartSum m n : ℤ) =
      ∑ᶠ j : ℕ, (j : ℤ) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((n : ℤ) - ((m * j : ℕ) : ℤ))) :=
  ⟨merc_thm_1_3_i hrm n, merc_thm_1_3_ii (lt_of_le_of_lt (Nat.zero_le r) hrm) n⟩

/-- Finite-support linear transfer for $a_{r,m}(n)$: any finite linear combination identity on
partition counts $p(N)$ for all $N \le n$ lifts directly to $a_{r,m}(n)$. -/
theorem congruentPartSum_linear_transfer {ι : Type*} (s : Finset ι) (c : ι → ℤ) (d : ι → ℕ)
    (g : ℕ → ℤ) {m r : ℕ} (hrm : r < m) (n : ℕ)
    (hN : ∀ N ≤ n, ∑ i ∈ s, c i *
      Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ)) ((N : ℤ) - (d i : ℤ)) = g N) :
    ∑ i ∈ s, c i * Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ)) ((n : ℤ) - (d i : ℤ)) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
        Int.extendZero g ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hrm
  have hterm : ∀ i ∈ s,
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ)) ((n : ℤ) - (d i : ℤ)) =
        ∑ j ∈ Finset.range (n + 1), ((m * j + r : ℕ) : ℤ) *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            (((n : ℤ) - (d i : ℤ)) - ((m * j + r : ℕ) : ℤ)) := by
    intro i _
    by_cases hle : d i ≤ n
    · have hsub : ((n : ℤ) - (d i : ℤ)).toNat = n - d i := by omega
      rw [Int.extendZero_of_nonneg _ (by omega), hsub, merc_thm_1_3_i hrm (n - d i),
        Int.finsum_eq_sum_range]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        omega
      · intro j hj
        have hlt : n - d i < m * j + r := lt_of_lt_of_le (by omega)
          (le_trans (Nat.le_mul_of_pos_left j hmpos) (Nat.le_add_right _ _))
        rw [Int.extendZero_of_neg _ (by omega), mul_zero]
    · rw [Int.extendZero_of_neg _ (by omega)]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  calc ∑ i ∈ s, c i *
        Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ)) ((n : ℤ) - (d i : ℤ))
      = ∑ i ∈ s, ∑ j ∈ Finset.range (n + 1), c i * (((m * j + r : ℕ) : ℤ) *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            (((n : ℤ) - (d i : ℤ)) - ((m * j + r : ℕ) : ℤ))) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hterm i hi, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (n + 1), ((m * j + r : ℕ) : ℤ) * ∑ i ∈ s, c i *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            (((n : ℤ) - ((m * j + r : ℕ) : ℤ)) - (d i : ℤ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_sub, add_comm (d i : ℤ), ← sub_sub]
          ring
    _ = ∑ j ∈ Finset.range (n + 1), ((m * j + r : ℕ) : ℤ) *
          Int.extendZero g ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hle : m * j + r ≤ n
          · have hsub : ((n : ℤ) - ((m * j + r : ℕ) : ℤ)).toNat = n - (m * j + r) := by omega
            have hsub' : ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) =
                ((n - (m * j + r) : ℕ) : ℤ) := by omega
            rw [Int.extendZero_of_nonneg _ (by omega), hsub, hsub', hN (n - (m * j + r)) (by omega)]
          · rw [Int.extendZero_of_neg _ (by omega), mul_zero]
            have hsum0 : ∑ i ∈ s, c i *
                Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
                  (((n : ℤ) - ((m * j + r : ℕ) : ℤ)) - (d i : ℤ)) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                rw [Int.extendZero_of_neg _ (by omega), mul_zero]
            rw [hsum0, mul_zero]
    _ = ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
          Int.extendZero g ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
          symm
          refine Int.finsum_eq_sum_range fun j hj ↦ ?_
          have hlt : n < m * j + r := lt_of_lt_of_le (by omega)
            (le_trans (Nat.le_mul_of_pos_left j hmpos) (Nat.le_add_right _ _))
          rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-- Finite-support linear transfer for $s_m(n)$: for `0 < m`, any finite linear combination
identity on partition counts $p(N)$ for all $N \le n$ lifts directly to $s_m(n)$. -/
theorem frequentPartSum_linear_transfer {ι : Type*} (s : Finset ι) (c : ι → ℤ) (d : ι → ℕ)
    (g : ℕ → ℤ) {m : ℕ} (hm : 0 < m) (n : ℕ)
    (hN : ∀ N ≤ n, ∑ i ∈ s, c i *
      Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ)) ((N : ℤ) - (d i : ℤ)) = g N) :
    ∑ i ∈ s, c i * Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ)) ((n : ℤ) - (d i : ℤ)) =
      ∑ᶠ j : ℕ, (j : ℤ) * Int.extendZero g ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  have hterm : ∀ i ∈ s,
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ)) ((n : ℤ) - (d i : ℤ)) =
        ∑ j ∈ Finset.range (n + 1), (j : ℤ) *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            (((n : ℤ) - (d i : ℤ)) - ((m * j : ℕ) : ℤ)) := by
    intro i _
    by_cases hle : d i ≤ n
    · have hsub : ((n : ℤ) - (d i : ℤ)).toNat = n - d i := by omega
      rw [Int.extendZero_of_nonneg _ (by omega), hsub, merc_thm_1_3_ii hm (n - d i),
        Int.finsum_eq_sum_range]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        omega
      · intro j hj
        have hlt : n - d i < m * j := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left j hm)
        rw [Int.extendZero_of_neg _ (by omega), mul_zero]
    · rw [Int.extendZero_of_neg _ (by omega)]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  calc ∑ i ∈ s, c i *
        Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ)) ((n : ℤ) - (d i : ℤ))
      = ∑ i ∈ s, ∑ j ∈ Finset.range (n + 1), c i * ((j : ℤ) *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            (((n : ℤ) - (d i : ℤ)) - ((m * j : ℕ) : ℤ))) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hterm i hi, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (n + 1), (j : ℤ) * ∑ i ∈ s, c i *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            (((n : ℤ) - ((m * j : ℕ) : ℤ)) - (d i : ℤ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_sub, add_comm (d i : ℤ), ← sub_sub]
          ring
    _ = ∑ j ∈ Finset.range (n + 1), (j : ℤ) *
          Int.extendZero g ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hle : m * j ≤ n
          · have hsub : ((n : ℤ) - ((m * j : ℕ) : ℤ)).toNat = n - m * j := by omega
            have hsub' : ((n : ℤ) - ((m * j : ℕ) : ℤ)) = ((n - m * j : ℕ) : ℤ) := by omega
            rw [Int.extendZero_of_nonneg _ (by omega), hsub, hsub', hN (n - m * j) (by omega)]
          · rw [Int.extendZero_of_neg _ (by omega), mul_zero]
            have hsum0 : ∑ i ∈ s, c i *
                Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
                  (((n : ℤ) - ((m * j : ℕ) : ℤ)) - (d i : ℤ)) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                rw [Int.extendZero_of_neg _ (by omega), mul_zero]
            rw [hsum0, mul_zero]
    _ = ∑ᶠ j : ℕ, (j : ℤ) * Int.extendZero g ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
          symm
          refine Int.finsum_eq_sum_range fun j hj ↦ ?_
          have hlt : n < m * j := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left j hm)
          rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-! ### Benchmark Evaluations on Small Partitions -/

/-- Construct an integer partition of `n` from a list of positive integers summing to `n`. -/
def mkPartList {n : ℕ} (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    n.Partition where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

/-- Benchmark evaluations of `Nat.Partition.mex`, `dysonRank`, `IsGardenOfEden`, and
`andrewsGarvanCrank` on concrete partitions, including `(7, 7, 4, 2, 1, 1)` from the text. -/
theorem partition_statistics_benchmarks :
    (mkPartList [7, 7, 4, 2, 1, 1] (by decide) rfl).mex = 3 ∧
    IsGardenOfEden (TauCeti.Nat.Partition.ones 3) ∧
    ¬ IsGardenOfEden (TauCeti.Nat.Partition.ones 2) ∧
    andrewsGarvanCrank (TauCeti.Nat.Partition.ones 1) = -1 ∧
    andrewsGarvanCrank (Nat.Partition.indiscrete 3) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.Partition.mex_eq_iff]
    refine ⟨by omega, by decide, fun k hk0 hk ↦ ?_⟩
    interval_cases k <;> decide
  · rw [isGardenOfEden_iff_dysonRank_le_neg_two, dysonRank_def,
      Nat.Partition.largestPart_ones (by omega), TauCeti.Nat.Partition.ones_parts]
    simp
  · rw [isGardenOfEden_iff_dysonRank_le_neg_two, dysonRank_def,
      Nat.Partition.largestPart_ones (by omega), TauCeti.Nat.Partition.ones_parts]
    simp
  · rw [andrewsGarvanCrank_def, crankGtOneCount_def, TauCeti.Nat.Partition.ones_parts]
    simp
  · rw [andrewsGarvanCrank_def, Nat.Partition.indiscrete_parts (by omega),
      Nat.Partition.largestPart_indiscrete]
    simp

end Papers.arxiv_2303_06764

