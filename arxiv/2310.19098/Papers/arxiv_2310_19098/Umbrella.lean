module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, "Rooted partitions and
   number-theoretic functions", arXiv:2310.19098v1, https://arxiv.org/abs/2310.19098v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19098.EulerTotientIdentities
public import Papers.arxiv_2310_19098.MoebiusIdentities
public import Papers.arxiv_2310_19098.RootedPartition

/-!
# Rooted Partitions and Number-Theoretic Functions

Formalization of Bruce E. Sagan, *Rooted partitions and number-theoretic functions*,
`arXiv:2310.19098v1` (published in *The Ramanujan Journal*, DOI `10.1007/s11139-023-00821-2`).

## Scope and axioms

All definitions, bijections, sign-reversing involutions, theorems, and illustrative examples in
the compiled source `main.tex` (`arXiv:2310.19098v1`) are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorem axioms and no conditional conjecture hypotheses.

## Module organization and main declarations

- `Papers.arxiv_2310_19098.RootedPartition` (Section 1: Introduction):
  - Number-theoretic sets and functions: `Papers.arxiv_2310_19098.phiFinset`,
    `Papers.arxiv_2310_19098.card_phiFinset_of_pos`,
    `Papers.arxiv_2310_19098.moebius_eq_ite_primeFactors_card`.
  - Fine–Stanley identity and part-multiplicity sums (re-exported from
    `PaperLib.Combinatorics.Partition.PartMultiplicity`):
    `Nat.Partition.partCount`, `Nat.Partition.frequentDistinctCount`,
    `Nat.Partition.partCountSum`, `Nat.Partition.restrictedPartCountSum`,
    `Nat.Partition.fineStanleyEquiv`,
    `Nat.Partition.sum_partCount_eq_sum_frequentDistinctCount`.
  - Rooted partitions and non-commutative direct sum: `Papers.arxiv_2310_19098.RootedPartition`,
    `Papers.arxiv_2310_19098.RootedPartition.equivSortedPartPos`,
    `Papers.arxiv_2310_19098.RootedPartition.rootPos`,
    `Papers.arxiv_2310_19098.RootedPartition.tailCount`,
    `Papers.arxiv_2310_19098.RootedPartition.prepend`,
    `Papers.arxiv_2310_19098.RootedPartition.append`,
    `Papers.arxiv_2310_19098.RootedPartition.replicateFirst`,
    `Papers.arxiv_2310_19098.RootedPartition.tailComplement`,
    `Papers.arxiv_2310_19098.RootedPartition.rootedAt`,
    `Papers.arxiv_2310_19098.RootedPartition.restrictedRootedAt`,
    `Papers.arxiv_2310_19098.RootedPartition.card_restrictedRootedAt`,
    `Papers.arxiv_2310_19098.RootedPartition.card_rootedAt`,
    `Papers.arxiv_2310_19098.RootedPartition.card_rootedAt_two_examplePartition13`,
    `Papers.arxiv_2310_19098.RootedPartition.directSum_not_comm_example26`.
- `Papers.arxiv_2310_19098.EulerTotientIdentities` (Section 2: Connections with Euler's totient
  function):
  - First Merca–Schmidt totient bijection and identity:
    `Papers.arxiv_2310_19098.RootedPartition.totientRootedPairs`,
    `Papers.arxiv_2310_19098.RootedPartition.rootedAtOneEquivTotientPairs`,
    `Papers.arxiv_2310_19098.RootedPartition.rootedAtOneEquivTotientPairs_example15`,
    `Papers.arxiv_2310_19098.partCountSum_one_eq_sum_totient_mul`.
  - Half-interval coprime set and second Merca–Schmidt totient bijection and identity:
    `Papers.arxiv_2310_19098.psiFinset`, `Papers.arxiv_2310_19098.two_mul_card_psiFinset`,
    `Papers.arxiv_2310_19098.card_psiFinset_eq_div`,
    `Papers.arxiv_2310_19098.cast_card_psiFinset`,
    `Papers.arxiv_2310_19098.RootedPartition.halfTotientRootedPairs`,
    `Papers.arxiv_2310_19098.RootedPartition.partitionEquivHalfTotientPairs`,
    `Papers.arxiv_2310_19098.RootedPartition.partitionEquivHalfTotientPairs_example17`,
    `Papers.arxiv_2310_19098.card_partition_eq_sum_half_totient_mul`,
    `Papers.arxiv_2310_19098.card_partition_eq_sum_totient_div_two_mul`.
- `Papers.arxiv_2310_19098.MoebiusIdentities` (Section 3: Connections with the Möbius function):
  - Sign-reversing involution cancellation (re-exported from
    `PaperLib.Combinatorics.Partition.PartMultiplicity`):
    `Finset.sum_eq_card_fixedPoints_of_signReversing`,
    `Finset.sum_eq_zero_of_fixedPointFree_signReversing`.
  - Smallest-prime-divisor parameter and first Möbius involution and identity:
    `Papers.arxiv_2310_19098.smallestPrimeParam`,
    `Papers.arxiv_2310_19098.RootedPartition.squarefreeRooted`,
    `Papers.arxiv_2310_19098.RootedPartition.rootedMoebiusSign`,
    `Papers.arxiv_2310_19098.RootedPartition.moebiusInvolution`,
    `Papers.arxiv_2310_19098.RootedPartition.partitionEquivMoebiusFixedPoints`,
    `Papers.arxiv_2310_19098.RootedPartition.moebiusInvolution_exampleMoebiusRooted16`,
    `Papers.arxiv_2310_19098.card_partition_eq_sum_partCountSum_mul_moebius`.
  - Shifted disjoint-union signed set and second Möbius involution and identity:
    `Papers.arxiv_2310_19098.RootedPartition.shiftedMoebiusSet`,
    `Papers.arxiv_2310_19098.RootedPartition.shiftedMoebiusSign`,
    `Papers.arxiv_2310_19098.RootedPartition.shiftedMoebiusInvolution`,
    `Papers.arxiv_2310_19098.card_partition_add_sum_moebius_mul_restrictedPartCountSum_eq_zero`,
    `Papers.arxiv_2310_19098.card_partition_eq_neg_sum_moebius_mul_restrictedPartCountSum`.
- Umbrella summary declaration:
  - `Papers.arxiv_2310_19098.merca_schmidt_identities`: bundled four-part statement of the
    Merca–Schmidt identities for every `n : ℕ`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.19098v1`):

- Equation `\label{MuEq}` (lines 616–623): `moebius_eq_ite_primeFactors_card`.
- Fine–Stanley identity, equation `\label{fg}` (lines 641–655):
  `Nat.Partition.sum_partCount_eq_sum_frequentDistinctCount` and
  `Nat.Partition.sum_count_parts_eq_sum_card_filter_count_ge`.
- Main four-part Merca–Schmidt theorem, `\label{main}` (lines 667–676):
  `Papers.arxiv_2310_19098.merca_schmidt_identities`, combining:
  1. `Papers.arxiv_2310_19098.partCountSum_one_eq_sum_totient_mul` (also Section 2, lines 724–729,
     with worked example `\label{La'O}`, lines 770–787);
  2. `Papers.arxiv_2310_19098.card_partition_eq_sum_half_totient_mul` and
     `Papers.arxiv_2310_19098.card_partition_eq_sum_totient_div_two_mul` (also Section 2,
     lines 797–802);
  3. `Papers.arxiv_2310_19098.card_partition_eq_sum_partCountSum_mul_moebius` (also Section 3,
     `\label{cwm}`, `\label{io}`, `\label{pS}`, `\label{Case1}`, lines 894–1019);
  4. `Papers.arxiv_2310_19098.card_partition_eq_neg_sum_moebius_mul_restrictedPartCountSum` (also
     Section 3, lines 1023–1059).
-/

public section

namespace Papers.arxiv_2310_19098

/-- For every nonnegative integer `n`, the four Merca–Schmidt identities hold simultaneously,
expressing `S₁(n)` and the partition number `p(n)` in terms of Euler's totient function `φ(k)`,
the Möbius function `μ(k)`, and the restricted part-multiplicity sums `S_k^{≥ r}`. -/
theorem merca_schmidt_identities (n : ℕ) :
    Nat.Partition.partCountSum 1 n =
      ∑ k ∈ Finset.Icc 2 (n + 1),
        k.totient * Nat.Partition.restrictedPartCountSum 2 k (n + 1) ∧
    (Fintype.card n.Partition : ℚ) =
      ∑ k ∈ Finset.Icc 3 (n + 3),
        ((k.totient : ℚ) / 2) * (Nat.Partition.restrictedPartCountSum 3 k (n + 3) : ℚ) ∧
    (Fintype.card n.Partition : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (Nat.Partition.partCountSum k (n + 1) : ℤ) * ArithmeticFunction.moebius k ∧
    (Fintype.card n.Partition : ℤ) =
      -∑ k ∈ Finset.Icc 2 (n + 2),
        ArithmeticFunction.moebius k *
          (Nat.Partition.restrictedPartCountSum 2 k (n + 2) : ℤ) :=
  ⟨partCountSum_one_eq_sum_totient_mul n,
    card_partition_eq_sum_half_totient_mul n,
    card_partition_eq_sum_partCountSum_mul_moebius n,
    card_partition_eq_neg_sum_moebius_mul_restrictedPartCountSum n⟩

end Papers.arxiv_2310_19098

end
