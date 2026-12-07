# Rooted Partitions and Number-Theoretic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Bruce E. Sagan
- **Source**: `arXiv:2310.19098v1` (*The Ramanujan Journal*, DOI `10.1007/s11139-023-00821-2`)
- **Umbrella module**: `Papers.arxiv_2310_19098` (`Papers/arxiv_2310_19098.lean`)

## Formalization Notes

All theorem statements in Bruce E. Sagan, *Rooted partitions and number-theoretic functions*
(`arXiv:2310.19098v1`, `main.tex`), hold unconditionally as stated
for every integer $n \ge 0$. Below we record one proof-sketch boundary detail encountered when
formalizing the involution in Section 3.

### 1. Prime-Root Return Branch in the Proof Sketch of the Second Möbius Identity

- **Source location**: `arXiv:2310.19098v1`, `main.tex`, Section 3,
  proof of the fourth Merca–Schmidt identity (Theorem 3.2, lines 1034–1059, specifically line 1058).
- **Context in source**: To prove
  $$p(n) + \sum_{k=2}^{n+2} \mu(k)\, S_k^{\ge 2}(n + 2) = 0,$$
  the proof defines the signed disjoint union
  $$\mathcal{Q}(n) = \mathcal{P}(n) \uplus \{\lambda \mid \lambda \in \mathcal{S}_k^{\ge 2}(n + 2) \text{ for some squarefree } k\}.$$
  For an unrooted partition $\lambda = \mu \oplus \omega \in \mathcal{P}(n)$ (where $\omega$ consists
  of the ones of $\lambda$), lines 1044–1057 set $m = \lvert\omega\rvert + 2$ and map $\lambda$ to
  $\mu \oplus \omega' \in \mathcal{S}_{\pi(m)}^{\ge 2}(n + 2)$, where $\omega'$ consists of
  $m / \pi(m)$ copies of the smallest prime divisor $\pi(m)$ with the first copy rooted. Line 1058
  then summarizes the reverse branch by writing: *"On the other hand, if
  $\lambda \in \mathcal{S}_k^{\ge 2}(n + 2)$ then $\lambda'$ is constructed exactly as in the proof
  of Theorem 3.1."*
- **Note**: Let $\lambda = \mu \oplus \kappa \in \mathcal{S}_k^{\ge 2}(n + 2)$ with $k \ge 2$
  squarefree and $m \ge 1$ copies of $k$ in $\kappa$. Whenever $k$ is composite or
  $\pi(k) > \pi(m)$, the rule of Theorem 3.1 indeed produces a rooted partition in
  $\mathcal{S}_{k'}^{\ge 2}(n + 2) \subseteq \mathcal{Q}(n)$ with $k' \ge 2$ squarefree. However,
  when $k$ is **prime** and $\pi(k) \le \pi(m)$ — which is precisely the image of $\mathcal{P}(n)$
  under the forward map — Case 1 of Theorem 3.1 sets $k_1 = k / \pi(k) = 1$ and $m_1 = k m \ge 2$,
  producing $\mu \oplus (\hat{1}, 1^{k m - 1}) \in \mathcal{S}_1(n + 2)$, which has smallest part $1$
  and does not lie in $\mathcal{Q}(n)$.
- **Lean witness on genuine carriers**: For $n = 1 \ge 1$, the rooted partition
  $\lambda = (\hat{3}) \in \mathcal{S}_3^{\ge 2}(3)$ (`Papers.arxiv_2310_19098.RootedPartition.threeRootedSingle` in
  `Papers/arxiv_2310_19098/MoebiusIdentities.lean`) has squarefree root $k = 3$, smallest part
  $3 \ge 2$, and $m = 1$ ($\pi(3) = 3 \le \infty = \pi(1)$):
  - `Papers.arxiv_2310_19098.RootedPartition.threeRootedSingle_mem_shiftedMoebiusSet` verifies
    $\mathrm{inr}(\hat{3}) \in \mathcal{Q}(1)$;
  - `Papers.arxiv_2310_19098.RootedPartition.moebiusInvolution_threeRootedSingle_root` and
    `Papers.arxiv_2310_19098.RootedPartition.moebiusInvolution_threeRootedSingle_smallestPart` show that applying
    Theorem 3.1's map `Papers.arxiv_2310_19098.RootedPartition.moebiusInvolution` to $(\hat{3})$ yields
    $(\hat{1}, 1, 1)$ with root $1$ and smallest part $1$;
  - `Papers.arxiv_2310_19098.RootedPartition.moebiusInvolution_threeRootedSingle_notMem` verifies that
    $\mathrm{inr}(\iota_{\text{Thm 3.1}}(\hat{3})) \notin \mathcal{Q}(1)$.
- **Resolution in formalization**: In `Papers.arxiv_2310_19098.RootedPartition.shiftedMoebiusInvolution`
  (`Papers/arxiv_2310_19098/MoebiusIdentities.lean`), the prime-root Case 1 branch
  ($k$ prime and $\pi(k) \le \pi(m)$) maps $\mu \oplus \kappa \in \mathcal{S}_k^{\ge 2}(n + 2)$ back
  to the unrooted partition $\mu \oplus (1^{k m - 2}) \in \mathcal{P}(n)$ (the exact inverse of the
  $\mathcal{P}(n) \to \mathcal{S}_{\pi(m)}^{\ge 2}(n + 2)$ branch), while using
  `Papers.arxiv_2310_19098.RootedPartition.moebiusInvolution` on all remaining elements of
  $\mathcal{S}_k^{\ge 2}(n + 2)$. This yields a fixed-point-free sign-reversing involution on
  $\mathcal{Q}(n)$ and establishes the unmodified theorem statement
  `Papers.arxiv_2310_19098.card_partition_eq_neg_sum_moebius_mul_restrictedPartCountSum` for all $n \ge 0$.

## Source & Attribution

- **Title**: *Rooted partitions and number-theoretic functions*
- **Author(s)**: Bruce E. Sagan
- **Copyright**: Copyright © 2023 Bruce E. Sagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.19098v1 (`arXiv:2310.19098v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the entirety of `arXiv:2310.19098v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without external megatheorem axioms or conditional
conjecture hypotheses. Every definition, bijective construction, sign-reversing involution, theorem,
and worked example in Sections 1–3 of `main.tex` is included:

1. **Rooted partitions, direct sums, and the Fine–Stanley theorem** (Section 1):
   - Integer partitions `Nat.Partition n`, the coprime residue set $\Phi(n)$ (`Papers.arxiv_2310_19098.phiFinset`), and
     the prime-factor parity characterization of the Möbius function $\mu(n)$
     (`Papers.arxiv_2310_19098.moebius_eq_ite_primeFactors_card`).
   - Part-multiplicity sums $S_k(n)$ (`Nat.Partition.partCountSum`) and $S_k^{\ge r}(n)$
     (`Nat.Partition.restrictedPartCountSum`), together with the bijective proof of the
     Fine–Stanley identity $\sum_{\lambda \vdash n} f_k(\lambda) = \sum_{\lambda \vdash n} g_k(\lambda)$
     (`Nat.Partition.fineStanleyEquiv`,
     `Nat.Partition.sum_partCount_eq_sum_frequentDistinctCount`).
   - Rooted partitions `Papers.arxiv_2310_19098.RootedPartition n` (with canonical equivalence
     `Papers.arxiv_2310_19098.RootedPartition.equivSortedPartPos` to singling out a part in the weakly decreasing part
     sequence of a partition), the non-commutative direct sum operations
     `Papers.arxiv_2310_19098.RootedPartition.prepend` and `Papers.arxiv_2310_19098.RootedPartition.append`, canonical right-tail
     factorization `Papers.arxiv_2310_19098.RootedPartition.tailComplement`, and the cardinality identity
     $\#\mathcal{S}_k^{\ge r}(n) = S_k^{\ge r}(n)$ (`Papers.arxiv_2310_19098.RootedPartition.card_restrictedRootedAt`).

2. **Bijective proofs of the Merca–Schmidt totient identities** (Section 2):
   - Explicit gcd/direct-sum bijection `Papers.arxiv_2310_19098.RootedPartition.rootedAtOneEquivTotientPairs` between
     $\mathcal{S}_1(n)$ and $\mathcal{S}'(n + 1)$, proving
     $S_1(n) = \sum_{k=2}^{n+1} \phi(k)\, S_k^{\ge 2}(n + 1)$
     (`Papers.arxiv_2310_19098.partCountSum_one_eq_sum_totient_mul`).
   - Half-interval coprime set $\Psi(n)$ (`Papers.arxiv_2310_19098.psiFinset`) with $\#\Psi(n) = \phi(n)/2$ for
     $n \ge 3$ (`Papers.arxiv_2310_19098.cast_card_psiFinset`, `Papers.arxiv_2310_19098.card_psiFinset_eq_div`), and the explicit bijection
     `Papers.arxiv_2310_19098.RootedPartition.partitionEquivHalfTotientPairs` between $\mathcal{P}(n)$ and
     $\mathcal{Q}^{\ge 3}(n + 3)$, proving
     $p(n) = \sum_{k=3}^{n+3} \frac{\phi(k)}{2}\, S_k^{\ge 3}(n + 3)$
     (`Papers.arxiv_2310_19098.card_partition_eq_sum_half_totient_mul` and
     `Papers.arxiv_2310_19098.card_partition_eq_sum_totient_div_two_mul`).

3. **Sign-reversing involution proofs of the Merca–Schmidt Möbius identities** (Section 3):
   - Cancellation of sign-reversing involutions on finite signed sets
     (`Finset.sum_eq_card_fixedPoints_of_signReversing`,
     `Finset.sum_eq_zero_of_fixedPointFree_signReversing`) and the smallest-prime-divisor parameter
     $\pi(n) \in \mathbb{N} \cup \{\infty\}$ (`Papers.arxiv_2310_19098.smallestPrimeParam`).
   - Sign-reversing involution `Papers.arxiv_2310_19098.RootedPartition.moebiusInvolution` on squarefree-rooted
     partitions $\mathcal{S}(n + 1)$ with fixed-point bijection
     `Papers.arxiv_2310_19098.RootedPartition.partitionEquivMoebiusFixedPoints`, proving
     $p(n) = \sum_{k=1}^{n+1} S_k(n + 1)\, \mu(k)$
     (`Papers.arxiv_2310_19098.card_partition_eq_sum_partCountSum_mul_moebius`).
   - Fixed-point-free sign-reversing involution `Papers.arxiv_2310_19098.RootedPartition.shiftedMoebiusInvolution` on
     $\mathcal{Q}(n) = \mathcal{P}(n) \uplus \bigsqcup_{k \ge 2\text{ squarefree}} \mathcal{S}_k^{\ge 2}(n + 2)$,
     proving $p(n) = -\sum_{k=2}^{n+2} \mu(k)\, S_k^{\ge 2}(n + 2)$
     (`Papers.arxiv_2310_19098.card_partition_eq_neg_sum_moebius_mul_restrictedPartCountSum`).

## Module Map

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Section 1 (`main.tex`, lines 590–711) | `Papers/arxiv_2310_19098/RootedPartition.lean` (`PaperLib/Combinatorics/Partition/PartMultiplicity.lean` for general partition multiplicities and Fine–Stanley) | $\Phi(n)$, $\mu(n)$, $S_k^{\ge r}(n)$, Fine–Stanley theorem, `Papers.arxiv_2310_19098.RootedPartition`, direct sum $\oplus$, $\mathcal{S}_k^{\ge r}(n)$, Section 1 examples |
| Section 2 (`main.tex`, lines 718–891) | `Papers/arxiv_2310_19098/EulerTotientIdentities.lean` | Bijections for $\mathcal{S}_1(n) \simeq \mathcal{S}'(n + 1)$ and $\mathcal{P}(n) \simeq \mathcal{Q}^{\ge 3}(n + 3)$, $\Psi(n)$, Merca–Schmidt totient identities, Section 2 examples |
| Section 3 (`main.tex`, lines 894–1059) | `Papers/arxiv_2310_19098/MoebiusIdentities.lean` | Parameter $\pi(n)$, sign-reversing involutions on $\mathcal{S}(n + 1)$ and $\mathcal{Q}(n)$, Merca–Schmidt Möbius identities, Section 3 example |
| Summary (`main.tex`, lines 667–676) | `Papers/arxiv_2310_19098.lean` | Public umbrella re-export and bundled `Papers.arxiv_2310_19098.merca_schmidt_identities` |
