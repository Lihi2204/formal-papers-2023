# Lean 4 Formalization of `arxiv-2307.16224`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder contains a Lean 4 formalization of:

- Andrey R. Chekhlov, Peter V. Danchev, *"On Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups"*, `arXiv:2307.16224v1` (`main.tex`).

## Source & Attribution

- **Title**: *On Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups*
- **Author(s)**: Andrey R. Chekhlov, Peter V. Danchev
- **Copyright**: Copyright © 2023 Andrey R. Chekhlov, Peter V. Danchev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.16224 (`arXiv:2307.16224v1`); arXiv math.GR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All modules compile without `sorry` and depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem axioms and zero conditional conjecture axioms.
- Every definition, construction, lemma, proposition, theorem, corollary, observation, and example in Sections 1, 2 (`2.1`, `2.2`, `2.3`), and 3 of `main.tex` is formalized in `namespace Papers.arxiv_2307_16224` on canonical `Mathlib` and `PaperLib` additive group carriers.
- Section 3 of `main.tex` concludes with six open questions (`Problem 1`–`Problem 6`, `main.tex:697–730`) posed as directions for future work rather than theorem claims; the accompanying Section 3 counterexamples (`main.tex:709, 733`) are formalized in [`SeparableAndRemarks.lean`](Papers/arxiv_2307_16224/SeparableAndRemarks.lean).
- Four statement and construction discrepancies in `main.tex` and two tacit-assumption clarifications (Propositions 2.12 and 2.14) are logged in [Formalization Notes](#formalization-notes), together with explicit counterexample/witness theorems, sharp repaired characterizations, and repaired constructions realizing all headline claims of the paper.

## Module Index

- [`Defs.lean`](Papers/arxiv_2307_16224/Defs.lean): invariance classes (`IsFullyInvariant`, `IsStronglyInvariant`), hulls (`homSubgroup`, `aSocle`), purity (`IsPureSubgroup`, `IsPrimePure`), simplicity classes (`IsFISimple`, `IsCSimple`, `IsSISimple`, `IsStronglyIrreducible`), group classes (`IsIFI`, `IsIC`, `IsStronglyIFI`, `IsStronglyIC`, `IsISI`, `IsStronglyISI`, `IsWeaklyISI`), hierarchy implications, and non-existence of weakly ISI-groups (Subsection 2.3, `not_isWeaklyISI`).
- [`BaerType.lean`](Papers/arxiv_2307_16224/BaerType.lean): Baer $p$-heights (`pHeight`), characteristic sequences (`CharacteristicSeq`), partially ordered types (`BaerType`, `baerType`), type sets (`typeSet`), type subgroups (`typeSubgroup`), homogeneity (`IsHomogeneous`), idempotent types (`IsIdempotentType`), and homogeneity of si-simple torsion-free groups (`IsSISimple.isHomogeneous`).
- [`ISICharacterization.lean`](Papers/arxiv_2307_16224/ISICharacterization.lean): uniqueness of proper nonzero si-subgroups in non-si-simple ISI-groups (`isISI_iff_unique_proper_isStronglyInvariant`, Proposition 2.10), torsion ISI classification (`isISI_iff_of_isAddTorsion`, Theorem 2.11), strongly ISI characterizations (`isStronglyISI_iff_isSISimple`, `isStronglyISI_iff_forall_homSubgroup_eq_top`, Lemma 2.32), and torsion strongly ISI classification (`isStronglyISI_iff_of_isAddTorsion`).
- [`SplittingISI.lean`](Papers/arxiv_2307_16224/SplittingISI.lean): fully invariant direct-sum splittings (`isISI_prod_iff_of_isFullyInvariant`, Proposition 2.12), mixed ISI classification (`isISI_iff_of_isMixed`, Theorem 2.13), non-reduced ISI classification (`isISI_iff_of_not_isReduced`, Proposition 2.14), and divisible ISI characterization (`isISI_iff_isAddTorsionFree_of_isDivisible`, Proposition 2.20).
- [`IFIStructure.lean`](Papers/arxiv_2307_16224/IFIStructure.lean): Section 1 IC-not-strongly-IC witness (`exists_isIC_and_not_isStronglyIC`), strongly-ISI dichotomy (`IsStronglyISI.isAddPGroup_or_isHomogeneous`), `pGroupRank`, `IsFullyTransitive`, torsion-free IFI = strongly IFI (`isIFI_iff_isStronglyIFI_of_isAddTorsionFree`, Proposition 2.2), heredity to fully invariant subgroups (`IsIFI.of_isFullyInvariant`, `IsStronglyIFI.of_isFullyInvariant`, Lemma 2.3), divisible-or-reduced dichotomy (`isDivisible_or_isReduced_of_isIFI`, Proposition 2.4), idempotent type of torsion-free IFI-groups, and bounded-$p^2$ IC/IFI sufficiency.
- [`IFIAndConversion.lean`](Papers/arxiv_2307_16224/IFIAndConversion.lean): direct-sum square theorem (`isIFI_directSum_of_isIC`, sharp finite `isIFI_directSum_iff_isIC`, and infinite-index counterexample `exists_isAddPGroup_isIFI_directSum_not_isIC` for Theorem 2.1), main IFI classifications (`isIFI_iff`, `isIFI_iff_of_isAddPGroup`, `isIFI_iff_of_isAddTorsion_strongly`, Theorem 2.5), full-transitivity and torsion IC results (Proposition 2.6, Corollary 2.7, Proposition 2.8), conversion theorems (`isIFI_iff_of_isAddTorsion_isISI`, `exists_isMixed_isISI_and_not_isIFI`, `isSISimple_and_idempotent_of_isIFI_of_isAddTorsionFree`, Proposition 2.31), and Subsection 2.2 characterizations.
- [`IFINotICExample.lean`](Papers/arxiv_2307_16224/IFINotICExample.lean): explicit rank-$2$ torsion-free localized quadratic-ring group `quadNegTwoSubring` proving Theorem 2.9 (`exists_isIFI_and_not_isIC`).
- [`PadicTranscendence.lean`](Papers/arxiv_2307_16224/PadicTranscendence.lean): canonical rank-$1$ subgroups `ratTypeSubgroup` realizing every Baer type (`exists_isSISimple_isHomogeneous_of_type`, Subsection 2.2 (2)), and existence of countable algebraically independent sequences in $\mathbb{Z}_p$ over $\mathbb{Q}$ (`exists_seq_padicInt_algebraicIndependent`).
- [`FuchsMatrixGroups.lean`](Papers/arxiv_2307_16224/FuchsMatrixGroups.lean): Fuchs–Corner $p$-adic matrix groups `FuchsMatrixGroup`, scalar localizations `ratScaleSubgroup`, homogeneity, rational rank, homomorphism vanishing, and endomorphism rigidity ($\mathrm{End}(G) = \mathbb{Z}$).
- [`FuchsExamples.lean`](Papers/arxiv_2307_16224/FuchsExamples.lean): strongly irreducible groups that are not irreducible (`IsIrreducible`, `exists_isStronglyIrreducible_not_isIrreducible`, Example 2.16).
- [`FuchsNonPureAndRanks.lean`](Papers/arxiv_2307_16224/FuchsNonPureAndRanks.lean): non-$p$-pure strongly invariant subgroup witness and repair (`fuchsPaperCandidateSubgroup_eq_top`, `exists_homogeneous_nonPrimePure_siSubgroup`, Example 2.22) and prescribed-rank constructions (`exists_isHomogeneous_type_siSubgroup_rank_tri`, `exists_torsionFree_siSubgroup_rank_two_mul`, Example 2.30).
- [`Examples.lean`](Papers/arxiv_2307_16224/Examples.lean): $2$-adic product construction realizing a homogeneous torsion-free ISI-group that is not si-simple (`exists_isHomogeneous_isISI_not_isSISimple`, Example 2.15).
- [`TorsionFreeISI.lean`](Papers/arxiv_2307_16224/TorsionFreeISI.lean): Subsection 2.1 torsion-free properties, prime-purity outside at most one prime (Proposition 2.17), socle/hull uniqueness (Remark 2.18), summands (Lemma 2.19, Lemma 2.23), s-irreducibility (Proposition 2.24), direct sums (Proposition 2.25, `isSISimple_directSum_iff`, `IsISI.directSum`, Corollary 2.27), binary product characterizations (Proposition 2.26: `isISI_prod_of_isSISimple`, `isISI_prod_of_non_siSimple_iff`, `isISI_prod_of_isSISimple_of_not_isSISimple`) plus counterexample (`exists_isISI_prod_violating_prop539`), two-type theorem (`typeSet_eq_pair_of_isISI_of_not_isHomogeneous`, Proposition 2.28), s-irreducibility of $G(t_2)$, and homogeneity corollary (Corollary 2.29, `isHomogeneous_and_nsmul_le_of_not_isPrimePure`).
- [`PureSIExample.lean`](Papers/arxiv_2307_16224/PureSIExample.lean): rank-$2$ amalgamation splitting witness (`isCompl_right_rankOneAmalgam`, `isCompl_right_rankOneAmalgam_concrete`) and Baer–Specker $2$-adic pullback construction proving Example 2.21 (`exists_isISI_pure_siSubgroup_not_summand`).
- [`SeparableAndRemarks.lean`](Papers/arxiv_2307_16224/SeparableAndRemarks.lean): separable torsion-free groups (`IsSeparable`), si-simplicity of separable homogeneous groups (`IsSISimple.of_isSeparable_of_isHomogeneous`), closure under products (`IsSeparable.prod`, `IsHomogeneous.prod`), non-idempotent separable non-IFI counterexamples (`exists_isSeparable_isSISimple_isISI_not_isIFI`, `main.tex:627, 733`), and idempotent rank-$\ge 2$ non-IFI counterexample (`exists_isHomogeneous_isIdempotentType_ratRank_gt_one_not_isIFI`, `main.tex:709`).

## Formalization Notes

This section logs four statement and construction discrepancies and two tacit-assumption clarifications found during the formalization of:

- Andrey R. Chekhlov, Peter V. Danchev, *"On Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups"*, `arXiv:2307.16224v1` (`main.tex`).

For each item below, the formalization proves a public counterexample or witness theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharp repaired statement or repaired construction establishing the corresponding headline claim of the paper.

---

### 1. Theorem 2.1 — Necessity Converse Fails for Infinite Direct Sums

- **Source location**: Section 2, `main.tex:275, 281–283` (`arXiv:2307.16224v1`).
- **Source statement**: For a $p$-group $G$ and any ordinal $m \ge 2$ (explicitly defined at `main.tex:275` as finite or infinite), $G^{(m)}$ is an IFI-group if and only if $G$ is an IC-group.
- **Discrepancy**: The necessity direction ($\text{IFI}(G^{(m)}) \implies \text{IC}(G)$) fails when $m$ is infinite. Taking $m = \omega$ ($\iota = \mathbb{N}$) and the bounded $2$-group $G = (\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$, we have $\mathrm{rank}(G) = 2 \ne 1 = \mathrm{rank}(2G)$, so $G[2]$ and $2G$ are non-isomorphic proper nonzero characteristic subgroups and $G$ is not an IC-group. Nevertheless, $\bigoplus_{\mathbb{N}} G$ has $2^2(\bigoplus_{\mathbb{N}} G) = 0$ and $\mathrm{rank}(\bigoplus_{\mathbb{N}} G) = \aleph_0 = \mathrm{rank}(2\bigoplus_{\mathbb{N}} G)$, so $\bigoplus_{\mathbb{N}} G$ is an IFI-group.
- **Lean witness**: `Papers.arxiv_2307_16224.exists_isAddPGroup_isIFI_directSum_not_isIC` in `IFIAndConversion.lean`.
- **Sharp repair**:
  - Sufficiency holds for every nonempty index type $\iota$ (`Papers.arxiv_2307_16224.isIFI_directSum_of_isIC`).
  - The full biconditional holds for every finite nonempty index type $\iota$ (`Papers.arxiv_2307_16224.isIFI_directSum_iff_isIC`).

---

### 2. Proposition 2.26 — Mixed Si-Simple / Non-Si-Simple Case

- **Source location**: Subsection 2.1, `main.tex:539–543` (`arXiv:2307.16224v1`).
- **Source statement**: For ISI-groups $A, B$ with $\mathrm{Hom}(A, B) \ne \{0\}$, $\mathrm{Hom}(B, A) \ne \{0\}$, and nonzero strongly invariant subgroups $\{0\} \ne H \le A$, $\{0\} \ne F \le B$ (setting $H = A$, $F = B$ when $A, B$ are si-simple), the proposition asserts that $A \oplus B$ is an ISI-group if and only if $\mathrm{Hom}(H, B)H = F$ and $\mathrm{Hom}(F, A)F = H$ (and $\mathrm{Hom}(A, B)A = B$, $\mathrm{Hom}(B, A)B = A$ when neither $A$ nor $B$ is si-simple).
- **Discrepancy**: When $A$ is si-simple ($H = A$) and $B$ is not si-simple ($F < B$ proper nonzero), the unrestricted forward implication fails. Taking $A = \mathbb{Z}$ (si-simple) and $B = (\mathbb{Z}/2\mathbb{Z}) \times \mathbb{Z}$ (a non-si-simple ISI-group whose unique proper nonzero strongly invariant subgroup is $F = (\mathbb{Z}/2\mathbb{Z}) \times \{0\}$), we have $\mathrm{Hom}(A, B) \ne \{0\}$, $\mathrm{Hom}(B, A) \ne \{0\}$, and $A \times B$ is an ISI-group (by Theorem 2.13), yet $S_A(B) = B \ne F$ and $S_F(A) = \{0\} \ne A$. In this regime, $A \times F$ is not strongly invariant and the unique proper nonzero strongly invariant subgroup of $A \times B$ is $\{0\} \times F$.
- **Lean witness**: `Papers.arxiv_2307_16224.exists_isISI_prod_violating_prop539` in `TorsionFreeISI.lean`.
- **Sharp repair**:
  - When both $A$ and $B$ are si-simple with $\mathrm{Hom}(A, B) \ne \{0\}$ and $\mathrm{Hom}(B, A) \ne \{0\}$, $A \times B$ is si-simple and hence ISI (`Papers.arxiv_2307_16224.isISI_prod_of_isSISimple`).
  - When neither $A$ nor $B$ is si-simple, the full biconditional $A \times B \text{ ISI} \iff S_H(B) = F \land S_F(A) = H \land S_A(B) = B \land S_B(A) = A$ holds (`Papers.arxiv_2307_16224.isISI_prod_of_non_siSimple_iff`).
  - When $A$ is si-simple and $B$ is not si-simple, $\mathrm{Hom}(B, A) \ne \{0\}$, $S_A(B) = F$, and $S_F(A) = A$ are sufficient for $A \times B$ to be ISI (`Papers.arxiv_2307_16224.isISI_prod_of_isSISimple_of_not_isSISimple`).

---

### 3. Example 2.21 — Rank-$2$ Amalgamation Proof Construction

- **Source location**: Subsection 2.1, `main.tex:439–445` (`arXiv:2307.16224v1`).
- **Source statement**: Pure strongly invariant subgroups of an ISI-group $G$ are not necessarily direct summands of $G$. The proof constructs $G = \langle A \oplus B, p^{-1}(a + b)\rangle$ for rank-$1$ torsion-free groups $A, B \le \mathbb{Q}$ with $\tau(A) < \tau(B)$, $a \in A \setminus pA$, and $b \in B \setminus pB$, arguing that $B$ (embedded as $\{0\} \times B$) is not a direct summand of $G$.
- **Discrepancy**: Whenever $A, B \le \mathbb{Q}$ satisfy $a_0 \in A \setminus pA$, $b_0 \in B \setminus pB$, and $\tau_A(a_0) \le \tau_B(b_0)$ (in particular whenever $\tau(A) < \tau(B)$), the subgroup $\{0\} \times B$ always admits a complementary direct summand in `rankOneAmalgam p A B a₀ b₀`: clearing the finitely many primes where $h_q^A(a_0) > h_q^B(b_0)$ yields an integer $M' \equiv 1 \pmod p$ such that $x \mapsto (x, M'(b_0/a_0)x)$ maps `rankOneAmalgam p A B a₀ b₀` onto a complementary rank-$1$ summand.
- **Lean witness**: `Papers.arxiv_2307_16224.isCompl_right_rankOneAmalgam` and concrete non-vacuity witness `Papers.arxiv_2307_16224.isCompl_right_rankOneAmalgam_concrete` in `PureSIExample.lean`.
- **Repaired construction confirming headline claim**: Pulling back an unliftable homomorphism $\varphi : \mathbb{Z}^{\mathbb{N}} \to \mathbb{Q}_2 / \mathbb{Z}_2$ along $\mathbb{Q} \to \mathbb{Q}_2 / \mathbb{Z}_2$ yields a torsion-free ISI-group (`Papers.arxiv_2307_16224.padicPullbackGroup`) having a proper nonzero pure strongly invariant subgroup $\mathbb{Z}_{(2)}$ that is not a direct summand (`Papers.arxiv_2307_16224.exists_isISI_pure_siSubgroup_not_summand`).

---

### 4. Example 2.22 — Candidate Subgroup Coincides with $A$

- **Source location**: Subsection 2.1, `main.tex:449–483` (`arXiv:2307.16224v1`).
- **Source statement**: For every rank $r \ge 2$, there exists a homogeneous torsion-free group $A$ of rank $r$ with a non-$p$-pure strongly invariant subgroup $H$ satisfying $pA < H < A$. In `main.tex:453–461`, the proof takes Fuchs's rank-$r$ group $A = \langle a_1, \dots, a_r, x_1, x_2, \dots \rangle$ and sets $H = \langle a_1, \dots, a_r, p x_1, p x_2, \dots \rangle$, claiming $H \ne A$.
- **Discrepancy**: In `FuchsMatrixGroup p r s π` (`main.tex:454–461`), the generators satisfy $p x_{i, n+1} - x_{i, n} \in \mathbb{Z}^{r+s} \le \langle a_1, \dots, a_{r+s} \rangle$ for every $n \in \mathbb{N}$ (each step only alters the partial-sum $p$-adic approximants by a multiple of $p^n$). Consequently, every $x_{i, n}$ already lies in $H$, so the candidate subgroup (`Papers.arxiv_2307_16224.fuchsPaperCandidateSubgroup`) equals all of $A$.
- **Lean witness**: `Papers.arxiv_2307_16224.fuchsPaperCandidateSubgroup_eq_top` in `FuchsNonPureAndRanks.lean`.
- **Repaired construction confirming headline claim**: Taking $A = \mathrm{FuchsMatrixGroup}\,2\,1\,(r - 1)\,\pi$ (rank $r \ge 2$, type $[(0,0,\dots)]$, $\mathrm{End}(A) = \mathbb{Z}$) and $H = \mathbb{Z} e_0 + 3A$ yields a proper strongly invariant subgroup satisfying $3A < H < A$, $\neg \mathrm{IsPrimePure}\,3\,H$, and `IsPrimePure q H` for all primes $q \ne 3$ (`Papers.arxiv_2307_16224.exists_homogeneous_nonPrimePure_siSubgroup` in `FuchsNonPureAndRanks.lean`).

---

### 5. Propositions 2.12 and 2.14 — Nontriviality and Zero-Summand Clarifications

- **Source location**: Subsection 2.1, Proposition 2.12 (`main.tex:355–367`) and Proposition 2.14 (`main.tex:377–381`) (`arXiv:2307.16224v1`).
- **Proposition 2.12 (`Papers.arxiv_2307_16224.isISI_prod_iff_of_isFullyInvariant`)**: `main.tex:356` writes $G = A \oplus B$ with $A \ne \{0\}$ fully invariant in $G$, tacitly assuming $B \ne \{0\}$ (used in the proof at `main.tex:361`, which forms two non-isomorphic strongly invariant subgroups $A$ and $B$). When $B = \{0\}$, $G = A$ can be an ISI-group (for example, $G = \mathbb{Z}/4\mathbb{Z}$ or $G = \mathbb{Z}$) while $B$ is not si-simple and $\mathrm{Hom}(B, A) = \{0\}$. The formalization includes `(hBb : B ≠ ⊥)` explicitly in `SplittingISI.lean`.
- **Proposition 2.14 (`Papers.arxiv_2307_16224.isISI_iff_of_not_isReduced`)**: `main.tex:377–378` characterizes non-reduced ISI-groups as $G = D \oplus R$ with $D$ torsion-free divisible and $R$ a si-simple torsion-free group. Because $G$ is non-reduced, $D$ is necessarily nonzero (`Nontrivial D`), whereas the reduced summand $R$ may be $\{0\}$ (for instance when $G = \mathbb{Q}$). Since `IsSISimple` includes `Nontrivial`, `isISI_iff_of_not_isReduced` expresses the condition on $R$ as `∀ S : AddSubgroup R, IsStronglyInvariant S → S = ⊥ ∨ S = ⊤`, covering both $R = \{0\}$ and nontrivial si-simple $R$ uniformly.
