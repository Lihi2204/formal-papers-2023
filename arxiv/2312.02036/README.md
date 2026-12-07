# Formalization of *On bi-ideals of ordered full transformation semigroups* (`arXiv:2312.02036`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the source typos and mathematical discrepancies identified while formalizing Minnumol P K and P G Romeo, *On bi-ideals of ordered full transformation semigroups* (`arXiv:2312.02036`, `main.tex`), together with the repaired Lean 4 statements, compiling counterexamples on canonical carriers, and sharp amended theorems proved in the formalization.

### 1. Proposition 1.7 (`\label{1}`) — Left/Right Multiplication Typo in the $\mathscr{R}$-Characterization

- **Source location**: `main.tex` (`arXiv:2312.02036`), Section 1, Subsection 1.1, Proposition 1.7 (`\label{1}`, lines 119–125).
- **Note**: The second part of Proposition 1.7 characterizes Green's $\mathscr{R}$-relation on an ordered regular semigroup $S$, where $a \mathrel{\mathscr{R}} b \iff R(a) = (a S] = (b S] = R(b)$. In both the statement and the proof, the source preprint writes $a \le u b$ and $b \le v a$ (repeating the left-multiplication condition for $\mathscr{L}$) rather than $a \le b u$ and $b \le a v$. Because principal right ideals are generated on the right ($R(a) = (a S]$), the characterization of $\mathscr{R}$ requires right multiplication by $u, v \in S$.
- **Amended statement**: `Papers.arxiv_2312_02036.ordGreenR_iff_exists_le_mul` (`OrderedGreenIdeals.lean`) formalizes and proves the corrected characterization `OrdGreenR a b ↔ ∃ u v : S, a ≤ b * u ∧ b ≤ a * v` (`a ≤ b * u`, `b ≤ a * v`) for any ordered regular semigroup $S$.

### 2. Remark 2.5 (Dropping Ordered Regularity in Propositions 2.2 and 2.4)

- **Source location**: `main.tex` (`arXiv:2312.02036`), Section 2, Remark 2.5 (lines 162–165).
- **Note**: Remark 2.5 asserts that Proposition 2.2 ($\mathscr{L}_{\mathcal{B}(S)} \subseteq \mathscr{L}'$, and dually Proposition 2.4, $\mathscr{R}_{\mathcal{B}(S)} \subseteq \mathscr{R}'$) holds in any ordered semigroup without assuming ordered regularity. Without ordered regularity, neither $\mathscr{L}_{\mathcal{B}(S)} \subseteq \mathscr{L}'$ nor $\mathscr{R}_{\mathcal{B}(S)} \subseteq \mathscr{R}'$ holds in general.
- **Compiling counterexample**: `Papers.arxiv_2312_02036.errata_remark26_counterexample` (`BiIdealRelations.lean`), constructed on the $3$-element discrete ordered semigroup `ErrataRem26Elem` with bi-ideals $A = \{0, 2\}$ and $B = \{0, 1, 2\}$, where $A * B = B$ and $B * A = A$ so $A \mathrel{\mathscr{R}_{\mathcal{B}(S)}} B$, while $1 \in B$ is not $\mathscr{R}_S$-related to any element of $A$, giving $(A, B) \notin \mathscr{R}'$.
- **Amended statements**:
  - Assuming ordered regularity (`IsOrdRegular S`), both Proposition 2.2 ($\mathscr{L}_{\mathcal{B}(S)} \subseteq \mathscr{L}'$) and Proposition 2.4 ($\mathscr{R}_{\mathcal{B}(S)} \subseteq \mathscr{R}'$) hold unconditionally for all bi-ideals $A, B \in \mathcal{B}(S)$ (`biIdealGreenLPrime_of_greenL` and `biIdealGreenRPrime_of_greenR` in `BiIdealRelations.lean`, constructed via $b = b_1 u a \in B$ and $b = a u b_1 \in B$ where $a \le a u a$), and restrict to equivalences $B(a) \mathrel{\mathscr{L}_{\mathcal{B}(S)}} B(b) \iff a \mathrel{\mathscr{L}_S} b$ and $B(a) \mathrel{\mathscr{R}_{\mathcal{B}(S)}} B(b) \iff a \mathrel{\mathscr{R}_S} b$ on principal bi-ideals (`greenL_principalBiIdeal_iff_ordGreenL`, `greenR_principalBiIdeal_iff_ordGreenR`).
  - Without ordered regularity, the quasi-order inclusions $\forall a \in A, \exists b \in B, L(a) \subseteq L(b)$ and $\forall a \in A, \exists b \in B, R(a) \subseteq R(b)$ hold in any ordered semigroup (`greenL_biIdeal_implies_principalLeftIdeal_subset`, `greenR_biIdeal_implies_principalRightIdeal_subset` in `BiIdealRelations.lean`).

### 3. Multiplication Compatibility of the Natural Partial Order on $\mathcal{T}_X$

- **Source location**: `main.tex` (`arXiv:2312.02036`), Section 3 (lines 259–263), Example 3.7 (lines 303–388), and Example 3.8 (lines 390–433).
- **Note**: Section 3 equips the full transformation semigroup $\mathcal{T}_X$ on a finite set $X$ with Hartwig–Nambooripad's natural partial order $f \le g \iff R(f) \subseteq R(g) \land \exists \alpha \in \mathcal{T}_X,\, f = \alpha f = \alpha g$ and states that $(\mathcal{T}_X, \le)$ is an ordered regular semigroup (which requires left and right multiplication compatibility `MulLeftMono` and `MulRightMono`). While $(\mathcal{T}_2, \le)$ satisfies right multiplication compatibility (`instMulRightMonoT2`), it already fails left multiplication compatibility (`MulLeftMono`) for $|X| = 2$, and for $|X| \ge 3$ the natural partial order on $\mathcal{T}_X$ fails both left and right multiplication compatibility.
- **Compiling counterexamples**:
  - `Papers.arxiv_2312_02036.errata_T2_not_mulLeftMono` (`FiniteTransformationExamples.lean`): on `OrdFullTrans (Fin 2)` (`T2`), $t_{11} \le t_{21}$, yet $t_{11} \cdot t_{11} = t_{11} \not\le t_{22} = t_{11} \cdot t_{21}$.
  - `Papers.arxiv_2312_02036.errata_ordFullTrans_not_mulRightMono` and `Papers.arxiv_2312_02036.errata_ordFullTrans_not_mulLeftMono` (`OrderedTransformationSemigroup.lean`): on `OrdFullTrans (Fin 3)`, $f = (0, 1, 1) \le g = (0, 1, 2)$, yet $f \cdot (0, 1, 0) \not\le g \cdot (0, 1, 0)$ and $(0, 2, 2) \cdot f \not\le (0, 2, 2) \cdot g$.
- **Amended statements**:
  - `OrdFullTrans X` satisfies von Neumann / ordered regularity (`OrdFullTrans.isOrdRegular`) and Lemmas 3.1 and 3.2 (`ordFullTrans_ordGreenL_iff_greenL`, `ordFullTrans_ordGreenR_iff_greenR`) with respect to the natural partial order for every type $X$ (`OrderedTransformationSemigroup.lean`).
  - Equipping $\mathcal{T}_X$ with the discrete partial order (`DiscreteOrdFullTrans X`) makes $\mathcal{T}_X$ a partially ordered regular semigroup (`DiscreteOrdFullTrans.isOrdRegular`) for every type $X$, on which Proposition 3.11 and the regularity of $\mathcal{B}(\mathcal{T}_X)$ hold unconditionally (`prop311_ordGreenL_iff_biIdealGreenLPrime`, `prop311_ordGreenL_iff_greenL`, `prop311_ordGreenR_iff_biIdealGreenRPrime`, `prop311_ordGreenR_iff_greenR`, `isRegular_biIdeal_discreteOrdFullTrans`), and on which Example 3.7 holds completely (`T2Disc_*`).

## Source & Attribution

- **Title**: *On bi-ideals of ordered full transformation semigroups*
- **Author(s)**: Minnumol P K, P G Romeo
- **Copyright**: Copyright © 2023 Minnumol P K, P G Romeo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02036 (`arXiv:2312.02036v1`); arXiv math.GR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and finite semigroup examples in `arXiv:2312.02036` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration scoped inside `namespace Papers.arxiv_2312_02036`.

Where statements in the source preprint overgeneralize or contain typos (see `## Formalization Notes` for exact source locations, repaired statements, compiling counterexamples, and amended theorems), the repaired statements, compiling counterexamples, and sharp corrected theorems are all formalized.

## Module-by-Module Correspondence

| Paper Section & Result | Lean Module | Key Declarations |
| --- | --- | --- |
| §1: Ordered left/right/two-sided ideals, bi-ideals, ordered regularity & intra-regularity, $\mathcal{B}(S)$, Theorems 1.5 & 1.6 | [`OrderedBiIdeals.lean`](Papers/arxiv_2312_02036/OrderedBiIdeals.lean) | `IsOrdLeftIdeal`, `IsOrdRightIdeal`, `IsOrdIdeal`, `IsBiIdeal`, `IsSubidempotentBiIdeal`, `IsOrdRegular`, `IsOrdIntraRegular`, `BiIdeal`, `isOrdRegular_iff_isRegular_biIdeal`, `isOrdRegular_and_isOrdIntraRegular_iff_isBand_biIdeal` |
| §1 & §3: Principal ordered ideals, Green's relations $\mathscr{L}, \mathscr{R}, \mathscr{J}, \mathscr{H}, \mathscr{D}$, Proposition 1.7 (repaired), Theorems 3.3, 3.4, 3.5, Corollary 3.6, idempotent-class decompositions | [`OrderedGreenIdeals.lean`](Papers/arxiv_2312_02036/OrderedGreenIdeals.lean) | `principalLeftIdeal`, `principalRightIdeal`, `principalIdeal`, `principalBiIdeal`, `OrdGreenL`, `OrdGreenR`, `OrdGreenJ`, `OrdGreenH`, `OrdGreenD`, `ordGreenL_iff_exists_le_mul`, `ordGreenR_iff_exists_le_mul`, `exists_isOrdRightIdeal_isOrdLeftIdeal_mul_eq`, `isOrdRegular_iff_lowerClosure_mul_eq_inter`, `exists_isOrdRightIdeal_isOrdLeftIdeal_inter_eq`, `principalBiIdeal_eq_inter`, `exists_isOrdLeftIdeal_greenL_biIdeal`, `exists_isOrdRightIdeal_greenR_biIdeal` |
| §2: Relations $\mathscr{L}'$ & $\mathscr{R}'$ on $\mathcal{B}(S)$ (Propositions 2.1 & 2.3), Propositions 2.2 & 2.4, Example 2.6, Remark 2.5 counterexample | [`BiIdealRelations.lean`](Papers/arxiv_2312_02036/BiIdealRelations.lean) | `BiIdealGreenLPrime`, `biIdealGreenLPrime_equivalence`, `BiIdealGreenRPrime`, `biIdealGreenRPrime_equivalence`, `biIdealGreenLPrime_of_greenL`, `biIdealGreenRPrime_of_greenR`, `greenL_principalBiIdeal_iff_ordGreenL`, `greenR_principalBiIdeal_iff_ordGreenR`, `Ex27.cayley_table`, `not_biIdealGreenLPrime_subset_greenL`, `errata_remark26_counterexample` |
| §3: Ordered full transformation semigroup $(\mathcal{T}_X, \le)$, Lemmas 3.1 & 3.2, non-monotonicity of natural order for \|X\| \ge 3, Definitions 3.9–3.10, Proposition 3.11, regularity of $\mathcal{B}(\mathcal{T}_X)$ | [`OrderedTransformationSemigroup.lean`](Papers/arxiv_2312_02036/OrderedTransformationSemigroup.lean) | `OrdFullTrans`, `OrdFullTrans.le_iff_regularLE`, `OrdFullTrans.isOrdRegular`, `ordFullTrans_ordGreenL_iff_greenL`, `ordFullTrans_ordGreenR_iff_greenR`, `errata_ordFullTrans_not_mulRightMono`, `errata_ordFullTrans_not_mulLeftMono`, `DiscreteOrdFullTrans`, `prop311_ordGreenL_iff_biIdealGreenLPrime`, `prop311_ordGreenL_iff_greenL`, `prop311_ordGreenR_iff_biIdealGreenRPrime`, `prop311_ordGreenR_iff_greenR`, `isRegular_biIdeal_discreteOrdFullTrans` |
| §3: Example 3.7 ($\mathcal{T}_2$) and Example 3.8 ($\mathcal{T}_3$) | [`FiniteTransformationExamples.lean`](Papers/arxiv_2312_02036/FiniteTransformationExamples.lean) | `T2`, `T2_le_iff`, `T2_cayley_table`, `instMulRightMonoT2`, `errata_T2_not_mulLeftMono`, `T2_isBiIdeal_iff_cases`, `isOrdIntraRegular_T2`, `T2Disc`, `T2Disc_biIdeal_eq_cases`, `T2Disc_biIdeal_cayley_table`, `isBand_biIdeal_T2Disc`, `isOrdIntraRegular_T2Disc`, `T2Disc_greenL_iff_biIdealGreenLPrime`, `T2Disc_greenR_iff_biIdealGreenRPrime`, `T3`, `T3_D1_rank1`, `T3_biIdealGreenLPrime_subset_greenL`, `T3_biIdealGreenRPrime_subset_greenR`, `T3_B1_greenR_B2`, `T3_B1_greenL_B3` |
