# Some properties of affine $\mathcal{C}$-semigroups (`arXiv:2305.05044`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four statement-level omissions or typographical discrepancies identified while formalizing the compiled source `fundamental_gaps.tex` (`arXiv:2305.05044v1`), together with Lean counterexamples on genuine carriers in [`Examples.lean`](Papers/arxiv_2305_05044/Examples.lean) and the amended theorems proved in this formalization.

---

### 1. Missing Fixed-Frobenius Hypothesis in Uniqueness of $S(\mathbf{f})$ (Section 3, Lemma 12)

- **Source location**: `fundamental_gaps.tex`, Section 3, lines 305–307 (Lemma 12).
- **Note**: The compiled statement reads: *"The $\mathcal{C}$-semigroup $S(\mathbf{f})$ is irreducible. Moreover, $\mathbf{f}$ is the Frobenius vector of $S(\mathbf{f})$ for any monomial order, and $S(\mathbf{f})$ is the unique irreducible $\mathcal{C}$-semigroup satisfying all its gaps belong to $I_1(\mathbf{f}) \cup \{\mathbf{f}\}$."* The uniqueness clause omits the assumption that the competing irreducible $\mathcal{C}$-semigroup $T$ has Frobenius vector $F(T) = \mathbf{f}$ (or $\mathbf{f} \in \mathcal{H}(T)$).
- **Counterexample**: Take $p = 1$, $\mathcal{C} = \mathbb{N}$, $\mathbf{f} = 4$ (under `degLex`), and $T = \mathbb{N} \setminus \{1, 2\}$. Then $I_1(4) \cup \{4\} = \{1, 2, 4\}$, $T$ has Frobenius vector $F(T) = 2$ and pseudo-Frobenius set $\mathrm{PF}(T) = \{2, 1\} = \{F(T), F(T)/2\}$ (so $T$ is pseudo-symmetric and $\mathcal{C}$-irreducible), and $\mathcal{H}(T) = \{1, 2\} \subseteq I_1(4) \cup \{4\}$, yet $T \neq S(4) = \mathbb{N} \setminus \{1, 2, 4\}$.
  - Formalized in [`Examples.lean`](Papers/arxiv_2305_05044/Examples.lean): `erratum1_lemma10_missing_frobenius_hypothesis`.
- **Formalized statement**: Assuming $F(T) = \mathbf{f}$ (`IsFrobeniusVector C T m' f`) in addition to $\mathcal{H}(T) \subseteq I_1(\mathbf{f}) \cup \{\mathbf{f}\}$ and irreducibility of $T$, we obtain $T = S(\mathbf{f})$.
  - Formalized in [`IrreducibleTree.lean`](Papers/arxiv_2305_05044/IrreducibleTree.lean): `eq_rootSemigroup_of_gapSet_subset`.

---

### 2. Restriction of Multiplicity to $\Lambda_S \cap I_{\mathcal{C}}(\mathbf{f})$ in the Tree of Irreducible $\mathcal{C}$-Semigroups (Section 3, Theorem 14)

- **Source location**: `fundamental_gaps.tex`, Section 3, lines 342–352 (definition of $m(S)$, edge set $E$, and Theorem 14).
- **Note**: Line 342 defines $m(S)$ as *"the minimum element (with respect to the partial order $\preceq$) in the minimal generating set of $S$"* ($\min_{\preceq} \Lambda_S$), without intersecting $\Lambda_S$ with $I_{\mathcal{C}}(\mathbf{f})$. For $p \ge 2$, the minimum minimal generator of $S$ can lie outside $I_{\mathcal{C}}(\mathbf{f})$, in which case $\mathbf{f} - m(S) \notin \mathcal{C}$ and $(S \setminus \{m(S)\}) \cup \{\mathbf{f} - m(S)\}$ is not defined in $\mathcal{C}$.
- **Counterexample**: Take $p = 2$, $\mathcal{C} = \mathbb{N}^2$, $\mathbf{f} = (0, 5)$ under `degLex`, and $A = \mathbb{N}^2 \setminus \{(0, 1), (0, 3), (0, 5)\}$. Then $A$ is a symmetric $\mathbb{N}^2$-semigroup with $F(A) = (0, 5)$ and $\mathrm{PF}(A) = \{(0, 5)\}$, yet its minimum minimal generator is $m(A) = (1, 0) \notin I_{\mathcal{C}}((0, 5))$, so $(0, 5) - (1, 0) \notin \mathbb{N}^2$.
  - Formalized in [`Examples.lean`](Papers/arxiv_2305_05044/Examples.lean): `erratum2_unrestricted_multiplicity_outside_idealCone`.
- **Formalized statement**: Defining the restricted multiplicity $m_{\mathbf{f}}(S) = \min_{\preceq} (\Lambda_S \cap I_{\mathcal{C}}(\mathbf{f}))$ (which is always nonempty when $S \in \mathfrak{I}(\mathbf{f}) \setminus \{S(\mathbf{f})\}$ and satisfies $m_{\mathbf{f}}(S) \in I_1(\mathbf{f})$), the edge relation $B = (A \setminus \{m_{\mathbf{f}}(A)\}) \cup \{\mathbf{f} - m_{\mathbf{f}}(A)\}$ makes $G = (\mathfrak{I}(\mathbf{f}), E)$ a rooted tree with root $S(\mathbf{f})$.
  - Formalized in [`TreeEnumeration.lean`](Papers/arxiv_2305_05044/TreeEnumeration.lean): `restrictedMultiplicity`, `exists_restrictedMultiplicity_mem_iOneSet_iff_ne_rootSemigroup`, `irreducibleTreeEdge`, and `irreducibleTree_rooted_at_rootSemigroup`.

---

### 3. Typographical Condition $3\mathbf{x} \neq \mathbf{f}$ Instead of $3\mathbf{x} \neq 2\mathbf{f}$ in Algorithm 1 (Section 3, Algorithm 1)

- **Source location**: `fundamental_gaps.tex`, Section 3, line 366 (Algorithm 1).
- **Note**: Line 366 writes $3\mathbf{x} \neq \mathbf{f}, 4\mathbf{x} \neq 3\mathbf{f}$ in the candidate filter for $A$, whereas Proposition 13 (lines 323–324) requires $3\mathbf{x} \neq 2\mathbf{f}, 4\mathbf{x} \neq 3\mathbf{f}$.
- **Counterexample**: Take $p = 1$, $\mathcal{C} = \mathbb{N}$, $\mathbf{f} = 3$, $S = S(3) = \mathbb{N} \setminus \{1, 3\} = \langle 2, 5 \rangle$, and $\mathbf{x} = 2 \in I_2(3) \cap \Lambda_S$. Then $3\mathbf{x} = 6 \neq 3 = \mathbf{f}$ and $4\mathbf{x} = 8 \neq 9 = 3\mathbf{f}$, yet $3\mathbf{x} = 6 = 2\mathbf{f}$ and $(S \setminus \{2\}) \cup \{3 - 2\} = \mathbb{N} \setminus \{2, 3\}$ is not closed under addition ($1 + 1 = 2 \notin \mathbb{N} \setminus \{2, 3\}$).
  - Formalized in [`Examples.lean`](Papers/arxiv_2305_05044/Examples.lean): `erratum3_algorithm1_three_mul_ne_f_typo`.
- **Formalized statement**: Replacing $3\mathbf{x} \neq \mathbf{f}$ by $3\mathbf{x} \neq 2\mathbf{f}$ (together with checking $\mathbf{f} - \mathbf{x} \prec \mathbf{y}$ for all $\mathbf{y} \in \Lambda_S \cap I_1(\mathbf{f})$) yields exact soundness and completeness for the children of $S$ in the rooted tree.
  - Formalized in [`TreeEnumeration.lean`](Papers/arxiv_2305_05044/TreeEnumeration.lean): `irreducibleChildCandidates`, `irreducibleChildren`, `irreducibleChildren_sound`, and `irreducibleChildren_complete`.

---

### 4. Bounded Initial Segments Needed for Finiteness of $\mathcal{N}(S)$ and Section 5 Enumeration (Sections 1 and 5)

- **Source location**: `fundamental_gaps.tex`, Section 1, lines 167–185 (Lemma 1), and Section 5, lines 600–635 (Algorithm 4).
- **Note**: The preprint defines a monomial order solely via translation invariance and $0 \preceq \mathbf{c}$ (alongside well-ordering), and treats $n(S) = \#\mathcal{N}(S) = \#\{\mathbf{x} \in S \mid \mathbf{x} \preceq F(S)\}$ in Lemma 1 and $\{\mathbf{s} \in \mathcal{C} \mid \mathbf{s} \preceq \mathbf{f}\}$ in Section 5 as automatically finite for every monomial order. For non-graded monomial orders when $p \ge 2$, initial segments $\{\mathbf{x} \in \mathbb{N}^p \mid \mathbf{x} \preceq \mathbf{f}\}$ can be infinite.
- **Counterexample**: Take $p = 2$, $\mathcal{C} = \mathbb{N}^2$, pure lexicographic order $\preceq_{\mathrm{lex}}$ (defined by the identity matrix $I_2$), and $S = \mathbb{N}^2 \setminus \{(1, 0)\}$. Then $S$ is an $\mathbb{N}^2$-semigroup with Frobenius vector $F(S) = (1, 0)$, yet $(0, k) \in \mathcal{N}(S)$ for every $k \in \mathbb{N}$, so $\mathcal{N}(S)$ is infinite.
  - Formalized in [`Examples.lean`](Papers/arxiv_2305_05044/Examples.lean): `erratum4_lex_order_infinite_initial_segment`.
- **Formalized statement**: Lemma 1 holds unconditionally in $\mathbb{N}_\infty$ (`genus_le_type_mul_encard`), and holds in $\mathbb{N}$ (`genus_le_type_mul`) whenever $\mathcal{N}(S)$ is finite—in particular under `HasFiniteInitialSegments m` (which is proved in [`Orders.lean`](Papers/arxiv_2305_05044/Orders.lean) for `degLex` and every matrix monomial order whose first row has strictly positive entries). Similarly, `finite_cSemigroups_with_frobeniusVector` and `finite_fixedFrobeniusOutput` hold under `HasFiniteInitialSegments m`.
  - Formalized in [`Orders.lean`](Papers/arxiv_2305_05044/Orders.lean) and [`FixedFrobenius.lean`](Papers/arxiv_2305_05044/FixedFrobenius.lean).

## Source & Attribution

- **Title**: *Some properties of affine $\mathcal C$-semigroups*
- **Author(s)**: Juan Ignacio García-García, Daniel Marín-Aragón, Adrián Sánchez-Loureiro, Alberto Vigneron-Tenorio
- **Copyright**: Copyright © 2023 Juan Ignacio García-García, Daniel Marín-Aragón, Adrián Sánchez-Loureiro, Alberto Vigneron-Tenorio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05044 (`arXiv:2305.05044v1`); arXiv math.RA, math.AC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of *Some properties of affine $\mathcal{C}$-semigroups* (`arXiv:2305.05044v1`, `fundamental_gaps.tex`), extending classical invariants and algorithms of numerical semigroups to affine $\mathcal{C}$-semigroups inside finitely generated rational integer cones $\mathcal{C} \subseteq \mathbb{N}^p$.

Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2305_05044`, built directly on canonical rational-cone lattice points (`TauCeti.Geometry.Convex.Cone.LatticePoints`), affine additive monoids (`PaperLib.Algebra.AffineMonoid`), and Mathlib monomial orders (`MonomialOrder (Fin p)`). Four minor statement-level omissions or typographical discrepancies in the preprint are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Reference (`fundamental_gaps.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| **Section 1** (Preliminaries) | Section 1, lines 154–173 | [`Defs.lean`](Papers/arxiv_2305_05044/Defs.lean) | `IsIntegerCone`, `IsCSemigroup`, `minGens`, `removeMinGen`, `insertSpecialGap`, `gapSet`, `genus`, `fundamentalGapSet`, `pseudoFrobeniusSet`, `type`, `specialGapSet` |
| **Section 1** (Orders & Lemma 1) | Section 1, lines 167–185, Lemma 1 | [`Orders.lean`](Papers/arxiv_2305_05044/Orders.lean) | `relLe`, `maximalsRelLe`, `ordSyn`, `matrixMonomialOrder`, `HasFiniteInitialSegments`, `IsFrobeniusVector`, `frobeniusVector`, `belowFrobeniusSet`, `genus_le_type_mul_encard`, `genus_le_type_mul` |
| **Section 2** (Symmetry & Pseudo-symmetry) | Remark 2, Props. 3–5, Cors. 6–9 | [`Symmetry.lean`](Papers/arxiv_2305_05044/Symmetry.lean) | `IsSymmetric`, `IsPseudoSymmetric`, `IsCIrreducible`, `idealBelow`, `card_idealBelow_le_genus`, `isSymmetric_iff_genus_eq_card_idealBelow`, `isPseudoSymmetric_iff_genus_eq_one_add_card_idealBelow`, `aperySet`, `pseudoFrobeniusSet_eq_apery_maximals`, `generalizedFrobeniusNumber`, `isSymmetric_iff_two_mul_genus_eq`, `isPseudoSymmetric_iff_two_mul_genus_eq` |
| **Section 3** (Root & Son Semigroups) | Lemma 12, Prop. 13 | [`IrreducibleTree.lean`](Papers/arxiv_2305_05044/IrreducibleTree.lean) | `idealCone`, `iOneSet`, `iTwoSet`, `rootSemigroup`, `rootSemigroup_isIrreduciblePF`, `eq_rootSemigroup_of_gapSet_subset`, `sonSemigroup`, `sonSemigroup_isIrreduciblePF` |
| **Section 3** (Tree & Algorithm 1) | Theorem 14, Algorithm 1 | [`TreeEnumeration.lean`](Papers/arxiv_2305_05044/TreeEnumeration.lean) | `irreducibleSet`, `restrictedMultiplicity`, `irreducibleTreeEdge`, `irreducibleTree_rooted_at_rootSemigroup`, `irreducibleChildren`, `irreducibleChildren_sound`, `irreducibleChildren_complete` |
| **Section 4** (Fundamental Gaps) | Prop. 16, Algs. 2–3, Lemma 17, Props. 19–20, Lemmas 21–22, Cor. 23 | [`FundamentalGaps.lean`](Papers/arxiv_2305_05044/FundamentalGaps.lean) | `radicalClosure`, `isCSemigroup_sdiff_iff`, `alg2Check_eq_true_iff`, `chain_isCSemigroup_and_mem_minGens`, `alg3Valid_eq_some_iff`, `isMaximal_with_gaps_superset_iff_specialGapSet_subset`, `DeterminesGaps`, `exists_determinesGaps_iff`, `determinesGaps_iff_fundamentalGapSet_subset`, `specialGapSet_eq_maximalsRelLe_fundamentalGapSet`, `isIrreduciblePF_iff_encard_maximalsRelLe_fundamentalGapSet_eq_one` |
| **Section 5** (Fixed Frobenius Vector) | Section 5, Algorithm 4 | [`FixedFrobenius.lean`](Papers/arxiv_2305_05044/FixedFrobenius.lean) | `adjoinFrobenius`, `exists_ascending_chain_to_cone`, `fixedFrobeniusStep`, `FixedFrobeniusReachable`, `IsFixedFrobeniusOutput`, `isFixedFrobeniusOutput_sound`, `isFixedFrobeniusOutput_complete`, `finite_cSemigroups_with_frobeniusVector`, `finite_fixedFrobeniusOutput` |
| **Sections 1–5** (Examples & Formalization Notes Witnesses) | Examples in Sections 3, 4, 5 and `## Formalization Notes` | [`Examples.lean`](Papers/arxiv_2305_05044/Examples.lean) | `ex3_order_comparison_witness`, `ex5_non_radical_closed`, `ex6Semigroup_isCSemigroup_and_frobenius`, `erratum1_lemma10_missing_frobenius_hypothesis`, `erratum2_unrestricted_multiplicity_outside_idealCone`, `erratum3_algorithm1_three_mul_ne_f_typo`, `erratum4_lex_order_infinite_initial_segment` |
