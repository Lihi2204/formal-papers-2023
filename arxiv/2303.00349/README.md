# Derivations and Hochschild Cohomology of Zigzag Algebras (`arXiv:2303.00349v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yanbo Li and Zeren Zheng, *"Derivations and Hochschild cohomology of zigzag algebras"* (`arXiv:2303.00349v1`).

## Formalization Notes

This file records boundary hypotheses clarified during the Lean 4 formalization of Yanbo Li and Zeren Zheng, *"Derivations and Hochschild cohomology of zigzag algebras"* (`arXiv:2303.00349v1`, `main.tex`), together with the corresponding compiling counterexamples and amended statements in `namespace Papers.arxiv_2303_00349`.

### 1. Characteristic-Two Boundary in Abstract and Section 3, Remarks 3.2(2)(ii) (`main.tex:57`, `259`)

- **Source statement** (`main.tex:56-57`, `189`, `243-260`): Over an arbitrary field $K$, the Abstract and Remarks 3.2(2)(ii) state that *"Every Jordan derivation of $Z(\Gamma)$ is a derivation."*
- **Boundary behavior in characteristic $2$**: When $\mathrm{char}(K) = 2$ (`(2 : K) = 0`), the Jordan product $a \circ b = ab + ba$ vanishes whenever either factor is central, and the degree-$0$ vertex-idempotent coordinate satisfies $\mathrm{vertexCoord}_{i_0}(ab + ba) = 2\,\mathrm{vertexCoord}_{i_0}(a)\,\mathrm{vertexCoord}_{i_0}(b) = 0$. Consequently, fixing any vertex $i_0 \in \Gamma_0$, the $K$-linear map $\Theta(x) = \mathrm{vertexCoord}_{i_0}(x)\,c^{i_0}$ (sending $e^{i_0} \mapsto c^{i_0}$ and annihilating all other basis elements) is a Jordan derivation of $Z(\Gamma)$, whereas $\Theta(e^{i_0} e^{i_0}) = c^{i_0} \neq 0 = 2 c^{i_0} = \Theta(e^{i_0}) e^{i_0} + e^{i_0} \Theta(e^{i_0})$, so $\Theta$ is not a derivation.
- **Counterexamples**:
  - `exists_isJordanDerivation_not_mem_derivationLieAlgebra_of_two_eq_zero` (`JordanAndAntiDerivations.lean`) for any nontrivial commutative ring $K$ with `(2 : K) = 0` and any nonempty finite simple graph.
  - `exists_isJordanDerivation_not_derivation_typeA2_zmod2` (`JordanAndAntiDerivations.lean`) on the connected tree $\Gamma = A_2$ ($|\Gamma_0| = 2 > 1$) over $K = \mathbb{F}_2$ (`ZMod 2`).
- **Amended statements**: `mem_derivationLieAlgebra_of_isJordanDerivation_of_isRightRegular_two` and `mem_derivationLieAlgebra_of_isJordanDerivation` (`JordanAndAntiDerivations.lean`) prove that every $K$-linear Jordan derivation of $Z(\Gamma)$ is a derivation whenever `(2 : K)` is regular (in particular over any field $K$ with `(2 : K) ≠ 0`).

### 2. Single-Vertex Boundary ($|\Gamma_0| = 1$) in Section 3, Lemma 3.1 and Remarks 3.2(2)(i) (`main.tex:198-212`, `257`)

- **Source statements**: While Lemma 4.1 (`main.tex:270`) and Theorem 4.3 (`main.tex:327`) explicitly include the hypothesis $|\Gamma_0| > 1$, Lemma 3.1 (`main.tex:198-212`) and Remarks 3.2(2)(i) (`main.tex:257`, *"Every anti-derivation of $Z(\Gamma)$ is $0$"*) omit $|\Gamma_0| > 1$.
- **Boundary behavior at $|\Gamma_0| = 1$**: For the single-vertex edgeless connected graph $\Gamma = A_1$ (`⊥ : SimpleGraph (Fin 1)`), `zigzagAlgebra K ⊥` is isomorphic to the commutative dual-number algebra $K[\varepsilon]/(\varepsilon^2)$ (`e^0 = 1`, `c^0 = \varepsilon`) with empty neighbor set $Q_1 = \emptyset$. Over $K = \mathbb{Q}$, the Euler map $e^0 \mapsto 0$, $c^0 \mapsto c^0$ is both a nonzero derivation (whereas the empty neighbor sum in Lemma 3.1(1) vanishes, Lemma 3.1(3) lacks an adjacent vertex $j$ when $|\Gamma_0| = 1$, and vacuous universal quantification over adjacent vertices does not exclude non-derivations such as $c^0 \mapsto e^0$) and a nonzero anti-derivation (since $Z(A_1)$ is commutative). Over $K = \mathbb{F}_2$, the map $e^0 \mapsto 0$, $c^0 \mapsto e^0$ is also a derivation whose value on $c^0$ is not a scalar multiple of $c^0$.
- **Counterexamples**:
  - `exists_derivation_fin1_not_zero_on_cycle`, `exists_linearMap_fin1_not_derivation`, and `exists_derivation_fin1_zmod2_eq_vertexIdem` (`DerivationCharacterization.lean`).
  - `exists_nonzero_isAntiDerivation_fin1` (`JordanAndAntiDerivations.lean`).
- **Amended statements**: `mem_derivationLieAlgebra_zigzagAlgebra_iff`, `exists_derivation_coeffs_iff` (`DerivationCharacterization.lean`), and `eq_zero_of_isAntiDerivation` (`JordanAndAntiDerivations.lean`) include `[Nontrivial V]` ($|\Gamma_0| > 1$).

### 3. Single-Edge Characteristic-Two Boundary in Section 4, Corollary 4.4 and Remarks 4.5(1) (`main.tex:339-345`)

- **Source statements**:
  - Corollary 4.4 (`main.tex:339-341`): *"The dimension of the 1th Hochschild cohomology of a multiplicity one Brauer tree algebra is 1."*
  - Remarks 4.5(1) (`main.tex:344-345`): *"Since Hochschild cohomology is invariant under derived equivalence, the dimension of the 1th Hochschild cohomology group of each algebra derived equivalent to a zigzag algebra is 1."*
- **Boundary behavior**: Under Rickard's derived equivalence (Rickard 1989, Theorem 4.2), a multiplicity-one Brauer tree algebra with $e \ge 1$ edges corresponds to the type-$A_e$ zigzag algebra $Z(A_e)$ on $e$ quiver vertices. Theorem 4.3 (`main.tex:327`) establishes $\dim_K \mathrm{HH}^1(Z(\Gamma)) = 1$ when $\Gamma$ is a finite simple tree with $|\Gamma_0| > 1$.
  - For the single-edge ($e = 1$), multiplicity-one Brauer tree (`BrauerConfiguration.allTruncatedEdgeBrauerConfig`), the unpruned Brauer tree algebra $\widetilde{\Lambda}_\Gamma(K)$ of Auslander–Reiten–Smalø (`FullBrauerAlgebra K`) and the single-vertex zigzag algebra $Z(A_1)$ are both isomorphic to $K[\varepsilon]/(\varepsilon^2)$ (cf. Holm 1998, Theorem 4.4, cited at `main.tex:336`). When $\mathrm{char}(K) = 2$ (e.g. $K = \mathbb{F}_2$), $\dim_{\mathbb{F}_2} \mathrm{HH}^1(\mathbb{F}_2[\varepsilon]/(\varepsilon^2)) = 2 \neq 1$ (spanned by $\varepsilon \mapsto 1$ and $\varepsilon \mapsto \varepsilon$), while the truncated-pruned quotient `allTruncatedEdgeBrauerConfig.BrauerAlgebra K` collapses to $K$ with $\dim_K \mathrm{HH}^1(K, K) = 0 \neq 1$.
  - Similarly, in Remarks 4.5(1), if $\Gamma$ is not required to be a tree with $|\Gamma_0| > 1$, then $Z(A_1)$ over $\mathbb{F}_2$ ($|\Gamma_0| = 1$) and $Z(K_3)$ on the $3$-cycle $K_3$ ($\dim_K \mathrm{HH}^1(Z(K_3)) = 2$) both have $\dim_K \mathrm{HH}^1 = 2 \neq 1$.
- **Counterexamples** (`BrauerTreeApplications.lean`, proved under standard Lean axioms):
  - `finrank_hochschild_one_allTruncatedEdge_fullBrauer_zmod2` and `finrank_hochschild_one_allTruncatedEdge_fullBrauer_zmod2_ne_one` (`= 2 ≠ 1`).
  - `finrank_hochschild_one_allTruncatedEdge_brauerAlgebra` and `finrank_hochschild_one_allTruncatedEdge_brauerAlgebra_ne_one` (`= 0 ≠ 1`).
  - `finrank_hochschild_one_zigzagAlgebra_fin1_zmod2_ne_one` and `finrank_hochschild_one_zigzagAlgebra_completeGraph_fin3` (`= 2 ≠ 1`).
- **Amended statements** (`BrauerTreeApplications.lean`):
  - `finrank_hochschild_one_brauerTree_of_isNondegenerate`, `finrank_hochschild_one_fullBrauerTree_of_isNondegenerate`, `finrank_hochschild_one_brauerTree_of_two_le_card_polygon`, and `finrank_hochschild_one_fullBrauerTree_of_two_le_card_polygon`: $\dim_K \mathrm{HH}^1 = 1$ over every field $K$ (all characteristics) for every multiplicity-one Brauer tree with $e = |\Gamma_1| \ge 2$ (equivalently nondegenerate).
  - `finrank_hochschild_one_fullBrauerTree_of_two_ne_zero`: $\dim_K \mathrm{HH}^1(\Gamma.\mathrm{FullBrauerAlgebra}\, K) = 1$ for every multiplicity-one Brauer tree ($e \ge 1$, including $e = 1$) over any field $K$ with `(2 : K) ≠ 0`.
  - `finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra` (and `finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra_of_two_ne_zero`): $\dim_K \mathrm{HH}^1(B, B) = 1$ for every $K$-algebra $B$ derived equivalent to $Z(\Gamma)$ when $\Gamma$ is a finite tree with $|\Gamma_0| > 1$ (or for all $|\Gamma_0| \ge 1$ when `(2 : K) ≠ 0`).

## Source & Attribution

- **Title**: *Derivations and Hochschild cohomology of zigzag algebras*
- **Author(s)**: Yanbo Li, Zeren Zheng
- **Copyright**: Copyright © 2023 Yanbo Li, Zeren Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.00349 (`arXiv:2303.00349v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in `main.tex` are formalized inside `namespace Papers.arxiv_2303_00349` on shared carriers (`TauCeti.zigzagAlgebra`, `TauCeti.nonisolatedZigzagQuotient`, `TauCeti.derivationLieAlgebra`, `PaperLib.HochschildCohomology.BimoduleCohomology`, and `BrauerConfiguration`):

- **Core results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Section 2 (`BasisAndStructure.lean`)**: Zigzag algebra generators ($e^i, \alpha^{ij}, c^i$) and defining relations (1)–(3), equivalence with the bound-quiver quotient $K(Q, \rho)$ (`zigzagAlgebraEquivBoundQuiver`), **Example 2.1** (type-$A_n$ zigzag algebra, `TypeAZigzagAlgebra`), and **Lemma 2.2** (`quiverBasis`, `centerBasisOfConnected`, `finrank_zigzagAlgebra_eq_card_quiver`, `finrank_center_zigzagAlgebra_eq`).
  - **Section 3 (`DerivationCharacterization.lean` & `JordanAndAntiDerivations.lean`)**: **Lemma 3.1** (`mem_derivationLieAlgebra_zigzagAlgebra_iff` and `exists_derivation_coeffs_iff`) characterizing derivations of $Z(\Gamma)$ on connected graphs with $|\Gamma_0| > 1$, the connected-graph derivation dimension formula $\dim_K \mathrm{Der}(Z(\Gamma)) = 3|E(\Gamma)| + 1$ (`finrank_derivationLieAlgebra_zigzagAlgebra`), **Remarks 3.2(2)(i)** (`eq_zero_of_isAntiDerivation`) showing every anti-derivation of $Z(\Gamma)$ vanishes for $|\Gamma_0| > 1$, and **Remarks 3.2(2)(ii)** (`mem_derivationLieAlgebra_of_isJordanDerivation`, with non-degenerate witness `exists_nonzero_isJordanDerivation_typeA2_rat`) showing every Jordan derivation of $Z(\Gamma)$ is a derivation when $2 \neq 0$ in $K$.
  - **Section 4 (`HochschildDimension.lean`)**: **Lemma 4.1** (`finrank_derivationLieAlgebra_of_isTree`, proved alongside the $6 \times 6$ matrix base case `toMatrix_derivation_typeA2` and the leaf-deletion induction step `finrank_derivationLieAlgebra_delete_leaf`), **Equation (3.10)** (`finrank_innerDerivations_eq_sub_center`), **Lemma 4.2** (`finrank_innerDerivations_zigzagAlgebra`), **Theorem 4.3** (`finrank_hochschild_one_zigzagAlgebra` and `finrank_hochschild_one_boundQuiver_of_isTree`), and **Remarks 4.5(2)** low-degree computations on `TypeAZigzagAlgebra` (`finrank_hochschild_zero_typeAZigzagAlgebra`, `finrank_hochschild_one_typeAZigzagAlgebra`) — all proved under standard Lean axioms without external megatheorems.
- **Derived-equivalence transfers (`BrauerTreeApplications.lean`)**:
  - **Corollary 4.4** (`finrank_hochschild_one_brauerTree_of_isNondegenerate`, `finrank_hochschild_one_fullBrauerTree_of_isNondegenerate`, `finrank_hochschild_one_fullBrauerTree_of_two_le_card_polygon`, `finrank_hochschild_one_brauerTree_of_two_le_card_polygon`, and `finrank_hochschild_one_fullBrauerTree_of_two_ne_zero`) and **Remarks 4.5(1)** (`finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra`, plus `D(\mathrm{Mod})`, `D^b(\mathrm{Mod})`, and `D^b_{\mathrm{fg}}(\mathrm{Mod})` transfers) combine Theorem 4.3 with the proved `PaperLib` Rickard derived-equivalence classification of Brauer tree algebras (`BrauerConfiguration.rickard_brauerTree_isDerivedMoritaEquivalent`) and the `PaperLib` megatheorem for Rickard–Keller derived invariance of Hochschild cohomology (`PaperLib.HochschildCohomology.rickard_derivedInvariant_hochschildBimoduleCohomology`), alongside direct base cases on path Brauer trees and degree-zero derived invariance (`finrank_hochschild_zero_of_isDerivedMoritaEquivalent_zigzagAlgebra`) proved under standard Lean axioms.
  - Remarks 4.5(2) (`main.tex:347-348`) cites Mazorchuk and Stroppel (2011) as a bibliographical note on higher-degree $\mathrm{HH}^n$ of type-$A$ zigzag algebras without stating an explicit formula; we formalize the degree-$0$ and degree-$1$ specializations directly under standard Lean axioms.

Boundary hypotheses needed for boundary cases ($|\Gamma_0| = 1$, $e = 1$, and characteristic $2$) are documented with explicit counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_00349/BasisAndStructure.lean` | Generators $e^i, \alpha^{ij}, c^i$, zigzag relations (1)–(3), coordinate functionals, Example 2.1 (type-$A_n$ zigzag algebra), and Lemma 2.2. |
| `Papers/arxiv_2303_00349/DerivationCharacterization.lean` | Peirce identities (3.1)–(3.8), Lemma 3.1 iff characterization of derivations, global cycle weight, and $\dim_K \mathrm{Der}(Z(\Gamma)) = 3|E| + 1$. |
| `Papers/arxiv_2303_00349/JordanAndAntiDerivations.lean` | Jordan product, Jordan derivations, anti-derivations, Remarks 3.2(2)(i)–(ii), and characteristic-$2$ / single-vertex boundary witnesses. |
| `Papers/arxiv_2303_00349/HochschildDimension.lean` | Lemma 4.1 ($6 \times 6$ type-$A_2$ base case and leaf-deletion induction), Eq. (3.10), Lemma 4.2, Theorem 4.3, and type-$A_n$ $\mathrm{HH}^0$/$\mathrm{HH}^1$ dimensions under standard Lean axioms. |
| `Papers/arxiv_2303_00349/BrauerTreeApplications.lean` | Corollary 4.4 (multiplicity-one Brauer tree algebras), Remarks 4.5(1) (derived-equivalent algebras), path Brauer tree benchmarks, and boundary counterexamples. |
