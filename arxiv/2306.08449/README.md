# Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology* (`arXiv:2306.08449`), proving all results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms.

## Formalization Notes

The notes below record discrepancies between literal statements in `main.tex` (`arXiv:2306.08449`, *Commun. Math. Phys.* 2024, `DOI: 10.1007/s00220-023-04919-y`) and what holds mathematically under the paper's standing assumptions, together with compiling counterexamples in `Papers/arxiv_2306_08449/Counterexamples.lean` and the repaired formalization.

### 1. Nonzero projection hypothesis in the Borchers property and subobject closure

- **Source location**: Section 2.2 (`main.tex:849`, Borchers property) and Section 3.2 (`main.tex:1179–1180`, subobject closure definition; `main.tex:1193–1195`, Proposition).
- **Note**: Both the Borchers property ("for any $o \subset a$ and for any projection $E \in \mathcal{A}(o)$ there is an isometry $V \in \mathcal{A}(a)$ such that $V V^* = E$") and subobject closure ("for any projection $e \in (X, X)$...") omit the condition $E \neq 0$ (respectively $e \neq 0$). On any nontrivial Hilbert space $\mathcal{H} \neq \{0\}$, an isometry $V$ satisfies $V^* V = 1$, so $V V^* = 0$ would yield $1 = (V^* V)^2 = V^* (V V^*) V = 0$.
- **Counterexample (`Counterexamples.lean`)**: `not_exists_isometry_range_zero`, `no_isometry_range_zero` (for `scalarNet ℂ` over `OpenBall3`), and `not_splitsProjection_zero_intertwiner` (showing the zero intertwiner $0 \in (I, I)$ is a $*$-projection that fails `CStarCategory.SplitsProjection`).
- **Repair (`Net.lean`, `Cocycle.lean`, `ConjugationDHR.lean`)**: `ObservableNet.borchers` includes `E ≠ 0`; `exists_subobject_of_isStarProjection`, `splitsProjection_of_isStarProjection`, and `splitsProjection_finiteStatCocycle` include `e ≠ 0`.

### 2. Direct-sum closure of $Z^1_c(\mathcal{A}_K)$ requires non-trivial local algebras

- **Source location**: Section 3.2 (`main.tex:1180–1182`, direct-sum closure definition; `main.tex:1193–1195` and `main.tex:1230`, Proposition).
- **Note**: The standing net axioms in Section 2.2 (`main.tex:830–858`) do not exclude trivial scalar local algebras $\mathcal{A}(o) = \mathbb{C} \cdot 1_{\mathcal{H}}$ (since the Borchers property at $E = 1$ is satisfied by $V = 1$, factoriality holds as $\mathbb{C} \cdot 1$, and relative Haag duality holds as $(\mathbb{C} \cdot 1)'' \cap \mathcal{B}(\mathcal{H}) = \mathbb{C} \cdot 1$). On any such net, local algebras contain no pair of orthogonal isometries $w, v$ with $w w^* + v v^* = 1$, so $Z^1_c(\mathcal{A}_K)$ is not closed under binary direct sums.
- **Counterexample (`Counterexamples.lean`)**: `not_exists_directSum_scalarNet` and `not_exists_isDirectSum_scalarNet` prove that on the `ObservableNet` instance `scalarNet ℂ` over `OpenBall3` (which satisfies `CausalPoset`, `CausalSymmetry`, isotony, causality, covariance, factoriality, Borchers, and relative Haag duality), the identity cocycle `unitCocycle (scalarNet ℂ)` admits no direct sum with itself in `covariantCocycleCStarCategory (scalarNet ℂ)`.
- **Repair (`Net.lean`, `Cocycle.lean`, `ConjugationDHR.lean`)**: `ObservableNet.HasNonTrivialLocalAlgebras` requires each $\mathcal{A}(o)$ to contain a nontrivial orthogonal projection $E \notin \{0, 1\}$, yielding Cuntz pairs (`exists_cuntz_pair_of_borchers`) and direct-sum closure (`exists_directSum_of_hasNonTrivialLocalAlgebras`, `isDirectSum_of_hasNonTrivialLocalAlgebras`, `isDirectSum_finiteStatCocycle`). Moreover, `hasConjugate_of_hasFiniteStatistics` requires no extra assumption because any object with $k \ge 2$ orthogonal summands on a nontrivial Hilbert space automatically entails `HasNonTrivialLocalAlgebras` (`ObservableNet.hasNonTrivialLocalAlgebras_of_orthogonal_summands`).

### 3. Transporter compatibility, innerness, and intertwiners in $\Delta_c(\mathcal{A}_K)$ under factoriality

- **Source location**: Section 3.3 (`main.tex:1429–1444`, definition of localized, transportable, and covariant net morphisms; `main.tex:1471–1479`, Definition `c:6` of morphism intertwiners; `main.tex:1503–1556`, Proposition and proof of equivalence $Z^1_c(\mathcal{A}_K) \simeq \Delta_c(\mathcal{A}_K)$).
- **Note**: Under factoriality $\mathcal{A}(K)' \cap \mathcal{A}(K)'' = \mathbb{C} \cdot 1$ without assuming irreducibility $\mathcal{A}(K)'' = \mathcal{B}(\mathcal{H})$ (explicitly highlighted at `main.tex:860`):
  1. Definition `c:6` (`main.tex:1471–1479`) asks only that $t_o \in \mathcal{A}(o)$ intertwine $\rho^{(o)}_a$ and $U^\rho_o(\lambda)$, omitting compatibility with charge transporters $t_o v^\rho_{a, o} = v^\gamma_{a, o} t_a$. Without transporter compatibility, fields in $\Delta_c(\mathcal{A}_K)$ need not correspond to cocycle intertwiners.
  2. The definition of covariant morphism (`main.tex:1429–1444`) omits both transporter covariance $v^\rho_{o, o'} U^\rho_o(\lambda) = U^\rho_{o'}(\lambda) v^\rho_{o, o'}$ and innerness of the cocycle defect $U(\lambda)^* U^\rho_o(\lambda) \in \mathcal{A}(K)''$. When $\mathcal{A}(K)'' \neq \mathcal{B}(\mathcal{H})$, the proof step `main.tex:1514–1522` checks only that the reconstructed operator $X_b(\lambda) = U(\lambda)^{-1} v^*_{\lambda\partial_0 b, a} U_a(\lambda) v_{a, \partial_1 b}$ commutes with $\mathcal{A}(|b|^\perp)$, which by relative Haag duality $\mathcal{A}(o) = \mathcal{A}(K)'' \cap \mathcal{A}(o^\perp)'$ (`main.tex:852`) does not establish $X_b(\lambda) \in \mathcal{A}(|b|)$ unless $X_b(\lambda) \in \mathcal{A}(K)''$.
- **Counterexamples (`Counterexamples.lean`)**:
  - `nonconstant_local_intertwiner_without_transporter` exhibits a nonconstant local operator field on `scalarNet ℂ` satisfying all conditions of Definition `c:6` for `cocycleToMorphism (unitCocycle _)` while violating `intertwine_transporter`.
  - `scalarNet_two_globalVN_ne_top`, `unconstrained_intertwiner_proj_scalarNet2`, and `outerSymmetryRep_covariant_and_not_mem_alg` on `scalarNet (EuclideanSpace ℂ (Fin 2))` witness a non-irreducible factorial net (`globalVN ≠ ⊤`), show why membership in local algebras `𝒜(o) ⊆ 𝒜(K)''` cannot be dropped for intertwiners (`diagProjTwo` commutes with all local algebras, `map`, and `rep`), and construct a unitary representation `outerSymmetryRep` satisfying covariance (`covariant_map`) and commutation with transporters (`transporter_mul_rep`) whose reconstructed cocycle `star (net₂.repOp g) * ...` fails to belong to `net₂.alg b.supp` (and `net₂.globalVN`).
- **Repair (`CategoryEquiv.lean`)**: `CovariantNetMorphism` includes `transporter_mul_rep` and `rep_inner`, and `MorphismIntertwiner` includes `intertwine_transporter`, restoring `cocycleCategoryEquivalence` and `cocycleCStarEquivalence` under factoriality without irreducibility.

## Source & Attribution

- **Title**: *Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology*
- **Author(s)**: Fabio Ciolli, Giuseppe Ruzzi, Ezio Vasselli
- **Copyright**: Copyright © 2024 Fabio Ciolli, Giuseppe Ruzzi, Ezio Vasselli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.08449 (`arXiv:2306.08449v2`); DOI: https://doi.org/10.1007/s00220-023-04919-y; Communications in Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The formalization develops the covariant cohomology of observable nets over abstract causal posets and constructs a symmetric, rigid tensor $C^*$-category of covariant $1$-cocycles with finite statistics:

1. **Causal posets & observable nets (`Poset.lean`, `Net.lean`, `Counterexamples.lean`)**: Singular simplices $\Sigma_n(K)$, simplicial paths and elementary homotopies, properties **K1–K7** (`CausalPoset`), monoid/group symmetry actions (`CausalSymmetry`), observable nets with isotony, causality, $\mathcal{P}$-covariance, factoriality, the Borchers property, and relative Haag duality (`ObservableNet`), together with concrete 4D Cauchy-slice open-ball (`OpenBall3`) and 2D interval (`OpenInterval1`) poset examples and reference scalar nets (`scalarNet`).
2. **Covariant $1$-cocycles & equivalence with net morphisms (`Cocycle.lean`, `NetMorphisms.lean`, `CategoryEquiv.lean`)**: The unital $C^*$-category $Z^1_c(\mathcal{A}_K)$ (`covariantCocycleCStarCategory`), subobject splitting (`exists_subobject_of_isStarProjection`), direct-sum closure (`exists_directSum_of_hasNonTrivialLocalAlgebras`), localized transportable covariant morphisms $\Delta_c(\mathcal{A}_K)$ (`CovariantNetMorphism`), and their categorical and $C^*$-categorical equivalence (`cocycleCategoryEquivalence`, `cocycleCStarEquivalence`).
3. **Tensor structure & permutation symmetry (`TensorBraiding.lean`)**: Strict monoidal structure (`instMonoidalCategoryCovariantCocycle`), cross-product transport `X × Y` (`crossPath`), homotopy and disjoint-endpoint symmetry lemmas (`sim:1`–`sim:3`), and the unitary braiding $\varepsilon(X, Y)$ (`instBraidedCategoryCovariantCocycle`, `instSymmetricCategoryCovariantCocycle`).
4. **Simple conjugates, finite statistics, parastatistics, and DHR conjugation (`SimpleConjugates.lean`, `LeftInverse.lean`, `FiniteStatistics.lean`, `Parastatistics.lean`, `ConjugationDHR.lean`)**: Simple cocycles and their explicit conjugates (`simpleConjCocycle`), positive/normalized/standard left inverses (`LeftInverse`), Kadison–Schwarz and faithfulness, finite irreducible direct-sum decomposition, symmetric-group representations (`permHom`), Bose/Fermi Riesz projectors (`signedProjector`), statistical phase $\chi(X) \in \{1, -1\}$ and dimension $d(X) \in \mathbb{N}_{>0}$, simplicity of the determinant subobject $D \subseteq X^{\otimes d}$, the general conjugate construction (`hasConjugate_of_hasFiniteStatistics`, `hasConjugate_finiteStat_with_hasFiniteStatistics`), and the symmetric rigid tensor $C^*$-category `FiniteStatCocycle net`.
5. **Infinite-dimensional lattice net & non-degenerate witnesses (`LatticeAlgebra.lean`, `LatticeWitnesses.lean`)**: Concrete infinite-dimensional observable net `latticeNet` over `OpenBall3` on $\ell^2((\mathbb{R}^3 \to_0 \mathrm{Fin}\,2), \mathbb{C})$ satisfying factoriality ($\mathcal{A}(K)'' = \mathcal{B}(\mathcal{H})$), the Borchers property, relative Haag duality, and `HasNonTrivialLocalAlgebras`, together with a simple non-trivial covariant $1$-cocycle `latticePhaseCocycle` (`roberts ≠ 1`, unitarily inequivalent to `unitCocycle`), a reducible finite-statistics binary direct sum (`exists_directSum_latticePhase_unit`), and the associated net morphism `latticePhaseNetMorphism`.

### Formalization Refinements & Standing Conventions

Three statement-level discrepancies found in the source text—nonzero projection guards in the Borchers property and subobject splitting, the necessity of non-trivial local algebras (`HasNonTrivialLocalAlgebras`) for general direct-sum closure in $Z^1_c(\mathcal{A}_K)$, and explicit transporter-covariance/innerness/intertwiner-transporter hypotheses in $\Delta_c(\mathcal{A}_K)$ when the net is factorial without being irreducible—are documented with compiling counterexamples and amended statements in `## Formalization Notes`. Note also that `hasConjugate_of_hasFiniteStatistics` itself requires no extra `HasNonTrivialLocalAlgebras` hypothesis: any object decomposing into $k \ge 2$ orthogonal summands on a nontrivial Hilbert space automatically induces `HasNonTrivialLocalAlgebras` (`ObservableNet.hasNonTrivialLocalAlgebras_of_orthogonal_summands`).

Routine formalization modeling choices matching the paper's text include:
- Symmetry parameters $P$ carry `[Monoid P]` (covering both groups via `ObservableNet.ofGroupCovariance` and semigroup actions as discussed in Section 4).
- In the left-inverse bimodule axiom (`LeftInverse.map_bimodule`), the morphism endpoints follow categorical composition order $s \in (Y, Y')$ and $r \in (Z', Z)$ so that $(1_X \otimes s) \cdot t \cdot (1_X \otimes r) \in (X \otimes Z', X \otimes Y')$.

## Module Map

| Module | Source Section (`main.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Poset.lean` | §2.1 | `Simplex`, `CausalPath`, `DisjointPaths`, `CausalPoset`, `CausalSymmetry`, `exists_disjoint_paths_of_perp_endpoints` |
| `Net.lean` | §2.2 | `ObservableNet`, `ObservableNet.ofGroupCovariance`, `globalVN`, `globalCStar`, `HasNonTrivialLocalAlgebras`, `exists_cuntz_pair_of_borchers` |
| `Cocycle.lean` | §3.1–§3.2 | `CovariantCocycle`, `Intertwiner`, `covariantCocycleCStarCategory`, `unitCocycle`, `IsIrreducible`, `exists_subobject_of_isStarProjection`, `exists_directSum_of_hasNonTrivialLocalAlgebras` |
| `NetMorphisms.lean` | §3.3 (, Lemmas `c:2`, `c:4`) | `CovariantCocycle.rhoAt`, `covRep`, `Intertwiner.intertwine_transporter`, `app_mul_rhoAt`, `app_mul_covRep` |
| `CategoryEquiv.lean` | §3.3 (, Prop. `c` equiv.) | `CovariantNetMorphism`, `MorphismIntertwiner`, `cocycleToMorphism`, `morphismToCocycle`, `cocycleCategoryEquivalence`, `cocycleCStarEquivalence` |
| `TensorBraiding.lean` | §3.4–§3.5 | `CovariantCocycle.tensor`, `crossOp`, `crossPath`, `braidOp`, `braiding`, `instMonoidalCategoryCovariantCocycle`, `instSymmetricCategoryCovariantCocycle` |
| `Counterexamples.lean` | §2.3 ( examples) & §2.2/§3.2/§3.3 sharpness | `CausalPath.homotopic_of_directed`, `OpenBall3`, `OpenInterval1`, `not_complement_pathConnected_openInterval1`, `scalarNet`, `phaseCocycle`, formalization notes counterexamples |
| `SimpleConjugates.lean` | §3.6 (, Def. `con:0`, Lem. `con:2a`, Thm. `con:4`) | `IsConjugatePair`, `CovariantCocycle.HasConjugate`, `IsSimpleWith`, `IsSimple`, `simpleConjCocycle`, `IsSimple.hasConjugate`, `IsSimple.isIrreducible` |
| `LeftInverse.lean` | §3.6 (`main.tex:2156–2185`) | `LeftInverse`, `LeftInverse.IsStandard`, `HasFiniteStatistics`, `strictSimpleLeftInverse`, `kadison_schwarz`, `eq_zero_of_map_star_comp_self`, `card_orthogonal_projections_le` |
| `FiniteStatistics.lean` | §3.6 (`main.tex:2173–2193`) | `polarFactor`, `IsMinimalProjection`, `exists_irreducible_decomposition_of_hasFiniteStatistics`, closure of `HasFiniteStatistics` under iso/tensor/direct sum/subobjects |
| `Parastatistics.lean` | §3.6 (`main.tex:2195–2203`) | `tensorPow`, `adjSwap`, `permHom`, `signedProjector`, `map_signedProjector_succ`, `statPhase`, `statDim`, `exists_simple_det_subobject` |
| `ConjugationDHR.lean` | §3.6 (`main.tex:2179–2214`) | `IsSimple.hasFiniteStatistics`, `IsIrreducible.hasConjugate`, `hasConjugate_of_hasFiniteStatistics`, `FiniteStatCocycle`, `instRigidCategoryFiniteStatCocycle`, `splitsProjection_finiteStatCocycle`, `isDirectSum_finiteStatCocycle` |
| `LatticeAlgebra.lean` | §2.2–§2.3 infinite-dimensional lattice carrier | `LatticeSite`, `LatticeConfig`, `LatticeHilbert`, `siteOp`, `regionVN`, `regionVN_eq_commutant_compl`, `latticeTranslRep`, `exists_isometry_range_eq_of_isometry_le` |
| `LatticeWitnesses.lean` | §2.2 & §3.1–§3.6 non-degenerate sector witnesses | `closedBall_sdiff_equiv`, `latticeNet`, `latticeNet_hasNonTrivialLocalAlgebras`, `latticePhaseCocycle`, `isEmpty_unitaryIso_unit_latticePhase`, `latticePhaseCocycle_isSimpleWith`, `exists_directSum_latticePhase_unit`, `latticePhaseNetMorphism` |
