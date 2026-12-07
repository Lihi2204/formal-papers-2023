# Representations of Smith Algebras Which Are Free over the Cartan Subalgebra (`arXiv:2308.07881`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vyacheslav Futorny, Samuel A. Lopes, and Eduardo M. Mendonça,
*Representations of Smith algebras which are free over the Cartan subalgebra* (`arXiv:2308.07881`,
*Journal of Algebra*, 2024, DOI `10.1016/j.jalgebra.2023.11.030`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, examples,
and remarks in Sections 2 and 3 of `arXiv:2308.07881` (all declarations isolated inside
`namespace Papers.arxiv_2308_07881`):

1. **Weyl homomorphisms and exponential modules** (Section 2, Section 3.2): the algebra
   homomorphism $\varphi_{C, \lambda, X} : \mathcal{S}_u \to A_1$ into the first Weyl algebra
   $A_1$ and its Fourier dual $\tilde{\varphi}_{C, \lambda, X} = \tau \circ \varphi_{C, \lambda,
   X}$, construction of exponential modules $\mathcal{E}(p, C, \lambda, X)$ and dual exponential
   modules $\mathcal{E}(p, C, \lambda, X)^\vee$, Cartan freeness of rank $\deg p$, simplicity
   criterion, and the $\mathfrak{sl}_2$ polynomial representation.
2. **Categories $\mathfrak{U}$ and $\mathfrak{U}_1$** (Section 3, Section 3.1): Cartan-free
   modules of finite rank and rank one over $k[h]$, their $(P, Q)$ matrix-pair characterization,
   Casimir matrix equations, existence and uniqueness of central characters on $\mathfrak{U}_1$,
   torus twist autoequivalences $\mathsf{F}_\lambda$, canonical rank-one modules $A_C(X)$, and the
   explicit skeleton $\{\mathsf{F}_\lambda A_C(X)\}$ of $\mathfrak{U}_1$.
3. **Companion-matrix realization and rank-one exponential classification** (Section 3 example,
   Section 3.2): explicit matrix realization $(P(h), Q(h))$ of $\mathcal{E}(p, C, \lambda, X)$ on
   its $k[h]$-basis via the transposed companion matrix, and exact classification of degree-$1$
   exponential modules $\mathcal{E}(p, C, \lambda, X)$ and dual exponential modules
   $\mathcal{E}(p, C, \lambda, X)^\vee$ inside the skeleton of $\mathfrak{U}_1$.
4. **Submodule lattice, chains, simplicity, and minimal elements** (Section 3.3): the divisibility
   poset $\mathcal{L}_C(X)$, order-reversing isomorphism with $\mathrm{Sub}(A_C(X))$, submodule
   isomorphism $t k[h] \simeq A_C(\mathrm{Roots}_{\overline{q}})$, integral shift partial order
   $\preccurlyeq$, coprime splitting, $(p, q)$-chains, simplicity criterion for $A_C(X)$, and
   classification of minimal elements of $\mathcal{L}_C(X) \setminus \{1\}$.
5. **Composition series, socle, Grothendieck group, and exact length** (Section 3.4): star step
   $X \star \beta$, upper bound invariant $\ell(Z)$, finite length of every object of
   $\mathfrak{U}_1$, simplicity, uniqueness, and maximal-chain characterization of
   $\mathrm{soc}(A_C(X)) = A_C(X^\star)$, Smith's classification of finite-dimensional simple
   modules $L(\lambda)$, minimal-chain quotient $A_C(X) / t k[h] \simeq L(\beta)$ and converse
   realization of every finite-dimensional $L(\lambda)$, multiplicity function $\varphi_X$,
   Grothendieck group decomposition
   $[A_C(X)] = [A_C(X^\star)] + \sum_{\beta \in \underline{\mathrm{Roots}_{u+C}}} \varphi_X(\beta) [L(\beta)]$
   in `TauCeti.AbelianK0 (FGModuleCat (SmithAlgebra k g))`, the exact length formula
   $1 + \sum_{\beta} \varphi_X(\beta)$, and a concrete complex $\mathfrak{sl}_2$ witness.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Results |
|---|---|---|
| Section 2 | `Papers.arxiv_2308_07881.WeylEmbedding` | `weylAlgHom`, `ExpModule`, `ExpModule.cartanBasis`, `ExpModule.finrank_polynomial`, `ExpModule.isSimpleModule`, `Sl2PolyModule` |
| Section 3.2 (dual Weyl map) | `Papers.arxiv_2308_07881.DualWeylEmbedding` | `weylTau`, `dualWeylTheta`, `dualWeylAlgHom`, `DualExpModule` |
| Section 3, 3.1 (categories & Casimir) | `Papers.arxiv_2308_07881.CategoryU` | `CategoryU`, `CategoryU1`, `CartanMatrixMod`, `HasCentralCharacter`, `existsUnique_centralCharacter_of_rankOne` |
| Section 3.1 (skeleton of $\mathfrak{U}_1$) | `Papers.arxiv_2308_07881.RankOneModules` | `TorusTwistMod`, `torusTwistEquivalence`, `ACX`, `isCartanFreeRankOne_iff_exists_torusTwistMod_acx`, `nonempty_linearEquiv_torusTwistMod_acx_iff`, `isSkeletonOf_categoryU1Skeleton` |
| Section 3 example, Section 3.2 (rank-one classification) | `Papers.arxiv_2308_07881.ExponentialRankOne` | `expCompanionP`, `expCompanionQ`, `expModuleCartanMatrixEquiv`, `expModuleRankOneEquiv`, `nonempty_linearEquiv_expModule_rankOne_iff`, `dualExpModuleRankOneEquiv`, `isCartanFreeRankOne_iff_exists_expModule_or_dualExpModule` |
| Section 3.3 (lattice bijection) | `Papers.arxiv_2308_07881.SubmoduleLattice` | `rootsComplement`, `LCX`, `acxSubmodule`, `lcxSubmoduleOrderIso`, `acxSubmoduleEquiv` |
| Section 3.3 (chains, simplicity, minimal elements) | `Papers.arxiv_2308_07881.SubmoduleStructure` | `intShiftLE`, `intShiftLT`, `gaplessChainPoly`, `gaplessChainPoly_mem_lcx_of_isPQChain`, `isSimpleModule_acx_iff`, `minimal_lcx_iff`, `minimal_lcx_gaplessChainPoly_step` |
| Section 3.4 (finite length & socle) | `Papers.arxiv_2308_07881.CompositionSeries` | `starStep`, `ell`, `length_acx_le`, `isFiniteLength_categoryU1`, `acxSocleRoots`, `socle_acx_equiv`, `isSimpleModule_socle_acx`, `existsUnique_acxSocleRoots_eq_coset_card`, `isSimpleModule_socle_categoryU1` |
| Section 3.4 (Verma quotients, $K_0$, exact length) | `Papers.arxiv_2308_07881.GrothendieckGroup` | `smith_simpleQuotient_classification`, `quotientAcxSubmoduleEquivSimpleQuotient`, `simpleQuotient_as_acx_quotient`, `phiCount`, `phiCount_starStep_of_minimal`, `rootSupport`, `acx_abelianK0_eq`, `acx_abelianK0_eq_socle`, `length_acx_eq`, `sl2_compositionSeries_witness` |
| Top-level export | `Papers.arxiv_2308_07881` | Re-exports all paper modules |

## Canonical Shared Library Foundations

Paper definitions and theorems are stated directly on canonical shared carriers:

* `PaperLib.Algebra.SmithAlgebra.{Defs,PBW,Center,Specialization,Verma,SimpleModules}`:
  Smith algebras `Algebra.SmithAlgebra`, PBW basis, Noetherianity and domain property, Casimir
  center equivalence, $U(\mathfrak{sl}_2)$ specialization, Verma modules `VermaModule`, and
  simple quotients `SimpleQuotient`.
* `PaperLib.RingTheory.WeylAlgebra.Presentation`: first Weyl algebra `WeylAlgebra k Unit` and
  Fourier automorphism `WeylAlgebra.fourierAlgEquiv`.
* `PaperLib.LinearAlgebra.Matrix.CompanionRegular`: companion matrices `Matrix.colCompanion`.
* `PaperLib.RingTheory.SimpleModule.Socle`: module socle `TauCeti.socle` and `TauCeti.socleEquiv`.
* `TauCeti.CategoryTheory.GrothendieckGroup.Abelian`: Grothendieck group `TauCeti.AbelianK0` on
  `FGModuleCat (SmithAlgebra k g)`.

## Source & Attribution

- **Title**: *Representations of Smith algebras which are free over the Cartan subalgebra*
- **Author(s)**: Vyacheslav Futorny, Samuel A. Lopes, Eduardo M. Mendonça
- **Copyright**: Copyright © 2024 Vyacheslav Futorny, Samuel A. Lopes, Eduardo M. Mendonça (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.07881 (`arXiv:2308.07881v2`); DOI: https://doi.org/10.1016/j.jalgebra.2023.11.030; Journal of Algebra (Rank #77)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
