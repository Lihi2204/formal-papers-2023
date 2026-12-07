# Normal Categories of Normed Algebra of Finite Rank Bounded Operators (`arXiv:2310.19613v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
P. G. Romeo and A. Anju, *Normal Categories of Normed Algebra of Finite Rank Bounded Operators*
(`arXiv:2310.19613v1`). All declarations live inside `namespace Papers.arxiv_2310_19613`.

## Overview & Scope

For a real or complex Hilbert space $H$ (`[RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]`), let $\mathcal{S} = \mathcal{F}(H)$ be the two-sided ideal of finite-rank bounded linear operators on $H$, equipped with the operator norm and Hilbert-space adjoint involution (`FiniteRankOp 𝕜 H`). Because $\mathcal{S}$ is a regular semigroup, its principal left ideals $\mathscr{L}(\mathcal{S})$ and principal right ideals $\mathscr{R}(\mathcal{S})$ form Nambooripad normal categories. This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and examples from Sections 2–5 of `arXiv:2310.19613v1`:

1. **Finite-Rank Normed `*`-Algebra & Orthogonal Projections (Section 2)**:
   - `FiniteRankOp 𝕜 H` built directly on `ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H`, inheriting non-unital normed ring, `𝕜`-normed space, and `*`-ring structures with diagrammatic multiplication `(A * B).toOp x = B.toOp (A.toOp x)` matching the paper's composition convention.
   - Orthogonal projections `projOp M : FiniteRankOp 𝕜 H` onto finite-dimensional subspaces $M \le H$, characterization of Green's relation $\mathscr{L}$ via ranges (`leftPrincipalIdeal_eq_iff`) and Green's relation $\mathscr{R}$ via kernels (`rightPrincipalIdeal_eq_iff`), von Neumann regularity of $\mathcal{S}$ (`instIsRegularSemigroupFiniteRankOp`), and Lemma 3.1 (`isSelfAdjoint_iff_ker_eq_orthogonal_range`).

2. **Ideal Normal Categories & Retractions (Section 3)**:
   - Characterization of principal ideals $\mathcal{S} P_M$ and $P_M \mathcal{S}$, normed hom-sets $\mathscr{L}(\mathcal{S})(\mathcal{S} P_M, \mathcal{S} P_N) \simeqₗᵢ[\mathbf{K}] P_M \mathcal{S} P_N$ (Proposition 3.1) and $\mathscr{R}(\mathcal{S})(P_M \mathcal{S}, P_N \mathcal{S}) \simeqₗᵢ[\mathbf{K}] P_N \mathcal{S} P_M$ (Proposition 3.2).
   - Unique contractive and norm-1 retractions to inclusions (Propositions 3.3 and 3.5(2), including the sharp boundary condition $M \neq \{0\}$ documented in `## Formalization Notes`), isomorphism criteria, and normal factorizations (Propositions 3.4 and 3.5(3)–(4)).
   - Worked finite-dimensional illustrations on $\mathbb{R}^2$ and $\mathbb{R}^3$ (Examples 3.1 and 3.2).

3. **Normal Category Isomorphisms via Hilbert Space Duality (Section 4)**:
   - The normal category $\mathscr{F}(H)$ (`FinDimSubspace 𝕜 H`) of finite-dimensional subspaces of $H$ and Theorem 4.1 (`leftIdealNormalCatIsoFinDimSubspace`, `leftIdealFinDimSubspaceHomEquiv`): $\mathscr{L}(\mathcal{S}) \cong \mathscr{F}(H)$ as normal categories and `𝕜`-linear isometries on hom-sets.
   - Theorem 4.2 (`finDimSubspaceNormalCatIsoDual`, `finDimSubspaceDualHomEquiv`): $\mathscr{F}(H) \cong \mathscr{F}(H')$ as normal categories and conjugate-linear isometries on hom-sets, built on `ContinuousLinearMap.HilbertDual 𝕜 H`.
   - Theorem 4.4 (`leftIdealNormalCatIsoRightIdeal`, `leftIdealRightIdealHomEquiv`): $\mathscr{L}(\mathcal{S}) \cong \mathscr{R}(\mathcal{S})$ via $\mathcal{S} P_M \mapsto P_M \mathcal{S}$ and $\rho(P_M, T, P_N) \mapsto \lambda(P_M, T^*, P_N)$.
   - Theorem 4.3 (`rightIdealNormalCatIsoDualFinDimSubspace`, `rightIdealDualFinDimSubspaceHomEquiv`): $\mathscr{R}(\mathcal{S}) \cong \mathscr{F}(H')$.

4. **Semigroup of Normal Cones & Normed Algebras of Bounded Normal Cones (Section 5)**:
   - Theorem 5.1 (`unboundedFiniteRankMulEquivCone`) and Corollary 5.1 (`isRegularSemigroup_unboundedFiniteRankOp`): semigroup isomorphism between the regular semigroup $\mathcal{S}'$ (`UnboundedFiniteRankOp 𝕜 H`) of all (not necessarily bounded) finite-rank linear operators on $H$ and the semigroup of all normal cones in $\mathscr{F}(H)$.
   - Example 5.1 (`example51NormalCones`): explicit rank-1 finite-rank unbounded operator $T(e_n) = (n + 1)e_0$ ($n \in \mathbb{N}$, corresponding to $T(e_n) = n e_1$ for $n \ge 1$) on $\ell^2(\mathbb{N}, \mathbf{K})$ generating normal cones $\gamma^T$, $\rho^T$, and $\lambda^T$.
   - Definition 5.1 (`IsBoundedNormalConeF`, `IsBoundedNormalConeL`, `IsBoundedNormalConeR`, `BoundedConeF`, `BoundedConeL`, `BoundedConeR`), Theorem 5.2 (`boundedConeLLinearIsometryEquiv`, `boundedConeLMulEquiv`: $B\mathscr{L}(\mathcal{S}) \cong \mathcal{S}$ as a normed algebra), Theorem 5.3 (`boundedConeRConjLinearIsometryEquiv`, `boundedConeRMulEquiv`: $B\mathscr{R}(\mathcal{S}) \cong \mathcal{S}$ via $T \mapsto \lambda^{T^*}$), and joint infinite-dimensional non-vacuity on $\ell^2(\mathbb{N}, \mathbb{C})$ (`infiniteDimensional_l2_bounded_and_unbounded_cones`).

## Section-to-Module Map

| Paper Reference (`arXiv:2310.19613v1`) | Lean Module | Key Declarations (`Papers.arxiv_2310_19613`) |
| --- | --- | --- |
| Section 2 (Preliminaries, Lemma 2.1) | [`Papers/arxiv_2310_19613/FiniteRankAlgebra.lean`](Papers/arxiv_2310_19613/FiniteRankAlgebra.lean) | `FiniteRankOp`, `projOp`, `instIsRegularSemigroupFiniteRankOp`, `isSelfAdjoint_iff_ker_eq_orthogonal_range` |
| Section 3 (Props 3.1–3.5, Examples 3.1–3.2) | [`Papers/arxiv_2310_19613/IdealCategories.lean`](Papers/arxiv_2310_19613/IdealCategories.lean) | `leftIdealObj`, `rightIdealObj`, `leftIdealHomLinearIsometryEquiv`, `rightIdealHomLinearIsometryEquiv`, `leftIdeal_unique_retraction_norm_eq_one`, `leftIdeal_normal_factorization`, `rightIdeal_normal_factorization`, `example_3_1_plane_projections`, `example_3_2_r3_subspaces` |
| Section 4.1 ($\mathscr{F}(H)$, Theorem 4.1) | [`Papers/arxiv_2310_19613/SubspaceCategories.lean`](Papers/arxiv_2310_19613/SubspaceCategories.lean) | `FinDimSubspace`, `FinDimSubspace.instNormalCategory`, `leftIdealNormalCatIsoFinDimSubspace`, `leftIdealFinDimSubspaceHomEquiv` |
| Sections 4.2–4.4 (Theorems 4.2, 4.3, 4.4) | [`Papers/arxiv_2310_19613/DualityAndAdjointCategories.lean`](Papers/arxiv_2310_19613/DualityAndAdjointCategories.lean) | `rieszDualSubspace`, `finDimSubspaceNormalCatIsoDual`, `finDimSubspaceDualHomEquiv`, `leftIdealNormalCatIsoRightIdeal`, `leftIdealRightIdealHomEquiv`, `rightIdealNormalCatIsoDualFinDimSubspace`, `rightIdealDualFinDimSubspaceHomEquiv` |
| Section 5 (Theorem 5.1, Corollary 5.1, Example 5.1) | [`Papers/arxiv_2310_19613/NormalConesAndExample.lean`](Papers/arxiv_2310_19613/NormalConesAndExample.lean) | `UnboundedFiniteRankOp`, `coneOfUnboundedFiniteRankOp`, `unboundedFiniteRankMulEquivCone`, `isRegularSemigroup_unboundedFiniteRankOp`, `example51UnboundedOp`, `example51ProjMulOp`, `example51NormalCones` |
| Section 5 (Definition 5.1, Theorems 5.2–5.3) | [`Papers/arxiv_2310_19613/BoundedCones.lean`](Papers/arxiv_2310_19613/BoundedCones.lean) | `BoundedConeF`, `BoundedConeL`, `BoundedConeR`, `boundedConeLLinearIsometryEquiv`, `boundedConeLMulEquiv`, `boundedConeRConjLinearIsometryEquiv`, `boundedConeRMulEquiv`, `infiniteDimensional_l2_bounded_and_unbounded_cones` |

## Formalization Notes

1. **Zero-subspace boundary case in the norm-1 retraction uniqueness statements (Proposition 3.3 and Proposition 3.5(2))**:
   - **Source location**: `main.tex`, Section 3:
     - Proposition 3.3 (lines 223–225): *"Let $M$ and $N$ be finite-dimensional subspaces of $H$ with $M \subseteq N$. Then $\rho(P_N, P_M, P_M)$ is the unique retraction to the inclusion $\rho(P_M, P_M, P_N)$ with norm $1$."*
     - Proposition 3.5(2) (line 247): *"If $M \subseteq N$, then $\lambda(P_N, P_M, P_M)$ is the unique retraction of the inclusion $\lambda(P_M, P_M, P_N)$ with norm $1$."*
   - **Note**: When $M = \{0\}$, the orthogonal projection $P_{\{0\}}$ is the zero operator, so the canonical retractions $\rho(P_N, P_{\{0\}}, P_{\{0\}})$ and $\lambda(P_N, P_{\{0\}}, P_{\{0\}})$ are zero morphisms of operator norm $0$ rather than $1$. Moreover, in the proof of Proposition 3.3 (line 227), the step inferring $\|P\| = 1$ for an idempotent $P$ with $R(P) = M$ applies only when $M \neq \{0\}$; at $M = \{0\}$, no retraction has norm $1$ because the unique morphism from $\mathcal{S} P_N$ to $\mathcal{S} P_{\{0\}} = \{0\}$ (and from $P_N \mathcal{S}$ to $P_{\{0\}} \mathcal{S} = \{0\}$) has norm $0$.
   - **Formalization**:
     - Counterexamples at $M = \bot$: `exists_leftIdeal_no_norm_one_retraction_at_bot` and `exists_rightIdeal_no_norm_one_retraction_at_bot` in [`Papers/arxiv_2310_19613/IdealCategories.lean`](Papers/arxiv_2310_19613/IdealCategories.lean).
     - Amended statements in [`Papers/arxiv_2310_19613/IdealCategories.lean`](Papers/arxiv_2310_19613/IdealCategories.lean):
       - For all $M \le N$ (including $M = \bot$), $\rho(P_N, P_M, P_M)$ and $\lambda(P_N, P_M, P_M)$ are the unique retractions to the inclusions with operator norm $\le 1$ (`leftIdeal_unique_retraction_norm_le_one`, `rightIdeal_unique_retraction_norm_le_one`).
       - Whenever $M \neq \bot$ and $M \le N$, they are the unique retractions with operator norm equal to $1$ (`leftIdeal_unique_retraction_norm_eq_one`, `rightIdeal_unique_retraction_norm_eq_one`).

## Source & Attribution

- **Title**: *Normal Categories of Normed Algebra of Finite Rank Bounded Operators*
- **Authors**: P. G. Romeo, A. Anju
- **Source**: [arXiv:2310.19613](https://arxiv.org/abs/2310.19613) (`arXiv:2310.19613v1`, submitted 30 October 2023)
- **Copyright**: Copyright © 2023 P. G. Romeo, A. Anju (retained under the Creative Commons license below)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind, as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: The Lean 4 source files in [`Papers/arxiv_2310_19613/`](Papers/arxiv_2310_19613/) and this `README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:2310.19613v1`.
- **Non-Endorsement Notice**: Neither the original authors nor arXiv endorse this formalization or any statements made herein.
