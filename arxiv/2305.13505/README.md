# Abstract Embeddability Ranks (`arXiv:2305.13505`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Florent P. Baudier and Christian Rosendal, *Abstract embeddability ranks*,
`arXiv:2305.13505` (`main.tex`).

### 1. Completeness of $E$ in the uniform and bi-Lipschitz cases of Lemma `\ref{lem:elementary}`

- **Source location**: `main.tex` (`arXiv:2305.13505`),
  Section 2.2, Lemma `\ref{lem:elementary}` (lines 362–370, proof lines 372–421).
- **Note**: Lemma `\ref{lem:elementary}` is stated for arbitrary metric spaces $X$ and $E$
  and a countable dense subset $D \subseteq X$, asserting that the relation $<$ is ill-founded on
  $\mathcal{Coa}(D, E)$, $\mathcal{Uni}(D, E)$, and $\mathcal{Lip}(D, E)$ if and only if $X$
  coarsely embeds, uniformly embeds, respectively bi-Lipschitz embeds into $E$. The proof establishes
  the coarse case (where extending a coarse embedding from $D$ to $X$ requires no completeness of
  $E$) and remarks that the uniform and bi-Lipschitz cases are analogous. Without completeness of
  $E$, however, an infinite descending chain in $\mathcal{Uni}(D, E)$ or $\mathcal{Lip}(D, E)$
  produces a uniform or bi-Lipschitz embedding on the dense subset $D \to E$, which need not extend
  to $X \to E$.
- **Formal counterexamples**: Taking $X = \mathbb{R}$, $E = \mathbb{Q}$, and $D = \mathbb{Q}
  \subseteq \mathbb{R}$ (all satisfying the stated hypotheses of Lemma `\ref{lem:elementary}`),
  both $\mathcal{Uni}(D, \mathbb{Q})$ and $\mathcal{Lip}(D, \mathbb{Q})$ are ill-founded (witnessed
  by the isometric inclusion $D \to \mathbb{Q}$), whereas no uniform or bi-Lipschitz embedding
  $\mathbb{R} \to \mathbb{Q}$ exists because any uniform embedding of metric spaces is injective
  while $\mathbb{R}$ is uncountable and $\mathbb{Q}$ is countable:
  - `Papers.arxiv_2305_13505.exists_illFounded_simpleUniRel_not_exists_uniformEmbedding_rat`
    (`Papers/arxiv_2305_13505/SimpleRanks.lean`)
  - `Papers.arxiv_2305_13505.exists_illFounded_simpleLipRel_not_exists_biLipschitzEmbedding_rat`
    (`Papers/arxiv_2305_13505/SimpleRanks.lean`)
- **Amended statements**:
  - For arbitrary metric spaces $X, E$ and dense $D \subseteq X$, ill-foundedness of $<$ on
    $\mathcal{Coa}(D, E)$ is equivalent to coarse embeddability $X \to E$
    (`Papers.arxiv_2305_13505.not_wellFounded_simpleCoaRel_iff`), while ill-foundedness on
    $\mathcal{Uni}(D, E)$ and $\mathcal{Lip}(D, E)$ is equivalent to uniform / bi-Lipschitz
    embeddability of the dense subspace $D \to E$
    (`Papers.arxiv_2305_13505.not_wellFounded_simpleUniRel_iff_range`,
    `Papers.arxiv_2305_13505.not_wellFounded_simpleLipRel_iff_range`).
  - Adding the completeness hypothesis `[CompleteSpace E]` (which is already assumed in Theorem
    `\ref{thm:elementary}`, lines 449–455) yields the full equivalence with uniform and
    bi-Lipschitz embeddability of $X$ into $E$:
    `Papers.arxiv_2305_13505.not_wellFounded_simpleUniRel_iff` and
    `Papers.arxiv_2305_13505.not_wellFounded_simpleLipRel_iff`
    (`Papers/arxiv_2305_13505/SimpleRanks.lean`).

## Source & Attribution

- **Title**: *Abstract embeddability ranks*
- **Author(s)**: Florent P. Baudier, Christian Rosendal
- **Copyright**: Copyright © 2024 Florent P. Baudier, Christian Rosendal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.13505 (`arXiv:2305.13505v1`); DOI: https://doi.org/10.1016/j.exmath.2024.125563; Expositiones Mathematicae (Rank #234)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all definitions, lemmas, propositions, theorems, and corollaries of
`arXiv:2305.13505` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and no additional axioms.

- The main coarse universality theorem (`\label{T:B}`, `coarse_universality_of_forall_intSchreierC0`)
  and all rank, Schreier-space, and Aharoni-embedding results are proved unconditionally under
  standard Lean axioms.
- The set-theoretic extraction results of Section 1 and Section 3
  (`\label{lem:tower}`, and the $\mathfrak{b} > \aleph_1$ equi-coarse
  extraction proposition) take Martin's Axiom (`MartinsAxiomFull`), the negation of the Continuum
  Hypothesis (`¬ ContinuumHypothesis`), or the bounding-number inequality
  $\aleph_1 < \mathfrak{b}$ as explicit hypotheses, matching the source paper.
- One minor completeness hypothesis needed for the uniform and bi-Lipschitz clauses of Lemma
  `\ref{lem:elementary}` is documented with formal counterexamples and repaired equivalences in
  `## Formalization Notes`.

## Section-to-Module Map

| Paper section | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1 | Discrete scale set $\mathcal{Z}$, rounding $t_-, t_+$, Polish space $\mathcal{N}$, moduli $\kappa_\phi, \omega_\phi$, Borel classes $\mathcal{M}_{\mathrm{coarse}}, \mathcal{M}_{\mathrm{uniform}}, \mathcal{M}_{\mathrm{Lipschitz}}$ | `Papers.arxiv_2305_13505.FunctionalModuli` | `Scale`, `Scale.floor`, `Scale.ceil`, `Modulus`, `compressionModulus`, `expansionModulus`, `coarseModuli`, `uniformModuli`, `lipschitzModuli`, `IsCoarseEmbeddingMap`, `IsUniformEmbeddingMap`, `IsBiLipschitzEmbeddingMap`, `isCoarseEmbeddingMap_iff_coarseSpace`, `isUniformEmbeddingMap_iff_isUniformEmbedding`, `isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith` |
| Section 2.2 | Simple embeddability spaces $\Omega(D, E)$, $\mathcal{Coa}(D, E)$, $\mathcal{Uni}(D, E)$, $\mathcal{Lip}(D, E)$, Lemma `\ref{lem:elementary}`, Theorem `\ref{boundedness}` (Kunen–Martin), Theorem `\ref{thm:elementary}` | `Papers.arxiv_2305_13505.SimpleRanks` | `relRank`, `relRank_lt_omega_one_of_analytic`, `relRank_lt_omega_one_of_analytic_borel`, `simpleCoaRel`, `simpleUniRel`, `simpleLipRel`, `not_wellFounded_simpleCoaRel_iff`, `not_wellFounded_simpleUniRel_iff`, `not_wellFounded_simpleLipRel_iff`, `exists_isCoarseEmbeddingMap_or_relRank_simpleCoa_lt_omega_one`, `exists_isUniformEmbeddingMap_or_relRank_simpleUni_lt_omega_one`, `exists_isBiLipschitzEmbeddingMap_or_relRank_simpleLip_lt_omega_one` |
| Section 2.3 | Free $R$-spans, subsymmetric Schauder bases, standard basis of $c_0 = C_0(\mathbb{N}, \mathbb{R})$, spaces $\Theta(R, (e_n), E)$, $\mathcal{Coa}/\mathcal{Uni}/\mathcal{Lip}(R, (e_n), E)$, Lemma `\ref{lem:module}`, subsymmetric dichotomy and rational / $c_0$ corollaries | `Papers.arxiv_2305_13505.SchauderRanks` | `basisSpanSet`, `c0SchauderBasis`, `IsSubsymmetric`, `isSubsymmetric_c0SchauderBasis`, `schauderCoaRel`, `schauderUniRel`, `schauderLipRel`, `not_wellFounded_schauderCoaRel_iff`, `not_wellFounded_schauderUniRel_iff`, `not_wellFounded_schauderLipRel_iff`, `exists_isCoarseEmbeddingMap_basisSpan_or_rank_lt_omega_one`, `exists_isCoarseEmbeddingMap_or_rank_schauderCoa_rat_lt_omega_one`, `exists_isCoarseEmbeddingMap_c0_or_rank_schauderCoa_int_lt_omega_one` |
| Section 1 & Section 2.4 | Schreier metric subspaces $\mathbb{Z}[\mathcal{S}_\alpha]_{c_0}$, ordinal rank lower bound $\omega^\alpha + 1$, $c_0$ coarse embeddability characterization, Main Theorem `\ref{T:B}` (coarse universality via Aharoni's theorem) | `Papers.arxiv_2305_13505.SchreierUniversality` | `schreierSpaceSet`, `intSchreierC0Set`, `ratSchreierC0Set`, `omega0_opow_add_one_le_relRank_schauderCoa`, `exists_isCoarseEmbeddingMap_completion_iff`, `exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0`, `exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0_of_separable`, `coarse_universality_of_forall_intSchreierC0`, `coarse_universality_coarseSpace_of_forall_intSchreierC0` |
| Section 1 & Section 3 | Equi-coarse families, Lemma `\ref{lem:tower}`, cardinal chain $\aleph_1 \le \mathfrak{t} \le \mathfrak{b} \le \mathfrak{c}$, Lemma `\ref{prop:expansion}`, $\mathfrak{b} > \aleph_1$ extraction proposition, Proposition `\ref{prop:equi-coarse}` | `Papers.arxiv_2305_13505.EquiCoarse` | `IsEquiCoarseEmbeddingFamily`, `isEquiCoarseEmbeddingFamily_iff_exists_coarseModuli`, `exists_pseudoIntersection_omega_one_of_ma_not_ch`, `cardinal_invariants_chain`, `exists_uncountable_monotone_sandwiched_of_aleph_one_lt_boundingNumber`, `exists_uncountable_equiCoarse_of_aleph_one_lt_boundingNumber`, `exists_uncountable_equiCoarse_omega_one_of_ma_not_ch` |

## Supporting Reusable Infrastructure

Several general mathematical results used by this formalization live in `PaperLib`:

- `PaperLib.Topology.MetricSpace.Aharoni`: Aharoni's $(10, 1)$-bi-Lipschitz embedding theorem
  for every separable pseudometric space into the positive cone $c_0^+ \subseteq C_0(\mathbb{N}, \mathbb{R})$.
- `PaperLib.SetTheory.Ordinal.SchreierFamily`: the transfinite Schreier hierarchy
  $\mathcal{S}_\alpha$ ($\alpha < \omega_1$), hereditary and Cantor-space compactness properties,
  and the exact end-extension rank $\mathrm{rk}(\mathcal{S}_\alpha, \prec^\star) = \omega^\alpha + 1$.
- `PaperLib.SetTheory.Descriptive.KunenMartin`: the Kunen–Martin boundedness theorem for
  analytic well-founded relations on Hausdorff and Polish spaces.
- `PaperLib.SetTheory.Cardinal.TowerNumber`: the tower number $\mathfrak{t}$, the
  bounding number $\mathfrak{b}$, the chain $\aleph_1 \le \mathfrak{t} \le \mathfrak{b} \le \mathfrak{c}$,
  Martin's Axiom evaluations, and the monotone-sequence sandwiching lemma under $\mathfrak{b} > \aleph_1$.
