# Gröbner Bases for Bipartite Determinantal Ideals (`arXiv:2305.01724v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Josua Illian and Li Li, *"Gröbner bases for bipartite determinantal ideals"*, `arXiv:2305.01724v3`, Communications in Algebra (2024), DOI `10.1080/00927872.2024.2372686`.

## Module Map

- **`PaperLib.RingTheory.Groebner.ChainCriterion`**: reusable Buchberger chain criterion (Proposition 2.1 / Möller–Caniglia–Guccione–Guccione) over an arbitrary commutative ring and squarefree-leading-monomial radicality over any reduced commutative ring.
- **`Papers.arxiv_2305_01724.BipartiteQuiver`**: bipartite quivers, vertex matrices and explicit `a_γ × b_γ` sink/source matrix sizes (`card_rowIdx_sink`, `card_colIdx_sink`, `card_rowIdx_source`, `card_colIdx_source`), pseudominors, consistent monomial orders, NW–SE diagonals, and the introductory quiver and `3 × 3` S-polynomial examples (Definitions 1.1, 2.2, 2.3, 2.5; Examples 1.3, 2.4).
- **`Papers.arxiv_2305_01724.SPairConstruction`**: the pair of minors `(M, N)`, index sets `S_M` and `S_N`, monomials `L(σ, τ)`, partial signed sums `P_{σ,·}` and `P_{·,τ}`, and the row/column sum identity (Definition 2.3; Equation (1); Proposition 2.6).
- **`Papers.arxiv_2305_01724.SPairQuotient`**: incidences, the subgroup `H ≤ Sym(S_M) × Sym(S_N)`, coset invariance of `L(σ, τ)`, characterization of coinciding terms `P_{σ,·} = P_{σ',·}`, the signed double-sum expansion `P(M, N)`, and the identity `S(M, N) = P(M, N)` (Definition 2.7; Lemma 2.8; Proposition 2.9; Definition 2.14; Proposition 2.15; Example 2.4).
- **`Papers.arxiv_2305_01724.ViolationLeadingTerm`**: violations and strict violations, fixed-point propagation, zig-zag chains, cancellation of `L`, and the leading-term bound for `P(M, N)` in the absence of strict violations (Definition 2.10; Lemmas 2.11, 2.12, 2.16; Propositions 2.13, 2.17).
- **`Papers.arxiv_2305_01724.DefectTransplant`**: minor distance, adjacency, Type I and Type II defects, equivalence with single-matrix violations, and interval transplant lemmas (Definitions 2.18, 2.19, 2.20; Lemma 2.21).
- **`Papers.arxiv_2305_01724.AdjacencyTransplant`**: absence of defects for `A`-adjacent minors and absence of violations for `(A, B)`-adjacent minors via transplant constructions (Propositions 2.22, 2.24).
- **`Papers.arxiv_2305_01724.BipartiteGroebner`**: Möller's S-polynomial chain criterion recalls (`isGroebnerBasis_iff_hasSPolynomialChain`, `isGroebnerBasis_iff_hasSPolynomialChain_of_isUnit`), single-matrix and bipartite S-polynomial chains, the main Gröbner basis theorem for bipartite determinantal ideals over any commutative ring, radicality over any reduced commutative ring, and the 4-vertex quiver example (Propositions 2.1, 2.23, 2.25; Theorem 1.2; Example 1.3).
- **`Papers.arxiv_2305_01724.TensorFlattening`**: order-`n` tensors, contractions, scans, canonical flattenings, flattening equivalence classes, subspace varieties, the rank-product bound, the constructive counterexample tensor, base-field extension contraction for polynomial ideals, and algebraic-statistics independence and mixture models (Definitions 3.3, 3.4, 3.7, 3.8, 3.9, 3.11, 3.16, 3.18; Example 3.5; Remark 3.6; Lemma 3.15).
- **`Papers.arxiv_2305_01724.DoubleDeterminantal`**: double determinantal ideals, the `2 × 2 × 2` example, `n`-way tensor flattening pairs, triple determinantal ideals, and the zero-locus / radical comparison (Definition 3.1; Example 3.2; Definition 3.13).
- **`Papers.arxiv_2305_01724.DoublePrime`**: primality of double determinantal ideals `I_{m,n,u,v}^{(r)}` over any field via polynomial parametrization, generic matrix factorization, and Lemma 3.15.
- **`Papers.arxiv_2305_01724.Applications`**: Nakajima's affine graded quiver varieties (`zeroLocus_nakajimaDecoratedQuiver_eq`, `isGroebnerBasis_nakajimaDecoratedQuiver`, `isRadical_nakajimaDecoratedQuiver`), Gröbner basis / radicality / primality of double determinantal ideals, multi-axis tensor flattening Gröbner bases, prime defining ideals of subspace varieties, the double-versus-triple determinantal ideal equivalence and symmetric consequences, and algebraic-statistics independence / hidden-variable corollaries (`condIndep_hidden_ideals_eq`, `condIndep_hidden_states_ideals_eq`) (Sections 3.1–3.7; Corollaries 3.10, 3.12, 3.17; Proposition 3.14; Remark 3.19).
- **`Papers.arxiv_2305_01724`**: top-level umbrella module re-exporting all modules of the formalization.

## Source & Attribution

- **Title**: *Gröbner bases for bipartite determinantal ideals*
- **Author(s)**: Josua Illian, Li Li
- **Copyright**: Copyright © 2024 Josua Illian, Li Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.01724 (`arXiv:2305.01724v3`); DOI: https://doi.org/10.1080/00927872.2024.2372686
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.
