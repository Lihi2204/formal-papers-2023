# On exterior powers of reflection representations (`arXiv:2306.16946`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On exterior powers of reflection representations*
- **Author(s)**: Hongsheng Hu
- **Copyright**: Copyright © 2023 Hongsheng Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.16946 (`arXiv:2306.16946v2`); DOI: https://doi.org/10.1017/S0004972723000965; Bull. Aust. Math. Soc. 110 (2024) 90-102
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all compiled definitions, lemmas, propositions, claims, corollaries, and theorems of Hongsheng Hu, *On exterior powers of reflection representations* (`arXiv:2306.16946`), including a self-contained proof of Chevalley's theorem on the semisimplicity of tensor products of finite-dimensional semisimple representations in characteristic zero in `PaperLib.RepresentationTheory.Tensor.{AlgebraicEnvelope,CharZeroSemisimple}`.

## Module Map

- **`Papers.arxiv-2306.16946.Reflection`** (Section 2): generalized reflections (`IsGeneralizedReflection`), reflection hyperplanes (`reflectionHyperplane`), reflection vectors (`IsReflectionVector`), spectral decomposition (`exists_reflectionEigenvalue`, `isCompl_reflectionHyperplane_span`, `reflectionEigenvalue_ne_zero`), and rank-one functional representation (`lem_refl`).
- **`Papers.arxiv-2306.16946.ExteriorEigen`** (Section 3, Part 1): exterior power basis (`exteriorPowerBasis`, `finrank_exteriorPower`), reflection eigenspaces $V_{d,s}^+$ and $V_{d,s}^-$ (`posEigenspace`, `negEigenspace`), explicit bases (`posEigenspaceBasis`, `negEigenspaceBasis`), direct-sum decomposition (`isCompl_posEigenspace_negEigenspace`), Corollary 3.3 (`posEigenspace_eq_range_exteriorPower_subtype`, `negEigenspaceBasisOfExtend`), and basis-subset intersection (`iInf_span_image_basis_eq`).
- **`Papers.arxiv-2306.16946.ExteriorIntersection`** (Section 3, Part 2): intersection of eigenspaces $V_{d,s_i}^-$ for linearly independent reflection vectors (Proposition 3.5: `iInf_negEigenspace_eq_bot`, `iInf_negEigenspace_basis`, `finrank_iInf_negEigenspace_eq_one`) and pairwise non-isomorphism of exterior powers (Proposition 3.6: `prop_k_eq_l`).
- **`Papers.arxiv-2306.16946.GraphMove`** (Section 4): single-edge vertex moves (`IsGraphMove`), connectedness of equal-cardinality vertex subsets under moves (`lem_move`), and existence of non-separating vertices in induced subgraphs (`lem_graph_delete`, `exists_connected_induce_compl_singleton`).
- **`Papers.arxiv-2306.16946.ReflectionGraph`** (Section 5, Part 1): the reflection graph $G = (S, E)$ (`reflectionGraph`) and Claims 5.1–5.3 (`reflectionGraph_connected`, `span_range_reflectionVector_eq_top`, `finrank_le_of_reflectionGenerators`, `exists_connected_basis_subset`).
- **`Papers.arxiv-2306.16946.ExteriorEndomorphism`** (Section 5, Part 2): Claims 5.4–5.5 (`claim_4`, `claim_5`) and scalar endomorphism rigidity on exterior powers (`exists_smul_eq_of_intertwiningMap_exteriorPower`, `finrank_intertwiningMap_exteriorPower_eq_one`, `isIrreducible_exteriorPower_of_isSemisimple`).
- **`Papers.arxiv-2306.16946.Main`** (Sections 1, 3, and 5): Chevalley's lemma (`lem_chevalley`), Corollary 3.8 (`cor_semisimple`), Theorem 1.2 (`thm_main`), Steinberg's theorem over real or complex inner product spaces (`thm_steinberg`), and non-degenerate intended-domain witnesses (`exists_intendedDomain_witness_thm_main`, `exists_intendedDomain_witness_thm_steinberg`).
- **`Papers.arxiv-2306.16946.Applications`** (Section 6): commutation of exterior powers with finite subspace intersections (`lem_cap_wedge`), fixed subspaces of reflections (Proposition 6.2: `fixedSubspace_exteriorPower_eq`), and Poincaré-like duality (Proposition 6.3: `exteriorPowerPoincareDualEquiv`).

## Reusable Library Additions

- **`PaperLib.RepresentationTheory.Tensor.AlgebraicEnvelope`**: Zariski closure (algebraic envelope) of a linear representation inside $\mathrm{GL}_N$, subcomodule–subrepresentation lattice isomorphism, Clifford's theorem on the identity component, and linear reductivity in characteristic zero under standard Lean axioms.
- **`PaperLib.RepresentationTheory.Tensor.CharZeroSemisimple`**: image-algebra semisimplicity criterion, base-change ascent over perfect fields and descent in arbitrary characteristic, Chevalley's theorem on tensor products of semisimple representations in characteristic zero, finite indexed tensor-product, tensor-power, and exterior-power corollaries, and a $\mathrm{GL}_2(\mathbb{F}_2)$ characteristic-two sharpness counterexample.
