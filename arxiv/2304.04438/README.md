# Formalization of `arXiv:2304.04438`: *Nielsen numbers of affine n-valued maps on nilmanifolds*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Nielsen numbers of affine n-valued maps on nilmanifolds*
- **Author(s)**: Charlotte Deconinck, Karel Dekimpe
- **Copyright**: Copyright © 2023 Charlotte Deconinck, Karel Dekimpe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.04438 (`arXiv:2304.04438`); arXiv math.AT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the full mathematical content of Charlotte Deconinck and Karel Dekimpe,
*"Nielsen numbers of affine $n$-valued maps on nilmanifolds"* (`arXiv:2304.04438v1`, `math.AT`),
generalizing Anosov's classical Reidemeister and Nielsen formulas for single-valued maps on
nilmanifolds to affine $n$-valued maps $f : N \backslash G \to D_n(N \backslash G)$.

## Module Map & Source Correspondence

| Module (`Papers/arxiv_2304_04438/`) | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `FixedPointClasses.lean` | §2 & §6.0 | Xicoténcatl covering (`xicotencatl_covering`), Theorem 2.1 (`thm_liftFactor_fixedPointClasses`), Eqs. (1)–(2) (`liftFactor_comp_deck`, `reidemeisterNumber_eq_sum_sigmaClasses`), Staecker decomposition & Prop. 6.1 (`nielsenNumber_eq_sum_irreducible`, `irreducibleDecomposition`) |
| `NilmanifoldMalcev.lean` | §3 | Lower central series $\gamma_i(N)$, Mal'cev completions (`nilmanifold_completion_existence`, `malcevCompletion_unique`), nilmanifolds $N \backslash G$, isolators $N_i$, adapted Mal'cev bases, Theorem 3.1 (`thm_adaptedMalcevBasis_poly`), polynomial Lie group `CoordLieGroup` |
| `NilmanifoldFiltration.lean` | §3 | Lie-algebra filtration $\gamma_i(\mathfrak{g})$, induced block matrices $M_i$, inner-automorphism triviality (`inducedBlockMatrix_conj_eq_one`), Theorem 3.2 (`thm_lieAlgebra_malcev_poly`) |
| `NilpotentIsolators.lean` | §3 | Discrete group-theoretic isolator lower central series $N_i = \sqrt[N]{\gamma_i(N)}$ (`lcsIsolator`), isolator-compatible Mal'cev bases (`IsIsolatorCompatibleBasis`), and Theorem 3.1 (`IsIsolatorCompatibleBasis.lcsIsolator_eq_malcevSubgroup`, `IsIsolatorCompatibleBasis.exists_mvPolynomial_blockMul`, `IsIsolatorCompatibleBasis.exists_mvPolynomial_blockZPow`) |
| `NilpotentSubfactors.lean` | §4 | Example 4.1 (`example_int_zmultiples_div`), Lemmas 4.2–4.3 (`lcsIsolator_subgroup_eq_subgroupOf`, `lcsInducedHom`), Prop. 4.4 (`reidemeisterNumber_matrix_range_eq`), Remarks 4.5–4.6 (`ratMatrix_mul_intMatrix_integral`, `existsUnique_lcsMatrix_and_reidemeisterNumber`), Lemma 4.7 (`reidemeisterNumber_diagram_*`), Lemmas 4.9–4.11 (`hasEigenvalueOne_lcsInducedHom_iff_reidemeisterNumber_eq_top`, `map_lcsIsolator_lcsTopQuotient`, `reidemeisterNumber_lcsInducedHom_lcsQuotientHom`) |
| `NilpotentReidemeister.lean` | §4 | Prop. 4.12 (`reidemeisterNumber_eq_top_iff_exists_hasEigenvalueOne`), Theorem 4.13 (`reidemeisterNumber_eq_prod_lcsInducedHom`), subgroup index tower formula, Theorem 4.14 (`reidemeisterNumber_eq_index_mul_ennrealAbsInf_det`, `reidemeisterNumber_eq_index_mul_ennrealAbsInf_det_blockDiagonal`), Heisenberg witness |
| `AffineReidemeister.lean` | §5 | Affine $n$-valued map definition (`IsAffineNValuedMap`, unnumbered), Remark 5.1 (`isAffineBasicLifting_of_isAffineNValuedMap`), Lemma 5.3 (`deckFactorHom_eq_conj_affine`), Theorem 5.4 (`thm_differential_deckExtend_blockTriangular`), Theorem 5.5 (`thm_affine_reidemeisterNumber`) |
| `AffineNielsen.lean` | §6.1–6.3 | Lemma 6.2 & Remark 6.3 (`irreducible_affine_common_endomorphism`), Lemma 6.4 (`bijective_mul_inv_of_det_one_sub_ne_zero`), Lemmas 6.5–6.6, Theorem 6.7 & Remark 6.8 (`thm_nielsenNumber_eq_zero_of_det_eq_zero`), Lemmas 6.9–6.10 & Remark 6.11 (`fixedPointClass_index_eq_sign_det_of_det_ne_zero`), Theorem 6.12 (`thm_nielsenNumber_irreducible_of_det_ne_zero`), **Theorem 6.13** (`thm_main_affine_reidemeister_and_nielsen`) |
| `Examples.lean` | §6.3 | Torus Example 1 (`thm_example1_torus`, $R(f) = N(f) = 6$), Torus Example 2 (`thm_example2_torus`, $R(g) = \infty$, $N(g) = 2$), non-abelian Heisenberg $2$-valued witness (`thm_heisenberg_nonabelian_witness`, $R(h) = N(h) = 12$) |
