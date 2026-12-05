# Data Augmentation for Mathematical Objects (`arXiv:2307.06984`)

## Source & Attribution

- **Title**: *Data Augmentation for Mathematical Objects*
- **Author(s)**: Tereso del Río, Matthew England
- **Copyright**: Copyright © 2023 for this paper by its authors. Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.06984v1 (`arXiv:2307.06984v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes in Lean 4 (`v4.36.0`) the mathematical foundations, symmetry theorems, polynomial-set feature properties, equivariant data balancing and full-orbit augmentation guarantees, classifier accuracy baselines, and concrete worked examples from *Data Augmentation for Mathematical Objects* (`arXiv:2307.06984v1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2307_06984` and build directly on canonical upstream libraries:
- `TauCeti.Geometry.RealAlgebraic.CAD.{Basic,Existence}` (`TauCeti.IsCAD`, `TauCeti.SignInvariant`, `TauCeti.IsSemialgebraicStack`, `TauCeti.exists_isCAD_signInvariant`) for genuine real cylindrical algebraic decompositions;
- `Mathlib.Algebra.MvPolynomial` for multivariate real polynomials and variable-renaming algebra equivalences;
- `Cslib.Probability.PMF` and `CslibFrontier.Probability.PMF.Uniform` (`Cslib.Probability.PMF.uniformOfFintype`) for uniform random relabelling and random classification baselines.

Sections 4 and 5 of the paper also report empirical machine-learning experiments trained with Python `sklearn` (KNN, DT, SVC, RF, MLP) on SMT-LIB `QF_NRA` datasets whose CSV tables are external to the arXiv LaTeX source. Those empirical benchmark accuracy numbers are outside the scope of deductive formalization; this formalization proves the underlying mathematical properties (CAD symmetry, feature equivariance, exact balancing and augmentation counts, constant-classifier collapse, equivariant accuracy invariance, and the `1 / 6` uniform random baseline).

## Module Map

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2307_06984.CADSymmetry` | §§1.1–1.2, 2.3, 3, 5.3 (`main.tex:111-126, 177-193, 352`) | `VariableOrdering`, `IsCADForOrdering`, `IsAdaptedCAD`, `isAdaptedCAD_rename_iff`, `exists_isAdaptedCAD`, `isCAD_negateCAD`, `isAdaptedCAD_negate_iff`, `minCADCells`, `minCADCells_rename`, `minCADCells_negate`, `isOptimalOrdering_rename_iff`, `isOptimalOrdering_negate_iff`, `satisfiable_rename_iff`, `exists_forall_block_perm_iff`, `heterogeneous_quantifier_swap_not_equiv`, `orderingOfFin6`, `orderingOfFin6_table` |
| `Papers.arxiv_2307_06984.Features` | §§2.2, 3, 5.3 (`main.tex:161-165, 352`) | `MonomialMetric`, `AggOp`, `FeatureSpec`, `card_featureSpec_three` (`= 384`), `polyFeature`, `evalFeature`, `evalFeature_renamePolySet`, `evalFeature_negatePolySet`, `containsVarSpec`, `evalFeature_containsVarSpec`, `evalFeature_signBase_sv_eq_deg`, `evalFeature_signInner_eq` |
| `Papers.arxiv_2307_06984.DataAugmentation` | §§1.2, 3.1–3.2, 4, 5.3 (`main.tex:123-124, 205-217, 241-251, 354`) | `classCount`, `IsPerfectlyBalanced`, `IsBalancedWithinOne`, `IsSimplyTransitive`, `augmentDataset`, `card_augmentDataset`, `classCount_augmentDataset`, `isPerfectlyBalanced_augmentDataset`, `valid_augmentDataset`, `uniformRandomRelabel_label_dist`, `exists_balanced_relabel`, `datasetAccuracy_const_augmentDataset`, `datasetAccuracy_equivariant_augmentDataset`, `uniformRandom_hit_prob_three`, `augmentCADDataset`, `isOptimalOrdering_minCADCells_augmentCADDataset`, `SymExpr.CommEquiv.toMvPolynomial_eq` |
| `Papers.arxiv_2307_06984.Examples` | §§1.2, 2.2, 3, 5.3 (`main.tex:123-126, 161-163, 199-201, 352-354`) | `arrowDataset_counts`, `arrowDataset_balanced`, `arrowDataset_augmented`, `renamePolySet_example1`, `isOptimalOrdering_example1_swap`, `negatePolySet_example1_nontrivial`, `evalFeature_example2_avg_x1`, `evalFeature_example2_contains_x2_and_slip`, `monomialSV_examples`, `smtlib_dataset_counts_and_split_slip`, `exprExample_commEquiv_and_denotation`, `nonvacuity_cad_augmentation` |

## Formalization Notes

1. **Section 2.2 variable-name slip (`main.tex:163`, `arXiv:2307.06984v1`)**: In illustrating the feature *"sum across the polynomials of the sign of the sum of the degree of $x_2$ across the monomials"* on $\{x_2^2 - x_2 x_1, x_3^3 x_1 - x_1^2 + 1\}$, the explanation writes *"because the sum of the degree of $x_1$ is $3$ in the first polynomial and $0$ in the second"*. The sums `3` and `0` (and resulting feature value `1`) are those of $x_2$; for $x_1$, the degree sums are `1` and `3`, yielding feature value `2`. Both computations are formally verified in `Papers.arxiv_2307_06984.evalFeature_example2_contains_x2_and_slip`.
2. **Section 3 dataset-split wording (`main.tex:201`, `arXiv:2307.06984v1`)**: For the `1019`-instance dataset (`406 + 93 + 135 + 51 + 202 + 132 = 1019`), the text describes *"an original testing dataset containing 20% of the instances (815) and an original training dataset containing the rest"*, swapping the training/testing parenthetical count since `815 / 1019 ≈ 80%` (while `204 / 1019 ≈ 20%`). Verified in `Papers.arxiv_2307_06984.smtlib_dataset_counts_and_split_slip`.
3. **Section 5.3 sign-negation invariance of degree-only features (`main.tex:352`, `arXiv:2307.06984v1`)**: Substituting variables with their negatives preserves adapted CADs and optimal variable orderings (`isAdaptedCAD_negate_iff`, `minCADCells_negate`) while producing distinct polynomial sets (`negatePolySet_example1_nontrivial`). At the same time, every Florescu–England degree-only feature is strictly invariant under coordinate negation (`evalFeature_negatePolySet`), so exploiting variable negation for ML augmentation requires coefficient-sensitive features.
