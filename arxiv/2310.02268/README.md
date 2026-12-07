# Dual Dictionaries in Linear Programming (`arXiv:2310.02268v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick T. Perkins and Xiang Gao, *Dual Dictionaries in Linear Programming* (`arXiv:2310.02268v1`, math.OC, 2023).

## Source & Attribution

- **Title**: *Dual Dictionaries in Linear Programming*
- **Author(s)**: Patrick T. Perkins, Xiang Gao
- **Copyright**: Copyright © 2023 Patrick T. Perkins, Xiang Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.02268v1 (`arXiv:2310.02268v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, reformulation, and theorem in `arXiv:2310.02268v1` is formalized in namespace `Papers.arxiv_2310_02268` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), working over arbitrary finite index sets `m`, `n`, `N` and commutative rings `R` (specializing to `ℚ` for the worked pivot example in Section 1).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2310_02268/Defs.lean` | Maximization inequality-form LP (Equations (1.1)–(1.2)), slack augmentation `A = [A₀  I]`, `BasisPartition`, `PrimalDictionary`, `DualDictionary`, negative-transpose duality `PrimalDictionary.dual`, and explicit dictionary formulas `primalDictOfPartition` (Equations (1.3)–(1.4), (3.2)). |
| `Papers/arxiv_2310_02268/OrthogonalSubspaces.lean` | Matrix `rowSpace`, homogeneous constraint matrix `R` (`homogMatrix`), characterization of primal solutions in `ker(R)` (Equation (2.1)), characterization of dual solutions in `rowSpace(R)` (Equations (2.2)–(2.4)), and weak duality via orthogonality. |
| `Papers/arxiv_2310_02268/DualDictionaries.lean` | Homogeneous dictionary matrix `dictHomogMatrix`, invertible lower-triangular row-operation factorization, column permutation equivalence, main primal–dual dictionary bijection (`isFullDualDictSol_dual_iff_mem_rowSpace`, `isFullDualDictSol_dual_iff_initial`), and verification of Section 1 Example 1. |

## Paper-to-Lean Correspondence

| Paper Reference | Main Lean Declaration(s) |
|:--- |:--- |
| Section 1, Equations (1.1)–(1.2) | `IsMaxPrimalFeasible`, `IsMaxDualFeasible`, `slackMatrix`, `extCost`, `isMaxPrimalFeasible_iff_isPrimalFeasible_slackMatrix` |
| Section 1, Example 1 | `example1A₀`, `example1b`, `example1c`, `example1PivotPartition`, `example1_initial_primalDict`, `example1_initial_dualDict`, `example1_pivot_primalDict`, `example1_pivot_dualDict` |
| Section 1, Equations (1.3)–(1.4) | `BasisPartition`, `PrimalDictionary`, `DualDictionary`, `PrimalDictionary.dual`, `IsPrimalDictSol`, `IsFullPrimalDictSol`, `IsDualDictSol`, `IsFullDualDictSol` |
| Section 2, Equation (2.1) | `homogVec`, `homogMatrix`, `homogMatrix_mulVec_eq_zero_iff`, `homogPrimalFeasible_iff_isMaxPrimalFeasible` |
| Section 2, Equations (2.2)–(2.4) | `rowSpace`, `homogMatrix_transpose_mulVec`, `mem_rowSpace_homogMatrix_iff`, `homogDualFeasible_iff_isMaxDualFeasible`, `homog_weak_duality` |
| Section 3, Equations (3.1)–(3.3) & Main Bijection | `dictHomogMatrix`, `isDualDictSol_dual_iff_mem_rowSpace_dictHomogMatrix`, `basisRowOpMatrix`, `permutedHomogMatrix`, `basisRowOpMatrix_mul_permutedHomogMatrix`, `rowSpace_dictHomogMatrix_eq_permuted`, `isFullDualDictSol_dual_iff_mem_rowSpace`, `isFullDualDictSol_dual_iff_initial`, `isFullDualDictSol_dual_and_nonneg_iff_isMaxDualFeasible` |
