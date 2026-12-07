# Global Positioning: the Uniqueness Question and a New Solution Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mireille Boutin and Gregor Kemper, *Global Positioning: the Uniqueness Question and a New Solution Method* (`arXiv:2310.09261v1`), using `Mathlib`, `TauCeti`, and `PaperLib` carriers entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Mireille Boutin and Gregor Kemper, *Global Positioning: the Uniqueness Question and a New Solution Method* (`arXiv:2310.09261v1`, `unknown_emission.tex`).

### 1. Remark 1.6 (, bullet 2; Eq `(1.21)` )

- **Source location**: `unknown_emission.tex`, Section 1, lines 800–815 (, second bullet, referring to  under standing `Setup 1.2` , lines 426–455, where $m \ge n + 1$).
- **Note**: Remark 1.6 forms the $m \times (n + 1)$ matrix `(1.21)` with rows $(\mathbf{a}_i^T, t_i)$ in $\mathbb{R}^{m \times (n+1)}$ (immediately following the first bullet's consideration of $m > n + 1$ sensors) and states, citing Chaffee and Abel (*On the Exact Solutions of Pseudorange Equations*, IEEE Trans. Aerosp. Electron. Syst. **30** (1994), 1021–1030, on Bancroft, *An algebraic solution of the GPS equations*, IEEE Trans. Aerosp. Electron. Syst. **7** (1985), 56–59), that a coordinate change making $\mathbf{a}_1 = \mathbf{0}$ and $t_1 = 0$ results in `(1.21)` failing to have full rank $n + 1$. When $m \ge n + 2$, however, zeroing a single row leaves $m - 1 \ge n + 1$ remaining rows, so the matrix can still have full column rank $n + 1$; the rank drop holds in general only under the additional condition $m \le n + 1$ (i.e. $m = n + 1$ under `Setup 1.2`, as in the four-satellite 3D setting of Bancroft and ).
- **Counterexample & Lean formalization**:
  - **Formalization**: [`remark_rBancroft_origin_rank_drop`](Papers/arxiv_2310_09261/SolutionMethod.lean) adds the sharp hypothesis `(hm : m ≤ n + 1)` and proves `(bancroftMatrix a tObs).rank < n + 1`.
  - **Compiling counterexample**: [`remark_rBancroft_origin_rank_drop_counterexample`](Papers/arxiv_2310_09261/SolutionMethod.lean) establishes for $n = 2$, $m = 4$ (with $\mathbf{a}_0 = (0, 0)$, $\mathbf{a}_1 = (3, 4)$, $\mathbf{a}_2 = (4, 3)$, $\mathbf{a}_3 = (5, 12)$, $\mathbf{x} = (0, 0)$, $t = 0$) all standing assumptions of `Setup 1.2` (`Function.Injective a`, non-coplanarity `¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H`) alongside `a 0 = 0` and `setupTimes a x t 0 = 0`, yet `(bancroftMatrix a (setupTimes a x t)).rank = 3 = n + 1`.

## Source & Attribution

- **Title**: *Global Positioning: the Uniqueness Question and a New Solution Method*
- **Author(s)**: Mireille Boutin, Gregor Kemper
- **Copyright**: Copyright © 2023 Mireille Boutin, Gregor Kemper (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.09261 (`arXiv:2310.09261v1`); arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, proposition, corollary, geometric figure, and numerical/algebraic counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external axiomatized theorems. Even the Chevalley-style fiber-dimension and algebraic elimination arguments in Sections 5 and 6 are formalized directly via transcendence degree and minimal primes.
- **Experimental Sections (Non-Theorem Observations)**: All mathematical statements and figures (, , , ,  via `GPS_Unique1`–`GPS_Unique3`) in `unknown_emission.tex` are formalized. Two empirical computer-experiment observations—the 600-million-trial Monte Carlo uniqueness histograms for `m = n + 1` in  and the Magma Gröbner-basis timings and random configuration sampling statistics in —are computational experiments rather than mathematical theorems and are accordingly not stated as Lean theorems.
- **Statement Discrepancies**: One source statement note (adding the sharp `m ≤ n + 1` bound in `Remark 1.6`, , bullet 2, with a compiling `m = 4, n = 2` counterexample) is documented in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2310_09261/Defs.lean) | Setup, Equations `(1.1)`–`(1.12)`, `pGPS`, Section 2, Sections 5–6 defs | `IsBasicSolution`, `IsAbsoluteSolution`, `matrixA`, `matrixB`, `gpsProcedureOutput`, `FocusQuadric`, `InLinearGeneralPosition`, `signedDistMatrix`, `monomialEvalMatrix` |
| [`SolutionMethod.lean`](Papers/arxiv_2310_09261/SolutionMethod.lean) | Section 1 | `lemma_lSide_vecV_scalarBeta`, `lemma_lSide_rank_lt_iff`, `lemma_lSide_unique`, `theorem_tLateration_partA`, `theorem_tLateration_partB`, `theorem_tLateration_partC`, `theorem_tLateration_procedure`, `remark_rLateration_oneDim_sameSide`, `remark_rLateration_oneDim_between`, `remark_rLateration_hyperplane`, `remark_rBancroft_origin_rank_drop`, `remark_rBancroft_origin_rank_drop_counterexample`, `rank_matrixB_translate` |
| [`FocusQuadrics.lean`](Papers/arxiv_2310_09261/FocusQuadrics.lean) | Section 2 (–, ) & hyperboloid sheet distance | `infDist_directrixHyperplane`, `table_case1_iff`–`table_case4_iff`, `focusQuadric_classification`, `otherFocus`, `setDistance_hyperboloid_sheets`, `dist_add_otherFocus_of_lt_one`, `dist_otherFocus_of_one_lt_posSheet`, `focusQuadric_eq_zero_quadric` |
| [`Elimination.lean`](Papers/arxiv_2310_09261/Elimination.lean) | Algebraic geometry & polynomial density lemmas for Sections 5–6 | `trdeg_adjoin_le_card`, `exists_nonzero_mvPolynomial_vanishing_of_minimalPrimes_trdeg_lt`, `dense_mvPolynomial_eval_ne_zero`, `unitSpherePoly_irreducible`, `not_unitSpherePoly_dvd_quadForm` |
| [`GeometryNonuniqueness.lean`](Papers/arxiv_2310_09261/GeometryNonuniqueness.lean) | Section 3.1 (, Parts (a)–(f)) | `theorem_tUnique_partA`–`theorem_tUnique_partF`, `theorem_tUnique` |
| [`HyperboloidGeneralPosition.lean`](Papers/arxiv_2310_09261/HyperboloidGeneralPosition.lean) | Section 3.2 | `fHyp`, `vanishingIdeal_standardHyperboloid`, `exists_points_on_hyperboloid_sheet_inLinearGeneralPosition`, `corollary_cUnique` |
| [`AlmostAllX.lean`](Papers/arxiv_2310_09261/AlmostAllX.lean) | Section 5 | `posMonomialEvalMatrix_rank_eq`, `monomialEvalMatrix_rank_eq`, `proposition_pM5`, `theorem_tM5`, `tildeF`, `evalPoint_tildeF`, `remark_rM5` |
| [`AllX.lean`](Papers/arxiv_2310_09261/AllX.lean) | Section 6 | `theorem_tM8`, `card_degLeTwoMonomial`, `theorem_tM10`, `sphere_isAlgebraicQuadric`, `sphere_not_isHyperboloidWithFocusSet`, `theorem_tM9`, `theorem_tM9_sphere` |
| [`Examples.lean`](Papers/arxiv_2310_09261/Examples.lean) | Section 2 figures & Section 4 | `figure_fQuadric_hyperbola`, `figure_fQuadric_ellipse`, `example_exSheet_left`, `example_exSheet_schmidt_counterexample`, `example_exSheet_right` |
| [`ExamplesCone.lean`](Papers/arxiv_2310_09261/ExamplesCone.lean) | Section 4 | `example_exCone_2d`, `example_exCone_3d`, `example_exCone_bancroft_rank_drop`, `example_exCone_chaffee_abel_counterexample` |
| [`ExamplesHyperboloid.lean`](Papers/arxiv_2310_09261/ExamplesHyperboloid.lean) | Section 4 | `example_exFive_*`, `example_ex3D_*`, `example_exUnique_rank_and_characterization`, `example_exUnique_exterior_ray_cone_pair`, `example_exUnique_gps1_cone_ray`–`example_exUnique_gps3_cone_ray` |
