# Adaptive Thiele Interpolation (`arXiv:2303.10957v1`)

Lean 4 formalization of Oliver Salazar Celis, *Adaptive Thiele interpolation* (`arXiv:2303.10957v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Adaptive Thiele interpolation*
- **Author(s)**: Oliver Salazar Celis
- **Copyright**: Copyright © 2023 Oliver Salazar Celis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10957 (`arXiv:2303.10957v1`); DOI: https://doi.org/10.1145/3594252.3594254; arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, remarks, numerical-example propositions, and algorithms in `arXiv:2303.10957v1` are formalized over an arbitrary field `K` (and over `ℝ` or an arbitrary `NormedField K` where norms are required) under standard Lean axioms:

- **Section 1 (Thiele continued fractions and inverse differences)**: Projective Thiele inverse differences $\varphi_i[x_0, \dots, x_{i-1}, x_k] \in K \cup \{\infty\}$, Wallis three-term recurrence polynomials $A_m(X), B_m(X) \in K[X]$, Euler–Wallis determinant identity, $2 \times 2$ transfer matrix product and inverse, linearized residual formula, and exact interpolation property (reusable theory in `PaperLib.NumericalAnalysis.Approximation.ThieleContinuedFraction`).
- **Section 2 (Adaptive selection)**:
  - Documentation breakdown cases (line 138): `thieleInvDiff_one_none_of_eq_val` (two successive equal values) and `thieleInvDiff_collinear_breakdown` (three successive collinear points).
  - Theorem 1: `thiele_exist_of_consecutive_convergents_ne` (consecutive distinct homogeneous convergents imply finite diagonal inverse differences $\varphi_i[x_0, \dots, x_i] \neq \infty$).
  - Theorem 2: `adaptive_step_properties` and `thiele_adaptive_different_and_exist` (adaptive step condition $C_j(x_{j+1}) \neq f(x_{j+1})$ implies finite diagonal inverse differences, non-vanishing denominators $B_i(x_i) \neq 0$, distinct consecutive convergents, and exact interpolation).
  - Existence and Remark 1: `exists_adaptive_ordering`, `exists_min_norm_initial_node`, `min_norm_initial_node_eq_zero_of_exists_zero`, `exists_greedy_next_node`, and `exists_greedy_adaptive_ordering`.
  - Remark 2: `thieleInvDiff_succ_succ_eq_some_zero_of_none`, `thieleInvDiff_succ_eq_some_zero_iff` (necessity and sufficiency of intermediate $\infty$ for a zero inverse difference), `thieleRatFunc_eq_pred_pred_of_zero` (convergent collapse $C_{m+2} = C_m$ when $\varphi_{m+2} = 0$), `thiele_stopping_criterion_iff`, and `thiele_stopping_criterion_bound`.
- **Section 3 (Numerical example)**: `newmanEta`, `newmanNode`, `newmanVal`, `newmanNode_strictMono`, `newmanNode_injective`, `newmanNode_mem_Icc`, `newman_first_two_invDiff`, `newman_first_convergent_eq_neg`, `newman_left_to_right_div_zero` (left-to-right division-by-zero breakdown on Newman nodes for $f(x) = |x|$ for every $n \ge 1$), `newman_adaptive_exists`, and `newman_greedy_adaptive_exists`. Floating-point rounding experiments (`Digits := 16`) and empirical error plots (Figures 1a–1b) are numerical illustrations rather than formal statements.
- **Appendix A (Maple evaluation and adaptive interpolation algorithms)**: `cfracEval`, `cfracEvalValid`, `cfracEvalLoop`, `cfracEvalLoop_eq_cfracEval`, `cfracEval_eq_thieleConvergentEval`, `cfracEvalLoop_eq_thieleConvergentEval`, and `exists_greedy_adaptive_ordering`.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 prerequisites | `PaperLib.NumericalAnalysis.Approximation.ThieleContinuedFraction` | `thieleInvDiff`, `thieleDiagInvDiff`, `thieleNumPoly`, `thieleDenPoly`, `thieleHomRatFunc`, `thieleNumPoly_mul_denPoly_sub`, `thieleMatrixProd_mul_vec`, `thieleInvDiff_succ_eq_residual_ratio`, `thieleConvergent_interpolates` |
| Section 2 (`\label{thm:exist}`, Remark 2) | `Papers.arxiv_2303_10957.AdaptiveSelection` | `thiele_exist_of_consecutive_convergents_ne`, `adaptive_step_properties`, `thiele_adaptive_different_and_exist`, `thieleInvDiff_succ_eq_some_zero_iff`, `thieleRatFunc_eq_pred_pred_of_zero`, `thiele_stopping_criterion_bound`, `thiele_adaptive_and_exist_nonvacuous_witness` |
| Section 2 (`\label{greedy}`, Remark 1) & Appendix A | `Papers.arxiv_2303_10957.GreedyAlgorithm` | `thieleInvDiff_one_none_of_eq_val`, `thieleInvDiff_collinear_breakdown`, `exists_adaptive_ordering`, `exists_min_norm_initial_node`, `min_norm_initial_node_eq_zero_of_exists_zero`, `exists_greedy_next_node`, `exists_greedy_adaptive_ordering`, `cfracEval`, `cfracEvalLoop`, `cfracEval_eq_thieleConvergentEval` |
| Section 3 | `Papers.arxiv_2303_10957.NewmanExample` | `newmanNode`, `newmanNode_strictMono`, `newman_first_convergent_eq_neg`, `newman_left_to_right_div_zero`, `newman_adaptive_exists`, `newman_greedy_adaptive_exists` |
| Umbrella export | `Papers.arxiv_2303_10957` | Re-exports `AdaptiveSelection`, `GreedyAlgorithm`, and `NewmanExample` |
