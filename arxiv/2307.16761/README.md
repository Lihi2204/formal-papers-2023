# SMT-Solving Induction Proofs of Inequalities (`arXiv:2307.16761`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ali K. Uncu, James H. Davenport, and Matthew England,
*"SMT-Solving Induction Proofs of Inequalities"* (`arXiv:2307.16761`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *SMT-Solving Induction Proofs of Inequalities*
- **Author(s)**: Ali K. Uncu, James H. Davenport, Matthew England
- **Copyright**: Copyright © 2021 Ali K. Uncu, James H. Davenport, Matthew England (*"Copyright for this paper by its authors. Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0)."*)
- **Source**: https://arxiv.org/abs/2307.16761 (`arXiv:2307.16761v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every mathematical claim, inequality, induction scheme, denominator-clearance equivalence, and algebraic-number transformation in `main.tex` (Sections 1–6). Empirical runtime comparisons, solver timeout counts, and survival/scatter plots for external SMT solvers (Z3, Yices, CVC5) and computer algebra systems (Maple, Mathematica) in Sections 4.2, 4.3, 5.1, 5.3, 5.4, and 6 are experimental benchmarking measurements outside the scope of formal proof.

The formalization builds on canonical upstream types and theorems from `Mathlib` (`MvPolynomial`, `Polynomial`, `Real.geom_mean_le_arith_mean_weighted`, `Real.sqrt`), `TauCeti` (`TauCeti.IsSemialgebraic`, `TauCeti.IsCAD`, `TauCeti.isCAD_stackCells_const`, `TauCeti.SignInvariant`), and `CslibFrontier` (`Cslib.Logic.RealArithmetic.Term`, `Cslib.Logic.RealArithmetic.Formula`).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2307_16761.QFNRA` | `QF_NRA` comparison relations, polynomial atoms and conjunctive queries (Equation (1)), faithful translation to `Cslib.Logic.RealArithmetic.Formula`, semialgebraicity, and CAD finite sample-point completeness (`main.tex:108-125`). |
| `Papers.arxiv_2307_16761.Inequality` | Unconditional proofs of Equations (5), (7), (8), and (9), the telescoping sum (`main.tex:235`), the sharper inequality (10), the main inequality (2), equality characterization, and strict sharpness witness. |
| `Papers.arxiv_2307_16761.GerholdKauers` | General `r`-step Gerhold–Kauers induction (Equations (3)–(4)), abstract state-space transfer, window monotonicity with an order-2 recurrence witness, unsatisfiability of the Section 2.2 shift-system formulas (Equation (6) and analogues for (7)–(9)), and formalization-note witnesses. |
| `Papers.arxiv_2307_16761.RationalClearance` | Zero-normalization (Equation (11)), equality/disequality clearance (`main.tex:276`), Basic Denominator Clearance (Equation (12)) with exact degree growth, Disjunctive Denominator Clearance (Equation (13)) with exact `2^n`-branch DNF decomposition, CAD completeness for rational systems, and pole-preservation note. |
| `Papers.arxiv_2307_16761.AlgebraicNumbers` | Algebraic-number encoding `y² = 5 ∧ y > 0 ↔ y = √5` (`main.tex:304, 390`) and multivariate linear-degree reduction modulo `y² - a` (`main.tex:350`) with equisatisfiability of `QF_NRA` systems. |
| `Papers.arxiv_2307_16761` | Top-level re-export umbrella for all five modules. |

## Result Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2307_16761.*`) |
| :--- | :--- |
| Equation (1) (`main.tex:113-120`) | `PolySystem.solutionSet`, `PolySystem.SatisfiableRat`, `PolySystem.isSemialgebraic_solutionSet`, `PolySystem.cad_cell_subset_or_disjoint_polySystem`, `PolySystem.exists_finite_cad_sample_satisfiableRat_iff`, `PolySystem.witness_nonlinear_qfnra_satisfiable`, `PolySystem.witness_quadratic_cad_signInvariant` |
| Equation (2) (`main.tex:132-136, 241`) | `main_inequality`, `witness_strict_sharpness_main_inequality` |
| Equations (3)–(4) (`main.tex:160-171`) | `gerholdKauers_induction`, `gerholdKauers_step_iff_unsat`, `gerholdKauers_induction_of_unsat`, `gerholdKauers_induction_of_state_unsat`, `gerholdKauers_window_mono`, `witness_window_two_succeeds_where_one_fails` |
| Equation (5) (`main.tex:176-179`) | `prod_le_one_of_sum_eq_card` |
| Equation (6) (`main.tex:181-184`) | `eq1_refutation_unsat`, `eq1RefutationFormula`, `eq1RefutationFormula_solutionSet_empty` |
| Equation (7) (`main.tex:188-193`) | `sum_rat_kernel_ge_card`, `eq2_refutation_unsat` |
| Equation (8) (`main.tex:204-206`) | `sum_sub_one_mul_rat_kernel_nonneg`, `eq3_refutation_unsat` |
| Equation (9) (`main.tex:215-232`) | `sum_pow_mul_sub_one_mul_rat_kernel_nonneg`, `sum_pow_pred_mul_sub_one_mul_rat_kernel_nonneg`, `eq4_refutation_unsat` |
| Telescoping sum (`main.tex:233-236`) | `sum_pow_sub_one_mul_rat_kernel_nonneg` |
| Equation (10) (`main.tex:237-241`) | `sum_pow_mul_rat_kernel_ge_card`, `sum_pow_mul_rat_kernel_eq_card_iff` |
| Equation (11) (`main.tex:267-272`) | `div_pair_comparison_iff_sub_div`, `RationalPairAtom.holds_iff_toZeroForm` |
| `=` / `≠` clearance (`main.tex:274-277`) | `div_zero_eq_ne_iff` |
| Equation (12) (BDC, `main.tex:278-283`) | `div_zero_iff_bdc`, `RationalAtom.holds_iff_holdsBDC`, `RationalAtom.bdc_totalDegree_eq`, `RationalAtom.bdc_totalDegree_gt_max`, `RationalSystem.solutionSet_eq_bdcSolutionSet` |
| Equation (13) (DDC, `main.tex:285-290`) | `div_zero_iff_ddc`, `bdc_iff_ddc`, `RationalAtom.holds_iff_holdsDDC`, `RationalSystem.solutionSet_eq_ddcSolutionSet`, `RationalSystem.solutionSet_eq_ddcDNF`, `RationalSystem.ddcDNF_branch_count` |
| Algebraic number `√5` encoding & reduction (`main.tex:304, 350, 390`) | `sq_eq_and_pos_iff_eq_sqrt`, `sqrt_five_iff`, `exists_with_sqrt_iff_exists_poly`, `mvLinearizeVar_degreeOf_le_one`, `eval₂_mvLinearizeVar`, `qfnra_sqrt_linearization_equisatisfiable`, `witness_sqrt_five_degree_five_linearization` |

## Formalization Notes

1. **Displayed shift formula for Equation (9) (`main.tex:221`, `arXiv:2307.16761`).** The displayed formula at `main.tex:221` writes `Zbar ≥ 0 ∧ Zbar > s(x)^j (s(x)^3 - 2 s(x)^2 + 2 s(x) + 1)`, which is satisfiable for every `j : ℕ` (e.g. `x = s(x) = X = Y = 1, Zbar = 3`, formalized in `Papers.arxiv_2307_16761.literal_eq4_formula_satisfiable`) due to three typographical slips relative to `¬(s(Zbar) ≥ 0)` with `s(Zbar) = Zbar + s(x)^(j-1) (s(x) - 1)(s(x)^2 - s(x) + 1) = Zbar + s(x)^(j-1) (s(x)^3 - 2 s(x)^2 + 2 s(x) - 1)`. Using the intended negated shift matching the prose immediately following at `main.tex:224`, `Papers.arxiv_2307_16761.eq4_refutation_unsat` proves unsatisfiability for all `m = j - 1 : ℕ`.
2. **Edge case `j = 1` in the prose proof of Equation (9) (`main.tex:231`, `arXiv:2307.16761`).** The prose at `main.tex:231` states `xₐ^(j-1) ≥ xₐ > 1` and `0 < x_b^(j-1) ≤ x_b` for `j ≥ 1`, whereas at `j = 1` one has `xₐ^0 = 1 < xₐ` (formalized in `Papers.arxiv_2307_16761.pow_pred_lt_self_at_one`). The sharp bounds `xₐ^(j-1) ≥ 1` and `0 ≤ x_b^(j-1) ≤ 1` hold for all `j ≥ 1` (and `xₐ^(j-1) ≥ xₐ`, `x_b^(j-1) ≤ x_b` hold for all `j ≥ 2`, proved in `Papers.arxiv_2307_16761.pow_pred_bounds_of_two_le`), making the paper's index-partition argument valid in full (`Papers.arxiv_2307_16761.sum_pow_mul_sub_one_mul_rat_kernel_nonneg`).
3. **Prefix-sum scope of the Section 2.2 shift systems (`main.tex:180-224`, `arXiv:2307.16761`).** In the difference-ring encodings Equation (6) and its analogues (`main.tex:180-224`), imposing both `X = Y` (`∑_{i=1}^n x_i = n`) and `s(X) = s(Y)` (`∑_{i=1}^{n+1} x_i = n + 1`) simultaneously forces `s(x) = 1`, which strictly covers infinite sequences whose every prefix sum equals its length—uniquely the constant sequence `x_i = 1` (`Papers.arxiv_2307_16761.prefix_sum_eq_index_iff_const_one`, `Papers.arxiv_2307_16761.witness_prefix_invariant_gap`). Accordingly, we formalize both the unsatisfiability of the authors' shift formulas (`GerholdKauers.lean`) and full unconditional proofs of Equations (5), (7), (8), (9), (10), and (2) for arbitrary tuples `x : Fin n → ℝ` with `x_i ≥ 0` and `∑ x_i = n` (`Inequality.lean`, generalizing `x_i > 0` and `k, n ≥ 1`).
4. **Pole preservation during rational normalization (`main.tex:270-272, 278`, `arXiv:2307.16761`).** Reducing `P/Q σ F/G` to `(PG - FQ)/(QG) σ 0` preserves exact pole semantics (`Q(x) ≠ 0 ∧ G(x) ≠ 0 ↔ (QG)(x) ≠ 0`, proved in `Papers.arxiv_2307_16761.div_pair_comparison_iff_sub_div` and `RationalPairAtom.holds_iff_toZeroForm`), whereas cancelling common polynomial factors of `PG - FQ` and `QG` to enforce `gcd(f, g) = 1` (`main.tex:272`) can erase poles of `Q` or `G`, as witnessed by `Papers.arxiv_2307_16761.gcd_cancellation_drops_pole` (`P = 1, Q = X₀, F = 1 - X₀, G = X₀` at `x₀ = 0`).
