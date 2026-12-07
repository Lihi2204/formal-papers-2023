# Integer Linear Programming Modeling of Addition Sequences (`arXiv:2306.15002`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Integer Linear Programming Modeling of Addition Sequences With Additional Constraints for Evaluation of Power Terms*
- **Author(s)**: Muhammad Abbas, Oscar Gustafsson
- **Copyright**: Copyright © 2023 Muhammad Abbas, Oscar Gustafsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.15002 (`arXiv:2306.15002v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the addition-chain, addition-sequence, and integer linear programming (ILP)
models of Muhammad Abbas and Oscar Gustafsson (`arXiv:2306.15002`, `main.tex`) in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2306_15002`.

The formalization establishes:

1. **Power-term evaluation and Section II bounds**: exact monoid exponentiation via addition DAGs,
   elementary lower bound $\lceil \log_2 n \rceil \le l(n)$, refutation and sharp repair of the
   Section II binary upper bound, Brauer's $2^k$-ary window upper bound, and Yao's addition-sequence
   upper bound.
2. **Section III.A Basic ILP model, valid cuts, and LP relaxation tightening**: refutation of
   literal Eq. (3) at $k = 1$ and the literal cut at $k = 1$, exact soundness and completeness of
   the repaired Basic ILP model (`minBasicILPObj_eq_minSeqLength`), objective equivalence
   $\sum_{(i,j)\in P} y_{i,j} + 1 = \sum_{k \in K} x_k$, validity of the repaired cut for all
   $2 \le k \le n_r$, and strict tightening of the continuous LP relaxation to an exact integer
   optimum on $T = \{5\}$.
3. **Section III.B weighted multiplier/squarer cost**: partition identity $N_m + N_s = \sum_P y_{i,j}$,
   diagonal sum identity for $N_s$, equivalence with weighted addition-DAG optimization, and exact
   lexicographic weight selection $(C_m, C_s) = (n_r + 1, n_r)$ minimizing total length first and
   maximizing squarers second.
4. **Section III.C depth-constrained ILP**: big-$M$ precedence decoding, unused-variable zeroing,
   exact equivalence with depth-bounded addition DAGs, exponential growth $k \le 2^{d_k}$, exact
   minimum feasible depth characterization $d_{\min} = \lceil \log_2 n_r \rceil$, validity of the
   repaired per-term lower bound $x_k \lceil \log_2 k \rceil \le d_k$, refutations of the literal
   global-constant lower bound $x_k d_{\min} \le d_k$, and depth-operator trade-off antitonicity.
5. **Section I, II, and IV concrete verifications**: $x^4$ via 2 squarers, $(1, 2, 3, 4, 7, 9, 11)$
   for $\{3, 7, 11\}$, Table I Rows 1–5 weighted-cost solutions, all four columns of Table III for
   Case (a) at depths $6, 7, 8, 9$ (operator counts $17, 15, 14, 13$), a proved strict
   depth-versus-operator trade-off on $T = \{15\}$, and an unconditional joint non-vacuity witness
   on the 8-element target set `tableIIISetA`.

## Modules and Main Results

| Module | Source section (`main.tex`) | Key declarations (`Papers.arxiv_2306_15002.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §II (`46–79`), §III (`85–163`) | `AdditionChain`, `AdditionDAG`, `minChainLength`, `minSeqLength`, `binaryOnes`, `indexSetK`, `pairSetP`, `IsLiteralBasicILPFeasible`, `IsBasicILPFeasible`, `SatisfiesLiteralCut`, `SatisfiesCut`, `IsBasicLPFeasible`, `SatisfiesLPCut`, `IsDepthILPFeasible`, `SatisfiesLiteralDepthLowerBound`, `SatisfiesDepthLowerBound` |
| `Bounds.lean` | §I (`26, 33–39`), §II (`55–78`) | `AdditionDAG.evalMonoid_eq_pow`, `clog_le_minChainLength`, `minChainLength_le_binary`, `not_literal_section2_upper_bound`, `minChainLength_le_brauer_window`, `minChainLength_le_brauer_explicit`, `minSeqLength_le_yao_window`, `minSeqLength_le_yao_explicit` |
| `BasicILP.lean` | §III.A (`85–123`) | `IsLiteralBasicILPFeasible.x_eq_zero`, `not_isLiteralBasicILPFeasible`, `IsBasicILPFeasible.ilpObjY_add_one_eq_ilpObjX`, `AdditionDAG.toBasicILP_feasible`, `IsBasicILPFeasible.toAdditionDAG`, `AdditionDAG.toBasicILP_toAdditionDAG`, `minBasicILPObj_eq_minSeqLength`, `not_satisfiesLiteralCut`, `IsBasicILPFeasible.satisfiesCut`, `minBasicILPWithCutObj_eq_minSeqLength`, `lp_relaxation_chain`, `lp_cut_strictly_tightens_to_integer_optimum` |
| `WeightedAndDepth.lean` | §III.B (`124–141`), §III.C (`142–163`) | `ilpNumMultipliers_add_ilpNumSquarers`, `ilpNumSquarers_eq_sum_diag`, `minWeightedILP_eq_minWeightedDAG`, `ilpWeightedCost_le_iff_squarers_ge_of_eq_obj`, `lex_weights_minimize_ops_then_maximize_squarers`, `lex_weights_optimal_min_length_and_max_squarers`, `IsDepthILPFeasible.depth_strict_of_y_eq_one`, `AdditionDAG.toDepthILP_feasible`, `minDepthILPObj_eq_minDepthBoundedOps`, `AdditionDAG.val_le_two_pow_nodeDepth`, `IsDepthILPFeasible.satisfiesDepthLowerBound`, `exists_depthILP_iff_clog_le`, `minDepthBoundedOps_antitone`, `not_satisfiesLiteralDepthLowerBound`, `not_satisfiesLiteralDepthLowerBoundGeTwo_at_dMin` |
| `Examples.lean` | §I (`33`), §II (`71`), §IV (`170–254`) | `dagFour_spec`, `minChainLength_four`, `dagSec2Example_spec`, `tableI_row1_weighted_witness`–`tableI_row5_weighted_witness`, `tableIII_col0_feasible`–`tableIII_col3_feasible`, `minDepthBoundedOps_fifteen_at_four`, `strict_depth_ops_tradeoff_fifteen`, `joint_nonvacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2306.15002` (`main.tex`), four
literal statement discrepancies and two index/convention clarifications were identified and
verified by compiling counterexample/disproof theorems under standard Lean axioms alongside sharp
repairs:

1. **Basic ILP generation constraint Eq. (3) at `k = 1` (`main.tex:86, 100`)**:
   The text defines $K = \{1, \dots, n_r\}$ and $P = \{(i, j) \in K \times K : i \le j,\, i + j \le n_r\}$,
   and writes $\sum_{(i,j)\in P : i+j = k} y_{i,j} = x_k$ for all $k \in K$. Since every pair in
   $P$ satisfies $i + j \ge 2$, the sum at $k = 1$ is empty, forcing $x_1 = 0$ and by strong
   induction $x_k = 0$ for all $k \in K$ (`IsLiteralBasicILPFeasible.x_eq_zero`), making the
   literal model infeasible for every nonempty target set $T \subseteq K$
   (`not_isLiteralBasicILPFeasible`, witnessed on $T = \{3, 7, 11\}$ in
   `not_isLiteralBasicILPFeasible_example`). Fixing the initial input $x_1 = 1$ and restricting
   Eq. (3) to $k \in \{2, \dots, n_r\}$ (`IsBasicILPFeasible`) yields exact equivalence with
   addition sequences and optimal objective $l(T)$ (`minBasicILPObj_eq_minSeqLength`).

2. **Proposed cutting plane at `k = 1` (`main.tex:119`)**:
   The cut $\sum_{m = \lceil k/2 \rceil}^{k-1} x_m \ge 1$ is quantified over all $k \in K$; at
   $k = 1$, the interval $[\lceil 1/2 \rceil, 0] = [1, 0]$ is empty, so the sum is $0 < 1$
   (`not_satisfiesLiteralCut`). Restricting to $k \in \{2, \dots, n_r\}$ (`SatisfiesCut`) yields a
   valid inequality satisfied by every feasible solution with $x_{n_r} = 1$
   (`IsBasicILPFeasible.satisfiesCut`), preserving the integer optimum
   (`minBasicILPWithCutObj_eq_minSeqLength`) while strictly tightening the LP relaxation to an
   exact integer optimum on $T = \{5\}$ (`lp_cut_strictly_tightens_to_integer_optimum`).

3. **Depth lower-bound constraint (`main.tex:160–162`)**:
   The text writes $x_k d_{\min} \le d_k$ for all $k \in K$ using the single global constant
   $d_{\min} = \lceil \log_2(n_r) \rceil$. At $k = 1$ (where $x_1 = 1$ and $d_1 = 0$), this fails
   for every $n_r \ge 2$ (`not_satisfiesLiteralDepthLowerBound`). Even if restricted to
   $2 \le k \le n_r$, applying the constant $d_{\min}$ to every active intermediate term forces
   $d_{n_r} \ge d_{\min} + 1$, rendering the minimum-depth setting $d_{\max} = d_{\min}$ infeasible
   for every $n_r \ge 3$ with $n_r \in T$ (`not_satisfiesLiteralDepthLowerBoundGeTwo_at_dMin`).
   Replacing $d_{\min}$ in the per-$k$ constraint by the per-term bound $\lceil \log_2 k \rceil$,
   i.e., $x_k \lceil \log_2 k \rceil \le d_k$ (`SatisfiesDepthLowerBound`), yields a universally
   valid inequality (`IsDepthILPFeasible.satisfiesDepthLowerBound`) whose specialization at
   $k = n_r$ gives $d_{\min} = \lceil \log_2 n_r \rceil \le d_{n_r}$, matching the paper's exact
   minimum feasible depth (`exists_depthILP_iff_clog_le`) and all four columns of Table III.

4. **Section II binary-method upper bound (`main.tex:61`) and conventions (`main.tex:55, 69, 137`)**:
   The review inequality $l(n) \le \lfloor \log_2 n \rfloor + \log_2(g(n)) - 1$ (`main.tex:61`)
   fails already at $n = 3$ ($l(3) = 2 > 1$, `not_literal_section2_upper_bound_at_three`) and
   $n = 7$ ($l(7) = 4 > 3$, `not_literal_section2_upper_bound_at_seven`, universal refutation in
   `not_literal_section2_upper_bound`). The standard binary-method bound without the outer $\log_2$
   on $g(n)$, $l(n) \le \lfloor \log_2 n \rfloor + g(n) - 1$, is proved in full in
   `minChainLength_le_binary`. Consistent with `main.tex:69, 90` and Tables I and III, `length`
   counts additions apart from the initial $1$ (clarifying `main.tex:55`, which initially writes
   $s$ rather than $s - 1$). In Eq. (5) (`main.tex:137`), the diagonal squarer sum ranges over
   $k \in K$ with $2k \le n_r$ (`ilpNumSquarers_eq_sum_diag`).

5. **Scope note on external literature review and empirical plots**:
   Section II also quotes Schönhage's 1975 external lower bound (`main.tex:57`, attributed to
   Knuth/Schönhage), which is not used in the ILP derivations of Sections III–IV; here we prove the
   elementary lower bound $\lceil \log_2 n \rceil \le l(n)$ (`clog_le_minChainLength`) together
   with Brauer's and Yao's upper bounds (`minChainLength_le_brauer_explicit`,
   `minSeqLength_le_yao_explicit`). Empirical MATLAB/GLPK solver runtimes and scatter plots
   (Figs. 1–2, `main.tex:168–179, 209–214`) are experimental measurements rather than mathematical
   theorems; the concrete operator/squarer/depth solutions reported in Tables I and III are verified
   explicitly in `Examples.lean`.
