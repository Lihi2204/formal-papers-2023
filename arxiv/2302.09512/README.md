# Formalization of *SAT Requires Exhaustive Search* (`arXiv:2302.09512v9`)

This package formalizes Ke Xu and Guangyan Zhou, *"SAT Requires Exhaustive Search"* (`arXiv:2302.09512v9`), in Lean 4 (`v4.36.0`) strictly under **standard Lean axioms**.

## Scope & Formalization Status

All Section 2 definitions and probabilistic/combinatorial results on Model RB at the critical threshold are formalized and proved in full. In Section 3, the main complexity lower bound (**Theorem 3.2**, `th:main`, `Hard-examples-exist.tex:283-285`) and the non-adaptive subproblem reduction (**Lemma 3.1**, `lm:subproblem`, `Hard-examples-exist.tex:271-279, 288-293`) are **refuted** under all standing Section 2 hypotheses via a verified `160`-register standard WordRAM implementation of Williams' (2005) $O(d^{\omega n / 3})$ split-and-list algorithm for binary CSP (`k = 2`), running in $O(d^{0.95 n})$ native instructions at logarithmic word width $w = O(n \log d)$. Strictly dependent downstream claims (the SAT Corollary and the $\mathrm{P} \ne \mathrm{NP}$ remark) are omitted rather than proved conditionally on a refuted hypothesis.

## Source & Attribution

- **Title**: *SAT Requires Exhaustive Search*
- **Author(s)**: Ke Xu, Guangyan Zhou
- **Copyright**: Copyright © 2023 Ke Xu, Guangyan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09512 (`arXiv:2302.09512v9`); DOI: https://doi.org/10.1007/s11704-025-50231-4; Frontiers of Computer Science, 2025, 19(12): 1912405
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2302_09512/Defs.lean` | Model RB constraints/instances, `modelRBPMF`, `IsRegular`, `swapDomain1`, `applySymmetryMapping`, `ModelRBParams`, `modelRBParams_nonvacuous` |
| `Papers/arxiv_2302_09512/Moments.lean` | Exact first/second moment formulas, pairwise constraint probabilities, Markov bound |
| `Papers/arxiv_2302_09512/SecondMoment.lean` | Second-moment asymptotics (`E[X²] → 1/2` / `3/4` in the phase-transition and critical regimes) |
| `Papers/arxiv_2302_09512/PhaseTransition.lean` | Theorem 2.1 (`theorem_phase_transition_xu2000`), Lemma 2.2 (`lemma_onethird`), Corollary 2.3 (`corollary_solutionpair`), `exists_critical_seq`, Remark (`remark_exponential_domain`) |
| `Papers/arxiv_2302_09512/Symmetry.lean` | Theorem 2.5 (`theorem_indistinguishable`), `applySymmetryMapping_unsat_iff`, and single-domain permutation note (`block_diagonal_second_moment_diverges`) |
| `Papers/arxiv_2302_09512/SelfUnsatHelpers.lean` | Degree concentration, non-colliding scope subsets, and hypergeometric chain rule for Lemma 2.4 |
| `Papers/arxiv_2302_09512/SelfUnsatScope.lean` | Conditional pairwise scope-probability bounds for self-unsatisfiability |
| `Papers/arxiv_2302_09512/SelfUnsatCond.lean` | Conditional second-moment and collision-set bounds (`prob_not_selfUnsatVar_given_J_le`) |
| `Papers/arxiv_2302_09512/SelfUnsatBounds.lean` | Analytic range-B / range-C bounds and range-A numerator estimates |
| `Papers/arxiv_2302_09512/SelfUnsatRangeA.lean` | Conditional variance bound in range A |
| `Papers/arxiv_2302_09512/SelfUnsatCollA.lean` | Conditional collision-set bound in range A |
| `Papers/arxiv_2302_09512/SelfUnsatChain.lean` | Eventual chain-rule parameter inequalities |
| `Papers/arxiv_2302_09512/SelfUnsat.lean` | Lemma 2.4 (`lemma_selfunsat`) proved in full |
| `Papers/arxiv_2302_09512/WilliamsCSPDefs.lean` | `BinaryConstraint`, `BinaryCSP`, raw honest encoding `BinaryCSP.encode`, three-block split, exact `#2-CSP` reduction (`countZeroMod_eq_solCount`) |
| `Papers/arxiv_2302_09512/WilliamsCSP.lean` | Fixed `160`-register standard WordRAM implementation of Williams' `#2-CSP` / `2-CSP-SAT` algorithm (`williamsProgram`, `uniformDecidableInTime_binaryCSPSAT`) |
| `Papers/arxiv_2302_09512/WilliamsSolver.lean` | Binary Model RB bridge, `O(d^{0.95 n})` runtime & `O(n log d)` width bounds, `refute_theorem_main`, `refute_lemma_subproblem_nonadaptive`, `modelRB_binary_standing_nonvacuous` |
| `Papers/arxiv_2302_09512.lean` | Root export module |

## Refuted Key Results

- **Theorem 3.2 (`th:main`, `Hard-examples-exist.tex:283-285`, `arXiv:2302.09512v9`)** — Disproved by `Papers.arxiv_2302_09512.refute_theorem_main` (with standing-hypothesis joint non-vacuity witness `Papers.arxiv_2302_09512.modelRB_binary_standing_nonvacuous`). The paper's proof (`Hard-examples-exist.tex:287`) sets `k = 2`, where `Papers.arxiv_2302_09512.williamsProgram` decides every binary Model RB instance `I : RBInstance n (d n) 2 (m n)` from its raw encoding in $O((d_n)^{0.95 n})$ WordRAM instructions at logarithmic word width $w = O(n \log d_n)$.
- **Lemma 3.1 (`lm:subproblem`, `Hard-examples-exist.tex:271-279`, applied at `Hard-examples-exist.tex:288-293`, `arXiv:2302.09512v9`)** — Disproved by `Papers.arxiv_2302_09512.refute_lemma_subproblem_nonadaptive` (paired with `Papers.arxiv_2302_09512.exists_indistinguishable_on_subproblems`). Non-adaptive $(n-1)$-variable single-variable-assignment subproblems over any set $\widetilde{D}$ omitting at least two domain values cannot distinguish SAT from UNSAT on binary Model RB, yet $O((d_n)^{0.95 n})$ WordRAM decidability holds by splitting into three $n/3$-variable blocks and applying fast matrix multiplication (`CountPrime`).

Downstream results not formalized (depend on refuted `th:main`): Corollary (`Hard-examples-exist.tex:305-307`, exponential lower bound $O(2^{cN})$ for SAT under log-encoding) and the $\mathrm{P} \ne \mathrm{NP}$ remark (`Hard-examples-exist.tex:312`).

## Formalization Notes

1. **Theorem 3.2 (`th:main`, `Hard-examples-exist.tex:283-285`) and Lemma 3.1 (`lm:subproblem`, `Hard-examples-exist.tex:271-279, 288-293`, `arXiv:2302.09512v9`)**:
   As formalized in `Papers.arxiv_2302_09512.refute_theorem_main`, `Papers.arxiv_2302_09512.refute_lemma_subproblem_nonadaptive`, and `Papers.arxiv_2302_09512.exists_indistinguishable_on_subproblems` (with joint non-vacuity witness `Papers.arxiv_2302_09512.modelRB_binary_standing_nonvacuous`), the paper's deduction in Section 3 assumes that an $O(d^{cn})$-time solver must operate by solving $O(d^c)$ non-adaptive $(n - 1)$-variable single-variable-assignment subproblems. For binary Model RB (`k = 2`), Williams' (2005) split-and-list reduction to fast matrix multiplication solves every instance in $O(d^{\omega n / 3}) \le O(d^{0.95 n})$ WordRAM time using cyclic-Strassen multiplication (`Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime`), bypassing single-variable branching altogether.
2. **Lemma 2.2 (`lem:onethird`, `Hard-examples-exist.tex:146-163`, `arXiv:2302.09512v9`)**:
   The source proof applies Cauchy–Schwarz to $\mathbf{E}[X] = 1/2$ and $\mathbf{E}[X^2] = 3/4 + o(1)$, obtaining $\mathbf{Pr}(X > 0) \ge \mathbf{E}[X]^2 / \mathbf{E}[X^2] = 1/3 - o(1)$, whereas a strict $\ge 1/3$ bound for all sufficiently large $n$ requires checking the sign of the $o(1)$ term. In `Papers.arxiv_2302_09512.lemma_onethird`, we instead use the exact discrete second-moment Bonferroni inequality (`prob_pos_ge_bonferroni`: $\mathbf{Pr}(X > 0) \ge \frac{3}{2}\mathbf{E}[X] - \frac{1}{2}\mathbf{E}[X^2] = 3/8 - o(1)$), which yields $\mathbf{Pr}(X > 0) \ge 1/3$ unconditionally for all sufficiently large $n$ without modifying any hypothesis.
3. **Single-domain permutation remark (`Hard-examples-exist.tex:111`, `arXiv:2302.09512v9`)**:
   In `Hard-examples-exist.tex:111`, the text remarks that permuting $k - 1$ domains preserves the second-moment bound for regular constraint templates. As proved in `Papers.arxiv_2302_09512.block_diagonal_second_moment_diverges`, for $k = 2$, $p = 1/2$, and a block-diagonal regular template (`blockDiagonalPermitted`), permuting only the first domain ($k - 1 = 1$) leaves $\mathbf{E}[X^2]$ diverging as $\Omega(n d^{1 - 1/(2\ln 2)}) \to \infty$ because all assignment pairs agreeing on the unpermuted coordinate correlate. The main results of Section 2 remain unaffected when both domains are permuted independently or in the standard Model RB distribution `modelRBPMF`.
4. **Lemma 2.4 (`lem:selfunsat`, `Hard-examples-exist.tex:182-219`, `arXiv:2302.09512v9`)**:
   The source proof treats the $q$ constraints containing a variable $x$ and the remaining $m - q$ constraints as independent while conditioning on the variable degree. In `Papers.arxiv_2302_09512.lemma_selfunsat`, we establish the exact conclusion directly under the unconditioned Model RB distribution `modelRBPMF` by conditioning on the constraint index subset $J$ containing $x$ (`SelfUnsatHelpers.lean`–`SelfUnsat.lean`) and applying a hypergeometric chain-rule bound (`prob_hypergeom_chain_rule`).
5. **Critical-density discretization (`Hard-examples-exist.tex:146-163`, `arXiv:2302.09512v9`)**:
   Because $d_n$, $m_n$, and $t_n$ are integers, we parameterize critical-density sequences explicitly by `hd_ge`, `ht_pos`, `ht_lt`, `hp_lim`, `hE_le`, and `hE_lim` ($\mathbf{E}[X_n] \le 1/2$ and $\mathbf{E}[X_n] \to 1/2$), and prove unconditional existence of such integer sequences for every `P : ModelRBParams` in `Papers.arxiv_2302_09512.exists_critical_seq`.
