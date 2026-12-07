# Uncertainty-Informed Renewable Energy Scheduling: A Scalable Bilevel Framework (`arXiv:2312.03868v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled source `main_revision_nocolor.tex` (`arXiv:2312.03868v1`). Each item is accompanied by a compiling Lean 4 counterexample on a physical power-system instance (satisfying `IsPhysicalMarket` and `HasNoArbitrageCosts`) and a sharp amended theorem in `Papers/arxiv_2312_03868/ErrataCounterexamples.lean`.

### 1. Missing Box Constraints $0 \le W_{k,t} \le \overline{W}_k$ in Problem *BiD* and Proposition 1

- **Compiled source location (`arXiv:2312.03868v1`)**: `main_revision_nocolor.tex`, Section III-A (Problem *BiD*, lines 415–423) and Section III-B2 (Proposition 1 and its proof, lines 467–474).
- **Note**: In `\eqref{prob:bilevel_clearing}`, the upper-level VRES quantity offer vector $\bm{W}$ has no explicit box constraints $0 \le W_{k,t} \le \overline{W}_k$ (by contrast, Section IV-B2 later assumes $0 \le W_{k,t}$ for McCormick bounds, and Problem *StD* constrains day-ahead VRES dispatch to $\mathcal{X}^{\mathrm{DA}}(\overline{\bm{W}})$). The proof of Proposition 1 asserts that every $\Phi^{\mathrm{DA}} \in \mathcal{X}^{\mathrm{DA}}(\bm{W})$ satisfies $\Phi^{\mathrm{DA}} \in \mathcal{X}^{\mathrm{DA}}(\overline{\bm{W}})$ and concludes $S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}$. When $W_{k,t} > \overline{W}_k$ is permitted, $\mathcal{X}^{\mathrm{DA}}(\bm{W}) \not\subseteq \mathcal{X}^{\mathrm{DA}}(\overline{\bm{W}})$ and $S^{\mathrm{BiD}}$ can drop strictly below $S^{\mathrm{StD}}$.
- **Counterexample (`erratum_proposition1_unconstrained_bid_counterexample`)**: On the single-bus, single-generator, single-VRES system `erratum1Params` ($L^{\mathrm{DA}} = 20$, $L^{\mathrm{RT}} = 10$, $\overline{W} = 10$, $\widetilde{W} = 10$, $C = 10$, $C^{\mathrm{D}} = 8$), the unconstrained bid $W = 20 > 10 = \overline{W}$ induces optimal day-ahead dispatch $p^{\mathrm{W}} = 20$, $p^{\mathrm{C}} = 0$ with $0$ expected system cost, whereas every *StD*-feasible schedule ($p^{\mathrm{W}} \le 10$) incurs expected system cost at least $20$ (attained at $20$).
- **Adjusted formulation (`IsBiDFeasible`, `proposition1_repaired_bid_ge_std`, `proposition1_repaired_cost_chain`)**: Adding the capacity constraint $0 \le W_{k,t} \le \overline{W}_k$ restores $\mathcal{X}^{\mathrm{DA}}(\bm{W}) \subseteq \mathcal{X}^{\mathrm{DA}}(\overline{\bm{W}})$ and proves $S^{\mathrm{StD}} \le S^{\mathrm{BiD}} \le S^{\mathrm{MyD}}$.

### 2. Sending-End-Only Nodal Balance and Angle KKT Stationarity in DCOPF

- **Compiled source location (`arXiv:2312.03868v1`)**: `main_revision_nocolor.tex`, Nomenclature (`\Lambda`, line 118), Section II-A (`\eqref{eq:dabalance}`, lines 307–309), Section II-B (`\eqref{eq:rtbalance}`, lines 373–375), and Section IV-A (`\eqref{eq:statz}`, lines 521–522).
- **Note**: In `\eqref{eq:dabalance}` and `\eqref{eq:rtbalance}`, the printed nodal power balance at bus $n$ subtracts only the outgoing-line sum $\sum_{m:(n,m)\in\Lambda} (\delta_{n,t}-\delta_{m,t})/x_{n,m}$, omitting incoming flows $\sum_{m:(m,n)\in\Lambda} (\delta_{m,t}-\delta_{n,t})/x_{m,n}$ (even though each line $(n,m)\in\Lambda$ has a single directed orientation). Simultaneously, the angle stationarity equation `\eqref{eq:statz}` differentiates both sending $(n,m)\in\Lambda$ and receiving $(m,n)\in\Lambda$ terms, while writing only the sending-bus multiplier $-\lambda_{n,t}^b$ (rather than $-\lambda_{n,t}^b + \lambda_{m,t}^b$ for $(n,m)\in\Lambda$ in the net-outflow Lagrangian).
- **Counterexamples (`erratum_directed_balance_infeasible_counterexample`, `erratum_statz_strong_duality_counterexample`)**:
  1. On a two-bus, one-directed-line ($0 \to 1$) network with generation at bus $0$ and demand $10$ at bus $1$, the literal sending-end-only day-ahead balance `IsDALiteralBalanceFeasible` is infeasible because bus $1$ has no outgoing lines, whereas the standard net-outflow DCOPF balance `IsDAFeasible` is feasible.
  2. On the same two-bus, one-directed-line network with demand $10$ at bus $0$ and $0$ at bus $1$, the minimum day-ahead cost is $100$, whereas every nonnegative dual multiplier satisfying the literal angle stationarity condition `IsLiteralAngleStationary` (`\eqref{eq:statz}`) has `literalDualObj P 0 lam ≤ 0`, violating strong duality $f^{\mathrm{DA}}(\Phi^{\mathrm{DA}}) = g^{\mathrm{DA}}(\bm{\lambda})$.
- **Adjusted formulation (`netOutflow`, `IsAngleStationary`)**: Using the standard net nodal outflow $\sum_{e:\mathrm{from}(e)=n} f_e - \sum_{e:\mathrm{to}(e)=n} f_e$ in both `\eqref{eq:dabalance}` and `\eqref{eq:rtbalance}` and differentiating it to obtain $\lambda_{\mathrm{from}(e),t}^b - \lambda_{\mathrm{to}(e),t}^b - \underline{\lambda}_{e,t} + \overline{\lambda}_{e,t}$ in `IsAngleStationary` restores global power conservation, weak duality, and strong duality.

### 3. Omitted Initial-State Terms in $g^{\mathrm{DA}}(\bm{\lambda})$ and Un-Truncated Terminal $t + 1$ Duals in `\eqref{eq:stat}`

- **Compiled source location (`arXiv:2312.03868v1`)**: `main_revision_nocolor.tex`, Section II-A (line 351 noting pre-horizon initial states at $t = 0$) and Section IV-A (`\eqref{eq:stata}`–`\eqref{eq:stat}`, lines 509–517; `\eqref{eq:dualobj}`, lines 531–534).
- **Note**:
  1. For multi-period horizons where initial generation $p_{i,0}^{\mathrm{C}}$ or initial commitment $u_{i,0}^{\mathrm{DA}}$ is nonzero, the constants $-C_i^{\mathrm{SU}} u_{i,0}^{\mathrm{DA}}$ in `\eqref{eq:dasuc1}`, $-u_{i,0}^{\mathrm{DA}} R_i^{\mathrm{D}} + p_{i,0}^{\mathrm{C}}$ in `\eqref{eq:darp_a}`, and $-p_{i,0}^{\mathrm{C}}$ in `\eqref{eq:darp_b}` contribute explicit $t = 0$ boundary terms involving $\lambda_{i,1}^{\mathrm{S}_1}$, $\underline{\lambda}_{i,1}^{\mathrm{R}}$, and $\overline{\lambda}_{i,1}^{\mathrm{R}}$ to the dual objective, which are omitted in `\eqref{eq:dualobj}`.
  2. In `\eqref{eq:stat}`, the terms indexed by $t + 1$ ($\overline{\lambda}_{i,t+1}^{\mathrm{R}}$, $\underline{\lambda}_{i,t+1}^{\mathrm{R}}$, $\lambda_{i,t+1}^{\mathrm{S}_1}$) appear unconditionally for all $t \in \mathcal{T}$ without specifying boundary truncation $\lambda_{i,|\mathcal{T}|+1}^{(\cdot)} = 0$ at the terminal period $t = T$. If terminal $t + 1$ multipliers remain unconstrained nonnegative variables rather than $0$, a strictly suboptimal primal schedule can satisfy KKT stationarity and $f^{\mathrm{DA}}(\Phi^{\mathrm{DA}}) = g^{\mathrm{DA}}(\bm{\lambda})$.
- **Counterexamples (`erratum_dualobj_weak_duality_counterexample`, `erratum_terminal_dual_suboptimal_counterexample`)**:
  1. On the single-bus, one-generator system `erratum3aParams` with nonzero pre-horizon state $p_{0,0}^{\mathrm{C}} = 10$, $u_{0,0}^{\mathrm{DA}} = 1$ and $L_{0,1} = 15$, the minimum day-ahead cost is $150$, yet a nonnegative dual satisfying truncated KKT stationarity attains `literalDualObj P 0 lam = 170 > 150`, violating weak duality $g^{\mathrm{DA}}(\bm{\lambda}) \le f^{\mathrm{DA}}(\Phi^{\mathrm{DA}})$.
  2. On the single-bus, two-generator system `erratum3bParams` with zero pre-horizon states ($p_{i,0}^{\mathrm{C}} = 0$, $u_{i,0}^{\mathrm{DA}} = 0$), the minimum day-ahead cost is $100$, yet allowing unconstrained nonnegative terminal $t + 1$ multipliers at the final time step enables a strictly suboptimal schedule with cost $150 > 100$ to satisfy `IsLiteralKKTStationary` and `daCost P xSub = literalDualObj P 0 lam`.
- **Adjusted formulation (`dualObj`, `IsKKTStationary`, `daWeakDuality`, `daStrongDuality_implies_optimal`, `daKKTComplementary_implies_optimal`)**: Restoring the $t = 0$ initial-state boundary terms in `dualObj` and truncating terminal $t + 1$ multipliers to $0$ via `nextValue` in `IsKKTStationary` restores general LP weak duality and ensures that zero duality gap or complementary slackness implies day-ahead optimality.

## Source & Attribution

- **Title**: *Uncertainty-Informed Renewable Energy Scheduling: A Scalable Bilevel Framework*
- **Author(s)**: Dongwei Zhao, Vladimir Dvorkin, Stefanos Delikaraoglou, Alberto J. Lamadrid L., Audun Botterud
- **Copyright**: Copyright © 2023 Dongwei Zhao, Vladimir Dvorkin, Stefanos Delikaraoglou, Alberto J. Lamadrid L., Audun Botterud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03868 (`arXiv:2312.03868v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This formalization covers all analytical models, optimization formulations, reformulations, and mathematical propositions in Sections II–IV and Appendix D of `arXiv:2312.03868v1` (`main_revision_nocolor.tex`). Every definition and theorem is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

The large-scale empirical numerical experiments on the 1576-bus NYISO system in Section V (Figures 1–5, Tables I–II) and Appendices A–C and E (rolling-horizon tests, binary-vs-relaxed UC frequencies, volatility bar charts, and scenario-count statistics) are empirical simulations and are out of scope for formalization.

Three mathematical discrepancies identified in the compiled `arXiv:2312.03868v1` text—concerning box bounds on upper-level VRES bids in Problem `BiD`, sending-end-only versus net nodal balance in DC power flow, and boundary/terminal terms in the day-ahead KKT stationarity conditions and dual objective—are formalized verbatim alongside their repaired counterparts, compiling counterexamples on physical power-system instances, and adjusted formulation proofs in `ErrataCounterexamples.lean` and documented in `## Formalization Notes`.

## Source-to-Module Mapping

| Paper Section / Labels | Formalized Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section II, `\label{prob:DA}` (`\eqref{eq:dabalance}`–`\eqref{eq:darp_b}`), `\label{prob:RT}` (`\eqref{eq:rtbalance}`–`\eqref{eq:rtw}`) | Power grid, market parameters, physical & no-arbitrage predicates, DAM and RTM LP feasibility/optimality, global power conservation, lower boundedness, non-vacuity schedule | `Papers/arxiv_2312_03868/MarketModel.lean` |
| Section III, Proposition 1 | Bilevel (`BiD`), Myopic (`MyD`), and Stochastic (`StD`) dispatch; Proposition 1 expected cost ordering $S^{\mathrm{StD}} \le S^{\mathrm{BiD}} \le S^{\mathrm{MyD}}$; two-bus strict separation witness | `Papers/arxiv_2312_03868/BilevelDispatch.lean` |
| Section IV-A (`\eqref{eq:duala}`, `\eqref{eq:stat}`, `\eqref{eq:strongdual}`, `\eqref{eq:dualobj}`) | Repaired day-ahead dual objective, net-outflow angle & truncated KKT stationarity, complementary slackness, weak duality, strong-duality sufficiency | `Papers/arxiv_2312_03868/DayAheadDuality.lean` |
| Section IV-A (`\eqref{eq:duala}`–`\eqref{eq:strongdual}`) | Unconditional day-ahead LP strong duality and KKT complementary-slackness necessity via mixed equality--inequality LP duality | `Papers/arxiv_2312_03868/DayAheadStrongDuality.lean` |
| Section IV-A | Single-level strong-duality reformulation `BiD-S` and exact equivalence of feasible sets, objective sets, infima, and global optima with `BiD` and `BiD-KKT` | `Papers/arxiv_2312_03868/BilevelStrongDuality.lean` |
| Section IV-B (`\eqref{eq:strongdualn}`, `\eqref{eq:mc_all}`, `\eqref{eq:gamma}`, `\eqref{eq:staw}`), Appendix D | McCormick-envelope LP relaxation `BiD-McCormick`, cost sandwich, boundary exactness, duality-gap bound, forecast/dual bound choices, KKT VRES price identity, two-stage re-evaluation $S^{\mathrm{BiD}}$, error bounds, joint non-vacuity witness | `Papers/arxiv_2312_03868/McCormickRelaxation.lean` |
| Sections II–IV (`\label{prob:bilevel_clearing}`, Proposition 1, `\eqref{eq:dabalance}`, `\eqref{eq:rtbalance}`, `\eqref{eq:statz}`, `\eqref{eq:stata}`, `\eqref{eq:dualobj}`) | Physical-market counterexamples and adjusted formulations for upper-level VRES box bounds, DC net-outflow balance/stationarity, and initial/terminal KKT boundary terms | `Papers/arxiv_2312_03868/ErrataCounterexamples.lean` |

## Dependencies

This formalization also builds reusable optimization infrastructure under `PaperLib/`:

- `PaperLib.Optimization.BilinearDiscretization.BoxEnvelope`: four-inequality box McCormick convex/concave polyhedral envelope (`Optimization.IsBoxMcCormick`), boundary exactness, bound monotonicity, polyhedral convexity, and the sharp $\frac{1}{4}(\beta_x-\alpha_x)(\beta_y-\alpha_y)$ approximation bound.
- `PaperLib.Optimization.LinearProgramming.MixedForm`: unconditional LP strong duality and KKT attainment (`LinearProgramming.exists_isMixedLPDualFeasible_of_isMixedLPPrimalOptimal`) for mixed equality--inequality linear programs.
- `PaperLib.Optimization.StochasticProgramming.Basic` and `PaperLib.Optimization.Benders.Basic`: discrete scenario expectations and infimal relaxation inequalities.
