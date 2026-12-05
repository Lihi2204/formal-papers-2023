# Polynomial-Time Solvers for the Discrete $\infty$-Optimal Transport Problems

Lean 4 formalization of **Meyer Scetbon**, *"Polynomial-Time Solvers for the Discrete
$\infty$-Optimal Transport Problems"*, `arXiv:2304.13467v1` (sole version `v1`, submitted
2023-04-26, https://arxiv.org/abs/2304.13467).

## Formalization Notes

Source: Meyer Scetbon, *"Polynomial-Time Solvers for the Discrete $\infty$-Optimal Transport
Problems"*, `arXiv:2304.13467v1` (https://arxiv.org/abs/2304.13467).

None.

## Source & Attribution

- **Title**: *Polynomial-Time Solvers for the Discrete $\infty$-Optimal Transport Problems*
- **Author(s)**: Meyer Scetbon
- **Copyright**: Copyright © 2023 Meyer Scetbon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.13467 (`arXiv:2304.13467v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, continuous and discrete optimal-transport formulation, constructive algorithm,
optimality proof, relaxation analysis, remark, and explicit polynomial time/memory bound in
`neurips_2023.tex` (`arXiv:2304.13467v1`) is formalized inside
`namespace Papers.arxiv_2304_13467` and exported by `Papers/arxiv_2304_13467.lean`.

## Module Map

### Paper Formalization (`Papers/arxiv_2304_13467/`)

- `Papers/arxiv_2304_13467.lean`: Top-level umbrella module re-exporting all formalization leaves.
- `Papers/arxiv_2304_13467/Defs.lean`:
  - **Section 1 continuous formulations**: Kantorovich $\infty$-OT (`OTInf`, eq. `(1)`), $p$-OT
    (`OTp`, `otp_eq_iInf_lintegral_rpow`, eq. `(2)`), Monge $\infty$-OT (`MongeOTInf`, eq. `(3)`),
    Monge-to-Kantorovich relaxation (`otInf_le_mongeOTInf`,
    `otInf_le_mongeOTInf_euclideanSpace`), Polish Borel attainment of $\mathrm{OT}_\infty$
    (`exists_isCoupling_otInf_of_lowerSemicontinuous`), non-convexity of $\gamma \mapsto
    \gamma\text{-}\mathrm{ess\,sup}\, c$ on couplings over $\mathbb{R}$ and $\mathbb{R}^d$
    (`exists_not_convex_essSup_coupling`, `exists_not_convex_essSup_euclideanSpace`), affine
    linearity of the $p$-OT integral objective (`otp_lintegral_convex_comb`), and
    $\mathrm{OT}_p \to \mathrm{OT}_\infty$ convergence as $p \to \infty$
    (`tendsto_otp_atTop_of_lowerSemicontinuous`, `tendsto_otp_atTop_discrete`).
  - **Sections 2–3 discrete formulations & bridges**: positive-simplex marginals
    (`IsPositiveSimplex`, `isPositiveSimplex_uniform`), discrete and uniform measures
    (`discreteMeasure`, `uniformMeasure`), discrete Kantorovich and Monge supremal problems
    (`kantDiscreteObj`, `kantDiscreteOpt`, `mongeDiscreteObj`, `mongeDiscreteOpt`,
    `exists_perm_mongeDiscreteOpt`), and exact bridges to `OTInf` and `MongeOTInf`
    (`otInf_discreteMeasure_eq`, `mongeOTInf_uniformMeasure_eq`,
    `otInf_uniformMeasure_eq_mongeOTInf`).
  - **Constructive matrix sorting**: comparison-counted merge sort `argsortMatrix` (`Argsort(C)`)
    running in $O(nm \log(nm))$ comparisons (`argsortMatrix_ops_le`, `argsortMatrix_mono`,
    `argsortMatrix_nodup`, `mem_argsortMatrix`) and prefix binary support matrix `prefixSupport`.
- `Papers/arxiv_2304_13467/MongeSolver.lean`:
  - **Section 2 Monge $\infty$-OT solver (Algorithm 1)**: permutation-support decision
    `checkPermSupport` via Hopcroft–Karp bipartite matching, exact equivalence with positivity of
    the matrix permanent $\mathrm{per}(P_{\mathrm{temp}}) > 0$ (`permanent_prefixSupport_pos_iff`,
    `permanent_prefixSupport_all_pos`), Algorithm 1 (`mongeInfOTSolver`), stopping-step bounds
    $1 \le k \le n^2$ (`mongeInfOTSolver_step_bounds`), lower- and upper-bound optimality proofs and
    optimal permutation extraction (`mongeInfOTSolver_lower_bound`, `mongeInfOTSolver_perm_mem`,
    `mongeInfOTSolver_correct`), exact bridges to `MongeOTInf` and `OTInf`
    (`mongeOTInf_eq_mongeInfOTSolver`, `otInf_uniform_eq_mongeInfOTSolver`), explicit $O(n^{4.5})$
    algebraic operation bounds (`mongeInfOTSolver_ops_le_nat`, `mongeInfOTSolver_ops_le_real`) and
    $O(n^2)$ memory bound (`mongeInfOTSolver_mem_cells_eq`), and concrete $2 \times 2$ and
    $3 \times 3$ witnesses.
- `Papers/arxiv_2304_13467/RelaxedLP.lean`:
  - **Section 2 relaxed bistochastic formulation & epigraph LP**: relaxed bistochastic min-max
    problem (`relaxedBistochasticSet`, `relaxedObj`, `relaxedOpt`, eq. `(5)`), $\{0, 1\}$ doubly
    stochastic permutation-matrix characterization
    (`isZeroOneDoublyStochastic_iff_exists_permMatrix`), equivalence of the $\{0, 1\}$-constrained
    problem with `mongeDiscreteOpt` for nonnegative costs (`relaxedZeroOneOpt_eq_mongeDiscreteOpt`)
    plus a negative-cost counterexample (`exists_neg_cost_relaxedObj_permMatrix_ne`), epigraph LP
    formulation (`relaxedLPFeasible`, `relaxedLP_eq_relaxedOpt`, `isOptimal_relaxedLP_iff`, eq.
    `(6)`) and canonical `LinearProgramming` feasibility/optimality/strong-duality bridges
    (`mem_relaxedLPFeasible_iff_isIneqPrimalFeasible`,
    `isOptimal_relaxedLP_iff_isIneqPrimalOptimal`, `sInf_ineqPrimalObj_eq_relaxedOpt`,
    `exists_mem_doublyStochastic_relaxedObj_eq_relaxedOpt`), fractional extreme-point counterexample
    (`exists_extremePoint_relaxedLP_not_permMatrix`), and strict non-equivalence to
    $\mathrm{OT}_\infty$ and $\mathcal{M}_\infty$ (`relaxedOpt_lt_kantDiscreteOpt_witness`,
    `relaxedOpt_lt_otInf_injective_witness`).
- `Papers/arxiv_2304_13467/KantorovichSolver.lean`:
  - **Section 3 general Kantorovich $\infty$-OT solver (Algorithm 2)**: lower semicontinuity and
    compact-polytope attainment of the discrete Kantorovich objective
    (`kantDiscreteObj_lowerSemicontinuousOn`, `exists_isDiscreteCoupling_kantDiscreteOpt`, eq.
    `(7)`), support-restricted LP `check-coup(P_temp, a, b)` (`SupportCouplingSet`,
    `checkCoupLPVal`, `supportCouplingSet_nonempty_iff_exists_isPrimalFeasible`,
    `supportCouplingSet_nonempty_iff_exists_isPrimalOptimal`) and constructive $O(\max(n, m)^3)$
    push–relabel realization (`supportCouplingSet_nonempty_iff_checkCoup`,
    `checkCoupLPVal_eq_top_iff_checkCoup_eq_none`), Remark 1 extreme-point characterizations for
    both unit and uniform marginals (`extremePoints_supportCouplingSet_ones`,
    `extremePoints_supportCouplingSet_uniform`, `kantDiscreteOpt_uniform_eq_mongeDiscreteOpt`),
    Algorithm 2 (`kantInfOTSolver`) with stopping bounds $1 \le k \le nm$, exact optimality and
    optimal coupling extraction (`kantInfOTSolver_step_bounds`,
    `kantInfOTSolver_coupling_pos_at_step`, `kantInfOTSolver_correct`), continuous `OTInf` bridge
    (`otInf_discreteMeasure_eq_kantInfOTSolver`), explicit $O(nm \max(n, m)^3)$ operation bounds
    (`kantInfOTSolver_ops_le_nat`, `kantInfOTSolver_ops_le_real`, `kantInfOTSolver_ops_le_real_mul`)
    and $O(nm)$ memory bound (`kantInfOTSolver_mem_cells_eq`), and an asymmetric $2 \times 3$
    witness (`kantInfOTSolver_asymWitness`).

### Reusable Theory in `PaperLib/`

- `PaperLib.MeasureTheory.OptimalTransport.DiscreteSupremal`: Monge supremal optimal transport,
  discrete supremal Kantorovich and Monge functionals, lower semicontinuity and attainment, and
  uniform Monge–Kantorovich equality via Birkhoff–von Neumann extreme points.
- `PaperLib.MeasureTheory.OptimalTransport.SupremalLimit`: general-cost $L^p$ optimal transport
  and $L^p \to L^\infty$ convergence as $p \to \infty$ in Polish Borel and discrete settings.
- `PaperLib.Combinatorics.Optimization.HopcroftKarp.{PhaseTheory,BfsPhase,DfsPhase,Solver}`:
  Berge's augmenting-path theorem, Hopcroft–Karp $O(\sqrt{|V|})$ and $O(\sqrt{n})$ phase bounds,
  constructive linear-time BFS/DFS phases, $O(|E|\sqrt{n})$ permutation decision, and matrix
  permanent positivity.
- `PaperLib.Combinatorics.Optimization.PushRelabel`: constructive Goldberg–Tarjan relabel-to-front
  maximum-flow solver in $O(|V|^3)$ operations and $O(\max(n, m)^3)$ bipartite supply–demand
  coupling feasibility.
