# Transmit Power Minimization for STAR-RIS Empowered Symbiotic Radio Communications

Formalization in Lean 4 (`v4.36.0`) of **`arXiv:2304.10095v1`** (*Transmit Power Minimization
for STAR-RIS Empowered Symbiotic Radio Communications*, Chao Zhou, Bin Lyu, Youhong Feng, and
Dinh Thai Hoang).

## Formalization Notes

All entries below record mathematical discrepancies found in the compiled LaTeX source
`arxiv.tex` (`arXiv:2304.10095v1`). Each entry is backed by a
compiling counterexample theorem on genuine canonical carriers satisfying all standing assumptions
of the paper, together with the corresponding amended statement proved under standard Lean axioms.

1. **Section III.A, line 332 (`P2.1` optimal solution is not always rank-one)**
   - **Source statement**: Line 332 claims that the optimal solution $\bm{W}^*$ to `\textbf{P2.1}`
     is always rank-one.
   - **Counterexample**: `errata_p21_unique_opt_rank_two` (`BroadcastOptimization.lean`) exhibits a
     coupled STAR-RIS feasible instance ($K = 3$, $Q = 1$, $M = N = 2$, $L = 50$, $\mu = 1/100$,
     $r_{\min} = \gamma_{\min} = 1$, with nonzero channel vectors and matrix $F$) whose unique
     optimal `P2.1` solution $\bm{W}^* = \frac{1}{2} I_2$ satisfies
     $\mathrm{Tr}(\bm{W}^*) = 1$ and $\mathrm{rank}(\bm{W}^*) = 2 \neq 1$.
   - **Formalization**: `broadcast_p2_opt_of_p21_rank_le_one` (`BroadcastOptimization.lean`) adds the
     explicit condition $\mathrm{rank}(\bm{W}^*) \le 1$, under which $\bm{W}^* = \bm{w}^*{\bm{w}^*}^H$
     recovers a globally optimal beamformer $\bm{w}^*$ for `\textbf{P2}`.

2. **Section III.B.1, lines 405–408 (`P3.4` retains non-convex equality `C12`)**
   - **Source statement**: `\textbf{P3.4}` includes the elementwise unit-modulus equality
     `C12`: $\lvert v_m^r\rvert^2 + \lvert v_m^t\rvert^2 = 1$ ($m \in \mathcal{M}$) while line 408
     states that `\textbf{P3.4}` is convex.
   - **Counterexample**: `errata_c12_not_convex` (`BroadcastOptimization.lean`) proves that both
     `IsUnitModulusSum` and the resulting unrelaxed feasible set `IsBroadcastP34Feasible` fail
     convexity over $\mathbb{R}$ (midpoint of $([1], 0)$ and $([-1], 0)$ violates `C12`).
   - **Formalization**: `IsBroadcastP34RelaxedFeasible` replaces `C12` with the convex ball relaxation
     `IsUnitModulusLe` ($\lvert v_m^r\rvert^2 + \lvert v_m^t\rvert^2 \le 1$) and restricts to the
     positive-argument domain of the linearized logarithms, proved convex in
     `convex_broadcastP34RelaxedFeasible`.

3. **Section III.B.3, Eq. (20) (, line 427, constant term $N$ vs. $M$)**
   - **Source statement**: Eq. (20) expands
     $\sum_{\iota \in \{r,t\}} \lVert \tilde{\bm{v}}_\iota - \bm{v}_\iota + \rho\bm{\lambda}_\iota\rVert^2$
     under `C10` as $N + \sum_{\iota \in \{r,t\}} \bm{\varphi}_\iota^H \bm{\varphi}_\iota + \sum_{\iota \in \{r,t\}} 2\mathcal{R}\{\bm{\varphi}_\iota^H \mathrm{diag}(\tilde{\bm{\beta}}_\iota)\tilde{\bm{\varphi}}_\iota\}$.
   - **Counterexample**: `errata_eq20_constant_N_ne_M` (`CoupledPhaseShift.lean`) constructs a
     hardware-feasible STAR-RIS configuration at $(N, M) = (4, 20)$ (the simulation dimensions
     from Section V) where the true objective differs from the formula with $(N : \mathbb{R})$.
   - **Formalization**: Because $\sum_{\iota \in \{r,t\}} \tilde{\bm{v}}_\iota^H \tilde{\bm{v}}_\iota = \sum_{m=1}^M (\tilde{\beta}_m^r + \tilde{\beta}_m^t) = M$,
     `pddCoupledObjective_eq` (`CoupledPhaseShift.lean`) proves the exact identity with
     $(M : \mathbb{R})$. Because `P3.6` drops this constant, the subsequent reduction
     (`pddCoupledObjective_le_iff_coupledInnerObjective_le`) is unaffected.

4. **Appendix A, lines 895 and 897 (`P.A` constraints `A.3` and `A.4` print $\ge$ for $u = 3$)**
   - **Source statement**: Constraints `A.3` and `A.4` in `\textbf{P.A}` print
     $\mathrm{Tr}(\bm{B}_{u,k}\bm{W}) \ge b_{u,k}$ and
     $\mathrm{Tr}(\overline{\bm{B}}_{u,q,k}\bm{W}) \ge \overline{b}_{u,q,k}$ for all
     $u \in \{1, 2, 3\}$.
   - **Counterexample**: `errata_appendixPA_printed_direction` (`BroadcastAlgorithm.lean`)
     exhibits non-degenerate positive semidefinite matrices $W_{\mathrm{ref}}, W \succeq 0$ with
     $W \neq 0$ and nonnegative slacks satisfying the literal printed `IsAppendixPAPrintedFeasible`
     constraints while failing `IsUnicastP51Feasible` (indeed having zero block $W_1 = 0$ even at
     $r_{\min} = 1/2 > 0$).
   - **Formalization**: Reversing the $u = 3$ inequalities to upper bounds
     $\mathrm{Tr}(\bm{B}_{3,k}\bm{W}) \le b_{3,k}$ and
     $\mathrm{Tr}(\overline{\bm{B}}_{3,q,k}\bm{W}) \le \overline{b}_{3,q,k}$ (`IsAppendixPAFeasible`)
     yields exact feasibility equivalence with `\textbf{P5.1}`, proved in `exists_appendixPA_iff_p51`
     (`UnicastActiveBeamforming.lean`).

5. **Section IV.A, Proposition 3 (, lines 607–614) & Appendix A (lines 919–923):
   `\textbf{P5.1}` does not force optimal solutions to be block-diagonal**
   - **Source statement**: Proposition 3 asserts that any optimal solution $\bm{W}^*$ to `\textbf{P5.1}`
     has the block-diagonal structure $\mathrm{BlDiag}(\{\bm{W}_k^*\}_{k=1}^K)$.
   - **Counterexample**: `errata_prop3_exists_non_blockDiag_opt` (`UnicastRankK.lean`, via
     `unicast_rank_one_non_blockDiag_of_lift_opt`) constructs an explicit non-degenerate
     $N = K = M = 2, Q = 1$ system (`rMin = 1/2`, `γMin = 1`, `μ = 1/100`, `L = 50`) and a
     rank-$1$ optimal matrix $\bm{W}^* = \bm{u}\bm{u}^H$ attaining the exact minimum trace for
     `\textbf{P5.1}` that is not block-diagonal ($\bm{W}^* \neq \mathrm{pinchBlockDiag}(\bm{W}^*)$).
   - **Formalization**: Because all constraint and objective pairings in `\textbf{P5.1}` depend only on the
     diagonal blocks, `isUnicastP51Optimal_pinchBlockDiag` (`UnicastActiveBeamforming.lean`) proves
     that pinching off-diagonal blocks (`pinchBlockDiag`) always yields an optimal block-diagonal
     solution.

6. **Section IV.A, Proposition 3 (, lines 607–614) & Appendix A (lines 924–930):
   block-diagonal KKT optima need not have rank $K$ without simple-nullspace regularity**
   - **Source statement**: Proposition 3 and Appendix A deduce $\mathrm{rank}(\bm{W}_k^*) = 1$ for
     every $k \in \mathcal{K}$ and $\mathrm{rank}(\bm{W}^*) = K$ from complementary slackness
     $(I_N - \Pi_k) \bm{W}_k^* = 0$ and $\vartheta_{\max,k} = 1$, without restricting the
     multiplicity of eigenvalue $1$ in $\Pi_k$.
   - **Counterexample**: `errata_prop3_unique_opt_rank_two` (`UnicastRankK.lean`) constructs a
     non-degenerate STAR-RIS feasible instance with $K = 1, Q = 3, M = N = 2, r_{\min} = \gamma_{\min} = 1$
     whose unique `\textbf{P5.1}` optimal solution $\bm{W}^* = \frac{1}{2} I_2$ satisfies KKT
     stationarity with $\Pi_0 = I_2$ and is block-diagonal yet has
     $\mathrm{rank}(\bm{W}^*) = 2 \neq K = 1$.
   - **Formalization**: `unicast_p51_rank_k_of_kkt` (`UnicastRankK.lean`) proves that under KKT
     stationarity (`IsUnicastP51KKT`), $r_{\min} > 0$, positive noise, and the simple-nullspace
     assumption $\mathrm{rank}(I_N - \Pi_k) = N - 1$ for every $k$, every diagonal block has
     $\mathrm{rank}(\mathrm{Matrix.blockDiag}\,\bm{W}^*\,k) = 1$ and $\mathrm{pinchBlockDiag}(\bm{W}^*)$
     has rank $K$ and factors as `unicastLift wStar`. `unicast_kkt_joint_nonvacuity` proves all
     hypotheses are jointly satisfied on a non-degenerate $N = K = M = 2, Q = 1$ system.

7. **Section IV.B, lines 680–683 (`P6.3` retains non-convex equality `C12`)**
   - **Source statement**: `\textbf{P6.3}` includes the elementwise equality `C12`
     ($\lvert v_m^r\rvert^2 + \lvert v_m^t\rvert^2 = 1$) while line 683 asserts convexity (also
     misprinted as `\textbf{P6.1}`).
   - **Counterexample**: `errata_p63_c12_not_convex` (`UnicastAlgorithm.lean`) proves that the
     unrelaxed feasible set `IsUnicastP63Feasible` is not convex over $\mathbb{R}$.
   - **Formalization**: `IsUnicastP63RelaxedFeasible` replaces `C12` with `IsUnitModulusLe`
     ($\lvert v_m^r\rvert^2 + \lvert v_m^t\rvert^2 \le 1$), proved convex in
     `convex_unicastP63RelaxedFeasible` (`UnicastPassiveOptimization.lean`).

## Source & Attribution

- **Title**: *Transmit Power Minimization for STAR-RIS Empowered Symbiotic Radio Communications*
- **Author(s)**: Chao Zhou, Bin Lyu, Youhong Feng, Dinh Thai Hoang
- **Copyright**: Copyright © 2023 Chao Zhou, Bin Lyu, Youhong Feng, Dinh Thai Hoang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.10095 (`arXiv:2304.10095v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Mathematical scope**: All channel/signal models, optimization formulations, semidefinite relaxations, successive convex approximation (SCA) surrogates, closed-form coupled phase/amplitude updates, KKT/rank analysis, and block-coordinate-descent (BCD) penalty-dual-decomposition (PDD) convergence guarantees in Sections II–IV and Appendix A of `arXiv:2304.10095v1` are formalized inside `namespace Papers.arxiv_2304_10095`.
- **Conditioned & amended results**: Several claims in the preprint require corrected directions, relaxations, or explicit regularity assumptions (documented with compiling counterexamples in `## Formalization Notes`):
  - Active beamforming extraction in broadcasting (`broadcast_p2_opt_of_p21_rank_le_one`) assumes `WStar.rank ≤ 1` (`P2.1` can have a unique optimal rank-$2$ solution).
  - Passive SCA subproblems `P3.4` and `P6.3` are convexified via the unit-ball relaxation `IsUnitModulusLe` ($\lvert v_m^r\rvert^2 + \lvert v_m^t\rvert^2 \le 1$) in `IsBroadcastP34RelaxedFeasible` and `IsUnicastP63RelaxedFeasible`.
  - Proposition 3 (`unicast_p51_rank_k_of_kkt`) proves rank-$K$ tightness for the block-pinched optimum `pinchBlockDiag WStar` under explicit KKT stationarity (`IsUnicastP51KKT`) and simple-nullspace regularity ($\mathrm{rank}(I_N - \Pi_k) = N - 1$).
- **Non-theorem content outside formalization**: The big-$O$ interior-point complexity formulas cited in Sections III.D and IV.B (lines 500–502, 685–687) and the Monte Carlo Rician/Rayleigh simulation setup and empirical performance plots in Section V (Figs. 2–9) are outside the mathematical theorem scope.

## Formalization & Notation Notes

- **Block subtraction typo in `D_k` (Section IV.A, line 574)**: The paper prints $\bm{D}_k = \mathrm{BlDiag}(\{\bm{h}_{p,k}\bm{h}_{p,k}^H\}_{i=1}^K) - \bm{h}_{p,k}\bm{h}_{p,k}^H$, subtracting an $N \times N$ matrix from an $NK \times NK$ matrix; by direct comparison with $\bm{R}_k$ on line 576, the formalization (`unicastD`) subtracts the block-embedded matrix $\mathrm{vecOuter}(\mathrm{dpVec}\,h_{p,k}\,k)$.
- **KKT multiplier sum $\bm{\Pi}$ (Appendix A, line 910)**: The printed definition omits the outer sum $\sum_{q=1}^Q$ before $\tilde{\varepsilon}_q^*\overline{\bm{G}}_q$ and places $+$ on $u = 3$ multipliers; `kktPiMatrix` sums over $q \in \mathrm{Fin}\,Q$ and assigns $-$ to the $u = 3$ interference terms matching the corrected epigraph inequality direction in `IsAppendixPAFeasible`.
- **Sign convention at $a_m^t = 0$ (Section III.B.3, lines 455–464)**: `polarSign` takes $+1$ for $x \ge 0$ (`0 ≤ x`), ensuring that $(a_m^r < 0, a_m^t = 0)$ yields $\xi_m = \pi$ and optimal angle $\omega_m = \pi/2$ rather than $0$ (`optAmplitudeAngle`).

## Module Map

| Module | Source Sections | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2304_10095.lean` | Root umbrella | Re-exports all modules below |
| `StarRisChannel.lean` | Sec. II.A | `starRisCoeffVec`, `passiveMatrix`, `IsStarRisFeasible`, `IsUnitModulusSum`, `cascadedVec`, `vecOuter`, `exists_vec_of_posSemidef_rank_le_one`, `bpskMeasure` |
| `SystemModel.lean` | Sec. II.B–II.C | `broadcastPrimaryRate_eq`, `broadcastSecondaryDecodeRate_eq`, `broadcastSecondarySinr`, `unicastPrimaryRate_eq`, `unicastSecondaryDecodeRate_eq`, `unicastSecondarySinr`, `unicastPrimaryRate_fin_one` |
| `CoupledPhaseShift.lean` | Sec. III.B.3, III.C | `pddCoupledObjective_eq`, `errata_eq20_constant_N_ne_M`, `optCoupledPhases`, `coupledInnerObjective_optCoupledPhases_le`, `optCoupledAmplitudes`, `coupledInnerObjective_optCoupledAmplitudes_le`, `alternatingCoupledStep`, `tendsto_coupledInnerObjective_iterate`, `pddOuterStep`, `tendsto_pddPenaltyUpdate_iterate` |
| `BroadcastOptimization.lean` | Sec. III.A, III.B.1, III.D | `IsBroadcastFeasible`, `IsBroadcastSdpFeasible`, `errata_p21_unique_opt_rank_two`, `broadcast_p2_opt_of_p21_rank_le_one`, `exists_tilde_p31_iff_p3`, `convexOn_pddPenaltyTerm`, `broadcastRateSca`, `concaveOn_broadcastRateSca`, `broadcastSecondarySinrSca`, `convex_broadcastP34RelaxedFeasible`, `errata_c12_not_convex`, `bcd_power_tendsto` |
| `UnicastActiveBeamforming.lean` | Sec. IV, IV.A, App. A | `unicastTotalPower`, `IsUnicastFeasible`, `pinchBlockDiag`, `unicastLift`, `IsUnicastP51Feasible`, `convex_isUnicastP51Feasible`, `isUnicastP51Optimal_pinchBlockDiag`, `exists_appendixPA_iff_p51`, `isUnicastQoSFeasible_of_isUnicastP51Feasible_unicastLift` |
| `BroadcastAlgorithm.lean` | Sec. III.C–D, Alg. 1, App. A | `broadcastAlgInit`, `broadcastPddUpdateStep`, `broadcastP34Objective_step_le`, `broadcast_alg1_feasibility_and_power_convergence`, `broadcast_joint_nonvacuity`, `broadcast_alg1_joint_nonvacuity`, `IsAppendixPAPrintedFeasible`, `errata_appendixPA_printed_direction` |
| `UnicastRankK.lean` | Sec. IV.A (Prop. 3), App. A | `kktPiMatrix`, `IsUnicastP51KKT`, `kkt_eigenvalue_dichotomy`, `unicast_p51_rank_k_of_kkt`, `unicast_rank_one_non_blockDiag_of_lift_opt`, `unicast_kkt_joint_nonvacuity`, `errata_prop3_unique_opt_rank_two`, `errata_prop3_exists_non_blockDiag_opt` |
| `UnicastPassiveOptimization.lean` | Sec. IV.B | `IsUnicastP61Feasible`, `exists_tilde_p61_iff_p6`, `unicastRatePassiveSca`, `concaveOn_unicastRatePassiveSca`, `unicastSecDecodePassiveSca`, `concaveOn_unicastSecDecodePassiveSca`, `unicastSecondarySinrPassiveSca`, `concaveOn_unicastSecondarySinrPassiveSca`, `convex_unicastP63RelaxedFeasible`, `unicast_bcd_power_tendsto`, `unicast_p63_joint_nonvacuity` |
| `UnicastAlgorithm.lean` | Sec. III.A, IV, IV.B | `convex_isBroadcastSdpFeasible`, `errata_p63_c12_not_convex`, `unicastP63Objective_step_le`, `unicast_active_sca_step`, `unicast_alg_feasibility_and_power_convergence`, `unicast_alg_joint_nonvacuity` |
