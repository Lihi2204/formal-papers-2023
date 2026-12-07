# Formalization of `arXiv:2306.12644`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical model, distributionally
robust chance-constraint theory, bilevel MPEC reformulation, Bayesian optimization calibration loop,
and variational-inequality / potential-game equilibrium analysis from Yifu Ding and Benjamin Hobbs,
*Joint Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A
Bayesian Optimization Approach* (`arXiv:2306.12644`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero custom or external axioms.

## Formalization Notes

The notes below record algebraic, indexing, and variational-inequality discrepancies observed while
formalizing the compiled source `root.tex` (lines 9–900 before
`\end{document}`, dated `2023-06-21` in `SOURCE_LICENSE.txt`, by Yifu Ding and Benjamin Hobbs).
Note that `%`-commented draft blocks (`Nomenclature` at lines 84–150 and `Appendix C` at lines
853–887) are excluded; because `Nomenclature` is commented out, compiled Roman section numbers
shift by one relative to the prose outline in Section I. All references below therefore include exact
compiled section titles, equation labels, and line numbers in `root.tex`.

Every discrepancy is accompanied by a compiling Lean 4 counterexample on genuine well-posed market
specifications (`IsWellPosedMarket`) and canonical Euclidean/measure-theoretic carriers in
[`Errata.lean`](Papers/arxiv_2306_12644/Errata.lean), [`VariationalGame.lean`](Papers/arxiv_2306_12644/VariationalGame.lean), and
[`PotentialGame.lean`](Papers/arxiv_2306_12644/PotentialGame.lean), together with its sharp amended theorem.

---

### 1. CVaR Wasserstein Dual-Norm Constraint (`convex_constraint_4`)

- **Source location**: `root.tex`, line 339, compiled
  Section III-B ("ISO's optimization for the energy and reserve joint dispatch", referenced as
  Section IV-B in the Section I outline).
- **Note**: Equation `convex_constraint_4` writes `‖Δt s (R_i^{up})^⊤‖ ≤ l_i^u`, bounding
  the norm of the $N_S$-dimensional vector of empirical sample values
  $(\Delta t \sum_t s_{s,t} R_{i,t}^{up})_{s \in \mathcal{S}}$ (`IsCVaRAsWritten` in `Defs.lean`)
  rather than the dual norm `‖Δt R_i^{up}‖_*` of the linear loss coefficient vector in the
  uncertainty variable $\zeta$ (for the $\ell_1$ Wasserstein metric, the dual $\ell_\infty$ norm
  `max_t |Δt R_{i,t}^{up}| ≤ l_i^u`).
  When all empirical samples equal zero (or lie orthogonal to $R_i^{up}$), the sample vector norm
  vanishes (`0 ≤ 0`) for any reserve schedule $R_i^{up}$, allowing `(η_i^u, l_i^u, W_i^u) = (0, 0, 0)`
  to satisfy `IsCVaRAsWritten` while Dirac perturbations inside the radius-$\nu$ Wasserstein ball
  violate both individual DRCC and joint DRJCC reserve limits.
- **Lean counterexample**: `erratum1_cvar_as_written_counterexample` (`Errata.lean`) constructs a
  well-posed market `M` with the paper's Table I parameters (`nu = 0.035`, `dt = 0.5`,
  `rFupMax = 1.5`, `epsJot = 0.2`) and zero historical samples, exhibiting a deterministically
  feasible schedule `(x, c)` satisfying `IsCVaRAsWritten` that fails `IsDRCCCompliant`,
  `IsDRJCCCompliant`, and satisfiability of `IsCVaRRepaired`.
- **Formalization**: `IsCVaRRepaired` (`Defs.lean`) replaces the sample-vector norm with
  `‖WithLp.toLp ⊤ (fun t ↦ M.dt * Rup i t)‖ ≤ c.lU i`. Equivalence with
  `ChanceConstrained.IsDRCVaRFeasible` is proved in `isDRCVaR_iff_isCVaRRepaired` (`RiskChance.lean`),
  and sufficiency for individual DRCC and Bonferroni DRJCC compliance is proved in
  `erratum1_cvar_repaired_sound` (`Errata.lean`).

---

### 2. Bonferroni Summation Indexing and Exploration Upper Bound (`range`, Remark 1)

- **Source location**: `root.tex`, lines 311–318 (`range` and `Remark 1`),
  compiled Section III-B.
- **Discrepancies**:
  1. `Remark 1` states Bonferroni's inequality indexed from `i = 0` to `N_{MG}`
     (`∑_{i=0}^{N_{MG}} ε_i^{ind} ≤ ε^{jot}`), which sums `N_{MG} + 1` terms instead of `N_{MG}`
     terms (`i = 1, ..., N_{MG}`). Under the uniform Bonferroni allocation `ε_i^{ind} = ε^{jot} / N_{MG}`,
     the 0-indexed sum equals `((N_{MG} + 1) / N_{MG}) * ε^{jot} > ε^{jot}` for all `0 < N_{MG}`
     and `0 < ε^{jot}`.
  2. `Remark 1` and equation `range` present `[ε^{jot} / N_{MG}, ε^{jot}]` as a range of valid
     choices for decomposed individual risk levels, describing the upper endpoint
     `ε_i^{ind} = ε^{jot}` as the least conservative choice assuming complete positive correlation.
     Without a correlation assumption verifying full dependence, marginal compliance at
     `ε_i^{ind} = ε^{jot}` does not imply joint compliance `IsDRJCCCompliant`.
- **Lean counterexamples**:
  - `erratum2_zero_indexed_bonferroni_exceeds` (`Errata.lean`) proves `epsJot < ∑ _i : Fin (nMG + 1), epsJot / nMG`
    for all `0 < nMG` and `0 < epsJot`, while the `Fin nMG` sum equals `epsJot`.
  - `erratum2_marginal_drcc_not_joint_counterexample` (`Errata.lean`) constructs a well-posed
    2-microgrid market (`nu = 0`, `epsJot = 0.2`, 5 empirical samples splitting single-microgrid
    violations across distinct samples) where each microgrid satisfies `IsDRCCCompliant` at
    `epsInd_i = epsJot = 0.2` (probability `4/5 = 0.8`), yet joint compliance fails (`3/5 < 0.8`).
- **Formalization**: Summing over `N_{MG}` microgrids (`Fin M.nMG`) with `∑ i, epsInd i ≤ M.epsJot`
  restores joint compliance `IsDRJCCCompliant` (`erratum2_bonferroni_repaired` in `Errata.lean` and
  `isDRJCCCompliant_of_bonferroni` in `RiskChance.lean`).

---

### 3. Lower-Level `(M2)` Objective Sum and Free Shift Variable `η_i^l` (`objective2`, `lower_0`–`lower_4`)

- **Source location**: `root.tex`, lines 353–388 (`objective2` and
  `lower_0`–`lower_4`), compiled Section III-C ("Data-driven bidding strategy
  considering the worst-case reserve performance").
- **Discrepancies**:
  1. Equation `objective2` (line 357) omits the time summation `∑_{t ∈ T}` inside the worst-case
     expectation term `sup_{ℙ ∈ P} 𝔼[Δt ζ R_{i,t}^{up} V_i]`, whereas `lower_0` (line 367) writes
     `sup_{ℙ ∈ P} 𝔼[∑_{t ∈ T} Δt ζ R_{i,t}^{up} V_i]`.
  2. In `lower_0`–`lower_4` (lines 367–386), the auxiliary scalar `η_i^l` enters `lower_1`
     (`W_i^l - Δt s (R_i^{up})^⊤ V_i + η_i^l ≥ 0`) with no occurrence in `lower_0`
     (`ν l_i^l + 1^⊤ W_i^l / N_S`) or any upper bound on `η_i^l`, while `lower_3`–`lower_4`
     bound `l_i^l` against the empirical sample-scaled vector `± Δt s (R_i^{up})^⊤ V_i` rather
     than the dual norm `‖Δt R_i^{up} V_i‖_∞` of the loss coefficient. Raising `η_i^l`
     arbitrarily high allows setting `W_i^l = 0` for any nonzero sample vector (erasing the
     empirical average penalty), and at zero samples `lower_3`–`lower_4` also allow `l_i^l = 0`
     (`IsM2ReformAsWritten`). In dual form (`W`, `eta`, `csc1`, `csc2`), `∑_s μ_i^{dro1} = 0`
     with `μ_i^{dro1} ≥ 0` forces `μ_i^{dro1} = 0` and `μ_i^{dro2} = 1 / N_S > 0`, collapsing
     `W_i^l = 0` at every KKT point.
- **Lean counterexamples**:
  - `erratum3_objective2_missing_sum` (`Errata.lean`): horizon discrepancy over `nT = 2`.
  - `erratum3_dro_as_written_counterexample` and `erratum3_dro_nonzero_samples_erasure`
    (`Errata.lean`): both at zero samples (`lL = 0`, `WL = 0`) and at strictly nonzero samples (`WL = 0`
    and `η_i^l` upward monotonicity), `mgM2ReformObj` strictly underestimates `mgObjComponents`.
  - `m2ReformAsWritten_dual_collapse` and `m2ReformAsWritten_unbounded_etaL` (`BilevelKKT.lean`).
- **Formalization**: Retain the full horizon sum `∑_{t ∈ T}` inside `mgDROPenalty` (`Defs.lean`) and
  drop the redundant epigraph variables `(η_i^l, W_i^l)`, keeping the exact empirical average penalty
  plus `ν l_i^l` subject to `‖Δt R_i^{up} V_i‖_∞ ≤ l_i^l` (`IsM2LinearDRO`, `mgLinearDROObj`).
  Exactness is proved in `mgDROPenalty_eq_lin_dual` (`RiskChance.lean`) and
  `erratum3_linear_dro_repaired` (`Errata.lean`).

---

### 4. `(M3)` KKT Equations, Big-$M$ Integrality, and Linearized Objective (`ps`–`csc8`, `bigm`, `objective3`)

- **Source location**: `root.tex`, lines 420–498, compiled Section III-D
  ("Complementarity model for market equilibrium").
- **Discrepancies**:
  1. **Lower-level KKT equations (`IsMPECKKTAsWritten` vs `IsMPECKKTRepaired`)**:
     - `ps` (line 420) writes `2 Δt m^s P^s` rather than `2 (Δt)^2 m^s P^s` (the derivative of
       `m^s (Δt P^s)^2` with respect to `P^s`).
     - `pex` (line 424) writes `π^e + μ^{pb} = 0` rather than `Δt π^e + μ^{pb} = 0` (matching the
       objective term `Δt π^e P^{ex}`; note also that lines 424 and 434 share duplicate label `pex`).
     - `csc7` (line 473) and `csc8` (line 477) write `μ^{dnpl}` and `μ^{uppl}` instead of the
       reserve duals `μ^{dnrl}` and `μ^{uprl}`.
  2. **Big-$M$ complementarity (`bigm`, line 484)**: omits the binary integrality condition
     `U ∈ {0, 1}`, allowing fractional values such as `U = 1/2` to satisfy the four linear
     inequalities with strictly positive `(a, b) = (1, 1)`.
  3. **Linearized MPEC objective (`objective3`, lines 493–495)**: places the time-independent DRO
     expression `(ν l_i^l + 1^⊤ W_i^l / N_S)` inside `∑_{t ∈ T}` (replicating it `N_T` times);
     writes `m_i^s (Δt P^s)^2` instead of `2 m_i^s (Δt P^s)^2`; flips the sign of `μ^{pb} P^{nl}`
     from `+` to `-`; and multiplies the dual terms `μ^{pb} P^{nl}`, `μ^{uppl} \overline{P^s}`,
     and `μ^{dnpl} \underline{P^s}` by `Δt` (line 495 also writes `P_{t,i}^l` for `P_{i,t}^{nl}`,
     and line 502 writes `R^{ex}` for `P^{ex}`).
- **Lean counterexamples**: `erratum4_kkt_as_written_fails_at_opt`,
  `erratum4_kkt_as_written_holds_at_subopt`, `erratum4_bigM_as_written_counterexample`,
  `erratum4_mpec_objective_as_written_counterexample`, and
  `erratum4_mpec_objective_nT2_dro_replication` (`Errata.lean`).
- **Adjusted formulations**: `IsMPECKKTRepaired` (and `IsMPECLinearDROKKT`), `bigMExact` (adding
  `Optimization.IsBinary u`), and `mpecObjectiveRepaired` (and `mpecLinearDROObjective`), proved
  exact in `erratum4_kkt_repaired_exact`, `erratum4_bigM_exact_repaired` (`Errata.lean`), and
  `isoObjective_eq_mpecObjectiveRepaired_of_isMPECFeasibleRepaired` (`BilevelKKT.lean`).

---

### 5. Out-of-Sample Index Count (`empirical_violation`) and Expected Improvement (`out_of_sample`)

- **Source location**: `root.tex`, lines 557–571 (`empirical_violation` and
  `out_of_sample`), compiled Section IV-B and IV-C (referenced as Section V-B/C in prose).
- **Discrepancies**:
  1. Equation `empirical_violation` (line 557) sums from `s = 0` to `N_{OS}` (`N_{OS} + 1` terms)
     while dividing by `N_{OS}`, which produces `(N_{OS} + 1) / N_{OS} > 1` (`151/150` when
     `N_{OS} = 150`) if every trial violates `rFupMax`.
  2. Equation `out_of_sample` (line 566) places the positive-part operator `[·]^+` outside the
     expectation, `𝔼[H' - H(ε_m)]^+ = max (H' - μ) 0`, rather than inside (`𝔼[[H' - H(ε_m)]^+]`),
     and line 570 asserts that this quantity is strictly greater than zero. Whenever `0 < std`,
     putting `[·]^+` outside strictly underestimates true Expected Improvement by Jensen's
     inequality and vanishes (`0`) whenever `H' ≤ μ` (in particular at `μ = H'`), whereas true
     Expected Improvement equals `std / √(2π) > 0`.
- **Lean counterexamples**: `erratum5_empirical_violation_gt_one_general`,
  `erratum5_empirical_violation_gt_one_150`, `expectedImprovementAsWritten_eq`,
  `expectedImprovementAsWritten_lt_boExpectedImprovement`, and
  `erratum5_expected_improvement_at_incumbent` (`Errata.lean`).
- **Adjusted formulations**: `empiricalJointViolationRate` averages over `Fin nOS` (`≤ 1` by
  `empiricalJointViolationRate_le_one`), and `boExpectedImprovement` places `max (hBest - ·) 0`
  inside the Gaussian integral (`boExpectedImprovement_pos_of_pos` in `BayesianOpt.lean`).

---

### 6. Appendix A Jacobian, Uniqueness Claim, and Potential Line Integral (`game_map`, eq. (50), eq. (51) / `objective3`)

- **Source location**: `root.tex`, lines 776–848 (compiled Section VIII,
  "Appendix A: Proofs for the existence and uniqueness of game solution",
  unlabeled Jacobian display eq. `(50)` at lines 812–829, and `objective3` / eq. `(51)` at
  lines 834–842).
- **Discrepancies**:
  1. **Jacobian indefiniteness**: Equation `(50)` (`appAAsWrittenJacobian`) omits one factor of
     `Δt` on the quadratic diagonal entries (`2 m_k^g Δt` and `2 m_i^s Δt` instead of
     `2 m_k^g (Δt)^2` and `2 m_i^s (Δt)^2`) and makes the off-diagonal price-quantity blocks
     symmetric (`[0, Δt; Δt, 0]` on `(π^r, R^{up})` and `[0, -Δt; -Δt, 0]` on `(π^e, P^{ex})`)
     instead of skew-symmetric (`[0, Δt; -Δt, 0]` and `[0, -Δt; Δt, 0]` in `dispatchGameMatrix`).
     Because the off-diagonal blocks are symmetric with zero diagonal entries on prices and
     reserves, `appAAsWrittenJacobian` is symmetric yet indefinite for every `0 < Δt`, failing
     operator monotonicity and potential convexity.
  2. **Non-uniqueness of the full coupled game**: Even with the true Jacobian `dispatchGameMatrix`,
     all diagonal entries on `(R^g, π^r, R^{up}, π^e, P^{ex}, l^l)` vanish, so `coupledGameMap`
     is monotone (`isMonotoneOperatorOn_coupledGameMap`) but not strictly monotone
     (`not_isStrictlyMonotoneOperatorOn_coupledGameMap`). Whenever two thermal generators share the
     same reserve cost `genCostRes`, distinct reserve allocations `R^g` yield distinct solutions to
     both `VI(K, coupledGameMap)` and `min thetaRepaired`. Uniqueness does hold strictly for the
     physical dispatch vector `(P^g, P^s)` given `(R^g, R^{up})` when `0 < m_k^g, 0 < m_i^s, 0 < Δt`.
  3. **Line integral and potential formula**: Equation `(51)` (lines 834–842)
     writes reversed limits `∫_1^0` (negating the integral,
     `thetaIntegralAsWritten_eq_neg_thetaRepaired`), halves linear reserve terms
     (`(1/2) Δt m^{gr} R^g` and `(1/2) Δt m^{mgr} R^{up}`, whereas integrating a constant gradient
     `b` over `[0, 1]` yields coefficient `1`), and drops the empirical sample expectation while
     replicating `(ν l_i^l + 1^⊤ W_i^l / N_S)` across `∑_{t ∈ T}`.
- **Lean counterexamples & sharp theorems**:
  - `erratum6_jacobian_symm_not_posSemidef`,
    `erratum6_gameMap_not_monotone_and_potential_nonconvex`,
    `erratum6_vi_nonuniqueness_on_compact_convex_box`,
    `erratum6_line_integral_zero_one`, `erratum6_line_integral_one_zero_neg`,
    `erratum6_line_integral_linear_factor_error`, `erratum6_appendix_potential_discrepancy`
    (`Errata.lean`).
  - `symmPart_dispatchGameMatrix`, `isMonotoneOperatorOn_coupledGameMap`,
    `not_isStrictlyMonotoneOperatorOn_coupledGameMap`, `not_isMonotoneOperatorOn_appAAsWrittenJacobian`,
    `exists_isVariationalInequalitySol_coupledGameBox` (`VariationalGame.lean`).
  - `existsUnique_isVariationalInequalitySol_dispatchQuad`, `thetaIntegralRepaired_eq_thetaRepaired`,
    `coupledGameIntegral_eq_thetaRepaired`, `thetaIntegralAsWritten_eq_neg_thetaRepaired`,
    `exists_nonunique_coupledGame_and_thetaRepaired_witness` (`PotentialGame.lean`).

## Source & Attribution

- **Title**: *Joint Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A Bayesian Optimization Approach*
- **Author(s)**: Yifu Ding, Benjamin Hobbs
- **Copyright**: Copyright © 2023 Yifu Ding, Benjamin Hobbs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.12644 (`arXiv:2306.12644v3`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Compiled source**: `root.tex`, active text before `\end{document}`
  (lines 9–900; dated `2023-06-21` in `SOURCE_LICENSE.txt`). Because the draft `Nomenclature`
  section (lines 84–150) and `Appendix C` (lines 853–887) are `%`-commented out in `root.tex`, they
  are excluded, and compiled Roman section numbers shift by one relative to the outline at the end
  of Section I (`Model formulation` is compiled Section III and referenced as Section IV in prose).
  Citations below specify compiled section titles and exact `root.tex` equation identifiers.
- **Included theory**: All analytical definitions and mathematical claims covering the empirical
  1-Wasserstein ambiguity ball, upper-level ISO dispatch `(M1)`, DRJCC/DRCC reserve compliance,
  Bonferroni bounds, dual-norm CVaR equivalence, lower-level microgrid two-stage DRO `(M2)`, exact
  linear-DRO duality and convexity/strong convexity, single-level MPEC `(M3)` KKT conditions,
  Big-$M$ complementarity, objective linearization, Bayesian optimization outer loop (empirical
  violation rate, evaluation loss, Gaussian process surrogate conditioning and hyperparameter
  posterior, Expected Improvement acquisition calculus and optimizer existence, finite-step
  incumbent monotonicity, and discrete grid-search spacing), variational-inequality and
  coupled-constraint generalized Nash / potential-game analysis, non-degenerate 3-bus market
  witnesses, and formal counterexamples/repairs for compiled statement discrepancies.
- **Outside formalization scope**: The Python (`CVXPY`/`scikit-optimize`) empirical experiments,
  historical CAISO solar forecast error / UK Power Networks / IEEE 30-bus numerical datasets
  (`Table I`, `Table II`, numerical runtime benchmarks in compiled Sections V–VI), and external
  plot images (`image/*.png`, which are absent from the staged TeX archive) are not executed or
  formalized; instead, joint satisfiability of the full constraint, KKT, game, and Bayesian
  optimization predicates is verified analytically on the non-degenerate 3-bus, 2-microgrid witness
  `threeBusMarket` (`CaseWitnesses.lean`).

## Module Map (`namespace Papers.arxiv_2306_12644`)

| Module | Compiled source coverage (`root.tex`) | Principal formal contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2306_12644/Defs.lean) | Section III (`Model formulation`, A–D) & Section IV (`evaluated_function`, `empirical_violation`) | `MarketSpec`, `IsWellPosedMarket`, `ambiguitySet`, `(M1)`–`(M3)` predicates, as-written & repaired KKT/CVaR/Big-$M$/objective definitions |
| [`RiskChance.lean`](Papers/arxiv_2306_12644/RiskChance.lean) | Section III-A–C (`ambiguity set_2`, `DRJCC`, `DRCC`, `range`, Remark 1, `convex_constraint_1`–`4`, `objective2`, `lower_0`–`4`) | Wasserstein ball properties, Bonferroni bounds, exact dual-norm CVaR equivalence (`isDRCVaR_iff_isCVaRRepaired`), exact linear-DRO penalty duality (`mgDROPenalty_eq_lin_dual`, `isLeast_mgLinearDROObj`) |
| [`BilevelKKT.lean`](Papers/arxiv_2306_12644/BilevelKKT.lean) | Section III-C–D (`lower_0`–`4`, `ps`–`csc8`, `bigm`, `objective3`) | Collapse of free-`η_i^l` DRO formulation, `StrongConvexOn` in `P^s`, QP & `ParamProgram` strong duality, `IsMPECLinearDROKKT` characterization, `bigMExact` equivalence, exact MPEC objective linearization |
| [`BayesianOpt.lean`](Papers/arxiv_2306_12644/BayesianOpt.lean) | Section IV (Algorithm 1, `gpr`, `evaluated_function`, `empirical_violation`, `out_of_sample`, `new_sample_point`) & Section VI-B/D | `empiricalJointViolationRate` (`≤ 1`), `boEvalFun`, GP predictive mean/covariance/variance and hyperparameter posterior, `boExpectedImprovement` integral & monotonicity, `exists_gpSurrogate_boAcquisitionMaximizer`, `boRecordSample` monotonicity, `boGridPoint` spacing |
| [`VariationalGame.lean`](Papers/arxiv_2306_12644/VariationalGame.lean) | Section III (`M1`–`M3`), Section IV (`Remark 2`), Section VIII / Appendix A (`upper`, `discrete_points`, `game_map`, eq. `(50)`) | `DispatchVar`/`CoupledGameVar` Euclidean carriers, closed convex & compact boxes (both without and with `IsCVaRRepaired`: `dispatchCVaRFeasibleSet`, `coupledGameCVaRBoxFeasibleSet`), skew-symmetric `dispatchGameMatrix`, coupled-game operator monotonicity, Hartman–Stampacchia VI existence, `appAAsWrittenJacobian` indefiniteness |
| [`PotentialGame.lean`](Papers/arxiv_2306_12644/PotentialGame.lean) | Section III (`M1`–`M3`), Section IV (`Remark 2`), Section VIII / Appendix A (eq. `(51)` / `objective3`) | Physical dispatch strong monotonicity and VI/QP uniqueness (`existsUnique_isVariationalInequalitySol_dispatchQuad`), exact potential game Nash equilibrium, coupled-constraint Generalized Nash Equilibria (`IsGeneralizedNashEquilibriumOn`, `coupledGamePayoff`, `coupledDispatchPayoff`), line-integral identities (`coupledGameIntegral_eq_thetaRepaired`), reserve non-uniqueness (`exists_nonunique_coupledGame_and_thetaRepaired_witness`) |
| [`CaseWitnesses.lean`](Papers/arxiv_2306_12644/CaseWitnesses.lean) | Section III–VI joint model verification | Concrete non-degenerate 3-bus, 2-microgrid market `threeBusMarket` jointly certifying `(M1)`, repaired `(M2)` & `(M3)`, `ParamProgram` strong duality, Big-$M$, VI/QP/GNE/potential equilibria (including CVaR-constrained boxes `cvarBox_and_coupledGNE_threeBus`), and `threeBusBOState` Bayesian optimization steps |
| [`Errata.lean`](Papers/arxiv_2306_12644/Errata.lean) | Discrepancies across Sections III, IV, VIII (Appendix A) | Lean counterexamples on well-posed `MarketSpec` and Euclidean spaces paired with sharp amended theorems (documented in `## Formalization Notes`) |

## Key Formal Results

- **Chance constraints & Wasserstein DRO duality (`RiskChance.lean`)**: Under `0 < M.nS` and `0 ≤ M.nu`, the repaired `ℓ∞` dual-norm CVaR system `IsCVaRRepaired` is equivalent to `ChanceConstrained.IsDRCVaRFeasible` (`isDRCVaR_iff_isCVaRRepaired`) and implies both marginal DRCC compliance (`isDRCCCompliant_of_isCVaRRepaired`) and, under Bonferroni summation, joint compliance `IsDRJCCCompliant` (`isDRJCCCompliant_of_isCVaRRepaired_bonferroni`). For the lower level `(M2)`, strong 1-Wasserstein duality yields `mgDROPenalty_eq_lin_dual` and attains the minimum linear-DRO objective (`isLeast_mgLinearDROObj`).
- **Bilevel strong duality & MPEC linearization (`BilevelKKT.lean`)**: `mgLinearDROObj` is strictly and strongly convex in `P^s` with modulus `2 * M.mgCostquad i * M.dt ^ 2` (`strongConvexOn_mgLinearDRO_eliminated_Ps`), KKT feasibility `IsMPECLinearDROKKT` characterizes global `(M2)` optimality (`isLinearDROPrimalOpt_iff_exists_isMPECLinearDROKKT`) and all five `ParamProgram` strong-duality projections (`isStrongDual_mgLinearDROParamProgram_of_isMPECLinearDROKKT`), `bigMExact` characterizes `IsCompPair` (`isCompPair_iff_exists_bigMExact`), and `isoObjective` equals both `mpecLinearDROObjective` and `mpecObjectiveRepaired` on feasible MPEC points.
- **Bayesian optimization (`BayesianOpt.lean`)**: Establishes `empiricalJointViolationRate ≤ 1`, closed-form Gaussian process posterior conditioning (`boPredMean_obs_eq`, `boPredVar_obs_eq_zero`, `boPredVar_pos_of_posDef`), Expected Improvement monotonicity and positivity for `0 < std` (`boExpectedImprovement_pos_of_pos`), global acquisition maximizer existence on the compact box `boExplorationBox` (`exists_gpSurrogate_boAcquisitionMaximizer`), one-step incumbent loss monotonicity (`boRecordSample_bestLoss_le`), and strict monotonicity/endpoint containment of `boGridPoint`.
- **Variational inequality, coupled-constraint GNE, & potential game (`VariationalGame.lean`, `PotentialGame.lean`)**: Proves `symmPart_dispatchGameMatrix`, positive semidefinite monotonicity of `coupledGameMap` (`isMonotoneOperatorOn_coupledGameMap`), Hartman–Stampacchia equilibrium existence on compact CVaR-constrained boxes (`exists_isVariationalInequalitySol_coupledGameCVaRBox`, whose points satisfy `IsISOFeasible` and `IsDRJCCCompliant`), unique physical dispatch `(P^g, P^s)` (`existsUnique_isVariationalInequalitySol_dispatchQuad`), coupled-constraint Generalized Nash Equilibrium existence for both the full Stackelberg/GNEP game (`exists_isGeneralizedNashEquilibriumOn_coupledGameCVaRBox`) and the primal potential game (`exists_isGeneralizedNashEquilibriumOn_coupledDispatchCVaRBox`), and exact line-integral equivalence `coupledGameIntegral_eq_thetaRepaired`.
- **Discrepancy witnesses & non-degeneracy (`Errata.lean`, `CaseWitnesses.lean`)**: Documents six groups of algebraic/formulation discrepancies in compiled equations and Appendix A, pairing each with a compiling counterexample on genuine well-posed market specifications and a sharp amended theorem, while jointly witnessing the entire repaired framework (including `cvarBox_and_coupledGNE_threeBus`) on `threeBusMarket`.
