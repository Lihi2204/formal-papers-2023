# Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power Supply in an Indoor Space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenneth M. Mayer, Laura Cottatellucci, and Robert Schober, *"Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power Supply in an Indoor Space"* (`arXiv:2307.02076v2`, IEEE Open Journal of the Communications Society, 2024).

All definitions, lemmas, observations, propositions, corollaries, discretisation formulations, convergence results, exact benchmark optimality theorems, channel definitions, and errata counterexamples and repairs are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero external megatheorems, and zero open-conjecture axioms.

## Source & Attribution

- **Title**: *Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power Supply in an Indoor Space*
- **Author(s)**: Kenneth M. Mayer, Laura Cottatellucci, Robert Schober
- **Copyright**: Copyright © 2023 Kenneth M. Mayer, Laura Cottatellucci, Robert Schober (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.02076 (`arXiv:2307.02076v2`); DOI: https://doi.org/10.1109/OJCOMS.2024.3407861; arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalized Content

This formalization covers all analytical results in `arXiv:2307.02076v2` (Sections II–V and Appendices A–G), including repaired formulations and concrete counterexamples for the analytical discrepancies documented in [Formalization Notes](#formalization-notes):

1. **System Model (`SystemModel.lean`)**:
   - Three-dimensional cuboid room (`CuboidRoom`), horizontal cross-section `CuboidRoom.floorBox`, 2D ceiling transmit aperture `TransmitRectangle`, and 1D continuous linear transmit segment `LineSegmentAperture`.
   - Distance `txRxDist`, free-space line-of-sight (LoS) complex baseband channel `losChannel`, squared normalized gain `channelGainSq` (`f_{xyz}`), floor kernel `floorKernel` (`f_{xz}`), real-analyticity (`analyticOnNhd_floorKernel`), and vertical monotonicity (`floorKernel_le_channelGainSq`, `rxPower_floor_le_rxPower`, `rxPower_floor_lt_rxPower`).
   - Transmit power distribution space `PowerDist` modeled as `MeasureTheory.ProbabilityMeasure` under weak convergence (repairing the preprint's `L²` density model), expected received power `rxPower` (`Φ_P`), weak continuity (`continuous_rxPower`), convex combinations (`convexComb`), Dirac atoms (`diracDist`), and compactness and convexity (`omega_compact_and_convex`, repairing Lemma 1).
   - Non-vacuity `2m × 2m × 2m` sample environment (`sampleRoom`, `sampleAperture`, `sampleLineSegment`, `sampleRxGrid`).

2. **Max-Min Optimization and First-Order Conditions (`Optimization.lean`)**:
   - Worst-case floor and room received power (`worstFloorPower`, `worstRoomPower`), reduction to the floor plane `y = L_y` (`worstRoomPower_eq_worstFloorPower`, `critical_height_eq_Ly`, Key Observation 1), attainment and positivity of `optimalPowerValue` (`exists_optimal_power_dist`, `optimalPowerValue_pos`).
   - Epigraph feasibility `IsEpigraphFeasible` and equivalence (`epigraph_optimal_iff`), critical receiver set `criticalSet`, weighted average kernel `fBar`/`fBarC`, Lagrangian objective `lagrangianObj` (`J(P)`), weak continuity (`continuous_lagrangianObj`), normalized nonnegative saddle-point multiplier existence via Sion's minimax theorem (`exists_saddle_multiplier`), and complementary slackness (`complementary_slackness_of_saddle`, repairing Lemma 2).
   - One-sided directional Gâteaux derivative `HasGateauxDerivOmega` (`hasGateauxDerivOmega_lagrangian`), Proposition 1 (`prop1_lagrangian_iff`, `prop1_necessity_of_optimal`, `prop1_sufficiency_of_feasible`), transmit support `txSupport`, Corollary 1 (`cor1_lagrangian_iff`, `cor1_necessity_of_optimal`, `cor1_sufficiency_of_feasible`), and existence of `x`/`z`-reflection-symmetric optimal distributions under receiver-lattice symmetry (`exists_symmetric_optimal_power_dist`, repairing the universal symmetry claim).

3. **Optimal Support Structure (`SupportStructure.lean`)**:
   - Real-analyticity (`analyticOnNhd_fBar`, `analyticOnNhd_fBar_lineSegment`), strict positivity (`fBar_pos`), asymptotic quadratic decay (`exists_fBar_lineSegment_lt`, `exists_fBar_lt`), and unconditional non-constancy (`not_constOn_fBar_lineSegment`).
   - Proposition 2: nowhere-density of the 2D optimal support both in `ℝ × ℝ` and in `tx.carrier` (`isNowhereDense_setOf_fBar_eq`, `isNowhereDense_txSupport_of_optimal`, `isNowhereDense_carrier_txSupport_of_optimal`, `not_dense_inter_open_txSupport`).
   - Proposition 3: 2D Lebesgue measure zero of the optimal support (`finite_inter_setOf_analytic_eq_zero_of_isCompact`, `volume_setOf_analytic_eq_zero_real`, `volume_setOf_analytic_eq_zero_prod`, `volume_txSupport_eq_zero_of_optimal`).
   - Proposition 4: 1D max-min optimization (`worstFloorPower1D`, `optimalPowerValue1D`, `exists_optimal_power_dist_1D`, `exists_saddle_multiplier_1D`, `cor1_necessity_of_optimal_1D`) and finiteness of the optimal 1D transmit support (`finite_paramSupport1D_of_optimal`, `finite_txSupport1D_of_optimal`, `finite_support_map_toCarrier_of_optimal`).
   - Non-vacuity instantiations on `sampleAperture`, `sampleLineSegment`, and `sampleRxGrid` (`exists_sample_optimal_2D_support_nowhereDense_and_null`, `exists_sample_optimal_1D_support_finite`).

4. **System Discretisation, Convergence, Benchmarks, and Sensitivity (`Discretisation.lean`)**:
   - Discrete distributions (`discreteDist`), epigraph problem (`IsDiscreteEpigraphFeasible`, `discreteOptimalValue`, `exists_discrete_optimal`, `discrete_epigraph_optimal_iff`), and continuous upper bound (`discreteOptimalValue_le_optimalPowerValue`).
   - Uniform `(N + 1)²` 2D and `(N + 1)` 1D midpoint sampling grids (`uniformGrid2D`, `uniformGrid1DPoints`), convergence of discrete optimal values to continuous optimal values (`tendsto_discreteOptimalValue`, `tendsto_discreteOptimalValue_uniformGrid1D`), and vanishing consecutive relative objective differences (`tendsto_discreteRelativeDiff_uniformGrid2D`, `tendsto_discreteRelativeDiff_uniformGrid1D`).
   - Benchmark and suboptimal schemes `M-FF` (`mFFDist`), `M-UNI` (`mUniDist`), and `M-S75` (`mS75Threshold`, `mS75Dist`), pruning loss bounds (`worstFloorPower_prunedDist_ge`, `worstFloorPower_prunedDist_le_optimal`), and exact optimality of `M-FF` (`m = 1/(6s²)` and `m = 1/6` at `L_y = 2`) for `1/1` square rooms with four-corner floor lattices (`unitAspectRatio_mFF_optimal_of_corners`, `unitAspectRatio_mFF_optimal`, `twoMeterCube_mFF_optimal`, `sampleRoom_mFF_optimal`).
   - Rician fading channel (`ricianChannel`, `norm_sq_ricianChannel_zero`) and spatial correlation matrix (`spatialCorrelationMatrix`, symmetry, diagonal `1`, and entry bound `|R_{ij}| ≤ 1`).

5. **Errata Counterexamples (`Errata.lean`)**:
   - Concrete counterexamples under standard Lean axioms for the seven analytical statement discrepancies in the preprint (including `errata_asymmetric_optimal_dist`, showing an asymmetric optimal distribution on a reflection-symmetric room and receiver lattice; see [Formalization Notes](#formalization-notes)).

### Mathematical vs. Empirical / Open Simulation Content

- **Open 2D finiteness conjecture (Section IV-C, `Text/System_Discretisation.tex:9`)**: The preprint conjectures—motivated by Propositions 2–3 and CVXPY simulations—that a finite set of transmit antennas is optimal in the 2D ceiling problem as well. This remains an unproved conjecture in the source paper; no conjecture axiom is assumed in the formalization.
- **Numerical simulations and plots**: Tables I–III, Figs. 2–5, CVXPY interior-point simulation outputs (`N + 1 = 81`), and empirical Monte Carlo Rician fading averages (100 realizations at `κ = 10`) are empirical numerical results from Section IV–V rather than deductive proofs; the formalization covers the mathematical definitions, exact `1/1` analytical optimality (`M-OPT = M-FF`), convergence guarantees as `N → ∞`, pruning bounds, and channel/correlation definitions underlying them.

## Verification

All declarations live strictly inside `namespace Papers.arxiv_2307_02076` and compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2307_02076
lake exe axioms --module Papers.arxiv_2307_02076
```

## Formalization Notes

This section records the analytical statement discrepancies encountered while formalizing Kenneth M. Mayer, Laura Cottatellucci, and Robert Schober, *"Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power Supply in an Indoor Space"* (`arXiv:2307.02076v2`), together with concrete Lean 4 counterexamples in [Errata.lean](Papers/arxiv_2307_02076/Errata.lean) (proved under standard Lean axioms) and the corresponding repaired formulations in [SystemModel.lean](Papers/arxiv_2307_02076/SystemModel.lean), [Optimization.lean](Papers/arxiv_2307_02076/Optimization.lean), and [SupportStructure.lean](Papers/arxiv_2307_02076/SupportStructure.lean).

---

### 1. Space of Transmit Power Distributions `Ω ⊂ L²` and Weak `L²` Compactness

- **Source reference**: Section III-A, Lemma 1 (`Text/Methods.tex:13-18`) and Appendix A (`Text/Appendix.tex:3-20`), `arXiv:2307.02076v2`.
- **Source statement**: Section III-A (`Text/Methods.tex:13-14`) states that because `p(a_x, a_z) ≥ 0` satisfies `∬ p = 1`, "`P(a_x, a_z)` is bounded by one and thus is square-integrable", placing `Ω ⊂ L²(X_a × Z_a)`. Lemma 1 (`Text/Methods.tex:16-18`) and Appendix A (`Text/Appendix.tex:17-20`) infer that `Ω` is weakly compact in the weak topology of the Hilbert space `L²(X_a × Z_a)`.
- **Discrepancy**:
  1. Nonnegative measurable functions with integral `1` on a bounded rectangle need not be pointwise bounded by `1`, and their `L²` norms can diverge to `+∞`, so the set of normalized nonnegative `L²` densities is unbounded in `L²` (hence not weakly compact in `L²`).
  2. Moreover, the paper's optimal distributions are typically finite discrete sums of Dirac point masses (such as `M-FF` concentrating all power at `(0, 0)`), which are singular with respect to 2D Lebesgue measure and therefore cannot be represented as densities in `L²(X_a × Z_a)`.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2307_02076.errata_l2_density_unbounded`, `errata_l2_density_unbounded_on_aperture`, `errata_l2_density_unbounded_sampleAperture`: construct explicit nonnegative probability densities `errataDensity n` supported inside `[-1, 1]²` (and inside any aperture `tx.carrier`) with integral `1` and `L²`-squared norm `((n + 1)² / 4) → ∞`.
  - `Papers.arxiv_2307_02076.errata_dirac_not_abs_cont`: proves that `Measure.dirac (0, 0)` is not absolutely continuous with respect to 2D Lebesgue measure.
- **Repair (`SystemModel.lean`)**: `PowerDist tx.carrier` models `Ω` as `MeasureTheory.ProbabilityMeasure ↥tx.carrier` equipped with the topology of weak convergence of probability measures (`Prokhorov` compactness), and `omega_compact_and_convex` proves compactness and convexity of `PowerDist`.

---

### 2. Missing Multiplier Normalization in the Joint Lagrangian Maximization (Lemma 2)

- **Source reference**: Section III-B, Lemma 2 (`Text/Methods.tex:50-65`) and Appendix B (`Text/Appendix.tex:22-56`), `arXiv:2307.02076v2`.
- **Source statement**: Lemma 2 states equivalence of the max-min problem with maximizing `J(P) = o - ∑_{R_crit} (o - Φ_P{f_{xz}}) λ_{xz}` jointly over `o ∈ ℝ`, `P ∈ Ω`, and `λ_{xz} > 0` without constraining the sum of the dual multipliers.
- **Discrepancy**: Collecting terms in `o` gives
  $$o - \sum_{r \in \mathcal{R}_{\mathrm{crit}}} (o - \Phi_P\{f_r\}) \lambda_r = \left(1 - \sum_{r \in \mathcal{R}_{\mathrm{crit}}} \lambda_r\right) o + \sum_{r \in \mathcal{R}_{\mathrm{crit}}} \lambda_r \Phi_P\{f_r\}.$$
  Whenever `∑_{r ∈ R_crit} λ_r ≠ 1`, unconstrained maximization over `o ∈ ℝ` is unbounded above (`+∞`).
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2307_02076.errata_lagrangian_joint_max_unbounded` proves that for every room, aperture, finite critical set `rcrit`, distribution `P`, multiplier function `lam` with `∑ r ∈ rcrit, lam r ≠ 1`, and threshold `M : ℝ`, there exists `o : ℝ` exceeding `M`.
- **Repair (`Optimization.lean`)**: `exists_saddle_multiplier` establishes dual multipliers satisfying `0 ≤ lam r` and the normalization `∑ r ∈ criticalSet ..., lam r = 1` via Sion's minimax theorem, yielding `∑ r, lam r * Φ_P{f_r} ≤ m` with equality at `P*`.

---

### 3. Strict Positivity of Dual Multipliers at All Critical Receiver Positions (Lemma 2)

- **Source reference**: Section III-B, Lemma 2 (`Text/Methods.tex:60`) and Appendix B (`Text/Appendix.tex:55`), `arXiv:2307.02076v2`.
- **Source statement**: Lemma 2 defines `Λ` as the set of strictly positive variables `λ_{xz} > 0` for all `(x, y, z) ∈ R_crit`, where `R_crit` is the set of critical receiver positions attaining the minimum received power `m` under `P*`.
- **Discrepancy**: Complementary slackness for the epigraph constraints implies `λ_{xz} = 0` for non-critical positions (`m < Φ_{P*}{f_{xz}}`), which means `{r : λ_r > 0} ⊆ R_crit`, not the reverse inclusion: a critical receiver in `R_crit` can still be forced to carry `λ_r = 0` in every valid nonnegative multiplier vector satisfying `fBar ≤ m` on the transmit aperture.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2307_02076.errata_critical_receiver_zero_multiplier` exhibits `room3 = 12m × 100m × 12m`, `tx3 = [-1, 1]²`, and `rxGrid3 = {(-5, 0), (5, 0), (3, 4)}`. At `P* = δ_{(0,0)}`, all three receivers are equidistant from `(0, 0)` and achieve the exact max-min optimum `1 / 10025`, so all three belong to `R_crit`; yet every nonnegative multiplier vector `lam` with `0 < ∑ r ∈ rxGrid3, lam r` and `fBar ≤ 1 / 10025` on `tx3.carrier` must satisfy `lam (3, 4) = 0`.
- **Repair (`Optimization.lean`)**: `exists_saddle_multiplier` and `complementary_slackness_of_saddle` state nonnegativity `0 ≤ lam r` on `criticalSet` (and `lam r = 0` outside `criticalSet`), without asserting strict positivity on all of `criticalSet`.

---

### 4. Sufficiency in Proposition 1 and Corollary 1 Without Primal Feasibility

- **Source reference**: Section III-C, Proposition 1 (`Text/Methods.tex:84-113`), Corollary 1 (`Text/Methods.tex:129-135`), and Appendices C–D (`Text/Appendix.tex:86,140-141`), `arXiv:2307.02076v2`.
- **Source statement**: Proposition 1 and Corollary 1 characterize optimality of a distribution `P*` via `∬ f̄ dP ≤ m` for all `P ∈ Ω` with equality at `P*` (equivalently `f̄ ≤ m` on `X_a × Z_a` and `f̄ = m` on `E(P*)`).
- **Discrepancy**: Because the Lagrangian linearizes the multiple receiver constraints `m ≤ Φ_P{f_r}` using a fixed dual weight vector `λ`, maximizing `∫ f̄ dP` at fixed `λ` and `m` is necessary for max-min optimality and is equivalent to maximizing the fixed-multiplier Lagrangian `J_λ`, **but** is not sufficient for max-min optimality (or feasibility at level `m`) unless primal feasibility `∀ r ∈ rxGrid, m ≤ Φ_P{f_r}` also holds.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2307_02076.errata_corollary_insufficient_without_feasibility` constructs `room2 = 6m × 1m × 2m`, `tx2 = [-1, 1]²`, `rxGrid2 = {(-2, 0), (2, 0)}`, and multipliers `lam2 = 1/2`. The optimal max-min value is `m2 = 3/10` (attained by `P_opt = ½ δ_{(-1,0)} + ½ δ_{(1,0)}`), while the asymmetric distribution `P_bad = δ_{(1,0)}` satisfies `fBar2 ≤ 3/10` everywhere on `tx2.carrier`, `fBar2 (1, 0) = 3/10`, `rxPower P fBar2C ≤ 3/10` for all `P`, and `rxPower P_bad fBar2C = 3/10`, yet yields only `1/10 < 3/10` at receiver `(-2, 0)`.
- **Repair (`Optimization.lean`)**: Separate fixed-multiplier Lagrangian equivalence (`prop1_lagrangian_iff`, `cor1_lagrangian_iff`), max-min necessity (`prop1_necessity_of_optimal`, `cor1_necessity_of_optimal`), and max-min sufficiency with explicit primal epigraph feasibility `IsEpigraphFeasible tx rxGrid m Pstar` (`prop1_sufficiency_of_feasible`, `cor1_sufficiency_of_feasible`).

---

### 5. Non-Constancy Argument via Partial Derivative Vanishing (Appendix E)

- **Source reference**: Appendix E (`Text/Appendix.tex:181-197`), `arXiv:2307.02076v2`.
- **Source statement**: To show `f̄` is non-constant, Appendix E computes `∂f̄(a_x, a_z)/∂a_x` at `a_z = 0` and states that this sum "is only zero for `x = a_x` and non-zero otherwise."
- **Discrepancy**: When `R_crit` contains more than one critical receiver, terms proportional to `(x - a_x)` can have opposite signs and cancel at points `a_x` that differ from every critical receiver's `x`-coordinate.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2307_02076.errata_fBar2_deriv_zero_away_from_rx` proves on `room2`, `tx2`, and `rxGrid2 = {(-2, 0), (2, 0)}` with `lam2 = 1/2` that `(0, 0) ∈ tx2.carrier`, `r.1 ≠ 0` for every `r ∈ rxGrid2`, and yet `HasDerivAt (fun x ↦ fBar2 (x, 0)) 0 0`.
- **Repair (`SupportStructure.lean`)**: `not_constOn_fBar_lineSegment`, `exists_fBar_lt`, and `exists_fBar_lineSegment_lt` prove non-constancy unconditionally from strict positivity (`fBar_pos`) and quadratic decay `fBar → 0` at infinity, without relying on partial-derivative sign arguments. (We also note the minor typographical omission of the square on `L_y` in `Text/Appendix.tex:205`, `(r_1 + L_y)^2 + r_2^2`, relative to `(r_1 + L_y^2)^2 + r_2^2` in lines 216–219; `analyticOnNhd_floorKernel` proves real-analyticity directly.)

---

### 6. Lebesgue Measure Zero Argument via Open Subsets (Appendix F)

- **Source reference**: Appendix F (`Text/Appendix.tex:229-233`), `arXiv:2307.02076v2`.
- **Source statement**: Assuming `E(P*)` has positive 2D Lebesgue measure, Appendix F considers "any open subset `V ⊂ E(P*)`" in order to apply the Identity Theorem for real-analytic functions.
- **Discrepancy**: A closed (or compact) nowhere-dense subset of `ℝ²` can have strictly positive 2D Lebesgue measure while having empty interior and therefore containing no non-empty open subset `V`.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2307_02076.errata_positive_measure_nowhere_dense` constructs a compact fat-Cantor-type product `errataFatSet ⊆ tx2.carrier` that is closed, nowhere dense, satisfies `interior errataFatSet = ∅` (so every open `V ⊆ errataFatSet` is empty), yet has 2D Lebesgue measure at least `1 / 2`.
- **Repair (`SupportStructure.lean`)**: `volume_setOf_analytic_eq_zero_prod` and `volume_txSupport_eq_zero_of_optimal` prove Proposition 3 rigorously by showing that non-identically-zero real-analytic functions on `ℝ` have countable zero sets (`volume_setOf_analytic_eq_zero_real`), then applying Fubini's theorem (`Measure.measure_prod_null_of_ae_null`) to the 2D level set `{a | fBar a = m}`.

---

### 7. Universal Symmetry and Strict Objective Decrease for Optimal Distributions

- **Source reference**: Section III-C (`Text/Methods.tex:167`) and Section V (`Text/Performance_Sensitivity_Analysis.tex:36`), `arXiv:2307.02076v2`.
- **Source statement**: Section III-C (`Text/Methods.tex:167`) claims that "by virtue of the max-min problem, the optimal distribution must be symmetrical w.r.t. the `x`-axis and the `z`-axis, i.e., `P*(a_x, a_z) = P*(-a_x, a_z) = P*(-a_x, -a_z) = P*(a_x, -a_z)`. Violating this symmetry condition would lead to a decrease in performance at the worst possible receiver positions, i.e., a decrease of the objective value" (with no receiver-lattice symmetry assumption stated).
- **Discrepancy**:
  1. Reflection invariance of the max-min problem requires the receiver lattice `rxGrid` itself to be invariant under `(x, z) ↦ (-x, z)` and `(x, z) ↦ (x, -z)`.
  2. Even when the room, transmit aperture, and receiver lattice inside `floorBox` are invariant under both reflections, symmetrizing an optimal distribution by convex averaging yields **an** optimal symmetric distribution (`Text/Methods.tex:117` notes non-uniqueness of `P*`); not every optimal distribution need be symmetric, and asymmetry does not strictly decrease the optimal objective value.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2307_02076.errata_asymmetric_optimal_dist` constructs `crossRoom = 6m × 1m × 6m`, `crossTx = [-1, 1]²`, and the `x`- and `z`-symmetric floor receiver lattice `crossRxGrid = {(-3, 0), (3, 0), (0, -3), (0, 3)} ⊆ crossRoom.floorBox`. It proves that the asymmetric two-point distribution `crossAsymDist = ½ δ_{(1,1)} + ½ δ_{(-1,-1)}` achieves the exact global optimum `optimalPowerValue = 1/9` (`IsMaxOn`) with zero objective loss, while `crossAsymDist.map (reflectX crossTx) ≠ crossAsymDist` and `crossAsymDist.map (reflectZ crossTx) ≠ crossAsymDist`.
- **Repair (`Optimization.lean`)**: `exists_symmetric_optimal_power_dist` adds explicit receiver-lattice reflection invariance (`hrx_x`, `hrx_z`) and proves the sharp existential theorem guaranteeing an optimal distribution `Pstar` invariant under both `reflectX tx` and `reflectZ tx`.

---

### Additional Formalization Note: One-Sided Gâteaux Derivative Domain

- **Source reference**: Appendix C, Definition C.1 (`Text/Appendix.tex:75-80`), `arXiv:2307.02076v2`.
- Definition C.1 writes the two-sided limit `lim_{θ → 0} (J((1 - θ)P + θQ) - J(P)) / θ`. Because `P, Q ∈ Ω` and `(1 - θ)P + θQ` remains a probability distribution in `Ω` only for `θ ∈ [0, 1]`, `Optimization.lean` formalizes `HasGateauxDerivOmega` as the one-sided directional derivative within `Icc 0 1` at `0` (proved equivalent to `θ → 0⁺` in `hasGateauxDerivOmega_iff`).
