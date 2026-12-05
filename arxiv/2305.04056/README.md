# Formalization of `arXiv:2305.04056v1`

Lean 4 formalization of *A new approach to simulating stochastic delayed systems* by F. Fatehi,
Y. N. Kyrychko, and K. B. Blyuss (`arXiv:2305.04056v1`, original paper in English).

## Source & Attribution

- **Title**: *A new approach to simulating stochastic delayed systems*
- **Author(s)**: F. Fatehi, Y. N. Kyrychko, K. B. Blyuss
- **Copyright**: Copyright © 2023 F. Fatehi, Y. N. Kyrychko, K. B. Blyuss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04056 (`arXiv:2305.04056v1`); DOI: https://doi.org/10.1016/j.mbs.2020.108327; Math. Biosci. 322, 108327 (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific definitions, theorems, counterexamples, and non-vacuous
  witnesses live inside `namespace Papers.arxiv_2305_04056`.
- **Mathematical coverage (`paper.tex`)**:
  - **Section 2 — DCME & SDDE Models (`Defs.lean`)**: Delayed chemical reaction networks with
    non-delayed (`< m₁`), delayed non-consuming (`m₁ ≤ j < m₂`), and delayed consuming
    (`m₂ ≤ j < m`) reactions; repaired delayed chemical master equation (`dcmeRhs`) and exact
    probability conservation (`tsum_dcmeRhs_eq_zero`) alongside a counterexample to the literal
    shift in Eq. (1) (`dcmeRhsLiteral_not_conserves_prob`); reaction drift `reactionDrift`,
    4-block diffusion matrix `reactionDiffMatrix` with `H * Hᵀ` sum-of-squares expansion
    (`reactionDiffMatrix_mul_transpose`); delayed evaluation `delayedEval` and general
    multidimensional Itô SDDE solutions `IsItoSDDESolution` with non-vacuous witness
    `exists_nontrivial_itoSDDE_witness`.
  - **Section 2 — Theorem 2.1, Kramers–Moyal Expansion & Delay Fokker–Planck Equation
    (`KramersMoyal.lean`, `HigherKramersMoyal.lean`, `FokkerPlanck.lean`, `FokkerPlanckPDE.lean`)**:
    First (`kramersMoyal_first`), second (`kramersMoyal_second`, plus `kramersMoyal_second_typo_witness`
    for the `m` vs. `M` limit typo), and higher-order (`kramersMoyal_higher` for `υ ≥ 3`)
    Kramers–Moyal limits; weak Delay Fokker–Planck equations (`weakDelayFokkerPlanck_integral`,
    `weakDelayFokkerPlanck_deriv`); strong density Delay Fokker–Planck PDE (`delayFokkerPlanck_pde`);
    diffusion-covariance invariance (`delayFokkerPlanck_cov_invariance`) showing equality of weak
    generators, strong PDE right-hand sides, and lifted marginal/joint laws whenever `G * Gᵀ = Q * Qᵀ`;
    and a non-vacuous delayed Gaussian witness (`exists_nontrivial_delayFokkerPlanck_witness`).
  - **Section 2 — Theorem 2.2 & Equal-Covariance Reduction (`SamplePathEquivalence.lean`)**:
    Forward (`samplePathEquivalence_forward`) and backward (`samplePathEquivalence_backward`)
    sample-path equivalence between `G`-SDDEs and `B = (G Gᵀ)^{1/2}`-SDDEs on product Wiener
    enlargements, general equal-covariance equivalence (`samplePathEquivalence_of_mul_transpose_eq`,
    `_symm`, `_of_measurable`), identification of the Moore–Penrose covariance factors with the
    unitary SVD formulas (`svd_formula_eq_*`), and a rank-`1`, `2 × 3` sample-path reduction witness
    (`exists_nontrivial_rankDeficient_samplePathEquivalence_witness`).
  - **Section 3 — Algorithm, Table 1 & Remark 1 (`AlgorithmAndExamples.lean`)**:
    State-change/probability table (`reactionTableStateChanges`, `reactionTableRates`,
    `noChangeProb`, `table1_probs_sum_eq_one`, `table1_probs_nonneg`), equality of expected change
    with `reactionDrift` and covariance with `reactionDiffMatrix * reactionDiffMatrixᵀ`
    (`table1_expectedStep_eq_reactionDrift`, `table1_cov_eq_reactionDiffMatrix_mul_transpose`,
    `table1_discrete_cov_eq`), algorithmic SDDE equivalence (`algorithm_sdde_equivalence`),
    permutation and same-vector merging invariances (`drift_perm_invariant`, `cov_perm_invariant`,
    `drift_merge_same_vector`, `cov_merge_same_vector`), and Remark 1 scaling analysis
    (`remark1_normal_scaling_discrepancy`).
  - **Section 4 — Examples 1 & 2 (`AlgorithmAndExamples.lean`)**:
    Reaction networks (`ex1Network`, `ex2Network`), mean-field DDE drift identities (`ex1_ddeRhs`,
    `ex2_ddeRhs`), steady-state characterizations (`ex1_steadyState_E1`, `ex1_steadyState_E2`,
    `ex1_steadyState_E2_feasible_iff`, `ex2_steadyState_trivial`, `ex2_steadyState_nontrivial_iff`,
    and the Eq. (11) counterexample `ex2_literal_steadyState_false`), all-delay stability/instability
    of `E₁` (`ex1_E1_stable_all_delays`, `ex1_E1_unstable_all_delays`), reduced `2 × 3` diffusion
    matrices `Q` satisfying `Q Qᵀ = Σ = H Hᵀ` (`ex1_samplePathEquivalence`,
    `ex2_samplePathEquivalence`), and exact parameter verifications for Figures 1 and 2
    (`ex1Fig1Params_properties`, `ex2Fig2Params_properties`).
  - **Source Discrepancies**: Five typographical/statement discrepancies identified in `arXiv:2305.04056v1`
    are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).
  - **Empirical & Contextual Sections**: Figures 1–3 (`paper.tex:351-379, 427-474`) report
    numerical Python/StochPy predictor-corrector and DSSA simulations, trajectory plots,
    histograms, and runtime measurements (`0.1 s` vs `55.2 s`), and Section 5 (`paper.tex:477-483`)
    contains qualitative narrative discussion; these empirical/contextual parts are not formal
    mathematical theorem statements, while all underlying analytical equations and parameter
    configurations (`ex1Fig1Params_properties`, `ex2Fig2Params_properties`) are proved.

## Module Inventory

### Paper Modules (`Papers/arxiv-2305.04056`)

- [Papers/arxiv_2305_04056.lean](Papers/arxiv_2305_04056/) — root entry module re-exporting all seven submodules
- [Defs.lean](Papers/arxiv_2305_04056/Defs.lean) — delayed reaction networks, repaired/literal DCME, SDDE drift/diffusion, delayed evaluation, and `IsItoSDDESolution`
- [SamplePathEquivalence.lean](Papers/arxiv_2305_04056/SamplePathEquivalence.lean) — Theorem 2.2 forward/backward sample-path equivalence, equal-covariance reduction, SVD factor identification, and rank-deficient witness
- [KramersMoyal.lean](Papers/arxiv_2305_04056/KramersMoyal.lean) — first and second Kramers–Moyal expansions and `m` vs. `M` typo witness
- [HigherKramersMoyal.lean](Papers/arxiv_2305_04056/HigherKramersMoyal.lean) — vanishing of third- and higher-order Kramers–Moyal coefficients (`υ ≥ 3`)
- [FokkerPlanck.lean](Papers/arxiv_2305_04056/FokkerPlanck.lean) — Delay Fokker–Planck operators and weak integral/time-derivative equations
- [FokkerPlanckPDE.lean](Papers/arxiv_2305_04056/FokkerPlanckPDE.lean) — strong density Delay Fokker–Planck PDE, covariance invariance, and non-vacuous delayed Gaussian witness
- [AlgorithmAndExamples.lean](Papers/arxiv_2305_04056/AlgorithmAndExamples.lean) — Section 3 Table 1 algorithm, Remark 1, and Section 4 Examples 1 and 2
- [Formalization Notes](#formalization-notes) — statement discrepancies, formal counterexamples, and repairs

### Reusable `PaperLib` Modules

- [CovarianceFactorization.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/CovarianceFactorization.lean) — Moore–Penrose covariance square-root left/right factors and nullspace projectors, measurability, entry bounds, and unitary SVD identification
- [ProductExtension.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticCalculus/ItoIntegral/ProductExtension.lean) — product filtrations `Filtration.prod`, conditional expectation invariance, martingale/Brownian/multi-Wiener extension, and local Itô integral lifting
- [Associativity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticCalculus/ItoIntegral/Associativity.lean) — associativity of scalar and multidimensional local Itô integrals (`multiLocalItoIntegral_sum_itoIntegral_indist`)
- [MultiDimensional.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticCalculus/LevyCharacterization/MultiDimensional.lean) — multidimensional Lévy characterization of filtered independent pre-Brownian motions and row-orthonormal Itô integral invariance

## Verification

Verified on a single frozen commit under `lake build`, `runLinter`, `module-system`, and `axioms` checks:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2305_04056'
lake exe axioms --module 'Papers.arxiv_2305_04056'
```

## Formalization Notes

### Statement Notes and Errata for `arXiv:2305.04056v1`

This document records statement-level typographical and formulation discrepancies identified while
formalizing `paper.tex` (`arXiv:2305.04056v1`, *A new approach to
simulating stochastic delayed systems* by F. Fatehi, Y. N. Kyrychko, and K. B. Blyuss). All items
below are repaired in the formalization under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`) with accompanying counterexamples or formal witness theorems in
`namespace Papers.arxiv_2305_04056`.

### 1. Consuming-reaction shift in Eq. (1) DCME (`\label{DCME1}`, `paper.tex:72`, `arXiv:2305.04056v1`)

- **Literal source statement**: The final term on `paper.tex:72` writes
  `+ \sum_{j=m_2+1}^m a_j(\mathbf{X} - \mathbf{v}_j^r) P(\mathbf{X} - \mathbf{v}_j, t)`,
  shifting the probability factor `P` by the total stoichiometry vector `\mathbf{v}_j` rather than
  the reactant initiation vector `\mathbf{v}_j^r`. In addition, `paper.tex:74` writes
  `P(\mathbf{X}, t; \mathbf{X}_i, t - \tau_i)` instead of `t - \tau_j`.
- **Consequence**: Because `\mathbf{v}_j = \mathbf{v}_j^r + \mathbf{v}_j^p`, shifting `P` by
  `\mathbf{v}_j` mismatches the outgoing term `-a_j(\mathbf{X}) P(\mathbf{X}, t)` whenever
  `\mathbf{v}_j^p ≠ 0`, causing the right-hand side to fail total probability conservation
  `∑_X ∂_t P(X, t) = 0`.
- **Counterexample (`Papers.arxiv_2305_04056.dcmeRhsLiteral_not_conserves_prob` in `Defs.lean`)**:
  Constructs a 1-species, 1-reaction consuming delayed network (`N = 1`, `m = 1`, `m₁ = m₂ = 0`,
  `v^r = -1`, `v^p = 1`, `v = 0`, `a₀(y) = max (y 0) 0`) and normalized nonnegative initial mass
  `P(x, 0) = 1_{x = 1}`, for which `∑' x, dcmeRhsLiteral net Iset P Pjoint 0 x = 1 ≠ 0`.
- **Repair (`Papers.arxiv_2305_04056.dcmeRhs`, `Papers.arxiv_2305_04056.tsum_dcmeRhs_eq_zero` in
  `Defs.lean`)**: Using `P(\mathbf{X} - \mathbf{v}_j^r, t)` in the final sum restores exact
  conservation `∑' x, dcmeRhs net Iset P Pjoint t x = 0` under finite-support and history-vanishing
  hypotheses.

### 2. Theorem 2.1 (`\label{NewThm}`, `paper.tex:128-184`, `arXiv:2305.04056v1`) — summation limit typo, regularity hypotheses, and distribution equivalence

- **Upper summation limit typo (`paper.tex:177`)**: The second Kramers–Moyal coefficient prints
  `D^{(2)}_{ij} = (1/2) \sum_{k=1}^m g_{ik} g_{jk}`, using `m` instead of the Wiener dimension `M`
  introduced in `paper.tex:132`.
  - **Witness (`Papers.arxiv_2305_04056.kramersMoyal_second_typo_witness` in `KramersMoyal.lean`)**:
    For a 1-dimensional SDDE driven by `M = 2` independent Brownian motions with `G = [[1, 1]]`,
    the true second Kramers–Moyal jump-moment limit is `1`, whereas truncating the sum to `m = 1`
    gives `1/2 ≠ 1`.
  - **Repair**: `kramersMoyal_second` and `kramersMoyal_second_setIntegral` sum over `k : Fin M`.
- **Omitted regularity and integrability hypotheses (`paper.tex:128-182`)**: The formal Dirac-delta
  derivation omits continuity, `L¹`/`L²` envelope bounds, compactly supported `C²` test functions,
  and smoothness hypotheses on the marginal/joint probability densities and integrated fluxes.
  These are stated explicitly in `kramersMoyal_first`, `kramersMoyal_second`,
  `kramersMoyal_higher` (`υ ≥ 3`), `weakDelayFokkerPlanck_integral`,
  `weakDelayFokkerPlanck_deriv`, and `delayFokkerPlanck_pde` (`KramersMoyal.lean`,
  `HigherKramersMoyal.lean`, `FokkerPlanck.lean`, `FokkerPlanckPDE.lean`).
- **Distributional equivalence scope (`paper.tex:184`)**: Showing that `V = G Gᵀ = H Hᵀ` implies
  identical weak Delay Fokker–Planck generators (`delayFpeWeakGen_eq_of_mul_transpose_eq`) and
  identical strong Delay Fokker–Planck PDE right-hand sides (`delayFpeRhs_eq_of_mul_transpose_eq`)
  establishes that any shared solution or density satisfies the same FPE; concluding equality of
  marginal distributions directly from the PDE alone requires an additional FPE uniqueness theorem.
  In the formalization, `delayFokkerPlanck_cov_invariance` (`FokkerPlanckPDE.lean`) establishes both
  operator/PDE equality and exact equality of finite-dimensional and joint `(Y_s, Y_{s-τ})`
  distributions via the lifted sample-path solution, verified jointly on a delayed Gaussian witness
  in `exists_nontrivial_delayFokkerPlanck_witness`.

### 3. Theorem 2.2 (`\label{NewThm2}`, `paper.tex:186-234`, `arXiv:2305.04056v1`) — typographical notation mismatches and measurability/rank scope

- **Variable-name and SVD typos**:
  - `paper.tex:194` prints `\mathbf{X}^*(t - \tau_q)` in the final delayed slot of `\mathbf{f}`
    instead of `\mathbf{Y}^*(t - \tau_q)`.
  - `paper.tex:201` and `paper.tex:233` write `\mathbf{X}(t)` and `\mathbf{X}^*(t)` instead of
    `\mathbf{Y}(t)` and `\mathbf{Y}^*(t)`.
  - `paper.tex:227` writes `B(\mathbf{Y}^*, \dots, t) = B(t) = P(t) C(t) Q(t)` with `m × m`
    orthogonal `Q(t)` and `n × m` diagonal `C(t)` (`paper.tex:229`), reusing the SVD of `G(t)` from
    `paper.tex:203` rather than `B(t)` (`n × n`); accordingly, the formula for `\mathbf{W}(t)` at
    `paper.tex:231` uses `C(s)^+ [C(s) C(s)^T]^{1/2}`, which pertains to the `n × m` SVD
    `G(t) = P(t) C(t) Q(t)`.
- **Repair & formalization (`SamplePathEquivalence.lean`)**: `samplePathEquivalence_forward`,
  `samplePathEquivalence_backward`, and `samplePathEquivalence_of_mul_transpose_eq` formulate both
  SDDEs cleanly in `\mathbf{Y}` and `\mathbf{Y}^*` on enlarged product Wiener spaces under
  Borel-measurability, continuous-path, and `LocallyBrownianIntegrable` conditions. Using the
  canonical Moore–Penrose covariance factors (`covSqrtLeftFactor`, `covSqrtLeftNullProj`,
  `covSqrtRightFactor`, `covSqrtRightNullProj`) avoids requiring constant rank `p`, and
  `svd_formula_eq_{cfc_sqrt,covSqrtLeftFactor,covSqrtLeftNullProj,covSqrtRightFactor,covSqrtRightNullProj}`
  reconcile them with any unitary SVD of `G`, illustrated on a rank-`1`, `2 × 3` witness in
  `exists_nontrivial_rankDeficient_samplePathEquivalence_witness`.

### 4. Remark 1 (`paper.tex:291`, `arXiv:2305.04056v1`) — missing standard-deviation factor in Poisson-to-normal approximation

- **Literal source statement**: `paper.tex:291` prints
  `P_j(a_j(\mathbf{x})\Delta t) \approx \mathcal{N}_j(a_j(\mathbf{x})\Delta t, a_j(\mathbf{x})\Delta t) = a_j(\mathbf{x})\Delta t + \mathcal{N}_j(0, 1)`,
  omitting the factor `\sqrt{a_j(\mathbf{x})\Delta t}` scaling `\mathcal{N}_j(0, 1)`.
- **Discrepancy proof (`Papers.arxiv_2305_04056.remark1_normal_scaling_discrepancy` in
  `AlgorithmAndExamples.lean`)**: Proves that for all `a ≥ 0`, `Δt ≥ 0` with `a * Δt ≠ 1`,
  `a * Δt + √(a * Δt) * N(0, 1)` equals `N(a * Δt, a * Δt)` with variance `a * Δt`, whereas
  `a * Δt + N(0, 1)` equals `N(a * Δt, 1)` with variance `1 ≠ a * Δt` and a distinct law.

### 5. Section 4.2, Example 2 (`paper.tex:406`, `arXiv:2305.04056v1`) — nontrivial steady-state pair notation

- **Literal source statement**: `paper.tex:406` prints
  `(X^*, Y^*) = (c / (2b)) (1 ± \sqrt{1 - 4ab / (cd)})`, equating the 2-component steady state
  `(X^*, Y^*)` to a scalar formula that specifies only the `X^*` coordinate (`paper.tex:401` yields
  `Y^* = (d / c) (X^*)^2`).
- **Counterexample (`Papers.arxiv_2305_04056.ex2_literal_steadyState_false` in
  `AlgorithmAndExamples.lean`)**: At the Figure 2 parameter choice `a = 10`, `b = 0.005`, `c = 50`,
  `d = 0.01` (`c d = 0.5 > 0.2 = 4 a b`), setting `X^* = Y^* = ex2NontrivialXPlus` or
  `ex2NontrivialXMinus` fails the steady-state equation `dY/dt = 0`.
- **Repair (`Papers.arxiv_2305_04056.ex2_steadyState_nontrivial_iff`,
  `Papers.arxiv_2305_04056.ex2Fig2Params_properties` in `AlgorithmAndExamples.lean`)**: Establishes
  that a nontrivial pair `(x, y) ≠ (0, 0)` satisfies `ex2SteadyStateEq a b c d x y` if and only
  if `4 * a * b ≤ c * d`, `x` equals `ex2NontrivialXPlus a b c d` or `ex2NontrivialXMinus a b c d`,
  and `y = d * x ^ 2 / c`.
