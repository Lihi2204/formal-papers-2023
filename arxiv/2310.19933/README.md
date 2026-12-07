# Derivation and Travelling Wave Analysis of Phenotype-Structured Haptotaxis Models of Cancer Invasion

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tommaso Lorenzi, Fiona R. Macfarlane, and Kevin J. Painter**,
*Derivation and travelling wave analysis of phenotype-structured haptotaxis models of cancer
invasion*, `arXiv:2310.19933v3` (`arXiv:2310.19933`).

## Formalization Notes

The notes below record five mathematical statement and derivation discrepancies and one discrete
time-step convention clarification encountered while formalizing the compiled source
`Arxiv_Final.tex` (`arXiv:2310.19933v3`, `arXiv:2310.19933`, dated 2024-01-29). All referenced
counterexamples and amended theorems live in `namespace Papers.arxiv_2310_19933` and compile under
standard Lean axioms.

### 1. Nonnegativity vs. Strict Positivity of Total Haptotactic Movement Probability

- **Source location**: `Arxiv_Final.tex`, Section 2.1.2, following Eq. (2.4), line 201 (`arXiv:2310.19933v3`).
- **Note**: After defining $P_{HL_{i,j}}^k$ and $P_{HR_{i,j}}^k$ via Eq. (2.4) under $\mu(0) = 0$ (Eq. (2.3)) and $\eta \mu(y_j) \le 1$, line 201 states that $0 < P_{HL_{i,j}}^k + P_{HR_{i,j}}^k \le 1$ holds for all values of $i$, $j$, and $k$. At the fully epithelial boundary $y_0 = 0$, however, $\mu(0) = 0$ forces $P_{HL_{i,0}}^k + P_{HR_{i,0}}^k = 0$ for all $i$ and $k$; likewise, whenever $E_i^k \ge \max(E_{i-1}^k, E_{i+1}^k)$ (in particular for the uniform pre-invasion initial condition $E_i^0 = E_{\mathrm{max}}$ of Section 5.1.2), both positive parts vanish even for $y_j > 0$.
- **Lean counterexamples**: `haptoMoveProb_sum_zero_at_epithelial` and `haptoMoveProb_sum_zero_on_uniform_ecm` (`Papers/arxiv_2310_19933/IndividualBased.lean`, instantiated on the Section 5.1.1 quadratic sensitivity $\mu(y) = y^2$ on $[0, 1]$).
- **Amended statements**: `haptoMoveProb_sum_nonneg`, `haptoMoveProb_sum_le_one`, and the exact strict-positivity characterization `haptoMoveProb_sum_pos_iff` ($0 < P_{HL} + P_{HR} \iff 0 < y \land (E_i < E_{i-1} \lor E_i < E_{i+1})$) in `Papers/arxiv_2310_19933/IndividualBased.lean`.

### 2. Haptotactic Spatial Concentration and the Carrying-Capacity Bound $\rho_i^k \le \rho_{\mathrm{max}}$

- **Source location**: `Arxiv_Final.tex`, Section 2.1.4, Eq. (2.9)–(2.10), lines 239–248, and Appendix A.1.1, Eq. (A.1), lines 612–623 (`arXiv:2310.19933v3`).
- **Note**: From the fact that $P_{B_{i,j}}^k = 0$ whenever $\rho_i^k \ge \rho_{\mathrm{max}}$, lines 239–248 conclude that the initial bound $\max_{i \in \mathbb{Z}} \rho_i^0 \le \rho_{\mathrm{max}}$ (Eq. (2.9)) implies $\rho_i^k \le \rho_{\mathrm{max}}$ for all $(k, i) \in \mathbb{N}_0 \times \mathbb{Z}$ (Eq. (2.10)). While cell division indeed ceases at $\rho_i^k \ge \rho_{\mathrm{max}}$, biased haptotactic migration up a non-constant ECM gradient ($0 \le E_i^0 \le E_{\mathrm{max}}$) transports existing cells from $x_{i \pm 1}$ into a local ECM maximum $x_i$, so the discrete mass-balance update Eq. (A.1) can produce $\rho_0^1 > \rho_{\mathrm{max}}$ in a single step despite zero division. Moreover, even under spatially uniform ECM ($E_i^k \equiv E_{\mathrm{max}}$, where haptotactic movement probabilities vanish), the post-motility proliferation ordering of Eq. (A.1) (`ibCellMasterStep`, which multiplies incoming density at target site $x_i$ by $1 + \tau R(y_j, \rho_i^k)$ evaluated at the pre-step density $\rho_i^k$) can also produce $\rho_0^1 > \rho_{\mathrm{max}}$ when cells diffuse into a sparser site ($\rho_0^0 = 0 < \rho_{\pm 1}^0 = \rho_{\mathrm{max}}$). Replacing that ordering with `ibProlifRandWalkStep`—which applies proliferation at each source site $(x_{i'}, y_{j'})$ *before* unbiased phenotypic and spatial random walk (an $O(\tau)$ reordering of Eq. (A.1) even at $\eta = 0$ with the same continuum limit)—restores global carrying-capacity invariance.
- **Lean counterexamples**: `ibCellMasterStep_exceeds_rhoMax_counterexample` (non-uniform ECM peak yielding $\rho_0^1 = 14749 / 12800 > 1$) and `ibCellMasterStep_uniform_ecm_exceeds_rhoMax_counterexample` (spatially uniform ECM $E \equiv 1$ yielding $\rho_0^1 = 531 / 400 > 1$) in `Papers/arxiv_2310_19933/IndividualBased.lean`, both on the quadratic model $Y = 1$, $\mu(y) = y^2$, $r(y) = 1 - y^2$, $\rho_{\mathrm{max}} = E_{\mathrm{max}} = 1$ satisfying all probability and initial bounds.
- **Amended statements**: `cellDivProb_eq_zero_of_ge_rhoMax` (cessation of division for $\rho \ge \rho_{\mathrm{max}}$) and `ibProlifRandWalk_density_le_rhoMax` (global preservation of $\rho_i^k \le \rho_{\mathrm{max}}$ for all $(k, i)$ under spatially uniform ECM, the source-first operator reordering `ibProlifRandWalkStep`, and $\tau \alpha \le 1$) in `Papers/arxiv_2310_19933/IndividualBased.lean`.

### 3. Omitted Proliferation Factor $\alpha$ in the Asymptotic Phenotype Transport and Travelling-Wave Equations

- **Source location**: `Arxiv_Final.tex`, Section 4.2 (Eq. (4.9), line 392; Eq. (4.10), line 405) and Section 4.3 (Eq. (4.13), line 429; Eq. (4.14), line 434) (`arXiv:2310.19933v3`).
- **Note**: For the separable growth rate $R(y, \rho) := \alpha (r(y) - \rho / \rho_{\mathrm{max}})$ with $\alpha > 0$ (Eq. (2.8); e.g., $\alpha = 0.1$ in Section 5.1.1), differentiating the leading-order Hamilton–Jacobi equation Eq. (4.4) with respect to $y$ at $y = \bar{y}(t, x)$ yields $\partial_y R(\bar{y}, \rho) = \alpha \, \partial_y r(\bar{y})$. Equations (4.9), (4.10), (4.13), and (4.14) omit the factor $\alpha$ on their right-hand sides (writing $\partial_y r(\bar{y})$ in place of $\alpha \, \partial_y r(\bar{y})$). In addition, line 402 infers $\partial^2_{yy} u(t, x, \bar{y}) < 0$ from strict concavity alone, whereas smooth strictly concave functions can have vanishing second derivative at their unique maximizer (see `strictConcaveOn_deriv2_eq_zero_example`), so non-degenerate concavity $\partial^2_{yy} u(t, x, \bar{y}) < 0$ is made explicit.
- **Lean counterexamples**: `leadingOrderHJ_y_deriv_unscaled_counterexample` and `dominantPhenotype_transport_unscaled_counterexample` (`Papers/arxiv_2310_19933/AsymptoticWKB.lean`, using an exact strictly concave solution of `IsLeadingOrderHJSolution` at $\alpha = 1 / 10$), together with `tw_dominantPhenotype_ode_unscaled_counterexample` (`Papers/arxiv_2310_19933/TravellingWave.lean`, using an exact strictly concave non-stationary solution of `IsTravellingWaveHJSolution` with interior dominant phenotype $\bar{y}(0) = 1 / 2 \in (0, 1)$ at $\alpha = 1 / 10$ and $c = 2$).
- **Amended statements**: `leadingOrderHJ_y_deriv_at_yBar` and `dominantPhenotype_transport_eq` (`Papers/arxiv_2310_19933/AsymptoticWKB.lean`), together with `tw_dominantPhenotype_ode_with_ecm` and `tw_dominantPhenotype_ode` (`Papers/arxiv_2310_19933/TravellingWave.lean`).

### 4. Interiority and Uniform Non-Degeneracy Conditions for Invading Travelling-Wave Fronts

- **Source location**: `Arxiv_Final.tex`, Section 4.3, Eq. (4.17)–(4.18), lines 450–460 (`arXiv:2310.19933v3`).
- **Note**: Lines 450–460 state that Eq. (4.11) and Eq. (4.14) with $\lim_{z \to -\infty} \bar{y}(z) = 0$ (Eq. (4.15)) imply $\bar{y}'(z) > 0$ and $\rho'(z) < 0$ on $\mathrm{Supp}(\rho)$ (Eq. (4.17)) and the existence of a unique finite front edge $\ell \in \mathbb{R}$ with $\bar{y}(\ell) = Y$ and $\mathrm{Supp}(\rho) = (-\infty, \ell)$ (Eq. (4.18)). Two boundary/asymptotic degeneracies arise on the Section 5.1.1 quadratic model $Y = 1$, $r(y) = 1 - y^2$, $\mu(y) = y^2$:
  1. Because $r'(0) = 0$ (Eq. (2.8) only assumes $r'(y) < 0$ on $(0, Y)$), the stationary epithelial bulk state $\bar{y}(z) \equiv 0$, $\rho(z) \equiv \rho_{\mathrm{max}}$, $U(z, y) = -(\sqrt{\alpha}/2) y^2$ solves the full nonlinear travelling-wave Hamilton–Jacobi PDE on $\mathbb{R} \times (0, 1)$ together with Eq. (4.5)–(4.16), yet $\bar{y}'(z) = 0$ and $\rho'(z) = 0$.
  2. Even when $\bar{y}(z) \in (0, 1)$ satisfies $\bar{y}'(z) > 0$ and $\rho'(z) < 0$ everywhere, if $|\partial^2_{yy} U(z, \bar{y}(z))|$ grows without bound as $z \to +\infty$ (for instance $\bar{y}(z) = e^z / (1 + e^z)$ with $U(z, y) = -(\alpha / c)(1 + e^z)(y - \bar{y}(z))^2$), then $\bar{y}(z) < 1$ for all $z \in \mathbb{R}$ and $\mathrm{Supp}(\rho) = \mathbb{R}$, so no finite front edge $\ell$ exists.
- **Lean counterexamples**: `tw_stationary_bulk_counterexample` and `tw_strictMono_infinite_support_counterexample` (`Papers/arxiv_2310_19933/TravellingWave.lean`).
- **Amended statements**: `tw_yBar_deriv_pos_and_rho_deriv_neg` (monotonicity when $\bar{y}(z) \in (0, Y)$) and `tw_unique_front_edge_and_profiles` (unique finite front edge $\ell \in \mathbb{R}$, $\mathrm{Supp}(\rho) = (-\infty, \ell)$, and reduced MDE/ECM profiles Eq. (4.18) under interiority on $\mathrm{Supp}(\rho)$ and uniform bounds $r'(\bar{y}(z)) \le -\delta < 0$, $-\partial^2_{yy} U(z, \bar{y}(z)) \le K$ ahead of some $z_0 \in \mathrm{Supp}(\rho)$, instantiated on the quadratic model by `exists_quadratic_invading_travelling_wave_witness`) in `Papers/arxiv_2310_19933/TravellingWave.lean`.

### 5. Cancellation of First-Order Phenotype-Derivative Terms in the Appendix A Taylor Expansion

- **Source location**: `Arxiv_Final.tex`, Appendix A.1.1, Eq. (A.4)–(A.13), lines 706–883 (`arXiv:2310.19933v3`).
- **Note**: Because phenotypic transitions in Eq. (A.2) are symmetric in $y \pm \Delta_y$ (equal weights $\beta / 2$), the six $\Delta_y \partial_y n$ terms in Eq. (A.4) (lines 706–709) cancel identically in pairs. In Eq. (A.5) (line 741) through line 883, however, a sign-flipped residual term $-(\beta \Delta_y \Delta_x / \tau) [\eta \mu / (2 E_{\mathrm{max}}) \partial_x E] \partial_y n$ is carried forward; under the scaling Eq. (3.1) with $\beta = 1$ and $\Delta_x = \Delta_y$, that uncancelled term converges to $-\chi(y) \partial_x E \, \partial_y n \ne 0$ rather than $0$. Because the true Taylor jet coefficient of $\partial_y n$ in Eq. (A.2) is identically zero, the final continuum PIDE Eq. (A.14)–(A.15) (Eq. (1.2)$_1$) holds without change under Eq. (3.1).
- **Lean counterexample**: `der5_spurious_dy_term_limit_counterexample` (`Papers/arxiv_2310_19933/ContinuumLimit.lean`).
- **Amended statements**: `contMasterJet_dy_coeff_eq_zero`, `tendsto_contMasterDiffQuot`, and `tendsto_contMasterResidual_zero` (`Papers/arxiv_2310_19933/ContinuumLimit.lean`).

### 6. Section 5.1.1 Time-Step Clock Convention ($\tau$ vs. $\tau / \varepsilon$) in Numerical Set-Up

- **Source location**: `Arxiv_Final.tex`, Section 5.1.1, lines 473–485 (`arXiv:2310.19933v3`).
- **Note**: Line 473 introduces the rescaled time grid $t_k \to t_k / \varepsilon = k \tau / \varepsilon$ (step $\tau / \varepsilon$ in the unrescaled clock), whereas line 482 chooses $\theta = (2\tau / \Delta_x^2)\varepsilon^2$, $\eta = (2 E_{\mathrm{max}} \tau / \Delta_x^2)\varepsilon$, and $\beta = (2\tau / \Delta_y^2)\varepsilon^2$ with $\tau = \Delta_x^2 / 2$ (line 485) so that Eq. (3.1) and Eq. (4.1) hold with unrescaled IB time-step $\tau$. On the tested schedule $\varepsilon \in \{10^{-2}, 5 \times 10^{-3}, 10^{-3}\}$, cell proliferation satisfies the probability bound $s \alpha \le 1$ under both $s = \tau / \varepsilon$ (`simProlifRandWalk_density_le_simInitialRhoMax`) and $s = \tau$ (`simProlifRandWalk_unrescaled_density_le_simInitialRhoMax`), whereas the explicit-Euler MDE step Eq. (2.12) with $D_M = \varepsilon$ satisfies the parabolic-decay CFL condition $\tau (2\varepsilon / \Delta_x^2 + \kappa_M) \le 1$ under unrescaled $\tau$ (`simMde_nonneg_of_seq`) and violates CFL under $\tau / \varepsilon$ for every $\varepsilon > 0$ (`simMde_rescaled_cfl_fails`) in `Papers/arxiv_2310_19933/NumericalSetup.lean`.


## Source & Attribution

- **Title**: *Derivation and travelling wave analysis of phenotype-structured haptotaxis models of cancer invasion*
- **Author(s)**: Tommaso Lorenzi, Fiona R. Macfarlane, Kevin J. Painter
- **Copyright**: Copyright © 2024 Tommaso Lorenzi, Fiona R. Macfarlane, Kevin J. Painter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.19933 (`arXiv:2310.19933v3`, `arXiv:2310.19933`, staged preprint `Arxiv_Final.tex` dated 2024-01-29); DOI: https://doi.org/10.1017/S0956792524000056; Eur. J. Appl. Math 36 (2025) 231-263
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2310_19933` and are proved solely under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported
megatheorems and zero conditional open-conjecture hypotheses.

- **Formalized content**: Every mathematical definition, model assumption, discrete probability
  law, difference equation, continuum-limit derivation step (Section 3 and Appendix A), real-phase
  WKB asymptotic reduction and weak Dirac concentration limit (Section 4.1–4.2), travelling-wave
  ODE reduction and invading-front characterization (Section 4.3), and numerical parameter
  schedule / Gaussian initial-condition specification (Section 5.1) in `Arxiv_Final.tex`
  (`arXiv:2310.19933v3`).
- **Computational prose boundary**: Sections 5.2–5.4 and Section 6 describe the MATLAB Monte Carlo
  and finite-volume solver implementations, averaged simulation plots (`Figure3.png`–`Figure6.png`),
  and biological discussion without additional mathematical theorem statements; all analytical
  formulas compared against those plots (Eq. (4.7), Eq. (4.8), Eq. (4.18), and the Section 5.1
  parameter/initial-condition set-up) are formalized.
- **Formalization notes and statement discrepancies**: Five statement and derivation discrepancies
  in `arXiv:2310.19933v3` (boundary/uniform-ECM vanishing of haptotactic movement probabilities,
  haptotactic and post-motility spatial concentration above `ρMax`, an omitted proliferation scale
  factor `α` in the phenotype-differentiated Hamilton–Jacobi and transport equations, interiority
  and uniform non-degeneracy conditions for invading travelling-wave fronts, and an algebraic
  cancellation in the Appendix A Taylor expansion) together with the Section 5.1.1 time-step
  clock convention (`τ` vs. `τ / ε`) are documented with compiling counterexamples and sharp
  repaired theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`Arxiv_Final.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Sec. 1.2–1.3, 2.1.2, 2.1.4, 2.2.1, 3, 4.1, 5.1.1 (Eq. (1.1), (1.2), (2.3), (2.7), (2.8), (2.11), (3.2), (3.3), (4.1), (4.2)) | `Papers/arxiv_2310_19933/ModelAssumptions.lean` | Trade-off predicates (`IsHaptotacticSensitivity`, `IsPhenotypeGrowthShape`, `phenotypeGrowthRate`, `IsGrowthRateAssumptions`, `IsMdeSecretionRate`), classical PIDE–PDE–ODE solution predicates, zero-flux and initial bounds, time-rescaled equivalence, homogenization reduction, and quadratic/PDE witnesses |
| Sec. 2 (Eq. (2.1)–(2.15)) | `Papers/arxiv_2310_19933/IndividualBased.lean` | Lattice coordinates and discrete densities, random/haptotactic/phenotypic/proliferation transition probabilities, no-flux boundary kernel, carrying-capacity analysis, and discrete MDE/ECM difference equations |
| Sec. 3 & Appendix A (Eq. (3.1), Eq. (A.1)–(A.15), Remark 2) | `Papers/arxiv_2310_19933/ContinuumLimit.lean` | Parabolic scaling regime (`IsContinuumScalingRegime`), 9-point continuum-evaluated master operator (`contMasterRHS`), bivariate Taylor jet cancellation, rigorous difference-quotient limits for the cell PIDE, MDE PDE, and ECM ODE, and slice-support inclusion |
| Sec. 4.2 (Eq. (4.3)–(4.10)) | `Papers/arxiv_2310_19933/AsymptoticWKB.lean` | Real-phase WKB ansatz (`wkbAnsatz`), exact equivalence with viscous Hamilton–Jacobi PDE (`rescaledPide_wkbAnsatz_iff_isViscousWkbHJAt`), leading-order Hamilton–Jacobi limit, maximum constraint `u(t, x, yBar) = 0`, weak Dirac convergence in `MeasureTheory.FiniteMeasure ℝ` (`tendsto_wkb_finiteMeasure_dirac`), leading-order MDE/ECM limits, and repaired dominant-phenotype transport equation (`dominantPhenotype_transport_eq`) |
| Sec. 4.3 (Eq. (4.11)–(4.18)) | `Papers/arxiv_2310_19933/TravellingWave.lean` | Moving-frame coordinate `z = x - c * t`, travelling-wave Hamilton–Jacobi equivalence, vanishing of `deriv EP` on `Function.support ρP`, rear bulk limit `ρP → ρMax`, monotonicity `yBarP' > 0` and `ρP' < 0`, unique invading front edge `ℓ ∈ ℝ` with `Function.support ρP = Set.Iio ℓ` (`tw_unique_front_edge_and_profiles`), and quadratic invading-front witness |
| Sec. 5.1 (Eq. (5.4) and simulation parameter schedule) | `Papers/arxiv_2310_19933/NumericalSetup.lean` | Rescaled IB–continuum parameter bridge (`rescaledParameters_continuum_bridge`), joint probability and CFL admissibility across `ε ∈ {10⁻², 5 × 10⁻³, 10⁻³}` (`simParameters_admissible_for_all_eps`, `simMde_rescaled_cfl_fails`), and Gaussian-localized initial cell counts attaining a strictly positive global density maximum at `i = 0` |
