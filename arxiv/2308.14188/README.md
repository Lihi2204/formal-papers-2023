# Bayesian Deep Operator Learning for Homogenized to Fine-Scale Maps for Multiscale PDE

Lean 4 formalization of **Zecheng Zhang, Christian Moya, Wing Tat Leung, Guang Lin, and Hayden Schaeffer**, *"Bayesian deep operator learning for homogenized to fine-scale maps for multiscale PDE"*, `arXiv:2308.14188v1` (2023).

## Formalization Notes

The notes below record four minor statement and notational discrepancies identified while formalizing Zecheng Zhang, Christian Moya, Wing Tat Leung, Guang Lin, and Hayden Schaeffer, *"Bayesian deep operator learning for homogenized to fine-scale maps for multiscale PDE"*, `arXiv:2308.14188v1` (2023-08-27). In each case, the intended mathematical statement is clear from context and the cited literature; both a Lean counterexample to the literal printed wording on genuine mathematical carriers and the sharp amended theorem are proved under standard Lean axioms.

---

### 1. Two-Scale Operator Decomposition Exponent (`main.tex`, Section 2, line 146)

- **Compiled source location (`arXiv:2308.14188v1`)**: `main.tex`, Section 2, line 146 (compare lines 133 and 150).
- **Note**: Line 133 states the two-scale operator expansion
  $$A^\varepsilon = \varepsilon^{-2} A_1 + \varepsilon^{-1} A_2 + \varepsilon^0 A_3,$$
  and line 150 (Equation (5)) equates the $O(\varepsilon^0)$ terms to obtain $A_1 u_2 + A_2 u_1 + A_3 u_0 = f$. In between, line 146 writes
  $$\varepsilon^{-2} A_1 u_\varepsilon + \varepsilon^{-1} A_2 u_\varepsilon + \varepsilon A_3 u_\varepsilon = f$$
  with $\varepsilon A_3$ in place of $\varepsilon^0 A_3 = A_3$. For $\varepsilon \neq 1$, replacing $A_3$ by $\varepsilon A_3$ alters the $O(\varepsilon^0)$ balance when $A_3 u_0 \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2308_14188.exists_ne_typo_twoScaleDecomposition` (`Papers/arxiv_2308_14188/TwoScaleHomogenization.lean`) shows in dimension $d = 1$ with smooth constant permeability $a \equiv 1$, smooth slow-scale profile $U(x, y) = \frac{1}{2} x_0^2$, and $\varepsilon = 1/2 > 0$ that $\varepsilon^{-2} A_1 U + \varepsilon^{-1} A_2 U + \varepsilon A_3 U$ evaluates to $-1/2$, whereas $(A^\varepsilon u_\varepsilon)(x) = -1$.
- **Amended Lean theorems**: `Papers.arxiv_2308_14188.multiscaleEllipticOp_twoScaleEval`, `Papers.arxiv_2308_14188.multiscaleEllipticOp_twoScaleAnsatz`, and `Papers.arxiv_2308_14188.twoScaleAnsatz_cascade_eq_forcing` (`Papers/arxiv_2308_14188/TwoScaleHomogenization.lean`) prove the exact $C^2$ chain-rule identity with $\varepsilon^0 A_3 = A_3$ and the resulting five-power asymptotic expansion.

---

### 2. Activation Hypothesis and Output-Domain Dimension in the DON Universal Approximation Theorem (`main.tex`, Section 3, lines 191–195)

- **Compiled source location (`arXiv:2308.14188v1`)**: `main.tex`, Section 3, lines 191–195 (citing Chen & Chen 1995 and Lu et al. 2021; compare Figure 1).
- **Note**:
  1. Lines 191–195 state that for any Banach space $X$, compact $K_1 \subset X$, compact $K_2$, compact $V \subset C(K_1)$, continuous $G : V \to C(K_2)$, and $\varepsilon > 0$, there exist positive integers $M, N, K$ and parameters such that
     $$\left\lvert G(u)(x) - \sum_{k=1}^K \sum_{i=1}^M c_i^k\, g\!\left(\sum_{j=1}^N \varepsilon_{ij}^k u(y_j) + \theta_i^k\right) g(\omega_k \cdot x + \zeta_k)\right\rvert < \varepsilon$$
     for all $u \in V$ and $x \in K_2$, without stating a non-polynomial (Tauber–Wiener) condition on the activation function $g : \mathbb{R} \to \mathbb{R}$ (present in Chen & Chen 1995, Theorem 5, and Lu et al. 2021, Theorem 2). Whenever $g(t) = P(t)$ is a polynomial of degree $m$, every realization above has degree at most $m$ in $x$ and in $u(y_j)$ and therefore cannot uniformly approximate continuous operators of higher polynomial or non-polynomial growth.
  2. Line 191 writes $K_2 \subset \mathbb{R}$, whereas line 192 chooses $\omega_k \in \mathbb{R}^d$ and line 193 forms the Euclidean inner product $\omega_k \cdot x + \zeta_k$ for $x \in K_2$ (matching Figure 1, where trunk inputs satisfy $x \in \mathbb{R}^d$).
- **Lean counterexamples**: `Papers.arxiv_2308_14188.erratum2_polynomial_activation_counterexample` (for every $d \ge 1$ with $K_2 = [0, 1]^d \subseteq \mathbb{R}^d$) and `Papers.arxiv_2308_14188.erratum2_polynomial_activation_counterexample_oneDim` (for the scalar $K_2 = [0, 1] \subseteq \mathbb{R}$ reading) in `Papers/arxiv_2308_14188/DeepONet.lean` construct on the infinite-dimensional Banach space $X = C([0, 1], \mathbb{R})$ with nonempty compact $K_1 \subset X$, nonempty compact $K_2$, and nonempty compact $V \subset C(K_1, \mathbb{R})$, for every polynomial $P \in \mathbb{R}[X]$, a continuous operator $G : V \to C(K_2, \mathbb{R})$ and $\varepsilon_0 > 0$ that no widths $M, N, K > 0$ and two-layer parameters can approximate within $\varepsilon_0$.
- **Amended Lean theorems**: `Papers.arxiv_2308_14188.don_universal_approx`, `Papers.arxiv_2308_14188.don_universal_approx_continuous_norm`, and `Papers.arxiv_2308_14188.don_universal_approx_oneDim` (`Papers/arxiv_2308_14188/DeepONet.lean`) prove universal approximation under `Real.IsTauberWiener g` (with $K_1 \neq \emptyset$ for $N \ge 1$ sensors, and `don_universal_approx_allow_empty` also covering $K_1 = \emptyset$ by allowing $N = 0$), instantiated for `Real.tanh`, `Real.relu`, `Real.exp`, `logisticSigmoid`, and `Real.heavisideStep`.

---

### 3. Fast-Scale Argument in the 1D Elliptic Permeability (`main.tex`, Section 6.1, lines 335 & 338)

- **Compiled source location (`arXiv:2308.14188v1`)**: `main.tex`, Section 6.1, lines 335 and 338.
- **Note**: Line 335 writes the multiscale 1D ODE as $-\frac{d}{dx}\big(a(x/\varepsilon)\frac{du}{dx}\big) = f$, and line 338 specifies $a(x) = 0.5\sin\big(2\pi\frac{x}{\varepsilon}\big) + 0.8$ with $\varepsilon = 1/16$ (line 347). Substituting line 338 literally into $a(x/\varepsilon)$ produces the double-scaled function $0.5\sin(2\pi x/\varepsilon^2) + 0.8$ of period $\varepsilon^2 = 1/256$, whereas line 338 already displays the evaluated multiscale coefficient $a_{\mathrm{unit}}(x/\varepsilon)$ associated with the $1$-periodic unit-cell profile $a_{\mathrm{unit}}(y) = 0.5\sin(2\pi y) + 0.8$ of period $\varepsilon = 1/16$ (matching Section 6.2, line 364, which writes $\kappa(x/\varepsilon) = 2 + \sin(2\pi x/\varepsilon)\cos(2\pi y/\varepsilon)$ directly).
- **Lean counterexample**: `Papers.arxiv_2308_14188.bench1D_double_vs_single_scale_ne` (`Papers/arxiv_2308_14188/EllipticBenchmarks.lean`) proves at $\varepsilon = 1/16$ and $x = 1/1024 \in [0, 1]$ that the double-scaled expression `bench1DLiteralPermeability` evaluates to $1.3 \neq 0.5\sin(\pi/32) + 0.8 = \mathrm{bench1DPermeability}\;(1/16)\;(1/1024)$ and has period $1/256$, whereas `bench1DPermeability (1/16)` has minimal positive period $1/16$.
- **Amended Lean theorems**: `Papers.arxiv_2308_14188.integral_inv_bench1DUnitPermeability`, `Papers.arxiv_2308_14188.harmonicAverage_bench1DUnitPermeability`, `Papers.arxiv_2308_14188.isMultiscaleEllipticDirichletSol_bench1DFineSol`, `Papers.arxiv_2308_14188.isPeriodicCellCorrector_bench1D`, and `Papers.arxiv_2308_14188.patchDONEval_finiteDiffPatchDON1D_bench1D_eq` (`Papers/arxiv_2308_14188/EllipticBenchmarks.lean`) formalize the complete 1D benchmark on the unit-cell profile $a_{\mathrm{unit}}(y) = 0.5\sin(2\pi y) + 0.8$ with exact homogenized coefficient $\bar{a} = \sqrt{39}/10$.

---

### 4. Additive Baseline Constant in the Eight-Scale 2D Permeability (`main.tex`, Section 6.3, lines 418–419)

- **Compiled source location (`arXiv:2308.14188v1`)**: `main.tex`, Section 6.3, lines 416–421 (referring to Equations (12)–(13) on $[0, 1]^2$; compare Figure 10 left).
- **Note**: Section 6.3 studies the 2D divergence-form equation $-\nabla \cdot (\kappa \nabla u) = f$ on $\Omega = [0, 1]^2$ with printed permeability
  $$\kappa(x, y) = 1 + \frac{\sin(2\pi x/\varepsilon_0)\cos(2\pi y/\varepsilon_1)}{2 + \cos(2\pi x/\varepsilon_2)\sin(2\pi y/\varepsilon_3)} + \frac{\sin(2\pi x/\varepsilon_4)\cos(2\pi y/\varepsilon_5)}{2 + \cos(2\pi x/\varepsilon_6)\sin(2\pi y/\varepsilon_7)}$$
  for $(\varepsilon_0, \dots, \varepsilon_7) = (1/5, 1/4, 1/25, 1/16, 1/16, 1/32, 1/3, 1/9)$. Because each rational oscillatory term ranges into $[-1, 1]$, their sum with additive baseline $1$ becomes strictly negative inside $(0, 1)^2$ (unlike Figure 10 left, where $\kappa$ is strictly positive on $[0, 1]^2$), so the printed formula changes sign and vanishes on interior points of $\Omega = [0, 1]^2$ and does not define a uniformly elliptic permeability.
- **Lean counterexample**: `Papers.arxiv_2308_14188.bench2DMultiScaleLiteralKappa_interior_neg_and_zero` (`Papers/arxiv_2308_14188/MultiscaleBenchmarks.lean`) proves that `bench2DMultiScaleLiteralKappa` equals $1 > 0$ at $(1/2, 1/2) \in (0, 1)^2$, equals $1 - \frac{3\sqrt{3}}{4} < 0$ at $(1/6, 1/4) \in (0, 1)^2$, and vanishes at an interior point $z_0 \in \mathrm{interior}([0, 1]^2)$.
- **Amended Lean theorems**: Along with formalizing smoothness and global $[-1, 3]$ bounds of the literal formula (`contDiff_bench2DMultiScaleLiteralKappa`, `bench2DMultiScaleLiteralKappa_bounds`), `Papers.arxiv_2308_14188.bench2DMultiScaleShiftedKappa_bounds`, `Papers.arxiv_2308_14188.bench2DMultiScaleShiftedKappa_pos`, and `Papers.arxiv_2308_14188.bench2DMultiScaleMatrix_coercive` (`Papers/arxiv_2308_14188/MultiscaleBenchmarks.lean`) prove that shifting the additive baseline constant from $1$ to any $c > 2$ (for example $c = 3$, corresponding to adding $1$ to each oscillatory term) yields a smooth, strictly positive, uniformly coercive elliptic diffusion tensor bounded in $[c - 2, c + 2]$ on $\mathbb{R}^2$.

## Source & Attribution

- **Title**: *Bayesian deep operator learning for homogenized to fine-scale maps for multiscale PDE*
- **Author(s)**: Zecheng Zhang, Christian Moya, Wing Tat Leung, Guang Lin, Hayden Schaeffer
- **Copyright**: Copyright © 2023 Zecheng Zhang, Christian Moya, Wing Tat Leung, Guang Lin, Hayden Schaeffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.14188 (`arXiv:2308.14188`, formalized version `arXiv:2308.14188v1`, submitted 2023-08-27); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems across this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms and zero unproven conjecture hypotheses.

- **Analytical and operator-learning theory (Sections 2–5)**: Formalized in full generality on canonical Euclidean, Banach, continuous-map, Sobolev/Hilbert, and measure-theoretic probability spaces, covering two-scale elliptic homogenization and the coarse-to-fine downscaling operator (Section 2), stacked and unstacked Deep Operator Networks and universal operator approximation (Section 3 and Figure 1), vanilla and patch-based operator learning algorithms with single-point observability obstructions, central finite-difference recovery, nested-patch error monotonicity, and discretization non-invariance (Section 4, Algorithms 1–2, Remarks 1–2, and Figures 2–3), and Bayesian DeepONet posterior inference, Gaussian mixture predictive distributions, aleatoric–epistemic variance decomposition, $M$-ensemble estimators, and two-temperature replica-exchange detailed balance (Section 5).
- **Multiscale PDE benchmarks (Section 6)**: Formalizes the exact analytical PDE operators, boundary conditions, closed-form homogenized/diffusion limits, NH-PINN collocation loss and single-local-basis MsFEM Galerkin coarse projections, nested-patch hierarchies, test meshes, and Bayesian ensemble error bounds for all four numerical benchmark families (Sections 6.1–6.4), culminating in an end-to-end two-dimensional Bayesian Patch-DeepONet master witness (`d2_multiscale_bdon_master_witness`). Empirical stochastic gradient training trajectories (`50`–`100` independent optimization runs reported in Figures 5, 7–9, and 11) are not simulated numerically in Lean.
- **Statement discrepancies**: Four minor statement/notational discrepancies in `arXiv:2308.14188v1` are documented with counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2308.14188v1`) | Module | Principal Formalized Content |
|:--- |:--- |:--- |
| Section 2 (lines 110–186) | `Papers/arxiv_2308_14188/TwoScaleHomogenization.lean` | Divergence-form multiscale elliptic operator `multiscaleEllipticOp`, two-scale ansatz `twoScaleAnsatz`, exact `C^2` chain-rule decomposition `multiscaleEllipticOp_twoScaleEval`, homogenization cascade (`twoScaleAnsatz_cascade_eq_forcing`), periodic 1D ODE constancy (`periodic_ode_isConst_of_pos`), periodic zero-mean unit-cell corrector `IsPeriodicCellCorrector` (instantiated in all dimensions `d ≥ 1` by `isPeriodicCellCorrector_trig`), first-order fine-scale approximation `firstOrderFineApprox`, and linear downscaling operator `downscalingOperator` / `downscalingLinearMap`. |
| Section 3 (lines 190–206; Figure 1) | `Papers/arxiv_2308_14188/DeepONet.lean` | Sensor discretization `sensorDiscretize`, stacked/unstacked architectures `StackedDeepONet` `≃` `UnstackedDeepONet` (`StackedDeepONet.equivUnstacked`), two-layer Chen–Chen realization `chenChenDONRealize`, universal approximation theorems `don_universal_approx`, `don_universal_approx_continuous_norm`, and `don_universal_approx_oneDim` (specialized to `tanh`, `relu`, `exp`, `logisticSigmoid`, and `heavisideStep`), polynomial-activation counterexamples on `C([0, 1], ℝ)`, and the nonlinear Volterra witness `don_volterra_banach_witness`. |
| Section 4 (lines 209–289; Figures 2–3) | `Papers/arxiv_2308_14188/PatchOperatorLearning.lean` | Vanilla single-sensor DON (`vanillaDONEval`, `vanillaEmpiricalLoss`), single-point observability obstruction (`vanilla_single_point_obstruction`, `vanilla_single_point_obstruction_trig`), patch stencils (`PatchStencil`, `patchStencil1D`, `patchStencil2D`, `patchStencil2D_fig2`, `centeredCrossStencil`), central finite-difference DONs (`finiteDiffPatchDON1D`, `finiteDiffPatchDON`) with exact quadratic recovery and $O(\varepsilon h^2)$ `C^3` error bounds, nested-patch infimum loss/error monotonicity (`patchInfEmpiricalLoss_antitone`, `patchInfTestRelL2Error_antitone`, strict `r = 0` to `r = 1` decay), and discretization non-invariance (`patchInput_finrank_ne_of_ne`, `patchDONEval_finiteDiffPatchDON1D_step_mismatch_ne`). |
| Section 5 (lines 293–323) | `Papers/arxiv_2308_14188/BayesianDON.lean` | Factorized Gaussian likelihood `bdonDatasetLikelihood` and MLE–MSE equivalence (`isMaxOn_bdonDatasetLikelihood_iff_isMinOn_mse`), Bayesian parameter posterior `bdonPosteriorMeasure` (`isProbabilityMeasure_bdonPosteriorMeasure`, `bdonPosteriorRN_div_bdonPosteriorRN`), Gaussian-mixture posterior predictive distribution `bdonPredictiveMeasure` (`bdonPredictiveMeasure_eq_withDensity`), laws of total expectation and total variance (`integral_id_bdonPredictiveMeasure`, `variance_id_bdonPredictiveMeasure`), $M$-ensemble estimators (`bdonEnsembleMean`, `bdonEnsembleEpistemicVar`, `bdonFittedGaussian`), discrete relative $\ell^2$ error convexity (`relativeL2Error_bdonMeshEnsembleMean_le`), and two-temperature replica-exchange swap detailed balance (`replicaExchange_detailed_balance`). |
| Sections 6.1 & 6.2 (`main.tex` lines 332–413) | `Papers/arxiv_2308_14188/EllipticBenchmarks.lean` | **6.1 (1D Elliptic)**: $\varepsilon = 1/16$, exact closed-form harmonic average $\bar{a} = \sqrt{39}/10$ (`integral_inv_bench1DUnitPermeability`, `harmonicAverage_bench1DUnitPermeability`), exact homogenized and fine-scale Dirichlet solutions (`bench1DHomogenizedSol`, `bench1DFineSol`), unit-cell corrector `bench1DCorrector` (`isPeriodicCellCorrector_bench1D`), exact Patch-DON recovery (`patchDONEval_finiteDiffPatchDON1D_bench1D_eq`), `16`-node grid `bench1DObsGrid`, and `1`–`9` patch monotonicity (`bench1D_patchInfError_five_sizes_antitone`). **6.2 (2D Single Fast Scale)**: $\varepsilon = 1/8$, uniform ellipticity on $[1, 3]$ (`bench2DSingleFastMatrix_coercive`), smooth `tanh` NH-PINN collocation loss (`bench2D_nhpinn_loss_zero_iff`), $1 \times 1$–$9 \times 9$ patch monotonicity (`bench2D_patchInfError_five_sizes_antitone`), and $\sigma = 0.005$, $M = 100$, $100 \times 100$ mesh B-DON theory (`bench2D_bdon_noisy_posterior_and_ensemble`). |
| Section 6.4 (`main.tex` lines 448–479) | `Papers/arxiv_2308_14188/RadiativeTransfer.lean` | Steady-state multiscale RTE (`rteAdvection`, `rteCollisionOp`, `IsMultiscaleRTESolution`) with normalized spherical measure `rteSphereProbMeasure`, entrant boundary $\Gamma^-$ (`rteInflowBoundary`, `HasRTEInflowDirichletBC`) and left-injected inflow on $[0, 1]^2$, Hilbert expansion (`rteResidual_hilbertAnsatz`, `hilbert_cascade_of_residual_bigO_sq`), Fredholm equivalence with the elliptic diffusion limit $-\nabla_x \cdot (\frac{1}{n\sigma}\nabla_x u_0) = 0$ (`exists_secondCorrector_iff_diffusionOp_eq_zero`, `tendsto_hilbert_diffusion_limit`), and 2D high-contrast channel witness at $\varepsilon = 0.001$ (`rte_channel_benchmark_witness`). |
| Section 6.3, Section 6.4 Mesh Bridge & 2D Synthesis (`main.tex` lines 415–444, 465–471) | `Papers/arxiv_2308_14188/MultiscaleBenchmarks.lean` | **6.3 (2D Eight-Scale Elliptic)**: eight-scale permeability (`bench2DMultiScaleEps`, `bench2DMultiScaleLiteralKappa`, `bench2DMultiScaleShiftedKappa`), baseline-shifted uniform coercivity (`bench2DMultiScaleMatrix_coercive`), single-local-basis MsFEM Galerkin projection and symmetric Céa bound (`msfem_single_basis_galerkin_cea`, `msfem_single_basis_laxMilgram_galerkin`), and five-size $1 \times 1$–$16 \times 16$ patch hierarchy (`bench2DMultiScale_patchInfError_five_sizes_chain`). **6.4 Bridge**: $51 \times 51$ test mesh and `50`-model ensemble bridge (`rte_channel_inflow_and_ensemble_bridge`). **2D Synthesis**: end-to-end joint witness `d2_multiscale_bdon_master_witness`. |
| Paper Umbrella | `Papers/arxiv_2308_14188.lean` | Re-exports all seven modules under `namespace Papers.arxiv_2308_14188`. |

## Building & Verifying

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2308_14188
```
