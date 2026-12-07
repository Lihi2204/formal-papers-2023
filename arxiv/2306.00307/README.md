# A Mini-Batch Method for Solving Nonlinear PDEs with Gaussian Processes (`arXiv:2306.00307v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results and proofs of Xianjin Yang and Houman Owhadi,
*A Mini-Batch Method for Solving Nonlinear PDEs with Gaussian Processes* (`arXiv:2306.00307v3`).

## Source & Attribution

- **Title**: *A Mini-Batch Method for Solving Nonlinear PDEs with Gaussian Processes*
- **Author(s)**: Xianjin Yang, Houman Owhadi
- **Copyright**: Copyright © 2023 Xianjin Yang, Houman Owhadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.00307 (`arXiv:2306.00307v3`); DOI: https://doi.org/10.1137/23m1576372; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2306_00307` (across eight standalone modules under
`Papers/arxiv_2306_00307/`), with no external `megatheorem` axioms and no unproved conjecture
hypotheses.

- **Formalized mathematical content**: Sections 2.1–2.2 (nonlinear PDE collocation via Gaussian
  processes, relaxed slack-variable formulation, Remark 2.1 unconstrained-minimizer bounds,
  Algorithm 1, Lemma 2.4 sampling-operator resolvent identities, Lemma 2.5 finite-dimensional
  representer reduction), Sections 3.1–3.3 (normal-cone stationarity bound, Moreau envelope `C¹`
  smoothness, Lemma 3.1 bivariate three-point inequality, Lemma 3.2 algorithmic stability
  generalization bound, Assumptions 1–2 and Remark 3.3, Lemma 3.4 and Corollary 3.5 weak
  convexity, repaired Lemma 3.6 uniform mini-batch stability rate, repaired Proposition 3.8
  conditional Moreau-envelope descent, repaired Corollary 3.9 Moreau envelope differentiability
  and gradient formula, repaired Theorem 3.10 `O(1/K + 1/M)` expected squared Moreau-gradient and
  KKT stationarity rate), and all Appendix A proofs, together with an infinite-dimensional 2D
  Gaussian RBF RKHS witness for Section 4.1's cubic PDE nonlinearity starting from a
  non-stationary initial iterate (`0 < Δ`, `∇φ_{1/ρ}(z₁) ≠ 0`).
- **Statement discrepancies**: Four statement discrepancies in Corollary 3.9,
  Proposition 3.8, Theorem 3.10, and Lemma 3.6 are documented below under
  `## Formalization Notes` with infinite-dimensional Gaussian RKHS counterexamples and sharp
  repaired theorems in `Papers/arxiv_2306_00307/Counterexamples.lean` and
  `Papers/arxiv_2306_00307/CounterexampleStability.lean`.
- **Empirical numerical experiments**: Section 4 presents CPU numerical
  simulations in Python/JAX (loss histories and pointwise error contour plots for a 2D nonlinear
  elliptic PDE and viscous Burgers' equation using `k`-`d` tree nearest-neighbor batches and
  Gauss–Newton inner iterations). While the PDE collocation reduction and the 2D Gaussian RBF RKHS
  cubic reaction setup from Section 4.1 are formalized in `Problem.lean` and `Counterexamples.lean`,
  the empirical plots and numerical solver benchmarks are outside formal theorem scope.

## Formalization Notes

While formalizing the compiled source `MinibatchGP.tex` of
`arXiv:2306.00307v3`, four statement discrepancies were identified; for each, a compiling
counterexample on the infinite-dimensional two-dimensional Gaussian RBF reproducing kernel Hilbert
space `GaussianRKHS2D` and the corresponding sharp repaired theorem (together with all downstream
proofs) are proved under standard Lean axioms.

### 1. Corollary 3.9 (`MinibatchGP.tex`, Section 3.3, `arXiv:2306.00307v3`): proximal parameter condition `\gamma > \mu`

Corollary 3.9 assumes Assumption 2
and `\gamma > 0`, defines `(\hat{u}, \hat{\boldsymbol{z}}) = \mathrm{argmin}_{u \in \mathcal{U},\,
\boldsymbol{z} \in \mathcal{X}} \varphi(u, \boldsymbol{z}) + \frac{\gamma}{2}\lvert \boldsymbol{z} -
\bar{\boldsymbol{z}}\rvert^2`, and concludes both the finite-dimensional Moreau-envelope reduction
`\varphi_{1/\gamma}(\bar{\boldsymbol{z}}) = \min_{\boldsymbol{z} \in \mathcal{X}}
\psi(\boldsymbol{z}) + \frac{\gamma}{2}\lvert \boldsymbol{z} - \bar{\boldsymbol{z}}\rvert^2` and
that `\varphi_{1/\gamma}` is differentiable with gradient `\nabla \varphi_{1/\gamma}(\bar{\boldsymbol{z}})
= \gamma(\bar{\boldsymbol{z}} - \hat{\boldsymbol{z}})`.

As recalled in Section 3.1, the Moreau envelope of a `\mu`-weakly
convex function `\psi` is `C¹`-smooth with gradient `\gamma(\bar{\boldsymbol{z}} -
\hat{\boldsymbol{z}})` when the proximal regularization parameter exceeds the weak-convexity
modulus, i.e., `\gamma > \mu = U_f \mathcal{H}_f` (note that Theorem 3.10 applies
Corollary 3.9 only at `\gamma := \rho > \mu`). When `0 < \gamma \le \mu`, the shifted objective
`\boldsymbol{z} \mapsto \psi(\boldsymbol{z}) + \frac{\gamma}{2}\lvert \boldsymbol{z} -
\bar{\boldsymbol{z}}\rvert^2` need not be convex and can have multiple minimizers, producing a
non-differentiable kink in `\varphi_{1/\gamma}`.

- **Counterexample (`Papers.arxiv_2306_00307.counterexample_nlproxmp_gamma_le_mu`)**: On
  `GaussianRKHS2D` over `\mathbb{R}^2` (`not_finiteDimensional_gaussianRKHS2D`), with `N = 1`,
  `N_1 = 1`, `\phi_1 = \delta_{(1/2, 1/2)}` (`BoundedDualOps` with `L = 1`), `\mathcal{X} = [-1, 1]`,
  `y_1 = 0`, `\lambda = \beta = 1`, and `f_1(z) = 2 - z^2 / 2` (`RegularObservations` with sharp
  constants `U_f = 2`, `\mathcal{H}_f = 1`, `\mu = 2`), at `\gamma = 1 \in (0, \mu]` the envelope
  satisfies `\varphi_1(\bar{z}) = \frac{15}{8} + \frac{1}{2}\bar{z}^2 - \lvert \bar{z}\rvert`
  (`relaxedMoreauEnv_ce1Obs_eq`) and is not differentiable at `0`.
- **Sharp repaired theorems (`MoreauEnvelope.lean`)**: `relaxedMoreauEnv_eq_reducedFullObj` and
  `relaxedMoreauEnv_eq_sInf_reducedFullObj` hold for all `\gamma \in \mathbb{R}`, while
  `hasGradientAt_relaxedMoreauEnv`, `gradient_relaxedMoreauEnv_eq`,
  `differentiable_relaxedMoreauEnv`, and `contDiff_one_relaxedMoreauEnv` are proved under the sharp
  condition `U_f * H_f < gamma`.

### 2. Proposition 3.8 (`MinibatchGP.tex`, Section 3.3 and Appendix A, `arXiv:2306.00307v3`): `\varphi_{1/\rho}(\boldsymbol{z}^k)` on the right-hand side

Proposition 3.8 (Eq. (3.14)) writes
`\varphi_{1/\rho}(\hat{\boldsymbol{z}}^k) - E_k[\varphi_{1/\rho}(\boldsymbol{z}^{k+1})]` on the
right-hand side of the one-step conditional descent inequality. In the Appendix A derivation,
combining `\varphi(\hat{u}^k, \hat{\boldsymbol{z}}^k)` with the conditional expectation bound
yields `\varphi(\hat{u}^k, \hat{\boldsymbol{z}}^k) + \frac{\rho}{2}\lvert
\hat{\boldsymbol{z}}^k - \boldsymbol{z}^k\rvert^2 = \varphi_{1/\rho}(\boldsymbol{z}^k)` (rather
than `\varphi_{1/\rho}(\hat{\boldsymbol{z}}^k)`), which also restores the telescoping sum used in
Theorem 3.10.

- **Counterexamples (`Papers.arxiv_2306_00307.counterexample_pronlmid_hat_rhs`,
  `Papers.arxiv_2306_00307.counterexample_exists_pronlmid_hat_rhs_fixed_batch`)**: On
  `GaussianRKHS2D` with `N = M = K = 1`, `\mathcal{X} = [-1, 1]`, `y_1 = 0`, `\lambda = \beta = 1`,
  `f_1(z) = \frac{1}{2}(z + 2)^2 + 2` (`U_f = \frac{13}{2}`, `\mathcal{H}_f = 1`, `\mu = \frac{13}{2}`),
  `\rho = 7 > \mu`, and `z^1 = -\frac{3}{4}`, one has `\hat{z}^1 = -1 = \mathrm{argmin}_{[-1, 1]}
  \varphi_{1/7}`. Because `N = M = 1`, `replaceEntry` is the identity, so the batch proximal map is
  `\epsilon`-stable for every `\epsilon > 0`; Eq. (3.14) with
  `\varphi_{1/\rho}(\hat{\boldsymbol{z}}^k)` fails at `\gamma_1 = 8`, `\epsilon_1 = 10^{-3}`, and
  no stability constant `C > 0` makes the inequality hold for all `\gamma_k > \rho`.
- **Sharp repaired theorems (`Convergence.lean`)**: `pronlmid_conditional_descent` and
  `exists_pronlmid_conditional_descent` prove the conditional descent inequality with
  `\varphi_{1/\rho}(\boldsymbol{z}^k)` on the right-hand side.

### 3. Theorem 3.10 (`MinibatchGP.tex`, Section 3.3, `arXiv:2306.00307v3`): initial gap `\Delta = \varphi_{1/\rho}(\boldsymbol{z}^1) - \min_{\boldsymbol{z} \in \mathcal{X}} \varphi_{1/\rho}(\boldsymbol{z})`

Theorem 3.10 (Eq. (3.16)) defines
`\Delta = \varphi_{1/\rho}(\hat{\boldsymbol{z}}^1) - \min_{\boldsymbol{z} \in \mathcal{X}}
\varphi_{1/\rho}(\boldsymbol{z})` (and its proof writes `\varphi_{1/\rho}(\hat{\boldsymbol{z}}^1) -
E[\varphi(\boldsymbol{z}^{K+1})]`), inheriting Proposition 3.8's `\varphi_{1/\rho}(\hat{\boldsymbol{z}}^k)`
right-hand side in `MinibatchGP.tex:753` (already refuted with `M = 1 \le N = 1` by
`counterexample_pronlmid_hat_rhs` and `counterexample_exists_pronlmid_hat_rhs_fixed_batch` above).
Summing the repaired one-step inequality from Proposition 3.8 telescopes
`\varphi_{1/\rho}(\boldsymbol{z}^1) - E[\varphi_{1/\rho}(\boldsymbol{z}^{K+1})] \le
\varphi_{1/\rho}(\boldsymbol{z}^1) - \min_{\boldsymbol{z} \in \mathcal{X}}
\varphi_{1/\rho}(\boldsymbol{z})`. (Note also that for the positive convergence theorems, neither
Lemma 3.6's proof in Appendix A nor Theorem 3.10 requires `M \le N`, since mini-batches are i.i.d.
uniform draws with replacement from `\{1, \dots, N\}`; under the standing `M \le N` hypothesis with
fixed problem data, `O(1/N) \le O(1/M)` absorbs fixed-`N` terms into the existential `C / M`
remainder, whereas the `O(1/K)` telescoping step itself relies on `\boldsymbol{z}^1` rather than
`\hat{\boldsymbol{z}}^1`.)

- **Counterexample (`Papers.arxiv_2306_00307.counterexample_nlmt_hat_delta`)**: Under the same
  `GaussianRKHS2D` setup with `f_1(z) = \frac{1}{2}(z + 2)^2 + 2`, `\rho = 7`, `\gamma = 8`,
  `K = 1`, and `z^1 = -\frac{3}{4}`, one has `\hat{z}^1 = -1`, giving `\Delta_{\mathrm{hat}} =
  \varphi_{1/7}(\hat{z}^1) - \min_{[-1, 1]} \varphi_{1/7} = 0`, whereas
  `E[\lvert \nabla \varphi_{1/7}(z^{k^*})\rvert^2] = \frac{49}{16} > 0`; choosing
  `M = \lceil 1600 C \rceil + 1` falsifies Eq. (3.16) with `\Delta_{\mathrm{hat}}`.
- **Sharp repaired theorems (`Convergence.lean`)**: `exists_convergence_rate_algZ`,
  `exists_convergence_rate_algZ_at_min`, and `exists_output_stationarity_rate` establish Theorem 3.10
  with `\Delta = \varphi_{1/\rho}(\boldsymbol{z}^1) - \min_{\boldsymbol{z} \in \mathcal{X}}
  \varphi_{1/\rho}(\boldsymbol{z})` for all `M > 0`, `K > 0`, and `U_f \mathcal{H}_f < \rho < \gamma`.

### 4. Lemma 3.6 & Theorem 3.10 (`MinibatchGP.tex`, Section 3.3 and Appendix A, `arXiv:2306.00307v3`): uniform Lipschitz modulus `G_f` of `f_i` on `\mathcal{X}_i` and quantifier order of `C`

Lemma 3.6 (Eq. (3.11)) states that there exists a constant `C` depending on `\beta, r, \lambda, L`,
and `U_f` (and Theorem 3.10 states `C` depending on `\beta, r, \lambda, L, \mu`) such that
`\widetilde{\operatorname{prox}}_{\varphi/\gamma}^{\mathcal{I}}` is `\epsilon`-stable with
`\epsilon = C / (M \min\{\lambda, \gamma - \mu\})`. In Appendix A (`MinibatchGP.tex:1243-1252`),
bounding `|\varphi(u_1, \boldsymbol{z}_1; \xi) - \varphi(u_2, \boldsymbol{z}_2; \xi)| \le C(\|u_1 -
u_2\|_{\mathcal{U}} + |\boldsymbol{z}_1 - \boldsymbol{z}_2|)` requires bounding `|f_\xi(\boldsymbol{z}_{1,\xi})
- f_\xi(\boldsymbol{z}_{2,\xi})| \le G_f |\boldsymbol{z}_{1,\xi} - \boldsymbol{z}_{2,\xi}|`.
Assumption 2 bounds `|f_i(\boldsymbol{x}) - y_i| \le U_f` and the first-order Taylor remainder by
`\frac{\mathcal{H}_f}{2}|\boldsymbol{w} - \boldsymbol{x}|^2`, which does not uniformly bound
`|\nabla f_i(\boldsymbol{x})|` or the Lipschitz constant of `f_i` across varying `(f, \mathcal{X})`:
rescaling `f_i(z) = 1 + z / \delta + z^2 / 2` on `[-\delta, \delta]` with `\delta = N^{-1/2}`
keeps `U_f = 3`, `\mathcal{H}_f = 1`, `L = 1`, `0 \in \mathcal{X}`, and `\operatorname{diam}(\mathcal{X}) = 2`
fixed while its derivative `1/\delta = \sqrt{N}` grows unboundedly with `N`. (Additionally,
Lemma 3.6's Appendix A bound `|\bar{\boldsymbol{z}}| \le r` uses the standing `0 \in \mathcal{X}`
assumption from Section 2.2.)

- **Counterexample (`Papers.arxiv_2306_00307.counterexample_nlstles_without_lip` in `CounterexampleStability.lean`)**:
  On `GaussianRKHS2D` with `N = 16 M`, `n_i = 1`, `\phi_i = 0` (`L = 1`), `\mathcal{X}_i = [-\delta, \delta]`
  (`\delta = N^{-1/2}`, `0 \in \mathcal{X}_i`, `\operatorname{diam}(\mathcal{X}) = 2`), `y_i = 0`,
  `\lambda = \beta = 1`, and `f_i(z) = 1 + z / \delta + z^2 / 2` (`RegularObservations` with `U_f = 3`,
  `\mathcal{H}_f = 1`), at `\gamma = 4 > 3` the batch proximal map fails `\epsilon`-stability for
  `\epsilon = C / (M \min\{1, 4 - 3\})` for every `C > 0` once `M \ge \lceil 4C \rceil + 1`.
- **Sharp repaired theorems (`Stability.lean` & `Convergence.lean`)**: `exists_isModelProxStable_sampleObj`,
  `exists_convergence_rate_algZ`, `exists_convergence_rate_algZ_at_min`, and
  `exists_output_stationarity_rate` quantify `C > 0` strictly prior to all problem data
  `(U, N, n, \phi, f, y, \mathcal{X}, \mathcal{H}_f)` (as well as `(M, K, \rho, \gamma, \boldsymbol{z}^1)`),
  expressed explicitly via `stabilityConst lam beta r L U_f G_f` and `convergenceConst lam beta r L U_f G_f`,
  under the explicit Lipschitz hypothesis `|f_i(x) - f_i(w)| \le G_f |x - w|` on `\mathcal{X}_i` and
  `0 \in \mathcal{X}`.

## Module Map

| Module | Source Coverage (`MinibatchGP.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2306_00307/Problem.lean` | Sec. 2.1–2.2 (Eqs. (2.4)–(2.9)), Remark 2.1 | `covOp`, `LatentSpace`, `Optimization.productSet`, `isCompact_productSet`, `gpObj`, `relaxedObj`, `sampleObj`, `miniBatchObj`, `miniBatchTupleObj`, `pdeCollocationObj_eq_gpObj`, `norm_sq_le_of_isMinOn_relaxedObj`, `latent_norm_sq_le_of_isMinOn_relaxedObj`, `isMinOn_productSet_iff_isMinOn_univ` |
| `Papers/arxiv_2306_00307/Representer.lean` | Lemma 2.4 (Eqs. (2.13)–(2.14)), Lemma 2.5 (Eqs. (2.15)–(2.17)), Appendix A | `samplingOp`, `gramMatrix`, `bijective_samplingOp_adjoint_comp_add_smul`, `bijective_samplingOp_comp_adjoint_add_smul`, `samplingOp_resolvent_adjoint_eq`, `id_sub_samplingOp_resolvent`, `representerMap`, `reducedBatchObj`, `reducedFullObj`, `isMinOn_miniBatchObj_iff_reducedBatchObj`, `exists_isMinOn_miniBatchObj` |
| `Papers/arxiv_2306_00307/WeakConvexity.lean` | Lemma 3.1 (Eq. (3.1)), Assumption 1, Remark 3.3, Assumption 2 (Eq. (3.9)), Lemma 3.4, Corollary 3.5 | `three_point_of_isBivariateWeaklyConvexOn`, `BoundedDualOps`, `norm_eval_eq_norm_kerFun`, `norm_eval_le_of_isScalarIdKernel`, `boundedDualOps_pointEval_of_isScalarIdKernel`, `boundedDualOps_pdeCollocationFunctional`, `RegularObservations`, `isWeaklyConvexOn_lossTerm`, `isWeaklyConvexOn_avg_lossTerm`, `isBivariateWeaklyConvexOn_miniBatchObj`, `isWeaklyConvexOn_reducedFullObj`, `existsUnique_isMinOn_miniBatchTupleObj`, `existsUnique_isMinOn_relaxedObj` |
| `Papers/arxiv_2306_00307/MoreauEnvelope.lean` | Sec. 3.1, repaired Corollary 3.9 (Eq. (3.15)) | `relaxedMoreauEnv`, `relaxedProx`, `relaxedMoreauEnv_eq_reducedFullObj`, `relaxedMoreauEnv_eq_sInf_reducedFullObj`, `hasGradientAt_relaxedMoreauEnv`, `gradient_relaxedMoreauEnv_eq`, `differentiable_relaxedMoreauEnv`, `norm_relaxedProx_snd_sub_le`, `continuous_relaxedProx_snd`, `contDiff_one_relaxedMoreauEnv`, `exists_isMinOn_relaxedMoreauEnv`, `exists_normalCone_add_gradient_eq_gradient_relaxedMoreauEnv` |
| `Papers/arxiv_2306_00307/Stability.lean` | Sec. 3.2 (Eq. (3.6)), Lemma 3.2 (Eq. (3.7)), repaired Lemma 3.6 (Eqs. (3.10)–(3.11)), Appendix A | `uniformBatchMeasure`, `replaceEntry`, `modelProx`, `IsModelProxStable`, `abs_expectation_tupleAvgModel_sub_expectation_le`, `stabilityConst`, `norm_modelProx_sampleObj_le`, `norm_modelProx_sub_replaceEntry_le`, `exists_isModelProxStable_sampleObj` |
| `Papers/arxiv_2306_00307/Convergence.lean` | Algorithm 1 (Eqs. (2.11)–(2.12)), repaired Proposition 3.8 (Eqs. (3.12)–(3.14)), repaired Theorem 3.10 (Eq. (3.16)), Appendix A | `algZ`, `algU`, `algOutput`, `algMeasure`, `histSigma`, `convergenceConst`, `pronlmid_conditional_descent`, `exists_pronlmid_conditional_descent`, `exists_convergence_rate_algZ`, `exists_convergence_rate_algZ_at_min`, `exists_output_stationarity_rate` |
| `Papers/arxiv_2306_00307/Counterexamples.lean` | Sec. 4.1 witness & `## Formalization Notes` counterexamples 1–3 | `GaussianRKHS2D`, `not_finiteDimensional_gaussianRKHS2D`, `counterexample_nlproxmp_gamma_le_mu`, `counterexample_pronlmid_hat_rhs`, `counterexample_exists_pronlmid_hat_rhs_fixed_batch`, `counterexample_nlmt_hat_delta`, `cubicInit2`, `cubic_collocation_rkhs_witness` |
| `Papers/arxiv_2306_00307/CounterexampleStability.lean` | `## Formalization Notes` counterexample 4 (Lemma 3.6, Eq. (3.11)) | `counterexample_nlstles_without_lip` |
