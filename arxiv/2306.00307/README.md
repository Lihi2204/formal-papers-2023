# A Mini-Batch Method for Solving Nonlinear PDEs with Gaussian Processes (`arXiv:2306.00307v3`)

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

All declarations live inside `namespace Papers.arxiv_2306_00307` (exported via
`Papers/arxiv_2306_00307.lean`), with no external `megatheorem` axioms and no unproved conjecture
hypotheses.

- **Formalized mathematical content**: Sections 2.1–2.2 (nonlinear PDE collocation via Gaussian
  processes, relaxed slack-variable formulation, Remark 2.1 unconstrained-minimizer bounds,
  Algorithm 1, Lemma 2.4 sampling-operator resolvent identities, Lemma 2.5 finite-dimensional
  representer reduction), Sections 3.1–3.3 (normal-cone stationarity bound, Moreau envelope `C¹`
  smoothness, Lemma 3.1 bivariate three-point inequality, Lemma 3.2 algorithmic stability
  generalization bound, Assumptions 1–2 and Remark 3.3, Lemma 3.4 and Corollary 3.5 weak
  convexity, Lemma 3.6 uniform mini-batch stability rate, repaired Proposition 3.8 conditional
  Moreau-envelope descent, repaired Corollary 3.9 Moreau envelope differentiability and gradient
  formula, repaired Theorem 3.10 `O(1/K + 1/M)` expected squared Moreau-gradient and KKT
  stationarity rate), and all Appendix A proofs, together with an infinite-dimensional 2D Gaussian
  RBF RKHS witness for Section 4.1's cubic PDE nonlinearity starting from a non-stationary initial
  iterate (`0 < Δ`, `∇φ_{1/ρ}(z₁) ≠ 0`).
- **Statement discrepancies**: Three statement discrepancies in Corollary 3.9,
  Proposition 3.8, and Theorem 3.10 are documented below under
  `## Formalization Notes` with infinite-dimensional Gaussian RKHS counterexamples and sharp
  repaired theorems in `Papers/arxiv_2306_00307/Counterexamples.lean`.
- **Empirical numerical experiments**: Section 4 presents CPU numerical
  simulations in Python/JAX (loss histories and pointwise error contour plots for a 2D nonlinear
  elliptic PDE and viscous Burgers' equation using `k`-`d` tree nearest-neighbor batches and
  Gauss–Newton inner iterations). While the PDE collocation reduction and the 2D Gaussian RBF RKHS
  cubic reaction setup from Section 4.1 are formalized in `Problem.lean` and `Counterexamples.lean`,
  the empirical plots and numerical solver benchmarks are outside formal theorem scope.

## Formalization Notes

While formalizing the compiled source `MinibatchGP.tex` of
`arXiv:2306.00307v3`, three statement discrepancies were identified; for each, a compiling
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

Proposition 3.8 (Eq. (3.12)) writes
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
  `\epsilon`-stable for every `\epsilon > 0`; Eq. (3.12) with
  `\varphi_{1/\rho}(\hat{\boldsymbol{z}}^k)` fails at `\gamma_1 = 8`, `\epsilon_1 = 10^{-3}`, and
  no stability constant `C > 0` makes the inequality hold for all `\gamma_k > \rho`.
- **Sharp repaired theorems (`Convergence.lean`)**: `pronlmid_conditional_descent` and
  `exists_pronlmid_conditional_descent` prove the conditional descent inequality with
  `\varphi_{1/\rho}(\boldsymbol{z}^k)` on the right-hand side.

### 3. Theorem 3.10 (`MinibatchGP.tex`, Section 3.3, `arXiv:2306.00307v3`): initial gap `\Delta = \varphi_{1/\rho}(\boldsymbol{z}^1) - \min_{\boldsymbol{z} \in \mathcal{X}} \varphi_{1/\rho}(\boldsymbol{z})`

Theorem 3.10 (Eq. (3.14)) defines
`\Delta = \varphi_{1/\rho}(\hat{\boldsymbol{z}}^1) - \min_{\boldsymbol{z} \in \mathcal{X}}
\varphi_{1/\rho}(\boldsymbol{z})` (and its proof writes `\varphi_{1/\rho}(\hat{\boldsymbol{z}}^1) -
E[\varphi(\boldsymbol{z}^{K+1})]`). Summing the repaired one-step inequality from Proposition 3.8
telescopes `\varphi_{1/\rho}(\boldsymbol{z}^1) - E[\varphi_{1/\rho}(\boldsymbol{z}^{K+1})] \le
\varphi_{1/\rho}(\boldsymbol{z}^1) - \min_{\boldsymbol{z} \in \mathcal{X}}
\varphi_{1/\rho}(\boldsymbol{z})`. (Note also that neither Lemma 3.6's proof in
Appendix A nor Theorem 3.10 requires `M \le N`, since mini-batches are
i.i.d. uniform draws with replacement from `\{1, \dots, N\}`.)

- **Counterexample (`Papers.arxiv_2306_00307.counterexample_nlmt_hat_delta`)**: Under the same
  `GaussianRKHS2D` setup with `f_1(z) = \frac{1}{2}(z + 2)^2 + 2`, `\rho = 7`, `\gamma = 8`,
  `K = 1`, and `z^1 = -\frac{3}{4}`, one has `\hat{z}^1 = -1`, giving `\Delta_{\mathrm{hat}} =
  \varphi_{1/7}(\hat{z}^1) - \min_{[-1, 1]} \varphi_{1/7} = 0`, whereas
  `E[\lvert \nabla \varphi_{1/7}(z^{k^*})\rvert^2] = \frac{49}{16} > 0`; choosing
  `M = \lceil 1600 C \rceil + 1` falsifies Eq. (3.14) with `\Delta_{\mathrm{hat}}`.
- **Sharp repaired theorems (`Convergence.lean`)**: `exists_convergence_rate_algZ`,
  `exists_convergence_rate_algZ_at_min`, and `exists_output_stationarity_rate` establish Theorem 3.10
  with `\Delta = \varphi_{1/\rho}(\boldsymbol{z}^1) - \min_{\boldsymbol{z} \in \mathcal{X}}
  \varphi_{1/\rho}(\boldsymbol{z})` for all `M > 0`, `K > 0`, and `U_f \mathcal{H}_f < \rho < \gamma`.

## Module Map

| Module | Source Coverage (`MinibatchGP.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2306_00307/Problem.lean` | Sec. 2.1–2.2 (Eqs. (2.3)–(2.6), (2.8)), Remark 2.1 | `covOp`, `LatentSpace`, `Optimization.productSet`, `isCompact_productSet`, `gpObj`, `relaxedObj`, `sampleObj`, `miniBatchObj`, `miniBatchTupleObj`, `pdeCollocationObj_eq_gpObj`, `norm_sq_le_of_isMinOn_relaxedObj`, `latent_norm_sq_le_of_isMinOn_relaxedObj`, `isMinOn_productSet_iff_isMinOn_univ` |
| `Papers/arxiv_2306_00307/Representer.lean` | Lemma 2.4 (Eqs. (2.11)–(2.12)), Lemma 2.5, Appendix A | `samplingOp`, `gramMatrix`, `bijective_samplingOp_adjoint_comp_add_smul`, `bijective_samplingOp_comp_adjoint_add_smul`, `samplingOp_resolvent_adjoint_eq`, `id_sub_samplingOp_resolvent`, `representerMap`, `reducedBatchObj`, `reducedFullObj`, `isMinOn_miniBatchObj_iff_reducedBatchObj`, `exists_isMinOn_miniBatchObj` |
| `Papers/arxiv_2306_00307/WeakConvexity.lean` | Lemma 3.1, Assumption 1, Remark 3.3, Assumption 2, Lemma 3.4, Corollary 3.5 | `three_point_of_isBivariateWeaklyConvexOn`, `BoundedDualOps`, `norm_eval_eq_norm_kerFun`, `norm_eval_le_of_isScalarIdKernel`, `boundedDualOps_pointEval_of_isScalarIdKernel`, `boundedDualOps_pdeCollocationFunctional`, `RegularObservations`, `isWeaklyConvexOn_lossTerm`, `isWeaklyConvexOn_avg_lossTerm`, `isBivariateWeaklyConvexOn_miniBatchObj`, `isWeaklyConvexOn_reducedFullObj`, `existsUnique_isMinOn_miniBatchTupleObj`, `existsUnique_isMinOn_relaxedObj` |
| `Papers/arxiv_2306_00307/MoreauEnvelope.lean` | Sec. 3.1, repaired Corollary 3.9 (Eq. (3.13)) | `relaxedMoreauEnv`, `relaxedProx`, `relaxedMoreauEnv_eq_reducedFullObj`, `relaxedMoreauEnv_eq_sInf_reducedFullObj`, `hasGradientAt_relaxedMoreauEnv`, `gradient_relaxedMoreauEnv_eq`, `differentiable_relaxedMoreauEnv`, `norm_relaxedProx_snd_sub_le`, `continuous_relaxedProx_snd`, `contDiff_one_relaxedMoreauEnv`, `exists_isMinOn_relaxedMoreauEnv`, `exists_normalCone_add_gradient_eq_gradient_relaxedMoreauEnv` |
| `Papers/arxiv_2306_00307/Stability.lean` | Sec. 3.2 (Eq. (3.4)), Lemma 3.2, Lemma 3.6, Appendix A | `uniformBatchMeasure`, `replaceEntry`, `modelProx`, `IsModelProxStable`, `abs_expectation_tupleAvgModel_sub_expectation_le`, `norm_modelProx_sampleObj_le`, `norm_modelProx_sub_replaceEntry_le`, `exists_isModelProxStable_sampleObj` |
| `Papers/arxiv_2306_00307/Convergence.lean` | Algorithm 1, repaired Proposition 3.8 (Eq. (3.12)), repaired Theorem 3.10 (Eq. (3.14)), Appendix A | `algZ`, `algU`, `algOutput`, `algMeasure`, `histSigma`, `pronlmid_conditional_descent`, `exists_pronlmid_conditional_descent`, `exists_convergence_rate_algZ`, `exists_convergence_rate_algZ_at_min`, `exists_output_stationarity_rate` |
| `Papers/arxiv_2306_00307/Counterexamples.lean` | Sec. 4.1 witness & `## Formalization Notes` counterexamples | `GaussianRKHS2D`, `not_finiteDimensional_gaussianRKHS2D`, `counterexample_nlproxmp_gamma_le_mu`, `counterexample_pronlmid_hat_rhs`, `counterexample_exists_pronlmid_hat_rhs_fixed_batch`, `counterexample_nlmt_hat_delta`, `cubicInit2`, `cubic_collocation_rkhs_witness` |
