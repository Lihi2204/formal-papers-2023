# A Data-Dependent Regularization Method Based on the Graph Laplacian (`arXiv:2312.16936v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Davide Bianchi, Davide
Evangelista, Stefano Aleotti, Marco Donatelli, Elena Loli Piccolomini, and Wenbin Li, *A
Data-Dependent Regularization Method Based on the Graph Laplacian*, `arXiv:2312.16936v2`
(`arXiv:2312.16936`), DOI: https://doi.org/10.1137/23m162750x.

### 1. Regularization Factor $\alpha$ in Lemma A.7 (`SECTION_appendix.tex:327-338`)

- **Source statement (`arXiv:2312.16936v2`, Lemma A.7)**:
  For all $\boldsymbol{x} \in X$ and $\boldsymbol{y}^{\delta_{k_1}}, \boldsymbol{y}^{\delta_{k_2}} \in Y$,
  $$\Gamma_{k_1}(\boldsymbol{x}) \le 2\Gamma_{k_2}(\boldsymbol{x}) + \|\boldsymbol{y}^{\delta_{k_1}} - \boldsymbol{y}^{\delta_{k_2}}\|_2^2 + \bigl\|\bigl(\Delta_{\Psi^{\delta_{k_1}}_{\Theta_{k_1}}} - \Delta_{\Psi^{\delta_{k_2}}_{\Theta_{k_2}}}\bigr)\boldsymbol{x}\bigr\|_1.$$
- **Note**:
  In the final step of the proof (`SECTION_appendix.tex:336`), bounding
  $\alpha \|\Delta_{\Psi^{\delta_{k_1}}_{\Theta_{k_1}}} \boldsymbol{x}\|_1 \le \alpha \|\Delta_{\Psi^{\delta_{k_2}}_{\Theta_{k_2}}} \boldsymbol{x}\|_1 + \alpha \|(\Delta_{\Psi^{\delta_{k_1}}_{\Theta_{k_1}}} - \Delta_{\Psi^{\delta_{k_2}}_{\Theta_{k_2}}})\boldsymbol{x}\|_1 \le 2\alpha \|\Delta_{\Psi^{\delta_{k_2}}_{\Theta_{k_2}}} \boldsymbol{x}\|_1 + \alpha \|(\Delta_{\Psi^{\delta_{k_1}}_{\Theta_{k_1}}} - \Delta_{\Psi^{\delta_{k_2}}_{\Theta_{k_2}}})\boldsymbol{x}\|_1$
  omits the factor $\alpha > 0$ on the Laplacian-difference term. When $0 \le \alpha \le 1$, the
  unscaled inequality holds (`Papers.arxiv_2312_16936.lemma_Gamma_inequalities_of_le_one`),
  whereas for $\alpha > 1$ it can fail under all standing hypotheses of the paper.
- **Counterexample (`Papers/arxiv_2312_16936/Convergence.lean`)**:
  `Papers.arxiv_2312_16936.counterexample_lemma_Gamma_inequalities_unscaled` constructs a
  two-node system on `EuclideanSpace ℝ (Fin 2)` with $K = \mathrm{id}$, unit off-diagonal weights,
  Gaussian intensity kernel $h_{\mathrm{i}}(t) = e^{-t^2}$, constant node measure $\mu \equiv 1$,
  identity reconstructor $\Psi(y^\delta) = y^\delta$, $y = 0$, and $\alpha = 100 > 0$, verifying
  all standing hypotheses while exhibiting $y_1 = (0, 0)$, $y_2 = (3, 0)$, and $x = (1, 0)$ for
  which $2\Gamma_{y_2}(x) + \|y_1 - y_2\|_2^2 + \|(\Delta_{y_1} - \Delta_{y_2}) x\|_1 < \Gamma_{y_1}(x)$.
- **Formalization**:
  `Papers.arxiv_2312_16936.lemma_Gamma_inequalities` proves the sharp $\alpha$-scaled bound
  $$\Gamma_{z_1, y_1, \alpha}(x) \le 2\Gamma_{z_2, y_2, \alpha}(x) + \|y_1 - y_2\|_2^2 + \alpha \|(\Delta_{z_1} - \Delta_{z_2}) x\|_1,$$
  which suffices without change for Theorem 3.16 (`Papers.arxiv_2312_16936.thm_stability`), where
  $\alpha > 0$ is fixed.

### 2. Square-Root Scaling of the Frobenius Node Measure in the Proof of Corollary 5.3 (`SECTION_experimental_setup.tex:114-117`)

- **Source proof step (`arXiv:2312.16936v2`, Section 5.4, proof of the corollary at lines 106–119)**:
  For the experimental choices in equation (5.1),
  where $w_{\boldsymbol{x}}(p, q) = \mathbf{1}_{(0, R]}(\|p - q\|_\infty) e^{-|\boldsymbol{x}(p) - \boldsymbol{x}(q)|^2 / \sigma^2}$
  and $\mu_{\boldsymbol{x}}(p) = \sqrt{\sum_{p, q \in P} w_{\boldsymbol{x}}(p, q)^2}$ on an $n$-pixel
  grid ($n = H \cdot W$), line 114 states $\inf_p \{\mu_{\boldsymbol{x}}(p)\} \ge n e^{-\sigma^{-2}}$
  for $\boldsymbol{x}(p) \in [0, 1]$.
- **Note**:
  Because each pixel $q \in P$ has at most $\overline{\kappa} = (2 R + 1)^2$ neighbors within
  $\ell^\infty$ distance $R$, the sum $\sum_{p, q \in P} w_{\boldsymbol{x}}(p, q)^2$ has at most
  $\overline{\kappa} n$ nonzero entries, so taking the square root yields
  $\mu_{\boldsymbol{x}}(p) = \Theta(\sqrt{n})$ rather than $\Theta(n)$ for fixed $R \ge 1$.
- **Counterexample (`Papers/arxiv_2312_16936/ExperimentalSetup.lean`)**:
  `Papers.arxiv_2312_16936.counterexample_frobeniusNodeMeasure_linear_lower_bound` considers the
  $4 \times 4$ pixel grid (`Fin 4 × Fin 4`, $n = 16$) with $R = 1$, $\sigma = 10$, and
  $\boldsymbol{x} = 0 \in [0, 1]^{4 \times 4}$, showing $\mu_0(p) \le 12 < 16 e^{-1 / 100}$.
- **Formalized repair and preservation of the corollary**:
  `Papers.arxiv_2312_16936.sqrt_card_mul_exp_le_frobeniusNodeMeasure_gridLInf` and
  `Papers.arxiv_2312_16936.frobeniusNodeMeasure_gridLInf_le` prove the sharp $\Theta(\sqrt{n})$
  bounds $\sqrt{n}\,e^{-\sigma^{-2}} \le \mu_{\boldsymbol{x}}(p) \le (2 R + 1)\sqrt{n}$. Because
  both $\overline{\mu}_0 \le (2 R + 1)\sqrt{n}$ and $L'' \le 2 \sigma^{-1} (2 R + 1)\sqrt{n}$ are
  $O(\sqrt{n})$ while $\underline{\mu}_z \underline{\mu}_0$ is $\Omega(n)$, their ratio in Lemma A.3
  scales as $O(n^{-1/2}) \le O(1)$, so **Corollary 5.3 itself holds as stated** with the explicit
  dimension-independent constant $c(R, \sigma) = 16 (2 R + 1)^3 e^{2 / \sigma^2} / \sigma$
  (`Papers.arxiv_2312_16936.cor_constant_c_independent_of_n`).

## Source & Attribution

- **Title**: *A Data-Dependent Regularization Method Based on the Graph Laplacian*
- **Author(s)**: Davide Bianchi, Davide Evangelista, Stefano Aleotti, Marco Donatelli, Elena Loli Piccolomini, Wenbin Li
- **Copyright**: Copyright © 2023–2025 Davide Bianchi, Davide Evangelista, Stefano Aleotti, Marco Donatelli, Elena Loli Piccolomini, Wenbin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.16936 (`arXiv:2312.16936v2` / `arXiv:2312.16936`); DOI: https://doi.org/10.1137/23m162750x; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory formalizes the mathematical definitions, examples, lemmas, propositions, theorems,
and corollaries of `arXiv:2312.16936v2` (`graphLa+Ψ`), an adaptive variational regularization
method for finite-dimensional linear inverse problems $K x = y^\delta$ whose $\ell^1$ (and
generalized $\ell^r$) penalty operator $\Delta_{\Psi^\delta_\Theta}$ is the measure-weighted graph
Laplacian induced by a preliminary reconstruction $\Psi^\delta_\Theta = \Psi_{\Theta(\delta, y^\delta)}(y^\delta)$.

Every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with no custom axioms, megatheorems, or unproved conjecture hypotheses. Empirical benchmark
reconstructions, visual comparisons, and solver runtime experiments on the external COULE and Mayo
computed-tomography datasets in Section 6 (including FBP, TV, ISTA, FISTA, NETT, and MM-GKS runs)
are numerical experiments outside theorem scope; the quantitative evaluation metrics (`rre`, `psnr`)
and COULE/Mayo detector geometry are formalized in `ExperimentalSetup.lean`.

## Module Structure

### Shared Library Prerequisites (`PaperLib/`)

- `PaperLib/Combinatorics/WeightedGraph/MeasureLaplacian.lean`: Measure-weighted graph Laplacians
  $(L_{w, \mu} x)(p) = \mu(p)^{-1} \sum_q w(p, q)(x(p) - x(q))$, continuous linear realizations on
  $\ell^2(P)$ and $\ell^1(P)$, discrete Green/Dirichlet energy identities, connected-component
  kernel invariance, $\ell^1$ and operator-norm perturbation bounds, and 2D grid connectivity and
  degree bounds for $\ell^\infty$ and $\ell^1$ threshold weights.
- `PaperLib/Analysis/InnerProductSpace/DiscrepancyPrinciple.lean`: First resolvent identity and
  joint parameter/data perturbation bounds for operator Tikhonov regularization
  $(T^* T + \lambda I)^{-1} T^*$, dual resolvent identity, monotonicity and asymptotic limits of
  the Tikhonov residual norm, and Morozov's discrepancy principle (existence, uniqueness,
  continuity, and Moore–Penrose convergence).
- `PaperLib/Analysis/InnerProductSpace/VariationalTikhonov.lean`: Finite-dimensional variational
  Tikhonov regularization $\frac{1}{2}\|K x - y\|^2 + \alpha \|D x\|$ with varying normed-space
  linear penalty operators $D_k \to D_0$ sharing a common kernel $V$ with $\ker K \cap V = \{0\}$,
  covering coercivity, existence, uniqueness under injectivity, uniform coercivity, regularization
  convergence, and fixed-parameter stability.

### Paper Formalization (`Papers/arxiv_2312_16936/`)

- `Basic.lean` (Sections 2 & 3.1): Model equation solvability (`ExistenceHypothesis`),
  `graphLaplacianL1` and `graphLaplacianLp`, distance- and intensity-induced weights
  (`inducedWeight`, `gaussianIntensity`, `imageGridL1Weight`, `vectorInducedWeight`), Figure 2
  $7 \times 7$ grid nearest-neighbor characterizations, the `graphLa+Ψ` functional
  (`graphLaFunctional`, `graphLaFunctionalLp`), graph-minimizing solutions (`IsGraphMinimizingSol`),
  and standing hypotheses (`PsiConvergence`, `PsiStability`, `NullStability`,
  `UniformNullStability`, Lemma 3.8 `lem_null_stability`, `NullIntersection`,
  `KernelMeasureLipschitz`).
- `Reconstructors.lean` (Examples 3.3, 3.4, A.6 & Sections 4, 5.3): Constant-parameter Lipschitz
  and locally Lipschitz reconstructors, residual ReLU networks (`resNetReconstructor`) and
  noiseless `mseLoss` for `graphLa+Net`, Engl–Hanke–Neubauer regularization operators with
  Moore–Penrose pseudoinverse solutions (`IsRegularizationOperator`, `moorePenroseSol`,
  `ex_regularization_methods`), and standard Tikhonov regularization under Morozov's discrepancy
  principle (`tikhonovReconstructor`, `morozovRule`, `example_Tikhonov_stability`,
  `example_Tikhonov_convergence`).
- `WellPosedness.lean` (Sections 2.1, 3 & Appendix A.1): Vertex-relabeling invariance of $\Delta$,
  connected-component vanishing of the regularizer, Remark 3.6 comparison with $x_{\mathrm{gt}}$,
  Lemma A.1 & Remark A.2 subspace and cocompact/sequential coercivity (`lem_coercivity`,
  `rem_unchanged_coercivity`, `lem_coercivity_lp`), Propositions 3.11 & 3.12 (`prop_existence_min`,
  `prop_well_posedness`, `prop_well_posedness_lp`), Corollary 3.13 (`cor_uniqueness_graphMinimizingSol`,
  `cor_uniqueness_variational`), and Remark 3.14 non-uniqueness without injectivity
  (`rem_nonuniqueness_without_injectivity`).
- `Convergence.lean` (Section 3.1 & Appendix A.2): Lemma A.3 & Remark A.4 explicit $\ell^1$
  perturbation bounds (`norm_inducedLaplacianL1_sub_apply_le_explicit`, `lem_stability`,
  `lem_stability_seq`, `rem_constant_c_const_measure`), Lemma A.5 uniform coercivity
  (`lem_uniform_coercivity`), Theorem 3.15 regularization convergence (`thm_convergence`,
  `thm_convergence_of_unique`, `thm_convergence_lp`), Lemma A.7 $\alpha$-scaled comparison
  inequality and unscaled counterexample (`lemma_Gamma_inequalities`,
  `counterexample_lemma_Gamma_inequalities_unscaled`), Lemma A.8 (`lemma_Lapl_bound`), and
  Theorem 3.16 fixed-parameter stability (`thm_stability`, `thm_stability_of_unique`,
  `thm_stability_lp`).
- `ExperimentalSetup.lean` (Sections 5 & 6): 2D pixel grid lexicographic vectorization
  (`pixelLexEquiv`, `pixelVecIso`), detector pixel count (`detectorPixels`,
  `detectorPixels_coule_mayo`), relative sinogram noise (`noisySinogram`), discrete Radon ray-sum
  operators (`matrixForwardOp`, `IsDiscreteRadonMatrix`, `matrixForwardOp_ones_pos`), equation (5.1)
  $\ell^\infty$-Gaussian weight and Frobenius node measure (`imageGridLInfWeight`,
  `frobeniusNodeMeasure`), Propositions 5.1 & 5.2 (`prop_validity1`, `prop_validity2`),
  Corollary 5.3 dimension-independence of $c$ (`cor_constant_c_independent_of_n`) with sharp
  $\Theta(\sqrt{n})$ Frobenius bounds (`counterexample_frobeniusNodeMeasure_linear_lower_bound`),
  reconstruction metrics (`rre`, `psnr`), and an end-to-end non-injective $3 \times 3 \to \mathbb{R}^6$
  sparse-view CT + `graphLa+Net` instantiation (`ct3x3GraphLaNet_end_to_end`).
