# Decentralized Entropic Optimal Transport for Distributed Distribution Comparison (`arXiv:2301.12065`)

This package formalizes all theoretical definitions, algorithms, lemmas, and theorems of
Xiangfeng Wang, Hongteng Xu, and Moyi Yang,
*"Decentralized Entropic Optimal Transport for Distributed Distribution Comparison"*
(`arXiv:2301.12065`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero megatheorem axioms. Where literal inequalities or
unconstrained assumptions in the source preprint require refinement (Theorem 1, Assumption 3 /
Lemma 1, and kernel Lipschitzness / regime hypotheses in Theorem 3), the package includes both
machine-checked counterexample/inconsistency theorems and sharp repaired theorems, documented in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Decentralized Entropic Optimal Transport for Distributed Distribution Comparison*
- **Author(s)**: Xiangfeng Wang, Hongteng Xu, Moyi Yang
- **Copyright**: Copyright © 2023 Xiangfeng Wang, Hongteng Xu, Moyi Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.12065 (`arXiv:2301.12065`); arXiv:2301.12065
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2301_12065` and are re-exported by
`Papers/arxiv_2301_12065.lean`:

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2301_12065.Defs` | Simplices, storage/communication protocols, mixture measures, continuous/discrete dual objectives, sample objectives/gradients, GIP and approximate kernels, and Euclidean Gibbs kernel API. |
| `Papers.arxiv_2301_12065.ApproxError` | Storage-protocol exactness (`surrogateEOT_storage_eq_entropicTransportCost`), discrete/continuous equivalence, literal Theorem 1 counterexamples, and sharp potential-range repairs. |
| `Papers.arxiv_2301_12065.ApproxErrorRepair` | Optimal Kantorovich potential existence under positive density ratios, `protocolErrorConst`, unconditional repaired Theorem 1 (`approx_error_repaired`, `approx_error_repaired_literal`), and non-vacuity witness. |
| `Papers.arxiv_2301_12065.KernelApprox` | Algorithm 1 (`Algo-Kernel`), Sheppard's formula (`integral_binaryFeature_mul_stdGaussian`), Hoeffding concentration, Theorem 2 in Frobenius (`thm_kernel_approx_frobenius`) and operator (`thm_kernel_approx_opNorm`) norms, and non-vacuity witness. |
| `Papers.arxiv_2301_12065.MRBCD` | Algorithm 2 (`Algo-MRBCD`), dual objective concavity, unconstrained Assumption 3 inconsistency (`assumption3_inconsistent_unconstrained`), unbiased stochastic gradients (`mrbcdStochGrad_unbiased`), and Lemma 1 (`le_algorithm_error_sharp`, `le_algorithm_error`, `le_algorithm_error_diminishing`). |
| `Papers.arxiv_2301_12065.DualExistence` | Compact dual box `dualBox`, clamping projection `dualBoxProj`, Sinkhorn optimal attainment inside the box (`exists_optSampleDualObj_in_dualBox`), uniform stochastic gradient bound, elementary kernel Lipschitz bound (`optSampleDualObj_lipschitz_in_kernel`), 1D singularity (`optSampleDualObj_one_eq_neg_log`), and Lemma 1 non-vacuity witness. |
| `Papers.arxiv_2301_12065.ErrorBound` | Local empirical-measure bridge (`commLiteralDualObj_emp_eq_sampleDualObj`, `optSampleDualObj_eq_surrogateLiteralEOT_emp`), Theorem 3 in explicit (`thm_error_bound_explicit`) and asymptotic (`thm_error_bound`) forms, self-contained Euclidean instantiation (`thm_error_bound_euclidean`), and Theorem 3 non-vacuity witness. |

## Paper-to-Lean Mapping

Every compiled mathematical definition, algorithm, assumption, lemma, and theorem in
`main.tex` is mapped below:

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2301_12065` | Status |
| :--- | :--- | :--- |
| Hierarchical storage model & protocol (`eq:data`, `L706-722`) | `IsSimplex`, `IsPosSimplex`, `storageProtocol`, `mixtureMeasure`, `isProbabilityMeasure_mixtureMeasure` | Faithful |
| Dual EOT & integrand (`eq:dual-eot`, `eq:f-varepsilon`, `L725-738`) | `literalDualValue`, `literalDualValue_eq_sub`, `commDualObj_storage_eq_entropicDualValue`, `surrogateEOT_storage_eq_entropicTransportCost` | Faithful (built on `TauCeti.entropicDualValue` / `entropicTransportCost`; see Notes) |
| Communication protocol & surrogate EOT (`eq:dual-eot2`, `L744-758`) | `IsCommProtocol`, `protocolMismatch`, `commDualObj`, `commLiteralDualObj`, `surrogateEOTCont`, `surrogateLiteralEOTCont`, `surrogateEOT`, `surrogateLiteralEOT`, `surrogateEOTCont_eq_surrogateEOT_of_discrete` | Faithful |
| **Theorem 1** (`thm:approx_error`, `L760-768`, proof `L1188-1212`) | Counterexamples: `thm_approx_error_counterexample_normalized`, `thm_approx_error_counterexample_literal`. Repairs: `approx_error_of_range_bound`, `approx_error_of_nonneg_local`, `approx_error_repaired`, `approx_error_repaired_literal`, `approx_error_repaired_nonvacuity` | Repaired with compiling counterexamples (see Notes) |
| Sample-based dual objective & gradients (`eq:sample-eot`, `eq:grads_f`, `L776-798`) | `SrcIdx`, `TgtIdx`, `localSampleObj`, `sampleDualObj`, `sampleDualObjNorm`, `localGradU`, `localGradV`, `sampleGradU`, `sampleGradV`, `optSampleDualObj`, `commLiteralDualObj_emp_eq_sampleDualObj` | Faithful |
| GIP kernel, binary features & **Algorithm 1** (`eq:GIP`, `eq:Amat`, `eq:Kmat`, `Algo-Kernel`, `L811-859`) | `gipKernel`, `gipKernelMatrix`, `binaryFeature`, `approxAngle`, `approxKernel`, `approxKernelMatrix`, `euclideanGibbsG`, `gipKernel_euclideanGibbsG`, `srcBinaryMatrix`, `tgtBinaryMatrix`, `algoKernelBlock`, `algoKernelBlock_eq_approxKernelMatrix` | Faithful |
| **Theorem 2** (`thm:kernel-approx`, Assumptions 1–2, `L871-878`, proof `L1214-1234`) | `frobeniusNorm`, `kernelApproxBound`, `integral_binaryFeature_mul_stdGaussian`, `prob_abs_approxAngle_sub_angle_ge_le`, `thm_kernel_approx_frobenius`, `thm_kernel_approx_opNorm`, `thm_kernel_approx_nonvacuity` | Generalizes (omits unnecessary Assumption 2; proved in both Frobenius and operator norms) |
| **Algorithm 2** (`Algo-MRBCD`, `eq:update_dual`, `L884-925`) | `DualSpace`, `dualObj`, `fullGrad`, `MRBCDStep`, `rowCond`, `colCond`, `mrbcdStepWeight`, `mrbcdTrajWeight`, `mrbcdStochGrad`, `mrbcdStochGrad_unbiased`, `mrbcdIter`, `mrbcdAvg` | Faithful (projected onto closed convex domain `C`) |
| **Assumption 3** & **Lemma 1** (`le:algorithm-error`, `eq:convergence-theorem`, `L946-962`) | Unconstrained inconsistency: `assumption3_inconsistent_unconstrained`. Repaired convergence: `le_algorithm_error_sharp`, `le_algorithm_error`, `le_algorithm_error_diminishing`. Concrete box instantiation: `dualBox`, `dualBoxProj`, `exists_optSampleDualObj_in_dualBox`, `norm_mrbcdStochGrad_le_on_dualBox`, `le_algorithm_error_nonvacuity` | Repaired via convex-domain projection with compiling inconsistency proof (see Notes) |
| Kernel sensitivity (`L1257-1267`) | `optSampleDualObj_lipschitz_in_kernel` (under `k_min > 0`), `optSampleDualObj_one_eq_neg_log` (necessity of `k_min > 0`) | Repaired with explicit constant `ε / k_min` (see Notes) |
| **Theorem 3** (`thm:error-bound`, `eq:expect-error-bound`, `eq:expect-error-bound2`, `L972-992`, proof `L1238-1280`) | `thm_error_bound_explicit` (all `P ≥ 1`), `thm_error_bound` (`P ≥ log(2(N+M)/δ)`), `thm_error_bound_euclidean` (self-contained Euclidean instantiation), `thm_error_bound_nonvacuity` | Repaired (combines repaired Theorem 1, Theorem 2, Lemma 1, and `k_min > 0`; see Notes) |

## Upstream Library Reuse

This formalization builds directly on canonical objects and theorems from `Mathlib`, `TauCeti`,
`Cslib`, and `CslibFrontier`:

- **`TauCeti.MeasureTheory.OptimalTransport.Entropic.{Basic,Duality,SchroedingerSystem,Stability}`**:
  `TauCeti.entropicTransportCost`, `TauCeti.entropicDualValue`, `TauCeti.entropicGibbsFactor`,
  and strong entropic duality / Schrödinger potential machinery.
- **`TauCeti.Analysis.Matrix.EntrywiseOpNorm`**:
  `Matrix.norm_toEuclideanLin_le_of_entry_le` for the Euclidean operator-norm bound in
  `thm_kernel_approx_opNorm`.
- **`TauCeti.Data.Matrix.Scaling.Basic`**:
  `Matrix.HasMarginals`, `Matrix.relEntropy`, `Matrix.isCompact_setOf_nonneg_hasMarginals`,
  `Matrix.continuous_relEntropy`, and `Matrix.exists_isDiagonalScaling_of_relEntropy_minOn_support`
  for Sinkhorn optimal dual attainment in `DualExistence.lean`.
- **`CslibFrontier.Foundations.Probability.Gaussian.{Multivariate,Sheppard}`**:
  `stdGaussian_inner_mem_le` and `measureReal_stdGaussian_zero_mem_uIoc_eq_angle` for Sheppard's
  half-space expectation in `KernelApprox.lean`.
- **`CslibFrontier.Probability.SubGaussian`**:
  `Cslib.Probability.hasSubgaussianMGF_integral_sub_sum_div` for Hoeffding concentration of
  `approxAngle`.
- **`CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent`**:
  `Cslib.MachineLearning.OnlineLearning.OCO.IsPythagoreanProjection`, `ogd`, `ogd_mem`,
  `ogd_sum_inner_le_of_const`, and `ogd_sum_inner_le_sqrt` for MRBCD regret and convergence in
  `MRBCD.lean` and `DualExistence.lean`.
- **`Mathlib`**:
  `EuclideanSpace`, `InnerProductGeometry.angle`, `ProbabilityTheory.stdGaussian`,
  `Matrix.frobeniusNormedAddCommGroup`, `HasSubgaussianMGF.measure_ge_le`, and Bochner/measure
  theory infrastructure.

## Formalization Notes

All line references below refer to `main.tex` (`arXiv:2301.12065`).

1. **Protocol-mismatch bound in Theorem 1 (`thm:approx_error`, `main.tex:760-768`, proof `L1188-1212`)**:
   In the proof at `main.tex:1201`, the sum $\sum_{i,j} (e_{ij} - p_i q_j) g_{ij}$ (with
   $g_{ij} = \mathbb{E}_{\mu_i \otimes \gamma_j}[f_\varepsilon(\cdot, u, v)]$) is bounded above by
   $\sum_{i,j} |e_{ij} - p_i q_j| \max g_{ij}$. When some terms have $e_{ij} < p_i q_j$ and
   $g_{ij} < 0$, the product $(e_{ij} - p_i q_j) g_{ij}$ is positive and can exceed
   $|e_{ij} - p_i q_j| W_\varepsilon(\mu_i, \gamma_j)$. The literal inequality
   $|\widetilde{W}_\varepsilon(\mu, \gamma) - W_\varepsilon(\mu, \gamma)| \le \tau \sigma$
   therefore fails in general, under both the $+\varepsilon$-normalized `TauCeti` EOT convention
   (`Papers.arxiv_2301_12065.thm_approx_error_counterexample_normalized`, with $I = J = 2$,
   $\varepsilon = 1$, $p = q = (1/2, 1/2)$, cost matrix $\begin{psmallmatrix}0 & 6 \\ 6 & 0\end{psmallmatrix}$)
   and the paper's literal $-\varepsilon$-shifted dual objective (`eq:dual-eot`,
   `Papers.arxiv_2301_12065.thm_approx_error_counterexample_literal`).

   *Repair*: Because $\sum_{i,j} (e_{ij} - p_i q_j) = 0$, the discrepancy is controlled by the
   oscillation (or uniform magnitude) of the local dual values at optimal potentials.
   `Papers.arxiv_2301_12065.approx_error_of_range_bound` establishes the sharp bound
   $\frac{1}{2}(U - L)\sigma$ whenever optimal potentials have local values in $[L, U]$ (and
   `approx_error_of_nonneg_local` recovers $\tau \sigma$ when local values are nonnegative). Under
   bounded cost $c \le B$ and positive storage weights $p_i q_j \ge m_0 > 0$,
   `Papers.arxiv_2301_12065.exists_optimal_potentials_of_density_ratio` constructs optimal
   potentials with explicit bounded range, yielding the unconditional bound
   $|\widetilde{W}_\varepsilon - W_\varepsilon| \le \text{protocolErrorConst}(B, \varepsilon, m_0) \cdot \sigma$
   in `approx_error_repaired` and `approx_error_repaired_literal` (with joint non-vacuity witness
   `approx_error_repaired_nonvacuity`).

2. **Assumption 3 and projected MRBCD in Lemma 1 (`le:algorithm-error`, `main.tex:946-962`)**:
   Assumption 3 (`main.tex:946`) assumes a global gradient bound
   $\|\nabla_{u,v} F_\varepsilon\|_2 \le R$ on $\mathbb{R}^N \times \mathbb{R}^M$. However, the
   partial derivative of $F_\varepsilon$ contains $-\exp((u_a + v_b)/\varepsilon) K_{ab}$, which is
   unbounded as $u_a \to +\infty$ whenever any $e_{ij} > 0$ and $K_{ab} > 0$. This unconstrained
   inconsistency is proved in `Papers.arxiv_2301_12065.assumption3_inconsistent_unconstrained`.

   *Repair*: Following projected stochastic mirror/gradient descent, Algorithm 2 (`mrbcdIter`) is
   formalized with a Pythagorean projection `proj` onto a closed convex domain $C \subseteq \mathbb{R}^N \times \mathbb{R}^M$
   containing an optimal pair $(u^*, v^*)$, where the stochastic gradient norm bound holds on $C$.
   Both the constant-step Wang–Banerjee bound (`le_algorithm_error_sharp`, `le_algorithm_error`,
   matching `eq:convergence-theorem`) and Algorithm 2's diminishing step size
   $\eta_s = \eta / \sqrt{s+1}$ (`main.tex:890, 924`, proved in `le_algorithm_error_diminishing`)
   are established. Moreover, `DualExistence.lean` explicitly constructs the compact box
   `dualBox B₀` and clamping projection `dualBoxProj B₀`, proving both optimal attainment inside
   `dualBox B₀` (`exists_optSampleDualObj_in_dualBox`) and a uniform stochastic gradient norm bound
   (`norm_mrbcdStochGrad_le_on_dualBox`) whenever $E_{ij} \ge m_E > 0$ and
   $0 < k_{\min} \le K_{ab} \le k_{\max}$, verified by `le_algorithm_error_nonvacuity`. Note also
   that Algorithm 2 (`main.tex:889`) runs $t = 0, 1, \dots, T$, so `mrbcdAvg` averages the $t$
   iterates indexed $s = 0, \dots, t - 1$.

3. **Kernel sensitivity and asymptotic regime in Theorem 3 (`thm:error-bound`, `main.tex:972-992, 1238-1280`)**:
   - *Positive kernel lower bound*: At `main.tex:1261-1266`, the optimal value function
     $\phi(K) = \max_{u,v} F_\varepsilon(u, v; K, E)$ is asserted to be globally $L_\kappa$-Lipschitz
     in $K$. For a single source and target sample ($I = J = N_0 = M_0 = 1$),
     `Papers.arxiv_2301_12065.optSampleDualObj_one_eq_neg_log` shows
     $\phi(k) = -\varepsilon \log k - \varepsilon$, whose derivative $-\varepsilon/k$ diverges as
     $k \to 0^+$. Assuming $K_{ab}, \widehat{K}_{ab} \ge k_{\min} > 0$,
     `Papers.arxiv_2301_12065.optSampleDualObj_lipschitz_in_kernel` proves directly from Sinkhorn
     optimal scaling (without external parametric-optimization axioms) that
     $|\phi(\widehat{K}) - \phi(K)| \le (\varepsilon / k_{\min}) \|\widehat{K} - K\|_F$.
   - *Regime for simplified asymptotic bound*: Equation `eq:expect-error-bound2` (`main.tex:1276`)
     holds for all $P \ge 1$ (`thm_error_bound_explicit` and the fully self-contained Euclidean
     instantiation `thm_error_bound_euclidean`). Passing to the simplified bound
     `eq:expect-error-bound` (`main.tex:979, 1278`), which absorbs the $\frac{1}{P}\log\frac{2(N+M)}{\delta}$
     term into $\sqrt{\frac{1}{P}\log\frac{2(N+M)}{\delta}}$, holds in the regime
     $\log(2(N+M)/\delta) \le P$, formalized in `thm_error_bound`.

4. **Dual normalization shift and Theorem 2 (`thm:kernel-approx`, `main.tex:725-738, 871-878`)**:
   - The Fenchel dual written in `eq:dual-eot` (`main.tex:728`) omits the $+\varepsilon$ constant
     present in the standard normalized EOT dual `TauCeti.entropicDualValue` (corresponding to
     relative entropy $\operatorname{KL}(\pi \| \mu \otimes \gamma) \ge 0$), shifting the objective
     by exactly $-\varepsilon$. Both versions are tracked explicitly (`surrogateEOT` vs.
     `surrogateLiteralEOT`, linked by `surrogateLiteralEOT_eq_sub` and
     `surrogateLiteralEOT_storage_emp_eq_sub`).
   - Theorem 2 is proved directly from Sheppard's formula and Hoeffding's inequality in both
     Frobenius norm (`thm_kernel_approx_frobenius`) and Euclidean operator norm
     (`thm_kernel_approx_opNorm`) without needing Assumption 2 (`main.tex:872`, $|\kappa|, |\hat{\kappa}| \le b$).
     The formal statements include the domain requirement $x_n \ne 0, y_m \ne 0$ for the angle
     $\phi(x, y) = \arccos(\langle x, y \rangle / (\|x\| \|y\|))$ in `eq:GIP` (`main.tex:816`).
