# Formalization of *Sampling-based methods for multi-block optimization problems over transport polytopes* (`arXiv:2306.16763`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `MBOTP-Sampling.tex`
of Yukuan Hu, Mengyu Li, Xin Liu, and Cheng Meng, *"Sampling-based methods for multi-block
optimization problems over transport polytopes"*, `arXiv:2306.16763` (*Mathematics of Computation*,
2024, DOI `10.1090/mcom/3989`). Every counterexample and amended statement is proved under
standard Lean axioms inside `namespace Papers.arxiv_2306_16763`.

---

### 1. Unit Marginal Mass Normalization in Lemma 1 and Theorem 1

- **Source location (`arXiv:2306.16763`)**: Appendix A, Lemma 1 (`MBOTP-Sampling.tex` lines
  1435–1441) and Section 4, Theorem 1 (Eq. (4.2), lines 751–768).
- **Note**: Section 1 (inline transport polytope definition, line 214, beside Eq. (1.1)) requires
  only equal nonnegative marginal sums `a_i^\top 1_{m_i} = b_i^\top 1_{n_i}`, while unit
  normalization `a_i^\top 1_{m_i} = b_i^\top 1_{n_i} = 1` is introduced later in Section 4,
  Assumption 2(ii) (line 797). For marginals of total mass `M > e` (for example `a = b = (2, 2)` of
  total mass `4`), the negative entropy `h(T) = \sum_{j,k} t_{jk}(\log t_{jk} - 1)` satisfies
  `h(a b^\top) > 0`, making `-\lambda h(a b^\top) < 0` in Lemma 1 and
  `\bar{h} = -\min_i h(a_i b_i^\top) < 0` in Theorem 1, so the stated upper bounds can become
  strictly negative while `0 \le \langle W, T'' - T' \rangle` and `0 \le R(X^{(t)})`.
- **Lean counterexamples**:
  - `Papers.arxiv_2306_16763.lemma_entropy_error_counterexample_nonunit` (`EntropyResidual.lean`)
  - `Papers.arxiv_2306_16763.eralm_counterexample_nonunit_mass` (`EralmConvergence.lean`)
- **Amended statements**: `Papers.arxiv_2306_16763.entropy_error_bounds`,
  `Papers.arxiv_2306_16763.eralm_step_residual_bound`,
  `Papers.arxiv_2306_16763.eralm_average_residual_bound`, and
  `Papers.arxiv_2306_16763.exists_eralm_average_residual_bound` include explicit unit-mass
  marginal normalization `\sum_j a_{i,j} = \sum_k b_{i,k} = 1`.

---

### 2. Dual Perturbation Sign and Exponential Dual Scaling in Eq. (B.3) and Theorem 2

- **Source location (`arXiv:2306.16763`)**: Section 4, Assumption 3(i) and Theorem 2
  (`MBOTP-Sampling.tex` lines 827–859) and Appendix B, Eq. (B.3) (lines 1570–1578).
- **Note**:
  1. On line 1576, strong duality on the sampled subproblem gives
     `\langle \hat{C}_i^{(t)}, \tilde{X}_i^{(t+1)} \rangle + \hat{\lambda} h(\tilde{X}_i^{(t+1)}) = -q_i(\tilde{u}_i^{(t,\star)}, \tilde{v}_i^{(t,\star)}; \hat{\lambda}, \hat{\Psi}_i^{(t)})`
     and weak duality on the full subproblem gives
     `-\langle C_i^{(t)}, \breve{X}_i^{(t+1)} \rangle - \hat{\lambda} h(\breve{X}_i^{(t+1)}) \le q_i(\tilde{u}_i^{(t,\star)}, \tilde{v}_i^{(t,\star)}; \hat{\lambda}, \Psi_i^{(t)})`,
     yielding the difference `q_i(\dots; \Psi_i^{(t)}) - q_i(\dots; \hat{\Psi}_i^{(t)})` rather than
     the negated order `q_i(\dots; \hat{\Psi}_i^{(t)}) - q_i(\dots; \Psi_i^{(t)})` written on line
     1576 (which can be strictly negative while the primal objective gap is strictly positive).
  2. Line 1577 bounds this dual objective difference using only the spectral condition number bound
     `\kappa(\hat{\Psi}_i^{(t)}) \le \hat{c}_2` from Assumption 3(i). Because
     `q_i(u, v; \hat{\lambda}, \Psi) - q_i(u, v; \hat{\lambda}, \hat{\Psi}) = \hat{\lambda} \langle e^{u/\hat{\lambda}}, (\Psi - \hat{\Psi}) e^{v/\hat{\lambda}} \rangle`,
     even when both `\Psi` and `\hat{\Psi}` are invertible with `\ell^2` condition number `\le 4`
     and `\|\hat{\Psi} - \Psi\|_2 < \|\Psi\|_2`, anisotropic off-diagonal costs on a sparse
     connected support can make the optimal Sinkhorn scaling vectors `e^{u^\star/\hat{\lambda}}, e^{v^\star/\hat{\lambda}}`
     arbitrarily large so `I_1` strictly exceeds the `\kappa(\hat{\Psi})`-based right-hand side.
- **Lean counterexamples**:
  - `Papers.arxiv_2306_16763.dualObj_perturbation_sign_counterexample` (`SeralmErrata.lean`)
  - `Papers.arxiv_2306_16763.seralm_I1_condition_number_counterexample` (`SeralmErrata.lean`)
- **Amended statements**: `Papers.arxiv_2306_16763.dualScalingFactor` defines the explicit
  dual-scaling quantity `\|e^{u/\hat{\lambda}}\|_2 \|e^{v/\hat{\lambda}}\|_2 \|\hat{\Psi}\|_2`;
  `Papers.arxiv_2306_16763.abs_dualObj_sub_le_of_dualScalingFactor` and
  `Papers.arxiv_2306_16763.seralm_subproblem_error_I1_le` (`SeralmPerturbation.lean`) establish
  the perturbation bound under `dualScalingFactor \le \hat{c}_2`; and
  `Papers.arxiv_2306_16763.exists_dualMin_and_dualScalingFactor_le_of_high_degree` and
  `Papers.arxiv_2306_16763.unifStepMeasure_exists_dualMin_prob_ge` prove that high-degree sampled
  supports enjoy dual attainment and a dimension-free bound on `dualScalingFactor`.

---

### 3. Block-Gradient Nonnegativity in Normalized Gibbs-Kernel Variance and Range Bounds

- **Source location (`arXiv:2306.16763`)**: Section 4, Assumption 3 and Theorem 2
  (`MBOTP-Sampling.tex` lines 827–859) and Appendix B (lines 1581–1589).
- **Note**: Appendix B lines 1581 and 1587 bound `\psi_{i,jk}^{(t)} = \exp(-c_{i,jk}^{(t)}/\hat{\lambda}) \le 1`
  when estimating the entrywise variance and range of `\hat{\psi}_{i,jk}^{(t)} / \|\Psi_i^{(t)}\|_2`.
  This bound holds whenever the block partial gradient entries satisfy `c_{i,jk}^{(t)} \ge 0` (which
  holds automatically for repulsive Coulomb MMOT with nonnegative penalties), whereas shifting
  `C_i^{(t)}` by a negative constant leaves `R_i(X)` unchanged (since all `T \in \mathcal{U}(a_i, b_i)`
  have fixed total mass `1`) and preserves Assumption 3(i)–(ii), yet makes `\psi_{i,jk}^{(t)} > 1`
  so both the variance bound (lines 1581–1583) and interval-width bound (lines 1587–1589) fail.
- **Lean counterexample**:
  - `Papers.arxiv_2306_16763.gibbsKernel_variance_counterexample_negative_cost`
    (`SeralmErrata.lean`)
- **Amended statements**: `Papers.arxiv_2306_16763.normalized_gibbsKernel_variance_and_width_le`
  (`SeralmPerturbation.lean`) and `Papers.arxiv_2306_16763.HasSeralmKernelSampling`
  (`SeralmConvergence.lean`) include entrywise nonnegativity `0 \le C_{jk}`, verified unconditionally
  on repulsive Coulomb MMOT in `Papers.arxiv_2306_16763.mmot_seralm_nonvacuity_witness`
  (`SeralmCoulombNonvacuity.lean`).

---

### 4. Union-Bound Intersection and Clamping of Single-Step Success Probability in Theorem 2

- **Source location (`arXiv:2306.16763`)**: Section 4, Theorem 2 (`MBOTP-Sampling.tex` line 850)
  and Appendix B (line 1602).
- **Note**:
  1. At a fixed block update `(t, i)`, the support-cardinality event
     `|\mathcal{I}_i^{(t)}| < n_{s,i} + \iota m_i n_i` (Eq. (B.2)) and the spectral-norm event
     `\|\hat{\Psi}_i^{(t)} - \Psi_i^{(t)}\|_2 / \|\Psi_i^{(t)}\|_2 < c_3 / \log^2(m_i + n_i)`
     (Eq. (B.4)) depend on the same Bernoulli sample `\mathcal{I}_i^{(t)}` rather than
     independent samples, so their intersection probability is bounded below via Boole's union bound
     by `1 - 2\exp(-16\zeta^2\log^4(m_i + n_i)/\varepsilon^4) - \exp(-2\iota^2 m_i n_i)` rather than
     the product `[1 - 2\exp(\dots)][1 - \exp(\dots)]`.
  2. Theorem 2 quantifies over arbitrary `\zeta > 0` and `t_{\max}`. When `\zeta > 0` is small
     enough that `1 - 2\exp(-16\zeta^2\log^4(m_i + n_i)/\varepsilon^4)` is close to `-1`, raising
     the unclamped negative single-step expression to an even horizon `t_{\max} = 2` yields a value
     strictly exceeding the probability that the adapted S-ERALM trajectory satisfies the average
     stationarity residual bound `0 \le \frac{1}{t_{\max}}\sum_{t=0}^{t_{\max}-1} R(X^{(t)}) \le \mathrm{ub}`.
- **Lean counterexamples**:
  - `Papers.arxiv_2306_16763.boole_intersection_prob_counterexample` (`SeralmErrata.lean`)
  - `Papers.arxiv_2306_16763.seralm_even_horizon_trajectory_counterexample`
    (`SeralmTrajectoryErrata.lean`)
  - `Papers.arxiv_2306_16763.even_horizon_negative_base_counterexample` (`SeralmErrata.lean`)
- **Amended statements**: `Papers.arxiv_2306_16763.seralmStepProb` and
  `Papers.arxiv_2306_16763.unifStepMeasure_goodSampling_prob_ge` (`SeralmConcentration.lean`) and
  `Papers.arxiv_2306_16763.seralm_average_residual_prob_bound` (`SeralmConvergence.lean`) use the
  clamped union-bound base `\max(0, 1 - 2\exp(\dots) - \exp(\dots))`, which converges to `1` in the
  asymptotic regime of Section 4, Corollary 2
  (`Papers.arxiv_2306_16763.seralm_asymptotic_prob_tendsto_one` and
  `Papers.arxiv_2306_16763.seralm_asymptotic_average_residual_in_prob`).

## Source & Attribution

- **Title**: *Sampling-based methods for multi-block optimization problems over transport polytopes*
- **Author(s)**: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng
- **Copyright**: Copyright © 2024 Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.16763 (`arXiv:2306.16763v2`); DOI: https://doi.org/10.1090/mcom/3989; Mathematics of Computation
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, assumption, lemma, remark bound, theorem, and corollary in the
compiled TeX source `MBOTP-Sampling.tex` (`arXiv:2306.16763`) is
formalized inside `namespace Papers.arxiv_2306_16763` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture
hypotheses:

- The cited randomized matrix sparsification inequality of Achlioptas and McSherry (*J. ACM* 54(2),
  2007, Theorem 3.1) is proved from scratch under standard Lean axioms via Füredi–Komlós canonical
  walk-tree encoding, bipartite walk polynomial bounds, and Talagrand's convex Lipschitz
  concentration inequality in
  `PaperLib.Probability.RandomMatrix.{CanonWalkTree,BipartiteWalkBounds,BoundedEntryNorm}`.
- Four statement discrepancies in Section 4 and Appendices A–B (unit marginal mass in Appendix A
  Lemma 1 and Section 4 Theorem 1, dual perturbation sign and exponential dual scaling vs. spectral
  condition number in Appendix B Eq. (B.3), block-gradient nonnegativity in
  the normalized Gibbs kernel variance/range bounds, and union-bound clamping of single-step
  success probabilities in Section 4 Theorem 2) are documented in `## Formalization Notes`
  alongside compiling counterexamples and sharp amended theorems.
- Empirical simulation tables, CPU runtime curve-fits, and figure plots in Sections 5.2–5.4 and
  5.6–5.7 contain no mathematical propositions beyond the discretized repulsive Coulomb MMOT model
  (Section 5.1) and cascadic multigrid prolongation operator (Section 5.5), both of which are
  formalized and connected to non-vacuity witnesses for Section 4 Theorems 1 and 2 and Corollaries
  1 and 2.

## Section-to-Module Mapping

| Paper Section / Result (`MBOTP-Sampling.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2306_16763`) |
|:--- |:--- |:--- |
| §1 Problem formulation (inline transport polytope line 214, Eq. (1.1)) | `TransportPolytope.lean` | `transportPolytope`, `outerProd`, `matInner`, `matNorm`, `BlockMatrix`, `multiTransportPolytope`, `blockInner`, `blockNorm`, `BlockEuclidean` |
| §2.2 Def. 1, §4 Assump. 1, Eq. (4.1), App. A Lemmas 1–3 | `EntropyResidual.lean` | `negEntropy`, `klDiv`, `entropy_error_bounds`, `lemma_entropy_error_counterexample_nonunit`, `diamBound`, `matNorm_sub_le_two_mul_diamBound`, `HasBlockLipschitzGrad`, `block_descent_lemma`, `blockResidual`, `totalResidual`, `totalResidual_eq_zero_iff`, `abs_blockResidual_sub_le` |
| §3.1–3.4 Entropic & KL-proximal subproblem duality and Sinkhorn updates (Eqs. (3.4)–(3.6), Eq. (3.15)) | `Duality.lean` | `dualObj`, `gibbsKernel`, `klKernel`, `primalScaling`, `primalScaling_mem_and_isMinOn_of_isMinOn`, `sInf_primal_eq_neg_sInf_dualObj`, `sinkhorn_eq_tauceti`, `klPrimal_add_dualObj_eq_zero_iff`, `klScaling_mem_and_isMinOn_of_isMinOn` |
| §3.1–3.4 Algorithms 1–4 (`ERALM`, `S-ERALM`, `KLALM`, `S-KLALM`) & §4 Remark 3 | `Algorithms.lean` | `updatePrefix`, `IsEralmStep`, `IsEralmSeq`, `exists_isEralmSeq`, `minMarginWeight`, `minMarginWeight_le_inv_card`, `minMarginWeight_ge_of_quasiUniform`, `samplingProb`, `inclusionProb`, `sampledKernel`, `effectiveCost`, `sampledKernel_eq_sparseGibbsKernel_effectiveCost`, `IsSeralmStep`, `IsSeralmSeq`, `IsKlalmStep`, `IsSklalmStep`, `sklalm_zero_support_inheritance` |
| §4 Theorem 1 (Eq. (4.2)) | `EralmConvergence.lean` | `maxDiamBound`, `maxNegEntropyOuterProd`, `eralmOptimalStepSize`, `eralmOptimalStepSize_mem_Ioc`, `eralm_step_residual_bound`, `eralm_average_residual_bound`, `exists_eralm_average_residual_bound`, `eralm_counterexample_nonunit_mass` |
| §4 Assump. 2, Cor. 1, §5.5 Multigrid prolongation | `MultigridAsymptotics.lean` | `HasDiscretizationScaling`, `HasBalancedBlockSizes`, `eralm_asymptotic_average_residual_tendsto_zero`, `fiberCard`, `prolongateMatrix`, `prolongateBlock`, `prolongateBlock_mem_multiTransportPolytope`, `mmotObj_nonneg_of_nonneg`, `mmot_eralm_nonvacuity_witness` |
| §5.1 Strongly correlated quantum physics MMOT | `QuantumMMOT.lean` | `mmotObj`, `mmotGrad`, `hasFDerivAt_mmotObj`, `hasBlockLipschitzGrad_mmotObj` |
| §4 & App. B S-ERALM perturbation (Eqs. (B.1)–(B.3)) | `SeralmPerturbation.lean` | `seralm_step_residual_bound`, `seralm_effectiveCost_error_le`, `poissonSampleSet_card_tail_le`, `normalized_gibbsKernel_variance_and_width_le`, `dualScalingFactor`, `abs_dualObj_sub_le_of_dualScalingFactor`, `seralm_subproblem_error_I1_le`, `hasStrictSupportFeasible_of_high_degree`, `exists_dualMin_and_dualScalingFactor_le_of_high_degree` |
| §4 & App. B Counterexamples to compiled-source discrepancies | `SeralmErrata.lean`, `SeralmTrajectoryErrata.lean` | `dualObj_perturbation_sign_counterexample`, `seralm_I1_condition_number_counterexample`, `gibbsKernel_variance_counterexample_negative_cost`, `boole_intersection_prob_counterexample`, `even_horizon_negative_base_counterexample`, `seralm_even_horizon_trajectory_counterexample` |
| §4 & App. B Uniform-coupled sampling space, adapted product bound & asymptotic limits | `SeralmSamplingSpace.lean` | `unif01Measure`, `unifStepMeasure`, `measurePreserving_thresholdDraw`, `unifSampledSupport_card_tail_le`, `SeralmSampleSpace`, `seralmMeasure`, `seralmMeasure_forall_ge_prod`, `unifStepMeasure_exists_dualMin_prob_ge`, `seralmUpperBound`, `seralm_asymptotic_rhs_tendsto_zero`, `seralm_asymptotic_prob_tendsto_one` |
| §4 & App. B Single-block joint cardinality and spectral concentration (Eqs. (B.2), (B.4)) | `SeralmConcentration.lean` | `seralmSpectralConst`, `seralmStepProb`, `unifStepMeasure_goodSampling_prob_ge` |
| §4 Assump. 3, Thm. 2, Cor. 2 | `SeralmConvergence.lean` | `IsAdaptedSeralmTrajectory`, `HasSeralmKernelSampling`, `seralm_average_residual_prob_bound`, `seralm_asymptotic_average_residual_in_prob` |
| §5.1 Equimass repulsive Coulomb MMOT S-ERALM model & non-vacuity witnesses | `SeralmCoulombModel.lean`, `SeralmCoulombNonvacuity.lean` | `equimass_margin_and_sampling`, `mmot_coulomb_bounds`, `exists_equimass_seralm_model`, `mmot_seralm_nonvacuity_witness`, `mmot_seralm_asymptotic_nonvacuity_witness` |
