# Formalization of Lounici & Pacreau (arXiv:2306.00752v3)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Robust covariance estimation with missing values and cell-wise
contamination* (`arXiv:2306.00752v3`, `math.ST`, 2023-06-01) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero unproved
hypotheses.

## Formalization Notes

### Mathematical Discrepancies and Formal Repairs for `arXiv:2306.00752v3`

This section records the mathematical discrepancies identified while formalizing Karim Lounici and
Grégoire Pacreau, *"Robust covariance estimation with missing values and cell-wise contamination"*
(`arXiv:2306.00752v3`, 2023-06-01) in Lean 4. Each item cites the exact location in
`main.tex` together with both the formal Lean counterexample to the
literal printed claim and the formal Lean repaired theorem.

---

### 1. Theorem 1 (`main.tex:171-183`) and Theorem 2(ii) (`main.tex:246-253`)

### 1a. Necessity of `2 ≤ \bar{r}` (`\bar{r} = 1` counterexample)
- **Printed statement**: Theorems 1 and 2(ii) state the minimax operator-norm lower bound
  `\|\widehat{\Sigma} - \Sigma\| \ge C \frac{\|\Sigma\|}{\delta_{\max}}\sqrt{\frac{\bm{r}(\Sigma)}{n}}`
  for all `1 \le \bar{r} \le p`.
- **Discrepancy**: At `\bar{r} = 1`, every nonzero `\Sigma \in \mathcal{C}_p(1)` has exact rank 1
  (`\Sigma = u u^\top`). Under Gaussian MCAR observations `Y_i = d_i \odot (Z_i u)` (`Z_i \sim
  \mathcal{N}(0, 1)`), any sample `i` observing both a pivot coordinate `j_0` (`u_{j_0} \ne 0`) and
  coordinate `k` recovers the ratio `Y_i^{(k)} / Y_i^{(j_0)} = u_k / u_{j_0}` noiselessly, reducing
  estimation of `\Sigma` to estimating the single scalar `u_{j_0}^2` from `O(\delta n)` non-missing
  observations at rate `O_P(\|\Sigma\| / \sqrt{\delta n}) \ll \|\Sigma\| / (\delta \sqrt{n})` as
  `\delta \to 0`.
- **Formal counterexample**: `Papers.arxiv_2306_00752.not_mcar_lower_bound_rank_one`
  (`FrobeniusLowerBounds.lean`).
- **Formal repair**: Require `2 \le \bar{r} \le p`, proved via off-diagonal `r \times r` block
  perturbations (`r = \lfloor \bar{r} / 2 \rfloor \ge 1`) in
  `Papers.arxiv_2306_00752.mar_minimax_opNorm_lower_bound` and
  `Papers.arxiv_2306_00752.mcar_minimax_opNorm_lower_bound` (`MinimaxLowerBounds.lean`).

### 1b. Necessity of the sample-size cap `\min(1, \frac{1}{\delta_{\max}}\sqrt{\bm{r}(\Sigma)/n})`
- **Printed statement**: Theorems 1, 2(ii), and 3 omit a sample-size condition `\bar{r} \le
  \delta_{\max}^2 n` (or cap `\min(1, \cdot)`).
- **Discrepancy**: When `\delta < C / (2\sqrt{n})`, the trivial estimator `\widehat{\Sigma} \equiv 0`
  has deterministic error `\|\Sigma\| < C \frac{\|\Sigma\|}{\delta}\sqrt{\frac{\bm{r}(\Sigma)}{n}}`
  for every nonzero `\Sigma \succeq 0` (`\bm{r}(\Sigma) \ge 1`).
- **Formal counterexample**: `Papers.arxiv_2306_00752.not_mcar_lower_bound_without_sample_cap`
  (`FrobeniusLowerBounds.lean`).
- **Formal repair**: Capped and sample-regime corollaries
  `Papers.arxiv_2306_00752.mar_minimax_opNorm_lower_bound`,
  `Papers.arxiv_2306_00752.mar_minimax_opNorm_lower_bound_of_le_mul_n`,
  `Papers.arxiv_2306_00752.mcar_minimax_opNorm_lower_bound`,
  `Papers.arxiv_2306_00752.mcar_minimax_opNorm_lower_bound_of_le_mul_n`,
  `Papers.arxiv_2306_00752.contaminated_minimax_opNorm_lower_bound`, and
  `Papers.arxiv_2306_00752.contaminated_minimax_opNorm_lower_bound_of_le_mul_n`
  (`MinimaxLowerBounds.lean`).

---

### 2. Lemma 1 (`main.tex:200-209`), Theorem 2(i) (`main.tex:235-245`), Proposition 1 (`main.tex:737-745`), and Appendix F.2 (`main.tex:774-780, 883-928`)

- **Unguarded logarithms (`main.tex:206, 241, 740`)**: `\log(\bm{r}(\Sigma))` and `\log(n)` vanish
  when `\bm{r}(\Sigma) = 1` or `n = 1`, making the sub-exponential tail term vanish at `(p, n) =
  (1, 1)` for unbounded Gaussian inputs.
  - **Formal counterexample**: `Papers.arxiv_2306_00752.not_mcar_covEst_upper_bound_unguarded_log`
    (`MissingValuesConcentration.lean`).
  - **Formal repair**: Guard logarithms as `\log(\max(2, \bm{r}(\Sigma)))` and `\log(\max(2, n))` in
    `Papers.arxiv_2306_00752.mar_covEst_opNorm_upper_bound` and
    `Papers.arxiv_2306_00752.mcar_covEst_opNorm_upper_bound` (`MissingValuesConcentration.lean`).
- **Two-sided Bernstein confidence in Proposition 1 (`main.tex:737-745`)**: The printed statement
  claims probability at least `1 - e^{-t}` for all `t > 0` in the two-sided Bernstein inequality for
  averages of centered sub-exponential random variables. For small `t > 0` (e.g., `t < \log 2` on a
  single Rademacher variable), `1 - e^{-t}` fails for the two-sided event.
  - **Formal counterexample**:
    `Papers.arxiv_2306_00752.not_subexponential_bernstein_avg_without_factor_two`
    (`TechnicalLemmas.lean`).
  - **Formal repair**: Confidence `1 - 2 e^{-t}` for all `t > 0` in
    `Papers.arxiv_2306_00752.subexponential_bernstein_avg`, and `1 - e^{-t}` for `\log 2 \le t` in
    `Papers.arxiv_2306_00752.subexponential_bernstein_avg_ge_log_two` (`TechnicalLemmas.lean`).
- **Omitted sub-Gaussian hypothesis in Lemma 3 (`main.tex:774-780`)**: The statement of the first
  lemma in Appendix F.2 omits the sub-Gaussian assumption on `X` that its proof uses at line 798 to
  bound `\mathbb{E}[(X^{(j)})^4] \lesssim \Sigma_{j,j}^2`.
  - **Formal counterexample**:
    `Papers.arxiv_2306_00752.not_l2_opNorm_integral_diagPart_outerProd_sq_le_without_subgaussian`
    (`MissingValuesUpperBound.lean`).
  - **Formal repair**: Explicit `IsSubgaussianCovVec` hypothesis in
    `Papers.arxiv_2306_00752.l2_opNorm_integral_diagPart_outerProd_sq_le`,
    `Papers.arxiv_2306_00752.trace_integral_diagPart_outerProd_sq_le`,
    `Papers.arxiv_2306_00752.l2_opNorm_integral_offDiag_outerProd_sq_le`, and
    `Papers.arxiv_2306_00752.trace_integral_offDiag_outerProd_sq_le`
    (`MissingValuesUpperBound.lean`).
- **Missing square on `\|\Sigma\|` in Lemma 4 (`main.tex:883-889`)**: The second inequality of
  Lemma 4 at `main.tex:887` writes `\mathbb{E}[(u^\top \mathrm{diag}(Y Y^\top) u)^2] \lesssim
  \bar{\delta} \|\Sigma\|`, omitting the square on `\|\Sigma\|`, whereas the proof (`main.tex:925`)
  yields `\bar{\delta} \|\Sigma\|^2`.
  - **Formal counterexample**:
    `Papers.arxiv_2306_00752.not_integral_inner_diagPart_outerProd_sq_le_linear_norm`
    (`HeterogeneousMoments.lean`).
  - **Formal repair**: `Papers.arxiv_2306_00752.integral_inner_diagPart_outerProd_sq_le` and
    `Papers.arxiv_2306_00752.integral_inner_offDiag_outerProd_sq_le` (`HeterogeneousMoments.lean`).

---

### 3. Lemma 5 (`main.tex:1001-1077`)

- **Printed statement (`main.tex:1003-1005, 1068`)**:
  `\|\mathbb{E}[Z_1^\top Z_1]\| \le \delta^2(1-\delta)\varepsilon(p-2)\sigma_\xi^2(2\|\Sigma\| +
  \sigma_\xi^2) + \delta(1-\delta)\varepsilon\sigma_\xi^4(|\mathrm{tr}(\Sigma) - \delta(p-2)| +
  \|\Sigma\|)`.
- **Discrepancy**: Evaluating `\mathbb{E}[Z_1^2]` exactly yields
  `\mathbb{E}[Z_1^2] = \delta^2(1-\delta)\varepsilon(p-2)\sigma_\xi^2\,\mathrm{offDiag}(\Sigma) +
  \delta(1-\delta)\varepsilon\sigma_\xi^2(\mathrm{tr}(\Sigma) I_p + (p-2)\,\mathrm{diag}(\Sigma))`.
  Line 1068 omits `(p - 2)` on `\mathrm{diag}(\Sigma)`, subtracts the dimensionally mismatched
  `\delta(p - 2)` from `\mathrm{tr}(\Sigma)`, and multiplies the second group by `\sigma_\xi^4`
  instead of `\sigma_\xi^2`. At `p = 10, \delta = 1/100, \varepsilon = 1/2, \sigma_\xi = 1, \Sigma =
  1000 E_{00}`, `\|\mathbb{E}[Z_1^2]\| = 44.55 > 10.69284`.
- **Formal counterexample**: `Papers.arxiv_2306_00752.not_lem_VarZi_printed`
  (`ContaminatedCounterexamples.lean`).
- **Formal repair**: `Papers.arxiv_2306_00752.integral_contaminatedCrossMat_sq_eq`,
  `Papers.arxiv_2306_00752.l2_opNorm_integral_contaminatedCrossMat_sq_le`, and
  `Papers.arxiv_2306_00752.trace_integral_contaminatedCrossMat_sq_le`
  (`ContaminatedCrossBounds.lean`).

---

### 4. Bernoulli-Modulated Orlicz Norms, Lemma 6 (`main.tex:1079-1129`), and the Noise Concentration Step (`main.tex:964-974`)

- **Bernoulli-Gaussian `\psi_2` norm (`main.tex:1112, 1118`)**: For independent `B \sim
  \mathrm{Bern}(\varepsilon')` and `G \sim \mathcal{N}(0, 1)`, `\mathbb{E}[\exp(|BG|^2 / c^2)] =
  (1 - \varepsilon') + \varepsilon'\,\mathbb{E}[\exp(G^2 / c^2)] = +\infty` whenever `c < \sqrt{2}`,
  so `\|B G\|_{\psi_2} \ge \sqrt{2}` for every `\varepsilon' \in (0, 1]`, refuting the claimed
  `\sqrt{\varepsilon'}` scaling.
  - **Formal counterexample**:
    `Papers.arxiv_2306_00752.not_psiOrliczNorm_bernoulli_mul_gaussian_decay`
    (`ContaminatedCounterexamples.lean`).
- **Lemma 6 (`main.tex:1082`)**: Claims `\|\max_i \|Z_i\|\|_{\psi_1} \lesssim
  \sqrt{\delta(1-\delta)\varepsilon\,\sigma_\xi^2 p\,\mathrm{tr}(\Sigma)}\log(n)`. Because `G_1 G_2`
  for independent `G_1, G_2 \sim \mathcal{N}(0, 1)` diverges in `L^{\psi_1}` at scale `c < 1`, any
  positive-probability mask configuration sets `\|\|Z_1\|\|_{\psi_1} \ge 1` uniformly over `\delta
  \in (0, 1)` and `\varepsilon \in (0, 1]` at `p = 2, \Sigma = \Lambda = I_2`.
  - **Formal counterexample**: `Papers.arxiv_2306_00752.not_lem_maxZi_printed`
    (`ContaminatedCounterexamples.lean`).
  - **Formal repair**: `Papers.arxiv_2306_00752.psiOrliczNorm_max_contaminatedCrossMat_le` and
    `Papers.arxiv_2306_00752.contaminated_cross_sampleCov_upper_bound`
    (`ContaminatedCrossBounds.lean`).
- **Isotropic noise concentration (`main.tex:964-974`)**: Applies a bounded
  Bernoulli-Rademacher `\psi_2` formula `1 / \sqrt{|\log \varepsilon'|}` to unbounded sub-Gaussian
  outliers `W_i = ((1 - d_i) \odot e_i) \odot \xi_i`, claiming deviation `O(\varepsilon' /
  \sqrt{|\log \varepsilon'|})`. At `p = 1, n = 1, \sigma_\xi = 1, t = 1`, even the event `B = 0` (of
  probability `1 - \varepsilon' > 1 - e^{-1}`) yields `|(B G)^2 - \varepsilon'| = \varepsilon' > C
  \varepsilon' / \sqrt{|\log \varepsilon'|}` for small `\varepsilon' > 0`.
  - **Formal counterexample**:
    `Papers.arxiv_2306_00752.not_noise_sampleCov_bound_with_inv_sqrt_log`
    (`ContaminatedCounterexamples.lean`).
  - **Formal repair**: `Papers.arxiv_2306_00752.contaminated_noise_sampleCov_upper_bound`
    (`ContaminatedUpperBound.lean`).

---

### 5. Theorem 4 (`main.tex:280-296`) and Display `(4)` (`main.tex:300-307`)

- **Theorem 4 (`main.tex:280-296`)**: Combines the printed formulas of Lemma 5, Lemma 6 (also
  omitting the `\delta^{-2}` debiasing factor on the fifth term), and the isotropic noise bound at
  `main.tex:972`. At `p = 2, n = 2, \delta = 1/2, \sigma_\xi = 1, \Sigma = \varepsilon I_2`, and
  `t = \log(4 / (p_2 \varepsilon))`, a single contaminated cell with `|\xi_1^{(1)}| \ge 2` occurs
  with probability `\frac{1}{2} p_2 \varepsilon > e^{-t}` and forces `\|\widehat{\Sigma} - \Sigma\|
  \ge 4 - \varepsilon`, while all five printed RHS terms vanish as `O(C \varepsilon \log(1 /
  \varepsilon))`.
  - **Formal counterexample**: `Papers.arxiv_2306_00752.not_contaminated_covEst_upper_bound_printed`
    (`ContaminatedCounterexamples.lean`).
  - **Formal repair**: `Papers.arxiv_2306_00752.contaminated_covEst_opNorm_upper_bound`
    (`ContaminatedUpperBound.lean`).
- **Post-filtering Display `(4)` (`main.tex:300-307`)**: Even when all four printed regime
  inequalities hold (`(1-\delta)\varepsilon\,\mathrm{tr}(\Lambda) \le \delta\,\mathrm{tr}(\Sigma)`,
  `\varepsilon\,\|\Lambda\| \le \delta\,\|\Sigma\|`, `\delta(p-2) \ge \mathrm{tr}(\Sigma)`,
  `\sigma_\xi^2 \ge \|\Sigma\|`), at `p = 4, n = 2, \delta = 1/2, \Sigma = \frac{1}{4} I_4,
  \sigma_\xi = M \gg 1, \varepsilon = \frac{1}{8 M^2}`, and `t = \log(32 M^2 / p_2)`, a single
  outlier cell gives `\|\widehat{\Sigma} - \Sigma\| \ge 4 M^2 - \frac{1}{4} = \Omega(M^2)` with
  probability `p_2 / (16 M^2) > e^{-t}`, whereas the printed RHS grows only as `O(C M^{3/2})`.
  (In addition, `\mathbb{E}[Z_1^2]_{0,0}` does not retain an extra `1 - \delta` factor after applying
  `(1-\delta)\varepsilon\,\mathrm{tr}(\Lambda) \le \delta\,\mathrm{tr}(\Sigma)`.)
  - **Formal counterexample**: `Papers.arxiv_2306_00752.not_contaminated_filtered_upper_bound_printed`
    (`ContaminatedCounterexamples.lean`).
  - **Formal repair & joint non-vacuity**:
    `Papers.arxiv_2306_00752.contaminated_covEst_opNorm_upper_bound_filtered`
    (`ContaminatedUpperBound.lean`) and
    `Papers.arxiv_2306_00752.exists_contaminated_covEst_nonvacuous_witness`
    (`ContaminatedCounterexamples.lean`).

---

### 6. Proposition 2 (`main.tex:1155-1166`) and Proof-Level Notes (Appendices G.2, G.3, H.1, H.2)

- **Proposition 2 (Appendix G.1, `main.tex:1155-1166`)**: The printed statement claims a
  Grassmannian packing of cardinality `\lfloor \bar{c} / \varepsilon \rfloor` (unbounded as
  `\varepsilon \to 0+`) with diameter `\varepsilon / \bar{c}` for all `\varepsilon > 0`.
  Simultaneous `\lfloor \bar{c} / \varepsilon \rfloor` cardinality and `\varepsilon / \bar{c}`
  diameter for all `\varepsilon > 0` is impossible, and a local packing of fixed dimension
  `r(p - r)` requires `\varepsilon \in (0, 1]`.
  - **Formal counterexample**:
    `Papers.arxiv_2306_00752.not_grassmannian_bounded_diam_unbounded_card`
    (`MissingValuesLowerBound.lean`).
  - **Formal repair**: Pajor's local Grassmannian packing for `\varepsilon \in (0, 1]`, `1 \le r`,
    `2 r \le p`, with `2^{r(p - r)} \le |U|` and pairwise Frobenius separation on `U` in
    `Papers.arxiv_2306_00752.grassmannian_local_packing` (`MissingValuesLowerBound.lean`).
- **Appendix G.2 (`main.tex:1187-1247`) and Appendix E (`main.tex:666-699`)**: Spiked Grassmannian
  projections `\Sigma = I_p + \gamma P` yield KL divergence `O(n r \delta \gamma^2)`, which gives the
  operator-norm rate `1 / \sqrt{\delta n}` rather than `1 / (\delta \sqrt{n})`. We formalize the
  Appendix G.2 Frobenius minimax lower bound directly in
  `Papers.arxiv_2306_00752.grassmannian_mcar_frobenius_minimax_lower_bound`
  (`FrobeniusLowerBounds.lean`) and prove the sharp `1 / (\delta_{\max}\sqrt{n})` operator-norm
  lower bounds via off-diagonal block perturbations (whose diagonal entries vanish, giving pairwise
  observation probability `\delta_j \delta_k \le \delta_{\max}^2` and KL `O(n \delta_{\max}^2 r
  \eta^2)`) in `MinimaxLowerBounds.lean`.
- **Appendix G.3 (`main.tex:1260-1348`)**: Choosing `\Sigma_1 = I_p` gives `\bm{r}(\Sigma_1) = p >
  \bar{r}` for `\bar{r} < p`, and setting `Q' = (\varepsilon / \varepsilon') Q` at line 1301 is not
  a probability measure when `\varepsilon' < \varepsilon`. Using rank-1 `\Sigma_1 = E_{00}`,
  `\Sigma_2 = (1 + \eta) E_{00}` (`\bm{r} = 1 \le \bar{r}`) and normalized Huber overlap mixtures
  in `ContaminatedLowerBound.lean` establishes Theorem 3 directly for genuine probability laws.
- **Appendix H.1 (`main.tex:1374`)**: Writes a `+` sign instead of `-` in `\Sigma =
  \widetilde{\Sigma}^Y + \frac{\varepsilon(1-\delta)}{\delta}\Lambda`; refuted by
  `Papers.arxiv_2306_00752.mcarDebias_contaminated_sign_erratum_counterexample` and repaired in
  `Papers.arxiv_2306_00752.covMatrix_eq_mcarDebias_sub_contaminatedObs` (`Defs.lean`).
- **Appendix H.2 (`main.tex:1395`)**: Line 1395 contains a sign typo (`-\log\det` vs. `+\log\det`)
  in an intermediate inequality; `Papers.arxiv_2306_00752.expected_neg_log_det_spiked_submatrix_le`
  (`MissingValuesLowerBound.lean`) proves the target inequality directly via concavity of `\log` on
  `(0, \infty)`.

## Source & Attribution

- **Title**: *Robust covariance estimation with missing values and cell-wise contamination*
- **Author(s)**: Karim Lounici, Grégoire Pacreau
- **Copyright**: Copyright © 2023 Karim Lounici, Grégoire Pacreau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.00752 (`arXiv:2306.00752`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`Papers/arxiv_2306_00752*`)

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2306_00752` | Umbrella re-export module for the complete formalization |
| `Papers.arxiv_2306_00752.Defs` | MCAR/MAR/cell-wise contamination models, estimators (`mcarCovEst`, `marCovEst`), effective rank (`effectiveRank`), Appendix F.1 definitions, and Appendix H.1 unbiasedness identities |
| `Papers.arxiv_2306_00752.TechnicalLemmas` | Appendix F.1 Lemma 2 (Vershynin 5.14) and Proposition 1, Appendix H.3 Schur multiplier bounds, and Appendix H.4 Frobenius inner-product bound |
| `Papers.arxiv_2306_00752.MissingValuesUpperBound` | Appendix F.2 homogeneous/MAR matrix-variance bounds (Lemma 3) and fourth-moment sub-Gaussian necessity counterexample |
| `Papers.arxiv_2306_00752.HeterogeneousMoments` | Appendix E and Appendix F.2 directional quadratic-form bounds (Lemma 4) and linear-in-`‖Σ‖` counterexample |
| `Papers.arxiv_2306_00752.MissingValuesConcentration` | Lemma 1, Theorem 2(i), pre-debiasing MCAR sample-covariance concentration, and unguarded-logarithm counterexample |
| `Papers.arxiv_2306_00752.MissingValuesLowerBound` | Proposition 2, MAR/MCAR Gaussian laws, KL convexity reduction, Fano's lemma, and Appendix H.2 spiked-determinant inequality |
| `Papers.arxiv_2306_00752.ContaminatedLowerBound` | Appendix G.3 cell-wise contaminated mixture laws, Gaussian KL/Pinsker bounds, Huber overlap indistinguishability, and Le Cam two-point lower bound |
| `Papers.arxiv_2306_00752.FrobeniusLowerBounds` | Appendix G.2 Grassmannian spiked-covariance Frobenius minimax lower bound and rank-1 / uncapped sharpness counterexamples |
| `Papers.arxiv_2306_00752.MinimaxLowerBounds` | Theorem 1, Theorem 2(ii), vector-level contamination law (`cellwiseContaminatedVecLaw`), and Theorem 3 |
| `Papers.arxiv_2306_00752.ContaminatedCrossBounds` | Appendix F.3 decomposition, exact cross-variance identity and repaired Lemma 5, repaired Lemma 6, and cross-term Matrix Bernstein concentration |
| `Papers.arxiv_2306_00752.ContaminatedUpperBound` | Repaired isotropic noise concentration, repaired Theorem 4, and repaired post-filtering Display `(4)` |
| `Papers.arxiv_2306_00752.ContaminatedCounterexamples` | Joint non-vacuity witness for Theorem 4 and Display `(4)`, plus six Gaussian/Bernoulli counterexamples to printed formulas |

### Companion Library Modules (`PaperLib/`)

| Module | General Reusable Result |
| :--- | :--- |
| `PaperLib.Probability.Concentration.MatrixBernstein.Unbounded` | Unbounded sub-exponential ($\psi_1$) intrinsic-dimension Matrix Bernstein inequality (Koltchinskii 2011; Klochkov–Zhivotovskiy 2020 Proposition 4.1) |
| `PaperLib.Probability.Moments.SubgaussianCovariance` | Exponential Orlicz $\psi_2$/$\psi_1$ product/square calculus and covariance-adaptive sub-Gaussian vectors (`IsSubgaussianCovVec`) |
| `PaperLib.Topology.Grassmannian.MetricEntropy` | Operator-norm unit-ball packing, Grassmannian graph-chart Lipschitz embedding, and global Grassmannian Frobenius packing (Pajor 1998) |

## Complete Source-to-Lean Map (`arXiv:2306.00752v3`)

| Source Location | Compiled Item | Lean Declarations (`Papers.arxiv_2306_00752.*`) |
| :--- | :--- | :--- |
| `main.tex:151-168` | MCAR missing-values model & effective rank $\mathbf{r}(\Sigma)$ | `mcarObs`, `effectiveRank`, `psdEffectiveRankClass` |
| `main.tex:171-183` | **Theorem 1** (MCAR minimax operator-norm lower bound) | `mcar_minimax_opNorm_lower_bound`, `mcar_minimax_opNorm_lower_bound_of_le_mul_n` (sharpness: `not_mcar_lower_bound_rank_one`, `not_mcar_lower_bound_without_sample_cap`) |
| `main.tex:188-199` | Debiased MCAR covariance estimator $\widehat{\Sigma}$ | `sampleCov`, `mcarDebias`, `mcarCovEst` |
| `main.tex:200-209` | **Lemma 1** (MCAR operator-norm upper bound) | `mcar_covEst_opNorm_upper_bound` (unguarded-log counterexample: `not_mcar_covEst_upper_bound_unguarded_log`) |
| `main.tex:216-234` | Heterogeneous MAR covariance estimator | `marDebias`, `marCovEst` |
| `main.tex:235-253` | **Theorem 2** (MAR upper & minimax lower bounds) | `mar_covEst_opNorm_upper_bound`, `mar_minimax_opNorm_lower_bound`, `mar_minimax_opNorm_lower_bound_of_le_mul_n` |
| `main.tex:255-260` | Cell-wise contamination model $Y_i = d_i \odot X_i + (1 - d_i) \odot e_i \odot \xi_i$ | `contaminatedObs`, `cellwiseContaminatedCoordLaw`, `cellwiseContaminatedLaw`, `cellwiseContaminatedSampleLaw`, `cellwiseContaminatedVecLaw` |
| `main.tex:261-269` | **Theorem 3** (Contaminated minimax operator-norm lower bound) | `contaminated_minimax_opNorm_lower_bound`, `contaminated_minimax_opNorm_lower_bound_of_le_mul_n`, `contaminated_minimax_lower_bound_leCam` |
| `main.tex:280-296` | **Theorem 4** (Contaminated covariance upper bound) | `contaminated_covEst_opNorm_upper_bound` (counterexample to printed formula: `not_contaminated_covEst_upper_bound_printed`) |
| `main.tex:300-307` | **Display `(4)`** (Post-filtering contaminated upper bound) | `contaminated_covEst_opNorm_upper_bound_filtered`, `exists_contaminated_covEst_nonvacuous_witness` (counterexample to printed formula: `not_contaminated_filtered_upper_bound_printed`) |
| `main.tex:650-699` | **Appendix E** (Proof of Theorem 2) | `HeterogeneousMoments`, `MissingValuesConcentration`, `MinimaxLowerBounds` |
| `main.tex:708-745` | **Appendix F.1** (Definitions 1–3, Lemma 2, Proposition 1) | `ProbabilityTheory.eOrliczPsiNorm`, `ProbabilityTheory.psiOrliczNorm`, `ProbabilityTheory.IsSubgaussianCovVec`, `psiOrliczNorm_sq_bounds`, `subexponential_bernstein_avg`, `subexponential_bernstein_avg_ge_log_two`, `not_subexponential_bernstein_avg_without_factor_two` |
| `main.tex:746-930` | **Appendix F.2** (Lemmas 3–4 & missing-values upper bound proof) | `l2_opNorm_integral_diagPart_outerProd_sq_le`, `trace_integral_diagPart_outerProd_sq_le`, `l2_opNorm_integral_offDiag_outerProd_sq_le`, `trace_integral_offDiag_outerProd_sq_le`, `not_l2_opNorm_integral_diagPart_outerProd_sq_le_without_subgaussian`, `integral_inner_diagPart_outerProd_sq_le`, `integral_inner_offDiag_outerProd_sq_le`, `not_integral_inner_diagPart_outerProd_sq_le_linear_norm` |
| `main.tex:932-1149` | **Appendix F.3** (Lemmas 5–6 & contaminated upper bound proof) | `sampleCov_contaminatedObs_eq`, `l2_opNorm_mcarCovEst_contaminatedObs_decomp`, `contaminated_noise_sampleCov_upper_bound`, `integral_contaminatedCrossMat_sq_eq`, `l2_opNorm_integral_contaminatedCrossMat_sq_le`, `trace_integral_contaminatedCrossMat_sq_le`, `psiOrliczNorm_max_contaminatedCrossMat_le`, `contaminated_cross_sampleCov_upper_bound` |
| `main.tex:1155-1258` | **Appendices G.1–G.2** (Proposition 2 & Grassmannian Frobenius lower bound) | `grassmannian_local_packing`, `not_grassmannian_bounded_diam_unbounded_card`, `klDiv_marGaussianSampleLaw_le`, `fano_exists_max_prob_ge`, `grassmannian_mcar_frobenius_minimax_lower_bound` |
| `main.tex:1260-1348` | **Appendix G.3** (Contamination indistinguishability proof) | `exists_indistinguishable_contamination_of_tvDist_le`, `exists_indistinguishable_rankOne_gaussians`, `contaminated_minimax_lower_bound_leCam` |
| `main.tex:1350-1437` | **Appendices H.1–H.4** (Unbiasedness, spiked determinant, Schur norm, Frobenius bound) | `integral_sampleCov_contaminatedObs_eq`, `integral_mcarCovEst_mcarObs_eq`, `expected_neg_log_det_spiked_submatrix_le`, `l2_opNorm_mcarDebias_le`, `l2_opNorm_marDebias_le`, `frobenius_inner_le_opNorm_mul_nuclear` |

## Scope Note on Empirical Sections

Section 4 (`Experiments`, `main.tex:310-536`) and Appendices A (synthetic data generation), B (real-life datasets), C (compared methods), D (narrative summary of the Rousseeuw–Van den Bossche 2018 DetectDeviatingCells preprocessing heuristic), and I (empirical simulation tables) contain experimental benchmarks and algorithmic descriptions with zero mathematical propositions, lemmas, or theorems.

## Source Discrepancy Summary

Formalization uncovered mathematical errors in several printed formulas and boundary conditions of
`arXiv:2306.00752v3` (most notably in Lemmas 3–6, Propositions 1–2, Theorem 4, Display `(4)`, and the rank-1 / uncapped boundary regimes of Theorems 1–2). Every discrepancy is accompanied by a machine-checked counterexample on a genuine probability space and a sharp repaired theorem; see `## Formalization Notes` for details.
