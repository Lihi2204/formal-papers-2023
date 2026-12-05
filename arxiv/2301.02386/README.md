# Lean 4 Formalization of `arXiv:2301.02386v1`

Formalization in Lean 4 of the variational model, stochastic ADMM algorithm, and subsequential
KKT convergence theory from Kevin Bui and Zichao (Wendy) Di, *"A Stochastic ADMM Algorithm for
Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic Total Variation"*.

## Source & Attribution

- **Title**: *A Stochastic ADMM Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic Total Variation*
- **Author(s)**: Kevin Bui, Zichao Di
- **Copyright**: Copyright © 2023 Kevin Bui, Zichao Di (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02386 (`arXiv:2301.02386v1`); DOI: https://doi.org/10.1088/1361-6420/ad2cfa; Inverse Problems (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Discrepancy Notes

- **Formalized mathematical scope**: Covers 100% of the compiled mathematical definitions, lemmas,
  algorithms (both blind `blind = true` and non-blind `blind = false` branches of
  Algorithm 1), assumptions, propositions, and theorems in
  Sections 2–3 and Appendices A–B of `main.tex`
  (`arXiv:2301.02386v1`), together with concrete joint-satisfiability witnesses across both AGM
  and IPM fidelity metrics (`ConvergenceExample.lean`, `NonblindConvergenceExample.lean`).
  Sections 4–5 report empirical MATLAB reconstruction benchmarks, runtime comparisons, and SSIM
  plots, which are experimental evaluations outside the mathematical theorem-proving scope.
- **Discrepancies & repairs**: See [Formalization Notes](#formalization-notes) for the sharp unit-sign condition
  $\|c_0\| = 1$ in (13) (`main.tex:186, 296–305`), the sharp domain condition
  on Lemma 2.1 (disproved at $\alpha > 1, c_0 = 0$ and proved in general under
  $\|c_0\| = 1 \lor \alpha \le 1$), normal-matrix singularity at $\omega = 0$, pixelwise `z`-SGD
  scaling, the $b/n$ typo and $0 < b$ condition in Lemma B.3, the $L^1$-integrability hypothesis
  in Lemma B.2, the uniform sample-path bounds (`C`/`R_primal` and `R_dual`) and IPM nonzero
  initialization guard `hinit_ipm` in Lemma 3.2–Theorem 3.5, and the pathwise
  simultaneous subsequence proof of Theorem 3.5.

---

## Module Map

Root import module: [`Papers/arxiv-2301.02386.lean`](Papers/arxiv_2301_02386/) (`Papers.«arxiv-2301.02386»`).

| Module | Contents & Corresponding Source Items |
| :--- | :--- |
| [`Operators.lean`](Papers/arxiv_2301_02386/Operators.lean) | Complex sign (`signSet`, `sgnWith`), vector/gradient norms, `aitvReg`, 2D periodic finite differences (`grad2D`, `grad2DTranspose`, `laplacian2D`), and unitary 2D DFT (`dftEquiv`). |
| [`Defs.lean`](Papers/arxiv_2301_02386/Defs.lean) | Probe/mask operators, AGM & IPM fidelity terms, constrained objective `aitvBlindObjective`, augmented Lagrangians (`augLagrangian`, `augLagrangianEReal`), Wirtinger/real gradients, and `IsKKTPoint`. |
| [`Prox.lean`](Papers/arxiv_2301_02386/Prox.lean) | Complex $\ell_1 - \alpha\ell_2$ proximal optimality (`l1L2Prox_isMinOn`, Lemma 2.1), $\alpha > 1$ counterexample, `v`- and `u`-subproblem minimizers, and subdifferential closure. |
| [`ProbabilityLemmas.lean`](Papers/arxiv_2301_02386/ProbabilityLemmas.lean) | Uniform mini-batch measure `uniformBatchMeasure`, i.i.d. sampling (`ae_forall_frequently_mem_miniBatch_of_isIIDSample`, Lemma B.3), summability (Lemma B.2), and martingale-difference convergence. |
| [`Estimators.lean`](Papers/arxiv_2301_02386/Estimators.lean) | Subproblem equivalences, normal-matrix kernel witness (`exists_zSubproblem_not_injective`), mask kernel lemma (Lemma 2.2), and SGD/PIE estimators (`omegaSGDEstimator`, `zSGDEstimator`, PIE variants). |
| [`Algorithm.lean`](Papers/arxiv_2301_02386/Algorithm.lean) | Algorithm state `ADMMPoint`, initialization `admmInit`, blind/non-blind step `admmStep`, trajectory `admmRun` (Algorithm 1), measurability, and IPM positivity invariant. |
| [`Assumptions.lean`](Papers/arxiv_2301_02386/Assumptions.lean) | Block filtrations `omegaStepSigma`/`zStepSigma`, `StochasticGradAssumption` (Assumption 3.1), non-blind $\omega$-invariance, and conditional unbiasedness of rescaled `omegaSGDEstimator`. |
| [`Boundedness.lean`](Papers/arxiv_2301_02386/Boundedness.lean) | Last-visit block constancy, explicit ball/IPM lower bounds, iterate and variance bounds (Lemma 3.2, `bounded_iterates_and_variance`). |
| [`SufficientDecrease.lean`](Papers/arxiv_2301_02386/SufficientDecrease.lean) | Expected sufficient decrease for $\omega$ and $z$ (Lemma 3.3, `expected_sufficient_decrease_omega`, `expected_sufficient_decrease_z`) and one-step augmented Lagrangian expectation inequality. |
| [`FiniteLength.lean`](Papers/arxiv_2301_02386/FiniteLength.lean) | Summable weighted expected squared gradients and $\liminf = 0$ (Proposition 3.4, `finite_length_liminf`). |
| [`MartingaleResidues.lean`](Papers/arxiv_2301_02386/MartingaleResidues.lean) | Almost-sure primal/dual step differences, delayed last-visit differences, primal/dual feasibility residuals, and martingale partial sums. |
| [`PrimalGradientContinuity.lean`](Papers/arxiv_2301_02386/PrimalGradientContinuity.lean) | Continuous primal-only $\omega$-gradient surrogate `gradOmegaOfPrimal` and a.s. asymptotic approximation (`ae_tendsto_gradOmega_sub_primal`). |
| [`SimultaneousSubseq.lean`](Papers/arxiv_2301_02386/SimultaneousSubseq.lean) | Deterministic oscillation-trapping extraction of a common subsequence driving both $\nabla_\omega \mathcal{L}$ and $\nabla_z \mathcal{L}$ to $0$ (`exists_simultaneous_grad_subseq`). |
| [`Convergence.lean`](Papers/arxiv_2301_02386/Convergence.lean) | Cluster-point KKT verification and main almost-sure subsequential KKT convergence theorem (Theorem 3.5, `kkt_subsequential_convergence`). |
| [`ConvergenceExample.lean`](Papers/arxiv_2301_02386/ConvergenceExample.lean) | Joint-satisfiability witnesses for `kkt_subsequential_convergence` on a 4-scan $2 \times 2$ ptychographic grid across both AGM and IPM (`exists_nonempty_kkt_convergence_witness`, `kkt_subsequential_convergence_on_grid`). |
| [`NonblindConvergence.lean`](Papers/arxiv_2301_02386/NonblindConvergence.lean) | Sharp unit-sign counterexamples for (13) (`exists_uUpdateScalar_not_isMin_agm_of_norm_lt_one`, `exists_uUpdateScalar_ipm_top_of_zero_sign`), non-blind KKT stationarity (`IsNonblindKKTPoint`), finite-length (`finite_length_liminf_nonblind`), and non-blind subsequential KKT convergence (`kkt_subsequential_convergence_nonblind`). |
| [`NonblindConvergenceExample.lean`](Papers/arxiv_2301_02386/NonblindConvergenceExample.lean) | Joint-satisfiability witnesses for `kkt_subsequential_convergence_nonblind` on a 4-scan $2 \times 2$ ptychographic grid across both AGM and IPM (`exists_nonempty_nonblind_kkt_convergence_witness`, `kkt_subsequential_convergence_nonblind_on_grid`). |

### Shared `PaperLib` Modules Imported

- `PaperLib.Analysis.Fourier.CircularConvolution2D`
- `PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D`
- `PaperLib.Optimization.VariationalAnalysis.HorizonClarke`
- `PaperLib.Probability.Independence.IIDSample`
- `PaperLib.Probability.StochasticApproximation.RobbinsSiegmund`

## Formalization Notes

Statement discrepancies and mathematical clarifications observed while formalizing Kevin Bui and
Zichao (Wendy) Di, *"A Stochastic ADMM Algorithm for Large-Scale Ptychography with Weighted
Difference of Anisotropic and Isotropic Total Variation"* (`arXiv:2301.02386v1`,
`main.tex`, DOI `https://doi.org/10.1088/1361-6420/ad2cfa`).
All counterexamples, repairs, and convergence proofs below hold under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Discrete Gradient Difference Terminology (`main.tex:198–219`)

- **Compiled source**: `main.tex:198` describes $\nabla_x$ and $\nabla_y$ as "forward horizontal and
  vertical difference operators", whereas the component formulas (`main.tex:208–218`) define
  periodic backward differences $(\nabla_x z)_i = z_i - z_{i-1}$ (wrapping at $i \equiv 1 \pmod n$)
  and $(\nabla_y z)_i = z_i - z_{i-n}$ (wrapping at $1 \le i \le n$).
- **Formalization**: `grad2DX` and `grad2DY` (`Operators.lean:638–658`) implement the explicit
  periodic backward-difference stencil of `main.tex:208–218`, verified against the formulas via
  `Papers.«arxiv-2301.02386».grad2DX_apply_formula` (`Operators.lean:866`) and
  `Papers.«arxiv-2301.02386».grad2DY_apply_formula` (`Operators.lean:960`).

### 2. Sharp Domain Condition on $\alpha$ in Lemma 2.1 (`main.tex:364–385, 884`)

- **Compiled source**: Lemma 2.1 (`main.tex:365–385`) asserts that the piecewise
  closed-form expression `x^*` solves the proximal problem
  $\min_x \lambda(\|x\|_1 - \alpha \|x\|_2) + \frac{1}{2}\|x - x'\|_2^2$ for all $\lambda > 0$
  and $\alpha \ge 0$, using the set-valued sign $\mathrm{sgn}(0) \in \{c' \in \mathbb{C} : |c'| \le 1\}$
  (`main.tex:186`).
- **Counterexample**: When $\alpha > 1$ and the representative $c_0 \in \mathrm{sgn}(0)$ is chosen
  with $|c_0| < 1$ (e.g., $c_0 = 0$) at $x' = 0$, Case 3 (`main.tex:379`, since
  $(1 - \alpha)\lambda < 0 = \|x'\|_\infty$) outputs $x^* = 0$ with objective value $0$, whereas a
  1-sparse vector of norm $(\alpha - 1)\lambda > 0$ achieves strictly lower objective value
  $-\frac{1}{2}((\alpha - 1)\lambda)^2 < 0$.
  - Formal disproof: `Papers.«arxiv-2301.02386».exists_l1L2Prox_not_isMinOn_of_one_lt`
    (`Prox.lean:454`).
- **Repair**: The closed-form formula is an exact global minimizer if and only if
  $\|c_0\| = 1 \lor \alpha \le 1$ (`Papers.«arxiv-2301.02386».l1L2Prox_isMinOn`,
  `Prox.lean:421`). In particular, it holds unconditionally for every $c_0$ with $\|c_0\| \le 1$ in
  the paper's model regime $\alpha \in [0, 1]$ (`main.tex:250`;
  `Papers.«arxiv-2301.02386».l1L2Prox_isMinOn_of_le_one`, `Prox.lean:438`), and for all
  $\alpha \ge 0$ whenever $\|c_0\| = 1$ (`Papers.«arxiv-2301.02386».l1L2Prox_isMinOn_of_unit`,
  `Prox.lean:445`).

### 2a. Sharp Unit-Sign Selection $\|c_0\| = 1$ in (13) (`main.tex:186, 296–305`)

- **Compiled source**: `main.tex:186` defines $\mathrm{sgn}(0) \in \{c' \in \mathbb{C} : |c'| \le 1\}$,
  and (13) (`main.tex:296–305`) writes the $u$-subproblem update as a radial
  factor multiplied by $\mathrm{sgn}(\mathcal{F}(P_j^t z^t) - \frac{1}{\beta_1}\Lambda_j^t)$.
- **Counterexamples at $|c_0| < 1$**: When $w' = \mathcal{F}(P_j^t z^t) - \frac{1}{\beta_1}\Lambda_j^t = 0$,
  $d = 1$, $\beta_1 = 1$, and $c_0 = 0 \in \mathrm{sgn}(0)$, (13) produces
  $u^* = 0$:
  - Under AGM, $u^* = 0$ attains objective $1/2$, strictly worse than $u = 1/2$ (objective $1/4$;
    `Papers.«arxiv-2301.02386».exists_uUpdateScalar_not_isMin_agm_of_norm_lt_one`,
    `NonblindConvergence.lean:57`).
  - Under IPM, $u^* = 0$ hits the logarithmic barrier singularity $+\infty$, strictly worse than
    $u = 1$ (`Papers.«arxiv-2301.02386».exists_uUpdateScalar_ipm_top_of_zero_sign`,
    `NonblindConvergence.lean:75`).
- **Repair**: Choosing a unit-modulus representative $\|c_0\| = 1$ in $\mathrm{sgn}(0)$ ensures
  global optimality of `uUpdateVec` (`Papers.«arxiv-2301.02386».uUpdateVec_isMinOn`, `Prox.lean:1158`)
  and preserves the IPM positivity invariant (`admmRun_u_ne_zero_of_ipm`, `Algorithm.lean:755`).

### 3. Normal Matrix Invertibility (`main.tex:402`) and Pixelwise `z`-SGD Scaling (`main.tex:441–449`)

- **Normal matrix invertibility (`main.tex:402`)**: `main.tex:402` states that the coefficient matrix
  $\beta_1 \sum_{j=1}^N (P_j^{t+1})^* P_j^{t+1} - \beta_2 \Delta$ of the `z`-subproblem optimality
  system (25) is invertible. When the probe vanishes ($\omega = 0$), every nonzero
  constant image $z \neq 0$ satisfies $P_j z = 0$ and $\Delta z = 0$, lying in the kernel of the
  operator (`Papers.«arxiv-2301.02386».exists_zSubproblem_not_injective`, `Estimators.lean:307`).
- **Unscaled `z`-SGD expectation (`main.tex:441–449`)**: At each pixel $i$, the estimator
  $\tilde{\nabla}_z^{SGD} \mathcal{L}$ (`main.tex:444–449`) is introduced "up to a constant multiple
  at each pixel". Under uniform mini-batch sampling of size $b$ without replacement and full scan
  coverage (`FullScanCoverage S`), pixels with empty active batch $n_i^t = \emptyset$ contribute $0$,
  giving exact pixelwise expectation
  $\mathbb{E}[(\tilde{\nabla}_z^{SGD} \mathcal{L})_i] = \frac{\mathbb{P}(n_i^t \neq \emptyset)}{|N_i|} (\nabla_z \mathcal{L})_i$
  (`Papers.«arxiv-2301.02386».integral_zSGDEstimator_apply`, `Estimators.lean:725`). The convergence
  theorem (Theorem 3.5) takes general estimators satisfying
  Assumption 3.1.

### 4. Mini-Batch Index Typo and Positive Batch-Size Guard in Lemma B.3 (`main.tex:967–971`)

- **Compiled source**: Lemma B.3 (`main.tex:967–971`) assumes $b \le N$ and writes
  $\sum_{t=1}^\infty \mathbb{P}(j \in n^t) = \sum_{t=1}^\infty \frac{b}{n} = \infty$.
- **Clarification**: The denominator is the scan count $N$ rather than the image side length $n$,
  and positivity $0 < b$ is required alongside $b \le N$. At $b = 0$, every sampled mini-batch is
  empty and never visits any $j$ almost surely
  (`Papers.«arxiv-2301.02386».not_frequently_mem_miniBatch_zero`, `ProbabilityLemmas.lean:361`),
  while for $0 < b \le N$ every index $j$ is sampled infinitely often simultaneously almost surely
  (`Papers.«arxiv-2301.02386».ae_forall_frequently_mem_miniBatch_of_isIIDSample`,
  `ProbabilityLemmas.lean:338`).

### 5. Joint Subsequence Extraction and Sample-Path Limit Passage in Theorem 3.5 (`main.tex:1209–1213, 1326–1333`)

- **Compiled source**:
  1. At `main.tex:1209–1213`, the proof invokes the two separate limits
     $\liminf_t \mathbb{E}[\|\nabla_\omega \mathcal{L}(\omega^t)\|_2^2] = 0$ and
     $\liminf_t \mathbb{E}[\|\nabla_z \mathcal{L}(z^t)\|_2^2] = 0$ from
     Proposition 3.4 to obtain a single common subsequence $\{t_k\}$ along
     which both expectations converge to zero.
  2. At `main.tex:1326–1333`, the proof selects a sample-dependent convergent subsequence
     $(Z^{t_{k_\ell}}, \Omega^{t_{k_\ell}}) \to (Z^\star, \Omega^\star)$ and then applies bounded
     convergence to expectations along $t_{k_\ell}$ to deduce
     $\nabla_\omega \mathcal{L}(Z^\star, \Omega^\star) = 0$ and
     $\nabla_z \mathcal{L}(Z^\star, \Omega^\star) = 0$ a.s.
- **Resolution in formal proof**: Theorem 3.5 (`Papers.«arxiv-2301.02386».kkt_subsequential_convergence`,
  `Convergence.lean:662`) holds under the stated hypotheses without additional assumptions by
  working pathwise almost surely:
  - Square-summable martingale differences
    $\delta_\omega^t(\nabla_\omega \mathcal{L}(\omega^t) - g_\omega^t)$ and
    $\delta_z^t(\nabla_z \mathcal{L}(z^t) - g_z^t)$ converge almost surely
    (`ae_exists_tendsto_sum_martingale`, `MartingaleResidues.lean:847`).
  - Eliminating $(u^{t+1}, \Lambda^t)$ via the continuous primal surrogate `gradOmegaOfPrimal` yields
    a uniformly continuous function of $(\omega^t, z^t)$ on primal closed balls that agrees
    asymptotically with $\nabla_\omega \mathcal{L}(\omega^t)$ a.s.
    (`ae_tendsto_gradOmega_sub_primal`, `PrimalGradientContinuity.lean:387`).
  - Deterministic oscillation trapping extracts, for a.e. trajectory, a single strictly increasing
    subsequence $\psi$ along which both $\nabla_\omega \mathcal{L}(\omega^{\psi(k)}) \to 0$ and
    $\nabla_z \mathcal{L}(z^{\psi(k)}) \to 0$ simultaneously (`exists_simultaneous_grad_subseq`,
    `SimultaneousSubseq.lean:340`), after which compactness yields a convergent sub-subsequence
    $\varphi = \psi \circ \chi$ to a KKT point.

### 6. Uniform Sample-Path Bounds and IPM Initialization Guard in Lemma 3.2–Theorem 3.5 (`main.tex:545–579`)

- **Uniform sample-path bounds (`C`/`R_primal` and `R_dual`)**: In `main.tex`, Lemma 3.2 through
  Theorem 3.5 state pathwise boundedness of $\{(\omega^t, z^t)\}_{t=1}^\infty$ and
  $\sum_{t=1}^\infty \|\Omega^{t+1} - \Omega^t\|_2^2 < \infty$. To take expectations
  $\mathbb{E}[\mathcal{L}(\omega^t)]$, $\mathbb{E}[\mathcal{L}(z^t)]$, and uniform $L^1$/$L^2$
  bounds in `bounded_iterates_and_variance` (`Boundedness.lean`) through
  `kkt_subsequential_convergence` (`Convergence.lean`) and `kkt_subsequential_convergence_nonblind`
  (`NonblindConvergence.lean`), the formalization makes explicit uniform sample-path bounds
  $C > 0$ (`R_primal`, with $\|\omega^t\| \le C$ and $\|z^t\| \le C$ for all $t, \omega_0$) and
  $R_{\mathrm{dual}} \ge 0$ (with $\sum_{t=0}^\infty (\|\Lambda^{t+1} - \Lambda^t\|^2 + \|y^{t+1} - y^t\|^2) \le R_{\mathrm{dual}}$
  for all $\omega_0$).
- **IPM nonzero initialization guard (`hinit_ipm`)**: Under the intensity Poisson metric (`.ipm`),
  the extended-real fidelity term `ipmScalarEReal` evaluates to $+\infty$ when $d_{j,k} > 0$ and
  $(u_j)_k = 0$. Because the mini-batch $u$-update leaves $(u_j)$ unchanged whenever $j \notin n^t$,
  `bounded_iterates_and_variance` through `kkt_subsequential_convergence` include the guard
  `hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0`, which together with
  $\|c_0\| = 1$ preserves $(u_j^t)_k \neq 0$ for all $t \ge 0$ (`admmRun_u_ne_zero_of_ipm`,
  `Algorithm.lean:755`).

### 7. $L^1$-Integrability Hypothesis in Lemma B.2 (`main.tex:964–966`)

- **Compiled source**: Lemma B.2 (`main.tex:964–966`) assumes $\sum_{j=1}^\infty \mathbb{E}[|X_j|] < \infty$
  and concludes that $\sum_{j=1}^\infty X_j$ converges absolutely a.s.
- **Formalization**: `Papers.«arxiv-2301.02386».ae_summable_of_summable_integral_norm`
  (`ProbabilityLemmas.lean:375`) generalizes Lemma B.2 to any complete normed additive commutative
  group and explicitly assumes `Integrable (X j) μ` for each $j \in \mathbb{N}$ so that the
  Bochner integrals $\int \|X_j\| \, d\mu$ match $\mathbb{E}[\|X_j\|]$.
