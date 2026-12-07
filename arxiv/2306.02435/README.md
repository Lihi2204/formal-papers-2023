# On the Complexity of Linear Systems: Rate–Distortion Theory and Emulating Systems (`arXiv:2306.02435v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Eric Wendel, John Baillieul, and Joseph Hollmann**, *"On the complexity
of linear systems: an approach via rate distortion theory and emulating systems"*
(`arXiv:2306.02435v1`, 2023), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

This document records mathematical statement discrepancies identified during formalization of
**Eric Wendel, John Baillieul, and Joseph Hollmann**, *"On the complexity of linear systems: an
approach via rate distortion theory and emulating systems"* (`arXiv:2306.02435v1`, dated
2023-06-04, compiled source `rate-distortion-final.tex`). Each item
is accompanied by a compiling Lean 4 counterexample on genuine mathematical carriers and sharp
amended theorems.

---

### 1. Omitted Finite Reference-Distortion Hypothesis in the Direct Source Coding Theorem (Section II, Theorem `\label{thm:code-rate}`, lines 229–233)

- **Source location (`arXiv:2306.02435v1`)**: `rate-distortion-final.tex`, Section II, Theorem `\label{thm:code-rate}` (lines 229–233; cf. lines 174–184).
- **Note**:
  Theorem `\label{thm:code-rate}` states that for any memoryless source $X \sim p(x)$ taking values in $\mathsf{V} \subseteq \mathbb{R}^n$ under squared $L_2$ distortion $\rho(x, \hat{x}) = \|x - \hat{x}\|_2^2$, any $D \ge 0$, and any $\varepsilon > 0$, there exists a finite $(K, L)$ source code with average distortion $\bar{D} \le D + \varepsilon$ and rate $R < R(D) + \varepsilon$. No tail integrability hypothesis (such as $\exists \hat{x}_0 \in \mathbb{R}^n, \mathbb{E}[\|X - \hat{x}_0\|_2^2] < \infty$, as in Berger's Theorem 7.2.4–5) is imposed. Even when $X$ has a smooth Lebesgue density on $\mathbb{R}$ and finite rate-distortion function $R(D) < \infty$ at $D = 1$, if $\mathbb{E}[\|X - \hat{x}_0\|_2^2] = \infty$ for every $\hat{x}_0 \in \mathbb{R}$, then every finite $(K, L)$ block source code has $\bar{D} = \infty > D + \varepsilon$.
- **Compiling Lean counterexample** (`Papers/arxiv_2306_02435/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2306_02435.heavyTailSmoothSource_counterexample`: constructs the dyadic Gaussian mixture $X \sim \sum_{k=0}^\infty 2^{-(k+1)} \mathcal{N}(2^k, 1/2)$ on $\mathbb{R}$, proving `heavyTailSmoothSource ≪ volume` and `rateDistortion heavyTailSmoothSource squaredEuclideanDistortion 1 < ∞`, yet `C.expectedDistortion heavyTailSmoothSource squaredEuclideanDistortion = ∞` for every $(K, L)$ block source code ($K, L \ge 1$).
- **Sharp amended theorems** (`PaperLib/InformationTheory/RateDistortion/CodingTheorem.lean`, `Papers/arxiv_2306_02435/SystemComplexity.lean`):
  - `InformationTheory.RateDistortion.exists_blockSourceCode_rateNats_lt_and_isAdmissible` and `Papers.arxiv_2306_02435.direct_source_coding_bits` add the finite reference-distortion hypothesis `∃ y₀, Integrable (fun x ↦ ρ x y₀) μ` and finiteness `rateDistortionBits μ ρ D ≠ ∞`; `integrable_squaredEuclideanDistortion_multivariateGaussian` verifies this hypothesis for all multivariate Gaussian sources.

---

### 2. Omitted Transpose in the Time-Varying Process-Noise Gramian (Section III, Equation `\eqref{eqn:noise-gramian}`, line 378)

- **Source location (`arXiv:2306.02435v1`)**: `rate-distortion-final.tex`, Section III, equation `\eqref{eqn:noise-gramian}` (line 378).
- **Note**:
  Equation `\eqref{eqn:noise-gramian}` prints
  \[
    \mathcal{W}_t(\Delta t):= \int_t^{t+\Delta t} \Phi(t+\Delta t, \tau) \, N \, \Phi(t+\Delta t, \tau) \, d\tau,
  \]
  omitting the matrix transpose ${}^T$ on the right propagator factor $\Phi(t+\Delta t, \tau)^T$ (whereas the time-invariant specialization `\eqref{eqn:noise-gramian-LTI}` on line 393 writes $e^{A(\Delta t - \tau)} N e^{A^T(\Delta t - \tau)}$). For non-symmetric $A$, the untransposed integral is not symmetric and does not equal $\mathrm{Cov}(\Delta X(t))$.
- **Compiling Lean counterexample** (`Papers/arxiv_2306_02435/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2306_02435.untransposed_gramian_counterexample`: for $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $N = I_2$, $t = 0$, and $\Delta t = 1$, evaluates the untransposed integral to $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ (`¬ Wbad.IsSymm`), whereas the true covariance Gramian is $\begin{pmatrix} 4/3 & 1/2 \\ 1/2 & 1 \end{pmatrix}$.
- **Sharp amended definitions and theorems** (`Papers/arxiv_2306_02435/StochasticLinearSystem.lean`):
  - `Papers.arxiv_2306_02435.processNoiseGramian` uses $\Phi(t+\Delta t, \tau) N \Phi(t+\Delta t, \tau)^T$, proved symmetric (`isSymm_processNoiseGramian`), positive semidefinite (`posSemidef_processNoiseGramian`), and equal to $\mathrm{Cov}(\Delta X(t))$ (`covariance_stochasticNoiseIncrement_apply`, `hasLaw_stateIncrement`).

---

### 3. Zero-Distortion Singularity $D = 0$ in Proposition III.1 and Corollary III.3 (Section III, lines 383 & 443)

- **Source location (`arXiv:2306.02435v1`)**: `rate-distortion-final.tex`, Section III, Proposition `\label{prop:lti-code-rate-dx}` (line 383) and Corollary `\label{cor:sampling-rate-capacity}` (line 443).
- **Note**:
  1. Proposition `\label{prop:lti-code-rate-dx}` states that the small-distortion formula $R_{t,\Delta t}(D) = \frac{1}{2}\ln\det \mathcal{W}_t(\Delta t) - \frac{1}{2}\ln\det(\frac{D}{n}I)$ holds for $0 \le D < n \min_i\{\lambda_i(\mathcal{W}_t(\Delta t))\}$. At $D = 0$, $\det(\frac{D}{n}I) = 0$ so $\ln\det(\frac{D}{n}I)$ is singular, and for $\mathcal{W}_t(\Delta t) \succ 0$ the true rate-distortion value is $R_{t,\Delta t}(0) = +\infty$.
  2. Corollary `\label{cor:sampling-rate-capacity}` asserts that when the Lyapunov equation has no solution, there exists a finite sampling rate $f_s < \infty$ with $C > R_{1/f_s}(D)$ *"for any $D \ge 0$"*. When $N \succ 0$ and $D = 0$, $\mathcal{W}(1/f_s) \succ 0$ for every finite $f_s > 0$, so $R_{1/f_s}(0) = +\infty$ and $C > R_{1/f_s}(0)$ fails for every finite capacity $C \in \mathbb{R}$.
- **Compiling Lean counterexample** (`Papers/arxiv_2306_02435/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2306_02435.cor_sampling_rate_zero_distortion_counterexample`: on `fig1MatrixB` with $N = 0.01 I_2$ (which admits no Lyapunov solution), proves `rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixB ((1 / 100 : ℝ) • 1) (1 / fs))) squaredEuclideanDistortion 0 = ∞` for every $f_s > 0$.
- **Sharp amended theorems** (`Papers/arxiv_2306_02435/SystemComplexity.lean`):
  - `Papers.arxiv_2306_02435.prop_increment_code_rate_small_distortion` and `cor_sampling_rate_capacity` require $D > 0$, while `systemComplexityNats_zero_of_posDef` and `not_isAdmissible_zero_multivariateGaussian` formalize the exact $D = 0$ behavior ($R_{t,\Delta t}(0) = \infty$).

---

### 4. Missing Factor $\frac{1}{2}$ and Multidimensional Max-Formula in the Proof of Proposition III.2 (Section III, lines 417 & 423)

- **Source location (`arXiv:2306.02435v1`)**: `rate-distortion-final.tex`, Section III, proof of Proposition `\label{prop:max-code-rate}` (lines 417 and 423).
- **Note**:
  1. Line 417 writes $\dot{\tilde{R}}_{\Delta t}(D) := \frac{d R_{\Delta t}(D)}{d\Delta t} = \tr\big(\mathcal{W}^{-1}(\Delta t)\frac{d\mathcal{W}(\Delta t)}{d\Delta t}\big)$, omitting the factor $\frac{1}{2}$ from $\tilde{R}_{\Delta t}(D) = \frac{1}{2}\ln\det\mathcal{W}(\Delta t) - \frac{1}{2}\ln\det(\frac{D}{n}I)$.
  2. Line 423 writes $R_{\Delta t}(D) = \max(0, \tilde{R}_{\Delta t}(D))$. While this holds in dimension $n = 1$, in dimension $n \ge 2$ reverse water-filling truncates individual eigenvalues rather than taking $\max(0, \tilde{R}_{\Delta t}(D))$; when $n \lambda_{\min}(\mathcal{W}(\Delta t)) < D < \mathrm{tr}(\mathcal{W}(\Delta t))$, $\tilde{R}_{\Delta t}(D)$ can be negative while $R_{\Delta t}(D) > 0$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2306_02435/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2306_02435.prop_max_code_rate_logdet_deriv_factor_counterexample`: for $n = 1$, $A = -1$, $N = 1$, $\Delta t = \ln 2$, proves that the derivative of $\frac{1}{2}\ln\det\mathcal{W}(\Delta t)$ is $1/3$ whereas $\tr(\mathcal{W}^{-1}\dot{\mathcal{W}}) = 2/3$.
  - `Papers.arxiv_2306_02435.prop_max_code_rate_proof_max_formula_counterexample`: for $A = \mathrm{diag}(-1/8, -2)$, $N = I_2$, $D = 2$, proves $\max(0, \tilde{R}_\infty(2)) = \max(0, \tilde{R}_8(2)) = 0$ whereas $R_\infty(2) = \frac{1}{2}\ln(16/7) > 0$ and $R_8(2) > 0$.
- **Sharp amended theorems** (`Papers/arxiv_2306_02435/StochasticLinearSystem.lean`, `Papers/arxiv_2306_02435/SystemComplexity.lean`):
  - `hasDerivAt_half_log_det_ltiNoiseGramian` proves the exact derivative with factor `2⁻¹`; `ltiSystemComplexityNats_eq_max_smallDistortionApprox_of_card_one` proves the $\max(0, \tilde{R}_{\Delta t}(D))$ formula for $n = 1$; and `ltiSystemComplexityNats_le_equilibrium` and `tendsto_ltiSystemComplexityNats_atTop` establish $R_{\Delta t}(D) \le R_\infty(D)$ and $R_{\Delta t}(D) \to R_\infty(D)$ in all dimensions via Loewner monotonicity and spectral continuity.

---

### 5. Algebraic vs. Positive-Semidefinite Lyapunov Solutions for Non-Hurwitz Systems (Section III, lines 437–441 & 446)

- **Source location (`arXiv:2306.02435v1`)**: `rate-distortion-final.tex`, Section III, lines 437–441 and Corollary `\label{cor:sampling-rate-capacity}` proof (line 446).
- **Note**:
  The text conflates non-Hurwitz stability with non-existence of *any* algebraic solution to $A \mathcal{W}_\infty + \mathcal{W}_\infty A^T + N = 0$ (citing Figure 1(b, c)). Whenever $\lambda_i(A) + \lambda_j(A) \ne 0$ for all eigenvalues of $A$, the Sylvester operator $W \mapsto A W + W A^T$ is invertible and admits a unique (indefinite) algebraic solution even when $A$ is unstable—in particular, for Figure 1(c) ($A = \begin{pmatrix} 0 & 1 \\ -1 & 2 \end{pmatrix}$, eigenvalues $\{1, 1\}$) with $N = I_2$. What fails to exist for non-Hurwitz $A$ (with $N \succ 0$) is a *positive semidefinite* covariance solution $W \succeq 0$.
- **Compiling Lean counterexample** (`Papers/arxiv_2306_02435/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2306_02435.exists_indefinite_lyapunov_fig1MatrixC_and_not_posSemidef`: exhibits the symmetric indefinite solution $W_c = \begin{pmatrix} -3/2 & -1/2 \\ -1/2 & -1/2 \end{pmatrix}$ to $A_c W_c + W_c A_c^T + I_2 = 0$ for Figure 1(c), and proves no $W \succeq 0$ exists for any $N \succ 0$.
- **Sharp amended theorems** (`Papers/arxiv_2306_02435/SystemComplexity.lean`):
  - `isHurwitzStable_iff_exists_posSemidef_lyapunov` establishes $A$ is Hurwitz iff a positive semidefinite solution $W \succeq 0$ exists (for $N \succ 0$), and `tendsto_ltiSystemComplexityBits_atTop_of_no_posSemidef_lyapunov` / `exists_min_samplingRate_gt_capacity_of_no_posSemidef_lyapunov` prove unbounded growth and the minimum sampling-rate threshold under `¬ ∃ W, W.PosSemidef ∧ A * W + W * Aᵀ + N = 0` (covering both Figure 1(b) and Figure 1(c)), alongside the literal `*_of_no_lyapunov` corollaries.

---

### 6. Attainable-Increment Variable, Block-Extension Code Rate, and Total Dwell-Time Bound (Section IV, lines 496, 513 & 525)

- **Source location (`arXiv:2306.02435v1`)**: `rate-distortion-final.tex`, Section IV, attainable-increment display (line 496), Subsection IV-A block-extension rate (line 513), and Subsection IV-A total dwell-time bound (line 525; citing Definition `\label{defn:emu-sys}` on line 521).
- **Statement discrepancies**:
  1. Line 496 writes $\mathcal{A}_{x(t)}^{\mathcal{U}, \mathcal{V}}(\Delta t) = \{\phi(x(t), \tau, u) - x(t) \mid t \in [t, t+\Delta t], u \in \mathcal{U}\}$, reusing initial time $t$ as the bound variable where duration $\tau \in [0, \Delta t]$ is intended.
  2. Line 513 defines coordinatewise block extensions $f^L : \mathsf{V}^L \to \mathsf{U}^L$, $g^L : \mathsf{U}^L \to \mathsf{V}^L$ on $L$-tuples of $N$-sequences $I^L \in ([K]^N)^L$ and states that this yields a $(K^N, L)$-source code of rate $R = \frac{N}{L}\log_2(K)$ bits/symbol. A coordinatewise extension into $([K]^N)^L$ uses $(K^N)^L$ codewords and therefore has rate $N \log_2(K)$ bits/symbol; achieving rate $\frac{N}{L}\log_2(K)$ requires a $(K^N, L)$ block source code encoding $L$-blocks jointly into $[K]^N$.
  3. Lines 521 and 525 consider general binary controls $u(\tau) \in \{0, 1\}^K$ (Definition `\label{defn:emu-sys}`) and state $Z(t) := \sum_{i=1}^K \delta t_i \le \Delta t$. Because general binary controls allow all $K$ vector fields to be active simultaneously ($u(\tau) = (1, \dots, 1)$), the sharp bound is $Z(t) \le K \Delta t$; the bound $Z(t) \le \Delta t$ holds under the elementary activation constraint $\|u(\tau)\|_1 \le 1$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2306_02435/EmulatingSystems.lean`):
  - `Papers.arxiv_2306_02435.uniformSwitching_rate_counterexample`: at $n = 1, K = 2, N = 1, L = 2$, constructs a source where the coordinatewise extension achieves zero distortion at rate $1 = N \log_2 K$ bit/symbol whereas no $(2^1, 2)$ block code at rate $\frac{1}{2}\log_2 2 = 1/2$ bit/symbol is $0$-admissible.
  - `Papers.arxiv_2306_02435.exists_binaryControl_totalDwellTime_gt`: for $K = 2$ and $\Delta t = 1$, exhibits the constant binary control $u \equiv (1, 1)$ with total dwell time $Z = 2 > 1$.
- **Sharp amended definitions and theorems** (`Papers/arxiv_2306_02435/EmulatingSystems.lean`):
  - `EmulatingSystem.attainableIncrements` ranges over `τ ∈ Icc 0 Δt`; `uniformSwitchingBlockCode_rateBits` and `productUniformSwitchingBlockCode_rateBits` formalize the exact $(K^N, L)$ and $((K^N)^L, L)$ code rates; and `totalDwellTime_le_card_mul`, `totalDwellTime_le_of_elementary`, and `simplexDecompressor_mem_elementary_attainableIncrements` establish the sharp general and elementary dwell-time bounds.

---

### 7. Worked Bit-Rate Value in the Section IV-B Numerical Benchmark (Section IV-B, lines 576–577)

- **Source location (`arXiv:2306.02435v1`)**: `rate-distortion-final.tex`, Section IV-B (lines 576–577).
- **Note**:
  For the stable planar LTI system of Figure 1(a) ($A = \begin{pmatrix} 0 & 1 \\ -1 & -1 \end{pmatrix}$) with process noise intensity $N = 0.01 I_2$, sampling rate $f_s = 100$ Hz ($\Delta t = 0.01$ s), and admissible mean square distortion $D = 0.01$, the text states that *"the minimum required code rate (Proposition \ref{prop:lti-code-rate-dx}) is 2 bits/symbol per channel use, or a data rate of 200 bits/symbol/sec."* Because $e^{s A^T}$ is a Euclidean contraction for all $s \ge 0$, $\mathcal{W}(\Delta t) \preceq (c \Delta t) I_2$ whenever $N = c I_2$ ($c \ge 0$). At $c = 0.01$ and $\Delta t = 0.01$, $\mathrm{tr}(\mathcal{W}(0.01)) \le 2 \times 10^{-4} \le 0.01 = D$, so the true minimum admissible code rate is **$0$ bits/symbol** (and even for $N = I_2$, the rate is at most $1$ bit/symbol, strictly less than $2$ bits/symbol).
- **Compiling Lean counterexample** (`Papers/arxiv_2306_02435/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2306_02435.posSemidef_smul_one_sub_ltiNoiseGramian_fig1MatrixA` and `Papers.arxiv_2306_02435.sec4b_worked_rate_counterexample`: prove $\mathcal{W}(0.01) \preceq (0.01 c) I_2$ for `fig1MatrixA`, deduce `rateDistortionBits ... (1 / 100) = 0 ≠ ENNReal.ofReal 2` for $N = 0.01 I_2$, and prove `rateDistortionBits ... (1 / 100) ≤ ENNReal.ofReal 1 < ENNReal.ofReal 2` even for $N = I_2$.

## Source & Attribution

- **Title**: *On the complexity of linear systems: an approach via rate distortion theory and emulating systems*
- **Author(s)**: Eric Wendel, John Baillieul, Joseph Hollmann
- **Copyright**: Copyright © 2023 Eric Wendel, John Baillieul, Joseph Hollmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.02435 (`arXiv:2306.02435v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All definitions, lemmas, propositions, theorems, corollaries, and proofs in the compiled text of
`rate-distortion-final.tex` (`arXiv:2306.02435v1`) are formalized
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **General and Multivariate Gaussian Rate–Distortion Theory**
   (`PaperLib/InformationTheory/RateDistortion/{Basic,CodingTheorem,Gaussian}.lean`,
   instantiated in `Papers/arxiv_2306_02435/SystemComplexity.lean`):
   - Measure-theoretic rate–distortion function $R_{\mu, \rho}(D)$ (nats and bits per symbol),
     $(M, L)$ block source codes, product-source mutual information superadditivity, and Shannon's
     rate–distortion converse (`BlockSourceCode.rateDistortion_le_rateNats`).
   - Shannon–Berger direct rate–distortion coding theorem
     (`exists_blockSourceCode_rateNats_lt_and_isAdmissible`) and operational characterization
     (`sInf_isAchievableRateNats`, `sInf_isAchievableRateBits`) under finite reference-symbol
     distortion.
   - Exact scalar and multivariate Gaussian rate–distortion functions under squared Euclidean
     distortion (`rateDistortion_gaussianReal`), Kolmogorov's reverse water-filling formula
     (`rateDistortion_multivariateGaussian`), the small-distortion log-determinant formula
     (`rateDistortion_multivariateGaussian_of_div_le_det`), and Loewner-order covariance
     monotonicity (`rateDistortion_multivariateGaussian_mono`).
2. **Stochastic Linear Systems, Gramians, and Lyapunov Evolution**
   (`Papers/arxiv_2306_02435/StochasticLinearSystem.lean`):
   - Time-varying process-noise Gramian $\mathcal{W}_t(\Delta t)$ (`processNoiseGramian`),
     time-invariant Gramian $\mathcal{W}(\Delta t)$ (`ltiNoiseGramian`), and infinite-horizon
     equilibrium Gramian $\mathcal{W}_\infty$ (`ltiInfiniteGramian`).
   - Differential Lyapunov equation (`hasDerivAt_ltiNoiseGramian`), Jacobi log-determinant
     derivative (`hasDerivAt_half_log_det_ltiNoiseGramian`), convergence
     $\mathcal{W}(\Delta t) \to \mathcal{W}_\infty$ (`tendsto_ltiNoiseGramian_atTop`), and
     existence/uniqueness of the continuous algebraic Lyapunov solution for Hurwitz-stable $A$
     (`existsUnique_lyapunov_solution`).
   - Variation-of-constants Wiener-integral representation of $\Delta X(t)$, independence of
     future noise increments from past integrals (`indepFun_stochasticNoiseIncrement_past`),
     exact Gaussian law $\Delta X(t) \sim \mathcal{N}(\Delta \mu(t), \mathcal{W}_t(\Delta t))$
     (`hasLaw_stateIncrement`, `hasLaw_stateIncrement_const`), and Itô SDE mean-increment bridge
     (`integral_isLinearItoSDESolution_sub_eq`).
3. **System Complexity, Stability, and Attention-Varying Sampling**
   (`Papers/arxiv_2306_02435/SystemComplexity.lean`):
   - Linear system complexity $R_{t,\Delta t}(D)$ and $R_{\Delta t}(D)$ in nats and bits
     (`systemComplexityNats`, `systemComplexityBits`, `ltiSystemComplexityNats`,
     `ltiSystemComplexityBits`).
   - Small-distortion and reverse water-filling complexity formulas
     (`prop_increment_code_rate_small_distortion_bits`, `prop_increment_code_rate_waterFill_bits`),
     equilibrium upper bound $R_{\Delta t}(D) \le R_\infty(D)$ and convergence
     $R_{\Delta t}(D) \to R_\infty(D)$ for Hurwitz-stable systems
     (`ltiSystemComplexityBits_le_equilibrium`, `tendsto_ltiSystemComplexityBits_atTop`).
   - Equivalence of Hurwitz stability and positive-semidefinite Lyapunov solutions
     (`isHurwitzStable_iff_exists_posSemidef_lyapunov`), unbounded complexity growth as
     $\Delta t \to \infty$ for non-Hurwitz systems
     (`tendsto_ltiSystemComplexityBits_atTop_of_no_posSemidef_lyapunov`), and the sampling-rate
     dichotomy with respect to channel capacity $C$ (`cor_sampling_rate_capacity`).
4. **Emulating Systems and Non-Parametric Data-Based Emulation**
   (`Papers/arxiv_2306_02435/EmulatingSystems.lean`):
   - Finitely-switched binary controls on $[t, t+\Delta t]$, Carathéodory trajectories, integral
     endpoint map $\phi(x_0, \Delta t, u)$, attainable sets, and attainable increments
     (`EmulatingSystem`, `endpointMap`, `EmulatingSystem.attainableIncrements`).
   - Flow-composition reduction for piecewise one-hot controls
     (`endpointMap_piecewiseOneHot_eq_composedAutonomousFlow`), uniform-switching $(K^N, L)$ and
     $((K^N)^L, L)$ block source codes (`uniformSwitchingBlockCode`,
     `productUniformSwitchingBlockCode`), constant vector field dwell-time simplex decompression
     (`simplexDecompressor_dwellStdSimplex_eq`,
     `simplexDecompressor_mem_elementary_attainableIncrements`), and weak-composition codes
     (`compositionBlockCode`).
   - Minimum-$\ell_1$ linear-programming compressor (`lpCompressor`,
     `simplexDecompressor_lpCompressor`), empirical simplex averaging, multinomial-sampling
     emulated increment law (`emulatedIncrementLaw`, `dataBasedEmulationLaw`), unbiasedness
     (`integral_dataBasedEmulationLaw_of_const_scale`), and global conic spanning of $\mathbb{R}^2$
     by the 24-vector source family (`conicHullIncrements_sunGridSourceFamily`).
5. **Benchmarks, Joint Non-Vacuity, and Discrepancy Witnesses**
   (`Papers/arxiv_2306_02435/ExamplesAndErrata.lean`):
   - Analytical verification of the three planar LTI systems in Figure 1, joint non-vacuity on
     Figure 1(a) (`fig1MatrixA_joint_nonvacuity`), and compiling counterexamples for the compiled
     statement discrepancies documented in `## Formalization Notes`.

**Scope note on numerical plots**: The two figures in the source archive
(`ex-lti-code-rates-dx.png` and `emu-sys-gend-trajs.png`) display numerical trajectory/curve plots
for the benchmark systems in Section III and Section IV-B; all mathematical objects and claims
associated with those figures (the three planar matrices, Hurwitz/Lyapunov classifications,
equilibrium bit rate, 24-vector source family, and exact high-rate complexity bound) are proved
analytically, while numerical floating-point plotting and empirical Monte Carlo trajectories lie
outside the scope of the theorem statements.

## Module Map

| Source location (`rate-distortion-final.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II | `PaperLib/InformationTheory/RateDistortion/{Basic,CodingTheorem}.lean`, `Papers/arxiv_2306_02435/SystemComplexity.lean` | `BlockSourceCode.rateDistortion_le_rateNats`, `exists_blockSourceCode_rateNats_lt_and_isAdmissible`, `converse_source_coding_bits`, `direct_source_coding_bits` |
| Section II | `PaperLib/InformationTheory/RateDistortion/GaussianExt.lean`, `Papers/arxiv_2306_02435/SystemComplexity.lean` | `rateDistortion_multivariateGaussian`, `rateDistortion_multivariateGaussian_of_div_le_det`, `gaussian_source_rateDistortion_waterFill`, `gaussian_source_rateDistortion_small_distortion` |
| Section III (`\eqref{eqn:stoch-lin-sys}`–`\eqref{eqn:W-diff-eqn}`) | `Papers/arxiv_2306_02435/StochasticLinearSystem.lean` | `processNoiseGramian`, `ltiNoiseGramian`, `ltiInfiniteGramian`, `hasDerivAt_ltiNoiseGramian`, `hasDerivAt_half_log_det_ltiNoiseGramian`, `existsUnique_lyapunov_solution`, `hasLaw_stateIncrement` |
| Section III | `Papers/arxiv_2306_02435/SystemComplexity.lean` | `systemComplexityNats`, `systemComplexityBits`, `prop_increment_code_rate_small_distortion_bits`, `prop_increment_code_rate_waterFill_bits` |
| Section III | `Papers/arxiv_2306_02435/SystemComplexity.lean` | `ltiSystemComplexityBits_le_equilibrium`, `tendsto_ltiSystemComplexityBits_atTop`, `isHurwitzStable_iff_exists_posSemidef_lyapunov`, `cor_sampling_rate_capacity` |
| Section IV (`\label{defn:emu-sys}`, Subsection IV-A) | `Papers/arxiv_2306_02435/EmulatingSystems.lean` | `EmulatingSystem`, `endpointMap`, `EmulatingSystem.attainableIncrements`, `endpointMap_piecewiseOneHot_eq_composedAutonomousFlow`, `uniformSwitchingBlockCode`, `simplexDecompressor_dwellStdSimplex_eq`, `compositionBlockCode` |
| Section IV (Subsection IV-B) | `Papers/arxiv_2306_02435/EmulatingSystems.lean` | `lpCompressor`, `simplexDecompressor_lpCompressor`, `emulatedIncrementLaw`, `dataBasedEmulationLaw`, `integral_dataBasedEmulationLaw_of_const_scale`, `conicHullIncrements_sunGridSourceFamily` |
| Figure 1, Section IV-B, and Formalization notes | `Papers/arxiv_2306_02435/ExamplesAndErrata.lean` | `fig1MatrixA_joint_nonvacuity`, `heavyTailSmoothSource_counterexample`, `untransposed_gramian_counterexample`, `cor_sampling_rate_zero_distortion_counterexample`, `prop_max_code_rate_proof_max_formula_counterexample`, `sec4b_worked_rate_counterexample` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2306_02435'`
- `lake exe axioms --module 'Papers.arxiv_2306_02435'`
- See `## Formalization Notes` for compiled statement discrepancies and counterexamples.
