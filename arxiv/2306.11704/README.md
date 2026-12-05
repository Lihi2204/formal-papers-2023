# Causal Survival Embeddings: Non-Parametric Counterfactual Inference Under Censoring

Lean 4 formalization of the mathematical theory of `arXiv:2306.11704v1` under standard Lean axioms.

## Formalization Notes

This document records mathematical statement discrepancies encountered while formalizing the
compiled LaTeX source (`MasterThesisSfS.tex` → `Chapter1.tex`) of:

> Carlos García-Meixide and Marcos Matabuena, *"Causal survival embeddings: non-parametric
> counterfactual inference under censoring"*, `arXiv:2306.11704v1`
> (https://arxiv.org/abs/2306.11704; DOI: https://doi.org/10.1177/09622802241311455).

All discrepancies below are local hypothesis or algebraic adjustments (every main downstream claim
in Sections 3–5 — including the stochastic error rate (`Theorem 3`), consistency (`Corollary 1`),
and the final convergence rate (`Corollary 2`) — holds under standard Lean axioms once the natural
hypotheses used later in the paper are made explicit). Each item pairs a constructive
counterexample theorem in `namespace Papers.arxiv_2306_11704` against the literal wording with
the amended statement proved in the formalization.

---

### 1. Cross-Arm Counterfactual Identification Requires Absolute Continuity (Lemma 1, `Chapter1.tex:262`)

- **Compiled source (`Lemma 1`, `Chapter1.tex:261–263`, `arXiv:2306.11704v1`)**: The
  identification lemma in Section 3.1 states that under conditional exogeneity
  $\tilde{T}^0 \perp Z \mid X$ and equality of supports
  $\mathrm{support}(S_{X^1}) = \mathrm{support}(S_{X^0})$, one has
  $S_{T\langle 0 \mid 1\rangle} = S_{\tilde{T}^0 \mid Z = 1}$.
- **Observation**: Topological support equality (`Measure.support`) and open survival-support
  equality ($\{x : 0 < S(x) < 1\}$) allow $P_{X^1}$ to place positive atomic mass on a
  $P_{X^0}$-null point $x_0$. Because the conditional distribution $\kappa_0(\cdot \mid X = x)$ is
  only determined $P_{X^0}$-almost everywhere, altering $\tilde{T}^0$ on $\{Z = 1, X = x_0\}$
  preserves conditional exogeneity and support equality while changing $S_{\tilde{T}^0 \mid Z=1}$.
  Notice that Section 5.2 Assumption `iii.)` (`Chapter1.tex:537`) already assumes absolute
  continuity $F_{X^1} \ll F_{X^0}$.
- **Counterexample**: `Papers.arxiv_2306_11704.erratum1_support_eq_without_ac_counterexample`
  (`Papers/arxiv_2306_11704/Errata.lean`), witnessed with strictly positive potential survival times
  on $[0, 1]$.
- **Amended statements**: `Papers.arxiv_2306_11704.counterfactualMeasure_cross`
  (`Papers/arxiv_2306_11704/Setup.lean`) and
  `Papers.arxiv_2306_11704.counterfactualMeanEmbedding_cross`
  (`Papers/arxiv_2306_11704/Embeddings.lean`), formulated under
  `(armMeasure P Z c).map X ≪ (armMeasure P Z b).map X`.

---

### 2. Dimension and Right-Continuity Hypotheses in Schoenberg's Radial Kernel Theorem (Theorem 2, `Chapter1.tex:361–368`)

- **Compiled source (`Theorem 2`, `Chapter1.tex:361–368`, `arXiv:2306.11704v1`)**: Theorem 2 in
  Section 3.3.2 states on any separable Hilbert space $\mathcal{Y}$ and any
  $\kappa : [0, \infty) \to [0, \infty)$ the three-way equivalence between: (1) positive
  definiteness of $k(x, y) = \kappa(\|x - y\|)$, (2) Gaussian scale-mixture representation
  $\kappa(\|x - y\|) = \int_0^\infty e^{-t^2 \|x - y\|^2}\,d\mu(t)$, and (3) complete monotonicity
  of $u \mapsto \kappa(\sqrt{u})$ on $(0, \infty)$.
- **Observation**: Two classical Schoenberg hypotheses are needed:
  1. **Infinite-dimensionality (`¬ FiniteDimensional ℝ 𝒴`)**: On $\mathcal{Y} = \mathbb{R}$, the
     piecewise-linear tent profile $\kappa(r) = \max(1 - r, 0)$ defines a positive-semidefinite
     kernel, whereas $\kappa(\sqrt{u}) = 1 - \sqrt{u}$ on $(0, 1)$ fails complete monotonicity at
     second order ($\frac{d^2}{du^2}(1 - \sqrt{u}) = \frac{1}{4} u^{-3/2} > 0$).
  2. **Right-continuity at $0$ (`ContinuousWithinAt κ (Set.Ici 0) 0`)**: On $\ell^2(\mathbb{N})$,
     the Kronecker indicator $\kappa(0) = 1$, $\kappa(r) = 0$ ($r > 0$) satisfies (1) and (3), yet
     every finite nonnegative measure $\mu$ on $[0, \infty)$ has $r \mapsto \int e^{-t^2 r^2}\,d\mu$
     right-continuous at $0$, precluding (2).
- **Counterexamples**:
  - `Papers.arxiv_2306_11704.erratum2a_finite_dim_tent_counterexample` (`Errata.lean`)
  - `Papers.arxiv_2306_11704.erratum2b_discontinuous_kronecker_counterexample` (`Errata.lean`)
- **Amended statements**: `Papers.arxiv_2306_11704.radial_kernel_schoenberg_tfae` and
  `Papers.arxiv_2306_11704.radial_kernel_schoenberg_tfae_with_rightContinuity`
  (`Papers/arxiv_2306_11704/Embeddings.lean`).

---

### 3. Operator-Valued Kernel Positivity Condition (Definition 7, `Chapter1.tex:386–392`)

- **Compiled source (`Definition 7`, `Chapter1.tex:386–392`, `arXiv:2306.11704v1`)**: The
  definition of an $\mathcal{H}$-kernel of positive type writes the positivity condition with a
  single vector $h \in \mathcal{H}$ and scalar weights $c_1, \ldots, c_m \in \mathbb{R}$:
  $\sum_{i, j=1}^m c_i c_j \langle \Gamma(x_j, x_i) h, h \rangle_{\mathcal{H}} \ge 0$, followed by
  the existence of a unique $\mathcal{H}$-valued RKHS with reproducing kernel $\Gamma$.
- **Observation**: By Carmeli, De Vito, and Toigo (2006, Definition 1 and Proposition 1), an
  operator-valued reproducing kernel requires *joint* positivity across $h_1, \ldots, h_m \in \mathcal{H}$:
  $\sum_{i, j=1}^m \langle \Gamma(x_j, x_i) h_i, h_j \rangle_{\mathcal{H}} \ge 0$. On a
  two-point domain with $\mathcal{H} = \mathbb{R}^2$, the $2 \times 2$ Choi transpose block kernel
  satisfies the single-vector inequality for all $c \in \mathbb{R}^2$ and $h \in \mathbb{R}^2$ while
  failing joint operator positivity and admitting no $\mathcal{H}$-valued RKHS. Because Section 4
  immediately specializes to the scalar-identity kernel $\Gamma(x, z) = k(x, z) I_{\mathcal{H}}$
  (`Chapter1.tex:447`), full joint operator positivity holds throughout the paper's estimator.
- **Counterexample**: `Papers.arxiv_2306_11704.erratum3_choi_vectorwise_pos_not_posSemidef`
  (`Papers/arxiv_2306_11704/Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2306_11704.IsScalarIdRKHS`,
  `Papers.arxiv_2306_11704.isMinOn_empiricalWeightedRisk_weightedKRREstimator`, and
  `Papers.arxiv_2306_11704.existsUnique_isMinOn_empiricalWeightedRisk`
  (`Papers/arxiv_2306_11704/WeightedKRR.lean`).

---

### 4. Censoring Survival Propensity Continuity and Control-Arm Conditioning (`Chapter1.tex:148, 426, 542`)

- **Compiled source (`Chapter1.tex:148, 426, 542`, `arXiv:2306.11704v1`)**: With event indicator
  $\Delta = \mathbf{1}(T \le C)$ (`Chapter1.tex:148`), lines 426 and 542 identify
  $G_0(t, x) = P(\Delta = 1 \mid T = t, X = x, Z = 0)$ with the strict tail $P(C > t)$ (and write
  marginal $P(C > t)$ rather than control-arm $P(C > t \mid Z = 0)$).
- **Observation**: First, $\mathbf{1}(T \le C)$ at $T = t$ corresponds to the non-strict event
  $\{C \ge t\}$, which equals $G_0(t) = P(C > t \mid Z = 0)$ when the control-arm censoring law is
  atomless (`NullSingletonClass`, a standard assumption for reverse Kaplan–Meier asymptotics).
  Second, conditioning on $Z = 0$ yields the control-arm survival function
  $G_0(t) = P(C > t \mid Z = 0)$ rather than the pooled marginal $P(C > t)$ whenever censoring
  differs across treatment arms.
- **Counterexample**:
  `Papers.arxiv_2306_11704.erratum4_censoring_strict_tail_and_marginal_counterexamples`
  (`Papers/arxiv_2306_11704/Errata.lean`), witnessed with strictly positive survival and censoring
  times.
- **Amended statements**: `Papers.arxiv_2306_11704.censoringPropensity_ae_eq_survivalFun` and
  `Papers.arxiv_2306_11704.ipcw_integral_eq` (`WeightedKRR.lean`), and
  `Papers.arxiv_2306_11704.ControlArmIPCWSetup` (`CovarianceAsymptotics.lean`).

---

### 5. Missing Square Root in the RKHS Uniform Norm Bound (`Chapter1.tex:523`)

- **Compiled source (`Chapter1.tex:519–523`, `arXiv:2306.11704v1`)**: Line 519 derives
  $f(x) \le \sqrt{k(x, x)}\,\|f\|_{\mathcal{H}}$, and line 523 writes
  $\|f\|_\infty \le \sup_{x \in \mathcal{X}} |k(x, x)|\,\|f\|_{\mathcal{H}}$.
- **Observation**: When $\sup_x k(x, x) \in (0, 1)$ (for example $k(x, y) = 1/4$ on $\mathbb{R}$,
  where $\|f\| = 1$ gives $|f(0)| = 1/2 > 1/4$), omitting the square root reverses the inequality;
  the sharp bound is $\|f\|_\infty \le \sqrt{\sup_x k(x, x)}\,\|f\|_{\mathcal{H}}$.
- **Counterexample**: `Papers.arxiv_2306_11704.erratum5_rkhs_sup_norm_missing_sqrt`
  (`Papers/arxiv_2306_11704/Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2306_11704.rkhs_abs_apply_le_of_diag_le`
  (`Papers/arxiv_2306_11704/ApproximationError.lean`).

---

### 6. Uncentered vs. Centered Covariance Expansion and IPCW Weight Limit (Lemmas 4–5, `Chapter1.tex:604, 619, 705`)

- **Compiled source (`Lemmas 4–5`, `Chapter1.tex:486, 492, 604, 619, 705`, `arXiv:2306.11704v1`)**:
  1. Lines 486 and 492 define the uncentered second-moment operators
     $\mathcal{C}_{TX} f = \mathbb{E}[l(\cdot, T^0) f(X^0)]$ and
     $\widehat{\mathcal{C}}^*_{TX} f = \frac{1}{n}\sum_{i=1}^n W_i l(\cdot, T^*_i) f(X_i)$, whereas
     lines 604 (`Lemma 4`) and 619 (`Lemma 5`) equate and bound
     $\|\widehat{\mathcal{C}}^*_{TX} - \mathcal{C}_{TX}\|_{HS}$ by centered expressions adapted from
     Fukumizu et al. (2007) with unit-sum weights.
  2. Line 705 writes $\frac{1}{n}\sum_{i=1}^n W_i = o_p(1)$.
- **Observation**:
  1. When $\mu_{X^0} \ne 0$ and $\mu_{T^0} \ne 0$, the uncentered difference
     $\widehat{\mathcal{C}}^*_{TX} - \mathcal{C}_{TX}$ differs from the centered covariance
     difference by rank-one mean terms involving
     $\frac{1}{n}\sum W_i K_i$, $\frac{1}{n}\sum W_i L_i$, and $(\frac{1}{n}\sum W_i - 1) \mu_{X^0} \otimes \mu_{T^0}$.
  2. Because $\mathbb{E}[\Delta_i / G_0(T^*_i) \mid Z = 0] = 1$, the IPCW weight average converges
     in probability to $1$ ($\frac{1}{n}\sum_{i=1}^n W_i - 1 = O_p(n^{-1/2}) = o_p(1)$), rather than
     $0$. Combining the exact uncentered decomposition with
     $|\frac{1}{n}\sum_{i=1}^n W_i - 1| = O_p(n^{-1/2})$ establishes both target rates
     $\|\widehat{\mathcal{C}}^*_{XX} - \mathcal{C}_{XX}\| = O_p(n^{-1/2})$ (equation `(t1)`) and
     $\|\widehat{\mathcal{C}}^*_{TX} - \mathcal{C}_{TX}\| = O_p(n^{-1/2})$ (equation `(t2)`).
- **Counterexamples**:
  - `Papers.arxiv_2306_11704.erratum6a_uncentered_hs_norm_counterexample`
    (`Papers/arxiv_2306_11704/AsymptoticsErrata.lean`)
  - `Papers.arxiv_2306_11704.erratum6b_uncensored_weights_not_little_o_p_one`
    (`Papers/arxiv_2306_11704/AsymptoticsErrata.lean`)
- **Amended statements**:
  - `Papers.arxiv_2306_11704.empCenteredCovOpTX_eq`,
    `Papers.arxiv_2306_11704.hilbertSchmidtNorm_empCenteredCovOpTX_sub_centeredCovOp_le`, and
    `Papers.arxiv_2306_11704.hilbertSchmidtNorm_empCovOpTX_sub_covOp_le`
    (`Papers/arxiv_2306_11704/CovarianceHS.lean`)
  - `Papers.arxiv_2306_11704.isBigOInProbability_ipcwWeightMean_sub_one`,
    `Papers.arxiv_2306_11704.isBigOInProbability_empCovOpTX_sub_covOp`, and
    `Papers.arxiv_2306_11704.isBigOInProbability_empCovOpXX_sub_covOpSelf`
    (`Papers/arxiv_2306_11704/CovarianceAsymptotics.lean`)

---

### 7. Kernel Feature Bounded Variation in Stieltjes Hadamard Differentiability (Lemma 6, `Chapter1.tex:667–669`)

- **Compiled source (`Lemma 6`, `Chapter1.tex:667–698`, `arXiv:2306.11704v1`)**: The Stieltjes
  lemma in Section 5.3 claims that for any RKHS $\mathcal{H}$ on $\mathbb{R}$ with bounded
  reproducing kernel $k$, the operator $(A, B) \mapsto \int k(\cdot, x) A(x)\,dB(x) \in \mathcal{H}$
  is Hadamard differentiable on $D_M = D^2[-\infty, \infty] \times BV^1_M[-\infty, \infty]$
  (equipped with the uniform norm inherited from $D[-\infty, \infty]$) at every bounded-variation
  pair $(A, B)$, invoking Lemma 20.10 of van der Vaart (1998) at line 694 for the term
  $\int k(\cdot, x) \alpha(x)\,d(B_n - B)(x)$.
- **Observation**: In van der Vaart's Lemma 20.10, integration by parts bounds
  $\int f\,d(B_n - B)$ via $\|B_n - B\|_\infty$ times the total variation of $f$. Here the
  $\mathcal{H}$-valued integrand is $x \mapsto k(\cdot, x) \alpha(x)$. Even when $\alpha \equiv 1$
  and $k(x, y) = \varphi(x)\varphi(y)$ is continuous and bounded on $[0, 1]^2$, if $\varphi$ has
  unbounded variation on $[0, 1]$ (e.g., $\varphi(x) = x \sin(\pi / (2x))$ for $x > 0$,
  $\varphi(0) = 0$), unit-variation perturbations $B_n = t_n \beta_n$ with $\|\beta_n\|_\infty \to 0$
  and $\mathrm{TV}(B_n) \le 1$ keep $\int_{[0, 1]} k(\cdot, x)\,d\beta_n(x)$ bounded away from $0$,
  breaking Hadamard differentiability at $(A, B) = (1, 0)$. When $x \mapsto k(\cdot, x)$ is
  continuous and of bounded variation on $[a, b]$, Hadamard differentiability holds both in the
  product Banach norm $C[a, b] \times BV[a, b]$ and tangentially along uniform-norm convergent pairs
  $(\alpha_n, \beta_n)$ satisfying $\mathrm{TV}(B + t_n \beta_n) \le M$ when $\alpha$ is continuous
  of bounded variation. Note also that `CovarianceAsymptotics.lean` establishes equations `(t1)` and
  `(t2)` for general measurable covariate spaces $\mathcal{X}$ directly via the uniform
  reciprocal Kaplan–Meier rate on $(-\infty, \tau]$, without requiring $\mathcal{X} = \mathbb{R}$ or
  kernel bounded variation.
- **Counterexample**: `Papers.arxiv_2306_11704.erratum7_unbounded_variation_kernel_not_hadamard_diff`
  (`Papers/arxiv_2306_11704/AsymptoticsErrata.lean`).
- **Amended statements**: `Papers.arxiv_2306_11704.hasHadamardDerivAt_rkhsStieltjesOp` and
  `Papers.arxiv_2306_11704.hadamard_tangential_rkhsStieltjesInt`
  (`Papers/arxiv_2306_11704/HadamardDiff.lean`), together with
  `Papers.arxiv_2306_11704.hasHadamardDerivAt_nuStieltjesOp` and
  `Papers.arxiv_2306_11704.repairedLemma6_witness`
  (`Papers/arxiv_2306_11704/FunctionalDelta.lean`).

---

### Minor Scaling and Notation Remarks (Sections 4–5, `Chapter1.tex:450–451, 553, 568, 710, 723`)

- **Bounded regularization regime in `Theorem 3` (`Chapter1.tex:553`)**: In the three-term
  decomposition `(A) + (B) + (C)` (`Chapter1.tex:558–586`), terms `(A)` and `(B)` scale as
  $O_p(n^{-1/2} \varepsilon_n^{-1/2})$ while `(C)` scales as $O_p(n^{-1/2} \varepsilon_n^{-1})$, so
  `(C)` dominates whenever $\varepsilon_n$ is bounded above (in particular for every vanishing
  regularization schedule $\varepsilon_n \to 0$). Both the unrestricted rate
  $O_p(n_k^{-1/2} \max(\varepsilon_k^{-1/2}, \varepsilon_k^{-1}))$ for all $\varepsilon_k > 0$
  (`theorem3_stochastic_error_rate_general`) and the bounded-schedule rate
  $O_p(n_k^{-1/2} \varepsilon_k^{-1})$ (`theorem3_stochastic_error_rate`) are formalized in
  `Papers/arxiv_2306_11704/StochasticError.lean`.
- **Two-sample proportionality (`Chapter1.tex:539, 568`)**: Assumption `iv.)` introduces control
  sample size $n$ and treated sample size $m$, while line 568 writes
  `(A) = O_p(\varepsilon_n^{-1/2} n^{-1/2})`. `StochasticError.lean` proves both the exact
  treated-sample rate $O_p(m_k^{-1/2})$ (`isBigOInProbability_empMeanEmbedding_sub`) and the
  $O_p(n_k^{-1/2})$ rate under $m_k \ge c_m n_k$ ($c_m > 0$, `CausalSurvivalSampleSetup.hm_ge`).
- **Index and outcome-symbol typos (`Chapter1.tex:450–451, 710, 723`)**: In `Lemma 2`
  (`Chapter1.tex:450–451`), the displayed representer equations use summation index $j$ with summand
  indices $x_i, c_i$ and write $z_i, z_j$ in place of $x_i, x_j$; in `Corollary 1`
  (`Chapter1.tex:710`) and `Corollary 2` (`Chapter1.tex:723`), the target outcome is written
  $Y\langle 0 \mid 1\rangle$ instead of $T\langle 0 \mid 1\rangle$. The formalization uses
  consistent $i, j$ / $x_i, x_j$ indices and $T\langle 0 \mid 1\rangle$ throughout.

## Source & Attribution

- **Title**: *Causal survival embeddings: non-parametric counterfactual inference under censoring*
- **Author(s)**: Carlos García-Meixide, Marcos Matabuena
- **Copyright**: Copyright © 2023 Carlos García-Meixide, Marcos Matabuena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.11704 (`arXiv:2306.11704`); DOI: https://doi.org/10.1177/09622802241311455; Statistical Methods in Medical Research. 2025;0(0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory formalizes the compiled mathematical content of `arXiv:2306.11704v1`
(`MasterThesisSfS.tex` → `Chapter1.tex`, Sections 2–5 and Appendix 1) in `namespace Papers.arxiv_2306_11704`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sections 2 & 3 (`Setup.lean`, `Embeddings.lean`)**: potential outcomes under right-censoring,
  commutativity of censoring and treatment realization, the undirected Markov graph for conditional
  exogeneity (`Chapter1.tex:210–239`), the Oaxaca–Blinder counterfactual survival decomposition
  (`Chapter1.tex:243`), cross-arm counterfactual distribution identification (`Lemma 1`), Bochner RKHS mean,
  conditional mean, and counterfactual mean embeddings (`Definition 4`), statistical depth
  axioms, $h$-integrated depth bands (`Definition 5`), the $h$-depth / kernel mean embedding
  identity (`Theorem 1`), and Schoenberg's radial kernel characterization (`Theorem 2`).
- **Section 4 & Appendix 1 (`WeightedKRR.lean`)**: operator-valued RKHS regression risks, exact
  bias–variance risk decomposition, censoring propensity and inverse probability of censoring
  weighting (IPCW) measure identities, unique closed-form minimizer of the weighted empirical KRR
  objective (`Lemma 2`), and equivalence with the empirical covariance-operator resolvent
  representation (`Lemma 3`).
- **Section 5 & Appendix 1 (`CovarianceHS.lean`, `ApproximationError.lean`, `HadamardDiff.lean`,
  `FunctionalDelta.lean`, `CovarianceAsymptotics.lean`, `StochasticError.lean`,
  `MainTheorems.lean`)**: RKHS evaluation bounds, $L^2(F_{X_0})$ operator factorizations
  ($S^* S = \mathcal{C}_{XX}$, $R^* S = \mathcal{C}_{TX}$), empirical Baker bound, Hilbert–Schmidt
  norm decompositions (`Lemma 4` / `Lemma 5`), Skorohod $D[a, b]$ and bounded-variation Stieltjes
  Hadamard differentiability (`Lemma 6`), the Hadamard chain rule and reciprocal map $B \mapsto 1/B$ for
  $\nu(A, B)$, reverse Kaplan–Meier IPCW sample weights, uniform $O_p(n^{-1/2})$ IPCW covariance
  rates (`(t1)` and `(t2)`), convergence rate of the stochastic error
  (`Theorem 3`), RKHS consistency (`Corollary 1`), final convergence rate under
  covariate-shift and smoothness source conditions (`Corollary 2`), and a joint
  intended-domain non-vacuity witness (`causal_survival_embeddings_joint_witness`).
- **Empirical and prose sections**: Section 6 (*Numerical experiments*, `Chapter1.tex:734–796`),
  Section 7 (*Application to SPRINT*, `Chapter1.tex:797–892`, apart from the population RKHS
  Oaxaca–Blinder decomposition at line 887 formalized in `Embeddings.lean`), Section 8
  (*Discussion*, `Chapter1.tex:893–914`), and Appendix 2 (*Empirical check of $\sqrt{n}$ rate under
  linear truth*, `Chapter1.tex:983–1021`) consist of Monte Carlo simulations, clinical-trial data
  analysis, prose commentary, and R linear-regression console output rather than mathematical
  theorems.
- **Statement discrepancies (`Errata.lean`, `AsymptoticsErrata.lean`, and [Formalization Notes](#formalization-notes))**: Seven local
  hypothesis or algebraic discrepancies in `Chapter1.tex` (`arXiv:2306.11704v1`) are documented in
  [Formalization Notes](#formalization-notes), each paired with a constructive counterexample theorem on canonical
  carriers and a sharp amended theorem used in the downstream proofs.

---

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2306_11704.lean` | Umbrella module re-exporting all twelve paper modules. |
| `Papers/arxiv_2306_11704/Setup.lean` | Potential outcomes, censoring realization, Markov exogeneity graph, Oaxaca–Blinder survival decomposition, counterfactual survival laws. |
| `Papers/arxiv_2306_11704/Embeddings.lean` | RKHS mean, conditional mean, and counterfactual mean embeddings, statistical depth, $h$-integrated depth bands, Schoenberg radial kernel theorem. |
| `Papers/arxiv_2306_11704/WeightedKRR.lean` | Vector-valued RKHS risks, IPCW propensity and integral identities, unique weighted KRR minimizer (`Lemma 2`), resolvent representation (`Lemma 3`). |
| `Papers/arxiv_2306_11704/Errata.lean` | Constructive counterexamples for statement discrepancies 1–5 (`Chapter1.tex:262, 361–368, 386–392, 426/542, 523`). |
| `Papers/arxiv_2306_11704/CovarianceHS.lean` | Centered and uncentered Hilbert–Schmidt covariance operator identities and inequalities (`Lemma 4` / `Lemma 5`). |
| `Papers/arxiv_2306_11704/AsymptoticsErrata.lean` | Constructive counterexamples for statement discrepancies 6–7 (`Chapter1.tex:604, 619, 667–669, 705`). |
| `Papers/arxiv_2306_11704/ApproximationError.lean` | RKHS sup-norm bounds, $L^2$ operator factorizations, empirical Baker bound, dense-RKHS approximation limit, CFC source-condition bounds. |
| `Papers/arxiv_2306_11704/HadamardDiff.lean` | Skorohod $D[a, b]$, $BV_M[a, b]$, vector-valued Riemann–Stieltjes integrals, Hadamard differentiability of $(A, B) \mapsto \int_{[a, b]} k(\cdot, x) A(x)\,dB(x)$. |
| `Papers/arxiv_2306_11704/FunctionalDelta.lean` | Hadamard chain rule, reciprocal $B \mapsto 1/B$ on $\ell^\infty(\mathcal{X})$ and $BV(\mathbb{R})$, composite Hadamard differentiability of $\nu(A, B)$, `BVFeatRKHS` witness. |
| `Papers/arxiv_2306_11704/CovarianceAsymptotics.lean` | Reverse Kaplan–Meier IPCW weights, master $O_p(n^{-1/2})$ IPCW Hilbert empirical mean rate, weight-average limit, covariance rates `(t1)` and `(t2)`. |
| `Papers/arxiv_2306_11704/StochasticError.lean` | Two-sample causal survival setup, conditional-mean disintegration, treated mean-embedding rate, stochastic error rate (`Theorem 3`), RKHS consistency (`Corollary 1`). |
| `Papers/arxiv_2306_11704/MainTheorems.lean` | Source-condition stochastic error rate, final convergence rate (`Corollary 2`), and joint non-vacuity witness (`causal_survival_embeddings_joint_witness`). |

---

## Source-to-Lean Correspondence (`Chapter1.tex`, `arXiv:2306.11704v1`)

| Source Location | Mathematical Content | Lean Declarations (`Papers.arxiv_2306_11704`) |
|:--- |:--- |:--- |
| `Chapter1.tex:125–135` | Potential/realized survival & censoring, commutativity | `realizedTime`, `realizedCensoring`, `observedTime`, `observedEvent`, `realizedOutcome_censoredTime_eq` |
| `Chapter1.tex:210–239` | Undirected exogeneity graph & Global Markov property | `exogeneityGraph`, `globalMarkov_implies_conditionalExogeneity` |
| `Chapter1.tex:243` | Oaxaca–Blinder survival decomposition | `oaxacaBlinder_decomposition` |
| `Chapter1.tex:256–267` (`Lemma 1`) | Counterfactual distribution & cross-arm identification | `counterfactualMeasure`, `cdf_counterfactualMeasure`, `counterfactualMeasure_self`, `counterfactualMeasure_cross` |
| `Chapter1.tex:284–298` (`Definition 4`) | Conditional & counterfactual mean embeddings | `rkhsMeanEmbedding`, `condMeanEmbedding`, `counterfactualMeanEmbedding`, `counterfactualMeanEmbedding_cross` |
| `Chapter1.tex:305–348` (`Definition 5`) | Statistical depth & $h$-integrated depth bands | `IsStatisticalDepth`, `smoothedSpatialDepth`, `IsHBandProfile`, `hDepth`, `hIntegratedDepthBand`, `hIntegratedDepthBand_affine_map` |
| `Chapter1.tex:355–357` (`Theorem 1`) | $h$-depth equals radial RKHS mean embedding | `hDepth_eq_rkhsMeanEmbedding_apply`, `hDepth_eq_inner_kernelMeanEmbedding` |
| `Chapter1.tex:361–368` (`Theorem 2`) | Schoenberg radial kernel equivalence | `radial_kernel_schoenberg_tfae`, `radial_kernel_schoenberg_tfae_with_rightContinuity` |
| `Chapter1.tex:380–447` | Vector-valued RKHS risks & IPCW identity | `theoreticalRisk`, `surrogateRisk`, `surrogateRisk_sub_theoreticalRisk`, `censoringPropensity_ae_eq_survivalFun`, `ipcw_integral_eq` |
| `Chapter1.tex:449–466` (`Lemma 2`) | Unique weighted KRR minimizer & counterfactual weights | `weightedKRREstimator`, `isMinOn_empiricalWeightedRisk_weightedKRREstimator`, `existsUnique_isMinOn_empiricalWeightedRisk`, `counterfactualWeights` |
| `Chapter1.tex:484–502` (`Lemma 3`) | Population/empirical covariance operators & resolvent identity | `covOp`, `covOpSelf`, `empCovOpXX`, `empCovOpTX`, `counterfactualEstimator_eq_empCovOpTX_resolvent`, `empiricalCausalSurvivalEmbedding_eq_weightedKRR` |
| `Chapter1.tex:512–529` | RKHS evaluation & integrability bounds | `rkhs_norm_apply_le_sqrt_kernel`, `rkhs_abs_apply_le_of_diag_le`, `integrable_kerFun_of_diag_le` |
| `Chapter1.tex:551–587` (`Theorem 3`) | Stochastic error decomposition & $O_p(n^{-1/2}\varepsilon_n^{-1})$ rate | `stochasticError_decomposition_le`, `norm_empCovOpTX_comp_resolvent_le`, `theorem3_stochastic_error_rate_general`, `theorem3_stochastic_error_rate` |
| `Chapter1.tex:589–595` (`(t1)`, `(t2)`) | $O_p(n^{-1/2})$ IPCW covariance operator rates | `isBigOInProbability_empCovOpXX_sub_covOpSelf`, `isBigOInProbability_empCovOpTX_sub_covOp` |
| `Chapter1.tex:600–624` (`Lemmas 4–5`) | Hilbert–Schmidt centering & uncentered bounds | `empCenteredCovOpTX_eq`, `hilbertSchmidtNorm_empCenteredCovOpTX_sub_centeredCovOp_le`, `hilbertSchmidtNorm_empCovOpTX_sub_covOp_le` |
| `Chapter1.tex:651–698` (`Lemma 6`) | Skorohod $D[a, b]$, $BV_M[a, b]$, Stieltjes Hadamard derivative | `SkorohodD`, `bvMSet`, `rkhsStieltjesOp`, `hasHadamardDerivAt_rkhsStieltjesOp`, `hadamard_tangential_rkhsStieltjesInt` |
| `Chapter1.tex:699–706` | Hadamard chain rule, $B \mapsto 1/B$, $\nu(A, B)$, IPCW weight limit | `hasHadamardDerivAt_comp`, `hasHadamardDerivAt_ellInftyRecip`, `hasHadamardDerivAt_nuStieltjesOp`, `isBigOInProbability_ipcwWeightMean_sub_one` |
| `Chapter1.tex:708–717` (`Corollary 1`) | Consistency in RKHS norm | `tendsto_covOp_resolvent_approxError_zero`, `corollary1_consistency`, `corollary1_consistency_potentialOutcome` |
| `Chapter1.tex:721–730` (`Corollary 2`) | Final convergence rate under source conditions | `stochastic_error_rate_source_condition`, `corollary2_convergence_rate`, `corollary2_convergence_rate_potentialOutcome`, `causal_survival_embeddings_joint_witness` |
| `Chapter1.tex:887` | RKHS Oaxaca–Blinder decomposition & universal-kernel injectivity | `rkhs_oaxacaBlinder_decomposition`, `counterfactualMeanEmbedding_sub_eq_zero_iff_eq` |

---

## Supporting Reusable Infrastructure (`PaperLib/`)

Four general-purpose probability and survival-analysis modules developed alongside this
formalization reside in `PaperLib/`:

- `PaperLib/Probability/Concentration/StochasticLittleO.lean`: sequential `o_P(r)` calculus
  (`ProbabilityTheory.IsLittleOInProbability`) and separable Hilbert-space empirical mean rates.
- `PaperLib/Probability/Concentration/KolmogorovSmirnovRate.lean`: distribution-free
  Kolmogorov–Smirnov $O_P(n^{-1/2})$ rate and uniform sharpness lower bound on $\mathbb{R}$.
- `PaperLib/Statistics/Survival/KaplanMeier/NelsonAalenRate.lean`: counting/at-risk empirical
  processes and uniform $O_P(n^{-1/2})$ convergence of the discrete Nelson–Aalen hazard estimator.
- `PaperLib/Statistics/Survival/KaplanMeier/UniformRate.lean`: uniform $O_P(n^{-1/2})$
  Gill–Breslow–Crowley convergence rates for the Kaplan–Meier estimator and its reciprocal on
  $(-\infty, \tau]$ under independent right-censoring.
