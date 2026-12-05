# MAC, a Novel Stochastic Optimization Method (`arXiv:2304.12248v1`)

Lean 4 formalization of the mathematical definitions, iterative algorithm, convergence theory,
benchmark hyperparameter recurrences, non-vacuity witnesses, and statement/proof discrepancy
analysis of `arXiv:2304.12248v1`.

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified while formalizing
Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, and János Tóth, *"MAC, a novel stochastic
optimization method"*, `arXiv:2304.12248v1` (`_main.tex`), together
with the corresponding machine-checked counterexamples and amended statements in
`namespace Papers.arxiv_2304_12248` under standard Lean axioms.

### 1. Unit Covariance vs. Small-Ball Support (`_main.tex:110–115` and `_main.tex:175–179`)

- **Compiled claim**: Section 2.1 (`_main.tex:113–115`) requires an ambient probability
  distribution $\nu$ on $\mathbb{R}^d$ ($d \in \mathbb{Z}^+$) to have expectation $\mathbf{0}$ and
  identity covariance matrix $\mathrm{Cov}(\nu) = \mathbf{I}$ (citing the uniform distribution on
  $\{\mathbf{x} : \lVert \mathbf{x} \rVert_2 \le 1\}$ as an example), while Theorem 1
  (`\label{thm:convbounded}`, Eq. `\ref{eq:finsupprt}`, `_main.tex:176–179`) assumes
  $\nu(\mathcal{S}) = 1$ for $\mathcal{S} = \{\mathbf{x} : \lVert \mathbf{x} \rVert_2^2 \le T\}$
  with $0 < T < 1/4$.
- **Note**: For every centered probability measure $\nu$ on $\mathbb{R}^d$ supported on
  $\{\mathbf{x} : \lVert \mathbf{x} \rVert_2^2 \le T\}$,
  $\mathrm{Tr}(\mathrm{Cov}(\nu)) = \mathbb{E}[\lVert X \rVert_2^2] \le T$. When $d \ge 1$ and
  $T < 1/4 < 1 \le d = \mathrm{Tr}(\mathbf{I})$, no such probability measure can satisfy
  $\mathrm{Cov}(\nu) = \mathbf{I}$; likewise, the uniform distribution on the unit Euclidean ball
  has covariance $\frac{1}{d+2}\mathbf{I} \ne \mathbf{I}$.
- **Counterexamples**: `covMatrix_ne_one_of_measure_macBall`,
  `not_exists_unitCov_ambient_of_lt_one`, and `covMatrix_uniformOnBallMeasure_one_ne_one` in
  `Papers/arxiv_2304_12248/ErrataSetup.lean`.
- **Resolution**: `IsMACAmbientMeasure` (`Papers/arxiv_2304_12248/Defs.lean`) relaxes unit
  covariance to positive isotropic covariance $\mathrm{Cov}(\nu) = \sigma^2 \mathbf{I}$
  ($\sigma > 0$), inhabited for every $d \ge 1$ and $r > 0$ by `uniformOnBallMeasure d r` with
  $T = r^2$ (`isMACAmbientMeasure_uniformOnBallMeasure`).

### 2. Upper Bound on the Exponential Penalty Function (`_main.tex:105–108`)

- **Compiled claim**: Following Eq. `\ref{eq:massfunc}` (`_main.tex:106`,
  $g(\rho, \mathbf{x}) = \exp(-\rho Q(\mathbf{x}))$), `_main.tex:108` states that
  $0 < g(\rho, \mathbf{x}) \le 1$ holds for every $\rho \ge 0$ and $\mathbf{x} \in \mathcal{D}$
  (where $Q : \mathcal{D} \to \mathbb{R}$ is an arbitrary continuous real-valued objective).
- **Note**: Whenever $\rho > 0$ and $Q(\mathbf{x}) < 0$ (as occurs for several benchmark
  functions in Table 2 of `_main.tex`), $-\rho Q(\mathbf{x}) > 0$ and therefore
  $g(\rho, \mathbf{x}) > 1$. Note that softmax weights normalize $g(\rho, \mathbf{p}_i)$ by their
  sum and remain invariant under constant shifts of $Q$.
- **Counterexample**: `exists_macPenalty_gt_one` in `Papers/arxiv_2304_12248/ErrataSetup.lean`.
- **Resolution**: `macPenalty_pos` proves $0 < g(\rho, \mathbf{x})$ unconditionally, and
  `macPenalty_le_one_iff` (`Papers/arxiv_2304_12248/Defs.lean`) records the exact characterization
  $g(\rho, \mathbf{x}) \le 1 \iff 0 \le \rho Q(\mathbf{x})$.

### 3. Domain Invariance of Mean Iterates (`_main.tex:163`)

- **Compiled claim**: The Remark in Section 2.1 (`_main.tex:163`) states that
  $\mathbf{u}_n \in \mathcal{D}$ holds for all $n \in \mathbb{Z}^+$ due to convexity of
  $\mathcal{D}$.
- **Note**: Because candidate points $\mathbf{p}_i = \mathbf{u}_{n-1} + \mathbf{U}_{n-1}\xi_i$
  are generated without projection onto $\mathcal{D}$, even when $\mathbf{u}_0 \in \mathcal{D}$,
  `U₀` is positive definite, and $\xi_i \sim \nu$ ($0 < T < 1/4$), the sample points $\mathbf{p}_i$
  and their weighted convex combination $\mathbf{u}_1$ exit $\mathcal{D}$ with strictly positive
  probability when $\mathbf{u}_0 + \mathbf{U}_0 \mathcal{S} \not\subseteq \mathcal{D}$.
- **Counterexample**: `exists_macMean_not_mem_domain` in
  `Papers/arxiv_2304_12248/ErrataSetup.lean`.
- **Resolution**: `macMean_mem_convex_of_samplePoints` (`Papers/arxiv_2304_12248/Defs.lean`) proves
  $\mathbf{u}_{n+1} \in \mathcal{D}$ whenever the active sample points lie in convex $\mathcal{D}$,
  `bounded_macMeanFresh_of_ball` (`Papers/arxiv_2304_12248/FreshBatch.lean`) proves boundedness of
  the fresh-batch iterates on $\mathcal{S}$, and `ae_tendsto_mac_cumulative`
  (`Papers/arxiv_2304_12248/MainTheorem.lean`) proves eventual uniform-in-step containment in
  $\mathcal{D}$ under $\mathbf{u}_0 + \mathbf{U}_0 \mathcal{S} \subseteq \mathcal{D}$ and
  $\mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}} \in \mathrm{int}(\mathcal{D})$.

### 4. Restricted vs. Global Minimizers and Unconstrained Sampling (`_main.tex:180–184`)

- **Compiled claim**: Theorem 1 (`\label{thm:convbounded}`, `_main.tex:180–184`) defines
  $\mathcal{A} := \{\mathbf{x} \in \mathcal{S} : \mathbf{u}_0 + \mathbf{U}_0 \mathbf{x} \in \mathcal{D}\}$,
  assumes $\arg\min_{\mathbf{x} \in \mathcal{A}} Q(\mathbf{u}_0 + \mathbf{U}_0 \mathbf{x}) = \{\bar{\mathbf{x}}\}$,
  states `"In other words, \mathcal{G} = \{\mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}\}"`, and
  concludes $\mathbf{u}_n \to \mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}$ almost surely.
- **Note**: First, uniqueness of the minimizer over the local slice
  $\mathbf{u}_0 + \mathbf{U}_0 \mathcal{A}$ does not imply that
  $\mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}$ minimizes $Q$ over all of $\mathcal{D}$ when
  $\mathcal{D} \not\subseteq \mathbf{u}_0 + \mathbf{U}_0 \mathcal{S}$. Second, even if both
  $\arg\min_{\mathbf{x} \in \mathcal{A}} Q(\mathbf{u}_0 + \mathbf{U}_0 \mathbf{x}) = \{\bar{\mathbf{x}}\}$
  and $\mathcal{G} = \{\mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}\}$ hold, when
  $\mathbf{u}_0 + \mathbf{U}_0 \mathcal{S} \not\subseteq \mathcal{D}$ unconstrained samples outside
  $\mathcal{D}$ can attain strictly smaller values of $Q$ and drive both cumulative and fresh-batch
  mean iterates away from $\mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}$ almost surely along
  `macConstrainedFilter`.
- **Counterexamples**: `exists_unique_argmin_restricted_ne_globalMins` and
  `exists_macMean_not_tendsto_globalMin_when_ball_not_subset` in
  `Papers/arxiv_2304_12248/ErrataSetup.lean`.
- **Resolution**: `macGlobalMins_restricted_eq_singleton_of_globalMins`
  (`Papers/arxiv_2304_12248/MainTheorem.lean`) proves the valid implication from global uniqueness
  $\mathcal{G} = \{\mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}\}$ ($\bar{\mathbf{x}} \in \mathcal{S}$,
  $\mathbf{U}_0 \succ 0$) to restricted uniqueness on $\mathcal{A}$, and the convergence theorems
  include the affine containment hypothesis
  $\mathbf{u}_0 + \mathbf{U}_0 \mathcal{S} \subseteq \mathcal{D}$.

### 5. Ambient Support Membership and Positive Step-1 Inverse Temperature (`_main.tex:117–122`, `_main.tex:178–191`)

- **Compiled claim**: Theorem 1 (`_main.tex:178–191`) assumes $\nu(\mathcal{S}) = 1$ and
  $\gamma_n = \gamma \cdot \tilde{\gamma}_n$ where $\tilde{\gamma} : \mathbb{Z}_0^+ \times \mathbb{Z}_0^+ \to \mathbb{Z}_0^+$
  is non-decreasing and unbounded in each argument and $\beta : \mathbb{Z}_0^+ \to \mathbb{Z}_0^+$
  is non-decreasing with $\beta(0) = 0$.
- **Note**: First, $\nu(\mathcal{S}) = 1$ allows $\mathrm{supp}(\nu)$ to be a proper convex
  compact subset of $\mathcal{S}$; if $\bar{\mathbf{x}} \in \mathcal{S} \setminus \mathrm{supp}(\nu)$,
  both cumulative and fresh-batch mean iterates can remain uniformly bounded away from
  $\mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}$ almost surely along `macConstrainedFilter`. Second,
  because $\tilde{\gamma}$ takes values in $\mathbb{Z}_0^+$ (including $0$) and $\beta(1) = 0$ is
  permitted, $\tilde{\gamma}_1 = \tilde{\gamma}(1, \beta(1)) = 0$ can occur even for valid unbounded
  schedules (with $\tilde{\alpha}_1 \ge 1$), forcing $\gamma_1 = \gamma \cdot 0 = 0$ for all
  $\gamma > 0$, uniform step-1 weights, $\mathbf{u}_1 \to \mathbf{u}_0 \ne \mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}$
  almost surely along `macParamFilter`, and non-convergence of fresh-batch iterates to
  $\mathbf{u}_0 + \mathbf{U}_0 \bar{\mathbf{x}}$ along `macConstrainedFilter`.
- **Counterexamples**: `exists_not_tendsto_of_notMem_support` and
  `exists_not_tendsto_stepOne_of_gamma_stepOne_zero` in `Papers/arxiv_2304_12248/ErrataSetup.lean`.
- **Resolution**: The main convergence theorems include the explicit hypotheses
  `xBar ∈ ν.support` and `0 < γ 1 (β 1)`.

### 6. Cumulative vs. Fresh-Batch Recurrences in the Proof of Theorem 1 (`_main.tex:198–266`)

- **Compiled claim**: In the proof of Theorem 1 (`_main.tex:198–248`), the authors write
  $\mathbf{U}_n^2 = \mathbf{U}_{n-1}\bigl(\sum_{i=1}^{\alpha_n} w_{i,\alpha_n,\gamma_n}\bar{\mathbf{w}}_i\bar{\mathbf{w}}_i^\top\bigr)\mathbf{U}_{n-1}$
  with $\bar{\mathbf{w}}_i = \xi_i - w_{i,\alpha_n,\gamma_n}\xi_i$ (`_main.tex:203`), equate
  $\lVert \mathbf{U}_{n-1}^2 \rVert_F = \lVert \mathbf{U}_{n-1} \rVert_F^2$ (`_main.tex:223–224`),
  deduce $\lVert \mathbf{U}_n \rVert_F \le c^{n-1}\lVert \mathbf{U}_1 \rVert_F \le c^n \lVert \mathbf{U}_0 \rVert_F$
  (Eq. `\ref{eq:varestim1}`, `_main.tex:233–235`), and write
  $\mathbf{u}_n = \mathbf{u}_{n-1} + \mathbf{U}_{n-1}\sum_{i=1}^{\alpha_n} w_{i,\alpha_n,\gamma_n}\xi_i$
  (Eq. `\ref{eq:expiter2}`, `_main.tex:242`).
- **Note**:
  1. For the cumulative algorithm of Section 2.1 (`_main.tex:131–148`), samples
     $\mathbf{p}_1, \dots, \mathbf{p}_{\alpha_{n-1}}$ are retained from earlier iterations rather
     than regenerated via $\mathbf{u}_{n-1} + \mathbf{U}_{n-1}\xi_i$. At step $n = 2$, under all
     standing and unique-global-minimizer hypotheses of Theorem 1, both covariance contraction
     bounds $\lVert \mathbf{U}_2 \rVert_F \le c \lVert \mathbf{U}_1 \rVert_F$ and
     $\lVert \mathbf{U}_2 \rVert_F \le c^2 \lVert \mathbf{U}_0 \rVert_F$ as well as the linear
     update identity Eq. `\ref{eq:expiter2}` fail with strictly positive probability for cumulative
     MAC.
  2. In `_main.tex:203`, $\bar{\mathbf{w}}_i = \xi_i - w_i \xi_i$ is a typographical slip for the
     centered vector $\xi_i - \sum_{j=1}^{\alpha_n} w_j \xi_j$ (later written with $\kappa_i$ in
     `_main.tex:212`); and in `_main.tex:223–224`,
     $\lVert \mathbf{U}_{n-1}^2 \rVert_F \le \lVert \mathbf{U}_{n-1} \rVert_F^2$ is an inequality
     rather than an equality in dimension $d \ge 2$ (for $\mathbf{U}_{n-1} = \mathbf{I}_2$,
     $\sqrt{2} < 2$).
- **Counterexamples**: `exists_cumulative_macCovSqrt_not_contractive`,
  `exists_cumulative_macMean_ne_expiter2`, `exists_paper_wbar_weights_sum_ne_zero`, and
  `exists_frobenius_norm_sq_strict_lt` in `Papers/arxiv_2304_12248/Errata.lean`.
- **Resolution**:
  - `Papers/arxiv_2304_12248/FreshBatch.lean` and `ae_tendsto_macFresh`
    (`Papers/arxiv_2304_12248/MainTheorem.lean`) formalize the paper's exact contraction proof
    (using $\lVert \mathbf{U}^\top \mathbf{U} \rVert_F \le \lVert \mathbf{U} \rVert_F^2$ and
    proper centering $\xi_i - \sum_j w_j \xi_j$) for the fresh-batch MAC recurrence.
  - `Papers/arxiv_2304_12248/ProbabilisticSetup.lean` and `ae_tendsto_mac_cumulative`
    (`Papers/arxiv_2304_12248/MainTheorem.lean`) independently establish almost-sure global
    convergence of the cumulative sample-retaining MAC algorithm of Section 2.1 via uniform-in-step
    Gibbs–Boltzmann sublevel concentration under $\mathbf{u}_0 + \mathbf{U}_0\bar{\mathbf{x}} \in \mathrm{int}(\mathcal{D})$
    and sub-exponential schedule growth $\tilde{\alpha}_n \le C \exp(M \tilde{\gamma}_n)$ (verified
    for the Section 3.1 benchmark schedule in `benchmark_alpha_le_exp_gamma`).

### 7. Squared Softmax Weight Sum Under $N e^{-\gamma} \to 0$ (`_main.tex:267`)

- **Compiled claim**: In the concluding sentence of the proof of Theorem 1 (`_main.tex:267`), the
  authors state that $\sum_{i=1}^{\alpha_1} w_{i,\alpha_1,\gamma_1}^2 \to 1$ as
  $(N, \gamma) \to +\infty$ under $N \cdot e^{-\gamma} \to 0$.
- **Note**: For a continuous ambient distribution such as the uniform measure on
  $(-1/3, 1/3) \subset \mathbb{R}^1$ and $Q(x) = x^2$, along $N_m = 2^m$ and $\gamma_m = 2m$ we have
  $N_m e^{-\gamma_m} = (2 e^{-2})^m \to 0$, yet the number of samples in the thermal window
  $|x| < (2m)^{-1/2}$ grows on the order of $2^m / \sqrt{2m} \to +\infty$, spreading the softmax
  weights across divergingly many particles and forcing $\sum_{i=1}^{N_m} w_i^2 \to 0$ almost
  surely rather than $1$.
- **Counterexample**: `exists_sum_softmax_sq_tendsto_zero` in `Papers/arxiv_2304_12248/Errata.lean`.
- **Resolution**: Softmax concentration around the unique minimizer $\bar{\mathbf{x}}$ does not
  require $\sum w_i^2 \to 1$ (nor even $N e^{-\gamma} \to 0$), because by the strong law of large
  numbers a positive fraction $\ge \delta \alpha_1$ of samples fall inside any $\varepsilon$-ball
  around $\bar{\mathbf{x}}$, cancelling the factor of $N$ in the sublevel tail bound
  `WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt_le`. Consequently, `MainTheorem.lean`
  establishes almost-sure convergence $\mathbf{U}_1 \to \mathbf{0}$ and
  $(\mathbf{u}_n, \mathbf{U}_n) \to (\mathbf{u}_0 + \mathbf{U}_0\bar{\mathbf{x}}, \mathbf{0})$
  along both `atTop ×ˢ atTop ×ˢ atTop` and `macConstrainedFilter`.

## Source & Attribution

- **Title**: *MAC, a novel stochastic optimization method*
- **Author(s)**: Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, János Tóth
- **Copyright**: Copyright © 2023 Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, János Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12248 (`arXiv:2304.12248v1`); arXiv cs.NE (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Deductive vs. empirical scope**:
  - **Section 2.1 and Remark**: All mathematical objects—the global
    minimizer set $\mathcal{G}$ (`macGlobalMins`), exponential penalty $g(\rho, x) = e^{-\rho Q(x)}$
    (`macPenalty`), squared-norm ball $\mathcal{S} = \{x : \lVert x \rVert_2^2 \le T\}$ (`macBall`),
    restricted preimage $\mathcal{A}$ (`macRestrictedSet`), monotone unbounded double sequences and
    schedules (`IsMACDoubleSeq`, `IsMACSchedule`, `macAlpha`, `macGamma`), centered ambient
    probability distributions and uniform ball measures (`IsMACAmbientMeasure`,
    `uniformOnBallMeasure`), cumulative MAC empirical mean and covariance square-root iterates
    (`macStep`, `macState`, `macMean`, `macCovSqrt`, `macCovMatrix`, `macSamplePoints`), positive
    semidefiniteness, square-root factorization, convex-domain invariance, and boundedness—are
    formalized on `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ`.
  - **Section 2.2 (`\label{subsec:results}`, Theorem 1 `\label{thm:convbounded}`)**: Because the
    contraction proof of Theorem 1 analyzes a fresh-batch recurrence whereas Section 2.1 defines a
    cumulative sample-retaining recurrence (see `## Formalization Notes`), this formalization proves almost-sure
    global convergence (`uₙ → u₀ + U₀ x̄` and `Uₙ → 0`) for **both** formulations:
    1. **Fresh-batch MAC** (`ae_tendsto_macFresh_of_restricted_unique_min`,
       `ae_tendsto_macFresh_of_globalMins`, `ae_tendsto_macFresh`, `ae_tendsto_macFresh_seq`,
       `ae_tendsto_macFresh_canonical`), following the contraction chain Eqs. (5)–(13) of
       `arXiv:2304.12248v1` in `FreshBatch.lean`.
    2. **Cumulative sample-retaining MAC** (`ae_tendsto_mac_cumulative`,
       `ae_tendsto_mac_cumulative_seq`, `ae_tendsto_mac_cumulative_canonical`), establishing
       uniform-in-step sublevel concentration and eventual domain invariance in
       `ProbabilisticSetup.lean` and `MainTheorem.lean`.
    Both convergence theorems are established along the unconstrained product filter
    `atTop ×ˢ atTop ×ˢ atTop` as well as the paper's constrained filter `macConstrainedFilter`
    encoding `N * exp (-γ) → 0` (with non-empty initial sample condition `0 < α 1 (β 1)` ensuring a
    positive sample count at step `n = 1`).
  - **Section 3**: The explicit hyperparameter update recurrences of
    Section 3.1 (`α₀ = 1`, `αₙ = αₙ₋₁ + n N`, `γ₀ = 0.001`, `γₙ = 2.8 γₙ₋₁`) and their closed-form
    and sub-exponential dominance properties are formalized in `Witnesses.lean` alongside a
    non-degenerate two-dimensional (`d = 2`) joint witness. The numerical MATLAB benchmark tables
    (Tables 1–4) and empirical convergence plots on 18 test functions in Section 3.2 are
    computational experiments outside deductive theorem scope.

## Module Structure

- `PaperLib/Optimization/ConsensusBased/WeightedCovariance.lean`: General finite-ensemble
  weighted empirical means, centered weighted empirical covariance matrices, continuous functional
  calculus positive-semidefinite square roots, Frobenius operator bounds, and quantitative
  Gibbs–Boltzmann sublevel concentration bounds.
- `Papers/arxiv_2304_12248/Defs.lean`: Core MAC domain, objective, schedule, ambient probability
  distribution, uniform ball measure, and cumulative algorithm state definitions and basic API.
- `Papers/arxiv_2304_12248/FreshBatch.lean`: Affine softmax identities, Frobenius contraction
  estimates, Cauchy convergence rate bounds, boundedness, and step-1 reduction for fresh-batch MAC.
- `Papers/arxiv_2304_12248/ProbabilisticSetup.lean`: Strong law of large numbers ball-hitting
  density, compact unique-minimizer sublevel gaps, and pathwise step-1 and cumulative MAC
  convergence.
- `Papers/arxiv_2304_12248/MainTheorem.lean`: Asymptotic parameter filters, local-to-global
  minimizer bridges, main almost-sure convergence theorems for fresh-batch and cumulative MAC, and
  canonical `Measure.infinitePi` probability space instantiations.
- `Papers/arxiv_2304_12248/Witnesses.lean`: Section 3.1 benchmark hyperparameter recurrences and
  non-degenerate two-dimensional (`d = 2`) anisotropic joint non-vacuity witness.
- `Papers/arxiv_2304_12248/ErrataSetup.lean` and `Papers/arxiv_2304_12248/Errata.lean`: Formal
  counterexamples for the statement and proof discrepancies documented in `## Formalization Notes`.
- `Papers/arxiv_2304_12248.lean`: Top-level umbrella module re-exporting `Papers.arxiv_2304_12248`.
