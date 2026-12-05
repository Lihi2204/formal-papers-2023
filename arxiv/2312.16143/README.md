# Lean 4 Formalization of `arXiv:2312.16143v1`

Lean 4 formalization of Pierfrancesco Beneventano, *"On the Trajectories of SGD Without Replacement"*
(`arXiv:2312.16143v1`, submitted 2023-12-26).

## Formalization Notes

All citations below refer to the compiled LaTeX source
`main_submission.tex` (`arXiv:2312.16143v1`, submitted 2023-12-26).
Each discrepancy observed during formalization is paired with a compiling Lean 4 counterexample
theorem and a proved amended statement in `Papers/arxiv_2312_16143/` under standard Lean axioms.

### 1. Fixed-Batches Order Potential (Proposition 10, `theo:SGD_effect_exp_fixed_batches`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Proposition 10 (`theo:SGD_effect_exp_fixed_batches`), lines 1779–1805.
- **Note**: The proposition states
  $\theta_k^{\text{SGD}} = \theta_k^{\text{GD}} - \eta \nabla_\theta \mathrm{Regularizer}$
  with a positive sign on $\eta \mathbb{E}_{\text{order}}[\cdots]$ inside $\mathrm{Regularizer}$,
  making the leading drift $-\eta^2 \nabla_\theta(\cdots)$ rather than the true $+\eta^2$ sign of
  the symmetrized quadratic energy difference.
- **Lean 4 counterexample**:
  [`theo_SGD_effect_exp_fixed_batches_counterexample`](Papers/arxiv_2312_16143/OrderPotential.lean#L751)
  in [OrderPotential.lean](Papers/arxiv_2312_16143/OrderPotential.lean)
  exhibits a 1D quadratic on $D = \{0, 1\}$ with $B = [\{0\}, \{1\}]$, $\eta = 1/2$, $\theta = 0$
  where $\mathbb{E}_\sigma[\theta_2^{\text{SGD}} - \theta_2^{\text{GD}}] = +\eta^2 = 1/4 = +\nabla(\mathrm{shufflePotential})(0)$,
  whereas $-\eta \cdot (\mathrm{paperRegularizer})'(0) = -2\eta^2 = -1/2$.
- **Amended formalization**:
  [`shuffle_sgdEpoch_sub_gdEpoch_quadratic`](Papers/arxiv_2312_16143/OrderPotential.lean#L624)
  and
  [`shuffle_sgdEpoch_sub_gdEpoch_approx`](Papers/arxiv_2312_16143/OrderPotential.lean#L658).

### 2. Without-Replacement Product Expectation Formula (Lemma 12, `lemma:chain_cond_exp`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Lemma 12 (`lemma:chain_cond_exp`), lines 1946–1982, Eq. `eq:average_sampling_without_rep`.
- **Discrepancies**:
  1. Summing over all $\sigma \in \Pi$ (all $k!$ permutations) alongside all unordered set partitions
     overcounts by $k!$.
     ([`lemma_chain_cond_exp_perm_counterexample`](Papers/arxiv_2312_16143/ChainExpectation.lean#L834):
     evaluates to $2 \neq 1$ at $n = 3, k = 2, f \equiv 1$.)
  2. Each block $B$ of size $l \ge 3$ requires the cyclic Möbius multiplicity $(l - 1)!$ in addition
     to $(-n^{-1})^{l-1}$.
     ([`lemma_chain_cond_exp_missing_factorial_counterexample`](Papers/arxiv_2312_16143/ChainExpectation.lean#L864):
     evaluates to $5/6 \neq 1$ at $n = 4, k = 3, f \equiv 1$.)
  3. Lines 1982 and 2325 write the falling-factorial prefactor with upper index $i = k$
     ($\prod_{i=0}^k n/(n - i)$) rather than $i = k - 1$ ($\prod_{i=0}^{k-1} n/(n - i)$).
     ([`lemma_chain_cond_exp_upper_bound_counterexample`](Papers/arxiv_2312_16143/ChainExpectation.lean#L928):
     with strictly positive denominators $n > k$, yields $2 \neq 1$ at $k = 1, n = 2$ and $3 \neq 1$
     at $k = 2, n = 3$.)
- **Amended formalization**:
  [`wrTupleExpectation_prod_eq_finpartition`](Papers/arxiv_2312_16143/ChainExpectation.lean#L572)
  and
  [`sum_injTuples_eq_sum_finpartition`](Papers/arxiv_2312_16143/UniversalMobius.lean#L216).

### 3. Matching-Count Identity in Corollary 15 (`cor:chain_cond_exp_var`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Proof of Corollary 15 (`cor:chain_cond_exp_var`), lines 2323–2337.
- **Note**: The proof equates $\prod_{i=0}^k n/(n - i)$ with
  $\sum_{i=0}^{\lfloor k/2 \rfloor} \big(\prod_{j=0}^i \binom{k - 2j}{2}\big) (-n^{-1})^i$.
  Because $j$ begins at $0$, the $i = 0$ term already includes $\binom{k}{2}$ instead of $1$, and
  for $k = 2, n = 4$ the two sides differ numerically.
- **Lean 4 counterexample**:
  [`cor_chain_cond_exp_var_proof_counterexample`](Papers/arxiv_2312_16143/CovarianceExpansion.lean#L450)
  shows that for $k = 2, n = 4$, $\prod_{i=0}^k n/(n - i) = 8/3$ and $\prod_{i=0}^{k-1} n/(n - i) = 4/3$,
  whereas the displayed sum evaluates to $1$.
- **Amended formalization**:
  [`wrTupleExpectation_prod_approx_cov`](Papers/arxiv_2312_16143/CovarianceExpansion.lean#L161)
  and
  [`wrTupleExpectation_clmVecProd_approx_cov`](Papers/arxiv_2312_16143/OperatorCovariance.lean#L877).

### 4. Trajectory Bias Display (Theorem 3, `theo:SGD_bias_eta`, and Theorem 1, `theo:intro`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Theorem 3 (`theo:SGD_bias_eta`), lines 758–775, and Theorem 1 (`theo:intro`), lines 200–210.
- **Discrepancies**:
  1. **Batch-size-one denominator and finite-population prefactor**: Writing the step prefactor as
     $-\eta/(b - 1)$ instead of $-(n - 1)^{-1} \eta^2$ leaves the denominator $b - 1 = 0$ undefined
     at single-sample mini-batches $b = 1$ (where without-replacement SGD has non-zero expected
     trajectory deviation $1/4$), and disagrees with the true finite-population prefactor for
     $b \ge 2, k \ge 2$ even at a full epoch $n = b k$.
     ([`theo_SGD_bias_eta_b_one_counterexample`](Papers/arxiv_2312_16143/ImplicitBiasCounterexamples.lean#L172):
     $b - 1 = 0$ whereas true deviation is $1/4$ at $b = 1, n = 2, k = 2, \eta = 1/2$;
     [`theo_SGD_bias_eta_prefactor_counterexample`](Papers/arxiv_2312_16143/ImplicitBiasCounterexamples.lean#L222):
     $1/8 \neq 1/12$ at full epoch $b = 2, n = 4, k = 2, \eta = 1/2$.)
  2. **Reversed preconditioning index**: The displayed product $A_i = \mathbb{E}[\prod_{j > i} (-\eta \nabla^2 L(B_j))]$ reverses the true index factor $(-\eta \nabla^2 L)^i$ multiplying the outer left factor.
     ([`theo_SGD_bias_eta_index_counterexample`](Papers/arxiv_2312_16143/ImplicitBiasCounterexamples.lean#L303):
     $-1/640 \neq -1/40$ at $k = 3, n = 6, b = 2, \eta = 1/4$.)
  3. **Missing square on weighted gradient norm**: Eq. (line 770) and §3.3 (`section:bias_small`, line 737)
     write $\mathbb{E}_{z \in D}[\|\nabla L(z) - \nabla L\|_{S_i}]$ without squaring the norm.
     ([`theo_SGD_bias_eta_missing_norm_sq_counterexample`](Papers/arxiv_2312_16143/ImplicitBiasCounterexamples.lean#L581):
     gives derivative $1/4 \neq 1/8$ at $n = 2, \eta = 1/4$.)
  4. **Non-stationary Hessian-Hessian term**: Away from stationary points ($\nabla L \neq 0$), the
     extra drift is the Hessian-Hessian covariance operator term `hessPairBiasTerm` rather than
     $\nabla(\nabla L^\top \mathcal{S}_i \nabla L)$, which vanishes identically whenever $\nabla^2 L = 0$.
     ([`theo_SGD_bias_eta_hess_cov_counterexample`](Papers/arxiv_2312_16143/ImplicitBiasCounterexamples.lean#L679):
     any quadratic form in $\nabla L$ has gradient $0$ whereas the true deviation is $2/15$ at $n = 6, k = 3, b = 2, \eta = 1$.)
- **Amended formalization**:
  [`theo_SGD_bias_eta`](Papers/arxiv_2312_16143/ImplicitBias.lean#L521),
  [`theo_SGD_bias_eta_quadratic`](Papers/arxiv_2312_16143/ImplicitBias.lean#L466),
  [`theo_intro`](Papers/arxiv_2312_16143/ImplicitBias.lean#L612), and
  [`biasMainSum_eq_gradient`](Papers/arxiv_2312_16143/ImplicitBiasOps.lean#L224).

### 5. Spectral Bias Display and `S_i` Asymptotics (Theorem 2, `theo:SGD_bias`, and Proposition 16, `prop:S`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Theorem 2 (`theo:SGD_bias`), lines 672–693, §3.3 (`section:bias_small`), lines 740–746, and Proposition 16 (`prop:S`), lines 3304–3357.
- **Discrepancies**:
  1. **Missing $\eta^2$ and upper limit $k + 2$ in Theorem 2 / Proposition 16**: Eq. (line 690) omits
     $\eta^2$ (and sums $h = 0 \ldots k + 2$ rather than $k - 2$), and line 3346 writes
     $c S_i \sim \frac{1}{2}\big(\binom{k}{i+2} - \binom{k}{i+3}\eta\lambda\big)$ missing $\eta^2$.
     ([`theo_SGD_bias_missing_eta_sq_counterexample`](Papers/arxiv_2312_16143/SpectralBiasCounterexamples.lean#L177):
     $1/2$ and $1/3$ vs true $1/12$;
     [`prop_S_cS_i_missing_eta_sq_counterexample`](Papers/arxiv_2312_16143/SpectralBiasCounterexamples.lean#L459):
     $1/2$ vs true $1/200$.)
  2. **Truncation sum upper limit in Proposition 16**: Line 3312 subtracts $\sum_{j=0}^{i-1}$ instead of
     $\sum_{j=0}^{i+1}$.
     ([`prop_S_truncation_index_counterexample`](Papers/arxiv_2312_16143/SpectralBiasCounterexamples.lean#L293):
     $-2$ ($1/24$) vs true $-8$ ($1/6$) at $k = 3, i = 1, \eta = 1, \mu = 2$.)
  3. **Gaussian `erf` formula and large-$H$ decay at $\lambda = 0$**: The closed `erf` expression at
     lines 742–743 and 3321 (evaluated via `TauCeti.Real.erf`) does not match the actual $H^{-1}$
     integral kernel `propSPhi0`, and for large $H$ at $\lambda = 0$, `propSPhi0` decays algebraically
     as $\sqrt{\pi / H}$ rather than as $2 H^{-2} e^{-H}$.
     ([`prop_S_erf_formula_counterexample`](Papers/arxiv_2312_16143/SpectralBiasCounterexamples.lean#L331):
     $> 130/119$ vs $\le 109/120$ at $H = 1$;
     [`prop_S_large_H_decay_counterexample`](Papers/arxiv_2312_16143/SpectralBiasCounterexamples.lean#L379):
     $0.49 < \mathrm{propSPhi0}(4)$ while $2\cdot 4^{-2} e^{-4} < 0.01$, ratio $\to +\infty$.)
- **Amended formalization**:
  [`theo_SGD_bias`](Papers/arxiv_2312_16143/SpectralBias.lean#L791),
  [`sWeight_eq_closed`](Papers/arxiv_2312_16143/PropSAsymptotics.lean#L81),
  [`propSPhi0_taylor_bounds`](Papers/arxiv_2312_16143/PropSAsymptotics.lean#L259), and
  [`tendsto_sqrt_mul_propSPhi0_atTop`](Papers/arxiv_2312_16143/PropSAsymptotics.lean#L304).

### 6. Traveling Flat Regions (Proposition 4, `prop:flat_areas`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Proposition 4 (`prop:flat_areas`), lines 840–858.
- **Discrepancies**:
  1. **Epoch count and drift sign**: For $n = b k$ and $c = \eta k$, the proposition reports epoch
     count $2b / (\eta c^2 |u|) = 2n / (\eta^3 k^3 |u|)$ and movement along $+v$ for $u \neq 0$,
     whereas `inner_biasMainSum_ker_repaired` yields
     $\langle \mathrm{biasMainSum}, v \rangle = -(n - 1)^{-1} \eta^2 \binom{k}{2} u$, giving
     $2(n - 1) / (\eta^2 k(k - 1)|u|)$ epochs and sign opposite to $u$ (`v_dir = -(u / |u|) • v`).
     ([`prop_flat_areas_counterexample`](Papers/arxiv_2312_16143/FlatAreas.lean#L581):
     flat quadratic on $D = \{0, 1, 2, 3\}$ with $k = 2, b = 2, \eta = 1/2$ has true unit-step epoch
     count $12 \neq 8$ and $u = +1$ drifts along $-v$ at $-1/12 < 0$.)
  2. **Missing $k \ge 3$ invariance condition $\nabla^2 L(D, \theta)(\nabla^2 L(z, \theta) v) = 0$**:
     Assuming only $v \in \ker(\nabla^2 L(D, \theta))$ and $u \neq 0$ does not eliminate higher-order
     powers $(-\eta \nabla^2 L(D, \theta))^{h-2}$ inside $S_0$ when $k \ge 3$ unless
     $\nabla^2 L(D, \theta)(\nabla^2 L(z, \theta) v) = 0$ (`hcomm`).
     ([`prop_flat_areas_hcomm_counterexample`](Papers/arxiv_2312_16143/FlatAreas.lean#L416):
     2D quadratic on `EuclideanSpace ℝ (Fin 2)` with $D = \{0, 1, 2, 3\}, k = 3, \theta = 0, v = !₂[1, 0]$
     has $\|v\| = 1$, $v \in \ker(\nabla^2 L(D, 0))$, and $u = 1 \neq 0$, yet
     $\langle \mathrm{biasMainSum}, v\rangle = -\eta^2(1 - \eta) \neq -\eta^2$ at $\eta = 1/10$
     ($c = 3/10 < 1$) and vanishes identically at $\eta = 1$.)
- **Amended formalization & linearized-iterate scope**:
  - [`inner_biasMainSum_ker_repaired`](Papers/arxiv_2312_16143/FlatAreas.lean#L121) proves the exact one-epoch kernel
    drift formula for `biasMainSum` under $v \in \ker(\nabla^2 L(D, \theta))$ and `hcomm`.
  - [`prop_flat_areas_repaired`](Papers/arxiv_2312_16143/FlatAreas.lean#L318) proves the multi-epoch displacement and
    unit-distance epoch count for the **frozen-at-$\theta$ linearized recurrence**
    [`linearizedBiasEpochIter`](Papers/arxiv_2312_16143/FlatAreas.lean#L235) (iterated linearized GD with constant Hessian
    $\nabla^2 L(D, \theta)$ plus the constant one-epoch implicit-bias drift `biasMainSum` evaluated
    at $\theta$) rather than for multi-epoch nonlinear without-replacement SGD
    ([`wrEpochIter`](Papers/arxiv_2312_16143/FlatAreas.lean#L217)). Because `linearizedBiasEpochIter` is exact on this
    linearized/quadratic-iterate carrier, `prop_flat_areas_repaired` does not impose or bound a
    $C^3$ third-derivative remainder across multiple epochs; a multi-epoch approximation bound
    comparing `wrEpochIter` to `linearizedBiasEpochIter` on non-quadratic $C^3$ losses is outside
    the scope of this theorem.

### 7. Empirical Fisher vs. Hessian Identity (Proposition 5, `theo:reg_Hessian`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Proposition 5 (`theo:reg_Hessian`), lines 1028–1035, and proof lines 4447–4519.
- **Note**: Bartlett's second identity
  $\mathbb{E}_{y \sim p(\cdot \mid \theta)}[\nabla L \nabla L^\top] = \mathbb{E}_{y \sim p(\cdot \mid \theta)}[\nabla^2 L]$
  holds under the **model** conditional distribution $p(y \mid \theta)$, not on fixed empirical
  training labels $\mathbb{E}_{z \in D}[\nabla L(z)\nabla L(z)^\top] = \nabla^2 L(\theta, D)$, even
  when every training sample is strictly correctly classified ($p(y \mid \theta) > 1/2$).
- **Lean 4 counterexamples**:
  [`theo_reg_Hessian_logistic_counterexample`](Papers/arxiv_2312_16143/Applications.lean#L185)
  (1D logistic loss at $x = 1, y = 1, \theta = 1$ has $p(1) > 1/2$, yet $(L'(1))^2 = (1 + e)^{-2} \neq e(1 + e)^{-2} = L''(1)$)
  and
  [`theo_reg_Hessian_localMin_counterexample`](Papers/arxiv_2312_16143/Applications.lean#L240)
  (smooth binary model $p(1 \mid \theta) = e^{-g(\theta)}$ with $g(\theta) = \frac{1}{4} + \frac{\theta^2}{8(1 + \theta^2)}$
  has $p(1 \mid \theta) > 1/2$ everywhere while $\theta = 0$ is a strict global minimum of the
  empirical Fisher $(g'(\theta))^2$ and a strict global maximum of the empirical Hessian $g''(\theta)$).
- **Amended formalization**:
  [`expectedFisherOp_eq_expectedHessianOp`](Papers/arxiv_2312_16143/Applications.lean#L100).

### 8. Escaping Strict and High-Order Saddles (Proposition 6, `prop:strict_saddles`, & Proposition 7, `prop:saddles`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Propositions 6 (`prop:strict_saddles`) and 7 (`prop:saddles`), lines 1214–1254.
- **Discrepancies**:
  1. **Orthogonal positive curvature & negative threshold at $m = 1$ full epoch (Proposition 6)**:
     In the small effective-step full-epoch regime ($D = \{0, 1, 2, 3\}$, $k = 2, b = 2, k b = |D|$,
     $\eta = 1/4, c = 1/2 < 1$), because $\lambda < 0$ the displayed threshold
     $2(\ln\eta + \ln|u| + 2\ln c - \ln b)/(c\lambda)$ can be strictly negative ($< 0 < 1$), while
     implicit-bias drift along an orthogonal positive-eigenvalue direction strictly increases the
     full-batch objective after $m = 1$ full epoch.
     ([`prop_strict_saddles_counterexample`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L372)
     on `EuclideanSpace ℝ (Fin 2)` with $\lambda = -1 < 0$, orthogonal eigenvalue $+2$ ($\eta \cdot 2 = 1/2 < 1$),
     $M_3 = 0$, $u = 36$, and $\mathrm{paperBound} = -4\ln(9/8) < 0 < 1$: at $m = 1$ full epoch,
     `wrEpochIter` lands at $!_2[-3/4, -3/4]$ with loss $9/32 > 0 = L(0)$ and expected post-epoch
     loss $129/128 > 0$.)
  2. **Missing $|\lambda|$ inside logarithm & arbitrarily small $m = 1$ decrease (Proposition 6)**:
     Even in 1D (where `biasMainSum` is aligned with $v = 1$), omitting $|\lambda|$ inside the
     logarithm gives $\mathrm{paperBound} = 4\ln(9/8)/\lambda < 0 < 1$ for every $\lambda < 0$,
     whereas after $m = 1$ full epoch `wrEpochIter` lands at $-3/4$ with loss decrease
     $(9/32)(-\lambda) \to 0$ as $\lambda \to 0^-$ rather than an $\Omega(1)$ decrease.
     ([`prop_strict_saddles_small_eig_counterexample`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L635).)
  3. **Opposing drift sign on asymmetric high-order saddles (Proposition 7)**:
     Assuming only $u \neq 0$ along an escaping direction $v \in \ker(\nabla^2 L)$ does not
     guarantee escape when the sign of $u$ opposes $+v$: the drift pushes uphill into the increasing
     region for every without-replacement schedule.
     ([`prop_saddles_counterexample`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L819)
     exhibits $L(z, \theta) = \theta^3/6 + \frac{1}{2} h_z \theta^2 + g_z \theta$ on $D = \{0, 1, 2, 3\}$
     where $v = -1$ is the escaping direction and $u = -1 \neq 0$, yet $\mathbb{E}[\theta_2^{\text{SGD}}] > 0$
     and every schedule increases the loss.)
- **Amended formalizations & hypotheses**:
  - [`prop_strict_saddles_repaired`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L125) proves exact geometric growth
    along $v$ and strict `batchLoss L D` decrease below `batchLoss L D θ - target` for
    `linearizedBiasEpochIter` on any real Hilbert space `E` under constant empirical Hessian
    (`hconst`, quadratic model of `appendix:stationary_point`), non-zero implicit-bias projection
    $\delta = \langle \mathrm{biasMainSum}, v \rangle \neq 0$ (`hδ`), and — when concluding
    full-iterate decrease rather than $v$-component decrease — ray alignment `biasMainSum = δ • v`
    (justified by `prop_strict_saddles_counterexample`).
  - [`prop_saddles_repaired`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L728) proves order-independent epoch escape
    and strict `batchLoss L D` decrease for `linearizedBiasEpochIter` on `E` under kernel invariance
    `hcomm` (Section 6.2), escaping-ray sign alignment $u < 0$ (`hu_neg`), ray alignment `halign`
    (`biasMainSum = ⟪biasMainSum, v⟫ • v`), and directional upper Taylor bound `hesc_le` along
    $\theta + t v$ ($t \ge 0$).

### 9. Edge of Stability Threshold (Proposition 8, `prop:breaking_eos`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Proposition 8 (`prop:breaking_eos`) and `eq:EoS_step`, lines 1310–1349.
- **Discrepancies**:
  1. Replacing $(1 - \eta\lambda_1)^k$ with $(-\eta\lambda_1)^k$ shifts the exponential instability
     boundary from $2/\eta$ down to $1/\eta$. On $(0, 2/\eta)$, `spectralWeightSum` remains uniformly
     bounded independently of $k$, so the bias step need not exceed $k$ GD steps when
     $\eta^{-1} < \lambda_1, \lambda_2 < 2\eta^{-1}$ even with $\lambda_1 \ge \eta^{-1} + \alpha_{\text{EoS}}$.
     ([`prop_breaking_eos_counterexample`](Papers/arxiv_2312_16143/Applications.lean#L516)
     on `EuclideanSpace ℝ (Fin 2)` with $n = 40, k = 2, b = 2, \eta = 1$.)
  2. Taking $|\ln(\cdots)|$ makes $\alpha_{\text{EoS}}$ non-monotonic in $\eta/b$ once the logarithm's
     argument exceeds $1$.
     ([`prop_breaking_eos_abs_ln_counterexample`](Papers/arxiv_2312_16143/Applications.lean#L783).)
- **Amended formalization & scope**:
  [`abs_spectralWeightSum_le_of_lt_two`](Papers/arxiv_2312_16143/SpectralBias.lean#L445) establishes uniform-in-$k$
  boundedness of `spectralWeightSum` on $(0, 2/\eta)$, while
  [`prop_breaking_eos_repaired`](Papers/arxiv_2312_16143/Applications.lean#L815) proves the asymptotic exponential growth
  of the diagonal spectral weight `|spectralWeightSum k η μ μ|` as $k \to \infty$ whenever
  $\eta\mu > 2$ (an asymptotic spectral-weight formulation rather than a finite-$k$ norm comparison
  against $k$ GD steps).

### 10. Appendix B.6 Saddle Tables (`tab:sad_1`–`tab:sad_4`)

- **Source location (`arXiv:2312.16143v1`)**: `main_submission.tex`, Tables `tab:sad_1`–`tab:sad_4`, lines 4552–4757.
- **Discrepancies**:
  1. `tab:sad_1` and `tab:sad_2` expand the quadratic remainder as $(3\lambda/2)\delta^2$ instead of
     $(\lambda/2)\delta^2$.
  2. `tab:sad_3` contains negative powers $(-2\alpha)^{h-j}$ for $h < j$ in the 2-epoch $\nabla^j L$
     difference.
  3. `tab:sad_4` contains a dangling free index $j$ in the $L(\theta_t) - L$ row.
- **Lean 4 counterexamples & amended formulas**:
  [`sad_table1_table2_repaired_and_counterexample`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L984),
  [`sad_table3_counterexample`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L999), and
  [`sad_table4_counterexample`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L1053).

## Source & Attribution

- **Title**: *On the Trajectories of SGD Without Replacement*
- **Author(s)**: Pierfrancesco Beneventano
- **Copyright**: Copyright © 2023 Pierfrancesco Beneventano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.16143 (`arXiv:2312.16143v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers & generality**: Gradients, Hessians, Gaussian error functions, set partitions, and eigenbases are stated on canonical `Mathlib` and `TauCeti` carriers (`gradient`, `TauCeti.hessianOperator`, `TauCeti.Real.erf`, `Finpartition`, `LinearMap.IsSymmetric.eigenvectorBasis`, `EuclideanSpace ℝ (Fin d)`). The core Hilbert-space trajectory expansions (Propositions 9–10, Theorem 3, Theorem 1), Bartlett identity (Proposition 5), residual-gradient identities (§5.4), and flat-region/saddle analyses (Propositions 4, 6, 7) are stated and proved over any real Hilbert space `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]` without `[FiniteDimensional]` restrictions. Finite dimensionality (`[FiniteDimensional ℝ E]`) is assumed only where finite eigenbasis spectral projections (`IsSymmetric.eigenvectorBasis`) are used (Theorem 2, Proposition 16). Numerical simulation plots in Figures 1–5 are empirical illustrations; the underlying Section 21 shallow linear network landscape, minimum-norm hyperbola, and drift properties are formalized analytically in [Section21Setting.lean](Papers/arxiv_2312_16143/Section21Setting.lean).
- **Amended statements & counterexamples**: Where formulas in `arXiv:2312.16143v1` require adjustment (sign, index ordering, finite-sample normalization, model- vs. empirical-expectation condition in Proposition 5, linearized-iterate multi-epoch scope in Propositions 4, 6, and 7, or the $2/\eta$ Edge-of-Stability boundary in Proposition 8), this formalization proves the amended theorem and commits compiling Lean 4 counterexamples to the unadjusted claims; see `## Formalization Notes`.
- **Non-vacuity**: [`section21_joint_nonvacuity`](Papers/arxiv_2312_16143/Section21Setting.lean#L527) jointly instantiates every hypothesis of `theo_SGD_bias_eta`, `theo_intro`, `theo_SGD_bias`, and `theo_SGD_bias_stationary` on the non-quadratic $C^\infty$ shallow linear network setting of Section 21 (`EuclideanSpace ℝ (Fin 2)`).

## Module & Section Map

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.

| Module | Paper Section / Results | Key Declarations |
| --- | --- | --- |
| [Defs.lean](Papers/arxiv_2312_16143/Defs.lean) | §1–§2, §3.1 (`L`, `∇L`, `∇²L` via `TauCeti.hessianOperator`, SGD/GD trajectories, weighted covariances) | [`empAvg`](Papers/arxiv_2312_16143/Defs.lean#L59), [`batchLoss`](Papers/arxiv_2312_16143/Defs.lean#L120), [`hessian_batchLoss`](Papers/arxiv_2312_16143/Defs.lean#L188), [`sgdEpoch`](Papers/arxiv_2312_16143/Defs.lean#L301), [`gdEpoch`](Papers/arxiv_2312_16143/Defs.lean#L319), [`empGradHessCov`](Papers/arxiv_2312_16143/Defs.lean#L359) |
| [Schedules.lean](Papers/arxiv_2312_16143/Schedules.lean) | §8, §11 (`withoutReplacementSchedules`, `withReplacementSchedules`, expectations) | [`wrExpectation`](Papers/arxiv_2312_16143/Schedules.lean#L120), [`shuffleExpectation`](Papers/arxiv_2312_16143/Schedules.lean#L130), [`withRepExpectation`](Papers/arxiv_2312_16143/Schedules.lean#L141), [`wrExpectation_two_batches_inner`](Papers/arxiv_2312_16143/Schedules.lean#L511) |
| [Discretization.lean](Papers/arxiv_2312_16143/Discretization.lean) | §8.1 / §13 (Proposition 9, $C^3$ Taylor expansion) | [`hessProd`](Papers/arxiv_2312_16143/Discretization.lean#L65), [`sgdLinApprox`](Papers/arxiv_2312_16143/Discretization.lean#L452), [`sgdEpoch_sub_gdEpoch_eq_of_quadratic`](Papers/arxiv_2312_16143/Discretization.lean#L607), [`sgdEpoch_sub_gdEpoch_approx`](Papers/arxiv_2312_16143/Discretization.lean#L776) |
| [OrderPotential.lean](Papers/arxiv_2312_16143/OrderPotential.lean) | §11 (Proposition 10, order-averaged potential & counterexample) | [`shufflePotential`](Papers/arxiv_2312_16143/OrderPotential.lean#L357), [`shuffle_sgdEpoch_sub_gdEpoch_quadratic`](Papers/arxiv_2312_16143/OrderPotential.lean#L624), [`shuffle_sgdEpoch_sub_gdEpoch_approx`](Papers/arxiv_2312_16143/OrderPotential.lean#L658), [`theo_SGD_effect_exp_fixed_batches_counterexample`](Papers/arxiv_2312_16143/OrderPotential.lean#L751) |
| [WithoutReplacement.lean](Papers/arxiv_2312_16143/WithoutReplacement.lean) | §12 (`setting:without_replacement`, equivalence of partition/tuple sampling) | [`withoutReplacementTuples`](Papers/arxiv_2312_16143/WithoutReplacement.lean#L51), [`wrSeqExpectation_eq_wrTupleExpectation`](Papers/arxiv_2312_16143/WithoutReplacement.lean#L200), [`wrExpectation_clm_prod_apply_empAvg`](Papers/arxiv_2312_16143/WithoutReplacement.lean#L583) |
| [ChainExpectation.lean](Papers/arxiv_2312_16143/ChainExpectation.lean) | §12.1 (Lemma 12 exact `Finpartition` formula & 3 counterexamples) | [`wrTupleExpectation_prod_eq_finpartition`](Papers/arxiv_2312_16143/ChainExpectation.lean#L572), [`wrTupleExpectation_clm_apply_three`](Papers/arxiv_2312_16143/ChainExpectation.lean#L785) |
| [CovarianceExpansion.lean](Papers/arxiv_2312_16143/CovarianceExpansion.lean) | §12.2–§12.3 (Corollary 15 & matching-count counterexample) | [`empCov`](Papers/arxiv_2312_16143/CovarianceExpansion.lean#L54), [`wrTupleExpectation_prod_approx_cov`](Papers/arxiv_2312_16143/CovarianceExpansion.lean#L161), [`cor_chain_cond_exp_var_proof_counterexample`](Papers/arxiv_2312_16143/CovarianceExpansion.lean#L450) |
| [WithReplacement.lean](Papers/arxiv_2312_16143/WithReplacement.lean) | §9 (`E[sgdEpoch] = gdEpoch` up to $O(\eta^3)$ for with-replacement SGD) | [`withRepExpectation_sgdEpoch_eq_gdEpoch_of_quadratic`](Papers/arxiv_2312_16143/WithReplacement.lean#L302), [`withRepExpectation_sgdEpoch_sub_gdEpoch_approx`](Papers/arxiv_2312_16143/WithReplacement.lean#L324) |
| [UniversalMobius.lean](Papers/arxiv_2312_16143/UniversalMobius.lean) | §12 / §14 (non-commutative `clmVecProd` & universal Möbius-inversion sum) | [`sum_injTuples_eq_sum_finpartition`](Papers/arxiv_2312_16143/UniversalMobius.lean#L216), [`clmVecProd`](Papers/arxiv_2312_16143/UniversalMobius.lean#L331) |
| [OperatorCovariance.lean](Papers/arxiv_2312_16143/OperatorCovariance.lean) | §12.3 / §14 (Hilbert-space non-commutative CLM covariance expansion) | [`wrTupleExpectation_clmVecProd_approx_cov_mul`](Papers/arxiv_2312_16143/OperatorCovariance.lean#L263), [`wrTupleExpectation_clmVecProd_approx_cov`](Papers/arxiv_2312_16143/OperatorCovariance.lean#L877) |
| [ImplicitBiasOps.lean](Papers/arxiv_2312_16143/ImplicitBiasOps.lean) | §1.1, §3.2 (`biasWeightOp`, `biasMainSum`, `hessPairBiasTerm`, gradient link) | [`hessWeightSum`](Papers/arxiv_2312_16143/ImplicitBiasOps.lean#L60), [`biasMainSum`](Papers/arxiv_2312_16143/ImplicitBiasOps.lean#L129), [`hessPairBiasTerm`](Papers/arxiv_2312_16143/ImplicitBiasOps.lean#L146), [`biasMainSum_eq_gradient`](Papers/arxiv_2312_16143/ImplicitBiasOps.lean#L224) |
| [ImplicitBias.lean](Papers/arxiv_2312_16143/ImplicitBias.lean) | §1.1, §3.2, §14 (Theorem 3, Theorem 1) | [`theo_SGD_bias_eta_quadratic`](Papers/arxiv_2312_16143/ImplicitBias.lean#L466), [`theo_SGD_bias_eta`](Papers/arxiv_2312_16143/ImplicitBias.lean#L521), [`theo_SGD_bias_eta_vs_withRep`](Papers/arxiv_2312_16143/ImplicitBias.lean#L574), [`theo_intro`](Papers/arxiv_2312_16143/ImplicitBias.lean#L612) |
| [ImplicitBiasCounterexamples.lean](Papers/arxiv_2312_16143/ImplicitBiasCounterexamples.lean) | §3.2 (5 counterexamples to unadjusted Theorem 3 claims) | [`theo_SGD_bias_eta_b_one_counterexample`](Papers/arxiv_2312_16143/ImplicitBiasCounterexamples.lean#L172), [`theo_SGD_bias_eta_hess_cov_counterexample`](Papers/arxiv_2312_16143/ImplicitBiasCounterexamples.lean#L679) |
| [SpectralBias.lean](Papers/arxiv_2312_16143/SpectralBias.lean) | §3.1, §16 (Theorem 2, `eq:R_ij`, uniform `(0, 2/η)` stability bound) | [`spectralWeightSum`](Papers/arxiv_2312_16143/SpectralBias.lean#L57), [`abs_spectralWeightSum_le_of_lt_two`](Papers/arxiv_2312_16143/SpectralBias.lean#L445), [`theo_SGD_bias`](Papers/arxiv_2312_16143/SpectralBias.lean#L791) |
| [PropSAsymptotics.lean](Papers/arxiv_2312_16143/PropSAsymptotics.lean) | §3.1.1, §15 (Proposition 16, `sWeight`, `TauCeti.Real.erf`, Taylor/asymptotic limits) | [`sWeight`](Papers/arxiv_2312_16143/PropSAsymptotics.lean#L53), [`sWeight_eq_closed`](Papers/arxiv_2312_16143/PropSAsymptotics.lean#L81), [`propSPhi0_taylor_bounds`](Papers/arxiv_2312_16143/PropSAsymptotics.lean#L259), [`tendsto_sqrt_mul_propSPhi0_atTop`](Papers/arxiv_2312_16143/PropSAsymptotics.lean#L304) |
| [SpectralBiasCounterexamples.lean](Papers/arxiv_2312_16143/SpectralBiasCounterexamples.lean) | §3.1, §15 (5 counterexamples to Theorem 2 & Proposition 16) | [`theo_SGD_bias_missing_eta_sq_counterexample`](Papers/arxiv_2312_16143/SpectralBiasCounterexamples.lean#L177), [`prop_S_large_H_decay_counterexample`](Papers/arxiv_2312_16143/SpectralBiasCounterexamples.lean#L379) |
| [Applications.lean](Papers/arxiv_2312_16143/Applications.lean) | §5, §7, §19 (Proposition 5, `eq:hessian`, Proposition 8) | [`expectedFisherOp_eq_expectedHessianOp`](Papers/arxiv_2312_16143/Applications.lean#L100), [`hessian_comp_scalar`](Papers/arxiv_2312_16143/Applications.lean#L372), [`prop_breaking_eos_repaired`](Papers/arxiv_2312_16143/Applications.lean#L815) |
| [FlatAreas.lean](Papers/arxiv_2312_16143/FlatAreas.lean) | §4.3 (Proposition 4, multi-epoch carriers `wrEpochIter`, `linearizedBiasEpochIter`) | [`inner_biasMainSum_ker_repaired`](Papers/arxiv_2312_16143/FlatAreas.lean#L121), [`prop_flat_areas_repaired`](Papers/arxiv_2312_16143/FlatAreas.lean#L318), [`prop_flat_areas_hcomm_counterexample`](Papers/arxiv_2312_16143/FlatAreas.lean#L416) |
| [SaddlesAndExamples.lean](Papers/arxiv_2312_16143/SaddlesAndExamples.lean) | §6, §20 (Propositions 6–7, `tab:sad_1`–`4`) | [`prop_strict_saddles_repaired`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L125), [`prop_strict_saddles_counterexample`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L372), [`prop_saddles_repaired`](Papers/arxiv_2312_16143/SaddlesAndExamples.lean#L728) |
| [Section21Setting.lean](Papers/arxiv_2312_16143/Section21Setting.lean) | §21 (`section:setting_plots` shallow linear network & joint non-vacuity) | [`plotLoss`](Papers/arxiv_2312_16143/Section21Setting.lean#L90), [`plotLoss_min_norm_global_min`](Papers/arxiv_2312_16143/Section21Setting.lean#L177), [`section21_joint_nonvacuity`](Papers/arxiv_2312_16143/Section21Setting.lean#L527) |
