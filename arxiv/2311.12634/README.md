# Formalization of *On $q$-Order Statistics* (`arXiv:2311.12634v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Malvina Vamvakari, *On $q$-Order Statistics* (`arXiv:2311.12634v2`,
published in *Séminaire Lotharingien de Combinatoire* 87B, 2023, Article 9), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX
source `Vamvakari.tex` (`arXiv:2311.12634v2`, published in
*Séminaire Lotharingien de Combinatoire* 87B, 2023, Article 9) during formalization in Lean 4,
together with compiling Lean counterexamples on canonical carriers and the corresponding sharp
amended statements.

---

### 1. Real-parameter $q$-Vandermonde identity (Section 2.1, unnumbered equation)

* **Source location**: `Vamvakari.tex`, Section 2.1, unnumbered $q$-Vandermonde equation (line 98).
* **Note**: This equation writes the real-parameter $q$-binomial
  coefficient $\binom{x + y}{n}_q$ on the left-hand side while summing products of $q$-falling
  factorials $[x]_{q, k} [y]_{q, n - k}$ without dividing by $[n]_q!$:
  $$\binom{x + y}{n}_q = \sum_{k = 0}^n \binom{n}{k}_q q^{k(y - n + k)} [x]_{q, k} [y]_{q, n - k}.$$
  At $n = 2$, $x = 1$, $y = 1$, and any $0 < q < 1$, the left-hand side evaluates to
  $\binom{2}{2}_q = 1$, whereas the right-hand side evaluates to $[2]_{q, 2} = 1 + q \ne 1$.
* **Lean counterexample**: `Papers.arxiv_2311_12634.qVandermonde_binom_counterexample` in
  `Papers/arxiv_2311_12634/QIdentities.lean`.
* **Formalized statement**: Replacing $\binom{x + y}{n}_q$ by the $q$-falling factorial
  $[x + y]_{q, n} = \prod_{j = 0}^{n - 1} [x + y - j]_q$ gives the valid identity
  `Papers.arxiv_2311_12634.qVandermonde_falling`.

---

### 2. Ordered-partition and $(0, 1)$-matrix $q$-multinomial expansions (Eqs. (9) and (10))

* **Source location**: `Vamvakari.tex`, Section 2.1, Eqs. (9) and (10).
* **Note**:
  1. Eq. (9) sums over ordered partitions $(A_1, \ldots, A_r)$ of
     $\{1, \ldots, n\}$ with block sizes $k_1, \ldots, k_r$ using the unshifted within-set exponent
     $\sum_{j = 1}^r \bigl(\sum_{\ell = 1}^{k_j} m_{j, \ell} - \binom{k_j + 1}{2}\bigr)$ instead
     of counting cross-block inversions between blocks. For $n = 3$ and $(k_1, k_2, k_3) = (1, 1, 1)$,
     all $3! = 6$ ordered partitions have $m_{j, 1} - \binom{2}{2} = m_{j, 1} - 1$; summing over
     $j = 1, \ldots, r$ with $r = 2$ as printed in Eq. (9) yields $2q + 2q^2 + 2q^3$ (while
     including $j = r + 1 = 3$ yields $6 q^{(1 - 1) + (2 - 1) + (3 - 1)} = 6 q^3$), whereas
     $\binom{3}{1, 1, 1}_q = 1 + 2q + 2q^2 + q^3$.
  2. Eq. (10) sums over all $r \times n$ $(0, 1)$-matrices with row
     sums $k_1, \ldots, k_r$ without column-disjointness (unit column sums) or cross-row
     inversion weights, producing $\prod_{j = 1}^r \binom{n}{k_j}_q$ instead of
     $\binom{n}{k_1, \ldots, k_r}_q$. For $n = 2$, $r = 2$, $(k_1, k_2) = (1, 1)$, this yields
     $(1 + q)^2 \ne 1 + q = \binom{2}{1, 1}_q$.
* **Lean counterexamples**: `Papers.arxiv_2311_12634.qmultinomialseries_counterexample` and
  `Papers.arxiv_2311_12634.qmultinomialseries2_counterexample` in
  `Papers/arxiv_2311_12634/QIdentities.lean`.
* **Amended statements**: Weighting ordered partitions by their cross-block inversion count
  recovers $\binom{a + b + c}{a, b, c}_q$ for 3-partitions
  (`Papers.arxiv_2311_12634.sum_orderedPart3_pow_inversions`) and $\binom{n}{k_0, \ldots, k_{m-1}}_q$
  for general $m$-partitions (`Papers.arxiv_2311_12634.sum_orderedPart_pow_inversions` and
  `Papers.arxiv_2311_12634.sum_orderedPart_pow_inversions_inv`), while summing over unconstrained
  $(0, 1)$-matrices with prescribed row sums equals $\prod_{j = 1}^r \binom{n}{k_j}_q$
  (`Papers.arxiv_2311_12634.sum_binaryMatrix_pow_weight`).

---

### 3. Multivariate conditional $q$-density numerator (Eq. (21))

* **Source location**: `Vamvakari.tex`, Section 2.3, Eq. (21),
  and bivariate conditional $q$-density Eq. (20) and Definition 2.4.
* **Note**: Eq. (21) writes the $r$-variate marginal density
  $f(x_1, \ldots, x_r)$ in the numerator of the conditional $q$-density
  $h_{(X_1, \ldots, X_r) \mid (X_{r+1}, \ldots, X_k)}(x_1, \ldots, x_r \mid x_{r+1}, \ldots, x_k)$
  instead of the joint $k$-variate density $f(x_1, \ldots, x_k)$. In addition, Eq. (20) and Definition 2.4
  write the strict upper bound $q y < Y < y$ rather than the half-open Fermat cell $q y < Y \le y$
  (since a $q$-continuous random variable is supported on the grid $\{\beta q^n : n \in \mathbb{N}\}$,
  the open interval $(q y, y)$ has probability zero at grid points).
* **Lean verification**:
  `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.bivariateCondQDensity_eq_cond_prob` in
  `Papers/arxiv_2311_12634/FermatMeasure.lean` and
  `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.multivariateBlockCondQDensity_eq_cond_prob`
  in `Papers/arxiv_2311_12634/OrderStatistics.lean` verify the exact conditional probability identity
  using the joint density numerator on half-open Fermat cells $(q x_i, x_i]$.

---

### 4. $q$-uniform composition identities (Remark 2.7, Eq. (25), and Proposition 2.8)

* **Source location**: `Vamvakari.tex`, Section 2.4, Remark 2.7 (Eq. (25)) and
  Proposition 2.8.
* **Note**:
  1. Remark 2.7 (Eq. (25)) writes $\int_\alpha^{\beta y} f_q(x)\,d_q x = y$ ($0 \le y \le 1$) for
     $X \sim U_q(0, \beta)$ (with lower limit printed as $\alpha$ instead of $0$) and identifies
     $F_X(\beta y) = y$ for all $y \in [0, 1]$. On $[0, \beta]$, the Jackson integral
     $\int_0^x f_q(t)\,d_q t$ equals $x / \beta$ for $0 \le x \le \beta$ (and can be less than $1$
     for $x > \beta$, e.g. $\int_0^{3/2} f_q(t)\,d_q t = 3/4 \ne 1$ at $q = 1/2, \beta = 1$), whereas
     $P(X \le x)$ is a step function on the Fermat grid $\{\beta q^n : n \in \mathbb{N}\}$ (at
     $x = \frac{3}{2} q$ with $\beta = 1$, $P(X \le \frac{3}{2} q) = q \ne \frac{3}{2} q$).
  2. Proposition 2.8 asserts that for any $q$-continuous random variable $X$ with distribution
     function $F_X$, the transformed variable $Y = F_X(X)$ is $q$-uniformly distributed on
     $[0, 1]$ (`qUniformMeasure q 1`). While $X \sim U_q(0, 1)$ satisfies this identity (since
     $F_X(q^m) = q^m$ for every $m \in \mathbb{N}$), the general claim fails for non-uniform
     $q$-continuous laws supported on the geometric grid $\{q^n : n \in \mathbb{N}\}$. Specifically,
     for the $q$-continuous probability measure $\mu$ on $[0, 1]$ with $q$-density
     $f_q(x) = [2]_q x$ on $[0, 1]$, one has $F_X(q^m) = q^{2m}$, so even at the grid point $q$,
     $\mu\{x \mid F_X(x) \le q\} = q^2 \ne q$ and $\mu \circ F_X^{-1} \ne U_q(0, 1)$.
* **Lean counterexamples**: `Papers.arxiv_2311_12634.jacksonIntegral_qUniformDensity_three_halves`
  and `Papers.arxiv_2311_12634.generalcomposition_discrete_counterexample` in
  `Papers/arxiv_2311_12634/FermatMeasure.lean`.
* **Amended statements**: Scaling $X \sim U_q(0, \beta)$ by $\beta^{-1}$ yields
  $\beta^{-1} X \sim U_q(0, 1)$ (`Papers.arxiv_2311_12634.hasLaw_div_qUniformMeasure`), and the
  probability integral transform $F_X(X)$ is Lebesgue uniform on $[0, 1]$ under the classical
  atomlessness hypothesis `NullSingletonClass (P.map X)`
  (`Papers.arxiv_2311_12634.cdf_comp_uniform_of_noAtoms`).

---

### 5. Inconsistency of the Section 3.1 dependence relations (Eqs. (28)--(33))

* **Source location**: `Vamvakari.tex`, Section 3.1, Eqs. (28)--(33), and Lemmas 3.2, 3.5, and 3.7.
* **Note**: Eqs. (31) and (32) require simultaneously that for
  $1 \le i_1 < i_2 \le \nu$,
  $$P(Y_{i_2} \le y \mid Y_{i_1} \le y) = P(Y_{i_2} \le q y) \quad \text{and} \quad
    P(Y_{i_2} \le y \mid Y_{i_1} > y) = P(Y_{i_2} \le y).$$
  By the law of total probability,
  $$P(Y_{i_2} \le y) = P(Y_{i_2} \le y \text{ and } Y_{i_1} \le y) +
    P(Y_{i_2} \le y \text{ and } Y_{i_1} > y) =
    P(Y_{i_1} \le y) P(Y_{i_2} \le q y) + P(Y_{i_1} > y) P(Y_{i_2} \le y),$$
  which forces $P(Y_{i_1} \le y)\bigl(P(Y_{i_2} \le y) - P(Y_{i_2} \le q y)\bigr) = 0$. For
  $q$-uniform marginals $Y_i \sim U_q(0, q^{i-1} t)$ ($\nu \ge 2$) at $y = q t$, $P(Y_1 \le q t) = q > 0$
  while $P(Y_2 \le q t) = 1 \ne q = P(Y_2 \le q^2 t)$, so no probability space satisfies both
  Eqs. (31) and (32). Furthermore, Eq. (33) uses an
  undefined subscript $Y_{i_m, q}$ and exponent $q^{i_m - (m - r)} y$ that omits the $+1$ shift
  used in the proof of Theorem 3.3 (`Vamvakari.tex` line 637, $q^{i_m - (m - r - 1)} y$), and
  Eq. (70) (proof of Proposition 3.10) misprints the final conditional probability as
  $P(q y_{(\nu)} < Y_{i_1} \le y_{(1)} \mid q y_{(1)} < Y_{i_1} \le y_{(1)}, \ldots, q y_{(\nu)} < Y_{i_\nu} \le y_{(\nu)})$
  rather than conditioning $q y_{(1)} < Y_{i_1} \le y_{(1)}$ on $Y_{i_2}, \ldots, Y_{i_\nu}$.
* **Lean counterexamples**: `Papers.arxiv_2311_12634.qdistrib_dependence_inconsistent` and
  `Papers.arxiv_2311_12634.qorder_uniform_marginals_impossible` in
  `Papers/arxiv_2311_12634/OrderStatistics.lean`.
* **Amended statements**: Unconditional event-partition identities for `TauCeti.orderStatistic`
  (`Papers.arxiv_2311_12634.orderStatistic_le_iff_exists_finset`,
  `Papers.arxiv_2311_12634.orderStatistic_last_le_iff`,
  `Papers.arxiv_2311_12634.orderStatistic_pair_le_iff`,
  `Papers.arxiv_2311_12634.orderStatistic_pair_le_eq_max_sub`, and
  `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.orderStatisticVector_density_eq`) hold on
  arbitrary probability spaces without Eqs. (31)--(33). The explicit $q$-uniform order-statistic
  CDFs, $q$-densities, partial $q$-derivatives, and unit Jackson $q$-integrals (Eqs. (41)--(46),
  (58)--(59), and (65)--(66)) are formalized in
  `Papers/arxiv_2311_12634/QUniformOrderDistributions.lean` and
  `Papers/arxiv_2311_12634/QUniformBivariateOrder.lean`; genuinely probabilistic derivations of
  all univariate and bivariate marginal `IsQContinuousOn` / `IsMultivariateQContinuousOn` laws
  from the joint density `qUniformJointOrderClosedQDensity` (plus canonical `orderStatisticVector`
  witness `exists_orderStatisticVector_qUniformJointOrderClosedQDensity`) are established in
  `Papers/arxiv_2311_12634/QUniformOrderLaws.lean` and
  `Papers/arxiv_2311_12634/QUniformBivariateOrderLaws.lean`; and the conditional Heine
  waiting-time law and all derived marginal laws appear in
  `Papers/arxiv_2311_12634/HeineProcess.lean`.

---

### 6. Permutation sum in Corollary 3.11 (Eqs. (72)--(74)) and product index typos (Eq. (46), Theorem 3.8)

* **Source location**: `Vamvakari.tex`, Section 3.1, Corollary 3.11
  (Eqs. (72)--(74)), Eq. (46), and the proof of Theorem 3.8.
* **Note**:
  1. In the proof of Corollary 3.11 (Eqs. (72)--(74)), substituting the
     product of $q$-uniform marginal densities $\prod_{m=1}^\nu \frac{1}{q^{i_m - 1} t}$ into
     Proposition 3.10 gives the same constant
     $\frac{1}{q^{\binom{\nu}{2}} t^\nu}$ for every permutation $(i_1, \ldots, i_\nu) \in S_\nu$.
     Summing over all $\nu!$ permutations yields $\frac{\nu!}{q^{\binom{\nu}{2}} t^\nu}$, whereas
     Eq. (74) evaluates this sum as $\frac{[\nu]_{q^{-1}}!}{t^\nu} = \frac{[\nu]_q!}{q^{\binom{\nu}{2}} t^\nu}$.
     For every $\nu \ge 2$ and $0 < q < 1$, $[\nu]_q! < \nu!$, so the two expressions differ.
  2. Minor index misprints: Eq. (46) writes $\prod_{j=1}^{\nu-k}(1 - \frac{y}{q^{i-1}t})$
     (mixing product variable $j$ with exponent $i - 1$), and the proof of Theorem 3.8 writes
     $\prod_{m=r}^{\nu-j}$ instead of $\prod_{m=1}^{\nu-r}$ (correctly printed in Eq. (66)).
* **Lean counterexample & verification**: `Papers.arxiv_2311_12634.mutlquniform2_perm_sum_ne`
  disproves the equality of the $\nu!$-term permutation sum and
  $[\nu]_q! / (q^{\binom{\nu}{2}} t^\nu)$ for all $\nu \ge 2$, while
  `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderClosedQDensity` verifies
  that the density $[\nu]_q! / (q^{\binom{\nu}{2}} t^\nu)$ has nested Jackson $q$-integral equal
  to $1$ over the grid-closed $q$-ordered simplex.

---

### 7. Missing $\nu$-th arrival factor in conditional Heine waiting-time joint distribution (Theorem 3.12, Eqs. (77)--(81))

* **Source location**: `Vamvakari.tex`, Section 3.2, Theorem 3.12 (statement and proof Eqs. (77)--(81)).
* **Note**: Theorem 3.12 considers the arrival times $T_1, \ldots, T_\nu$ of
  a Heine process with parameters $\lambda$ and $q$, conditioned on $\{X(t) = \nu\}$ (so that
  $\nu$ arrivals occur in $(0, t]$, with $T_\nu \le t < T_{\nu + 1}$). The theorem statement writes the
  $q$-ordered event only for $i = 1, \ldots, \nu - 1$ (omitting $i = \nu$), and Eqs. (77)--(81)
  compute only $\nu - 1$ arrival probabilities in $(q^\nu t, q t]$ together with
  $P(X((1 - q)t) = 0)$ in $(qt, t]$ (omitting the $\nu$-th arrival cell $(qt, t]$, which contributes
  $\lambda (1 - q) t$ instead of $1$). Dividing this product by $\prod_{i=1}^{\nu - 1} (1 - q) q^i t$
  yields $\frac{[\nu]_q!}{\lambda q^{\binom{\nu}{2}} t^\nu}$ rather than
  $\frac{[\nu]_q!}{q^{\binom{\nu}{2}} t^\nu}$ (Eq. (76)), differing whenever $\lambda \ne 1$.
* **Lean counterexamples**: `Papers.arxiv_2311_12634.basic1_missing_arrival_ratio` and
  `Papers.arxiv_2311_12634.basic1_missing_arrival_ratio_ne` in
  `Papers/arxiv_2311_12634/HeineProcess.lean`.
* **Formalized statement**: Including all $\nu$ disjoint arrival intervals $(q t_i, t_i]$
  ($i = 1, \ldots, \nu$) within $(0, t]$ and zero arrivals elsewhere in $(0, t]$ recovers the
  exact conditional joint $q$-density $\frac{[\nu]_q!}{q^{\binom{\nu}{2}} t^\nu}$ of Eq.
  (76) (`Papers.arxiv_2311_12634.heineWaitingTimes_cond_qDensity`), packages the conditional law as
  `IsMultivariateQContinuousOn` (`Papers.arxiv_2311_12634.heineWaitingTimes_cond_isMultivariateQContinuousOn`),
  and derives the conditional univariate and bivariate marginal laws (`Theorems 3.3, 3.6, 3.8`).

---

### 8. Continuous-time specification and omitted independent increments of the Heine process (Definition 2.1)

* **Source location**: `Vamvakari.tex`, Section 2.2, Definition 2.1 (lines 184--208).
* **Note**: Definition 2.1 introduces the Heine process as a continuous-time process $\{X(t), t > 0\}$
  satisfying "the following three assumptions", while printing only (a) $X(0) = 0$ and
  (b) $P(X(t) - X(qt) = 1) = p(t)$, $P(X(t) - X(qt) = 0) = 1 - p(t)$ with
  $p(t) := \frac{\lambda(1 - q)t}{1 + \lambda(1 - q)t}$, omitting the third assumption of
  independent increments (used in Eq. (16) and Theorem 3.12). Moreover, no nondecreasing
  $\mathbb{N}$-valued process $\{X(t), t > 0\}$ on a single probability space can satisfy
  independent increments on consecutive intervals $(a, b], (b, c]$ together with assumption (b)
  for all $t > 0$ simultaneously: splitting $(q, 1]$ at $s = \frac{1 + q}{2}$ and $(q^2, q]$ at
  $q s$ forces either $P(X(s) - X(qs) = 0) = 1$, $p(q) = p(s)$, or $p(s) = p(1)$, contradicting
  $0 < q < s < 1$ and $\lambda > 0$.
* **Lean impossibility theorem & grid formalization**:
  `Papers.arxiv_2311_12634.heineContinuousTime_impossible` in
  `Papers/arxiv_2311_12634/HeineProcess.lean`. Consequently,
  `Papers.arxiv_2311_12634.heineProcessMeasure q lam t` (`heineGridCount m` for $X(q^m t)$)
  constructs the Heine process for each fixed horizon $t > 0$ on the geometric grid
  $\{q^m t : m \in \mathbb{N}\}$, where all three assumptions hold
  (`heineProcess_iIndepFun_increments`, `heineProcess_increment_one`,
  `heineProcess_increment_zero`) and recover Eq. (16) (`heineProcess_count_pmf`,
  `heineProcess_count_grid_pmf`) and Theorem 3.12 (`heineWaitingTimes_cond_*`).

---

### 9. Bivariate extreme $q$-order distribution at $\nu = 1$ (Theorem 3.6, Eqs. (58), (59), and (62))

* **Source location**: `Vamvakari.tex`, Section 3.1, Theorem 3.6 (lines 730--768, line 744).
* **Note**: Line 744 states Eqs. (58), (59), and (62) with $\nu \ge 1$
  ("$y < q^{\nu - 1} z, \nu \ge 1, y, z \in [0, t]$"). At $\nu = 1$, Eq. (59) vanishes identically
  because $[\nu - 1]_q = [0]_q = 0$, so the double Jackson $q$-integral in Eq. (62) evaluates to
  $0 \ne 1$, and $(Y_{(1)}, Y_{(1)})$ is supported on the diagonal $y = z$ rather than having
  bivariate $q$-density $0$.
* **Lean counterexamples & sharp hypothesis**: `Papers.arxiv_2311_12634.qUniformMinMaxQDensity_one`
  and `Papers.arxiv_2311_12634.jacksonIntegral_qUniformMinMaxQDensity_one_ne` in
  `Papers/arxiv_2311_12634/QUniformBivariateOrder.lean`, and
  `Papers.arxiv_2311_12634.qUniformMinMaxSupportQDensity_one_impossible` in
  `Papers/arxiv_2311_12634/QUniformBivariateOrderLaws.lean`. All Theorem 3.6 statements
  (`qDeriv_qUniformMinMaxCDF`, `jacksonIntegral_qUniformMinMaxQDensity`,
  `qUniformJointOrder_cdf_minMax`, `qUniformJointOrder_isMultivariateQContinuousOn_minMax`, and
  `heineWaitingTimes_cond_isMultivariateQContinuousOn_minMax`) tighten $\nu \ge 1$ to `2 ≤ ν`.

---

### 10. Strict-vs-closed $q$-ordered simplex and off-grid signs (Definition 3.1, Theorems 3.3, 3.6, 3.8, Proposition 3.10, and Corollary 3.11)

* **Source location**: `Vamvakari.tex`, Section 3.1, Definition 3.1 Eq. (27) (line 420),
  Theorem 3.3 Eqs. (44) and (46) (lines 574 and 585), Theorem 3.6 (line 744), Theorem 3.8
  (line 866), Proposition 3.10 Eq. (69) (line 966), and Corollary 3.11 Eq. (71) (line 995).
* **Note**:
  1. Eqs. (27), (69), and (71), as well as Theorems 3.6 and 3.8, state strict inequalities
     ($y_i < q y_{i+1}$, $y_\nu < t$, $y < q^{\nu - 1} z$, $y < q^{r - k} z$). On the Fermat grid
     $\{t q^n : n \in \mathbb{N}\}$, consecutive grid points can satisfy equality $y_i = q y_{i+1}$,
     the top grid point satisfies $y_\nu = t$, and Jackson's $q$-integral includes the $n = 0$ upper
     endpoint. Over the paper's literal strict open simplex `qorderedSet q t ν`, the nested Jackson
     $q$-integral in Eq. (75) evaluates to $q^{\binom{\nu + 1}{2}} \ne 1$ for every $\nu \ge 1$,
     whereas over the grid-closed simplex `qorderedClosedSet q t ν` ($y_i \le q y_{i+1}$,
     $y_i \le t$) it evaluates to $1$. Likewise, `orderStatisticJointQDensity`,
     `qUniformMinMaxSupportQDensity`, and `qUniformKRSupportQDensity` use non-strict $\le$.
  2. In Theorem 3.3, the polynomial expressions in Eqs. (44) and (46) (`qUniformMinQDensity`,
     `qUniformOrderQDensity`) take negative values off the Fermat grid on $(q^{\nu - 1} t, t)$ for
     $\nu \ge 3$ (e.g., at $q = 1/2$, $t = 1$, $\nu = 3$, $y = 3/4$), while remaining nonnegative
     on every Fermat grid point $t q^m$ (which is all `IsQContinuousOn` requires).
* **Lean verification & witnesses**:
  `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderQDensity`,
  `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderQDensity_ne_one`,
  `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderClosedQDensity`, and
  `Papers.arxiv_2311_12634.qUniformMinQDensity_three_four_neg` in
  `Papers/arxiv_2311_12634/QUniformOrderDistributions.lean`.

## Source & Attribution

- **Title**: *On $q$-Order Statistics*
- **Author(s)**: Malvina Vamvakari
- **Copyright**: Copyright © 2023 Malvina Vamvakari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.12634 (`arXiv:2311.12634v2`); *Séminaire Lotharingien de Combinatoire*, 87B (2023), Article 9, 25 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries of
Sections 2 and 3 of `Vamvakari.tex` (`arXiv:2311.12634v2`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2.1 ($q$-series, $q$-identities, and Jackson $q$-calculus)**: multiple $q$-Pochhammer
  symbols, real-parameter $q$-numbers/falling factorials/binomials, $q^{-1}$-conversions,
  weighted $k$-subset sums (Eq. (2)), real-parameter $q$-Vandermonde identity
  (unnumbered equation, line 98), alternating reciprocal $q$-binomial identities (Eqs. (3) and
  (4)), finite $q$-binomial product expansions (Eq. (5)), permutation
  inversion and ordered-partition / $(0, 1)$-matrix $q$-multinomial expansions
  (Eqs. (6)--(10)), and Jackson $q$-derivative and $q$-integral identities
  (Eqs. (11)--(13)).
- **Section 2.2 (The Heine process)**: fixed-horizon geometric-grid Bernoulli product-measure
  construction of the Heine counting process $\{X(q^m t)\}_{m \in \mathbb{N}}$ (Definition 2.1),
  independent increments, Heine arrival-count probabilities (Eq. (16)), and impossibility of a
  single continuous-time process satisfying all Definition 2.1 conditions simultaneously for all
  $t > 0$.
- **Sections 2.3 and 2.4 ($q$-continuous random variables and $q$-uniform distributions)**:
  univariate and multivariate Fermat grid measures (Definitions 2.2 and 2.3,
  Eq. (18)), bivariate and block multivariate conditional $q$-densities
  (Eq. (20), Definition 2.4, Eq. (21)), and the
  $q$-uniform distribution (Eq. (22), Proposition 2.6, Remark
  2.7, Proposition 2.8).
- **Section 3.1 ($q$-order statistics and $q$-uniform order-statistic distributions)**:
  $q$-ordered chambers (Definition 3.1, Eq. (27)), event-partition decompositions
  for order statistics (Lemmas 3.2, 3.5, and 3.7),
  joint $q$-density of $q$-order statistics (Proposition 3.10,
  Eq. (69)), explicit univariate $q$-CDFs and $q$-PDFs of $Y_{(\nu)}$, $Y_{(1)}$,
  and $Y_{(k)}$ (Theorem 3.3, Eqs. (41)--(46) and (51)--(55)), explicit
  bivariate joint $q$-CDFs and $q$-PDFs of $(Y_{(1)}, Y_{(\nu)})$ (Theorem 3.6,
  Eqs. (58)--(62)) and $(Y_{(k)}, Y_{(r)})$ (Theorem
  3.8, Eqs. (65)--(66)), the
  $\nu$-variate joint $q$-order density and nested Jackson integral (Corollary
  3.11, Eqs. (71) and (75)), a canonical probability-space realization of the joint
  $q$-ordered $q$-uniform density, and probabilistic derivations of all univariate and
  bivariate marginal laws.
- **Section 3.2 (Conditional joint $q$-distribution of Heine waiting times)**: waiting times
  $T_1, \ldots, T_\nu$ of the Heine process conditioned on $\{X(t) = \nu\}$,
  `IsMultivariateQContinuousOn` equivalence with $q$-order statistics of $q$-uniform variables on
  $[0, q^{i-1} t]$ (Theorem 3.12, Eq. (76)), and all derived conditional univariate and bivariate
  marginal laws.

Where literal formulas in the source contain typographical or mathematical discrepancies,
disproofs on genuine canonical carriers and amended theorems are documented in
`## Formalization Notes`.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1 ($q$-series & Jackson calculus) | [`QSeries.lean`](Papers/arxiv_2311_12634/QSeries.lean) | `qPochhammerMulti`, `qReal`, `qFallingReal`, `qBinomReal`, `sum_powersetCard_qBinom`, `summable_finset_card_pow_sum`, `tsum_finset_card_pow_sum`, `qMultinom_inv_eq_tailPairSum`, `jacksonIntegralIcc`, `jacksonIntegralIoi`, `tendsto_qDeriv_nhds_one` |
| §2.1 ($q$-identities & inversions) | [`QIdentities.lean`](Papers/arxiv_2311_12634/QIdentities.lean) | `permInversions`, `sum_perm_pow_inversions`, `sum_orderedPart3_pow_inversions`, `orderedPart`, `sum_orderedPart_pow_inversions`, `sum_orderedPart_pow_inversions_inv`, `sum_binaryMatrix_pow_weight`, `qVandermonde_falling`, `sum_neg_one_pow_qBinom_div_qReal`, `prod_one_add_mul_pow`, `prod_one_sub_mul_inv_pow` |
| §2.3 & §2.4 (Fermat measure & $q$-uniform) | [`FermatMeasure.lean`](Papers/arxiv_2311_12634/FermatMeasure.lean) | `fermatMeasure`, `IsQContinuousOn`, `bivariateCondQDensity`, `qUniformDensity`, `qUniformMeasure`, `qUniform_moment`, `qUniform_mean`, `qUniform_variance`, `hasLaw_div_qUniformMeasure`, `cdf_comp_uniform_of_noAtoms` |
| §2.3 & §3.1 (Multivariate $q$-continuity & order stats) | [`OrderStatistics.lean`](Papers/arxiv_2311_12634/OrderStatistics.lean) | `IsMultivariateQContinuousOn`, `multivariateBlockCondQDensity`, `qorderedSet`, `qorderedClosedSet`, `orderStatistic_le_iff_exists_finset`, `orderStatistic_pair_le_iff`, `orderStatisticVector`, `orderStatisticJointQDensity`, `orderStatisticVector_isMultivariateQContinuousOn`, `uniformPermOrderWitness` |
| §3.1 (Univariate & $\nu$-variate $q$-uniform order stats) | [`QUniformOrderDistributions.lean`](Papers/arxiv_2311_12634/QUniformOrderDistributions.lean) | `qUniformMaxCDF`, `qUniformMaxQDensity`, `qUniformMinCDF`, `qUniformMinQDensity`, `qUniformMinQDensity_three_four_neg`, `qUniformOrderCDF`, `qUniformOrderQDensity`, `qDeriv_qUniformOrderCDF`, `jacksonIntegral_qUniformOrderQDensity`, `qUniformJointOrderQDensity`, `qUniformJointOrderClosedQDensity`, `nestedOrderJacksonIntegral`, `nestedOrderJacksonIntegral_qUniformJointOrderClosedQDensity`, `nestedOrderJacksonIntegral_qUniformJointOrderQDensity_ne_one` |
| §3.1 (Bivariate $q$-uniform order stats) | [`QUniformBivariateOrder.lean`](Papers/arxiv_2311_12634/QUniformBivariateOrder.lean) | `qUniformMinMaxCDF`, `qUniformMinMaxQDensity`, `qUniformMinMaxQDensity_one`, `jacksonIntegral_qUniformMinMaxQDensity_one_ne`, `qDeriv_qUniformMinMaxCDF`, `jacksonIntegral_qUniformMinMaxQDensity`, `qUniformKRCDF`, `qUniformKRQDensity`, `qDeriv_qUniformKRCDF`, `jacksonIntegral_qUniformKRQDensity` |
| §3.1 (Univariate & joint $q$-order laws) | [`QUniformOrderLaws.lean`](Papers/arxiv_2311_12634/QUniformOrderLaws.lean) | `IsMultivariateQContinuousOn.qUniformJointOrder_cdf_order`, `qUniformJointOrder_isQContinuousOn_order`, `qUniformJointOrder_isQContinuousOn_max`, `qUniformJointOrder_isQContinuousOn_min`, `isMultivariateQContinuousOn_of_singleton_grid`, `exists_orderStatisticVector_qUniformJointOrderClosedQDensity` |
| §3.1 (Bivariate $q$-order laws) | [`QUniformBivariateOrderLaws.lean`](Papers/arxiv_2311_12634/QUniformBivariateOrderLaws.lean) | `isMultivariateQContinuousOn_pair_of_cdf_grid`, `qUniformMinMaxSupportQDensity`, `qUniformMinMaxSupportQDensity_one_impossible`, `qUniformKRSupportQDensity`, `IsMultivariateQContinuousOn.qUniformJointOrder_isMultivariateQContinuousOn_minMax`, `IsMultivariateQContinuousOn.qUniformJointOrder_isMultivariateQContinuousOn_kr` |
| §2.2 & §3.2 (Heine process & waiting times) | [`HeineProcess.lean`](Papers/arxiv_2311_12634/HeineProcess.lean) | `heineProcessMeasure`, `heineGridCount`, `heineProcess_iIndepFun_increments`, `heineProcess_count_pmf`, `heineContinuousTime_impossible`, `heineWaitingTime`, `heineWaitingTimes_cond_prob`, `heineWaitingTimes_cond_qDensity`, `heineWaitingTimes_cond_isMultivariateQContinuousOn`, `heineWaitingTimes_cond_isQContinuousOn_order`, `heineWaitingTimes_cond_isMultivariateQContinuousOn_minMax`, `heineWaitingTimes_cond_isMultivariateQContinuousOn_kr` |
