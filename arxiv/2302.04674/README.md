# On some analytic properties of nabla tempered fractional calculus

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yiheng Wei, Linlin Zhao, Xuan Zhao, and Jinde Cao,
*On some analytic properties of nabla tempered fractional calculus* (`arXiv:2302.04674v1`,
submitted 2023-02-07, `TEquation.tex`).

## Formalization Notes

This document records mathematical statement discrepancies in Yiheng Wei, Linlin Zhao, Xuan Zhao,
and Jinde Cao, *"On some analytic properties of nabla tempered fractional calculus"*
(`arXiv:2302.04674v1`, compiled source `TEquation.tex`), together
with the corresponding compiling Lean 4 counterexamples and amended statements.

### 1. Mixed Riemann–Liouville / Caputo Compositions After Theorem 2 (`TEquation.tex`, lines 447–455)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 3.1, unnumbered display on lines 449–455:
  for $\beta \in (m - 1, m)$, $m, n \in \mathbb{Z}_+$, $m \le n$, and $k \in \mathbb{N}_{a+1}$,
  the first two lines assert
  $${}_a^{\mathrm{R}}\nabla_k^{n - \beta, w(k)} {}_a^{\mathrm{C}}\nabla_k^{\beta, w(k)} x(k) = \nabla^{n, w(k)} x(k), \qquad {}_a^{\mathrm{R}}\nabla_k^{\beta, w(k)} {}_a^{\mathrm{C}}\nabla_k^{n - \beta, w(k)} x(k) = \nabla^{n, w(k)} x(k).$$
- **Note**: On $\mathbb{N}_{a+1}$, the third and fourth lines of the display hold
  identically, whereas the first composition equals
  ${}_a^{\mathrm{G}}\nabla_k^{n - m, w(k)} \nabla^{m, w(k)} x(k)$ (which agrees with
  $\nabla^{n, w(k)} x(k)$ on $\mathbb{N}_{a + (n - m) + 1}$, and on all of $\mathbb{N}_{a+1}$ when
  $m = n$, but truncates sums below $a + 1$ when $m < n$), and the second composition equals
  ${}_a^{\mathrm{G}}\nabla_k^{m - 1, w(k)} \nabla^{n - m + 1, w(k)} x(k)$ (which agrees with
  $\nabla^{n, w(k)} x(k)$ on $\mathbb{N}_{a + m}$, and on all of $\mathbb{N}_{a+1}$ when $m = 1$,
  but truncates sums below $a + 1$ when $m \ge 2$).
- **Lean counterexamples**: `errata_mixed_rl_caputo_first_counterexample` ($m = 1$, $n = 2$,
  $\beta = 1/2$, $a = 0$, $w \equiv 1$, $k = 1$, $x = \delta_{-1}$) and
  `errata_mixed_rl_caputo_second_counterexample` ($m = 2$, $n = 2$, $\beta = 3/2$, $a = 0$,
  $w \equiv 1$, $k = 1$, $x = \delta_{-1}$) in `Papers/arxiv_2302_04674/InitialTaylor.lean`.
- **Amended statements**: `temperedRLNabla_sub_temperedCaputoNabla_eq_grunwald`,
  `temperedRLNabla_sub_temperedCaputoNabla`,
  `temperedRLNabla_temperedCaputoNabla_sub_eq_grunwald`, and
  `temperedRLNabla_temperedCaputoNabla_sub` (alongside `temperedCaputoNabla_sub_temperedRLNabla`
  and `temperedCaputoNabla_temperedRLNabla_sub`) in `Papers/arxiv_2302_04674/InitialTaylor.lean`.

### 2. Sign and Index Cutoff in the Integer-Order Truncation Relation, Eq. `(3.16)` (`TEquation.tex`, lines 476–488)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 3.1, Eq. `(3.16)` (lines 476–488):
  $${}_a^{\mathrm{G}}\nabla_k^{n, w(k)} x(k) = \nabla^{n, w(k)} x(k) + \begin{cases} \sum_{i = k - a}^n (-1)^i \binom{n}{i} \frac{w(k - i)}{w(k)} x(k - i), & k < a + n, \\ 0, & k \ge a + n. \end{cases}$$
- **Note**: Because ${}_a^{\mathrm{G}}\nabla_k^{n, w(k)} x(k)$ sums $i$ from $0$
  to $k - a - 1$ while $\nabla^{n, w(k)} x(k)$ sums $i$ from $0$ to $n$, the tail over
  $i \in \{k - a, \dots, n\}$ enters with a **minus** sign rather than $+$, and is present whenever
  $k - a \le n$, i.e. $k < a + n + 1$ (at $k = a + n$, the $i = n$ boundary term remains).
- **Lean counterexample**: `errata_eq3_16_sign_and_cutoff_counterexample` ($a = 0$, $n = 1$,
  $k = 1$, $w \equiv 1$, $x = \delta_0$, giving a counterexample to both the cutoff $k < a + n$ and the $+$ sign
  with cutoff $k < a + n + 1$) in `Papers/arxiv_2302_04674/InitialTaylor.lean`.
- **Formalized statement**: `temperedGrunwaldNabla_natCast_eq_temperedNablaDiff_sub` in
  `Papers/arxiv_2302_04674/InitialTaylor.lean`.

### 3. Remainder Denominator in Theorem 6, Eq. `(3.36)` (`TEquation.tex`, line 636)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 3.2, Theorem 6, Eq. `(3.36)` (line 636).
- **Note**: The remainder summand in Eq. `(3.36)` prints $\Gamma(K - n)!$ in the
  denominator instead of $(K - n)!$ (which is correctly derived in the proof's Eqs. `(3.42)`–`(3.43)`
  on lines 680–691). When $K - n = 2$, $(K - n)! = 2$ whereas $\Gamma((K - n)!) = \Gamma(2) = 1$.
- **Lean counterexample**: `errata_theorem3_7_eq3_36_gamma_factorial_counterexample` ($a = 0$,
  $n = 1$, $K = 3$, $w \equiv 1$, $k = 1$, $x = \delta_1$) in
  `Papers/arxiv_2302_04674/InitialTaylor.lean`.
- **Amended statements**: `temperedNablaDiff_initial_taylor` and
  `tempered_initial_taylor_formulas` in `Papers/arxiv_2302_04674/InitialTaylor.lean`.

### 4. Weighted Nabla-Taylor Analyticity Hypothesis in Theorem 7, Eqs. `(3.48)`–`(3.51)` (`TEquation.tex`, lines 742–762)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 3.2, Theorem 7, Eqs. `(3.48)`–`(3.51)` (lines 742–762).
- **Note**: Theorem 7 assumes that $x : \mathbb{Z}_a \to \mathbb{R}$ admits a
  nabla Taylor series at $k = a$ (Definition 1) and allows an arbitrary weight
  $w : \mathbb{N}_{a+1} \to \mathbb{R} \setminus \{0\}$. Applying the proof of Theorem 6 to
  $z(k) := w(k) x(k)$ requires $z = w \cdot x$ itself to admit a nabla Taylor series at $k = a$
  (which reduces to Definition 1 on $x$ when $w \equiv 1$, but need not hold when $w$ varies
  across $a$).
- **Lean counterexample**: `errata_theorem3_8_unweighted_analytic_counterexample` ($a = 0$,
  $x \equiv 1$, $w(t) = 1$ for $t \le 0$ and $w(t) = 2$ for $t > 0$, $k = 1$, $n = 1$,
  $\alpha = 1/2$, where all four series converge to values unequal to the corresponding
  $w$-tempered operators) in `Papers/arxiv_2302_04674/InitialTaylor.lean`.
- **Amended statements**: `hasSum_temperedNablaDiff` / `temperedNablaDiff_eq_tsum`,
  `hasSum_temperedGrunwaldNabla` / `temperedGrunwaldNabla_eq_tsum`,
  `hasSum_temperedRLNabla` / `temperedRLNabla_eq_tsum`, and
  `hasSum_temperedCaputoNabla` / `temperedCaputoNabla_eq_tsum` (under
  `HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)`), together with the untempered specializations
  `hasSum_iter_backwardDiff_untempered`, `hasSum_grunwaldNabla_untempered`,
  `hasSum_nablaRLDiff_untempered`, and `hasSum_nablaCaputoDiff_untempered` in
  `Papers/arxiv_2302_04674/InitialTaylor.lean`.

### 5. Weight and Initial-Difference Boundedness in Theorem 11, Eqs. `(3.81)`–`(3.82)` (`TEquation.tex`, lines 1203–1225)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 3.2, Theorem 11, Eqs. `(3.81)`–`(3.82)` (lines 1203–1225).
- **Note**: Line 1215 of the proof explicitly uses boundedness of the weight and
  initial-difference factors, whereas the statement of Theorem 11 allows any
  $w : \mathbb{N}_{a+1} \to \mathbb{R} \setminus \{0\}$ and $x : \mathbb{N}_{a+1-n} \to \mathbb{R}$.
  Without boundedness of $|w(k)^{-1}|$ as $k \to +\infty$ (for Eq. `(3.81)`) or boundedness of
  $|[\nabla^i(w x)]_{k=a}|$ for $i < n$ as $a \to -\infty$ (for Eq. `(3.82)`), exponential growth
  of $w(a)/w(k)$ can outpace $(k - a)^{i - \alpha}$.
- **Lean counterexamples**: `errata_theorem3_12_eq3_81_unbounded_weight_counterexample` and
  `errata_theorem3_12_eq3_82_unbounded_weight_counterexample` ($w(t) = 2^{-t}$, $x \equiv 1$,
  $n = 1$, $\alpha = 1/2$, where both differences remain $\ge 2$) in
  `Papers/arxiv_2302_04674/LeibnizAsymptotics.lean`.
- **Amended statements**: `tendsto_temperedRL_sub_Caputo_atTop`,
  `tendsto_temperedRL_sub_Caputo_base_atBot`, and `tendsto_expRL_sub_Caputo_atTop` in
  `Papers/arxiv_2302_04674/LeibnizAsymptotics.lean`.

### 6. Basepoint Weight Factor in Corollary 1 (`TEquation.tex`, lines 1338–1340)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 3.3, Corollary 1 (lines 1338–1340).
- **Note**: Substituting $z(k) := w(k) x(k)$ into
  ${}_a^{\mathrm{C}}\nabla_k^{\alpha, w(k)} x(k) = \mu x(k)$ gives
  ${}_a^{\mathrm{C}}\nabla_k^\alpha z(k) = \mu z(k)$ with initial value $z(a) = w(a) x(a)$, so
  $z(k) = \mathcal{F}_{\alpha, 1}(\mu, k, a) w(a) x(a)$ and hence
  $x(k) = \frac{w(a)}{w(k)} \mathcal{F}_{\alpha, 1}(\mu, k, a) x(a)$. The printed formula
  $x(k) = w^{-1}(k) \mathcal{F}_{\alpha, 1}(\mu, k, a) x(a)$ holds when $w(a) = 1$ (such as
  $w(k) = (1 - \lambda)^{k - a}$), and omits the factor $w(a)$ when $w(a) \neq 1$.
- **Lean counterexample**: `errata_corollary3_1_missing_base_weight_counterexample` ($a = 0$,
  $\alpha = 1/2$, $\mu = 0$, $w \equiv 2$, $x \equiv 1$) in
  `Papers/arxiv_2302_04674/NablaLaplace.lean`.
- **Amended statements**: `temperedCaputoNabla_eigenvalue_solution` and unit-base specialization
  `temperedCaputoNabla_eigenvalue_solution_unit_base` in
  `Papers/arxiv_2302_04674/NablaLaplace.lean`.

### 7. Series Interchange and `(1 - \lambda)^{-1}` Boundary Prefactor in Eqs. `(3.100)`–`(3.102)` (`TEquation.tex`, lines 1342–1380)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 3.3, Eqs. `(3.100)`–`(3.102)` (lines 1342–1380).
- **Statement discrepancies**:
  1. In the final line of Eq. `(3.100)` (line 1350) and the final line of Eq. `(3.102)` (line
     1377), the prefactor $\frac{1}{1 - \lambda}$ present on the preceding lines is dropped from
     the finite initial-value sum (and $[\nabla^{i, \lambda} x(k)]_{k=a}$ is written as untempered
     $[\nabla^i x(k)]_{k=a}$ on line 1350), disagreeing with Theorem 13 (`Eq. (3.91)` and
     `Eq. (3.93)`) when $\lambda \neq 0$.
  2. Interchanging the nabla Laplace series $\sum_{j=1}^{+\infty}$ with the infinite Taylor series
     $\sum_{i=0}^{+\infty}$ requires convergence of the resulting inverse-frequency series in
     addition to nabla-Taylor analyticity at $a$ and disk convergence of $\mathscr{N}_a\{x\}$ on
     $|s - 1| < \min\{r, |1 - \lambda|\}$.
- **Lean counterexamples**: `errata_eq3_100_missing_inv_one_sub_lam_counterexample` and
  `errata_eq3_102_missing_inv_one_sub_lam_counterexample` ($a = 0$, $\lambda = 1/4$, $s = 1$,
  $n = 1$, $\alpha = 1/2$, $x(t) = 1$, satisfying unweighted and weighted nabla-Taylor
  analyticity, disk Laplace convergence, and series-interchange summability), and
  `errata_eq3_100_analytic_interchange_counterexample` ($a = 0$, $\lambda = 0$, $x(t) = (3/4)^t$,
  $r = 4/3$, $s = 1/4$) in `Papers/arxiv_2302_04674/AnalyticLaplace.lean`.
- **Amended statements**: `hasSum_nablaLaplace_analytic`,
  `nablaLaplace_expNablaDiff_analytic`, `nablaLaplace_expGrunwaldNabla_analytic`,
  `nablaLaplace_expRLNabla_analytic`, and `nablaLaplace_expCaputoNabla_analytic` in
  `Papers/arxiv_2302_04674/AnalyticLaplace.lean`.

### 8. Boundary Prefactor `(1 - \lambda)^{-1}` in Theorem 15, Eqs. `(3.107)`–`(3.108)` and `(3.112)` (`TEquation.tex`, lines 1415–1497)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 3.3, Theorem 15, Eqs. `(3.107)`–`(3.108)` and `(3.112)`
  (lines 1415–1497).
- **Note**: In Eqs. `(3.109)` and `(3.110)` of the proof (lines 1441 and 1449),
  substituting Theorem 13 (`Eq. (3.91)`) omits the factor $\frac{1}{1 - \lambda}$ multiplying
  the initial-value sum; restoring $\frac{1}{1 - \lambda}$ multiplies the boundary sum
  $\sum_{i=0}^{n-1} [\cdots]_{j=a}^{j=k}$ in Eqs. `(3.107)`, `(3.108)`, and `(3.112)` by
  $(1 - \lambda)^{-1}$ (reducing to $1$ in the untempered case $\lambda = 0$).
- **Lean counterexamples**: `errata_theorem3_17_eq3_107_missing_inv_one_sub_lam_counterexample`
  and `errata_theorem3_17_eq3_108_missing_inv_one_sub_lam_counterexample` ($n = 1$, $\alpha = 1/2$,
  $a = 0$, $k = 1$, $\lambda = -1$, $x = \delta_0$, $y = \delta_1$) in
  `Papers/arxiv_2302_04674/NablaConvolution.lean`.
- **Amended statements**: `nablaConv_expNablaDiff`, `raySum_expNablaDiff_conv`,
  `nablaConv_expRLNabla_eq_expCaputoNabla`, and `raySum_expRLNabla_conv_expCaputoNabla` (alongside
  the $\lambda = 0$ specializations `raySum_iter_backwardDiff_conv` and
  `raySum_nablaRLDiff_conv_nablaCaputoDiff`) in `Papers/arxiv_2302_04674/NablaConvolution.lean`.

### 9. Lag `i = 0` Sign of the Grünwald–Letnikov Kernel in Section 4 (`TEquation.tex`, line 1501)

- **Source location**: `TEquation.tex` (`arXiv:2302.04674v1`),
  Section 4, line 1501: *"If $\alpha \in (0, 1)$,
  $\frac{(i + 1)^{\overline{-\alpha - 1}}}{\Gamma(-\alpha)} < 0$ for
  $i \in \mathbb{N}_0^{k - a - 1}$."*
- **Note**: At lag $i = 0$,
  $\frac{(0 + 1)^{\overline{-\alpha - 1}}}{\Gamma(-\alpha)} = \frac{\Gamma(-\alpha)}{\Gamma(1)\Gamma(-\alpha)} = 1 > 0$;
  strict negativity holds for all positive integer lags $i \ge 1$.
- **Lean witness and amended statement**: `risingPow_kernel_zero_eq_one` (evaluating the $i = 0$
  term to $1$) and `risingPow_kernel_neg_of_mem_Ioo_zero_one` (proving strict negativity for all
  $1 \le i$) in `Papers/arxiv_2302_04674/LeibnizAsymptotics.lean`.

## Source & Attribution

- **Title**: *On some analytic properties of nabla tempered fractional calculus*
- **Author(s)**: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde Cao
- **Copyright**: Copyright © 2023 Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.04674 (`arXiv:2302.04674v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, theorems, corollaries, numbered identities, and
analytical Section 4 benchmark-weight properties of `arXiv:2302.04674v1` (`TEquation.tex`,
Sections 2–4) are formalized in Lean 4 inside `namespace Papers.arxiv_2302_04674` and proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero external `megatheorem` or conjecture hypotheses.

Empirical numerical simulation plots (`Fig. 1`–`Fig. 4`) and floating-point roundoff intervals in
Section 4 (`TEquation.tex`, lines 1502–1625) are non-theorem numerical illustrations; the
underlying analytical rising-factorial kernel sign laws, geometric-weight expansion, four benchmark
tempering weights, and exact operator identity (`Eq. (3.1)`) are formalized in
`Papers/arxiv_2302_04674/LeibnizAsymptotics.lean`. Where compiled statements require refined index
cutoffs, missing prefactors, or explicit convergence/boundedness hypotheses used in the authors'
proofs, `## Formalization Notes` documents each discrepancy alongside a compiling
counterexample and sharp amended theorem.

### Highlights by Section

- **Section 2 — Preliminaries (`TEquation.tex`, lines 197–310)**:
  - Canonical reuse of `backwardDiff (1 : ℝ)` (`\nabla`), `DiscreteFractional.discreteRay`
    ($\mathbb{N}_c$), `DiscreteFractional.raySum`, `DiscreteFractional.rayConv`, `Real.risingPow`,
    `Polynomial.ascPochhammer`, `Ring.choose`, `DiscreteFractional.nablaFracSum`,
    `DiscreteFractional.nablaRLDiff`, `DiscreteFractional.nablaCaputoDiff`, and
    `Real.discreteNablaMLOne`.
  - Grünwald–Letnikov fractional difference/sum (`grunwaldNabla`, `Eqs. (2.2)`–`(2.3)`), untempered
    inversion formulas (`Lemma 1`, `Eqs. (2.6)`–`(2.8)`, `untempered_fundamental_relations`),
    $w$-tempered nabla operators (`Eqs. (2.9)`–`(2.14)`, `temperedNablaDiff`,
    `temperedGrunwaldNabla`, `temperedRLNabla`, `temperedCaputoNabla`), exponential tempering
    specializations (`expWeight`, `expNablaDiff`, `expGrunwaldNabla`, `expRLNabla`,
    `expCaputoNabla`), and scale invariance (`Lemma 2`, `Eq. (2.15)`,
    `tempered_scale_invariance`).
- **Section 3.1 — Basic relationships, order continuity, and limits (`TEquation.tex`, lines 313–620)**:
  - Equivalence ${}_a^{\mathrm{R}}\nabla_k^{\alpha, w} = {}_a^{\mathrm{G}}\nabla_k^{\alpha, w}$,
    Caputo initial-value relation, and fractional-sum difference shifting (`Theorem 1`,
    `Eqs. (3.1)`–`(3.3)`, `tempered_basic_relationships`).
  - Left and right fractional inversion formulas (`Theorem 2`, `Eqs. (3.7)`–`(3.9)`,
    `tempered_fundamental_relations`), mixed complementary-order Riemann–Liouville/Caputo
    compositions, initial Taylor rearrangements (`Eqs. (3.14)`–`(3.15)`), and integer-order
    Grünwald–Letnikov truncation (`Eq. (3.16)`, `temperedGrunwaldNabla_natCast_eq_temperedNablaDiff_sub`).
  - Order continuity and $\alpha \to 0^+$ limit of $w$-tempered fractional sums (`Theorem 3`,
    `Eq. (3.17)`, `temperedGrunwaldNabla_neg_continuousOn_and_tendsto`), order continuity on
    $(n - 1, n)$ and unilateral endpoint limits at $n$ and $n - 1$ (`Theorem 4`,
    `Eqs. (3.20)`–`(3.23)`, `tempered_order_continuity_and_limits`), and convergence under uniform
    sequence limits (`Theorem 5`, `Eq. (3.30)`,
    `tendsto_temperedGrunwaldNabla_neg_of_tendstoUniformlyOn`).
- **Section 3.2 — Nabla Taylor formulas, Leibniz rules, and asymptotics (`TEquation.tex`, lines 621–1228)**:
  - Finite initial-instant nabla Taylor formulas (`Lemma 3`, `Eq. (3.35)`,
    `nablaTaylor_initial_formula`; `Theorem 6`, `Eqs. (3.36)`–`(3.39)`,
    `tempered_initial_taylor_formulas`) and infinite nabla Taylor series (`Definition 1`,
    `HasNablaTaylorSeriesAt`; `Theorem 7`, `Eqs. (3.48)`–`(3.52)`).
  - Future-instant and current-instant nabla Taylor formulas (`Lemma 4`, `Eq. (3.53)`,
    `nablaTaylor_future_formula`; `Theorem 8`, `Eqs. (3.54)`–`(3.56)`,
    `tempered_future_taylor_formulas`; `Definition 2`, `HasFutureNablaTaylorSeriesOn`;
    `Lemma 5`, `Eq. (3.64)`, `nablaTaylor_future_exact`; `Theorem 9`, `Eqs. (3.66)`–`(3.68)`,
    `tempered_current_taylor_series`; `Eq. (3.72)`, `temperedNablaDiff_current_series_collapse`).
  - Discrete Leibniz product rules (`Theorem 10`, `Eqs. (3.73)`–`(3.76)`,
    `tempered_leibniz_rules`) and asymptotic equivalence as $k \to +\infty$ and $a \to -\infty$
    (`Theorem 11`, `Eqs. (3.81)`–`(3.82)`, `tendsto_temperedRL_sub_Caputo_atTop`,
    `tendsto_temperedRL_sub_Caputo_base_atBot`).
- **Section 3.3 — Nabla Laplace transform and convolution (`TEquation.tex`, lines 1229–1499)**:
  - Power-series convergence, coefficient-extraction inversion, uniqueness, discrete Cauchy-product
    convolution, and exponential frequency shifts (`Definition 3`, `Eq. (3.85)`, `nablaLaplace`,
    `invNablaLaplace_nablaLaplace`, `eq_of_nablaLaplace_eq_on_ball`, `nablaLaplace_nablaConv`).
  - Nabla Laplace transforms of exponentially tempered operators (`Theorem 12`, `Eq. (3.86)`,
    `nablaLaplace_expGrunwaldNabla`; `Theorem 13`, `Eqs. (3.90)`–`(3.93)`,
    `nablaLaplace_exp_operators`), closed-form $w$-tempered Caputo eigenfunction formula and
    Mittag-Leffler kernel identification (`Corollary 1`,
    `temperedCaputoNabla_eigenvalue_solution`, `nablaLaplaceKernel_eq_discreteNablaMLOne`), and
    analytic term-by-term Laplace series confirmations (`Eqs. (3.100)`–`(3.102)`).
  - Discrete convolution commutativity with `expGrunwaldNabla` (`Theorem 14`,
    `Eqs. (3.103)`–`(3.106)`, `raySum_expGrunwaldNabla_comm`, `nablaConv_expGrunwaldNabla`) and
    summation-by-parts identities (`Theorem 15`, `Eqs. (3.107)`–`(3.112)`,
    `raySum_expNablaDiff_conv`, `raySum_expRLNabla_conv_expCaputoNabla`).

## Module Guide

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2302_04674.Defs` | Section 2 & Definitions 1–3 | `discreteInterval`, `discreteGrid`, `posInts`, `grunwaldNabla`, `temperedNablaDiff`, `temperedGrunwaldNabla`, `temperedRLNabla`, `temperedCaputoNabla`, `expWeight`, `tempered_scale_invariance`, `HasNablaTaylorSeriesAt`, `HasFutureNablaTaylorSeriesOn`, `nablaLaplace`, `invNablaLaplace`, `nablaLaplaceKernel`, `nablaConv` |
| `Papers.arxiv_2302_04674.BasicRelationship` | Lemma 1, Theorems 1–2 | `grunwaldNabla_comp`, `iter_backwardDiff_grunwaldNabla`, `untempered_fundamental_relations`, `temperedRLNabla_eq_temperedGrunwaldNabla`, `temperedRLNabla_eq_temperedCaputoNabla_add`, `tempered_basic_relationships`, `tempered_fundamental_relations` |
| `Papers.arxiv_2302_04674.ContinuityLimits` | Theorems 3–5 | `continuous_temperedGrunwaldNabla`, `temperedGrunwaldNabla_neg_continuousOn_and_tendsto`, `tempered_order_continuity_and_limits`, `abs_temperedGrunwaldNabla_neg_sub_le`, `tendsto_temperedGrunwaldNabla_neg_of_tendstoUniformlyOn` |
| `Papers.arxiv_2302_04674.InitialTaylor` | Eqs. (3.14)–(3.16), Lemma 3, Theorems 6–7 | `temperedCaputoNabla_sub_temperedRLNabla`, `temperedRLNabla_sub_temperedCaputoNabla`, `temperedGrunwaldNabla_natCast_eq_temperedNablaDiff_sub`, `nablaTaylor_initial_formula`, `tempered_initial_taylor_formulas`, `hasSum_temperedNablaDiff`, `hasSum_temperedGrunwaldNabla`, `hasSum_temperedRLNabla`, `hasSum_temperedCaputoNabla` |
| `Papers.arxiv_2302_04674.FutureTaylor` | Lemma 4, Theorem 8, Lemma 5, Theorem 9 | `nablaTaylor_future_formula`, `nablaTaylor_future_exact`, `hasFutureNablaTaylorSeriesOn_of_mem_discreteRay`, `tempered_future_taylor_formulas`, `tempered_current_taylor_series` |
| `Papers.arxiv_2302_04674.LeibnizAsymptotics` | Eq. (3.72), Theorems 10–11, Section 4 | `temperedNablaDiff_current_series_collapse`, `tempered_leibniz_rules`, `tendsto_risingPow_neg_atTop`, `tendsto_temperedRL_sub_Caputo_atTop`, `tendsto_temperedRL_sub_Caputo_base_atBot`, `risingPow_kernel_neg_of_mem_Ioo_zero_one`, `benchmarkWeight_sin_quarter_properties` |
| `Papers.arxiv_2302_04674.NablaLaplace` | Theorems 12–13, Corollary 1 | `invNablaLaplace_nablaLaplace`, `eq_of_nablaLaplace_eq_on_ball`, `nablaLaplace_nablaConv`, `nablaLaplace_expGrunwaldNabla`, `nablaLaplace_exp_operators`, `temperedCaputoNabla_eigenvalue_solution`, `nablaLaplaceKernel_eq_discreteNablaMLOne` |
| `Papers.arxiv_2302_04674.NablaConvolution` | Theorems 14–15 | `nablaConv_comm`, `nablaConv_assoc`, `nablaConv_expGrunwaldNabla`, `raySum_expGrunwaldNabla_comm`, `nablaConv_expNablaDiff`, `raySum_expNablaDiff_conv`, `nablaConv_expRLNabla_eq_expCaputoNabla`, `raySum_expRLNabla_conv_expCaputoNabla` |
| `Papers.arxiv_2302_04674.AnalyticLaplace` | Eqs. (3.100)–(3.102) & Non-Vacuity | `hasSum_nablaLaplace_analytic`, `nablaLaplace_expNablaDiff_analytic`, `nablaLaplace_expGrunwaldNabla_analytic`, `nablaLaplace_expRLNabla_analytic`, `nablaLaplace_expCaputoNabla_analytic`, `intended_domain_joint_nonvacuity_witness` |
| `Papers.arxiv_2302_04674` | Root export | Re-exports all nine submodules above |
