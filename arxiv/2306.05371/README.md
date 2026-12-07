# Associated Meixner, Charlier, Laguerre, and Krawtchouk Polynomials (`arXiv:2306.05371v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Khalid Ahbli, *New results on the associated Meixner, Charlier, Laguerre,
and Krawtchouk polynomials* (`arXiv:2306.05371v1`). All definitions, representations, generating
functions, differential equations, integral formulas, limit relations, convolution identities,
boundary truncations, and counterexamples are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to compiled LaTeX statements in `main.tex`
(`arXiv:2306.05371v1`). Each discrepancy is accompanied by a compiling counterexample on genuine
mathematical carriers in `Papers/arxiv_2306.05371/` and an amended theorem proved under standard
Lean axioms.

### 1. Finite ${}_4F_3(1)$ Sum and Quadratic ${}_2F_1$ Formula (Corollary 2.1, `(2.10)`, and Remark 2.1, `(2.13)`)

- **Source location**: `main.tex`, lines 180–215 (Corollary 2.1,
  `(2.10)`) and lines 269–299 (Remark 2.1, `(2.13)`).
- **Note**:
  1. Corollary 2.1 states `(2.10)` under "$a > 0$, $b > -1$, $b \ne 0$ and
     $b - a \ne 0, 1, 2, \dots$", omitting the convergence bound $|t| < 1$ and excluding only
     nonnegative integer differences $b - a \in \mathbb{N}$ rather than all integer differences
     $b - a \in \mathbb{Z}$. When $b - a \in \{-1, -2, \dots\}$, the denominator parameter
     $b - a + 1$ of ${}_2F_1(y, -n-a; b-a+1 \mid t)$ and ${}_2F_1(y, 1-a; b-a+1 \mid t)$ is a
     nonpositive integer, so $(b - a + 1)_m = 0$ for all $m \ge a - b$. When $|t| \ge 1$ and
     neither numerator parameter is a nonpositive integer, the ${}_2F_1(\dots \mid t)$ series
     diverges.
  2. Remark 2.1 states `(2.13)` under $\gamma > 0$, $\gamma + \beta \in \mathbb{R}_+^*
     \setminus \{1\}$, and $\beta \notin \mathbb{N}^*$, omitting the convergence condition
     $|\tilde{c}| = |(c-1)/c| < 1$ (equivalently $c > 1/2$) and allowing nonpositive integer
     values $\beta \in \{0, -1, -2, \dots\}$ where $(\beta)_m$ vanishes.
- **Counterexamples**:
  - `Papers.arxiv_2306_05371.sum_fin_4F3_neg_int_diff_pole_counterexample`
    (`Papers/arxiv_2306_05371/AssocMeixnerQuad.lean`): at $a = 5/2$, $b = 1/2$, $t = 1/2$,
    $y = 1/2$ ($\beta = -1$, $\gamma = 5/2$), all stated conditions $a > 0$, $b > -1$,
    $b \ne 0$, $b - a \notin \mathbb{N}$, and $|t| < 1$ hold, yet $(b - a + 1)_2 = 0$ while
    $(y)_2 (1 - a)_2 t^2 \ne 0$.
  - `Papers.arxiv_2306_05371.assocMeixner_quadratic_2F1_diverges_counterexample`
    (`Papers/arxiv_2306_05371/AssocMeixnerQuad.lean`): at $c = 1/4$, $\gamma = 1/2$, $\beta = 5/2$,
    $x = 0$, all stated parameter conditions hold, yet $|(c - 1)/c| = 3 > 1$ and the Gauss series
    for ${}_2F_1(x + 1, \gamma; 2 - \beta \mid (c - 1)/c)$ is not `Summable`.
- **Amended theorems**:
  - `Papers.arxiv_2306_05371.sum_terminating4F3One_eq_quadratic_ordinaryHypergeometric` and
    `Papers.arxiv_2306_05371.sum_generalized_four_three_eq_quadratic_ordinaryHypergeometric`
    (`AssocMeixnerQuad.lean`), assuming $|t| < 1$, $(a + 1)_n \ne 0$, $(b + 1)_n \ne 0$,
    $(a + y)_n \ne 0$, and $\forall k \in \mathbb{Z},\; b - a \ne k$.
  - `Papers.arxiv_2306_05371.eval_assocMeixnerPoly_eq_quadratic_ordinaryHypergeometric`
    (`AssocMeixnerQuad.lean`), assuming $c \ne 0$, $|(c - 1)/c| < 1$, and
    $\forall k \in \mathbb{Z},\; \beta \ne k$.

### 2. Weighted Meixner Generating Function (Proposition 2.2, `(2.18)`)

- **Source location**: `main.tex`, lines 344–348 (Proposition 2.2,
  `(2.18)`).
- **Note**: Equation `(2.18)` states
  $\sum_{n=0}^{+\infty} \frac{\gamma (ct)^n}{(n+\gamma)n!} M_n(x;\beta,c) =
  F_1[\gamma, x+\beta, -x; \gamma+1; ct, t]$ for $|t| < |c|^{-1}$ and "$\gamma$ arbitrary".
  When $|c| < 1$ (such as the linear birth–death orthogonality regime $0 < c < 1$), the bound
  $|t| < |c|^{-1}$ permits $|t| \ge 1$, outside the convergence bidisk $\max\{|ct|, |t|\} < 1$
  of $F_1[\gamma, x+\beta, -x; \gamma+1; ct, t]$ and of the generating series. Moreover,
  $\gamma \in \{0, -1, -2, \dots\}$ introduces division by zero at $n = -\gamma$.
- **Counterexample**: `Papers.arxiv_2306_05371.meixner_weighted_genFun_diverges_counterexample`
  (`Papers/arxiv_2306_05371/AssocMeixnerConv.lean`): at $c = 1/4 \in (0, 1)$, $\beta = 2 > 0$,
  $\gamma = 1 > 0$, $x = -1$, and $t = 2$, we have $|t| = 2 < |c|^{-1} = 4$, yet both the LHS
  series and the RHS Appell $F_1$ double series fail to be `Summable`.
- **Amended theorems**: `Papers.arxiv_2306_05371.hasSum_meixnerPoly_weighted_genFun` and
  `Papers.arxiv_2306_05371.tsum_meixnerPoly_weighted_genFun` (`AssocMeixnerConv.lean`),
  requiring $c \ne 0$, $|t| < 1$, $|c t| < 1$, and $\forall n \in \mathbb{N},\; n + \gamma \ne 0$.

### 3. Second Generating Function of AMPs and Classical Specialization (Theorem 2.1, `(2.19)` and `(2.20)`)

- **Source location**: `main.tex`, lines 352–366 (Theorem 2.1,
  `(2.19)` and `(2.20)`).
- **Note**:
  1. In `(2.19)` (lines 354–357), the stated domain $|t| < \min\{1, c^{-1}\}$ does
     not ensure that the second argument $y = \frac{t(1-c)}{1-ct}$ of
     $F_1[1, \gamma, -x; \gamma+\beta; t, \frac{t(1-c)}{1-ct}]$ satisfies $|y| < 1$ when $c > 1$.
  2. In `(2.20)` (lines 358–365), setting $\gamma = 0$ and replacing $t \mapsto t/c$
     in `(2.19)` produces $\sum_{n=0}^{+\infty} \frac{M_n(x;\beta,c)}{(\beta)_n} t^n$,
     whereas the source omits the $1/(\beta)_n$ factor on the left-hand side, leaving a
     factorially divergent series $\sum_{n=0}^{+\infty} M_n(x;\beta,c) t^n$.
- **Counterexamples**:
  - `Papers.arxiv_2306_05371.assocMeixner_second_genFun_diverges_counterexample`
    (`Papers/arxiv_2306_05371/AssocMeixnerGenFun.lean`): at $c = 3 > 1$, $t = 1/4$, $\beta = 1$,
    $\gamma = 1$, $x = -1$, we have $|t| = 1/4 < \min\{1, 1/3\}$, yet $|t(1-c)/(1-ct)| = 2 > 1$
    and the Appell $F_1$ double series is not `Summable`.
  - `Papers.arxiv_2306_05371.meixner_second_genFun_missing_pochhammer_counterexample`
    (`Papers/arxiv_2306_05371/AssocMeixnerGenFun.lean`): at $\beta = 2$, $c = 1/2$, $x = 0$,
    $t = 1/4$, the repaired series with $1/(\beta)_n$ converges to $4/3$, whereas
    $M_n(0; 2, 1/2) = (n+1)!$ and $\sum_{n=0}^\infty M_n(0; 2, 1/2) (1/4)^n$ is not `Summable`.
- **Amended theorems**:
  - `Papers.arxiv_2306_05371.hasSum_assocMeixnerPoly_second_genFun_appellF1` and
    `Papers.arxiv_2306_05371.tsum_assocMeixnerPoly_second_genFun_appellF1`
    (`AssocMeixnerGenFun.lean`), assuming $c \ne 0$,
    $\forall k \in \mathbb{N},\; \gamma + \beta + k \ne 0$, $|t| < 1$, $|ct| < 1$, and
    $|t(1 - c) / (1 - ct)| < 1$.
  - `Papers.arxiv_2306_05371.hasSum_meixnerPoly_second_genFun` and
    `Papers.arxiv_2306_05371.tsum_meixnerPoly_second_genFun` (`AssocMeixnerGenFun.lean`),
    restoring the $1/(\beta)_n$ factor on the maximal convergence region $|t| < 1$, $|t/c| < 1$,
    and $|t(1 - c) / (c(1 - t))| < 1$.

### 4. Associated Krawtchouk Generating Function and Boundary Formula (Theorem 5.1, `(5.5)`, and `(5.6)`)

- **Source location**: `main.tex`, lines 573–590 (Theorem 5.1,
  `(5.5)`, and `(5.6)`) and line 602.
- **Note**:
  1. Theorem 5.1 states `(5.5)` under $\max\{|t(p-1)/p|, |t/(p(t-1))|\} < 1$,
     omitting the condition $|t| < 1$ (and $\gamma - N + k \ne 0$ for $k \in \mathbb{N}$). Without
     $|t| < 1$, the generating series $\sum_{n=0}^{+\infty} t^n \mathscr{K}_n(x; p, N, \gamma)$
     diverges even inside the global orthogonality regime $p > 1$, $N - \gamma < 0$.
  2. At the boundary $n = N - \gamma = M \in \mathbb{N}$, equation `(5.6)` writes
     an untruncated ${}_3F_2(\gamma - x + k, \gamma - N - 1, \gamma; \gamma - x, \gamma + 1 + k
     \mid 1)$ inside the $k$-th summand rather than truncating the inner $j$-sum at $M - k$.
     Because $\gamma - N - 1 = -M - 1$, the untruncated ${}_3F_2(1)$ runs up to $j = M + 1$
     instead of $j = M - k$ and produces a different value. (In line 602, the classical
     specialization also prints `{}_3F_2` with two upper and one lower parameter as a
     typographical slip for `{}_2F_1`.)
- **Counterexamples**:
  - `Papers.arxiv_2306_05371.not_summable_assocKrawtchoukPoly_genFun_counterexample`
    (`Papers/arxiv_2306_05371/AssociatedKrawtchoukGenFun.lean`): at $p = 3 > 1$, $N = -2$,
    $\gamma = 1$ ($N - \gamma = -3 < 0$, satisfying global Favard positivity), $x = 1$, and
    $t = -5/4$, we have $\max\{|t(p-1)/p|, |t/(p(t-1))|\} = 5/6 < 1$, yet
    $\mathscr{K}_n(1; 3, -2, 1) \ge 1$ for every $n \in \mathbb{N}$ and the series is not
    `Summable`.
  - `Papers.arxiv_2306_05371.assocKrawtchoukPoly_boundary_untruncated3F2_counterexample`
    (`Papers/arxiv_2306_05371/AssociatedKrawtchoukBoundary.lean`): at $p = 1/2 \in (0, 1)$,
    $N = 2$, $\gamma = 1$, $M = N - \gamma = 1$, and $x = 0$, we have
    $\mathscr{K}_1(0; 1/2, 2, 1) = 2$, whereas both the terminating and infinite untruncated
    ${}_3F_2(1)$ formulas evaluate to $1 \ne 2$.
- **Amended theorems**:
  - `Papers.arxiv_2306_05371.hasSum_assocKrawtchoukPoly_genFun_natCast` and
    `Papers.arxiv_2306_05371.hasSum_assocKrawtchoukPoly_genFun_of_abs_lt`
    (`AssociatedKrawtchoukGenFun.lean`), assuming $|t| < 1$, $|t(p - 1)/p| < 1$, and
    $|t| / (|p| (1 - |t|)) < 1$ (or $|t / (p(t - 1))| < 1$ for $x = j \in \mathbb{N}$ or
    $0 \le t < 1$).
  - `Papers.arxiv_2306_05371.eval_assocKrawtchoukPoly_add_natCast_eq_sum_truncated3F2`
    (`AssociatedKrawtchoukBoundary.lean`), with the inner sum truncated to
    `j ∈ Finset.range (M - k + 1)`, and
    `Papers.arxiv_2306_05371.sum_krawtchoukPoly_eq_taylorPartialSum` using
    `ordinaryHypergeometric` (${}_2F_1$).

### 5. Euler Integral Representation of the First AMP Generating Function (`(1.3)`)

- **Source location**: `main.tex`, lines 86–89 (`(1.3)`).
- **Note**: Equation `(1.3)` states the Ismail–Letessier–Valent Euler integral
  representation under $\gamma \ge 0$ (together with $\beta > 0$, $c \ne 1$). At $\gamma = 0$,
  the integrand $u^{\gamma - 1} (1 - c t u)^{x + \beta - 1} (1 - t u)^{-x - 1}$ has a
  non-integrable $u^{-1}$ singularity on $(0, 1]$ (`¬ IntervalIntegrable` on `0..1`), so the
  Euler integral converges only for $\gamma > 0$, whereas $\gamma = 0$ is covered directly by the
  Appell $F_1$ formula `(2.14)` (`hasSum_assocMeixnerPoly_genFun_appellF1`, where
  $F_1[0, \dots] = 1$) and arises as the $\gamma \to 0^+$ limit of `(1.3)`.
- **Counterexample**:
  `Papers.arxiv_2306_05371.assocMeixner_genFun_integral_zero_gamma_counterexample`
  (`Papers/arxiv_2306_05371/AssocMeixnerGenFun.lean`): at $\gamma = 0$, $\beta = 1$, $c = 1/2$,
  $x = 0$, $t = 1/2$, all stated conditions $0 < \beta$, $0 \le \gamma$, $c \ne 1$, $|t| < 1$, and
  $|c t| < 1$ hold, yet the integrand is not `IntervalIntegrable` on `0..1` (so the totalized RHS
  vanishes) while the generating series converges to $4/3$.
- **Amended theorems**:
  `Papers.arxiv_2306_05371.hasSum_assocMeixnerPoly_genFun_integral`,
  `Papers.arxiv_2306_05371.tsum_assocMeixnerPoly_genFun_integral`, and
  `Papers.arxiv_2306_05371.tendsto_assocMeixnerPoly_genFun_integral_zero`
  (`AssocMeixnerGenFun.lean`), establishing the Euler integral identity for $0 < \gamma$ and its
  $\gamma \to 0^+$ limit $(1 - c t)^{-\beta - x} (1 - t)^x$.

## Source & Attribution

- **Title**: *New results on the associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials*
- **Author(s)**: Khalid Ahbli
- **Copyright**: Copyright © 2023 Khalid Ahbli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05371 (`arXiv:2306.05371v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every compiled mathematical statement and proof in
  `main.tex` (Sections 1–5 and Section 7), including:
  - General three-term recurrence polynomials `threeTermPoly` and Favard positivity
    `SatisfiesFavardPositivity` (`(1.1)`–`(1.2)`).
  - Associated Meixner polynomials `assocMeixnerPoly` ($\mathscr{M}_n(x; \beta, c, \gamma)$):
    three-term recurrence (`(2.1)`), connection with associated Meixner–Pollaczek
    polynomials (`(2.3)`–`(2.4)`), terminating ${}_4F_3(1)$ representations
    (Proposition 2.1, `(2.5)` and `(2.6)`), classical Meixner
    specializations ($\gamma = 0$ and $\gamma + \beta = 1$), finite ${}_4F_3(1)$ / ${}_3F_2(1)$
    sum identities (Corollary 2.1, `(2.10)`, `(2.11)`), quadratic
    ${}_2F_1$ cross-product formula (Remark 2.1, `(2.13)`), Appell $F_1$ and
    Ismail–Letessier–Valent integral generating functions (`(2.14)`,
    `(1.3)`), bilinear convolution identity and weighted Meixner generating
    function (Proposition 2.2, `(2.18)`), and second Appell $F_1$ generating function
    (Theorem 2.1, `(2.19)`, `(2.20)`).
  - Associated Charlier polynomials `assocCharlierPoly` ($\mathscr{C}_n(x; a, \gamma)$):
    three-term recurrence (`(3.1)`), bridge to `Polynomial.charlierPoly`, limit
    transition from AMPs (`(3.2)`), two terminating ${}_3F_2(1)$ representations
    (`(3.4)`, `(3.6)`), Humbert $\Phi_1$ generating function (Proposition 3.1,
    `(3.7)`, `(3.8)`), first-order linear ODEs (`(3.9)`),
    Euler integral representation (`(3.12)`), bilinear convolution identity, and
    weighted Charlier generating function (Corollary 3.1, `(3.14)`).
  - Associated Laguerre polynomials `assocLaguerrePoly` ($\mathscr{L}_n^{(\alpha)}(x; \gamma)$):
    three-term recurrence (`(4.1)`), bridge to `Polynomial.genLaguerre`, limit
    transitions from AMPs (`(4.2)`) and associated Meixner–Pollaczek polynomials
    (Remark 4.1), two terminating ${}_3F_2(1)$ representations (`(4.3)` and Rahman's
    form), Humbert $\Phi_1$ generating function (Proposition 4.1, `(4.5)`,
    `(4.6)`), Askey–Wimp bilinear convolution formula, and weighted Laguerre generating
    function including $\gamma = \alpha$ (Corollary 4.1, `(4.7)`).
  - Associated Krawtchouk polynomials `assocKrawtchoukPoly` ($\mathscr{K}_n(x; p, N, \gamma)$):
    three-term recurrence (`(5.1)`), orthogonality regimes `(i)`–`(iii)`, connection to
    AMPs (`(5.2)`) and bridges to `Krawtchouk.coeff` and `TauCeti.krawtchouk`, two
    terminating ${}_4F_3(1)$ representations (`(5.3)`, `(5.4)`), Appell
    $F_1$ generating function (Theorem 5.1, `(5.5)`), boundary continuity and truncated
    ${}_3F_2(1)$ representation at $n = N - \gamma = M \in \mathbb{N}$ (`(5.6)`), and
    degree-$M$ Taylor partial-sum generating functions (`(5.8)` and the classical
    Krawtchouk specialization).
- **Statement Discrepancies**: Five domain/truncation/normalization discrepancies in
  `arXiv:2306.05371v1` are documented with compiling counterexamples and amended theorems in
  `## Formalization Notes`.

## Module Map

| File | Summary |
|:--- |:--- |
| [`RecurrencePolys.lean`](Papers/arxiv_2306_05371/RecurrencePolys.lean) | Three-term recurrence polynomials, Favard positivity, associated families, and classical bridges |
| [`BivariateHypergeom.lean`](Papers/arxiv_2306_05371/BivariateHypergeom.lean) | Pochhammer lemmas, Hall–Thomae ${}_3F_2(1)$ identities, Appell $F_1$, Humbert $\Phi_1$, and Taylor partial sums |
| [`AssocMeixnerRep.lean`](Papers/arxiv_2306_05371/AssocMeixnerRep.lean) | Terminating ${}_4F_3(1)$ representations of $\mathscr{M}_n(x; \beta, c, \gamma)$ and classical cases |
| [`AssocMeixnerQuad.lean`](Papers/arxiv_2306_05371/AssocMeixnerQuad.lean) | Quadratic ${}_2F_1$ formula (`(2.13)`), finite ${}_4F_3(1)$ sum (`(2.10)`), and counterexamples |
| [`AssocMeixnerGenFun.lean`](Papers/arxiv_2306_05371/AssocMeixnerGenFun.lean) | Appell $F_1$ and integral generating functions of AMPs (`(2.14)`, `(1.3)`, `(2.19)`) |
| [`AssocMeixnerConv.lean`](Papers/arxiv_2306_05371/AssocMeixnerConv.lean) | Bilinear Meixner convolution and weighted Meixner generating function (`(2.18)`) |
| [`AssociatedCharlierRep.lean`](Papers/arxiv_2306_05371/AssociatedCharlierRep.lean) | AMP-to-ACP limit transition (`(3.2)`) and two ${}_3F_2(1)$ formulas (`(3.4)`, `(3.6)`) |
| [`AssociatedCharlierGenFun.lean`](Papers/arxiv_2306_05371/AssociatedCharlierGenFun.lean) | Humbert $\Phi_1$ generating function, linear ODEs, Euler integral, and weighted Charlier convolution |
| [`AssociatedLaguerreRep.lean`](Papers/arxiv_2306_05371/AssociatedLaguerreRep.lean) | AMP/AMPP limit transitions (`(4.2)`) and two ${}_3F_2(1)$ formulas (`(4.3)`) |
| [`AssociatedLaguerreGenFun.lean`](Papers/arxiv_2306_05371/AssociatedLaguerreGenFun.lean) | Humbert $\Phi_1$ generating function (`(4.5)`), weighted Laguerre series, and Askey–Wimp convolution |
| [`AssociatedKrawtchoukRep.lean`](Papers/arxiv_2306_05371/AssociatedKrawtchoukRep.lean) | Terminating ${}_4F_3(1)$ representations of $\mathscr{K}_n(x; p, N, \gamma)$ (`(5.3)`, `(5.4)`) |
| [`AssociatedKrawtchoukGenFun.lean`](Papers/arxiv_2306_05371/AssociatedKrawtchoukGenFun.lean) | Appell $F_1$ generating function of AKPs (`(5.5)`) and divergence counterexample |
| [`AssociatedKrawtchoukBoundary.lean`](Papers/arxiv_2306_05371/AssociatedKrawtchoukBoundary.lean) | Boundary $n = N - \gamma$ continuity, truncated ${}_3F_2(1)$ (`(5.6)`), Taylor partial sums (`(5.8)`), and benchmarks |
