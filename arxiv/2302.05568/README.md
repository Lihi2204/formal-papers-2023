# Formalization of `arXiv:2302.05568v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of David J. Santana and Luis Rincón, *"Ruin probabilities as recurrence sequences in a discrete-time risk process"* (`arXiv:2302.05568v1`).

## Formalization Notes

The notes below record the mathematical discrepancies observed while formalizing the compiled text of David J. Santana and Luis Rincón, *"Ruin probabilities as recurrence sequences in a discrete-time risk process"* (`arXiv:2302.05568v1`, `Articulo-6.tex`).

1. **Section 2, Gambler's ruin example (b), player's ruin recurrence equation (`Articulo-6.tex` lines 579–582 of `arXiv:2302.05568v1`)**:
   - **Note**: For the gambler's ruin distribution ($f(0) = p$, $f(1) = 0$, $f(2) = q = 1 - p$, $p > 1/2$), the displayed recurrence equation states
     $$\psi(u) = \psi(u+1)f(0) + \psi(u-1)f(2) \quad \text{for } u \ge 1.$$
     Under the paper's Gerber–Dickson ruin model ($\psi(0) = \mu_Y = 2q$ whereas $\psi(k) = (q/p)^k$ for $k \ge 1$), the equation fails at $u = 1$ for every $p \in (1/2, 1)$ because
     $$\psi(1) - \bigl(\psi(2)f(0) + \psi(0)f(2)\bigr) = \frac{q}{p} - \left(\frac{q^2}{p} + 2q^2\right) = q(2p - 1) > 0.$$
     (The subsequent generating-function equation sums only from $u = 2$.)
   - **Lean counterexample**: `Papers.arxiv_2302_05568.erratum_gamblerRuin_rec_one_counterexample` in [`Examples.lean`](Papers/arxiv_2302_05568/Examples.lean) proves on `gamblerMeasure (3 / 4)` that $\psi(1) = 1/3 \ne 5/24 = \psi(2)f(0) + \psi(0)f(2)$.
   - **Formalization**: `Papers.arxiv_2302_05568.gamblerRuin_rec_of_two_le` in [`Examples.lean`](Papers/arxiv_2302_05568/Examples.lean) establishes $\psi(u) = \psi(u+1)f(0) + \psi(u-1)f(2)$ on the exact domain $u \ge 2$.

2. **Section 3.1, Items 3 and 4, reduced polynomial $q(y)$ and Hirst–Macey root bound (`Articulo-6.tex` lines 640, 642, 652, 656 of `arXiv:2302.05568v1`)**:
   - **Note**: The displayed reduced polynomial $q(y)$ prints
     $$q(y) = y^{m-1} - \sum_{k=1}^{m-1} \frac{\overline{F}(y)}{f(0)} y^{m-k-1},$$
     evaluating the tail function $\overline{F}$ at the polynomial indeterminate $y$ rather than at the summation index $k$; the surrounding prose (line 642) and Hirst–Macey root bound (line 652) likewise print $\overline{F}(y)/f(0)$, and line 656 prints upper limit $m$ instead of $m - 1$ (where $\overline{F}(m) = 0$). Section 3.2 (line 695) prints the intended coefficient $\overline{F}(k)/f(0)$.
   - **Lean counterexample**: `Papers.arxiv_2302_05568.erratum_ruinReducedPoly_typo_counterexample` in [`Examples.lean`](Papers/arxiv_2302_05568/Examples.lean) evaluates the printed expressions on `ex1Measure` ($m = 2$, $f = (1/2, 1/4, 1/4)$), showing $(2 - 1) q_{\mathrm{printed}}(2) = 2 \ne 3/2 = p(2)$ and $\sum_{k=1}^{2} \overline{F}(0)/f(0) = 2 \not< 1$.
   - **Formalization**: Formalized in [`CharPoly.lean`](Papers/arxiv_2302_05568/CharPoly.lean) (`Papers.arxiv_2302_05568.ruinReducedPoly`) and [`MainTheorem.lean`](Papers/arxiv_2302_05568/MainTheorem.lean) with $\beta_k = \overline{F}(k)/f(0)$, restoring the exact factorization $(y - 1) q(y) = p(y)$ (`X_sub_one_mul_ruinReducedPoly_claim`) and the Hirst–Macey bound (`norm_le_max_one_sum_of_isRoot_ruinReducedPoly`).

3. **Section 4, $(a, b, 0)$-class approximation example (`Articulo-6.tex` lines 777–788 of `arXiv:2302.05568v1`)**:
   - **Note**: For claims in the $(a, b, 0)$ class ($f(y) = (a + b/y) f(y-1)$ for $y \ge 1$), the text states $f(0) = (1 - a)^{(a+b)/a}$, $f(1) = (a+b)(1 - a)^{(a+b)/a}$, and $E(Y) = (a+b)/(1 - a)$ *"for $a \ne 1$"*, omitting the exclusion $a \ne 0$. When $a = 0$ and $b = \lambda > 0$ (the $\mathrm{Poisson}(\lambda)$ member of the $(a, b, 0)$ class), $(a + b)/a$ divides by zero (undefined in standard real arithmetic, and evaluating to $(1 - 0)^0 = 1 \ne e^{-\lambda} = f(0)$ under totalized division).
   - **Lean counterexample**: `Papers.arxiv_2302_05568.erratum_panjer_zero_counterexample` in [`Examples.lean`](Papers/arxiv_2302_05568/Examples.lean) verifies that `poissonMeasure (1/2)` satisfies `IsPanjerABZero (poissonMeasure (1/2)) 0 (1/2)` with $a = 0 \ne 1$, while $(1 - a)^{(a+b)/a} \ne e^{-1/2} = \mathrm{claimPmf}(\mu, 0)$.
   - **Formalization**: `Papers.arxiv_2302_05568.claimMean_of_isPanjerABZero` and `Papers.arxiv_2302_05568.ruinApproxTwo_panjerABZero` in [`Examples.lean`](Papers/arxiv_2302_05568/Examples.lean) require $a \ne 0$ (along with $a < 1$ and $0 < a + b$), while `Papers.arxiv_2302_05568.ruinApproxTwo_poisson` handles $a = 0$ separately and `Papers.arxiv_2302_05568.tendsto_panjer_f0_zero` proves $\lim_{a \to 0} (1 - a)^{(a+b)/a} = e^{-b}$.

4. **Section 5, Numerical Example 5 (`Articulo-6.tex` lines 1221–1225 and 1246–1249 of `arXiv:2302.05568v1`)**:
   - **Note**: The printed rational weight at $y = 5$ is $f(5) = 4462 / 3813049$. With this value, the nine weights $f(0),\dots,f(8)$ sum to
     $$\frac{149997660553207}{149997660553216} = 1 - \frac{9}{149997660553216} \ne 1,$$
     so they do not form a probability mass function, and the resulting characteristic polynomial $p(y)$ does not have $1$ (or $1/2$, $-1/7$, $1/28 \pm i/8$) as an exact root: $p(1) = -9 / 74998830276608 \ne 0$. In addition, Figure 1 (lines 1246–1249) swaps the row order of $(b_{k,1}, b_{k,2})$ for the multiplicity-$2$ conjugate roots $z_4, z_5 = 1/28 \pm i/8$ relative to the general solution formula for $\psi(u)$ (printing the $u^1$ coefficients $0.01243 \mp 0.00945i$ above the $u^0$ coefficients $0.05033 \mp 0.03952i$).
   - **Lean counterexample**: `Papers.arxiv_2302_05568.erratum_example5_printed_sum_ne_one` and `Papers.arxiv_2302_05568.erratum_example5_printed_eval_one_ne_zero` in [`Examples.lean`](Papers/arxiv_2302_05568/Examples.lean).
   - **Formalization**: Replacing the printed $f(5)$ by the exact rational $f(5) = 46033 / 39337984$ (which differs from $4462 / 3813049$ by $9 / 149997660553216 \approx 6.00 \times 10^{-14}$) yields a valid probability distribution on $\{0,\dots,8\}$ with $\sum_{k=0}^8 f(k) = 1$, mean $\mu_Y = 21326919 / 30118144 \approx 0.70810867$, and the exact characteristic polynomial factorization
     $$p(y) = (y - 1)\left(y - \frac{1}{2}\right)\left(y + \frac{1}{7}\right)^2\left(\left(y - \frac{1}{28}\right)^2 + \frac{1}{64}\right)^2$$
     matching Figure 1 of Example 5 (`Papers.arxiv_2302_05568.ex5_charPoly_factor` and `Papers.arxiv_2302_05568.ex5_charPoly_factor_complex` in [`Examples.lean`](Papers/arxiv_2302_05568/Examples.lean)).

## Source & Attribution

- **Title**: *Ruin probabilities as recurrence sequences in a discrete-time risk process*
- **Authors**: David J. Santana, Luis Rincón
- **Source**: [`arXiv:2302.05568v1`](https://arxiv.org/abs/2302.05568v1) (`math.PR`, 2023-02-10; LaTeX source `Articulo-6.tex`)
- **Copyright**: Copyright © 2023 David J. Santana and Luis Rincón, retained under the source license.
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [summary](https://creativecommons.org/licenses/by/4.0/) and [legal code](https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see Section 5 of CC BY 4.0).
- **Adaptation notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint. No endorsement by the original authors is implied.

## Scope

This formalization covers all definitions, theorems, root-location arguments, approximations, and worked analytical/distributional examples in the compiled text of `arXiv:2302.05568v1`, together with the exact distributions, means, characteristic polynomial factorizations, $\psi(1)$ and $\psi(2)$ formulas/bounds, and positive/negative real root localizations of Numerical Examples 1–5 (Section 5). The rounded floating-point R numerical tables in Section 5 Figures 1–2 (numerical $b_{k,j}$ values, complex roots in Examples 2–3, and rounded $\psi(u), \hat{\psi}_1(u), \hat{\psi}_2(u)$ rows for $u \ge 4$) are not individually tabulated in Lean, as the general unique confluent Vandermonde representation (`gerberDickson_main_theorem`) and exact polynomial equations determine them analytically. Every declaration is proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no external theorem pillars.

Four statement discrepancies present in the compiled preprint (`arXiv:2302.05568v1`)—the $u = 1$ index bound in the gambler's ruin recurrence of Section 2, the summation-index typo $\overline{F}(y)/f(0)$ in Section 3.1, the omitted $a \ne 0$ restriction in the $(a,b,0)$ parameter formulas of Section 4, and the rounded rational weight $f(5) = 4462/3813049$ (plus swapped $(b_{k,1}, b_{k,2})$ rows for $z_4, z_5$ in Figure 1) in Example 5—are documented with formal Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Source section | Contents | Lean module |
|:--- |:--- |:--- |
| Section 1 (Gerber–Dickson risk process) | Gerber–Dickson risk process, ruin time $\tau$, ruin probability $\psi(u)$, law-invariance, claim PMF/CDF/tail/mean, $f(0) > 0$ under $\mu_Y < 1$ | [`GerberDickson.lean`](Papers/arxiv_2302_05568/GerberDickson.lean) |
| Section 1 (Compound binomial risk process) | Law equivalence (`IdentDistrib`) between the Gerber–Dickson process ($Y_j = R_j X_j$) and the compound binomial process | [`CompoundBinomial.lean`](Papers/arxiv_2302_05568/CompoundBinomial.lean) |
| Sections 2 & 4 (Recursive equations and $\psi(1), \psi(2)$ formulas) | First-step equation, $\psi(u) \to 0$ via SLLN, second recursive equation, $\psi(0) = \mu_Y$, explicit $\psi(1)$ and $\psi(2)$, $0 < \psi(u) < 1$ | [`GerberDickson.lean`](Papers/arxiv_2302_05568/GerberDickson.lean) |
| Section 2 (Initial matrix system, $\alpha_k$ coefficients, and order-$m$ recurrence) | Order-$m$ recurrence coefficients $\alpha_k$, invertible lower-triangular Toeplitz system of determinant $f(0)^m$, linear recurrences | [`Recurrence.lean`](Papers/arxiv_2302_05568/Recurrence.lean) |
| Sections 2 & 3.1 (Characteristic polynomial, Vandermonde system, and reduced polynomial $q$) | Characteristic/reduced polynomials, $(y-1)q(y) = p(y)$, Descartes' rule of signs, Cauchy & Hirst–Macey root bounds, confluent & shifted Vandermonde bijectivity, $b_1 = 0$, conjugate symmetry, odd-degree negative root | [`CharPoly.lean`](Papers/arxiv_2302_05568/CharPoly.lean) |
| Sections 2, 3.1, 3.2, 4 (Theorem 2.1, simple-roots case, and Corollaries 4.1–4.2) | Main theorem for general i.i.d. processes, simple-roots closed form, reduced order-$(m-1)$ recurrence equivalence, approximations $\hat{\psi}_1$ and $\hat{\psi}_2$, asymptotic convergence $\psi(u)/z_2^u \to b_2 \ge 0$ | [`MainTheorem.lean`](Papers/arxiv_2302_05568/MainTheorem.lean) |
| Sections 2, 4, 5 (Gambler's ruin, geometric and $(a,b,0)$ examples, and Numerical Examples 1–5) | Gambler's ruin (recurrence & generating function), geometric exact formula, $(a,b,0)$-class formulas & $a \to 0$ Poisson limit, Numerical Examples 1–5, and formalization notes counterexamples | [`Examples.lean`](Papers/arxiv_2302_05568/Examples.lean) |
