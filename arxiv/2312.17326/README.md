# Formalization of `arXiv:2312.17326`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. A. Kon'kov and A. E. Shishkov, *"On a Dini type blow-up condition for nonlinear higher order differential inequalities"* (`arXiv:2312.17326v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: A. A. Kon'kov, A. E. Shishkov, *"On a Dini type blow-up condition for nonlinear higher order differential inequalities"*, `arXiv:2312.17326v1`.

### 1. Convexity Hypothesis in Example 2.2 for $\mu > 0$

- **Location in source**: Section 2, Example 2.2, equation (2.5).
- **Issue**: Example 2.2 applies Theorem 2.1 directly to the nonlinearity
  $$g(\zeta) = c_0 \zeta^{n/(n-m)} \log^\mu\left(e + \frac{1}{\zeta}\right) \quad (\zeta > 0), \qquad g(0) = 0,$$
  for all $\mu \ge -1$ (with $n > m \ge 1$ and $c_0 > 0$). Under the standing assumptions of Theorem 2.1, $g$ must be convex on $[0, \infty)$. While $g$ is indeed convex on $[0, \infty)$ for $-1 \le \mu \le 0$ (`Papers.arxiv_2312_17326.admissibleNonlinearity_criticalLogNonlinearity_of_mem_Icc`), $g$ need not be convex on $[0, \infty)$ when $\mu > 0$.
- **Counterexample**: For $n = 21$, $m = 1$, $c_0 = 1$, and $\mu = 1$ (so $n/(n-m) = 21/20$), Jensen's midpoint inequality fails on $[0, \infty)$ at $x = 1/2$ and $y = 3/2$:
  $$g(1) = \log(e + 1) > \frac{1}{2}\left(g\left(\frac{1}{2}\right) + g\left(\frac{3}{2}\right)\right).$$
  This is formalized and proved in `Papers.arxiv_2312_17326.not_convexOn_criticalLogNonlinearity_witness` (`Papers/arxiv_2312_17326/Examples.lean`).
- **Resolution**: The conclusion of Example 2.2 holds unconditionally for all $\mu \ge -1$. For $-1 \le \mu \le 0$, Theorem 2.1 applies directly to $g$. For $\mu > 0$, since $\log(e + 1/\zeta) > 1$ for all $\zeta > 0$, we have $g(|u|) \ge c_0 |u|^{n/(n-m)}$ pointwise, so any global weak solution of equation (2.5) is also a global weak solution of the critical power-law inequality (2.3) with $\lambda = n/(n-m)$ (`Papers.arxiv_2312_17326.isGlobalWeakSolution_power_of_criticalLog`), to which Example 2.1 applies (`Papers.arxiv_2312_17326.example_2_2` in `Papers/arxiv_2312_17326/MainTheorem.lean`).

## Source & Attribution

- **Title**: *On a Dini type blow-up condition for nonlinear higher order differential inequalities*
- **Author(s)**: A. A. Kon'kov, A. E. Shishkov
- **Copyright**: Copyright © 2023 A. A. Kon'kov, A. E. Shishkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.17326 (`arXiv:2312.17326v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper establishes a sharp Dini-type blow-up condition for global weak solutions $u \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$ of the nonlinear higher-order differential inequality (1.1),
$$\sum_{|\alpha| = m} \partial^\alpha a_\alpha(x, u) \ge g(|u|) \quad \text{in } \mathbb{R}^n,$$
where $n, m \ge 1$, the Carathéodory coefficients $a_\alpha$ satisfy $|a_\alpha(x, \zeta)| \le A|\zeta|$, and $g : [0, \infty) \to \mathbb{R}$ is non-decreasing, convex, continuous, and positive on $(0, \infty)$. Under the upper Keller–Osserman integral condition (2.1),
$$\int_1^\infty g^{-1/m}(\zeta) \zeta^{1/m - 1} \, d\zeta < \infty,$$
and (for $n > m$) the lower Dini-type divergence condition (2.2),
$$\int_0^1 \frac{g(r)}{r^{1 + n/(n-m)}} \, dr = \infty,$$
every global weak solution satisfies $u = 0$ almost everywhere on $\mathbb{R}^n$.

All numbered results of the paper (`Theorem 2.1`, `Remark 2.1`, `Example 2.1`, `Example 2.2`, `Theorem 3.1`, `Lemma 3.1`, and `Lemma 3.2`) are formalized with complete proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2312_17326/Defs.lean`](Papers/arxiv_2312_17326/Defs.lean): Definitions of Carathéodory functions (`IsCaratheodory`), linear growth bounds (`HasLinearGrowthBound`), admissible absorption nonlinearities (`AdmissibleNonlinearity`), global weak solutions (`IsGlobalWeakSolution`), trivial solutions (`IsTrivialSolution`), upper and lower Dini-type integral conditions (`DiniUpperCondition`, `DiniLowerBlowupCondition`), ball energy (`ballEnergy`), scaling ratio (`auxRatio`), dyadic lower envelope (`lowerEnvelopeRatio`), and descent index set (`descentIndices`).
- [`Papers/arxiv_2312_17326/TestFunctionEstimate.lean`](Papers/arxiv_2312_17326/TestFunctionEstimate.lean): Explicit smooth radial cutoff construction $\eta_0((\|x\|^2 - r_1^2)/(r_2^2 - r_1^2))$ and proof of `lemma_3_1` (Lemma 3.1).
- [`Papers/arxiv_2312_17326/KellerOssermanDecay.lean`](Papers/arxiv_2312_17326/KellerOssermanDecay.lean): Measure-theoretic shell averages, Jensen's inequality on balls and annuli, dyadic energy increment bound (`lemma_3_2_of_shell_estimate`), large-radius $L^1$ mean decay (`theorem_3_1_of_shell_estimate`), and the $n \le m$ case (`remark_2_1_of_shell_estimate`).
- [`Papers/arxiv_2312_17326/Examples.lean`](Papers/arxiv_2312_17326/Examples.lean): Verification of the admissibility and Dini conditions for power-law nonlinearities (`example_2_1_of_blowup`) and critical-exponent logarithmic nonlinearities (`example_2_2_of_blowup`), together with a convexity counterexample (`not_convexOn_criticalLogNonlinearity_witness`) for $\mu > 0$.
- [`Papers/arxiv_2312_17326/MainTheorem.lean`](Papers/arxiv_2312_17326/MainTheorem.lean): Unconditional proofs of `lemma_3_2` (Lemma 3.2), `theorem_3_1` (Theorem 3.1), `remark_2_1` (Remark 2.1), the main blow-up theorem `theorem_2_1` (Theorem 2.1), `example_2_1` (Example 2.1), `example_2_2` (Example 2.2), and non-vacuity witnesses (`nonVacuity_theorem_2_1_zero_solution`, `nonVacuity_const_one_not_trivial`).
- `## Formalization Notes`: Mathematical note on the convexity hypothesis in `Example 2.2` for $\mu > 0$.
