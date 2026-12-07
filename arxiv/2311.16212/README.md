# Lebesgue's Test for General Dirichlet's Integrals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of N. Areshidze, *Lebesgue's test for general Dirichlet's integrals* (`arXiv:2311.16212v1`).

## Formalization Notes

All mathematical results in N. Areshidze, *Lebesgue's test for general Dirichlet's integrals* (`arXiv:2311.16212v1`), hold as stated; no substantive mathematical discrepancies were found. The following minor notational and generality notes apply to the formalization:

1. **Minor Typographical Notations in `arXiv:2311.16212v1`**:
   - In the definition of $S_n^l(x; f)$ (`main.tex:81`), the constant term is written $\frac{a_0}{2}$ as shorthand for $\frac{a_0^l}{2}$; `Papers.arxiv_2311_16212.scaledFourierPartialSum` uses `scaledCosCoeff f l 0 / 2`.
   - In the conclusion of the main theorem (`main.tex:137`), the pointwise limit at $x_0 \in [a, b]$ is written "$S_n^l(x; f)$ converges to $f(x_0)$"; `Papers.arxiv_2311_16212.tendsto_scaledFourierPartialSum_of_lebesgueTest` evaluates the partial sum at $x_0$, proving `scaledFourierPartialSum f p.2 p.1 x₀ → f x₀`.

2. **Strengthened Uniform Hypotheses**:
   - In `main.tex:93` (uniform form of Eq. (2)) and `main.tex:137-138` (uniform convergence on $[a, b]$), the source includes the hypothesis that $f \in E$ is bounded on $[a, b]$. Both `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_sub_integral` and `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest` hold without assuming boundedness of $f$ on $[a, b]$ (and `Papers.arxiv_2311_16212.isBounded_image_Icc_of_tendstoUniformlyOn_div` shows that boundedness on $[a, b]$ already follows from uniform large-$h$ decay of $\Phi_x(h) / h$).

## Source & Attribution

- **Title**: *Lebesgue's test for general Dirichlet's integrals*
- **Author(s)**: N. Areshidze
- **Copyright**: Copyright © 2023 N. Areshidze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.16212 (`arXiv:2311.16212v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate inequalities, integration-by-parts identities, convergence theorems, remarks, and concrete non-degenerate benchmark examples from `arXiv:2311.16212v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the namespace `Papers.arxiv_2311_16212`:

1. **Taberski's Class $E$ and Scaled Fourier Sums (`Papers/arxiv_2311_16212/Defs.lean`)**:
   - `IsTaberskiClassE`: locally Lebesgue-integrable functions $f : \mathbb{R} \to \mathbb{R}$ satisfying $\lim_{T \to +\infty} T^{-1} \int_T^{T+c} |f(t)|\,dt = 0$ and $\lim_{T \to +\infty} T^{-1} \int_{-T-c}^{-T} |f(t)|\,dt = 0$ for every $c > 0$.
   - Closure under linear combinations (`IsTaberskiClassE.add`, `IsTaberskiClassE.sub`, `IsTaberskiClassE.neg`, `IsTaberskiClassE.const_mul`), inclusion of $L^1(\mathbb{R})$, bounded locally integrable functions, and locally integrable periodic functions (`IsTaberskiClassE.of_periodic`, `isTaberskiClassE_cos`, `isTaberskiClassE_sin`).
   - Scaled Fourier coefficients `scaledCosCoeff`, `scaledSinCoeff`, partial sums `scaledFourierPartialSum`, symmetric second difference `symmetricSecondDiff`, integrated modulus `symmetricSecondDiffIntegral`, scaled Dirichlet kernel `scaledDirichletKernel`, decomposition integrals `dirichletSinIntegral` and `dirichletCosIntegral`, and the joint limit filter `dirichletJointFilter` ($n \to +\infty$, $l \to +\infty$, $l / n \to 0$).
   - Uniform small-$h$ decay $\Phi_x(h) / h \to 0$ on compact subintervals $[a, b] \subset (a', b')$ of continuity (`tendstoUniformlyOn_symmetricSecondDiffIntegral_div_of_continuousOn`).

2. **Taberski's Asymptotic Formula (`Papers/arxiv_2311_16212/TaberskiAsymptotic.lean`)**:
   - Integral representation $S_n^l(x; f) = l^{-1} \int_{-l}^l f(t) D_n^l(t - x)\,dt$ (`scaledFourierPartialSum_eq_mul_inv_integral`) and reduction to $l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt - f(x)$ (`mul_inv_integral_symmetricSecondDiff_mul_scaledDirichletKernel`).
   - Uniform annular kernel bound $|D_n^l(u)| \le 1$ on $|u| \in [l/2, 3l/2]$ (`abs_scaledDirichletKernel_le_one_of_mem_Icc`) and Taberski's asymptotic formula $S_n^l(x; f) - f(x) - l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt \to 0$ as $l \to +\infty$, proved uniformly in $(x, n) \in [a, b] \times \mathbb{N}$ for every $f \in E$ (`tendstoUniformlyOn_scaledFourierPartialSum_sub_integral`).

3. **Kernel Estimates and Integration by Parts (`Papers/arxiv_2311_16212/KernelEstimates.lean`)**:
   - Pointwise cotangent-sine bounds `abs_half_mul_cot_mul_sin_le` and `abs_dirichletCotTerm_mul_sin_le`.
   - Quantitative upper bound `abs_mul_inv_integral_scaledDirichletKernel_le` for $\bigl|l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt\bigr|$.
   - Local boundedness `isBounded_image_Icc_of_tendstoUniformlyOn_div` on $[a, b]$ deduced from uniform large-$h$ decay of $\Phi_x(h) / h$.
   - Lebesgue integration by parts `eta_mul_integral_abs_symmetricSecondDiff_div_sq` for $\eta \int_\eta^l |\phi_{x_0}(t)| t^{-2}\,dt$.

4. **Pointwise and Uniform Lebesgue Convergence Tests (`Papers/arxiv_2311_16212/LebesgueTest.lean`)**:
   - Pointwise convergence $S_n^l(x_0; f) \to f(x_0)$ (`tendsto_scaledFourierPartialSum_of_lebesgueTest` and general-filter `tendsto_scaledFourierPartialSum_of_lebesgueTest_filter`).
   - Uniform convergence $S_n^l(x; f) \to f(x)$ on $[a, b]$ (`tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest` and `tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest_filter`).
   - Local-continuity specialization `tendstoUniformlyOn_scaledFourierPartialSum_of_continuousOn`.

5. **Non-Degenerate Benchmark Functions (`Papers/arxiv_2311_16212/Witnesses.lean`)**:
   - Pointwise convergence verified for the non-constant, non-periodic smooth function `rationalBell` ($t \mapsto 1 + t^2 / (1 + t^2)^2$) at $x_0 = 0$ (`tendsto_scaledFourierPartialSum_rationalBell`).
   - Uniform convergence on $[-1, 1]$ verified for the non-constant, non-periodic compactly supported $C^1$ bump `shiftedQuarticBump` (`tendstoUniformlyOn_scaledFourierPartialSum_shiftedQuarticBump`).
