# On Euler's Solution of the Simple Difference Equation (`arXiv:2308.16312v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Aycock, *"On Euler's Solution of the simple Difference Equation"* (`arXiv:2308.16312v1`, *Euleriana* 3(2), pp. 136–146, 2023).

## Source & Attribution

- **Title**: *On Euler's Solution of the simple Difference Equation*
- **Author(s)**: Alexander Aycock
- **Copyright**: Copyright © 2023 Alexander Aycock (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.16312 (`arXiv:2308.16312v1`); DOI: https://doi.org/10.56031/2693-9908.1058; Euleriana: 3(2), pp.136-146 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate calculations, and main theorems of `arXiv:2308.16312v1` (Sections 2–4) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-order constant-coefficient ODE kernels & characteristic zeros (Section 2)**: `diffOp`, `simpleRootKernel`, `diffOp_simpleRootKernel`, `diffOp_sum_simpleRootKernel`, `forwardDiff`, and `expSubOne_zeros_simple` ($z = 2\pi i k$ for $k \in \mathbb{Z}$ as simple roots of $e^z - 1$).
2. **Linear test case, partial fractions, Laurent remainder & iterated integrals (Subsections 3.1–3.3)**: explicit evaluation of Euler's uncorrected candidate for $g(x) = x$ (`forwardDiff_eulerLinearCandidate`, differing from $x$ by $1/2$), the partial-fraction expansion of $(e^z - 1)^{-1}$ (`hasSum_inv_exp_sub_one`), Laurent-series identification of the constant term $-1/2$ (`laurent_remainder_eq_neg_half`), and the Cauchy $n$-fold iterated integral identity (`iteratedIntegral_succ_eq_cauchy`, `hasSum_resolvent_kernel`).
3. **Corrected difference-equation solution (Subsection 3.2)**: convergence and verification that
   $$f(x) = -\frac{1}{2} g(x) + \sum_{k \in \mathbb{Z}} e^{2\pi i k x} \int_a^x e^{-2\pi i k t} g(t)\,dt$$
   satisfies $f(x+1) - f(x) = g(x)$ for every $g \in C^2(\mathbb{R}, \mathbb{C})$ (`tendsto_correctedEulerPartialSum`, `forwardDiff_correctedEulerSolution`).
4. **Monomial forcing & Euler's formula for $\zeta(2j)$ (Section 4)**: explicit evaluation of $e^{ax}\int_0^x e^{-at} t^n\,dt$ by $n$-fold differentiation in $a$ (`exp_mul_integral_pow_mul_exp`), polynomial representation via $A(n, j)$ (`correctedEulerSolution_pow_eq`, `forwardDiff_orderedPolySol`), Faulhaber's Bernoulli polynomial solution via $B(n, j)$ (`forwardDiff_faulhaberSol`), coefficient matching $A(n, n+1-j) = B(n, j)$ (`monomialDiffCoeffA_eq_monomialDiffCoeffB`), vanishing of odd Bernoulli numbers $B_{2m+1}$ for $m \ge 1$ (`odd_bernoulli_eq_zero_of_diffEq`), and Euler's formula
   $$\zeta(2j) = \sum_{k=1}^\infty \frac{1}{k^{2j}} = \frac{(-1)^{j-1}(2\pi)^{2j} B_{2j}}{2(2j)!}$$
   for all $j \ge 1$ (`hasSum_even_zeta_euler`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2308_16312.FiniteOrderODE` | Section 2 | `diffOp`, `simpleRootKernel`, `diffOp_simpleRootKernel`, `diffOp_sum_simpleRootKernel`, `forwardDiff`, `IsPeriodicOne`, `expSubOne`, `expSubOne_zeros_simple` |
| `Papers.arxiv_2308_16312.PartialFractionResolvent` | Subsections 3.1–3.3 | `linearDiffGeneralSol`, `forwardDiff_linearDiffGeneralSol_iff`, `eulerLinearCandidate`, `forwardDiff_eulerLinearCandidate`, `hasSum_inv_exp_sub_one`, `laurent_remainder_eq_neg_half`, `iteratedIntegral_succ_eq_cauchy`, `hasSum_resolvent_kernel` |
| `Papers.arxiv_2308_16312.DifferenceCorrection` | Subsection 3.2 | `correctedEulerTerm`, `correctedEulerPartialSum`, `correctedEulerSolution`, `tendsto_correctedEulerPartialSum`, `forwardDiff_correctedEulerSolution` |
| `Papers.arxiv_2308_16312.MonomialDifference` | Subsections 4.1–4.2 | `exp_mul_integral_pow_mul_exp`, `monomialDiffCoeffA`, `orderedPolySol`, `correctedEulerSolution_pow_eq`, `forwardDiff_orderedPolySol`, `monomialDiffCoeffB`, `faulhaberSol`, `forwardDiff_faulhaberSol` |
| `Papers.arxiv_2308_16312.EvenZetaValues` | Subsection 4.2 | `natDegree_eq_zero_of_isPeriodicOne_eval`, `monomialDiffCoeffA_eq_monomialDiffCoeffB`, `hasSum_two_pi_i_neg_pow_eq_bernoulli`, `hasSum_int_neg_pow_eq_bernoulli`, `odd_bernoulli_eq_zero_of_diffEq`, `hasSum_even_zeta_euler_complex`, `hasSum_even_zeta_euler` |
| `Papers.arxiv_2308_16312` | All | Public re-export of all five modules |

## Building

```bash
lake build
```
