# Formalization of *An estimate arising in scattering theory* (`arXiv:2303.17501v1`)

## Source & Attribution

- **Title**: *An estimate arising in scattering theory*
- **Author(s)**: R. M. Brown
- **Copyright**: Copyright © 2023 R. M. Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17501 (`arXiv:2303.17501v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a complete Lean 4 formalization of R. M. Brown, *An estimate arising in scattering theory* (`arXiv:2303.17501v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2303_17501`.

For a bounded planar Lipschitz domain $\Omega \subset \mathbb{C}$ (`Bornology.IsBounded Ω` and `Ω.IsLipschitzDomain ℝ`) and nonzero frequency parameter $k \in \mathbb{C} \setminus \{0\}$, the scattering operator $AB$ is defined by

$$
ABu(z) = \frac{1}{4\pi^2} \iint_{\Omega \times \Omega} \frac{e^{-k(\zeta - w) + \bar{k}(\bar{\zeta} - \bar{w})}}{(z - \zeta)(\bar{\zeta} - \bar{w})} u(w)\, dm(w)\, dm(\zeta).
$$

The formalization proves both mapping bounds of Theorem 1:

- **Unweighted regime ($2 < p < \infty$)**: $AB : L^p(\mathbb{C}) \to L^p(\mathbb{C})$ is bounded (`scatteringOperator_eLpNorm_le_of_gt_two` and `scatteringOperator_memLp_and_norm_le_of_gt_two`).
- **Weighted regime ($1 < p \le 2$, $\varepsilon > 2/p - 1$)**: $AB : L^p(\mathbb{C}) \to \langle \cdot \rangle^\varepsilon L^p(\mathbb{C})$ is bounded (`scatteringOperator_weighted_eLpNorm_le_of_le_two` and `scatteringOperator_weighted_memLp_and_norm_le_of_le_two`), where $\langle z \rangle = \sqrt{1 + \|z\|^2}$.

### Explicit Hypotheses and Source Notes

- **Nonzero frequency $k \ne 0$**: The integration-by-parts proof (`main.tex`, line 146) divides by $k$ in the identity $-k^{-1}\partial_\zeta e^{-k\zeta + \bar{k}\bar{\zeta}} = e^{-k\zeta + \bar{k}\bar{\zeta}}$. The formalization makes `(hk : k ≠ 0)` explicit in the main theorem statements, and also records the exact zero-frequency exterior cancellation identity `abOperator_zero_freq_unitBall_const_one_exterior` on the unit disc.
- **Adjoint Riesz target exponent (`main.tex`, line 135)**: Preceding `\eqref{DRA}`, line 135 states $R^* : L^s(\mu) \to L^{s/2}(\mathbb{R}^2)$; by conjugate-exponent duality from $1/r = 2/\tilde{p} - 1$ with $s = r'$, the true target exponent is $\tilde{p}' = 2s$ (`dual_rieszPotential_measure_eLpNorm_le` and unit-circle counterexample `not_dual_rieszPotential_maps_to_half_exp_unitCircle` in [`AdamsTraceAndLipschitz.lean`](Papers/arxiv_2303_17501/AdamsTraceAndLipschitz.lean)). See [Formalization Notes](#formalization-notes).
- **Sign in the Stokes representation**: In the display following `\label{OpRep}`, the derivative $\partial_\zeta \int_\Omega (\bar{\zeta} - \bar{w})^{-1} u(w) e^{kw - \bar{k}\bar{w}}\, dm(w)$ evaluates to $+\pi u(\zeta)\mathbf{1}_\Omega(\zeta)e^{k\zeta - \bar{k}\bar{\zeta}}$ rather than $-\pi$, giving $+ \pi \int_\Omega (z - \zeta)^{-1} u(\zeta)\, d\zeta \wedge d\bar{\zeta}$ for term $II$. See [Formalization Notes](#formalization-notes) for details and unit-disc counterexamples.

## Module Structure

| Source Section / Equation | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Preliminaries: Riesz potential $R$ & singular integral $S$ (`\label{Riesz}`, lines 107–125) | [`PotentialsAndSingularIntegrals.lean`](Papers/arxiv_2303_17501/PotentialsAndSingularIntegrals.lean) | `rieszPotentialOp`, `rieszPotentialOp_memLp_and_norm_le`, `pvSingularIntegral`, `calderonZygmundLp`, `exists_pvSingularIntegral_eLpNorm_le_of_contDiffOn` |
| Preliminaries: Adams trace theorem & adjoint $R^*$ (lines 127–140) | [`AdamsTraceAndLipschitz.lean`](Papers/arxiv_2303_17501/AdamsTraceAndLipschitz.lean) | `planarLipschitzBoundaryMeasure`, `planarLipschitzBoundaryMeasure_ball_le`, `adams_rieszPotential_one_trace_eLpNorm_le`, `adjointRieszPotentialOp`, `dual_rieszPotential_measure_eLpNorm_le`, `not_dual_rieszPotential_maps_to_half_exp_unitCircle` |
| Preliminaries: Composite bound `(DRA)` (`\label{DRA}`, lines 135–140) | [`ScatteringOperatorEstimate.lean`](Papers/arxiv_2303_17501/ScatteringOperatorEstimate.lean) | `japaneseBracket`, `weightedScatteringELpNorm`, `dual_rieszPotential_comp_rieszPotential_eLpNorm_le` |
| Proof of Theorem 1: Complex Stokes IBP & Wirtinger calculus (lines 144–160, 179–185) | [`ComplexStokes.lean`](Papers/arxiv_2303_17501/ComplexStokes.lean) | `complex_stokes_isLipschitzDomain`, `complex_stokes_oscillatory_ibp`, `abOperator`, `innerConjCauchy`, `wirtingerDeriv_innerConjCauchy_of_tsupport_subset` |
| Proof of Theorem 1: Principal-value excision limit around $\zeta = z$ (lines 155–170) | [`PrincipalValueLimit.lean`](Papers/arxiv_2303_17501/PrincipalValueLimit.lean) | `radialPunctureBump`, `tendsto_pv_ibp_of_smooth_source`, `norm_innerConjCauchy_sub_le_of_disjoint`, `norm_setIntegral_annulus_inv_sq_le` |
| Proof of Theorem 1: Stokes representation (`\label{OpRep}`, lines 161–178) & unit-disc tests | [`StokesRepresentation.lean`](Papers/arxiv_2303_17501/StokesRepresentation.lean) | `stokesTermI`, `stokesTermII`, `stokesTermIII`, `stokes_representation_abOperator`, `ae_stokes_representation_abOperator`, `not_stokes_representation_source_sign_unitDisc` |
| Proof of Theorem 1: Smooth-data $L^{\tilde p}(\Omega) \to L^p(\mathbb{C})$ bounds for $I, II, III$ (lines 186–198) | [`ScatteringOperatorEstimate.lean`](Papers/arxiv_2303_17501/ScatteringOperatorEstimate.lean) | `aestronglyMeasurable_abOperator`, `abOperator_eLpNorm_le_of_contDiff_hasCompactSupport` |
| Theorem 1 (`\label{Main}`, lines 95–103) & density / exponent reduction (lines 142, 186–206) | [`ScatteringOperatorMain.lean`](Papers/arxiv_2303_17501/ScatteringOperatorMain.lean) | `abOperator_eLpNorm_le_rpow_pair`, `scatteringOperator_eLpNorm_le_of_gt_two`, `scatteringOperator_weighted_eLpNorm_le_of_le_two`, `scatteringOperator_main_estimates`, `scatteringOperator_unitDisc_joint_sanity`, `abOperator_zero_freq_unitBall_const_one_exterior` |
| Top-level umbrella export | [`../arxiv-2303.17501.lean`](Papers/arxiv_2303_17501/) | Re-exports all seven modules |

## Formalization Notes

All line numbers and labels below refer to `main.tex` in R. M. Brown, *An estimate arising in scattering theory* (`arXiv:2303.17501v1`).

### 1. Sign of Term $II$ in the Stokes Representation

- **Source location**: `main.tex`, display following `\label{OpRep}` (lines 167–176) and fundamental-solution identity (lines 179–182).
- **Discrepancy**: With the standard Wirtinger derivative $\partial_\zeta = \frac{1}{2}(\partial_x - i\partial_y)$, the fundamental solution of $\partial_\zeta$ is $(\pi\bar{\zeta})^{-1}$ with a plus sign:
  $$
  \frac{\partial}{\partial \zeta} \int_\Omega \frac{u(w) e^{kw - \bar{k}\bar{w}}}{\bar{\zeta} - \bar{w}}\, dm(w) = +\pi u(\zeta)\mathbf{1}_\Omega(\zeta) e^{k\zeta - \bar{k}\bar{\zeta}}.
  $$
  Lines 171 and 181 print $-\pi$ in place of $+\pi$. On the unit disc $\Omega = B(0, 1)$ with $u \equiv 1$ and $k = 0$, $\int_\Omega (\bar{\zeta} - \bar{w})^{-1}\, dm(w) = \pi\zeta$ inside $\Omega$, whose $\partial_\zeta$-derivative is $+\pi$ rather than $-\pi$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2303_17501.not_wirtingerDeriv_innerConjCauchy_neg_pi_unitDisc` and `Papers.arxiv_2303_17501.not_stokes_representation_source_sign_unitDisc` in [`StokesRepresentation.lean`](Papers/arxiv_2303_17501/StokesRepresentation.lean).
  - Repaired statements: `wirtingerDeriv_innerConjCauchy_of_tsupport_subset` in [`ComplexStokes.lean`](Papers/arxiv_2303_17501/ComplexStokes.lean) and `stokes_representation_abOperator` / `ae_stokes_representation_abOperator` in [`StokesRepresentation.lean`](Papers/arxiv_2303_17501/StokesRepresentation.lean) use the $+\pi$ sign on `stokesTermII`.

### 2. Target Exponent of the Adjoint Riesz Potential $R^*$ Preceding `\eqref{DRA}`

- **Source location**: `main.tex`, line 135 (`R^* : L^s(\mu) \rightarrow L^{ s/2} ( \reals ^2)` for $1 < s < \infty$).
- **Discrepancy**: In Adams's trace inequality $\|Rf\|_{L^r(\mu)} \le C(\tilde{p}, M) \|f\|_{L^{\tilde{p}}(\mathbb{R}^2)}$ with $1/r = 2/\tilde{p} - 1$ ($1 < \tilde{p} < 2$), setting $s = r'$ ($1/r + 1/s = 1$) gives $1/\tilde{p} = 1 - \frac{1}{2s}$, so the conjugate exponent $(\tilde{p})'$ satisfies $\frac{1}{(\tilde{p})'} = 1 - \frac{1}{\tilde{p}} = \frac{1}{2s}$, i.e., $(\tilde{p})' = 2s$ rather than $s/2$. Line 135 prints $L^{s/2}(\mathbb{R}^2)$ instead of $L^{2s}(\mathbb{R}^2)$ (whereas `\eqref{DRA}` on line 138 uses the true dual exponent $p = (q')'$ with $1/p = 1/\tilde{p} - 1/2$). On the unit circle $\mu = \mathcal{H}^1|_{\partial B(0,1)}$ with $s = 3$ and $g \equiv 1 \in L^3(\mu)$, $R^* g(z)$ decays like $c/|z|$ as $|z| \to \infty$ and therefore does not belong to $L^{3/2}(\mathbb{C})$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2303_17501.not_dual_rieszPotential_maps_to_half_exp_unitCircle` in [`AdamsTraceAndLipschitz.lean`](Papers/arxiv_2303_17501/AdamsTraceAndLipschitz.lean).
  - Repaired statement: `Papers.arxiv_2303_17501.dual_rieszPotential_measure_eLpNorm_le` in [`AdamsTraceAndLipschitz.lean`](Papers/arxiv_2303_17501/AdamsTraceAndLipschitz.lean) proves the sharp mapping $R^* : L^{r'}(\mu) \to L^{\tilde{p}'}(\mathbb{C})$ (where $\tilde{p}' = 2 r'$ when $1/r = 2/\tilde{p} - 1$).

### 3. Direction of the Exponent Inequality in the $1 < p \le 2$ Case

- **Source location**: `main.tex`, line 201 (`1/ \tilde r = 1/r + 1/2 \leq  1/p`).
- **Discrepancy**: Line 201 writes $1/\tilde{r} = 1/r + 1/2 \le 1/p$ when choosing $r > 2$ in the case $1 < p \le 2$. Since $r > 2$ gives $1/r < 1/2$, we have $1/\tilde{r} = 1/r + 1/2 > 1/2 \ge 1/p$ (for instance, at $p = 2$, $1/\tilde{r} > 1/2 = 1/p$), so the inequality direction is $1/\tilde{r} = 1/r + 1/2 \ge 1/p$, equivalent to $\tilde{r} \le p$, which is the condition used on line 205 to apply Hölder's inequality $\|u\|_{L^{\tilde{r}}(\Omega)} \le |\Omega|^{1/\tilde{r} - 1/p} \|u\|_{L^p}$.
- **Formalization**: `scatteringOperator_weighted_eLpNorm_le_of_le_two` in [`ScatteringOperatorMain.lean`](Papers/arxiv_2303_17501/ScatteringOperatorMain.lean) selects $r > 2$ satisfying $1/r \ge 1/p - 1/2$, i.e. $1/\tilde{r} = 1/r + 1/2 \ge 1/p$ ($\tilde{r} \le p$), and derives the Hölder bound on $\Omega$.
