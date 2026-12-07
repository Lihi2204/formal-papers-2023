# Formalization of Seiler and Seiss (`arXiv:2301.01041` / `arXiv:2301.01041v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Werner M. Seiler and Matthias Seiss, *On the Numerical Integration of Singular Initial
and Boundary Value Problems for Generalised Lane–Emden and Thomas–Fermi Equations*,
`arXiv:2301.01041` (`arXiv:2301.01041v2`, 2023-01-03, https://arxiv.org/abs/2301.01041).

1. **Section 3.1 (`arXiv:2301.01041v2`, `main.tex` lines 408–411): stationary points and vertical trajectories of $Y$ for $u_1 \neq 0$**

   - **Source text**: For the scalar generalised Lane–Emden equation $u'' + \frac{N-1}{x} u' =
     h(x, u)$ with $N > 1$ and $u(0) = u_0$, $u'(0) = u_1 \neq 0$, Section 3.1 states that the
     projected vector field $Y = x \partial_x + x u' \partial_u + (x h(x, u) - (N - 1) u') \partial_{u'}$
     then has no stationary point and that its unique trajectory starting at $\rho = (0, u_0, u_1)$
     is $s \mapsto (0, u_0, u_1 + s)$.
   - **Note**: Because $Y$ is an autonomous vector field on $\mathcal{J}_1$ independent of
     the chosen initial slope $u_1$, every point $(0, u_0, 0)$ remains a stationary point of $Y$
     whenever $N > 1$ ($Y$ merely has no stationary point on the affine slice $\{u' = u_1\}$ when
     $u_1 \neq 0$). Moreover, evaluating $Y$ along $x = 0$ gives $Y(0, u_0, u') = (0, 0, -(N - 1) u')$,
     so the unique integral curve through $(0, u_0, u_1)$ satisfies
     $\frac{d u'}{ds} = -(N - 1) u'$, which integrates to
     $$s \longmapsto \bigl(0, u_0, u_1 e^{-(N - 1) s}\bigr)$$
     rather than the affine curve $s \mapsto (0, u_0, u_1 + s)$.
   - **Formalization & repair**: In `Papers/arxiv_2301_01041/LaneEmdenGeometry.lean`,
     `laneEmden_affine_vertical_not_integralCurve` provides a formal counterexample to that $s \mapsto (0, 1, 1 + s)$
     is an integral curve of `laneEmdenFieldY 3 (fun _ ↦ 0)`, and
     `laneEmden_vertical_trajectory_iff` characterizes the unique global integral curve through
     $(0, u_0, u_1)$ as `laneEmdenVerticalCurve N u₀ u₁ s = (0, u₀, u₁ * Real.exp (-(N - 1) * s))`.
     Its $x$-coordinate still vanishes identically (`laneEmden_vertical_trajectory_not_prolong1`),
     so the paper's conclusion that no classical solution exists for $u_1 \neq 0$ stands unchanged.

2. **Section 4.1, Equation (26) (`arXiv:2301.01041v2`, `main.tex` line 991): coefficient index sign in the Majorana series denominator**

   - **Source text**: For the shifted series $v(t) = \sum_{i=0}^{\infty} a_i (1 - t)^i$ of the
     unstable separatrix at $t = 1$ with $a_0 = 1$ and $a_1 = 9 - \sqrt{73}$, Equation (26)
     (derived following Esposito, *Arch. Rational Mech. Anal.* **164** (2002), 349–365) writes
     the denominator prefactor for $i > 1$ as
     $$\frac{1}{2(i + 8) - (i - 1) a_1}\;.$$
   - **Note**: Substituting $v(1 - s) = \sum_{i \ge 0} a_i s^i$ into the Majorana ODE
     $(1 - (1 - s)^2 v) \frac{dv}{ds} = 8(1 - (1 - s) v^2)$ yields, at order $s^{i-1}$ ($i \ge 2$),
     $$(2 - a_1) i a_i - a_1 a_i + 16 a_i = \text{lower-order terms},$$
     whose $a_i$-coefficient is $2(i + 8) - (i + 1) a_1$, not $2(i + 8) - (i - 1) a_1$.
     Already at $i = 2$, the printed formula evaluates to
     $\frac{a_1 (17 - 10 a_1)}{20 - a_1}$, which is strictly smaller than the true second Taylor
     coefficient $\frac{a_1 (17 - 10 a_1)}{20 - 3 a_1} = \frac{1}{2!} \frac{d^2}{ds^2} v(1 - s)\big|_{s=0}$.
   - **Formalization & repair**: In `Papers/arxiv_2301_01041/MajoranaSeries.lean`,
     `paperMajoranaCoeff` encodes the printed denominator `2(i + 8) - (i - 1) a_1` and
     `paperMajoranaCoeff_two_ne_taylorCoeff` proves strictly that
     `paperMajoranaCoeff 2 < majoranaSeriesCoeff 2` and
     `paperMajoranaCoeff 2 ≠ iteratedDeriv 2 majoranaShifted 0 / 2!`.
     The repaired recursion `majoranaSeriesCoeff` with denominator `2(i + 8) - (i + 1) a_1` is
     proved to match all Taylor coefficients of `majoranaUnstableSol (1 - s)`
     (`iteratedDeriv_majoranaShifted_eq_majoranaSeriesCoeff`, `hasFPowerSeriesAt_majoranaShifted`).

## Source & Attribution

- **Title**: *On the Numerical Integration of Singular Initial and Boundary Value Problems for Generalised Lane–Emden and Thomas–Fermi Equations*
- **Author(s)**: Werner M. Seiler, Matthias Seiss
- **Copyright**: Copyright © 2023 Werner M. Seiler, Matthias Seiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01041 (`arXiv:2301.01041`, version `arXiv:2301.01041v2`, submitted 2023-01-03); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal mathematical definitions, theorems, dynamical-systems
constructions, ODE reductions, series expansions, and analytical benchmark models in Seiler and
Seiss (`arXiv:2301.01041v2`), proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero open-conjecture hypotheses, and zero
imported megatheorems.

Scope boundary: empirical Maple `dsolve/numeric` floating-point experiments and benchmark tables
(Table 1, Figures 1–5 numerical plots, and Table 3 floating-point digits) are numerical
illustrations in the preprint rather than formal mathematical theorems; the underlying theoretical
well-posedness, Jacobian eigenvectors/initial steps, series coefficients, McElwain Table 2
parameter sets, and analytical monotonicity/uniqueness theorems are proved in Lean.

## Section-to-Module Mapping

| Source Section | Topics Formalized | Lean Module |
| --- | --- | --- |
| Sec. 2 (lines 170–353) | Jet spaces $\mathcal{J}_0, \mathcal{J}_1, \mathcal{J}_2$, contact distributions $\mathcal{C}^{(2)}$, Vessiot distribution $\mathcal{V}[\mathcal{R}_2]$, vector fields $X$ and $Y$, impasse points, and Jacobian spectrum | [`JetVessiot.lean`](Papers/arxiv_2301_01041/JetVessiot.lean) |
| Sec. 2 (Theorem 1, Remark 2, lines 335–383) | First-order Hurwitz singular systems and semi-linear second-order singular IVP existence & $C^2$-germ uniqueness (`thm:exunisql2`) | [`SingularIVP.lean`](Papers/arxiv_2301_01041/SingularIVP.lean) |
| Sec. 2–3.1 | Unstable-manifold tangency, parametric trajectories of $Y$, coupled Lane–Emden existence/uniqueness, and sharpness counterexamples | [`SingularIVPGeometry.lean`](Papers/arxiv_2301_01041/SingularIVPGeometry.lean) |
| Sec. 3.1, 3.2.2 (lines 391–472, 747–808) | Scalar & coupled $d$-dimensional Lane–Emden Vessiot geometry, block Jacobian, exponential vertical trajectories, and three-species $\mathrm{MnCu}$ catalyst system | [`LaneEmdenGeometry.lean`](Papers/arxiv_2301_01041/LaneEmdenGeometry.lean) |
| Sec. 3.2.1 (lines 517–600) | Scalar Lane–Emden IVP/BVP predicates, astrophysical polytropes ($n = 0, 1, 5$ and $N = 2, n = 0$), and $C^2(\mathbb{R})$ radial Green's operator | [`LaneEmdenModels.lean`](Papers/arxiv_2301_01041/LaneEmdenModels.lean) |
| Sec. 3.2.1 (lines 517–548) | Weighted radial maximum principle, Schaefer fixed-point existence/uniqueness, and Chawla–Shivakumar theorem ($m = 2, M < \pi^2$) | [`LaneEmdenBVP.lean`](Papers/arxiv_2301_01041/LaneEmdenBVP.lean) |
| Sec. 3.2.1 (lines 602–746) | Flockerzi–Sundmacher power-law BVP, Michaelis–Menten biocatalyst pellet & effectiveness factor $0 < \eta < 1$, Hiltmann–Lory oxygen uptake BVP & McElwain Table 2 | [`LaneEmdenApplications.lean`](Papers/arxiv_2301_01041/LaneEmdenApplications.lean) |
| Sec. 1, 4.1 (lines 84–96, 809–845) | Potential bridge $V(x) = u(x)/x$, Thomas–Fermi improper impasse geometry at $x = 0$, non-Lipschitzness of $Y$, and triple-zero rescaled Jacobian | [`ThomasFermiGeometry.lean`](Papers/arxiv_2301_01041/ThomasFermiGeometry.lean) |
| Sec. 4.1 (lines 846–978) | Reduced Majorana vector field $Y_{\mathrm{red}}$, nullclines, turning-point blowup, saddle Jacobian at $(1, 1)$, and analytic stable/unstable manifolds | [`MajoranaPhasePortrait.lean`](Papers/arxiv_2301_01041/MajoranaPhasePortrait.lean) |
| Sec. 4.1 (lines 906–978) | Global unstable separatrix `majoranaUnstableSol` on $[0, 1]$, funnel bounds, monotonicity, and uniqueness | [`MajoranaSeparatrix.lean`](Papers/arxiv_2301_01041/MajoranaSeparatrix.lean) |
| Sec. 4.1 (lines 980–999) | Repaired Majorana recursion `majoranaSeriesCoeff`, convergent power series at $t = 1$, and formal disproof of the printed Eq. (26) denominator | [`MajoranaSeries.lean`](Papers/arxiv_2301_01041/MajoranaSeries.lean) |
| Sec. 4.1–4.2 (lines 846–888, 1001–1289) | Forward Majorana reduction, Sommerfeld singular solution, Esposito back-transformation, augmented free BVP, and local IVP existence for all slopes | [`ThomasFermiTransform.lean`](Papers/arxiv_2301_01041/ThomasFermiTransform.lean) |
| Sec. 1, 4.1–4.2 (lines 97–113, 926–1000, 1290–1328) | Global Mambriani neutral-atom solution $u_\infty$ & uniqueness, critical slope $\omega = -(3/16)^{1/3} v(0)$, comparison principle, and BVP trichotomy | [`ThomasFermiBVP.lean`](Papers/arxiv_2301_01041/ThomasFermiBVP.lean) |

## Verification

All modules and the umbrella `Papers.arxiv_2301_01041` compile cleanly with `0` errors, `0`
warnings, `0` `sorry`s, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
only. See `## Formalization Notes` for the two formalization notes in the source preprint.
