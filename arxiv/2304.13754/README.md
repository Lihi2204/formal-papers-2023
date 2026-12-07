# Formalization of `arXiv:2304.13754v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Finding the effective dynamics to make rare events typical in chaotic maps* by Ricardo Gutiérrez, Adrián Canella-Ortiz, and Carlos Pérez-Espigares (`arXiv:2304.13754v3`; Phys. Rev. Lett. 131, 227201 (2023)), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with all declarations confined to `namespace Papers.arxiv_2304_13754`.

## Source & Attribution

- **Title**: *Finding the effective dynamics to make rare events typical in chaotic maps*
- **Author(s)**: Ricardo Gutiérrez, Adrián Canella-Ortiz, Carlos Pérez-Espigares
- **Copyright**: Copyright © 2023 Ricardo Gutiérrez, Adrián Canella-Ortiz, Carlos Pérez-Espigares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.13754 (`arXiv:2304.13754v3`); DOI: https://doi.org/10.1103/PhysRevLett.131.227201; Phys. Rev. Lett. 131, 227201 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - Frobenius–Perron and Koopman operators (`fpOp`, `koopmanOp`), $L^1$–$L^\infty$ duality under quasi-measure-preserving maps, probability conservation, invariant densities, the piecewise-$C^1$ preimage branch-sum identity, time-averaged trajectory observables, and the tilted Frobenius–Perron and Koopman operators (`tiltedFPOp`, `tiltedKoopmanOp`) with $N$-step cocycle factorization.
  - Joint state-observable Laplace recurrence (`jointStateAvg`, `jointStep`, `laplace_jointStep`, `laplace_jointStateAvg`), dynamical partition function `partitionFn`, scaled cumulant-generating function `scgf`, dominant right-eigenfunction spectral sandwich, and Legendre–Fenchel rate function `rateFunction` (Fenchel–Moreau biconjugacy, convexity, lower semicontinuity, unique zero, first-derivative sign, and second-derivative curvature reciprocity `hasDerivAt_second_rateFunction`).
  - Generalized Doob operator `doobOperator`, adjoint `doobAdjoint` (bridged to `MeasureTheory.doobTransform`), Markov conservation characterization, tilted Doob operator `tiltedDoobOperator` (pointwise and a.e. right-eigenfunction shifts), shifted SCGF `doobScgf` and shifted rate function `rateFunction_doobScgf`, Hellmann–Feynman stationary slope, deterministic coboundary rigidity vs. stochastic Markov witness, and the cumulative-distribution conjugacy effective map `doobEffectiveMap` preserving invariant measures, ergodicity, pointwise Birkhoff trajectory convergence (`ae_tendsto_timeAvgObservable_doobEffectiveMap`), periodic orbits, minimal periods, and stability multipliers.
  - Iterative eigenvalue procedure (`rightEigenSeq`, `leftEigenSeq`) with mass/biorthogonal normalization invariants, nonnegativity preservation, fixed-point characterizations, adjoint consistency, and exact analytical verification on the doubling map.
  - Analytical worked models: full tent map (`Dynamics.tentMap`, Fig. 1) including $1 - |1 - 2x|$ identity, unstable fixed point $2/3$, uniform invariant density, indicator average $1/10$, Doob multiplier preservation, and left-eigenfunction obstructions; doubling map (`Dynamics.betaMap 2`, Figs. S1–S2) including exact SCGF, eigenfunction, trajectory SCGF limit, derivative bounds at $s_0 = -1$, binary Kullback–Leibler rate function, and open-interior left-eigenfunction obstruction; full logistic map (`Dynamics.fullLogisticMap`, Figs. 2–3) including the unstable period-2 orbit $(5 \pm \sqrt{5})/8$, arcsine invariant density and Ulam–von Neumann Doob conjugacy, ergodicity, period-2 Doob stability preservation, Lyapunov observable expectation and a.e. Birkhoff convergence to $\ln 2$ (`ae_tendsto_timeAvgObservable_logisticLyapunovObs`), piecewise-linear SCGF with first-order dynamical phase transition kink at $s_0 = -2$, rate function $2(a - \ln 2)$ on $[\ln 2, \ln 4]$, trajectory SCGF convergence for $s < 1$, and MGF divergence for $s \ge 1$.
- **Boundary of numerical/empirical figures**: Finite-grid spatial discretizations ($3 \times 10^5$ subintervals), Monte Carlo cloning-algorithm simulations, empirical trajectory/cobweb/histogram plots (Figs. 1–3 and S1–S2), and convergence proofs of the finite-step iterative scheme for general non-analytical observables lie outside the analytical theorems proved here; the algebraic invariants, fixed-point equivalences, and analytical formulas are formalized. Four source discrepancies uncovered during formalization (each accompanied by a compiling counterexample and sharp repair) are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Summary |
| :--- | :--- |
| [`FrobeniusPerron.lean`](Papers/arxiv_2304_13754/FrobeniusPerron.lean) | Frobenius–Perron & Koopman operators, piecewise-$C^1$ branch sum, tilted operators |
| [`LargeDeviationRate.lean`](Papers/arxiv_2304_13754/LargeDeviationRate.lean) | Joint state-observable Laplace recurrence, `partitionFn`, `scgf`, `rateFunction` |
| [`DoobEffectiveMap.lean`](Papers/arxiv_2304_13754/DoobEffectiveMap.lean) | CDF conjugacy $\gamma = (F^D)^{-1} \circ F$, `doobEffectiveMap`, ergodicity, stability |
| [`DoobOperator.lean`](Papers/arxiv_2304_13754/DoobOperator.lean) | `doobOperator`, Markov conservation, `doobScgf`, Hellmann–Feynman slope, rigidity |
| [`IterativeEigenvalue.lean`](Papers/arxiv_2304_13754/IterativeEigenvalue.lean) | Power-iteration scheme, normalization & fixed-point laws, source-discrepancy counterexamples |
| [`TentDoublingExamples.lean`](Papers/arxiv_2304_13754/TentDoublingExamples.lean) | Full tent map (Fig. 1) and doubling map (SM Figs. S1–S2) |
| [`LogisticPeriodTwo.lean`](Papers/arxiv_2304_13754/LogisticPeriodTwo.lean) | Full logistic period-2 orbit, arcsine density, Ulam–von Neumann Doob conjugacy (Fig. 2) |
| [`LogisticLyapunovScgf.lean`](Papers/arxiv_2304_13754/LogisticLyapunovScgf.lean) | Logistic Lyapunov observable, piecewise-linear SCGF, DPT kink at $s_0 = -2$, rate function |
| [`LogisticLyapunovDPT.lean`](Papers/arxiv_2304_13754/LogisticLyapunovDPT.lean) | Logistic trajectory Lyapunov SCGF convergence for $s < 1$ and MGF divergence for $s \ge 1$ (Fig. 3) |

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source
`LDs_chaotic_arXiv_vdef.tex` (`arXiv:2304.13754v3`, Ricardo
Gutiérrez, Adrián Canella-Ortiz, and Carlos Pérez-Espigares, *Finding the effective dynamics to make
rare events typical in chaotic maps*). Each entry records a statement discrepancy under the paper's
standing conventions together with its compiling Lean 4 counterexample witness and sharp repair.

1. **Main text, line 64 — Sign of $I'(a)$ under $-s$ tilting**:
   - **Compiled claim**: Under the convention $\theta(s) = -\min_a [I(a) + s a]$ (equivalently
     $I(a) = \sup_s (-s a - \theta(s))$) and $-\theta'(s) = a$, the paper writes "or equivalently
     $I'(a) = s$", and for $s_0 = -1$ (biasing toward $a_2 > a_1$) writes "$I'(a_2) = s_0$".
   - **Discrepancy**: Differentiating $-s(a)\, a - \theta(s(a))$ where $-\theta'(s(a)) = a$ gives
     $I'(a) = -s(a) - (a + \theta'(s(a))) s'(a) = -s(a)$, not $+s(a)$. At $s_0 = -1 < 0$ and
     $a_2 > a_1$, the convex rate function is increasing ($I'(a_2) = -s_0 = +1 > 0$), whereas
     $s_0 = -1$ has the opposite sign.
   - **Counterexample & repair**: `erratum_line64_sign_counterexample` in
     `Papers/arxiv_2304_13754/IterativeEigenvalue.lean` exhibits the exact doubling-map SCGF
     $\theta(s) = \ln((1 + e^{-s})/2)$ at $s_0 = -\ln 3$ and $a = 3/4$, proving $-\theta'(s_0) =
     3/4$, convexity of $\theta$, $I(a) = \sup_s(-s a - \theta(s))$, derivative $-s_0 = \ln 3$ at
     $3/4$, and `¬ HasDerivAt (fun a ↦ (rateFunction θ a).toReal) s₀ (3 / 4)`. The general sharp
     identity $I'(a_0) = -s(a_0)$ is proved in `hasDerivAt_legendreRate`
     (`Papers/arxiv_2304_13754/LargeDeviationRate.lean`).

2. **Supplemental Material §S1.2, Eq. (S11), line 893 — Outer vs. inner integration variable**:
   - **Compiled claim**: The final expression of Eq. (S11) writes
     $\int_I e^{-s g(y)} \tilde{\pi}_{N-1}(x, s)\, \delta(x - f(y))\, dy$.
   - **Discrepancy**: The factor $\tilde{\pi}_{N-1}$ is evaluated at the outer state variable $x$
     instead of the inner integration variable $y$, pulling the preimage density out of the
     $y$-integral rather than weighting each preimage branch $y \in f^{-1}(x)$ by
     $\tilde{\pi}_{N-1}(y, s)$.
   - **Counterexample & repair**: `erratum_sm_line893_dummy_var_counterexample` in
     `Papers/arxiv_2304_13754/IterativeEigenvalue.lean` instantiates $f = \mathrm{Dynamics.betaMap}\,2$,
     $g(y) = y$, $s = 1$, and normalized density $\tilde{\pi}_{N-1}(y, s) = 2y$, showing that
     using $\tilde{\pi}_{N-1}(y, s)$ vs. $\tilde{\pi}_{N-1}(x, s)$ differs both pointwise at $x = 0$
     and in integral over $[0, 1]$ against $\beta \equiv 1$. The corrected Laplace recurrence
     evaluating the pre-step density at $y$ is proved in `laplace_jointStep` and
     `laplace_jointStateAvg_succ` (`Papers/arxiv_2304_13754/LargeDeviationRate.lean`).

3. **Supplemental Material §S1.2–S1.3, Eqs. (S13) & (S17), lines 912–949 — Pointwise deterministic left eigenfunctions**:
   - **Compiled claim**: The tilted adjoint eigenvalue problem
     $L_{s_0}^\dagger[l_{s_0}(x)] = e^{-s_0 g(x)} l_{s_0}(f(x)) = e^{\theta(s_0)} l_{s_0}(x)$
     (Eq. (S13), line 912) is written as a pointwise relation for a function
     $l_{s_0}$ with $(l_{s_0}(x))^{-1}$ appearing pointwise in $(L_{s_0}^D)^\dagger$
     (Eq. (S17), lines 946–949).
   - **Discrepancy**: For a deterministic map $f : X \to X$ and an everywhere strictly positive
     pointwise function $l_{s_0} > 0$, taking logarithms forces the transfer coboundary relation
     $-s_0 g(x) = \theta(s_0) + \ln l_{s_0}(x) - \ln l_{s_0}(f(x))$. This collapses
     $(L_{s_0}^D)^\dagger[\beta]\,(x) = \beta(f(x))$ back to the original Koopman operator
     $L^\dagger$ and cannot hold for $s_0 \ne 0$ whenever two fixed points or periodic orbits carry
     distinct time averages of $g$, including the Fig. 1 tent-map window observable on $[0, 1]$ and
     even on $(0, 1)$. For coarse-grained finite-state Markov operators (as in SM §S2),
     strictly positive left eigenfunctions do exist for non-coboundary observables without
     collapsing to the unbiased dynamics; in the continuum deterministic setting, $l_{s_0}$ must be
     understood weakly/distributively or via finite-state approximations, while the Doob effective
     map $f_{s_0}^D$ is constructed directly from the invariant density $\rho_{s_0}^D$ via CDF
     conjugacy.
   - **Counterexamples & positive contrast**: `deterministic_leftEigenfunction_coboundary`,
     `deterministic_leftEigenfunction_periodic_sum`, and
     `not_exists_pos_leftEigenfunction_of_fixedPts_ne` in `Papers/arxiv_2304_13754/DoobOperator.lean`
     establish the general coboundary collapse and obstruction;
     `not_exists_pos_leftEigenfunction_tentMap_indicator` and
     `not_exists_pos_leftEigenfunction_tentMap_indicator_Ioo` in
     `Papers/arxiv_2304_13754/TentDoublingExamples.lean` refute existence on $[0, 1]$ and $(0, 1)$
     for the Fig. 1 tent-map example at $s_0 = -1$ (using fixed point $2/3$ and period-2 orbit
     $\{2/5, 4/5\}$), while `not_exists_pos_leftEigenfunction_doublingMap_Ioo` refutes existence on
     $(0, 1)$ for the SM §S2 doubling-map example for every $s_0 \ne 0$ (using orbits
     $\{1/3, 2/3\}$ and $\{1/7, 2/7, 4/7\}$); and `exists_noncoboundary_doobOperator_witness` in
     `Papers/arxiv_2304_13754/DoobOperator.lean` gives an explicit two-state stochastic Markov
     witness where $l_0 > 0$ and $(K_{s_0}^D)^\dagger \ne K$.

4. **Main text, line 125 & Fig. 3 — Upper domain cutoff $s < 1$ for the logistic Lyapunov SCGF**:
   - **Compiled claim**: Line 125 states that for the full logistic map $f(x) = 4x(1 - x)$ and
     $g(x) = \ln |f'(x)|$, "the SCGF [...] is $\theta(s) = -2(s + 1)\ln 2$ for $s \le -2$ and
     $\theta(s) = -s \ln 2$ for $s \ge -2$", and "the rate function is linear, $I(a) = 2(a - \ln 2)$,
     for $\ln 2 \le a \le \ln 4$, and infinite anywhere else"; Fig. 3 plots $\theta(s) = -s \ln 2$
     up to $s = 4$.
   - **Discrepancy**: Because $f'(1/2) = 0$, the tilted weight $e^{-s g(x)} = |4(1 - 2x)|^{-s}$ has
     a non-integrable $|x - 1/2|^{-s}$ singularity whenever $s \ge 1$. Hence for every $s \ge 1$ and
     $N \ge 1$, the trajectory partition function $Z_N(s)$ diverges to $+\infty$ both with respect
     to Lebesgue measure on $[0, 1]$ and with respect to the invariant arcsine measure. The
     asymptotic convergence $N^{-1} \ln Z_N(s) \to \theta(s)$ holds strictly on $s < 1$ rather than
     all $s \ge -2$, and restricting the Legendre transform to the convergent domain $s < 1$ gives a
     finite left tail $\sup_{s < 1} (-s a - \theta(s)) = \ln 2 - a$ for $a < \ln 2$.
   - **Counterexample & repair**: `lintegral_tiltedPathWeight_fullLogisticMap_eq_top_of_one_le` in
     `Papers/arxiv_2304_13754/LogisticLyapunovDPT.lean` proves MGF divergence (`= ⊤` and
     `¬ IntegrableOn`) on $[0, 1]$ and under `TauCeti.Probability.arcsineMeasure` for every $s \ge 1$
     and $N \ge 1$. `tendsto_scgf_fullLogisticMap_lyapunov` (`LogisticLyapunovDPT.lean`) proves
     exact SCGF convergence across $s < 1$, and `iSup_lt_one_logisticLyapunovScgf_of_lt`
     (`LogisticLyapunovScgf.lean`) proves the restricted Legendre tail $\ln 2 - a$ for $a < \ln 2$.
