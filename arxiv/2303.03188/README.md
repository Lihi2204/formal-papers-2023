# Asymmetric Space-Dependent Systems: Partial Stabilization through Noise (`arXiv:2303.03188v2`)

Lean 4 formalization of K. S. Fa, C.-L. Ho, Y. B. Matos, and M. G. E. da Luz, *"Asymmetric space-dependent systems: Partial stabilization through the addition of noise and exact solutions for the corresponding nonlinear Langevin equations"* (`arXiv:2303.03188v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Asymmetric space-dependent systems: Partial stabilization through the addition of noise and exact solutions for the corresponding nonlinear Langevin equations*
- **Author(s)**: K. S. Fa, C. -L. Ho, Y. B. Matos, M. G. E da Luz
- **Copyright**: Copyright © 2023 K. S. Fa, C. -L. Ho, Y. B. Matos, M. G. E da Luz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.03188 (`arXiv:2303.03188v2`); arXiv cond-mat.stat-mech (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The paper studies a one-parameter family ($\mu \in \mathbb{R}$) of one-dimensional nonlinear dynamical systems with spatially heterogeneous, sign-dependent drifts governed by a non-negative diffusion profile $D(x)$ and its primitive $G(x)$ ($G'(x) = 1/D(x)$), and compares their deterministic trajectories against the Stratonovich nonlinear Langevin and Fokker–Planck equations obtained by adding multiplicative Gaussian white noise.

All mathematical derivations, PDE/ODE reductions, exact probability density functions, Euler Gamma normalization integrals, generalized moments, parameter-space stabilization windows, special-case models, and implicit trajectories in Sections 2–4 and Appendix A of `Langevin_KHML_v2.tex` (`arXiv:2303.03188v2`) are formalized under standard Lean axioms:

- **Deterministic Dynamics & Implicit Solutions (Section 2.1, Appendix A)**: Monotonic vs. sign-switching parameter regimes ($|a|/b > |\mu|/2$ vs. $|\mu|/2 > |a|/b$), equilibrium halting condition, power-law exponent condition $(2 - \mu)\nu \le 1 - \mu$ and its subcases (a), (b-1), (b-2), (c) (including failure at $\mu = 2$), trigonometric examples $D(x) = \sin^2 x$ and $D(x) = 1/2 + \sin^2 x$, and implicit analytic trajectories on $I^{(+)}$ and $I^{(-)}$ for $\mu \ne 2$ and $\mu = 2$.
- **Stratonovich Fokker–Planck Reduction & Similarity Solutions ($\mu \ne 2$, Sections 2.2 & 3.1)**: Derivation of the Stratonovich Fokker–Planck equation, divergence-form rewrite, coordinate transformation $(\bar{x}, \bar{\rho}) = (G(x), D(x)\rho(x, t))$, rescaling invariance, reduction to the similarity ODE, and verification that the closed-form similarity profile $\Phi(z)$ and PDF $\rho(x, t)$ satisfy the similarity ODE and Fokker–Planck PDE.
- **Normalization, Generalized Moments & Stabilization Regimes (Sections 3.1 & 3.3)**: Exact half-line and full-line Euler Gamma integrals establishing $\int_{-\infty}^{\infty} \Phi(z)\,dz = 1$ on the normalizable parameter regions $\mu < 1 - |a|/b$ ($\mu < 1$) and $\mu > 1 + |a|/b$ ($\mu > 2$), non-normalizability on $1 \le \mu < 2$, closed-form generalized $n$-moments $\langle G^n(x) \rangle$ and their finiteness thresholds, and parameter-space classification identifying the noise-induced partial stabilization windows ($1 + |a|/b < \mu \le 2|a|/b$ for $\mu > 2$, and $-2|a|/b < \mu < \min(1 - |a|/b, 2|a|/b)$ for $\mu < 1$).
- **Exact $\mu = 2$ Solutions & Concrete Models (Sections 3.2 & 4)**: Transformation to a constant-coefficient advection–diffusion PDE via $H(x) = |G(x)|D(x)$ and $dx^*/dx = 1/H(x)$, shifted-Gaussian solution and drift-translation property, unit-diffusion $D(x) = 1$ specialization, symmetric $a = 0$ specialization (vanishing odd moments and $t^{2/(2-\mu)}$ anomalous diffusion scaling), coincidence at $\lambda = 0$ (Itô prescription) with the $\lambda$-prescription drift-free model, Brownian motion with a load force, and the Sakanoue generalized logistic growth model on $(0, K)$ (including boundary behavior at $\beta = 0$ vs. $\alpha, \beta > 0$ and unit normalization).

Illustrative numerical plots of sample PDF profiles (Figures 3–6) are visual depictions of the closed-form PDFs proved above and do not contain separate mathematical theorems.

## Module Map

- [`Papers/arxiv_2303_03188.lean`](Papers/arxiv_2303_03188/): Root umbrella module exporting all submodules in namespace `Papers.arxiv_2303_03188`.
- [`Papers/arxiv_2303_03188/Defs.lean`](Papers/arxiv_2303_03188/Defs.lean): Core definitions (`signReal`, `detDrift`, `stratonovichDrift`, `diffusionCoeff`, `fokkerPlanckRhs`, `reducedFokkerPlanckRhs`, `similarityLhs`, `similarityProfile`, `similarityPdf`, `similarityNormConst`, `generalizedMomentFormula`, `muTwoH`, `muTwoPdf`, `qualitativeF`, `qualitativeG`, `unitDiffusionPdf`, `symmetricUnitPdf`, `prescriptionPdf`, `prescriptionMoment`, `sakanoue*`, `implicitSolPos`, `implicitSolNeg`) and elementary calculus API.
- [`Papers/arxiv_2303_03188/Deterministic.lean`](Papers/arxiv_2303_03188/Deterministic.lean): Deterministic ODE regimes, halting condition, power-law exponent analysis, trigonometric examples, and implicit analytic solutions (Section 2.1, Appendix A).
- [`Papers/arxiv_2303_03188/SimilarityPDE.lean`](Papers/arxiv_2303_03188/SimilarityPDE.lean): Stratonovich Fokker–Planck PDE transformation, scaling invariance, similarity ODE reduction, and exact similarity solutions for $\mu \ne 2$ (Sections 2.2 and 3.1).
- [`Papers/arxiv_2303_03188/MomentsAndRegimes.lean`](Papers/arxiv_2303_03188/MomentsAndRegimes.lean): Euler Gamma normalization constant, generalized $n$-moment evaluation and convergence thresholds, and parameter-space partial stabilization analysis (Sections 3.1 and 3.3).
- [`Papers/arxiv_2303_03188/MuTwoAndExamples.lean`](Papers/arxiv_2303_03188/MuTwoAndExamples.lean): Exact $\mu = 2$ Fokker–Planck solutions, $D(x) = 1$ and $\lambda$-prescription comparisons, load-force Brownian motion, and Sakanoue generalized logistic growth models (Sections 3.2 and 4).

## Formalization Notes

The formalization comprises 113 public declarations across the 5 submodules (`Defs.lean`, `Deterministic.lean`, `SimilarityPDE.lean`, `MomentsAndRegimes.lean`, and `MuTwoAndExamples.lean`) under `Papers.arxiv_2303_03188`, with zero `sorry` and relying only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the source manuscript leaves standard analytical side conditions implicit, the Lean statements record them explicitly:

- **Deterministic halting criterion (Section 2.1, Eq. (3))**: `detDrift_eq_zero_iff` includes the explicit side condition `a ≠ 0 ∨ G x ≠ 0` alongside `|a| / b ≠ |μ| / 2` to exclude the degenerate point `a = 0, G(x) = 0` where `sign(0) = 0` causes prefactor cancellation.
- **Generalized $n$-moment integral domain (Section 3.1, Eq. (19))**: `generalizedMoment_eq` formalizes the manuscript's $G(\pm\infty) \to \pm\infty$ and $D(x) \ge 0$ hypotheses as global bijectivity of $G$ with `HasDerivAt G (1 / D x) x` and `0 < D x` so that the Lebesgue change-of-variables formula applies on $\mathbb{R}$.
- **Noise-factorized decomposition (Section 3.3, Eq. (25))**: `qualitative_decomposition` and the stabilization regime theorems include the side condition `G x ≠ 0` so that $|G(x)|^{\mu/2} |G(x)|^{\mu/2 - 1} = |G(x)|^{\mu - 1}$ holds cleanly at $\mu = 1$ and $\mathcal{G}(x)$ has definite sign.
