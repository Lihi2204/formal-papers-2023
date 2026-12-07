# Analytic Solutions for Irregular Diffusion Equations with Concentration-Dependent Diffusion Coefficients

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. F. Barna and L. Mátyás, *Analytic solutions for irregular diffusion equations with concentration dependent diffusion coefficients* (`arXiv:2310.01466v2`).

## Formalization Notes

1. **Spurious factor of $\rho$ in the printed spacetime concentration formula (Eq. (27), `non-linear-diffusion-5h.tex:462`)**
   - **Compiled source statement**: In Subsection 2.3.2 (`Case \beta = 1`, $n = -1$), after deriving the shape function
     $$f(\eta) = \frac{c_1^2}{-\rho c_p (1 + c_1 \eta) + c_1^2 c_2 e^{c_1 \eta}} \qquad (\text{Eq. (21)}),$$
     Equation (27) prints the spacetime concentration $C(x,t) = t^{-1} f(x/t)$ as
     $$C(x,t) = \frac{1}{t}\left(\frac{c_1^2}{-c_p \rho (1 + c_1 \rho (x/t) + c_1^2 c_2 e^{\frac{c_1 x}{t}}}\right),$$
     which contains a spurious extra factor of $\rho$ multiplying $c_1 (x/t)$ in the linear term (as well as an unclosed parenthesis after $1 + c_1 \rho (x/t)$).
   - **Note**: Because Figure 2 (`non-linear-diffusion-5h.tex:467-475`, `C_xt1.png`) uses $\rho = 1$, the extra factor has no visible effect on that plot; however, for $\rho \neq 1$ the literal formula `betaOnePaperCxt` violates the self-similar scaling $\eta = x/t$ and fails to solve the governing power-law diffusion equation $\rho c_p\,\partial_t C = \partial_x(C^{-1}\,\partial_x C)$.
   - **Formalized counterexample and repair**: In [SelfSimilarBetaOne.lean](Papers/arxiv_2310_01466/SelfSimilarBetaOne.lean), `betaOnePaperCxt_pos_at_one` and `not_isPowerLawDiffusionSol_betaOnePaperCxt` prove that `betaOnePaperCxt 2 1 1 5` is strictly positive at $(x,t) = (1,1)$ yet does not satisfy `IsPowerLawDiffusionSol 2 1 1 (-1)` at $(1,1)$. Replacing the linear argument $1 + c_1 \rho (x/t)$ by $1 + c_1 (x/t)$ yields `betaOneSol ρ cp c₁ c₂ x t = (1 / t) * betaOnePaperShape ρ cp c₁ c₂ (x / t)`, which is proved to solve the PDE in `isPowerLawDiffusionSol_betaOneSol` (and globally for all $x \in \mathbb{R}$, $t > 0$ on the Figure 2 parameter set in `isPowerLawDiffusionSol_betaOneSol_fig2`).

2. **Explicit domain, convergence, and positivity hypotheses in Subsection 2.3**
   - In Subsection 2.3.1, Eq. (16) (`non-linear-diffusion-5h.tex:365-370`) expresses the $\beta = 0$ quadrature via ${}_2F_1\!\left(\frac{1}{2}, \frac{1+n}{2+n}; 1 + \frac{1+n}{2+n}; \frac{2\rho c_p f(\eta)^{2+n}}{c_1}\right)$. Because Mathlib's `₂F₁` is defined as the hypergeometric power series (taking `0` outside the unit disk and at non-positive integer third parameters), `hasDerivAt_betaZeroHypergeometricImplicit` and `isSelfSimilarPowerLawODE_of_betaZeroHypergeometricImplicit` in [SelfSimilarBetaZero.lean](Papers/arxiv_2310_01466/SelfSimilarBetaZero.lean) explicitly assume $|2 \rho c_p f(\eta)^{2+n} / c_1| < 1$, the real-radicand sign condition $0 < n(2+n)c_1$, and the non-pole condition $(1+n)/(2+n) \notin -\mathbb{N}$ (which also prevents $1 + n = 0$ in the denominator); `exists_betaZeroHypergeometricImplicit_sol` provides an unconditional non-vacuity witness via the local inverse function theorem.
   - In Subsection 2.3.2, Eqs. (25)–(26) (`non-linear-diffusion-5h.tex:455-456`) state $\rho c_p > c_1^2 c_2 \implies \eta_* > 0$ and $\rho c_p < c_1^2 c_2 \implies \eta_* < 0$ without explicitly stating $c_1 > 0$, $c_2 > 0$, and $\rho c_p > 0$. Both `betaOnePaperCriticalPoint_pos` and `betaOnePaperCriticalPoint_neg` make these positivity hypotheses explicit, and `not_betaOnePaperCriticalPoint_neg_of_c1_neg` confirms on Figure 1's green parameter set $(1, 1, -2, 5)$ that $\rho c_p < c_1^2 c_2$ yields $\eta_* > 0$ when $c_1 < 0$.

3. **Explicit Lambert-$W$ solution and implicit quadrature for the $n = 1$ traveling wave (Subsection 2.4, `non-linear-diffusion-5h.tex:536-537`)**
   - For $n = 1$, the manuscript remarks in prose (`non-linear-diffusion-5h.tex:536-537`) that the solution is expressible via the Lambert-$W$ function ("with the pure argument of $\omega$ plus a function of $\omega$") and diverges at large $x$ and $t$, without displaying an explicit formula. Evaluating and inverting the quadrature integral in Eq. (32) (`non-linear-diffusion-5h.tex:531`) at $n = 1$ yields the implicit logarithmic relation `travelingWaveLinearCondImplicit` and the explicit Lambert-$W$ profile
     $$g(\omega) = -\frac{c_1 a}{\rho c_p c}\left(1 + W_0\!\left(-\frac{1}{c_1 a} e^{-1 - \frac{(\rho c_p c)^2}{c_1 a^2}(\omega + c_2)}\right)\right).$$
     [TravelingWaveSolutions.lean](Papers/arxiv_2310_01466/TravelingWaveSolutions.lean) formalizes both the implicit relation (`isTravelingWavePowerLawODE_of_travelingWaveLinearCondImplicit`) and the explicit principal-branch profile `travelingWaveLinearCondLambertWShape` / `travelingWaveLinearCondLambertWSol` (via `Real.lambertW` from `PaperLib.Analysis.SpecialFunctions.LambertW`), proving ODE and PDE satisfaction (`isTravelingWavePowerLawODE_travelingWaveLinearCondLambertWShape`, `isPowerLawDiffusionSol_travelingWaveLinearCondLambertWSol`), divergence to $+\infty$ as $\omega \to +\infty$ for $\rho c_p c > 0, c_1 < 0, a > 0$ (`tendsto_travelingWaveLinearCondLambertWShape_atTop`), and a global positive witness (`isPowerLawDiffusionSol_travelingWaveLinearCondLambertWSol_witness`).

## Source & Attribution

- **Title**: *Analytic solutions for irregular diffusion equations with concentration dependent diffusion coefficients*
- **Author(s)**: I. F. Barna, L. Matyas
- **Copyright**: Copyright © 2023 I. F. Barna, L. Matyas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.01466 (`arXiv:2310.01466v2`); arXiv cond-mat.stat-mech (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All results are formalized in Lean 4 (`v4.36.0`) and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry` placeholders:

- **Governing PDEs and self-similar reduction (Sections 1 & 2.1, Eqs. (1)–(11))**: Classical pointwise solution predicates for the 1D linear diffusion equation $\partial_t C = D\,\partial_{xx} C$ and the power-law concentration-dependent diffusion equation $\rho c_p\,\partial_t C = \partial_x(a\,C^n\,\partial_x C)$, together with the equivalence between the PDE (at $a = 1$) and the reduced ODE under the self-similar Ansatz $C(x,t) = t^{-\alpha} f(x t^{-\beta})$ and scaling balance $\alpha = (1 - 2\beta)/n$.
- **Constant-diffusivity (`n = 0`) Hermite–Gaussian family (Subsection 2.2, Eqs. (12)–(14))**: Verification that the fundamental Gaussian profile and the higher even and odd Hermite–Gaussian profiles solve the linear diffusion equation, along with their spatial-derivative recurrence relations.
- **Self-similar solutions for `β = 0, n ≠ 0` (Subsection 2.3.1, Eqs. (15)–(20))**: First-integral energy invariant $E_0(\eta) = n(2+n)(f(\eta)^n f'(\eta))^2 + 2\rho c_p f(\eta)^{n+2}$, differentiation of the Gauss hypergeometric implicit relation via power series and contiguous identities to establish ODE satisfaction for positive non-flat twice-differentiable branches (plus a local-inverse non-vacuity witness), the $c_1 = 0$ algebraic profile, and the $n = -1, \alpha = -1$ rational spacetime solution $C(x,t) = 2t / (\rho c_p (x + c_2)^2)$.
- **Self-similar solutions for `β = 1, n = -1` (Subsection 2.3.2, Eqs. (21)–(27) & Figures 1–2)**: Derivative, critical point $\eta_* = c_1^{-1}\ln(\rho c_p / (c_1^2 c_2))$, sign criteria, Figure 1 peak coordinates and values, ODE satisfaction of Eq. (21), global strict positivity and PDE verification on the Figure 2 parameter set `(ρ, cp, c₁, c₂) = (1, 0.1, 15, 0.7)`, and a counterexample and repair for the misprinted extra factor of $\rho$ in Eq. (27) (see `## Formalization Notes`).
- **Traveling wave solutions (Subsection 2.4, Eqs. (29)–(34) & Figure 3)**: Traveling wave Ansatz $C(x,t) = g(x + c t)$, reduced ODE, momentum first integral and implicit quadrature, the $n = 0$ exponential front, the $n = 1$ implicit logarithmic relation and explicit Lambert-$W$ solution with divergence analysis, and the $n = -1$ closed-form solutions together with strict positivity and PDE verification on the Figure 3 parameter regime.

Non-mathematical prose remarks, qualitative comparisons of unsolvable Ansätze ($\sin T$, Lorentzian, exponential conductivity), and rendering of figures are outside the formal theorem scope, though all parameter sets and plot bounds from Figures 1–3 are formally verified.

## Module Map

- [SelfSimilarReduction.lean](Papers/arxiv_2310_01466/SelfSimilarReduction.lean) — governing PDE predicates, self-similar reduction, and `n = 0` Gaussian/Hermite solutions (Sections 1, 2.1, 2.2).
- [SelfSimilarBetaZero.lean](Papers/arxiv_2310_01466/SelfSimilarBetaZero.lean) — `β = 0` first integral, Gauss hypergeometric implicit solution, `c₁ = 0` algebraic profile, and `n = -1` rational solution (Subsection 2.3.1).
- [SelfSimilarBetaOne.lean](Papers/arxiv_2310_01466/SelfSimilarBetaOne.lean) — `β = 1, n = -1` profile, critical point analysis, Figures 1–2, and Eq. (27) counterexample/repair (Subsection 2.3.2).
- [TravelingWaveSolutions.lean](Papers/arxiv_2310_01466/TravelingWaveSolutions.lean) — traveling wave reduction, quadrature, `n = 0, 1, -1` solutions (including Lambert-$W$ branch), and Figure 3 verification (Subsection 2.4).
