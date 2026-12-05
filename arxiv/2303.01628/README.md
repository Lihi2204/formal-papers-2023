# Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic Systems

Lean 4 formalization of Weiqiao Han, Ashkan Jasour, and Brian Williams, *Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic Systems* (`arXiv:2303.01628v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This formalization covers every mathematical definition, problem formulation, exact moment-propagation theorem, deterministic optimization equivalence, and analytical case-study model across Sections 2–7 of `arXiv:2303.01628v2`:

1. **Notation, Tubes, Feedback, and Covariance Objective (Sections 2–4)**:
   - Standard multivariate polynomials (`MvPolynomial`), univariate trigonometric polynomials (`TrigPoly`), and mixed trigonometric polynomials (`MixedTrigPoly`), together with raw multivariate moments `𝔼[∏ᵢ Xᵢ^{αᵢ}]`, graded reverse lexicographic (`grevlex`) order-2 moment sequences, and covariance/variance moment identities (`main.tex:122-143`).
   - Hyper-ellipsoid tubes `{x : (x - x*)ᵀ Q (x - x*) ≤ 1}` and hyper-cube tubes `{x : ∀ i, |xᵢ - x*ᵢ| ≤ ε}`, error states `x̄ = x - x*`, time-varying linear state-feedback controllers `u = G x̄ + u*` with box gain constraints `gᵢⱼ ∈ [aᵢⱼ, bᵢⱼ]`, and closed-loop nominal trajectory invariance (`main.tex:181-240`).
   - Weighted trace–determinant covariance objective `J(C) = w₁ tr(C) + w₂ det(C)`, nonnegativity for positive-semidefinite covariance matrices, global optimality of the Dirac delta distribution `Measure.dirac x*` concentrated on the nominal trajectory, and exact verification of the 2D error-ellipse eigenvalue trade-offs in Figure 1 (`main.tex:321-335`, `section/4obj.tex:1-36`).
2. **Exact Characteristic-Function Moment Propagation and Deterministic Equivalence (Sections 5–6)**:
   - General univariate and multivariate Euler complex-exponential linearization and characteristic-function derivative formulas implementing the Section 5 Algorithm Sketch (`section/5momprop.tex:9-24`), supported by the reusable probability module `PaperLib.Probability.Moments.TrigCharFun`.
   - Non-integrability of one-step additive Cauchy dynamics (`main.tex:191`), product-sinc characteristic functions of uniform hypercube tube distributions, closed-loop coupled state-disturbance mixed trigonometric-polynomial moment propagation `(mom_prop)` (`section/5momprop.tex:27-33`), exact equivalence between the stochastic controller optimization `(P1)` and the deterministic moment optimization `(P2)` (`main.tex:341-353`), and existence of optimal feedback gains over compact gain boxes.
3. **Robotic Case Studies (Section 7)**:
   - **Section 7.1 (1D Nonlinear Dynamics, `section/7exp/exp1.tex`)**: exact first and second moments under `x(k) ~ Uniform(x*(k) - 0.5, x*(k) + 0.5)` and `w(k) ~ 𝒩(0, 0.01)`, invariance of `𝔼[x(k+1)]` with respect to `g(k)`, unique variance-minimizing linear feedback gain (`g*(0) = -10`), and a formal counterexample and adjusted formulation for the quadratic feedback claim at `section/7exp/exp1.tex:26` (see `## Formalization Notes`).
   - **Section 7.2 (2D Vehicle, `section/7exp/exp2.tex`)**: closed-form elimination of independent Gaussian disturbances `(w_v, w_θ)`, closure of all five first- and second-order next-step moments in the `324`-element bounded monomial–trigonometric basis (`p ≤ 2`, `q ≤ 2`, at most two trigonometric factors per coordinate), uniform tube product factorization, initial-step variance reduction at `(0, 0)`, and `2 × 2` symmetric positive-semidefinite covariance eigenvalue–trace–determinant identities.
   - **Section 7.3 (Inverted Pendulum, `section/7exp/exp3.tex`)**: exact next-step mean and `2 × 2` covariance matrix `C(g₁, g₂)` under control-dependent Gaussian noise `α u(k) w`, strict quadratic convexity and unique global trace minimizer `(g₁*, g₂*)`, strict trace and determinant reduction over open-loop control at both swing-up endpoints `(-π, 0)` and `(0, 0)`, and a concrete joint probability-space witness on `ℝ × ℝ × ℝ`.

Empirical Monte Carlo particle trajectories and numerical solver tables (`Figures 2–4` and `Table 1`) are simulation outputs rather than mathematical theorems; the underlying analytical moment, covariance, and eigenvalue formulas are formalized in full.

## Module Map

- `Papers/arxiv_2303_01628.lean`: top-level umbrella module re-exporting the formalization.
- `Papers/arxiv_2303_01628/Basic.lean`: Sections 2–4 definitions, tubes, linear feedback, Dirac optimality, and Figure 1 comparisons.
- `Papers/arxiv_2303_01628/MomentPropagation.lean`: Sections 5–6 characteristic-function moment propagation `(mom_prop)`, `(P1)`–`(P2)` equivalence, and optimal gain existence.
- `Papers/arxiv_2303_01628/Experiment1.lean`: Section 7.1 1D nonlinear dynamics, optimal linear gain, and Section 7.1 quadratic feedback counterexample and repair.
- `Papers/arxiv_2303_01628/Experiment2.lean`: Section 7.2 2D vehicle dynamics, Gaussian noise elimination, and bounded `324`-element basis closure.
- `Papers/arxiv_2303_01628/Experiment2Eval.lean`: Section 7.2 uniform tube factorization, initial-step variance reduction, and `2 × 2` covariance eigenvalue relations.
- `Papers/arxiv_2303_01628/Experiment3.lean`: Section 7.3 inverted pendulum covariance optimization, swing-up endpoint reduction, and joint non-vacuity witness.
- `PaperLib/Probability/Moments/TrigCharFun.lean`: general univariate and multivariate mixed trigonometric–polynomial moment identities via characteristic-function derivatives.

## Formalization Notes

The notes below record a mathematical discrepancy identified while formalizing Weiqiao Han, Ashkan Jasour, and Brian Williams, *Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic Systems* (`arXiv:2303.01628v2`).

### 1. Non-zero Optimal Quadratic Feedback Gain in Section 7.1 (`section/7exp/exp1.tex:26`)

- **Source location**: `section/7exp/exp1.tex`, line 26 (`arXiv:2303.01628v2`).
- **Statement in source**: For the one-dimensional stochastic nonlinear system
  $$x(k+1) = x(k) + \cos(x(k))\,\Delta T + u(k)\,\Delta T + \alpha\, x^2(k)\, w(k)$$
  with $\Delta T = 0.1$, $\alpha = 0.1$, $x(0) \sim \mathrm{Uniform}(-0.5, 0.5)$, and $w(k) \sim \mathcal{N}(0, 0.01)$, Section 7.1 states that when using the quadratic state-feedback controller
  $$u(k) = g_1(k)\bigl(x(k) - x^*(k)\bigr) + g_2(k)\bigl(x(k) - x^*(k)\bigr)^2 + u^*(k),$$
  the optimal controller minimizing $\mathrm{Var}(x(k+1))$ has zero gain on the quadratic term, $g_2(k) = 0$.
- **Note**: For $x(k) \sim \mathrm{Uniform}(x^*(k) - 0.5, x^*(k) + 0.5)$ independent of $w(k) \sim \mathcal{N}(0, 0.01)$ and $\Delta T \neq 0$, let $\delta = x(k) - x^*(k) \sim \mathrm{Uniform}(-0.5, 0.5)$. Because $\delta$ is symmetric about $0$, $\mathrm{Cov}(\delta, \delta^2) = 0$, so the next-step variance decomposes into independent convex quadratics in $g_1$ and $g_2$:
  $$\mathrm{Var}\bigl(x(k+1)\bigr) = \mathrm{Var}\bigl(x(k+1)\big|_{g_1=g_2=0}\bigr) + \frac{\Delta T^2}{12} g_1^2 + 2\,\Delta T\,\mathrm{Cov}(x(k) + \Delta T \cos x(k), \delta)\, g_1 + \frac{\Delta T^2}{180} g_2^2 + 2\,\Delta T^2\,\mathrm{Cov}(\cos x(k), \delta^2)\, g_2.$$
  Hence the unique global minimizer is
  $$g_1^*(k) = -\frac{1}{\Delta T} - 12\,\mathrm{Cov}\bigl(\cos x(k),\, x(k) - x^*(k)\bigr), \qquad g_2^*(k) = -180\,\mathrm{Cov}\bigl(\cos x(k),\, (x(k) - x^*(k))^2\bigr).$$
  At the initial nominal state $x^*(0) = 0$, $\cos x(0)$ is even and non-constant on $[-0.5, 0.5]$, yielding a strictly negative covariance with $x(0)^2$:
  $$\mathrm{Cov}\bigl(\cos x(0),\, x(0)^2\bigr) = 2\cos\!\left(\frac{1}{2}\right) - \frac{11}{3}\sin\!\left(\frac{1}{2}\right) < 0.$$
  Consequently, the unique variance-minimizing quadratic gain at $x^*(0) = 0$ is strictly positive:
  $$g_2^*(0) = 660\sin\!\left(\frac{1}{2}\right) - 360\cos\!\left(\frac{1}{2}\right) > 0,$$
  which strictly reduces $\mathrm{Var}(x(1))$ below every controller with $g_2(0) = 0$.
- **Formalized counterexample and adjusted formulation (`Papers/arxiv_2303_01628/Experiment1.lean`)**:
  - **Counterexample**: `Papers.arxiv_2303_01628.exp1_quad_gain_zero_not_optimal` proves under all standing assumptions of Section 7.1 at $x^*(0) = 0$ that $(g_1, g_2) = (-10,\, 660\sin(1/2) - 360\cos(1/2))$ has $g_2 \neq 0$ and achieves strictly smaller variance $\mathrm{Var}(x(1))$ than every controller $(g_1', 0)$ with $g_2 = 0$.
  - **Formalization**: `Papers.arxiv_2303_01628.exp1_quad_optimal_gains_iff` and `Papers.arxiv_2303_01628.exp1_quad_gain_zero_optimal_iff` characterize the unique global minimizer $(g_1^*(k), g_2^*(k))$ for every $x^*(k)$ and $\Delta T \neq 0$, showing that $g_2^*(k) = 0$ holds if and only if $\mathrm{Cov}(\cos x(k), (x(k) - x^*(k))^2) = 0$ (for example, at $x^*(k) = \pi / 2$, where $\cos(\pi/2 + \delta) = -\sin \delta$ is odd in $\delta$, proved in `Papers.arxiv_2303_01628.exp1_quad_optimal_gains_pi_div_two`).

## Source & Attribution

- **Title**: *Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic Systems*
- **Author(s)**: Weiqiao Han, Ashkan Jasour, Brian Williams
- **Copyright**: Copyright © 2023 Weiqiao Han, Ashkan Jasour, Brian Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.01628 (`arXiv:2303.01628v2`); arXiv cs.RO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
