# Formalization of `arXiv:2306.14224v1`

Complete Lean 4 formalization of Łukasz Stettner, *Long run stochastic control problems with general discounting* (`arXiv:2306.14224v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source: `Ge.tex` (`arXiv:2306.14224v1`, Łukasz Stettner, *Long run stochastic control problems with general discounting*).

---

### 1. Missing $\|c\|_{sp}$ Scaling Factor in Corollaries 2 and 5 (`Ge.tex`, lines 188 & 286)

- **Source location**: `Ge.tex` (`arXiv:2306.14224v1`), Corollary 2 (line 188) and Corollary 5 (line 286).
- **Note**: Both corollaries state the span bound $\|w\|_{sp} \le \frac{1}{1 - \Delta}$ for the solution $w$ to the undiscounted Poisson equation $w(x) = c(x, u(x)) - \lambda + \int_E w(y)\,\mathbb{P}^{u(x)}(x, dy)$, omitting the factor $\|c\|_{sp}$ from Theorem 1 (line 154, where $\|w_i\|_{sp} \le \frac{\|c\|_{sp}}{1 - \Delta}$).
- **Counterexample (`erratum_cor1_cor3_unnormalized_span` in `Papers/arxiv-2306.14224/PaperValidation.lean`)**: Let $E = \mathrm{Bool}$, $U = \mathrm{Unit}$, $\mathbb{P}(x, \cdot) = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$ (which satisfies `(A.1)` with $\Delta = 0$ and `(A.2)`), and $c(x, ()) = 10 \cdot \mathbf{1}_{x = \mathrm{true}}$ ($\|c\|_{sp} = 10$). Any Poisson solution $(w, \lambda)$ satisfies $w(\mathrm{true}) - w(\mathrm{false}) = 10$, so $\|w\|_{sp} = 10 > 1 = (1 - \Delta)^{-1}$.
- **Formalized statement**: `cor1` (`Papers/arxiv-2306.14224/AverageStationary.lean`) and `cor3` (`Papers/arxiv-2306.14224/AveragePoisson.lean`) prove the sharp bound `rawSpan w ≤ rawSpan c / (1 - Δ)`, and `cor1_unit_span` / `cor3_unit_span` record the unit-span specialization when `rawSpan c ≤ 1`.

---

### 2. Continuous Extension Requirement on the Action Space $U$ in Propositions 7 & 16 and Theorem 19 (`Ge.tex`, lines 334, 591 & 709)

- **Source location**: `Ge.tex` (`arXiv:2306.14224v1`), Proposition 7 (line 334), Proposition 16 (line 591), and Theorem 19 (line 709).
- **Note**: Each result assumes only that $U$ is a compact metric space, while the proof of Proposition 7 (`Ge.tex`, line 345) invokes Tietze's extension theorem to extend a continuous restriction on a compact subset $K_m \subset E$ to a continuous function $u_m \in C(E, U)$. When $E$ is connected and $U$ is compact but disconnected, $C(E, U)$ contains only constant maps and cannot approximate discontinuous Borel measurable optimal controls in $L^1(\eta)$.
- **Counterexample (`erratum_prop1_prop5_thm5_disconnected_control` in `Papers/arxiv-2306.14224/PaperValidation.lean`)**: Let $E = [0, 1]$ (connected compact Polish space), $U = \{0, 1\} \subset \mathbb{R}$ (compact disconnected metric space), $\mathbb{P}^a(x, \cdot) = \mathrm{Leb}|_{[0, 1]}$ (satisfying `(A.3)` with $M = 1$), and $c(x, 1) = 2x - 1$, $c(x, 0) = 1 - 2x$. Every continuous $u \in C(E, U)$ is constant with $\lambda^u = 0$, whereas the measurable policy $u^*(x) = \mathbf{1}_{1/2 \le x}$ achieves $c(x, u^*(x)) = |2x - 1|$ and $\lambda \ge \frac{1}{2} > 0 = \sup_{u \in C(E, U)} \lambda^u$.
- **Formalized statement**: `prop1` (`Papers/arxiv-2306.14224/ContinuousPolicyApprox.lean`), `prop5` (`Papers/arxiv-2306.14224/RiskContinuousApprox.lean`), and `thm5` (`Papers/arxiv-2306.14224/RiskAsymptotics.lean`) include Mathlib's canonical `[TietzeExtension.{u, v} U]` typeclass, which holds for every closed convex subset of a locally convex space (such as $[0, 1]^d$ or compact convex subsets of Banach spaces).

---

### 3. Uniform-in-Action Variant of `(B.1)` in Proposition 14 and Corollaries 15 & 18 (`Ge.tex`, lines 440 & 555)

- **Source location**: `Ge.tex` (`arXiv:2306.14224v1`), condition `(B.1)` (line 440), Proposition 14 (line 555), Corollary 15, and Corollary 18.
- **Note**: Condition `(B.1)` (`Ge.tex`, line 440) bounds $\int_E e^{w(y)}\,\mathbb{P}^a(x, dy) / \int_E e^{w(y)}\,\mathbb{P}^a(x', dy) \le K$ for a **common** action $a \in U$. However, the span-contraction step in the proof of Proposition 14 (`Ge.tex`, lines 565–568) bounds the ratio across **different** actions $u_i(x)$ and $u_i(x')$. Furthermore, Corollary 18 (`cor8` in `Papers/arxiv-2306.14224/RiskSensitiveUpper.lean`) proves $I_{k,x}^{\gamma,g}(u) \le I_x^\gamma(u)$ for $\gamma > 0$ and stationary $u$ by invoking Corollary 15 (`cor7`) rather than Theorem 17 (`thm4`), and therefore inherits `RiskPoissonRegime` (`SatisfiesB1Uniform` in the `(B.1)` branch) and `PolishSpace E` from `cor7` rather than `thm4`'s single-action `SatisfiesB1`.
- **Counterexample (`erratum_prop4_cor7_nonuniform_B1` in `Papers/arxiv-2306.14224/PaperValidation.lean`)**: Let $E = U = \mathrm{Fin}\,3$ with $\mathbb{P}^a(x, \cdot) = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_a$. Since $\mathbb{P}^a(x, \cdot)$ is independent of $x$, `(A.1)` holds with $\Delta = 1/2$ and single-action `(B.1)` holds with $K = 1$ ($\ln K = 0$). For $\gamma = 1$, $u(x) = x$, and $c(x, a) = \frac{1}{2}\mathbf{1}_{a = 2}$ ($\|\gamma c\|_{sp} + \ln K = 1/2$), the normalized stationary multiplicative Poisson solution ($\inf_y w(y) = 0$) satisfies $w(0) = w(1) = 0$, $\lambda = 0$, and $e^{w(2)} = \frac{\frac{1}{2} e^{1/2}}{1 - \frac{1}{2} e^{1/2}} > 3 > e$, so $\|w\|_{sp} = w(2) > 1 > \frac{1}{2} = \|\gamma c\|_{sp} + \ln K$.
- **Formalized statement**: `prop4` (`Papers/arxiv-2306.14224/RiskSensitivePoisson.lean`), `cor7` (`Papers/arxiv-2306.14224/RiskSensitivePoisson.lean`), and `cor8` (`Papers/arxiv-2306.14224/RiskSensitiveUpper.lean`) formalize the regime `RiskPoissonRegime P c Δ γ`, which requires either uniform-in-action `(B.1)` (`SatisfiesB1Uniform P K`, implied by `(A.3)` with $K = M^2$ via `SatisfiesA3.satisfiesB1Uniform_sq`) or the small-risk condition `(B.2)` (`SatisfiesB2 c Δ γ`).

## Source & Attribution

- **Title**: *Long run stochastic control problems with general discounting*
- **Author(s)**: Łukasz Stettner
- **Copyright**: Copyright © 2023 Łukasz Stettner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.14224 (`arXiv:2306.14224v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations are isolated inside `namespace Papers.«arxiv-2306.14224»` and built directly on canonical `Mathlib` and `PaperLib` carriers:
- Controlled transition kernels: `ProbabilityTheory.Kernel (E × U) E` with `IsMarkovKernel`
- Trajectories and empirical laws: `ProbabilityTheory.Kernel.traj` (`Ionescu–Tulcea`), `MeasureTheory.Measure`, `MeasureTheory.ProbabilityMeasure`
- Continuous and measurable observables: `BoundedContinuousFunction` (`E →ᵇ ℝ`), `ContinuousMap` (`C(E, U)`), `TietzeExtension` (`Mathlib.Topology.TietzeExtension`)
- Ergodic contraction & minorization: `ProbabilityTheory.dobrushinCoeff`, `ProbabilityTheory.IsDoeblinMinorized` (`PaperLib.Probability.Coupling.DoeblinMinorization`)

Every theorem, proposition, lemma, corollary, and remark in Sections 1–5 of `Ge.tex` is formalized with full proofs under standard Lean axioms. Three minor hypothesis refinements needed for universal soundness are documented with compiling counterexamples in `## Formalization Notes` and `Papers/arxiv-2306.14224/PaperValidation.lean`.

## Section-to-Module Mapping

| Paper Section (`Ge.tex`) | Paper Results | Lean Module(s) |
|---|---|---|
| Section 1 (Preliminaries & Functionals) | General discounts $\phi$, hyperbolic discounting, `(A.1)`–`(A.3)`, `(B.1)`–`(B.2)`, functionals $J_{k,x}^g, I_{k,x}^{\gamma,g}, J_x, I_x^\gamma$, value functions $v^g, v^{\gamma,g}, v, v^\gamma$ | `Defs.lean` |
| Sections 2–3 (Span-Norm Spaces) | Quotient Banach spaces $C_{sp}$ and $B_{sp}$ of bounded continuous and bounded measurable sequences | `SpanBanach.lean`, `TimeSpanBM.lean` |
| Section 2 (Average & General Discounted Control) | Theorem 1 (`thm1`), Corollary 2 (`cor1`), Remark 1 (`abel_discounted_reward_bounds`), Theorem 3 (`thm2`), Corollary 4 (`cor2`), Corollary 5 (`cor3`), Corollary 6 (`cor4`), Proposition 7 (`prop1`) | `AverageBellman.lean`, `AverageStationary.lean`, `AveragePoisson.lean`, `ContinuousPolicyApprox.lean` |
| Section 3 (Risk-Sensitive Control) | Proposition 8 (`prop2`), Lemma 9 (`lem1`), Corollary 10 (`cor5`), Proposition 11 (`prop3`), `(iiwi)` (`iiwi`), `(crineq)` (`crineq`), Theorem 12 (`thm3`), Corollary 13 (`cor6`), Proposition 14 (`prop4`), Corollary 15 (`cor7`), Theorem 17 (`thm4`), Corollary 18 (`cor8`), Remark 5 (`rem5`) | `RiskSensitiveBellman.lean`, `RiskSensitiveBounds.lean`, `RiskSensitiveTower.lean`, `RiskSensitiveSolutions.lean`, `RiskSensitiveStationary.lean`, `PoissonExpBounds.lean`, `RiskSensitivePoisson.lean`, `RiskSensitiveUpper.lean` |
| Section 5 (Appendix: Large Deviations) | Lemma 20 (`alem1_compact`, `alem1_of_satisfiesD1`), Theorem 21 (`athm1_compact`, `athm1_closed`), Lemma 22 (`linv`), Lemma 23 (`alem3_compact`, `alem3_of_satisfiesD1`) | `LargeDeviations.lean`, `LargeDeviationErgodic.lean`, `LargeDeviationInvariant.lean` |
| Section 4 (Continuous Approximation & Vanishing Risk) | Proposition 16 (`prop5`), Theorem 19 (`thm5`) | `RiskContinuousApprox.lean`, `RiskAsymptotics.lean` |
| Validation & Formalization notes Counterexamples | `intended_domain_nonvacuous`, `erratum_cor1_cor3_unnormalized_span`, `erratum_prop1_prop5_thm5_disconnected_control`, `erratum_prop4_cor7_nonuniform_B1` | `PaperValidation.lean` |
| Umbrella Entrypoint | Re-exports all 21 modules | `Papers/arxiv-2306.14224.lean` |
