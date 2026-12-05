# Probing the Large Deviations for the Beta Random Walk in Random Medium (`arXiv:2307.15041v1`)

This directory contains a Lean 4 (`v4.36.0`, module system) formalization of the compiled analytical, probabilistic, and algorithmic mathematics in:

> Alexander K. Hartmann, Alexandre Krajenbrink, and Pierre Le Doussal,
> *Probing the large deviations for the Beta random walk in random medium*,
> `arXiv:2307.15041v1` (`universality-mft-large-dev-v2.tex`, compiled up to `\end{document}` together with `bibliography_ordered.tex`).

All declarations live strictly inside `namespace Papers.«arxiv-2307.15041»` and are proved completely **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero extra `axiom`s and zero `sorry`s.

## Source & Attribution

- **Title**: *Probing the large deviations for the Beta random walk in random medium*
- **Author(s)**: Alexander K. Hartmann, Alexandre Krajenbrink, Pierre Le Doussal
- **Copyright**: Copyright © 2023 Alexander K. Hartmann, Alexandre Krajenbrink, Pierre Le Doussal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.15041 (`arXiv:2307.15041v1`); arXiv cond-mat.stat-mech (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Honest Limitations

1. **All formalizable analytical, probabilistic, and Markov-chain Monte Carlo results are proved unconditionally under standard Lean axioms.**
   No extra axioms or unproved external hypotheses are introduced.
2. **Scope of the discrete-to-continuum universality argument (Section III.B–III.D & Section VI):**
   In the source paper itself (Section VI, L923–924), a rigorous probabilistic proof that the finite-time Beta random walk rate function converges as $T \to \infty$ to the rescaled continuum rate function is explicitly noted as an open question; the paper argues this universality analytically via the exact Fredholm-kernel weights $g_c(v)$ and $g_{\mathrm{RW}}(v)$. Accordingly, [`KernelAsymptotics.lean`](Papers/arxiv_2307_15041/KernelAsymptotics.lean) proves all exact analytical components stated in Section III.B–III.D: the small-$\alpha$ limit $\lim_{\alpha \to 0^+} g_{\mathrm{RW}}(v) = g_c(v)$ at fixed $v > 0$, quantitative large-$v$ asymptotic expansions for $\log \Gamma(v)$, $\psi_0(v)$, $\psi_1(v)$, and $\log(\Gamma(a+v)/\Gamma(b+v))$ up to $O(1/v^3)$, the matching leading saddle-point action $\phi(w) = 1/w - w + (w + \xi)\log w$ as $\tilde T \to \infty$ under $v = w\sqrt{\tilde T}$, and the exact Legendre rescaling identity between $\hat\Phi_\xi^{\mathrm{RW}}$, $\Phi_\xi^{\mathrm{RW}}$, and $\Psi_\xi^{\mathrm{RW}}$.
3. **Empirical simulation plots vs. analytical predictions (Section V):**
   Empirical Monte Carlo simulation curves, histogram plots, and heuristic power-law fits in Section V.A–V.D are numerical observations rather than mathematical theorems; every mathematical prediction tested in Section V is rigorously formalized, including the $\xi = 0$ variance scaling (`ContinuumVariances.lean`), convexity/non-convexity transition across $\xi_1 = \sqrt{8}$ (`PhaseTransition.lean`), first-order transition at $z^*(\xi)$ and equal-area Maxwell law (`PhaseTransition.lean`), and rigorous interval bounds for $\xi = 5$ in Section V.E (`NumericalBounds.lean`).
4. **Source statement discrepancies:**
   Five compiled-source discrepancies (annealed vs. quenched variance, the $\xi = 0$ Sokhotski–Plemelj half-residue $+z/2$, the right-tail observable $R$ vs. point occupation $Q$, branch-cut root multiplicity at $z = 0$ and for $\xi > \xi_2$, and the overall sign of $\hat\Delta(p)$) are documented with formal compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Inventory

| Module | Lines | Summary of Formalized Content |
| :--- | ---: | :--- |
| [`BetaWalk.lean`](Papers/arxiv_2307_15041/BetaWalk.lean) | 1,440 | Beta disorder product measure `betaEnvMeasure`, quenched step kernel and trajectory law, dynamic-programming recursion `quenchedProb`, right-tail `quenchedZ` and `quenchedH`, sample-averaged mean and annealed vs. quenched variance |
| [`ImportanceSampling.lean`](Papers/arxiv_2307_15041/ImportanceSampling.lean) | 1,307 | Tilted measure `tiltedEnvMeasure`, partition function `W(θ)` (finiteness for `θ ≤ 0` and `0 < θ < α` when `ξ < √(2T)`), unbiasing/histogram sandwich bounds, reversible Metropolis–Hastings and site-resampling kernels, multi-histogram ladder recovery |
| [`KernelAsymptotics.lean`](Papers/arxiv_2307_15041/KernelAsymptotics.lean) | 1,101 | Continuum & discrete Fredholm-kernel weights `g_c`, `g_RW`, small-`α` limit `g_RW → g_c`, `O(1/v³)` Stirling/polygamma ratio bounds, identical leading saddle action `ϕ(w)`, universality Legendre rescaling (`sInf_legendre_rwRateZOfContinuum`) |
| [`BranchCutRoots.lean`](Papers/arxiv_2307_15041/BranchCutRoots.lean) | 1,489 | Branch-cut equation `e^{-p²+ξ²/4} + z(p+ξ/2) = 0`, thresholds `ξ₁ = √8`, `ξ₂` (`lambertWNeg`), `z_c`, `z_{c1}`, `z_{c2}`, root selectors `branchRoot{1,2,3}`, root counts, and derivatives |
| [`JumpFunctions.lean`](Papers/arxiv_2307_15041/JumpFunctions.lean) | 950 | Jump kernel `hatDeltaPaper`, repaired `hatDelta`, branch jumps `deltaBranch{1,2,3}`, Table II (`deltaBranches`), `-∞` derivative slope `1`, branch jump ordering, and existence/uniqueness of `z*` |
| [`ContinuumCumulant.lean`](Papers/arxiv_2307_15041/ContinuumCumulant.lean) | 1,018 | Main branch `psiMainBranch` (`Ψ_ξ^0(z)`), integrability, continuity on `(z_c, ∞)`, typical value `Ψ_ξ'(0) = (1/2) Erfc(ξ/2)`, and `ξ = 0` Sokhotski–Plemelj erratum witness |
| [`ContinuumDerivatives.lean`](Papers/arxiv_2307_15041/ContinuumDerivatives.lean) | 1,138 | First-derivative kernel `psiMainDerivIntegrand`, integrability, and global differentiability of `Ψ_ξ^0` on `ℝ` for all `ξ ≥ 0` |
| [`ContinuumVariances.lean`](Papers/arxiv_2307_15041/ContinuumVariances.lean) | 1,399 | Second derivative `Ψ_ξ''(0)`, variances `continuumVarZ`, `continuumVarH`, `rwVarZ`, `rwVarH`, `±∞` limits, and derivative positivity |
| [`ZeroPositionLegendre.lean`](Papers/arxiv_2307_15041/ZeroPositionLegendre.lean) | 916 | Sharp integral `∫₀^∞ log(1+u²)/u² = π`, reflection `Ψ_0(-z) = Ψ_0(z) - z`, Table I (`ξ = 0`) Legendre bijection, `phiHatZero`, `phiZero`, strict convexity, and Beta RW scaling |
| [`MainBranchConvexity.lean`](Papers/arxiv_2307_15041/MainBranchConvexity.lean) | 908 | Positivity of `Ψ_ξ'` on `[2 z_c, 0]` and `[z_{c1}, ∞)`, uniform exponential lower bounds for `z ≤ 2 z_c`, tail upper bounds, and second-derivative kernel `psiMainSecondIntegrand` |
| [`MainBranchContinuity.lean`](Papers/arxiv_2307_15041/MainBranchContinuity.lean) | 718 | Global integrability of `psiMainSecondIntegrand` and continuity of `deriv (psiMainBranch ξ)` across all `z ∈ ℝ` (including `z_c`) for `ξ > 0` |
| [`MainBranchSecondDeriv.lean`](Papers/arxiv_2307_15041/MainBranchSecondDeriv.lean) | 1,105 | Exact `Ψ_ξ''(z)` formulas on `z > z_c` and `z < z_c` via integration by parts, strict concavity of `Ψ_ξ^0`, and `0 < Ψ_ξ'(z)` on `[z_c, ∞)` |
| [`GlaserBounds.lean`](Papers/arxiv_2307_15041/GlaserBounds.lean) | 1,088 | Glaser's improper integral identity, upper bounds on `-Ψ_ξ^0''(z)`, exact `Δ_ℓ''(z)`, and strict second-derivative signs `B₁'' < 0`, `B₂'' > 0`, `B₃'' < 0` |
| [`ContinuationBranches.lean`](Papers/arxiv_2307_15041/ContinuationBranches.lean) | 818 | Analytical continuation branches `psiBranch{1,2,3}` and `psiBranch{1,2,3}Deriv`, global `HasDerivAt` (including at `z_c` and cusp `(ξ₁, z_{c1}(ξ₁))`), coalescences, and strict derivative order |
| [`BranchRange.lean`](Papers/arxiv_2307_15041/BranchRange.lean) | 589 | Strict concavity/convexity of `B₁, B₂, B₃`, `±∞` limits, critical threshold chains `0 < Z_c < Z_{c1} < Z_{c11} < Z_{c2} < Z_{c21} < 1`, and `(0, 1)` range partition |
| [`LegendreBranches.lean`](Papers/arxiv_2307_15041/LegendreBranches.lean) | 823 | Branch inverse selectors `branchInv*`, global selector `invZCont`, rate functions `phiHatCont`, `phiCont`, `rwPhiHatCont`, `rwPhiCont`, and global differentiability `Φ̂_ξ'(Z) = -z(Z)` |
| [`LegendreTables.lean`](Papers/arxiv_2307_15041/LegendreTables.lean) | 347 | Exact branch-derivative decompositions and complete Table III (`0 < ξ ≤ ξ₁`), Table IV (`ξ₁ < ξ ≤ ξ₂`), and Table V (`ξ₂ < ξ`) Legendre bijections (`table3_subcritical_branches`, `table4_intermediate_branches`, `table5_supercritical_branches`) |
| [`PhaseTransition.lean`](Papers/arxiv_2307_15041/PhaseTransition.lean) | 988 | Convexity for `0 ≤ ξ ≤ ξ₁`, piecewise convexity/concavity and non-convexity on `[Z_{c1}, Z_{c2}]` for `ξ > ξ₁`, nonnegativity/typical minimum, `psiOpt`, `zStar`, first-order kink, equal-area Maxwell law, and Beta RW rescaled transition |
| [`NumericalBounds.lean`](Papers/arxiv_2307_15041/NumericalBounds.lean) | 450 | Verified numerical bounds at `ξ = 5`: `ξ₁ < 5`, `ξ₂ < 5`, `-216.6 < z_{c1}(5) < -216.4`, `-13.05 < z_{c2}(5) < -12.95`, and `-18 < z*(5) < -17.75` |
| [`../arxiv-2307.15041.lean`](Papers/arxiv_2307_15041/) | — | Umbrella module exporting all 19 paper modules |

## Upstream Dependencies

This formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `Mathlib.Probability.Distributions.Beta`, `Mathlib.Probability.Kernel.*`, `Mathlib.Analysis.Convex.*`
- `TauCeti.Probability.Process.MarkovChain`, `TauCeti.Probability.Distributions.Beta.Basic`, `TauCeti.Analysis.SpecialFunctions.Erf`, `TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma`, `TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic`, `TauCeti.MeasureTheory.Integral.RpowLaplace`
- `PaperLib.Analysis.SpecialFunctions.{Polygamma,StirlingBinet,LambertWBranches,ComplexDilogarithm}`, `PaperLib.Probability.MonteCarlo.MetropolisHastings`

No `PaperLib/` or `TauCeti/` files were added or modified.

## Verification

On a clean checkout, build and check axioms for the entire paper umbrella via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.«arxiv-2307.15041»'
lake exe axioms --module 'Papers.«arxiv-2307.15041»'
```

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source of `arXiv:2307.15041v1` (`universality-mft-large-dev-v2.tex`, inspected strictly up to `\end{document}` across compiled files), together with the repaired definitions/statements formalized in `Papers.«arxiv-2307.15041»` and their Lean 4 counterexample theorems.

---

### 1. Sample-Averaged Quenched Variance vs. Annealed Variance (Section II, L185–190)

* **Compiled source statement:** Following the transition probabilities in Eq. (4) (L175–181), Section II (L185–190) states $\overline{\langle X(t) \rangle} = \bar v t$ and $\overline{\langle X(t)^2 \rangle^c} = \bar D t$ with $\bar v = (\alpha - \beta)/(\alpha + \beta)$ and $\bar D = 4\alpha\beta / (\alpha + \beta)^2$.
* **Discrepancy:** With $\langle X(t)^2 \rangle^c = \langle X(t)^2 \rangle - \langle X(t) \rangle^2$ denoting the quenched connected second moment in a fixed sample $\omega$, its sample average already differs from $\bar D t$ at $t = 1$: since $w_{0,0} \sim \mathrm{Beta}(\alpha, \beta)$ is random, $\mathbb{E}[\langle X(1)^2 \rangle_w - \langle X(1) \rangle_w^2] = \mathbb{E}[4 w_{0,0}(1 - w_{0,0})] = 4\alpha\beta / ((\alpha+\beta)(\alpha+\beta+1)) < \bar D$. By contrast, $\bar D t$ equals the *annealed* position variance $\mathbb{E}[\langle X(t)^2 \rangle_w] - (\mathbb{E}[\langle X(t) \rangle_w])^2$ for all $t \in \mathbb{N}$ (matching the `t`-linear formula in the text when read as the annealed variance).
* **Formalization and counterexample ([`BetaWalk.lean`](Papers/arxiv_2307_15041/BetaWalk.lean)):**
  * [`annealed_variance_eq_sampleDiffusion_mul_time`](Papers/arxiv_2307_15041/BetaWalk.lean) proves the exact annealed variance identity $\mathbb{E}[\langle X(t)^2 \rangle_w] - (\mathbb{E}[\langle X(t) \rangle_w])^2 = \bar D t$ for all $\alpha, \beta > 0$ and $t \in \mathbb{N}$.
  * [`sample_avg_quenchedVar_one`](Papers/arxiv_2307_15041/BetaWalk.lean) proves that for all $\alpha, \beta > 0$,
    $$\mathbb{E}[\mathrm{quenchedVar}(\omega, 1)] = \frac{4\alpha\beta}{(\alpha+\beta)(\alpha+\beta+1)} < \bar D \cdot 1.$$

---

### 2. Sokhotski–Plemelj Half-Residue `+z / 2` at `ξ = 0` (Section III.E, Eq. (36), L540–547; Appendix A.1, Eq. (A2), L1144–1150)

* **Compiled source statement:** Section III.E (Eq. (36), L540–547) and Appendix A.1 (Eq. (A2), L1144–1150) write for all $\xi \ge 0$
  $$\Psi_\xi(z) = -\dashint_\mathbb{R} \frac{\mathrm{d}q}{2\pi} \frac{\mathrm{Li}_2\!\left(z(\mathrm{i}q - \tfrac{\xi}{2}) e^{-q^2 - \xi^2/4}\right)}{(\mathrm{i}q - \tfrac{\xi}{2})^2},$$
  noting that the principal value is required only at $\xi = 0$ and stating that at $\xi = 0$ the dilogarithm does not have a branch cut on the real axis.
* **Discrepancy:** At $\xi = 0$, the integrand $q \mapsto \mathrm{Re}\!\left(-\frac{\mathrm{Li}_2(\mathrm{i} z q e^{-q^2})}{(\mathrm{i}q)^2 \cdot 2\pi}\right)$ is strictly even in $z$ by Schwarz reflection of $\mathrm{Li}_2$ (`psiMainIntegrand_zero_neg`). Consequently, the principal-value integral alone (`literalPsiZeroIntegral`) is an even function of $z$ (`literalPsiZeroIntegral_even`) with derivative $0$ at $z = 0$ (`hasDerivAt_literalPsiZeroIntegral_zero`), contradicting $\Psi_0'(0) = Z_{\mathrm{typ}} = \frac{1}{2}\mathrm{erfc}(0) = \frac{1}{2}$ (Section III.E, $Z_{\mathrm{typ}}$, L577–579) and failing to match the $\xi \to 0^+$ limit of $\Psi_\xi^0(z)$.
* **Formalization and counterexample ([`ContinuumCumulant.lean`](Papers/arxiv_2307_15041/ContinuumCumulant.lean), [`ZeroPositionLegendre.lean`](Papers/arxiv_2307_15041/ZeroPositionLegendre.lean)):**
  * [`psiMainBranch`](Papers/arxiv_2307_15041/ContinuumCumulant.lean) includes the Sokhotski–Plemelj half-residue $+z/2$ at $\xi = 0$ (`psiMainBranch_zero_param`), restoring $\Psi_0'(0) = \frac{1}{2}\mathrm{erfc}(0) = \frac{1}{2}$ (`hasDerivAt_psiMainBranch_zero`, `deriv_psiMainBranch_zero`), the reflection law $\Psi_0(-z) = \Psi_0(z) - z$ (`psiMainBranch_zero_neg`), and the Table I Legendre bijection (`table1_bijection`).
  * [`deriv_literalPsiZeroIntegral_zero_ne`](Papers/arxiv_2307_15041/ContinuumCumulant.lean) proves `deriv literalPsiZeroIntegral 0 ≠ TauCeti.Real.erfc (0 / 2) / 2` (since the left-hand side is $0$ while the right-hand side is $1/2$).

---

### 3. Cumulative Right Tail `R` vs. Point Occupation `Q` in Eq. (40) (Section IV.A, L618–622)

* **Compiled source statement:** After defining $Z = \mathbb{P}(X(T)/\sqrt{T/2} > \xi)$ in Eq. (6) (Section II, L198) and the cumulative right-tail sum $R(X \mid T) = \sum_{X' > X} Q(X' \mid T)$ in Section IV.A (L613–616), Eq. (40) (L620) prints $Z = Q(\lfloor \sqrt{T/2}\,\xi \rfloor \mid T)$ instead of $R(\lfloor \sqrt{T/2}\,\xi \rfloor \mid T)$.
* **Discrepancy:** Evaluating $Q(X \mid T)$ at the cutoff site $X = \lfloor \sqrt{T/2}\,\xi \rfloor$ gives the point probability $\mathbb{P}(X(T) = X)$ rather than the strict right-tail probability $\mathbb{P}(X(T) > X)$ needed for $Z_\xi(T)$ in Eq. (6) and for $Z_{\mathrm{typ}}(0) = \frac{1}{2}$.
* **Formalization and counterexamples ([`BetaWalk.lean`](Papers/arxiv_2307_15041/BetaWalk.lean)):**
  * [`quenchedZ_eq_quenchedRightTail`](Papers/arxiv_2307_15041/BetaWalk.lean) proves $Z_\xi(T) = R(\lfloor \sqrt{T/2}\,\xi \rfloor \mid T)$ for every $T > 0$ and environment $\omega$.
  * [`quenchedZ_zero_one_ne_quenchedProb`](Papers/arxiv_2307_15041/BetaWalk.lean) proves at $\xi = 0$, $T = 1$ that $Z_0(1)(\omega) = w_{0,0} > 0 = Q(0 \mid 1)(\omega)$ for every environment $\omega$ taking values in $(0, 1)$; [`quenchedZ_zero_two_const_ne_quenchedProb`](Papers/arxiv_2307_15041/BetaWalk.lean) proves at $\xi = 0$, $T = 2$ on the constant environment $\omega \equiv 3/4$ that $Z_0(2) = 9/16 \neq 3/8 = Q(0 \mid 2)$.

---

### 4. Root Multiplicity of Eq. (A5) at `z = 0` and for `ξ > ξ₂` (Appendix A.1, L1224–1231)

* **Compiled source statement:** Following Eq. (A5) ($e^{-p^2 + \xi^2/4} + z(p + \xi/2) = 0$), Appendix A.1 (L1225–1226) states: "For $z_c \le z \le 0$, there is always one positive zero to Eq. (A5) denoted $p_1 = p_1(z, \xi)$."
* **Discrepancy (two parts):**
  1. At the right endpoint $z = 0$, the equation reduces to $e^{-p^2 + \xi^2/4} = 0$, which has no real solutions for any $\xi \in \mathbb{R}$. (Consistent with Table II, where $\Delta(z) = 0$ for all $z > z_c$ and $z = 0$ is not needed to determine a branch jump.)
  2. For $\xi > \xi_2 \simeq 3.13395$, one has $z_{c1}(\xi) < z_c(\xi) < z_{c2}(\xi) < 0$ (as shown in the third column of Table II and proved in `zCrit_lt_zCrit2_of_gt_xi2`). Therefore, on the open subinterval $z \in (z_c(\xi), z_{c2}(\xi)) \subset [z_c(\xi), 0)$, Eq. (A5) actually has *three* real roots $p_1 > 0 > p_2 > p_3 > -\xi/2$, not a unique positive root; only the largest root $p_1$ is positive, while $p_2, p_3 \in (-\xi/2, 0)$ generate the additional Table II and Table V sub-branches $\Delta_2 - \Delta_1$ and $\Delta_3 - \Delta_1$.
* **Formalization and counterexamples ([`BranchCutRoots.lean`](Papers/arxiv_2307_15041/BranchCutRoots.lean)):**
  * [`branchCutLHS_zero_pos`](Papers/arxiv_2307_15041/BranchCutRoots.lean) and [`not_exists_branchCutLHS_zero`](Papers/arxiv_2307_15041/BranchCutRoots.lean) prove that no real root exists at $z = 0$.
  * [`three_roots_with_pos_and_neg_of_gt_xi2`](Papers/arxiv_2307_15041/BranchCutRoots.lean) proves that whenever $\xi > \xi_2$ and $z \in (z_c(\xi), z_{c2}(\xi))$, there exist three distinct roots $p_3 < p_2 < 0 < p_1$ of `branchCutLHS ξ z p = 0`.

---

### 5. Overall Sign of the Jump Kernel $\hat\Delta(p)$ in Eq. (A4) (Appendix A.1, L1208–1214)

* **Compiled source statement:** Appendix A.1 (Eq. (A4), L1208–1214) prints
  $$\hat\Delta(p) = \frac{1}{\xi}\left[-(\xi^2+2)(\log\xi - \log(\xi+2p)) + 2p(p-\xi) - \frac{4p}{\xi+2p}\right].$$
* **Discrepancy:** Evaluating `hatDeltaPaper` with this printed sign along the $z \to -\infty$ root ($p_1(z,\xi)$ for $0 < \xi \le \xi_1$, or $p_3(z,\xi)$ for $\xi > \xi_1$, both tending to $-\xi/2$) gives $\frac{\mathrm{d}}{\mathrm{d}z} \hat\Delta_{\mathrm{paper}}(\xi, p_\ell(z, \xi)) \to -1$ as $z \to -\infty$. Since $\Psi^0{'}(z) \to 0$ as $z \to -\infty$ (`tendsto_deriv_psiMainBranch_atBot`), using the printed sign produces $\Psi'(-\infty) = -1 < 0$, contradicting $\Psi'(-\infty) = +1$ (Fig. 10, L1132) and preventing $Z = \Psi'(z)$ from mapping into $(0, 1)$.
* **Formalization and counterexamples ([`JumpFunctions.lean`](Papers/arxiv_2307_15041/JumpFunctions.lean), [`BranchRange.lean`](Papers/arxiv_2307_15041/BranchRange.lean)):**
  * [`tendsto_deriv_hatDeltaPaper_branchRoot1_atBot_of_le_xi1`](Papers/arxiv_2307_15041/JumpFunctions.lean) and [`tendsto_deriv_hatDeltaPaper_branchRoot3_atBot_of_gt_xi1`](Papers/arxiv_2307_15041/JumpFunctions.lean) prove that the printed formula `hatDeltaPaper` gives derivative limit $-1$ as $z \to -\infty$, and [`eventually_deriv_hatDeltaPaper_branchRoot1_neg_of_le_xi1`](Papers/arxiv_2307_15041/JumpFunctions.lean) and [`eventually_deriv_hatDeltaPaper_branchRoot3_neg_of_gt_xi1`](Papers/arxiv_2307_15041/JumpFunctions.lean) show it becomes strictly negative for all sufficiently negative $z$.
  * [`hatDelta`](Papers/arxiv_2307_15041/JumpFunctions.lean) defines the negated kernel `-hatDeltaPaper`, proving $\Delta_1'(-\infty) = +1$ (`tendsto_deriv_deltaBranch1_atBot_of_le_xi1`), $\Delta_3'(-\infty) = +1$ (`tendsto_deriv_deltaBranch3_atBot_of_gt_xi1`), strict positivity $B_\ell'(z) \in (0, 1)$ on all Tables III–V branches, and the first-order transition $z^*(\xi)$ (`PhaseTransition.lean`).
