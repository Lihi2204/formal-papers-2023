# Semantic Information in a Model of Resource Gathering Agents (`arXiv:2304.03286v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical model, information-theoretic derivations, geometric thresholds, elliptic-integral dilation formulas, and equilibrium fluctuation results of Sowinski et al., *Semantic Information in a model of Resource Gathering Agents* (`arXiv:2304.03286v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Omitted encounter-rate factor in blind-forager prose fuel expression (`main.tex`, Section III, lines 370–377 / Eq. (11))**:
   - **Compiled statement**: Immediately after noting that a blind forager ($\eta = 1$, $\mathcal{T} = 0$) encounters resources at Poisson rate $2vr / \ell_{Re}^2$, the prose in Section III (`main.tex`, lines 371–377) writes the total fuel processed over expected lifetime $\mathbb{E}_1[T]$ as $s_0 + \epsilon \mathbb{E}_1[T]$ before concluding in Eq. (11) that $V(0) = \frac{s_0/\mu}{1 - v/v^\star}$.
   - **Note**: The expression $s_0 + \epsilon \mathbb{E}_1[T]$ omits the resource encounter rate factor $2vr / \ell_{Re}^2$ (so energy $\epsilon$ is multiplied directly by time $\mathbb{E}_1[T]$ rather than expected encounters $(2vr/\ell_{Re}^2)\mathbb{E}_1[T]$, and solving $\mu V = s_0 + \epsilon V$ would give $\frac{s_0/\mu}{1 - \epsilon/\mu}$ instead of Eq. (11)).
   - **Counterexample and formalization**: On `canonicalForagerParams` (with $r = 1, R = 2, v = 1/4, \mu = 1, S = 4, \epsilon = 1, \gamma = 1, \Gamma = 1, L = 100$, so $v_\star = 1/8 < v = 1/4 < v^\star = 1/2$ and $s_0 = S/2 = 2$), `Papers.arxiv_2304_03286.blindForager_unweighted_fuel_balance_ne` (`Papers/arxiv_2304_03286/Errata.lean`) verifies $\mu V(0) = 4 \ne 6 = s_0 + \epsilon V(0)$, while `Papers.arxiv_2304_03286.blindForager_fuel_balance_iff` (`Papers/arxiv_2304_03286/SensorChannel.lean`) proves the exact rate-weighted balance
     $$\mu V = s_0 + \epsilon \left(\frac{2vr}{\ell_{Re}^2}\right) V \iff V = \frac{s_0/\mu}{1 - v/v^\star}.$$

2. **Right-boundary reflection formula in simulation details (`main.tex`, Appendix B, line 1295)**:
   - **Compiled statement**: Appendix B (`main.tex`, lines 1294–1296) states that if a position coordinate falls outside $[0, L]$, it is replaced by the reflected position in $[0, L]$: "if $x < 0$ then $x \mapsto -x$, while if $x > L$ then $x \mapsto L - x$."
   - **Note**: When $x > L$, $L - x < 0 \notin [0, L]$; the reflection across the right boundary $x = L$ back into $[0, L]$ is $x \mapsto L - (x - L) = 2L - x$.
   - **Formalization**: `Papers.arxiv_2304_03286.reflectCoord` (`Papers/arxiv_2304_03286/Model.lean`) uses $2L - x$ for $x > L$ (so `agentStep_inArena` preserves `[0, L]^2` whenever `0 ≤ v * Δt ≤ L`), and `Papers.arxiv_2304_03286.rightBoundary_literal_neg` (`Papers/arxiv_2304_03286/Errata.lean`) records $L - x < 0$ for $x > L$.

## Source & Attribution

- **Title**: *Semantic Information in a model of Resource Gathering Agents*
- **Author(s)**: Damian R Sowinski, Jonathan Carroll-Nellenback, Robert N Markwick, Jordi Piñero, Marcelo Gleiser, Artemy Kolchinsky, Gourab Ghoshal, Adam Frank
- **Copyright**: Copyright © 2023 Damian R Sowinski, Jonathan Carroll-Nellenback, Robert N Markwick, Jordi Piñero, Marcelo Gleiser, Artemy Kolchinsky, Gourab Ghoshal, Adam Frank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.03286 (`arXiv:2304.03286v2`); DOI: https://doi.org/10.1103/PRXLife.1.023003; PRX Life 1, 023003 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, equations, geometric threshold arguments, asymptotic expansions, and appendix derivations in `arXiv:2304.03286v2` under standard Lean axioms:

- **Agent-environment model and critical velocities (Section II.A, Table I, Figure 1, Eq. (1), Appendix B)**: Parameter structure $(r, R, v, \mu, S, \epsilon, \gamma, \Gamma, L)$, equilibrium resource density $n_{\mathrm{eq}} = \Gamma / (\epsilon \gamma)$ and spacing $\ell_{Re} = \sqrt{\epsilon \gamma / \Gamma}$, critical velocities $v_\star = \frac{\mu \ell_{Re}^2}{2 r S} = \frac{\epsilon}{S} v^\star$ and their swept-area harvest ratios, agent/environment state space and arena predicates on $[0, L]^2 \subset \mathbb{R}^2$ (`arenaBox`, `AgentState.InArena`, `ForagerEnv.InArena`), and the five-branch single-step agent update with reflective boundary conditions (`reflectBoundary`, `agentStep`, `agentStep_inArena`).
- **Noisy sensor channel, transfer entropy, and semantic threshold (Section II.B, Eqs. (2)–(3); Section III, Eqs. (4)–(5); Appendix C, Figure 6, Eq. (18))**: Uniform angular noise channel $\delta_\eta$ on $[-\pi\eta, \pi\eta]$ versus the isotropic angular law on $[-\pi, \pi]$, exact evaluation of the transfer entropy $\mathcal{T}_{E \to A}^\eta = \log_2(1/\eta)$ via Kullback–Leibler divergence, 2D ray-disk intersection geometry establishing the critical noise $\eta_c = \arcsin(r/R)/\pi$ and semantic threshold $\mathcal{T}_{E \to A}^c = \log_2 \pi - \log_2 \arcsin(r/R)$, deterministic target capture for $\eta \le \eta_c$, and target-miss existence for $\eta > \eta_c$.
- **Angular dilation, elliptic-integral plateau bound, and minimal viability (Section III, Eqs. (6)–(11); Appendix D, Figure 7, Eqs. (19)–(21))**: Scrambled capture distance $y\cos\theta - \sqrt{r^2 - y^2\sin^2\theta}$, angular dilation $\lambda(\theta)$, exact evaluation of the expected dilation $\lambda$ in terms of Legendre's incomplete elliptic integral of the second kind $E(\varphi \mid k^2)$ (Eq. (6)), small-noise ($\eta \to 0$, Eq. (7)) and near-collection ($y \to r^+$, Eq. (8)) asymptotic expansions, monotonicity in resource distance $y \in (r, R]$ showing $\lambda^{\max} = \lambda|_{y=R}$, the rescaled viability lower bound $1 - \lambda^{\max} \le (1 + \lambda^{\max})^{-1}$ (Eqs. (9)–(10)), and the blind-forager minimal viability $V(0) = \frac{s_0/\mu}{1 - v/v^\star}$ (Eq. (11)).
- **Equilibrium resource density and $M/M/\infty$ fluctuations (Appendix A, Eqs. (12)–(16))**: Exact exponential relaxation solution $n(t) = n_0 e^{-\gamma t} + n_{\mathrm{eq}}(1 - e^{-\gamma t})$ to $\frac{dn}{dt} = \frac{\Gamma}{\epsilon} - \gamma n$, detailed balance of the coarse-grained $M/M/\infty$ Poisson stationary law, expected resource count $\langle N \rangle = \Gamma A / (\epsilon\gamma)$ and variance $\operatorname{Var}(N) = n_{\mathrm{eq}} A$ (`eqResourceCount_variance`), and number density fluctuation $\delta n = \sqrt{\operatorname{Var}(N)} / A = \ell_{Re}^{-1} A^{-1/2}$ (`densityFluctuation`, `densityFluctuation_eq`) yielding relative density fluctuation decay $\delta n / n_{\mathrm{eq}} = \ell_{Re} A^{-1/2} \to 0$ as $A \to \infty$.

Monte Carlo simulation figures (Figures 2–5) and qualitative empirical plots are outside the scope of the formal proofs.

## Module Map

- `Papers/arxiv_2304_03286/Model.lean` — Physical parameters, critical velocities (Section II.A, Eq. (1)), agent/environment state space on $[0, L]^2$ and step dynamics with reflective boundary conditions (Section II.A, Table I, Figure 1, Appendix B), and equilibrium density ODE / $M/M/\infty$ Poisson variance and fluctuations (Appendix A, Eqs. (12)–(16)).
- `Papers/arxiv_2304_03286/SensorChannel.lean` — Noisy sensor channel and transfer entropy (Section II.B, Eqs. (2)–(3)), ray-disk collection geometry and semantic threshold (Section III, Eqs. (4)–(5); Appendix C, Figure 6, Eq. (18)), and blind-forager minimal viability (Section III, Eq. (11)).
- `Papers/arxiv_2304_03286/DilationViability.lean` — Scrambled travel distance, angular dilation, elliptic-integral expected dilation (Section III, Eq. (6); Appendix D, Figure 7, Eqs. (19)–(21)), small-noise and near-collection asymptotics (Section III, Eqs. (7)–(8)), and the viability plateau lower bound (Section III, Eqs. (9)–(10)).
- `Papers/arxiv_2304_03286/Errata.lean` — Compiling counterexamples for the prose fuel-rate omission and right-boundary reflection typo documented in `## Formalization Notes`.
- `PaperLib/Analysis/SpecialFunctions/IncompleteEllipticIntegral.lean` — Reusable library module defining Legendre's incomplete elliptic integral of the second kind $E(\varphi \mid m)$ and proving its endpoint values, monotonicity, derivatives, and asymptotic expansions.
