# Saddle Avoidance of Noise-Induced Transitions in Multiscale Systems

Lean 4 formalization of the mathematical definitions, dynamical-systems analyses, large-deviation quasipotential theory, finite-noise Onsager–Machlup variational formulation, and exit-distribution laws in:

> Reyk Börner, Ryan Deeley, Raphael Römer, Tobias Grafke, Valerio Lucarini, and Ulrike Feudel,  
> *Saddle avoidance of noise-induced transitions in multiscale systems*,  
> `arXiv:2311.10231v2` (`Phys. Rev. Research` **6**, L042053, 2024).

All definitions, propositions, and theorems in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled source text (`saddle-avoidance_main_prr.tex`, `arXiv:2311.10231v2`) and the formalized results proved under standard Lean axioms.

### 1. Local Minima of the Freidlin–Wentzell Quasipotential at Competing Attractors

- **Source location**: `saddle-avoidance_main_prr.tex`, line 123 (immediately following `\eqref{eq:fw-quasipotential}`).
- **Source statement**:
  > *"By definition, $V_R(\bm x_R)=0$ is the only local and thus global minimum."*
- **Note**:
  For a multistable drift $\dot{\bm x} = \bm b(\bm x)$ possessing a second asymptotically stable equilibrium $\bm x_L \neq \bm x_R$ whose basin of attraction $\mathcal{B}(\bm x_L)$ is an open neighborhood of $\bm x_L$ (in particular, the paper's bistable FitzHugh–Nagumo system `\eqref{eq:b-fhn}` with $\beta = 3$, $\bm Q = \bm I_2$, and any $\varepsilon > 0$), the reference attractor $\bm x_R$ is indeed the unique global minimizer and unique zero of $V_R$ on $\mathbb{R}^2$. However, $V_R$ cannot decrease along deterministic forward trajectories inside $\mathcal{B}(\bm x_L)$, because every initial state $\bm x \in \mathcal{B}(\bm x_L)$ flows to $\bm x_L$ at zero Freidlin–Wentzell action ($V_{\bm x}(\bm x_L) = 0$), so the triangle inequality implies
  \[
    V_R(\bm x_L) \le V_R(\bm x) + V_{\bm x}(\bm x_L) = V_R(\bm x) \qquad \text{for all } \bm x \in \mathcal{B}(\bm x_L).
  \]
  Consequently, $\bm x_L$ is a second local minimum of $V_R$ on $\mathbb{R}^2$ with strictly positive value $V_R(\bm x_L) > 0$ (whereas $\bm x_R$ is the unique global minimum and unique local minimum with $V_R(\bm x) = 0$).
- **Formalization and counterexample**:
  - General result (`PaperLib/Probability/ActionFunctional/Quasipotential.lean`): `ProbabilityTheory.isLocalMin_fwQuasipotential_of_competing_equilibrium` proves that whenever $V_R(x) > 0$ for all $x \neq x_R$ and $\mathcal{B}(x_L)$ is a neighborhood of $x_L \neq x_R$, $V_R$ attains a strictly positive local minimum at $x_L$.
  - Concrete FHN counterexample and adjusted formulation (`Papers/arxiv_2311_10231/TransitionTheory.lean`):
    - `Papers.arxiv_2311_10231.fhnQuasipotential_eq_zero_iff` and `Papers.arxiv_2311_10231.isMinOn_univ_fhnQuasipotential_iff` prove the sharp global statement: for every $\varepsilon > 0$, $\bm x_R$ is the unique zero and unique global minimizer of $V_R$ on $\mathbb{R}^2$.
    - `Papers.arxiv_2311_10231.fhnQuasipotential_fhnLeftEq_pos`, `Papers.arxiv_2311_10231.isLocalMin_fhnQuasipotential_fhnLeftEq`, `Papers.arxiv_2311_10231.exists_other_localMin_fhnQuasipotential`, and `Papers.arxiv_2311_10231.not_forall_isLocalMin_fhnQuasipotential_eq_fhnRightEq` establish on the paper's FitzHugh–Nagumo system ($\beta = 3$, $\bm Q = \bm I_2$, $\varepsilon > 0$) that $\bm x_L \neq \bm x_R$ is a second local minimum of $V_R$ with $V_R(\bm x_L) > 0$.

## Source & Attribution

- **Title**: *Saddle avoidance of noise-induced transitions in multiscale systems*
- **Author(s)**: Reyk Börner, Ryan Deeley, Raphael Römer, Tobias Grafke, Valerio Lucarini, Ulrike Feudel
- **Copyright**: Copyright © 2023 Reyk Börner, Ryan Deeley, Raphael Römer, Tobias Grafke, Valerio Lucarini, Ulrike Feudel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.10231 (`arXiv:2311.10231v2`); DOI: https://doi.org/10.1103/PhysRevResearch.6.L042053; arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized analytical content**:
  1. **Stochastic differential equation metrics, divergence obstructions, and basins** (`PaperLib.Probability.ActionFunctional.Basic`): diffusion covariance matrices $Q(x) = \Sigma(x)\Sigma(x)^\top$, covariance-weighted norms $\|v\|_{Q(x)}$, Jacobian trace identity $\nabla \cdot b = \mathrm{tr}(Db)$, curl obstruction to gradient structure, planar hyperbolic saddle eigenvalue ratio trichotomy $\mu = |\lambda_-|/\lambda_+ \lessgtr 1 \iff \mathrm{tr}(Db(x_S)) \gtrless 0$, and forward-orbit uniqueness and openness of basins of attraction.
  2. **Freidlin–Wentzell action functional and quasipotential** (`PaperLib.Probability.ActionFunctional.Quasipotential`): $L^2$-absolutely-continuous paths, Freidlin–Wentzell action $S_T[\varphi]$, concatenation additivity, $C^1$-diffeomorphism covariance invariance, reversible gradient decomposition, smooth-path density, local Lipschitz continuity of $V_R$, strict Lyapunov positivity, local minima at competing attractors, and the basin-boundary crossing barrier identity $V_R(x_L) = \inf_{z \in \partial\mathcal{B}(x_R)} V_R(z)$.
  3. **Onsager–Machlup finite-noise action and finite-time quasipotential** (`PaperLib.Probability.ActionFunctional.OnsagerMachlup`): finite-noise divergence penalty $\tilde{S}_T^\sigma[\varphi] = S_T[\varphi] + \frac{\sigma^2}{2}\int_0^T \nabla \cdot b(\varphi_t)\,\mathrm{d}t$, small-noise convergence as $\sigma \to 0$, Dürr–Bach gradient Laplacian identity, infinite-horizon collapse $\inf_{T>0} \tilde{S}_T^\sigma = -\infty$ at contracting equilibria, and well-posedness and Hamilton–Jacobi–Bellman bounds on fixed finite horizons $T > 0$.
  4. **FitzHugh–Nagumo (`FHN`) multiscale geometry** (`Papers.arxiv_2311_10231.FitzHughNagumo`): non-gradient drift (`\eqref{eq:b-fhn}`), bistable equilibria $\bm x_{R,L} = \pm(\sqrt{2/3}, \sqrt{2/27})$ and saddle $\bm x_M = (0,0)$, Lyapunov attraction and open basins, critical manifold $C_0 = \{(u,v) : v = -u^3 + u\}$ with fold bifurcations $v_f^\pm = \pm\sqrt{4/27}$, inverse limit $\beta v = u$, exact threshold $\mu(\varepsilon, \beta) < 1 \iff 0 < \varepsilon < 1/\beta$, asymptotic scaling $\mu(\varepsilon, 3)/(2\varepsilon) \to 1$ as $\varepsilon \to 0^+$, and benchmark evaluations at $\varepsilon \in \{0.01, 0.1, 1, 10\}$.
  5. **Two competing species (`COMP`) model and Lamperti transformation** (`Papers.arxiv_2311_10231.CompetingSpecies`): Allee-effect drift with multiplicative covariance $Q(x,y) = \mathrm{diag}(x,y)$, non-gradient curl, forward invariance of $[0, \infty)^2$, exact nine-equilibrium classification ($\bm x_E, \bm x_A, \bm x_B, \bm x_{AB}$, four saddles, one repeller), scenario asymmetry between $AB \to A$ and $AB \to B$ across $\varepsilon = 1$ and $\varepsilon = 0.01$, and the Lamperti diffeomorphism $(x, y) \mapsto (2\sqrt{x}, 2\sqrt{y})$ flattening $Q$ to $I_2$ and intertwining the Itô diffusion generator.
  6. **Transition paths, danger zones, Maier–Stein Weibull exit laws, and Onsager–Machlup saddle avoidance** (`Papers.arxiv_2311_10231.TransitionTheory`, `Papers.arxiv_2311_10231.OnsagerMachlupTransition`): reactive transition paths $\bm\phi_t^{RL}$, basin-boundary crossings, rarity ratio $r_\sigma^{RL} = \langle\tau_\sigma^{RL}\rangle / \langle t_\sigma^{RL}\rangle$, global vs. local minima of $V_R$ on FHN (resolving the statement discrepancy noted in `## Formalization Notes`), danger zone $\mathcal{Z}(\sigma) = \{\bm z \in \partial\mathcal{B} : V_R(\bm z) \le V_R(\bm x^*) + \sigma^2\}$ and preservation of Kramers exponential scaling, the Maier–Stein one-sided Weibull exit distribution with unique mode on the extended scale $\mathcal{O}(\sigma^\mu)$, positive saddle divergence $\nabla \cdot \bm b_{\mathrm{FHN}}(\bm x_M) = \varepsilon^{-1} - 3 > 0 \iff \mu < 1$, unconstrained-horizon collapse vs. fixed-horizon Onsager–Machlup quasipotential $\tilde{V}_{R,T}^\sigma$, and the COMP action pullbacks in Lamperti coordinates.
- **Numerical simulations**: Monte-Carlo trajectory ensembles, gMAM instanton optimizations, OLIM4VAD quasipotential grids, and figure plots (`sa_fig1.pdf`, `sa_fig2.pdf`, `sa_fig3.png`) are numerical experiments in the source paper rather than analytical mathematical claims and are outside the scope of formal proof.

## Module Map

- `Papers/arxiv_2311_10231.lean` — Root umbrella importing all four paper modules.
- `Papers/arxiv_2311_10231/FitzHughNagumo.lean` — Deterministic, spectral, Lyapunov, and fast-slow critical-manifold geometry of the FitzHugh–Nagumo model.
- `Papers/arxiv_2311_10231/CompetingSpecies.lean` — Nine-equilibrium phase portrait, transition-scenario asymmetry, and Lamperti coordinate transformation for the two competing species model.
- `Papers/arxiv_2311_10231/TransitionTheory.lean` — Reactive transition paths, quasipotential minima, danger zones, Kramers scaling, Maier–Stein Weibull exit laws, and COMP Freidlin–Wentzell action pullback.
- `Papers/arxiv_2311_10231/OnsagerMachlupTransition.lean` — Finite-noise Onsager–Machlup variational formulation, positive saddle-divergence criterion, horizon contrast, and COMP Lamperti-coordinate Onsager–Machlup action.
- `PaperLib/Probability/ActionFunctional/Basic.lean` — Diffusion covariance metrics, divergence obstructions, planar saddle eigenvalue ratios, and forward-orbit basins.
- `PaperLib/Probability/ActionFunctional/Quasipotential.lean` — Freidlin–Wentzell action functional and quasipotential theory on $\mathbb{R}^d$.
- `PaperLib/Probability/ActionFunctional/OnsagerMachlup.lean` — Finite-noise Onsager–Machlup action functional and finite-time quasipotential theory on $\mathbb{R}^d$.
