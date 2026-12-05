# Stability of Particle Trajectories of Scalar Conservation Laws and Applications in Bayesian Inverse Problems

Lean 4 formalization of `arXiv:2307.14536v1` in namespace `Papers.«arxiv-2307.14536»`.

## Formalization Notes

The notes below record statement discrepancies and hypothesis adjustments identified while
formalizing Masoumeh Dashti and Duc-Lam Duong, *Stability of particle trajectories of scalar
conservation laws and applications in Bayesian inverse problems* (`arXiv:2307.14536v1`,
`main.tex`). Where literal source statements admit counterexamples, self-contained counterexamples
are proved under standard Lean axioms in `Papers/arxiv-2307.14536/Errata.lean` or
`Papers/arxiv-2307.14536/ErrataEulerian.lean`, together with the corresponding repaired positive
theorems in `namespace Papers.«arxiv-2307.14536»`.

---

### 1. Concave Filippov Velocity Interval Endpoints (Definition 2.6, `d:FilS`, `main.tex:352-358`)

- **Source statement (`arXiv:2307.14536v1`, `main.tex:355-358`)**: In Definition 2.6 (`d:FilS`),
  the Filippov velocity inclusion (`Filippov_incl`) is written as $[w(v(x-, t)), w(v(x+, t))]$
  under Assumptions 2.5 (`as:genw`), which cover both strictly convex $f$ with non-decreasing $w$
  and strictly concave $f$ with non-increasing $w$. When $f$ is strictly concave and $w$ is
  strictly decreasing (including Lighthill–Whitham–Richards traffic flow in Section 3),
  entropy-admissible shocks satisfy $v(x-, t) < v(x+, t)$ and hence $w(v(x-, t)) > w(v(x+, t))$,
  so the literal interval $[w(v(x-, t)), w(v(x+, t))]$ is empty along every shock.
- **Counterexample**: `Papers.«arxiv-2307.14536».erratum_filippov_concave_interval_empty`
  (`Errata.lean`) verifies on the Greenshields flux $f(\rho) = \rho(1 - \rho)$ with $w(\rho) =
  1 - \rho$ and stationary compressive Kružkov shock $\rho_0(x) = \tfrac{1}{4}\mathbf{1}_{(-\infty,
  0)}(x) + \tfrac{3}{4}\mathbf{1}_{[0, \infty)}(x)$ that `literalConcaveFilippovSet w ρ t 0 = ∅`
  for all $t > 0$.
- **Formalized statement**: `Papers.«arxiv-2307.14536».filippovVelSet` (`Defs.lean`) defines the
  Filippov velocity interval with ordered endpoints
  $[\min\{w(v(x-, t)), w(v(x+, t))\}, \max\{w(v(x-, t)), w(v(x+, t))\}]$, which coincides with
  $[w(v(x-, t)), w(v(x+, t))]$ in the convex case (`filippovVelSet_eq_Icc_laxOleinik_convex`) and
  $[w(v(x+, t)), w(v(x-, t))]$ in the concave case (`filippovVelSet_concave_eq_convex`).

---

### 2. Regularity Hypotheses for Trajectory Uniqueness (Theorem 2.7, `thm:uniq_trajectory`, `main.tex:365-367`)

- **Source statement (`arXiv:2307.14536v1`, `main.tex:365-367`)**: Theorem 2.7
  (`thm:uniq_trajectory`) states uniqueness of Filippov trajectories starting at $(x_0, t_0)$
  ($t_0 > 0$) assuming only that $f$ is strictly convex (or strictly concave) and $w$ satisfies
  Assumptions 2.5 (`as:genw`, bounded, continuous, monotone). Two distinct Peano-type branching
  phenomena arise at centered rarefaction fans when either local Lipschitz regularity of $w$ or
  local uniform convexity/concavity of $f$ is omitted:
  1. **Non-Lipschitz velocity $w$**: `Papers.«arxiv-2307.14536».erratum_uniq_trajectory_nonLipschitz_w`
     (`Errata.lean`) shows that for uniformly convex Burgers flux $f(v) = v^2 / 2$ ($f'' \equiv 1$),
     bounded Riemann datum $v_0 = \mathbf{1}_{[0, \infty)}$, and bounded continuous monotone
     velocity $w(s) = \sqrt{\max(0, \min(1, s))}$, both $z_1(t) = 0$ and $z_2(t) = (\sqrt{t} - 1)^2$
     are Filippov trajectories from $(t_0, x_0) = (1, 0)$ on $[1, \infty)$ with $z_1(4) \ne z_2(4)$.
  2. **Degenerate strict convexity ($f''(0) = 0$)**:
     `Papers.«arxiv-2307.14536».erratum_uniq_trajectory_nonUniformConvex_f` (`Errata.lean`) shows
     that for smooth strictly convex flux $f(v) = v^4 / 4$, $1$-Lipschitz bounded monotone velocity
     $w(s) = \max(-1, \min(1, s))$, and centered rarefaction solution $v(t, x) = \max(0, \min(1,
     x/t))^{1/3}$, both $z_1(t) = 0$ and $z_2(t) = \max(0, t^{2/3} - 1)^{3/2}$ are Filippov
     trajectories from $(t_0, x_0) = (1, 0)$ on $[1, \infty)$ with $z_1(8) \ne z_2(8)$.
- **Formalized statement**: `Papers.«arxiv-2307.14536».exists_unique_filippovTrajectoryFrom_convex`,
  `exists_unique_filippovTrajectoryFrom_concave`, and `exists_unique_filippovTrajectoryFrom_gen`
  (`Trajectories.lean`) prove global existence, uniqueness, and initial-position stability on
  $[t_0, \infty)$ ($t_0 > 0$) under local uniform convexity/concavity of $f \in C^2$ on
  $[-M, M]$ together with Lipschitz regularity of $w$ on $[-M, M]$ (matching Poupaud–Rascle 1997
  and Colombo–Marson 2001).

---

### 3. Positive Density Lower Bounds vs. $L^1(\mathbb{R})$ Integrability and Cone Centering (Theorem 3.3 `thm:rate_traffic`, Theorem 4.8 `thm:conv_traffic`, Remark 4.9, `main.tex:667-677, 1323-1386`)

- **Source statements (`arXiv:2307.14536v1`, `main.tex:667-677`, `1323-1340`, `1360-1386`)**:
  1. **Domain compatibility on $\mathbb{R}$**: Theorem 3.3 (`thm:rate_traffic`), Theorem 4.8
     (`thm:conv_traffic`), and Remark 4.9 simultaneously write $\rho_0 \in L^1(\mathbb{R}) \cap
     BV(\mathbb{R})$ and $\rho_0(x) \in [m_\rho, 1]$ a.e. with $m_\rho > 0$ (and in Remark 4.9
     push a Gaussian prior on $W^{1,1}(\mathbb{R})$ forward through $F(s) = \tfrac{1}{2}e^s
     \mathbf{1}_{(-\infty, 0]}(s) + (1 - \tfrac{1}{2}e^{-s})\mathbf{1}_{(0, \infty)}(s)$). No
     measurable function bounded below a.e. by $m_\rho > 0$ belongs to $L^1(\mathbb{R})$, and
     $F \circ 0 \equiv \tfrac{1}{2} \notin L^1(\mathbb{R})$.
     - **Counterexamples**: `Papers.«arxiv-2307.14536».erratum_l1_inter_positive_lower_bound_empty`
       and `Papers.«arxiv-2307.14536».erratum_essInf_zero_of_l1_nonneg_and_sigmoid_not_l1`
       (`Errata.lean`).
  2. **Spatial centering of the domain-of-dependence window**: The initial-error estimate
     (`eq:ini_err_rho`, `main.tex:673`) and approximate observation map (`e:TrafG_N(u)`,
     `main.tex:1330`) integrate the initial-datum error over the origin-centered interval
     $[-2 L_w T, 3 L_w T]$ (corresponding to $x_0 = 0$) while allowing arbitrary initial particle
     position $x_0 \in \mathbb{R}$.
     - **Counterexample**: `Papers.«arxiv-2307.14536».erratum_rate_traffic_uncentered_cone`
       (`Errata.lean`) exhibits two profiles in $BV(\mathbb{R}; [1/4, 1])$ that coincide on
       $[-2 L_w T, 3 L_w T] = [-2, 3]$ while generating distinct trajectories from $(t_0, x_0) =
       (1/2, 10)$ with $|z(1) - \bar{z}(1)| = 1/8$.
- **Amended formulations**: `Papers.«arxiv-2307.14536».traffic_trajectory_l1_lipschitz_stability`
  and `traffic_trajectory_holder_stability` (`TrafficStability.lean`), together with
  `bayesian_posterior_rate_traffic_init`, `trafficSigmoid_comp_memBV_bounds`, and
  `integrable_trafficSigmoid_moment_of_isGaussian` (`BayesianTraffic.lean`), formulate initial
  densities in $BV(\mathbb{R})$ valued a.e. in $[m_\rho, 1]$ without the incompatible global
  $L^1(\mathbb{R})$ membership, and center the finite-propagation error interval at
  $[x_0 - 2 L_w T, x_0 + 3 L_w T]$ (yielding both $O(\psi(N))$ Lipschitz and $O(\sqrt{\psi(N)})$
  Hölder rates).

---

### 4. Perturbed Riemann Trajectory Identity Before Shock Crossing (Lemma 3.4, `l:pRiem`, `main.tex:848-875`)

- **Source statement (`arXiv:2307.14536v1`, `main.tex:868-875`)**: Lemma 3.4 (`l:pRiem`) states
  the piecewise-linear trajectory difference formula (`main.tex`, lines 871–873) for all $t > t_0$
  (and writes $w(\rho)$ in place of $w(\rho_r)$), whereas the displayed expression is the
  post-interaction formula valid after both trajectories have crossed their respective Riemann
  shocks ($t \ge t_0 + \max(\tau, \bar{\tau})$).
- **Counterexample**: `Papers.«arxiv-2307.14536».erratum_perturbed_riemann_before_crossing`
  (`Errata.lean`) shows that for two stationary Greenshields shocks at $a = 1$ and $\bar{a} = 2$
  with identical states $(\rho_l, \rho_r) = (1/4, 3/4)$ and $z_0 = \bar{z}_0 = 0$, at $t = 1/2$
  (before either shock is reached) one has $\bar{z}(1/2) - z(1/2) = 0$ whereas the right-hand side
  of the displayed formula (`main.tex`, lines 871–873) equals $2/3$.
- **Formalized statement**: `Papers.«arxiv-2307.14536».perturbedRiemann_trajectory_diff`
  (`TrafficMass.lean`) proves the exact post-crossing identity for all $t \ge t_0 + \max(\tau,
  \bar{\tau})$ with $w(\rho_r)$, and the global flux-perturbation theorems in
  `TrafficStability.lean` bypass Riemann-fan case splits entirely via Lagrangian mass conservation
  (`lagrangian_mass_conservation_avg`) and Lucier's $L^1$ stability.

---

### 5. Time-Horizon Dependence in Traffic Flux Stability (Theorem 3.5, `thm:rate_flux`, `main.tex:967-978`)

- **Source statement (`arXiv:2307.14536v1`, `main.tex:972-976`)**: Theorem 3.5 (`thm:rate_flux`)
  writes $|z(t) - \bar{z}(t)| \le C_w \varepsilon^{1/2}$ on $[t_0, T]$ with $C_w = 1 + 2(T -
  t_0)(1 + 2/m_\rho)\|w\|_{\mathrm{Lip}} + \frac{2}{m_\rho}\mathrm{TV}(\rho_0)$ depending only on
  the observation duration $T - t_0$ rather than the total evolution horizon $T$ over which the two
  entropy solutions $\rho$ and $\bar{\rho}$ drift apart on $[0, t_0]$.
- **Counterexample**: `Papers.«arxiv-2307.14536».erratum_rate_flux_literal_constant_fails`
  (`Errata.lean`) constructs $w, \bar{w} \in \Lambda$ ($\|w - \bar{w}\| = 10^{-4}$), step datum
  $\rho_0 \in BV(\mathbb{R}; [1/4, 1])$, and $[t_0, T] = [40000, 40001]$ for which
  $|z(T) - \bar{z}(T)| > 1/4 > 21/100 = C_w \varepsilon^{1/2}$.
- **Formalized statement**: `Papers.«arxiv-2307.14536».traffic_trajectory_flux_lipschitz_stability`,
  `traffic_trajectory_flux_holder_stability_of_le_one`, and
  `traffic_trajectory_flux_holder_stability` (`TrafficStability.lean`) prove the global Lipschitz
  bound $|z(t) - \bar{z}(t)| \le \frac{4 T \cdot \mathrm{TV}(\rho_0) + (T - t_0)}{m_\rho}
  \|w - \bar{w}\|_{L^\infty([0, 1])}$ for all perturbations $\varepsilon \ge 0$ (and the deduced
  $\varepsilon^{1/2}$ bound for $\varepsilon \le 1$), used directly in
  `bayesian_posterior_rate_traffic_flux` (`BayesianTraffic.lean`).

---

### 6. Eulerian Posterior Approximation Outside Large Shocks (Theorem 4.14, `sec:app_Euler`, `main.tex:1520-1529`)

- **Source statement (`arXiv:2307.14536v1`, `main.tex:1520-1529`)**: Theorem 4.14 in Section 4.4
  (`sec:app_Euler`) bounds the asymptotic Hellinger distance $d_{\mathrm{Hell}}(\mu^N, \mu) \le
  C \varepsilon$ for large $N$ when the observation points $(x_j, t_j)$ avoid the large-shock set
  $S_T^\varepsilon(u)$ (`largeShockSet`) and $S_e^N(u) \to S_e(u)$ in $L^1(\mathbb{R})$, stating
  that $C$ depends only on $J$ and $\gamma$. Two hypotheses used implicitly in the proof
  (`main.tex:1531-1539`) are needed explicitly:
  1. **Uniform one-sided Oleĭnik control on $S_e^N(u)$**: Without a uniform one-sided Oleĭnik bound
     on the approximate profiles $S_e^N(u)$ (satisfied automatically by exact Kružkov solutions with
     perturbed initial data, vanishing viscosity, and standard monotone/front-tracking schemes),
     smooth $BV$-bounded $L^1$-vanishing spikes at $(x_j, t_j)$ with zero shocks violate
     $d_{\mathrm{Hell}}(\mu^N, \mu) \le C \varepsilon$, as shown by
     `Papers.«arxiv-2307.14536».erratum_eulerian_approx_without_oleinik` (`ErrataEulerian.lean`).
  2. **Data-dependent normalization constant $Z(y)$**: Because the posterior Hellinger stability
     prefactor scales inversely with $\sqrt{Z(y)}$ ($Z(y) = \int \exp(-\Phi(u; y))\,d\mu_0$), $C$
     depends on $(J, \gamma, \mu_0, G, y)$ rather than $(J, \gamma)$ alone, as shown by
     `Papers.«arxiv-2307.14536».erratum_eulerian_approx_constant_depends_on_data`
     (`ErrataEulerian.lean`).
- **Formalized statement**: `Papers.«arxiv-2307.14536».bayesian_posterior_approx_eulerian_of_oleinik`
  (`BayesianEulerian.lean`) proves `∀ᶠ n in atTop, paperHellingerDist (μ_n n) μ ≤ C * ε` outside
  `largeShockSet` for uniformly convex $C^2$ flux $f$ under uniform a.e. lower Oleĭnik bounds on
  $v_n$, with $C = C(J, \gamma, \mu_0, G, y) > 0$ independent of $\varepsilon$, $v_n$, and $\delta$.

---

### 7. Vanishing-Viscosity Trajectory and Posterior Convergence (Theorem 2.13 `thm:cont_vis`, Theorem 4.7 `thm:p_conv-0-rate_vis`, `main.tex:535-537, 1284-1295`)

- **Source statements (`arXiv:2307.14536v1`, `main.tex:535-537, 1284-1295`)**: Theorem 2.13
  (`thm:cont_vis`) and Theorem 4.7 (`thm:p_conv-0-rate_vis`) assume the strict shock-speed
  separation condition (Assumptions 2.12, `Ass:shockspeed`) at every shock curve without explicitly
  specifying $C^3$ regularity or local uniform convexity/concavity of $f$ or local Lipschitz
  regularity of $w$.
- **Formalized statements**: `Papers.«arxiv-2307.14536».exists_viscous_ode_trajectory`,
  `tendstoUniformlyOn_vanishingViscosity_trajectory_convex`, and
  `tendstoUniformlyOn_vanishingViscosity_trajectory_concave` (`TrajectoryContinuity.lean`), together
  with `bayesian_posterior_conv_lagrangian_vis` (`BayesianLagrangian.lean`), drop the unnecessary
  `SatisfiesShockSpeedStrict` assumption while assuming `ContDiff ℝ 3 f`, local uniform
  convexity/concavity of $f$ on $[-M, M]$, and local Lipschitz continuity of $w$ on $[-M, M]$
  (which suffice for `PaperLib`'s vanishing-viscosity Oleĭnik/Kružkov convergence theorem and for
  uniqueness of the limiting Filippov trajectory).

---

### 8. Forward-Error Rate Hypothesis in General Bayesian Approximation (Theorem 4.3, `thm:app_gen`, `main.tex:1121-1134`)

- **Source statement (`arXiv:2307.14536v1`, `main.tex:1126`)**: In Theorem 4.3 (`thm:app_gen`),
  the forward-approximation hypothesis $|G(u) - G^N(u)| \le M(\|u\|_X)\psi(N)$ writes
  $\psi(N) \to \infty$ as $N \to \infty$ while concluding $d_{\mathrm{Hell}}(\mu, \mu^N) \le
  C\psi(N)$ for large $N$.
- **Formalized statement**: `Papers.«arxiv-2307.14536».hellinger_rate_covMisfitPotential_of_expMoment`
  (`BayesianGeneral.lean`) repairs the typographical error $\psi(N) \to \infty$ to $\psi(N) \to 0$
  as $N \to \infty$ (with $0 \le \psi(N)$).

---

### 9. Regularity and Oleĭnik Control in Lagrangian Initial-Data BIPs (Theorem 4.4 `t:LwpBay`, Theorem 4.5 `thm:p_conv-0-rate`, `main.tex:1182-1188, 1213-1220`)

- **Source statements (`arXiv:2307.14536v1`, `main.tex:1182-1188, 1213-1220`)**: Theorem 4.4
  (`t:LwpBay`) and Theorem 4.5 (`thm:p_conv-0-rate`) rely on the trajectory uniqueness and
  continuity results of Section 2 (Theorems 2.7 and 2.11) on $X = L^1(\mathbb{R}) \cap
  BV(\mathbb{R})$.
- **Formalized statements**: `continuous_lagrangianObsOfInit` and
  `bayesian_wellPosed_lagrangian_init` (Theorem 4.4), together with
  `bayesian_posterior_conv_lagrangian` and `bayesian_posterior_conv_lagrangian_of_oleinik`
  (Theorem 4.5) in `BayesianLagrangian.lean`, inherit the repaired `ContDiff ℝ 2 f` local uniform
  convexity and local Lipschitz $w$ hypotheses from Theorems 2.7 and 2.11; for general
  $L^1_{\mathrm{loc}}$-convergent approximating solutions $v_n \to v$,
  `bayesian_posterior_conv_lagrangian_of_oleinik` additionally includes the vanishing-error
  one-sided Oleĭnik control from Theorem 2.11.

## Source & Attribution

- **Title**: *Stability of particle trajectories of scalar conservation laws and applications in Bayesian inverse problems*
- **Author(s)**: Masoumeh Dashti, Duc-Lam Duong
- **Copyright**: Copyright © 2023 Masoumeh Dashti, Duc-Lam Duong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.14536 (`arXiv:2307.14536v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The paper studies generalized (Filippov) particle trajectories $\dot{z}(t) = w(v(z(t), t))$ driven
by entropy solutions $v$ of 1D scalar conservation laws $\partial_t v + \partial_x f(v) = 0$,
establishes qualitative uniform trajectory convergence for general convex/concave fluxes and
quantitative Hölder/Lipschitz trajectory stability for Lighthill–Whitham–Richards (LWR) traffic
flow $\partial_t \rho + \partial_x(\rho w(\rho)) = 0$, and applies these forward stability bounds
to Bayesian inverse problems (BIPs) for recovering unknown initial fields or velocity/flux
functions from discrete Lagrangian or Eulerian observations.

### Vanishing-Viscosity Input & Statement Discrepancies

- **Vanishing-viscosity theorem (`ConservationLaw.oleinik_kruzkov_vanishingViscosity`)**: The
  three vanishing-viscosity convergence theorems (Theorem 2.13 `thm:cont_vis` via
  `tendstoUniformlyOn_vanishingViscosity_trajectory_convex` and
  `tendstoUniformlyOn_vanishingViscosity_trajectory_concave`, and Theorem 4.7
  `thm:p_conv-0-rate_vis` via `bayesian_posterior_conv_lagrangian_vis`) invoke
  `ConservationLaw.oleinik_kruzkov_vanishingViscosity` (proved in `PaperLib`; S. N. Kružkov,
  *Mat. Sb.* 81(123), 1970; O. A. Oleĭnik, *Uspekhi Mat. Nauk* 12(3), 1957), supplying existence,
  maximum-principle bounds, $L^1_{\mathrm{loc}}$ convergence as $\nu \downarrow 0$, and uniform
  one-sided Oleĭnik bounds for smooth solutions of
  $\partial_t v^\nu + \partial_x f(v^\nu) = \nu \partial_{xx} v^\nu$.
- **Statement discrepancies**: Where literal statement hypotheses or constants in
  `arXiv:2307.14536v1` admit counterexamples, we prove both a concrete counterexample
  (`Errata.lean`, `ErrataEulerian.lean`) and the sharp amended theorem; see
  `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2307.14536.lean` | Root umbrella exporting all twelve modules |
| `Papers/arxiv-2307.14536/Defs.lean` | Weak, convex-entropy, and Kružkov solutions; essential BV traces; Filippov inclusions; traffic speed space $\Lambda$ (`AnchoredLipUnit`, `TrafficLambdaSet`); Hellinger, Gaussian-misfit, `largeShockSet`, and `ballEvalObs` carriers |
| `Papers/arxiv-2307.14536/Trajectories.lean` | Kružkov well-posedness (`thm:Kruzkov`), Lucier $L^1$ flux stability (`thm:Lucier`), Filippov trajectory existence, uniqueness (`thm:uniq_trajectory`), initial-position stability (`eq:stab_ini_posit`), and $\delta$-solution limits (`lem:Fil-approx`) |
| `Papers/arxiv-2307.14536/TrajectoryContinuity.lean` | Uniform Filippov trajectory convergence under $L^1_{\mathrm{loc}}$ + Oleĭnik bounds (`thm:trajectory_cont`) and vanishing-viscosity trajectory convergence (`thm:cont_vis`) |
| `Papers/arxiv-2307.14536/TrafficMass.lean` | Traffic Rankine–Hugoniot speed separation (`Lem:shockspeed`), perturbed Riemann shock trajectories (`l:pRiem`), and weak-solution spatial mollification limits |
| `Papers/arxiv-2307.14536/TrafficTracesMass.lean` | Rankine–Hugoniot trace identity along trajectories, equality of essential traces a.e. in time, and Lagrangian mass conservation along Filippov trajectories |
| `Papers/arxiv-2307.14536/TrafficStability.lean` | Global $L^1$/Lipschitz and $L^\infty$/Hölder traffic trajectory stability for initial densities (`thm:rate_traffic`) and flux/speed functions (`thm:rate_flux`), plus trajectory existence/uniqueness for concave $w \in \Lambda$ |
| `Papers/arxiv-2307.14536/BayesianGeneral.lean` | Infinite-dimensional Bayes theorem (`t:GenBay`), Gaussian-noise Bayesian well-posedness (`t:wpBay`), and forward-error posterior Hellinger rate (`thm:app_gen`) |
| `Papers/arxiv-2307.14536/BayesianLagrangian.lean` | Lagrangian initial-datum BIP well-posedness (`t:LwpBay`), posterior Hellinger & 1-Wasserstein convergence (`thm:p_conv-0-rate`, `rm_wass_con`), and vanishing-viscosity BIP convergence (`thm:p_conv-0-rate_vis`) |
| `Papers/arxiv-2307.14536/BayesianTraffic.lean` | Traffic initial-density BIP convergence rate (`thm:conv_traffic`), sigmoid pushforward & Fernique Gaussian-prior bounds, and traffic speed/flux BIP well-posedness (`t:fLwpBay`) and convergence rate (`thm:p_rate_flux`) |
| `Papers/arxiv-2307.14536/BayesianEulerian.lean` | Borel measurability and Bayesian well-posedness of discrete Eulerian trace observations (`t:EwpBay`), asymptotic $O(\varepsilon)$ posterior approximation outside `largeShockSet`, and ball-evaluation posterior rates |
| `Papers/arxiv-2307.14536/Errata.lean` | Standard-Lean-axioms counterexamples for statement discrepancies in Sections 2, 3, and 4.3 |
| `Papers/arxiv-2307.14536/ErrataEulerian.lean` | Standard-Lean-axioms counterexamples for statement discrepancies in Section 4.4 |

## Theorem & Declaration Correspondence (`main.tex`, `arXiv:2307.14536v1`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.«arxiv-2307.14536»` |
|:--- |:--- |
| Definition 2.1 (`def:weak_sol`, L210–216) | `IsScalarWeakSol1D`, `IsKruzkovEntropySolution1D.isScalarWeakSol1D` |
| Definition 2.2 (`def:entropy`, L225–231) | `IsConvexEntropyPair1D`, `IsConvexEntropySol1D`, `IsConvexEntropySol1D.isKruzkovEntropySolution1D`, `IsKruzkovEntropySolution1D.isConvexEntropySol1D` |
| Theorem 2.3 (`thm:Kruzkov`, L235–245) | `kruzkov_wellPosedness_1D`, `kruzkov1D_tendsto_l1_compact` |
| Theorem 2.4 (`thm:Lucier`, L315–321) | `lucier_flux_stability_1D` |
| Assumptions 2.5 (`as:genw`, L342–344) | `SatisfiesVelocityConvexAssump`, `SatisfiesVelocityConcaveAssump`, `SatisfiesGenVelocityAssump` |
| Definition 2.6 (`d:FilS`, L352–358) | `essLeftTrace`, `essRightTrace`, `filippovVelSet`, `IsFilippovTrajectoryOn`, `IsFilippovTrajectoryFrom` |
| Theorem 2.7 (`thm:uniq_trajectory`, L365–367) | `exists_unique_filippovTrajectoryFrom_convex`, `exists_unique_filippovTrajectoryFrom_concave`, `exists_unique_filippovTrajectoryFrom_gen` |
| Remark 2.8 (`eq:stab_ini_posit`, L369–380) | `trajectory_init_stability_convex`, `trajectory_init_stability_concave` |
| Definition 2.9 ($\delta$-solution) & Lemma 2.10 (`lem:Fil-approx`, L389–400) | `IsDeltaFilippovTrajectoryOn`, `filippovTrajectory_of_tendsto_deltaTrajectories`, `filippovTrajectory_of_tendsto_deltaTrajectories_convex`, `filippovTrajectory_of_tendsto_deltaTrajectories_concave` |
| Theorem 2.11 (`thm:trajectory_cont`, L412–414) | `tendstoUniformlyOn_filippovTrajectory_of_oleinik`, `tendstoUniformlyOn_filippovTrajectory_of_upper_oleinik`, `tendstoUniformlyOn_filippovTrajectory_convex`, `tendstoUniformlyOn_filippovTrajectory_concave` |
| Assumptions 2.12 (`Ass:shockspeed`, L524–530) | `IsolatedShockFamily`, `SatisfiesShockSpeedStrict` |
| Theorem 2.13 (`thm:cont_vis`, L535–537) | `exists_viscous_ode_trajectory`, `tendstoUniformlyOn_vanishingViscosity_trajectory_convex`, `tendstoUniformlyOn_vanishingViscosity_trajectory_concave` |
| Assumptions 3.1 (`Ass:carspeed`, L606–610) | `IsTrafficSpeed`, `trafficFlux`, `AnchoredLipUnit`, `TrafficLambdaSet` |
| Lemma 3.2 (`Lem:shockspeed`, L635–637) | `traffic_rankineHugoniotSpeed_lt_min`, `traffic_satisfiesShockSpeedStrict` |
| Theorem 3.3 (`thm:rate_traffic`, L667–677) | `lagrangian_mass_conservation_avg`, `traffic_trajectory_l1_lipschitz_stability`, `traffic_trajectory_holder_stability` |
| Lemma 3.4 (`l:pRiem`, L848–875) | `riemannShockTrajectory`, `riemannShockTrajectory_isFilippovTrajectoryOn`, `perturbedRiemann_trajectory_diff` |
| Theorem 3.5 (`thm:rate_flux`, L967–978) | `traffic_trajectory_flux_lipschitz_stability`, `traffic_trajectory_flux_holder_stability_of_le_one`, `traffic_trajectory_flux_holder_stability`, `exists_unique_trafficFilippovTrajectoryOn` |
| Theorem 4.1 (`t:GenBay`, L1066–1078) | `bayes_gibbsPosterior_rnDeriv`, `bayes_condDistrib_gibbsPosterior` |
| Theorem 4.2 (`t:wpBay`, L1082–1091) | `bayes_condDistrib_gaussianMisfit`, `hellinger_tendsto_covMisfitPotential` |
| Theorem 4.3 (`thm:app_gen`, L1121–1134) | `sq_paperHellingerDist_gibbsPosterior_le`, `paperHellingerDist_gibbsPosterior_le_of_l2`, `hellinger_rate_covMisfitPotential_of_expMoment`, `hellinger_le_of_l2_forward_bound`, `hellinger_rate_gaussianMisfit_of_l2_bound` |
| Theorem 4.4 (`t:LwpBay`, L1182–1188) | `BV1D`, `lagrangianObsOfInit`, `continuous_lagrangianObsOfInit`, `bayesian_wellPosed_lagrangian_init` |
| Theorem 4.5 (`thm:p_conv-0-rate`, L1213–1220) | `bayesian_posterior_conv_lagrangian_of_oleinik`, `bayesian_posterior_conv_lagrangian` |
| Remark 4.6 (`rm_wass_con`, L1259–1277) | `wasserstein_tendsto_of_pointwise_tendsto_gaussianMisfit`, `wasserstein_tendsto_of_isGaussian` |
| Theorem 4.7 (`thm:p_conv-0-rate_vis`, L1284–1295) | `bayesian_posterior_conv_lagrangian_vis` |
| Theorem 4.8 (`thm:conv_traffic`, L1323–1340) | `bayesian_posterior_rate_traffic_init` |
| Remark 4.9 (L1360–1386) | `trafficSigmoid`, `lipschitzWith_trafficSigmoid`, `trafficSigmoid_comp_memBV_bounds`, `integrable_trafficSigmoid_moment_of_isGaussian`, `exists_gaussian_trafficSigmoid_prior_witness` |
| Theorem 4.10 (`t:fLwpBay`, L1403–1409) | `measurableSet_trafficLambdaSet`, `trafficFluxObs`, `lipschitz_and_measurable_trafficFluxObs`, `bayesian_wellPosed_traffic_flux` |
| Theorem 4.11 (`thm:p_rate_flux`, L1420–1432) | `bayesian_posterior_rate_traffic_flux` |
| Theorem 4.13 (`t:EwpBay`, L1475–1481) | `eulerianObsOfInit`, `measurable_eulerianObsOfInit`, `bayesian_wellPosed_eulerian_init` |
| Theorem 4.14 (L1520–1529) | `largeShockSet`, `bayesian_posterior_approx_eulerian_of_oleinik` |
| Remark 4.15 (L1567–1581) | `ballEvalObs`, `abs_ballEvalObs_sub_le`, `bayesian_posterior_rate_ballEval_init`, `bayesian_posterior_rate_ballEval_flux` |

*Note on Remark 4.12 (`eq:inhom_tf`, `main.tex:1435-1444`)*: This remark is a literature comparison
citing `arXiv:2307.06190` on spatially inhomogeneous fluxes $f(x, \rho)$ and makes no mathematical
claim for the homogeneous conservation laws studied in `arXiv:2307.14536v1`.
