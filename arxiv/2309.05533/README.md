# Safe and Stable Adaptive Control for a Class of Dynamic Systems (`arXiv:2309.05533v1`)

Lean 4 formalization of the mathematical framework, stability theorems, and safety guarantees from
*Safe and Stable Adaptive Control for a Class of Dynamic Systems* by Johannes Autenrieb and
Anuradha M. Annaswamy (`arXiv:2309.05533v1`).

## Formalization Notes

The notes below record five discrepancies encountered while formalizing Johannes Autenrieb and
Anuradha M. Annaswamy, *Safe and Stable Adaptive Control for a Class of Dynamic Systems*
(`arXiv:2309.05533v1`). Each entry cites the exact compiled location in `arXiv:2309.05533v1`,
explains the discrepancy, provides a verified Lean counterexample on genuine objects satisfying the
paper's standing assumptions, and points to the amended theorem formalized in the companion Lean
modules.

---

### 1. Swapped safe-set and boundary symbols in Eqs. (2)–(3)

- **Compiled source (`arXiv:2309.05533v1`)**: Section II.A, `Basics_Safe_Systems.tex`, Eqs. `(2)`–`(3)`
  (both carrying the duplicated label `\label{Safe_set_1}`):
  $$S \triangleq \{x(t) \in \chi \mid h(x(t)) = 0\}, \qquad
    \partial S \triangleq \{x(t) \in \chi \mid h(x(t)) \ge 0\}.$$
- **Note**: The immediately preceding sentence defines $S$ as the zero-superlevel set of $h$,
  and all subsequent uses in the paper (Definitions 6–7, Sections III–V) treat
  $S = \{x \in \chi \mid h(x) \ge 0\}$ as the closed zero-superlevel set and
  $\partial S = \{x \in \chi \mid h(x) = 0\}$ as its zero-level boundary. Literally swapping the
  two conditions makes $\partial S$ contain the interior of $S$ and breaks the identity
  $\mathrm{frontier}(S) = \partial S$.
- **Lean counterexample**: `Papers.arxiv_2309_05533.literal_safe_set_eqs_false` in
  [`Preliminaries.lean`](Papers/arxiv_2309_05533/Preliminaries.lean) (for $\chi = \mathbb{R}$ and $h(x) = x$, shows
  $\{x \mid h(x) = 0\} \neq \{x \mid h(x) \ge 0\}$ and
  $\mathrm{frontier}(\{x \mid h(x) \ge 0\}) = \{0\} \neq \{x \mid h(x) \ge 0\}$).
- **Amended formalization**: `zeroSuperlevelSet`, `safeSetBoundary`, `safeSetInterior`,
  `interior_zeroSuperlevelSet_eq`, and `frontier_zeroSuperlevelSet_univ` in
  [`Preliminaries.lean`](Papers/arxiv_2309_05533/Preliminaries.lean).

---

### 2. Missing global-existence or growth hypothesis in Theorem 1 (Nagumo's theorem)

- **Compiled source (`arXiv:2309.05533v1`)**: Section II.A, `Basics_Safe_Systems.tex`, Definitions 1–2
  and Theorem `1` (`\label{Nagumos_theorem_number}`, Eq. `(7)` `\label{Nagumos_theorem}`):
  for $\dot{x} = f(x)$ and a closed set $S \subset \mathbb{R}^n$, states that $S$ is weakly
  positively invariant on $[0, \infty)$ if and only if $f(x) \in T_S(x)$ for all $x \in S$, without
  stating regularity or sublinear-growth hypotheses on $f$.
- **Note**: For a smooth vector field $f$ without a global Lipschitz or linear-growth bound,
  the tangent-cone condition $f(x) \in T_S(x)$ for all $x \in S$ ensures only local viability and
  does not prevent finite-time blowup; consequently, no globally defined solution on $[0, \infty)$
  need exist.
- **Lean counterexample**: `Papers.arxiv_2309_05533.nagumo_global_blowup_counterexample` in
  [`Preliminaries.lean`](Papers/arxiv_2309_05533/Preliminaries.lean) (for $\dot{x} = x^2$ on the closed set
  $S = [1, \infty) \subset \mathbb{R}$, proves $x^2 \in T_S(x)$ for all $x \in S$, while no
  solution starting at $x(0) = 1$ exists on $[0, \infty)$ because $x(t) = (1 - t)^{-1}$ diverges
  as $t \to 1^-$).
- **Amended formalization**: `nagumo_necessity`, `nagumo_sufficiency`, `nagumo_iff_lipschitz`,
  and `nagumo_weak_iff_lipschitz` in [`Preliminaries.lean`](Papers/arxiv_2309_05533/Preliminaries.lean) (under global
  Lipschitz continuity of $f$, where global existence and uniqueness on $[0, \infty)$ hold).

---

### 3. Matrix multiplication orientation and reference signal in adaptive laws (Eqs. 22–23 and Eq. 45)

- **Compiled source (`arXiv:2309.05533v1`)**:
  - Section III.A, `Safe_OMRAC.tex`, Eqs. `(22)`–`(23)`:
    $$\dot{\widehat{\theta}}_x = -\Gamma_x x_p e_x^T P B_p, \qquad
      \dot{\widehat{\theta}}_r = -\Gamma_r r e_x^T P B_p.$$
  - Section IV.A, `Safe_CCRM.tex`, Eq. `(45)`:
    $$\dot{\widehat{\Lambda}} = \Gamma_\Lambda \Delta u e_x^T P B_p.$$
- **Note**:
  1. In Eq. `(21)`, the control law is
     $u = \widehat{\theta}_x x_p + \widehat{\theta}_r r_s$ with $x_p \in \mathbb{R}^n$ and
     $u, r_s \in \mathbb{R}^m$, so $\widehat{\theta}_x \in \mathbb{R}^{m \times n}$,
     $\widehat{\theta}_r \in \mathbb{R}^{m \times m}$, and
     $\widehat{\Lambda} \in \mathbb{R}^{m \times m}$; likewise the quadratic-trace Lyapunov
     functions in Eq. `(26)` and Section IV.A use
     $\frac{1}{2}\mathrm{Tr}[\widetilde{\theta}_x \Gamma_x^{-1} \widetilde{\theta}_x^T \Lambda]$,
     $\frac{1}{2}\mathrm{Tr}[\widetilde{\theta}_r \Gamma_r^{-1} \widetilde{\theta}_r^T \Lambda]$,
     and $\frac{1}{2}\mathrm{Tr}[\widetilde{\Lambda} \Gamma_\Lambda^{-1} \widetilde{\Lambda}^T]$
     with $\Gamma_x \in \mathbb{R}^{n \times n}$ and
     $\Gamma_r, \Gamma_\Lambda \in \mathbb{R}^{m \times m}$. The literal products
     $-\Gamma_x x_p e_x^T P B_p$, $-\Gamma_r r e_x^T P B_p$, and
     $\Gamma_\Lambda \Delta u e_x^T P B_p$ have the transposed shapes ($n \times m$ for
     $\dot{\widehat{\theta}}_x$ when $n \neq m$) and, even in the square multi-input case
     $n = m \ge 2$ where matrix dimensions match, fail to cancel the cross terms in $\dot{V}$ and
     can yield $\dot{V} > 0$.
  2. In Eq. `(23)`, the regressor is written $r$ rather than the CBF-QP filtered reference $r_s$
     used in Eqs. `(21)`, `(24)`, `(25)`, and `(44)`.
- **Lean counterexamples**:
  - `Papers.arxiv_2309_05533.literal_omrac_adaption_law_lyapunov_counterexample` in
    [`OMRACStability.lean`](Papers/arxiv_2309_05533/OMRACStability.lean): constructs a genuine `OMRACParams 2 2` instance
    where the literal update $-\Gamma_x x_p e_x^T P B_p$ gives $\dot{V} = 9 > 0$, whereas the
    transposed update $-B_p^T P e_x x_p^T \Gamma_x$ gives
    $\dot{V} = -\frac{1}{2} e_x^T Q e_x = -1$.
  - `Papers.arxiv_2309_05533.literal_ccrm_lambda_adaption_law_counterexample` in
    [`CCRMArchitecture.lean`](Papers/arxiv_2309_05533/CCRMArchitecture.lean): constructs a genuine `CCRMParams 2 2`
    instance where the literal update $\Gamma_\Lambda \Delta u e_x^T P B_p$ gives
    $\dot{V} = 8 > 0$, whereas $B_p^T P e_x \Delta u^T \Gamma_\Lambda$ gives
    $\dot{V} = -\frac{1}{2} e_x^T Q_0 e_x = -2$.
- **Amended formalization**:
  $\dot{\widehat{\theta}}_x = -B_p^T P e_x x_p^T \Gamma_x$,
  $\dot{\widehat{\theta}}_r = -B_p^T P e_x r_s^T \Gamma_r$, and
  $\dot{\widehat{\Lambda}} = B_p^T P e_x \Delta u^T \Gamma_\Lambda$ in `OMRACTrajectory`
  (`omracLyapunov_traj_hasDerivAt`, `theorem_basic_adaptive_controller` in
  [`OMRACStability.lean`](Papers/arxiv_2309_05533/OMRACStability.lean)) and `CCRMTrajectory`
  (`ccrmLyapunov_traj_hasDerivAt` in [`CCRMArchitecture.lean`](Papers/arxiv_2309_05533/CCRMArchitecture.lean)).

---

### 4. Region-of-attraction constants preceding Theorem 4

- **Compiled source (`arXiv:2309.05533v1`)**: Section IV.A, `Safe_CCRM.tex`, unnumbered display
  formulas for $a_0$, $x_{\max}$, and $\overline{K}_{\max}$ immediately preceding Theorem `4`:
  $$a_0 = \frac{\overline{u}_{\min} K_{\max}}{\|\theta_x^*\| + K_{\max}}, \qquad
    x_{\max} = \frac{P_B a_0}{|q_{\min} - 2 P_B K_{\max}|},$$
  $$\overline{K}_{\max} =
    \frac{q_{\min} - \frac{\rho}{a_0}(3\|\theta_r^*\| \, 2\overline{u}_{\max}) q_{\min}
          - 2 P_B \|\theta_x^*\|}%
         {3 P_B + \frac{3\rho}{a_0}(r_{\max} + 1)|q_{\min} - 2 P_B \|\theta_x^*\||}.$$
- **Note**:
  1. In $\overline{K}_{\max}$, the subtracted term in the numerator is multiplied by $q_{\min}$
     (and contains the factor $3\|\theta_r^*\| \cdot 2\overline{u}_{\max}$), which makes
     $\overline{K}_{\max} < 0$ on standard well-conditioned CCRM systems, rendering hypothesis (2)
     of Theorem 4 ($\sqrt{V(t_0)} < \overline{K}_{\max}\sqrt{\lambda_{\min}/\gamma_{\max}}$)
     unsatisfiable for every nonnegative Lyapunov energy $V(t_0) \ge 0$.
  2. Setting $a_0 = \overline{u}_{\min} K_{\max} / (\|\theta_x^*\| + K_{\max})$ causes $a_0$ and
     $x_{\max}$ to vanish when $K_{\max} = 0$ (zero parametric uncertainty), while the denominator
     $|q_{\min} - 2 P_B K_{\max}|$ causes $x_{\max}$ to diverge to $+\infty$ as
     $K_{\max} \to (q_{\min}/(2 P_B))^-$.
- **Lean counterexample**: `Papers.arxiv_2309_05533.literal_ccrm_kmax_bar_negative_and_xmax_blowup`
  in [`CCRMStability.lean`](Papers/arxiv_2309_05533/CCRMStability.lean): constructs a genuine Hurwitz `CCRMParams 1 1`
  instance ($A_p = -2$, $B_p = \Lambda = 1$, $A_m = -1$, $L = 0$, $P = 1$, $Q_0 = 2$, $P_B = 1$,
  $\theta_x^* = \theta_r^* = 1$, $\rho = 1$, $r_{\max} = 1$) with consistent single-input
  saturation $\overline{u}_{\min} = \overline{u}_{\max} = u_0$ and
  $a_0 = u_0 K_{\max} / (\|\theta_x^*\| + K_{\max})$, proving that for **every** $u_0 > 0$ and
  **every** well-posed $0 < K_{\max} < q_{\min} / (3 P_B)$ (for instance, $u_0 = 1$ and
  $K_{\max} = 1/2$ yield $a_0 = 1/3$ and $\overline{K}_{\max} = -12 < 0$),
  $\overline{K}_{\max} < 0$ holds (making Theorem 4 hypothesis (2) unsatisfiable for all
  $V_0 \ge 0, \lambda_{\min} > 0, \gamma_{\max} > 0$), while $x_{\max} = 0$ at $K_{\max} = 0$ and
  $x_{\max} \to +\infty$ as $K_{\max} \to (q_{\min}/(2 P_B))^-$ for every $u_0 > 0$.
- **Amended formalization**: `ccrm_domain_of_attraction_bounded` (explicit unsaturated Lyapunov
  invariant ball $\|x_p(t)\| < x_{\max}$ yielding global signal boundedness and Barbalat
  convergence $e_x(t) \to 0, e_u(t) \to 0$) and `ccrm_bounded_of_plant_damping` (global boundedness
  under active saturation) in [`CCRMStability.lean`](Papers/arxiv_2309_05533/CCRMStability.lean).

---

### 5. Sign of the filter-mismatch term in the CCRM safety residual (Eq. 52 and Eq. 73)

- **Compiled source (`arXiv:2309.05533v1`)**:
  - Section IV.B, `Safe_CCRM.tex`, Eq. `(52)` (immediately following Eq. `(51)`), and
  - Appendix B, `ExtendedDerivation2.tex`, Eq. `(73)` (immediately following Eq. `(72)`):
    $$\bar{F}_\Delta(|\bar{e}_\Delta|, |e_x|) =
      \gamma \kappa_4 |e_x| + |c_0| |\bar{e}_\Delta|
      + \kappa_3 |e_x| (|c_1| + |c_2| + |c_3| + |\bar{e}_\Delta|) - C_0 S_\Delta.$$
- **Note**: The preceding derivation step (Eq. `(50)` `\label{CBF_deriation_inequality2s}` /
  Eq. `(71)` `\label{CBF_deriation_inequality2}`) obtains
  $\dot{h}_p \ge -c_4 + \Delta + w(t) - c_0 S_\Delta$. To rewrite this as
  $\dot{h}_p \ge -\gamma(e_h) h(x_p) + \Delta - \bar{F}_\Delta$ with a nonnegative upper bound
  $\bar{F}_\Delta$ on $-(w(t) - c_0 S_\Delta) + \gamma(h(x_p) - h(x_m))$, the term $-c_0 S_\Delta$
  enters $\bar{F}_\Delta$ with a **positive** sign ($+c_0 S_\Delta \le +\|c_0\|\|S_\Delta\|$), not
  $-C_0 S_\Delta$. With $-c_0 S_\Delta$ inside $\bar{F}_\Delta$, subtracting $\bar{F}_\Delta$ adds
  $+c_0 S_\Delta$ instead of $-c_0 S_\Delta$, so the lower bound in Eq. `(51)` / Eq. `(72)` fails
  whenever $c_0 S_\Delta > 0$.
- **Lean counterexample**: `Papers.arxiv_2309_05533.literal_ccrm_safety_residual_sign_counterexample`
  in [`CCRMSafetyAndStability.lean`](Papers/arxiv_2309_05533/CCRMSafetyAndStability.lean): constructs a genuine Hurwitz
  `CCRMParams 1 1` system ($A_p = -2$, $B_p = \Lambda = 1$, $A_m = -1$, $L = 2$, $A_m - L = -3$,
  $u_0 = 10$, $e_0 = \Delta u_0 = 1/2$) and strictly safe states $h(x_m) = 2 > 0$, $h(x_p) = 1 > 0$
  satisfying the CCRM CBF-QP feasibility constraint, for which the literal `-c_0 S_Δ` formula yields
  a claimed lower bound strictly greater than $\dot{h}_p$, whereas `+\|c_0\|\|S_Δ\|` yields a valid
  lower bound.
- **Amended formalization**: `ccrmSafetyResidual` (using `+\|c_0\|\|S_Δ\|`),
  `ccrm_barrier_hasDerivAt_ge`, `ccrmSafetyResidual_tendsto_zero`, and
  `theorem_safe_ccrm_adaptive_controller` in
  [`CCRMSafetyAndStability.lean`](Papers/arxiv_2309_05533/CCRMSafetyAndStability.lean).

## Source & Attribution

- **Title**: *Safe and Stable Adaptive Control for a Class of Dynamic Systems*
- **Author(s)**: Johannes Autenrieb, Anuradha M. Annaswamy
- **Copyright**: Copyright © 2023 Johannes Autenrieb, Anuradha M. Annaswamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.05533 (`arXiv:2309.05533v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms or external unproved assumptions. The formalization targets
`arXiv:2309.05533v1` (the latest version on arXiv).

- **Formalized theory (Sections II–IV and Appendices A–B)**: Covers safe zero-superlevel sets,
  positive and weak positive invariance, Bouligand tangent cones, Nagumo's theorem (Theorem 1),
  Zeroing Barrier Functions (ZBFs) and Zeroing Control Barrier Functions (ZCBFs), vector magnitude
  saturation, continuous Lyapunov solutions, Moore–Penrose pseudoinverses, CBF-QP feasibility and
  KKT uniqueness, Open-Loop Reference Model Adaptive Control (OMRAC) global stability (Theorem 2)
  and closed-loop safety with Error-Based Relaxation (Theorem 3, Appendix A), and Calibrated
  Closed-Loop Reference Model (CCRM) architecture, local domain-of-attraction stability and ISS
  bounds (Theorem 4), and closed-loop safety under input magnitude limits (Section IV.B,
  Appendix B). Five statement discrepancies in `arXiv:2309.05533v1` are documented with compiling
  counterexamples and amended theorems in `## Formalization Notes`.
- **Simulation models (Section V)**: Instantiates the 2D obstacle-avoidance model (Section V.A)
  and missile pitch dynamics model (Section V.B, including Hurwitz stability of $A_m$ and barrier
  differentiability) together with non-degenerate closed-form trajectory witnesses verifying joint
  satisfiability of the main OMRAC and CCRM theorems. The numerical time-domain ODE solver plots
  (Figs. 1–5, whose PDF assets are not included in the arXiv source archive) are not numerically
  reproduced.

## Module Structure

All declarations live in `namespace Papers.arxiv_2309_05533` and are re-exported by
[`Papers/arxiv_2309_05533.lean`](Papers/arxiv_2309_05533/).

| Source section (`arXiv:2309.05533v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II.A (`Basics_Safe_Systems.tex`, Eqs. 1–11, Defs. 1–7, Thm. 1) | [`Preliminaries.lean`](Papers/arxiv_2309_05533/Preliminaries.lean) | `zeroSuperlevelSet`, `IsPositivelyInvariant`, `bouligandTangentCone`, `nagumo_iff_lipschitz`, `IsZeroingBarrierFunction`, `IsZeroingControlBarrierFunction`, `isPositivelyInvariant_of_zbf_regular`, `isPositivelyInvariant_of_convex_zbf` |
| Section II.B Eq. 13 (`Problem_Formulation.tex`), Section III Eqs. 15–17c, Section IV Eqs. 41–43c | [`SaturationAndCBFQP.lean`](Papers/arxiv_2309_05533/SaturationAndCBFQP.lean) | `vecSat`, `satResidual`, `lipschitzWith_vecSat`, `solveLyapunov_spec`, `leftMoorePenrose_mul_self`, `isAffineCBFQPPrimalOpt_iff_exists_isAffineCBFQPKKT`, `existsUnique_cbfQP_of_feasible` |
| Section II.B Eq. 12 & Section III.A (`Safe_OMRAC.tex`, Eqs. 14, 18–26, Thm. 2) | [`OMRACStability.lean`](Papers/arxiv_2309_05533/OMRACStability.lean) | `OMRACParams`, `OMRACTrajectory`, `omracLyapunov`, `omracLyapunov_traj_hasDerivAt`, `theorem_basic_adaptive_controller`, `exists_omracTrajectory_witness_fin2` |
| Section III.B (`Safe_OMRAC.tex`, Eqs. 27–39, Thm. 3) & Appendix A (`ExtendedDerivation1.tex`) | [`OMRACSafety.lean`](Papers/arxiv_2309_05533/OMRACSafety.lean) | `ebrGain`, `omracSafetyResidual`, `omrac_barrier_deriv_ge_residual_bound`, `tendsto_omracSafetyResidual_zero`, `theorem_safe_basic_adaptive_controller`, `theorem_safe_basic_adaptive_controller_ebr`, `exists_safe_omrac_witness_fin2` |
| Section IV (`Safe_CCRM.tex`, Eqs. 40–45) | [`CCRMArchitecture.lean`](Papers/arxiv_2309_05533/CCRMArchitecture.lean) | `CCRMParams`, `CCRMTrajectory`, `ccrmLyapunov`, `ccrmLyapunov_traj_hasDerivAt`, `ccrmFilterDrift`, `existsUnique_ccrmCbfQP_of_feasible` |
| Section IV.A (`Safe_CCRM.tex`, Thm. 4, unnumbered ROA & ISS displays) | [`CCRMStability.lean`](Papers/arxiv_2309_05533/CCRMStability.lean) | `literal_ccrm_kmax_bar_negative_and_xmax_blowup`, `ccrm_domain_of_attraction_bounded`, `ccrm_bounded_of_plant_damping`, `ccrm_stateError_iss_bound` |
| Section IV.B (`Safe_CCRM.tex`, Eqs. 46–53), Appendix B (`ExtendedDerivation2.tex`), Section V (`Simulation.tex`) | [`CCRMSafetyAndStability.lean`](Papers/arxiv_2309_05533/CCRMSafetyAndStability.lean) | `ccrmFilterMismatch`, `ccrmSafetyResidual`, `ccrm_barrier_hasDerivAt_ge`, `theorem_safe_ccrm_adaptive_controller`, `ccrm_safe_of_domain_of_attraction`, `obstacleAvoidanceParams`, `exists_obstacleAvoidance_ccrm_witness`, `missileRefAMatrix_isHurwitzStable` |
