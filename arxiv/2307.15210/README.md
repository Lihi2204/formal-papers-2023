# Formalization of `arXiv:2307.15210v1`: Integrable Scattering Theory with Higher Derivative Hamiltonians

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Integrable scattering theory with higher derivative Hamiltonians*
- **Author(s)**: Andreas Fring, Bethan Turner
- **Copyright**: Copyright © 2023 Andreas Fring, Bethan Turner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.15210 (`arXiv:2307.15210v1`); DOI: `10.1140/epjp/s13360-023-04726-3`; The European Physical Journal Plus, 138, 1136 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory formalizes the mathematical definitions, equations of motion, conserved charges, Lax
pairs, classical scattering theory, analytical solutions, benchmark phase-shift bounds, and quantum
eigenmode/ladder calculations of Andreas Fring and Bethan Turner, *Integrable scattering theory
with higher derivative Hamiltonians* (`arXiv:2307.15210v1`), inside `namespace Papers.arxiv_2307_15210`.

- **Axioms**: Verified under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s and no additional axioms.
- **Canonical carriers**: Built on `EuclideanSpace ℝ (Fin n)`, `TauCeti.stdSymplecticForm`,
  `Matrix.IsHermitian`, `Matrix.IsLaxPairAt`, `TauCeti.Real.jacobiSn`, `Real.besselJ`, and
  `Polynomial.gegenbauerPoly`.
- **Analytical and numerical coverage**:
  - Formalizes all analytical claims, equations of motion, algebraic identities, quadrature and
    turning-point reductions, Marchioro analytical scattering proofs, quantum $Q_2/Q_3$ operator
    and ladder theorems, and certified rational enclosures for all numerical benchmarks reported in
    the captions and table of `Calogero.tex`.
  - For the numerical trajectories plotted in Figures 1–5, spatial ordering, momentum multiset
    conservation, asymptotic velocity ordering, and all reported asymptotic coordinate, momentum,
    and phase-shift values are proved analytically and by certified rational enclosures.
  - Section 6 verifies the quantum $Q_2$ eigenvalue equation and $Q_3$ ladder action for
    individual Bessel–Gegenbauer modes, arbitrary finite superpositions, and convergent infinite
    series $\psi = \sum_{\ell=0}^\infty N_\ell \psi_\ell$ (including $N_\ell = 1$, matching
    `Calogero.tex:532–543`).
  - Fourteen statement, normalization, gauge, and table discrepancies identified in
    `arXiv:2307.15210v1` are repaired in the main formalization and documented with compiling
    counterexamples in [Formalization Notes](#formalization-notes) and
    [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

## Module Map

- [`Papers/arxiv_2307_15210/`](Papers/arxiv_2307_15210/) — Directory containing the nine
  formalization modules listed below.
- [`Defs.lean`](Papers/arxiv_2307_15210/Defs.lean) — `PhaseSpace`, $A_n$ positive roots, `cmsHamiltonian`,
  `IsCalogeroFactorization` (verified for rational, hyperbolic, trigonometric potentials),
  `anLaxMatrix`, `anCharge`, `comCoord`, and $A_2$ Lax operators and explicit charges $Q_1, \dots, Q_5$.
- [`LaxAndCharges.lean`](Papers/arxiv_2307_15210/LaxAndCharges.lean) — Hermitian eigenvalue trace representation of
  `anCharge`, $A_2$ trace identities (`Q_1`–`Q_5`), Poisson involution $\{Q_i, Q_j\} = 0$
  ($1 \le i, j \le 3$), general $A_n$ center-of-mass bracket $\{\chi, Q_{m+1}\} = m Q_m$, and
  equivalences between $Q_2/Q_3$ Lax pairs and Hamilton's equations (unconditional on relative
  coordinates and modulo center-of-mass velocity gauge, and full-coordinate with fixed center-of-mass
  velocity).
- [`HigherChargeScattering.lean`](Papers/arxiv_2307_15210/HigherChargeScattering.lean) — Topological spatial ordering and
  uniform separation bounds, Lax isospectrality and asymptotic momentum multiset equality via
  Newton/Vieta identities, asymptotic velocity ordering (`(p_i^\pm)^{m-1}`), two-particle
  polynomial reduction (`twoBodyQ = twoBodyPoly`), exact Calogero/Calogero–Moser quadratures,
  turning-point matching, two-particle phase shifts, and multi-particle sum rules
  $\sum_i \delta_i^m = 0$.
- [`CalogeroModels.lean`](Papers/arxiv_2307_15210/CalogeroModels.lean) — Explicit $A_2$-Calogero and $A_2$-CM $Q_2/Q_3$
  equations of motion, Marchioro's analytical $A_2$-Calogero solution (ODE, Lax pair, invariants,
  initial data, $t \to \pm\infty$ asymptotics, zero phase shifts), and Galilean shift invariance.
- [`CalogeroMoserScattering.lean`](Papers/arxiv_2307_15210/CalogeroMoserScattering.lean) — Even/odd higher-charge
  phase-shift invariance (`overallPhaseShift_even_eq_two`, `overallPhaseShift_odd_eq_three`) and
  certified `Real.log` enclosures for the $A_2$-CM ($Q_2, Q_3$) and $A_6$-CM ($Q_2,\dots,Q_7$)
  tables.
- [`QuantumOperators.lean`](Papers/arxiv_2307_15210/QuantumOperators.lean) — Jacobi and polar coordinate maps, quantum
  $Q_2$ and $Q_3$ operators in Cartesian and polar coordinates, pullback equivalence on smooth
  $R$-invariant functions, and commutativity $[Q_2, Q_3] = 0$ on $C^5$ wavefunctions.
- [`QuantumScattering.lean`](Papers/arxiv_2307_15210/QuantumScattering.lean) — Coupling parameter `calogeroParamA`,
  Bessel–Gegenbauer $Q_2$ eigenmodes (`quantumQ2Polar_quantumMode`), ladder coefficients
  (`ladderCoeffA`, `ladderCoeffB`), and the $Q_3$ ladder identity on individual modes, finite
  superpositions, and infinite series.
- [`EllipticAndExtra.lean`](Papers/arxiv_2307_15210/EllipticAndExtra.lean) — Elliptic $1/\mathrm{sn}(k, x)$
  factorization and involution, full $5 \times 5$ charge involution on $A_2$, spatial ordering along
  arbitrary $A_n$ $H = Q_m$ Lax flows, Figure 1 Marchioro intercept bounds, and $A_2$-Calogero
  $H = Q_3$ zero phase shifts.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean) — Compiling counterexamples for every
  discrepancy cataloged in [Formalization Notes](#formalization-notes).

## Formalization Notes

All entries below apply to the compiled source `Calogero.tex`
(`arXiv:2307.15210v1`). Each entry has a compiling counterexample on the canonical carriers in
[`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean) verified under standard Lean axioms.

1. **$A_2$-Calogero $Q_3$ Lax $M$-operator normalization (`Calogero.tex:134–147`)**:
   `Calogero.tex:144, 146` define
   `m_i = -i √g ∑_{j ≠ i} h(q_i - q_j)(p_i + p_j)` inside a matrix already multiplied by overall
   prefactor `i √g`, and `Z_i = Z = g f(q_1 - q_2) f(q_1 - q_3) f(q_2 - q_3)`. Under `M`
   pre-multiplied by `i √g`, the duplicate `-i √g` in `m_i` and the missing `-i √g` in `Z` break
   the Lax equation `dL/dt = [L, M]` for the $Q_3$-flow.
   - **Repair**: Omit `-i √g` in `m_i` with `h(x) = f(x)^2 = 1/x^2`, and take
     `Z = -i √g f(q_1 - q_2) f(q_1 - q_3) f(q_2 - q_3)` inside the `i √g` prefactor
     (`a2LaxM3Calogero`, proved equivalent to the $Q_3$ equations in
     `isLaxPairAt_a2LaxM3Calogero_iff`).
   - **Counterexample**: `calogero_q3_laxPaper_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

2. **$A_2$-Calogero–Moser $Q_3$ Lax $M$-operator normalization and sign (`Calogero.tex:149–155`)**:
   At `Calogero.tex:150, 153`, `m_1` and `m_3` carry an extra `i √g` inside the `i √g`
   prefactor, `Z` omits `-i √g` as at `Calogero.tex:146`, and `m_3` prints `[f^2(q_1 - q_2) - f^2(q_1 - q_3)] p_1`
   instead of `[f^2(q_1 - q_3) - f^2(q_1 - q_2)] p_1` (with `h = -f'`).
   - **Repair**: Remove the inner `i √g` in `m_1, m_3`, reverse the `f^2` difference in `m_3` to
     `f^2(q_1 - q_3) - f^2(q_1 - q_2)`, and take `Z = -i √g f_1 f_2 f_3` (`a2LaxM3CM`, verified
     in `isLaxPairAt_a2LaxM3CM_iff`).
   - **Counterexample**: `calogeroMoser_q3_laxPaper_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

3. **Exponent `m` instead of `m - 1` in asymptotic momentum ordering (`Calogero.tex:171`)**:
   The text right above `Calogero.tex:171` correctly derives $\dot{q}_i \sim (p_i^\pm)^{m-1}$, but
   Eq. (28) (`Calogero.tex:171`) prints $(p_i^-)^m < (p_{i+1}^-)^m$ and $(p_i^+)^m > (p_{i+1}^+)^m$. That fails for even
   $m$ on negative momenta (such as $m = 2$, `(-2)^1 < (-1)^1` while `(-2)^2 > (-1)^2`) and for odd
   $m = 3$ on the Figure 1–2 benchmark momenta `a2SamplePQ3`.
   - **Repair**: Use exponent `m - 1` (`asymptotic_higher_charge_velocity_ordering`,
     `overallPhaseShift`).
   - **Counterexample**: `asymptotic_momentum_pow_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

4. **Exponent in two-particle $\partial Q_n / \partial Q_2$ (`Calogero.tex:216, 223`)**:
   Both equations print $Q_2^{\frac{1}{2}(n - (a_l + 1))}$ instead of $Q_2^{\frac{1}{2}(n - a_l) - 1}
   = Q_2^{\frac{1}{2}(n - (a_l + 2))}$. At $n = 3$ ($a_0 = 1$), the true derivative has $Q_2^0 = 1$,
   whereas the printed formula yields $Q_2^{1/2}$.
   - **Repair**: Exponent `(n - a_l) / 2 - 1` (`twoBodyDPolyQ₂`, proved in
     `deriv_twoBodyQ_p₂_sub_p₁` and `twoBodyQ_velocity_diff_eq`).
   - **Counterexample**: `twoBody_exponent_paper_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

5. **Sign of `K t` in the $t < t_0$ two-particle asymptote (`Calogero.tex:235`)**:
   For $t < t_0$ and $K > 0$, the relative separation $q = q_2 - q_1 > 0$ behaves as
   $q(t) \sim -K t + (q_2^- - q_1^-)$ as $t \to -\infty$, matching the upper minus sign at
   `Calogero.tex:226–227`; the printed $q(t) = K t + q_2^- - q_1^-$ is negative as $t \to -\infty$.
   - **Repair**: Upper branch uses `-q` in `K (t - a^-) = -q` as `t → -∞`
     (`tendsto_calogeroQuadrature_asymptote`, `tendsto_calogeroMoserQuadrature_asymptote`).
   - **Counterexample**: `twoBody_linear_asymptote_atBot_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

6. **Printed equality $a_{CM}^- = a_{CM}^+$ (`Calogero.tex:239`)**:
   `Calogero.tex:239` writes $a_{CM}^- = a_{CM}^+$, contradicting the turning-point matching relation
   Eq. (44) (`Calogero.tex:231`), $a_{CM}^- = \frac{1}{K} \ln(1 + 4g / k^2) + a_{CM}^+$, whenever
   $g > 0, k > 0, K \neq 0$ (which produces $\delta_2^{CM} = -\delta_1^{CM} = \frac{1}{2} \ln(1 + 4g / k^2)$
   at `Calogero.tex:244`).
   - **Repair**: Retain the matching relation from Eq. (44) (`calogeroMoser_turning_point_match`).
   - **Counterexample**: `calogeroMoser_matching_const_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

7. **Marchioro asymptotic angle and intercepts (`Calogero.tex:291–294`)**:
   - Line 294 prints $\varphi = \frac{1}{3} \arccos(\sqrt{\kappa - \cos^2(3\phi_0)})$ instead of
     $\frac{1}{3} \arccos(\sqrt{\kappa^2 - \cos^2(3\phi_0)})$.
   - Line 291 prints $3\cos\varphi - \sqrt{3}\sin\varphi$ in $q_{1/2}^a$ instead of
     $\pm 3\cos\varphi - \sqrt{3}\sin\varphi$ (collapsing $q_1^a$ and $q_2^a$).
   - Line 292 omits a factor of $\sqrt{3}$ in $q_3^a$ (printing $2 B \sin\varphi \cos(3\phi_0)$ instead
     of $2\sqrt{3} B \sin\varphi \cos(3\phi_0)$).
   The numerical intercepts reported in the Figure 1 caption (`Calogero.tex:305`) match the
   repaired formulas.
   - **Repair**: `marchioroPhiInf` and `marchioroQInf`, proved to match the limits of `marchioroQ`
     and Figure 1 bounds in `tendsto_marchioroQ_asymptote_atTop`, `tendsto_marchioroQ_asymptote_atBot`,
     and `marchioroQInf_fig1_bounds`.
   - **Counterexample**: `marchioro_asymp_paper_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

8. **Velocity coefficient in $A_2$-Calogero $H = Q_3$ shift $\delta_1$ (`Calogero.tex:359`)**:
   Line 359 prints $\delta_1 = \lim_{t \to \infty}[q_1(t) - q_3(-t) - 2(p_2^a)^2 t] = 0$, whereas
   `Calogero.tex:348, 353` give $q_1(t) \sim q_3^a + (p_3^a)^2 t$ and $q_3(-t) \sim q_3^a - (p_3^a)^2 t$,
   requiring $-2(p_3^a)^2 t$.
   - **Repair**: Subtract $2(p_3^a)^2 t$ (`a2Calogero_q3_asymp_phaseShift_eq_zero`).
   - **Counterexample**: `calogero_q3_delta1_paper_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

9. **Galilean shift of velocities for $H = Q_m$, $m > 2$ (`Calogero.tex:365`)**:
   Line 365 claims that shifting initial momenta so $Q_1 \neq 0$ (i.e., $p_i \mapsto p_i + c$) "for
   a general $H = Q_m$-theory ... will add to each velocity an overall constant $m Q_m$". For
   $m = 3$, $\dot{q}_i = \partial Q_3 / \partial p_i = p_i^2 + \dots$ shifts by
   $2 c p_i + c^2$, which depends on $p_i$ and does not equal $3 Q_3$.
   - **Repair**: Exact shift identity `2 c p_i + c^2` (`a2Calogero_galileanShift`).
   - **Counterexample**: `galileanShift_q3_paper_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

10. **$A_2$-CM $H = Q_2$ ordering contradiction (`Calogero.tex:383`)**:
    Line 383 states the ordering $q_3 > q_2 > q_1$ alongside $p_3^- > p_2^- > p_1^-$. For
    $\dot{q}_i = p_i$, $q_3(t) > q_2(t) > q_1(t)$ for all $t$ forces $p_3^- \le p_2^- \le p_1^-$. The
    remainder of the paper uses $q_1 > q_2 > q_3$ (Eq. (27), `Calogero.tex:165`), which matches $p_3^- > p_2^- > p_1^-$.
    - **Repair**: Consistently use $q_1 > q_2 > q_3$ (`q i > q j` for `i < j`, e.g.,
      `calogeroMoser_spatial_ordering_of_isLaxPair`).
    - **Counterexample**: `a2CM_ordering_contradiction` in
      [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

11. **Swapped $A_2$-CM $H = Q_3$ phase shifts $\delta_2, \delta_3$ (`Calogero.tex:405–406`)**:
    `Calogero.tex:405–406` print $\delta_2 = 0.28929$ and $\delta_3 = 0.29334$. Computing the displayed
    expressions $\delta_2 = \Delta_{21} - \Delta_{23} = (q_2^a)^+ - (q_2^a)^-$ and
    $\delta_3 = \Delta_{31} + \Delta_{32} = (q_1^a)^+ - (q_3^a)^-$ from the reported asymptotic
    momenta and Figure 3 caption values yields $\delta_2 \approx 0.29334$ and $\delta_3 \approx
    0.28930$.
    - **Repair**: Verified certified bounds $\delta_2 \in (0.29333, 0.29335)$ and
      $\delta_3 \in (0.28928, 0.28930)$ (`a2CM_q3_sample_overall_bounds`).
    - **Counterexample**: `a2CM_q3_delta23_swap_counterexample` in
      [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

12. **Quantum polar $Q_3$, radial argument $\sqrt{E}\,r$, coupling $a$, and ladder coefficient $a_\ell$ (`Calogero.tex:523–543`)**:
    - `Calogero.tex:523–529`: Pulling back Cartesian $Q_3$ (with $p_j = -i \partial_{q_j}$) into
      polar Jacobi coordinates $(r, \phi)$ yields overall prefactor $\frac{i \sin(3\phi)}{6\sqrt{6} r^3}$
      (not $\frac{i \sin(3\phi)}{3\sqrt{3} r^3}$) and coupling $18 g \csc^2(3\phi)$ (not
      $9 g \csc^2(3\phi)$). The printed expression differs from Cartesian $Q_3$ and fails
      $[Q_2, Q_3] = 0$.
    - `Calogero.tex:534, 536, 542`: With $Q_2 = \frac{1}{2}(-\Delta + \frac{9g}{r^2\sin^2(3\phi)})$
      as at `Calogero.tex:522`, an eigenfunction of $Q_2 \psi = E \psi$ requires radial argument $\sqrt{2E}\,r$
      (using $\sqrt{E}\,r$ yields eigenvalue $E/2$), coupling parameter
      $a = \frac{1}{2}\sqrt{4g + 1}$ (the printed $a = \frac{1}{2}\sqrt{2g + 1}$ uses the $2g$
      potential convention), and upper ladder coefficient
      $a_\ell = \frac{2(\ell + 1)}{2\ell + 1 + \sqrt{4g + 1}} =
      (\ell + 1)\frac{2\ell + 1 - \sqrt{4g + 1}}{2\ell(\ell + 1) - 2g}$.
    - **Repair**: `quantumQ3Polar` (`quantumQ3Cart_eq_quantumQ3Polar`,
      `quantumQ2Polar_quantumQ3Polar_comm`), `quantumMode` (`quantumQ2Polar_quantumMode`),
      `calogeroParamA`, and `ladderCoeffA` (`quantumQ3Polar_quantumMode_zero`,
      `quantumQ3Polar_quantumMode_succ`).
    - **Counterexamples**: `quantumQ3PolarPaper_counterexample`,
      `quantumMode_sqrtE_counterexample`, and `quantumParamA_and_ladder_paper_counterexample` in
      [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

13. **$A_6$-Calogero–Moser two-particle phase-shift table entries $\Delta_{23}$ and $\Delta_{56}$ (`Calogero.tex:473–485`)**:
    Evaluating $\Delta_{ij}^{CM} = \frac{1}{2} \ln\bigl(1 + 4g / (p_i - p_j)^2\bigr)$ at coupling
    $g = 0.05$ (`Calogero.tex:435`) and the reported 3-digit asymptotic momenta `a6SampleP`
    ($p_1 = -1.621$, $p_2 = -0.722$, $p_3 = -0.505$, $p_4 = 0.305$, $p_5 = 0.643$, $p_6 = 0.900$,
    $p_7 = 1.000$; `Calogero.tex:473`, where the prose refers to them as "six") gives
    $\Delta_{23} \approx 0.828855$ (`∈ (0.828, 0.829)`) and $\Delta_{56} \approx 0.696642$
    (`∈ (0.696, 0.697)`), whereas the printed table (`Calogero.tex:478–482`) lists `0.836` and
    `0.698`. For $\Delta_{56}$, the difference from `0.698` is attributable to 3-digit rounding
    of `a6SampleP` (exact initial-data Lax eigenvalues yield $\Delta_{56} \approx 0.69767$,
    rounding to `0.698`), whereas printed $\Delta_{23} = 0.836$ differs even from the exact
    initial-data eigenvalue value ($\approx 0.82644$). Diagonal entries $\Delta_{ii}^{CM}$ (`★`)
    diverge to $+\infty$ as $p_j \to p_i$ for $g > 0$ and are excluded from the overall shift sums.
    - **Repair**: Certified rational enclosures for all 21 upper-triangular table entries on
      `a6SampleP` and `a6SampleG` (`a6CM_table_bounds` in
      [`CalogeroMoserScattering.lean`](Papers/arxiv_2307_15210/CalogeroMoserScattering.lean)), plus diagonal singularity
      (`tendsto_twoParticleShiftCM_atTop`) and diagonal exclusion (`overallPhaseShift_eq_sum_erase`,
      `overallPhaseShift_congr_offDiag`) in
      [`HigherChargeScattering.lean`](Papers/arxiv_2307_15210/HigherChargeScattering.lean).
    - **Counterexample**: `a6CM_table_discrepancies_counterexample` in
      [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).

14. **Center-of-mass velocity gauge in full-coordinate Lax pair equivalences (`Calogero.tex:102, 156`)**:
    Because `a2LaxL`, `a2LaxM2`, `a2LaxM3Calogero`, and `a2LaxM3CM` depend on positions `q` only
    through the root differences `q_i - q_j`, shifting `q(t) ↦ q(t) + c(t) · (1, 1, 1)` leaves
    `L` and `M` unchanged and preserves the Lax equation `dL/dt = [L, M]`, while altering
    $\dot{q}_i$ by $\dot{c}(t)$. Consequently, `dL/dt = [L, M]` alone is equivalent to the
    relative-coordinate and momentum equations (and to full-coordinate Hamilton's equations modulo
    an arbitrary center-of-mass velocity shift), not to the full-coordinate ODEs without fixing the
    center-of-mass velocity $\dot{\chi}$.
    - **Repair**: Unconditional relative-coordinate equivalences (`isLaxPairAt_a2LaxM2_iff_relFlow`,
      `isLaxPairAt_a2LaxM3Calogero_iff_relFlow`, `isLaxPairAt_a2LaxM3CM_iff_relFlow`),
      unconditional full-coordinate gauge equivalences (`*_iff_gaugeFlow`), and full-coordinate
      equivalences (`*_iff`) conditioned on `hcom : HasDerivAt (comCoord ∘ (q, p)) ...` in
      [`LaxAndCharges.lean`](Papers/arxiv_2307_15210/LaxAndCharges.lean).
    - **Counterexample**: `laxPair_full_coord_without_hcom_counterexample` in
      [`ErrataCounterexamples.lean`](Papers/arxiv_2307_15210/ErrataCounterexamples.lean).
