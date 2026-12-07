# Formalization of `arXiv:2312.03683v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Fotopoulos, N. I. Karachalios, V. Koukouloyannis, P. Kyriazopoulos,
and K. Vetas, *The discrete nonlinear Schrödinger equation with linear gain and nonlinear loss:
the infinite lattice with nonzero boundary conditions and its finite dimensional approximations*
(`arXiv:2312.03683v3`, compiled source `DNLS_GL_JNLS_Revision.tex`).

## Scope

- **Complete analytical coverage**: Every compiled mathematical definition, theorem, lemma,
  corollary, remark, and analytical derivation in Sections 1, 2, 3, and 5.3–5.5 is formalized in
  `Papers/arxiv_2312_03683/`. Sections 4 and 5.1–5.2 report numerical simulations and phase-plane/Fourier-spectrum plots (Figures 1–10), and Section 6 is a prose summary; these contain no additional formal theorem statements.
- **Formalization notes**: Five local repairable discrepancies in the compiled source
  `arXiv:2312.03683v3` (Eq. (2.21) $h$-scaling, Theorem 3.1 Part 2 sign/domain/zero-frequency
  phase shift, Subsection 3.1 prose MI witness formula, Lemma 5.1 $k \ne 1$ dependence, and
  Theorem 5.1 Estimate I $F_1$ formula and missing $h$-factors) are documented in
  `## Formalization Notes` together with machine-checked counterexamples and sharp
  amended theorems.

## Formalization Notes

This document records discrepancies identified in the compiled LaTeX source
`DNLS_GL_JNLS_Revision.tex` of
G. Fotopoulos, N. I. Karachalios, V. Koukouloyannis, P. Kyriazopoulos, and K. Vetas,
*The discrete nonlinear Schrödinger equation with linear gain and nonlinear loss: the infinite
lattice with nonzero boundary conditions and its finite dimensional approximations*
(`arXiv:2312.03683v3`). Each discrepancy is local and repairable: we provide a
machine-checked counterexample under standard Lean axioms alongside the sharp amended statement
and all downstream proofs.

### 1. Finite-Lattice Norm Equivalence — Eq. (2.21) (`equi`, `DNLS_GL_JNLS_Revision.tex:235–238`)

- **Compiled statement**: With the $h$-weighted norms
  $\|U\|_{\ell^p_{\mathrm{per}}} = (h \sum_{n=0}^{N-1} |U_n|^p)^{1/p}$ (line 227) and
  $\|U\|_{\ell^p_0} = (h \sum_{n=1}^{N-1} |U_n|^p)^{1/p}$ (line 232), Eq. (2.21) states
  $$\|U\|_{\mathcal{X}^q} \le \|U\|_{\mathcal{X}^p} \le N^{(q-p)/(qp)} \|U\|_{\mathcal{X}^q}, \quad 1 \le p \le q < \infty.$$
- **Note**: The lattice-spacing factor $h$ is omitted from both inequalities when $h \ne 1$.
  For $0 < h < 1$, the left inequality fails; for $h > 1$, the right inequality fails.
- **Formal counterexamples**:
  - `Papers.arxiv_2312_03683.eq_2_21_left_counterexample` ($N = 2$, $h = 1/2$, $p = 1$, $q = 2$, $U = (1, 0)$).
  - `Papers.arxiv_2312_03683.eq_2_21_right_counterexample` ($N = 2$, $h = 2$, $p = 1$, $q = 2$, $U = (1, 1)$).
- **Formalization**:
  $$\|U\|_{\mathcal{X}^q} \le h^{1/q - 1/p} \|U\|_{\mathcal{X}^p}, \qquad \|U\|_{\mathcal{X}^p} \le (h M)^{(q-p)/(qp)} \|U\|_{\mathcal{X}^q}$$
  (with $M = N$ on $\ell^p_{\mathrm{per}}$ and $M = N - 1$ on $\ell^p_0$), proved in
  `Papers.arxiv_2312_03683.perNorm_equiv_repaired` and
  `Papers.arxiv_2312_03683.dirNorm_equiv_repaired`, together with the exact $h = 1$
  specializations `Papers.arxiv_2312_03683.perNorm_equiv_h_one` and
  `Papers.arxiv_2312_03683.dirNorm_equiv_h_one`.

### 2. Plane-Wave Phase Shift, Time Domain, and Zero-Frequency Limit Set — Theorem 3.1 Part 2 & Eq. (3.25) (`T1`, `pwfor12`, `DNLS_GL_JNLS_Revision.tex:264–284, 394–405`)

- **Discrepancy 2(a) — Sign of $b$ in Eq. (3.25) (line 395)**: The inline declaration
  $b := -\frac{1}{2\delta}\ln(A(0)^2 / A_*^2) > 0$ is false when $0 < A(0)^2 \le A_*^2$ (note
  that line 397 already remarks $b = 0$ at $A(0)^2 = A_*^2$, and $b < 0$ when $0 < A(0) < A_*$).
  - **Formal counterexample**: `Papers.arxiv_2312_03683.eq_3_25_b_pos_counterexample`
    ($\gamma = 1$, $\delta = -1$, $A_0 = 1/2$).
  - **Sharp characterization**: `Papers.arxiv_2312_03683.planeWavePhaseShift_pos_iff`
    ($b > 0 \iff A_*^2 < A_0^2$).
- **Discrepancy 2(b) — Global backward time $t \in \mathbb{R}$ in Eqs. (3.3)–(3.5) (lines 266, 275)**:
  When $A(0) > A_*$, the Bernoulli solution $A(t)^2$ blows up at the finite negative time
  $t_{\min} = -\frac{1}{2\gamma}\ln\!\left(\frac{\delta A(0)^2}{\gamma + \delta A(0)^2}\right) < 0$.
  - **Formal proof of finite backward blow-up**:
    `Papers.arxiv_2312_03683.planeWaveAmp_backward_blowup_time` (vanishing denominator at
    $t_{\min} < 0$) and `Papers.arxiv_2312_03683.tendsto_norm_bernoulliPlaneWave_at_tMin`
    ($\|w(t)\|_{\ell^2} \to +\infty$ as $t \to t_{\min}^+$).
  - **Exact domain**: The explicit Bernoulli plane wave solves the periodic DNLS equation
    globally on all of $\mathbb{R}$ when $0 < A(0) \le A_*$
    (`Papers.arxiv_2312_03683.bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_le_criticalAmp`), on the
    maximal open interval $(t_{\min}, \infty)$ when $A(0) > A_*$
    (`Papers.arxiv_2312_03683.bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_gt_tMin`), and globally
    forward on $[0, \infty)$ for all $A(0) > 0$
    (`Papers.arxiv_2312_03683.bernoulliPlaneWave_hasDerivAt_perDNLSVF`).
- **Discrepancy 2(c) — Zero-frequency phase shift in Eq. (3.6) (`limitp`, line 278)**:
  The general $\omega$-limit set of the Bernoulli plane wave $w(t)$ is the phase-rotated orbit
  $e^{\mathrm{i}(\Theta(0)+b)}\mathcal{C}_*$
  (`Papers.arxiv_2312_03683.omegaLimit_bernoulliPlaneWave_eq_rotated_orbit`). Whenever
  $\tilde{\omega} \ne 0$, the phase factor is absorbed into a time shift along $\mathcal{C}_*$,
  so $\omega(w(0)) = \mathcal{C}_*$ holds unconditionally
  (`Papers.arxiv_2312_03683.theorem_3_1_part2_omegaLimit_eq_orbit`); similarly, when
  $\Theta(0) + b \in 2\pi\mathbb{Z}$ (e.g., $\Theta(0) = -b$ as selected at line 402 before
  Eq. (3.27)), $\omega(w(0)) = \mathcal{C}_*$ holds for all $\tilde{\omega} \in \mathbb{R}$
  including $\tilde{\omega} = 0$
  (`Papers.arxiv_2312_03683.theorem_3_1_part2_omegaLimit_eq_orbit_of_phase_aligned`). When
  $\tilde{\omega} = 0$, however, $\mathcal{C}_*$ reduces to a single equilibrium point, so
  $\omega(w(0)) \ne \mathcal{C}_*$ whenever $\Theta(0) + b \notin 2\pi\mathbb{Z}$.
  - **Formal counterexamples**:
    `Papers.arxiv_2312_03683.theorem_3_1_part2_zero_freq_phase_counterexample` and concrete
    witness `Papers.arxiv_2312_03683.theorem_3_1_part2_zero_freq_phase_counterexample_witness`
    ($N = 2$, $L = 2$, $h = 2L/N = 2$, $k = 1/h^2 = 1/4$, $\gamma = 1$, $\delta = -1$, $K = 1$,
    $A_0 = 2$, $\Theta_0 = 0$).

### 3. Modulational Instability Witness Formula — Subsection 3.1 (`TransA`, `DNLS_GL_JNLS_Revision.tex:503–505`)

- **Compiled statement**: To verify that $\cos(hq) > 0$ implies the existence of a destabilizing
  perturbation wavenumber $Q$, line 504 states that a witness $Q^*$ satisfies
  $\sin(h Q^* / 2) = h^2 A_*^2 / (2 \cos(hq))$.
- **Note**: The formula omits the square on $\sin(h Q^* / 2)$ (matching
  $4k\sin^2(h Q^* / 2)\cos(hq) = A_*^2$ only when $k = 1/h^2$ and the left-hand side is squared),
  and its right-hand side can exceed $1$, leaving no real solution $Q^*$.
- **Formal counterexample**: `Papers.arxiv_2312_03683.mi_witness_formula_counterexample`
  ($h = 2$, $k = 1/h^2 = 1/4$, $A_* = 1$, $q = 0$, where RHS $= 2 > 1$).
- **Sharp result**: The modulational instability equivalence itself holds verbatim:
  $\exists Q \in \mathbb{R},\; \Gamma(Q)(\Gamma(Q) - 2 A_*^2) < 0 \iff \cos(hq) > 0$
  (`Papers.arxiv_2312_03683.mi_instability_criterion_iff`).

### 4. Parameter Dependence in Lemma 5.1 (`ALper`, `DNLS_GL_JNLS_Revision.tex:725–737`)

- **Compiled statement**: Lemma 5.1 states that for the periodic Ablowitz–Ladik lattice (5.6)
  (`AL_eq`, line 664) with $\mathcal{N}(0) = h \sum_{n=0}^{N-1} \ln(1 + |\phi_n(0)|^2)$ (Eq. (5.9)),
  $$\|\phi(t)\|_{\ell^2_{\mathrm{per}}}^2 \le h \exp(h^{-1}\mathcal{N}(0)) - h, \qquad \forall t \ge 0.$$
- **Note**: While $\mathcal{N}(t)$ is conserved when $k = 1$ (as in Eq. (5.6) with $k = 1$
  discussed at line 666), it is not conserved for general $k \ne 1$, and Eq. (5.10) fails in finite
  time when $k = 1/h^2 < 1$.
- **Formal counterexample**: `Papers.arxiv_2312_03683.lemma_5_1_counterexample_k_ne_one`
  ($N = 2$, $L = 4$, $h = 2L/N = 4$, $k = 1/h^2 = 1/16$, $\phi_0 = (1, \mathrm{i})$).
- **Formalization**: Verbatim statement for $k = 1$ in
  `Papers.arxiv_2312_03683.lemma_5_1_al_norm_bound_k_one`, and parameter-generalized bound for
  every $k > 0$ using the conserved functional
  $\mathcal{N}_k(\phi) = h \sum_{n=0}^{N-1} \ln(1 + |\phi_n|^2 / k)$ with upper bound
  $k h (\exp(h^{-1}\mathcal{N}_k(\phi(0))) - 1)$ in
  `Papers.arxiv_2312_03683.lemma_5_1_al_norm_bound_gen`.

### 5. Theorem 5.1 Estimate I — Formula for $F_1(t)$ and Missing $h$-Scaling Factors (`proximityT`, `proxest1`, `DNLS_GL_JNLS_Revision.tex:776–789`)

- **Discrepancy 5(a) — Printed closed form of $F_1(t)$ (line 783)**: The printed expression
  $$\frac{1}{\sqrt{\beta\gamma}} \ln\!\left(\frac{\sqrt{\gamma\nu} - \sqrt{\beta}}{\sqrt{\beta}e^{-\gamma t} + \sqrt{(e^{2\gamma t}-1)\beta + \gamma\nu}}\right)$$
  is strictly negative for all $t \ge 0$ whenever $\gamma > 0$, $\beta > 0$, and $\beta < \gamma\nu$
  (so even at $t = 0$, the printed right-hand side of Estimate I is strictly smaller than
  $\|u(0) - \phi(0)\|_{\ell^2_{\mathrm{per}}}$).
  - **Formal counterexamples**: `Papers.arxiv_2312_03683.theorem_5_1_F1_paper_neg` and
    `Papers.arxiv_2312_03683.theorem_5_1_est1_F1_paper_counterexample`.
  - **Sharp antiderivative**:
    $$F_1(t) = \int_0^t \sqrt{B(s)}\,ds = \frac{1}{\sqrt{\beta\gamma}} \ln\!\left(\frac{\sqrt{\beta}e^{\gamma t} + \sqrt{(e^{2\gamma t}-1)\beta + \gamma\nu}}{\sqrt{\gamma\nu} + \sqrt{\beta}}\right),$$
    proved in `Papers.arxiv_2312_03683.integral_sqrt_proxB_eq_proxF1Exact`.
- **Discrepancy 5(b) — Missing lattice-spacing factors in Eq. (5.15) (line 778)**: Eq. (5.15) omits
  the factor $h^{-1}$ multiplying $F_2(t)$ (which is present in the differential inequality (5.24),
  line 846) and omits the factors $\sqrt{h}$ and $h^{-1}$ in the third term
  $2\sqrt{h}[\exp(h^{-1}\mathcal{N}(0)) - 1]^{3/2} t$ (which are present in Estimate II, line 795).
  Even after replacing $F_1$ with the corrected antiderivative, the literal Eq. (5.15) fails for
  $h \ne 1$.
  - **Formal counterexample**: `Papers.arxiv_2312_03683.theorem_5_1_est1_missing_h_counterexample`
    ($N = 2$, $L = 1/100$, $h = 2L/N = 1/100$, $\gamma = 1/100$, $\delta = -1/1000$,
    $u_0 = \phi_0 = (1, 1)$, for every $k > 0$ including both $k = 1/h^2 = 10000$ and $k = 1$).
  - **Adjusted formulations**: `Papers.arxiv_2312_03683.theorem_5_1_estimate_I_repaired` (general
    $h, k > 0$, with the explicit domain guard $u(0) \ne 0$ required for $\nu = \|u(0)\|_{\ell^2_{\mathrm{per}}}^{-2}$),
    `Papers.arxiv_2312_03683.theorem_5_1_estimate_I_h_one_k_one` (exact specialization for
    $h = k = 1$), and `Papers.arxiv_2312_03683.theorem_5_1_estimate_I_of_u0_eq_zero` (the boundary
    case $u(0) = 0$, where $u(t) \equiv 0$ and the $F_1, F_2$ terms drop out). Theorem 5.1
    Estimate II (Eqs. (5.16)–(5.17), lines 791–796) holds verbatim for $k = 1$
    (`Papers.arxiv_2312_03683.theorem_5_1_estimate_II_k_one`) and for general $k > 0$
    (`Papers.arxiv_2312_03683.theorem_5_1_estimate_II_gen`), including $u(0) = 0$.

### 6. Explicit Domain Guards in Infinite-Lattice Theorems (`TH1`, `corol1`, `DNLS_GL_JNLS_Revision.tex:123–126, 957–960`)

- **Exponent range $1 \le p < \infty$ (`p ≠ ⊤`)**: Theorem 2.1 (`theorem_2_1_infLattice_iff`) and
  Corollary 5.1 (`corollary_5_1_genNZBC_iff`) assume `p ≠ ⊤` so that every initial perturbation
  $U_0 \in \ell^p(\mathbb{Z}, \mathbb{C})$ automatically vanishes as $|n| \to \infty$, matching the
  nonzero boundary-condition initial-data hypothesis (1.4) / (5.33).
- **Nonzero background amplitude $\zeta > 0$**: Corollary 5.1 (`corollary_5_1_genNZBC_iff`) makes
  $\zeta > 0$ explicit (`hζ : 0 < ζ`), since the degenerate $\zeta = 0$ case reduces to zero
  boundary conditions where $U = u \in \ell^p$ always has local solutions despite $\zeta \ne A_*$.

## Source & Attribution

- **Title**: *The discrete nonlinear Schrödinger equation with linear gain and nonlinear loss: the infinite lattice with nonzero boundary conditions and its finite dimensional approximations*
- **Author(s)**: Georgios Fotopoulos, Nikos I. Karachalios, Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas
- **Copyright**: Copyright © 2023 Georgios Fotopoulos, Nikos I. Karachalios, Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03683 (`arXiv:2312.03683v3`); arXiv math-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2312_03683/Defs.lean`: canonical carriers (`lp (fun _ : ℤ ↦ ℂ) p` for
  $\ell^p(\mathbb{Z}, \mathbb{C})$ and `EuclideanSpace ℂ (ZMod N)` for $\ell^2_{\mathrm{per}}$),
  critical background amplitude $A_* = \sqrt{-\gamma/\delta}$, infinite and periodic discrete
  Laplacians, DNLS and Ablowitz–Ladik vector fields, $h$-weighted norms, averaged power $P_a$,
  and plane-wave definitions.
- `Papers/arxiv_2312_03683/InfiniteLattice.lean`: Theorem 2.1 (`TH1`), Corollary 5.1 (`corol1`),
  and Subsection 2.1 finite-lattice norm-equivalence counterexamples, adjusted formulations, and
  arbitrary-$A$ local existence.
- `Papers/arxiv_2312_03683/PeriodicAttractor.lean`: Theorem 3.1 Part 1 (`T1`) — power balance law,
  Bernoulli differential inequality, global forward existence, continuous semigroup flow,
  absorbing ball, compact global attractor, and asymptotic averaged-power estimate.
- `Papers/arxiv_2312_03683/PlaneWaves.lean`: Theorem 3.1 Part 2 (`T1`) and Remark (`pwin`) —
  exact Bernoulli plane-wave family (on $\mathbb{R}$ for $A_0 \le A_*$ and on $(t_{\min}, \infty)$
  with blow-up at $t_{\min}^+$ for $A_0 > A_*$), slant asymptote and phase shift $b$, $\omega$-limit
  set characterization $\omega(w(0)) = \mathcal{C}_*$, exact averaged-power limit, uniqueness of the
  constant-amplitude plane wave, and counterexamples documented in `## Formalization Notes`.
- `Papers/arxiv_2312_03683/ModulationalInstability.lean`: Subsection 3.1 (`TransA`) — linearization
  around the constant-amplitude plane wave $A_*$, harmonic mode reduction, quadratic MI dispersion
  relation, instability criterion $\cos(h q) > 0$, stability corollaries, and witness-formula
  counterexample.
- `Papers/arxiv_2312_03683/AblowitzLadik.lean`: Lemma 5.1 (`ALper`) — conserved logarithmic
  functional $\mathcal{N}_k$, global forward existence for the periodic Ablowitz–Ladik lattice,
  uniform $\ell^2_{\mathrm{per}}$ bound for $k = 1$ and general $k > 0$, and counterexample for
  $k \ne 1$.
- `Papers/arxiv_2312_03683/ProximityEstimates.lean`: Theorem 5.1 (`proximityT`, Estimates I and II,
  counterexamples and repairs) and Subsection 5.4 (spatially averaged distances $D_a$, $D_{a,r}$,
  and smallness-regime inequalities).

## Theorem Correspondence

| Paper Reference (`DNLS_GL_JNLS_Revision.tex`) | Lean Declaration (`Papers.arxiv_2312_03683.*`) | Notes |
|---|---|---|
| Theorem 2.1 (`TH1`, L123–126) | `theorem_2_1_infLattice_iff`, `theorem_2_1_nonvacuous` | Unique local $C^1([0,T], \ell^p)$ solution with NZBC iff $A = A_*$, blow-up alternative, continuous dependence |
| Subsec. 2.1 Eq. (2.21) (`equi`, L235–238) | `perNorm_equiv_repaired`, `dirNorm_equiv_repaired`, `perNorm_equiv_h_one`, `dirNorm_equiv_h_one`, `eq_2_21_left_counterexample`, `eq_2_21_right_counterexample` | Counterexamples for $h \ne 1$ and sharp $h$-scaled repair (`## Formalization Notes` §1) |
| Subsec. 2.1 finite-lattice existence (L239) | `periodic_shifted_local_existence_arbitrary_A` | Local existence in $\ell^2_{\mathrm{per}}$ for arbitrary $A \in \mathbb{R}$ |
| Theorem 3.1 Part 1 (`T1`, L251–263) | `theorem_3_1_part1_globalAttractor`, `theorem_3_1_part1_nonvacuous`, `hasDerivAt_perL2Norm_sq`, `avgPower_le_bernoulli_bound`, `isAbsorbingSet_absorbingBall`, `limsup_avgPower_perDNLSFlow_le` | Global forward $C^1$ semigroup, absorbing ball, unique compact global attractor, $\limsup_{t\to\infty} P_a \le A_*^2$ |
| Theorem 3.1 Part 2 (`T1`, L264–289) | `bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_le_criticalAmp`, `bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_gt_tMin`, `tendsto_norm_bernoulliPlaneWave_at_tMin`, `bernoulliPlaneWave_hasDerivAt_perDNLSVF`, `tendsto_planeWaveAmpSq`, `tendsto_planeWaveTheta_sub_linear`, `theorem_3_1_part2_omegaLimit_eq_orbit`, `theorem_3_1_part2_omegaLimit_eq_orbit_of_phase_aligned`, `omegaLimit_bernoulliPlaneWave_eq_rotated_orbit`, `tendsto_avgPower_planeWave` | Exact plane waves, slant asymptote, $\omega(w(0)) = \mathcal{C}_*$ for $\tilde{\omega} \ne 0$ or $\Theta(0) + b \in 2\pi\mathbb{Z}$, exact power limit $A_*^2$; see `## Formalization Notes` §2 for sign of $b$, backward blow-up, and $\tilde{\omega} = 0$ |
| Remark (`pwin`, L423–429) | `unique_const_planeWave_amp`, `unique_const_planeWave_of_hasDerivAt` | Uniqueness of constant-amplitude plane wave $A = A_*$ with frequency $\tilde{\omega}$ |
| Subsec. 3.1 MI Analysis (`TransA`, L430–507) | `mi_linearization_deriv`, `mi_harmonic_mode_system`, `mi_det_eq_zero_iff`, `mi_exists_pos_im_root_iff`, `mi_instability_criterion_iff`, `mi_root_im_nonpos_of_cos_nonpos`, `mi_witness_formula_counterexample` | Linearization, harmonic mode matrix, dispersion quadratic, MI iff $\cos(hq) > 0$, witness counterexample (`## Formalization Notes` §3) |
| Lemma 5.1 (`ALper`, L725–737) | `alConservedN_conserved`, `existsUnique_globalForward_perAL`, `lemma_5_1_al_norm_bound_k_one`, `lemma_5_1_al_norm_bound_gen`, `lemma_5_1_counterexample_k_ne_one` | Exact for $k = 1$, sharp generalization for $k > 0$, counterexample for $k \ne 1$ (`## Formalization Notes` §4) |
| Theorem 5.1 Estimate I (`proximityT`, L766–789) | `integral_sqrt_proxB_eq_proxF1Exact`, `integral_proxB_rpow_eq_proxF2`, `theorem_5_1_estimate_I_repaired`, `theorem_5_1_estimate_I_h_one_k_one`, `theorem_5_1_estimate_I_of_u0_eq_zero`, `theorem_5_1_F1_paper_neg`, `theorem_5_1_est1_F1_paper_counterexample`, `theorem_5_1_est1_missing_h_counterexample` | Counterexamples to printed $F_1$ and missing $h$-factors plus sharp amended Estimate I (`## Formalization Notes` §5) |
| Theorem 5.1 Estimate II (`proximityT`, L790–798) | `theorem_5_1_estimate_II_k_one`, `theorem_5_1_estimate_II_gen`, `theorem_5_1_nonvacuous` | Linear-in-time distance bound $\mathcal{F}_b(t)$ for $k = 1$ and general $k > 0$, with non-vacuity witness |
| Subsec. 5.4 Averaged Distances (L877–896) | `avgDist_le_estimate_II`, `proxAlpha_smallness_terms_lt_one`, `localAvgDist_le_perL2Norm`, `localAvgDist_le_avgDist` | Spatially averaged distance $D_a$, smallness regime (5.31), localized averaged distance $D_{a,r}$ |
| Corollary 5.1 (`corol1`, L957–960) | `corollary_5_1_genNZBC_iff` | Generalized piecewise-constant NZBC (5.33)–(5.34) solvable iff $G^2 = \zeta^2$ and $\zeta = A_*$ |
