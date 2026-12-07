# On Phase Boundaries in Relativistic Korteweg Fluids (`arXiv:2308.12135v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all sections, definitions, propositions, lemmas, and theorems of Heinrich
Freistühler, *On Phase Boundaries in Relativistic Korteweg Fluids* (`arXiv:2308.12135v1`). Every
declaration lives inside `namespace Papers.arxiv_2308_12135` and is verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and
zero assumed open conjectures.

## Formalization Notes

The notes below record statement and formula discrepancies encountered while formalizing
`main.tex` (`arXiv:2308.12135v1`, dated August 21, 2023) in Lean 4,
together with the corresponding Lean formulations and compiling counterexamples inside
`namespace Papers.arxiv_2308_12135`.

---

### 1. Normalization Constant in the Lichnerowicz Index Integral (Section 2, Eq. `(2.2)`, line 217)

- **Source text (`arXiv:2308.12135v1`, `main.tex:216–220`)**: Defines both indices with lower
  integration limit $1$ and unit prefactor,
  $$f = \hat f(p) = \exp\int_1 \frac{dp}{\hat\rho(p) + p} \quad\text{and}\quad
    \nu = \hat\nu(\rho) = \exp\int_1 \frac{d\rho}{\rho + \hat p(\rho)},$$
  and states in Eqs. `(2.4)`–`(2.5)` (`lines 229–238`) that
  $\pi = \hat f^{-1}$ and $r = \hat\nu^{-1}$ satisfy $r(\nu) + \pi(f) = \nu f$, $f = r'(\nu)$, and
  $\nu = \pi'(f)$.
- **Formalization note**: Because `(2.4)` requires $\hat\nu(\rho)\,\hat f(\hat p(\rho)) = \rho + \hat p(\rho)$,
  fixing $\hat\nu(1) = 1$ uniquely determines the multiplicative integration constant in $\hat f$ to
  be $\hat f(\hat p(1)) = 1 + \hat p(1)$, i.e.
  $$\hat f(p) = (1 + \hat p(1)) \exp\int_{\hat p(1)}^p \frac{dq}{\hat\rho(q) + q}.$$
  With the literal lower-limit-$1$ formula $\hat f_{\mathrm{lit}}(p) = \exp\int_1^p \frac{dq}{\hat\rho(q)+q}$
  (`lichnerowiczIndexLit`), even the linear stable barotropic equation of state $\hat p(\rho) = \rho$,
  $\hat\rho(p) = p$ at $\rho = p = 1$ gives $\nu = 1$, $f_{\mathrm{lit}} = 1$, $r(\nu) = \nu^2$, and
  $\pi_{\mathrm{lit}}(f) = f^2$, so $r(1) + \pi_{\mathrm{lit}}(1) = 2 \ne 1 = 1 \cdot 1$ and
  $r'(1) = 2 \ne 1$.
- **Lean declarations (`Thermodynamics.lean`)**:
  - Amended definition & Legendre theorems: `lichnerowiczIndex`, `conjIndex_mul_lichnerowiczIndex_eq`,
    `legendre_identity`, `dual_deriv_energy`, `dual_deriv_pressure`.
  - Literal definition & counterexample: `lichnerowiczIndexLit`,
    `not_legendre_identity_lichnerowiczIndexLit_id`.

---

### 2. Vanishing Extended Lichnerowicz Index in the Korteweg Equivalence (Section 3, Theorem 3.1, lines 390–404, and Section 4, Lemma 4.3(i), Eq. `(4.10)`, lines 559–566)

- **Source text (`arXiv:2308.12135v1`, `main.tex:390–404`)**: Asserts that for smooth solutions, the
  barotropic Euler–Korteweg system $\bar T^{\alpha\beta}_{,\beta} = 0$ (Eqs. `(3.4)`–`(3.6)`)
  is equivalent to the companion law $(\nu U^\beta)_{,\beta} = 0$ (Eq. `(3.8)`)
  together with $U^\beta(\bar f U^\alpha)_{,\beta} + \bar f^{,\alpha} = 0$ (Eq. `(3.9)`).
  Lemma 4.3(i) (`lines 559–566`, `588–589`) invokes this equivalence for 1D stationary profiles to
  deduce $\nu(x^1) U^1(x^1) = m$.
- **Formalization note**: The divergence identity
  $\bar T^{\alpha\beta}_{,\beta} = (\nu U^\beta)_{,\beta}\,\bar f\,U^\alpha + \nu\bigl(U^\beta(\bar f U^\alpha)_{,\beta} + \bar f^{,\alpha}\bigr)$
  (`tensorDiv_kortewegStressTensor_eq`) contracts with $U_\alpha$ to give
  $U_\alpha \bar T^{\alpha\beta}_{,\beta} = -(\nu U^\beta)_{,\beta}\,\bar f$. While sufficiency
  ($\Leftarrow$) holds unconditionally (`korteweg_sufficiency`, `travelingWave_korteweg_sufficiency`)
  and the $(\bar f, \nu)$-system reduction in Lemma 4.3(i) holds unconditionally
  (`travelingWave_eom_iff`), the forward implication ($\Rightarrow$) from $\bar T^{\alpha\beta}_{,\beta} = 0$
  requires that $\bar f$ not vanish on any nonempty open subset (formalized via density of
  $\{\bar f \ne 0\}$ in `korteweg_iff_of_dense_ne_zero` and
  `travelingWave_korteweg_iff_of_dense_ne_zero`). On $\mathbb{R}^{1,3}$ with the strictly convex
  stable EOS $r(\nu) = \nu^2$, constant capillarity $\kappa \equiv 1$, constant future unit timelike
  4-velocity $U = (\sqrt{2}, 1, 0, 0)$, and 1D profile $\nu(x) = \exp(\sqrt{2}\,x^1) > 0$, one has
  $\bar f \equiv 0$ and $\bar T^{\alpha\beta}_{,\beta} \equiv 0$ everywhere, while
  $(\nu U^\beta)_{,\beta} = \sqrt{2}\exp(\sqrt{2}\,x^1) \ne 0$ and $\nu(x^1) U^1(x^1)$ is nonconstant.
- **Lean declarations (`KortewegPDE.lean`, `TravelingWaveODE.lean`)**:
  - Repaired equivalences & unconditional sufficiency: `korteweg_iff_of_dense_ne_zero`,
    `korteweg_sufficiency`, `travelingWave_eom_iff`, `travelingWave_korteweg_sufficiency`,
    `travelingWave_korteweg_iff_of_dense_ne_zero`.
  - Counterexamples: `not_korteweg_forward_of_extendedLichnerowicz_eq_zero`,
    `not_travelingWave_korteweg_forward_of_barf_zero`.

---

### 3. Vapor-Branch Pressure Reachability & Equal-Area Integrand in the Maxwell Lemma (Section 4, Eq. `(4.4)`, lines 447–455, and Lemma 4.1, lines 482–511)

- **Source text (`arXiv:2308.12135v1`, `main.tex:447–455`, `482–511`)**:
  1. Defines a van der Waals pressure law $\check p(\nu) = \nu r'(\nu) - r(\nu)$ solely by `(2.21)`
     ($r > 0$, $\nu r'(\nu) > r(\nu)$) and the curvature sign changes $r'' > 0$ on
     $(0, \nu_A) \cup (\nu_B, \infty)$ and $r'' < 0$ on $(\nu_A, \nu_B)$, and states in Lemma 4.1
     (`lines 494–498`, `507`) that $\check p(\nu) = \pi$ has a unique solution $\nu_+(\pi) \in (\nu_B, \infty)$
     for every $\pi \in (\check p(\nu_B), \check p(\nu_A))$ with $I(\check p(\nu_A)) < 0$.
  2. Writes in `line 501` that
     $I(\pi) = r'(\nu_+(\pi)) - r'(\nu_-(\pi)) = \int_{\nu_-(\pi)}^{\nu_+(\pi)} \frac{\check p(\nu)}{\nu}\,d\nu$.
- **Formalization note**:
  1. While $\lim_{\nu \to 0^+} \check p(\nu) = 0$ follows automatically from `(2.21)` and `(4.4)`
     (`tendsto_barotropicPressure_nhdsGT_zero`), convexity $r'' > 0$ on $(\nu_B, \infty)$ alone
     allows $\lim_{\nu \to \infty} \check p(\nu) < \check p(\nu_A)$. For the $C^2$ van der Waals EOS
     `rBoundedVdW` on $(\nu_A, \nu_B) = (2, 3)$, $\check p(\nu) < 117/50$ for all $\nu > 3$ while
     $\check p(2) = 8/3$, and neither static Maxwell states nor static phase-boundary profiles exist.
     Adding the vapor-branch reachability condition $\exists \nu > \nu_B,\; \check p(\nu_A) \le \check p(\nu)$
     ensures existence of $\nu_+(\pi)$ across $[\check p(\nu_B), \check p(\nu_A)]$ and yields Lemma 4.1,
     Theorem 4.1, and Theorem 5.1 (satisfied by `polyVdW` at $\nu = 4$).
  2. Since $\frac{d}{d\nu}\!\left(r'(\nu) - \frac{\check p(\nu) - \pi}{\nu}\right) = \frac{\check p(\nu) - \pi}{\nu^2}$,
     for $\check p(\nu_\pm(\pi)) = \pi$ the exact equal-area identity is
     $$r'(\nu_+(\pi)) - r'(\nu_-(\pi)) = \int_{\nu_-(\pi)}^{\nu_+(\pi)} \frac{\check p(\nu) - \pi}{\nu^2}\,d\nu$$
     (`deriv_sub_eq_maxwellEqualAreaIntegral`). At the Maxwell states of `polyVdW`,
     $r'(\nu_0^+) - r'(\nu_0^-) = 0$ whereas $\int_{\nu_0^-}^{\nu_0^+} \frac{\check p(\nu)}{\nu}\,d\nu > 0$.
- **Lean declarations (`VanDerWaals.lean`, `MaxwellStates.lean`, `PhaseBoundaries.lean`, `NonBarotropic.lean`)**:
  - Amended theorems & identity: `existsUnique_maxwellState`, `deriv_sub_eq_maxwellEqualAreaIntegral`,
    `exists_barotropicPhaseBoundaries`, `exists_nonBarotropicPhaseBoundaries`.
  - Counterexamples: `rBoundedVdW`, `instIsVanDerWaalsEOSRBoundedVdW`,
    `not_exists_vapor_pressure_ge_rBoundedVdW`, `not_exists_maxwellState_rBoundedVdW`,
    `not_exists_staticPhaseBoundary_rBoundedVdW`,
    `not_exists_staticNonBarotropicPhaseBoundary_rBoundedVdW`,
    `not_deriv_sub_eq_integral_pressure_div_id_polyVdW`.

---

### 4. Kinetic Pre-Factor in Eq. `(4.14)` and Half-Plane Signs in Lemma 4.5 (Section 4, line 594 and lines 638–642)

- **Source text (`arXiv:2308.12135v1`, `main.tex:592–595`, `638–642`)**:
  1. After defining $J_{mc}(\nu, \omega) = r(\nu) - \frac{1}{2}\kappa(\nu)\omega^2 - a_{mc}(\nu)$ in
     Eq. `(4.13)` (`line 584`) and setting $J_m = J_{m, c(m)}$ and $j_m = r - a_{m, c(m)}$
     in `line 592`, display `(4.14)` (`line 594`) writes $J_m(\nu, \omega) = j_m(\nu) - \kappa(\nu)\omega^2$
     without the factor $\frac{1}{2}$ (whereas `line 633` computes $D^2 J_m(\nu, \omega) = \mathrm{diag}(j_m''(\nu), -\kappa(\nu))$).
  2. Lemma 4.5 (`lines 638–642`) states that $\{(\nu, \omega) : J_m(\nu, \omega) = -q^1(m)\}$
     contains two symmetric regular curves connecting $(\nu^-(m), 0)$ and $(\nu^+(m), 0)$
     *"in $\{\omega > 0\}$ and in $\{\omega > 0\}$, respectively"*.
- **Formalization note**: Consistent with `(4.13)`, `line 592`, and the Hessian entry $-\kappa(\nu)$
  in `line 633`, $J_m(\nu, \omega) = j_m(\nu) - \frac{1}{2}\kappa(\nu)\omega^2$ (`kortewegFirstIntegral_eq_potential_sub`),
  and the two reflection-symmetric level-set branches $(\nu, \pm\omega^+(\nu))$ lie in $\{\omega > 0\}$
  and $\{\omega < 0\}$, respectively (`levelSet_kortewegFirstIntegral_curves`).
- **Lean declarations (`KortewegPotential.lean`, `KortewegQuadrature.lean`)**:
  - Amended statements: `kortewegFirstIntegral_eq_potential_sub`,
    `hessian_kortewegFirstIntegral_zero_right`, `levelSet_kortewegFirstIntegral_curves`.
  - Counterexamples: `not_hessian_eq_of_missing_half_polyVdW`,
    `not_symmetric_levelSet_curves_both_pos`.

---

### 5. Partial Derivative in the Non-Barotropic Pressure Relation (Section 5, Eq. `(5.4)`, line 669)

- **Source text (`arXiv:2308.12135v1`, `main.tex:668–670`)**: Writes the relation between
  $\tilde\rho(n, s)$ and $\tilde p(n, s)$ as
  $$\tilde p(n, s) = n\tilde\rho(n, s) - \tilde\rho(n, s),$$
  and subsequently uses `(5.4)` to derive smooth entropy conservation $U^\beta s_{,\beta} = 0$
  (`lines 671–675`), the constant-entropy specialization $p = n r'(n) - r(n)$ with
  $r(n) = \tilde\rho(n, s_*)$ (`lines 682–687`), and the extended Korteweg pressure
  $\bar p = n \frac{\delta\bar\rho}{\delta n} - \bar\rho$ (Eq. `(5.7)`, `line 695`).
- **Formalization note**: Equation `(5.4)` omits the partial derivative with respect to $n$ on the
  first term; the thermodynamic Legendre relation consistent with `lines 671–695` is
  $$\tilde p(n, s) = n \frac{\partial\tilde\rho}{\partial n}(n, s) - \tilde\rho(n, s)$$
  (`nonBarotropicPressure`). For the non-barotropic van der Waals energy law
  $\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$ at $s = 0$, the literal expression
  $n\tilde\rho(n, s) - \tilde\rho(n, s)$ (`nonBarotropicPressureLit`) vanishes at $n = 1$
  (disagreeing with $\check p(1) > 0$) and becomes negative at $n = 1/2$.
- **Lean declarations (`NonBarotropicPDE.lean`)**:
  - Amended definition & theorems: `nonBarotropicPressure`,
    `materialDeriv_entropy_eq_zero_of_nonBarotropicEuler`, `nonBarotropicEuler_const_entropy_iff`.
  - Literal definition & counterexample: `nonBarotropicPressureLit`,
    `not_isentropic_and_pos_nonBarotropicPressureLit`.

## Source & Attribution

- **Title**: *On Phase Boundaries in Relativistic Korteweg Fluids*
- **Author(s)**: Heinrich Freistühler (Heinrich Freistuhler)
- **Copyright**: Copyright © 2023 Heinrich Freistühler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.12135 (`arXiv:2308.12135v1`, dated August 21, 2023; arXiv math.AP, submitted August 23, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Mathematical Scope & Standing Conventions

All compiled mathematical results in `main.tex` (`arXiv:2308.12135v1`,
Sections 2–5) are formalized under standard Lean axioms:

1. **Minkowski Spacetime & Differential Operators (`Minkowski.lean`)**: $(1+3)$-dimensional
   Minkowski spacetime $\mathbb{R}^{1,3}$ (`Fin 4 → ℝ`) with signature $(-,+,+,+)$ anchored on
   `PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace` (`PseudoEuclidean.minkowskiInner`,
   `PseudoEuclidean.minkowski13Sign`, `PseudoEuclidean.pseudoHyperbolicHypersphere`), orthogonal
   projection $\Pi^{\alpha\beta} = g^{\alpha\beta} + U^\alpha U^\beta$, unit/future-timelike
   4-velocities, coordinate partial derivatives, contravariant gradients, divergences, the
   d'Alembertian, and 1D stationary profile reductions.
2. **Barotropic & Van der Waals Thermodynamics (`Thermodynamics.lean`, `VanDerWaals.lean`)**:
   Section 2 stable barotropic equations of state (`IsStableBarotropicEOS`), the Lichnerowicz index
   $\hat f$ and conjugate index $\hat\nu$, strict convexity and Legendre duality (`legendre_identity`,
   `dual_deriv_energy`, `dual_deriv_pressure`, `energy_eq_legendre`, `pressure_eq_legendre`),
   general barotropic equations of state (`IsBarotropicFluidEOS`), the spinodal sound-speed relation
   $\hat p'(r(\nu)) = \nu r''(\nu) / r'(\nu)$ (`deriv_pressureOfEnergy_eq`), van der Waals equations
   of state (`IsVanDerWaalsEOS`), low-density limit $\lim_{\nu \to 0^+} \check p(\nu) = 0$
   (`tendsto_barotropicPressure_nhdsGT_zero`), and the quartic van der Waals witness `polyVdW`.
3. **Barotropic Euler & Euler–Korteweg PDEs (`EulerPDE.lean`, `KortewegPDE.lean`)**: Section 2.2
   equivalence of the ideal barotropic Euler equations $T^{\alpha\beta}_{,\beta} = 0$ with the
   companion conservation law $(\nu U^\beta)_{,\beta} = 0$ and equations of motion
   $U^\beta(f U^\alpha)_{,\beta} + f^{,\alpha} = 0$ (`barotropicEuler_iff`,
   `barotropicEuler_iff_of_stableEOS`, `barotropicEuler_iff_of_lichnerowicz`), together with the
   thermobarotropic $(S, \theta)$ (`thermobarotropicEuler_iff`,
   `thermobarotropicEuler_iff_of_temperature`) and isentropic $(n, h)$ (`isentropicEuler_iff`,
   `isentropicEuler_iff_of_stableEOS`) formulations; Section 3 extended energy $\bar\rho$,
   variational identity $\bar f = \delta\bar\rho/\delta\nu$ (`extendedLichnerowicz_eq_eulerLagrange`),
   extended pressure $\bar p$, Korteweg stress tensor $\bar T^{\alpha\beta}$, divergence identity
   (`tensorDiv_kortewegStressTensor_eq`), and $(\bar f, \nu)$ PDE equivalence
   (`korteweg_sufficiency`, `korteweg_iff_of_dense_ne_zero`).
4. **Maxwell Construction, Transverse Self-Intersection & Phase Boundaries (`MaxwellStates.lean`,
   `RankineHugoniotCurve.lean`, `KortewegPotential.lean`, `TravelingWaveODE.lean`,
   `KortewegQuadrature.lean`, `PhaseBoundaries.lean`)**: Section 4 Rankine–Hugoniot reduction
   (`rankineHugoniot_iff_reducedRH`, `rankineHugoniot_zero_iff_reducedRH`), existence and uniqueness
   of static relativistic Maxwell states (`existsUnique_maxwellState`), Implicit Function Theorem
   construction of the transverse self-intersection branches $m \mapsto \nu^\pm(m)$
   (`exists_rkSelfIntersectionBranch`), 1D traveling-wave PDE reduction (`travelingWave_eom_iff`,
   `travelingWave_korteweg_sufficiency`, `travelingWave_korteweg_iff_of_dense_ne_zero`), first-order
   profile ODE and conservation of $J_{mc}$ (`profileODE_iff_firstOrderSystem`,
   `kortewegFirstIntegral_const_of_firstOrderSystem`), three-stationary-point classification of $J_m$
   (`exists_kortewegPotential_stationaryPoints`), regular level-set curves
   (`levelSet_kortewegFirstIntegral_curves`), quadrature construction of $C^3$ heteroclinic profiles
   (`exists_kortewegQuadrature_heteroclinic`), and the main barotropic phase-boundary existence
   theorem (`exists_barotropicPhaseBoundaries`), instantiated on `polyVdW`
   (`barotropicPhaseBoundaries_polyVdW`).
5. **Non-Barotropic Korteweg Phase Boundaries (`NonBarotropicPDE.lean`, `NonBarotropic.lean`)**:
   Section 5 non-barotropic Euler and Euler–Korteweg systems, smooth entropy conservation
   $U^\beta s_{,\beta} = 0$ (`entropyDiv_eq_zero_iff_materialDeriv_eq_zero`,
   `materialDeriv_entropy_eq_zero_of_nonBarotropicEuler`), constant-entropy isentropic reduction
   $s \equiv s_*$ (`nonBarotropicEuler_const_entropy_iff`,
   `tensorDiv_nonBarotropicKortewegStressTensor_const_entropy`), and the main non-barotropic
   phase-boundary existence theorem (`exists_nonBarotropicPhaseBoundaries`), instantiated on
   $\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$ (`nonBarotropicPhaseBoundaries_expPolyVdW`).

### Standing Analytic Conventions

- **Smoothness**: The source's standing phrase *"smooth solutions"* on an open spacetime domain
  $\Omega \subseteq \mathbb{R}^{1,3}$ is formalized at explicit finite `ContDiffOn` / `ContDiff`
  regularity matching the differential order of each PDE ($C^2$ scalar density/index fields and
  $C^1$ 4-velocity fields for second-order Euler systems; $C^3$ density fields, $C^1$ 4-velocity
  fields, and $C^2$ equations of state $r$ and capillarity coefficients $\kappa$ on $(0, \infty)$
  for third-order Euler–Korteweg systems; constructed heteroclinic profiles satisfy global
  `ContDiff ℝ 3` regularity on $\mathbb{R}$).
- **Positive Capillarity**: In Sections 3–5, the Korteweg capillarity coefficient satisfies the
  standard physical positivity condition $\kappa(\nu) > 0$ for $\nu > 0$ (required for the ODE
  division in `(4.12)`, the saddle/maximum Hessian signatures in Lemma 4.4, and existence of
  heteroclinic profiles across the spinodal barrier; see `not_exists_heteroclinic_of_kappa_nonpos`).
- **Source Statement & Formula Notes**: Minor normalization, non-degeneracy, reachability, and
  display-formula discrepancies identified during formalization of `arXiv:2308.12135v1` — each
  accompanied by a compiling counterexample on intended-domain carriers — are documented in
  `## Formalization Notes`.
