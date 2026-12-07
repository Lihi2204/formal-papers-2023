# Formalization of `arXiv:2304.05679v1`: Conservative Difference Schemes for the Rotation-Two-Component Camassa-Holm System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, schemes, conservation laws, algorithmic
reductions, analytical benchmark properties, and Appendix derivation in `arXiv:2304.05679v1`
(with repaired energy conservation in Theorems 2.1(III) and 3.1(III) at $\Omega = 0$ and
machine-checked counterexamples at $\Omega \neq 0$, as detailed in `## Formalization Notes`).
All declarations reside in `namespace Papers.arxiv_2304_05679` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

## Formalization Notes

The notes below record mathematical statement discrepancies and scope clarifications identified
while formalizing Tong Yan, Jiwei Zhang, and Qifeng Zhang, *"Fully Conservative Difference Schemes
for the Rotation-Two-Component Camassa-Holm System with Smooth/Nonsmooth Initial Data"*
(`arXiv:2304.05679v1`, `template.tex`). Each item below cites the compiled TeX location,
describes the discrepancy or scope restriction, points to a machine-checked counterexample on
genuine periodic grid carriers satisfying the standing assumptions of the paper, and identifies
the amended theorem proved in Lean.

---

### 1. Semi-Discrete Energy Conservation Requires $\Omega = 0$ (Theorem 2.1, Part III)

- **Source location**: `template.tex`, Theorem 2.1
  (`template.tex:182–187`) and Part (III) of its proof (`template.tex:221–251`).
- **Statement in `arXiv:2304.05679v1`**: Theorem 2.1 asserts that for the semi-discrete scheme
  `(2.1)`–`(2.3)` (`template.tex:152–161`) of the periodic R2CH system, the semi-discrete
  mass $I_1(t)$, momentum $I_2(t)$, and energy $E(t)$ with $\sigma = 1$ satisfy
  $$\frac{\mathrm{d}}{\mathrm{d}t} I_1(t) = 0, \qquad \frac{\mathrm{d}}{\mathrm{d}t} I_2(t) = 0, \qquad \frac{\mathrm{d}}{\mathrm{d}t} E(t) = 0,$$
  without restricting the rotational speed $\Omega \in [0, 1/4)$.
- **Note**: In the continuous periodic R2CH system, energy $E(t)$ is indeed
  conserved for all $(\sigma, A, \mu, \Omega)$ (formalized as
  `Papers.arxiv_2304_05679.hasDerivAt_contEnergy_zero`), because the sum of the two density-velocity
  couplings
  $$-(1 - 2\Omega A)\bigl(u_x \rho^2 + 2 u \rho \rho_x\bigr) + 2\Omega u \rho (\rho u)_x
    = -\partial_x\bigl((1 - 2\Omega A) u \rho^2\bigr) + \Omega \partial_x(u^2 \rho^2)$$
  is an exact spatial derivative and integrates to zero over a period. In the spatial
  discretization `(2.1)`–`(2.2)`, however, the $(1 - 2\Omega A)$ terms cancel identically via the
  periodic identity `(3.11)` (`sum_rho_mul_densityDiv_eq`), whereas the rotational coupling from
  `(2.1)` leaves an uncancelled discrete residual (`omegaEnergyResidual Ω h u ρ`):
  $$\frac{\mathrm{d}}{\mathrm{d}t} E(t)
    = \mathrm{sigmaEnergyResidual}\,\sigma\,h\,u(t)
      + \frac{\Omega}{2h} \sum_{i=1}^{M} u_i(t)\rho_i(t)
        \bigl[(u_{i+1}(t) + u_i(t))(\rho_{i+1}(t) + \rho_i(t))
            - (u_{i-1}(t) + u_i(t))(\rho_{i-1}(t) + \rho_i(t))\bigr]$$
  (proved as `hasDerivAt_semiDiscreteEnergy`). In `template.tex:244–249`, the
  $(1 - 2\Omega A)$ sums cancel each other, leaving the $2\Omega$ sum on `template.tex:245–246`
  nonzero in general when $\Omega \neq 0$. (Note that `(2.1)` on `template.tex:156` has prefactor
  $\frac{\Omega}{2h}$, which equals $2\Omega \cdot \frac{1}{4h}$ as written on
  `template.tex:245–246`.)
- **Machine-checked counterexample**: `Papers.arxiv_2304_05679.semiDiscrete_energy_not_conserved_of_omega_ne_zero`
  and `Papers.arxiv_2304_05679.semiDiscrete_energy_not_conserved_in_Ico` (`SemiDiscrete.lean`)
  construct, via Picard–Lindelöf local ODE existence (`exists_local_semiDiscreteR2CH`), a $C^1$
  solution $(u(t), \rho(t))$ of `(2.1)`–`(2.3)` on the 5-point periodic grid `ZMod 5` with
  $h = 1 > 0$, $\sigma = 1$, $A = 0$, $\mu = 0$, $\Omega = \frac{1}{10} \in [0, \frac{1}{4})$, and
  strictly positive density $\rho_i(t) > 0$ on $(-\delta, \delta)$ (initial data
  $u(0) = (1, 2, 0, 0, 0)$ and $\rho(0) = (2, 1, 1, 1, 1)$), for which
  $E'(0) = \frac{1}{10} \neq 0$ and $E(t) \neq E(0)$ on $(-\delta, \delta)$.
- **Formalization**: Semi-discrete mass $I_1(t)$ and momentum $I_2(t)$ are proved conserved for all
  $(\sigma, A, \mu, \Omega)$ (`hasDerivAt_semiDiscreteMass_zero`,
  `hasDerivAt_semiDiscreteMomentum_zero`), the exact energy rate is proved for all parameters
  (`hasDerivAt_semiDiscreteEnergy`), and exact semi-discrete energy conservation is proved under
  $\sigma = 1$ and $\Omega = 0$ (or `omegaEnergyResidual = 0`) in
  `hasDerivAt_semiDiscreteEnergy_zero`, `theorem2_1_repaired`,
  `semiDiscrete_conserved_on_Icc`, and `semiDiscrete_conserved_on_Ioo`.

---

### 2. Fully Discrete Energy Conservation Requires $\Omega = 0$ (Theorem 3.1, Part III)

- **Source location**: `template.tex`, Theorem 3.1
  (`template.tex:276–281`) and Part (III) of its proof (`template.tex:317–339`).
- **Statement in `arXiv:2304.05679v1`**: Theorem 3.1 asserts that for the fully discrete implicit
  midpoint scheme `(3.1)`–`(3.4)` (`template.tex:257–267`), the discrete mass $I_1^n$,
  momentum $I_2^n$, and energy $E^n$ with $\sigma = 1$ satisfy
  $$I_1^{n+1} = I_1^n, \qquad I_2^{n+1} = I_2^n, \qquad E^{n+1} = E^n,$$
  without restricting $\Omega \in [0, 1/4)$.
- **Note**: When multiplying `(3.1)` by $u_i^*$ and summing over
  $i = 1, \dots, M$ on `template.tex:329`, the rotational coupling term
  $\frac{\Omega}{2h}\rho_i^*[(u_{i+1}^* + u_i^*)(\rho_{i+1}^* + \rho_i^*) - (u_{i-1}^* + u_i^*)(\rho_{i-1}^* + \rho_i^*)]$
  from `(3.1)` (`template.tex:261`) is omitted from the first equality. Retaining all terms in
  `(3.1)` yields the exact discrete energy balance (`fullyDiscrete_energy_diff_div_tau`):
  $$\frac{E^{n+1} - E^n}{\tau}
    = \mathrm{sigmaEnergyResidual}\,\sigma\,h\,u^*
      + \mathrm{omegaEnergyResidual}\,\Omega\,h\,u^*\,\rho^*.$$
  For $\sigma = 1$ and $\Omega \neq 0$, `omegaEnergyResidual` does not vanish in general. (This
  behavior is also consistent with Table 5, Cases (III)–(IV) in `template.tex:610–630`,
  where $\Omega = 73 \times 10^{-6} \neq 0$: $I_1^n$ is preserved to 14–15 digits while $E^n$
  drifts in the 6th–9th significant digits.)
- **Machine-checked counterexample**:
  `Papers.arxiv_2304_05679.fullyDiscrete_energy_not_conserved_of_omega_ne_zero`
  (`FullyDiscrete.lean`) exhibits an explicit solution step of `(3.1)`–`(3.4)` on `ZMod 5` with
  $h = 1 > 0$, $\tau = \frac{1}{10} > 0$, $\sigma = 1$, $A = 0$, $\mu = 0$,
  $\Omega = \frac{1}{10} \in [0, \frac{1}{4})$, and strictly positive densities
  $\rho^n, \rho^*, \rho^{n+1} > 0$, for which $I_1^{n+1} = I_1^n$ and $I_2^{n+1} = I_2^n$ hold
  exactly while
  $$E^{n+1} - E^n = \frac{1}{100} \neq 0.$$
- **Formalization**: Exact conservation of $I_1^n$ and $I_2^n$ is proved for all
  $(\sigma, A, \mu, \Omega)$ (`fullyDiscrete_mass_conserved`, `fullyDiscrete_momentum_conserved`),
  the exact energy step identity is proved for all parameters (`fullyDiscrete_energy_diff_div_tau`),
  and exact conservation $E^{n+1} = E^n$ is proved when $\sigma = 1$ and
  `omegaEnergyResidual Ω h u_star ρ_star = 0` (`fullyDiscrete_energy_conserved`) and in particular
  when $\sigma = 1$ and $\Omega = 0$ (`fullyDiscrete_energy_conserved_of_omega_zero`,
  `theorem3_1_repaired`, `theorem3_1_trajectory_repaired`).

---

### 3. Scope of Auxiliary Local-Viscosity Identities ($\varepsilon \le 0$ vs. $\varepsilon > 0$)

- **Source location**: `template.tex`, Remark 4.1 (`template.tex:405–429`).
- **Note**: Remark 4.1 defines the threshold-gated local numerical viscosity $R_i^w$ for
  $\varepsilon > 0$ (e.g. $\varepsilon = 10^{-5}$) without claiming discrete mass conservation or
  energy dissipation. In `FullyDiscrete.lean`, `localViscosity_eq_zero_of_smooth` holds for
  arbitrary $\varepsilon$ when all second differences lie below $\varepsilon h$, whereas the
  supplementary zero-sum and negative-semidefinite pairing identities
  `sum_localViscosity_eq_zero_of_le_zero` ($\varepsilon h \le 0$) and
  `sum_mul_localViscosity_nonpos_of_le_zero` / `sum_mul_localViscosity_le_zero_of_le_zero`
  ($h > 0, \varepsilon \le 0$) apply specifically to the global-viscosity / non-positive threshold
  regime where `viscIndicator` is identically $1$. For strictly positive thresholds
  $\varepsilon > 0$, nodal threshold gating breaks both identities in general, as proved by
  `exists_sum_localViscosity_ne_zero_of_pos` ($\sum_i R_i^w = -1 \neq 0$) and
  `exists_sum_mul_localViscosity_pos_of_pos` ($\sum_i w_i R_i^w = 9 > 0$) on `ZMod 5` with
  $h = 1, \varepsilon = \frac{3}{2}$.

## Source & Attribution

- **Title**: *Fully Conservative Difference Schemes for the Rotation-Two-Component Camassa-Holm System with Smooth/Nonsmooth Initial Data*
- **Author(s)**: Tong Yan, Jiwei Zhang, Qifeng Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2304.05679 (`arXiv:2304.05679v1`); arXiv math.NA (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, conservation identity, matrix property, algorithmic reduction, and analytical
derivation in `arXiv:2304.05679v1` is formalized under standard Lean axioms:

1. **Section 1 — Continuous Periodic R2CH System (`ContinuousR2CH.lean`)**:
   - Momentum formulation `(1.2)`–`(1.3)` (`template.tex:83–87`, `IsContinuousR2CH`),
     expanded PDE `(1.4)`–`(1.5)` (`template.tex:97–100`, `IsContinuousR2CHExpanded`),
     their equivalence (`isContinuousR2CH_iff_expanded`), and reduction to the classical
     Camassa-Holm equation `(1.1)` (`template.tex:75–77`, `IsClassicalCH`,
     `isContinuousR2CH_reduces_to_CH`).
   - Exact conservation of continuous mass $I_1$, momentum $I_2$, and energy $E$ on $[0, L]$ for
     all parameters $(\sigma, A, \mu, \Omega)$ (`hasDerivAt_contMass_zero`,
     `hasDerivAt_contMomentum_zero`, `hasDerivAt_contEnergy_zero`), plus non-constant periodic
     traveling-wave solutions (`travelingWave_satisfies_continuousR2CH`).
2. **Section 2 — Spatial Semi-Discrete Conservative Scheme (`DiscreteOps.lean`, `SemiDiscrete.lean`)**:
   - Periodic grid operators on `ZMod M` (`centralDiff`, `momentumOp`, `thirdDiff`, `densityFlux`,
     `densityDiv`, `momentumAdv`, `r2chSpatialRhs`), summation-by-parts identities, and the
     semi-discrete scheme `(2.1)`–`(2.3)` (`IsSemiDiscreteR2CH`, `template.tex:152–161`).
   - Conservation of semi-discrete mass $I_1(t)$ and momentum $I_2(t)$ for all parameters
     (`hasDerivAt_semiDiscreteMass_zero`, `hasDerivAt_semiDiscreteMomentum_zero`), exact energy
     rate $\frac{\mathrm{d}}{\mathrm{d}t}E(t) = \mathrm{sigmaEnergyResidual} + \mathrm{omegaEnergyResidual}$
     (`hasDerivAt_semiDiscreteEnergy`), amended Theorem 2.1 for $\sigma = 1, \Omega = 0$
     (`theorem2_1_repaired`, `semiDiscrete_conserved_on_Icc`, `semiDiscrete_conserved_on_Ioo`),
     autonomous ODE local existence via Picard–Lindelöf (`exists_local_semiDiscreteR2CH`), and a
     positive-density counterexample when $\Omega \neq 0$
     (`semiDiscrete_energy_not_conserved_in_Ico`; see `## Formalization Notes`).
3. **Section 3 — Fully Discrete Implicit Midpoint Scheme (`FullyDiscrete.lean`)**:
   - Implicit midpoint step `(3.1)`–`(3.4)` (`IsFullyDiscreteStep`, `template.tex:257–267`) and
     multi-step trajectories (`IsFullyDiscreteTrajectory`), intermediate step identities
     `(3.8)`–`(3.11)` (`template.tex:284–325`), exact conservation of $I_1^n$ and $I_2^n$ for all
     parameters (`fullyDiscrete_mass_conserved`, `fullyDiscrete_momentum_conserved`), exact energy
     difference rate (`fullyDiscrete_energy_diff_div_tau`), amended Theorem 3.1 for
     $\sigma = 1, \Omega = 0$ (`theorem3_1_repaired`, `theorem3_1_trajectory_repaired`), and a
     positive-density 5-point counterexample when $\Omega \neq 0$
     (`fullyDiscrete_energy_not_conserved_of_omega_ne_zero`; see `## Formalization Notes`).
4. **Section 4 — Circulant Momentum Matrix, $\mathbf{B}^{-1}$ Reduction, and Local Viscosity (`DiscreteOps.lean`, `FullyDiscrete.lean`)**:
   - Symmetric circulant representation of $\mathbf{B} = I - D_1^2$ (`momentumMatrix`,
     `momentumMatrix_mulVec`, `momentumCirculantVec_of_five_le`), symmetry
     (`isSymm_momentumMatrix`), strict diagonal dominance (`strictDiagDom_momentumMatrix`),
     positive definiteness (`posDef_momentumMatrix`), and invertibility (`isUnit_momentumMatrix`).
   - Equivalent reduced $\mathbf{B}^{-1}$ formulation `(4.1)`–`(4.3)` (`IsReducedBInvStep`,
     `isFullyDiscreteStep_iff_reducedBInvStep`, `template.tex:364–374`) and fixed-point
     extrapolation soundness in Algorithm 1 (`algorithm1_extrapolation_sound`,
     `template.tex:392–403`).
   - Threshold-based local numerical viscosity from Remark 4.1 (`template.tex:405–429`;
     `viscIndicator`, `localViscosity`), vanishing on sub-threshold gradients
     (`localViscosity_eq_zero_of_smooth`), zero-sum and negative-semidefinite energy pairing in the
     global-viscosity regime $\varepsilon \le 0$ where `viscIndicator = 1`
     (`sum_localViscosity_eq_zero_of_le_zero`, `sum_mul_localViscosity_nonpos_of_le_zero`,
     `sum_mul_localViscosity_le_zero_of_le_zero`), and counterexamples showing that both fail in
     general for $\varepsilon > 0$ (`exists_sum_localViscosity_ne_zero_of_pos`,
     `exists_sum_mul_localViscosity_pos_of_pos`; see `## Formalization Notes`).
5. **Section 5 — Analytical Properties of Benchmark Initial Data (`FullyDiscrete.lean`)**:
   - Analytical observations accompanying Examples 5.1, 5.4, and 5.5 (`template.tex:446–451,
     796–806, 858–867`): vanishing vs. strict positivity of discrete momentum under odd velocity /
     nonzero rotation (`discreteMomentum_zero_of_odd`, `discreteMomentum_pos_of_zero_vel_pos_omega`,
     `discreteMomentum_pos_of_odd_pos_omega`), vanishing of the discrete third-order quantity
     $H^0 = 0$ for odd velocity and even density (`discreteThirdInvariant_eq_zero_of_odd_even`,
     `discreteThirdInvariant_zero_vel`, Eq. (5.1) at `template.tex:978–980`), and antisymmetry and
     jump discontinuities of the piecewise-smooth peakon–antipeakon initial velocity
     (`exam54InitialVelocity_antisymm`, `not_continuousAt_exam54InitialVelocity_quarter`,
     `not_continuousAt_exam54InitialVelocity_three_quarters`).
   - Empirical floating-point error tables (Tables 1–5, `template.tex:468–634`) and solution plots
     (Figures 1–20, `template.tex:636–991`) in Section 5 are numerical experiments rather than
     mathematical theorems and lie outside the theorem scope.
6. **Appendix — Hyperbolic Reformulation and Third-Order Conservation Law (`ContinuousR2CH.lean`, `AppendixConservation.lean`)**:
   - Periodic modified Helmholtz inverse $G_L * f = (1 - \partial_x^2)^{-1} f$ (`helmholtzConv`),
     periodicity, $C^2$/$C^3$ regularity, uniqueness, nonlocal potentials `(6.1)`
     (`template.tex:1027–1029`, `appendixPotentialG`, `appendixPotentialH`), hyperbolic system
     (`template.tex:1017–1020`) and decoupled form `(6.2)` (`template.tex:1031–1033`,
     `IsHyperbolicR2CH`, `hyperbolicR2CH_eq_A4`), equivalence with Eqs. `(1.2)`–`(1.3)`
     for $\sigma = 1, \Omega = 0$ (`isContinuousR2CH_one_zero_iff_hyperbolic`), and conservation of
     the third-order continuous invariant $\frac{\mathrm{d}}{\mathrm{d}t} H(t) = K_1 + K_2 + K_3 = 0$
     (`(6.3)` at `template.tex:1037–1045`, `hasDerivAt_contThirdInvariant_zero`,
     `hasDerivAt_contThirdInvariant_zero_of_continuousR2CH`).

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2304_05679/DiscreteOps.lean` | Periodic finite-difference operators on `ZMod M`, discrete invariants, summation-by-parts identities, and SPD circulant matrix `momentumMatrix` |
| `Papers/arxiv_2304_05679/ContinuousR2CH.lean` | Continuous periodic R2CH PDE, classical CH reduction, conservation of $I_1, I_2, E$, and periodic Helmholtz convolution `helmholtzConv` |
| `Papers/arxiv_2304_05679/SemiDiscrete.lean` | Section 2 semi-discrete scheme, Theorem 2.1 (repaired), local ODE existence, and rotational energy counterexample |
| `Papers/arxiv_2304_05679/FullyDiscrete.lean` | Section 3 fully discrete scheme, Theorem 3.1 (repaired), rotational energy counterexample, Section 4 $\mathbf{B}^{-1}$ reduction and local viscosity, and Section 5 benchmark properties |
| `Papers/arxiv_2304_05679/AppendixConservation.lean` | Appendix hyperbolic reformulation and third-order conservation law $\frac{\mathrm{d}}{\mathrm{d}t} H = 0$ |
| `## Formalization Notes` | Statement discrepancies, counterexamples for Theorems 2.1(III) and 3.1(III) when $\Omega \neq 0$, and scope of local-viscosity identities |
