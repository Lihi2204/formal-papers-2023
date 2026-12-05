# Variable-moment fluid closures with Hamiltonian structure (`arXiv:2308.02733v1`)

Lean 4 formalization of J. W. Burby, *"Variable-moment fluid closures with Hamiltonian structure"*,
`arXiv:2308.02733v1` (2023), covering Sections 1–6 (tensor algebra, contactomorphism Lie theory,
Scovel–Weinstein reduction, arbitrary-order truncated fluid comoment Lie algebras, exact moment
Poisson maps $\Gamma_{m_0}$, Vlasov–Poisson collectivisation, $m_0 = 0, 1, 2$ collective PDEs and
1D Bohm–Gross linearized stability, and the Section 6 data-driven closure framework).

All theorems in this repository target (`Papers.«arxiv-2308.02733»`) are proved **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero extra
axioms, and zero external assumptions.

## Source & Attribution

- **Title**: *Variable-moment fluid closures with Hamiltonian structure*
- **Author(s)**: J. W. Burby
- **Copyright**: Copyright © 2023 J. W. Burby (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02733 (`arXiv:2308.02733v1`); arXiv physics.plasm-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Phase-space & functional analytic carriers**: Configuration space is $Q = \mathbb{R}^N$
  (`Fin N → ℝ`) and phase space is $P = Q \times Q^*$, equipped with smooth function spaces
  $C(Q)$ and $C(P)$ (`ContMDiffMap` with smoothness $\infty$), canonical symplectic structure
  $\omega = -d\vartheta$ (`TauCeti.SymplecticForm`), algebraic distributional duals $C^*(Q)$,
  $C^*(P)$, and $\mathcal{M}_1^{m_0}$ (`Module.Dual ℝ`), and Lebesgue $L^2(\mathbb{R}^N)$ pairings.
- **Theorem 1 (`ContactomorphismGroup`)**: Formalized as an exact bijection
  `contactomorphismFactorizationEquiv : B × S ≃ U_G` on the Lagrangian zero-section graph
  neighborhood $U_G \subset G$ together with smooth Banach (in particular finite-dimensional)
  parameter-family equivalence (`smooth_family_factorization_iff`), rather than constructing an
  infinite-dimensional Fréchet Lie group atlas on $G$.
- **Theorem 3 & Vlasov–Poisson collectivisation (`ExactMomentReduction`,
  `CollectiveVlasovPoisson`, `InfiniteRankPotential`, `CollectivisationWitnesses`)**:
  Variational derivatives and Poisson-map identities are formalized via directional Gâteaux
  derivatives along smooth curves (`HasPhaseVariationalDeriv`, `HasClosureVariationalDeriv`,
  `HasTauShiftDeriv`) and domain-restricted variational/coordinate derivatives on point-separating
  subspaces $D \subseteq C^*(Q)$ (`HasPhaseVariationalDerivOn`, `HasClosureCoordDerivOn`,
  `theorem3_sw_map_for_moments_coord_on`). Joint non-vacuity is proved explicitly both for
  finite-rank symmetric potential operators $\hat{V}$ on all of $C^*(Q)$
  (`exactMomentReduction_nonvacuous_witness`) and for a genuinely infinite-rank symmetric
  potential operator $\hat{V}$ supported on $\ell^2(\mathbb{N}) \hookrightarrow D \subseteq C^*(Q)$
  (`exactMomentReduction_infiniteRank_nonvacuous_witness`).
- **Discussion & source discrepancies**: Section 7 (Discussion, lines 681–700) consists of
  qualitative outlook and open research questions and lies outside the formalized theorem scope.
  Four mathematical/typographical discrepancies identified in compiled `arXiv:2308.02733v1` are
  documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv-2308.02733.lean](Papers/arxiv_2308_02733/) — Umbrella module re-exporting all 19
  formalization leaves.
- [MomentTensorAlgebra.lean](Papers/arxiv_2308_02733/MomentTensorAlgebra.lean) — Symmetric tensor fields, $\mathcal{M}_n^{m_0}$
  / $\mathcal{C}_n^{m_0}$, symmetrized product $\odot$, invertible binomial centered/raw moment
  transformations (Eq. (20)), and $m_0 = 2$ degree-3 closure $\mathcal{T}$ identity.
- [PhaseSpacePoissonAlgebra.lean](Papers/arxiv_2308_02733/PhaseSpacePoissonAlgebra.lean) — Phase space $P = Q \times Q^*$,
  $\vartheta$, $\omega = -d\vartheta$ (`TauCeti.SymplecticForm`), Poisson `LieAlgebra ℝ` on
  $C(P)$, and Lie subalgebras $C_{\mathfrak{b}}(P)$ and $C_{\mathfrak{s}}(P)$.
- [ContactomorphismGroup.lean](Papers/arxiv_2308_02733/ContactomorphismGroup.lean) — Strict contactomorphism group $G$,
  symplectic invariance $\Phi^*\omega = \omega$, subgroups $B$ and $S$, and **Theorem 1**
  (`theorem1_contactomorphism_unique_factorization`, `contactomorphismFactorizationEquiv`,
  `smooth_family_factorization_iff`).
- [ScovelWeinstein.lean](Papers/arxiv_2308_02733/ScovelWeinstein.lean) — Infinitesimal contactomorphism Lie algebra
  $\mathfrak{g} \simeq_{\mathrm{Lie}} C(P)$, adjoint actions $\mathrm{Ad}_g$, and subalgebras
  $\mathfrak{b}, \mathfrak{s} \subset \mathfrak{g}$ (including zero-section tangency).
- [ScovelWeinsteinReduction.lean](Papers/arxiv_2308_02733/ScovelWeinsteinReduction.lean) — Direct-sum splits
  $\mathfrak{g} = \mathfrak{b} \oplus \mathfrak{s}$, coadjoint action $\mathrm{Ad}^*_g$, Section 3
  subalgebra/quotient obstructions, Scovel–Weinstein Poisson map $\Gamma$, reduced map
  $\Gamma_{\mathcal{I}}$, and general collectivisation.
- [ComomentEmbeddings.lean](Papers/arxiv_2308_02733/ComomentEmbeddings.lean) — Smooth comoments `SmoothComomentVec`,
  $L^2$ pairing, momentum polynomial embedding $I_{n_1}^{n_2}$, and weighted Taylor projection
  $\Pi_{m_0}$.
- [ComomentLieAlgebra.lean](Papers/arxiv_2308_02733/ComomentLieAlgebra.lean) — Vanishing-order ideals
  $\mathcal{I}_{m_0} \triangleleft C_{\mathfrak{s}}(P)$, **Theorem 2**
  (`theorem2_comoment_jacobi`, Eq. (5)), Remark 1 / Eq. (6),
  and degree-$0$ non-closure.
- [ClosurePoissonBracket.lean](Papers/arxiv_2308_02733/ClosurePoissonBracket.lean) — Direct-sum Poisson bracket
  $\{\cdot, \cdot\}_{m_0}$ (Eq. (7)) on $P_{m_0}$ and Jacobi identity.
- [ClosureBracketSpecializations.lean](Papers/arxiv_2308_02733/ClosureBracketSpecializations.lean) — Explicit
  specializations Eqs. (8), (9), and (10) for
  $m_0 = 0, 1, 2$ and Hamiltonian vector fields for $\mathcal{H}_{0,1,2}$.
- [MomentClosureDynamics.lean](Papers/arxiv_2308_02733/MomentClosureDynamics.lean) — Collective Hamiltonians
  $\mathcal{H}_{0,1,2}$, functional derivatives, and exact centered-to-raw PDE equivalences for
  $m_0 = 0, 1, 2$.
- [ExactMomentReduction.lean](Papers/arxiv_2308_02733/ExactMomentReduction.lean) — Adjoint map $\Pi_{m_0}^*$, reduced
  moment map $\Gamma_{m_0}$ (Eq. (11)), and **Theorem 3**
  (`theorem3_sw_map_for_moments`, `theorem3_sw_map_for_moments_coord_on`).
- [MomentReproduction.lean](Papers/arxiv_2308_02733/MomentReproduction.lean) — Remark 1 exact moment reproduction
  (`exists_gammaMomentMap_reproducing_moments`) and explicit $m_0 = 1, 2$ closures via
  $\Gamma_{m_0}$.
- [CollectiveVlasovPoisson.lean](Papers/arxiv_2308_02733/CollectiveVlasovPoisson.lean) — Physical Vlasov–Poisson Hamiltonian
  $\mathcal{H}(f)$, pullbacks $\Gamma_{m_0}^*\mathcal{H} = \mathcal{H}_{m_0}$, variational
  derivatives, and Vlasov–Poisson collectivisation (`gammaMomentMap_collectivisation_vlasovPoisson`).
- [VlasovPoissonFunctionalDerivs.lean](Papers/arxiv_2308_02733/VlasovPoissonFunctionalDerivs.lean) — Integration-by-parts
  identification of Scovel–Weinstein variational derivatives of $\mathcal{H}_{0,1,2}$ with
  explicit functional derivatives, plus weak Liouville correspondence.
- [InfiniteRankPotential.lean](Papers/arxiv_2308_02733/InfiniteRankPotential.lean) — Construction of an infinite-rank
  symmetric potential operator $\hat{V} : D \to C(Q)$ on a point-separating subspace
  $D \subseteq C^*(Q)$ containing an $\ell^2(\mathbb{N})$ embedding.
- [CollectivisationWitnesses.lean](Papers/arxiv_2308_02733/CollectivisationWitnesses.lean) — Explicit finite-rank and
  infinite-rank joint non-vacuity witnesses for Theorem 3 and Vlasov–Poisson collectivisation.
- [StabilityAndDataDriven.lean](Papers/arxiv_2308_02733/StabilityAndDataDriven.lean) — Vlasov-to-moment-hierarchy
  derivation (Eqs. (1), (2), and (3)) and
  counterexample to the printed Section 1 force factor.
- [BohmGrossStability.lean](Papers/arxiv_2308_02733/BohmGrossStability.lean) — 1D homogeneous equilibria, linearized
  Fourier dispersion relation, repaired Bohm–Gross spectrum, high-$k$ $\Theta(\sqrt{|k|})$ growth,
  and mode-stability characterization with errata counterexamples.
- [DataDrivenClosure.lean](Papers/arxiv_2308_02733/DataDrivenClosure.lean) — Section 6 moment-consistent models, binomial
  candidate moment formula Eq. (20), $m_0 = 1$ Hamiltonian vector field,
  explicit loss $S(W)$, and moment-consistency integral counterexample.

## Build & Verification

```bash
lake build
lake exe axioms --module 'Papers.«arxiv-2308.02733»'
```

## Formalization Notes

This document records verified mathematical and typographical discrepancies in the compiled source
`main.tex` (`arXiv:2308.02733v1`) of J. W. Burby,
*"Variable-moment fluid closures with Hamiltonian structure"*, together with compiling counterexamples
and repaired formal statements under standard Lean axioms.

### 1. Electrostatic Force Mass Factor in the Vlasov Equation (Section 1, line 50)

- **Compiled source (`arXiv:2308.02733v1`, `main.tex:50`)**:
  In momentum coordinates $(q, p)$ (lines 53, 57), the Vlasov transport equation is printed as
  $$\partial_t f + m^{-1} p_i\,\partial_{q^i} f - e\,m^{-1}\partial_{q^i} V\,\partial_{p_i} f = 0.$$
- **Statement discrepancy**:
  Because $p$ denotes canonical momentum rather than velocity, multiplying by $p_j$ and integrating
  over $p$ yields an electrostatic force term $-e m^{-1} n \nabla V$
  (`vlasov_implies_momentumHierarchyEq_scaled` in
  [StabilityAndDataDriven.lean](Papers/arxiv_2308_02733/StabilityAndDataDriven.lean)), rather than the $-e n \nabla V$
  and $-e(\nabla V\,\bm{P} + \bm{P}\,\nabla V)$ terms printed in the momentum and momentum-flux
  hierarchy equations Eq. (2) and Eq. (3) (lines 62–63) or the
  canonical Hamiltonian equations generated by $\mathcal{H}(f)$ in Section 5 (Eq. (12), where
  $h_{\mathrm{VP}} = \frac{1}{2m}|p|^2 + e V(q)$ gives $\dot{p} = -e \nabla V$).
- **Compiling counterexample**:
  `erratum_printed_vlasov_mass_factor` in
  [StabilityAndDataDriven.lean](Papers/arxiv_2308_02733/StabilityAndDataDriven.lean) takes $N = 1$, $m = 2$, $e = 1$,
  $V(t, q) = -q_0$, and $f(t, q, p) = \exp(-(p_0 - t/2)^2)$, showing that the printed equation
  `HoldsVlasovEq 2 1 f V` holds identically while Eq. (2)
  (`HoldsMomentumHierarchyEq 2 1`) fails.
- **Repaired formulation**:
  `HoldsCanonicalVlasovEq` in [StabilityAndDataDriven.lean](Papers/arxiv_2308_02733/StabilityAndDataDriven.lean) uses the
  canonical force term $-e\,\partial_{q^i} V\,\partial_{p_i} f$, under which
  `vlasov_implies_densityHierarchyEq`, `vlasov_implies_momentumHierarchyEq`,
  `vlasov_implies_momentumFluxHierarchyEq`, and `canonicalVlasov_implies_weak_liouville`
  (in [VlasovPoissonFunctionalDerivs.lean](Papers/arxiv_2308_02733/VlasovPoissonFunctionalDerivs.lean)) hold with the exact
  printed hierarchy coefficients.

### 2. Numerical Coefficient Inside the Radical of 1D Bohm–Gross Dispersion (Section 5, lines 598 & 602)

- **Compiled source (`arXiv:2308.02733v1`, `main.tex:598, 602`)**:
  For the 1D ($N = 1$) linearization of the $m_0 = 2$ closure Eqs. (13)–(16)
  around a stationary homogeneous equilibrium $(\psi, n, \bm{P}, \mathbb{S}) = (0, n_0, 0, \mathbb{S}_0)$
  with $\mathbb{S}_0 > 0$, lines 598 and 602 state
  $$\omega^2 = \omega_p^2\left(\frac{1}{2} + \frac{1}{2}\sqrt{1 + 4 v_{\mathrm{th}}^2 k^2 / \omega_p^2}\right), \qquad
    \gamma^2 = -\omega_p^2\left(\frac{1}{2} - \frac{1}{2}\sqrt{1 + 4 v_{\mathrm{th}}^2 k^2 / \omega_p^2}\right).$$
- **Statement discrepancy**:
  In 1D, the degree-3 moment closure
  $\mathcal{T} = 3 m \bm{v} \odot \mathbb{S} - 3 m^2 \bm{v}\bm{v}\odot\bm{P} + m^3 n \bm{v}\bm{v}\bm{v}$
  (lines 591–592) linearizes around $(0, n_0, 0, \mathbb{S}_0)$ to
  $\delta\mathcal{T} = 3 m \mathbb{S}_0 \delta v$ (since $(\bm{v}\odot\mathbb{S}_0)_{000} = v_0 \mathbb{S}_0$).
  Substituting plane-wave perturbations $e^{\lambda t + i k q}$ into the linearized equations yields
  the quartic dispersion relation $\lambda^4 + \omega_p^2 \lambda^2 - 3 \omega_p^2 v_{\mathrm{th}}^2 k^2 = 0$
  (`linearized_pde_iff_fourier_eigenmode` and `m2Linearized_eigenvalue_iff_dispersion` in
  [BohmGrossStability.lean](Papers/arxiv_2308_02733/BohmGrossStability.lean)). Solving this quadratic in $\lambda^2$ gives
  discriminant $\omega_p^4(1 + 12 v_{\mathrm{th}}^2 k^2 / \omega_p^2)$, so the coefficient inside the
  square root is `12` rather than `4`.
- **Compiling counterexample**:
  `erratum_bohmGross_paper_coeff_four_false` in
  [BohmGrossStability.lean](Papers/arxiv_2308_02733/BohmGrossStability.lean) proves at $m = e = n_0 = \mathbb{S}_0 = k = 1$
  that neither $i \omega_{\mathrm{paper}}$ nor $\gamma_{\mathrm{paper}}$ from the coefficient-`4`
  formulas is an eigenvalue of `m2LinearizedFourierMatrix 1 1 1 1 1`.
- **Repaired formulation**:
  `bohmGrossFreqSq` and `growthRateSq` in [BohmGrossStability.lean](Papers/arxiv_2308_02733/BohmGrossStability.lean) replace
  `4` by `12`, recovering the exact four-eigenvalue spectrum $\{\pm i\omega, \pm \gamma\}$ in
  `m2_positive_S0_spectrum` and preserving the $\gamma(k) = \Theta(\sqrt{|k|})$ asymptotics
  (`growthRate_div_sqrt_abs_tendsto`).

### 3. High-Wavenumber Instability for $\mathbb{S}_0 < 0$ Equilibria (Section 5, line 604)

- **Compiled source (`arXiv:2308.02733v1`, `main.tex:604`)**:
  Line 604 states parenthetically: *"(Curiously, equilibria with $\mathbb{S}_0 < 0$ are linearly stable!)"*
- **Statement discrepancy**:
  When $\mathbb{S}_0 < 0$ (so $v_{\mathrm{th}}^2 = \mathbb{S}_0 / (m^2 n_0) < 0$), the quadratic
  discriminant $\omega_p^4(1 + 12 v_{\mathrm{th}}^2 k^2 / \omega_p^2)$ is non-negative only for
  low-wavenumber modes satisfying $12 |\mathbb{S}_0| k^2 \le m^2 n_0 \omega_p^2$, where all four
  eigenvalues are purely imaginary. Whenever $12 |\mathbb{S}_0| k^2 > m^2 n_0 \omega_p^2$, the roots
  for $\lambda^2$ become a complex conjugate pair with nonzero imaginary part, producing an
  unstable Fourier mode with $\mathrm{Re}\,\lambda > 0$.
- **Compiling counterexample**:
  `erratum_neg_S0_high_k_unstable` in [BohmGrossStability.lean](Papers/arxiv_2308_02733/BohmGrossStability.lean) constructs
  the mode $m = e = n_0 = 1$, $\mathbb{S}_0 = -1$, $k = 2$, where $12 |\mathbb{S}_0| k^2 = 48 > 4\pi = m^2 n_0 \omega_p^2$,
  and proves the existence of an eigenvalue $\lambda \in \mathbb{C}$ of
  `m2LinearizedFourierMatrix 1 1 1 (-1) 2` with $\mathrm{Re}\,\lambda > 0$.
- **Repaired formulation**:
  `m2_neg_S0_mode_stable_iff` in [BohmGrossStability.lean](Papers/arxiv_2308_02733/BohmGrossStability.lean) establishes the
  sharp mode-wise linear stability criterion $\mathrm{Re}\,\lambda \le 0 \iff 12 |\mathbb{S}_0| k^2 \le m^2 n_0 \omega_p^2$.

### 4. Integration Variable in the Moment-Consistency Condition (Section 6, line 637)

- **Compiled source (`arXiv:2308.02733v1`, `main.tex:637`)**:
  The consistency relation for a centered model $\mathcal{F}_0 : \mathcal{M}_0^{m_0} \to C^*(P)$
  is printed as $\mu^k_{i_1 \dots i_k} = \int p_{i_1}\,\dots\,p_{i_k}\,\mathcal{F}_0(\bm{\mu})\,dq$.
- **Statement discrepancy**:
  Fluid moments integrate over momentum $p$ (`dp`) rather than configuration $q$ (`dq`), as used in
  lines 57 and 346 and in Eqs. (18) and (19) (lines 647 and
  652) immediately below line 637.
- **Compiling counterexample**:
  `erratum_momentConsistency_dq_vs_dp_false` in
  [DataDrivenClosure.lean](Papers/arxiv_2308_02733/DataDrivenClosure.lean) exhibits for $N = 1$, $m_0 = 0$ the centered
  Gaussian model $\mathcal{F}_0(\mu)(q, p) = \mu^0(q)\,\pi^{-1/2} e^{-p_0^2}$, proving that it
  satisfies `IsMomentConsistent F₀` (using $dp$) for all $\mu$, while the $dq$-integral fails to
  recover $\mu^0(q) = e^{-q_0^2}$ at $q = 1$, $p = 0$.
- **Repaired formulation**:
  `IsMomentConsistent` in [DataDrivenClosure.lean](Papers/arxiv_2308_02733/DataDrivenClosure.lean) uses the momentum
  integral `kineticMoment`, matching Eq. (18) and recovering Eq. (20)
  in `candidateMoment_eq_binomialRawMoment`.
