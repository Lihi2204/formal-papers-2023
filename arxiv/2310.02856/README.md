# Formalization of *Locality bounds for quantum dynamics at low energy* (`arXiv:2310.02856v1`)

## Formalization Notes

All entries below apply strictly to compiled LaTeX in `main.tex`
(`arXiv:2310.02856v1`, published as Phys. Rev. B 109, 094310, 2024). Every counterexample and
amended theorem below is proved in `namespace Papers.arxiv_2310_02856` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of Statement Discrepancies

| # | Source location (`main.tex`) | Literal claim | Counterexample theorem | Repaired / sharp theorem(s) |
|:--- |:--- |:--- |:--- |:--- |
| 1 | Sec. 2.2, Eq. (2.25) (line 305) | $v_i = \alpha p^{\alpha-2}(p_i f p^2 + p^2 f^2 p_i)p^{\alpha-2}$ | `erratum_even_velocity_commutator_f_sq_counterexample` | `commutator_posOp_schwartzHamEven`, `norm_lowEnergyVelExpEven_le` |
| 2 | Sec. 3, Eq. (3.11) (line 428) | $\mathrm{i}[x, H] = \alpha(\nabla^\dagger)^{\alpha-1}(\nabla^\dagger f + f\nabla)\nabla^{\alpha-1}$ | `erratum_lattice_commutator_sign_counterexample` | `neg_I_smul_latticePos_latticeHamiltonian_comm`, `norm_inner_lowEnergyProj_heisenbergObs_latticeVelocity_le` |
| 3 | Sec. 4, Eq. (4.10) (line 572) | $[x_i, H] = \alpha(\nabla_i^\dagger)^{\alpha-1}(\nabla_i^\dagger F_i + F_i \nabla_i)\nabla_i^{\alpha-1}$ | `erratum_manyBody_commutator_missing_I_counterexample` | `manyBodyPos_manyBodyKinetic_comm` |
| 4 | Sec. 4, Eqs. (4.11), (4.12), (4.14) (lines 579, 586, 592) | Missing $\alpha$, $a$, and factor-of-$2$ prefactors in $v_{\mathrm{typ}}$ bounds | `erratum_manyBody_vtyp_prefactor_counterexample` | `manyBody_typical_velocity_bound_sharp`, `manyBody_typical_velocity_bound_b_form` |
| 5 | Sec. 4, lines 615–617 & Eq. (4.14) (line 592) | Eq. (4.14) holds for attractive Bose–Hubbard ($U < 0$) | `erratum_attractive_boseHubbard_counterexample` | `boseHubbard_typical_velocity_bound` ($U \ge 0$), `fermiHubbard_typical_velocity_bound_any_U` ($U \in \mathbb{R}$) |
| 6 | App. A, Eq. (A9) (line 713) | $- \mathrm{Re}\langle\phi, (L_\mu^\alpha + L_\mu^{\dagger\alpha})\phi\rangle \le 4^\alpha \sinh^{2\alpha}(\mu/2)\|\phi\|^2$ for $\alpha = 3$ | `erratum_thermal_sinh_bound_alpha_three_counterexample` | `neg_two_mul_re_twistedSymbolReal_le_alpha_one`, `_two`, `thermal_matrixElement_le_universal` |
| 7 | App. A, Eqs. (A5) & (A9) (lines 694, 713) | $\frac{\mathrm{d}}{\mathrm{d}\beta}\langle\phi\|\phi\rangle \le 4^\alpha \sinh^{2\alpha}(\mu/2)\langle\phi\|\phi\rangle$ at $\alpha = 3$ | `erratum_thermal_walkode_alpha_three_counterexample` | `thermal_matrixElement_sq_le_alpha_one`, `_two`, `thermal_matrixElement_le_universal` |
| 8 | App. A, Eq. (A14) (line 743) | Symmetrized bound omits factor $2$ before $\sum_n \|\phi_n\|^2 \sum_m |\cosh(\mu(n-m)/2)-1| |H_{nm}|$ | `erratum_thermal_dLocal_factor_two_counterexample` | `neg_re_inner_dLocal_clamped_le`, `thermal_matrixElement_le_dLocal` |
| 9 | App. A, Eq. (A16) (line 753) | $\sup_n \sum_m |n-m|^2 |H_{nm}| \le 2 d \sup_{n,m} |H_{nm}|$ | `erratum_thermal_dLocal_second_moment_counterexample` | `sum_sq_dist_norm_matrixElement_le`, `thermal_matrixElement_le_dLocal` |

---

### Domain and Bounded-Potential Conventions for Schrödinger-Picture Ehrenfest Derivatives

While all main Heisenberg-picture low-energy velocity bounds on the lattice
(`norm_inner_lowEnergyProj_heisenbergObs_latticeVelocity_le`,
`norm_inner_singleBandHopping_lowEnergy_le`,
`manyBody_single_particle_velocity_bound_sharp`,
`manyBody_subset_velocity_bound_sharp`,
`manyBody_typical_velocity_bound_sharp`, and their $b$-form variants) as well as the
thermal locality bounds in Appendix A hold for **arbitrary unbounded nonnegative potentials**
$V \ge 0$ without any upper bound on $V$, the Schrödinger-picture position-expectation
differentiability theorems (`hasDerivAt_and_bound_inner_latticePos_lowEnergyProj` in
`LatticeOneDim.lean` and `manyBody_propagation_time_lower_bound` in `ManyBodyLattice.lean`)
additionally assume a uniform upper bound on the potential (`hVb : ∀ n, V n ≤ b_V`) together
with position-domain membership of the initial low-energy state
($\mathbb{P}_\epsilon\varphi \in \mathcal{D}(x)$ and $\psi_0 \in \mathcal{D}(x_i)$,
respectively). These hypotheses ensure that the unitary evolution $e^{-\mathrm{i}Ht}$
preserves the unbounded position domain and that
$t \mapsto \langle \psi(t), x \psi(t) \rangle$ is rigorously differentiable via Ehrenfest's
theorem.

---

### Detailed Notes

### 1. Extra $f^2$ in the Even-$\alpha$ Continuum Velocity Commutator (Eq. (2.25), `main.tex:305`)

- **Source statement**: Eq. (2.25) (`main.tex:305`) displays
  `v_i = -i [x_i, H] = \alpha p^{\alpha-2} (p_i f p^2 + p^2 f^2 p_i) p^{\alpha-2}`.
- **Discrepancy and repair**: Writing $p^\alpha = p^{\alpha-2} p^2$ for even $\alpha = 2k$ ($k \ge 1$)
  and expanding $[x_i, p^\alpha f p^\alpha] = [x_i, p^\alpha] f p^\alpha + p^\alpha f [x_i, p^\alpha]$
  with $[x_i, p^\alpha] = \mathrm{i}\alpha p^{\alpha-2} p_i$ gives $p^2 f p_i$ (linear in $f$),
  matching the Cauchy–Schwarz step in Eq. (2.26) (`main.tex:309`).
- **Lean verification**: `Papers.arxiv_2310_02856.erratum_even_velocity_commutator_f_sq_counterexample`
  (`ContinuumBoundsEven.lean`) proves strict inequality at $d = 2, k = 1, f \equiv 2, V \equiv 0$,
  $i = 0$ on a Gaussian Schwartz function in both $\mathcal{S}(\mathbb{R}^2, \mathbb{C})$ and
  $L^2(\mathbb{R}^2)$; `commutator_posOp_schwartzHamEven` establishes the corrected commutator.

### 2. Sign of $\mathrm{i}[x, H]$ on the 1D Lattice (Eq. (3.11), `main.tex:428`)

- **Source statement**: Eq. (3.11) (`main.tex:428`) writes
  `\mathrm{i}[x, H] = \alpha (\nabla^\dagger)^{\alpha - 1}(\nabla^\dagger f + f\nabla)\nabla^{\alpha - 1}`.
- **Discrepancy and repair**: From $[x, \nabla] = \mathrm{i}\mathbb{I} - \nabla$
  (Eq. (3.3), `main.tex:385`) and $[x, \nabla^\dagger] = \mathrm{i}\mathbb{I} + \nabla^\dagger$,
  the commutator identity is $-\mathrm{i}[x, H] = v := \alpha (\nabla^\dagger)^{\alpha-1}(\nabla^\dagger f + f\nabla)\nabla^{\alpha-1}$,
  matching Heisenberg's equation $v = -\mathrm{i}[x, H] = \mathrm{i}[H, x]$ (Eq. (2.13)).
- **Lean verification**: `Papers.arxiv_2310_02856.erratum_lattice_commutator_sign_counterexample`
  (`LatticeOneDim.lean`) refutes $+\mathrm{i}[x, H]|0\rangle = (\nabla^\dagger + \nabla)|0\rangle$
  at $\alpha = 1, f \equiv 1, V \equiv 0$; `neg_I_smul_latticePos_latticeHamiltonian_comm` proves
  the corrected identity on `latticeCommutatorDomain V`.

### 3. Missing Factor $-\mathrm{i}$ in the Many-Body Commutator (Eq. (4.10), `main.tex:572`)

- **Source statement**: Eq. (4.10) (`main.tex:572`) writes
  `[x_i, H] = [x_i, (\nabla_i^\dagger)^\alpha F_i \nabla_i^\alpha] = \alpha (\nabla_i^\dagger)^{\alpha-1}(\nabla_i^\dagger F_i + F_i \nabla_i)\nabla_i^{\alpha-1}`.
- **Discrepancy and repair**: The right-hand side is $v_i = -\mathrm{i}[x_i, H]$, so
  $[x_i, H] = \mathrm{i} v_i$.
- **Lean verification**: `Papers.arxiv_2310_02856.erratum_manyBody_commutator_missing_I_counterexample`
  (`ManyBodyKinematics.lean`) verifies $[x_0, H]|0,0\rangle = \mathrm{i} v_0 |0,0\rangle \ne v_0 |0,0\rangle$
  for $N = 2, \alpha = 1, f \equiv 1, V \equiv 0$; `manyBodyPos_manyBodyKinetic_comm` proves
  $-\mathrm{i}[x_i, H] = v_i$.

### 4. Prefactor and Exponent Discrepancies in the Many-Body $v_{\mathrm{typ}}$ Bounds (Eqs. (4.11), (4.12), (4.14); `main.tex:579, 586, 592`)

- **Source statements**:
  1. Eq. (4.11) (`main.tex:579`): $|\frac{\mathrm{d}}{\mathrm{d}t}\langle x_i \rangle| \le 2(b^2 \langle(\nabla_i^\dagger \nabla_i)^\alpha\rangle \langle(\nabla_i^\dagger \nabla_i)^{\alpha-1}\rangle)^{1/2}$.
  2. Eq. (4.12) (`main.tex:586`): $|\frac{\mathrm{d}}{\mathrm{d}t}\langle x_i \rangle| \le 2 b a^{(1-\alpha)/(2\alpha)} (\epsilon_i/a)^{1 - 1/(2\alpha)}$.
  3. Eq. (4.14) (`main.tex:592`): $v_{\mathrm{typ}} \le b a^{1/\alpha - 3/2} (\mathcal{E}/N)^{1 - 1/(2\alpha)}$.
- **Discrepancy and repair**:
  - In Eq. (4.11) (`main.tex:579`), the factor $\alpha$ from the commutator `[x_i, H]` is omitted.
  - Applying Cauchy–Schwarz before pulling out $\sup F_i \le b$ gives the sharp bound
    $2\alpha\sqrt{b}\,a^{(1-\alpha)/(2\alpha)} (\mathcal{E}/N)^{1 - 1/(2\alpha)}$
    (`manyBody_typical_velocity_bound_sharp`); pulling out $\|F_i\| \le b$ uniformly gives the
    relaxed $b$-prefactor bound $2\alpha b a^{1/\alpha - 1} (\mathcal{E}/N)^{1 - 1/(2\alpha)}$
    (`manyBody_typical_velocity_bound_b_form`). Both Eq. (4.12) (missing $\alpha$ and mixing
    $b$ with $a^{(1-\alpha)/(2\alpha)}$) and Eq. (4.14) (missing $2\alpha$ and using exponent
    $1/\alpha - 3/2$ instead of $1/\alpha - 1$, or $(1-\alpha)/(2\alpha)$ on $a$ with $\sqrt{b}$)
    fall below the true velocity expectation for $\alpha \ge 2$ when $a, b > 1$.
- **Lean verification**: `Papers.arxiv_2310_02856.erratum_manyBody_vtyp_prefactor_counterexample`
  (`ManyBodyLattice.lean`) constructs a normalized low-energy product state $\Psi$ for $N = 2$,
  $\alpha = 2$, $f \equiv 1296$, $V \equiv 0$, $\mathcal{E} = 41472$ on which
  $|\langle v_0 \rangle| = v_{\mathrm{typ}} = 9216$ strictly exceeds all three literal right-hand
  sides (as well as $2\alpha$ times Eq. (4.14)).

### 5. Attractive Bose–Hubbard Interactions (`main.tex:615–617` and Eq. (4.14) at `main.tex:592`)

- **Source statement**: `main.tex:616` concludes that Eq. (4.14) *"applies to both
  the Bose-Hubbard and Fermi-Hubbard models, with either attractive or repulsive interactions."*
- **Discrepancy and repair**:
  - For spinless fermions, Pauli exclusion annihilates the on-site Hubbard term identically
    (`fermionic_hubbardPotential_eq_zero`), so the sharp typical velocity bound holds for **all**
    $U \in \mathbb{R}$ (`fermiHubbard_typical_velocity_bound_any_U`).
  - For bosons with attractive interaction $U < 0$, the potential violates $V \ge 0$ (`main.tex:543`)
    on doubly occupied sites, creating negative-energy mobile doublon bound states inside the
    low-energy subspace $\mathbb{P}_{\mathcal{E}}$ whose typical velocity remains $\Theta(1/|U|)$
    as $\mathcal{E} \to 0^+$. Requiring $U \ge 0$ (`boseHubbard_typical_velocity_bound`) restores the
    theorem for repulsive Bose–Hubbard systems.
- **Lean verification**: `Papers.arxiv_2310_02856.erratum_attractive_boseHubbard_counterexample`
  (`ManyBodyHubbardWitnesses.lean`) constructs an explicit finite-support two-boson doublon state
  for $N = 2, \alpha = 1, f \equiv 1, U = -100 < 0, \mathcal{E} = 1/100000 > 0$ whose nonzero
  low-energy projection $\varphi = \mathbb{P}_{\mathcal{E}}\psi \in \mathrm{bosonicSubspace}\,2$
  strictly exceeds both the literal Eq. (4.14) bound and the sharp bound at $t = 0$.

### 6–7. Failure of the $4^\alpha \sinh^{2\alpha}(\mu/2)$ Bound for $\alpha \ge 3$ (Eqs. (A5) and (A9), `main.tex:694, 713`)

- **Source statement**: Appendix A (Eq. (A5), line 694; Eq. (A9), line 713)
  claims $\frac{\mathrm{d}}{\mathrm{d}\beta}\langle \phi | \phi \rangle \le 4^\alpha \sinh^{2\alpha}(\mu/2)\langle\phi|\phi\rangle$
  for general positive integers $\alpha \ge 1$.
- **Discrepancy and repair**: Writing $L_\mu = F^{1/2} \nabla F^{-1/2}$, the twisted symbol for
  $-(L_\mu^\alpha + L_\mu^{\dagger \alpha})$ holds bounded by $4^\alpha \sinh^{2\alpha}(\mu/2)$
  when $\alpha \in \{1, 2\}$ (`thermal_matrixElement_sq_le_alpha_one`,
  `thermal_matrixElement_sq_le_alpha_two`). For $\alpha \ge 3$, cross-terms between real and imaginary
  parts of the Fourier symbol can interfere constructively in the opposite sign, making the operator
  norm of $-\mathrm{Re}(L_\mu^\alpha + L_\mu^{\dagger\alpha})$ strictly larger than
  $4^\alpha \sinh^{2\alpha}(\mu/2)$ at positive $\mu$. Nevertheless, the operator remains bounded by
  $K_\alpha \sinh^{2\alpha}(\mu/2)$ with an $\alpha$-dependent constant $K_\alpha > 0$, preserving
  the correlation-length bound $\xi = \beta^{1/(2\alpha)}$ for all $\alpha \ge 1$
  (`thermal_matrixElement_le_universal`).
- **Lean verification**:
  - `Papers.arxiv_2310_02856.erratum_thermal_sinh_bound_alpha_three_counterexample`
    (`ThermalFourier.lean`) exhibits a compactly supported wavepacket $\phi \in \ell^2(\mathbb{Z})$
    at $\alpha = 3, \mu = 2\log(5/4)$ violating the symbol/quadratic-form bound.
  - `Papers.arxiv_2310_02856.erratum_thermal_walkode_alpha_three_counterexample`
    (`ThermalDecayBounds.lean`) lifts this directly to the $\beta = 0$ derivative of
    $\langle e^{-\beta H_0}\varphi, F_R e^{-\beta H_0}\varphi\rangle$ for $H_0 = (\nabla^\dagger)^3\nabla^3$.

### 8. Missing Factor of $2$ in the $d$-Local Symmetrization Step (Eq. (A14), `main.tex:743`)

- **Source statement**: Eq. (A13) (`main.tex:736`) gives $-\frac{\mathrm{d}}{\mathrm{d}\beta}\langle\phi|\phi\rangle = 2\langle\phi|H|\phi\rangle + \sum_{n,m} 2(\cosh(\mu(n-m)/2)-1)\langle\phi|n\rangle\langle n|H|m\rangle\langle m|\phi\rangle$; line 740 prints $-2\sum_{n,m} 2(\cdots)$ and then Eq. (A14) (`main.tex:743`) omits the overall factor of $2$ when applying $2|\phi_n||\phi_m| \le |\phi_n|^2 + |\phi_m|^2$.
- **Discrepancy and repair**: Restoring the factor of $2$ from Eq. (A13) gives
  $2 \sum_n |\phi_n|^2 \sum_m |\cosh(\mu(n-m)/2) - 1| |H_{nm}|$, absorbed into the constant
  $c > 0$ in `dLocalCorrConst` (`neg_re_inner_dLocal_clamped_le`, `thermal_matrixElement_le_dLocal`).
- **Lean verification**: `Papers.arxiv_2310_02856.erratum_thermal_dLocal_factor_two_counterexample`
  (`ThermalLocality.lean`) exhibits a bounded positive $1$-local rank-one operator violating the
  literal factor-$1$ inequality at $\mu = 2$.

### 9. Second-Moment Scaling $2d$ vs. $2d^3$ for $d$-Local Hamiltonians (Eq. (A16), `main.tex:753`)

- **Source statement**: Eq. (A16) (`main.tex:753`) states
  $\sup_n \sum_m |n - m|^2 |\langle n | H | m \rangle| \le 2 d \sup_{n,m} |\langle n | H | m \rangle|$.
- **Discrepancy and repair**: Summing $|n - m|^2$ over $m \in [n - d, n + d] \cap \mathbb{Z}$ gives
  $\frac{d(d+1)(2d+1)}{3} \le 2 d^3$, which scales cubically in $d$ rather than linearly. Since $d$
  is fixed in the bound $\xi \le c \sqrt{\beta}$ (Eq. (A17)), updating the prefactor
  leaves the $\sqrt{\beta}$ correlation-length scaling intact (`sum_sq_dist_norm_matrixElement_le`,
  `thermal_matrixElement_le_dLocal`).
- **Lean verification**: `Papers.arxiv_2310_02856.erratum_thermal_dLocal_second_moment_counterexample`
  (`ThermalLocality.lean`) gives an explicit bounded positive $2$-local rank-one operator with
  $\sup_{n,m}|H_{nm}| = 1$ whose second moment at $n = 0$ is $5 > 4 = 2 \cdot 2 \cdot 1$.

## Source & Attribution

- **Title**: *Locality bounds for quantum dynamics at low energy*
- **Author(s)**: Andrew Osborne, Chao Yin, Andrew Lucas
- **Copyright**: Copyright © 2023 Andrew Osborne, Chao Yin, Andrew Lucas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.02856 (`arXiv:2310.02856v1`); DOI: https://doi.org/10.1103/PhysRevB.109.094310; Phys. Rev. B 109, 094310 March (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All definitions, intermediate lemmas, main theorems, amended bounds, non-vacuity witnesses, and
counterexamples across Sections 2–4 and Appendix A of `main.tex`
(`arXiv:2310.02856v1`) are formalized in `namespace Papers.arxiv_2310_02856` and exported via
`Papers/arxiv_2310_02856.lean` **strictly under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

Where compiled statements in `main.tex` contain algebraic, sign, prefactor, exponent, or
hypothesis discrepancies (detailed in `## Formalization Notes`), both the sharp repaired
theorems and explicit counterexample theorems to the literal printed claims are proved under
standard Lean axioms:
- In Section 4 (`main.tex` lines 615–617 and Eq. (4.14), line 592), the unqualified claim
  that the typical-velocity bound holds for attractive Bose–Hubbard models (`U < 0`) is shown not to hold as stated by
  `Papers.arxiv_2310_02856.erratum_attractive_boseHubbard_counterexample`, while the sound
  repulsive Bose–Hubbard bound (`boseHubbard_typical_velocity_bound` for `U ≥ 0`) and spinless
  Fermi–Hubbard bound (`fermiHubbard_typical_velocity_bound_any_U` for all `U : ℝ`) are proved in
  full.
- No sections are omitted, and no external axioms or conjecture hypotheses are assumed.

---

## Module Architecture

1. **`SpectralLowEnergy.lean`**: spectral PVM calculus (`lowEnergyProj`, `timeEvolution`,
   `heisenbergObs`), self-adjoint `thermalSemigroup`, strong/differentiable semigroup calculus,
   bounded-add-unbounded perturbations, and an unbounded-potential witness.
2. **`ContinuumOperators.lean`**: 1D and $d$-dimensional Schwartz momentum/position operators,
   canonical commutation relations `[x, p] = i`, Fourier-Plancherel unitary conjugation, and
   self-adjointness of `p^α` and `l2BoundedRealMul`.
3. **`ContinuumHamiltonians.lean`**: quadratic-form and Friedrichs/Kato-form constructions of
   continuum Hamiltonians `H = p^α f(x) p^α + V(x)` in 1D (`continuumHamiltonian1D`),
   even-$\alpha$ $d$D (`continuumHamiltonianEven`), and odd-$\alpha$ $d$D
   (`continuumHamiltonianOdd`, `1 ≤ α`) for arbitrary `V ≥ 0` in `L¹_loc`.
4. **`ContinuumBounds1D.lean`**: Section 2.1 1D continuum velocity bound
   (`norm_lowEnergyVelExp1D_le`), Ehrenfest identity, small-`a` divergence
   (`tendsto_continuum_velocity_prefactor_atTop_of_two_le`), propagation-time lower bound
   (`propagation_time_lower_bound_of_deriv_le`), Markov tail bound (`markov_spatial_tail_bound_1D`),
   and non-vacuity witness (`exists_continuum1D_witness`).
5. **`ContinuumBoundsEven.lean`**: Section 2.2 $d$-dimensional momentum
   interpolation and even-$\alpha$ velocity bound (`norm_lowEnergyVelExpEven_le`), `f²` commutator
   counterexample (`erratum_even_velocity_commutator_f_sq_counterexample`), and witness
   (`exists_continuumEven_witness`).
6. **`ContinuumBoundsOdd.lean`**: Section 2.2 odd-$\alpha$ velocity bound
   (`norm_lowEnergyVelExpOdd_le` for all odd $\alpha \ge 1$) and witness
   (`exists_continuumOdd_witness`).
7. **`LatticeInfrastructure.lean`**: general `ℓ²(ι)` operator toolkit (`lpKet`, `lpBoundedDiag`,
   `lpRealDiag`, `lpShiftEquiv`, `boundedAddUnbounded`).
8. **`LatticeOneDim.lean`**: Section 3 1D lattice kinematics, CCR no-go
   theorems (`not_exists_pmap_comm_lpRealDiag_eq_I`, `not_exists_clm_comm_latticePos_eq_I`),
   corrected commutator `-i[x, H] = v` (`neg_I_smul_latticePos_latticeHamiltonian_comm`), sign
   counterexample (`erratum_lattice_commutator_sign_counterexample`), main 1D lattice bound
   (`norm_inner_lowEnergyProj_heisenbergObs_latticeVelocity_le`), single-band hopping model
   (`norm_inner_singleBandHopping_lowEnergy_le`), dispersion (`latticePlaneWave_dispersion`),
   and witness (`exists_lattice_lowEnergy_witness`).
9. **`ManyBodyKinematics.lean`**: Section 4 $N$-particle configuration space `ℓ²(Fin N → ℤ)`
   kinematics, self-adjointness of `manyBodyHamiltonian` for arbitrary `V`, commutator
   `manyBodyPos_manyBodyKinetic_comm`, Ehrenfest differentiability, and missing-`i` counterexample
   (`erratum_manyBody_commutator_missing_I_counterexample`).
10. **`ManyBodyLattice.lean`**: Section 4 extensive kinetic budget, sharp and $b$-form single-particle,
    subset (`manyBody_subset_velocity_bound_sharp`), and typical velocity bounds
    (`manyBody_typical_velocity_bound_sharp`), Footnote 1 RMS comparison
    (`re_inner_sq_le_re_inner_self_sq`), propagation-time lower bound
    (`manyBody_propagation_time_lower_bound`), three-way prefactor/exponent counterexample
    (`erratum_manyBody_vtyp_prefactor_counterexample`), and witness
    (`exists_manyBody_unbounded_potential_witness`).
11. **`ManyBodyHubbard.lean`**: Section 4 pairwise/Hubbard potentials (Eq. (4.15)), symmetric
    (`bosonicSubspace`) and antisymmetric (`fermionicSubspace`) subspaces, repulsive Bose–Hubbard
    bound (`boseHubbard_typical_velocity_bound`), Pauli-exclusion spinless Fermi–Hubbard bound for
    all real `U` (`fermiHubbard_typical_velocity_bound_any_U`), and Fermi-surface low-temperature
    limit (`fermiSurface_typical_velocity_bound_limit`).
12. **`ManyBodyHubbardWitnesses.lean`**: attractive Bose–Hubbard doublon counterexample
    (`erratum_attractive_boseHubbard_counterexample`), repulsive Bose–Hubbard witness
    (`exists_boseHubbard_witness`), and attractive Fermi–Hubbard witness
    (`exists_fermiHubbard_witness`).
13. **`ThermalFourier.lean`**: Appendix A twisted lattice derivative symbols on
    `AddCircle (2 * Real.pi)` via `fourierBasis`, `α ∈ {1, 2}` sharp `4^α sinh^{2α}(μ/2)` symbol
    bounds, universal `α ≥ 1` symbol bound, and `α = 3` counterexample
    (`erratum_thermal_sinh_bound_alpha_three_counterexample`).
14. **`ThermalWeights.lean`**: Appendix A clamped exponential weights `clampedExpWeight R μ`,
    twisted Laplacians `clampedTwistedLaplacian`, and interior agreement lemmas.
15. **`ThermalMasterDecay.lean`**: Appendix A general symbol-to-off-diagonal thermal decay theorem
    (`thermal_matrixElement_sq_le_of_symbol_bound`) for arbitrary nonnegative `V : ℤ → ℝ`.
16. **`ThermalDecayBounds.lean`**: Appendix A `α = 1, 2` matrix-element bounds
    (`thermal_matrixElement_sq_le_alpha_one`, `_two`), large-`β` bounds, universal `α ≥ 1`
    correlation-length decay (`thermal_matrixElement_le_universal`, `ξ = β^{1/(2α)}`), and `α = 3`
    thermal ODE counterexample (`erratum_thermal_walkode_alpha_three_counterexample`).
17. **`ThermalLocality.lean`**: Appendix A finite-range `d`-local Hamiltonian thermal decay
    (`thermal_matrixElement_le_dLocal`, `ξ ≤ c √β`), Eq. (A14) and Eq. (A16) counterexamples
    (`erratum_thermal_dLocal_factor_two_counterexample`,
    `erratum_thermal_dLocal_second_moment_counterexample`), and unbounded/local witnesses
    (`exists_thermal_unbounded_potential_witness`, `exists_thermal_dLocal_witness`).
