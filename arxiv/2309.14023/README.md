# Formalization of *Natural orbitals and their occupation numbers for free anyons in the magnetic gauge*

Lean 4 formalization of Jerzy Cioslowski, Oliver M. Brown, and Tomasz Maciążek, *Natural orbitals and their occupation numbers for free anyons in the magnetic gauge* (`arXiv:2309.14023v1`, published in *Phys. Rev. A* **109**, 023316 (2024)).

## Source & Attribution

- **Title**: *Natural orbitals and their occupation numbers for free anyons in the magnetic gauge*
- **Author(s)**: Jerzy Cioslowski, Oliver M. Brown, Tomasz Maciazek
- **Copyright**: Copyright © 2023 Jerzy Cioslowski, Oliver M. Brown, Tomasz Maciazek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14023 (`arXiv:2309.14023v1`); DOI: https://doi.org/10.1103/PhysRevA.109.023316; Jerzy Cioslowski, Oliver M. Brown, and Tomasz Maciazek, Phys. Rev. A 109, 023316 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical theorems, lemmas, definitions, and counterexamples in `Papers/arxiv_2309_14023/` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open conjectures assumed.

- **Covered mathematical content**: Every analytical definition, equation, integral identity, asymptotic expansion, and proof across Sections 2–6 and Appendix A of `arXiv:2309.14023v1` (compiled source: `NONasymptotics.tex`), together with the Table 1 exact fermion-endpoint evaluation $\mathcal{D}(1) = 3\sqrt{3}/(4\pi\sqrt{2\pi}) \in (0.1649, 0.1650)$, the three-term asymptotic plotted in Figure 1, and the Figure 4 analytical radial node count ($n - 1$ positive nodes for $n \ge 1$). Where the preprint contains formula or caption discrepancies (documented in [Formalization Notes](#formalization-notes)), both compiling counterexamples and repaired statements are formalized.
- **Outside scope (numerical experiments)**: High-precision numerical diagonalizations ($M = 400$ in `mpmath`), optimization for $\kappa_{\mathrm{opt}} \approx 7$, and fifth-order polynomial regressions reported in Section 4 (Figures 2 and 3,  and , and the empirical "Fitted $\mathcal{D}(\alpha)$" column of Table 1) are numerical experiments rather than mathematical theorems; the analytical $\kappa$-scaled harmonic oscillator basis orthonormality, closed-form matrix elements, angular kernel continuation, and exact $\mathcal{D}(1)$ formula underlying them are formalized.

## Module Map

| Module | Paper Coverage | Main Formalized Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2309_14023` | Root umbrella | Re-exports all eight formalization submodules (`Papers/arxiv_2309_14023.lean`). |
| `Wavefunction` | Sec. 2, Sec. 6 | `anyonGaugeFactor`, `magneticHamRadialAction_groundState` ($E_0(\alpha) = 2 + \alpha$), `groundStateBosonWavefunction`, `integral_normSq_groundStateBosonWavefunction`, `oneRDM`, `isNaturalOrbital_of_fredholm` (Löwdin–Shull), `bosonGroundStateFredholm`, `antisymGroundStateFermionWavefunction`. |
| `RadialFredholm` | Sec. 3 (–) | `sectorOrbital_inner_eq_radial`, `bosonGroundStateFredholm_sectorOrbital_iff`, `cos_natCast_mul_eq_sum_chebyshevRelDistCoeff`, `integral_rpow_cos_eq_pi_mul_hypergeomAngularG`, `hypergeomAngularGTilde_asymptotic`, `hypergeomAngularG_eq_two_mul_tilde`, `hypergeomAngularG_asymptotic`, `cuspCouplingConstTrue`. |
| `OscillatoryAsymptotics` | Appendix A (, Eq. (A2)) | `kangShao_contour_integral`, `oscillatoryCuspIntegral_split`, `oscillatoryPhase_factor_eq`, `tendsto_complexOscillatoryCuspIntegral_mul_rpow`, `tendsto_phaseShiftedOscillatoryCuspIntegral_mul_rpow`, `tendsto_oscillatoryCuspIntegral_mul_rpow`. |
| `BesselOrthogonality` | Sec. 3 (Eq. (23), ) | `besselJ_hankel_approx`, `besselJ_hankel_isBigO`, `integral_mul_besselJNatZero_mul_eq`, `integral_mul_besselJNatZero_int_mul_eq`. |
| `AsymptoticConsistency` | Sec. 3 (–) | `besselAnsatz`, `inverseTransformedKernel`, `cuspCosIntegral_shifted_eq_oscillatory`, `reducedConsistencyEq`, `phaseShiftedReducedConsistencyEq_iff`, `rpow_abs_sub_comp_taylor_isBigO`, `gaussianTailIntegral_eq`, `erfPhaseFun_eq_integral`, `reducedConsistencyEq_of_erfPhase`. |
| `NaturalOrbitals` | Sec. 3 (Eqs. (30)–), Table 1, Fig. 4 | `asympNormConst`, `asympAmplitude`, `asympNaturalOrbital`, `asympRadialPart_zeroSet_ncard`, `integral_conj_asympNaturalOrbital_mul`, `asympNaturalAmplitude_solves_consistency`, `cuspPhaseCoupling_true_tail_eq_naturalAmplitudeLimitConst`, `tendsto_asympNaturalAmplitude_mul_rpow`, `tendsto_asympOccupationNumber_mul_rpow`, `naturalAmplitudeLimitConst_one`, `naturalAmplitudeLimitConst_one_bounds`, `continuousAt_naturalAmplitudeLimitConst_one`, `tendsto_naturalAmplitudeLimitConst_nhdsGT_zero`. |
| `CorrelationsAndBasis` | Sec. 4 (–), Sec. 5 (–) | `hoBasisOrbital`, `integral_conj_hoBasisOrbital_l0_mul`, `bosonMatrixElement_closed_form`, `fidelityFunctional`, `correlationCoeff_eq_com_rel`, `correlationCoeff_groundStateBosonWavefunction` ($\tau = -\alpha/(2+\alpha)$), `strictAntiOn_correlationCoeff_groundStateBosonWavefunction`, `sectorOrbital_posMatrixElement_eq_zero_of_sub_ne_one`, `correlationCoeff_no_expansion`. |
| `HarmonicBasisAngular` | Sec. 4 (Eq. (39), `K_\alpha(\xi)`) | `integral_conj_hoBasisOrbital_mul` (general $l \in \mathbb{Z}$), `hypergeomAngularG_polar_eq_angularKernel`, `angularKernel_eq_ordinaryHypergeometric`, `angularKernel_eq_cutHypergeom_im`. |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module` on `Papers.arxiv_2309_14023`.

## Formalization Notes

All entries below refer to compiled text in `NONasymptotics.tex` (`arXiv:2309.14023v1`) and are paired with compiling Lean counterexamples and repaired formulations proved under standard Lean axioms.

1. **Section 2, Eq. `\eqref{eq:hamB}` vector potential (`NONasymptotics.tex`, lines 145–148)**:
   - *Printed statement*: Writes $\mathbf{A}(z) = \Phi (-\mathrm{Im}\, z, \mathrm{Re}\, z) = \Phi |z_1 - z_2|\hat{\mathbf{e}}_\theta$, which grows linearly with $|z|$ so $|\mathbf{A}(z)|^2 = \Phi^2 \rho^2$.
   - *Formalization note*: An Aharonov–Bohm point flux producing the centrifugal term $\alpha^2/\rho^2$ in the relative radial equation is $\mathbf{A}_{\mathrm{AB}}(z) = \frac{\Phi}{|z|^2}(-\mathrm{Im}\, z, \mathrm{Re}\, z)$ (`aharonovBohmVectorPotential`, `normSq_aharonovBohmVectorPotential`), whereas using `magneticVectorPotential` ($\|\mathbf{A}\|^2 = \alpha^2 \rho^2$) violates the ground-state radial eigenvalue equation at $\rho = 2$ for every $\alpha \neq 0$ (`Wavefunction.lean`: `erratum_magneticVectorPotential_eigenEq`).

2. **Section 2 prose external harmonic potential (`NONasymptotics.tex`, line 153)**:
   - *Printed statement*: Writes $V_{\mathrm{external}} = (z_1^2 + z_2^2)/2$ for complex coordinates $z_1, z_2 \in \mathbb{C}$.
   - *Formalization note*: The harmonic confinement producing the Gaussian factor $e^{-(|z_1|^2 + |z_2|^2)/2}$ in `\eqref{psiB}` and the isotropic oscillator potential in `magneticHamRadialAction` is $(|z_1|^2 + |z_2|^2)/2$. At $z_1 = z_2 = 1 + i$, $(z_1^2 + z_2^2)/2 = 2i \neq 2 = (|z_1|^2 + |z_2|^2)/2$ (`Wavefunction.lean`: `erratum_harmonicPotential_complex_vs_modulus`).

3. **Section 3,  &  cusp coupling constant (`NONasymptotics.tex`, lines 231–256)**:
   - *Printed statement*: States that only the first hypergeometric summand $\tilde G_\beta(r_1, r_2)$ of $G_\beta(r_1, r_2)$ in `\eqref{eq:I_beta}` contributes to the $r_1 = r_2$ cusp, giving cusp equation `\eqref{eq:I_asymp_cusp}` with constant $\mathcal{B}(\alpha)$.
   - *Formalization note*: By Pfaff's transformation, the two summands in $G_\beta(r_1, r_2)$ are identically equal for $r_1, r_2 > 0$, $r_1 \neq r_2$ (`RadialFredholm.lean`: `hypergeomAngularG_eq_two_mul_tilde`), so both terms contribute the same nonzero $|r_1 - r_2|^{\beta + 1}$ cusp (`erratum_secondTerm_cusp_nonzero`). The true cusp coupling constant is therefore $2\mathcal{B}(\alpha)$ (`cuspCouplingConstTrue`, `cuspFredholmEquationTrue`). Downstream, solving Eq. (34) with the printed $\mathcal{B}(\alpha)$ produces limit $\mathcal{D}(\alpha)/2$ rather than Eq. `\eqref{eq:NA_asymptotics}`'s $\mathcal{D}(\alpha)$, whereas $2\mathcal{B}(\alpha)$ recovers $\mathcal{D}(\alpha)$ identically (`NaturalOrbitals.lean`: `cuspPhaseCoupling_true_tail_eq_naturalAmplitudeLimitConst`, `erratum_cusp_factor_half_NA`).

4. **Section 3,  spurious factor $q(u_1)$ (`NONasymptotics.tex`, lines 297–302)**:
   - *Printed statement*: Prints $\sigma_{nl}\, q(u_1) \frac{q(u_1) f_{nl}(q(u_1))}{\mathcal{B}(\alpha)\sqrt{u_1}(q'(u_1))^{\alpha+1}} \cos(\kappa_{nl} u_1)$ on the right-hand side, carrying two factors of $q(u_1)$ instead of one.
   - *Formalization note*: Dividing Eq. `\eqref{eq:integral_real_F}` by $\mathcal{B}(\alpha)$ leaves only one factor $q(u_1)$ (`reducedConsistencyEq`). Evaluating at $u_1 = \mathrm{erf}(1/(2\sqrt{\alpha+2}))$ (where $q(u_1) = 1/2 \neq 1$) satisfies `reducedConsistencyEq` and falsifies `printedSpuriousReducedConsistencyEq` (`AsymptoticConsistency.lean`: `erratum_reducedConsistency_spurious_q`).

5. **Section 3,  missing tail factor (`NONasymptotics.tex`, lines 330–348)**:
   - *Printed statement*: Requires $\sqrt{\frac{r e^{-r^2}}{g_{nl}(r) g_{nl}'(r)}} f_{nl}(r) \equiv \mathcal{C}_{nl}$ while defining $f_{nl}$ and $\mathcal{C}_{nl}$ as in Eqs. (35)–(36).
   - *Formalization note*: With $g(r) = \mathrm{erf}(r/\sqrt{\alpha+2})$ and the formulas for $f_{nl}$ and $\mathcal{C}_{nl}$ in Eqs. (35)–(36), $\sqrt{\frac{r e^{-r^2}}{g(r) g'(r)}} f_{nl}(r) = \mathcal{C}_{nl}\sqrt{\mathcal{I}_\infty(\alpha)}$ where $\mathcal{I}_\infty(\alpha) = \sqrt{\pi(\alpha+2)}/2 > 1$ for $\alpha \ge 0$ (`NaturalOrbitals.lean`: `erratum_eq32_missing_tail_factor`). The formulas in Eqs. (35)–(36) correctly enforce `L²(ℂ)` unit normalization (`integral_conj_asympNaturalOrbital_mul`).

6. **Section 4, Figure 4 caption  radial node count (`NONasymptotics.tex`, lines 447–459; `NaturalOrbitalsPanel.pdf`)**:
   - *Printed statement*: The Figure 4 caption states that the $l = 0$ natural orbitals cross the axis $n$ times, whereas the main text (lines 180, 333) states $n - 1$ nodes and Figure 4 panels (a) and (b) for $n = 1, 6$ show $0$ and $5$ crossings.
   - *Formalization note*: For every $n \ge 1$ and $\alpha > -2$, the asymptotic radial orbital has $n - 1$ positive nodes (`asympRadialPart_zeroSet_ncard`), giving $0 \neq 1$ nodes at $n = 1$ and $5 \neq 6$ nodes at $n = 6$ with strictly positive limit at $r \to 0^+$ (`NaturalOrbitals.lean`: `erratum_fig4_caption_node_count`).

7. **Section 4,  missing $\kappa^{a+b}$ factor (`NONasymptotics.tex`, lines 391–396)**:
   - *Printed statement*: Expands $[A^{(\alpha)}(\kappa)]_{m_1, m_2}$ without the factor $\kappa^{a+b}$ from $L_{m_1}^{(0)}(\kappa^2 r_1^2) L_{m_2}^{(0)}(\kappa^2 r_2^2)$ after rescaling $r = \tilde r \sqrt{2/(\kappa^2+1)}$.
   - *Formalization note*: Restoring $\kappa^{a+b}$ inside the $(a, b)$ sum (`bosonMatrixElement_closed_form`) matches the integral `\eqref{eq:A_entries}` identically. At $\alpha = 0, \kappa = 2, m_1 = 1, m_2 = 0$, the true matrix element is $-48/125$ whereas the expression without $\kappa^{a+b}$ evaluates to $16/125$ (`CorrelationsAndBasis.lean`: `erratum_matrixElement_missing_kappa`).

8. **Section 5,  denominator (`NONasymptotics.tex`, lines 494–496)**:
   - *Printed statement*: Prints the denominator $\sum_{n,l} (c_{n,l})^2 \langle \phi_{n,l} | z | \phi_{n,l} \rangle$.
   - *Formalization note*: By the angular momentum selection rule proved in the next sentence ($\langle \phi_{n_1, l_1} | z | \phi_{n_2, l_2} \rangle = 0$ whenever $|l_1 - l_2| \neq 1$), every diagonal term $\langle \phi_{n, l} | z | \phi_{n, l} \rangle$ vanishes (`CorrelationsAndBasis.lean`: `erratum_correlationCoeff_no_denominator_vanishes`). Replacing $\langle \phi_{n,l} | z | \phi_{n,l} \rangle$ by $\langle \phi_{n,l} | |z|^2 | \phi_{n,l} \rangle$ gives the exact natural-orbital expansion (`correlationCoeff_no_expansion`).

9. **Section 6 fermion magnetic-gauge wavefunction (`NONasymptotics.tex`, lines 506–507)**:
   - *Printed statement*: Writes $\Psi_F^{(\alpha)}(z_1, z_2) = \mathcal{N}_\alpha e^{i\theta_{12}} |z_1 - z_2|^\alpha e^{-(|z_1|^2+|z_2|^2)/2}$ using $\theta_{12} = \theta_1 - \theta_2 = \arg z_1 - \arg z_2$ (as defined in Section 3, line 192 and Section 5, line 469).
   - *Formalization note*: Because $\theta_1 - \theta_2$ vanishes on positive real arguments, $e^{i(\arg z_1 - \arg z_2)}$ is symmetric at $(z_1, z_2) = (2, 1)$ and fails fermionic particle-exchange antisymmetry (`Wavefunction.lean`: `erratum_fermionGauge_not_antisymmetric`). Replacing $e^{i\theta_{12}}$ by the relative-coordinate phase $(z_1 - z_2)/|z_1 - z_2|$ yields the exchange-antisymmetric wavefunction `antisymGroundStateFermionWavefunction` with identical pointwise modulus and $L^2(\mathbb{C}^2)$ norm.

*(Note: Appendix A, , line 533 explicitly remarks that the formula cited from Kang and Shao (2014) contained a typographical discrepancy in the original paper and prints its corrected identity, which is formalized unconditionally in `OscillatoryAsymptotics.lean`: `kangShao_contour_integral`.)*
