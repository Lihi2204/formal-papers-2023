# Spectral Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model (`arXiv:2305.06612v1`)

This package is a complete Lean 4 formalization of Florian Kogelbauer and Ilya Karlin,
*Spectral Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model*
(`arXiv:2305.06612v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorem axioms.

## Formalization Notes

This document records compiled mathematical discrepancies identified during the Lean 4 formalization
of Florian Kogelbauer and Ilya Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the
Linearized Shakhov Model* (`arXiv:2305.06612v1`, `main.tex`).
Every discrepancy listed below is locally repairable: each entry is accompanied by a formally
verified counterexample theorem and an exact amended theorem under standard Lean axioms inside
`namespace Papers.arxiv_2305_06612`.

### Section 2: Notation and Basic Definitions

1. **Three-dimensional Hermite orthogonality constant** (`main.tex:200`, `arXiv:2305.06612v1`):
   For the probabilists' Hermite polynomials defined by the generating function
   $e^{\mathbf{a}\cdot\mathbf{v} - |\mathbf{a}|^2/2} = \sum_{\mathbf{n}} \frac{\mathbf{a}^{\mathbf{n}}}{\mathbf{n}!} H_{\mathbf{n}}(\mathbf{v})$
   (3D Hermite generating function, `main.tex:187`), the orthogonality integral is printed as
   $\frac{1}{\mathbf{m}!}\delta_{\mathbf{m},\mathbf{n}}$ instead of
   $\mathbf{m}!\,\delta_{\mathbf{m},\mathbf{n}}$.
   - Counterexample: `Papers.arxiv_2305_06612.hermite3D_orthogonality_paper_typo_counterexample`
     (evaluated at $\mathbf{m} = (2, 0, 0)$, where the integral is $2 \neq 1/2$).
   - Exact formula: `Papers.arxiv_2305_06612.integral_hermite3DFun_mul_velMeasure`.

2. **Sign in the one-dimensional Hermite differential recurrence** (`main.tex:208`,
   1D Hermite differential recurrence, `arXiv:2305.06612v1`):
   Printed as $H_{n+1}(v) = H_n'(v) - v H_n(v)$ with reversed sign; the exact identity is
   $H_{n+1}(v) = v H_n(v) - H_n'(v)$.
   - Counterexample: `Papers.arxiv_2305_06612.hermite1D_diff_recurrence_paper_typo_counterexample`
     (at $n = 0, v = 1$).
   - Exact formula: `Papers.arxiv_2305_06612.eval_hermiteℝ_succ_eq_sub_derivative`.

### Section 3 and Appendix I: Linearization and Non-Dimensionalization

3. **Heat-flux moment coefficient and missing density factor** (`main.tex:286, 295`,
   `arXiv:2305.06612v1`):
   At `main.tex:286`, the cubic velocity moment identity prints
   $|\mathbf{u}|^2\mathbf{u} - 2\mathbf{M}_2\mathbf{u} + \tilde{\mathbf{M}}_3 = \frac{2}{m}\mathbf{q} + \frac{3p}{2}\mathbf{u}$,
   omitting the number density factor $n$ on $|\mathbf{u}|^2\mathbf{u}$ and printing $\frac{3p}{2}\mathbf{u}$
   instead of $\frac{3p}{m}\mathbf{u}$; correspondingly, at `main.tex:295`, the inverted formula
   for $\mathbf{q}$ omits $n$ on $\frac{m}{2}|\mathbf{u}|^2\mathbf{u}$ while carrying the exact
   coefficient $-\frac{3}{2}p\frac{\mathbf{M}_1}{\mathbf{M}_0}$.
   - Counterexample: `Papers.arxiv_2305_06612.heatFlux_moment_paper_typo_counterexample`.
   - Exact formulas: `Papers.arxiv_2305_06612.rawContractedMoment3_identity` and
     `Papers.arxiv_2305_06612.heatFlux_eq_of_moments`.

4. **Linearized collision coefficients in the non-dimensionalized Shakhov equations**
   (`main.tex:310–311, 1213–1214`, `arXiv:2305.06612v1`):
   The non-dimensionalized linearized Shakhov operator prints the $\mathbf{v}\cdot\mathbf{m}_1$
   coefficient as $1 + \frac{r}{2}\frac{|\mathbf{v}|^2 - 5}{5}$ and the $\mathrm{trace}\,\mathbf{m}_2$
   coefficient as $\frac{|\mathbf{v}|^2 - 3}{2}$, instead of the exact coefficients
   $1 - \frac{r}{2}(|\mathbf{v}|^2 - 5)$ and $\frac{|\mathbf{v}|^2 - 3}{6}$ derived in the
   preceding line (`main.tex:1194`) and used in Subsection 4.1 (`main.tex:346–347`) to obtain
   $\mathbb{B}_{8,r} = \mathbb{P}_5 + r\mathbb{P}_8$.
   - Counterexample: `Papers.arxiv_2305_06612.linearizedShakhov_sec3_typo_counterexample`.
   - Exact identities: `Papers.arxiv_2305_06612.linearizedShakhovCollisionNonDim_gauss_mul_of_memLp` and
     `Papers.arxiv_2305_06612.relaxation_bridge_velHilbert`.

### Subsections 4.1 and 4.2: Basis and Spectral Function Derivation

5. **Third basis vector $e_2(\mathbf{v})$** (`main.tex:331`, orthonormal basis definition, `arXiv:2305.06612v1`):
   Printed as $e_2(\mathbf{v}) = v_1$ (duplicating $e_1(\mathbf{v}) = v_1$) instead of
   $e_2(\mathbf{v}) = v_2$.
   - Counterexample: `Papers.arxiv_2305_06612.shakhovBasis_e2_paper_typo_counterexample`.
   - Exact definition & orthonormality: `Papers.arxiv_2305_06612.shakhovBasisFun`,
     `Papers.arxiv_2305_06612.orthonormal_shakhovBasis`.

6. **Third derivative of the plasma dispersion function** (`main.tex:644`, plasma dispersion derivative table,
   `arXiv:2305.06612v1`):
   Printed as $\frac{d^3 Z}{d\zeta^3} = 2 - \zeta^2 + (3\zeta - \zeta^2) Z$ instead of
   $2 - \zeta^2 + (3\zeta - \zeta^3) Z$.
   - Counterexample: `Papers.arxiv_2305_06612.thirdDeriv_plasmaDispersion_paper_typo_counterexample`
     (evaluated at $\zeta = 2$).
   - Exact formula: `Complex.iteratedDeriv_three_plasmaDispersionPos`.

### Subsections 4.3 and 4.4: Hydrodynamic Modes and Critical Wave Number

7. **Incompatible sign conditions in the $\kappa \to 0$ limit** (`main.tex:778, 781`,
   `arXiv:2305.06612v1`):
   The text asserts that $\kappa \to 0$ with $\mathrm{Re}\,\lambda < 0$ satisfies $\mathrm{Im}\,\zeta > 0$
   and states the limit for $\mathrm{Re}\,\lambda > 0$. Since
   $\mathrm{Im}\,\zeta = (\tau\,\mathrm{Re}\,\lambda + 1)/\kappa$, $\mathrm{Re}\,\lambda < 0$ does
   not imply $\mathrm{Im}\,\zeta > 0$ (it fails whenever $\mathrm{Re}\,\lambda \le -1/\tau$). In
   fact, the $\kappa \to 0$ limit holds for all $\mathrm{Re}\,\lambda \neq -1/\tau$ using the
   two-sided asymptotic expansion of $Z$.
   - Counterexample: `Papers.arxiv_2305_06612.kappa_limit_assumption_counterexample`.
   - Exact limits: `Papers.arxiv_2305_06612.tendsto_spectralFunction_kappa_zero`,
     `Papers.arxiv_2305_06612.tendsto_spectralFunctionPos_kappa_zero`,
     `Papers.arxiv_2305_06612.tendsto_spectralFunctionNeg_kappa_zero`.

8. **Truncated asymptotic expressions for $\Sigma_{\mathrm{shear}}$ and $\Sigma_{\mathrm{diff,ac}}$**
   (`main.tex:839–841`, `main.tex:849–857`, `arXiv:2305.06612v1`):
   Both displays substitute $-\zeta^{-1} - \zeta^{-3}$ into the $Z^2$ term without squaring
   $Z(\zeta)$ and drop $\mathcal{O}(\zeta^{-5})$ terms that still contribute at order
   $\zeta^0$–$\zeta^{-1}$ after multiplying by degree-4/degree-6 polynomials $\Sigma_1, \Sigma_4$.
   Consequently, the printed rational expressions disagree with the actual substituted polynomials
   and even give an incorrect leading constant (for the $\Sigma_{\mathrm{shear}}$ display, the
   printed expression has leading term $1 - \frac{\mathrm{i}(10 + 7r)}{10\kappa\zeta}$ and in the
   middle line the $r$-term fails to cancel at order $\zeta^6/\zeta^6$ when $\Sigma_1$ is truncated
   too early).
   - Counterexamples: `Papers.arxiv_2305_06612.asy1_paper_rhs_counterexample`,
     `Papers.arxiv_2305_06612.asy1_paper_leading_coeff_counterexample`,
     `Papers.arxiv_2305_06612.asy2_paper_rhs_counterexample`.
   - Exact large-$|\zeta|$ bounds: `Papers.arxiv_2305_06612.exists_bound_sigmaShearPos_sub_one_of_norm_ge_one`,
     `Papers.arxiv_2305_06612.exists_bound_sigmaDiffAcPos_sub_one_of_norm_ge_one`,
     `Papers.arxiv_2305_06612.norm_spectralFunctionPos_sub_one_lt`.

9. **Angular sector condition for the strip $-\frac{1}{\tau} \le \mathrm{Re}\,\lambda \le 0$**
   (`main.tex:845, 861–862`, `arXiv:2305.06612v1`):
   Under $\zeta = \mathrm{i}(\tau\lambda + 1)/\kappa$, the strip $-\frac{1}{\tau} \le
   \mathrm{Re}\,\lambda \le 0$ maps to $0 \le \mathrm{Im}\,\zeta \le \frac{1}{\kappa}$, which
   includes points on the negative real axis ($\arg\zeta = \pi$) and arbitrarily close to the
   real axis, so it does not lie in any cone $|\arg\zeta| \le \frac{\pi}{2} - \delta$. The
   uniform asymptotic expansion of $Z_+(\zeta)$ in fact holds on the entire closed upper
   half-plane $\mathrm{Im}\,\zeta \ge 0$ (`Complex.exists_bound_plasmaDispersionPos_asymp`).
   - Counterexample: `Papers.arxiv_2305_06612.strip_arg_cone_counterexample`.
   - Exact proof on $\mathrm{Im}\,\zeta \ge 0$: `Papers.arxiv_2305_06612.norm_spectralFunctionPos_sub_one_lt`
     and `Papers.arxiv_2305_06612.finsum_analyticOrderNatAt_spectralFunctionPos_rectangle_eq_zero`.

10. **Coordinates of the Rouché rectangle $\mathbf{R}_a$** (`main.tex:866`, `arXiv:2305.06612v1`):
    The rectangle vertices $\{-a, a, a + \mathrm{i}\frac{1}{\tau|\mathbf{k}|}, -a + \mathrm{i}\frac{1}{\tau|\mathbf{k}|}\}$
    are written in the $\zeta$-plane rather than the $\lambda$-plane (where the strip is
    $\{-\frac{1}{\tau} \le \mathrm{Re}\,\lambda \le 0\}$).
    - Counterexample: `Papers.arxiv_2305_06612.rect_Ra_paper_typo_counterexample`.
    - Exact Rouché theorem in the $\lambda$-plane:
      `Papers.arxiv_2305_06612.finsum_analyticOrderNatAt_spectralFunctionPos_rectangle_eq_zero`.

### Subsection 4.5: Global Bifurcation and Small-$k$ Expansions

11. **Non-analyticity of eigenvalue branches at $k = 0$** (`main.tex:887–890`,
    small-$k$ branch expansion, `arXiv:2305.06612v1`):
    The paper asserts that each eigenvalue branch is analytic in $k$ at $k = 0$, admitting a
    convergent power series $\lambda(k, r) = \sum_{n=0}^\infty \lambda_n(r) k^n$. In fact,
    because the plasma dispersion function $Z_+(\zeta)$ has an essential Stokes discontinuity
    $\propto e^{-\zeta^2/2} \sim e^{-1/(2\tau^2 k^2)}$ across the real axis as $k \to 0$, every
    branch is $C^\infty$ at $k = 0$ (admitting an asymptotic Taylor series to all orders) but is
    **not** real-analytic at $k = 0$.
    - Counterexamples: `Papers.arxiv_2305_06612.not_analyticAt_zero_primaryShearBranch`,
      `Papers.arxiv_2305_06612.not_analyticAt_zero_primaryShearW`.
    - Exact $C^\infty$ regularity and Taylor expansions:
      `Papers.arxiv_2305_06612.contDiffAt_primaryShearW_zero`,
      `Papers.arxiv_2305_06612.contDiffAt_secondaryShearW_zero`,
      `Papers.arxiv_2305_06612.contDiffAt_primaryDiffMu_zero`,
      `Papers.arxiv_2305_06612.contDiffAt_primaryAcousticMu_zero`,
      `Papers.arxiv_2305_06612.contDiffAt_secondaryDiffW_zero`,
      `Papers.arxiv_2305_06612.tendsto_secondaryDiffLam_sub_div_sq`.

12. **Factor root multiplicities at $k = 0$ for $r < 1$** (`main.tex:887`, `arXiv:2305.06612v1`):
    The paper states that both $\tilde{\Sigma}_1$ and $\tilde{\Sigma}_2$ have a four-fold
    degeneracy at $k = 0$ for $r < 1$. In fact, the $\kappa \to 0$ limit of $\Sigma_{\mathrm{shear}}$
    is $\frac{\lambda\tau(\lambda\tau + 1 - r)}{(\lambda\tau + 1)^2}$ (two simple roots $0$ and
    $(r - 1)/\tau$, so $\Sigma_{\mathrm{shear}}^2$ has two double roots), while the limit of
    $\Sigma_{\mathrm{diff,ac}}$ is $\frac{(\lambda\tau)^3(\lambda\tau + 1 - r)}{(\lambda\tau + 1)^4}$
    (a triple root at $0$ and a simple root at $(r - 1)/\tau$).
    - Counterexample & exact factor multiplicities:
      `Papers.arxiv_2305_06612.k_zero_factor_multiplicities_erratum`.

### Section 5 (and Subsection 4.3): Shear Multiplicity and Linear Hydrodynamic Manifolds

13. **Geometric multiplicity of shear eigenvalues (no Jordan block)** (`main.tex:785, 1028`,
    `arXiv:2305.06612v1`):
    Subsection 4.3 and Section 5 state that each shear eigenvalue has algebraic multiplicity two
    and geometric multiplicity one (forming a Jordan block). In fact, the two transverse directions
    orthogonal to $\mathbf{k}$ yield two identical decoupled $2 \times 2$ blocks in
    $\mathbf{D}_r G_S - \mathrm{Id}$, so every shear eigenvalue for $\mathbf{k} \neq 0$ has
    geometric multiplicity **at least two** (and **exactly two** whenever $\Sigma_{\mathrm{diff,ac}} \neq 0$).
    - Exact theorems: `Papers.arxiv_2305_06612.two_le_finrank_shakhovEigenspace_of_sigmaShear_eq_zero`,
      `Papers.arxiv_2305_06612.finrank_shakhovEigenspace_eq_two_of_sigmaShear_eq_zero`,
      `Papers.arxiv_2305_06612.exists_twoDim_shearSubmanifold`.

14. **Eigenfunction coefficient vector vs. moment vector** (`main.tex:1034–1042`,
    eigenfunction and moment-vector equations, `arXiv:2305.06612v1`):
    The eigenfunction and moment-vector equations (`main.tex:1034–1042`) write the eigenfunction
    using the moment vector
    $\boldsymbol{\alpha}_n = \langle \hat{f}^{\mathrm{eig}}_n, \mathbf{e} \rangle_{\mathbf{v}}$
    directly in the numerator while requiring $\boldsymbol{\alpha}_n \in \ker(\mathbf{D}_r G_S - \mathrm{Id})$.
    In fact, the eigenfunction numerator carries $\boldsymbol{\gamma}_n = \mathbf{D}_r \boldsymbol{\alpha}_n$
    (where $\boldsymbol{\gamma}_n \in \ker(\mathbf{D}_r G_S - \mathrm{Id})$ and
    $\boldsymbol{\alpha}_n \in \ker(G_S \mathbf{D}_r - \mathrm{Id})$), which differ when $r \neq 1$.
    - Counterexample: `Papers.arxiv_2305_06612.eigfun_alpha_vs_Dr_alpha_counterexample`.
    - Exact eigenspace characterization: `Papers.arxiv_2305_06612.shakhovModeOp_shakhovEigenfun_iff`,
      `Papers.arxiv_2305_06612.shakhovEigenspaceEquiv`.

15. **Rectangular $8 \times 6$ moment matrix $\mathbf{A}$** (`main.tex:1059–1071`, closed linear hydrodynamic system,
    `arXiv:2305.06612v1`):
    Omitting the second transverse shear eigenvector for each of the two shear eigenvalues yields
    a $6$-column ($8 \times 6$) matrix $\mathbf{A}$, which cannot admit a right inverse
    $\mathbf{A}^{-1}$ over $\mathbb{C}^8$. Including both transverse shear eigenvectors yields a
    square $8 \times 8$ moment matrix $\mathbf{A}$, for which $\hat{\mathbf{h}}_t =
    \mathbf{A} \Lambda \mathbf{A}^{-1} \hat{\mathbf{h}}$ holds whenever $\det \mathbf{A} \neq 0$.
    - Counterexample: `Papers.arxiv_2305_06612.hydro_matrix_A_non_square_erratum`.
    - Exact closed hydrodynamic evolution: `Papers.arxiv_2305_06612.hasDerivAt_hydroMoments_closed`,
      `Papers.arxiv_2305_06612.hydroMoments_hydroState_eq_closed`,
      `Papers.arxiv_2305_06612.hasDerivAt_hydroMoments_zero`.

16. **Gaussian weight exponent in $G_S(z)$ and the velocity inner product** (`main.tex:180, 1046`,
    `arXiv:2305.06612v1`):
    The velocity inner product definition (`main.tex:180`) and the Green's matrix definition
    (`main.tex:1046`) print $e^{-|\mathbf{v}|/2}$ (and `main.tex:1046` omits
    the factor $(2\pi)^{-3/2}$) instead of the normalized Maxwellian
    $(2\pi)^{-3/2} e^{-|\mathbf{v}|^2/2}$.
    - Counterexample: `Papers.arxiv_2305_06612.greenS_gaussian_exponent_typo_counterexample`.
    - Exact definitions: `Papers.arxiv_2305_06612.gaussDensity3D`,
      `Papers.arxiv_2305_06612.greenS_eq_greenIntegralMatrix`.

### Appendix II: Properties of the Plasma Dispersion Function $Z$

17. **Sign of $\mathrm{Im}\,Z_+(x)$ on the real axis** (`main.tex:1330`, real and imaginary parts of $Z_+$ on $\mathbb{R}$,
    `arXiv:2305.06612v1`):
    Printed as $\mathrm{Im}\,Z_+(x) = -\sqrt{\frac{\pi}{2}} e^{-x^2/2}$; the exact identity is
    $\mathrm{Im}\,Z_+(x) = +\sqrt{\frac{\pi}{2}} e^{-x^2/2}$ (consistent with
    $Z_+(0) = +\mathrm{i}\sqrt{\frac{\pi}{2}}$ in Appendix II).
    - Counterexample: `Papers.arxiv_2305_06612.im_plasmaDispersionPos_ofReal_sign_typo_counterexample`.
    - Exact formula: `Complex.im_plasmaDispersionPos_ofReal`.

18. **Denominator exponent in the $\mathrm{erfi}$ asymptotic series** (`main.tex:1379`,
    `arXiv:2305.06612v1`):
    The final display prints $(2\zeta)^n$ instead of $(2\zeta^2)^n$ (the preceding real-line
    display at `main.tex:1359` has the correct $(2x^2)^k$).
    - Counterexample: `Papers.arxiv_2305_06612.erfi_asymp_denom_typo_counterexample`.
    - Exact formula: `Papers.arxiv_2305_06612.erfi_asymptotic_expansion`
      (`Complex.isLittleO_erfi_sector_asymp`).

19. **Stokes-sector width for the $\mathrm{erfi}(\zeta)$ and $Z_+(\zeta)$ asymptotic expansions**
    (`main.tex:1336, 1382–1390`, asymptotic expansions of $\mathrm{erfi}$ and $Z_+$, `arXiv:2305.06612v1`):
    Because Watson's lemma is applied with argument $\zeta^2$ (not $\zeta$), the sectorial
    expansion of $\mathrm{erfi}(\zeta)$ holds for $|\arg\zeta| \le \frac{\pi}{4} - \delta$ rather
    than $|\arg\zeta| \le \frac{\pi}{2} - \delta$ (failing along $\zeta(t) = t(1 + 2\mathrm{i})$),
    and the polynomial asymptotic expansion of $Z_+(\zeta)$ holds uniformly on the closed upper
    half-plane $\mathrm{Im}\,\zeta \ge 0$ (failing super-exponentially along the lower-half-plane
    Stokes ray $\zeta(R) = R(1 - 2\mathrm{i})$, where $|\arg\zeta| < \frac{\pi}{2}$ yet
    $|e^{-\zeta^2/2}| = e^{\frac{3}{2} R^2} \to +\infty$).
    - Counterexamples: `Papers.arxiv_2305_06612.erfi_stokes_sector_counterexample`
      (`Complex.not_isLittleO_erfi_ray_one_add_two_I`),
      `Papers.arxiv_2305_06612.plasmaDispersionPos_stokes_sector_counterexample`
      (`Complex.tendsto_norm_plasmaDispersionPos_stokes_ray`).
    - Exact expansions: `Papers.arxiv_2305_06612.erfi_asymptotic_expansion`
      (`Complex.isLittleO_erfi_sector_asymp`),
      `Papers.arxiv_2305_06612.plasmaDispersionPos_asymptotic_expansion`
      (`Complex.exists_bound_plasmaDispersionPos_asymp`).

## Source & Attribution

- **Title**: *Spectral Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model*
- **Author(s)**: Florian Kogelbauer, Ilya Karlin
- **Copyright**: Copyright © 2023 Florian Kogelbauer, Ilya Karlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.06612 (`arXiv:2305.06612v1`); arXiv math-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

Every compiled definition, linearization derivation, spectral reduction, factorization, critical
wave number proof, finiteness result, low-wavenumber branch expansion, ghost-mode and second-sound
bifurcation analysis, linear hydrodynamic manifold construction, and Appendix II plasma dispersion
/ Generalized Watson's Lemma result in `main.tex` (`arXiv:2305.06612v1`)
is formalized with zero `sorry`s. Nineteen locally repairable discrepancies in the source preprint
(including the $C^\infty$ non-analyticity of eigenvalue branches at $k = 0$, the geometric
multiplicity $\ge 2$ of shear modes, the $8 \times 6$ vs. $8 \times 8$ moment matrix $\mathbf{A}$,
the $\kappa \to 0$ and Rouché strip/sector domains, and several typographical sign/coefficient
errors) are formally witnessed by counterexample theorems and paired with exact amended theorems
in [Formalization Notes](#formalization-notes). Illustrative argument plots in the preprint (`specplot22`,
`l2fastplot`, `specplot33`, `rneg`, `pI0`) are visual illustrations of the formalized formulas.

## Key Formalized Results

| Paper Location (`main.tex`) | Formalized Declaration(s) |
|---|---|
| Introduction, Theorem 1 (`main.tex:132–148`, $\mathrm{Modes}_1$ and $\mathrm{Modes}_2$ regimes) | `Papers.arxiv_2305_06612.shakhov_main_spectral_theorem`, `Papers.arxiv_2305_06612.shakhovOp_modes1_regime`, `Papers.arxiv_2305_06612.shakhovOp_modes1_to_modes2_regime` |
| Section 2 (Hilbert spaces, 3D Hermite generating function & recurrences) | `Papers.arxiv_2305_06612.VelHilbert`, `Papers.arxiv_2305_06612.PhaseHilbert`, `Papers.arxiv_2305_06612.hermite3DFun_generating_function`, `Papers.arxiv_2305_06612.integral_hermite3DFun_mul_velMeasure` |
| Section 3 & Appendix I (Collision operator, moments & non-dimensional linearization) | `Papers.arxiv_2305_06612.shakhovCollision`, `Papers.arxiv_2305_06612.rawContractedMoment3_identity`, `Papers.arxiv_2305_06612.linearizedShakhovCollisionNonDim_gauss_mul_of_memLp`, `Papers.arxiv_2305_06612.relaxation_bridge_velHilbert` |
| Subsection 4.1 (Operator $\mathcal{L}$, dissipativity, $\mathbf{k}=0$ spectrum & $\Sigma_{\mathbf{k},\tau}$) | `Papers.arxiv_2305_06612.shakhovOp`, `Papers.arxiv_2305_06612.re_inner_shakhovOp_nonpos`, `Papers.arxiv_2305_06612.shakhovModeOp_zero_spectrum`, `Papers.arxiv_2305_06612.shakhovModeOp_essentialSpectrum`, `Papers.arxiv_2305_06612.mem_spectrum_shakhovModeOp_iff_spectralFunction`, `Papers.arxiv_2305_06612.shakhovOp_spectrum`, `Papers.arxiv_2305_06612.shakhovOp_essentialSpectrum` |
| Subsection 4.2 (Matrix $\mathbf{N}(\zeta)$, spectral factorization $\Sigma_{\mathrm{shear}}^2 \Sigma_{\mathrm{diff,ac}}$) | `Papers.arxiv_2305_06612.det_diagDr_mul_greenIntegralMatrix_sub_one_eq_aligned`, `Papers.arxiv_2305_06612.alignedGreenMatrix_eq_smul_matrixN`, `Papers.arxiv_2305_06612.det_diagDr_mul_greenIntegralMatrix_sub_one_eq_factorization`, `Papers.arxiv_2305_06612.analyticOnNhd_spectralFunctionPos` |
| Subsection 4.3 ($\kappa \to 0$ limit & six hydrodynamic eigenvalues) | `Papers.arxiv_2305_06612.tendsto_spectralFunction_kappa_zero`, `Papers.arxiv_2305_06612.exists_six_distinct_hydrodynamic_eigenvalues` |
| Subsection 4.4 (Critical wave number $k_{\mathrm{crit}}$ & finiteness of discrete spectrum) | `Papers.arxiv_2305_06612.kCrit`, `Papers.arxiv_2305_06612.kCrit_scaling`, `Papers.arxiv_2305_06612.finsum_analyticOrderNatAt_spectralFunctionPos_rectangle_eq_zero`, `Papers.arxiv_2305_06612.shakhovModeOp_pointSpectrum_eq_empty_of_gt_kCrit`, `Papers.arxiv_2305_06612.finite_discreteSpectrum_shakhovModeOp`, `Papers.arxiv_2305_06612.finite_discreteSpectrum_shakhovOp` |
| Subsection 4.5 ($C^\infty$ branches, $\lambda_{2,\mathrm{fast}}(r)$, non-analyticity & second sound) | `Papers.arxiv_2305_06612.hasDerivAt_of_implicit_zero`, `Papers.arxiv_2305_06612.lambda2Fast`, `Papers.arxiv_2305_06612.tendsto_secondaryDiffLam_sub_div_sq`, `Papers.arxiv_2305_06612.not_analyticAt_zero_primaryShearW`, `Papers.arxiv_2305_06612.exists_second_sound_modes2_for_small_prandtl`, `Papers.arxiv_2305_06612.exists_modes1_to_modes2_transition_for_small_prandtl` |
| Subsection 4.6 (Ghost modes for $\mathrm{Pr} > 1$) | `Papers.arxiv_2305_06612.tauSlow_lt_tauFast_of_r_neg`, `Papers.arxiv_2305_06612.exists_ghost_eigenvalues_moving_right`, `Papers.arxiv_2305_06612.ghost_eigenvalues_empty_of_gt_kCrit` |
| Section 5 (Eigenfunctions, shear multiplicity & invariant hydrodynamic manifolds) | `Papers.arxiv_2305_06612.shakhovEigenfun`, `Papers.arxiv_2305_06612.shakhovEigenspaceEquiv`, `Papers.arxiv_2305_06612.finrank_shakhovEigenspace_eq_two_of_sigmaShear_eq_zero`, `Papers.arxiv_2305_06612.hydroManifold_invariant`, `Papers.arxiv_2305_06612.hasDerivAt_hydroMoments_closed`, `Papers.arxiv_2305_06612.fullStateZero_exponential_attraction`, `Papers.arxiv_2305_06612.hydroManifoldZero_unique_slow_invariant` |
| Appendix II, Lemma B.1 (Generalized Watson's Lemma) & $Z(\zeta)$ (`main.tex:1219–1390`) | `Papers.arxiv_2305_06612.generalized_watson_lemma` (`Complex.complex_watson_lemma`), `Papers.arxiv_2305_06612.erfi_asymptotic_expansion` (`Complex.isLittleO_erfi_sector_asymp`), `Papers.arxiv_2305_06612.plasmaDispersionPos_asymptotic_expansion` (`Complex.exists_bound_plasmaDispersionPos_asymp`) |

## Module Structure

### Reusable `PaperLib` Modules

- `PaperLib.Analysis.Asymptotics.ComplexWatson`: complex sectorial Generalized Watson's Lemma,
  complex `erfi` Laplace representation and sectorial asymptotics, and Stokes-line sharpness
  witness.
- `PaperLib.Analysis.SpecialFunctions.PlasmaDispersion`: Faddeeva function, Fried–Conte plasma
  dispersion function $Z(\zeta)$ and its entire upper/lower analytic continuations $Z_\pm(\zeta)$,
  Herglotz–Nevanlinna bounds, Hermite derivative recurrence, Cauchy–Gaussian polynomial integrals,
  uniform half-plane asymptotic expansions, and lower-half-plane Stokes-ray blowup witness.

### Paper Modules (`Papers.arxiv_2305_06612`)

- `Papers/arxiv_2305_06612.lean`: root re-export umbrella.
- `Papers/arxiv_2305_06612/Basic.lean`: phase-space/velocity Hilbert spaces, 3D Hermite polynomials,
  and eight-moment Shakhov orthonormal basis and projections.
- `Papers/arxiv_2305_06612/Linearization.lean`: macroscopic moments, nonlinear Shakhov collision
  operator, global Maxwellian linearization, and non-dimensionalization.
- `Papers/arxiv_2305_06612/Operators.lean`: free-streaming and Fourier-mode operators, dissipativity
  and two-regime decay bounds, and homogeneous ($\mathbf{k} = 0$) spectrum.
- `Papers/arxiv_2305_06612/SpectralFunction.lean`: Green's integral matrix, $O(3)$ rotation
  invariance, $\kappa = \tau |\mathbf{k}|$ reduction, and perpendicular Gaussian matrix $\mathbf{M}(w)$.
- `Papers/arxiv_2305_06612/ResolventSpectrum.lean`: unbounded Weyl essential spectrum for
  $\mathbf{k} \neq 0$, Green's matrices $G_S$ and $G_T$, second resolvent identity, and
  Weinstein–Aronszajn discrete spectrum reduction.
- `Papers/arxiv_2305_06612/ModeResolventDecay.lean`: absence of embedded eigenvalues on
  $\mathrm{Re}\,\lambda = -1/\tau$ and uniform high-wavenumber resolvent decay.
- `Papers/arxiv_2305_06612/MatrixN.lean`: explicit evaluation of $\mathbf{N}(\zeta)$ via $Z(\zeta)$.
- `Papers/arxiv_2305_06612/SpectralFactorization.lean`: algebraic block-diagonalization
  $\Sigma_{\mathrm{shear}}^2 \Sigma_{\mathrm{diff,ac}}$ and entire upper/lower analytic sheets.
- `Papers/arxiv_2305_06612/PhaseSpaceOp.lean`: Fourier Hilbert-sum isomorphism, global phase-space
  operator $\mathcal{L}$, global dissipativity, and exact full, point, and essential spectra.
- `Papers/arxiv_2305_06612/DesingularizedSpectral.lean`: $C^\infty$ parametric Laplace moments and
  desingularized spectral factors.
- `Papers/arxiv_2305_06612/CriticalWaveNumber.lean`: large-$|\zeta|$ bounds, Rouché zero counts,
  critical wave number $k_{\mathrm{crit}}(\tau, r)$, and finiteness of mode discrete spectra.
- `Papers/arxiv_2305_06612/KappaZeroLimit.lean`: polynomial remainder cancellation and $\kappa \to 0$
  spectral limits.
- `Papers/arxiv_2305_06612/HydrodynamicBranches.lean`: six $C^\infty$ low-wavenumber $\mathrm{Modes}_1$
  branches, small-$k$ expansions, and $\lambda_{2,\mathrm{fast}}(r)$.
- `Papers/arxiv_2305_06612/BranchNonAnalyticity.lean`: refutation of real-analyticity at $k = 0$ and
  exact $k = 0$ factor root multiplicities.
- `Papers/arxiv_2305_06612/GhostModesAndBifurcation.lean`: ghost eigenvalues for $\mathrm{Pr} > 1$
  ($r < 0$), absorption above $k_{\mathrm{crit}}$, and small-$\mathrm{Pr}$ second-sound
  ($\mathrm{Modes}_2$) and $\mathrm{Modes}_1 \to \mathrm{Modes}_2$ regime transition.
- `Papers/arxiv_2305_06612/HydrodynamicManifold.lean`: explicit eigenfunctions, eigenspace-kernel
  equivalence, shear geometric multiplicity $\ge 2$, linear hydrodynamic manifolds, closed moment
  evolution, and $\mathbf{k} = 0$ exponential attraction and uniqueness.
- `Papers/arxiv_2305_06612/MainTheorem.lean`: global Theorem 1 synthesis and Appendix II recalls
  and formalization notes witnesses.
