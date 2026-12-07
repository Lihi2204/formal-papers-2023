# Formalization of `arXiv:2310.10506v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yayu Guo, Mejdi Azaïez, and Chuanju Xu, *"An efficient numerical method for the anisotropic phase field dendritic crystal growth model"* (`arXiv:2310.10506v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Yayu Guo, Mejdi Azaïez, and Chuanju Xu, *"An efficient numerical method for the anisotropic phase field dendritic crystal growth model"* (`arXiv:2310.10506v1`, compiled source `v11.tex`).

### 1. Two-Dimensional Polar Angle Formula (Section 2, `v11.tex` lines 208–213)

- **Source statement**: In Section 2, the two-dimensional $\beta$-fold anisotropic coefficient is defined as $m(\nabla\phi) = 1 + \sigma\cos(\beta\theta)$ with $\theta = \arctan(\phi_y / \phi_x)$.
- **Note**: `Real.arctan` takes values in $(-\pi / 2, \pi / 2)$ and leaves $\phi_x = 0$ unspecified (with Lean's totalized division returning $\arctan(\phi_y / 0) = 0$), whereas the outward normal direction $\mathbf{n} = \nabla\phi / |\nabla\phi|$ spans the full circle $(-\pi, \pi]$ (jumping by $\pm\pi$ across the vertical axis $\phi_x = 0$). For odd fold numbers $\beta$, $\cos(\beta(\theta \pm \pi)) = -\cos(\beta\theta)$ flips sign across the left half-plane $\phi_x < 0$.
- **Formalization & resolution**: `Papers.arxiv_2310_10506.polarAngle2D` defines $\theta$ via `Complex.arg ⟨g 0, g 1⟩` on all of $\mathbb{R}^2$, and `Papers.arxiv_2310_10506.anisotropy2D` extends $m(0) = 1$ at the origin while recovering the exact $\pm\pi/2$ angles along $g_0 = 0, g_1 \ne 0$ (`polarAngle2D_of_fst_zero_pos`, `polarAngle2D_of_fst_zero_neg`, and `anisotropy2D_of_fst_zero_of_even`, which gives $1 + \sigma$ for $\beta = 4$ and $1 - \sigma$ for $\beta = 6$ rather than the junk value $1 + \sigma$ from $\arctan(g_1 / 0) = 0$). For any even fold number $\beta$ (including fourfold $\beta = 4$ and sixfold $\beta = 6$), shifting $\theta$ by $\pm\pi$ shifts $\beta\theta$ by an integer multiple of $2\pi$, so `Papers.arxiv_2310_10506.anisotropy2D_eq_arctan_of_even` proves that `anisotropy2D σ β g` coincides identically with $1 + \sigma\cos(\beta\arctan(g_1 / g_0))$ whenever $g_0 \ne 0$.

### 2. Three-Dimensional Fourfold Anisotropy Coercivity Bound (Section 3.1, Theorem 3.1, `v11.tex` lines 507–516)

- **Source statement**: Section 2 (`v11.tex` line 213) sets $\sigma \in [0, 1)$, and the proof of Theorem 3.1 (`v11.tex` line 508, and by reference in Theorem 3.2, line 644) uses the lower bound $m^2(\nabla\bar\phi^{n+1}) \ge (1 - \sigma)^2$ without distinguishing spatial dimensions $d = 2$ and $d = 3$.
- **Discrepancy & counterexample**: While $m(\nabla\phi)^2 \ge (1 - \sigma)^2$ holds for all $\sigma \in [0, 1)$ in dimension $d = 2$ (where $\frac{\phi_x^4 + \phi_y^4}{|\nabla\phi|^4} \in [\frac{1}{2}, 1]$, proved in `one_sub_sq_le_anisotropyFourfold_two_sq`), in dimension $d = 3$ the fourfold coefficient (2.3) satisfies $\frac{\phi_x^4 + \phi_y^4 + \phi_z^4}{|\nabla\phi|^4} \ge \frac{1}{3}$, attaining its minimum along the body diagonal $\mathbf{g} = (1, 1, 1)$ (`Papers.arxiv_2310_10506.diagVec3`):
  $$m(1, 1, 1) = (1 - 3\sigma) + 4\sigma \cdot \frac{3}{9} = 1 - \frac{5}{3}\sigma.$$
  Consequently:
  - For every $0 < \sigma < \frac{3}{4}$, $m(1, 1, 1)^2 = (1 - \frac{5}{3}\sigma)^2 < (1 - \sigma)^2$, formalized in `Papers.arxiv_2310_10506.anisotropyFourfold_diagVec3_sq_lt`.
  - At $\sigma = \frac{3}{5} \in [0, 1)$, $m(c, c, c) = 0$ for every $c \ne 0$, formalized in `Papers.arxiv_2310_10506.anisotropyFourfold_three_fifths_smul_diagVec3`, and for **every** $\sigma \in [\frac{3}{5}, 1)$ there exists a nonzero vector $\mathbf{g} \in \mathbb{R}^3$ with $m(\mathbf{g}) = 0$ (`Papers.arxiv_2310_10506.exists_ne_zero_anisotropyFourfold_three_eq_zero`), so no positive coercivity constant $c_m > 0$ holds anywhere on $[\frac{3}{5}, 1)$ in 3D, and $m(\mathbf{g})^2 < (1 - \sigma)^2$ for some nonzero $\mathbf{g} \in \mathbb{R}^3$ across the entire open interval $\sigma \in (0, 1)$ (`Papers.arxiv_2310_10506.exists_ne_zero_anisotropyFourfold_three_sq_lt`).
- **Formalization & resolution**: By Cauchy–Schwarz (`norm_pow_four_le_dim_mul_quarticSum`), the sharp three-dimensional lower bound is $m(\mathbf{g}) \ge 1 - \frac{5}{3}\sigma$ (`one_sub_five_thirds_mul_le_anisotropyFourfold_three`), giving $m(\mathbf{g})^2 \ge (1 - \frac{5}{3}\sigma)^2 > 0$ for all $0 \le \sigma < \frac{3}{5}$ (`one_sub_five_thirds_mul_sq_le_anisotropyFourfold_three_sq`). Theorems 3.1 and 3.2 are formalized separately for $d = 2$ (`0 ≤ σ < 1`, constant `(1 - σ)^2`) and for $d = 3$ fourfold anisotropy (`0 ≤ σ < 3 / 5`, constant `(1 - (5 / 3) σ)^2`) in both `SpectralScheme.lean` and `CoupledScheme.lean`.

### 3. Coupled Step-1 Formulation and Remark 3.2(3) Separation (Sections 3.1–3.2, `v11.tex` lines 351–356, 549–550, 566, 581–588)

- **Formalization structure**: As noted in Remark 3.2(3) (`v11.tex` lines 549–550), the stability argument of Theorems 3.1 and 3.2 depends only on the scalar auxiliary predictor, SAV scaling update, and convex relaxation step; moreover, Section 3.2 (`v11.tex` line 566) writes the Fourier spectral discretization in 2D for simplicity while Section 4.4 (`v11.tex` lines 1440–1468) applies it in 3D. `SpectralScheme.lean` states the general Step-1-independent stability theorems (`semiDiscrete_energy_dissipation_and_stability_*` and `fullDiscrete_energy_dissipation_and_stability_*`), while `CoupledScheme.lean` assembles the complete coupled Step 1 + Step 2 equations—including the stabilized BDF-$k$ PDEs (3.1a)–(3.1b) (`IsSemiDiscreteScheme`) and the exact Fourier-mode right-hand sides `fourierModeCoeff`, `spectralPhaseStep1Rhs`, and `spectralHeatStep1Rhs` of (3.13)–(3.14) (`IsFullDiscreteSpectralScheme`)—and proves Theorems 3.1–3.2 for both $d = 2$ (`periodicSquare`) and $d = 3$ (`periodicCube 3`) in the full coupled schemes (`semiDiscrete_scheme_energy_dissipation_and_stability_*`, `fullDiscrete_scheme_energy_dissipation_and_stability_*`), along with joint non-vacuity witnesses (`exists_nonvacuous_full_semiDiscrete_scheme`, `exists_nonvacuous_full_spectral_scheme`).

## Source & Attribution

- **Title**: *An efficient numerical method for the anisotropic phase field dendritic crystal growth model*
- **Author(s)**: Yayu Guo, Mejdi Azaïez, Chuanju Xu
- **Copyright**: Copyright © 2023 Yayu Guo, Mejdi Azaïez, Chuanju Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.10506 (`arXiv:2310.10506v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the analytical and numerical analysis results in `v11.tex`:

1. **Continuum Model, Anisotropy, and SAV Reformulation (Section 2)**:
   - Double-well potential $F(\phi) = \frac{1}{4\varepsilon^2}(\phi^2 - 1)^2$ and derivative $f(\phi) = F'(\phi)$.
   - Two-dimensional $\beta$-fold trigonometric anisotropy $m(\nabla\phi) = 1 + \sigma\cos(\beta\theta)$ and $d$-dimensional fourfold rational anisotropy $m(\nabla\phi) = 1 - 3\sigma + 4\sigma (\sum_{i=1}^d \phi_{x_i}^4) / |\nabla\phi|^4$, their exact equivalence in 2D for $\beta = 4$, variational derivative $\boldsymbol{H}(\phi) = \nabla m(\nabla\phi)$, everywhere Fréchet differentiability of the surface-energy density $\frac{1}{2}|m(\nabla\phi)\nabla\phi|^2$ across $\nabla\phi = 0$, and global Lipschitz continuity of the anisotropic flux $J(\nabla\phi) = m(\nabla\phi)^2 \nabla\phi + |\nabla\phi|^2 m(\nabla\phi)\boldsymbol{H}(\phi)$.
   - Periodic divergence theorem and Green's first identity on rectangular periodic domains $(0, 2\pi)^d$, shifted free energy $E(\phi, u) \ge 1$ (Remark 2.1), continuous energy dissipation law $\frac{dE}{dt} = -\|\sqrt{\tau}\phi_t\|_0^2 - \frac{\lambda D}{\varepsilon K}\|\nabla u\|_0^2 \le 0$ without assuming $\nabla\phi \ne 0$, linear-stabilizer splitting $E = E_1 + E_2$, and strict equivalence with the scalar auxiliary variable (SAV) reformulation.

2. **Semi-Discrete BDF-$k$ + Relaxed SAV Scheme (Section 3.1, Algorithm 3.1, Theorem 3.1)**:
   - BDF-$k$ ($k = 1, 2, 3$) leading coefficients $\alpha_k$, history operators $A_k$, and explicit extrapolation operators $B_k$, bridged to `LinearMultistep.bdf1`, `bdf2`, and `bdf3` with $O(\delta t^k)$ local truncation and Taylor extrapolation bounds.
   - Closed-form auxiliary predictor $\bar{q}^{n+1}$, positivity preservation, SAV scaling factors $\xi_k^{n+1}$ and $\eta_k^{n+1} = 1 - (1 - \xi_k^{n+1})^{k+1}$, $(k+1)$-th order proximity $|\eta_k^{n+1} - 1| = |\xi_k^{n+1} - 1|^{k+1}$, and uniform rational stability bounds.
   - Convex relaxation $q^{n+1} = \zeta^{n+1}\bar{q}^{n+1} + (1 - \zeta^{n+1}) E(\phi^{n+1}, u^{n+1})$, optimal parameter selection rule (Algorithm 3.1, proving $\zeta^{n+1} \in [0, 1]$, satisfaction of the dissipation constraint, and minimality of $|\zeta^{n+1}|$ and $|q^{n+1} - E(\phi^{n+1}, u^{n+1})|$), and Theorem 3.1 (both Remark 3.2(3) Step-1-independent and full coupled `IsSemiDiscreteScheme` versions) establishing $q^{n+1} \le q^n$ and uniform bounds on $\|\nabla\phi^n\|_0$ and $\|u^n\|_0$ for all $n \ge 0$.

3. **Fourier Spectral Spatial Discretization (Section 3.2, Theorem 3.2)**:
   - Truncated Fourier expansions on $\{-N, \dots, N\}^d$, Fourier mode projection `fourierModeCoeff`, Hermitian conjugate symmetry and real-valuedness, $2\pi$-periodicity, $C^\infty$ regularity, exact diagonal Laplacian action $-\Delta \leftrightarrow |\mathbf{k}|^2$, strict positivity and mode-by-mode solvability of the decoupled spectral Helmholtz/Poisson equations with exact Step-1 right-hand sides (`spectralPhaseStep1Rhs`, `spectralHeatStep1Rhs`), and Theorem 3.2 (both Remark 3.2(3) and full coupled `IsFullDiscreteSpectralScheme` versions) establishing discrete energy dissipation $q_N^{n+1} \le q_N^n$ and uniform bounds on $\|\nabla\phi_N^n\|_0$ and $\|u_N^n\|_0$ for all $n \ge 0$.

4. **Analytical Test Profiles (Section 4)**:
   - Smooth $2\pi$-periodic initial fields from Examples 4.1–4.2 and concrete trajectories witnessing joint satisfiability of both the Step-1-independent and full coupled Theorem 3.1 and Theorem 3.2 hypotheses.
   - Empirical simulation plots, convergence-rate tables, and contour figures in Section 4 (whose `.eps` figure files are absent from the arXiv source archive) are outside the scope of this formalization.

## Module Structure

- `Papers/arxiv_2310_10506/Anisotropy.lean` — Double-well potential, 2D/3D anisotropy coefficients, and surface-energy flux calculus.
- `Papers/arxiv_2310_10506/BDFRelaxation.lean` — BDF-$k$ operators, Taylor/truncation error estimates, SAV scaling algebra, and relaxation parameter selection.
- `Papers/arxiv_2310_10506/EnergyDissipation.lean` — Periodic integration by parts, continuum free energy, energy dissipation law, and SAV reformulation equivalence.
- `Papers/arxiv_2310_10506/SpectralScheme.lean` — Remark 3.2(3) Step-1-independent semi-discrete and Fourier-spectral stability theorems, spectral solvers, and Examples 4.1–4.2 non-vacuity witness.
- `Papers/arxiv_2310_10506/CoupledScheme.lean` — Full coupled Step-1/Step-2 semi-discrete and Fourier-spectral scheme predicates, exact Step-1 Fourier RHS projections, coupled Theorems 3.1 and 3.2, and joint non-vacuity witnesses.
- `## Formalization Notes` — Statement discrepancies and formalization notes relative to `v11.tex`.
