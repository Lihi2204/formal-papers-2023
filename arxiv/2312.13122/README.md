# Screwon Spectral Statistics and Dispersion Relation in the Quantum Rajeev–Ranken Model

Lean 4 formalization of Govind S. Krishnaswami and T. R. Vishnu, *Screwon spectral statistics and dispersion relation in the quantum Rajeev-Ranken model* (`arXiv:2312.13122v1`, *Physica D*, 463 (2024) 134170).

## Formalization Notes

All items below refer strictly to the compiled text of `Screwon-Spectrum.tex` (`arXiv:2312.13122v1`, published in *Physica D*, 463 (2024) 134170). Each item is paired with a compiling counterexample and a verified sharp formula in the Lean 4 formalization.

1. **Sign of the generalized Laguerre argument in Eq. (12) (`Screwon-Spectrum.tex`, Section 2, line 238)**:
   - *Source text*: Writes the $\lambda = 0$ radial eigenfunction using $L_p^{|l|}(-\sqrt{\mu} k r^2 / \hbar)$.
   - *Discrepancy*: The radial Schrödinger ODE in Eq. (8) requires the positive argument $+\sqrt{\mu} |k| r^2 / \hbar$. For $p = 1$, $l = 0$, and unit parameters $\hbar = \mu = k = m = p_z = 1$ at $r = 1$, substituting $L_1^0(-r^2) = 1 + r^2$ fails the $\lambda = 0$ radial eigenvalue equation at $E_{1,0}^{(0)} = 4$ (witnessed by `Papers.«arxiv-2312.13122».erratum_laguerre_negative_arg_counterexample` in `Papers/arxiv-2312.13122/VariationalPerturbation.lean`), whereas `weakCouplingLaguerreRadial_eigen_explicit` establishes the exact eigenvalue equation for $L_p^{|l|}(\sqrt{\mu} |k| r^2 / \hbar)$.

2. **Quantum number $l$ in the unit-parameter ground-state expansion (`Screwon-Spectrum.tex`, Section 3, lines 281–283, Eq. (18))**:
   - *Source text*: Line 281 sets $\hbar = \mu = k = m = p_z = l = 1$ before writing $E_{0,0} = E_{0,0}^{(0)} + \lambda E_{0,0}^{(1)} + \mathcal{O}(\lambda^2) = 2 - \lambda / 2 + \mathcal{O}(\lambda^2)$ in Eq. (18).
   - *Discrepancy*: Eq. (18) and the ensuing numerical values $1.995, 1.975, 1.96$ correspond to $l = 0$ (`groundState_firstOrder_unit_params`), whereas setting $l = 1$ gives $E_{0,1}^{(0)} + \lambda E_{0,1}^{(1)} = 3 - \lambda / 2 \ne 2 - \lambda / 2$ (witnessed by `Papers.«arxiv-2312.13122».erratum_unit_params_l_one_counterexample`).

3. **Missing prefactor in the off-diagonal finite-difference entry (`Screwon-Spectrum.tex`, Section 4, line 350, Eq. (23))**:
   - *Source text*: Writes $H^r_{i, i \pm 1} = -\frac{\hbar^2}{2 \mu \delta^2} \pm \frac{(1 - 2a)}{2 i \delta^2}$, omitting the factor $\frac{\hbar^2}{2 \mu}$ on the second term (while Eq. (24) at line 357 includes the full factor $-\frac{\hbar^2}{2 \mu}$).
   - *Discrepancy*: Note that Eq. (23) writes $H^r_{i, i \pm 1} = -\frac{\hbar^2}{2 \mu \delta^2} \pm \frac{1 - 2a}{2 i \delta^2}$ (missing the prefactor $\frac{\hbar^2}{2 \mu}$ on the second term and differing in sign/ordering conventions from Eq. (24)'s $i \pm 1$ terms). For $N_r = 2$, $a = 1$, $\hbar = 2$, $\mu = 1$, $\delta = 1$ at $i = 1$ (0-based index `0`), Eq. (23)'s $(0, 1)$ expression evaluates to $-2 + (1 - 2)/2 = -5/2$ (while using the Eq. (24) minus sign before $\frac{1 - 2a}{2 i \delta^2}$ gives $-3/2$), differing from Eq. (24)'s matrix element $-1$ (witnessed by `Papers.«arxiv-2312.13122».erratum_eq23_missing_prefactor_counterexample` in `Papers/arxiv-2312.13122/FiniteDifference.lean`, while `radialFiniteDiffMatrix_mulVec` proves the exact match with Eq. (24)).

4. **Sign of $I_3$ in the Appendix A decomposition (`Screwon-Spectrum.tex`, Appendix A, line 826)**:
   - *Source text*: Writes $(L / \bar{d}(E))\sigma = I_1 + I_2 + I_3$ together with $I_3 / 2 = \int_{E_{\min}}^{E_{\max}} n(E + \varepsilon)(A\varepsilon + B)\,d\varepsilon$ at line 837.
   - *Discrepancy*: Expanding $[n(E + \varepsilon) - (A\varepsilon + B)]^2$ yields $I_1 + I_2 - I_3$ rather than $I_1 + I_2 + I_3$ (`rigidity_quad_decomp` in `Papers/arxiv-2312.13122/SpectralStatistics.lean`; for $n \equiv 1$, $A = 0$, $B = 1$, $L = \bar{d} = 1$, $(L/\bar{d})\sigma = 0$ while $I_1 + I_2 + I_3 = 4 \ne 0$, witnessed by `erratum_appendix_sign_counterexample`).

5. **Unshifted energy squares and missing parentheses in Appendix A Eq. (49) (`Screwon-Spectrum.tex`, Appendix A, lines 837–838)**:
   - *Source text*: The coefficient of $A / 2$ in $I_3 / 2$ is written as
     $n_0 (E_{n_0+1}^2 - E_{\min}^2) + (n_0 + N)(E_{\max}^2 - E_{n_0+N}^2) + \sum_{k=1}^{N-1}(n_0 + k) E_{n_0+k+1}^2 - E_{n_0+k}^2$.
   - *Discrepancy*: Integrating $\varepsilon\,d\varepsilon$ on each constant plateau of $n(E + \varepsilon)$ requires the shifted coordinates $\varepsilon_j = E_j - E$ (so $\varepsilon_j^2 = (E_j - E)^2$, not $E_j^2$, whenever $E \ne 0$) and parentheses around $E_{n_0+k+1}^2 - E_{n_0+k}^2$. The sharp identity in shifted coordinates is proved in `appendix_I3_staircase`, and the discrepancy for $E = 10$ is witnessed by `erratum_appendix_I3_unshifted_counterexample` in `Papers/arxiv-2312.13122/SpectralStatistics.lean`.

6. **Appendix A integration-window convention (`Screwon-Spectrum.tex`, Section 5.4 Eq. (45) and Appendix A Eqs. (47)–(49))**:
   - *Source text*: Writes the integration variable $\varepsilon$ over $W = [E_{\min}, E_{\max}] = [E - L/(2\bar{d}(E)), E + L/(2\bar{d}(E))]$ while simultaneously evaluating the staircase at $n(E + \varepsilon)$ and writing boundary terms $E_{n_0+1} - E_{\min}$ and $E_{\max} - E_{n_0+N}$.
   - *Formalization convention*: In `Papers/arxiv-2312.13122/SpectralStatistics.lean`, `rigidityObjective` and `rigidity_quad_decomp` reproduce Eq. (45)'s literal bounds `E - L / (2 * dbar) .. E + L / (2 * dbar)`, and `appendix_I1_closed_form` is proved for arbitrary bounds `Emin .. Emax`. To match the integrand `n(E + eps)` and the right-hand side staircase formulas when $E \ne 0$, `appendix_I2_staircase` and `appendix_I3_staircase` integrate `eps` over the centered window `-L / (2 * dbar) .. L / (2 * dbar)` so that `E + eps` ranges over `[Emin, Emax]`; the two windows coincide at $E = 0$.

## Source & Attribution

- **Title**: *Screwon spectral statistics and dispersion relation in the quantum Rajeev-Ranken model*
- **Author(s)**: Govind S. Krishnaswami, T. R. Vishnu
- **Copyright**: Copyright © 2023 Govind S. Krishnaswami, T. R. Vishnu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.13122 (`arXiv:2312.13122v1`); DOI: https://doi.org/10.1016/j.physd.2024.134170; Physica D, 463 (2024) 134170
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers.«arxiv-2312.13122»` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti` (`TauCeti.pauli`), and `PaperLib` (`Polynomial.genLaguerre_ode`, `Matrix.IsTridiagonal`).

The formalization covers every analytical construction, reduction, differential/difference operator equivalence, integral evaluation, and scaling law in `Screwon-Spectrum.tex` (`arXiv:2312.13122v1`):

- **Exact reductions**: PDE-to-Lax-ODE equivalence for the screwon ansatz, Casimir `L₃ = -m k`, canonical Hamiltonian equivalence and energy lower bound `H ≥ k² m² / 2`, and cylindrical separation of variables (`a = 1/2` and general `a`).
- **Variational and perturbative theory**: Trial wavefunction asymptotics (`r → 0⁺` and `r → ∞`) and square integrability on `(0, ∞)`, Rayleigh–Ritz lower bound, exact `λ = 0` generalized Laguerre eigenfunctions and energy levels `E_{p,l}^{(0)}`, perturbative split `H₀ + λ H₁ + λ² H₂`, exact `n = 0` radial normalization, and first-order energy shifts `E_{0,l}^{(1)}`.
- **Finite-difference discretization**: Centered tridiagonal radial Hamiltonian matrix `H^r_{ij}`, equivalence of matrix-vector action with the finite-difference operator under Dirichlet boundaries, and real symmetry (Hermiticity) at `a = 1/2`.
- **Semiclassical sectors and spectral statistics**: Exact `λ = 0` multiplet degeneracy `2n + |l| + 1` (`E - 1` at unit parameters), level staircase monotonicity and degenerate block evaluation, unit-Jacobian polar canonical transformation, angular-momentum branches `p_θ^±` and degree-8 turning-point polynomial, normalization and moments of Poisson spacing densities `P_i(s)` and nonoverlapping spacing ratio densities `Q_i(r)`, finite-sample number variance and Poisson 2-point correlation identity `Σ²(L) = L`, Berry's `L / 15` rigidity integral, and exact Appendix A piecewise-polynomial staircase integrals `I₁`, `I₂`, `I₃`.
- **Strong-coupling dispersion scaling**: Dimensionless radial rescaling equivalence, strong-coupling and intermediate-wavenumber limit operators with exact remainder identities, and the exact `(λ k)^{2/3}` scaling law of the pure quartic radial operator.

Empirical numerical experiments and figure data (diagonalization of `5000 × 5000` matrices, histogram fits for `P_i` and `Q_i`, finite-size saturation plots of `Σ²(L)` and `Δ₃(L, E)`, and log–log slope fits) lie outside the deductive mathematical claims formalized here.

## Modules

| Module | Source Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2312.13122/Model.lean` | Section 1 (Eqs. 1–9) | $\mathfrak{su}(2)$ Pauli isomorphism, screwon PDE-to-Lax-ODE reduction, Hamiltonian equivalence, energy lower bound, cylindrical separation |
| `Papers/arxiv-2312.13122/VariationalPerturbation.lean` | Sections 2–3 (Eqs. 10–18) | Variational ansatz asymptotics & $L^2(0,\infty)$ integrability, Rayleigh–Ritz bound, exact $\lambda=0$ Laguerre eigenfunctions, $H_0 + \lambda H_1 + \lambda^2 H_2$ split, $E_{0,l}^{(1)}$ |
| `Papers/arxiv-2312.13122/FiniteDifference.lean` | Section 4 (Eqs. 19–24) | Generalized $r^{-a}\rho$ separation, centered finite-difference tridiagonal matrix `H^r_{ij}`, Dirichlet boundary action, $a = 1/2$ symmetry |
| `Papers/arxiv-2312.13122/SemiclassicalSectors.lean` | Sections 5.0–5.1 (Eqs. 26–34) | Weak-coupling degeneracy counts, level staircase, unit-Jacobian polar map, $p_\theta^\pm$ quadratic roots, degree-8 turning-point polynomial |
| `Papers/arxiv-2312.13122/SpectralStatistics.lean` | Sections 5.2–5.4, Appendix A (Eqs. 35–49) | Poisson $P_i(s)$ and ratio $Q_i(r)$ integrals, number variance identities, Berry's $L/15$ integral, exact Appendix A staircase integrals |
| `Papers/arxiv-2312.13122/DispersionScaling.lean` | Section 6 (Eqs. 50–53) | Dimensionless radial rescaling, strong-coupling & intermediate-$k$ limit operators, pure quartic $(\lambda k)^{2/3}$ scaling |
| `Papers/arxiv-2312.13122.lean` | All | Public root module exporting the six paper modules |
