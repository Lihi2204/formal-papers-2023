# Probing Topology in Nonlinear Topological Materials Using Numerical $K$-Theory

This directory contains a Lean 4 formalization of the mathematical framework, perturbation and
topological-robustness bounds, nonlinear Haldane lattice Hamiltonians, driven Schrödinger rate
equations, and analytical solver identities presented in:

> Stephan Wong, Terry A. Loring, and Alexander Cerjan, *"Probing topology in nonlinear topological
> materials using numerical $K$-theory"*, `arXiv:2307.08374v1` (*Phys. Rev. B* **108**, 195142
> (2023), DOI `10.1103/PhysRevB.108.195142`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `manuscript_v0.tex`
of `arXiv:2307.08374v1` (Stephan Wong, Terry A. Loring, and Alexander Cerjan, *"Probing topology in
nonlinear topological materials using numerical $K$-theory"*, *Phys. Rev. B* **108**, 195142
(2023)).

### 1. Strict Inequality at the Localizer-Gap Perturbation Boundary (Eqs. 12–13)

- **Source location**: `manuscript_v0.tex`, unlabelled display Eq. (12) (lines 426–429) and
  `eq:nl_topo_robustness` / Eq. (13) (lines 450–454), `arXiv:2307.08374v1`.
- **Source statement**: Display Eq. (12) writes
  $$\|\Delta H(w)\| \le \mu^C_{\boldsymbol{\lambda}}(X, Y, H_{\mathrm{pert}}(0)) \implies
  C^{\mathrm{L}}_{\boldsymbol{\lambda}}(X, Y, H_{\mathrm{pert}}(w)) =
  C^{\mathrm{L}}_{\boldsymbol{\lambda}}(X, Y, H_{\mathrm{pert}}(0)),$$
  and `eq:nl_topo_robustness` similarly writes $\|\Delta H(w)\| \le \mu^C_{\mathrm{NL}}$, whereas
  the surrounding prose at line 422 states that the perturbation norm must be *"less than the local
  gap of the unperturbed nonlinear system"* because a phase transition occurs once an eigenvalue
  reaches zero ($\mu^C_{\boldsymbol{\lambda}}(w) = 0$).
- **Analysis & Lean formalization**: At equality
  $\|\Delta H(w)\| = \mu^C_{\boldsymbol{\lambda}}(X, Y, H_{\mathrm{pert}}(0))$, a Hermitian
  perturbation can shift an eigenvalue of $L_{\boldsymbol{\lambda}}$ onto $0$, changing
  $\mathrm{sig}(L_{\boldsymbol{\lambda}})$ by $\pm 1$ and shifting $C^{\mathrm{L}}_{\boldsymbol{\lambda}}$
  by $\pm \frac{1}{2}$. In `Perturbation.lean` and `TopologicalProtection.lean`, the stability
  implications `signature_eq_of_norm_sub_lt_minAbsEigenvalue`, `localChernNumber_eq_of_norm_sub_lt`,
  `nonlinear_mode_chern_protection_on_compact`, and `nonlinear_mode_chern_protection` use strict
  inequality `<`. The boundary behavior at equality is verified by
  `Papers.arxiv_2307_08374.eq12_nonstrict_counterexample` in `TopologicalProtection.lean` on a
  $2$-site Pauli system ($X = \sigma_x$, $Y = \sigma_y$, $H_0 = \mathrm{diag}(-\tfrac{3}{2},
  \tfrac{3}{2})$, $H_{\mathrm{pert}} = \mathrm{diag}(-2, 2)$ at $\boldsymbol{\lambda} = (0,0,0)$),
  where $\|H_{\mathrm{pert}} - H_0\| = \tfrac{1}{2} = \mu^C_{(0,0,0)}(X, Y, H_0)$ and
  $C^{\mathrm{L}}_{(0,0,0)}$ changes from $-1$ to $-\tfrac{1}{2}$.

### 2. Linear Hamiltonian Entry in the Imaginary-Part Kerr Jacobian (`eq:jacobian_F_beta`)

- **Source location**: `manuscript_v0.tex`, `eq:jacobian_F_beta` (lines 940–946),
  `arXiv:2307.08374v1`.
- **Source statement**: For $F_n(\boldsymbol{\alpha}, \boldsymbol{\beta}, E) =
  \sum_k [H_0]_{nk}(\alpha_k + i\beta_k) + g(\alpha_n^2 + \beta_n^2)(\alpha_n + i\beta_n) -
  E(\alpha_n + i\beta_n)$, `eq:jacobian_F_alpha` (line 935) writes $[H_0]_{nl}$ for the linear
  term of $\partial F_n / \partial \alpha_l$, whereas `eq:jacobian_F_beta` (line 943) writes
  $$
  \frac{\partial F_n}{\partial \beta_l} = i H_{nl} +
  g \bigl( 2 \beta_n (\alpha_n + i \beta_n) + i (\alpha_n^2 + \beta_n^2) \bigr) \delta_{nl} -
  i E \delta_{nl}.
  $$
- **Analysis & Lean formalization**: Differentiating $F_n$ with respect to $\beta_l$ yields
  $i [H_0]_{nl}$ for the first term, because the diagonal nonlinear contribution
  $i g (\alpha_n^2 + \beta_n^2) \delta_{nl}$ is already included in the second term. Reading
  $H_{nl}$ as $[H_{\mathrm{NL}}]_{nl} = [H_0]_{nl} + g(\alpha_n^2 + \beta_n^2)\delta_{nl}$ would
  count $i g (\alpha_n^2 + \beta_n^2) \delta_{nl}$ twice when $n = l$. In `SolverMethods.lean`,
  `hasDerivAt_kerrResidualCoord_beta` uses `Complex.I * H₀ n l`, and
  `Papers.arxiv_2307_08374.eq_jacobian_F_beta_literal_HNL_counterexample` confirms that replacing
  `H₀ 0 0` by `kerrHamiltonian H₀ g (complexVecOfRealImag α β) 0 0` does not match the derivative
  for $H_0 = 0$, $g = 1$, $\alpha_0 = 1$, $\beta_0 = 0$, $E = 0$.

### 3. Minor Notation Clarifications

- **Driven rate-equation source index (`eq:rate_eq`, line 674)**: The display writes
  $i \frac{d}{dt} \psi_n = \sum_l^N [H_{\mathrm{NL}}(\boldsymbol{\psi})]_{nl} \psi_l +
  \eta_S s_{\mathrm{in}} \delta_{l, n_S}$, with prose at line 670 specifying a Gaussian source
  coupled *"at the $n_S$-th site"*; `IsDrivenNonlinearRateSolution` formalizes the site-localized
  source term with $\delta_{n, n_S}$ (`if n = n_S then η_S * s_in t else 0`).
- **Next-nearest-neighbor Kerr matrix entries (`eq:kerr_t2`, line 796)**: The display writes
  $[H_{\mathrm{NL}}(\boldsymbol{\uppsi})]_{nl} = [H_0]_{nl} + g \sum_{l \in \llangle n \rrangle}
  (|\psi_n|^2 + |\psi_l|^2) e^{i\phi_{nl}}$, where $l$ is already bound on the left-hand side;
  `nnnKerrHamiltonian` formalizes the $(n, l)$ matrix entry using the indicator `if l ∈ nnn n then ... else 0`.
- **Unmatched parenthesis in `eq:petviashvili_tol` (line 1135)**: The display writes
  $\|\boldsymbol{\psi}^{(p)} - M\boldsymbol{\psi}_k)_1 < \epsilon$; `petviashviliResidualL1`
  formalizes the $\ell^1$ vector norm $\sum_i |(\boldsymbol{\psi}^{(p)} - M\boldsymbol{\psi}_k)_i|$.

## Source & Attribution

- **Title**: *Probing topology in nonlinear topological materials using numerical $K$-theory*
- **Author(s)**: Stephan Wong, Terry A. Loring, Alexander Cerjan
- **Copyright**: Copyright © 2023 Stephan Wong, Terry A. Loring, Alexander Cerjan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.08374 (`arXiv:2307.08374v1`); DOI: https://doi.org/10.1103/PhysRevB.108.195142; Phys. Rev. B 108, 195142 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem in this directory is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiomatized pillars or open-conjecture
hypotheses.

The formalization covers all analytical definitions, operator-norm inequalities, local
topological-marker invariance results, nonlinear tight-binding models, driven Schrödinger rate
equations, and numerical solver derivations in `manuscript_v0.tex`
(`arXiv:2307.08374v1`):

- **Nonlinear spectral localizer and local Chern marker** (`Localizer.lean`):
  - Finite Clifford representations `IsCliffordMatrices` (`Γ_jᴴ = Γ_j`, `Γ_j^2 = I`,
    `Γ_j Γ_l = -Γ_l Γ_j` for `j ≠ l`) and their $d = 2$ Pauli realization `pauliClifford`
    (`isCliffordMatrices_pauli`).
  - The $d$-dimensional spectral localizer `spectralLocalizer` (`eq:dLoc`, Eq. 2), its occupation
    specialization `nonlinearSpectralLocalizer`, Hermiticity `isHermitian_spectralLocalizer`, and
    diagonal tight-binding position operators `tightBindingPositionMatrix` (Eq. 3).
  - The localizer gap `localizerGap` (`eq:localizer_gap`, Eq. 4) via `minAbsEigenvalue`, the
    $2$-dimensional class A block localizer `chernLocalizer2D` (`eq:localizer`, Eq. 5) and its
    identification with the $d = 2$ Pauli Clifford localizer
    (`chernLocalizer2D_eq_reindex_spectralLocalizer`).
  - The local Chern marker `localChernNumber` (`eq:local_chern_nb`, Eq. 6), its exact integrality
    `exists_int_localChernNumber_of_pos_gap` whenever the localizer gap is strictly positive, and
    the definition of $2$-dimensional topological nonlinear modes `IsTopologicalNonlinearMode2D`.
- **Operator-norm perturbation stability** (`Perturbation.lean`):
  - Right Kronecker $L^2$ operator-norm preservation `l2_opNorm_kronecker_right_of_hermitian_unitary`
    (`‖A ⊗ Γ‖ = ‖A‖`), yielding `norm_spectralLocalizer_sub` (Eq. 10) and `norm_chernLocalizer2D_sub`.
  - Weyl's singular-value perturbation inequality `abs_minAbsEigenvalue_sub_le_norm`, giving the
    localizer gap bounds `abs_localizerGap_sub_le_norm_localizer_sub` (Eq. 9) and
    `abs_localizerGap_sub_le_norm_deltaH` (Eq. 11).
  - Perturbed nonlinear Hamiltonians `perturbedNonlinearHamiltonian` (`eq:H_pert`, Eq. 7) and
    `deltaNonlinearHamiltonian` (Eq. 8).
  - Signature stability `signature_eq_of_norm_sub_lt_minAbsEigenvalue` and local Chern marker
    invariance `localChernNumber_eq_of_norm_sub_lt` (Eq. 12, with strict inequality `<`), together
    with spatial Lipschitz bounds and continuity (`abs_localizerGap_sub_spatial_le`,
    `continuous_localizerGap_spatial`, `continuous_chernLocalizerGap2D_spatial`).
- **Nonlinear localizer gap and mode protection** (`TopologicalProtection.lean`):
  - The nonlinear localizer gap `nonlinearLocalizerGapOnDomain` and `nonlinearLocalizerGap`
    (Eq. 14), attainment and topological protection on compact spatial domains
    (`nonlinear_mode_chern_protection_on_compact`) and finite grids
    (`nonlinear_mode_chern_protection`, `eq:nl_topo_robustness`, Eq. 13), and the boundary
    counterexample `eq12_nonstrict_counterexample`.
- **Nonlinear Haldane models, rate equation, and intended-domain witness** (`LatticeModels.lean`):
  - Nonlinear eigenpairs `IsNonlinearEigenpair` (`eq:nl_eq`, Eq. 1), on-site Kerr Hamiltonians
    `kerrHamiltonian` (`eq:H_nl_e0`, Eq. 15), saturable inversion-symmetry-breaking mass
    Hamiltonians `saturableMassHamiltonian` (Eqs. 18–19), and next-nearest-neighbor Kerr
    Hamiltonians `nnnKerrHamiltonian` (`eq:kerr_t2`, Eq. 20), with Hermiticity and $U(1)$ phase
    invariance.
  - Gaussian excitation pulses `gaussianSource` (Eq. 17) and the driven nonlinear Schrödinger rate
    equation `IsDrivenNonlinearRateSolution` (`eq:rate_eq`, Eq. 16), together with harmonic
    evolution of stationary nonlinear eigenmodes (`isDrivenNonlinearRateSolution_stationary`).
  - Concrete $2$-site Kerr topological nonlinear mode `exists_kerr_topologicalNonlinearMode2D`
    exhibiting strictly positive linear and nonlinear localizer gaps and a nonzero jump in
    `localChernNumber`.
- **Numerical solver derivations** (`SolverMethods.lean`):
  - Complex and real-imaginary residual formulations `nonlinearResidual`, `realImagResidual`,
    `nonlinearResidual_eq_zero_iff_realImagResidual_eq_zero`, and real-imaginary Jacobian splitting
    `hasDerivAt_re_im_of_hasDerivAt` (`eq:nl_eq_bis`–Eq. 23).
  - Exact partial derivatives of the Kerr residual (`hasDerivAt_kerrResidualCoord_alpha`,
    `hasDerivAt_kerrResidualCoord_beta`, `hasDerivAt_nonlinearResidual_energy`,
    `hasDerivAt_nonlinearResidual_realEnergy`, `eq:jacobian_F_alpha`–`eq:jacobian_F_E`) and
    discrepancy check `eq_jacobian_F_beta_literal_HNL_counterexample`.
  - $U(1)$ gauge fixing via `argmaxRealPartSite` (`exists_phase_realPart_nonzero`,
    `gaugeFixedAlpha_at_ref`), gauged residual rescaling `nonlinearResidual_real_smul`, and gauged
    Jacobian transformation laws (`hasDerivAt_gaugedResidual_alpha`,
    `hasDerivAt_gaugedResidual_beta`, `hasDerivAt_gaugedResidual_energy`,
    `eq:fsolve_nl_eq_gauge`–`eq:jacobian_F_E_gauge`).
  - Power-constrained formulation (`powerConstrained_eq_nonlinearResidual`,
    `powerConstrainedGaugedResidual_eq_zero_iff`, `eq:fsolve_nl_eq_gauge_constraint`).
  - Discrete Petviashvili reformulation `petviashviliLinearOp_mulVec_eq_iff`, stabilizing quotient
    `petviashviliFactor`, iteration step `petviashviliStep`, $\ell^1$ stopping residual
    `petviashviliResidualL1`, radial scaling cancellation `rpow_petviashviliHeuristicExponent_cancel`
    for $\gamma = p / (p - 1)$, and fixed-point theorem `petviashviliStep_fixedPoint`
    (`eq:petviashvili`–Eq. 43).

Empirical fourth-order Runge–Kutta time-stepping sweeps and finite-honeycomb `fsolve` ensemble
simulations depicted in Figs. 1–4 are numerical experiments illustrating the analytical framework
and are outside the theorem scope. See `## Formalization Notes` for statement discrepancies and
formalization notes on `arXiv:2307.08374v1`.
