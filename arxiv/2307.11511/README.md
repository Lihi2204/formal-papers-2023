# The $D^{(2)}_{3}$ Spin Chain and Its Finite-Size Spectrum (`arXiv:2307.11511v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, algebraic identities, integrability and symmetry proofs, Bethe ansatz identities, thermodynamic root-density equations, and finite-size scaling relations of:

> Holger Frahm, Sascha Gehrmann, Rafael I. Nepomechie, Ana L. Retore,
> *The $D^{(2)}_{3}$ spin chain and its finite-size spectrum*,
> `arXiv:2307.11511v2`, JHEP 2023(11) 095, `DOI: 10.1007/JHEP11(2023)095`.

All declarations in `Papers/arxiv_2307_11511/` live in `namespace Papers.arxiv_2307_11511` and are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms. Companion paper-independent hyperbolic Fourier and contour-integration prerequisites are hosted in `PaperLib.Analysis.SpecialFunctions.HyperbolicFourier` (likewise under standard Lean axioms).

## Source & Attribution

- **Title**: *The $D^{(2)}_{3}$ spin chain and its finite-size spectrum*
- **Author(s)**: Holger Frahm, Sascha Gehrmann, Rafael I. Nepomechie, Ana L. Retore
- **Copyright**: Copyright © 2023 Holger Frahm, Sascha Gehrmann, Rafael I. Nepomechie, Ana L. Retore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.11511 (`arXiv:2307.11511v2`); DOI: https://doi.org/10.1007/JHEP11(2023)095; JHEP 2023(11) 095
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Empirical Boundaries

Every exact algebraic, analytic, and spectral theorem in `arXiv:2307.11511v2` is formalized and proved under standard Lean axioms:

1. **R-matrix & Yang–Baxter equation (§2.1, Appendix A)**: 6-state trigonometric $D^{(2)}_3$ R-matrix, Yang–Baxter equation, $U(1)$, $PT$, $Z_2$, $W(u)$, crossing, unitarity, regularity, $V$-property, quasi-periodicity, and large-$u$ asymptotics.
2. **Twisted transfer matrix & integrability (§2.2, Appendix A.1–A.3)**: Construction on `Fin L → Fin 6` bridged to `TauCeti.QuantumSpin.inclusion` and `Matrix.partialTraceLeft`, RTT relation, mutual commutativity `[t(u), t(v)] = 0` for all `u, v : ℂ`, symmetries ($U(1)$, crossing, $i\pi$-periodicity, $Z_2$, $W(0)$, $CPT$), regularity at `u = 0`, and large-$u$ scaling limit.
3. **Analytical Bethe ansatz (§2.3, Appendix B)**: Bethe factors, dressed/twisted transfer-matrix eigenvalue ansatz, nested twisted Bethe ansatz equations, periodicity, crossing, root-shift invariances (including the physical spin-chain bridge for `U^{\otimes L} v` shifting all type-2 roots by `i\pi`), apparent-pole residue cancellation and two-branch factorization at level 2, large-$u$ asymptotics, and Vandermonde uniqueness of twist coefficients.
4. **Local Hamiltonian, symmetries & conformal spin (§2.4, §5, Appendix A.4)**: Logarithmic-derivative Hamiltonian, corrected nearest-neighbor bulk+boundary expansion for `2 ≤ L`, $U(1)$/$Z_2$/$W(0)$/$CP$ symmetries and charge-sector degeneracies, the Bethe energy formula for `2 ≤ L` (with the physical `L = 1` pseudo-vacuum counterexample), and conformal-spin quantization.
5. **Thermodynamic Bethe ansatz (§4)**: Scattering phase kernels, derivatives, finite-size counting function, root density `\rho^x`, $L^1 \cap L^2$ regularity and normalization, linear integral equation and $L^1 \cap L^2$ uniqueness via Fourier/Plancherel (`PaperLib.Analysis.SpecialFunctions.HyperbolicFourier` and `PaperLib.Analysis.Fourier.BochnerPlancherel`), bare/dressed 4-string energies, Fermi velocity, and ground-state energy density.
6. **Finite-size scaling spectrum & discrete states (§5)**: Effective scaling dimension and central charge, compact-sector identification with two twisted compact free bosons, logarithmic-correction formulas, exact two-scale amplitude extraction and RG limits, critical twists, singular roots at `\pm i\gamma` and `0`, discrete scaling dimensions, and analytic continuation to zero twists.

**Empirical & heuristic boundaries**: The paper's numerical sections (§3, §5) also report finite-size numerical Bethe-root solutions, rational extrapolations, exact diagonalization for small chain sizes, and scatter/scaling plots (Figures 1–14), and formulate heuristic CFT expectations for Bethe-root completeness (`\eqref{shiftconjecture}`), scaling-amplitude behavior (`\eqref{Amplitude}`, `\eqref{Discrete_Xeff}`, `\eqref{Xeff_pi}`), and analytic continuation of discrete states (`\eqref{Pure_Dis}`, `\eqref{true_C}`). The formalization proves all exact operator identities, symmetry transfers, algebraic/analytic formulas, RG limits, and analytic-continuation identities while leaving empirical numerical root-finding and unproved physical completeness/CFT-existence conjectures as stated.

## Module Map

| Module | Summary |
| :--- | :--- |
| [RMatrixDefs.lean](Papers/arxiv_2307_11511/RMatrixDefs.lean) | Fundamental 6-state R-matrix `rMat`, `xi`, Cartan/symmetry/twist matrices `h1Mat`, `h2Mat`, `vMat`, `uMat`, `wMat`, `kMat`, and tensor embeddings |
| [RMatrixProps.lean](Papers/arxiv_2307_11511/RMatrixProps.lean) | Algebraic properties, $U(1)$/twist commutation, $PT$, unitarity, regularity, crossing, $V$-property, quasi-periodicity, $Z_2$, $W(u)$, and large-$u$ limits |
| [RMatrixYBE.lean](Papers/arxiv_2307_11511/RMatrixYBE.lean) | Yang–Baxter equation for `rMatJ` and `rMat` (`rMat_ybe`) |
| [TransferMatrix.lean](Papers/arxiv_2307_11511/TransferMatrix.lean) | Twisted monodromy and transfer matrix on `Fin L → Fin 6`, `TauCeti` bridges, $U(1)$/crossing/periodicity/$Z_2$/$W(0)$/$CPT$ symmetries |
| [TransferMatrixIntegrability.lean](Papers/arxiv_2307_11511/TransferMatrixIntegrability.lean) | Continuity, RTT relations, mutual commutativity `transferMat_commute`, regularity at `u = 0` (`shiftOp`), and large-$u$ matrix limits |
| [Hamiltonian.lean](Papers/arxiv_2307_11511/Hamiltonian.lean) | Entrywise `matDeriv`, `hamMat`, explicit nearest-neighbor sum for `2 ≤ L` (with `\xi(0)^{-1}` erratum counterexample), $U(1)$/$Z_2$/$W(0)$/$CP$ degeneracies, log-derivative eigenvalue, `L = 1` vacuum eigenvalue, conformal spin |
| [BetheAnsatz.lean](Papers/arxiv_2307_11511/BetheAnsatz.lean) | Bethe factors `betheA`–`betheC`, `transferEigval`, `SatisfiesTwistedBAE`, periodicity, crossing, root-shift invariances, residue cancellation (`residueLevel1`, `residueLevel2`) |
| [BetheAsymptotics.lean](Papers/arxiv_2307_11511/BetheAsymptotics.lean) | Large-$u$ eigenvalue limits, Vandermonde twist uniqueness, `transferEigval_zero`, Bethe energy formula (`2 ≤ L`) with `L = 1` counterexample bridge, `Z_2` root-shift eigenvector theorem |
| [RootDensity.lean](Papers/arxiv_2307_11511/RootDensity.lean) | Kernels `\chi`, `\psi`, `countingFunX`, root density `\rho^x`, $L^1 \cap L^2$ linear integral equation and uniqueness, dressed energy, Fermi velocity, ground-state energy density |
| [ScalingSpectrum.lean](Papers/arxiv_2307_11511/ScalingSpectrum.lean) | Effective scaling dimensions/central charge, twisted compact boson identification, logarithmic corrections, RG limits, critical twists, singular roots, discrete-state continuation and `\eqref{true_C}` counterexample |

Three verified mathematical discrepancies in `arXiv:2307.11511v2`, together with compiling counterexamples and repaired statements, are documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

Formalizing Holger Frahm, Sascha Gehrmann, Rafael I. Nepomechie, and Ana L. Retore,
*The $D^{(2)}_{3}$ spin chain and its finite-size spectrum* (`arXiv:2307.11511v2`), identified three
exact statement discrepancies in the compiled source (`Paper.tex`).
Each discrepancy is refuted by a compiling counterexample under all standing paper assumptions and
replaced by the repaired theorem in Lean 4 under standard Lean axioms.

### 1. Missing $\xi(\gamma, 0)^{-1}$ Prefactor and $2 \le L$ Side Condition in `\eqref{Hamexpl}`

* **Compiled source location**: `Paper.tex`, Appendix A.4, Eq. `\eqref{Hamexpl}` (line 1157):
  $$\mathbb{H} \sim \mathbbm{t}^{-1}(0)\,\mathbbm{t}'(0) = \sum_{i=1}^{L-1} H_{i,i+1} + \mathbb{K}_L^{-1} H_{L,1} \mathbb{K}_L, \qquad H_{i,i+1} = \mathcal{P}_{i,i+1}\,\mathbb{R}'_{i,i+1}(0).$$
* **Discrepancy**: With the R-matrix normalization of Section 2.1, regularity at $u = 0$ satisfies
  $\mathbb{R}(0) = \xi(\gamma, 0)\,\mathcal{P}$ where
  $\xi(\gamma, 0) = 4\sinh(2i\gamma)\sinh(4i\gamma) \neq 1$ generically. Consequently,
  differentiating the monodromy product produces $(L - 1)$ factors of $\xi(\gamma, 0)$ alongside
  one two-site derivative $\mathbb{R}'(0)$, while $\mathbbm{t}^{-1}(0)$ contributes
  $\xi(\gamma, 0)^{-L}$, leaving an overall factor $\xi(\gamma, 0)^{-1}$ on the nearest-neighbor
  sum. Furthermore, the decomposition into distinct-site bulk and boundary two-site terms
  $H_{i,i+1}$ and $H_{L,1}$ requires $2 \le L$.
* **Counterexample** (`Papers/arxiv_2307_11511/Hamiltonian.lean`,
  `hamExpl_paper_erratum_counterexample`): At $L = 2$, $\gamma = \pi / 8$, and twists
  $\phi_1 = \phi_2 = 0$, we have $\xi(\pi/8, 0) = -2\sqrt{2} \neq 0, 1$ and
  $$\mathbbm{t}^{-1}(0)\,\mathbbm{t}'(0) \neq \sum_{i=1}^{1} H_{i,i+1} + \mathbb{K}_2^{-1} H_{2,1} \mathbb{K}_2.$$
* **Repaired statements** (`Papers/arxiv_2307_11511/Hamiltonian.lean`,
  `inv_transferMat_zero_mul_deriv`, `hamMat_eq_explicit`): For `2 ≤ L` and `xi γ 0 ≠ 0`,
  `(transferMat γ φ₁ φ₂ L 0)⁻¹ * matDeriv (transferMat γ φ₁ φ₂ L) 0 = (xi γ 0)⁻¹ • hamExplicitSum γ φ₁ φ₂ L`,
  giving `hamMat γ φ₁ φ₂ L = (sinh (2 * I * γ) / xi γ 0) • hamExplicitSum γ φ₁ φ₂ L + ...`.

### 2. Length Restriction $2 \le L$ Required for the Bethe Energy Formula `\eqref{Energy}`

* **Compiled source location**: `Paper.tex`, Section 2.4, Eq. `\eqref{Energy}` (line 483):
  $$E = \sum_{k=1}^{m_1} \epsilon_0(u_k^{[1]}) = -\sum_{k=1}^{m_1} \frac{2\sinh^2(2i\gamma)}{\cosh(2u_k^{[1]}) - \cosh(2i\gamma)}.$$
* **Discrepancy**: In `\eqref{TQtwist}`, the middle and bottom vacuum prefactors contain
  $(4\sinh(u - 4i\gamma)\sinh u)^L$ and $(4\sinh(u - 2i\gamma)\sinh u)^L$. Their first
  derivatives at $u = 0$ vanish for $2 \le L$, leaving only the top term to contribute to the
  logarithmic derivative in `\eqref{eq:Hamil}`. At $L = 1$, however, those first derivatives at
  $u = 0$ are nonzero, shifting the Hamiltonian eigenvalue even on valid eigenstates solving the
  nested Bethe ansatz equations.
* **Counterexample** (`Papers/arxiv_2307_11511/BetheAsymptotics.lean` and `Hamiltonian.lean`,
  `transferEigval_energy_L1_counterexample`, `L1_vacuum_counterexample_bridge`,
  `transferMat_L1_vacuum_eigenvector`, `hamMat_L1_vacuum_eigenvalue`): At $L = 1$,
  $\gamma = \pi / 6$, twists $\phi_1 = \phi_2 = 0$, and $m_1 = m_2 = 0$, the physical
  pseudo-vacuum vector $v_0 = e_0 \neq 0$ is a simultaneous eigenvector of `h1Chain 1`,
  `h2Chain 1`, `transferMat γ 0 0 1 u` (matching `transferEigval γ 0 0 1 Fin.elim0 Fin.elim0 u`,
  where `SatisfiesTwistedBAE` holds vacuously), and `hamMat γ 0 0 1` with exact energy
  $E = -5 \neq 0 = \sum_{k=1}^0 \epsilon_0(u_k^{[1]})$.
* **Repaired statement** (`Papers/arxiv_2307_11511/BetheAsymptotics.lean`,
  `transferEigval_energy_of_two_le`): Proves `\eqref{Energy}` for `2 ≤ L` (whenever `xi γ 0 ≠ 0` and
  the Bethe-factor denominators do not vanish at $u = 0$).

### 3. Sign Error in the Zero-Twist Analytic Continuation of `\eqref{Pure_Dis}` and Eq. `\eqref{true_C}`

* **Compiled source location**: `Paper.tex`, Section 5, displayed equation at line 1054 and Eq.
  `\eqref{true_C}` (line 1058), continuing Eq. `\eqref{Pure_Dis}` (line 1049):
  $$X_{\mathrm{eff}} = -\frac{4}{12} + \frac{1}{\kappa - 2}, \qquad c = 4 - \frac{12}{\kappa - 2} = 2\left(2 - \frac{6}{\kappa - 2}\right).$$
* **Discrepancy**: In Eq. `\eqref{Pure_Dis}`,
  $$X_{\mathrm{eff}} = X_{\mathrm{eff}}^{\mathrm{Com}}(h_1, h_2, \phi_1, \phi_2) - \frac{\left(h_1 + 1 - \kappa\frac{\phi_1}{2\pi}\right)^2}{2(\kappa - 2)} - \frac{\left(h_2 + 1 - \kappa\frac{\phi_2}{2\pi}\right)^2}{2(\kappa - 2)}$$
  (evaluated in the text at $\phi_1 = \pi$ and analytically continued to zero twists
  $\phi_1 = \phi_2 = 0$). Setting $h_1 = h_2 = 0$ and $\phi_1 = \phi_2 = 0$ yields
  $X_{\mathrm{eff}}^{\mathrm{Com}}(0, 0, 0, 0) = -4/12$ and two identical subtracted terms
  $-1/(2(\kappa - 2))$, giving
  $$X_{\mathrm{eff}} = -\frac{4}{12} - \frac{1}{\kappa - 2}, \qquad c = -12 X_{\mathrm{eff}} = 4 + \frac{12}{\kappa - 2} = 2\left(2 + \frac{6}{\kappa - 2}\right).$$
  The positive sign also aligns with the paper's subsequent remark at line 1061 comparing $c$ to
  two copies of the $SL(2,\mathbb{R})/U(1)$ black-hole CFT central charge $2 + 6/(\kappa - 2)$.
* **Counterexample** (`Papers/arxiv_2307_11511/ScalingSpectrum.lean`,
  `trueC_paper_erratum_counterexample`): For $\gamma = \pi / 8 \in (0, \pi / 4)$ (where
  $\kappa = \pi / \gamma = 8$), `pureDiscreteXEff (Real.pi / 8) 0 0 0 0 ≠ -4 / 12 + 1 / (8 - 2)`
  and `-12 * pureDiscreteXEff (Real.pi / 8) 0 0 0 0 ≠ 4 - 12 / (8 - 2)`.
* **Repaired statement** (`Papers/arxiv_2307_11511/ScalingSpectrum.lean`,
  `pureDiscrete_analyticContinuation_zeroTwist`): For every $\gamma \in (0, \pi / 4)$,
  `pureDiscreteXEff γ 0 0 0 0 = -4 / 12 - 1 / (compactKappa γ - 2)` and
  `-12 * pureDiscreteXEff γ 0 0 0 0 = 4 + 12 / (compactKappa γ - 2) = 2 * (2 + 6 / (compactKappa γ - 2))`.
