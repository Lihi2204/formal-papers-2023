# New Classical Integrable Systems from Generalized $T\bar{T}$-Deformations

Lean 4 formalization of the mathematical results in *New classical integrable systems from
generalized $T\bar{T}$-deformations* (`arXiv:2311.06369v1`, compiled from `main.tex`).

## Source & Attribution

- **Title**: *New classical integrable systems from generalized $T\bar{T}$-deformations*
- **Author(s)**: Benjamin Doyon, Friedrich Hübner, Takato Yoshimura
- **Copyright**: Copyright © 2023 Benjamin Doyon, Friedrich Hübner, Takato Yoshimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.06369 (`arXiv:2311.06369v1`); DOI: https://doi.org/10.1103/PhysRevLett.132.251602; Phys. Rev. Lett. 132, 251602 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable mathematical definition, identity, and theorem in the compiled manuscript
  `main.tex` (up to `\end{document}`) is formalized and proved
  unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s and zero custom axioms.
- The $N$-particle phase space $(\bm{x}, \bm{p})$ and asymptotic phase space $(\bm{y}, \bm{\theta})$
  are modeled on `EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)` equipped with
  `TauCeti.stdSymplecticForm`, `TauCeti.SymplecticForm.poissonBracket`,
  `TauCeti.CotangentSecondKindRelated`, and the free-particle kinetic Hamiltonian from
  `PaperLib.Dynamics.Hamiltonian.ActionAngle`.
- Non-theorem empirical simulation plots (Figure 2 numerical sampling data points) and open
  conjectures for future investigation in the Conclusions (higher-order hydrodynamic expansion
  and Fock-space quantization) are outside the scope of proved theorems. In the thermodynamics
  section (`main.tex`, lines 260–266), the graph-theoretic cluster-expansion derivation equating the
  interacting ($\psi \neq 0$) grand-canonical partition sum to the
  finite-volume TBA free-energy functional is deferred by the authors
  to a companion manuscript (`\cite{scb_long}`, *to appear*); here we formalize both
  `grandCanonicalPartitionFn` / `grandCanonicalFreeEnergyDensity` and `finiteVolumeFreeEnergyDensity`,
  prove their exact agreement in the free-particle case ($\psi = 0$), and prove existence,
  uniqueness, non-vacuity, and the $L \to \infty$ scaling limit of the TBA equations under
  standard Lean axioms.

## Module Overview

| Module | Source Reference (`main.tex`) | Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2311_06369.Defs` | Lines 200–305 | Phase space, canonical symplectic form, generating function $\Phi^{[\psi]}$, canonical coordinate equations, deformed Hamiltonian $H^{[\psi]}$, quasi-potentials $V^{[\psi]}$ and $V_a^{[\psi]}$, conserved charges $Q_a$, two-body and factorised scattering shifts, effective space metric factors $K_i$, generalized $T\bar{T}$-deformed kernels, grand-canonical partition function $Z_L$ and free-energy density $f_L$, finite/infinite-volume TBA operators, dressed momentum, and GHD operators. |
| `Papers.arxiv_2311_06369.SymplecticIntegrability` | Lines 200–228 (`\label{equ:generating_function}`, Statement (i)) | Canonical Poisson brackets $\{y_i, \theta_j\} = \delta_{ij}$, free Hamiltonian orbits, reflection-symmetry derivatives of $\Phi^{[\psi]}$, strong monotonicity and global symplectomorphism for $\partial_x\partial_\theta\psi \ge 0$, Poisson involution $\{Q_a, Q_b\} = 0$, and Vandermonde linear independence of $\mathrm{d}Q_1, \ldots, \mathrm{d}Q_N$. |
| `Papers.arxiv_2311_06369.ScatteringAndMicroscopic` | Lines 222–239 (Statements (ii)–(iii)) | Quantitative cluster decoupling and large-separation limit of quasi-potentials, elastic momentum conservation and factorised many-body scattering shifts $s_i^+ - s_i^- = \omega_i(\bm{\theta})$, constructive realization of arbitrary symmetric scattering shifts (including Lieb–Liniger), effective space metric derivative $\partial_{x_i} y_i = K_i$, two-body repulsive slowdown, and negative-shift three-root fold pair creation. |
| `Papers.arxiv_2311_06369.TTbarFlow` | Lines 241–258 (`\label{genTTbarsummary}`, Eq. 6) | Spatial derivative $\partial_x\psi^\lambda(x, \theta) = 2\lambda w(x, \theta)$, canonical flow generator, $\lambda$-flow Poisson equations for $\theta_i^\lambda$ and $H^{[\psi^\lambda]}$, and discrete bilinear current-density deformation identity. |
| `Papers.arxiv_2311_06369.Thermodynamics` | Lines 259–273 | Banach fixed-point existence and uniqueness for finite-volume and infinite-volume Maxwell–Boltzmann TBA pseudo-energies, confining joint non-vacuity witness with strictly negative free-energy density, $O(1/L)$ infinite-volume scaling limit of $\varepsilon_L$ and $f_L$, free-particle grand-canonical partition/free-energy identity, and dressed-momentum change-of-variables identity for $\rho_{\mathrm{phys}}(p) = n(\theta(p))/(2\pi)$. |
| `Papers.arxiv_2311_06369.Hydrodynamics` | Lines 274–325 | Weak empirical continuity equation, macroscopic velocity balance, approximate-identity limit for the GHD effective velocity operator, Banach fixed-point existence, uniqueness, and oddness of $v^{\mathrm{eff}}_{[\rho]}$, free-transport GHD solutions, total-density conservation, and the super-fermionic double-Gaussian initial state. |
