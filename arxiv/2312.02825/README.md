# Energy-Consistent Integration of Mechanical Systems Based on Livens Principle

Lean 4 formalization of *Energy-consistent integration of mechanical systems based on Livens principle* by Philipp L. Kinon and Peter Betsch (`arXiv:2312.02825v1`).

## Formalization Notes

Reference: Philipp L. Kinon and Peter Betsch, *Energy-consistent integration of mechanical systems based on Livens principle*, `arXiv:2312.02825v1`.

None.

## Source & Attribution

- **Title**: *Energy-consistent integration of mechanical systems based on Livens principle*
- **Author(s)**: Philipp L. Kinon, Peter Betsch
- **Copyright**: Copyright © 2023 Philipp L. Kinon, Peter Betsch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02825 (`arXiv:2312.02825v1`); DOI: https://doi.org/10.1007/s11044-024-10001-9; Multibody Syst Dyn 63, 303-340 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, variational principle, Euler–Lagrange system, continuous and discrete energy conservation law, equivalence theorem, counterexample, and benchmark mechanical system in Sections 2–6 of `arXiv:2312.02825v1` is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 6 also presents empirical Newton–Raphson solver runs and floating-point trajectory plots alongside the analytical benchmark definitions, conservation properties, and simulation parameters formalized in `Examples.lean`.

## Module Structure

- `Papers/arxiv_2312_02825.lean` — Top-level module importing all formalized sections of `arXiv:2312.02825v1`.
- `Papers/arxiv_2312_02825/MechanicalSystems.lean` — Section 2: kinetic energy $T(\mathbf{q}, \mathbf{v})$, mechanical Lagrangian $L(\mathbf{q}, \mathbf{v}) = T(\mathbf{q}, \mathbf{v}) - V(\mathbf{q})$, total energy $E_{\mathrm{tot}}$, fiber derivative, Legendre transformation, mechanical Hamiltonian $H(\mathbf{q}, \mathbf{p})$, canonical Hamiltonian equations, and configuration-gradient identities for invertible mass operators.
- `Papers/arxiv_2312_02825/LivensPrinciple.lean` — Section 3: augmented Livens action functional $S(\mathbf{q}, \mathbf{v}, \mathbf{p})$, first-variation characterization, Livens Euler–Lagrange equations, generalized energy function $E(\mathbf{q}, \mathbf{v}, \mathbf{p})$, alternative generalized-energy formulation, continuous conservation of generalized energy, and equivalences with Lagrangian and Hamiltonian dynamics.
- `Papers/arxiv_2312_02825/ConstrainedLivens.lean` — Section 4: holonomic constraints $\mathbf{g}(\mathbf{q}) = \mathbf{0}$, constrained configuration set, augmented constrained Livens functional and Euler–Lagrange equations (in Hilbert-space adjoint and finite-constraint-sum forms), hidden velocity constraints $\mathrm{D}\mathbf{g}(\mathbf{q})\mathbf{v} = \mathbf{0}$, and conservation of generalized energy in the constrained setting.
- `Papers/arxiv_2312_02825/EnergyConsistentIntegrator.lean` — Section 5: Gonzalez discrete-gradient Livens time-stepping scheme, separable mechanical kinetic-minus-potential specialization, discrete generalized energy function and its exact step-by-step conservation, comparison of discrete and continuous fiber derivatives (preservation for constant mass operators and counterexample for configuration-dependent mass operators), and discrete total energy comparison.
- `Papers/arxiv_2312_02825/Examples.lean` — Section 6: analytical definitions, mass-operator self-adjointness and singularity/invertibility characterizations, exact gradients, and discrete conservation theorems for (i) the three-coordinate redundant mass-spring system with singular constant mass matrix and (ii) the three-dimensional nonlinear spring pendulum in spherical coordinates with configuration-dependent mass matrix.
- `PaperLib/NumericalAnalysis/TimeIntegration/GonzalezDiscreteGradient.lean` — General Hilbert-space library for Riesz gradients, Gonzalez discrete gradients, directionality, quadratic-form exactness, Lipschitz midpoint consistency, and partitioned discrete gradients on product Hilbert spaces.
