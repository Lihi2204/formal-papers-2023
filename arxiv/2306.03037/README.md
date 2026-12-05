# Reconstruction of Shear Force in Atomic Force Microscopy (`arXiv:2306.03037v1`)

## Formalization Notes

1. **Tip-moment coupling exponent (`C_θ²` vs. `C_θ`) in the sensitivity problem, input-output identity, and Fréchet gradient (`arXiv:2306.03037v1`, Section 4, Section 5 eqs. (23), (26)–(27), and Theorem 3, eq. (28))**
   - **Note**: In the direct problem (eq. (3) and Section 2), the bending moment at `x = ℓ` is `M(t) = (2 h cos θ / π) g(t) = C_θ g(t)`, where `C_θ² = ((2 h cos θ) / π)²` is defined in eq. (12). By linearity, the sensitivity increment `δu = u₁ - u₂` satisfies `δM(t) = M₁(t) - M₂(t) = C_θ δg(t)`. In Section 4 (following eq. (18)), the source writes `δM(t) = C_θ² δg(t)`, and this extra power propagates through the boundary integration-by-parts identity (eq. (21)) into eq. (23), eq. (26), eq. (27), and Theorem 3 (eq. (28)), yielding `φ(ℓ, t) + C_θ² φ_x(ℓ, t)` instead of `φ(ℓ, t) + C_θ φ_x(ℓ, t)`.
   - **Lean counterexample**: `Papers.arxiv_2306_03037.adjoint_formula_cThetaSq_counterexample` in `Papers/arxiv_2306_03037/AdjointCounterexample.lean` exhibits concrete inhabited forward and backward adjoint trajectories (`δu = (galerkinForwardSolver afmBenchmarkBeam).solve unitRampShearForce` and `φ = galerkinAdjointSolution` with terminal load `p = galerkinAdjointLoad`) on the Section 6.3 benchmark cantilever beam `afmBenchmarkBeam` (`ℓ = 1`, `T = 1`, `h = 0.2`, `θ = π / 36`, where `0 < C_θ < 1` so `C_θ ≠ C_θ²`) and the non-zero ramp variation `δg(t) = t` (`unitRampShearForce`), proving that
     `∫_0^1 p(t) δu(1, t) dt ≠ ∫_0^1 (φ(1, t) + C_θ² φ_x(1, t)) δg(t) dt`.
   - **Formalized statement**: With `δM(t) = C_θ δg(t)` where `C_θ = (2 h cos θ) / π`, the input-output identities (eqs. (23) and (26)) and the `L²(0, T)` Fréchet gradient in Theorem 3 (eq. (28)) hold with linear coupling `C_θ`:
     `∇J(g)(t) = φ(ℓ, t) + C_θ φ_x(ℓ, t)`
     (formalized in `Papers.arxiv_2306_03037.AdjointBeamSolution.adjoint_duality`, `Papers.arxiv_2306_03037.adjoint_input_output_identity`, `Papers.arxiv_2306_03037.adjoint_input_output_identity_residual`, and `Papers.arxiv_2306_03037.ForwardBeamSolver.theorem3_frechet_gradient`).

2. **Clamped-free boundary conditions in `𝒱²(0, ℓ)` (Section 3)**
   - **Note**: In the opening paragraph of Section 3, the source writes `𝒱²(0, ℓ) := {v ∈ H²(0, ℓ) : v(0) = v(ℓ) = 0}`, whereas the cantilever boundary conditions in eq. (3) and the auxiliary trace inequalities in eq. (13) (`u²(ℓ, t) ≤ (ℓ³/3) ∫_0^ℓ u_xx² dx` and `u_x²(ℓ, t) ≤ ℓ ∫_0^ℓ u_xx² dx`) require the clamped-free conditions `v(0) = v'(0) = 0` (fixing `v(ℓ) = 0` would force the measured tip displacement `u(ℓ, t)` to vanish).
   - **Formalized statement**: In `Papers/arxiv_2306_03037/Model.lean`, `V2Beam` enforces the clamped-free boundary conditions `v(0) = v'(0) = 0`, matching eq. (3) and eq. (13).

3. **Sign convention for the tip bending moment `M(t)` (Section 2)**
   - **Note**: In the opening paragraph of Section 2, the source prose writes `M(t) := -2 h cos θ g(t) / π`, whereas the Abstract, Figure 1, the subsequent paragraph of Section 2 (`M(t) := (2 h cos θ g(t)) / π`), and the energy balance and estimates in Section 3 use the positive sign `M(t) = (2 h cos θ / π) g(t)`.
   - **Formalized statement**: In `Papers/arxiv_2306_03037/Model.lean`, `CantileverBeam.tipMomentCoeff` uses the positive coupling `C_θ = 2 h cos θ / π`, consistent with the Abstract, Figure 1, Section 2, and Section 3.

## Source & Attribution

- **Title**: *Reconstruction of shear force in Atomic Force Microscopy from measured displacement of the cone-shaped cantilever tip*
- **Author(s)**: Alemdar Hasanov, Onur Baysal, Alexandre Kawano
- **Copyright**: Copyright © 2023 Alemdar Hasanov, Onur Baysal, Alexandre Kawano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.03037 (`arXiv:2306.03037v1`); arXiv math-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies the mathematical theory of `arXiv:2306.03037v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Model & Functional Framework (Sections 2–3)**: Canonical Sobolev spaces (`H¹(0, T)`, `H¹₀(0, T)`, `H²(0, ℓ)`, clamped-free space `𝒱²(0, ℓ)`), physical beam hypotheses (eq. (5)), admissible shear force set (eq. (6)), stability constants (eq. (12)), auxiliary boundary trace inequalities (eq. (13)), weak forward trajectory structure `WeakBeamSolution` (eq. (3)) and linear forward operator `ForwardBeamSolver` on any closed spatial test subspace `V ≤ 𝒱²(0, ℓ)` (encompassing both the full energy space `V = ⊤` referenced from literature in Section 3 and Galerkin subspaces), and the proved energy balance identity (`WeakBeamSolution.energy_identity`).
- **A Priori Estimates (Section 3)**: Main integral inequality (eq. (14)), Grönwall–Bellman exponential bending bound (eq. (15)), Theorem 1 (eq. (11), including the `L²(0, T; L²(0, ℓ))` velocity bound `WeakBeamSolution.apriori_vel_L2_bound` and supplementary pointwise-in-time bound `WeakBeamSolution.apriori_vel_sup_bound`), and Corollary 1 (eq. (16)), proved unconditionally for all `T > 0` (alongside supplementary `T`-scaled small-horizon estimates).
- **Inverse Problem Analysis (Section 4)**: Neumann-to-Dirichlet operator `Ψ : H¹₀(0, T) →L[ℝ] L²(0, T)` (eq. (7)), Lemma 1 compactness via Rellich–Kondrachov, Lemma 2 Lipschitz continuity (eq. (17), proved unconditionally for all `T > 0`), Tikhonov least-squares functional (eq. (9)), and Theorem 2 existence of a quasi-solution (eq. (10)).
- **Adjoint Problem & Fréchet Gradient (Section 5)**: Backward adjoint problem (eqs. (22) and (25)) via `AdjointBeamSolution` on any closed subspace `V ≤ 𝒱²(0, ℓ)`, boundary Lagrange–Green reduction (eq. (21)), proved input-output duality identity (eqs. (23) and (26)), Theorem 3 Fréchet differentiability and gradient formula (eq. (28)), and a constructive inhabited counterexample refuting the paper's `C_θ²` vs. `C_θ` slip.
- **Galerkin Discretization, Line Search & Benchmark Parameters (Section 6)**: Semi-discrete cubic Hermite Galerkin solver (eq. (29), Section 6.1) on `V_h = span {ψ₀} ≤ 𝒱²(0, ℓ)` via the `2 × 2` state-space matrix exponential (`galerkinWeakSolution`, `galerkinForwardSolver`), exact quadratic expansion and optimal step size `α_* = ‖∇J(g)‖² / ‖Ψ p‖²` for the Conjugate Gradient Algorithm in Section 6.2, and the Section 6.3 physical benchmark instantiation (`afmBenchmarkBeam`, `unitRampShearForce`) together with an inhabited backward adjoint trajectory `galerkinAdjointSolution`.

## Module Map

| Source Location (`arXiv:2306.03037v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2 (eqs. (5)–(6)), Sec. 3 (eqs. (12)–(13)) | `Papers/arxiv_2306_03037/Model.lean` | `CantileverBeam`, `H1Time`, `H1ZeroTime`, `admissibleForces`, `H2Space`, `V2Beam`, `V2Beam.tipDisp_sq_le`, `V2Beam.tipSlope_sq_le`, `H1ZeroTime.eval_sq_le`, `constC0Sq`–`constC3Sq`, `lipschitzConstL0` |
| Sec. 2–3 (eq. (3), energy balance), Sec. 6.3 | `Papers/arxiv_2306_03037/WeakSolution.lean` | `WeakBeamSolution`, `WeakBeamSolution.energy_identity`, `WeakBeamSolution.tipVel_sq_ae_le`, `ForwardBeamSolver`, `zeroWeakBeamSolution`, `afmBenchmarkBeam`, `unitRampShearForce` |
| Sec. 3 (eqs. (14)–(15)) | `Papers/arxiv_2306_03037/AprioriEstimates.lean` | `WeakBeamSolution.boundary_power_le`, `WeakBeamSolution.energy_eps_bound`, `WeakBeamSolution.main_integral_inequality`, `WeakBeamSolution.gronwall_bending_bound` |
| Sec. 3, Theorem 1 (eq. (11)), Corollary 1 (eq. (16)) | `Papers/arxiv_2306_03037/EnergyBounds.lean` | `WeakBeamSolution.apriori_bending_sup_bound`, `WeakBeamSolution.apriori_bending_L2_bound`, `WeakBeamSolution.apriori_vel_L2_bound`, `WeakBeamSolution.apriori_vel_sup_bound`, `WeakBeamSolution.apriori_bendRate_L2_bound`, `WeakBeamSolution.theorem1_apriori_estimates`, `WeakBeamSolution.corollary1_tipDisp_L2_bound`, `WeakBeamSolution.corollary1_tipDisp_H1_bound` |
| Sec. 4 (Lemma 1, Lemma 2, eq. (17), Theorem 2), Sec. 6.2 | `Papers/arxiv_2306_03037/InverseProblem.lean` | `ForwardBeamSolver.neumannToDirichlet`, `ForwardBeamSolver.isCompactOperator_neumannToDirichlet`, `ForwardBeamSolver.lipschitz_neumannToDirichlet`, `ForwardBeamSolver.tikhonovFunctional`, `ForwardBeamSolver.IsQuasiSolution`, `ForwardBeamSolver.exists_quasiSolution`, `ForwardBeamSolver.exact_lineSearch_minimizer` |
| Sec. 5 (eqs. (20)–(28), Theorem 3) | `Papers/arxiv_2306_03037/FrechetGradient.lean` | `AdjointBeamSolution`, `adjoint_boundary_pointwise`, `AdjointBeamSolution.adjoint_duality`, `adjoint_input_output_identity`, `ForwardBeamSolver.hasFDerivAt_tikhonovFunctional`, `ForwardBeamSolver.theorem3_frechet_gradient` |
| Sec. 6.1 (eq. (29)) | `Papers/arxiv_2306_03037/GalerkinBeam.lean` | `galerkinShape`, `galerkinModeSubmodule`, `galerkinMass`, `galerkinDamping`, `galerkinStiffness`, `galerkinWeakSolution`, `galerkinForwardSolver` |
| Sec. 5 (eqs. (22), (23), (28)), Sec. 6.3 | `Papers/arxiv_2306_03037/AdjointCounterexample.lean` | `galerkinAdjointLoad`, `galerkinAdjointSolution`, `adjoint_formula_cThetaSq_counterexample` |
| Root re-export | `Papers/arxiv_2306_03037.lean` | Re-exports all modules in `Papers.arxiv_2306_03037` |
