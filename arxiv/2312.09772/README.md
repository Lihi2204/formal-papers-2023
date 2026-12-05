# Formalization of *The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization scheme for IVPs*

Lean 4 formalization of Alexander Rothkopf and Jan Nordström, *"The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization scheme for IVPs"* (`arXiv:2312.09772v1`, version `v1`).

## Formalization Notes

The following notes document precision refinements made when formalizing the compiled source `main.tex` (`arXiv:2312.09772v1`):

1. **Time-translation shift convention with fixed initial datum $t_i$** (Section 2, , lines 258–263; Section 3, , lines 277–282):
   - In the explicit 8-multiplier continuum action $\mathcal{E}_{\mathrm{IVP}}^\lambda$, the initial-time constraint term $\lambda_1(t_1(\gamma_i) - t_i)$ (`lam 0`) appears only on the forward branch. Consequently, shifting the dynamical time trajectories $(t_1, t_2) \mapsto (t_1 + c_t, t_2 + c_t)$ while keeping the prescribed datum $t_i$ fixed shifts $\mathcal{E}_{\mathrm{IVP}}^\lambda$ by $\lambda_1 c_t$ (`ivpLagrangeAction_time_shift_sub`) and yields $\lambda_1 \delta_{\gamma_i}$ on the right-hand side of the distributional Noether identity (`noether_distributional_identity`). Exact invariance holds unconditionally when $t_i$ is co-shifted (`ivpLagrangeAction_time_shift_with_init`), and stationarity with respect to uniform dynamical time shifts forces $\lambda_1 = 0$ (`lam_zero_eq_zero_of_stationary_time_shift`).
   - Similarly, in the discrete action $\mathds{E}_{\mathrm{IVP}}$, Nordström's SAT-regularized temporal derivative $\bar{\mathds{D}}^{\mathrm{R}}_t \mathbf{t}_{1,2}$ explicitly references $t_i$ at node $0$. Shifting $\mathbf{t}_{1,2} \mapsto \mathbf{t}_{1,2} + c_t$ with $t_i$ fixed produces node-$0$ SAT penalty differences unless $x_1[0] = x_2[0]$ and $(\bar{\mathds{D}}^{\mathrm{R}}_t \mathbf{t}_1)[0] = (\bar{\mathds{D}}^{\mathrm{R}}_t \mathbf{t}_2)[0]$ (`discreteIvpAction_time_shift_sub`, `discreteIvpAction_time_shift_sub_of_init_match`), whereas co-shifting $t_i \mapsto t_i + c_t$ preserves $\mathds{E}_{\mathrm{IVP}}$ identically (`discreteIvpAction_time_shift_with_init`).

2. **Physical-limit comparison of forward and backward modified Noether charges** (Section 2, , lines 265–269):
   - In the physical limit $t_1 = t_2 = t$, $x_1 = x_2 = x$, the forward and backward modified distributional Noether charges satisfy $Q_{t,1}^\lambda - Q_{t,2}^\lambda = \lambda_2 \delta_{\gamma_i}$ (`modifiedNoetherChargeDist_sub_physical`), so $Q_{t,1}^\lambda = Q_{t,2}^\lambda$ holds if and only if $\lambda_2 = 0$ (`modifiedNoetherChargeDist_sub_eq_zero_iff_of_physical`), consistent with the critical-point vanishing $\lambda_2 = 0$ (`initial_multipliers_eq_zero_of_physical_critical`, matching Section 3.1, line 320).

3. **Closed-form boundary residual in the discrete spatial geodesic equation** (Section 3.1, , lines 330–337):
   - Lines 330–334 observe numerically that $\Delta\mathbf{G}^x$ vanishes at all interior grid nodes (including the penultimate node $N_\gamma - 1$) while leaving the final-node correction undetermined. Theorem `discreteSpatialGeodesicResidual_eq_smul_discreteDirac_of_physical_critical` establishes the exact closed-form identity
     $$\Delta\mathbf{G}^x = \big((D\mathbf{x})_{N - 1} - \lambda_7 - \lambda_8 p_{N - 1}^{-1}\big)\mathfrak{d}_{N_\gamma}$$
     (`lam 6` for $\lambda_7$ and `lam 7` for $\lambda_8$), proving both vanishing at every node $k < N - 1$ (`discreteSpatialGeodesicResidual_apply_eq_zero_of_lt`) and the exact boundary value at `lastGridIdx N`.

## Source & Attribution

- **Title**: *The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization scheme for IVPs*
- **Author(s)**: Alexander Rothkopf, Jan Nordström
- **Copyright**: Copyright © 2023 Alexander Rothkopf, Jan Nordström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.09772 (`arXiv:2312.09772v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2312_09772.lean` and `Papers/arxiv_2312_09772/*.lean` live inside `namespace Papers.arxiv_2312_09772` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Continuum variational and distributional theory (Sections 1 and 2)**: formalizes the $(1+1)$d world-line boundary value action $\mathcal{E}_{\mathrm{BVP}}$, effective temporal metric $g_{00}(x) = c^2 + 2V(x)/m$, space-time translation symmetries, temporal Noether charge $Q_t = g_{00}(x)\dot t$, doubled-degree-of-freedom initial value action $\mathcal{E}_{\mathrm{IVP}}$, integration-by-parts boundary cancellation, physical-limit equivalence to the continuum geodesic equations, the explicit 8-multiplier action $\mathcal{E}_{\mathrm{IVP}}^\lambda$, central-relative coordinates $(t_+, x_+, t_-, x_-)$, 1D Schwartz distributional branch actions $\tilde E_{\mathrm{BVP}}^{(1,2)} \in \mathcal{D}'(\mathbb{R})$, modified distributional Noether charges $Q_{t,1}^\lambda$ and $Q_{t,2}^\lambda$, and distributional Noether conservation laws.
- **Discrete SBP variational theory and examples (Sections 3 and 4)**: formalizes the SAT-regularized discrete doubled-DOF action $\mathds{E}_{\mathrm{IVP}}$ for any diagonal-norm $\mathcal{F}$-exact function-space summation-by-parts (FSBP) operator exact on $\{1, \mathrm{id}\}$ on a closed grid, proves vanishing of all four initial Lagrange multipliers ($\lambda_1 = \lambda_2 = \lambda_3 = \lambda_4 = 0$), determines $\lambda_5 = -Q_t(t_i, \dot t_i, x_i)$, proves exact nodewise conservation of the modified discrete Noether charge $\mathbf{Q}_t$ at the continuum value, proves identical vanishing of the modified temporal geodesic residual $\Delta\mathbf{G}^t = 0$, establishes the closed-form boundary localization of the spatial geodesic residual $\Delta\mathbf{G}^x$, proves bijectivity of the constrained SBP saddle-point operator, and specializes to second-order `SBP21` ($N \ge 2$) and fourth-order `SBP42` ($N \ge 8$) operators for general potentials as well as the quartic ($V(x) = \kappa x^4$, $N_\gamma = 32$) and linear ($V(x) = \alpha x$) benchmark models. Floating-point numerical plots (Figure 1) are represented by these exact analytical critical-point theorems rather than numerical solver output.

## Module Map

- `Papers/arxiv_2312_09772.lean` — Root module re-exporting all submodules below.
- `Papers/arxiv_2312_09772/ContinuumWorldline.lean` — Continuum $(1+1)$d world-line BVP and doubled-DOF IVP actions, translation invariance, integration-by-parts variation, Euler–Lagrange equivalence, and free-particle witnesses (Section 1).
- `Papers/arxiv_2312_09772/DistributionalNoether.lean` — Explicit 8-multiplier action $\mathcal{E}_{\mathrm{IVP}}^\lambda$, time-shift identities, central-relative coordinates, and 1D Schwartz distributional Noether theory (Section 2).
- `Papers/arxiv_2312_09772/DiscreteVariational.lean` — SAT-regularized discrete BVP and 8-multiplier IVP actions, discrete time-shift identities, gradients, and algebraic stationarity equivalence (Section 3).
- `Papers/arxiv_2312_09772/DiscreteNoetherConservation.lean` — General-potential vanishing of initial multipliers, discrete Noether charge conservation, modified discrete geodesic residual identities, and constrained SBP saddle-point bijectivity (Sections 3 and 4).
- `Papers/arxiv_2312_09772/QuarticAndLinearExamples.lean` — Concrete instantiations on `SBP21` and `SBP42`, including the 32-node quartic potential benchmark and linear potential conservation theorems (Section 3.1).
- `PaperLib/NumericalAnalysis/SummationByParts/FiniteDifferenceSBP.lean` — Supporting uniform-grid finite-difference SBP operators (`SBP21`, `SBP42`), discrete Dirac boundary lifting, and SAT initial-value regularization.
