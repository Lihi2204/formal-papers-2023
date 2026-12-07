# Singular Layer Physics-Informed Neural Network Method for Convection-Dominated Boundary Layer Problems in Two Dimensions (`arXiv:2312.03295`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Compatibility Order Reference in Lemma 4.2 / Lemma 6.3 (`a_{0,q}` Boundedness Lemma)

- **Source location (`arXiv:2312.03295`)**: Lemma 4.2 (`Elliptical_Domain.tex:99-101`) and Lemma 6.3 (`Appendix.tex:177-179`), citing `(6.12)` (`Appendix.tex:117`, with proof at `Appendix.tex:180-252`).
- **Note**: Both compiled statements assert that if `q ≤ 1` or the compatibility conditions `(6.12)` hold for `2 + 3n ≥ q - 2 ≥ 0`, then `a_{0,q}(τ)` is bounded for `τ ∈ [π, 2π]`. However, equation `(6.12)` (`Appendix.tex:117`, matching `(4.11)` at `Elliptical_Domain.tex:89`) fixes compatibility order `2` (`0 ≤ 2p_1 + p_2 ≤ 2`) rather than the `n`-th order compatibility condition `0 ≤ 2p_1 + p_2 ≤ 2 + 3n` used in the proof (`Appendix.tex:220, 228`, where vanishing up to weighted order `q - 2` is invoked).
- **Counterexample under literal fixed order-`2` reading**: For any ellipse semi-axes `A > 0` and `B > 0`, the smooth forcing `f(x, y) = y⁴` (`ContDiff ℝ ⊤ f`) satisfies fixed order-`2` compatibility `(6.12)` at `(±A, 0)` (`SatisfiesCompatibility A 2 f`). Taking `q = 6` and `n = 1` (so `2 + 3n = 5 ≥ q - 2 = 4 ≥ 0`), the coefficient `a(τ) = (sin τ)⁻⁶ v⁰(τ) = (2 / 5) B⁵ / sin τ` belongs to `a_{0,6}` (`IsCorrectorCoeff (boundaryTrace A B f) 6 a`) yet is unbounded on `(π, 2π)`. This counterexample is formalized as `Papers.arxiv_2312_03295.isCorrectorCoeff_unbounded_of_order_two_compat` in `Papers/arxiv-2312.03295/Compatibility.lean`.
- **Formalization**: `Papers.arxiv_2312_03295.isCorrectorCoeff_bddOn_Ioo` assumes order-`M` compatibility (`SatisfiesCompatibility A M f`) with `q - 2 ≤ M`, and its corollary `Papers.arxiv_2312_03295.isCorrectorCoeff_bddOn_Ioo_of_compat_three` states the sharp order-`(2 + 3n)` hypothesis `SatisfiesCompatibility A (2 + 3 * n) f` for `2 + 3n ≥ q - 2 ≥ 0`. Because the main convergence theorems (`Theorem 3.1`, `Theorem 4.1`, and `Theorem 6.1`) only apply the lemma for `q ≤ 4` (where `q - 2 ≤ 2`), their fixed order-`2` compatibility hypotheses are unaffected.

## Source & Attribution

- **Title**: *Singular Layer Physics-Informed Neural Network Method for Convection-Dominated Boundary Layer Problems in Two Dimensions*
- **Author(s)**: Gung-Min Gie, Youngjoon Hong, Chang-Yeol Jung, Dongseok Lee
- **Copyright**: Copyright © 2023 Gung-Min Gie, Youngjoon Hong, Chang-Yeol Jung, Dongseok Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03295 (`arXiv:2312.03295v2`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of every compiled theorem and lemma in
`arXiv:2312.03295` (`main.tex` and its active `\input` files
`abstract.tex`, `introduction.tex`, `Channel_Domain.tex`, `Circular_Domain.tex`,
`Elliptical_Domain.tex`, `conclusion.tex`, and `Appendix.tex`), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `TauCeti`
Sobolev and PDE carriers (`TauCeti.W1p`, `TauCeti.W1p0`, `TauCeti.PDE.IsWeakSolutionDirichlet`),
with one compatibility-order reference discrepancy in the `a_{0,q}` boundedness lemma repaired and
documented in `## Formalization Notes`.

All analytical results for the time-independent linear singularly perturbed convection-diffusion
equation `L_ε u^ε := -ε Δu^ε - u^ε_y = f` are proved with concrete, non-vacuous benchmark
instantiations:

- **Channel domain `Ω = (0, 1)²` (Section 2, `Channel_Domain.tex`)**: weak `H¹_{per,0}((0, 1)²)`
  formulation, outer limit solution `u⁰`, boundary-layer corrector `φ⁰`, Theorem 2.1 giving
  `‖u^ε - (u⁰ + φ⁰)‖_{L²} + √ε ‖u^ε - (u⁰ + φ⁰)‖_{H¹} ≤ κ ε`, the SL-PINN ansatz (2.8),
  exact stiff-term cancellation (2.10), and Figure 2.1 benchmark non-vacuity (`f(x, y) = sin(2πx)`).
- **Circular domain `Ω = {x² + y² < 1}` (Section 3, `Circular_Domain.tex`)**: boundary-fitted polar
  coordinates, PDE transformation `L_ε u = P_ε(u ∘ Φ)`, branch-cut-free globally `C²` Cartesian
  cut-off corrector `φ̄⁰`, Theorem 3.1 giving
  `‖u^ε - (u⁰ + φ̄⁰)‖_{L²} + √ε ‖u^ε - (u⁰ + φ̄⁰)‖_{H¹} ≤ κ √ε`, the circular SL-PINN ansatz
  (3.9) and regularizer (3.11), and Figure 3.1 benchmark non-vacuity (`f(x, y) = (1 - x²)²`).
- **Elliptical domain `Ω = {x²/A² + y²/B² < 1}` with `A = a cosh R`, `B = a sinh R` (Section 4,
  `Elliptical_Domain.tex`, and `Appendix.tex`)**: boundary-fitted elliptic coordinates, Lemma 6.1
  (`Appendix.tex:102-112`), uniform `Lᵖ(D)` corrector derivative bounds in Lemma 4.1 / Lemma 6.2
  (`Elliptical_Domain.tex:91-98`, `Appendix.tex:120-171`), corrector coefficient boundedness for
  `a_{0,q}(τ)` in Lemma 4.2 / Lemma 6.3 (`Elliptical_Domain.tex:99-101`, `Appendix.tex:177-252`,
  repairing the order-`2` vs. order-`(2 + 3n)` reference mismatch with counterexample
  `isCorrectorCoeff_unbounded_of_order_two_compat`; see `## Formalization Notes`), Lemma 6.4
  (`Appendix.tex:255-325`), Theorem 4.1 / Theorem 6.1 (`Elliptical_Domain.tex:102-108`,
  `Appendix.tex:327-380`), the elliptical SL-PINN ansatz (4.13) and regularizer (4.15), and
  Figure 4.1 benchmark non-vacuity at `(A, B) = (4, 1)` with `f(x, y) = (1 - (x / A)²)² / B`.

Scope boundary: the formalization covers the time-independent linear boundary-layer theory
(Sections 2.1, 3.1, 4.1, and Section 6), the corresponding SL-PINN ansatzes and boundary-vanishing
properties, the exact channel residual identity (2.10), and the Figures 2.1, 3.1, and 4.1
benchmark instantiations. The numerical-simulation extensions without formal theorem or lemma
statements — Sections 3.3 (time-dependent circular simulations), 3.4 (nonlinear circular
simulations), and 4.3 (vertical-major-axis `A < B` elliptical simulations) — together with the
expanded SL-PINN residual-loss algebra formulas, heuristic Monte Carlo `L¹`-loss approximations
((3.16)--(3.19), (4.20)--(4.23)), empirical neural-network training runs, discretization plots
(Figures 2.1--4.4), and relative error benchmark tables (Table 1) are outside the formalized scope.

## Module Map

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| `Papers.arxiv_2312_03295.Defs` | 2D Euclidean helpers, partial derivatives, `L_ε`, weak `H¹₀(Ω)` formulation, domains, `u⁰`, `v⁰`, compatibility conditions, cut-offs, `φ⁰`/`φ̄⁰`, `IsCorrectorCoeff`, transformed operators | (1.1), (2.1), (3.1), (4.1), `Appendix.tex` |
| `Papers.arxiv_2312_03295.EnergyMethod` | Weighted integration by parts in `H¹₀(Ω)`, Lax--Milgram existence/uniqueness, master weighted energy estimate | Energy framework for Sections 3--4 & `Appendix.tex` |
| `Papers.arxiv_2312_03295.ChannelSpace` | Periodic-in-`x` channel space `H¹_{per,0}((0, 1)²)`, Poincaré inequality, integration by parts, Lax--Milgram, weighted energy lower bound | Section 2 (`Channel_Domain.tex:18-66`) |
| `Papers.arxiv_2312_03295.ChannelDomain` | `channelLimitSol`, `channelCorrector`, `conver_thm_channel`, `SatisfiesChannelCompat`, `channelSLPINN`, `channelSLPINN_residual_eq`, `channelTestForcing_converges` | Theorem 2.1, (2.8), (2.10), Figure 2.1 |
| `Papers.arxiv_2312_03295.PolarCoordinates` | Polar boundary-fitted map, Jacobian, `L²` change of variables, `convectionDiffOp_polarMap`, smooth inverse coordinates outside `{0}` | `Circular_Domain.tex:29-43` |
| `Papers.arxiv_2312_03295.EllipticCoordinates` | Elliptic boundary-fitted map, Jacobian bounds, `L²` change of variables, `convectionDiffOp_ellipticMap`, smooth inverse coordinates outside the focal segment | `Elliptical_Domain.tex:24-37`, `Appendix.tex:31-48` |
| `Papers.arxiv_2312_03295.Compatibility` | Taylor vanishing lemmas, `compatibility_lemma`, smooth `(cos τ, sin τ)` extension of `v⁰`, `isCorrectorCoeff_bddOn_Ioo`, `isCorrectorCoeff_bddOn_Ioo_of_compat_three`, `isCorrectorCoeff_unbounded_of_order_two_compat` | Lemma 6.1 (`Appendix.tex:102-112`), Lemma 4.2 (`Elliptical_Domain.tex:99-101`), Lemma 6.3 (`Appendix.tex:177-252`; `## Formalization Notes`) |
| `Papers.arxiv_2312_03295.LimitSolRegularity` | Continuity on `Ω̄`, `C²` interior regularity, boundary traces, `-u⁰_y = f`, uniform and `L²(Ω)` bounds on `∇u⁰` and `Δu⁰` | Outer limit equation & solution (`Appendix.tex:18-30, 96-101`) |
| `Papers.arxiv_2312_03295.CorrectorEstimates` | `exists_isCutoff`, closure of `IsCorrectorCoeff`, inductive derivative formula, `exp_layer_integral_le`, `corrector_estimate`, `corrector_estimate_sSup`, `corrector_estimate_of_compat` | Lemma 4.1 (`Elliptical_Domain.tex:91-98`), Lemma 6.2 (`Appendix.tex:120-171`) |
| `Papers.arxiv_2312_03295.CorrectorResidual` | `corrector_cosh_diff_partialEta_L2`, `corrector_partialTau_L2`, `corrector_diff_ellipticOp_L2`, `cutoffCorrector_ellipticOp_L2`, `cutoffCorrector_polarOp_L2` | Lemma 6.4 (`Appendix.tex:255-325`) |
| `Papers.arxiv_2312_03295.CorrectorGluing` | `C²` half-plane gluing across `{y = 0}`, order-2 vanishing transfer, `L²` gradient/Laplacian bounds, `convectionDiffOp_add` | Gluing and regularity bridge for `CircularDomain` and `EllipticalDomain` |
| `Papers.arxiv_2312_03295.CircularDomain` | `circleCutoffCorrector`, `circleApprox_residual_bound`, `conver_thm_circle`, `circleRegularizer`, `circleSLPINN`, `circleSLPINN_bdry`, `circleTestForcing_converges` | Theorem 3.1, (3.9), (3.11), Figure 3.1 |
| `Papers.arxiv_2312_03295.EllipticalDomain` | `ellipseCutoffCorrector`, `ellipseApprox_residual_bound`, `conver_thm_ellipse`, `ellipseRegularizer`, `ellipseSLPINN`, `ellipseSLPINN_bdry`, `ellipseFig6_params_converges` | Theorem 4.1, Theorem 6.1 (`Appendix.tex:327-380`), (4.13), Figure 4.1 |

## Verification

Build and audit under standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2312_03295'
lake exe axioms --module 'Papers.arxiv_2312_03295'
```
