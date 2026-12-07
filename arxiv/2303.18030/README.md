# Exact Solutions for Submerged von Kármán Point Vortex Streets Cotravelling with a Wave on a Linear Shear Current (`arXiv:2303.18030v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Authors**: Jack S. Keeler, Darren G. Crowdy
- **Title**: *Exact solutions for submerged von Kármán point vortex streets cotravelling with a wave on a linear shear current*
- **Preprint**: [`arXiv:2303.18030v1`](https://arxiv.org/abs/2303.18030) (`physics.flu-dyn`, `math.CV`, 2023-03-31)
- **Source**: `multiple_vortices_submitted.tex`

## Overview & Scope

This formalization covers all analytical derivations, conformal-mapping constructions, algebraic reductions, asymptotic limits, and equilibrium families in `arXiv:2303.18030v1` under standard Lean axioms:

1. **Case 1 Schwarz-Function Formulation & Classical Vortex Streets** (`ClassicalStreets.lean`):
   - Generalized complex velocity `(4)` and far-field wave speed `U_f = Λ ω₀ / 2 - q` `(6)`.
   - Modified Schwarz potential streamfunction `ψ(z, z̄)` `(7)` and verification of the kinematic (`dψ = 0`, `(9)`) and dynamic (`u - i v = 0`, `(8)`) free-surface boundary conditions on `z̄ = S(z)`.
   - Single periodic vortex row potential `(10)` and velocity `(11)`, far-field limits `∓Γ/(2c)`, classical staggered von Kármán street circulation balance `Γ_u + Γ_l = 0` and speed `(Γ / 4π) tanh(λ/2)` `(14)`, and proof that non-degenerate staggered or inline von Kármán streets cannot exist in an unbounded simple shear current `(15)`–`(19)`.
2. **Conformal Map, Routh Desingularization & Conic Equilibrium Reduction** (`ConformalEquilibrium.lean`):
   - Holomorphicity and derivatives of `Z(ζ) = i [log ζ + A/(ζ - a) + B/(ζ - b)] + d` `(20)`, unit-circle Schwarz reflection `S̃(ζ) = Z̄(1/ζ)` `(21)`, far-field asymptotics as `ζ → 0`, and equivalence of the Case 1 velocity field with `(23)`.
   - Routh local Laurent expansion `(25)` at `ζ = 1/a` and `ζ = 1/b`, desingularized vortex velocities `S_a, S_b` `(27)`, reality of the vortex circulations `Γ_a, Γ_b` `(28)`–`(29)`, equivalence of `S_a = 0, S_b = 0` with the cleared equations `(30)` and the coupled bivariate conic system `(31)` with Appendix A coefficients `λ₁..λ₆, μ₁..μ₆`, and canonical vertical translation `d ∈ i ℝ` fixing `z_a = -π - i`.
3. **Degenerate Conic Structure, Parameter Limits & Solution Branches** (`ConicStructure.lean`, `LimitRefinements.lean`):
   - Hyperbolicity of both conics (`λ₁ = μ₂ = 0`, positive discriminants), quartic-to-cubic resultant degeneracy `μ₁ λ₂² - μ₃ λ₂ λ₃ = 0` `(32)`, and explicit cubic reduction in `B`.
   - Perpendicular and parallel asymptote geometry `(33)`, coalescence limit `a - b → 0` `(34)` (exact solution set `(A, B) = (0, 0)` or `a(A + B) = (a² - 1)²` for `(34)` and unconditional `(A, B) → (0, 0)` on every bounded branch of the full conic system `(31)`), near-wall limit `a, b → -1` `(35)` (`A · B → 0` on bounded branches and `A(a) → 0` / `B(b) → 0` when the companion amplitude is bounded and bounded away from zero), free-surface curve parametrization and boundary cusp criteria `Z'(±1) = 0`, exact closed-form symmetric staggered branch `b = -a`, and concrete non-vacuity witnesses for both inline and staggered equilibria.
4. **Large-Parameter Staggered Asymptotics & Discrepancy Counterexamples** (`LargeParameterLimit.lean`):
   - Asymptotic limits along `b = -a` as `a → +∞` `(38)`–`(49)`: coefficient rates, `A = -B ~ -2 a log a`, vertical shift `d ~ -i (1 + 3 log a)`, conformal map limit `Z(ζ) ~ i log(ζ a) - i`, horizontal vortex separation `π` with vanishing vertical aspect ratio `λ → 0`, and equal-sign circulations `Γ_a ~ Γ_b ~ -2π log a` (the subharmonic pairing limit to Crowdy & Nelson 2010).
   - Formal counterexample theorems verifying the five minor typographical discrepancies documented in `## Formalization Notes`.

Numerical root-finding plots (Figures 5–12) and the open question on general `$n$`-vortex configurations in Section 7 are descriptive/open remarks in the paper rather than formal theorems.

## Module Map

- [`Papers/arxiv_2303_18030/Defs.lean`](Papers/arxiv_2303_18030/Defs.lean): Core definitions (`schwarzVelocity`, `waveSpeed`, `case1Velocity`, `modifiedSchwarzPotential`, `singleVortexRowPotential`, `classicalStaggeredPotential`, `vortexConformalMap`, `discSchwarzFunction`, `discComplexVelocity`, `vortexCirculationA`, `vortexCirculationB`, `desingularizedVelA`, `desingularizedVelB`, `equilibriumEqA`, `equilibriumEqB`, `lambda1`–`lambda6`, `mu1`–`mu6`, `conicPoly1`, `conicPoly2`, `freeSurfaceX`, `freeSurfaceY`).
- [`Papers/arxiv_2303_18030/ClassicalStreets.lean`](Papers/arxiv_2303_18030/ClassicalStreets.lean): Sections 1–3 (`(1)`–`(19)`).
- [`Papers/arxiv_2303_18030/ConformalEquilibrium.lean`](Papers/arxiv_2303_18030/ConformalEquilibrium.lean): Section 4 (`(20)`–`(31)`), Appendix A, and full `a b > 0` / `a b < 0` vortex alignment.
- [`Papers/arxiv_2303_18030/ConicStructure.lean`](Papers/arxiv_2303_18030/ConicStructure.lean): Sections 5 and 6.1–6.2 (`(32)`–`(37)`).
- [`Papers/arxiv_2303_18030/LimitRefinements.lean`](Papers/arxiv_2303_18030/LimitRefinements.lean): Rigorous refinements of the Sections 5.1–5.2 coalescence and near-wall limits.
- [`Papers/arxiv_2303_18030/LargeParameterLimit.lean`](Papers/arxiv_2303_18030/LargeParameterLimit.lean): Section 6.3 (`(38)`–`(49)`) and source discrepancy counterexamples.

## Formalization Notes

### Source Typographical Discrepancies

In `multiple_vortices_submitted.tex` (`arXiv:2303.18030v1`), five minor typographical discrepancies appear in intermediate formulas and prose; all subsequent equations and main conclusions in the paper use the intended expressions:

1. **Sign of `B ζ / (1 - ζ b)` in Eq. `(24)` (Section 4, line 628)**:
   - **Printed**: In the pole-splitting rewrite of the complex velocity field at $\zeta = 1/a$, the final term is written as $+\frac{B\zeta}{1 - \zeta b}$.
   - **Correction**: Comparison with the preceding line (Eq. `(23)`, line 619, $-\frac{B\zeta}{1 - \zeta b}$) and the resulting constant term in $S_a$ (line 645, $+\frac{B}{b - a}$) shows the intended term is $-\frac{B\zeta}{1 - b\zeta}$.
   - **Formalization**: `discComplexVelocity_split_a` (`ConformalEquilibrium.lean`) uses `-(B : ℂ) * ζ / (1 - (b : ℂ) * ζ)`, with counterexample `line628_discComplexVelocity_split_a_counterexample` (`LargeParameterLimit.lean`).

2. **Denominator in `S_b` (Section 4, line 662, Eq. `(27b)`)**:
   - **Printed**: The second term of $S_b$ is written as $\frac{Ab}{1 - b^2}$, duplicating the denominator of the third term $\frac{Bb}{1 - b^2}$.
   - **Correction**: By symmetry with $S_a$ (line 644, which contains $\frac{Ba}{1 - ab}$) and the Laurent expansion of $\frac{A\zeta}{1 - a\zeta}$ at $\zeta = 1/b$, the second term is $\frac{Ab}{1 - ab}$. This corrected form is used in Eq. `(30b)` (line 670) and Appendix A.
   - **Formalization**: `desingularizedVelB` in `Papers/arxiv_2303_18030/Defs.lean` uses `A * b / (1 - a * b)`, verified by `tendsto_desingularizedVelB` (`ConformalEquilibrium.lean`) and disproved for the printed denominator by `erratum_line662_desingularizedVelB_counterexample` (`LargeParameterLimit.lean`).

3. **Asymptote slope ratio in the `(A, B)` plane (Section 5, line 830)**:
   - **Printed**: Following $\lambda_2 B + \lambda_3 A \sim 0$ and $\mu_3 B + \mu_1 A \sim 0$ (lines 827–828), line 830 writes $-\lambda_2/\lambda_3 = -\mu_3/\mu_1 \equiv (1 - b^2)/(a^2 - 1)$.
   - **Correction**: From Appendix A, $-\lambda_2/\lambda_3 = -\mu_3/\mu_1 = (1 - a^2)/(b^2 - 1)$, whereas $(1 - b^2)/(a^2 - 1) = -\lambda_3/\lambda_2 = -\mu_1/\mu_3$ is the reciprocal ratio (the gradient $dB/dA$ in the $(A, B)$ plane).
   - **Formalization**: `oblique_asymptote_ratio_eq` and `oblique_asymptote_slope_eq` (`ConicStructure.lean`), with counterexample `erratum_line830_asymptote_slope_counterexample` (`LargeParameterLimit.lean`).

4. **Sign of `a b` for staggered vortices (Section 6.2, line 967)**:
   - **Printed**: Line 967 states *"Staggered vortices require that $ab > 0$."*
   - **Correction**: Staggered vortices have one pole on the negative real axis ($a < -1$) and one on the positive real axis ($b > 1$), so $a b < 0$, matching Section 5 (line 848: *"For staggered vortices, $ab < 0$"*) and Figure 2(b) (`staggered_disc.eps`).
   - **Formalization**: `IsStaggeredParams` in `Papers/arxiv_2303_18030/Defs.lean` (`a < -1 ∧ 1 < b`), verified by `vortexPosB_canonicalShift_staggered_re` (`ConformalEquilibrium.lean`) and counterexample `erratum_line967_staggered_sign_counterexample` (`LargeParameterLimit.lean`).

5. **Duplicate `μ₂` symbol in Appendix A (line 1391, Eq. `(A2)`)**:
   - **Printed**: The first coefficient of the second conic equation is printed as $\mu_2 = \frac{2b^4(b^2 - 1)}{(b - a)(ab - 1)^3}$, followed immediately by $\mu_2 = 0$.
   - **Correction**: The first expression is $\mu_1$ (the coefficient of $A^2$ in Eq. `(31b)`), while $\mu_2 = 0$ is the coefficient of $B^2$.
   - **Formalization**: `mu1` and `mu2` in `Papers/arxiv_2303_18030/Defs.lean`, with counterexample `erratum_line1391_appendix_mu1_label_counterexample` (`LargeParameterLimit.lean`).

### Rigorous Refinements of Sections 5.1–5.2 Heuristic Limits

- **Coalescence limit `a - b → 0` (Section 5.1, lines 850–860, Eq. `(34)`)**: The paper states that the rescaled leading-order system `(34)` has only the trivial solution `(A, B) = (0, 0)`. In fact, `(34)` vanishes if and only if `(A, B) = (0, 0)` or `a (A + B) = (a² - 1)²` (`coalescence_limit_solutions_iff` and `coalescence_system_nontrivial_solution`), so `(0, 0)` is unique in `(34)` on balanced branches `A + B = 0` (`coalescence_limit_unique_balanced`). For the **full** conic system `(31)`, however, `tendsto_coalescence_bounded_eq_zero` (`LimitRefinements.lean`) proves unconditionally—without assuming `A + B = 0`—that every bounded solution branch `(A(b), B(b))` satisfies `(A(b), B(b)) → (0, 0)` as `b → a`.
- **Near-wall limit `a, b → -1` (Section 5.2, lines 862–873, Eq. `(35)`)**: Multiplying `(31a)` by `(1 - a²)²` drives all coefficients to `0` (`tendsto_rescaled_lambdas_neg_one`), while `λ₃(-1, b) ≠ 0` dominates `conicPoly1` for fixed `|b| > 1, b ≠ -1`. Consequently, any bounded branch of `(31)` satisfies `A · B → 0` (`tendsto_mul_nhdsWithin_neg_one_a`, `tendsto_mul_nhdsWithin_neg_one_b`). Single-variable collapse `A(a) → 0` (`tendsto_A_nhdsWithin_neg_one`) and `B(b) → 0` (`tendsto_B_nhdsWithin_neg_one`) holds whenever the companion amplitude remains bounded and bounded away from zero, whereas branches with `B → 0` can approach nonzero limits such as `A = (b + 1)² / b` (`nearWall_limiting_nonzero_root_a`).

### Parameter Sign Convention (`IsInlineParams` / `IsStaggeredParams`)

- `IsInlineParams a b` (`a < -1 ∧ b < -1 ∧ a ≠ b`) and `IsStaggeredParams a b` (`a < -1 ∧ 1 < b`) in `Defs.lean` fix the canonical sign convention `a < -1` matching Section 4 (`z_a = -π - i`) and Figure 2.
- All core algebraic and analytic theorems are stated over the full admissible parameter domain `IsAdmissibleParams a b` (`1 < |a| ∧ 1 < |b| ∧ a ≠ b`), and `vortexPos_inline_re_diff` / `vortexPos_staggered_re_diff` (`ConformalEquilibrium.lean`) establish horizontal alignment (`Re(z_b - z_a) = 0`) and half-period offset (`|Re(z_b - z_a)| = π`) across all `a b > 0` and `a b < 0` regimes of Section 5 (line 848), complementing Section 6.3 (`a > 1, b = -a < -1` as `a → +∞` in `LargeParameterLimit.lean`).

## Source & Attribution

- **Title**: *Exact solutions for submerged von K\'arm\'an point vortex streets cotravelling with a wave on a linear shear current*
- **Author(s)**: Jack Keeler, Darren Crowdy
- **Copyright**: Copyright © 2023 Jack Keeler, Darren Crowdy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.18030 (`arXiv:2303.18030v1`); arXiv physics.flu-dyn (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
