# How to Escape Sharp Minima with Random Perturbations

This Lean 4 formalization covers Kwangjun Ahn, Ali Jadbabaie, and Suvrit Sra, *"How to escape sharp minima with random perturbations"*, `arXiv:2305.15659v1` (`cs.LG`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *How to escape sharp minima with random perturbations*
- **Author(s)**: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra
- **Copyright**: Copyright © 2023 Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.15659 (`arXiv:2305.15659v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness

Every compiled mathematical definition, assumption, construction, lemma, theorem, example, and trajectory nonvanishing remark in `main_ICML.tex` (Sections 2–4 and Appendices A–D) is formalized in Lean 4 inside `namespace Papers.arxiv_2305_15659` on canonical `Mathlib` and `TauCeti` carriers under standard Lean axioms:

- **Formulating Flat Minima (Section 2)**: `normalizedHessianTrace`, `IsGradientFlowLimit`, `IsFlatLocalMin`, `IsApproxFlatLocalMin`, and the explicit 2D valley `exampleFun(x₁, x₂) = (x₁ x₂ - 1)²` (`ExampleQuadratic.lean`) with gradient-flow limit map `examplePhi`, exact flatness at `(±1, ±1)`, non-flatness at `(2, 1/2)`, and verification of `LocalMinimaNeighborhood`. Empirical literature plots (`figs/liu_etal.pdf`, `figs/damian_etal.pdf`, `figs/cifar10.pdf`) and prose discussion (`Remark 1` on `λ_max` vs. Hessian trace) are non-theorem context.
- **Randomly Smoothed Perturbation (Section 3, Appendix A–B, D.1–D.5)**: `projPerp`, `LocalMinimaNeighborhood` (`Assumption 1`), `SmoothnessBounds`, `rsStep`/`rsIterate`/`rsMeasure`/`rsOutput` (`Algorithm 1`), `perturbed_descent_step` (`Lemma 1`), `local_pl_and_lipschitz_bounds` (`Lemma 5`), `fderiv_Phi_apply_gradient_eq_zero` (`Lemma 6`), `Phi_sub_Phi_estimates` (`Lemma 7`), `stay_near_local_minima` (`Lemma 8`), `rs_trace_gradient_expectation` (`Lemma 9`), `rs_trace_descent` / `rs_trace_descent_small` / `rs_trace_descent_formal` (`Lemmas 2, 3, 10`), and `rs_escape_sharp_minima` (`Theorem 1`), returning an `(ε, √ε)`-flat local minimum with probability at least `1 - 2 δ` in `T = ⌈C_T ε⁻³ δ⁻⁴⌉₊` steps.
- **Sharpness-Aware Perturbation (Section 4, Appendix C, D.6–D.7)**: `EmpiricalRiskLoss` (`Setting 1`), `SampleSmoothnessBounds`, `samStep`/`samIterate`/`samMeasure`/`samOutput` (`Algorithm 2`), `sam_trace_gradient_expectation` (`Lemma 11`), `sam_trace_descent` / `sam_trace_descent_small` / `sam_trace_descent_formal` (`Lemmas 4, 12`), and `sam_escape_sharp_minima` (`Theorem 2`, with trajectory-wise nonvanishing sample gradients matching `Remark 2`), proving Stage 1 convergence to an `((1 / α) eps0, √ε / 2)`-flat (`(O(eps0), √ε)`-flat, with `(1 / α) eps0 ≤ C_init √ε`) local minimum with probability at least `1 - 2 δ` in `T = ⌈C_T d⁻¹ ε⁻² max(1, 1/(d³ ε)) δ⁻⁴⌉₊` steps plus Stage 2 gradient-descent refinement to an `(ε, √ε)`-flat local minimum in `T_gd ≤ C_gd ε⁻¹ log(1 / ε)` steps.
- **Joint Non-Vacuity & Source Discrepancies**: `ellipticValley_joint_witness` (`EllipticValley.lean`) and `ellipticValley_joint_escape_witness` (`JointEscapeWitness.lean`) jointly instantiate `Theorem 1` and `Theorem 2` on a concrete `d = 2, n = 2` compact elliptic valley objective; `scaledEllipsePhiDiff_counterexample` and `sam_gd_exponent_counterexample` (`PhiDiffCounterexample.lean`) certify the two recorded errata described in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2305_15659.lean`](Papers/arxiv_2305_15659/) | Umbrella import module |
| [`Defs.lean`](Papers/arxiv_2305_15659/Defs.lean) | Trace flatness, `projPerp`, `LocalMinimaNeighborhood`, `SmoothnessBounds`, `EmpiricalRiskLoss`, `SampleSmoothnessBounds`, `Algorithm 1`, `Algorithm 2` |
| [`AuxiliaryGeometry.lean`](Papers/arxiv_2305_15659/AuxiliaryGeometry.lean) | Descent lemma, local PL linear convergence, gradient-flow limit uniqueness, `Φ`-orthogonality, corrected `Φ`-difference bounds, sublevel invariance (`Lemmas 1, 5, 6, 7, 8`) |
| [`TaylorCalculus.lean`](Papers/arxiv_2305_15659/TaylorCalculus.lean) | Second-order Fréchet Taylor expansion, uniform sphere trace moment identity, Hessian trace Lipschitz bounds |
| [`MarkovTelescope.lean`](Papers/arxiv_2305_15659/MarkovTelescope.lean) | Borel measurability of bounded-trajectory iterates, single-step expectation splitting, uniform-output potential telescoping |
| [`ExampleQuadratic.lean`](Papers/arxiv_2305_15659/ExampleQuadratic.lean) | `f(x₁, x₂) = (x₁ x₂ - 1)²` valley, conserved-quantity gradient-flow limit `Φ`, flatness classification, `LocalMinimaNeighborhood` verification |
| [`RandomlySmoothedStep.lean`](Papers/arxiv_2305_15659/RandomlySmoothedStep.lean) | Perturbation norm bound, sphere expectation (`Lemma 9`), sublevel/neighborhood invariance (`rsIterate_stay_near`) |
| [`RandomlySmoothedWarmup.lean`](Papers/arxiv_2305_15659/RandomlySmoothedWarmup.lean) | Phase 1 PL gradient descent warmup and post-warmup excess chain for `Algorithm 1` |
| [`RandomlySmoothedEscape.lean`](Papers/arxiv_2305_15659/RandomlySmoothedEscape.lean) | Expected trace descent (`Lemmas 2, 3, 10`) and full `Theorem 1` (`rs_escape_sharp_minima`) |
| [`SharpnessAwareStep.lean`](Papers/arxiv_2305_15659/SharpnessAwareStep.lean) | Empirical risk Hessian decomposition, Rademacher/product integration, sample trace gradient (`Lemma 11`) |
| [`SharpnessAwareWarmup.lean`](Papers/arxiv_2305_15659/SharpnessAwareWarmup.lean) | Phase 1 PL warmup and post-warmup excess chain for `Algorithm 2` |
| [`SharpnessAwareEscape.lean`](Papers/arxiv_2305_15659/SharpnessAwareEscape.lean) | Dimension-accelerated trace descent (`Lemmas 4, 12`) and Stage 2 GD refinement (`sam_gd_refinement`) |
| [`SharpnessAwareTheorem.lean`](Papers/arxiv_2305_15659/SharpnessAwareTheorem.lean) | Boolean-Rademacher pushforward and full two-stage `Theorem 2` (`sam_escape_sharp_minima`) |
| [`EllipticValley.lean`](Papers/arxiv_2305_15659/EllipticValley.lean) | Concrete `d = 2, n = 2` compact elliptic valley witness (`ellipticValley_joint_witness`, `Remark 2` invariant) |
| [`JointEscapeWitness.lean`](Papers/arxiv_2305_15659/JointEscapeWitness.lean) | End-to-end simultaneous instantiation of `rs_escape_sharp_minima` and `sam_escape_sharp_minima` (`ellipticValley_joint_escape_witness`) |
| [`PhiDiffCounterexample.lean`](Papers/arxiv_2305_15659/PhiDiffCounterexample.lean) | Counterexamples certifying recorded errata in `\label{lem:Phi_diff}` (`main_ICML.tex:875, 1184--1192`) and `\label{pf:thm:SAM}` (`main_ICML.tex:1122`) |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2305_15659'
lake exe axioms --module 'Papers.arxiv_2305_15659'
```

## Formalization Notes

This note documents two mathematical discrepancies identified in `main_ICML.tex` (`arXiv:2305.15659v1`, Kwangjun Ahn, Ali Jadbabaie, and Suvrit Sra, *"How to escape sharp minima with random perturbations"*) under the paper's standing assumptions, together with their Lean 4 counterexamples and sharp repairs.

### 1. Wrong smoothness constant on the higher-order gradient term in `\label{lem:Phi_diff}`

- **Compiled location**: `main_ICML.tex`, Appendix A.1 (`\label{lem:Phi_diff}`, lines 875--876) and Appendix D.3 (`\label{pf:lem:Phi_diff}`, lines 1184--1192) of `arXiv:2305.15659v1`.
- **Issue**: Item 2 of Lemma 7 states that for `x⁺ = x - η (∇f(x) + v)` with `v ⊥ ∇f(x)`,
  `‖Φ(x⁺) - Φ(x)‖² ≤ 4 L_{∂Φ}² η² ‖v‖² + 3 L_{∂Φ}² η⁴ ‖∇f(x)‖⁴`,
  using the first-derivative spectral-norm bound `L_{∂Φ}` from line 834 (`sup_{x ∈ B_ζ(X⋆)} ‖∂Φ(x)‖`) on the `η⁴ ‖∇f(x)‖⁴` term rather than the second-derivative Lipschitz constant `L_{∂²Φ}` (while the third bullet on line 876 omits the factor `η²` on `‖v‖²` and the expansion on line 1185 omits the square on `‖∇f(x)‖²`). Taking `L_{∂Φ}` as the canonical supremum `sup_{x ∈ B_ζ(X⋆)} ‖∂Φ(x)‖`, `L_{∂Φ}` is scale-invariant under spatial rescaling `x ↦ c x` of the objective whereas the curvature of `X⋆` (and `L_{∂²Φ}`) grows linearly in `c`.
- **Counterexample**: [`scaledEllipsePhiDiff_counterexample`](Papers/arxiv_2305_15659/PhiDiffCounterexample.lean) constructs a rescaled `2D` elliptic valley `scaledEllipseLoss c` (`c = 1000 L_{∂Φ}`) satisfying `LocalMinimaNeighborhood` and `SmoothnessBounds` with `IsLUB ... sb.bound_dPhi` (`L_{∂Φ}` tight), together with a point `x ∈ Metric.thickening ζ XStar`, orthogonal perturbation `v = 0`, and `η₀ > 0` such that `4 L_{∂Φ}² η² ‖v‖² + 3 L_{∂Φ}² η⁴ ‖∇f(x)‖⁴ < ‖Φ(x⁺) - Φ(x)‖²` for every `η ∈ (0, η₀)`.
- **Sharp repair**: [`Phi_sub_Phi_estimates`](Papers/arxiv_2305_15659/AuxiliaryGeometry.lean) proves the corrected bounds `‖Φ(x⁺) - Φ(x)‖² ≤ 4 L_{∂Φ}² η² ‖v‖² + 3 L_{∂²Φ}² η⁴ ‖∇f(x)‖⁴` and `|f(Φ(x⁺)) - f(Φ(x))| ≤ L_{∂Φ}³ β η² (4 ‖v‖² + 3 (L_{∂²Φ} / L_{∂Φ})² η² ‖∇f(x)‖⁴)` (under the step-size condition `3 L_{∂²Φ}² η² ‖v‖² ≤ 4 L_{∂Φ}²`). All main theorems hold unchanged.

### 2. Sign error in the exponent during Stage 2 gradient-descent refinement

- **Compiled location**: `main_ICML.tex`, Appendix C (`\label{pf:thm:SAM}`, line 1122) of `arXiv:2305.15659v1`.
- **Issue**: When bounding the drift of `tr̄(H(Φ(x_t)))` over `T_gd = O(ε⁻¹ log(1 / ε))` unperturbed gradient-descent steps of size `η_gd = O(ε)` (with single-step drift `O(ε³)`), the displayed simplification writes `O(ε³ · ε⁻¹ log(1 / ε)) = O(ε⁻² log(1 / ε))`, flipping the exponent from `+2` to `-2`. With exponent `-2`, `C ε⁻² log(1 / ε)` diverges as `ε → 0⁺` instead of remaining below `√ε / 2`.
- **Counterexample**: [`sam_gd_exponent_counterexample`](Papers/arxiv_2305_15659/PhiDiffCounterexample.lean) verifies that `ε³ · ε⁻¹ log(1 / ε) = ε² log(1 / ε) < ε⁻² log(1 / ε)` for `ε ∈ (0, 1 / 2)` and that for every `C > 0` there exists `ε ∈ (0, 1 / 2)` with `√ε / 2 < C ε⁻² log(1 / ε)`.
- **Sharp repair**: [`sam_gd_refinement`](Papers/arxiv_2305_15659/SharpnessAwareEscape.lean) proves the sharper `O(ε²)` total trace drift along the geometric PL decay of `‖∇f(x_k)‖²` without the spurious logarithmic factor or negative exponent, yielding Stage 2 convergence to an `(ε, √ε)`-flat local minimum in `T_gd ≤ C_gd ε⁻¹ log(1 / ε)` steps.
