module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.HyperbolicJacobian
public import Papers.arxiv_2303_15459.HyperbolicChar
public import Papers.arxiv_2303_15459.HyperbolicMADefs
public import Papers.arxiv_2303_15459.HyperbolicMAFirstOrder
public import Papers.arxiv_2303_15459.HyperbolicMASaddle

/-!
# Hyperbolic Monge–Ampère Equation, Characteristic Roots, and First-Order Formulation

Lightweight umbrella module re-exporting the split foundational PDE modules (`HyperbolicJacobian`,
`HyperbolicChar`, `HyperbolicMADefs`, `HyperbolicMAFirstOrder`, `HyperbolicMASaddle`) for the
two-dimensional hyperbolic Monge–Ampère equation with transport boundary condition (under standard
Lean axioms).

## Main definitions and results

* `Papers.arxiv_2303_15459.IsHyperbolicMASolution`: classical solution predicate on open
  connected domains `Ω, Y ⊆ ℝ²` with `u ∈ C²(Ω)`, `C¹` regularity at every point of `frontier Ω`,
  `f(x, ∇ u(x)) ≠ 0` and `det(D²u(x)) + f(x, ∇ u(x))² = 0` on `Ω`, and transport boundary
  condition `∇ u '' frontier Ω = frontier Y`, together with closure regularity and gradient
  continuity projections (`IsHyperbolicMASolution.contDiffOn_closure`,
  `IsHyperbolicMASolution.continuousOn_gradient`).
* `Papers.arxiv_2303_15459.transportBC_iff_forall_and_exists`: expansion of the transport
  boundary condition into forward inclusion and boundary surjectivity.
* `Papers.arxiv_2303_15459.charQuadratic`, `Papers.arxiv_2303_15459.charDiscriminant`,
  `Papers.arxiv_2303_15459.charDiscriminant_eq_four_f_sq`,
  `Papers.arxiv_2303_15459.charQuadratic_eq_zero_iff_roots`,
  `Papers.arxiv_2303_15459.hyperbolicMA_charRoots_at`, and
  `Papers.arxiv_2303_15459.IsHyperbolicMASolution.charRoots_at`: characteristic slope quadratic,
  strictly positive discriminant `4 f²`, and distinct real characteristic roots.
* `Papers.arxiv_2303_15459.jacobianMatrix2`,
  `Papers.arxiv_2303_15459.jacobianMatrix2_gradient_eq_mongeAmpereHessian`,
  `Papers.arxiv_2303_15459.det_jacobianMatrix2_gradient`,
  `Papers.arxiv_2303_15459.IsFirstOrderHyperbolicMASystem`, and
  `Papers.arxiv_2303_15459.isFirstOrderHyperbolicMASystem_gradient_of_isHyperbolicMASolution`:
  first-order reformulation in terms of the gradient mapping `m = ∇ u` on connected open domains
  with `C¹(Ω) ∩ C⁰(closure Ω)` regularity.
* `Papers.arxiv_2303_15459.frobenius_norm_sq_eq_trace_mul_transpose`,
  `Papers.arxiv_2303_15459.frobenius_norm_sq_fin2`: Frobenius norm squared via trace and sum
  of squared entries.
* `Papers.arxiv_2303_15459.isHyperbolicMASolution_saddlePotential` and
  `Papers.arxiv_2303_15459.isFirstOrderHyperbolicMASystem_gradient_saddlePotential`: non-vacuity
  witnesses on the unit ball using the concrete saddle `(x₀² - x₁²) / 2`.
-/
