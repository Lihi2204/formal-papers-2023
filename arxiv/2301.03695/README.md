# Reflective Properties of Conic Sections via Local Isosceles Paths (`arXiv:2301.03695v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This repository directory formalizes Rajeev D. S. Raizada's paper *A simpler explanation of the reflective properties of conic sections, by following light rays along local isosceles paths* (`arXiv:2301.03695v2`) in Lean 4 on top of Mathlib's `InnerProductSpace`, `EuclideanGeometry`, `Asymptotics`, and `EuclideanSpace` libraries under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A simpler explanation of the reflective properties of conic sections, by following light rays along local isosceles paths*
- **Author(s)**: Rajeev D. S. Raizada
- **Copyright**: Copyright © 2023 Rajeev D. S. Raizada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.03695 (`arXiv:2301.03695v2`); arXiv math.HO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Complete formalization of all geometric arguments in `raj_conics_v3_Feb2.tex` (`arXiv:2301.03695v2`), covering:
  1. Isosceles-triangle reflection (`θ_in = α = β = θ_reflect`), planar uniqueness of the reflected ray, and orthogonal projection symmetry between equal legs (`IsoscelesReflection.lean`).
  2. Ellipse two-step isosceles paths (`E₁ → D(δ) → E₂(δ)` and the exact-aim variant `E₂_exactAim(δ)`), `O(δ ^ 2)` focal-sum invariance, existence of an exact ellipse return point within `O(δ ^ 2)` of `E₂(δ)`, tangent convergence as `δ → 0`, and the reflective property `∠ F₁ E₁ T₁ = ∠ F₂ E₁ T₂` (`EllipseReflection.lean`).
  3. Parabola two-step isosceles paths (`P₁ → D_par(δ) → P₂(δ)` and `P₂_exactAim(δ)`), directrix `Metric.infDist` / `signedDist` bridge, `O(δ ^ 2)` locus invariance, exact return points within `O(δ ^ 2)`, tangent convergence, and the reflective property `∠ (P₁ + n) P₁ T₁ = ∠ F P₁ T₂` (`ParabolaReflection.lean`).
  4. Hyperbola two-step isosceles paths (`E₁ → D_hyp(δ) → H₂(δ)` and `H₂_exactAim(δ)`), `O(δ ^ 2)` focal-difference invariance, exact return points within `O(δ ^ 2)`, tangent convergence, and the reflective property `∠ F₁ E₁ T₁ = ∠ (E₁ + (E₁ - F₂)) E₁ T₂` (`HyperbolaReflection.lean`).
  5. Concrete non-degenerate joint witnesses in `EuclideanSpace ℝ (Fin 2)` for the isosceles reflection triangle, ellipse, parabola, and hyperbola (`ConicExamples.lean`).
- **Generalizations & non-degeneracy side conditions**: Statements are formulated in an arbitrary real inner product space `V` (`NormedAddCommGroup V`, `InnerProductSpace ℝ V`) rather than restricted to `ℝ²`:
  - `isosceles_reflected_ray_along_leg` requires the triangle `A B C` to be non-degenerate (`¬ Collinear ℝ {A, B, C}`) so the half-plane normal `(A - C) + (B - C)` is nonzero and distinguishes the two sides of the mirror line.
  - The exact-return existence theorems (`ellipse_exact_return_exists`, `parabola_exact_return_exists`, `hyperbola_exact_return_exists`) impose the natural transversality condition ruling out collinear/degenerate vertices (`u₁ + u₂ ≠ 0`, `⟪F - d₀, n⟫ ≠ 0`, `u₁ - u₂ ≠ 0` respectively).

## Module Map

| Module | Contents | Source section |
|:--- |:--- |:--- |
| [`Papers.arxiv_2301_03695.IsoscelesReflection`](Papers/arxiv_2301_03695/IsoscelesReflection.lean) | `isosceles_four_angles_eq`, `isosceles_reflected_ray_along_leg`, `isosceles_orthog_proj_eq`, `norm_add_smul_sub_isBigO`, `norm_add_smul_varying_sub_isBigO`, `quad_root_exists_isBigO` | Mirror reflection off an isosceles triangle & orthogonal projections |
| [`Papers.arxiv_2301_03695.EllipseReflection`](Papers/arxiv_2301_03695/EllipseReflection.lean) | `ellipseTwoStepApex`, `ellipseTwoStepEndpoint`, `ellipseExactAimEndpoint`, `ellipse_two_step_isosceles`, `ellipse_two_step_residual_isBigO`, `ellipse_exact_aim_residual_isBigO`, `ellipse_exact_return_exists`, `ellipse_reflective_property`, `ellipse_isosceles_angles_tendsto`, `ellipse_apex_outside_of_pos`, `ellipse_focal_rays_parallel_tendsto` | Ellipse two-step path & reflective property |
| [`Papers.arxiv_2301_03695.ParabolaReflection`](Papers/arxiv_2301_03695/ParabolaReflection.lean) | `directrix_signedDist_eq`, `directrix_infDist_eq`, `parabolaTwoStepApex`, `parabolaTwoStepEndpoint`, `parabolaExactAimEndpoint`, `parabola_two_step_isosceles`, `parabola_two_step_residual_isBigO`, `parabola_exact_aim_residual_isBigO`, `parabola_exact_return_exists`, `parabola_reflective_property`, `parabola_isosceles_angles_tendsto` | Parabola two-step path & reflective property |
| [`Papers.arxiv_2301_03695.HyperbolaReflection`](Papers/arxiv_2301_03695/HyperbolaReflection.lean) | `hyperbolaTwoStepApex`, `hyperbolaTwoStepEndpoint`, `hyperbolaExactAimEndpoint`, `hyperbola_two_step_isosceles`, `hyperbola_two_step_residual_isBigO`, `hyperbola_exact_aim_residual_isBigO`, `hyperbola_exact_return_exists`, `hyperbola_reflective_property`, `hyperbola_isosceles_angles_tendsto` | Hyperbola two-step path & reflective property |
| [`Papers.arxiv_2301_03695.ConicExamples`](Papers/arxiv_2301_03695/ConicExamples.lean) | `isosceles_plane_witness`, `euclidean_plane_conic_examples` | Concrete non-degenerate `ℝ²` witnesses |
| [`Papers.arxiv_2301_03695`](Papers/arxiv_2301_03695/) | Root export importing all five paper modules | — |
