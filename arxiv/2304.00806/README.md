# Formalization of `arXiv:2304.00806v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Endpoint `x = 0` in Theorem 2.1

- **Source location**: `main.tex`, Section 2, Theorem 2.1, line 228 (`arXiv:2304.00806v2`).
- **Note**: Theorem 2.1 states that $u(x) = u(-x)$ for all $x \in [-R, R]$ and writes
  $$u'(x) < 0, \quad x \in [0, R].$$
  Because $u \in C^2([-R, R])$ is even ($u(x) = u(-x)$), differentiating at $x = 0$ yields $u'(0) = -u'(0)$, so $u'(0) = 0$ identically; strict inequality $u'(x) < 0$ holds on the half-open interval $(0, R]$ rather than $[0, R]$. (Note also that Step 2 of the proof on line 282 writes $\tilde{f}(v) = f(v + u(R))$ where $v := u - u(-R)$ actually satisfies $-\Delta v = f(v + u(-R))$.)
- **Counterexample in Lean**: `Papers.arxiv_2304_00806.one_dim_robin_zero_endpoint_counterexample` (`Papers/arxiv_2304_00806/OneDimSymmetry.lean`) instantiates $R = 1$, $\beta = 1$, $f(t) = 2$, and $u(x) = 3 - x^2$, verifying every hypothesis of Theorem 2.1 (`IsGNNNonlinearity f`, $f \ge 0$, $f \circ u \not\equiv 0$ on $(-1, 1)$, and `IsSemilinearRobinIntervalSol 1 1 f u`) while proving `deriv u 0 = 0` and `derivWithin u (Set.Icc (-1) 1) 0 = 0`.
- **Amended statement in Lean**: `Papers.arxiv_2304_00806.one_dim_robin_symmetry` (`Papers/arxiv_2304_00806/OneDimSymmetry.lean`) proves `∀ x ∈ Set.Icc (-R) R, u x = u (-x)`, `deriv u 0 = 0`, `∀ x ∈ Set.Ioo 0 R, deriv u x < 0`, and `∀ x ∈ Set.Ioc 0 R, derivWithin u (Set.Icc (-R) R) x < 0`.

## Source & Attribution

- **Title**: *A remark on solutions to semilinear equations with Robin boundary conditions*
- **Author(s)**: Antonio Celentano, Alba Lia Masiello, Gloria Paoli
- **Copyright**: Copyright © 2023 Antonio Celentano, Alba Lia Masiello, Gloria Paoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.00806v2 (`arXiv:2304.00806v2`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This repository entry formalizes every theorem, corollary, construction, and remark of `arXiv:2304.00806v2` in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s. In particular, the Gidas–Ni–Nirenberg Dirichlet ball symmetry theorem used in Sections 1–2 is itself proved from first principles via the method of moving planes in `PaperLib.Analysis.MovingPlanes`.

**Scope note**: Theorem 2.1 in `main.tex` writes `u'(x) < 0` for `x ∈ [0, R]`; because `u` is smooth and even (`u(x) = u(-x)`), `u'(0) = 0`, so the formalized statement (`one_dim_robin_symmetry`) establishes `u'(0) = 0` and strict decrease on `(0, R]`, accompanied by the counterexample `one_dim_robin_zero_endpoint_counterexample` (`u(x) = 3 - x^2`) recorded in `## Formalization Notes`.

## Module Mapping

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Equations (1)–(2), Theorem 1.1 | `Papers/arxiv_2304_00806/Defs.lean` | `IsGNNNonlinearity`, `IsSemilinearDirichletBallSol`, `IsSemilinearRobinBallSol`, `IsSemilinearRobinIntervalSol`, `gidas_ni_nirenberg_dirichlet_ball` |
| Section 2, Theorem 2.1 | `Papers/arxiv_2304_00806/OneDimSymmetry.lean` | `one_dim_robin_pos_on_Icc`, `one_dim_robin_eq_endpoints`, `one_dim_robin_symmetry`, `one_dim_robin_zero_endpoint_counterexample` |
| Section 3, Theorem 3.1, Figure 1 | `Papers/arxiv_2304_00806/SymmetryBreaking.lean` | `sphere_inner_sub_eq`, `counterexampleFn_robin_bc`, `counterexampleFn_laplacian_pde`, `counterexample_symmetry_breaking`, `exists_nonradial_robin_solution` |
| Section 3, Corollary 3.2 | `Papers/arxiv_2304_00806/SymmetryBreaking.lean` | `superharmonic_robin_of_bounds`, `superharmonic_robin_not_radial` |
| Section 3, Remark 3.1 | `Papers/arxiv_2304_00806/SymmetryBreaking.lean` | `one_dim_counterexample_sign_changing` |
| Moving-planes foundation (Theorem 1.1) | `PaperLib/Analysis/MovingPlanes/{Reflection,BoundaryMonotonicity,BallSymmetry}.lean` | `MovingPlanes.movingPlaneReflect`, `MovingPlanes.exists_ball_fderiv_neg_of_mem_sphere_inner_pos`, `MovingPlanes.isRadialAround_and_fderiv_neg_of_laplacian_eq_add`, `MovingPlanes.eq_sub_symm_of_Ioo_laplacian_eq_add` |

## Verification

- Umbrella build: `lake build`
- Linter and axiom check: `lake exe runLinter --no-build` and `lake exe axioms --module Papers.arxiv_2304_00806`
