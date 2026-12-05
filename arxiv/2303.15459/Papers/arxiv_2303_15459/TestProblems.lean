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

public import Papers.arxiv_2303_15459.TestProblemsBox
public import Papers.arxiv_2303_15459.TestProblemsPoly
public import Papers.arxiv_2303_15459.TestProblemsAnnulus
public import Papers.arxiv_2303_15459.TestProblemsGradDep

/-!
# Analytical Test Problems and Initial Guess for the Hyperbolic Monge–Ampère Solver

Umbrella module re-exporting all rectangular domain utilities, bilinear initial guess results,
and all five exact analytical test solutions from `arXiv:2303.15459`:

* `Papers.arxiv_2303_15459.TestProblemsBox` — Rectangular domains `boxRect` and `openBoxRect`,
  boundary parametrization `boxBoundarySeg`, and bilinear initial guess `initialGuess` (`m⁰`) with
  its quadratic potential.
* `Papers.arxiv_2303_15459.TestProblemsPoly` — Deformed square and inward-fold polynomial test
  solutions, including cusp analysis at `(√3 / 2, 1 / 2)`.
* `Papers.arxiv_2303_15459.TestProblemsAnnulus` — Annulus segment
  `u(x₁, x₂) = exp(x₁) cos(x₂)` and non-injective annulus `u(x₁, x₂) = exp(x₂) cos(x₁)` exact
  solutions.
* `Papers.arxiv_2303_15459.TestProblemsGradDep` — Gradient-dependent exact test solution
  `u(x₁, x₂) = x₂² cos(x₁)` on `[-1, 1] × [1, 3/2]`.

All statements use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
