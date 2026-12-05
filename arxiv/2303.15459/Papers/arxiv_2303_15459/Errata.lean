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

public import Papers.arxiv_2303_15459.ErrataAlgebra
public import Papers.arxiv_2303_15459.ErrataPDE
public import Papers.arxiv_2303_15459.ErrataTestProblems

/-!
# Verifiable Counterexamples and Discrepancies in `arXiv:2303.15459`

Lightweight umbrella module re-exporting all eight formal counterexamples and disproof theorems on
canonical shared carriers for the statement discrepancies identified in
`main.tex` across three submodules:

* `Papers.arxiv_2303_15459.ErrataAlgebra`:
  1. `erratum_F_factor_half`: missing factor `1 / 2` in `F = ‖D - P‖²` at `main.tex:217` relative
     to `main.tex:140, 220, 228, 235`.
  2. `erratum_d_vector_nonsymmetric`: non-symmetric off-diagonal entry `d₁₂` instead of `dₛ` in
     `d = (d₁₁, d₂₂, d₁₂)ᵀ` at `main.tex:270` relative to `main.tex:252`.
  3. `erratum_case1_non_uniqueness`: spurious deduction `μ₂ = 0` (`main.tex:317`) and two-solution
     uniqueness claim (`main.tex:323`) in Case 1 (`Dₛ = d I`), ignoring the constraint coupling.
  4. `erratum_case2_double_root_and_singular_lambda`: three-distinct-roots claim (`main.tex:332`)
     and invertibility claim for `Λ(1 ± √|δₛ| / f)` (`main.tex:361`) in Case 2 (`d₁₁ = -d₂₂`)
     at the double-root threshold `√|δₛ| = 2 f`.
* `Papers.arxiv_2303_15459.ErrataPDE`:
  5. `erratum_variable_alpha_robin_bc_tangential`: omitted normal inner product `· n̂` on `α ∇ m₁`
     in the spatially weighted Robin boundary condition (`main.tex:612`).
* `Papers.arxiv_2303_15459.ErrataTestProblems`:
  6. `erratum_initial_guess_isotropic_potential`: isotropic centered potential claim
     `u = (1 / 2)(x₁² - x₂²) f` for the bilinear bounding-box initial guess (`main.tex:659`).
  7. `erratum_inward_fold_smoothness_and_f_zero`: false non-differentiability claim for `m` at
     `(1, 1 / 2)` (`main.tex:855`), non-immersed cusp (`γ' = 0`) contradicting boundary smoothness
     at `(√3 / 2, 1 / 2)` (`main.tex:861`), and vanishing right-hand side `f² = 0` on `∂X`.
  8. `erratum_grad_dependent_gamma3_literal`: omitted factor `sin 1` in the linear term of `Γ₃^Y`
     for the gradient-dependent test problem (`main.tex:985`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
