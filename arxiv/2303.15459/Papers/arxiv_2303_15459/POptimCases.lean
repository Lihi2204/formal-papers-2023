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

public import Papers.arxiv_2303_15459.POptimCase1
public import Papers.arxiv_2303_15459.POptimCase2
public import Papers.arxiv_2303_15459.POptimCase3

/-!
# Three-Case P-Optimization Classification Re-Export

Lightweight re-export umbrella for all three algebraic cases of the pointwise Frobenius matrix
optimization problem from Section 2.2 of Bertens, Anthonissen, ten Thije Boonkkamp, and IJzerman
(arXiv:2303.15459):

* `Papers.arxiv_2303_15459.POptimCase1` — Case 1 (`Dₛ = d I`, `λ = 1` solution circle).
* `Papers.arxiv_2303_15459.POptimCase2` — Case 2 (`d₁₁ = -d₂₂`, `λ = -1` and `1 ± r / f`).
* `Papers.arxiv_2303_15459.POptimCase3` — Case 3 (generic symmetric data, IVT root existence).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
