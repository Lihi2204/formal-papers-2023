module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09881.Defs
public import Papers.arxiv_2303_09881.Optimality
public import Papers.arxiv_2303_09881.Convergence
public import Papers.arxiv_2303_09881.Subproblem
public import Papers.arxiv_2303_09881.Examples
public import Papers.arxiv_2303_09881.Benchmarks
public import Papers.arxiv_2303_09881.Lasso
public import Papers.arxiv_2303_09881.ErrataCounterexamples

/-!
# On a Frank-Wolfe Approach for Abs-smooth Functions (`arXiv:2303.09881v2`)

Umbrella module re-exporting the Lean 4 formalization of Timo Kreimeier, Sebastian Pokutta, Andrea
Walther, and Zev Woodstock, *On a Frank-Wolfe Approach for Abs-smooth Functions*
(`arXiv:2303.09881v2`, https://arxiv.org/abs/2303.09881).

## Modules

- `Papers.arxiv_2303_09881.Defs`: first-order minimality (`IsFirstOrderMinimal`), generalized
  Frank-Wolfe gap (`genFrankWolfeGapAt`, `genFrankWolfeGap`), vanilla Frank-Wolfe and Abs-Smooth
  Frank-Wolfe (ASFW) sequences (`IsASFWSubproblemSol`, `IsVanillaFWSequence`, `IsASFWSequence`,
  `IsMonotoneASFWSequence`, `IsShortStepASFWSequence`), one-step Adapted Active Signature Method
  (AASM) subproblem solver (`IsOneStepAASMSol`, `IsOneStepAASMSequence`), and the open conjecture
  on local subproblem minimizers (`LocalMinSubproblemConvergenceConjecture`).
- `Papers.arxiv_2303_09881.Optimality`: Proposition 1.6, smooth gap reduction, Theorem 2.1,
  Corollary 2.2, and Corollary 2.3.
- `Papers.arxiv_2303_09881.Convergence`: Theorem 1.4, Lemma 2.4, Theorem 2.5, Remark 2.6(1)–(3),
  the `O(1/t)` rate under star-convexity, and Lemma 3.1 / `O(1/√t)` surrogate gap convergence for
  one-step AASM.
- `Papers.arxiv_2303_09881.Subproblem`: Section 3.1 polyhedrality and LP representability of
  AASM slices, finite termination under strict descent (`m ≤ 3^s`), exact subproblem optimality
  under convexity, and Section 3.2 signature-domain trapping counterexample.
- `Papers.arxiv_2303_09881.Examples`: Section 1.1 examples, Example 1.2, Examples 1.3 and 1.5
  (Mifflin II), Rosenbrock-Nesterov I and II, and Chained Crescent 1.
- `Papers.arxiv_2303_09881.Benchmarks`: Section 4.2.1 MAXQ benchmark with exact global minimizers
  on `C_1`, `C_2`, and `C_3`, and Section 4.2.2 Chained LQ benchmark.
- `Papers.arxiv_2303_09881.Lasso`: Section 4.3 constrained LASSO benchmark and non-degenerate
  intended-domain ASFW sequence witnesses.
- `Papers.arxiv_2303_09881.ErrataCounterexamples`: machine-checked counterexample to the missing
  minus sign in Remark 2.6(3), and sharpness witness for the factor `2` in Theorem 2.5.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_09881

end Papers.arxiv_2303_09881
