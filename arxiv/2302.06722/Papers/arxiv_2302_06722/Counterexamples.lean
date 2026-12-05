module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, Thomas Ransford,
   "Asymptotically equicontinuous sequences of operators and a Banach-Steinhaus type theorem",
   arXiv:2302.06722, https://arxiv.org/abs/2302.06722v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06722.IncompleteCounterexample
public import Papers.arxiv_2302_06722.WeakStarCounterexamples

/-!
# Separation Examples and Counterexamples (Re-Export Module)

This module re-exports the three separating examples from Section 1 (*Introduction*) and
Section 2 (*Asymptotic equicontinuity*) of Mashreghi and Ransford, *Asymptotically
equicontinuous sequences of operators and a Banach–Steinhaus type theorem* (`arXiv:2302.06722`):

* `Papers.arxiv_2302_06722.IncompleteCounterexample`: Example 1.2 (,
  `c00Real`, `incompleteOperators`).
* `Papers.arxiv_2302_06722.WeakStarCounterexamples`: Example 1.4 (,
  `toWeakDualLp1`, `weakStarLp1Coord`, `c0InWeakDualLp1`) and Example 1.5 (,
  `toWeakDualLp2`, `weakStarLp2Coord`, plus the Example 1.5 intermediate-claim counterexample and
  sharp repair).
-/
