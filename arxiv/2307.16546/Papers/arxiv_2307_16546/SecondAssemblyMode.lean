module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_16546.SecondAssemblyMode.CircleCondition
public import Papers.arxiv_2307_16546.SecondAssemblyMode.SpecialElimination
public import Papers.arxiv_2307_16546.SecondAssemblyMode.Modes12
public import Papers.arxiv_2307_16546.SecondAssemblyMode.Mode12Factorization
public import Papers.arxiv_2307_16546.SecondAssemblyMode.Mode12Trajectory
public import Papers.arxiv_2307_16546.SecondAssemblyMode.Mode3Classification

/-!
# Second Assembly Mode of the Overconstrained 4RC Vertical Darboux Mechanism

Umbrella re-exporting all Section 4.2 modules of `Papers.arxiv_2307_16546`:
* `Papers.arxiv_2307_16546.SecondAssemblyMode.CircleCondition`
* `Papers.arxiv_2307_16546.SecondAssemblyMode.SpecialElimination`
* `Papers.arxiv_2307_16546.SecondAssemblyMode.Modes12`
* `Papers.arxiv_2307_16546.SecondAssemblyMode.Mode12Factorization`
* `Papers.arxiv_2307_16546.SecondAssemblyMode.Mode12Trajectory`
* `Papers.arxiv_2307_16546.SecondAssemblyMode.Mode3Classification`

## Formalization notes

* `4rc.tex:313,461`: `secondModeS` (`4rc.tex:461`) requires the negated `z` sign convention in
  `z1Special` and `z2Special` (`secondModeS_corrected_consistency`); combining the literal
  unnegated `z1SpecialPaper` and `z2SpecialPaper` (`4rc.tex:313`) with `P1SpecialPoly`
  (`4rc.tex:317`) and `secondModeS` (`4rc.tex:461`) violates `SecondClosureCondition`
  (`secondModeS_erratum_counterexample`).
-/
