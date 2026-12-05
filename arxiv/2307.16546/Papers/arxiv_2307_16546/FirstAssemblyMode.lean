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

public import Papers.arxiv_2307_16546.FirstAssemblyMode.Helpers
public import Papers.arxiv_2307_16546.FirstAssemblyMode.ResultantF
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2DarbouxDef
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Polynomials
public import Papers.arxiv_2307_16546.FirstAssemblyMode.TProd
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Elimination
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode1
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2Polys
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2CJoint
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2Solution
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Classification

/-!
# First Assembly Mode of the Overconstrained 4RC Vertical Darboux Mechanism

Umbrella module re-exporting all Section 4.1 general-operation-mode modules of
`Papers.arxiv_2307_16546`:
* `Papers.arxiv_2307_16546.FirstAssemblyMode.ResultantF`: `firstModeF`, `mode2V3`, `mode2V4`.
* `Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2DarbouxDef`: `mode2DarbouxPoly`.
* `Papers.arxiv_2307_16546.FirstAssemblyMode.Polynomials`: `mode2RotPoly` and
  `mode2RotPaperPoly`.
* `Papers.arxiv_2307_16546.FirstAssemblyMode.Elimination`: unified generic and special closure
  elimination (`firstClosure_elimination_generic`, `firstClosure_elimination_special`).
* `Papers.arxiv_2307_16546.FirstAssemblyMode.Mode1`: initial vertical Darboux motion
  (`firstClosure_mode1_v4_generic`, `firstClosure_mode1_v4_special`,
  `firstMode_darboux_generic`, `firstMode_darboux_special`).
* `Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2Polys`: motion-polynomial and axis-symmetry
  properties of `mode2DarbouxPoly` and `mode2RotPoly`.
* `Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2CJoint` and
  `Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2Solution`: Mode 2 coupler factorization and
  realization (`mode2_cJoint_eq_darboux_mul_rot`, `firstMode_secondSolution_generic`,
  `firstMode_secondSolution_special`).
* `Papers.arxiv_2307_16546.FirstAssemblyMode.Classification`: Mode 2 necessity, complete
  generic classification, `mode2RotPaperPoly` counterexample, and Figure 1 (left) witness
  (`firstClosure_mode2_necessity_generic`, `firstClosure_generic_iff`,
  `mode2RotPaperPoly_erratum_counterexample`, `firstMode_fig1_left_witness`).

The reduced degree-six point trajectories of Mode 2 are formalized in
`Papers.arxiv_2307_16546.Mode2Trajectory`, and the special design-parameter locus
`b^2 + c^2 = 4(q₁^2 + q₂^2)` (Modes 3 and 4 and the reduction of Mode 2) is formalized in
`Papers.arxiv_2307_16546.FirstAssemblySpecial`.

## Formalization notes

* `4rc.tex:398`: prints `-(b t - 2 c t - b)(b^2 + c^2 + 4 q₁^2 + 4 q₂^2)`
  missing the exponent `2` on the first `t`; `mode2RotPoly` restores `b t^2 - 2 c t - b`
  (`mode2_cJoint_eq_darboux_mul_rot`), and `mode2RotPaperPoly_erratum_counterexample` refutes the
  literal expression.
-/
