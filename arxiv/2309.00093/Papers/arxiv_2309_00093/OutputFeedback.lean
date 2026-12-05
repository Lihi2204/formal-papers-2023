module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00093.OutputFeedback.Domain
public import Papers.arxiv_2309_00093.OutputFeedback.Semigroup
public import Papers.arxiv_2309_00093.OutputFeedback.Stability

/-!
# Closed-Loop Output Feedback Stabilization

Umbrella module re-exporting Section 4 (*Output feedback*) of Alalabi and Morris (2023,
`arXiv:2309.00093v1`) in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `Papers.arxiv_2309_00093.OutputFeedback.Domain`: closed-loop product state space
  `OutputFeedbackState`, boundary-coupled plant-observer domain `outputFeedbackDomain`, elliptic
  state and estimated-state recovery (`outputFeedbackPlantEllipticL2`,
  `outputFeedbackEstEllipticL2`, `outputFeedback_elliptic_recovery`), closed-loop generator
  `outputFeedbackOp`, and backstepping coordinate equivalence `outputFeedbackCoordEquiv` with
  target domain `outputFeedbackTargetDomain`.
* `Papers.arxiv_2309_00093.OutputFeedback.Semigroup`: Lumer--Phillips construction of
  `outputFeedbackTargetPrincipalSemigroup`, bounded perturbation to
  `outputFeedbackTargetSemigroup`, operator intertwining
  `outputFeedbackCoordEquiv_intertwines_outputFeedbackOp`, similarity transport to the unique
  closed-loop semigroup `outputFeedbackSemigroup`, and classical $H^2(0, 1) \times H^2(0, 1)$
  closed-loop PDE solutions `outputFeedback_classicalPDESolution`.
* `Papers.arxiv_2309_00093.OutputFeedback.Stability`: weighted Lyapunov exponential stability
  theorems (`outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_cond`,
  `outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_erfi_and_pos`), instability under
  nonnegative observer-error eigenvalues
  (`not_isUniformlyExponentiallyStable_outputFeedbackSemigroup_of_eigenvalue_nonneg`),
  counterexample to the unguarded stability criteria
  (`outputFeedback_counterexample_neg_shifted_gamma`), and the Subsection 4.1 numerical simulation
  witness (`outputFeedback_sim_witness`).

## Main declarations

* `Papers.arxiv_2309_00093.OutputFeedbackState`, `outputFeedbackDomain`, `outputFeedbackOp`,
  `outputFeedbackCoordEquiv`, `outputFeedbackTargetDomain`
* `Papers.arxiv_2309_00093.outputFeedbackTargetSemigroup`, `outputFeedbackSemigroup`,
  `existsUnique_outputFeedbackSemigroup`, `outputFeedback_classicalPDESolution`
* `Papers.arxiv_2309_00093.outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_cond`,
  `outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_erfi_and_pos`
* `Papers.arxiv_2309_00093.outputFeedback_counterexample_neg_shifted_gamma`,
  `outputFeedback_sim_witness`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  Section 4 (`\label{section4}`, estimated-state control `\eqref{cs}`, closed-loop well-posedness
  and exponential stability theorem, and Subsection 4.1 simulation parameters).

## Formalization Notes

* Section 4 (`arXiv:2309.00093v1`, lines 1162--1167): pairing `\eqref{bound on c1}` with
  `\eqref{critera for c1}` inherits the omitted hypothesis `0 < γ` (alongside standing `0 < c₂`
  and `0 < o₂`), without which `o₂ + γ < 0` can occur
  (`outputFeedback_counterexample_neg_shifted_gamma`, repaired in
  `outputFeedbackSemigroup_isUniformlyExponentiallyStable_of_erfi_and_pos`).
-/

public section
