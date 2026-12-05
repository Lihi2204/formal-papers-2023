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

public import Papers.arxiv_2309_00093.Observer.RobinLaplacian
public import Papers.arxiv_2309_00093.Observer.TwoMeasurements
public import Papers.arxiv_2309_00093.Observer.SingleMeasurement

/-!
# Observer Design via Backstepping for the Coupled Parabolic–Elliptic System

Umbrella module re-exporting Section 3 (*Observer design*) of Alalabi and Morris (2023,
`arXiv:2309.00093v1`) in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `Papers.arxiv_2309_00093.Observer.RobinLaplacian`: one-dimensional Robin Laplacian
  $\Delta_\kappa w = w''$ with $w'(0) = 0$ and $w'(1) = \kappa w(1)$ for any $\kappa \in
  \mathbb{R}$, unique $C_0$-semigroup generation via Lumer--Phillips, polynomial boundary bumps,
  and `cosh` resolvent lifting.
* `Papers.arxiv_2309_00093.Observer.TwoMeasurements`: Subsection 3.1 observer using both
  boundary measurements $w(1, t)$ and $v(1, t)$, upper-triangular backstepping intertwining
  (`Theorem \ref{Theorem 11wv1}`), repaired exponential stability criterion
  `\eqref{critera for c1}`, counterexamples without `0 < o₂ + γ` or `0 ≤ α * β`, and the §3.3
  two-measurement simulation witness.
* `Papers.arxiv_2309_00093.Observer.SingleMeasurement`: Subsection 3.2 observer using only the
  parabolic boundary measurement $w(1, t)$, lower-triangular backstepping intertwining
  (`Theorem \ref{2newlabelTheorem17}`), Lyapunov exponential stability
  (`Theorem \ref{2newlabelTheorem18}`, Corollary `\eqref{c3w(1)}`), counterexample without `0 < γ`,
  the §3.3 single-measurement witness, and refutation of the literal printed `\eqref{c3w(1)}` at
  the §3.3 parameters.

## Main declarations

* `Papers.arxiv_2309_00093.robinH2Submodule`, `robinDomain`, `robinH2Equiv`, `robinLaplacian`,
  `robinLaplacianSemigroup`, `existsUnique_robinLaplacianSemigroup`
* `Papers.arxiv_2309_00093.obs2InjectionFun`, `obs2InjectionL2`, `obs2BdryGain`, `obs2ErrDomain`,
  `obs2EllipticOp`, `obs2EllipticOpInv`, `obs2ErrOp`, `obs2ErrSemigroup`,
  `observerBackstepping_intertwines_obs2ErrOp`, `obs2_classicalSolution_correspondence`,
  `obs2ErrSemigroup_isUniformlyExponentiallyStable_iff`,
  `obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos`,
  `obs2_counterexample_neg_shifted_gamma`, `obs2_counterexample_neg_coupling`, `obs2_sim_witness`
* `Papers.arxiv_2309_00093.obs1BdryGain`, `obs1ErrOp`, `obs1ErrSemigroup`,
  `existsUnique_obs1ErrSemigroup`, `obs1TargetFunctional`, `obs1TargetDomain`, `obs1TargetOp`,
  `obs1TargetSemigroup`, `backstepping_intertwines_obs1ErrOp`,
  `obs1_classicalSolution_correspondence`,
  `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_cond`,
  `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_norm_cond`,
  `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_cond`,
  `obs1_counterexample_neg_gamma`, `obs1_sim_witness`,
  `obs1_cor_c3w1_discrepancy_at_sim_params`, `obs1_erfi_witness`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  * Subsection 3.1 (`\label{Theorem 11wv1}`, `\eqref{equation57}`, `\eqref{critera for c1}`):
    `Observer.TwoMeasurements`.
  * Subsection 3.2 (`\label{2newlabelTheorem17}`,
    `\eqref{2newlabelequation74}`, `\eqref{2newlabel22}`, `\eqref{1c_3-w(1)}`, `\eqref{c3w(1)}`):
    `Observer.RobinLaplacian` and `Observer.SingleMeasurement`.
  * Subsection 3.3 (observer numerical simulation parameters): `obs2_sim_witness`,
    `obs1_sim_witness`, `obs1_cor_c3w1_discrepancy_at_sim_params`, `obs1_erfi_witness`.

## Formalization Notes

* Subsection 3.1, eq. `\eqref{critera for c1}` in `arXiv:2309.00093v1`: the stated equivalence for
  exponential stability of the two-measurement error dynamics omits the sign assumptions
  `0 < o₂ + γ` and `0 ≤ α * β` (`obs2_counterexample_neg_shifted_gamma`,
  `obs2_counterexample_neg_coupling`); under those assumptions the criterion holds
  (`obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos`).
* Subsection 3.2, `\label{2newlabelTheorem18}` (`\eqref{1c_3-w(1)}`) and Corollary `\eqref{c3w(1)}`
  in `arXiv:2309.00093v1`: the source omits `0 < γ`, without which `\eqref{1c_3-w(1)}` fails to
  imply stability (`obs1_counterexample_neg_gamma`).
* Subsection 3.2, Corollary `\eqref{c3w(1)}` and Subsection 3.3 in `arXiv:2309.00093v1`:
  `\eqref{c3w(1)}` prints $\sqrt{o_2 \pi / 2}$ in place of the $\sqrt{o_2 \pi / 8}$ bound from
  `\label{bounds on k, l}`. Although still a valid sufficient condition for `0 < γ, o₂`
  (`obs1_erfi_witness`), the literal printed inequality fails at the §3.3 simulation parameters
  $\gamma = \rho = 1$, $\alpha = \beta = o_2 = 1/2$ (`obs1_cor_c3w1_discrepancy_at_sim_params`),
  where `\eqref{1c_3-w(1)}` nonetheless holds (`obs1_sim_witness`).
-/

public section
