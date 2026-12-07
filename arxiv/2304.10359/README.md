# Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares Programming (`arXiv:2304.10359v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies and typographic notes identified while formalizing Yankai Lin, Michelle S. Chong, and Carlos Murguia's *"Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares Programming"* (`arXiv:2304.10359v1`, `root.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 1 (`\label{Prop1}`, Eq. `(12)`, Section IV, lines 228–234)

- **Source statement**: Proposition 1 (`root.tex:228-234`, `arXiv:2304.10359v1`) asserts that for $\dot{x} = f(x, a)$ (`(10)`), if a $C^1$ function $V : \mathbb{R}^{n_p + n_c} \to \mathbb{R}$ satisfies $\mathcal{T} \subseteq \mathcal{E}_a := \{x \mid V(x) \le 1\}$ and $\frac{\partial V}{\partial x} f(x, a) \le 0$ for all $x$ with $V(x) = 1$ and $a \in \mathcal{A}$, then $\mathcal{R}_a \subseteq \mathcal{E}_a$.
- **Note**: Non-strict boundary decrease on $\{V(x) = 1\}$ alone does not imply forward invariance of $\{V(x) \le 1\}$:
  - Even for polynomial $V$ and constant vector field $f$, trajectories can cross a boundary point where $\nabla V(x) = 0$. Theorem `counterexample_prop1_polynomial_1d` in [InvariantSetAnalysis.lean](Papers/arxiv_2304_10359/InvariantSetAnalysis.lean) proves for $n = 1$, $f(x, a) = 1$, $V(x) = (x_0 - 1)^3 + 1$, and $\mathcal{T} = \{0\}$ that $\mathcal{T} \subseteq \{V \le 1\}$ and $\frac{\partial V}{\partial x} f(x, a) = 0 \le 0$ whenever $V(x) = 1$, yet $\varphi(t) = t$ satisfies $V(\varphi(2)) = 2 > 1$.
  - Even when $\nabla V(x) \neq 0$ everywhere on $\{V = 1\}$, merely continuous $f$ (per Section III's continuity hypotheses on $f_p, g_p$) permits non-unique solutions that exit $\{V \le 1\}$. Theorem `counterexample_prop1_nondegenerate_grad_2d` proves for $n = 2$, $f(x, a) = (0, \sqrt{|x_1|})$, $V(x) = 1 + x_1$ ($\nabla V = (0, 1) \neq 0$), and $\mathcal{T} = \{0\}$ that $\nabla V \cdot f = 0$ on $\{V = 1\}$, yet $\varphi(t) = (0, t^2/4)$ exits $\{V \le 1\}$ at $t = 2$.
- **Repairs**: Two sharp sufficient conditions are proved in [InvariantSetAnalysis.lean](Papers/arxiv_2304_10359/InvariantSetAnalysis.lean):
  1. Strict boundary decrease $\frac{d}{dt} V(\varphi(t)) < 0$ whenever $V(\varphi(t)) = 1$ (`invariant_sublevelOne_of_strict_boundary_deriv`).
  2. Global Grönwall/S-procedure margin $\frac{\partial V}{\partial x} f(x, a) \le -\lambda_3(x, a)(V(x) - 1)$ on $\{(x, a) \mid A(x, a) \ge 0\}$ (`invariant_polySublevelOne_of_gronwall_margin`), which is directly certified by the third SOS condition of Theorem 1 and Theorem 2 without requiring strictness or $\nabla V \neq 0$.

### 2. Corollary 1 (`\label{C1}`, Eq. `(14)`, lines 255–267) and Corollary 2 (`\label{C2}`, Eq. `(18)`, lines 326–338)

- **Source statements**: Both Corollary 1 (`root.tex:255-267`) and Corollary 2 (`root.tex:326-338`) state the ellipsoidal enclosure SOS constraint as
  $$x^\top P x - \lambda_5 (1 - V(x)) \in \Sigma[x]$$
  and state that minimizing $-\log\det(P)$ yields the ellipsoid $\mathcal{E}_P := \{x \mid x^\top P x \le 1\}$ of minimal volume containing $\mathcal{E}_a$ (or $\tilde{\mathcal{R}}_a$).
- **Discrepancies**:
  1. **Constraint sign**: By Lemma 1, $x^\top P x - \lambda_5(1 - V(x)) \in \Sigma[x]$ certifies $V(x) \le 1 \implies x^\top P x \ge 0$ rather than $x^\top P x \le 1$, holding trivially for every $P \succ 0$ with $\lambda_5 = 0$ (making $-\log\det(P) \to -\infty$ unbounded below) without ensuring $\mathcal{E}_a \subseteq \mathcal{E}_P$ or $\mathcal{R}_a \subseteq \mathcal{E}_P$. This is proved in `counterexample_cor1_printed_constraint` ([InvariantSetAnalysis.lean](Papers/arxiv_2304_10359/InvariantSetAnalysis.lean)), `printed_ellipsoid_sos_counterexample`, and the closed-loop witness `counterexample_cor2_printed_reachableSet` ([SecondarySynthesis.lean](Papers/arxiv_2304_10359/SecondarySynthesis.lean)).
  2. **Minimal-volume scope**: Even after correcting the fourth constraint, minimal volume holds at a global minimizer (`IsLeast`) of $-\log\det(P)$ over the feasible set of the repaired SOS program (minimizing volume among SOS-certified enclosing ellipsoids $\mathcal{E}_P$ of $\mathcal{E}_a$), rather than for an arbitrary feasible solution or over all ellipsoids containing $\mathcal{R}_a$ itself.
- **Repairs**: Replacing the fourth constraint with $(1 - x^\top P x) - \lambda_5(1 - V(x)) \in \Sigma[x]$ restores $\mathcal{E}_a \subseteq \mathcal{E}_P$ and $\mathcal{R}_a \subseteq \mathcal{E}_P$ (`repaired_cor1_safety_and_volume` in [InvariantSetAnalysis.lean](Papers/arxiv_2304_10359/InvariantSetAnalysis.lean), `repaired_ellipsoid_synthesis_safety` in [SecondarySynthesis.lean](Papers/arxiv_2304_10359/SecondarySynthesis.lean)), and exact minimal Lebesgue volume at any `IsLeast` minimizer of $-\log\det(P)$ over the repaired SOS feasible set is proved via `volume_ellipsoidSet_le_iff_neg_log_det_le` in `repaired_cor1_minimal_volume` and `repaired_cor2_minimal_volume`.

### 3. Section VI Numerical Example (`\label{sec5}`, Eq. `(20)`, line 374)

- **Source statement**: In Section VI (`root.tex:374`), the admissible attack set for system `(20)` is printed as $A(x, a) = A(a) = 1 - a_1^2 + a_2^2 \ge 0$.
- **Note**: With $+a_2^2$, $a_2$ is unbounded above ($A(a) \ge 1 - a_1^2 \ge 0$ whenever $|a_1| \le 1$, regardless of $|a_2|$), allowing admissible trajectories initialized at $(0, 0)$ to exit both $\mathcal{S} = \{x \mid 1.3 - x_1^2 - x_2^2 \ge 0\}$ and $\{x \mid 1.49 - x_1^2 - x_2^2 \ge 0\}$ under both the primary-only dynamics and the reported secondary controller $h_s(x_2) = -0.31761 x_2^3 - 1.2534 x_2$ (`example20_printed_attack_unsafe` and `example20_printed_attack_reachable_not_subset` in [NumericalSimulation.lean](Papers/arxiv_2304_10359/NumericalSimulation.lean)).
- **Formalization**: Using the norm-bounded attack constraint $A(a) = 1 - a_1^2 - a_2^2 \ge 0$ restores the paper's numerical results: `example20_primary_relaxed_sosCert` proves an exact rational SOS certificate for $(V_1, \gamma = 0.19)$ certifying $\mathcal{R}_a \subseteq \{s + 0.19 \ge 0\}$, and `example20_secondary_sosCert` / `example20_secondary_ellipsoidCert` prove exact rational SOS certificates for $(h_s, V_2, P_2)$ certifying $\tilde{\mathcal{R}}_a \subseteq \mathcal{E}_a \subseteq \mathcal{S}$ and $\tilde{\mathcal{R}}_a \subseteq \mathcal{E}_{P_2}$.

### 4. Minor Typographic Notes

- **Section III (`root.tex:138`)**: The codomain of $g_p$ is printed as $\mathbb{R}^{n_u}$ rather than the matrix space $\mathbb{R}^{n_p \times n_u}$ used in `(2)` and Assumption 1 (`g(x) \in \mathbb{R}^{(n_p + n_c) \times n_s}[x]`). Formalized as `(Fin np → ℝ) → Matrix (Fin np) (Fin nu) ℝ` in `ControlPlant`.
- **Section V, Remark 5 (`root.tex:357`)**: The text prints `(\ref{sosT1-mod})` (Eq. `(15)`) where the argument refers to feasibility of the secondary slack problem `(\ref{sosT2-mod})` (Eq. `(19)`) at $h_s = 0$ (`isSlackSecondarySOSCert_zero_of_primary`).

## Source & Attribution

- **Title**: *Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares Programming*
- **Author(s)**: Yankai Lin, Michelle S. Chong, Carlos Murguia
- **Copyright**: Copyright © 2023 Yankai Lin, Michelle S. Chong, Carlos Murguia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.10359 (`arXiv:2304.10359v1`, `arXiv:2304.10359v1`, dated April 20, 2023); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Yankai Lin, Michelle S. Chong, and Carlos Murguia's paper *"Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares Programming"* (`arXiv:2304.10359v1`) inside `namespace Papers.arxiv_2304_10359`.

Sum-of-squares certificates, bounded-degree SOS cones, and PSD Gram-matrix SDP characterizations are stated on the shared `Optimization.SumOfSquares` carriers (`IsSumSq`, `IsBoundedDegreeSOS`, `BoundedDegreeIndex`, `gramPoly`, `ProperCone.psdCone`), together with `MvPolynomial`, `Matrix.PosDef`, `MeasureTheory.volume`, and Grönwall's inequality. All compiled statements of Sections II–VI are formalized, with compiling counterexamples and adjusted formulations for three statement discrepancies (Proposition 1, Corollaries 1–2, and Section VI Eq. `(20)`) documented in `## Formalization Notes`.

## Module Inventory

1. **[Preliminaries.lean](Papers/arxiv_2304_10359/Preliminaries.lean)** (Sections II–III, early Section IV)
   - Standard SOS programs (`sosAffineFamily`, `sosProgramFeasibleSet`, `boundedSOSProgramFeasibleSet`), convexity, and positive-semidefinite Gram-matrix SDP equivalence (`mem_boundedSOSProgramFeasibleSet_iff_exists_posSemidef`, `mem_boundedSOSProgramFeasibleSet_iff_exists_mem_psdCone`, `isLeast_boundedSOSProgram_iff_gramSDP`).
   - Lemma 1 polynomial S-procedure (`s_procedure`, `s_procedure_single`, `s_procedure_sublevelOne`).
   - State-attack polynomial calculus, ellipsoids `ellipsoidSet`, formal Lie derivatives `polyLieDeriv`, and analytical trajectory chain rule (`hasDerivWithinAt_eval_along_polyField`).
   - Plant and primary-secondary closed-loop dynamics (`ControlPlant`, `IsRegularControlPlant`, `DynamicPrimaryController`, `interconnected_closedLoop_eq`, `stateFeedback_closedLoop_eq`), Assumption 1 (`HasPolynomialClosedLoop`, `hasPolynomialClosedLoop_of_mvPolynomial`), Definition 1 safety (`IsSafeDrivenSystem`), and Definition 2 forward reachable sets (`reachableSet`, `isSafeDrivenSystem_iff_reachableSet_subset`).
   - Concrete non-vacuity witnesses (`isRegularControlPlant_benchmarkNonlinearPlant`, `hasPolynomialClosedLoop_benchmarkNonlinearPlant`).
2. **[InvariantSetAnalysis.lean](Papers/arxiv_2304_10359/InvariantSetAnalysis.lean)** (Section IV)
   - Proposition 1 counterexamples (`counterexample_prop1_polynomial_1d`, `counterexample_prop1_nondegenerate_grad_2d`) and repaired invariance theorems (`invariant_sublevelOne_of_strict_boundary_deriv`, `invariant_polySublevelOne_of_gronwall_margin`).
   - Theorem 1 primary safety certificate (`IsPrimarySafetySOSCert`, `reachableSet_subset_polySuperlevelSet_of_sosCert`, `primary_safety_of_sosCert`).
   - Exact ellipsoid Lebesgue volume (`volume_ellipsoidSet`, `volume_ellipsoidSet_le_iff_neg_log_det_le`), Corollary 1 printed-constraint counterexample (`counterexample_cor1_printed_constraint`), and repaired minimal-volume enclosure (`IsEllipsoidSafetySOSCert`, `repaired_cor1_safety_and_volume`, `repaired_cor1_minimal_volume`).
   - Eq. `(15)` slack-relaxed feasibility (`IsSlackPrimarySOSCert`), block convexity (`convex_slackMultiplierFeasibleSet`, `convex_slackLyapunovFeasibleSet`), alternating search monotonicity (`alternating_search_step_monotone`, `alternating_search_sequence_antitone`), Remark 3 non-convergence witness (`alternating_search_nonconvergent_witness`), Remark 4 warm start (`IsPrimarySafetySOSCert.toEllipsoidSafetySOSCert`), and non-vacuity witness (`witness_isEllipsoidSafetySOSCert`).
3. **[SecondarySynthesis.lean](Papers/arxiv_2304_10359/SecondarySynthesis.lean)** (Section V)
   - Secondary output-feedback closed-loop vector field and `MvPolynomial.aeval` polynomial realization (`secondaryClosedLoopField`, `secondaryClosedLoopField_eq_stackState`, `secondaryClosedLoopPoly`, `evalPolyField_secondaryClosedLoopPoly`).
   - Theorem 2 secondary synthesis SOS safety (`IsSecondarySynthesisSOSCert`, `secondary_safety_of_sosCert`).
   - Corollary 2 printed-constraint counterexamples (`printed_ellipsoid_sos_counterexample`, `counterexample_cor2_printed_reachableSet`) and repaired minimal-volume enclosure (`IsRepairedEllipsoidSynthesisSOSCert`, `repaired_ellipsoid_synthesis_safety`, `repaired_cor2_minimal_volume`, `IsSecondarySynthesisSOSCert.toRepairedEllipsoidSynthesisSOSCert`).
   - Eq. `(19)` joint block convexity in `(h_s, λ)` (`convex_slackSecondaryFixedVSet`) and `(V, λ₂, λ₄, ε)` (`convex_slackSecondaryFixedControllerSet`), alternating search monotonicity (`alternatingSearch_slack_monotone`), Remark 5 primary initialization (`isSlackSecondarySOSCert_zero_of_primary`), and the Section V counterexample showing safety without asymptotic stability of the origin (`safety_without_origin_asymptotic_stability`).
4. **[NumericalSimulation.lean](Papers/arxiv_2304_10359/NumericalSimulation.lean)** (Section VI)
   - Second-order cubic closed-loop system `(20)` (`example20Plant`, `isRegularControlPlant_example20Plant`, `example20Primary`, `example20Cs`, `example20Eu`, `example20DriftPoly`, `example20InputMatrixPoly`, `example20XsPoly`, `example20_initSet_eq_singleton_zero`).
   - Printed-attack counterexample for `A(a) = 1 - a₁² + a₂² ≥ 0` (`example20_printed_attack_unsafe`, `example20_printed_attack_reachable_not_subset`).
   - Exact rational SOS certificates under the repaired norm-bounded attack constraint `1 - a₁² - a₂² ≥ 0`: primary relaxed certificate (`example20_primary_relaxed_sosCert`, `example20_V1_not_subset_safe`) and secondary synthesis and ellipsoid certificates (`example20_secondary_sosCert`, `example20_secondary_ellipsoidCert`).
