# Weakly Coupled Systems of Eikonal Equations in Path-Planning Problems (`arXiv:2310.02966v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Maria Teresa Chiri, Kenneth D. Czuprynski, and Ludmil T. Zikatanov**,
*"Weakly coupled systems of eikonal equations in path-planning problems"* (`arXiv:2310.02966v2`,
submitted 2023-10-04, updated 2024-05-20; arXiv metadata title *"Weakly coupled systems of
eikonal equations for autonomous vehicles"*).

## Formalization Notes

The items below record four statement-level discrepancies and hypothesis clarifications identified
while formalizing **Maria Teresa Chiri, Kenneth D. Czuprynski, and Ludmil T. Zikatanov**,
*"Weakly coupled systems of eikonal equations in path-planning problems"* (`arXiv:2310.02966v2`),
together with compiling counterexamples on canonical carriers in
`Papers/arxiv_2310_02966/Errata.lean` and sharp formalized statements in
`Papers/arxiv_2310_02966/Comparison.lean` and `Papers/arxiv_2310_02966/Examples.lean`.

---

### 1. Theorem 1 (Comparison Principle, Section III): Strict Positivity of Coupling Rates $\phi_1, \phi_2 > 0$

- **Compiled source statement**: Theorem 1 (Section III) assumes only that the mode-transition
  rates $\phi_1, \phi_2 : \Omega \to [0, \infty)$ are continuous and nonnegative, whereas Section II
  specifies $\phi_1, \phi_2 : \Omega \to (0, \infty)$.
- **Note**: In Case 3 of the proof of Theorem 1, the argument uses strict positivity
  $\phi_1(x_0) > 0$ after obtaining $\phi_1(x_0)\eta \le (\delta - 1)(K_1(\bar{x}) + \lambda(\bar{x})R(\bar{x})) + o_\varepsilon(1)$.
  When $\phi_1 \equiv 0$, the first equation of Eq. (3) decouples from $u_2$ and becomes
  $|\nabla u_1| f_1(x) = K_1(x) + \lambda(x) R(x)$. If $K_1 = \lambda = R \equiv 0$ and $v_1$ is a
  classical supersolution dipping below $u_1 \equiv 0$ in the interior while remaining $\ge 0$ on
  $\partial\Omega$, then $u \le v$ holds on $\mathcal{A} \cup \partial\Omega$ (with
  $\mathcal{A} = \emptyset$) while $u_1(x_0) > v_1(x_0)$ in $\Omega$.
- **Lean counterexample**: `Papers.arxiv_2310_02966.errata_cp_counterexample_zero_coupling` in
  `Papers/arxiv_2310_02966/Errata.lean` takes $\Omega = (0, 2) \times (0, 1)$, $\phi_1 \equiv 0$,
  $\phi_2 \equiv 1$, $\lambda = R = K_1 \equiv 0$, $K_2 = f_1 = f_2 \equiv 1$, $\mathcal{A} = \emptyset$,
  $u \equiv (0, 1)$, and $v(x) = (w(x), w(x) + 1)$ with
  $w(x) = -\sin(\pi x_1 / 2)\sin(\pi x_2)$, where $u \le v$ componentwise on $\partial\Omega$ yet
  $v(1, 1/2)_1 = -1 < 0 = u(1, 1/2)_1$.
- **Formalized statement**: `Papers.arxiv_2310_02966.comparison_principle` and
  `Papers.arxiv_2310_02966.comparison_principle_of_pos_speeds` in
  `Papers/arxiv_2310_02966/Comparison.lean` require $0 < \phi_1(x)$ and $0 < \phi_2(x)$ on
  $\overline{\Omega}$.

---

### 2. Theorem 1 (Comparison Principle, Section III): Regularity of Speed Functions $f_1, f_2$

- **Compiled source statement**: Theorem 1 (Section III) states no regularity or strict positivity
  hypothesis on the speed functions $f_1, f_2 : \Omega \to [0, \infty)$.
- **Note**: In Case 2 of the proof of Theorem 1, the doubling-of-variables estimate uses
  $|p_\varepsilon| |f_1(\bar{x}) - f_1(\bar{y})| \to 0$ with
  $|p_\varepsilon| = |\bar{x} - \bar{y}| / \varepsilon^2$, where the penalization bound yields
  $|\bar{x} - \bar{y}|^2 / \varepsilon^2 \to 0$ rather than $|\bar{x} - \bar{y}| / \varepsilon^2 \to 0$.
  When $f_1 = f_2$ is only Hölder continuous and vanishes on a Cantor set, comparison can fail
  even when $\phi_1, \phi_2 \equiv 1 > 0$ and $\mathcal{A} = \emptyset$.
- **Lean counterexample**: `Papers.arxiv_2310_02966.errata_cp_counterexample_non_lipschitz_speed`
  in `Papers/arxiv_2310_02966/Errata.lean` constructs $\Omega = (0, 1) \subset \mathbb{R}$,
  $f_1(x) = f_2(x) = \mathrm{dist}(x, \mathcal{C})^{1/4}$ (where $\mathcal{C} \subset [0, 1]$ is
  the middle-thirds Cantor set), $\phi_1 = \phi_2 = \lambda = R = K_1 = K_2 \equiv 1$,
  $\mathcal{A} = \emptyset$, $M = F_{\mathrm{sup}}(1) > 0$ (`cantorSuper 1`),
  $u(x) = (-M(1 - \psi(x)), -M(1 - \psi(x)))$ built from the Cantor–Lebesgue staircase
  $\psi = \mathrm{TauCeti.cantorFunction}$, and
  $v(x) = (F_{\mathrm{sup}}(\mathrm{clamp}_{[0,1]}(x)) - M, F_{\mathrm{sup}}(\mathrm{clamp}_{[0,1]}(x)) - M)$
  built from the singular supersolution $F_{\mathrm{sup}} = \mathrm{cantorSuper}$
  (`Papers/arxiv_2310_02966/CantorSingular.lean`), where $u(0) = v(0) = (-M, -M)$,
  $u(1) = v(1) = (0, 0)$, yet $v_1(1/3) = (3^{-3/4} - 1)M < -M/2 = u_1(1/3)$.
- **Formalized statements**: `Papers.arxiv_2310_02966.comparison_principle` (`Comparison.lean`)
  assumes $f_1, f_2$ are Lipschitz continuous on $\overline{\Omega}$, and
  `Papers.arxiv_2310_02966.comparison_principle_of_pos_speeds` (`Comparison.lean`) covers
  arbitrary continuous speeds that are strictly positive ($0 < f_i(x)$) on $\overline{\Omega}$.

---

### 3. Lemma 1 (Section III): Uniform Positive Lower Bound $f_i \ge c_0 > 0$ and Additional Regularity/Domain Hypotheses

- **Compiled source statement**: Lemma 1 (Section III) states that every bounded upper
  semicontinuous viscosity subsolution $u \in \mathrm{USC}(\Omega)$ of Eq. (3) is Lipschitz
  continuous on $\Omega$, assuming only $f_i \ge 0$ (Section II).
- **Note**: The proof bounds $|\nabla u_i| \le C_i / f_i(x)$ in the viscosity sense,
  which yields a finite Lipschitz constant on $\Omega$ only when $f_i$ is bounded below by a
  strictly positive constant $c_0 > 0$. If $f_i(x) \to 0$ as $x \to \partial\Omega$, a bounded
  viscosity subsolution can have unbounded slope near $\partial\Omega$.
- **Lean counterexample**: `Papers.arxiv_2310_02966.errata_lemma1_counterexample` in
  `Papers/arxiv_2310_02966/Errata.lean` takes $\Omega = (0, 2) \times (0, 1)$,
  $f_1(x) = f_2(x) = 2\sqrt{\max(0, x_1)} > 0$ on $\Omega$,
  $\phi_1 = \phi_2 = \lambda = R = K_1 = K_2 \equiv 1$, and
  $u(x) = (\sqrt{\max(0, x_1)}, \sqrt{\max(0, x_1)})$, which is bounded ($0 \le u_i(x) \le \sqrt{2}$)
  and satisfies $|\nabla u_i(x)| f_i(x) = 1$ classically on $\Omega$, yet fails to be Lipschitz on
  $\Omega$ or $\overline{\Omega}$.
- **Formalized statement and additional hypotheses**:
  `Papers.arxiv_2310_02966.lipschitz_of_isViscositySubsolution` in
  `Papers/arxiv_2310_02966/Comparison.lean` formalizes Lemma 1 directly for bounded upper
  semicontinuous viscosity subsolutions (`Bornology.IsBounded (u '' Ω)` and componentwise
  `UpperSemicontinuousOn` on $\Omega$) and establishes global Lipschitz continuity on $\Omega$,
  making explicit three standing/geometric hypotheses needed for the result:
  1. A uniform positive lower bound $0 < c_0 \le f_i(x)$ on $\Omega$ (needed by the counterexample
     above);
  2. Convexity of the open domain $\Omega$ (`Convex ℝ Ω`), so that the interior viscosity
     gradient bound integrates along straight-line segments inside $\Omega$ to a global Lipschitz
     bound; and
  3. Explicit boundedness of the coefficients $\phi_1, \phi_2, \lambda, R, K_1, K_2$ on $\Omega$,
     making explicit the compact-domain boundedness invoked in Lemma 1's proof (including $R$,
     which is omitted from the list in the proof text).

---

### 4. Example 1 (Section III, system Eq. (7)): Sign in $\min\{1 - x^2, x^2 + C\}$ for $C \in (0, 1)$

- **Compiled source statement**: In Example 1 (Section III), which studies the one-dimensional
  system Eq. (7) on $\Omega = (-1, 1)$ with boundary data $u_i(\pm 1) = 0$ and Aubry condition
  $u_i(0) = 1/2$, the prose of Example 1 writes $u_i(x) = \min\{1 - x^2, x^2 - C\}$ for
  $C \in (0, 1)$ and $u_i(x) = \min\{1 - x^2, x^2 - \frac{1}{2}\}$ for $u_i(0) = 1/2$.
- **Note**: For $C \in (0, 1)$, evaluating $\min\{1 - x^2, x^2 - C\}$ at $x = 0$ yields
  $\min\{1, -C\} = -C < 0$ (and $\min\{1 - 0^2, 0^2 - \frac{1}{2}\} = -1/2 \neq 1/2$). The intended
  viscosity solution family of Eq. (7) on $C \in (0, 1)$ satisfying $u_i(\pm 1) = 0$ and
  $u_i(0) = C$ is $u_i(x) = \min\{1 - x^2, x^2 + C\}$ (with $C = 1/2$ giving $u_i(0) = 1/2$).
- **Lean counterexample**: `Papers.arxiv_2310_02966.errata_example1_sign` in
  `Papers/arxiv_2310_02966/Errata.lean` verifies $\min(1 - 0^2, 0^2 - C) = -C \neq C$ for all
  $C \in (0, 1)$ and $\min(1 - 0^2, 0^2 - 1/2) = -1/2 \neq 1/2$.
- **Formalized definition and theorems**: `Papers.arxiv_2310_02966.example1FamilySol`
  ($x \mapsto (\min(1 - x^2, x^2 + C), \min(1 - x^2, x^2 + C))$ for $C \in (0, 1)$),
  `example1_family_isViscositySolution`, `example1_nonuniqueness_without_aubry_bc`, and
  `example1_unique_with_aubry_bc` in `Papers/arxiv_2310_02966/Examples.lean`.

## Source & Attribution

- **Title**: *Weakly coupled systems of eikonal equations in path-planning problems* (arXiv metadata title: *Weakly coupled systems of eikonal equations for autonomous vehicles*)
- **Author(s)**: Maria Teresa Chiri, Kenneth D. Czuprynski, Ludmil T. Zikatanov
- **Copyright**: Copyright © 2023 Maria Teresa Chiri, Kenneth D. Czuprynski, Ludmil T. Zikatanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.02966v2 (`arXiv:2310.02966v2`, submitted 2023-10-04, updated 2024-05-20); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All analytical definitions, viscosity solution characterizations, comparison principles,
Lipschitz regularity theorems, artificial-viscosity and streamline-diffusion finite element
formulations, coercivity and discrete well-posedness theorems, analytical examples, and
standing-assumption-compliant counterexamples and repairs for the four source discrepancies
documented in `## Formalization Notes` are formalized in Lean 4 **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or
open-conjecture assumptions.

**Scope boundary**: The numerical simulations in Sections IV–V using the Multigraph 2.1 algebraic
multilevel solver and homotopy $\varepsilon \to 0$ continuation plots are discrete computational
experiments in the source paper and are not formalized as PDE convergence theorems; the finite
element discretization, weak formulation, coercivity, and unique discrete solvability for fixed
artificial viscosity $\varepsilon > 0$ are formalized in `StreamlineDiffusion.lean` and
`StreamlineWellPosedness.lean`.

## Module Architecture & Section Mapping

| Module | Source Section (`arXiv:2310.02966v2`) | Key Declarations (`namespace Papers.arxiv_2310_02966`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2310_02966/Model.lean` | Sections II & III, Eqs. (1)–(5), Definition 1 | `couplingMatrix`, `couplingMatrix_row_sum`, `couplingMatrix_det`, `aubrySet`, `SatisfiesEikonalBC`, `IsAdmissibleTrajectory`, `mode1ExpectedCost`, `mode2ExpectedCost`, `mode1_classicalSubsolution_trajectory_ineq`, `mode1_classicalSubsolution_verification`, `mode2_classicalSubsolution_verification`, `IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution`, `isViscositySubsolution_iff_touchesFromAboveOn`, `isViscositySupersolution_iff_touchesFromBelowOn`, `isViscositySolution_of_classical` |
| `Papers/arxiv_2310_02966/Comparison.lean` | Section III, Theorem 1 & Lemma 1 | `comparison_principle`, `comparison_principle_of_pos_speeds`, `eq_of_isViscositySolution`, `eq_of_isViscositySolution_of_aubrySet_empty`, `lipschitz_of_isViscositySubsolution` |
| `Papers/arxiv_2310_02966/StreamlineDiffusion.lean` | Section IV & Subsection IV-A, Eqs. (8)–(16) | `unitGradDir`, `taylor_linearization_norm`, `IsAugmentedClassicalSolution`, `IsLinearizedClassicalSolution`, `isAugmentedClassicalSolution_iff_linearized_unitGradDir`, `zeroOnSubsetSubmodule`, `affineTrialSpace`, `affineTrialEquiv`, `streamlineNu`, `streamlineTest`, `stabilizedDiffTensor`, `quadForm_stabilizedDiffTensor_ge`, `streamlineBilin`, `convection_streamline_identity` |
| `Papers/arxiv_2310_02966/StreamlineWellPosedness.lean` | Subsection IV-A, Eqs. (15)–(17) | `p1_grad_const_on_interior`, `green_viscous_streamline_ibp`, `coupledStreamlineForm`, `coupledStreamlineRHS`, `coupledStreamlineWeakForm_iff`, `coupledStreamlineForm_coercive`, `existsUnique_coupledStreamlineSolution`, `existsUnique_coupledStreamlineSolution_affine`, `streamlineBilin_sub_couplingBilin_eq_streamlineRHS_of_classical`, `coupledStreamlineWeakForm_of_classical_galerkin` |
| `Papers/arxiv_2310_02966/CantorSingular.lean` | Auxiliary analysis for `Errata` | `clamp01`, `cantorSuper`, `continuous_cantorSuper`, `contDiffOn_cantorSuper`, `cantorSuper_not_touchesFromBelow` |
| `Papers/arxiv_2310_02966/Errata.lean` | Section III (counterexample witnesses for Formalization Notes 1–4) | `errata_cp_counterexample_zero_coupling`, `errata_cp_counterexample_non_lipschitz_speed`, `errata_lemma1_counterexample`, `errata_example1_sign` |
| `Papers/arxiv_2310_02966/Examples.lean` | Section III, Example 1 and Eq. (7) | `example1Domain`, `example1FamilySol`, `example1_aubrySet_eq_singleton`, `example1_family_isViscositySolution`, `example1_nonuniqueness_without_aubry_bc`, `example1_unique_with_aubry_bc`, `example1_no_solution_at_two` |
| `Papers/arxiv_2310_02966/RoadScenario.lean` | Section V, Numerical Example | `roadScenarioDomain`, `roadScenarioGoalDepot`, `roadScenarioPhi1`, `roadScenario_aubrySet_eq_empty`, `roadScenario_uniqueness` |

## Formalization Notes Summary

Four statement-level hypotheses or formula signs in the source preprint (`arXiv:2310.02966v2`)
require sharpening or clarification so that the corresponding theorems and example formulas hold
unconditionally; each discrepancy is documented with a compiling Lean counterexample on canonical
carriers and its formalized statement (including the uniform lower speed bound, convexity, and
coefficient boundedness hypotheses used in Lemma 1) in `## Formalization Notes`.
