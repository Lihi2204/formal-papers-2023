# Nonlinear Stationary Differential Equations with Fractional Order $1 < \alpha < 2$ on Metric Star Graphs

Lean 4 formalization of K. K. Sabirov's preprint *"Nonlinear stationary differential equations with fractional order $1<\alpha<2$ on metric star graphs"* (`arXiv:2311.02993`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below concern compiled LaTeX in `main.tex` (`arXiv:2311.02993`), accompanied by compiling Lean 4 counterexamples in [Errata.lean](Papers/arxiv_2311_02993/Errata.lean).

1. **Definition 2 (`\label{rlfd1}`, Section 2, lines 41 and 45 of `arXiv:2311.02993`):**
   The general Riemann–Liouville derivatives of order $\alpha$ ($\mathrm{Re}(\alpha) \ge 0$, $n = [\mathrm{Re}(\alpha)] + 1$) are printed with prefactor $1/\Gamma(1 - \alpha)$ rather than $1/\Gamma(n - \alpha)$. For $0 < \alpha < 1$ ($n = 1$) the two agree, whereas for $1 < \alpha < 2$ ($n = 2$) they differ by $1 - \alpha \neq 1$. Formalized via `MeasureTheory.riemannLiouvilleDerivOrder` with prefactor $1/\Gamma(n - \alpha)$, and demonstrated by `erratum_def2_prefactor` at $\alpha = 3/2$ on $y(t) = t^2$ at $x = 1$.

2. **Exact homogeneous amplitude subscript and sign (`\label{esol2}`, Section 4, line 92; lines 81 and 112 of `arXiv:2311.02993`):**
   Equation `\label{esol2}` writes $\lambda$ without the bond subscript $\lambda_j$, and the standing hypothesis writes $\lambda \neq 0$ rather than $\lambda_j > 0$. Positivity $\lambda_j > 0$ is needed both to avoid non-real roots in $\lambda_j^{1/(m_j-1)}$ and $\lambda_j^{m_j/(m_j-1)}$ for fractional or odd-integer $m_j$ (e.g. $m_j = 3$ with $\lambda_j = -1$, where the radicand is negative) and to satisfy the symmetric coupling $\lambda_1 = \lambda_2 + \lambda_3$ with non-constant $\lambda_j$. Counterexamples: `erratum_esol2_unsubscripted_lambda` and `erratum_esol2_negative_lambda`.

3. **Bond-length exponent in `\label{streq2}` (Section 4, lines 98–99 of `arXiv:2311.02993`):**
   Applying the generalized Kirchhoff rule `\label{bc2}` uses the $(\alpha - 1)$-order derivative $D_{0,x}^{\alpha-1} y_j$, which evaluates at $x = L_j$ to $\frac{\Gamma(\gamma_j)}{\Gamma(\gamma_j - \alpha + 1)} L_j^{\gamma_j - \alpha}$ where $\gamma_j - \alpha = \frac{\beta_j + m_j\alpha}{1 - m_j} + 1$. Equation `\label{streq2}` omits $-\alpha$ from the exponent of $L_j$, printing $\frac{\beta_j + \alpha}{1 - m_j} + 1 = \gamma_j$ instead of $\frac{\beta_j + m_j\alpha}{1 - m_j} + 1$. Counterexample: `erratum_streq2_missing_alpha`, constructing a genuine homogeneous solution on $\mathrm{Fin}\ 3$ with $L_0 < 1 = L_1 = L_2$ that satisfies the true Kirchhoff condition `HomogKirchhoffCompat` while violating the printed exponent equation `PrintedHomogKirchhoffCompat`.

4. **Implicit compatibility hypotheses in Theorem 1 (Section 3, line 83; Section 4, lines 95–105 of `arXiv:2311.02993`):**
   Theorem 1 is stated unconditionally on $(\beta_j, m_j, L_j, \lambda_j)$ and describes `\label{streq1}`–`\label{streq2}` as a system with respect to $\lambda_j$. However, `\label{streq1}` does not involve $\lambda_j$ and constrains $(\beta_j, m_j, L_j)$ independently; when `\label{streq1}` fails (e.g. $m = 2$, $\beta = -5$, $L = (1, 2, 2)$), the exact profile `\label{esol2}` fails weight continuity for every choice of $\lambda_j > 0$ (`erratum_theorem1_unconditional`). Even when `\label{streq1}` holds (e.g. $m = 2$, $\beta = -5$, $L = (1, 1, 1)$), choices of $\lambda$ failing `\label{streq2}` such as $\lambda = (1, 1, 1)$ fail generalized Kirchhoff flux (`erratum_theorem1_kirchhoff_necessity`). Formalized Theorem 1 (`theorem_1`) makes `HomogLengthCompat` and `HomogKirchhoffCompat` explicit hypotheses, and `symmetric_homog_exists_solution` verifies that they hold automatically in the symmetric specialization.

5. **Denominator and exponent in `\label{streq4}` and implicit hypotheses in Theorem 2 (Section 5, lines 116, 129, and 135 of `arXiv:2311.02993`):**
   Equation `\label{streq4}` prints the coefficient from $D_{0,x}^\alpha y_j$ ($\frac{\Gamma(\gamma_j)}{\Gamma(\gamma_j - \alpha)} L_j^{\gamma_j - \alpha - 1}$) rather than the coefficient from $D_{0,x}^{\alpha - 1} y_j$ ($\frac{\Gamma(\gamma_j)}{\Gamma(\gamma_j - \alpha + 1)} L_j^{\gamma_j - \alpha}$). Unlike the symmetric case where the common extra factor $(\gamma - \alpha) / L$ cancels across all bonds, the two expressions diverge when $\gamma_j - \alpha$ varies across bonds, even when $L = (1, 1, 1)$ (`erratum_streq4_order_alpha`). Moreover, Theorem 2 requires amplitude-equation solvability (`A j > 0`, `SatisfiesAmplitudeEq`) — for instance, with $\alpha = 3/2$, $\beta = -5$, $m = 2$, $L = 1$, $\lambda = (2, 1, 1)$, and $b_j = 100$, `\label{treq1}` has no real root and no power-law solution exists (`erratum_theorem2_amplitude_unsolvable`) — as well as the vertex compatibility conditions (`InhomogWeightCompat`, `InhomogKirchhoffCompat`), which fail e.g. at $b = 0$, $L = (1, 2, 2)$ for every choice of $\lambda_j > 0$ even though positive roots $A_j > 0$ exist (`erratum_theorem2_unconditional`).

6. **Implicit weighted-amplitude matching in the symmetric inhomogeneous case (Section 5, line 131 of `arXiv:2311.02993`):**
   Line 131 claims that setting $m_j = m$, $\gamma_j = \gamma$, $L_j = L$, and $\lambda_1 = \lambda_2 + \lambda_3$ suffices to solve `\label{streq3}`–`\label{streq4}`. However, unlike the homogeneous case where $\lambda_j^{1/(m-1)} A_j$ cancels $\lambda_j$, here $A_j$ solves `\label{treq1}` ($\Gamma(\gamma - \alpha)(\lambda_j A_j^m + b_j) - \Gamma(\gamma) A_j = 0$), so `\label{streq3}` additionally requires $\lambda_j^{1/(m-1)} A_j = \lambda_k^{1/(m-1)} A_k$ across all bonds $j, k$. For $\alpha = 3/2$, $\beta = -5$, $m = 2$, $L = 1$, $\lambda = (3, 1, 2)$, and $b = (-1, -1, -1)$, positive roots $A_j > 0$ exist on every bond, yet no triple of positive roots satisfies weight continuity (`erratum_symmetric_inhomog_requires_weight`). The symmetric specialization `symmetric_inhomog_exists_solution` therefore includes this matching condition `hA_wt` explicitly, and `witness_inhomog_three_bond` gives a concrete admissible solution with distinct $b_j > 0$ where `hA_wt` holds.

## Source & Attribution

- **Title**: *The nonlinear stationary differential equations with fractional order $1<\alpha<2$ on metric star graphs*
- **Author(s)**: K. K. Sabirov
- **Copyright**: Copyright © 2023 K. K. Sabirov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.02993 (`arXiv:2311.02993`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, boundary conditions, exact solutions, compatibility systems, and main theorems (Theorem 1, Theorem 2, and their arbitrary-$N$-bond generalizations from Sections 2–6 of `arXiv:2311.02993`), together with IVT-based positive root existence theorems for the inhomogeneous amplitude equation (`exists_pos_satisfiesAmplitudeEq_of_one_lt` and `exists_pos_satisfiesAmplitudeEq_of_lt_one`) and concrete non-degenerate asymmetric witnesses on the three-bond star graph (`witness_homog_three_bond` and `witness_inhomog_three_bond`). Section 2's Riemann–Liouville operators are formalized for real fractional order $\alpha \in \mathbb{R}$, matching the paper's domain $1 < \alpha < 2$ throughout Sections 3–6.

Several statement discrepancies in `arXiv:2311.02993` are amended in the main theorems and accompanied by compiling counterexamples in `Papers/arxiv_2311_02993/Errata.lean`; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Riemann–Liouville calculus) | [StarGraph.lean](Papers/arxiv_2311_02993/StarGraph.lean) | `riemannLiouvilleDerivOrder_two_rpow`, `riemannLiouvilleDeriv_sub_one_rpow`, `tendsto_riemannLiouvilleDeriv_sub_one_rpow`, `tendsto_riemannLiouvilleIntegral_two_sub_rpow_zero` |
| Section 3 (Star graph & BCs) | [StarGraph.lean](Papers/arxiv_2311_02993/StarGraph.lean) | `starMetricGraph`, `isConnected_starMetricGraph`, `isCompactGraph_starMetricGraph`, `isFiniteGraph_starMetricGraph`, `isMetricTree_starMetricGraph`, `gluedWeightedField`, `HasWeightContinuity`, `HasGeneralizedKirchhoffFlux`, `HasGeneralizedKirchhoffFluxThree`, `HasEndOfBondZero` |
| Section 3–4 (Theorem 1, compatibility, symmetric case) | [Homogeneous.lean](Papers/arxiv_2311_02993/Homogeneous.lean) | `gammaStar`, `gammaExp`, `IsAdmissibleHomogParams`, `homogPowerCoeff`, `homogExactSol`, `HomogLengthCompat`, `HomogKirchhoffCompat`, `IsHomogeneousStarSolutionThree`, `theorem_1`, `symmetric_homog_exists_solution`, `witness_homog_three_bond` |
| Section 5 (Theorem 2, amplitude equation, symmetric case) | [Inhomogeneous.lean](Papers/arxiv_2311_02993/Inhomogeneous.lean) | `IsAdmissibleInhomogParams`, `SatisfiesAmplitudeEq`, `exists_pos_satisfiesAmplitudeEq_of_one_lt`, `exists_pos_satisfiesAmplitudeEq_of_lt_one`, `inhomogNu`, `inhomogExactSol`, `InhomogWeightCompat`, `InhomogKirchhoffCompat`, `IsInhomogeneousStarSolutionThree`, `theorem_2`, `symmetric_inhomog_exists_solution`, `witness_inhomog_three_bond` |
| Section 6 ($N$-bond extension) | [Homogeneous.lean](Papers/arxiv_2311_02993/Homogeneous.lean), [Inhomogeneous.lean](Papers/arxiv_2311_02993/Inhomogeneous.lean) | `homogExactSol_isSolution`, `inhomogExactSol_isSolution` |
| Statement repairs & counterexamples | [Errata.lean](Papers/arxiv_2311_02993/Errata.lean) | `erratum_def2_prefactor`, `erratum_esol2_unsubscripted_lambda`, `erratum_esol2_negative_lambda`, `erratum_streq2_missing_alpha`, `erratum_theorem1_unconditional`, `erratum_theorem1_kirchhoff_necessity`, `erratum_streq4_order_alpha`, `erratum_theorem2_amplitude_unsolvable`, `erratum_theorem2_unconditional`, `erratum_symmetric_inhomog_requires_weight` |
