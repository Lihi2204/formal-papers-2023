# On Moebius Maps Which Are Characterised by the Configuration of Their Dual Maps (`arXiv:2311.14978`)

Lean 4 formalization of Fritz Schweiger, *On Moebius maps which are characterised by the configuration of their dual maps* (`arXiv:2311.14978`, version `v1`, 2023-11-25).

## Scope & Verification Status

This formalization covers all compiled mathematical sections (Sections 0–4) of `main.tex` (`arXiv:2311.14978` `v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 0 (Preliminaries & Lemma 1)** — [`Basic.lean`](Papers/arxiv_2311_14978/Basic.lean):
  - Möbius fractional linear transformations $V(x) = \frac{b + dx}{a + cx}$ represented on `Matrix (Fin 2) (Fin 2) ℝ`, their dual maps $V^*(y) = \frac{b + dy}{a + cy}$, Jacobians $\omega(x) = |ad - bc|/(a + cx)^2$, chain rules (`mobiusEval_mul`, `mobiusJacobian_mul`), and derivative formulas (`hasDerivAt_mobiusEval`, `abs_deriv_mobiusEval`).
  - Orientation signs (`BranchSign`, `HasBranchSign`, `HasThreeBranchSigns`) and invariant density conditions (`IsInvariantDensityTwo`, `IsInvariantDensityThree`, `IsInvariantDensityTwoM`, `IsInvariantDensityThreeM`).
  - Natural duals (`IsNaturalDualThree`, `naturalDualThree_single_pole_invariant`), exceptional duals (`IsExceptionalDualThree`, `exceptionalDualThree_invariant`), and Lemma 1 (`lemma1_jump_invariance`, `lemma1_jump_converse`, `lemma1_jump_swapped`).
- **Section 1 (The case $(+, +, +)$)** — [`CasePPP.lean`](Papers/arxiv_2311_14978/CasePPP.lean):
  - Two-branch $(+, +)$ map $(V_l, V_\beta)$ with invariant density $h(x) = \frac{1}{(1 - l + (2l - 1)x)(1 - x)}$ (`casePPP_twoBranch_invariant`), explicit iterates $V_\beta^n(x) = \frac{n - (n - 1)x}{n + 1 - nx}$ (`casePPP_Vbeta_iterate`), and 1-step extension alternating series density `pppOneStepSeries` (`casePPP_oneStep_series_summable`, `casePPP_oneStep_series_invariant`).
  - Lemmas 2–4 (`casePPP_lemma2_fixedPoints`, `casePPP_lemma3_eta_neg1`, `casePPP_lemma3_eta_half`, `casePPP_lemma4_greater_fixedPoint`), sharp Lemma 5 (`casePPP_lemma5_sharp`), explicit counterexample at $\eta = -1$ (`casePPP_lemma5_counterexample`; see `## Formalization Notes`), and Theorem 1 (`casePPP_theorem1_naturalDual`, `casePPP_theorem1_oneStep`).
- **Section 2 (The case $(+, -, -)$)** — [`CasePMM.lean`](Papers/arxiv_2311_14978/CasePMM.lean):
  - Two-branch $(+, -)$ map $(V_\alpha, V_\nu)$ with invariant density $h(x) = \frac{1}{x(1 + (\nu - 1)x)}$ (`casePMM_twoBranch_invariant`), iterates $V_\alpha^n(x) = \frac{x}{1 + nx}$ (`casePMM_Valpha_iterate`), and 1-step extension alternating series density `pmmOneStepSeries` (`casePMM_oneStep_series_summable`, `casePMM_oneStep_series_tendsto`, `casePMM_oneStep_series_invariant`).
  - Lemmas 6–8 (`casePMM_lemma6_fixedPoint`, `casePMM_lemma7_mu_eq_nu_iff`, `casePMM_lemma8_eta_eq_xi`) and Theorem 2 (`casePMM_theorem2_naturalDual`, `casePMM_theorem2_oneStep`).
- **Section 3 (The case $(-, +, +)$)** — [`CaseMPP.lean`](Papers/arxiv_2311_14978/CaseMPP.lean):
  - Two-branch $(-, +)$ map $(V_\alpha, V_\nu)$ with invariant density $h(x) = \frac{1}{(1 + (\nu - 2)x)(1 - x)}$ (`caseMPP_twoBranch_invariant`, `caseMPP_twoBranch_invariant_Ioo`), shifted Fibonacci iterates $V_\alpha^n(x) = \frac{F_{n-1} - F_{n-3}x}{F_{n+1} - F_{n-1}x}$ (`caseMPP_Valpha_iterate`), telescoping 1-step extension series (`caseMPP_oneStep_partialSum`, `caseMPP_fib_ratio_tendsto`), and closed-form invariant density $g(x) = \frac{1}{(1 + (\nu - 2)x)(1 + \xi_0 x)}$ (`caseMPP_oneStep_closedForm_invariant`).
  - Lemmas 9–12 (`caseMPP_lemma9_eta_cond`, `caseMPP_lemma10_xi_cond`, `caseMPP_lemma11_xi_eq_eta`, `caseMPP_lemma12_eta_neg_one`), Examples 1–2 (`caseMPP_example1a`, `caseMPP_example1b`, `caseMPP_example2`), and Theorem 3 (`caseMPP_theorem3_exceptionalDual`, `caseMPP_theorem3_exceptionalDual_Ioo`).
- **Section 4 ($n$-step extensions)** — [`NStepExtension.lean`](Papers/arxiv_2311_14978/NStepExtension.lean):
  - Iterated Jacobians (`iterJacobian`, `iterJacobian_add`), $n$-step extension series densities $g_n(x)$ (`nStepDensity`), exact $2^{n-1}$-iterate recurrence $g_{n-1}(x) = g_n(x) + g_n(V_\beta^{2^{n-1}} x)\omega_\beta^{2^{n-1}}(x)$ (`nStepDensity_rec`), and induction proving invariance of $g_n$ for all $n \ge 0$ (`nStepDensity_isInvariant`).
  - Theorem 4 (`theorem4_nStepDensity_tendsto`: $\lim_{n \to \infty} g_n(x) = h(x) - h(V_\beta x)\omega_\beta(x) = h(V_\alpha x)\omega_\alpha(x)$), Remark 4 (`remark4_fullJump_invariant`: invariance of $g_\infty$ for the countable-branch full jump transformation), and Remark 5 (`remark5_caseMPP_g2_term`, `remark5_caseMPP_g2_leading_terms`).

All declarations are isolated inside `namespace Papers.arxiv_2311_14978` and exported through [`../arxiv_2311_14978.lean`](Papers/arxiv_2311_14978/). Additional mathematical remarks and formalization adjustments are documented in `## Formalization Notes`.

## Formalization Notes

Target source: Fritz Schweiger, *On Moebius maps which are characterised by the configuration of their dual maps*, `arXiv:2311.14978` (`v1`, 2023-11-25; `main.tex`).

### 1. Section 0 (Introduction): Typographical formula for $V_\alpha$ in the $(+, -, -)$ summary

- **Source location**: `arXiv:2311.14978` (`v1`), Section 0 (`main.tex`, line 82).
- **Note**: When summarizing the $(+, -, -)$ case for the two-branch map with increasing branch $V_\alpha(x) = \frac{\alpha x}{1 + (2\alpha - 1)x}$ and $1$-step extension partition $0 < \frac{1}{3} < \frac{1}{2} < 1$, Section 0 writes $V_\alpha(x) = \frac{1}{1 + x}$, omitting the factor $x$ in the numerator. Setting $\alpha = 1$ (which satisfies $V_\alpha(\frac{1}{2}) = \frac{1}{3}$) gives $V_\alpha(x) = \frac{x}{1 + x}$, which is the branch used in Section 2 (`main.tex`, line 162).
- **Formalization**: `Papers.arxiv_2311_14978.sec0_oneStep_branches_pmm` in `Papers/arxiv_2311_14978/Basic.lean` and `Papers.arxiv_2311_14978.pmmTwoBranchM1` in `Papers/arxiv_2311_14978/CasePMM.lean` use $V_\alpha(x) = \frac{x}{1 + x}$.

### 2. Section 1 (`(+, +, +)` case): Lemma 5 and Theorem 1 (`1`-step extension characterization)

- **Source location**: `arXiv:2311.14978` (`v1`), Section 1, **Lemma 5** (`main.tex`, line 133) and **Theorem 1** (`main.tex`, line 154).
- **Note**: Under the standing parameter restrictions $0 < \lambda \le 1$, $0 < \mu$, and $1 \le \nu$ (`main.tex`, line 98), the dual branches are
  $$V_\lambda^*(y) = 2\lambda - 1 + \lambda y, \qquad V_\mu^*(y) = \frac{3\mu - 2 + (2\mu - 1)y}{2 + y}, \qquad V_\nu^*(y) = \frac{\nu - 3 + (\nu - 2)y}{3 + 2y},$$
  with fixed points $\xi = \frac{2\lambda - 1}{1 - \lambda}$ of $V_\lambda^*$ ($\lambda \ne 1$) and $\eta \in \{-1, \frac{\nu - 3}{2}\}$ of $V_\nu^*$ (`main.tex`, lines 99, 102–103). Lemma 5 states that $\lambda = \mu$ implies $\nu = 1$, and Theorem 1 concludes that $\xi \ne \eta$ implies $\lambda = \mu$ and $\nu = 1$ (identifying the $1$-step extension). However, when $\eta = -1$ (which fixes $V_\nu^*$ for every $\nu \ge 1$) and $\lambda = \mu \in (0, 1)$, we have
  $$V_\mu^*(-1) = \mu - 1 = \lambda - 1 = V_\lambda^*(-1)$$
  and, since $V_{\lambda\lambda}(x) = \frac{\lambda^2 x}{1 + (2\lambda^2 + \lambda - 1)x}$ has dual $V_{\lambda\lambda}^*(y) = 2\lambda^2 + \lambda - 1 + \lambda^2 y$ (`main.tex`, line 135),
  $$V_{\lambda\lambda}^*(-1) = \lambda^2 + \lambda - 1 = \frac{3\mu - 2 + (2\mu - 1)\frac{2\lambda - 1}{1 - \lambda}}{2 + \frac{2\lambda - 1}{1 - \lambda}} = V_\mu^*(\xi)$$
  holds for every $\nu \ge 1$ while $\xi = \frac{2\lambda - 1}{1 - \lambda} > -1 = \eta$. In the proof of Lemma 5 (`main.tex`, lines 135–136), the author obtains $\lambda = \mu$ from $\eta = -1$ and then substitutes $\lambda = \mu$ into the formula $\nu = \frac{2\lambda\mu + 2\mu - \lambda^2 - 2\lambda}{\lambda^2}$ derived under $\eta = \frac{\nu - 3}{2}$, overlooking that $\eta = -1$ is a fixed point of $V_\nu^*$ for arbitrary $\nu \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2311_14978.casePPP_lemma5_counterexample` in `Papers/arxiv_2311_14978/CasePPP.lean` exhibits $\lambda = \mu = \frac{1}{2} \in (0, 1)$, $\nu = 3 > 1$, $\eta = -1$, and $\xi = 0 \ne \eta$, satisfying all standing and local hypotheses of Lemma 5 and Theorem 1 with $\nu \ne 1$.
- **Formalized statement**: Assuming $\nu = 1$ (equivalently $\eta \ne -1$ when $\lambda = \mu$), the $1$-step extension characterization holds unconditionally; see `Papers.arxiv_2311_14978.casePPP_lemma5_sharp` and `Papers.arxiv_2311_14978.casePPP_theorem1_oneStep` in `Papers/arxiv_2311_14978/CasePPP.lean`.

### 3. Section 4 (`n`-step extensions): Recurrence index and power typography

- **Source location**: `arXiv:2311.14978` (`v1`), Section 4, inline recurrence (`main.tex`, line 293).
- **Note**: Line 293 prints the recurrence for the density $g_n(x)$ of the $n$-step extension ($2^n + 1$ branches) as $g(x) = g_{n-1}(x) - g_n(V_\beta^n x)\omega_\beta^n(x)$, whereas the immediately following explicit expansions for $g_2(x)$ (line 294, using $V_\beta^4, \omega_\beta^4, V_\beta^8, \omega_\beta^8, \dots$) and $g_3(x)$ (line 296, using $V_\beta^8, \omega_\beta^8, V_\beta^{16}, \omega_\beta^{16}, \dots$) satisfy the additive $2^{n-1}$-iterate recurrence
  $$g_{n-1}(x) = g_n(x) + g_n\bigl(V_\beta^{2^{n-1}} x\bigr)\,\omega_\beta^{2^{n-1}}(x) \qquad (n \ge 1).$$
- **Formalization**: `Papers.arxiv_2311_14978.nStepDensity_rec` and `Papers.arxiv_2311_14978.nStepDensity_isInvariant` in `Papers/arxiv_2311_14978/NStepExtension.lean` formalize the exact $2^{n-1}$-step recurrence and prove by induction that $g_n$ is invariant for the $(2^n + 1)$-branch $n$-step extension for all $n \ge 0$.

## Source & Attribution

- **Title**: *On Moebius maps which are characterised by the configuration of their dual maps*
- **Author(s)**: Fritz Schweiger
- **Copyright**: Copyright © 2023 Fritz Schweiger (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2311.14978> (`arXiv:2311.14978`, version `v1`, 2023-11-25, `math.NT`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source work and this adaptation are provided on an "as-is" and "as-available" basis without representations or warranties of any kind.
- **Modification & Non-Endorsement Notice**: This Lean 4 formalization and accompanying documentation (`README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, lemmas, theorems, examples, and proofs of `arXiv:2311.14978` (`v1`) in Lean 4. No endorsement by the original author is implied.
