# Noise-Induced Stochastic Nash Equilibrium (`arXiv:2310.16501v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cong Li, Tianjiao Feng, Xiudeng Zheng, Sabin Lessard, and Yi Tao, *Noise-induced stochastic Nash equilibrium* (`arXiv:2310.16501v1`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Noise-induced stochastic Nash equilibrium*
- **Author(s)**: Cong Li, Tianjiao Feng, Xiudeng Zheng, Sabin Lessard, Yi Tao
- **Copyright**: Copyright © 2023 Cong Li, Tianjiao Feng, Xiudeng Zheng, Sabin Lessard, Yi Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.16501 (`arXiv:2310.16501v1`); arXiv q-bio.PE (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, theorems, worked examples, and errata counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.
- The formalization covers all analytical results in the main text (Eq. (1)–(20)) and the Appendix (Eq. (A1)–(A33)) of `Li_etal_Stochastic_Nash_arXiv.tex`, together with explicit probability-space witnesses for all equilibrium regimes depicted in Figure 1 and Figure A1. Following the paper (which cites Zheng et al., 2017 for the equivalence between stochastic local stability of the recurrence Eq. (3) and the expectation inequalities Eq. (4)–(5) / (A8) / (A17)), `IsSES` formalizes the paper's analytical expectation criterion. Numerical simulation trajectories and plotted curves are outside theorem-proving scope.
- Four algebraic/sign discrepancies in the preprint are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2310_16501.Defs`](Papers/arxiv_2310_16501/Defs.lean) | $2 \times 2$ random payoff matrices (`PayoffMatrix2`), mixed-strategy payoff `strategyPayoff`, geometric-mean expected payoff `geomMean` and `expectedLogPayoff`, definitions of `IsSNE`, `IsWeakSNE`, `IsStrongSNE`, `IsSES`, implication hierarchy (`IsStrongSNE.isSES`, `IsSES.isSNE`, `IsWeakSNE.isSNE`), and stability indices `stabilityIndexD`, `thirdOrderIndexG`, `thirdOrderIndexH`, `criticalThresholdU`. |
| [`Papers.arxiv_2310_16501.Calculus`](Papers/arxiv_2310_16501/Calculus.lean) | Parametric differentiation under the expectation for $Q(u, v) = \langle \log(\mathbf{u} \cdot \mathbf{A}\mathbf{v}) \rangle$ (`hasDerivAt_expectedLogPayoff_left`, `hasDerivAt_dQdu_left`, `hasDerivAt_dQdu_right`, `dFdv_eq_paper_form`, `hasDerivAt_dFdv_right`), vanishing criterion `dQdu_eq_zero_of_prob_eq_one`, strict concavity `strictConcaveOn_expectedLogPayoff`, and continuity `continuousOn_dQdu_right`. |
| [`Papers.arxiv_2310_16501.WeakEquilibrium`](Papers/arxiv_2310_16501/WeakEquilibrium.lean) | Case 1 characterization `isWeakSNE_iff_ae_strategyDiff_eq_zero`, uniqueness `weakSNE_unique`, four-way classification (`weakSNE_classification`, `isWeakSNE_of_ae_col1_col2`), local invasion expansion (`expected_invasion_ratio_eq_sub`, `expected_invasion_ratio_eq_neg_sq_mul_D`), SES criterion `isSES_of_isWeakSNE_iff_D_neg`, third-order derivatives at $D = 0$ (`d2Fdv2_at_weakSNE`, `thirdOrderIndexG_sub_H`, `criticalThresholdU_eq_H_div_H_sub_G`), and deterministic specialization (`isSNE_const_iff`, `isStrongSNE_const_iff`, `not_isStrongSNE_const_of_mem_Ioo`). |
| [`Papers.arxiv_2310_16501.StrongEquilibrium`](Papers/arxiv_2310_16501/StrongEquilibrium.lean) | Case 2 first-order characterization `isStrongSNE_iff_dQdu_cond`, Case 2 equivalences (`isSNE_iff_isStrongSNE_of_prob_lt_one`, `isSES_iff_isStrongSNE_of_prob_lt_one`), existence/uniqueness of the best-reply map `bestReplyPhi`, variational characterizations (`bestReplyPhi_eq_iff`, `bestReplyPhi_fixed_iff_isStrongSNE`), and continuity `continuousOn_bestReplyPhi_of_ne`. |
| [`Papers.arxiv_2310_16501.BifurcationExistence`](Papers/arxiv_2310_16501/BifurcationExistence.lean) | Existence of strong SNE and SES across Case 2(i) (`exists_isStrongSNE_of_no_weakSNE`) and Case 2(ii) (`exists_isStrongSNE_left_of_D_pos`, `exists_isStrongSNE_right_of_D_pos`, `exists_two_isStrongSNE_of_D_pos`, `exists_one_isStrongSNE_of_D_pos_boundary`, `bestReplyPhi_near_weakSNE_of_D_zero`, `exists_isStrongSNE_of_D_zero_left`, `exists_isStrongSNE_of_D_zero_right`), plus unconditional existence of an SNE (`exists_isSNE`). |
| [`Papers.arxiv_2310_16501.MainExample`](Papers/arxiv_2310_16501/MainExample.lean) | Main-text stag-hunt example (`stagHuntPayoff`), exact threshold conditions (`stagHunt_one_isStrongSNE`, `stagHunt_zero_isStrongSNE_iff`, `stagHunt_interior_isStrongSNE_iff`), small-$\mu$ quadratic approximation (`stagHunt_approx_roots`, `stagHunt_small_mu_two_mixed`, `stagHunt_small_mu_no_mixed`), and witness `twoMixedStrongSNE_witness` with two completely mixed strong SNE. |
| [`Papers.arxiv_2310_16501.AppendixExampleA1`](Papers/arxiv_2310_16501/AppendixExampleA1.lean) | Appendix Example A1 (`exA1Payoff`), unique weak SNE `exA1_weakSNE`, stability index `exA1_stabilityIndexD`, closed-form best reply `exA1_bestReplyPhi_eq`, $D = 0$ characterization `exA1_D_zero_eq`, and explicit witnesses for all four regimes of Figure A1 (`exA1_coexistence_witness`, `exA1_ses_unique_witness`, `exA1_ses_twoStrong_witness`, `exA1_D_zero_witness`, `exA1_figA1_cd_swapped_witness`). |
| [`Papers.arxiv_2310_16501.AppendixExampleA2AndErrata`](Papers/arxiv_2310_16501/AppendixExampleA2AndErrata.lean) | Appendix Example A2 (`exA2Payoff`, `exA2_analysis`, `exA2_dQdu_eq`) and compiling counterexamples (`errata_eq11_counterexample`, `errata_exA1_eqA28_counterexample`, `errata_exA2_a_regime_counterexample`) for the statement discrepancies in [Formalization Notes](#formalization-notes). |

## Formalization Notes

This document records algebraic and sign discrepancies identified while formalizing Cong Li, Tianjiao Feng, Xiudeng Zheng, Sabin Lessard, and Yi Tao, *Noise-induced stochastic Nash equilibrium* (`arXiv:2310.16501v1`, source file `Li_etal_Stochastic_Nash_arXiv.tex`). All main existence and classification theorems of the paper remain valid once the formulas below are corrected.

### 1. Missing $(1 + r)^2$ Factor in Eq. (11) (Main Text, line 251)

- **Source statement**: When $a_{11}(t) - a_{21}(t) = r(a_{22}(t) - a_{12}(t))$ almost surely with $r > 0$, Eq. (11) states that $\hat{v} = 1/(1 + r)$ is a weak SNE and writes
  $$D = \left\langle \frac{a_{22}(t) - a_{12}(t)}{r a_{22}(t) + a_{21}(t)} \right\rangle.$$
- **Discrepancy**: Substituting $a_{11} - a_{21} = r(a_{22} - a_{12})$ into Eq. (6) (and Eq. (A14)) gives
  $$a_{11} - a_{12} - a_{21} + a_{22} = (1 + r)(a_{22} - a_{12})$$
  and
  $$\det \mathbf{A}(t) = a_{11} a_{22} - a_{12} a_{21} = (a_{22} - a_{12})(r a_{22} + a_{21}),$$
  so the exact value of $D$ includes a factor $(1 + r)^2 > 0$:
  $$D = (1 + r)^2 \left\langle \frac{a_{22}(t) - a_{12}(t)}{r a_{22}(t) + a_{21}(t)} \right\rangle.$$
  Because $(1 + r)^2 > 0$, the sign condition $D < 0$ is unaffected.
- **Lean formalization**: Proved with the exact $(1 + r)^2$ factor in `isWeakSNE_ratio_of_ae_prop` (`Papers/arxiv_2310_16501/WeakEquilibrium.lean`); counterexample to the unscaled formula proved in `errata_eq11_counterexample` (`Papers/arxiv_2310_16501/AppendixExampleA2AndErrata.lean`) for $r = 1$ and $\mathbf{A} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, where $D = 4/3 \neq 1/3$.

### 2. Missing $(r + 1)^2$ Factor in Example A1, Eq. (A28) (Appendix, line 682)

- **Source statement**: For the payoff matrix $\mathbf{A}(t) = \begin{pmatrix} c + r\eta_t & b \\ c & b + \eta_t \end{pmatrix}$ in Eq. (A26) with $\mathbb{P}(\eta_t = s) = p$ and $\mathbb{P}(\eta_t = -s) = 1 - p$, Eq. (A28) correctly writes the intermediate expectation $D = \left\langle \frac{(r + 1)^2 \eta_t}{c + rb + r\eta_t} \right\rangle$ but drops $(r + 1)^2$ in its closed-form right-hand side:
  $$D = s \frac{(2p - 1)(c + rb) - rs}{(c + rb)^2 - r^2 s^2}.$$
- **Discrepancy**: Here $a_{11}(t) - a_{12}(t) - a_{21}(t) + a_{22}(t) = (r + 1)\eta_t$ and $\det \mathbf{A}(t) = \eta_t (c + rb + r\eta_t)$, so evaluating the expectation retains the factor $(r + 1)^2$:
  $$D = (r + 1)^2 s \frac{(2p - 1)(c + rb) - rs}{(c + rb)^2 - r^2 s^2}.$$
  Since $(r + 1)^2 > 0$, the threshold condition $(2p - 1)(c/r + b) - s \lesseqgtr 0$ for $D \lesseqgtr 0$ is unaffected.
- **Lean formalization**: Proved in `exA1_stabilityIndexD` and `exA1_stabilityIndexD_sign` (`Papers/arxiv_2310_16501/AppendixExampleA1.lean`); counterexample proved in `errata_exA1_eqA28_counterexample` (`Papers/arxiv_2310_16501/AppendixExampleA2AndErrata.lean`) at $b = c = r = 1$, $s = p = 7/10$, where $D = 28/351 \neq 7/351$.

### 3. Monotonicity Direction of $u \mapsto F(u, v) = \partial Q(u, v)/\partial u$ (Appendix, lines 578–581 & 640–642)

- **Source statement**: In Case 2(ii), when $F(0, v) < 0$ (or $F(1, v) > 0$) for $v$ near a weak SNE $\hat{v}$, the text states that $F(u, v) = \partial Q(u, v)/\partial u$ is strictly *increasing* with respect to $u \in [0, 1]$ and writes $F(u, v) \le F(1, v) < 0$ (line 579) and $F(u, v) \ge F(1, v) > 0$ (line 581) (and similarly at lines 640–642).
- **Discrepancy**: By Eq. (A4)–(A5), $\partial F(u, v)/\partial u = \partial^2 Q(u, v)/\partial u^2 < 0$ whenever $\mathbb{P}((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2) < 1$, so $u \mapsto F(u, v)$ is strictly *decreasing* on $[0, 1]$. Consequently:
  - if $F(0, v) < 0$, then $F(u, v) \le F(0, v) < 0$ for all $u \in [0, 1]$ (giving $\phi(v) = 0$);
  - if $F(1, v) > 0$, then $F(u, v) \ge F(1, v) > 0$ for all $u \in [0, 1]$ (giving $\phi(v) = 1$).
  In addition, in the boundary subcases $H = 0 < G$ (line 640) and $H < G = 0$ (line 641), $\partial^2 F(0, \hat{v})/\partial v^2 = 0$ (respectively $\partial^2 F(1, \hat{v})/\partial v^2 = 0$), so $\phi(v)$ approaches $0$ (respectively $1$) as $v \to \hat{v}$ via the strict second-derivative sign at every interior $u$, rather than necessarily being identically $0$ (or $1$) on a punctured neighborhood. With these corrected bounds, every existence conclusion in Case 2(ii) holds as stated.
- **Lean formalization**: Strict antitone monotonicity of $u \mapsto F(u, v)$ is proved in `strictAntiOn_dQdu` (`Papers/arxiv_2310_16501/Calculus.lean`), and the resulting boundary conditions $\phi(v) = 0 \iff F(0, v) \le 0$ and $\phi(v) = 1 \iff F(1, v) \ge 0$ are proved in `bestReplyPhi_eq_zero_iff` and `bestReplyPhi_eq_one_iff` (`Papers/arxiv_2310_16501/StrongEquilibrium.lean`) and applied in `BifurcationExistence.lean` (including `bestReplyPhi_near_weakSNE_of_D_zero`).

### 4. Formulas for $D$, $F(u, v)$, and $\phi(v)$ in Example A2 (Appendix, Eq. (A32)–(A33) & lines 753–760)

- **Source statement**: For the payoff matrix in Eq. (A31),
  $$\mathbf{A}(t) = \begin{pmatrix} c + (1 - a)(1 - \hat{v})\eta_t & b - (1 - a)\hat{v}\eta_t \\ c - a(1 - \hat{v})\eta_t & b + a\hat{v}\eta_t \end{pmatrix}$$
  with $0 < a < 1$, $0 < \hat{v} < 1$, and $\langle \eta_t \rangle = 0$, Eq. (A32) writes
  $$D = \left\langle \frac{(1 - 2\hat{v})^2}{(1 - \hat{v})b + \hat{v}c} \eta_t \right\rangle = 0,$$
  Eq. (A33) writes
  $$F(u, v) = (v - \hat{v})\left\langle \frac{\eta_t}{(v - \hat{v})(u(1 - 2a) - a)\eta_t + c\hat{v} + b(1 - \hat{v})} \right\rangle,$$
  and lines 753–760 conclude that $\hat{u} = 1$ with $\phi(v) = 1$ when $a \in [1/3, 1/2)$, while $\hat{u} = 0$ with $\phi(v) = 0$ when $a \in (1/2, 1)$.
- **Discrepancy**: For the matrix in Eq. (A31):
  1. $a_{11}(t) - a_{12}(t) - a_{21}(t) + a_{22}(t) = \eta_t$ and $\det \mathbf{A}(t) = \eta_t (c\hat{v} + b(1 - \hat{v}))$, so the integrand of $D$ is $\eta_t / ((1 - \hat{v})b + \hat{v}c)$ (without the $(1 - 2\hat{v})^2$ factor), which still integrates to $D = 0$ because $\langle \eta_t \rangle = 0$.
  2. The bilinear payoff is $\mathbf{u} \cdot \mathbf{A}(t)\mathbf{v} = vc + (1 - v)b + (v - \hat{v})(u - a)\eta_t$ (so Eq. (A33) replaces both $u - a$ by $u(1 - 2a) - a$ and $vc + (1 - v)b$ by $c\hat{v} + b(1 - \hat{v})$).
  3. Consequently, for every $a \in (0, 1)$ (including $a \in [1/3, 1/2)$ and $a \in (1/2, 1)$),
     $$G = \frac{1 - a}{(c\hat{v} + b(1 - \hat{v}))^2} \langle \eta_t^2 \rangle > 0, \qquad H = \frac{-a}{(c\hat{v} + b(1 - \hat{v}))^2} \langle \eta_t^2 \rangle < 0,$$
     so $\hat{u} = \frac{H}{H - G} = a \in (0, 1)$, and $F(a, v) = \frac{v - \hat{v}}{vc + (1 - v)b} \langle \eta_t \rangle = 0$, giving $\phi(v) = a$ for all $v \neq \hat{v}$.
- **Minor notation notes in figure captions**: In `Fig1.pdf` (line 329), the caption prints `c = 4` where the payoff matrix in Eq. (13) uses `a = 4`. In `FigureA1.pdf`, panel (c) prints `b = 1.95, c = 1` while the plotted curve corresponds to $(b, c) = (1, 1.95)$, and panel (d) prints `b = 2, c = 1` while the plotted horizontal line $\phi(v) = 2/3$ corresponds to $(b, c) = (1, 2)$ (with $(b, c)$ swapped relative to the in-panel labels).
- **Lean formalization**: Exact formulas for Example A2 are proved in `exA2_analysis` and `exA2_dQdu_eq` (`Papers/arxiv_2310_16501/AppendixExampleA2AndErrata.lean`), and counterexamples at $a = 2/5 \in [1/3, 1/2)$ and $a = 3/4 \in (1/2, 1)$ (together with the Eq. (A32) integrand and Eq. (A33) discrepancies) are proved in `errata_exA2_a_regime_counterexample`.
