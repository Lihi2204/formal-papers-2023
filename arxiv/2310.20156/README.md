# Formalization of *Alternating Proximity Mapping Method for Strongly Convex-Strongly Concave Saddle-Point Problems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hui Ouyang's preprint *Alternating Proximity Mapping Method for Strongly
Convex-Strongly Concave Saddle-Point Problems* (`arXiv:2310.20156v1`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Hilbert-space,
saddle-point, and variational-analysis carriers.

## Formalization Notes

The notes below record statements and intermediate proof steps in the compiled source of Hui Ouyang,
*Alternating Proximity Mapping Method for Strongly Convex-Strongly Concave Saddle-Point Problems*
(`arXiv:2310.20156v1`, October 30, 2023; `ccspp_proximity_stronglyconvex.tex`)
that do not hold literally under the paper's standing assumptions (items 1–9, with repaired
statements proved in this formalization and machine-checked counterexamples in
[`Papers/arxiv_2310_20156/Errata.lean`](Papers/arxiv_2310_20156/Errata.lean)), as well as
explicit finiteness/non-indeterminacy guards, strengthened hypotheses, and a prose symbol typo
(items 10–13).

1. **Lemma 2.2(viii) (line 1016)**:
   - *Source statement*: Assuming $1 - \alpha \tau \sigma \|K\|^2 > 0$ and
     $\eta_3 > \frac{\sigma}{1 - \alpha \tau \sigma \|K\|^2}$, the statement asserts the existence
     of $\eta_1 > 0$ satisfying $\eta_1 \ge \frac{\sigma \eta_3}{\eta_3 - \sigma \|K\|}$ and
     $\alpha \tau \eta_1 \|K\|^2 < 1$, with consequence
     $\frac{1}{\eta_1} + \frac{1}{\eta_3} \le \frac{1}{\sigma}$.
   - *Counterexample* (`counterexample_eta1_normSq_literal`): On $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$
     with $K = 2 \cdot \mathrm{Id}$ ($\|K\| = 2$), $\tau = \sigma = 1$, $\alpha = 1/8$, and
     $\eta_3 = 21/10$, we have $1 - \alpha \tau \sigma \|K\|^2 = 1/2 > 0$,
     $\eta_3 > 2 = \sigma / (1 - \alpha \tau \sigma \|K\|^2)$, and strictly positive denominator
     $\eta_3 - \sigma \|K\| = 1/10 > 0$, yet $\eta_1 \ge 21$ forces
     $\alpha \tau \eta_1 \|K\|^2 = \eta_1 / 2 \ge 21/2 > 1$.
   - *Repair*: Drop the extraneous factor $\|K\|$ in the denominator to read
     $\eta_1 \ge \frac{\sigma \eta_3}{\eta_3 - \sigma}$, matching the paper's own proof (line 1192)
     and Corollaries 3.2 and 4.1(ii) (lines 2379 and 3218). Proved in `Constants.exists_eta1_normSq`
     and `Constants.eta1_eta3_inv_sum_le_inv_iSup_sigma`.

2. **Lemma 2.2(x) (line 1033)**:
   - *Source statement*: Assuming $\alpha > 0$ and $\eta_1 > 0$ with
     $\alpha \tau \eta_1 \|K\|^2 < 1$, the statement requires
     $\eta_2 \ge \frac{\tau}{\alpha - \tau \eta_1 \|K\| \alpha^2}$ and deduces
     $\eta_1 \|K\|^2 \alpha + \frac{1}{\eta_2 \alpha} \le \frac{1}{\tau}$.
   - *Counterexample* (`counterexample_eta2_normSq_literal`): On $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$
     with $K = 2 \cdot \mathrm{Id}$ ($\|K\| = 2$), $\tau = 1$, $\alpha = 1/2$, $\eta_1 = 1/4$,
     and $\eta_2 = 3$, we have $\alpha \tau \eta_1 \|K\|^2 = 1/2 < 1$, strictly positive
     denominator $\alpha - \tau \eta_1 \|K\| \alpha^2 = 3/8 > 0$, and $\eta_2 = 3 \ge 8/3$, yet
     $\eta_1 \|K\|^2 \alpha + \frac{1}{\eta_2 \alpha} = \frac{1}{2} + \frac{2}{3} = \frac{7}{6} > 1 = \frac{1}{\tau}$.
   - *Repair*: Restore the exponent $2$ on $\|K\|$ in the denominator to read
     $\eta_2 \ge \frac{\tau}{\alpha - \tau \eta_1 \|K\|^2 \alpha^2} = \frac{\tau}{\alpha (1 - \alpha \tau \eta_1 \|K\|^2)}$,
     matching the paper's own proof (line 1222) and Corollaries 3.2 and 4.1(ii) (lines 2382 and 3221).
     Proved in `Constants.exists_eta2_normSq` and `Constants.eta2_normSq_le_inv_iSup_tau`.

3. **Lemma 2.3(vii) (lines 1291–1296)**:
   - *Source statement*: Claims that for all $(x, y) \in \mathcal{H}_1 \times \mathcal{H}_2$,
     $\langle K \bar{x}^k, y - y^{k+1}\rangle - \langle \bar{y}^{k+1}, K(x - x^{k+1})\rangle + g(x^{k+1}) - h(y) + h(y^{k+1}) - g(x) = f(\bar{x}^k, y) - f(\bar{x}^k, y^{k+1}) + f(x^{k+1}, \bar{y}^{k+1}) - f(x, \bar{y}^{k+1})$
     without assuming $\bar{x}^k \in \operatorname{dom} g$ or $\bar{y}^{k+1} \in \operatorname{dom} h$.
   - *Counterexample* (`counterexample_saddleFun_bar_diff_literal`): On $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$
     with $K = 0$, $g(x) = x^2 + \iota_{[0, 1]}(x)$, $h(y) = y^2$ (both proper, lower
     semicontinuous, $2$-strongly convex, with saddle point $(0, 0)$), $\tau_k \equiv \sigma_k \equiv 1/2$,
     $\alpha_k \equiv 2$, $\beta_k \equiv 0$, and $(x^0, y^0) = (1, 0)$, the first extrapolated
     iterate is $\bar{x}^1 = -1/2 \notin [0, 1]$. Consequently $g(\bar{x}^1) = +\infty$ and
     $f(\bar{x}^1, y) = +\infty$ for every $y \in \mathbb{R}$, rendering
     $f(\bar{x}^1, y) - f(\bar{x}^1, y^2)$ an indeterminate $(+\infty) - (+\infty)$ expression
     that cannot equal the finite, $y$-dependent left-hand side $1/16 - y^2$ under any binary
     extended-real subtraction convention.
   - *Repair*: Assume $g(\bar{x}^k) \ne +\infty$ and $h(\bar{y}^{k+1}) \ne +\infty$ (i.e.,
     $\bar{x}^k \in \operatorname{dom} g$ and $\bar{y}^{k+1} \in \operatorname{dom} h$). Proved in
     `Preliminaries.apmm_cross_term_eq_saddleFun_bar_diff`. (Note that downstream proofs in
     Sections 3 and 4 rely on Lemma 2.3(vi), not Lemma 2.3(vii).)

4. **Lemma 3.1 (Eq. (3.1), line 1693)**:
   - *Source statement*: The telescoping hypothesis writes
     $-\frac{\xi}{2\tau_{k-1}} \|x^k - x^{k+1}\|^2$ instead of
     $-\frac{\xi}{2\tau_{k-1}} \|x^k - x^{k-1}\|^2$.
   - *Counterexample* (`counterexample_weightedStepLyapunov_literal`): On $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$
     with $K = 0$, $g(x) = 2x^2$, $h(y) = 2y^2$, $(x^*, y^*) = (0, 0)$, $(x^0, y^0) = (1, 0)$,
     $\sigma_k \equiv 1$, $\alpha_k \equiv \beta_k \equiv 0$, $\xi = 1/2$, $\eta_4 = 1$, and
     $\tau_{-1} = 1/100$, $\tau_0 = 1$, $\tau_1 = 1/20$, $\tau_k = 1$ ($k \ge 2$), the literal
     inequality holds for every $k \in \mathbb{N}$, yet the conclusion at $N = 0$ evaluates to
     $4/5 \le 1/2$, which is false.
   - *Repair*: Replace $\|x^k - x^{k+1}\|^2$ in the negative step-difference term by
     $\|x^k - x^{k-1}\|^2$, matching the telescoping proof of Lemma 3.1 (lines 1720–1736) and
     Proposition 3.1(i) (line 1787). Proved in `Convergence.weightedStepLyapunov_le_of_step`.

5. **Proposition 3.2(i) (line 1878)**:
   - *Source statement*: Carries the same index typo $-\frac{\xi}{2\tau_{k-1}} \|x^k - x^{k+1}\|^2$
     instead of $-\frac{\xi}{2\tau_{k-1}} \|x^k - x^{k-1}\|^2$.
   - *Counterexample* (`counterexample_step_lyapunov_normSq_literal`): On $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$
     with $K = \mathrm{Id}$, $g(x) = x^2/2$, $h(y) = y^2/2$, $(x^*, y^*) = (0, 0)$,
     $(x^0, y^0) = (1, 0)$, $\tau_k \equiv 1$, $\sigma_k \equiv 1/2$, $\alpha_k \equiv \xi = 1/2$,
     $\beta_k \equiv 0$, $\eta_1 = 1$, $\eta_2 = 4$, and $\eta_3 = 1$, all four hypotheses of
     Proposition 3.2 hold, yet at $k = 1$ (where $x^1 = y^1 = 1/3$, $x^2 = 1/18$, $y^2 = 2/9$) the
     literal inequality evaluates to $216/1296 \ge 221/1296$, which is false.
   - *Repair*: Replace $-\frac{\xi}{2\tau_{k-1}} \|x^k - x^{k+1}\|^2$ by
     $-\frac{\xi}{2\tau_{k-1}} \|x^k - x^{k-1}\|^2$, matching the proof of Proposition 3.2(i)
     (line 1945). Proved in `Convergence.apmm_step_lyapunov_normSq`.

6. **Theorems 3.1–3.2 and Corollaries 3.1–3.2 (missing square on left-hand-side norms; lines 1997, 2001, 2110, 2114, 2251, 2255, 2385, 2389)**:
   - *Source statement*: The displayed iterate-convergence bounds omit the exponent $2$ on the
     left-hand-side norms $\|x^{k+1} - x^*\|$ and $\|y^{k+1} - y^*\|$ while keeping squared norms
     and linear contraction factor $\xi^{k+1}$ (resp. $\alpha^{k+1}$) on the right-hand side.
   - *Counterexample* (`counterexample_iterates_linear_conv_unsquared`): On $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$
     with $K = 0$, $g(x) = x^2$, $h(y) = y^2$, $\tau = \sigma = \alpha = \xi = 1/2$, $\beta = 0$,
     $\eta_1 = \eta_2 = \eta_3 = 1$, $\eta_4 = 1/2$, and $(x^0, y^0) = (1/10, 0)$, all hypotheses
     of Theorems 3.1–3.2 and Corollaries 3.1–3.2 hold, yet at $k = 0$ we have
     $\|x^1 - x^*\| = 1/20 > 1/200$.
   - *Repair*: Restore the squares $\|x^{k+1} - x^*\|^2$ and $\|y^{k+1} - y^*\|^2$ on the
     left-hand side (and provide the corresponding unsquared norm bounds with rate $\sqrt{\xi}$
     resp. $\sqrt{\alpha}$). Proved in `Convergence.apmm_iterates_linear_conv_{norm,normSq}`,
     `Convergence.apmm_iterates_norm_linear_conv_{norm,normSq}`,
     `Convergence.apmm_const_iterates_linear_conv_{norm,normSq}`, and
     `Convergence.apmm_const_iterates_norm_linear_conv_{norm,normSq}`.

7. **Theorems 3.1–3.2 and Corollaries 3.1–3.2 (uninverted dual prefactor; lines 2002–2003, 2115–2116, 2256, 2390)**:
   - *Source statement*: In the dual iterate bound, the coefficient
     $\frac{1}{\sup_i \sigma_i} - \xi \eta_4 \|K\|^2$ (resp. $\frac{1}{\sigma} - \alpha \eta_4 \|K\|^2$)
     appears in the numerator on the right-hand side instead of its reciprocal
     $\left(\frac{1}{\sup_i \sigma_i} - \xi \eta_4 \|K\|^2\right)^{-1}$.
   - *Counterexample* (`counterexample_iterates_linear_conv_uninverted_dual`): On
     $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$ with $K = 0$, $g(x) = x^2/4$, $h(y) = y^2/4$,
     $\tau = \sigma = 2$, $\alpha = \xi = 3/4$, $\beta = 0$, $\eta_4 = 2$, $\eta_1 = \eta_3 = 4$,
     $\eta_2 = 3$, and $(x^0, y^0) = (0, 1)$, all hypotheses of Theorems 3.1–3.2 and
     Corollaries 3.1–3.2 hold, yet even with the square restored on the left-hand side, at $k = 0$
     we have $\|y^1 - y^*\|^2 = 1/4 > 3/16$.
   - *Repair*: Divide by the positive coefficient $\frac{1}{\sup_i \sigma_i} - \xi \eta_4 \|K\|^2$
     (i.e., multiply by its inverse), as required by the preceding Lyapunov estimate in the proofs
     (lines 2067–2073 and 2180–2188). Proved in `Convergence.apmm_iterates_linear_conv_{norm,normSq}`
     and `Convergence.apmm_const_iterates_linear_conv_{norm,normSq}`.

8. **Proof of Theorem 3.1 (intermediate step, line 2071)**:
   - *Source step*: Lower-bounds
     $\left(\frac{1}{\sigma_{k+1}} - \xi \eta_4 \|K\|^2\right) \|y^* - y^{k+1}\|^2$ by
     $\left(\frac{1}{\sup_i \sigma_i} - \xi \eta_4\right) \|K\|^2 \|y^* - y^{k+1}\|^2$,
     misplacing the closing parenthesis before $\|K\|^2$.
   - *Counterexample* (`counterexample_iterates_proof_step_normSq_factor`): On
     $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$ with $K = 2 \cdot \mathrm{Id}$ ($\|K\| = 2$),
     $\tau = \eta_4 = 1/4$, $\sigma = 1$, and $\xi = 1/2$, we have
     $\xi \tau \sigma \|K\|^2 = 1/2 < 1$ and $\frac{1}{\sigma} - \xi \eta_4 \|K\|^2 = 1/2 > 0$,
     yet $\left(\frac{1}{\sigma} - \xi \eta_4\right)\|K\|^2 = 7/2 > 1/2$.
   - *Repair*: Keep $\|K\|^2$ inside the parentheses as
     $\left(\frac{1}{\sup_i \sigma_i} - \xi \eta_4 \|K\|^2\right) \|y^* - y^{k+1}\|^2$, matching
     Theorem 3.2's proof (line 2184).

9. **Proof of Proposition 4.2 (Eq. (4.4), line 2939)**:
   - *Source step*: Writes
     $\sum_{j=0}^k \frac{1}{\xi^j} = \frac{1}{\xi^k} \sum_{j=0}^k \xi^j = \frac{1}{\xi^k} \frac{1 - \xi^k}{1 - \xi} \ge \frac{1}{\xi^k}$
     for every $k \in \mathbb{N}$ and $\xi \in (0, 1)$.
   - *Counterexample* (`counterexample_geom_sum_formula_literal`): At $k = 0$ with $\xi = 1/2$,
     $\sum_{j=0}^0 \xi^{-j} = 1$ whereas $\xi^{-0} \frac{1 - \xi^0}{1 - \xi} = 0 < 1 = \xi^{-0}$.
   - *Repair*: The numerator exponent is $k + 1$ ($\frac{1 - \xi^{k+1}}{1 - \xi} \ge 1$), or more
     directly $\sum_{j=0}^k \xi^{-j} \ge \xi^{-k}$ since every summand is nonnegative and the
     $j = k$ term equals $\xi^{-k}$. Proved in `FunctionConvergence.apmm_geomErgodic_saddleFun_sub_le_{norm,normSq}`.

10. **Explicit `BddAbove` finiteness guards for real `ciSup` (Theorems 3.1–3.2, `ccspp_proximity_stronglyconvex.tex:1972-1993,2085-2106`; Theorem 4.1, `ccspp_proximity_stronglyconvex.tex:2984-3028`)**:
    - Mathlib's real `iSup` (`ciSup`) evaluates to `0` on unbounded sets. The formalized
      variable-parameter convergence theorems (`Convergence.apmm_iterates_linear_conv_*`,
      `Convergence.apmm_iterates_norm_linear_conv_*`, `Convergence.apmm_iterates_tendsto_*`,
      `FunctionLinearConvergence.apmm_functionValues_linear_conv_*`, and
      `FunctionLinearConvergence.apmm_functionValues_tendsto_*`) take explicit `BddAbove`
      hypotheses on $(\tau_k)_{k \in \mathbb{N}}$, $(\sigma_k)_{k \in \mathbb{N}}$,
      $((\xi - \alpha_k)^2)_{k \in \mathbb{N}}$, and $(\beta_k^2)_{k \in \mathbb{N}}$ (implicitly
      bounded above in the source whenever finite suprema appear in the hypotheses).

11. **Strengthened parameter hypotheses (Theorems 3.1–3.2, Corollaries 3.1–3.2, Theorem 4.1, Corollary 4.1)**:
    - The finite-horizon iterate bounds in `Theorems 3.1–3.2`
      (`Convergence.apmm_iterates_linear_conv_*`, `Convergence.apmm_iterates_norm_linear_conv_*`)
      omit the redundant hypotheses $\xi < 1$ (retained in `apmm_iterates_tendsto_*`) and
      $\xi (\sup_k \tau_k) (\sup_k \sigma_k) \|K\|^2 < 1$ (implied by $\sup_i \tau_i \le \eta_4$
      and $1 / \sup_i \sigma_i - \xi \eta_4 \|K\|^2 > 0$).
    - `Theorem 4.1` (`FunctionLinearConvergence.apmm_functionValues_linear_conv_*`,
      `apmm_functionValues_tendsto_*`) and `Corollary 4.1`
      (`FunctionLinearConvergence.apmm_const_functionValues_*`, lines 2987–2989 and 3198–3199)
      omit the auxiliary parameter $\eta_4$, which does not appear in any function-value
      conclusion and whose existence ($\eta_4 := \sup_i \tau_i$, resp. $\eta_4 := \tau_c$) is
      implied by $\xi (\sup_k \tau_k) (\sup_k \sigma_k) \|K\|^2 < 1$ (resp.
      $\alpha_c \tau_c \sigma_c \|K\|^2 < 1$).
    - `Corollaries 3.1–3.2` and `Corollary 4.1` (lines 2228–2236, 2359–2372, and 3188–3197)
      likewise omit the redundant initial parameter-existence inequalities on
      $\tau, \sigma, \alpha, \beta$ (and the finite-horizon bounds of `Corollaries 3.1–3.2`
      omit $\alpha_c < 1$, retained in `apmm_const_iterates_tendsto_*`), which are formalized
      separately in `Constants.lean` and
      `FunctionLinearConvergence.apmm_const_linear_conv_exists`.

12. **Prose rate-symbol typo in Corollary 4.1 (`ccspp_proximity_stronglyconvex.tex:3236`)**:
    - The compiled prose conclusion writes rate $\xi \in (0, 1)$ where $\alpha \in (0, 1)$ is
      meant, matching lines 3227, 3230, and 3246 as well as the formalized statements
      `FunctionLinearConvergence.apmm_const_functionValues_*`.

13. **Extended-real non-indeterminacy guards in Fact 2.1 (`ccspp_proximity_stronglyconvex.tex:833-861`)**:
    - `Preliminaries.ergodic_saddleFun_sub_le` adds the effective-domain disjunction
      $g(\hat{x}_k) \ne +\infty \lor h(\hat{y}_k) \ne +\infty$ so that $f(\hat{x}_k, \hat{y}_k)$
      avoids indeterminate $(+\infty) - (+\infty)$ in `EReal`.
    - `BilinearBounds.ergodic_ereal_convexConcave_sub_le` adds explicit `EReal`
      non-indeterminacy guards on $F(x^*, y^*)$, $F(x^{j+1}, \hat{y}_k)$, and
      $F(\hat{x}_k, y^{j+1})$ to prevent `EReal` subtraction degeneracies (`⊤ - ⊤ = ⊥` and
      `⊥ - ⊥ = ⊥`); the real-valued specialization `BilinearBounds.ergodic_convexConcave_sub_le`
      requires no such guards.

## Source & Attribution

- **Title**: *Alternating Proximity Mapping Method for Strongly Convex-Strongly Concave Saddle-Point Problems*
- **Author(s)**: Hui Ouyang
- **Copyright**: Copyright © 2023 Hui Ouyang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.20156 (`arXiv:2310.20156v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For real Hilbert spaces $\mathcal{H}_1, \mathcal{H}_2$, a bounded linear operator
$K : \mathcal{H}_1 \to \mathcal{H}_2$, and proper, lower semicontinuous, strongly convex
potentials $g : \mathcal{H}_1 \to \mathbb{R} \cup \{+\infty\}$ (modulus $\mu > 0$) and
$h : \mathcal{H}_2 \to \mathbb{R} \cup \{+\infty\}$ (modulus $\nu > 0$), the paper studies the
strongly convex–strongly concave saddle-point problem

$$\min_{x \in \mathcal{H}_1} \max_{y \in \mathcal{H}_2} f(x, y), \qquad f(x, y) = \langle K x, y \rangle + g(x) - h(y),$$

solved by the alternating proximity mapping method (APMM):

$$y^{k+1} = \operatorname{Prox}_{\sigma_k h}(\sigma_k K \bar{x}^k + y^k), \qquad \bar{y}^{k+1} = y^{k+1} + \beta_k(y^{k+1} - y^k),$$
$$x^{k+1} = \operatorname{Prox}_{\tau_k g}(-\tau_k K^* \bar{y}^{k+1} + x^k), \qquad \bar{x}^{k+1} = x^{k+1} + \alpha_k(x^{k+1} - x^k).$$

All compiled definitions, lemmas, facts, remarks, propositions, theorems, and corollaries in
`arXiv:2310.20156v1` are formalized in Lean 4 under standard Lean axioms, with amended statements
for nine source discrepancies (with machine-checked counterexamples) and four domain/parameter
formalization notes documented in `## Formalization Notes`.

## Module Map

| Module | Source sections & results | Key declarations |
|---|---|---|
| [`Constants.lean`](Papers/arxiv_2310_20156/Constants.lean) | Lemma 2.2 (items (i)–(x)) and constant-parameter existence | `exists_stepSizes_of_pos`, `exists_extrapol_alpha_of_lt`, `exists_extrapol_beta_of_lt`, `strongConvexity_nu_ge_of_alpha_ge`, `exists_eta4_of_lt`, `exists_eta3_{norm,normSq}`, `exists_eta1_{norm,normSq}`, `exists_eta2_{norm,normSq}`, `exists_const_apmm_params_{norm,normSq}` |
| [`Preliminaries.lean`](Papers/arxiv_2310_20156/Preliminaries.lean) | Section 1, Assumption 1.1, Lemma 2.1, Fact 2.1 (on `saddleFun`), APMM scheme, Lemmas 2.3–2.5 | `saddleFun`, `isSaddlePointOn_saddleFun_iff`, `subdifferential_mem_of_isSaddlePoint`, `saddleFun_sub_saddleFun_ge_of_isSaddlePoint`, `weightedErgodicAvg`, `ergodic_saddleFun_sub_le`, `apmmX`, `apmmY`, `apmmXBar`, `apmmYBar`, `eq_apmmSeq_of_rec`, `apmm_lyapunov_step_ineq`, `apmm_saddlePoint_step_ineq`, `apmm_cross_inner_sub_ge_{norm,normSq}`, `abs_inner_map_sub_le` |
| [`BilinearBounds.lean`](Papers/arxiv_2310_20156/BilinearBounds.lean) | Fact 2.1 (general extended-real and real-valued convex–concave cases) and Remark 2.1 (all 21 bilinear lower bounds) | `ergodic_ereal_convexConcave_sub_le`, `ergodic_convexConcave_sub_le`, `neg_mul_inner_map_ge_*`, `sub_mul_inner_map_ge_*`, `pos_mul_inner_map_ge_*` |
| [`Convergence.lean`](Papers/arxiv_2310_20156/Convergence.lean) | Lemma 3.1, Propositions 3.1–3.2, Theorems 3.1–3.2, Corollaries 3.1–3.2 | `weightedStepLyapunov_le_of_step`, `apmm_step_lyapunov_{norm,normSq}`, `apmm_weighted_lyapunov_{norm,normSq}`, `apmm_iterates_linear_conv_{norm,normSq}`, `apmm_iterates_norm_linear_conv_{norm,normSq}`, `apmm_iterates_tendsto_{norm,normSq}`, `apmm_const_iterates_linear_conv_{norm,normSq}`, `apmm_const_iterates_tendsto_{norm,normSq}` |
| [`FunctionConvergence.lean`](Papers/arxiv_2310_20156/FunctionConvergence.lean) | Lemmas 4.1–4.2, Propositions 4.1–4.2 | `geomErgodicX`, `geomErgodicY`, `geomErgodic_saddleFun_sub_le`, `apmm_saddleFun_step_sub_le`, `apmm_geom_saddleFun_step_le_{norm,normSq}`, `apmm_geom_saddleFun_sum_le_{norm,normSq}`, `apmm_geomErgodic_saddleFun_sub_le_{norm,normSq}` |
| [`FunctionLinearConvergence.lean`](Papers/arxiv_2310_20156/FunctionLinearConvergence.lean) | Theorem 4.1 (cases (a) and (b)) and Corollary 4.1 (cases (i) and (ii)) | `apmm_functionValues_linear_conv_{norm,normSq}`, `apmm_functionValues_tendsto_{norm,normSq}`, `apmm_const_functionValues_linear_conv_{norm,normSq}`, `apmm_const_functionValues_tendsto_{norm,normSq}`, `apmm_const_linear_conv_exists` |
| [`Errata.lean`](Papers/arxiv_2310_20156/Errata.lean) | Formalization notes counterexamples and polymorphic non-vacuity witnesses | `counterexample_*` (9 theorems), `nonvacuity_iterates_linear_conv_{norm,normSq}`, `nonvacuity_functionValues_linear_conv_{norm,normSq}` |

## Verification

- All declarations reside strictly inside `namespace Papers.arxiv_2310_20156`.
- Built and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
  zero `sorry`s and no additional axioms.
- Joint satisfiability of all main theorem hypotheses (iterate and ergodic function-value linear
  convergence in both the $\|K\|$ and $\|K\|^2$ regimes, with nonzero coupling operator
  $K = \mathrm{Id}$, nonzero extrapolation $\beta > 0$, and $x^0 \ne x^*$) is verified
  polymorphically on every nontrivial real Hilbert space in [`Errata.lean`](Papers/arxiv_2310_20156/Errata.lean).
