# No-Regret Learning in Dynamic Competition with Reference Effects Under Logit Demand

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Mengzi Amy Guo, Donghao Ying, Javad Lavaei, and Zuo-Jun Max Shen, *"No-Regret Learning in Dynamic Competition with Reference Effects Under Logit Demand"* (`arXiv:2305.17567v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

Three minor boundary/subscript discrepancies in `arXiv:2305.17567v1` are documented with compiling counterexamples and amended statements in [Formalization Notes](#formalization-notes).

All items below refer to the compiled LaTeX source of Mengzi Amy Guo, Donghao Ying, Javad Lavaei, and Zuo-Jun Max Shen, *"No-Regret Learning in Dynamic Competition with Reference Effects Under Logit Demand"* (`arXiv:2305.17567v1`).

### 1. Memory Parameter Domain $\alpha \in [0, 1]$ vs. $\alpha \in [0, 1)$ (`sec/2_model.tex:32`)

- **Source location**: `sec/2_model.tex:32` (`arXiv:2305.17567v1`), where the memory parameter is stated as $\alpha \in [0, 1]$, whereas the convergence and rate proofs in Appendix D (`appendix/appendix_D.tex:43, 54-58`) and Appendix E (`appendix/appendix_E.tex:32`) require strict contraction $\alpha \in [0, 1)$ (dividing by $1 - \alpha^2$ and $1 - \alpha$, and using $\alpha^t \to 0$).
- **Note**: At the endpoint $\alpha = 1$, the reference-price update $r_i^{t+1} = \alpha r_i^t + (1 - \alpha) p_i^t$ reduces to $r_i^{t+1} = r_i^t$ for all $t \ge 0$. Consequently, if $\mathbf{r}^0 \ne \mathbf{p}^{\star\star}$, the reference price path remains frozen at $\mathbf{r}^0$ and cannot converge to $\mathbf{p}^{\star\star}$ in Lemma E.1, Theorem 4.1, or Theorem 4.2.
- **Counterexample**: [`Papers.arxiv_2305_17567.erratum_alpha_eq_one_ref_frozen`](Papers/arxiv_2305_17567/ErrataExamples.lean) constructs the trajectory with $\alpha = 1$ on the Section 2 benchmark market (`section2ExampleMarket`) starting from $\mathbf{r}^0 = (0.5, 0.5)$ and $\mathbf{p}^0 = (7.5, 7.5)$, proving $r_H^t = 1/2$ for all $t \ge 0$ while $p_H^{\star\star} > 1/2$.
- **Formalized statement**: Require $\alpha \in [0, 1)$ (`DuopolyMarket.halpha_nonneg : 0 ≤ alpha` and `DuopolyMarket.halpha_lt : alpha < 1`), matching `appendix/appendix_D.tex:43, 54-58` and `appendix/appendix_E.tex:32`.

### 2. Subscript Typo $b_H + c_L$ in Upper Bound $M_G$ (`appendix/appendix_E.tex:233, 265`)

- **Source location**: `appendix/appendix_E.tex:233` and `appendix/appendix_E.tex:265` (`arXiv:2305.17567v1`), which write
  $$M_G := \max\left\{\frac{1}{(b_H + c_L)\underline{p}}, \frac{1}{(b_L + c_L)\underline{p}}\right\} + 1.$$
- **Note**: In `appendix/appendix_E.tex:260`, the coordinatewise bound is derived as $|G_i(\mathbf{p}, \mathbf{r})| \le \frac{1}{(b_i + c_i)\underline{p}} + 1$. Taking the maximum over $i \in \{H, L\}$ requires $b_H + c_H$ in the first denominator rather than $b_H + c_L$. When $c_L \gg c_H$, the expression with $b_H + c_L$ is strictly smaller than $|G_H(\mathbf{p}, \mathbf{r})|$.
- **Counterexample**: [`Papers.arxiv_2305_17567.erratum_mgBound_subscript_typo`](Papers/arxiv_2305_17567/ErrataExamples.lean) constructs an admissible asymmetric market (`asymmetricMGBoundMarket` with $a_H = a_L = 0$, $b_H = c_H = 1$, $b_L = c_L = 10$, $\underline{p} = 1/100$, $\overline{p} = 10$, $\alpha = 1/2$) and evaluates $\mathbf{p} = \mathbf{r} = (\underline{p}, \underline{p})$, showing that the literal expression equals $111/11 < 11$ whereas $|G_H(\mathbf{p}, \mathbf{r})| > 49$.
- **Formalized statement**: Define $M_G := \max\left\{\frac{1}{(b_H + c_H)\underline{p}}, \frac{1}{(b_L + c_L)\underline{p}}\right\} + 1$ (`DuopolyMarket.mgBound` in [`Model.lean`](Papers/arxiv_2305_17567/Model.lean)).

### 3. Boundary Case in Monotonicity of $\widehat{G}_i(\mathbf{p})$ (`appendix/appendix_E.tex:191`)

- **Source location**: Lemma E.4 (`\label{lemma: Ghat}`, `appendix/appendix_E.tex:191`, `arXiv:2305.17567v1`), which states that $\widehat{G}_i(\mathbf{p}) := \mathrm{sign}(p_i^{\star\star} - p_i) G_i(\mathbf{p}, \mathbf{p})$ is always increasing as $|p_i^{\star\star} - p_i|$ increases.
- **Note**: At the coordinate axis $p_i = p_i^{\star\star}$, the sign factor satisfies $\mathrm{sign}(0) = 0$ so $\widehat{G}_i(\mathbf{p}) = 0$, whereas the proof (`appendix/appendix_E.tex:201`) uses weak inequalities $\mathrm{sign}(p_H^{\star\star} - p_H) \le 0$ on $N_1 \cup N_4$ and $\ge 0$ on $N_2 \cup N_3$. When $p_H = p_H^{\star\star}$ and $p_L = \overline{p} > p_L^{\star\star}$, perturbing $p_H$ slightly above $p_H^{\star\star}$ keeps $G_H(\mathbf{q}, \mathbf{q}) > 0$ by continuity, so $\widehat{G}_H(\mathbf{q}) = -G_H(\mathbf{q}, \mathbf{q}) < 0 = \widehat{G}_H(\mathbf{p})$ strictly decreases while $|p_H^{\star\star} - p_H|$ increases.
- **Counterexample**: [`Papers.arxiv_2305_17567.erratum_signGrad_boundary_strict_decrease`](Papers/arxiv_2305_17567/ErrataExamples.lean) exhibits $\mathbf{p} = (p_H^{\star\star}, \overline{p})$ and $\mathbf{q} = (p_H^{\star\star} + 1/10, \overline{p})$ in $N_1$ on `section2ExampleMarket`, proving $|p_H^{\star\star} - p_H| < |p_H^{\star\star} - q_H|$ and $\widehat{G}_H(\mathbf{q}) < \widehat{G}_H(\mathbf{p})$.
- **Formalized statement**: Restrict own-coordinate monotonicity of $\widehat{G}_i(\mathbf{p})$ to comparisons strictly on the same side of $p_i^{\star\star}$, i.e., $(p_i^{\star\star} - p_{1,i})(p_i^{\star\star} - p_{2,i}) > 0$ (`DuopolyMarket.signGrad_mono_self` in [`LyapunovG.lean`](Papers/arxiv_2305_17567/LyapunovG.lean)).

## Source & Attribution

- **Title**: *No-Regret Learning in Dynamic Competition with Reference Effects Under Logit Demand*
- **Author(s)**: Mengzi Amy Guo, Donghao Ying, Javad Lavaei, Zuo-Jun Max Shen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2305.17567 (`arXiv:2305.17567v1`); arXiv cs.GT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2305.17567v1` (all mathematical definitions, lemmas, propositions, theorems, and remarks in Sections 2–4 and Appendices A–E; the simulated trajectory plots in Figure 1 / Examples 1–3 are empirical illustrations, while their calibrated parameters and initial conditions are formalized in [`ErrataExamples.lean`](Papers/arxiv_2305_17567/ErrataExamples.lean)).
- **Canonical carriers**:
  - `EuclideanSpace ℝ Firm` for price vectors $\mathbf{p} = (p_H, p_L)$ and reference-price vectors $\mathbf{r} = (r_H, r_L)$, with `gradient` / `HasGradientAt` for reference-price gradients.
  - `Set.projIcc` for Euclidean projection onto $\mathcal{P} = [\underline{p}, \overline{p}]$, `Real.sign` for quadrant sign factors, and `Function.IsFixedPt` for dynamical-system fixed points.
  - `Real.lambertW` for the Lambert-$W$ upper bound on the stationary Nash equilibrium.
  - `GameTheory.IsNashEquilibriumOn` for single-period Nash equilibria, stationary Nash equilibria, and the four-player online game in Appendix A.

## Section-to-Module Mapping

| Paper Section / Appendix | Formalized Results | Lean Module(s) |
| --- | --- | --- |
| Section 2 (`sec/2_model.tex`) | MNL demand, revenue, exponential smoothing, single-period NE, SNE, sufficient Lambert-$W$ outer box condition | [`Model.lean`](Papers/arxiv_2305_17567/Model.lean) |
| Proposition 2.1, Appendix B (`appendix/appendix_B.tex`) | Unconstrained SNE $\mathbf{p}^{\star\star}$, Lambert-$W$ bounds, and constrained SNE existence and uniqueness under $\mathbf{p}^{\star\star} \in \mathcal{P}^2$ | [`StationaryNE.lean`](Papers/arxiv_2305_17567/StationaryNE.lean) |
| Section 2 (`sec/2_model.tex`), Section 3 (`sec/3_learning.tex`), Appendix B (`appendix/appendix_B.tex`) | Equilibrium pricing policy $\mathbf{p}^\star(\mathbf{r})$ via Banach contraction and first-order system; Online Projected Gradient Ascent | [`Equilibrium.lean`](Papers/arxiv_2305_17567/Equilibrium.lean), [`LearningAlgorithm.lean`](Papers/arxiv_2305_17567/LearningAlgorithm.lean) |
| Appendix A (`appendix/appendix_A.tex`) | Four-player online game and dynamical-system reformulations; equivalence of fixed points and SNE | [`LearningAlgorithm.lean`](Papers/arxiv_2305_17567/LearningAlgorithm.lean) |
| Lemma E.1, Lemma E.5 | Partial derivatives and Lipschitz bounds for $G_i(\mathbf{p}, \mathbf{r})$; asymptotic tracking $\mathbf{r}^t - \mathbf{p}^t \to 0$ | [`LearningAlgorithm.lean`](Papers/arxiv_2305_17567/LearningAlgorithm.lean) |
| Lemma E.2, Lemma E.4 | Quadrant decomposition $N_1, \dots, N_4$, weighted $\ell_1$ metric $\varepsilon(\mathbf{p})$, monotonicity of $\widehat{G}_i(\mathbf{p})$, and positive lower bounds on $\mathcal{G}(\mathbf{p})$ | [`LyapunovG.lean`](Papers/arxiv_2305_17567/LyapunovG.lean) |
| Lemma E.3 | Local quadratic lower bound $\mathcal{H}(\mathbf{p}) \ge \gamma \|\mathbf{p} - \mathbf{p}^{\star\star}\|_2^2$ around $\mathbf{p}^{\star\star}$ | [`LyapunovH.lean`](Papers/arxiv_2305_17567/LyapunovH.lean) |
| Section 4 (`sec/4_convergence.tex`), Theorem 4.1, Remark 4.1, Appendix C | Single-step weighted $\ell_1$ bounds, quadrant-escape and infinitely often entry into $N^1_\epsilon$, local forward invariance of $N^2_\epsilon$, global convergence of OPGA, and constant step-size neighborhood invariance | [`GlobalConvergenceStep.lean`](Papers/arxiv_2305_17567/GlobalConvergenceStep.lean), [`GlobalConvergencePart1Jump.lean`](Papers/arxiv_2305_17567/GlobalConvergencePart1Jump.lean), [`GlobalConvergencePart1.lean`](Papers/arxiv_2305_17567/GlobalConvergencePart1.lean), [`GlobalConvergence.lean`](Papers/arxiv_2305_17567/GlobalConvergence.lean) |
| Section 4 (`sec/4_convergence.tex`), Theorem 4.2, Appendix D | $\mathcal{O}(1/t^2)$ tracking error decay and $\mathcal{O}(1/t)$ convergence rate for $\mathbf{p}^t$ and $\mathbf{r}^t$ under $\eta^t = \Theta(1/t)$ | [`ConvergenceRate.lean`](Papers/arxiv_2305_17567/ConvergenceRate.lean) |
| Section 2 (`sec/2_model.tex:87`), Section 4 Figure 1 (`sec/4_convergence.tex:80`), `## Formalization Notes` | Non-vacuity market instances and compiling counterexamples for minor source discrepancies | [`ErrataExamples.lean`](Papers/arxiv_2305_17567/ErrataExamples.lean) |
