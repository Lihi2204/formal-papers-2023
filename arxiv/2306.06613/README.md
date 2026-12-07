# Parameter-Free Adaptive Gradient Methods for Strongly-Convex Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **arXiv:2306.06613v2** (*"Parameter-free version of Adaptive Gradient Methods for Strongly-Convex Functions"*). All declarations live in `namespace Papers.arxiv_2306_06613`.

## Source & Attribution

- **Title**: Parameter-free version of Adaptive Gradient Methods for Strongly-Convex Functions
- **Authors**: Deepak Gouda, Hassan Naveed, Salil Kamath
- **Copyright**: Copyright © 2023 Deepak Gouda, Hassan Naveed, Salil Kamath (retained by the original authors under CC BY 4.0)
- **Source**: [arXiv:2306.06613v2](https://arxiv.org/abs/2306.06613) (`https://arxiv.org/abs/2306.06613`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided **as-is, without warranties of any kind**, to the fullest extent permitted by applicable law, as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This directory (together with [the top-level module](Papers/arxiv_2306_06613/)) is an AI-generated Lean 4 formalization adapted from `arXiv:2306.06613v2`, translating the mathematical definitions, lemmas, and regret proofs into machine-checked Lean 4 and documenting four statement discrepancies in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the complete regret analysis of the two-level online convex optimization algorithm introduced in `arXiv:2306.06613v2` (with the four repairable statement discrepancies documented and proved in [Formalization Notes](#formalization-notes)):

1. **Problem Setting (Section 3)**: Online convex optimization over a nonempty closed convex domain $C \subseteq \mathbb{R}^d$ of Euclidean diameter at most $D$ with $0 \in C$, against $\lambda$-strongly convex loss functions $f_1, \dots, f_T : C \to \mathbb{R}$ whose gradients within $C$ have Euclidean norm at most $G$.
2. **Coupled Meta–Expert Algorithm (Section 4)**:
   - A grid of $\lceil \frac{1}{2} \log_2 T \rceil + 1$ learning rates $\eta_i = \frac{2^{-i}}{5 G D}$ with prior weights $\pi_1^{\eta_i} = \frac{c}{3(i+1)(i+2)}$, where $c = 1 + \frac{1}{1 + \lceil \frac{1}{2}\log_2 T \rceil}$.
   - Quadratic surrogate losses $s_t^\eta(x) = -\eta \langle x_t - x, g_t \rangle + \eta^2 G^2 \lVert x_t - x \rVert^2$, which are $2 \eta^2 G^2$-strongly convex.
   - Each expert $e$ maintains a diagonal preconditioning matrix $A_t^e = \mathrm{diag}(v_t^e) + \delta I$ accumulating coordinatewise squared surrogate gradients and updates $x_{t+1}^e = \Pi_C^{A_t^e}(x_t^e - \alpha (A_t^e)^{-1} \nabla s_t^{\eta_e}(x_t^e))$.
   - The meta-learner aggregates expert iterates via $x_t = \frac{\sum_e w_t^e \eta_e x_t^e}{\sum_e w_t^e \eta_e}$ and updates weights exponentially using $s_t^{\eta_e}(x_t^e)$.
3. **Regret Bounds (Section 5 & Appendix A)**:
   - **Lemma 1** (`Papers.arxiv_2306_06613.scadagradInverseTraceSum`, `scadagrad_rollout_bound`): logarithmic upper bound on $\sum_{t=1}^T \langle \nabla s_t, A_t^{-1} \nabla s_t \rangle$.
   - **Lemma 2** (`rollout_expertMatrix_increment_le`, `rollout_expertMatrix_initial_le`): diagonal Loewner bounds $A_t - A_{t-1} - \alpha\,\mathrm{diag}(\mu) \preceq 0$ and $A_1 - \alpha\,\mathrm{diag}(\mu) \preceq \delta I$ for $\mu = 2\eta^2 G^2$ and parameter-free step size $\alpha \ge \frac{49}{50}$ (in particular $\alpha = 1$), paired with the full-rollout counterexample `not_literal_lemma2_with_quarter_inv_eta_sq` for $\alpha = \frac{1}{4\eta^2}$.
   - **Lemma 3 & Appendix A** (`metaPotential_succ_le`, `meta_regret_bound`): potential-function monotonicity showing meta-regret at most $2 \ln\!\left(\sqrt{3}\left(\frac{1}{2}\log_2 T + 3\right)\right)$.
   - **Lemma 4 & Lemma 5** (`expert_prelim_rollout`, `expert_regret_bound`, `expert_regret_uniform_bound`): weighted-projection one-step inequality and $O(d \log T)$ expert surrogate regret bound.
   - **Total Regret (Section 5.4)** (`total_regret_data_dependent_bound`, `total_regret_bound`): parameter-free regret bound
     $$\sum_{t=1}^T \bigl(f_t(x_t) - f_t(x^*)\bigr) \le \left(\frac{9 G^2}{2 \lambda} + 10 G D\right) A_T = O(d \log T)$$
     requiring no prior knowledge of $\lambda$ or $T$ in $\alpha = 1$, accompanied by a concrete non-degenerate quadratic witness on $\mathbb{R}^2$ (`nonvacuity_finTwo_quadratic_witness`).

## Module Structure

| Module | Paper Section | Key Declarations (`Papers.arxiv_2306_06613.*`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2306_06613/Defs.lean) | Sections 3 & 4 | `IsFirstOrderStrongConvex`, `surrogateLoss`, `surrogateGrad`, `numExpertsGap`, `expertEta`, `priorNormConst`, `priorWeight`, `MetaExpertState`, `metaAction`, `expertMatrix`, `metaExpertStep`, `metaExpertRollout`, `roundSurrogateGrad`, `roundSurrogateLoss`, `unnormMetaWeight` |
| [`Setup.lean`](Papers/arxiv_2306_06613/Setup.lean) | Sections 3 & 4 | `isFirstOrderStrongConvex_iff_strongConvexOn`, `surrogateLoss_taylor_eq`, `hasGradientAt_surrogateLoss`, `strongConvexOn_surrogateLoss`, `exists_grid_expertEta_between`, `sum_priorWeight_eq_one_third`, `log_inv_priorWeight_le`, `posDef_expertMatrix`, `metaExpertRollout_mem`, `metaAction_rollout_eq_unnorm` |
| [`MatrixBounds.lean`](Papers/arxiv_2306_06613/MatrixBounds.lean) | Section 5.1 | `scadagradInverseTraceSum`, `scadagrad_rollout_bound`, `rollout_expertMatrix_increment_le`, `rollout_expertMatrix_initial_le`, `not_literal_lemma2_with_quarter_inv_eta_sq` |
| [`MetaRegret.lean`](Papers/arxiv_2306_06613/MetaRegret.lean) | Section 5.2 & Appendix A | `metaPotential`, `metaPotential_zero_eq_one_third`, `not_metaPotential_zero_eq_one`, `metaPotential_succ_le`, `meta_regret_bound` |
| [`ExpertRegret.lean`](Papers/arxiv_2306_06613/ExpertRegret.lean) | Section 5.3 | `expert_prelim_step`, `expert_prelim_rollout`, `expert_regret_bound`, `sum_log_roundSurrogateGrad_le`, `expert_regret_uniform_bound`, `not_expert_regret_step_without_half` |
| [`TotalRegret.lean`](Papers/arxiv_2306_06613/TotalRegret.lean) | Section 5.4 | `totalSurrogateUpperBound`, `one_lt_totalSurrogateUpperBound`, `regret_tradeoff_over_grid`, `total_regret_data_dependent_bound`, `total_regret_bound`, `total_regret_sec54_gamma_identity`, `not_total_regret_gamma_coeff_one`, `not_total_regret_missing_inv_eta`, `not_literal_sec54_missing_inv_eta_rollout`, `nonvacuity_finTwo_quadratic_witness` |
| [Formalization Notes](#formalization-notes) | Compiled TeX (`v1`) | Statement discrepancies identified during formalization, counterexamples, and repaired statements |

## Formalization Notes

All notes below apply to the compiled LaTeX source of **arXiv:2306.06613v2** (*"Parameter-free version of Adaptive Gradient Methods for Strongly-Convex Functions"*, Deepak Gouda, Hassan Naveed, Salil Kamath). All Lean declarations referenced below lie in `namespace Papers.arxiv_2306_06613`.

### 1. Strong Convexity Modulus of the Surrogate Loss and Omitted `1/2` Factor in Lemma 5

- **Compiled source location**: `main.tex`, Section 4, line 157; `expert_regret.tex`, Section 5.3 (Lemma 5), lines 31 and 35 (`arXiv:2306.06613v2`).
- **Discrepancy**:
  1. For the surrogate loss $s_t^\eta(x) = -\eta \langle x_t - x, g_t \rangle + \eta^2 G^2 \lVert x_t - x \rVert^2$, the second-order Taylor remainder is
     $$s_t^\eta(x_1) - s_t^\eta(x_2) - \langle \nabla s_t^\eta(x_2), x_1 - x_2 \rangle = \eta^2 G^2 \lVert x_1 - x_2 \rVert^2 = \frac{2\eta^2 G^2}{2} \lVert x_1 - x_2 \rVert^2.$$
     Under Definition 1 (`main.tex`, lines 130–131), $s_t^\eta$ is therefore **$2\eta^2 G^2$-strongly convex** (matching $\mu = 2\eta^2 G^2$ in Lemma 2, `main.tex` line 191), rather than having second derivative $\eta^2 G^2$ as stated at `main.tex` line 157.
  2. In the proof of Lemma 5 (`expert_regret.tex`, lines 31 and 35), the first-order strong-convexity bound for $\mu = 2\eta^2 G^2$ is written as
     $$s_t^\eta(x_t^\eta) - s_t^\eta(x^*) \le \langle \nabla s_t^\eta(x_t^\eta), x_t^\eta - x^* \rangle - \lVert x_t^\eta - x^* \rVert_{\mathrm{diag}(\mu)}^2$$
     (also writing $x_t - x^*$ in the inner product at line 31 before invoking Lemma 4 at line 32), omitting the factor of $\frac{1}{2}$ from Definition 1.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2306_06613.not_expert_regret_step_without_half` (`ExpertRegret.lean`) exhibits a grid-faithful counterexample on `EuclideanSpace ℝ (Fin 1)` ($G = 1$, $D = 1$, $\eta = \eta_0 = \frac{1}{5}$, $\mu = \frac{2}{25}$, $x_t = 0$, $g_t = 0$, $x_t^\eta = (\frac{1}{2})$, $x^* = 0$, satisfying $\lVert g_t \rVert \le G$ and $\lVert x_t^\eta - x_t \rVert \le D$) where $s_t^\eta(x_t^\eta) - s_t^\eta(x^*) = \frac{1}{100} > 0 = \frac{1}{50} - \frac{1}{50}$.
  - `Papers.arxiv_2306_06613.surrogateLoss_taylor_eq` and `Papers.arxiv_2306_06613.strongConvexOn_surrogateLoss` (`Setup.lean`) establish the exact $2\eta^2 G^2$-strong convexity identity, and `Papers.arxiv_2306_06613.expert_regret_bound` (`ExpertRegret.lean`) carries the $\frac{1}{2}$ factor consistently through the telescoping sum.

### 2. Expert Step Size $\alpha = \frac{1}{4\eta^2}$ vs. Parameter-Free $\alpha \ge \frac{49}{50}$ in Lemma 2 and Section 5.4

- **Compiled source location**: `main.tex`, Algorithm 2 (line 170) and Lemma 2 (lines 191–222); `expert_regret.tex`, line 24; `total_regret.tex`, lines 8–68 (`arXiv:2306.06613v2`).
- **Discrepancy**:
  1. With $\mu = 2\eta^2 G^2$ and literal $\alpha = \frac{1}{4\eta^2}$, the diagonal entries of $2\alpha\,\mathrm{diag}(\mu)$ equal $4\alpha \eta^2 G^2 = G^2$, whereas the squared coordinate gradients of $\nabla s_t^\eta(x_t^\eta) = \eta g_t + 2\eta^2 G^2 (x_t^\eta - x_t)$ satisfy
     $$(\nabla s_t^\eta(x_t^\eta))_j^2 \le \lVert \nabla s_t^\eta(x_t^\eta) \rVert^2 \le \eta^2 G^2 (1 + 2\eta G D)^2.$$
     When $D$ is small (so $\eta_0 = \frac{1}{5 G D}$ is large), $(\nabla s_t^\eta)_j^2$ can exceed $G^2 = 2\alpha \mu$, violating both $A_1 - 2\alpha\,\mathrm{diag}(\mu) \preceq \delta I$ and $A_t - A_{t-1} - 2\alpha\,\mathrm{diag}(\mu) \preceq 0$ even along an actual execution of Algorithms 1 and 2.
  2. Furthermore, in Section 5.4 (`total_regret.tex`, lines 15–26), $E_T = \frac{D^2 d \delta}{2\alpha} + \frac{\alpha}{2} \sum_{i=1}^d \log\bigl(\frac{\lVert \nabla s_{1:T,i} \rVert^2 + \delta}{\delta}\bigr)$ is treated as independent of $\eta$ when optimizing over $\eta$ on the dyadic grid; if $\alpha = \frac{1}{4\eta^2}$, then $\frac{\alpha}{2} = \frac{1}{8\eta^2}$ grows as $\eta^{-2}$ for small grid points $\eta_i$.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2306_06613.not_literal_lemma2_with_quarter_inv_eta_sq` (`MatrixBounds.lean`) gives an explicit full-rollout counterexample along `metaExpertRollout` on `C = Metric.closedBall 0 (1 / 200) ⊆ EuclideanSpace ℝ (Fin 1)` ($D = \frac{1}{100}$, $G = 1$, $\delta = 1$, $\lambda = \frac{1}{2}$, $f_t(x) = \frac{1}{2} x_0 + \frac{1}{4}\lVert x \rVert^2$, $\eta_0 = 20$, $\alpha = \frac{1}{4\eta_0^2} = \frac{1}{1600}$, $\mu = 800$) verifying all standing hypotheses (Assumptions 1–3, $0 \in C$, closed convex $C$) while disproving both $A_1 - 2\alpha\,\mathrm{diag}(\mu) \preceq \delta I$ and $A_2 - A_1 - 2\alpha\,\mathrm{diag}(\mu) \preceq 0$.
  - Because Lemma 5 with the $\frac{1}{2}$ factor requires $A_t - A_{t-1} - \alpha\,\mathrm{diag}(\mu) \preceq 0$ and $A_1 - \alpha\,\mathrm{diag}(\mu) \preceq \delta I$ (`expert_regret.tex`, line 35), and every grid point $\eta_i \le \frac{1}{5 G D}$ satisfies $(\nabla s_t^{\eta_i})_j^2 \le \frac{49}{25} \eta_i^2 G^2$, both matrix inequalities hold for **any** $\eta$-independent step size $\alpha \ge \frac{49}{50}$ (in particular the parameter-free constant $\alpha = 1$). This is formalized in `Papers.arxiv_2306_06613.rollout_expertMatrix_increment_le`, `rollout_expertMatrix_initial_le`, `expert_regret_bound`, `total_regret_data_dependent_bound`, and `total_regret_bound`.

### 3. Missing $\frac{1}{\eta}$ Factor and Algebraic Coefficient in Total Regret (Section 5.4)

- **Compiled source location**: `total_regret.tex`, Section 5.4, lines 8 and 64–67 (`arXiv:2306.06613v2`).
- **Discrepancy**:
  1. At `total_regret.tex` line 8, dividing $\sum_{t=1}^T (s_t^\eta(x_t^\eta) - s_t^\eta(x^*))$ by $\eta$ yields $\frac{E_T}{\eta}$, so the factor $\frac{1}{\eta}$ applies to the entire expression $\frac{D^2 d \delta}{2\alpha} + \frac{\alpha}{2} \sum_{i=1}^d \log\bigl(\frac{\lVert \nabla s_{1:T,i} \rVert^2 + \delta}{\delta}\bigr)$ rather than only to its first term.
  2. At `total_regret.tex` lines 64–66, substituting $\gamma = \frac{\mu}{3 G^2}$ into
     $$\left(\frac{3\gamma}{2} - \frac{\mu}{2 G^2}\right) V_T^S + \left(\frac{3}{2\gamma} + 10 G D\right) A_T$$
     gives $\frac{3}{2 \cdot (\mu / (3 G^2))} + 10 G D = \frac{9 G^2}{2\mu} + 10 G D$, rather than $\frac{G^2}{\mu} + 10 G D$ (where $\mu$ denotes the strong-convexity modulus $\lambda$ of $f_t$).
- **Lean counterexamples & repair**:
  - `Papers.arxiv_2306_06613.not_literal_sec54_missing_inv_eta_rollout` (`TotalRegret.lean`) gives an explicit full-rollout counterexample along `metaExpertRollout` on `C = Metric.closedBall (EuclideanSpace.single 0 (1 / 2)) (1 / 2) ⊆ EuclideanSpace ℝ (Fin 1)` ($D = 1$, $G = 1$, $\delta = \frac{9}{400}$, $\lambda = \frac{1}{2}$, $\alpha = 1$, $T = 1$, $f_t(x) = -\frac{3}{4} x_0 + \frac{1}{4}\lVert x \rVert^2$, $x^* = (1) \in C$) where all standing hypotheses hold yet the divided expert-regret bound omitting $\frac{1}{\eta}$ on the logarithmic sum is strictly exceeded ($\frac{11}{20} > \frac{9}{160} + \frac{1}{2}\ln 2$), alongside the scalar check `Papers.arxiv_2306_06613.not_total_regret_missing_inv_eta`.
  - `Papers.arxiv_2306_06613.total_regret_sec54_gamma_identity` and `Papers.arxiv_2306_06613.not_total_regret_gamma_coeff_one` (`TotalRegret.lean`) prove the exact substitution identity yielding $\frac{9 G^2}{2\lambda} + 10 G D$ and refute the coefficient $\frac{G^2}{\lambda} + 10 G D$.
  - `Papers.arxiv_2306_06613.total_regret_data_dependent_bound` and `Papers.arxiv_2306_06613.total_regret_bound` (`TotalRegret.lean`) prove the repaired total regret bounds with the exact coefficient $\frac{9 G^2}{2\lambda} + 10 G D$ and an $\eta$-independent upper envelope $A_T = O(d \log T)$. In `total_regret_data_dependent_bound`, because $\nabla s_t^{\eta_e}(x_t^{\eta_e})$ depends on the expert index $e$ while `total_regret.tex` lines 15–26 treat $E_T$ and $A_T$ as $\eta$-independent when choosing $\hat\eta$, `A_T_data` takes the grid supremum `Finset.univ.sup'` (`maxLogSum`) over $e \in \{0, \dots, k\}$. Both theorems also make explicit the standing domain and positivity assumptions ($0 \in C$ for Algorithm 2's initialization $x_1^\eta = 0 \in C$ at `main.tex` line 162, `IsClosed C` for the weighted projection $\Pi_C^A$ at `main.tex` line 137, $0 < G, D, \delta, \lambda$, and $1 \le T$).

### 4. Prior Weight Normalization, Grid Indexing, and $\Phi(0)$ in Appendix A

- **Compiled source location**: `main.tex`, Section 4 (lines 174–177) and Appendix A (lines 284, 287, and 292) (`arXiv:2306.06613v2`).
- **Discrepancy**: For $\pi_1^{\eta_i} = \frac{c}{3(i+1)(i+2)}$ ($i \in \{0, \dots, k\}$) with $c = 1 + \frac{1}{1+k}$ and $k = \lceil \frac{1}{2}\log_2 T \rceil$ (so there are $k + 1$ experts as specified at `main.tex` line 292, rather than $\lceil \frac{1}{2}\log_2 T \rceil$ as written in prose at `main.tex` line 174), telescoping $\sum_{i=0}^k \frac{1}{(i+1)(i+2)} = 1 - \frac{1}{k+2} = \frac{1}{c}$ gives
  $$\Phi(0) = \sum_{i=0}^k \pi_1^{\eta_i} = \frac{1}{3},$$
  rather than $\Phi(0) = 1$ as written at `main.tex` line 287 (and `main.tex` line 284 writes $x_T^\eta$ in place of $x_{T+1}^\eta$ in the numerator of $x_{T+1}$).
- **Lean counterexample & repair**:
  - `Papers.arxiv_2306_06613.not_metaPotential_zero_eq_one` (`MetaRegret.lean`) witnesses $\sum_{i \in \mathrm{range}\,1} \pi_1^{\eta_i} \ne 1$ at $k = 0$, while `Papers.arxiv_2306_06613.sum_priorWeight_eq_one_third` (`Setup.lean`) and `Papers.arxiv_2306_06613.metaPotential_zero_eq_one_third` (`MetaRegret.lean`) prove $\Phi(0) = \frac{1}{3}$ for all $k$. Because $\Phi(0) = \frac{1}{3} \le 1$, the conclusion of Lemma 3 (`Papers.arxiv_2306_06613.meta_regret_bound`) still holds verbatim.
