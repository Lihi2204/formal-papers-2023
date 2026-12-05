# Online Combinatorial Linear Optimization via a Frank-Wolfe-based Metarounding Algorithm

Lean 4 formalization of Ryotaro Mitsuboshi, Kohei Hatano, and Eiji Takimoto, *Online Combinatorial Linear Optimization via a Frank-Wolfe-based Metarounding Algorithm* (`arXiv:2310.12629`; compiled source `main.tex`, titled *An Improved Metarounding Algorithm via Frank-Wolfe*), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

**Scope summary:** All sound definitions, upstream foundations, and logically independent claims of `arXiv:2310.12629` are formalized and proved in full (Definitions 1–3, Footnote 1, Theorem 1, the OLO $\alpha$-regret reduction, Carr–Vempala existence, LP strong duality, Proposition 1 with its $\mathbb{N}^n$ counterexample and sharp $\max(1, D_\infty) M$ repair, entropy regularization and regularized Fenchel duality, Algorithm 1, Lemma 1 with its $\ell_0 \cdot x \le 1$ and $x_i > 0$ analyses, and the repaired $O(M^2 D_\infty^2 \ln(n) / \epsilon^2)$ convergence theorem together with the $M \le 1$ special case). Three key claims in Section 4 — the unweighted smoothness/strong-convexity claim (`main.tex:980–981`), Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`), and Theorem 2 (`thm:convergence-rate`, `main.tex:1167–1173`) — do not hold as stated under the paper's standing hypotheses and are formally refuted under standard Lean axioms; the concluding $O(D_\infty^2 \ln(n) / \epsilon^2)$ metarounding guarantee (`main.tex:1220–1230`) depends on Theorem 2 and is therefore not formalized.

## Source & Attribution

- **Title**: *Online Combinatorial Linear Optimization via a Frank-Wolfe-based Metarounding Algorithm*
- **Author(s)**: Ryotaro Mitsuboshi, Kohei Hatano, Eiji Takimoto
- **Copyright**: Copyright © 2023 Ryotaro Mitsuboshi, Kohei Hatano, Eiji Takimoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12629 (`arXiv:2310.12629`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

The following compiled claims in `arXiv:2310.12629` are formally disproved under standard Lean axioms with all standing and local paper hypotheses satisfied (standing-hypothesis joint non-vacuity is verified by `Papers.arxiv_2310_12629.nonvacuity_metarounding_instance` and `Papers.arxiv_2310_12629.nonvacuity_ge_one_instance`):

- **Unweighted strong convexity of $H$ and $\eta$-smoothness of $H^\star$ (`main.tex:980–981`, `arXiv:2310.12629`)**: disproved by `Papers.arxiv_2310_12629.regFunc_not_stronglyConvex_l1`, `Papers.arxiv_2310_12629.regFuncConj_not_smooth_lInf`, and `Papers.arxiv_2310_12629.regFuncConj_not_differentiable_of_zero_coord`. For $n = 2$, $x = (1/10, 9/10) \in (0, 1)^2$, and every $\eta > 0$, $\frac{1}{\eta}\Delta$ fails $(1/\eta)$-strong convexity on $\mathcal{L}$ w.r.t. $\|\cdot\|_1$ and $H^\star$ fails $\eta$-smoothness w.r.t. $\|\cdot\|_\infty$; for $x = (0, 1)$ and any $\eta \in \mathbb{R}$, $H^\star(\theta) = \max(\theta_0, 0) + \theta_1 - \frac{\ln 2}{\eta}$ is not Fréchet differentiable at $0$. Repaired true statements: `Papers.arxiv_2310_12629.klReg_quadraticGrowth_weighted`, `Papers.arxiv_2310_12629.regFuncConj_isSmoothWrt_weighted` ($\eta$-smooth w.r.t. $\|\cdot\|_{\infty, 1/x}$), and `Papers.arxiv_2310_12629.regFuncConj_isSmoothWrt_lInf_Msq` ($\eta M^2$-smooth w.r.t. $\|\cdot\|_\infty$).

- **Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`, `arXiv:2310.12629`)**: disproved by `Papers.arxiv_2310_12629.refute_lemma2_recurrence` ($n = 129$, $r = 64$, $\mu_1 = 1$), `Papers.arxiv_2310_12629.refute_lemma2_recurrence_fw_step` ($n = 257$, $r = 128$, Frank-Wolfe step $\mu_1 = 2/3$), and `Papers.arxiv_2310_12629.refute_lemma2_recurrence_normalized_init` ($n = 129$, normalized initialization $\ell_{0,i} = \frac{1}{n x_i} \in \mathcal{L}$). Each counterexample satisfies $\mathcal{C} \subseteq \{0, 1\}^n$, $D_\infty = 1$, exact relaxation $\mathrm{relax}(\mathcal{C}) = \mathrm{conv}(\mathcal{C})$, exact $\alpha = 1$ oracle, $x \in \mathrm{conv}(\mathcal{C}) \cap (0, 1)^n$, $\epsilon = 1$, and $\eta = 2 \ln n$, yet violates $\epsilon_2 \le (1 - \mu_1)\epsilon_1 + 2\eta \mu_1^2 D_\infty^2$. Repaired true statements: `Papers.arxiv_2310_12629.repaired_lemma2_recurrence_sharp`, `Papers.arxiv_2310_12629.repaired_lemma2_recurrence`, and `Papers.arxiv_2310_12629.convergence_rate_of_ge_one` ($M \le 1$).

- **Theorem 2 (`thm:convergence-rate`, `main.tex:1167–1173`, `arXiv:2310.12629`)**: disproved by `Papers.arxiv_2310_12629.refute_theorem2_convergence_rate` (literal initialization $\ell_0 = \frac{1}{n}\mathbf{1}$) and `Papers.arxiv_2310_12629.refute_theorem2_convergence_rate_normalized_init` (normalized initialization $\ell_{0,i} = \frac{1}{n x_i} \in \mathcal{L}$). For every asymptotic constant $C \in \mathbb{R}$, the parametric family $\mathcal{C}_r = \{e_0, \dots, e_{r-1}, c_{\mathrm{tail}}\} \subseteq \{0, 1\}^{2r+1}$ ($D_\infty = 1$, $\alpha = 1$, $x_r \in \mathrm{conv}(\mathcal{C}_r) \cap (0, 1)^{2r+1}$, $\epsilon = 1/2$, $\eta = 2 \ln(2r+1)/\epsilon$) forces Algorithm 1 to visit $r$ distinct basis vectors and maintain $\epsilon_k > \epsilon / 2$ for every $1 \le k \le r - 1$, where $r - 1 > C \frac{D_\infty^2}{\epsilon^2} \ln n$, giving an $\Omega(n)$ lower bound instead of $O(D_\infty^2 \ln(n) / \epsilon^2)$. Repaired true statements: `Papers.arxiv_2310_12629.repaired_theorem2_convergence` ($O(M^2 D_\infty^2 \ln(n) / \epsilon^2)$ for positive $x$) and `Papers.arxiv_2310_12629.convergence_rate_of_ge_one` ($O(D_\infty^2 \ln(n) / \epsilon^2)$ whenever $\forall i, x_i \ge 1$).

Downstream results not formalized (depend on refuted Theorem 2): concluding $O(D_\infty^2 \ln(n) / \epsilon^2)$ metarounding guarantee for Algorithm 1 (`main.tex:1220–1230`, `arXiv:2310.12629`).

## Formalization Notes

1. **Smoothness scaling in Section 4.2, Lemma 2, and Theorem 2 (`main.tex:980–981, 1076–1088, 1167–1173`, `arXiv:2310.12629`):**
   The relative entropy $\Delta(\ell) = \sum_{i=1}^n (\ell_i x_i) \ln \frac{\ell_i x_i}{1/n}$ is defined on the transformed probability vector $p_i = \ell_i x_i \in \mathcal{P}^n$. By Pinsker's inequality, $\Delta$ is $1$-strongly convex with respect to the $x$-weighted norm $\|\ell\|_{1, x} = \sum_i x_i |\ell_i|$ rather than the unweighted $\ell_1$-norm (refuted at $x = (1/10, 9/10)$ by `Papers.arxiv_2310_12629.regFunc_not_stronglyConvex_l1`). Consequently, when all $x_i > 0$, $H^\star(\theta) = \frac{1}{\eta} \ln\bigl(\frac{1}{n} \sum_{i=1}^n e^{\eta \theta_i / x_i}\bigr)$ is $\eta$-smooth with respect to $\|\theta\|_{\infty, 1/x} = \max_i |\theta_i / x_i|$, which translates to $\eta M^2$-smoothness (with $M = \max_i 1/x_i$) with respect to $\|\cdot\|_\infty$, rather than unweighted $\eta$-smoothness (refuted by `Papers.arxiv_2310_12629.regFuncConj_not_smooth_lInf`). Dropping the $M^2$ factor leaves Lemma 2 and Theorem 2 false on binary instances with small coordinates $x_i = \frac{1}{2r}$ (`ceCombSet`, `ceX`, `ce_trajectory_invariant`, `ce_optGapSucc_bounds`), where Algorithm 1 requires $\Omega(n)$ iterations even with $D_\infty = 1$ and $\alpha = 1$: Lemma 2 is disproved by `Papers.arxiv_2310_12629.refute_lemma2_recurrence`, `Papers.arxiv_2310_12629.refute_lemma2_recurrence_fw_step`, and `Papers.arxiv_2310_12629.refute_lemma2_recurrence_normalized_init`, and Theorem 2 is disproved by `Papers.arxiv_2310_12629.refute_theorem2_convergence_rate` and `Papers.arxiv_2310_12629.refute_theorem2_convergence_rate_normalized_init`. Restoring the $M^2$ factor yields the proved convergence rate $O(M^2 D_\infty^2 \ln(n) / \epsilon^2)$ (`repaired_theorem2_convergence`), and when $x_i \ge 1$ for all $i$ (so $M \le 1$, covering the ERLPBoost setting $x = \mathbf{1}$), the paper's original recurrence and $O(D_\infty^2 \ln(n) / \epsilon^2)$ rate hold verbatim (`convergence_rate_of_ge_one`). In addition, when some $x_i = 0$, $H^\star$ is piecewise linear along coordinate $i$ and not differentiable at $0$ (`Papers.arxiv_2310_12629.regFuncConj_not_differentiable_of_zero_coord`).

2. **Induction base case in Theorem 2's proof (`main.tex:1188–1192`, `arXiv:2310.12629`):**
   Even when an abstract quadratic recurrence $\epsilon_{k+1} \le (1 - \mu_k)\epsilon_k + A \mu_k^2$ holds for all $k \ge 1$, the proof at `main.tex:1188–1192` invokes the recurrence at $k = 0$ with $\mu_0 = 1$, where Algorithm 1 initializes $\epsilon_0 = \infty$ (`main.tex:642`) and Lemma 2 is only stated for $k \ge 1$. In `Papers.arxiv_2310_12629.recurrence_rate_of_step_bound`, we avoid $k = 0$ by starting the induction at $k = 2$ (using the $k = 1$ recurrence with $\mu_1 = 1$, giving $\epsilon_2 \le A \le \frac{4A}{4}$), yielding $\epsilon_k \le \frac{4A}{k + 2}$ for all $k \ge 2$.

3. **Proposition 1 on general $\mathcal{C} \subseteq \mathbb{N}^n$ when $D_\infty > 1$ and some $x_i = 0$ (`prop:variable-bound`, `main.tex:764–770`, `arXiv:2310.12629`):**
   Proposition 1 holds verbatim whenever all $x_i > 0$ (`proposition1_of_all_pos`) and whenever $\mathcal{C} \subseteq \{0, 1\}^n$ (`proposition1_of_zero_one`). However, for general $\mathcal{C} \subseteq \mathbb{N}^n$ (`main.tex:410`) with $D_\infty > 1$ and a zero coordinate $x_i = 0$, clamping $\ell_i^\star$ to $M$ can violate $\ell^\star \cdot c \ge \gamma^\star$ because an optimal $\gamma^\star$ can exceed $M$ while a zero-coordinate entry $c_i = 1$ appears with $c_j = 0$ for all $j \neq i$. `Papers.arxiv_2310_12629.proposition1_counterexample_nat` verifies this on $\mathcal{C} = \{(1, 0), (0, 2)\} \subset \mathbb{N}^2$, $x = (0, 2)$, where $M = 1/2$, $\gamma^\star = 1$, and every optimal dual solution satisfies $\ell_0^\star \ge 1 > M$. `Papers.arxiv_2310_12629.proposition1_repaired_nat` proves the sharp general bound $\ell_i^\star \le \max(1, D_\infty) M$ for all $\mathcal{C} \subseteq \mathbb{N}^n$ (which coincides with $M$ whenever $D_\infty \le 1$).

4. **Initial dual vector and positive-$x$ condition in Lemma 1 (`lem:justification`, `main.tex:642, 993–1069`, `arXiv:2310.12629`):**
   The proof at `main.tex:1047–1049` assumes $\ell_j \cdot x = 1$ for every $j \in [k]$ (including $j = 0$), whereas Algorithm 1 Line 1 (`main.tex:642`) sets $\ell_0 = \frac{1}{n} \mathbf{1}$. When $\frac{1}{n} \sum_{i=1}^n x_i \le 1$ (in particular for all $x \in [0, 1]^n$), $\ell_0 \cdot x \le 1$ holds and Lemma 1 goes through (`lemma1_justification`, `lemma1_justification_of_le_one`). When $\frac{1}{n} \sum_{i=1}^n x_i > 1$, the bound can fail: `Papers.arxiv_2310_12629.lemma1_counterexample_ell0` exhibits $\mathcal{C} = \{(20, 0), (0, 20)\}$, $x = (10, 10) \in \mathrm{conv}(\mathcal{C})$, $\alpha = 1$, $\epsilon = 1/2$, where $\epsilon_1 \le \epsilon / 2$ holds on step 1 yet $\exists \ell \in \mathcal{L}$ with $C^{(1)}\lambda_1 \cdot \ell > (\alpha + \epsilon)(x \cdot \ell)$. Furthermore, extending $\forall \ell \in \mathcal{L}, v \cdot \ell \le (\alpha + \epsilon)(x \cdot \ell)$ to full $(\alpha + \epsilon)$-metarounding over all $\ell \in \mathbb{R}_+^n$ holds whenever all $x_i > 0$ (`lemma1_full_metarounding_of_all_pos`), but can fail if some $x_i = 0$ (`lemma1_counterexample_zero_coord`).

5. **Minor domain typo in Theorem 1 (`thm:strong_duality`, `main.tex:555`, `arXiv:2310.12629`):**
   Line 555 writes $\bar{d} \in \mathcal{P}^m_\nu$ and $\bar{w} \in \mathcal{P}^n$ in the optimality condition, whereas the theorem statement (`main.tex:523–532`) is formulated for general convex functions $f : \mathbb{R}^k \to (-\infty, +\infty]$ and $g : \mathbb{R}^n \to (-\infty, +\infty]$. `Papers.arxiv_2310_12629.fenchel_optimality_iff` formalizes the general Borwein–Zhu optimality condition over $\bar{d} \in \mathbb{R}^k$ and $\bar{w} \in \mathbb{R}^n$.

## Overview of Formalized Results

| Source Item (`main.tex`) | Lean Declaration(s) | Module | Status |
| :--- | :--- | :--- | :--- |
| Definition 1 (`main.tex:431–444`) | `IsRelaxApproxAlg` | `Defs` | Formalized |
| Definition 2 (`main.tex:452–464`) | `IsAlphaMetaroundingDist`, `IsAlphaMetaroundingAlg` | `Defs` | Formalized |
| OLO $\alpha$-regret reduction (`main.tex:105–187, 465–486`) | `alphaRegret`, `expectedAlphaRegret`, `expectedAlphaRegret_le_of_metarounding` | `Defs` | Formalized |
| Definition 3 (`main.tex:487–494`) | `fenchelConj` (`TauCeti.fenchelConjugate`), `fenchelSubdiff` (`TauCeti.subdifferential`) | `Defs` | Formalized |
| Footnote 1 (`main.tex:537–544`) | `algInterior`, `algInterior_eq_interior_of_convex` | `Defs`, `FenchelDuality` | Formalized |
| Conjugate of $\max$ & strong-convexity duality (`main.tex:498–520`) | `fenchelConj_maxFunc_eq_barrier_probSimplex`, `fenchelConj_barrier_probSimplex_eq_maxFunc`, `fenchelConj_isSmoothWrt_of_quadraticGrowth`, `fenchelConj_hasFDerivAt_of_quadraticGrowth` | `FenchelDuality` | Formalized |
| Theorem 1 (`thm:strong_duality`, `main.tex:522–560`) | `fenchel_weak_duality`, `fenchel_strong_duality`, `fenchel_optimality_iff` | `FenchelDuality` | Formalized (see Note 5) |
| Carr–Vempala existence (`main.tex:205–230, 703–726`) | `primalFeasible_iff_farkas`, `exists_alphaMetarounding_of_relaxApprox`, `primal_dual_weak_duality`, `exists_primalOptimal`, `exists_dualOptimal_eq_primalOptimal` | `DualBound` | Formalized |
| Proposition 1 (`prop:variable-bound`, `main.tex:764–848`) | `proposition1_of_all_pos`, `proposition1_of_zero_one`, `proposition1_counterexample_nat`, `proposition1_repaired_nat` | `DualBound` | Formalized + repaired (see Note 3) |
| Regularized problems & Fenchel duality (`main.tex:898–979`) | `klReg_nonneg`, `klReg_le_log`, `regFuncConj_eq_logSumExp`, `dualMaximizer_isMaxOn`, `dualMaximizer_unique`, `fenchelConj_regFuncConj_eq`, `regularized_primal_dual_eq` | `Regularization` | Formalized |
| Smoothness / strong-convexity claim (`main.tex:980–981`) | `regFunc_not_stronglyConvex_l1`, `regFuncConj_not_smooth_lInf`, `regFuncConj_not_differentiable_of_zero_coord`, `regFuncConj_isSmoothWrt_weighted`, `regFuncConj_isSmoothWrt_lInf_Msq`, `regFuncConj_hasFDerivAt` | `Regularization` | Refuted + repaired (see Note 1) |
| Algorithm 1 (`alg:metarounding-erlpboost`, `main.tex:631–696`) | `Alg1RunGen`, `Alg1Run`, `exists_alg1RunGen`, `exists_alg1Run` | `Algorithm` | Formalized |
| Lemma 1 (`lem:justification`, `main.tex:993–1069`) | `lemma1_justification`, `lemma1_justification_of_le_one`, `lemma1_full_metarounding_of_all_pos`, `lemma1_counterexample_ell0`, `lemma1_counterexample_zero_coord` | `Algorithm` | Formalized + repaired (see Note 4) |
| Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`) | `refute_lemma2_recurrence`, `refute_lemma2_recurrence_fw_step`, `refute_lemma2_recurrence_normalized_init`, `repaired_lemma2_recurrence_sharp`, `repaired_lemma2_recurrence` | `Refutation`, `Algorithm` | Refuted + repaired (see Note 1) |
| Theorem 2 (`thm:convergence-rate`, `main.tex:1167–1173`) | `refute_theorem2_convergence_rate`, `refute_theorem2_convergence_rate_normalized_init`, `recurrence_rate_of_step_bound`, `repaired_theorem2_convergence`, `convergence_rate_of_ge_one` | `Refutation`, `Algorithm` | Refuted + repaired (see Notes 1–2) |
| Concluding metarounding guarantee (`main.tex:1220–1230`) | Omitted (depends on refuted Theorem 2) | — | Downstream of refuted Theorem 2 |
| Joint-hypothesis non-vacuity witnesses | `nonvacuity_metarounding_instance`, `nonvacuity_ge_one_instance` | `Refutation` | Verified |

## Upstream Reuse

- `TauCeti.Analysis.Convex.Conjugate` (`TauCeti.fenchelConjugate`, `TauCeti.convex_epigraph_fenchelConjugate`, `TauCeti.fenchelConjugate_flip_fenchelConjugate_le`)
- `TauCeti.Analysis.Convex.Subdifferential` (`TauCeti.subdifferential`, `TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` (`Matrix.exists_nonneg_mulVec_eq_iff`)
- `Cslib.Probability.StatisticalDistance` (`Cslib.Probability.PMF.dist_eq`)
- `CslibFrontier.Probability.Divergence` (`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div`)
- `Mathlib.Geometry.Convex.ConvexSpace.Defs` (`Convexity.StdSimplex`), `Mathlib.Analysis.LocallyConvex.Separation` (`geometric_hahn_banach_of_nonempty_interior_point`, `geometric_hahn_banach_closed_point`)

## Verification

All modules build cleanly with warnings treated as errors and pass module-system, linter, and standard-axiom checks:

```bash
lake build
lake exe module-system Papers.arxiv_2310_12629
lake exe axioms --module Papers.arxiv_2310_12629
lake exe runLinter --no-build
```
