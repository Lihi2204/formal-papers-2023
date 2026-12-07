# `arxiv-2307.11134` — Exact Convergence Rate of the Last Iterate in Subgradient Methods

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Moslem Zamani and François Glineur, *"Exact convergence rate of the last iterate in subgradient methods"*, `arXiv:2307.11134v1` (`subgradient-last-arxiv.tex`).

## Formalization Notes

Source: Moslem Zamani and François Glineur, *"Exact convergence rate of the last iterate in subgradient methods"*, `arXiv:2307.11134v1` (`subgradient-last-arxiv.tex`).

---

### 1. Missing Step-Size Factors in Section 3.3 Example 1 Intercept Formula (Eq. (3.3))

1. **Source location**: `subgradient-last-arxiv.tex`, Section 3.3, Example 1, lines 437–461 (Eq. (3.3)).
2. **Mathematical counterexample**:
   In Example 1 (Section 3.3), the authors define $f : \mathbb{R}^{N+1} \to \mathbb{R}$ (lines 438–443) as
   $$f(x) = \max_{0 \le k \le N+1} \bigl( f^k + \langle \xi^k, x - z^k \rangle \bigr)$$
   with $f^0 = 0$, $\xi^0 = z^0 = 0$, and printed intercepts
   $$f_{\mathrm{lit}}^k = \frac{1}{s_{N+1}^2} + \left(1 - \frac{1}{h^2 s_{N+1}^4}\right) \sum_{i=1}^{k-1} \gamma_i^2 \left(1 + \frac{1}{s_{N+1-i}^2}\right), \quad k \in \{1, \dots, N+1\},$$
   and claim that $f(0) = 0$ (line 448), $\xi^k \in \partial f(x^k)$ for $x^k = z^k$ (lines 454, 458), and $f(x^{N+1}) = \bigl(\frac{1}{2} s_{N+1}^2 - N\bigr) h + \frac{1}{2 s_{N+1}^2 h}$ (lines 456, 460).
   Because the $k = 0$ branch vanishes identically and each affine branch for $k \ge 1$ is $f^k + \langle \xi^k, x - z^k \rangle = (f^k - \langle \xi^k, z^k \rangle) + \langle \xi^k, x \rangle$, having $f(0) = 0$ with all branches vanishing at the origin requires $f^k = \langle \xi^k, z^k \rangle$. Computing $\langle \xi^k, z^k \rangle$ from the source definitions of $\xi^k$ (lines 423–427) and $z^k = e^1 - h \sum_{i=1}^{k-1} \xi^i$ (lines 445–447) yields
   $$\langle \xi^k, z^k \rangle = \frac{1}{h s_{N+1}^2} - (k - 1) h + h \left(1 - \frac{1}{h^2 s_{N+1}^4}\right) \sum_{i=1}^{k-1} \gamma_i^2 \left(1 + \frac{1}{s_{N+1-i}^2}\right),$$
   so the printed formula omits the factor $1/h$ on the leading term, the linear term $-(k-1)h$, and the factor $h$ multiplying the sum.
   Concretely, at $N = 1$ and $h = 2 > 1 / s_2^2 = 1/4$ (where $s_1 = 1$, $s_2 = 2$, $\gamma_1 = 1$):
   - $\xi^1 = \left(\frac{1}{8}, -\frac{\sqrt{63}}{8}\right)$, $\xi^2 = \left(\frac{1}{8}, \frac{\sqrt{63}}{8}\right)$, $z^1 = e^1 = (1, 0)$, and $z^2 = z^1 - 2 \xi^1 = \left(\frac{3}{4}, \frac{\sqrt{63}}{4}\right)$, giving $\langle \xi^1, z^1 \rangle = \frac{1}{8}$ and $\langle \xi^2, z^2 \rangle = \frac{33}{16}$;
   - $f_{\mathrm{lit}}^0 = 0$, $f_{\mathrm{lit}}^1 = \frac{1}{4}$, and $f_{\mathrm{lit}}^2 = \frac{1}{4} + \left(1 - \frac{1}{64}\right) \cdot 2 = \frac{71}{32}$;
   - Consequently $f_{\mathrm{lit}}(0) = \max\bigl(0,\, \frac{1}{4} - \frac{1}{8},\, \frac{71}{32} - \frac{33}{16}\bigr) = \frac{5}{32} \ne 0$ (counterexample to $f(0) = 0$), and $f_{\mathrm{lit}}(z^2) = \frac{71}{32} \ne \frac{33}{16} = \bigl(\frac{1}{2} s_2^2 - 1\bigr) h + \frac{1}{2 s_2^2 h}$ (counterexample to tightness of the literal formula on line 456).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2307_11134.literalExample35_counterexample` in `Papers/arxiv_2307_11134/ConstantStepTightness.lean`.
4. **Formalized statement**:
   `Papers.arxiv_2307_11134.longStepIntercept` defines the exact intercept $f^k = \langle \xi^k, z^k \rangle$ (with $f^0 = 0$), with `Papers.arxiv_2307_11134.longStepObj_eq_maxAffineFun_intercept` proving identity between the explicit origin-homogeneous envelope $\max_k \langle \xi^k, x \rangle$ and $\max_{0 \le k \le N+1} (f^k + \langle \xi^k, x - z^k \rangle)$, and `Papers.arxiv_2307_11134.exists_constNormStep_long_tight_euclidean` proving exact attainment of $B R \left(\left(\frac{1}{2} s_{N+1}^2 - N\right) h + \frac{1}{2 s_{N+1}^2 h}\right)$ across all $1 \le N$, $0 \le B$, $0 \le R$, and $h > 1 / s_{N+1}^2$.

---

### 2. Unstated `1 ≤ N` Requirement for Long-Step Tightness in Section 3.3 Example 1

1. **Source location**: `subgradient-last-arxiv.tex`, Section 3.3, Example 1, lines 419–427 and 445–447.
2. **Mathematical counterexample**:
   Example 1 (Section 3.3) constructs the long-step tightness instance on $\mathbb{R}^{N+1}$ with initial point $z^1 = e^1 = (1, 0, \dots, 0)$, first slope vector $\xi^1 = \bigl(\frac{1}{h s_{N+1}^2},\, -\gamma_1 \sqrt{1 - \frac{1}{h^2 s_{N+1}^4}},\, 0, \dots, 0\bigr)$, and second iterate $z^2 = z^1 - h \xi^1$ (which explicitly uses the second basis vector $e_2$, i.e. $N + 1 \ge 2 \iff N \ge 1$) without stating $N \ge 1$.
   At $N = 0$, $s_1 = 1$ and the long-step regime is $h > 1 / s_1^2 = 1$. In 0 iterations, the output iterate is $x^1$ itself. For any convex subdifferentiable function $f$ on $X$ with $B$-bounded subgradients ($B > 0$), any $x^* \in X$, and any $x^1 \in X$ satisfying $\|x^1 - x^*\| \le R$ ($R > 0$), choosing $g^1 \in \partial f(x^1)$ yields
   $$f(x^1) - f(x^*) \le \langle g^1, x^1 - x^* \rangle \le \|g^1\| \|x^1 - x^*\| \le B R < B R \left(\frac{1}{2} h + \frac{1}{2h}\right) = B R \cdot \mathrm{constStepLastRate}\ 0\ h$$
   since $\frac{1}{2} h + \frac{1}{2h} - 1 = \frac{(h - 1)^2}{2h} > 0$ for every $h > 1$. Thus the long-step formula $\left(\frac{1}{2} s_{N+1}^2 - N\right) h + \frac{1}{2 s_{N+1}^2 h}$ cannot be attained at $N = 0$ whenever $B > 0$ and $R > 0$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2307_11134.not_exists_constNormStep_tight_zero_of_one_lt` in `Papers/arxiv_2307_11134/ConstantStepTightness.lean`.
4. **Amended theorem & valid general cases**:
   `Papers.arxiv_2307_11134.exists_constNormStep_long_tight_euclidean` and `Papers.arxiv_2307_11134.exists_constNormStep_tight_instance` prove exact attainment of $B R \cdot \mathrm{constStepLastRate}\ N\ h$ for all $1 \le N$, all $0 \le B$, all $0 \le R$, and all $h > 0$, while `Papers.arxiv_2307_11134.exists_constNormStep_short_tight_real` and `Papers.arxiv_2307_11134.exists_constNormStep_short_tight_euclidean` prove short-step tightness ($0 < h \le 1 / s_{N+1}^2$) for **all** $N \in \mathbb{N}$ (including $N = 0$, where $\mathrm{constStepLastRate}\ 0\ h = 1$ for $0 < h \le 1$).

---

### 3. Infinite-Dimensional Domain Hypotheses & Proof-Text Typos (Expository Notes)

- **Closedness of `X` for Hilbert-space metric projection**: The source works in Euclidean space $\mathbb{R}^d$ where closedness of a constrained feasible set $X$ is tacitly assumed when writing $P_X$. Because our upper-bound theorems generalize the ambient space from $\mathbb{R}^d$ to arbitrary complete real inner product spaces (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`), `IsClosed X` is included alongside `Convex ℝ X` so that `Optimization.metricProj X` satisfies the variational projection inequality (`Mathlib.Analysis.InnerProductSpace.Projection`).
- **Feasibility of minimizer `xStar ∈ X`**: Matching $\min_{x \in X} f(x)$ in Problem (1.1), constrained minimizers satisfy both `xStar ∈ X` and `IsMinOn f X xStar` (`IsMinOn` in `Mathlib` does not bundle set membership).
- **Degenerate parameter regimes (`B = 0`, `R = 0`, `g^k = 0`)**: Although the source assumes $B > 0$ and $R > 0$ when dividing by $B$ or $\|g^k\|$, all upper-bound theorems (`last_iterate_sub_le_constStepLastRate`, `last_iterate_sub_le_constNormLength`, `last_iterate_sub_le_optSubgradStep`, `last_iterate_sub_le_optSubgradLength`) are proved unconditionally without requiring $B > 0$, $R > 0$, or $g^k \ne 0$.
- **Minor typographical slips in source proofs**:
  - Line 375: writes $t$ in place of $h$ in $t \ge \frac{1}{s_{N+1}^2}$.
  - Line 460: LaTeX macro typo `sq^2_{N+1}` for $s_{N+1}^2$.
  - Line 556: writes $\mu(o) = \gamma o + \frac{1}{o}$ instead of $o + \frac{\gamma}{o}$; the bound $s_{\alpha, N+1-k} \le 1 / v_k$ holds via `Optimization.add_div_le_add_div`.
  - Line 563: writes $1 - N h$ in place of $1 - N t$.
  - Line 588: writes `f(x^N+1)` in place of $f(x^{N+1})$.
  - Line 786: writes $v_i h_i \frac{\|g^k\|}{B}$ with index $k$ in place of $i$ for $1 \le i \le N$.

## Source & Attribution

- **Title**: *Exact convergence rate of the last iterate in subgradient methods*
- **Author(s)**: Moslem Zamani, François Glineur
- **Copyright**: Copyright © 2023 Moslem Zamani, François Glineur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.11134v1 (`arXiv:2307.11134v1`, submitted 2023-07-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Reusable Foundations (`PaperLib/Optimization/FirstOrder/`)

- [`PaperLib/Optimization/FirstOrder/ProjectedSubgradient.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/ProjectedSubgradient.lean) (paired with `PaperLib/Optimization/FirstOrder/ProjectedSubgradient`):
  - Constrained Hilbert subdifferentials (`Optimization.subdiffOn`) and global-subgradient domain predicates (`Optimization.IsSubdifferentiableOn`, `Optimization.HasBoundedSubgradOn`) built on `TauCeti.subdifferential` and `Optimization.hilbertSubdiff`, plus max-affine envelope subgradient lemmas on `TauCeti.maxAffineFun`.
  - 1-based projected subgradient (`Optimization.projSubgradStep`, `Optimization.IsProjSubgradTraj`) and projected normalized subgradient (`Optimization.projNormSubgradStep`, `Optimization.IsProjNormSubgradTraj`) trajectories via `Optimization.metricProj`.
  - Weighted moving-reference Lyapunov inequalities (`Optimization.subgradRefCoeff`, `Optimization.weighted_subgrad_ref_ineq`, `Optimization.weighted_subgrad_ref_gap_ineq`) and classical best-iterate / ergodic subgradient convergence bounds (`Optimization.best_iterate_sub_le_div_sqrt`, `Optimization.ergodicSubgradAvg_sub_le_div_sqrt`).
- [`PaperLib/Optimization/FirstOrder/ReciprocalStepSeq.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/ReciprocalStepSeq.lean):
  - Nonlinear reciprocal step recurrence $s_{k+1} = s_k + 1 / s_k$ (`Optimization.recipStepSeq`, `Optimization.stdRecipStepSeq`), telescoping sum-of-squares identities, IVT surjectivity (`exists_recipStepSeq_eq`), two-sided logarithmic square and square-root asymptotics (`two_mul_lt_recipStepSeq_succ_sq`, `two_mul_le_stdRecipStepSeq_sq`, `sqrt_two_mul_le_stdRecipStepSeq`, `stdRecipStepSeq_sq_le_two_mul_add_half_log`, `stdRecipStepSeq_le_sqrt_two_mul_add_half_log`), and comparison inequalities (`add_div_le_add_div`).

### Paper Modules (`Papers/arxiv_2307_11134/`, namespace `Papers.arxiv_2307_11134`)

- [`ConstantStepSize.lean`](Papers/arxiv_2307_11134/ConstantStepSize.lean): Sections 3.2 and 3.4 — constant normalized step sizes $h_k = h R / B$ (`constNormStep`), parameterized $\alpha$-bound (Lemma 3.3), exact piecewise convergence rate `constStepLastRate` (Theorem 3.4), best-iterate / sublevel / logarithmic bounds, and unique optimal constant step size `optConstStep` (Theorem 3.5).
- [`ConstantStepTightness.lean`](Papers/arxiv_2307_11134/ConstantStepTightness.lean): Section 3.3 — tightness of Theorem 3.4 in both the short-step regime $0 < h \le 1 / s_{N+1}^2$ (`exists_constNormStep_short_tight_real`, `exists_constNormStep_short_tight_euclidean`) and the long-step regime $h > 1 / s_{N+1}^2$ for $1 \le N$ via the repaired Example 1 (Section 3.3) construction (`exists_constNormStep_long_tight_euclidean`, `exists_constNormStep_tight_instance`, `exists_oneStep_tight_fin3`), plus compiling counterexamples for the two Section 3.3 Example 1 formalization notes.
- [`ConstantStepLength.lean`](Papers/arxiv_2307_11134/ConstantStepLength.lean): Section 4 — constant normalized step lengths $t_k = t R$ (`constNormLength`), backward moving-reference weight domination, exact piecewise rate `B * R * constStepLastRate N t` (Theorem 4.1), and optimal constant step-length corollaries.
- [`OptimalSchedule.lean`](Papers/arxiv_2307_11134/OptimalSchedule.lean): Sections 5.1, 5.2, and 5.4 — minimax last-iterate lower bound $B R / \sqrt{N+1}$ across general linear-span black-box first-order methods (`exists_linearSpan_last_iterate_ge_div_sqrt`, `exists_blackBox_linearSpan_last_iterate_ge_div_sqrt`, `exists_linearSpan_last_iterate_ge_nesterov`) and arbitrary step-size/step-length schedules (`exists_last_iterate_ge_div_sqrt`, `exists_norm_last_iterate_ge_div_sqrt`) on `EuclideanSpace ℝ (Fin (N + 1))`, linear-decay optimal schedules `optSubgradStep` (Algorithm 4, Theorem 5.1) and `optSubgradLength` (Algorithm 5, Theorem 5.3) on complete real inner product spaces, and exact tightness (`exists_optSubgradStep_tight`, `exists_optSubgradLength_tight`).
- [`TwoStepBound.lean`](Papers/arxiv_2307_11134/TwoStepBound.lean): Section 5.3 (first half) — Lemma 5.2 parts (i) and (ii) (`exists_twoStep_short_instance`, `exists_twoStep_long_instance`), unified profile `twoStepWorstRate`, and the rational separation chain `twoStepWorstRate h > 5785 / 10000 > 5775 / 10000 > 1 / √3`.
- [`UniversalStepSize.lean`](Papers/arxiv_2307_11134/UniversalStepSize.lean): Section 5.3 (second half) — `AchievesUniversalOptimalSubgradRateOn`, exact $N = 1$ step-size rigidity $h_1 = \frac{1}{2\sqrt{2}}$, impossibility of any universal horizon-independent step-size schedule on any complete real inner product space of dimension $\ge 3$ (`not_achievesUniversalOptimalSubgradRateOn_of_linearIsometry`, `not_achievesUniversalOptimalSubgradRateOn_euclidean`), and the complete `B = 0 ∨ R = 0` boundary characterization (`exists_achievesUniversalOptimalSubgradRateOn_iff`).

## Source-to-Lean Correspondence

| Source item (`subgradient-last-arxiv.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Problem (1.1), Algorithm 1, Eq. (1.2), ergodic remark | `IsProjSubgradTraj`, `best_iterate_sub_le_div_sqrt`, `ergodicSubgradAvg_sub_le_div_sqrt` | `ProjectedSubgradient` |
| Section 2, Lemma 2.1, Eqs. (2.1) and (2.4) | `weighted_subgrad_ref_ineq`, `weighted_subgrad_ref_gap_ineq`, `sum_mul_sub_le_of_isProjSubgradTraj` | `ProjectedSubgradient` |
| Section 3.1, Eq. (3.1), Proposition 3.1 | `recipStepSeq`, `two_mul_lt_recipStepSeq_succ_sq`, `exists_recipStepSeq_eq` | `ReciprocalStepSeq` |
| Lemma 3.2 | `stdRecipStepSeq`, `two_mul_le_stdRecipStepSeq_sq`, `stdRecipStepSeq_sq_le_two_mul_add_half_log` | `ReciprocalStepSeq` |
| Algorithm 2, Lemma 3.3, Eq. (3.2) | `constNormStep`, `last_iterate_sub_le_constNormStep_of_alpha` | `ConstantStepSize` |
| Theorem 3.4 & Section 3.2 corollaries | `constStepLastRate`, `last_iterate_sub_le_constStepLastRate`, `last_iterate_sub_le_constNormStep_log`, `last_iterate_sub_le_inv_sqrt_constNormStep_log` | `ConstantStepSize` |
| Section 3.3 short-step tightness & Example 1 (Eq. (3.3)) | `exists_constNormStep_short_tight_real`, `exists_constNormStep_long_tight_euclidean`, `exists_constNormStep_tight_instance` | `ConstantStepTightness` |
| Theorem 3.5 & Section 3.4 logarithmic rate | `optConstStep`, `constStepLastRate_eq_min_iff_eq_optConstStep`, `last_iterate_sub_le_optConstStep`, `last_iterate_sub_le_optConstStep_log` | `ConstantStepSize` |
| Algorithm 3, Theorem 4.1 | `constNormLength`, `IsProjNormSubgradTraj`, `last_iterate_sub_le_constNormLength` | `ConstantStepLength` |
| Section 5.1 lower bound, Eq. (5.1) | `exists_linearSpan_last_iterate_ge_div_sqrt`, `exists_blackBox_linearSpan_last_iterate_ge_div_sqrt`, `exists_linearSpan_last_iterate_ge_nesterov`, `exists_last_iterate_ge_div_sqrt`, `exists_norm_last_iterate_ge_div_sqrt` | `OptimalSchedule` |
| Algorithm 4, Theorem 5.1, Eq. (5.2) | `optSubgradStep`, `last_iterate_sub_le_optSubgradStep`, `exists_optSubgradStep_tight` | `OptimalSchedule` |
| Lemma 5.2 & $H(h_2) > 0.5785 > 0.5775 > 1/\sqrt{3}$ | `twoStepWorstRate`, `exists_twoStep_short_instance`, `exists_twoStep_long_instance`, `twoStepWorstRate_gt_5785`, `inv_sqrt_three_lt_5775` | `TwoStepBound` |
| Section 5.3 universal schedule impossibility | `AchievesUniversalOptimalSubgradRateOn`, `eq_inv_two_mul_sqrt_two_of_oneStep_optimal_fin3`, `not_achievesUniversalOptimalSubgradRateOn_of_linearIsometry`, `exists_achievesUniversalOptimalSubgradRateOn_iff` | `UniversalStepSize` |
| Algorithm 5, Theorem 5.3 | `optSubgradLength`, `last_iterate_sub_le_optSubgradLength`, `exists_optSubgradLength_tight` | `OptimalSchedule` |
