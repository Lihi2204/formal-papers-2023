# Min-Max Optimization under Delays (`arXiv:2307.06886v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arman Adibi, Aritra Mitra, and Hamed Hassani, *Min-Max Optimization under Delays* (`arXiv:2307.06886v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing the compiled source (`MainV2.tex`) of Arman Adibi, Aritra Mitra, and Hamed Hassani, *Min-Max Optimization under Delays* (`arXiv:2307.06886v3`), together with compiling Lean 4 counterexamples, amended theorems, and routine notation clarifications.

### 1. Small-Diameter Scaling (`D < 1`) in Theorem 1

- **Source location**: Section III, Theorem 1 (Eq. (12), `MainV2.tex` line 377; proof at lines 402–404) in `arXiv:2307.06886v3`.
- **Statement in preprint**: Under Assumptions 1 and 2 (`G, L > 1`), domain diameter `D = \max\{D_x, D_y\}`, and step size `\alpha = \sqrt{1 / (24 G L \tau_{\max} T)}` with `T \geq L`, Eq. (12) states:
  $$\max_{y \in \mathcal{Y}} f(\bar{x}_T, y) - \min_{x \in \mathcal{X}} f(x, \bar{y}_T) \leq 10 D^2 \sqrt{\frac{G L \tau_{\max}}{T}}.$$
- **Note**: In the proof (`MainV2.tex` line 402), the telescoping and error bounds yield
  $$f(\bar{x}_T, y) - f(x, \bar{y}_T) \leq \frac{D^2}{\alpha T} + 4 D \Delta_T = \sqrt{24} (D^2 + D) \sqrt{\frac{G L \tau_{\max}}{T}},$$
  where `\Delta_T = 6 \alpha G L \tau_{\max}`. The final step replaces `D^2 + D` by `2 D^2` (using `\sqrt{96} < 10`), which requires `D \leq D^2`, i.e., `D \geq 1`. Nothing in Assumptions 1–2 or `T \geq L` prevents `0 < D < 1`, where the linear `D` term dominates `D^2`.
- **Lean counterexample**: `Papers.arxiv_2307_06886.deg_theorem1_counterexample_small_diam` in [`DelayedExtraGradientExamples.lean`](Papers/arxiv_2307_06886/DelayedExtraGradientExamples.lean) constructs an explicit bilinear instance on `m = n = 1` with `D = 1 / 900`, `\mathcal{X} = \mathcal{Y} = [-D / 2, D / 2]`, `f(x, y) = 3600 x y`, `G = 2`, `L = 3600`, `T = \tau_{\max} = 3600`, `\tau_k = \hat{\tau}_k = \min(k - 1, 3600)`, and `x_1 = y_1 = D / 2`. All standing and local hypotheses of Theorem 1 hold, yet the primal–dual duality gap is at least `900 D^2`, strictly exceeding `600\sqrt{2} D^2 = 10 D^2 \sqrt{G L \tau_{\max} / T}`.
- **Amended statements**:
  - `Papers.arxiv_2307_06886.deg_theorem1_universal` establishes both
    $$\mathrm{dualityGapOn}(f, \mathcal{X}, \mathcal{Y}, \bar{x}_T, \bar{y}_T) \leq \sqrt{24} (D^2 + D) \sqrt{\frac{G L \tau_{\max}}{T}} \leq 10 \max\{D, D^2\} \sqrt{\frac{G L \tau_{\max}}{T}}$$
    for all `D \geq 0`.
  - `Papers.arxiv_2307_06886.deg_theorem1` establishes the `10 D^2 \sqrt{G L \tau_{\max} / T}` bound under the explicit hypothesis `1 \leq D`.

### 2. Missing `\sqrt{2}` Product-Norm Factor in Lemma 5

- **Source location**: Section IV, Lemma 5 (Eq. (17), `MainV2.tex` line 457; proof at line 474) in `arXiv:2307.06886v3`.
- **Statement in preprint**: Under Assumptions 1 and 2 on `\mathbb{R}^{m+n}`, Eq. (17) states that for all `k \in [T]`, `e_k = \Phi(z_k) - \Phi(z_{k - \tau_k})` satisfies
  $$\|e_k\| \leq 2 \alpha L G \tau_{\max}.$$
- **Note**: Assumption 1 (`MainV2.tex` line 209) bounds each partial gradient individually (`\|\nabla_x f(x, y)\| \leq G` and `\|\nabla_y f(x, y)\| \leq G`), so the stacked operator `\Phi(z) = [\nabla_x f(x, y); -\nabla_y f(x, y)] \in \mathbb{R}^{m+n}` satisfies `\|\Phi(z)\| = \sqrt{\|\nabla_x f(x, y)\|^2 + \|\nabla_y f(x, y)\|^2} \leq \sqrt{2} G`, and equality holds whenever `\|\nabla_x f(x, y)\| = \|\nabla_y f(x, y)\| = G`. In `MainV2.tex` line 474, bounding `\|\Phi(z_{j - \tau_j})\|` by `G` instead of `\sqrt{2} G` omits a factor of `\sqrt{2}`.
- **Lean counterexample**: `Papers.arxiv_2307_06886.dgda_lemma5_counterexample` in [`DelayedGDAConvexExamples.lean`](Papers/arxiv_2307_06886/DelayedGDAConvexExamples.lean) constructs an explicit continuously differentiable convex–concave function `f : \mathbb{R}^2 \times \mathbb{R}^2 \to \mathbb{R}` satisfying Assumptions 1 and 2 globally with `G = 10152`, `L = 102 / 100`, `\tau_{\max} = 1`, `\tau_1 = 0`, `\tau_2 = 1`, `\alpha = 1 / 10000`, and `z_1 = 0`. At `k = 2`, `\|e_2\| = \sqrt{5} \approx 2.23607`, whereas `2 \alpha L G \tau_{\max} = 2.071008 < \sqrt{5}`.
- **Amended statement and downstream impact**:
  - `Papers.arxiv_2307_06886.dgda_lemma5` establishes the sharp bound `\|e_k\| \leq 2\sqrt{2} \alpha L G \tau_{\max}`.
  - Both Lemma 6 (`MainV2.tex` line 486) and Theorem 2 (`MainV2.tex` line 571) remain valid **without changing their constants** (`10 B` and `44 B \sqrt{G L \tau_{\max} / T}`): in `dgda_lemma6`, the Young's inequality split `4\sqrt{2} \|z_k - z\| \leq \frac{8}{3} + 3 \|z_k - z\|^2` yields `\|z_k - z^*\|^2 \leq \frac{11}{5} \|z_1 - z^*\|^2 + 5 G \leq 10 B`; in `dgda_theorem2`, the split `4\sqrt{2} \|z_k - z\| \leq 16 + \frac{1}{2} \|z_k - z\|^2` yields an ergodic restricted duality gap bound of `33 B \sqrt{G L \tau_{\max} / T} \leq 44 B \sqrt{G L \tau_{\max} / T}`.

### 3. Notation and Formalization Notes

- **Gradient symbol typos in `Eq. (4)` and `Eq. (8)` (`MainV2.tex` lines 178 and 252)**: Both the unconstrained Extra-Gradient update `Eq. (4)` (`MainV2.tex` line 178) and the Algorithm 1 dual outer update `Eq. (8)` (`MainV2.tex` line 252) print `\nabla_x f` instead of `\nabla_y f` in the `y_{k+1}` ascent equation. The surrounding prose (`MainV2.tex` line 228) and the fourth proximal inequality of Lemma 1 (`MainV2.tex` line 270) confirm that the dual update uses `\nabla_y f`.
- **Ergodic iterate symbol typo in `Theorem 2` (`MainV2.tex` line 575)**: The statement of Theorem 2 writes `\bar{x}_T = (1/T)\sum_{k\in[T]} \hat{x}_k` and `\bar{y}_T = (1/T)\sum_{k\in[T]} \hat{y}_k` with hats (copied from Theorem 1), whereas Algorithm 2 (`DGDA`) has no midpoint sequence and the proof of Theorem 2 (`MainV2.tex` lines 595, 601) averages the iterates `x_k, y_k` directly. `dgda_theorem2` averages `x_k, y_k` accordingly.
- **Pre-initial iterates (`k - \tau_k < 1`)**: For iterations `k \geq 1` where `k - \tau_k < 1` (or `k - \hat{\tau}_k < 1`), the formalization follows the standard convention of freezing pre-initial iterates at the initial vector (`z_t = z_1` for `t \leq 1`, and `\hat{x}_t = x_1, \hat{y}_t = y_1` for `t \leq 0`). All step differences for `t \leq 0` vanish identically, so Lemmas 1–10 and Theorems 1–3 hold for every `k \geq 1` and every delay sequence satisfying `0 \leq \tau_k, \hat{\tau}_k \leq \tau_{\max}`.

## Source & Attribution

- **Title**: *Min-Max Optimization under Delays*
- **Author(s)**: Arman Adibi, Aritra Mitra, Hamed Hassani
- **Copyright**: Copyright © 2023 Arman Adibi, Aritra Mitra, Hamed Hassani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.06886 (`arXiv:2307.06886v3`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, standing assumptions, algorithms, intermediate lemmas, and main convergence theorems in Sections II–V of `arXiv:2307.06886v3`, together with the analytical divergence phenomenon for unconstrained unit-delay Extra-Gradient in Section II-A:

1. **Problem Setting & Extra-Gradient Unit-Delay Divergence (`Section II`)**:
   - Canonical Euclidean carriers `Euclid n := EuclideanSpace ℝ (Fin n)` and `JointEuclid m n := WithLp 2 (Euclid m × Euclid n)`, Mathlib's saddle-point predicate (`IsSaddlePointOn`), primal–dual duality gap (`dualityGapOn`), partial Fréchet gradients (`HasPartialGradsOn`, `HasPartialGrads`), and convex–concavity (`IsConvexConcaveOn`, `IsConvexConcave`).
   - Standing bounded-gradient (`Assumption 1`), joint Lipschitz-smoothness (`Assumption 2`), and strong-convexity–strong-concavity (`Assumption 3`) conditions, domain diameter bounds (`HasDiamBoundOn`), and uniformly bounded time-varying delay sequences (`IsBoundedDelaySeq`).
   - Analytical proof for `f(x, y) = ⟪x, y⟫_ℝ` with step size `α = 1 / 5` (`0.2`) that delay-free Extra-Gradient converges geometrically to `(0, 0)` at rate `(601 / 625)^k`, whereas one-step delayed Extra-Gradient (`τ_k = τ̂_k = 1`) from `(x₁, y₁) = (-1, -1)` grows exponentially at rate `(151 / 150)^k` and diverges to `+∞`.
2. **Delayed Extra-Gradient (`DEG`) for Smooth Convex–Concave Functions (`Section III`)**:
   - Projected Delayed Extra-Gradient (`Algorithm 1`) with separate time-varying delays `τ_k` and `τ̂_k` bounded by `τ_max`.
   - Three-point proximal projection inequalities (`Lemma 1`), one-step midpoint gap bound (`Lemma 2`), and uniform `6 α G L τ_max` delay-error bound (`Lemma 3`).
   - Ergodic duality-gap convergence (`Theorem 1`), proving both the universal bound `√24 (D^2 + D) √(G L τ_max / T) ≤ 10 max{D, D^2} √(G L τ_max / T)` for all `D ≥ 0` and the `10 D^2 √(G L τ_max / T)` bound when `D ≥ 1`, accompanied by a compiling `D < 1` counterexample (`deg_theorem1_counterexample_small_diam`) and a non-degenerate `ℝ^2 × ℝ^2` intended-domain witness (`deg_theorem1_intended_domain_witness`).
3. **Delayed Gradient Descent-Ascent (`DGDA`) for Smooth Convex–Concave Functions (`Section IV`)**:
   - Unconstrained `DGDA` (`Algorithm 2`) on `ℝ^m × ℝ^n` via the stacked saddle gradient operator `Φ(z) = [∇_x f(x, y); -∇_y f(x, y)]`.
   - Monotonicity and saddle-point stationarity (`Lemma 4`), sharp `2√2 α L G τ_max` delay-error bound (`Lemma 5`), an explicit `ℝ^2 × ℝ^2` counterexample showing `√2` cannot be omitted (`dgda_lemma5_counterexample`), uniform `10 B` iterate boundedness (`Lemma 6`), and the `44 B √(G L τ_max / T)` ergodic restricted duality-gap bound (`Theorem 2`), together with a non-degenerate `ℝ^2 × ℝ^2` intended-domain witness (`dgda_theorem2_intended_domain_witness`).
4. **Delayed Gradient Descent-Ascent (`DGDA`) for Strongly Convex–Strongly Concave Functions (`Section V`)**:
   - Two-sided strong monotonicity and Lipschitz inner-product bounds (`Lemma 7`), `(μ / (4 L^2))`-cocoercivity (`Lemma 8`), and global existence and uniqueness of a saddle point (`dgda_scsc_existsUnique_saddlePoint`).
   - Iterate-suboptimality delay-error bound (`Lemma 9`), delayed linear-max recurrence (`Lemma 10`), and linear convergence of `DGDA` iterates (`Theorem 3`), together with a non-degenerate `ℝ^2 × ℝ^2` quadratic witness (`dgda_theorem3_intended_domain_witness`).

Two minor statement discrepancies in `arXiv:2307.06886v3` (`D < 1` scaling in `Theorem 1` and the `√2` product-norm factor in `Lemma 5`) are documented with compiling Lean counterexamples and amended bounds in `## Formalization Notes`.

## Module Map

| Module | Source Section (`MainV2.tex`) | Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2307_06886` | Umbrella | Re-exports all six paper modules |
| [`Setup.lean`](Papers/arxiv_2307_06886/Setup.lean) | Section II (`lines 116–223`), Algorithm 2 (`line 421`) | Euclidean carriers, duality gap & standing predicates (`Assumptions 1–3`), `DGDA` sequence `dgdaSeq`, and Section II-A `EG` convergence vs. unit-delay divergence |
| [`DelayedExtraGradient.lean`](Papers/arxiv_2307_06886/DelayedExtraGradient.lean) | Section III (`lines 224–408`) | `Algorithm 1` (`DEG`), `Lemmas 1–3`, `Theorem 1` (universal & `D ≥ 1`) |
| [`DelayedExtraGradientExamples.lean`](Papers/arxiv_2307_06886/DelayedExtraGradientExamples.lean) | Section III (`lines 224–408`) | `D < 1` counterexample and `ℝ^2 × ℝ^2` intended-domain witness for `Theorem 1` |
| [`DelayedGDAConvex.lean`](Papers/arxiv_2307_06886/DelayedGDAConvex.lean) | Section IV (`lines 410–618`) | `Lemma 4`, `Lemma 5` (repaired `2√2 α L G τ_max`), `Lemma 6`, and `Theorem 2` |
| [`DelayedGDAConvexExamples.lean`](Papers/arxiv_2307_06886/DelayedGDAConvexExamples.lean) | Section IV (`lines 410–618`) | `ℝ^2 × ℝ^2` counterexample to `Lemma 5` and intended-domain witness for `Theorem 2` |
| [`DelayedGDAStronglyConvex.lean`](Papers/arxiv_2307_06886/DelayedGDAStronglyConvex.lean) | Section V (`lines 619–754`) | `Lemmas 7–10`, unique saddle-point existence, `Theorem 3`, and `ℝ^2 × ℝ^2` quadratic witness |

General reusable minimax operator theory and delayed linear-max recurrences live in `PaperLib.Optimization.Minimax.StrongSaddle` and `PaperLib.Optimization.FirstOrder.DelayedRecurrence`.

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2307_06886` (with saddle points stated on Mathlib's `IsSaddlePointOn`).

| Paper Reference (`MainV2.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Saddle-point problem (`Eq. (1)–(2)`, `lines 139–147`) | `IsSaddlePointOn`, `dualityGapOn` | Constrained and unconstrained saddle points (via Mathlib `IsSaddlePointOn`) and duality gap |
| `Assumption 1` (`lines 208–210`) | `SatisfiesAssumption1On`, `SatisfiesAssumption1` | Uniform partial-gradient bound `G > 1` |
| `Assumption 2` (`lines 214–223`) | `SatisfiesAssumption2On`, `SatisfiesAssumption2` | Joint partial-gradient Lipschitz constant `L > 1` |
| Section II-A `EG` (`Eq. (3)–(5)`, `Fig. 1`, `lines 164–206`) | `unconstrainedEGIter`, `bilinearObj`, `unconstrainedEGIter_bilinear_step_norm_sq`, `tendsto_unconstrainedEGIter_bilinear_zero`, `unitDelayEGIter_bilinear_norm_ge`, `tendsto_unitDelayEGIter_bilinear_atTop` | Delay-free (`α = 1/5`) convergence vs. unit-delay (`d = 1`) exponential divergence on `f(x, y) = ⟪x, y⟫_ℝ` |
| `Algorithm 1` (`Eq. (7)–(8)`, `lines 232–258`) | `degState`, `degX`, `degY`, `degMidX`, `degMidY`, `degMid_succ`, `degIter_succ` | Projected Delayed Extra-Gradient (`DEG`) |
| `Lemma 1` (`lines 261–276`) | `deg_lemma1` | Four three-point proximal descent inequalities |
| Delay errors (`lines 299–308`) | `degErrX`, `degErrY`, `degMidErrX`, `degMidErrY` | Iterate and midpoint delay-induced gradient perturbations |
| `Lemma 2` (`lines 312–325`) | `deg_lemma2` | One-step midpoint primal–dual inequality for `0 < α ≤ 1 / (2 L)` |
| `Lemma 3` (`lines 329–337`) | `deg_lemma3` | Uniform `6 α G L τ_max` delay-error bound |
| `Theorem 1` (`Eq. (12)`, `lines 371–381`) | `degAvgX`, `degAvgY`, `deg_theorem1_universal`, `deg_theorem1`, `deg_theorem1_counterexample_small_diam`, `deg_theorem1_intended_domain_witness` | Universal `10 max{D, D^2}` bound, `10 D^2` bound for `D ≥ 1`, and `D < 1` counterexample (see `## Formalization Notes`) |
| `Algorithm 2` (`Eq. (15)–(16)`, `lines 412–438`) | `saddleOp`, `dgdaSeq`, `dgdaSeq_of_le_one`, `dgdaSeq_succ`, `dgdaErr` | Unconstrained Delayed Gradient Descent-Ascent (`DGDA`) |
| `Lemma 4` (`lines 444–449`) | `dgda_lemma4` | Monotonicity of `Φ` and vanishing `Φ(z^*) = 0` at saddle points |
| `Lemma 5` (`Eq. (17)`, `lines 453–459`) | `dgda_lemma5`, `dgda_lemma5_counterexample` | Repaired `2√2 α L G τ_max` bound and `ℝ^2 × ℝ^2` counterexample to `2 α L G τ_max` (see `## Formalization Notes`) |
| `Lemma 6` (`lines 482–488`) | `dgda_lemma6` | Uniform `‖z_k - z^*‖^2 ≤ 10 B` iterate boundedness |
| `Theorem 2` (`lines 565–576`) | `dgda_theorem2`, `dgda_theorem2_intended_domain_witness` | `44 B √(G L τ_max / T)` ergodic restricted duality-gap convergence |
| `Assumption 3` (`lines 624–635`) | `SatisfiesAssumption3`, `satisfiesAssumption3_iff_firstOrder_quad` | `μ`-strong convexity in `x` and `μ`-strong concavity in `y` |
| `Lemma 7` (`Eq. (34)`, `lines 641–646`) | `dgda_lemma7` | Two-sided `μ`-strong monotonicity and `L`-smoothness inner-product bounds |
| `Lemma 8` (`Eq. (35)`, `lines 648–653`) | `dgda_lemma8` | `(μ / (4 L^2))`-cocoercivity of `Φ` |
| Unique saddle point (`lines 621, 655`) | `dgda_scsc_existsUnique_saddlePoint` | Global existence and uniqueness of `(x^*, y^*)` |
| `Lemma 9` (`Eq. (36)`, `lines 656–662`) | `dgdaMetric`, `dgda_lemma9` | Iterate-suboptimality delay-error bound `‖e_k‖ ≤ 2 α M_k` |
| `Lemma 10` (`lines 699–708`) | `dgda_lemma10` | Geometric decay for delayed linear-max recurrences |
| `Theorem 3` (`Eq. (39)`, `lines 711–718`) | `dgda_theorem3`, `dgda_theorem3_intended_domain_witness` | Linear convergence of `DGDA` iterates to `(x^*, y^*)` |
