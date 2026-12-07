# Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy (`arXiv:2301.11754v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Borzoo Rassouli and Deniz Gündüz, *Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy* (`arXiv:2301.11754v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or unproved hypotheses.

## Formalization Notes

The notes below record statement adjustments and explicit domain/support hypotheses relative to the compiled LaTeX source of Borzoo Rassouli and Deniz Gündüz, *Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy* (`arXiv:2301.11754v1`, `main.tex`, lines 1–1875). Each discrepancy item below is accompanied by a compiling Lean 4 counterexample or exact enclosure on canonical `PMF` carriers satisfying the paper's standing assumptions, together with the amended statement proved under standard Lean axioms.

---

### 1. Typographical $x$-coordinate in `Remark 6`

- **Source location**: Section III, `Remark 6` (`main.tex`, lines 1250–1257, display at line 1253) in `arXiv:2301.11754v1`.
- **Source statement**: For a subset $\mathcal{X}' \subset \mathcal{X}$ of size $k \in [|\mathcal{X}| - 2]$ and $Z = X \cdot \mathbf{1}_{\{X \in \mathcal{X}'\}}$, `Remark 6` defines the non-algorithmic point
  $$\tilde{P}_{\mathcal{X}'} \triangleq \left(I(X; Y) - I(X; Z),\; \left(H(Y) - \left(1 - \sum_y \min_z p_{Y \mid Z}(y \mid z)\right)\min\{H(Z), \log |\mathcal{Y}|\}\right)^+\right)$$
  and states that $\mathrm{uce}_{[\tilde{\mathcal{P}}]}(\epsilon) \le G_\epsilon(X, Y)$ for all $\epsilon \in [0, I(X; Y)]$.
- **Note**: Earlier in `Proposition 1`, `Eq. (60)` (`main.tex`, line 1176) proves that the actual privacy leakage of the induced mechanism is $I(X; U) = I(X; Y) - I(Z; Y)$. In `Remark 6`, $I(Z; Y)$ is written as $I(X; Z)$. Because $Z$ is a deterministic function of $X$, $I(X; Z) = H(Z)$ can strictly exceed $I(Z; Y)$, shifting $\tilde{P}_{\mathcal{X}'}$ to the left of $I(X; U)$ (and potentially to negative first coordinates or above $G_\epsilon(X, Y)$).
- **Lean counterexample** ([`FullTradeoffScheme.lean`](Papers/arxiv_2301_11754/FullTradeoffScheme.lean)):
  - `Papers.arxiv_2301_11754.remark6_literal_x_counterexample`: on `rem6CounterJoint` (`PMF (Fin 3 × Fin 2)` with uniform $X$ on `Fin 3` and deterministic $Y = \mathbf{1}_{\{X = 2\}}$) and $\mathcal{X}' = \{0\}$ (`1 ≤ card ∧ card ≤ 3 - 2`), one has $G_0(X, Y) = 0$ (since $H(Y \mid X) = 0$), while the literal `Remark 6` $x$-coordinate is $I(X; Y) - I(X; Z) = H_b(1/3) - H_b(1/3) = 0$ and the `Remark 6` $y$-coordinate is $\frac{1}{2} H_b(1/3) > 0$, exceeding $G_0(X, Y)$.
- **Amended theorems** ([`FullTradeoffScheme.lean`](Papers/arxiv_2301_11754/FullTradeoffScheme.lean)):
  - `Papers.arxiv_2301_11754.nonAlgPoint` uses the `Eq. (60)` $x$-coordinate $I(X; Y) - I(Z; Y)$, and `Papers.arxiv_2301_11754.nonAlgPoints_le_fullTradeoff` and `Papers.arxiv_2301_11754.alg2NonAlgPoints_le_fullTradeoff` establish $\mathrm{uce}_{[\tilde{\mathcal{P}}]}(\epsilon) \le G_\epsilon(X, Y)$ across all $\epsilon \in [0, I(X; Y)]$.

---

### 2. Non-monotonicity of binary entropy at $f_{\max} > 1/2$ in `Proposition 2`

- **Source location**: Section IV, `Proposition 2` (`main.tex`, lines 1303–1336, bound at line 1310) in `arXiv:2301.11754v1`.
- **Source statement**: Setting $f_{\max} \triangleq \max_{(y_0, y_0') \in \mathcal{Y}_0 \times \mathcal{Y}_0'} f(y_0, y_0')$, `Proposition 2` writes $H(Y \mid U = u) \le H_b(f_{\max})$ for every active pair atom $u \in \mathcal{U} \setminus \{u_1, \ldots, u_{|\mathcal{B}|}\}$, hence $H(Y \mid U) \le (1 - \sum_{y \in \mathcal{B}} p(y)) H_b(f_{\max})$ and $I(Y; U) \ge (H(Y) - (1 - \sum_{y \in \mathcal{B}} p(y)) H_b(f_{\max}))^+ \ge (H(Y) - 1)^+$.
- **Note**: Because the binary entropy function $H_b$ is strictly decreasing on $[1/2, 1]$, a pairwise mixing weight $f(y_0, y_0') < f_{\max}$ closer to $1/2$ satisfies $H_b(f(y_0, y_0')) > H_b(f_{\max})$ whenever $f_{\max} > 1/2$. Consequently, $H(Y \mid U)$ under `Algorithm 3` can strictly exceed $(1 - \sum_{y \in \mathcal{B}} p(y)) H_b(f_{\max})$. The unconditional bound $I(Y; U) \ge (H(Y) - 1)^+$ is unaffected because $H_b(f(y_0, y_0')) \le 1$ always holds.
- **Lean counterexample** ([`PublicWaterFilling.lean`](Papers/arxiv_2301_11754/PublicWaterFilling.lean)):
  - `Papers.arxiv_2301_11754.prop2_fMax_counterexample`: exhibits a full-support non-independent distribution `pXY : PMF (Fin 2 × Fin 3)` ($p_X(0) = 1/2$, $\mathcal{B} = \emptyset$, $f(0, 1) = 1/2$, $f(0, 2) = 5/8 = f_{\max}$) on which `alg3Channel` produces $H(Y \mid U) = \frac{3}{7} + \frac{4}{7} H_b(5/8) > H_b(5/8) = (1 - \sum_{y \in \mathcal{B}} p(y)) H_b(f_{\max})$.
- **Amended theorems** ([`PublicWaterFilling.lean`](Papers/arxiv_2301_11754/PublicWaterFilling.lean)):
  - `Papers.arxiv_2301_11754.condEntropy2_publicYU_alg3Channel_le`: proves $H(Y \mid U) \le (1 - \sum_{y \in \mathcal{B}} p_Y(y)) \max_{(y_0, y_0') \in \mathcal{Y}_0 \times \mathcal{Y}_0'} H_b(f(y_0, y_0')) \le 1$.
  - `Papers.arxiv_2301_11754.condEntropy2_publicYU_alg3Channel_le_of_le_half`: proves the literal bound $H(Y \mid U) \le (1 - \sum_{y \in \mathcal{B}} p_Y(y)) H_b(f_{\max})$ under the additional hypothesis $f_{\max} \le 1/2$.
  - `Papers.arxiv_2301_11754.alg3_mutualInfo2_ge`: proves the unconditional utility lower bound $(H(Y) - 1)^+ \le I(Y; U) \le g_0(X, Y)$.

---

### 3. Numerical rounding in `Example 4`

- **Source location**: Section IV, `Example 4` (`Eq. (67)` at `main.tex`, line 1346; lines 1358–1360) in `arXiv:2301.11754v1`.
- **Source statement**: For $p_Y = [1/2, 1/4, 1/8, 1/8]^T$ and $\mathbf{P}_{X \mid Y}(x_0 \mid \cdot) = [0.3, 0.8, 0.5, 0.4]$, `Example 4` writes $f(y_4, y_2) = 0.845$ in iteration 3 and states that the output $p_{U \mid Y}$ of `Algorithm 3` yields $I(Y; U) = 0.9063$ bits (and hence $g_0(X, Y) = 0.9063$).
- **Note**: From `Example 4`, $p_X(x_0) = 0.4625$, so the exact third-step weight is $f(y_4, y_2) = \frac{0.8 - 0.4625}{0.8 - 0.4} = \frac{27}{32} = 0.84375$, the exact atom masses are $p_U = [\frac{2}{13}, \frac{245}{351}, \frac{4}{27}]$, and $H(Y) = \frac{7}{4}$. Evaluating $H(Y) - H(Y \mid U)$ exactly gives
  $$I(Y; U) = \frac{7}{4} - \left(\frac{2}{13} H_b\!\left(\frac{3}{16}\right) + \frac{245}{351} H_b\!\left(\frac{27}{40}\right) + \frac{4}{27} H_b\!\left(\frac{27}{32}\right)\right) \approx 0.915258\text{ bits},$$
  which lies strictly inside $(0.914, 0.917)$ rather than $0.9063$.
- **Lean verification** ([`PublicOptimality.lean`](Papers/arxiv_2301_11754/PublicOptimality.lean)):
  - `Papers.arxiv_2301_11754.ex4_alg3Channel_eq`: proves that `Algorithm 3` on `ex4Joint` terminates in $3$ steps and outputs `ex4Channel`.
  - `Papers.arxiv_2301_11754.ex4_utility_eq`, `Papers.arxiv_2301_11754.ex4_utility_bounds`, and `Papers.arxiv_2301_11754.publicTradeoff_zero_ex4Joint_eq`: prove the exact symbolic formula above, LP optimality $g_0(X, Y) = I(Y; U)$, and the rigorous enclosure $0.914 < I(Y; U) < 0.917$ (so $0.9063 < g_0(X, Y)$).

---

### 4. Explicit domain, support, and extended-real guards (`Theorem 3`, `Algorithm 2`, `Proposition 2`, `Theorem 5`)

- **Full-support and non-independence hypotheses**:
  - In `Theorem 3` (`(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)`, `Eq. (21)`, `main.tex:863-868`), `FullObservationExact.lean` states the paper's implicit full-support assumption `hx : ∀ x : X, jointFst pXY x ≠ 0` explicitly in `exists_ordered_triple_of_card_three_two`, `fullTradeoff_zero_eq_of_card_three_two`, and `alg1_optimal_of_card_three_two` so that $p_{Y \mid X}(\cdot \mid x)$ is well-defined on all three symbols $x \in \mathcal{X}$. The $|\mathcal{X}| = 2$ theorems (`fullTradeoff_zero_eq_of_card_two` and `alg1_optimal_of_card_two`) require no support assumption.
  - In Section IV (`Proposition 2` / `Algorithm 3`, `main.tex:1294, 1303-1336`; `Theorem 5`, `main.tex:1506-1526`), `PublicWaterFilling.lean` and `PublicOptimality.lean` state explicitly the section's standing non-independence assumption `hI : mutualInfo2 pXY ≠ 0` (`main.tex:1294`) and full-support assumption `hY : ∀ y : Y, jointSnd pXY y ≠ 0` needed for $p_{X \mid Y}(x_0 \mid y)$ and the divisions by $p_Y(y_0), p_Y(y_0')$ in `Algorithm 3` (`main.tex:1325-1326`).
- **Extended-real greedy slope bound (`Algorithm 2`, `Eqs. (62)–(63)`, `main.tex:1189-1197`)**:
  - In `FullTradeoffScheme.lean`, `prop1SlopeBound` takes values in `WithTop ℝ`, returning $\top$ ($+\infty$) when $I(Z_S; Y) = 0$ so that non-informative subsets cannot be preferred over positive-$I(Z_S; Y)$ candidates in `alg2Subset`.

## Source & Attribution

- **Title**: *Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy*
- **Author(s)**: Borzoo Rassouli, Deniz Gündüz
- **Copyright**: Copyright © 2023 Borzoo Rassouli, Deniz Gündüz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11754 (`arXiv:2301.11754v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, remarks, algorithms, examples, lemmas, propositions, theorems, corollaries, and appendices in the compiled manuscript `main.tex` (`arXiv:2301.11754v1`, lines 1–1875), stated on canonical finite probability mass functions (`PMF`), real convex hulls (`convexHull ℝ`), matrix rank (`Matrix.rank`), binary entropy (`Real.binEntropy`), and discrete information-theoretic functionals (`PaperLib.InformationTheory`), proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section V (*Numerical results*), the analytical perfect-privacy lower bounds `Eqs. (74)–(75)` ($g_0^L$ and $G_0^L$) and their proofs are formalized in [`PublicObservationStructure.lean`](Papers/arxiv_2301_11754/PublicObservationStructure.lean); the randomly sampled $8 \times 8$ empirical simulation matrix `Eq. (76)` and plotted curves `Figures 6–8` are non-theorem numerical illustrations outside formal theorem scope.

## Module Map

| Module | Paper Sections | Formalized Content |
|:--- |:--- |:--- |
| [`InfoTheory.lean`](Papers/arxiv_2301_11754/InfoTheory.lean) | Sec. I–II (`Definition 1`, `Footnote 4`) | Base-2 entropy $H$, conditional entropy $H(\cdot \mid \cdot)$, mutual information $I(\cdot; \cdot)$, conditional mutual information, Markov chains, data processing, channel-mixture convexity, `upperConcaveEnvelope`, and `lowerConvexEnvelope` |
| [`Basic.lean`](Papers/arxiv_2301_11754/Basic.lean) | Sec. I (`Eqs. (1)–(2)`) | Full-observation mechanisms $p_{U \mid XY}$, public-observation mechanisms $p_{U \mid Y}$, Markov chain $X - Y - U$ equivalence, and Carathéodory alphabet-cardinality bounds |
| [`TradeoffCurves.lean`](Papers/arxiv_2301_11754/TradeoffCurves.lean) | Sec. I–II (`Eqs. (1)–(2)`, `Definition 2`) | Trade-off curves $g_\epsilon(X, Y)$ and $G_\epsilon(X, Y)$, compactness existence of optimal mechanisms, and $k$-independence $X \stackrel{k}{\perp\!\!\!\perp} U$ (monotonicity, $(|\mathcal{X}| - 1)$-equivalence, asymmetry witness, Markov preservation) |
| [`TradeoffGeometry.lean`](Papers/arxiv_2301_11754/TradeoffGeometry.lean) | Sec. II (`Remark 1`, `Eqs. (3)–(6)`, `Remark 2`) | Concavity and strict monotonicity of $g_\epsilon, G_\epsilon$ on $[0, I(X; Y)]$, privacy-budget tightness $I(X; U^*) = \epsilon$, upper and lower line bounds, backward-polytope LP formulations at $\epsilon = 0$, and upper concave envelope achievability |
| [`FullObservationStructure.lean`](Papers/arxiv_2301_11754/FullObservationStructure.lean) | Sec. III (`Lemma 1`, `Figure 2`), `Appendix A` | Support-one conditional posteriors $|\{y \mid p(x, y \mid u^*) > 0\}| = 1$, $H(Y \mid X, U^*) = 0$, output-alphabet bound $|\mathcal{U}^*| \ge \max_x |\{y \mid p(y \mid x) > 0\}|$, and extreme points of the full-data perfect-privacy polytope |
| [`WaterFillingAlgorithm.lean`](Papers/arxiv_2301_11754/WaterFillingAlgorithm.lean) | Sec. III (`Theorem 1`, `Algorithm 1`, `Example 1`, `Remarks 4–5`) | Conditional kernel $p_{Y \mid X}$, iterative water-filling mechanism `alg1Channel`, $p_X$-invariance, iteration bound $N \le |\mathrm{supp}(X, Y)| - |\mathcal{I}| - |\mathcal{X}| + 1$, atom bound $|\mathcal{U}| \le |\mathrm{supp}(X, Y)| - |\mathcal{X}| + 1$, general lower bound on $G_0(X, Y)$, and $3 \times 3$ benchmark |
| [`FullObservationBounds.lean`](Papers/arxiv_2301_11754/FullObservationBounds.lean) | Sec. III (`Lemma 2`, `Theorem 2`, `Example 2`), `Appendix B` | Pushforward lower bound $H(f(X)) \ge H_b(\min_x p_X(x))$, general upper bound on $G_0(X, Y)$, and exact evaluation on the cyclic $(K - 1)$-uniform channel |
| [`FullObservationExact.lean`](Papers/arxiv_2301_11754/FullObservationExact.lean) | Sec. III (`Lemma 3`, `Theorem 3`, `Tables I–II`), `Appendix C` | Ternary binary-entropy triangle inequality $H_b(p_i) \le H_b(p_j) + H_b(p_k)$, closed-form $G_0(X, Y)$ and optimality of `Algorithm 1` for $|\mathcal{X}| = 2$ and $(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)$ via simplex tableau elimination |
| [`FullObservationCurvature.lean`](Papers/arxiv_2301_11754/FullObservationCurvature.lean) | Sec. III (`Remark 3`; `Corollary 1` (`Corollary 3.1`); `Theorem 4`) | `Remark 3`: positivity $G_0(X, Y) > 0 \iff H(Y \mid X) > 0$ and functional representation lemma; `Corollary 1` (`Corollary 3.1`): prior invariance of optimal zero-leakage mechanisms for $|\mathcal{X}| = 2$ and $(3, 2)$; `Theorem 4`: concavity of $G_\epsilon$ in $p_{Y \mid X}$ and convexity of $G_0, g_0$ in $p_X$ |
| [`ChannelExamples.lean`](Papers/arxiv_2301_11754/ChannelExamples.lean) | Sec. II (`Footnote 3`), Sec. III (`Example 3`, `Footnote 8`) | Affine non-strict concavity witness on $[0, I(X; Y)]$, BAC closed-form $G_0$, channel maximizer $(1/2, 1/2)$ and prior minimizer $p^*$, BSC uniform bound $2\min\{\alpha, 1 - \alpha\}$, BEC forward/reversed evaluations, and general $M$-ary erasure channel formulas |
| [`FullTradeoffScheme.lean`](Papers/arxiv_2301_11754/FullTradeoffScheme.lean) | Sec. III (`Proposition 1`, `Algorithm 2`, `Remark 6`) | Subset projection $Z = X \cdot \mathbf{1}_{\{X \in \mathcal{X}'\}}$, $k$-independence and leakage identity $I(X; U) = I(X; Y) - I(Z; Y)$, `Proposition 1` envelope bound, greedy secant-slope subsets (`Algorithm 2`), and non-algorithmic point sets (`Remark 6`) |
| [`PublicObservationStructure.lean`](Papers/arxiv_2301_11754/PublicObservationStructure.lean) | Sec. IV (`Lemma 4`), Sec. V (`Eqs. (74)–(75)`) | Conditional matrix $\mathbf{P}_{X \mid Y}$, posterior support-rank bound $|\{y \mid p(y \mid u^*) > 0\}| \le \mathrm{rank}(\mathbf{P}_{X \mid Y})$, and perfect-privacy lower bounds $g_0^L, G_0^L$ |
| [`PublicWaterFilling.lean`](Papers/arxiv_2301_11754/PublicWaterFilling.lean) | Sec. IV (`Proposition 2`, `Algorithm 3`) | Binary public water-filling mechanism `alg3Channel`, iteration/atom bounds, $(H(Y) - 1)^+$ utility bound, and step-by-step transition specification |
| [`PublicOptimality.lean`](Papers/arxiv_2301_11754/PublicOptimality.lean) | Sec. IV (`Example 4`, `Theorem 5`) | `Example 4` coincidence of `alg3Channel` with `ex4Channel`, exact symbolic and numerical utility, LP optimality $g_0(X, Y) = I(Y; U)$, and exact optimality plus $|\mathcal{B}| = 1$ closed form when $|\mathcal{Y}| = 3$ |
| [`PublicCondensation.lean`](Papers/arxiv_2301_11754/PublicCondensation.lean) | Sec. IV (`Proposition 3`, `Algorithm 4`) | Iterative binary-indicator condensation, utility drop $\ge -1$ bit and leakage drop $\le -I(\hat{X}_i; U_{i-1})$, $k$-independence along ordered tuples, and greedy realization selection (`Algorithm 4`) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2301_11754'
lake exe axioms --module 'Papers.arxiv_2301_11754'
```
