# Optimal Decision Rules for Marked Point Process Models (`arXiv:2309.03752v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. N. M. van Lieshout, *"Optimal decision rules for marked point process models"*, `arXiv:2309.03752v1` (`2023-09-07`).

## Formalization Notes

The notes below document the mathematical statement discrepancy, implicit non-degeneracy and realizability clarifications, and boundary conventions encountered while formalizing M. N. M. van Lieshout, *"Optimal decision rules for marked point process models"*, `arXiv:2309.03752v1` (`2023-09-07`, `mdp-arxiv.tex`).

---

### 1. Omitted Birth-Intensity Factor $\beta$ in the Displayed Formula for $\tilde s(x, m)$ in Corollary 1

- **Source location (`arXiv:2309.03752v1`)**: `mdp-arxiv.tex`, Section 3.1, Corollary 1, lines 756–771 (specifically the displayed formula on lines 767–769).
- **Note**: In Theorem 2 (lines 624–630), its logistic specialization (lines 638–642), and its inductive proof (lines 716, 724, and 728–730), the finite-horizon lower single-point factor $\tilde s_n(x, m)$ includes the birth-intensity parameter $\beta > 0$ in the hard-core exclusion penalty:
  \[
    \tilde s_n(x, m) = \max_{0 \le j \le n - 1} \left\{ \alpha^j (1 - p_d)^j g^{(j)}(m) - \alpha K \beta \lvert b(x, K) \cap W \rvert \sum_{i=0}^{j-1} \alpha^i (1 - p_d)^i \right\}.
  \]
  Corollary 1 (lines 757–770) states that $\tilde s_n(x, m)$ increases monotonically as $n \to \infty$ to the displayed supremum
  \[
    \sup_{n \in \mathbb{N}_0} \left\{ \alpha^n (1 - p_d)^n g^{(n)}(m) - \alpha K \lvert b(x, K) \cap W \rvert \sum_{i=0}^{n-1} \alpha^i (1 - p_d)^i \right\},
  \]
  in which the factor $\beta$ is omitted from the exclusion term $-\alpha K \beta \lvert b(x, K) \cap W \rvert$. When $\beta \neq 1$, $\alpha \in (0, 1)$, $\lvert b(x, K) \cap W \rvert > 0$, and the supremum is strictly larger than the $n = 0$ term $m$, the monotone limit $\lim_{n \to \infty} \tilde s_n(x, m)$ differs strictly from the $\beta$-omitted expression.
- **Lean counterexample**: `Papers.arxiv_2309_03752.exists_hardCore_counterexample_corollary_one_noBeta` (`Papers/arxiv_2309_03752/HardCoreBounds.lean`) instantiates all standing and local assumptions of Section 3 on concrete spatial and probabilistic carriers — $W = [-1, 1]^2 \subset \mathbb{R}^2$, $K = 1$, $R = 1$, $\alpha = 4/5$, $p_d = 1/2$, $\beta = 1/100$, a genuine Matérn Type I hard-core birth process $P_{\mathrm{hc}}$ satisfying `IsHardCoreBirthLaw W K β P_hc`, a mark probability measure $\nu$ on $[0, K]$, logistic growth $g = g^{(1)}$ with $\lambda = 10$ (`logisticGrowth 1 10 1`), $x_0 = 0 \in W$ (so $\lvert b(x_0, K) \cap W \rvert = \pi$), and $m_0 = 1/10 \in [0, K]$ — and proves directly (for area cap $\lvert b(x_0, K) \cap W \rvert = \pi$) that `tildeFactor` $\neq$ `tildeFactorPrintedNoBeta` and that $\tilde s_n(x_0, m_0)$ (`tildeFactorStep`) does not converge to `tildeFactorPrintedNoBeta` as $n \to \infty$. An independent factor-level counterexample with area cap $\pi / 4$ is also proved in `tildeFactor_ne_printedNoBeta` and `not_tendsto_tildeFactorStep_printedNoBeta` (`Papers/arxiv_2309_03752/LogisticThreshold.lean`).
- **Formalized statement**: Retaining the factor $\beta$ from Theorem 2 in
  \[
    \tilde s(x, m) = \sup_{n \in \mathbb{N}_0} \left\{ \alpha^n (1 - p_d)^n g^{(n)}(m) - \alpha K \beta \lvert b(x, K) \cap W \rvert \sum_{i=0}^{n-1} \alpha^i (1 - p_d)^i \right\}
  \]
  (`Papers.arxiv_2309_03752.tildeFactor`), the theorem `Papers.arxiv_2309_03752.hardCoreFactors_mem_Icc_and_tendsto` (`Papers/arxiv_2309_03752/HardCoreBounds.lean`) proves that for all $x \in W$ and $m \in [0, K]$, both $\hat s_n(m)$ and $\tilde s_n(x, m)$ take values in $[0, K]$, are monotone nondecreasing in $n$, and converge to $\hat s(m) \in [0, K]$ and $\tilde s(x, m) \in [0, K]$ as $n \to \infty$.

### 2. Non-Degeneracy Hypotheses in the $\alpha = 1$ Divergence Remark (Section 2.2)

- **Source location (`arXiv:2309.03752v1`)**: `mdp-arxiv.tex`, Section 2.2, line 364.
- **Note**: The prose remark states that for $\alpha = 1$, $v^*_1(\mathbf{x}) = \infty$, implicitly assuming a positive-area spatial window and a non-zero mean mark. On a zero-measure window ($\lvert W \rvert = 0$, e.g., $W = \{0\}$) or a point-mass mark law at zero ($\nu = \delta_0$), $v^*_1(\emptyset) = 0 \neq \infty$. Accordingly, `Papers.arxiv_2309_03752.poissonEnnrealOptValue_one_eq_top` (`Papers/arxiv_2309_03752/PoissonOptimal.lean`) explicitly requires `0 < volume W` and `0 < ∫ m : Mark K, (m : ℝ) ∂ν`, and `poissonEnnrealOptValue_one_empty_eq_zero_of_volume_zero` and `poissonEnnrealOptValue_one_empty_eq_zero_of_dirac_zero` verify the necessity of both hypotheses.

### 3. Boundary Convention at $n = 0$ in the Thinning Threshold $d^*_\alpha$ (Section 2.2)

- **Source location (`arXiv:2309.03752v1`)**: `mdp-arxiv.tex`, Section 2.2, Theorem 1 (lines 359–360) and Eq. (7) (lines 388–392).
- **Note**: Theorem 1 writes $d^*_\alpha = \sup_{n \in \mathbb{N}_0} \{ \dots \}$ whose $n = 0$ term is the indeterminate quotient $0/0$, whereas Eq. (7) writes $0$ as the $n = 0$ entry of $d_n$. In Lean, `Papers.arxiv_2309_03752.logisticThresholdTerm` (`Papers/arxiv_2309_03752/LogisticThreshold.lean`) explicitly evaluates $n = 0$ to $0$, and `logisticThresholdTerm_eq_unconditional_div` and `optimalFrenchThreshold_eq_iSup_div` prove exact equality with Lean's total real division (`x / 0 = 0`) for all $n \in \mathbb{N}$.

### 4. Explicit Hard-Core Birth Law Parameter (Section 3.1, Theorem 2)

- **Source location (`arXiv:2309.03752v1`)**: `mdp-arxiv.tex`, Section 3.1, lines 558–562 and Theorem 2 (lines 590–633).
- **Note**: On any compact window $W \subset \mathbb{R}^2$ with hard-core distance $K > 0$, Euclidean packing bounds cap the cardinality of every hard-core configuration (`exists_card_le_hardCorePattern`) and hence the attainable homogeneous intensity $\beta$ of a $K$-hard-core point process on $W$. Accordingly, `hardCoreDpIter_bounds` and `hardCoreOptValue_bounds` (`Papers/arxiv_2309_03752/HardCoreBounds.lean`) take an explicit birth law `(P_hc, IsHardCoreBirthLaw W K β P_hc)` parameter, while `exists_isHardCoreBirthLaw_of_le` (`Papers/arxiv_2309_03752/HardCoreBirth.lean`) constructively realizes homogeneous hard-core birth laws via Matérn Type I thinning for all $0 < \beta \le (\pi K^2 e)^{-1}$ (covering both Section 3.2 simulation regimes $\beta = 1.0$ and $\beta = 4.3$).

## Source & Attribution

- **Title**: *Optimal decision rules for marked point process models*
- **Author**: M. N. M. van Lieshout (CWI, Amsterdam; Department of Applied Mathematics, University of Twente)
- **Copyright**: Copyright © 2023 M. N. M. van Lieshout (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2309.03752 (`arXiv:2309.03752v1`, dated `2023-09-07`; compiled LaTeX source `mdp-arxiv.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in the Disclaimer of Warranties and Limitation of Liability in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2309_03752/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2309.03752v1` by translating the paper's mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original author or licensor is implied.

## Mathematical Scope

- **Analytical coverage**: All mathematical definitions, lemmas, theorems, corollaries, dynamic programming equations, finite-horizon by-products, and boundary remarks across Sections 1–3 of `arXiv:2309.03752v1` are formalized in `namespace Papers.arxiv_2309_03752`, including constructive proofs of the discrete-time Borel-space dynamic programming propositions of Bertsekas and Shreve (*Stochastic Optimal Control: The Discrete Time Case*, Chapter 9) for finite state-dependent action sets and Campbell–Mecke expectation formulas on spatial configuration spaces.
- **Simulation study scope (Section 3.2)**: For the simulation study (Section 3.2), both parameter regimes on $W = [0, 5]^2$ with $K = 0.1$, $\lambda = 2$, $p_d = 0.05$, $\alpha = 0.9$, and $R = 1$ — sparse ($\beta = 1.0$) and dense ($\beta = 4.3$) — are instantiated analytically via Matérn Type I thinning of homogeneous planar Poisson point processes (`exists_isHardCoreBirthLaw_sparse_sim`, `exists_isHardCoreBirthLaw_dense_sim`, `hardCore_sparse_simulation_bounds`, `hardCore_dense_simulation_bounds`), establishing non-vacuous existence of hard-core birth laws, optimal deterministic stationary policies, and finite- and infinite-horizon value bounds. The Monte Carlo numerical approximations and PostScript plots (`fig3.ps`, Figure 1) are empirical illustrations outside deductive theorem scope.
- **Formalization note (`## Formalization Notes`)**: In Section 3.1, Corollary 1 (`mdp-arxiv.tex`, lines 767–769), the displayed supremum for $\tilde s(x, m)$ omits the birth-intensity factor $\beta$ carried by $\tilde s_n(x, m)$ in Theorem 2 (lines 624–630 and 728–730). Both the repaired monotone limit retaining $\beta$ (`hardCoreFactors_mem_Icc_and_tendsto`) and a concrete counterexample to convergence toward the $\beta$-omitted formula (`exists_hardCore_counterexample_corollary_one_noBeta`) are formalized, alongside explicit documentation of the $\alpha = 1$ non-degeneracy hypotheses, the $n = 0$ threshold convention, and the hard-core birth law realizability parameter in `## Formalization Notes`.

## Module Architecture & Section Mapping

All declarations reside in `namespace Papers.arxiv_2309_03752` across the modules in `Papers/arxiv_2309_03752/`.

| Module | Paper Sections & Results | Mathematical Content |
|:--- |:--- |:--- |
| `Patterns.lean` | Sections 1, 2.1; Eq. (2) | Planar simple marked configuration space $\mathcal{X}$ (`SimpleMarkedPattern W K`), `StandardBorelSpace` instance via Lusin sorted-tuple embeddings, finite subset action space $A(\mathbf{x})$, measurable finite-action argmax selection, French and German thinning operators, stationary mark-sum reward $r(\mathbf{x}, \mathbf{a})$, and unboundedness of $r$ on infinite compact windows (`(N)` regime). |
| `HardCorePatterns.lean` | Section 3.1 | Hard-core marked configuration space $\mathcal{X}_K$ (`HardCorePattern W K`) with pairwise spatial separation $> K$, `StandardBorelSpace` instance, measurable finite-action argmax selection, exclusion ball union $U_K(\mathbf{a})$ (`unionBall`), volume subadditivity, and uniform Euclidean packing bounds on cardinality and reward (`(D)` regime). |
| `LogisticThreshold.lean` | Sections 2.1, 2.2, 3.1; Eqs. (3), (7), (9) | Verhulst–Quetelet logistic growth $g^{(n)}(m)$ with $g^{(n)}(0) = 0$, semigroup and iteration laws, finite- and infinite-horizon French thinning thresholds $d_n$ and $d^*_\alpha$ (including closed form $d^*_\alpha = \max(0, \theta_1)$ and attainment), single-point factors $s_k(m)$, $s(m)$, $\hat s_n(m)$, $\hat s(m)$, $\tilde s_n(x, m)$, $\tilde s(x, m)$, and first-crossing series identity. |
| `BorelMDP.lean` | Sections 1, 2.1, 2.2, 3.1; Eqs. (1), (4)–(6) | Discrete-time Borel-space MDPs with finite state-dependent action sets `feasibleActions : X → Finset A`, randomized history-dependent / Markov / stationary policies, Ionescu–Tulcea trajectory measure `trajLaw`, Markovian shift theorem, Markov policy sufficiency, dynamic programming value-iteration convergence, Bellman optimality equation, stationary optimality criterion, and existence of optimal deterministic stationary policies under bounded optimal values. |
| `HardCoreBirth.lean` | Sections 1, 3.1, 3.2 | Unmarked planar $K$-hard-core birth laws (`IsHardCoreBirthLaw W K β P_hc`) with homogeneous first-moment intensity $\beta$, `ℝ≥0∞` and Bochner Campbell formulas, Matérn Type I thinning `maternOneBirthLaw` of planar Poisson processes with Slivnyak–Mecke intensity $\lambda_0 e^{-\lambda_0 \pi K^2}$, existence for all $0 < \beta \le (\pi K^2 e)^{-1}$, and witnesses for the sparse ($\beta = 1.0$) and dense ($\beta = 4.3$) simulation regimes. |
| `PoissonKernel.lean` | Section 2.1; Lemma 1 | Marked Poisson birth-death-growth Markov kernel `poissonBDGKernel`, Campbell–Mecke expectation identities, trajectory cardinality bounds, and Lemma 1 finiteness and geometric bounds for $v_\alpha^\phi(\mathbf{x})$ and $v^*_\alpha(\mathbf{x})$ across all randomized policies. |
| `PoissonOptimal.lean` | Section 2.2; Theorem 1; Eqs. (7)–(8) | Dynamic programming and stationary optimality equations, finite-horizon closed-form value $v_n(\mathbf{x})$ and optimal French thinning at $d_n$, Theorem 1 closed-form $v^*_\alpha(\mathbf{x})$ and optimality of stationary French thinning at $d^*_\alpha$, $\alpha = 1$ divergence $v^*_1(\mathbf{x}) = \infty$, and a concrete intended-domain witness on $[0, 5]^2$. |
| `HardCoreKernel.lean` | Section 3.1 | Hard-core birth-death-growth Markov kernel `hardCoreBDGKernel` for general continuous growth $g : [0, K] \to [0, K]$ with $m \le g(m)$, Campbell–Mecke expectation formula, `(D)`-regime boundedness, dynamic programming equations, and existence of an optimal deterministic stationary policy. |
| `HardCoreBounds.lean` | Sections 3.1, 3.2; Theorem 2, Corollary 1; Eqs. (10)–(11) | Theorem 2 finite-horizon bounds $\tilde v_n(\mathbf{x}) \le v_n(\mathbf{x}) \le \hat v_n(\mathbf{x})$ and logistic specializations, infinite-horizon bounds $\tilde v(\mathbf{x}) \le v^*_\alpha(\mathbf{x}) \le \hat v(\mathbf{x})$ and $\alpha = 0$ coincidence, Corollary 1 monotone factor convergence and counterexample to the $\beta$-omitted expression, and instantiation on the sparse and dense simulation regimes. |

## Main Formalized Results

- **Lemma 1 (Section 2.1)**: `poissonEnnrealPolicyValue_lt_top`, `poissonPolicyValue_le`, and `poissonOptValue_le` prove finiteness and explicit geometric bounds for $v_\alpha^\phi(\mathbf{x})$ and $v^*_\alpha(\mathbf{x})$ across all randomized history-dependent policies $\phi$, all $\mathbf{x} \in \mathcal{X}$, $R > 0$, $p_d \in (0, 1)$, and $0 \le \alpha < 1$, despite unboundedness of the one-step reward `not_bddAbove_range_markReward`.
- **Theorem 1 & Finite-Horizon By-Products (Section 2.2; Eqs. (7)–(8))**: `poissonDpIter_eq` and `ennrealTruncPolicyValue_finiteFrenchMarkovPolicy` establish the finite-horizon value formula $v_n(\mathbf{x})$ and optimality of the non-stationary French thinning policy at thresholds $(d_n, \dots, d_1)$. `poissonOptValue_eq`, `poissonPolicyValue_optimalFrench_eq_optValue`, and `poissonTheoremOne` establish the infinite-horizon optimal value formula
  \[
    v^*_\alpha(\mathbf{x}) = R \beta \lvert W \rvert \sum_{k=1}^\infty \alpha^k \int_0^K s(m) \, d\nu(m) + R \sum_{(x, m) \in \mathbf{x}} s(m)
  \]
  and prove that stationary French thinning at threshold $d^*_\alpha$ (`optimalFrenchStationaryPolicy`) achieves $v^*_\alpha(\mathbf{x})$ over all randomized history-dependent policies. `poissonEnnrealOptValue_one_eq_top` proves $v^*_1(\mathbf{x}) = \infty$ whenever $\lvert W \rvert > 0$, $\beta > 0$, and $\int_0^K m \, d\nu(m) > 0$.
- **Theorem 2, Infinite-Horizon Hard-Core Bounds & Corollary 1 (Section 3.1)**: `exists_optimal_stationaryPolicy_hardCore` proves existence of an optimal deterministic stationary policy on $\mathcal{X}_K$; `hardCoreDpIter_bounds` proves $\tilde v_n(\mathbf{x}) \le v_n(\mathbf{x}) \le \hat v_n(\mathbf{x})$ for all $n \in \mathbb{N}$ and $\mathbf{x} \in \mathcal{X}_K$; `hardCoreOptValue_bounds` and `hardCoreLowerValue_zero_eq_upperValue` extend the bounds to $v^*_\alpha(\mathbf{x})$ and verify coincidence at $\alpha = 0$; and `hardCoreFactors_mem_Icc_and_tendsto` proves that $\hat s_n(m), \tilde s_n(x, m) \in [0, K]$ increase monotonically to $\hat s(m)$ and $\tilde s(x, m)$.
