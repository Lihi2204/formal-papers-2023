# Consensus Model for an Increasing Population with i.i.d. Incoming Opinions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ioannis Markou, *A simple consensus model for an increasing population of agents with i.i.d incoming opinions* (`arXiv:2311.11774`, DOI: `10.1016/j.spl.2024.110345`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A simple consensus model for an increasing population of agents with i.i.d incoming opinions*
- **Author(s)**: Ioannis Markou
- **Copyright**: Copyright © 2025 Ioannis Markou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.11774 (`arXiv:2311.11774v2`); DOI: https://doi.org/10.1016/j.spl.2024.110345
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all definitions, propositions, corollaries, lemmas, remarks, and main theorems in the compiled LaTeX source (`A_discrete_Opinion_model_for_increasing_population.tex`) unconditionally under standard Lean axioms:

- **Standing assumptions**: initial population $N_0 \ge 1$, an unbounded strictly increasing arrival schedule $t_0 = 0 < t_1 < t_2 < \dots$, a Lipschitz interaction weight $\psi : [0, \infty) \to [\psi_*, \psi_M]$ with $0 < \psi_* \le \psi(r) \le \psi_M$, a measurable pathwise classical solution $\{x_j(\cdot, s)\}_{1 \le j \le N(s)}$ in $\mathbb{R}^d$, and i.i.d. square-integrable incoming opinions $\{X_k\}_{k \ge 1}$ with common mean $m \in \mathbb{R}^d$ and scalar variance $\mathrm{Var}(X_k) = \mathrm{tr}(\mathrm{Cov}(X_k)) = \sigma^2 > 0$.
- **Supporting mathematical prerequisites**: general impulsive partition grids, one-sided limits, upper and lower impulsive Grönwall comparison inequalities, universal rate invariance for harmonic-exponential kernel sums (`PaperLib.Analysis.ODE.ImpulsiveGronwall`), and large-argument asymptotics of Dijkstra's generalized Dawson integral and logarithmic-power harmonic sums (`PaperLib.Analysis.SpecialFunctions.Dawson`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2311_11774/Model.lean` | Population function $N(s)$, standing hypotheses (`IsLipschitzBoundedWeight`, `IsClassicalSolution`, `IsMeasurableOpinionProcess`, `HasIIDIncomingOpinions`), moments $m_0, m_1, m_2$, dissipation $D(s)$, empirical variance $\mathcal{V}(\{x(s)\})$, mean-variance convergence, conditions `(C1)` and `(C2)`, and orthogonal bias-variance and dissipation identities. |
| `Papers/arxiv_2311_11774/Moments.lean` | Inter-arrival derivatives $\dot{m}_1 = 0$ and $\dot{m}_2 = D$, arrival jump formulas, closed-form evolution identities (`proposition_1`), mean-square first-moment convergence (`corollary_1_centered_sq`, `corollary_1_norm_sq`, `tendsto_integral_moment1_sub_mean_sq_zero`), and $\mathbb{P}$-integrability bounds. |
| `Papers/arxiv_2311_11774/Variance.lean` | Pathwise and expected variance derivatives, arrival jump expectation estimates, dominated-convergence $C^1$ regularity (`continuousOn_deriv_expectedVariance`, `contDiffOn_expectedVariance`), and differential/jump bounds (`proposition_2` and `deriv_expectedVariance_ge_neg_two_mul`). |
| `Papers/arxiv_2311_11774/Convergence.lean` | Impulsive Grönwall comparison (`lemma_1`, `remark_1`), sharp consensus threshold (`theorem_1_sufficient`, `theorem_1_necessary`, `theorem_1`), stretched-exponential population growth $N(s) = \lfloor e^{s^\alpha} \rfloor$ threshold and $O(s^{-\beta})$ convergence rate (`theorem_2_iff`, `theorem_2_rate`), and a concrete 1D infinite-product Rademacher consensus witness (`exists_nondegenerate_consensus_model`). |

## Formalization Notes

- **Proposition 1(iii) summation index**: In Section 3.1, Proposition 1(iii), the displayed formula writes $\sum_{j=1}^k |X_k|^2$ where the summation index $j$ is intended (consistent with the proof of Proposition 1); `proposition_1` uses `∑ j ∈ Finset.Icc 1 k, ‖X j ω‖ ^ 2`.
- **Proposition 2 and $C^1$ regularity**: `proposition_2` establishes right-continuity at each $t_k$, existence of left-hand limits at each $t_{k+1}$, $C^1$ regularity on each open interval $(t_k, t_{k+1})$ (`ContDiffOn ℝ 1` and `ContinuousOn (deriv (expectedVariance P N₀ t x))`), the differential inequality $\dot{y}(s) \le -\psi_* y(s)$, and the uniform-in-$k$ arrival jump bounds.
- **Lower dissipation bound in Theorem 1**: In Section 4 (Proof of Theorem 1), the text writes $y'(t) \ge -\psi_M y(t)$ on $(t_n, t_{n+1})$, whereas the pairwise identity $\sum_{i,j} \|x_j - x_i\|^2 = 2 N(t) \sum_j \|x_j - m_1\|^2$ yields $D(t) \ge -2 \psi_M \mathcal{V}(\{x(t)\})$, i.e., $y'(t) \ge -2 \psi_M y(t)$ (`deriv_expectedVariance_ge_neg_two_mul`). The necessity threshold of Theorem 1 under `(C2)` with $\psi_M$ remains valid as stated because non-convergence to $0$ of $\sum_{k=1}^n \frac{1}{k} e^{-\lambda(t_n - t_k)}$ is invariant under scaling $\lambda > 0$ (`ODE.pos_limsup_ereal_harmonicExpSum_iff`).
- **Lemma 1 and Theorem 2 notation**: In Lemma 1 (Section 4), $(t_n, t_{n+k})$ denotes the inter-arrival interval $(t_n, t_{n+1})$. In Theorem 2 (Section 2), the population law $N(s) = \lfloor e^{s^\alpha} \rfloor$ on an impulsive grid ($t_0 = 0$) forces $N_0 = 1$ (`initial_population_eq_one_of_floor_exp`) and $t_j = (\log(1 + j))^{1/\alpha}$ (`arrival_time_eq_log_rpow_of_floor_exp`), and the dependency note $T_0 = T_0(a, \psi_*, \beta^*)$ corresponds to $(\alpha, \psi_*, \beta)$.
