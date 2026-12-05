# Bounds on Polarization Problems on Compact Sets via Mixed Integer Programming (`arXiv:2303.10101`)

Lean 4 formalization of Jan Rolfes, Robert Schüler, and Marc Christian Zimmermann,
*Bounds on polarization problems on compact sets via mixed integer programming*
(`arXiv:2303.10101`).

## Scope & Verification

All mathematical definitions, remarks, lemmas, propositions, theorems, and corollaries in Sections 1–3 of `sn-article.tex` are formalized inside `namespace Papers.arxiv_2303_10101` and proved under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Section 3.2 convergence repairs**: Under the literal pointwise control-function definition (`sn-article.tex:363-372`), Theorems `thm:lower_convergence` and `thm:upper_convergence` fail when $g_{c, p}(\varepsilon)$ does not vanish uniformly in $p$ or $c$ as $\varepsilon \to 0^+$. Both counterexamples and the sharp equicontinuity-at-$0$ repairs — which hold automatically for the paper's canonical local control family and global Lipschitz control families — are proved and documented in `## Formalization Notes`.
- **Numerical benchmarks**: Section 4 (`sec:comp_results`, Gurobi solver timings, heatmaps, and Table 1) and Section 5 (`sec:outlook`) consist of numerical illustrations and future research directions rather than mathematical theorems and are outside the formal proof scope.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2303_10101/Defs.lean` | Section 1 | `multisetConfig`, `genPotential`, `genPolarization`, `genMaxPolarization`, `one_le_genMaxPolarization_iff_ballCoveringExists`, `IsRadialKernel`, `isRadialKernel_gaussian`, `exists_laplace_gaussian_of_isCompletelyMonotone`, `isRadialKernel_of_isCompletelyMonotone`, `potential`, `polarization`, `maxPolarization`, `darkestPoints`, `IsLocalOptimal`, `exists_mem_darkestPoints`, `isCompact_convexHull_darkestPoints`, `polarization_eq_of_not_isBounded`, `maxPolarization_eq_of_not_isBounded`, `darkestPoints_ball_singleton_zero_eq_empty` |
| `Papers/arxiv_2303_10101/DarkestPoints.lean` | Section 2 | `subset_convexHull_darkestPoints_of_isLocalOptimal` (`thm:necessary_condition`), `polarization_erase_add_lt` & `not_subset_convexHull_darkestPoints_erase_add` (`prop:unstable`), `unique_completion_subset_convexHull_darkestPoints` (Corollary), `shadowSet`, `potential_lt_of_mem_shadowSet` & `notMem_darkestPoints_of_shadowSet_inter` (`lem:shadow`), `mem_interior_convexHull_or_frontier_of_mem_darkestPoints` & `darkestPoints_inter_frontier_nonempty_of_isLocalOptimal` (`thm:darkest:points`) |
| `Papers/arxiv_2303_10101/ControlFunctions.lean` | Section 3.1 (preliminaries) | `sipFeasible`, `isGreatest_maxPolarization`, `isGreatest_sip` (`\eqref{prob:original}`), `IsControlFamily`, `isControlFamily_lipschitz`, `canonicalControlHat`, `canonicalControl`, `isControlFamily_canonicalControl`, `continuous_canonicalControl`, `tendsto_sSup_canonicalControl_zero`, `IsEpsNet` (via `Metric.IsEpsNet`), `IsOrderEpsNet` (`def:k_order_eps_net`), `exists_isEpsNet`, `exists_isOrderEpsNet` |
| `Papers/arxiv_2303_10101/Hierarchy.lean` | Section 3.1 (main) | `configOfWeights`, `mipLowerFeasible`/`mipLowerVal`, `mipLowerInterFeasible`/`mipLowerInterVal`, `mipUpperInterFeasible`/`mipUpperInterVal`, `mipUpperFeasible`/`mipUpperVal`, binary variants, `lemma_lower_bound`, `lemma_upper_bound`, `isGreatest_mip*`, `mip_hierarchy` (`thm:hierarchy`), `mipLowerBinaryVal_le_mipLowerVal`, `lemma_upper_bound_binary`, `mipUpperInterVal_le_mipUpperBinaryVal` (`prob:binary`) |
| `Papers/arxiv_2303_10101/Convergence.lean` | Section 3.2 | `UniformControlAtZeroInP`, `UniformControlAtZeroInC`, `UniformControlAtZero`, `uniformControlAtZero_lipschitz`, `uniformControlAtZero_canonicalControl`, `thm_lower_convergence`, `tendsto_mipLowerVal`, `thm_lower_convergence_binary`, `thm_upper_convergence`, `tendsto_mipUpperVal`, `thm_upper_convergence_binary`, `tendsto_mipLowerInterVal_maxPolarization`, `tendsto_mipUpperInterVal_maxPolarization`, `tendsto_mipLowerVal_maxPolarization`, `tendsto_mipUpperVal_maxPolarization`, `tendsto_mipLowerBinaryVal_maxPolarization`, `tendsto_mipUpperBinaryVal_maxPolarization`, `tendsto_mipLowerVal_maxPolarization_canonicalControl`, `tendsto_mipLowerVal_maxPolarization_lipschitz`, `tendsto_mipUpperVal_maxPolarization_canonicalControl`, `tendsto_mipUpperVal_maxPolarization_lipschitz`, `exists_tight_mip_bounds` |
| `Papers/arxiv_2303_10101/Counterexamples.lean` | Section 3.2 & non-vacuity | `counterexample_lower_convergence`, `counterexample_upper_convergence`, `nonvacuity_main_theorems` |
| `Papers/arxiv_2303_10101.lean` | Entrypoint | Public re-export of all six modules |

## Formalization Notes

Source paper: Jan Rolfes, Robert Schüler, Marc Christian Zimmermann,
*Bounds on polarization problems on compact sets via mixed integer programming*
(`arXiv:2303.10101`, compiled source `sn-article.tex`).

### 1. Theorem `thm:lower_convergence` (`sn-article.tex:556-574`)

#### Note
The proof of Theorem `thm:lower_convergence` (`sn-article.tex:572`) asserts that for a compact set $A$ and an arbitrary family of control functions $g_{c,p}$ (as defined in Section 3.1, `sn-article.tex:363-372`), the pointwise envelope $g_c(\varepsilon) = \max_{p \in A} g_{c,p}(\varepsilon)$ is a continuous, non-decreasing function with $g_c(0) = 0$. However, the literal definition of a control-function family (`sn-article.tex:363-372`, formalized as `Papers.arxiv_2303_10101.IsControlFamily`) only requires continuity of $\varepsilon \mapsto g_{c,p}(\varepsilon)$ for each fixed pair $(c, p)$ individually, with no continuity or equicontinuity requirement in $p$.

Without equicontinuity at $\varepsilon = 0$ in $p$, an accumulation point of optimal solutions of `\eqref{prob:lower_bound}` along $\varepsilon_k$-nets $\Gamma_k$ with $\varepsilon_k \to 0^+$ need not be optimal for `\eqref{prob:lower_bound_inter}`.

#### Counterexample (standard Lean axioms)
Formalized in `Papers.arxiv_2303_10101.counterexample_lower_convergence` (`Papers/arxiv_2303_10101/Counterexamples.lean`):
- Take $n = 1$, $A = [0, 1] \subset \mathbb{R}$, Gaussian kernel $f(t) = e^{-t^2}$, $N = 1$, and $\Lambda = \{0\} \subset \mathrm{conv}(A)$.
- Define $g_{c,p}(\varepsilon) = \varepsilon + 2 \mathbf{1}_{p \neq 0} \min(1, \varepsilon / \|p\|)$, which satisfies every axiom of `IsControlFamily` because $f$ is $1$-Lipschitz on $[0, \infty)$.
- Take $\varepsilon_k = 1 / (k + 2) \to 0^+$ and $\varepsilon_k$-nets $\Gamma_k \subseteq A$ containing $p_k = \varepsilon_k / 2$.
- For every $k$, the unique optimal solution $(x_k, y_k)$ of `\eqref{prob:lower_bound}` satisfies $-3 \le x_k \le -1$, yielding a cluster point $(\bar{x}, \bar{y})$ with $\bar{x} \le -1 < e^{-1} \le \mathrm{val}\eqref{prob:lower_bound_inter}$.

#### Adjusted formulation
Adding uniform vanishing at $0$ in $p$ for each $c \in \Lambda$ (`Papers.arxiv_2303_10101.UniformControlAtZeroInP A c g`: for all $\eta > 0$, there exists $\delta > 0$ such that $g_{c,p}(\varepsilon) \le \eta$ for all $p \in A$ and $\varepsilon \in [0, \delta]$) restores the theorem in full generality (`Papers.arxiv_2303_10101.thm_lower_convergence`, `tendsto_mipLowerVal`, and the binary variant `thm_lower_convergence_binary`). Both explicit control families constructed in the paper — the canonical control family `canonicalControl f` and global Lipschitz control families — satisfy the stronger joint condition `UniformControlAtZero A g` automatically (`uniformControlAtZero_canonicalControl`, `uniformControlAtZero_lipschitz`), so all downstream convergence results to $\mathcal{P}_f(A)$ hold verbatim for them.

### 2. Theorem `thm:upper_convergence` (`sn-article.tex:586-611`)

#### Note
Symmetrically, the proof of Theorem `thm:upper_convergence` (`sn-article.tex:595`) assumes that $g_p(\varepsilon) = \max_{c \in \mathrm{conv}(A)} g_{c,p}(\varepsilon)$ is continuous with $g_p(0) = 0$. Under the literal pointwise definition (`sn-article.tex:363-372`), $g_{c,p}$ need not vanish uniformly over $c \in \mathrm{conv}(A)$ as $\varepsilon \to 0^+$, and an accumulation point of optimal solutions of `\eqref{prob:upper_bound}` along $\varepsilon_k$-nets $\Lambda_k$ of $\mathrm{conv}(A)$ can fail even to be feasible for `\eqref{prob:upper_bound_inter}`.

#### Counterexample (standard Lean axioms)
Formalized in `Papers.arxiv_2303_10101.counterexample_upper_convergence` (`Papers/arxiv_2303_10101/Counterexamples.lean`):
- Take $n = 1$, $A = [0, 1] \subset \mathbb{R}$, $f(t) = e^{-t^2}$, $N = 1$, and the $1$-net $\Gamma = \{0, 1\}$ of $A$.
- Define $g_{c,p}(\varepsilon) = \varepsilon + 2 \mathbf{1}_{c \neq 0} \min(1, \varepsilon / \|c\|)$, which satisfies `IsControlFamily`.
- Take $\varepsilon_k = 1 / (k + 2) \to 0^+$ and $\varepsilon_k$-nets $\Lambda_k \subseteq \mathrm{conv}(A)$ containing $c_k = \varepsilon_k / 2$.
- For every $k$, optimal solutions $(x_k, y_k)$ of `\eqref{prob:upper_bound}` satisfy $2 \le x_k \le 4$, yielding a tuple cluster point $(\bar{x}, \bar{\omega})$ with $\mathrm{val}\eqref{prob:upper_bound_inter} \le 1 < 2 \le \bar{x}$ that is infeasible for `\eqref{prob:upper_bound_inter}`.

#### Adjusted formulation
Adding uniform vanishing at $0$ in $c$ for each $p \in \Gamma$ (`Papers.arxiv_2303_10101.UniformControlAtZeroInC A p g`: for all $\eta > 0$, there exists $\delta > 0$ such that $g_{c,p}(\varepsilon) \le \eta$ for all $c \in \mathrm{conv}(A)$ and $\varepsilon \in [0, \delta]$) restores Theorem `thm:upper_convergence` (`Papers.arxiv_2303_10101.thm_upper_convergence`, `tendsto_mipUpperVal`, and the binary variant `thm_upper_convergence_binary`), as well as all downstream full-convergence theorems to $\mathcal{P}_f(A)$. Again, this hypothesis holds automatically for `canonicalControl f` and Lipschitz control families.

## Source & Attribution

- **Title**: *Bounds on polarization problems on compact sets via mixed integer programming*
- **Author(s)**: Jan Rolfes, Robert Schüler, Marc Christian Zimmermann
- **Copyright**: Copyright © 2023 Jan Rolfes, Robert Schüler, Marc Christian Zimmermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10101 (`arXiv:2303.10101`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
