# Bounds on Polarization Problems on Compact Sets via Mixed Integer Programming (`arXiv:2303.10101`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Rolfes, Robert Schüler, and Marc Christian Zimmermann,
*Bounds on polarization problems on compact sets via mixed integer programming*
(`arXiv:2303.10101`).

## Scope & Verification

All mathematical definitions, remarks, lemmas, propositions, theorems, and corollaries in Sections 1–3 of `sn-article.tex` are formalized inside `namespace Papers.arxiv_2303_10101` and proved under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Section 3.2 convergence repairs**: Under the literal pointwise control-function definition (Definition 3.1, `sn-article.tex:363-372`), Theorem 3.8 (`sn-article.tex:556-560`) and Theorem 3.9 (`sn-article.tex:586-591`) fail when $g_{c, p}(\varepsilon)$ does not vanish uniformly in $p$ or $c$ as $\varepsilon \to 0^+$. Both counterexamples and the sharp equicontinuity-at-$0$ repairs — which hold automatically for the paper's canonical local control family and global Lipschitz control families — are proved and documented in `## Formalization Notes`.
- **Numerical benchmarks**: Section 4 (`sec:comp_results`, Gurobi solver timings, heatmaps, and Table 1) and Section 5 (`sec:outlook`) consist of numerical illustrations and future research directions rather than mathematical theorems and are outside the formal proof scope.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2303_10101/Defs.lean` | Section 1 | `multisetConfig`, `genPotential`, `genPolarization`, `genMaxPolarization`, `one_le_genMaxPolarization_iff_ballCoveringExists`, `IsRadialKernel`, `isRadialKernel_gaussian`, `exists_laplace_gaussian_of_isCompletelyMonotone`, `isRadialKernel_of_isCompletelyMonotone`, `potential`, `polarization`, `maxPolarization`, `darkestPoints`, `IsLocalOptimal`, `exists_mem_darkestPoints`, `isCompact_convexHull_darkestPoints`, `polarization_eq_of_not_isBounded`, `maxPolarization_eq_of_not_isBounded`, `darkestPoints_ball_singleton_zero_eq_empty` |
| `Papers/arxiv_2303_10101/DarkestPoints.lean` | Section 2 | `subset_convexHull_darkestPoints_of_isLocalOptimal` (Theorem 2.1), `polarization_erase_add_lt` & `not_subset_convexHull_darkestPoints_erase_add` (Proposition 2.2), `unique_completion_subset_convexHull_darkestPoints` (Corollary 2.3), `shadowSet`, `potential_lt_of_mem_shadowSet` & `notMem_darkestPoints_of_shadowSet_inter` (Lemma 2.4), `mem_interior_convexHull_or_frontier_of_mem_darkestPoints` & `darkestPoints_inter_frontier_nonempty_of_isLocalOptimal` (Theorem 2.5) |
| `Papers/arxiv_2303_10101/ControlFunctions.lean` | Section 3.1 (preliminaries) | `sipFeasible`, `isGreatest_maxPolarization`, `isGreatest_sip` (Eq. (3)), `IsControlFamily` (Definition 3.1), `isControlFamily_lipschitz`, `canonicalControlHat`, `canonicalControl`, `isControlFamily_canonicalControl` (Proposition 3.2), `continuous_canonicalControl`, `tendsto_sSup_canonicalControl_zero`, `IsEpsNet` (via `Metric.IsEpsNet`), `IsOrderEpsNet` (Definition 3.6), `exists_isEpsNet`, `exists_isOrderEpsNet` |
| `Papers/arxiv_2303_10101/Hierarchy.lean` | Section 3.1 (main) | `configOfWeights`, `mipLowerFeasible`/`mipLowerVal`, `mipLowerInterFeasible`/`mipLowerInterVal`, `mipUpperInterFeasible`/`mipUpperInterVal`, `mipUpperFeasible`/`mipUpperVal`, binary variants, `lemma_lower_bound` (Lemma 3.3), `lemma_upper_bound` (Lemma 3.4), `isGreatest_mip*`, `mip_hierarchy` (Theorem 3.5), `mipLowerBinaryVal_le_mipLowerVal`, `lemma_upper_bound_binary`, `mipUpperInterVal_le_mipUpperBinaryVal` (Proposition 3.7) |
| `Papers/arxiv_2303_10101/Convergence.lean` | Section 3.2 | `UniformControlAtZeroInP`, `UniformControlAtZeroInC`, `UniformControlAtZero`, `uniformControlAtZero_lipschitz`, `uniformControlAtZero_canonicalControl`, `thm_lower_convergence` (Theorem 3.8), `tendsto_mipLowerVal`, `thm_lower_convergence_binary`, `thm_upper_convergence` (Theorem 3.9), `tendsto_mipUpperVal`, `thm_upper_convergence_binary`, `tendsto_mipLowerInterVal_maxPolarization`, `tendsto_mipUpperInterVal_maxPolarization`, `tendsto_mipLowerVal_maxPolarization`, `tendsto_mipUpperVal_maxPolarization`, `tendsto_mipLowerBinaryVal_maxPolarization`, `tendsto_mipUpperBinaryVal_maxPolarization`, `tendsto_mipLowerVal_maxPolarization_canonicalControl`, `tendsto_mipLowerVal_maxPolarization_lipschitz`, `tendsto_mipUpperVal_maxPolarization_canonicalControl`, `tendsto_mipUpperVal_maxPolarization_lipschitz`, `exists_tight_mip_bounds` |
| `Papers/arxiv_2303_10101/Counterexamples.lean` | Section 3.2 & non-vacuity | `counterexample_lower_convergence`, `counterexample_upper_convergence`, `nonvacuity_main_theorems` |

## Formalization Notes

Source paper: Jan Rolfes, Robert Schüler, and Marc Christian Zimmermann,
*Bounds on polarization problems on compact sets via mixed integer programming*
(`arXiv:2303.10101`, compiled source `sn-article.tex`).

### 1. Theorem 3.8 (`sn-article.tex:556-574`)

#### Note
The proof of Theorem 3.8 (`sn-article.tex:572`) asserts that for a compact set $A$ and an arbitrary family of control functions $g_{c,p}$ (as defined in Definition 3.1, `sn-article.tex:363-372`), the pointwise envelope $g_c(\varepsilon) = \max_{p \in A} g_{c,p}(\varepsilon)$ is a continuous, non-decreasing function with $g_c(0) = 0$. However, the literal definition of a control-function family (`sn-article.tex:363-372`, formalized as `Papers.arxiv_2303_10101.IsControlFamily`) only requires continuity of $\varepsilon \mapsto g_{c,p}(\varepsilon)$ for each fixed pair $(c, p)$ individually, with no continuity or equicontinuity requirement in $p$.

Without equicontinuity at $\varepsilon = 0$ in $p$, an accumulation point of optimal solutions of the lower-bound MIP Eq. (6a) along $\varepsilon_k$-nets $\Gamma_k$ with $\varepsilon_k \to 0^+$ need not be optimal for the intermediate lower-bound program Eq. (6b).

#### Counterexample (standard Lean axioms)
Formalized in `Papers.arxiv_2303_10101.counterexample_lower_convergence` (`Papers/arxiv_2303_10101/Counterexamples.lean`):
- Take $n = 1$, $A = [0, 1] \subset \mathbb{R}$, Gaussian kernel $f(t) = e^{-t^2}$, $N = 1$, and $\Lambda = \{0\} \subset \mathrm{conv}(A)$.
- Define $g_{c,p}(\varepsilon) = \varepsilon + 2 \mathbf{1}_{p \neq 0} \min(1, \varepsilon / \|p\|)$, which satisfies every axiom of `IsControlFamily` because $f$ is $1$-Lipschitz on $[0, \infty)$.
- Take $\varepsilon_k = 1 / (k + 2) \to 0^+$ and $\varepsilon_k$-nets $\Gamma_k \subseteq A$ containing $p_k = \varepsilon_k / 2$.
- For every $k$, the unique optimal solution $(x_k, y_k)$ of Eq. (6a) satisfies $-3 \le x_k \le -1$, yielding a cluster point $(\bar{x}, \bar{y})$ with $\bar{x} \le -1 < e^{-1} \le \mathrm{val}(\text{Eq. (6b)})$.

#### Adjusted formulation
Adding uniform vanishing at $0$ in $p$ for each $c \in \Lambda$ (`Papers.arxiv_2303_10101.UniformControlAtZeroInP A c g`: for all $\eta > 0$, there exists $\delta > 0$ such that $g_{c,p}(\varepsilon) \le \eta$ for all $p \in A$ and $\varepsilon \in [0, \delta]$) restores Theorem 3.8 in full generality (`Papers.arxiv_2303_10101.thm_lower_convergence`, `tendsto_mipLowerVal`, and the binary variant `thm_lower_convergence_binary`). Both explicit control families constructed in the paper — the canonical control family `canonicalControl f` and global Lipschitz control families — satisfy the stronger joint condition `UniformControlAtZero A g` automatically (`uniformControlAtZero_canonicalControl`, `uniformControlAtZero_lipschitz`), so all downstream convergence results to $\mathcal{P}_f(A)$ hold verbatim for them.

### 2. Theorem 3.9 (`sn-article.tex:586-611`)

#### Note
Symmetrically, the proof of Theorem 3.9 (`sn-article.tex:595`) assumes that $g_p(\varepsilon) = \max_{c \in \mathrm{conv}(A)} g_{c,p}(\varepsilon)$ is continuous with $g_p(0) = 0$. Under the literal pointwise definition (`sn-article.tex:363-372`), $g_{c,p}$ need not vanish uniformly over $c \in \mathrm{conv}(A)$ as $\varepsilon \to 0^+$, and an accumulation point of optimal solutions of the upper-bound MIP Eq. (6e) along $\varepsilon_k$-nets $\Lambda_k$ of $\mathrm{conv}(A)$ can fail even to be feasible for the intermediate upper-bound program Eq. (6d).

#### Counterexample (standard Lean axioms)
Formalized in `Papers.arxiv_2303_10101.counterexample_upper_convergence` (`Papers/arxiv_2303_10101/Counterexamples.lean`):
- Take $n = 1$, $A = [0, 1] \subset \mathbb{R}$, $f(t) = e^{-t^2}$, $N = 1$, and the $1$-net $\Gamma = \{0, 1\}$ of $A$.
- Define $g_{c,p}(\varepsilon) = \varepsilon + 2 \mathbf{1}_{c \neq 0} \min(1, \varepsilon / \|c\|)$, which satisfies `IsControlFamily`.
- Take $\varepsilon_k = 1 / (k + 2) \to 0^+$ and $\varepsilon_k$-nets $\Lambda_k \subseteq \mathrm{conv}(A)$ containing $c_k = \varepsilon_k / 2$.
- For every $k$, optimal solutions $(x_k, y_k)$ of Eq. (6e) satisfy $2 \le x_k \le 4$, yielding a tuple cluster point $(\bar{x}, \bar{\omega})$ with $\mathrm{val}(\text{Eq. (6d)}) \le 1 < 2 \le \bar{x}$ that is infeasible for Eq. (6d).

#### Adjusted formulation
Adding uniform vanishing at $0$ in $c$ for each $p \in \Gamma$ (`Papers.arxiv_2303_10101.UniformControlAtZeroInC A p g`: for all $\eta > 0$, there exists $\delta > 0$ such that $g_{c,p}(\varepsilon) \le \eta$ for all $c \in \mathrm{conv}(A)$ and $\varepsilon \in [0, \delta]$) restores Theorem 3.9 (`Papers.arxiv_2303_10101.thm_upper_convergence`, `tendsto_mipUpperVal`, and the binary variant `thm_upper_convergence_binary`), as well as all downstream full-convergence theorems to $\mathcal{P}_f(A)$. Again, this hypothesis holds automatically for `canonicalControl f` and Lipschitz control families.

### 3. Domain and Totalization Clarifications (Sections 2–3.1)

- **Nonempty configurations and ambient dimension (Lemma 2.4 & Theorem 2.5, `sn-article.tex:285-314`)**: `potential_lt_of_mem_shadowSet`, `notMem_darkestPoints_of_shadowSet_inter`, `mem_interior_convexHull_or_frontier_of_mem_darkestPoints`, and `darkestPoints_inter_frontier_nonempty_of_isLocalOptimal` assume `C ≠ 0` ($N \ge 1$), since for the empty configuration $C = 0$ the potential vanishes identically (`U_f(q, 0) = 0 = U_f(p, 0)`) and every point of $A$ is darkest; additionally `darkestPoints_inter_frontier_nonempty_of_isLocalOptimal` assumes `[NeZero n]` ($n \ge 1$), since in $\mathbb{R}^0 = \{0\}$ the boundary $\partial A$ is empty.
- **Control-family quantifier (Definition 3.1, `sn-article.tex:369`)**: Item 4 literally writes "for all $p \in A$" in place of the varying point $p' \in A$; `IsControlFamily` formalizes the intended bound $|f(\|c - p\|) - f(\|c - p'\|)| \le g_{c, p}(\|p - p'\|)$ for all $p' \in A$.
- **Nonemptiness guards for `ℝ`-valued `sSup` (Theorem 3.5 & Section 3.2, `sn-article.tex:485-509`)**: Attainment and convergence statements for `mipLowerVal`, `mipUpperInterVal`, `mipUpperVal`, and their binary counterparts guard `Γ.Nonempty`, `Λ.Nonempty ∨ N = 0`, and `N ≤ Λ.card` (all automatic for $\varepsilon$-nets and $(\varepsilon, N)$-nets of nonempty sets) so that `sSup` is never evaluated on empty or unconstrained sets.


## Source & Attribution

- **Title**: *Bounds on polarization problems on compact sets via mixed integer programming*
- **Author(s)**: Jan Rolfes, Robert Schüler, Marc Christian Zimmermann
- **Copyright**: Copyright © 2023 Jan Rolfes, Robert Schüler, Marc Christian Zimmermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10101 (`arXiv:2303.10101v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
