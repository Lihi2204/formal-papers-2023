# Data-Driven Distributionally Robust Optimization over Time (`arXiv:2304.05377v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, ambiguity sets, dual reformulations, online robust optimization algorithm, asymptotic convergence guarantees, dynamic regret bounds, and optimization application models from *Data-driven Distributionally Robust Optimization over Time* (`arXiv:2304.05377v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Kevin-Martin Aigner, Andreas Bärmann, Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, and Sebastian Tschuppik, *Data-driven Distributionally Robust Optimization over Time* (`arXiv:2304.05377v1`, staged source date `2023-04-11`, `CC BY 4.0`). All line references refer to the compiled LaTeX source under the source archive (ending at `\end{document}` in `main.tex:318`).

---

### 1. Note 1: Confidence-Interval Gaussian Tail Factor $\sqrt{6\delta}$

- **Source locations (`arXiv:2304.05377v1`)**:
  - `extension.tex:142-166` (Lemma 6.5)
  - `extension.tex:174-220` (Lemma 6.6, Lemma 6.7)
  - `dro_via_online_learning.tex:383-428` (Lemma 3.3, item 1)
  - `extension.tex:444-493` (Theorem 6.11, item 1)
- **Preprint statement and proof**: For $\delta \in (0, 1)$ and $\delta_t := \frac{6\delta}{\pi^2 t^2}$, Lemma 6.5 states $z_{\delta_t / 2}^2 \le 4\log(\pi t)$. The proof writes $1 - \frac{\delta_t}{2} \le e^{-\frac{1}{2} z_{\delta_t/2}^2}$ (`extension.tex:153`) and hence $z_{\delta_t/2}^2 \le 2\log\!\left(\frac{\pi^2 t^2}{\pi^2 t^2 - 3\delta}\right) \le 4\log(\pi t)$ using $\pi^2 t^2 - 3\delta \ge 1$.
- **Note**: For the upper $(1 - \frac{\delta_t}{2})$-quantile $z_{\delta_t/2}$ of $\mathcal{N}(0, 1)$, it is the upper tail probability $\frac{\delta_t}{2} = 1 - \Phi(z_{\delta_t/2})$ (rather than $1 - \frac{\delta_t}{2}$) that satisfies the Gaussian Chernoff bound $\frac{\delta_t}{2} \le \frac{1}{2} e^{-z_{\delta_t/2}^2 / 2}$, yielding the sharp bound
  $$z_{\delta_t / 2}^2 \le 2\log\frac{1}{\delta_t} = 2\log\frac{\pi^2 t^2}{6\delta} = 4\log\frac{\pi t}{\sqrt{6\delta}}.$$
  Omitting the $\sqrt{6\delta}$ denominator fails whenever $\delta$ is sufficiently small; this discrepancy propagates to the interval diameter bound (Lemma 6.7), consecutive-step bound (Lemma 6.6), and cumulative path-length bounds (Lemma 3.3(1), Theorem 6.11(1)).
- **Amended Lean theorems** (`PathLengths.lean`, `OnlineRegretBounds.lean`):
  - `lemma_bounded_tail_gaussian`: $z_{\delta_t/2}^2 \le 4 \log(\pi t / \sqrt{6\delta})$ for all $\delta \in (0, 1)$ and $t \ge 1$.
  - `lemma_shrinking_interval` and `sSup_l2Norm_ciAmbiguitySet_le`: $\ell_2$ diameter $\le \sqrt{4|\mathcal{S}|\log(\pi t / \sqrt{6\delta}) / t}$.
  - `lemma_shrinking_difference_ci` and `lemma_shrinking_difference_ci_seq`: step-difference bounds with $\log(\pi (t-1) / \sqrt{6\delta})$.
  - `lemma_all_path_lengths_ci`, `thm_path_length_bounds_ci`, `thm_path_length_bounds_ci_infinite`, and unconditional empirical-sequence counterparts `lemma_all_path_lengths_ci_seq`, `thm_path_length_bounds_ci_seq`, `thm_path_length_bounds_ci_seq_infinite`: cumulative bounds $h(T) = \mathrm{ciPathBound}(S, \delta, T) = 8|\mathcal{S}|\log(\pi T / \sqrt{6\delta})(2 + \log T)$ and $h'(T) = \mathrm{ciLinearPathBound}(S, \delta, T) = 8\sqrt{|\mathcal{S}| T \log(\pi T / \sqrt{6\delta})}$, preserving the $\mathcal{O}(\log^2 T / T)$ regret convergence rate (`ciPathBound_div_tendsto_zero`).
- **Lean counterexamples** (`PathLengths.lean`):
  - `erratum_bounded_tail_gaussian_counterexample`: exhibits $\delta = 1/1000 \in (0, 1)$ and $t = 1$ with $4\log(\pi \cdot 1) < z_{\delta_1/2}^2$.
  - `erratum_shrinking_interval_counterexample`: on $\mathcal{S} = \mathrm{Fin}\,2$, $\hat{p} = (1/2, 1/2)$, $\delta = e^{-60}$, and $t = 25$, exhibits $x = (1, 0), y = (0, 1) \in \mathcal{P}_{25}$ with $\|x - y\|_2 = \sqrt{2} > \sqrt{4|\mathcal{S}|\log(\pi t)/t}$.
  - `erratum_ci_path_lengths_counterexample`: constructs an i.i.d. uniform binary process on $\mathbb{N} \to \mathrm{Fin}\,2$ with $p^* = (1/2, 1/2)$ and $\delta = e^{-4060}$, verifies all per-round and uniform containment guarantees on $t \le 2000$ with probability $1$, and refutes the un-repaired Lemma 6.6, Lemma 3.3(1), and Theorem 6.11(1) at $t = 101$ and $T = 2000$.

---

### 2. Note 2: Kernel Spectral Factor $\sqrt{\lambda}$ vs. $\lambda$

- **Source locations (`arXiv:2304.05377v1`)**:
  - `extension.tex:264-301` (Lemma 6.9)
  - `dro_via_online_learning.tex:393-396,429-447` (Lemma 3.3, item 2)
  - `extension.tex:459-463,494-511` (Theorem 6.11, item 2)
- **Preprint statement and proof**: For a positive-definite kernel matrix $M \succ 0$ with minimum eigenvalue $\lambda > 0$ and diagonal bound $M_{ss} \le C$, `extension.tex:293` writes $\sqrt{x^\top M x} \ge \lambda \|x\|_2$, obtaining factors $1/\lambda$ in Lemma 6.9 and $h'(T)$, and $1/\lambda^2$ in $h(T)$.
- **Note**: By Rayleigh's inequality for symmetric positive-definite matrices, $x^\top M x \ge \lambda \|x\|_2^2$, so taking square roots yields
  $$\|x\|_M = \sqrt{x^\top M x} \ge \sqrt{\lambda}\,\|x\|_2.$$
  Therefore $\|x - y\|_2 \le \|x - y\|_M / \sqrt{\lambda}$, giving $1/\sqrt{\lambda}$ in the consecutive-step and linear path-length bounds and $1/\lambda$ in the quadratic path-length bound. Whenever $\lambda > 1$, the stated $1/\lambda$ and $1/\lambda^2$ bounds are strictly too small. (In addition, for the empirical-center sequence `kernelAmbiguitySetSeq` with moving empirical centers $\hat{p}_{t-1}, \hat{p}_t$, deterministic triangle inequality gives an additional center-drift term $2\sqrt{C}/(t\sqrt{\lambda})$ in the individual step bound at $t \ge 3$, which still integrates within the repaired cumulative `kernelPathBound` and `kernelLinearPathBound`.)
- **Amended Lean theorems** (`DualReformulations.lean`, `PathLengthsKernel.lean`):
  - `minEigenvalue_mul_l2Norm_sq_le_kernelNormSq` and `sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm`: exact Rayleigh lower bounds $\|x\|_M^2 \ge \lambda \|x\|_2^2$ and $\|x\|_M \ge \sqrt{\lambda}\|x\|_2$ stated on `Matrix.IsHermitian.minEigenvalue`.
  - `lemma_kernel_shrinking_difference_det` and `lemma_kernel_shrinking_difference`: repaired consecutive-step bounds with $1/\sqrt{\lambda}$.
  - `lemma_all_path_lengths_kernel`, `thm_path_length_bounds_kernel`, `thm_path_length_bounds_kernel_infinite`, `thm_path_length_bounds_kernel_iid`: cumulative bounds
    $$h(T) = \frac{1}{2}\left(2 + \frac{4\sqrt{C}}{\sqrt{\lambda}}\right)^2 + \frac{32 C}{\lambda}\log\!\left(\frac{\pi T}{\sqrt{6\delta}}\right)(1 + \log T), \qquad h'(T) = \frac{16\sqrt{C}}{\sqrt{\lambda}}\sqrt{T\log\!\left(\frac{\pi T}{\sqrt{6\delta}}\right)},$$
    satisfying $h(T)/T \to 0$ (`kernelPathBound_div_tendsto_zero`).
- **Lean counterexample** (`PathLengthsKernel.lean`):
  - `erratum_kernel_path_lengths_counterexample`: takes $M = 10000 \cdot I_2$ on $\mathrm{Fin}\,2$ ($\lambda = C = 10000$) with an i.i.d. uniform binary process and $\delta = 1/2$, certifies uniform containment with probability $\ge 1 - \delta$, and disproves all three $\lambda$-denominator bounds (Lemma 6.9 (`extension.tex:269`) at $t = 10$, and Lemma 3.3(2) / Theorem 6.11(2) at $T = 10$) on every sample path (failure event probability $0 < 1 - \delta$).

---

### 3. Note 3: $\ell_2$-Norm Consecutive-Step Triangle Factor ($8$ vs. $4$ for $t \ge 2$)

- **Source locations (`arXiv:2304.05377v1`)**:
  - `extension.tex:227-262` (Lemma 6.8)
  - `dro_via_online_learning.tex:450-464` (Lemma 3.3, item 3)
  - `extension.tex:513-530` (Theorem 6.11, item 3)
- **Preprint statement and proof**: For $\ell_2$-norm ambiguity sets $\mathcal{P}_t = \{p \in \mathcal{P}_0 \mid \|p - \hat{p}_t\|_2 \le \varepsilon_t\}$ with $\varepsilon_t = \sqrt{2|\mathcal{S}|\log(2/\delta_t)/t}$, `extension.tex:247-257` bounds $\|x - y\|_2 \le \|x - p^*\|_2 + \|p^* - y\|_2 \le 2\varepsilon_{t-1} = 4\sqrt{|\mathcal{S}|\log(\pi(t-1)/\sqrt{3\delta})/(t-1)}$ for $x \in \mathcal{P}_{t-1}$, $y \in \mathcal{P}_t$ ($t \ge 2$), assuming $p^* \in \mathcal{P}_{t-1} \cap \mathcal{P}_t$.
- **Note**: At $t = 1$ ($x \in \mathcal{P}_0$, $y \in \mathcal{P}_1$), the stated bound $4\sqrt{|\mathcal{S}|\log(\pi/\sqrt{3\delta})}$ holds unconditionally because $\|x - y\|_2 \le \sqrt{2}$ on $\mathcal{P}_0$. However, for $t \ge 2$, knowing $x, p^* \in \mathcal{P}_{t-1}$ only bounds $\|x - p^*\|_2 \le \|x - \hat{p}_{t-1}\|_2 + \|\hat{p}_{t-1} - p^*\|_2 \le 2\varepsilon_{t-1}$ (ball diameter, not radius), and similarly $\|p^* - y\|_2 \le 2\varepsilon_t \le 2\varepsilon_{t-1}$ for $t \ge 3$. Thus the triangle-inequality estimate through $p^*$ yields $4\varepsilon_{t-1} = 8\sqrt{|\mathcal{S}|\log(\pi(t-1)/\sqrt{3\delta})/(t-1)}$ (factor $8$ rather than $4$) for $t \ge 2$. For the empirical-center sequence `l2AmbiguitySetSeq`, bounding $\|\hat{p}_{t-1} - \hat{p}_t\|_2 \le \sqrt{2}/t$ gives the tighter deterministic step bound $4\sqrt{|\mathcal{S}|\log(\pi(t-1)/\sqrt{3\delta})/(t-1)} + \sqrt{2}/t$.
- **Important remark on cumulative bounds**: In Lemma 3.3(3) and Theorem 6.11(3), the cumulative formulas $h(T) = 8|\mathcal{S}|\log(\pi T/\sqrt{3\delta})(2 + \log T)$ and $h'(T) = 8\sqrt{|\mathcal{S}| T \log(\pi T / \sqrt{3\delta})}$ **remain valid verbatim** (`lemma_all_path_lengths_l2`, `thm_path_length_bounds_l2`, `thm_path_length_bounds_l2_infinite`).
- **Amended Lean theorems** (`PathLengthsL2.lean`):
  - `lemma_l2_shrinking_difference`: retains the exact compiled constant $4$ at $t = 1$ and proves the repaired factor-$8$ consecutive-step bound for $t \ge 2$ on general center sequences.
  - `lemma_l2_shrinking_difference_seq`: retains constant $4$ at $t = 1$ and proves the sharp deterministic $+ \sqrt{2} / t$ consecutive-step bound for $t \ge 2$ on `l2AmbiguitySetSeq`.
- **Lean counterexample** (`PathLengthsL2.lean`):
  - `erratum_l2_shrinking_difference_counterexample`: constructs an i.i.d. uniform binary stream on $\mathbb{N} \to \mathrm{Fin}\,2$ with $p^* = (1/2, 1/2)$ and $\delta = 1/2$, certifies all per-round and uniform containment guarantees, and proves via Chebyshev's inequality on $\hat{p}_{999}$ that the factor-$4$ step bound at $t = 1000$ holds with probability at most $100/3996 < 1/2 = 1 - \delta$.

---

### 4. Note 4: Uniform Boundedness in Theorem 2.2 and Asymptotic Confidence-Interval Guarantees

- **Source locations (`arXiv:2304.05377v1`)**:
  - `data_driven_dro_v2.tex:331-337` and `extension.tex:95` (Theorem 2.2)
  - `data_driven_dro_v2.tex:124-144` (Section 2.2, Eq. (1))
- **Preprint statement and proof**:
  - Theorem 2.2 (`data_driven_dro_v2.tex:331-337`) states asymptotic consistency assuming only compactness of the feasible set $\mathcal{X}$, while the proof (`extension.tex:95`) explicitly assumes uniform boundedness $|f(x, s)| \le G$.
  - Section 2.2 (`data_driven_dro_v2.tex:124-144`) introduces Fitzpatrick–Scott multinomial confidence intervals (Eq. (1)), which carry an asymptotic ($t \to \infty$) rather than exact finite-sample containment guarantee at level $1 - \delta_t$ (`data_driven_dro_v2.tex:142`).
- **Note**:
  - In Lean 4's totalized $\mathbb{R}$-valued `sInf`, an empty or unbounded-below objective image would evaluate `soOptVal` and `droOptVal` to `0`, and the Cauchy–Schwarz estimate (`abs_expectedObj_sub_expectedObj_le`) requires a finite uniform bound $G$ on $\mathcal{X} \times \mathcal{S}$. `Convergence.lean` therefore equips `thm_asymp_consis` (and its shifted and family-specific variants `thm_asymp_consis_shift`, `thm_asymp_consis_l2`, `thm_asymp_consis_kernel`, `thm_asymp_consis_ci`) with explicit hypotheses `(hX_ne : X.Nonempty)` and `(hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)`, and also proves `exists_uniform_bound_of_isCompact` and `thm_asymp_consis_of_isCompact` deriving uniform boundedness from compactness of $\mathcal{X}$ and continuity of $x \mapsto f(x, s)$ on $\mathcal{X}$. Similarly, `thm_finite_guaran` guards `droOptVal`'s `sInf` via explicit `IsMinOn` attainment.
  - Because Eq. (1) only holds asymptotically, `AmbiguitySets.lean` does not assert an unproved finite-sample containment lemma for `ciAmbiguitySetSeq`. General-center confidence-interval theorems parameterize explicitly over per-round containment (`lemma_shrinking_difference_ci`, `thm_path_length_bounds_ci`, `thm_asymp_consis_ci`, `thm_soln_conv_ci`, `th_regret_bound_ci`, `thm_regret_conv_ci`), while `OnlineRegretBounds.lean` proves all empirical-sequence guarantees for `ciAmbiguitySetSeq` **unconditionally** (`lemma_shrinking_difference_ci_seq`, `thm_path_length_bounds_ci_seq`, `th_regret_bound_ci_seq`, `th_regret_bound3_ci_seq`, `thm_regret_conv_ci_seq`, `lem_conv_of_distr_ci_seq`, `thm_asymp_consis_ci_seq`, `thm_soln_conv_ci_seq`, `thm_soln_conv_shift_ci_seq`).

## Source & Attribution

- **Title**: *Data-driven Distributionally Robust Optimization over Time*
- **Author(s)**: Kevin-Martin Aigner, Andreas Bärmann, Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian Tschuppik
- **Copyright**: Copyright © 2023 Kevin-Martin Aigner, Andreas Bärmann, Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian Tschuppik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.05377 (`arXiv:2304.05377v1`, `arXiv:2304.05377`); arXiv math.OC (2023), staged source date `2023-04-11`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled-source coverage**: Formalizes every mathematical definition, problem formulation, algorithmic specification, theorem, lemma, and corollary in the compiled LaTeX source (the source archive, ending at `\end{document}` in `main.tex:318`), including finite-sample guarantees, dual reformulations via LP duality and Sion's minimax theorem, almost-sure consistency and optimal-solution convergence (in both unshifted `P t ω` and Algorithm 1 shifted `P (t - 1) ω` forms), online projected gradient ascent (Algorithm 2), dynamic regret bounds (Theorem 3.1, Theorem 6.10, Corollary 3.2) instantiated across all three ambiguity-set families (both under general per-round containment for `ciAmbiguitySet` and unconditionally for the empirical sequence `ciAmbiguitySetSeq`), and the problem classes of Section 4 (MIP/MIQP, network design on `SimpleGraph`, and shortest-path route choice on `Digraph` / `ArrowWalk`).
- **Out of mathematical theorem scope**: Empirical benchmark tables, CPU running-time comparisons, solver telemetry (SCIP/IPOPT), and external plot PDFs referenced in Section 4 (`numerical_results.tex`) and Appendix A.3 (`extension.tex`) are computational experiments rather than mathematical theorem statements and are omitted, though concrete finite witnesses (`Fin 2`, `Fin 4`) instantiate all three application models end-to-end.
- **Discrepancies documented and regularity notes**: Three statement discrepancies in the confidence-interval, kernel, and $\ell_2$ consecutive-step bounds of Section 3.2 and Appendix A.2 (proved in amended form with explicit Lean counterexamples to the un-repaired source bounds on genuine i.i.d. probability spaces), together with the uniform-boundedness hypothesis in Theorem 2.2 and unconditional empirical-CI guarantees for Section 2.2, are documented in `## Formalization Notes`.

## Module & Source Map

| Source section / label | Description | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| §1 (Eqs. (SO), (DRO), (DRO$_t$)) | Finite simplex, `(SO)`, `(DRO)`, `(DRO_t)`, reduction to `sup` | [`Basic.lean`](Papers/arxiv_2304_05377/Basic.lean) | `probSimplex`, `soOptVal`, `droInnerVal`, `droOptVal`, `droOptVal_probSimplex_eq_sInf_sup'` |
| §2.1 (Lemma 2.1), App. A.1 (Lemma 6.3) | Confidence schedule `δ_t = 6δ/(π² t²)`, union bound, Borel–Cantelli | [`Basic.lean`](Papers/arxiv_2304_05377/Basic.lean) | `deltaSeq`, `tsum_deltaSeq_pnat`, `lemma_union_bound_finite`, `lemma_union_bound_infinite`, `lemma_borel_cantelli` |
| §2.2 (Confidence intervals, Weissman, Kirschner et al.) | Confidence-interval, $\ell_2$, and kernel ambiguity sets & containment | [`AmbiguitySets.lean`](Papers/arxiv_2304_05377/AmbiguitySets.lean) | `stdNormQuantile_sq_le`, `ciAmbiguitySet`, `ciAmbiguitySetSeq`, `l2AmbiguitySetSeq`, `l2AmbiguitySetSeq_containment`, `kernelAmbiguitySetSeq`, `kernelAmbiguitySetSeq_containment` |
| §2.3 (LP & conic duals), §2.4 (Algorithm 1) | LP dual, conic/kernel dual, `IsDroOverTimeSeq`, `Matrix.IsHermitian.minEigenvalue` | [`DualReformulations.lean`](Papers/arxiv_2304_05377/DualReformulations.lean) | `droOptVal_ciAmbiguitySet_eq_dual`, `droOptVal_kernelAmbiguitySet_eq_dual`, `droOptVal_l2AmbiguitySet_eq_dual`, `IsDroOverTimeSeq`, `sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm` |
| §2.4, App. A.1 (Lemmas 6.1, 6.2, 6.4; Theorems 2.2, 2.3) | Uniform inclusion, out-of-sample bounds, shrinkage, value & solution convergence | [`Convergence.lean`](Papers/arxiv_2304_05377/Convergence.lean) | `thm_dist_incl_l2`, `thm_dist_incl_kernel`, `thm_finite_guaran`, `lem_conv_of_distr`, `thm_asymp_consis`, `thm_soln_conv`, `exists_convergence_fin_two` |
| §3.1, App. A.2 (Algorithm 2, Theorems 3.1, 6.10, Corollary 3.2) | Online projected gradient ascent, regret bounds & convergence | [`OnlineRegret.lean`](Papers/arxiv_2304_05377/OnlineRegret.lean) | `ogdStep`, `ogdStep_boxAmbiguitySet_eq_boxSimplexProj`, `IsOnlineRobustSeq`, `th_regret_bound`, `th_regret_bound3`, `thm_regret_conv` |
| §3.2, App. A.2 (Lemmas 6.5–6.7, 3.3(1), Theorem 6.11(1)) | Repaired CI tail/diameter/path bounds + Note 1 counterexamples | [`PathLengths.lean`](Papers/arxiv_2304_05377/PathLengths.lean) | `lemma_bounded_tail_gaussian`, `lemma_shrinking_interval`, `ciPathBound`, `lemma_shrinking_difference_ci`, `thm_path_length_bounds_ci`, `erratum_*_counterexample` |
| §3.2, App. A.2 (Lemmas 6.8, 3.3(3), Theorem 6.11(3)) | Repaired $\ell_2$ step bounds, verbatim cumulative bounds + Note 3 counterexample | [`PathLengthsL2.lean`](Papers/arxiv_2304_05377/PathLengthsL2.lean) | `l2PathBound`, `l2LinearPathBound`, `lemma_l2_shrinking_difference`, `lemma_l2_shrinking_difference_seq`, `thm_path_length_bounds_l2`, `erratum_l2_shrinking_difference_counterexample` |
| §3.2, App. A.2 (Lemmas 6.9, 3.3(2), Theorem 6.11(2)) | Repaired `1/√λ` kernel step/path bounds + Note 2 counterexample | [`PathLengthsKernel.lean`](Papers/arxiv_2304_05377/PathLengthsKernel.lean) | `kernelPathBound`, `kernelLinearPathBound`, `lemma_kernel_shrinking_difference`, `thm_path_length_bounds_kernel`, `erratum_kernel_path_lengths_counterexample` |
| §2.4, §3.1–3.2 (Theorems 2.2, 2.3, 3.1, 6.10, Corollary 3.2) | End-to-end regret bounds & convergence for $\ell_2$, kernel, CI, and unconditional empirical CI (`ciAmbiguitySetSeq`) | [`OnlineRegretBounds.lean`](Papers/arxiv_2304_05377/OnlineRegretBounds.lean) | `th_regret_bound_l2`, `thm_regret_conv_l2`, `th_regret_bound_kernel`, `thm_regret_conv_kernel`, `th_regret_bound_ci`, `thm_path_length_bounds_ci_seq`, `thm_regret_conv_ci_seq`, `lem_conv_of_distr_ci_seq`, `thm_asymp_consis_ci_seq`, `thm_soln_conv_ci_seq` |
| §4.1–4.2.1 | MIQP benchmark, network design, shortest-path route choice + joint witnesses | [`Applications.lean`](Papers/arxiv_2304_05377/Applications.lean) | `miqpObj`, `NetworkDesignProblem`, `routeChoiceSet`, `pathIndicator`, `exists_miqp_witness_fin_two`, `exists_networkDesign_witness_fin_four`, `exists_routeChoice_dro_witness` |

## Summary of Formalization Notes

1. **Note 1 (Confidence-interval tail factor $\sqrt{6\delta}$)**: `extension.tex` (Lemma 6.5) drops the denominator $\sqrt{6\delta}$ from $z_{\delta_t/2}^2 \le 4\log(\pi t / \sqrt{6\delta})$, affecting Lemma 6.7, Lemma 6.6, Lemma 3.3(1), and Theorem 6.11(1). Restored in `PathLengths.lean` with three explicit Lean counterexamples.
2. **Note 2 (Kernel spectral exponent $\sqrt{\lambda}$ vs. $\lambda$ and empirical-center step drift)**: `extension.tex` (Lemma 6.9) writes $\|x\|_M \ge \lambda \|x\|_2$ rather than $\|x\|_M \ge \sqrt{\lambda}\|x\|_2$, propagating $1/\lambda$ (and $1/\lambda^2$) into Lemma 3.3(2) and Theorem 6.11(2). Restored to $1/\sqrt{\lambda}$ (and $1/\lambda$) in `PathLengthsKernel.lean`, with a counterexample on $M = 10000 I_2$.
3. **Note 3 ($\ell_2$ consecutive-step triangle factor)**: `extension.tex` (Lemma 6.8) omits a diameter factor of $2$ in $\|x - p^*\|_2 \le \varepsilon_{t-1}$, yielding factor $4$ instead of $8$ (or $+ \sqrt{2}/t$ for the empirical-center sequence `l2AmbiguitySetSeq`). Disproved on an i.i.d. uniform binary stream (`δ = 1/2`, $t = 1000$) in `PathLengthsL2.lean`; cumulative bounds `l2PathBound` and `l2LinearPathBound` hold verbatim.
4. **Note 4 (Theorem 2.2 uniform boundedness & Section 2.2 asymptotic confidence intervals)**: `Convergence.lean` requires explicit `X.Nonempty` and uniform boundedness $|f(x, s)| \le G$ in `thm_asymp_consis` (and proves `thm_asymp_consis_of_isCompact` from compactness and continuity), guarding `sInf` totalizations; `AmbiguitySets.lean` avoids claiming finite-sample containment for asymptotic Fitzpatrick–Scott confidence intervals (Eq. (1)), while `OnlineRegretBounds.lean` proves all empirical `ciAmbiguitySetSeq` bounds unconditionally.
