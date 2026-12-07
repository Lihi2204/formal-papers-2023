# Quickest Change Detection with Controlled Sensing (`arXiv:2310.17223v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quickest Change Detection with Controlled Sensing* (`arXiv:2310.17223v1`), Sections 2–4 and the Appendix, together with shared sequential change-point foundations in [`PaperLib.Statistics.Sequential.LaiLowerBound`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Sequential/LaiLowerBound.lean).

All formalized theorems, amended statements, joint non-vacuity witnesses, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

All counterexamples and repairs referenced below are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`StatementDiscrepancies.lean`](Papers/arxiv_2310_17223/StatementDiscrepancies.lean), [`CrossMomentDiscrepancy.lean`](Papers/arxiv_2310_17223/CrossMomentDiscrepancy.lean), and the repaired proof modules. Citations refer to compiled `paper.tex` (`arXiv:2310.17223v1`).

### 1. Exploration-Schedule Characterization (`sampling`, `paper.tex:504-509`)

- **Compiled statement**: The prose states that $\mathcal{N} \subseteq \{w+1, w+2, \dots\}$ contains at most $q$ elements in any interval of length $w$, while equation `(sampling)` (`paper.tex:507`) states only the upper bound
  $$\sum_{i=w+1}^{w+n} \mathbb{I}\{i \in \mathcal{N}\} \le \frac{n}{w} q, \qquad \forall n \in \mathbb{N},$$
  for a positive integer $q < w$.
- **Note**: Equation `(sampling)` (and even an upper bound of at most $q$ elements per length-$w$ window) allows sparse or empty schedules such as $\mathcal{N} = \emptyset$, whereas the proof of Lemma 3 (`lem:cons`, `paper.tex:724-725`) requires every window $[n-w, n-1]$ to contain at least $q$ exploration times.
- **Counterexample**: On the 2-action, 2-hypothesis Bernoulli model `Papers.arxiv_2310_17223.unidentifiableOptModel` (satisfying all standing assumptions via `Papers.arxiv_2310_17223.unidentifiableOptModel_assumptions`), `Papers.arxiv_2310_17223.counterexample_sampling_upper_only` shows that $\mathcal{N} = \emptyset$ satisfies `SamplingUpperOnly 13 12 ∅` ($12 < 13$) while at $n = 27 = 2w + 1$ the conditional MLE error probability on the initial-action cylinder $E_0 = \{\forall j \in [1, 13],\, A^*_j = 0\}$ strictly exceeds $(|\Theta| - 1)\rho^{12}$.
- **Formalization**: Define `Papers.arxiv_2310_17223.WindowExploreSet` using the exact upper bound `(sampling)` (`paper.tex:507`) paired only with the minimal window lower bound `q ≤ (Set.Ico k (k + w) ∩ 𝒩).ncard` (`k ≥ w + 1`) required for `lem:cons` (without forcing every window to have exact cardinality `q`), instantiated by `Papers.arxiv_2310_17223.periodicExploreSet` (`periodicExploreSet_isWindowExploreSet`, `periodicExploreSet_ncard_Icc_le`), and accommodate the additive slack $q$ for arbitrarily shifted prefix windows in `Papers.arxiv_2310_17223.WindowExploreSet.ncard_Icc_le`, `Papers.arxiv_2310_17223.th_appen_ii_slack`, and `Papers.arxiv_2310_17223.th_appen_iii_slack`.

### 2. Index Range in Lemma 3 (`lem:cons`, `paper.tex:664-670`) and Lemma 4 (`lemma:LB on Exp`, `paper.tex:755-771`)

- **Compiled statement**: Lemma 3 states that
  $$\mathbb{P}_{1,A}^\theta\{\hat{\theta}_n \neq \theta \mid \mathcal{F}_{n-w-1}, A_{[1,w]}\} \le (|\Theta| - 1)\rho^q \qquad \forall n > w,$$
  (written with minor typographical slip `|\Theta-1|` in `paper.tex:667` and `X_n` inside the sum over $m$ in `paper.tex:678, 703`), and Lemma 4 similarly states its conditional drift lower bounds on $\mathrm{E}_{1,A^*}^\theta[\Lambda_{n,A^*}^{\hat{\theta}_n} \mid \mathcal{F}_{n-w-1}, A_{[1,w]}^*]$ for all $n > w$.
- **Note**: For $w < n \le 2w$, the MLE window $[n-w, n-1]$ overlaps $[1, w]$, where $A^*$ draws uniformly using $U_0, \dots, U_{w-1}$ rather than following $\mathcal{N} \subseteq \{w+1, w+2, \dots\}$. At $n = w+1$, conditioning on $A_{[1,w]}^* = (0, \dots, 0)$ leaves zero active exploration steps in $[1, w]$, and $\mathcal{F}_{n-w-1} = \mathcal{F}_0$ does not determine $A_{[1,w]}^*$ (contrary to the proof step at `paper.tex:719`, which needs $n - 2 \ge w$ and $n - w \ge w + 1$, i.e., $n \ge 2w + 1$).
- **Counterexample**: On the 3-action, 2-hypothesis Bernoulli model `Papers.arxiv_2310_17223.counterexModel` (`counterexModel_assumptions`), `Papers.arxiv_2310_17223.counterexample_lem_cons_and_lb_exp_at_w_succ` takes $w = 3$, $q = 2$, $\mathcal{N} = \text{periodicExploreSet } 3\, 2$ (satisfying both `WindowExploreSet 3 2 𝒩` and `SamplingUpperOnly 3 2 𝒩`), and $n = w + 1 = 4 \notin \mathcal{N}$, and proves that both literal Lemma 3 and literal Lemma 4 fail on $E_0 = \{\forall j \in [1, 3],\, A^*_j = 0\}$ even while both Lemma 4 lower bounds are strictly positive.
- **Formalization**: `Papers.arxiv_2310_17223.lem_cons_repaired_preRand`, `Papers.arxiv_2310_17223.lem_cons_repaired`, `Papers.arxiv_2310_17223.lem_lb_exp_repaired_mem`, and `Papers.arxiv_2310_17223.lem_lb_exp_repaired_notMem` establish the full bounds for arbitrary change-points $\nu \ge 1$ and all $n \ge \nu + 2w$, conditioning on `preRandSigma 𝓧 (n - w - 1)` and `obsFiltration 𝓧 (n - w - 2)`.

### 3. Adaptive Time-Shift Invariance in Lemma 2 (`lem:worst-case-bd`, `paper.tex:602-608`)

- **Compiled statement**: Claims that for every change-point $\nu \in \mathbb{N}$, every control policy $A \in \mathcal{A}$, and every threshold $b > 0$,
  $$\mathcal{J}_\theta(A, T_{b,A}) \le \sup_{a_1, \dots, a_w} \mathrm{E}_{1,A}^\theta[T_{b,A} \mid A_1 = a_1, \dots, A_w = a_w].$$
- **Note**: Proof step `(e)` (`paper.tex:646`) identifies the conditional distribution of $T_{b,A}^\nu - \nu + 1$ given $(A_\nu, \dots, A_{\nu+w-1}) = (a_1, \dots, a_w)$ under $\mathbb{P}_{\nu,A}^\theta$ with that of $T_{b,A}$ given $(A_1, \dots, A_w) = (a_1, \dots, a_w)$ under $\mathbb{P}_{1,A}^\theta$. This holds only when the future policy law is invariant under shifting absolute time indices by $\nu - 1$; an admissible policy $A \in \mathcal{A}$ can depend arbitrarily on the time index $n$.
- **Counterexample**: On the 2-action, 2-hypothesis Bernoulli model `Papers.arxiv_2310_17223.slowFastModel` (`slowFastModel_assumptions`) and the admissible time-varying policy `Papers.arxiv_2310_17223.switchPolicy` (choosing fast action `0` for $n < 10$ or $n \ge 40$ and slow action `1` for $10 \le n \le 39$) with $w = 1$, $b = 2$, and $\theta = 0$, `Papers.arxiv_2310_17223.counterexample_worst_case_bd` proves
  $$\sup_{a_1} \mathrm{E}_{1,A}^0[T_{2,A} \mid A_1 = a_1] \le 10 < 20 \le \mathcal{J}_0(A, T_{2,A}).$$
- **Formalization**: The uniform-in-$\nu$ and uniform-in-$\mathcal{F}_{\nu-1}$ Lorden delay upper bound (`Papers.arxiv_2310_17223.wcc_lorden_delay_upper_nonasymp`, `Papers.arxiv_2310_17223.wcc_lorden_delay_upper`) is proved directly without invoking `lem:worst-case-bd`, by applying Proposition `th:appen` (`th_appen_ii_slack`) on the shifted filtration $\mathcal{G}_k = \mathcal{F}_{m_0 + k}$ in `Papers.arxiv_2310_17223.exists_const_setLIntegral_wccStoppingTime_sub_le`.

### 4. Diagonal Second Moment (`ass:a1`, `paper.tex:276-282`) vs. Cross-Parameter `AssumpA1Cross`

- **Compiled statement**: Assumption A1 (`ass:a1`, `paper.tex:276-282`) assumes finite uniform second moments only along the diagonal $\theta = u$, i.e., $\mathrm{E}_{\theta,a}[(\log(f_a^\theta / f_a^{\theta_0}))^2] < V$, whereas Lemma 4 (`lemma:LB on Exp`), Proposition `th:appen` (`paper.tex:1007`), and Theorem 2 (`th:aub`) require integrable cross-means $B_a(\theta, u)$ and bounded conditional second moments for adaptive increments $\Lambda_{n,A^*}^{\hat{\theta}_n}$ where the windowed MLE $\hat{\theta}_n$ may differ from $\theta$.
- **Note**: On countable or continuous observation spaces, diagonal `AssumpA1` together with `SupportEquiv`, `AssumpA2`, and `AssumpA3` does not ensure that cross-parameter ratios $\log(f_a^u / f_a^{\theta_0})$ ($u \neq \theta$) belong to $L^1(f_a^\theta\, d\lambda)$ or $L^2(f_a^\theta\, d\lambda)$. (Strict positivity `0 < maxBhatCoeff M` depends only on `SupportEquiv`, proved directly via `Papers.arxiv_2310_17223.maxBhatCoeff_pos`.)
- **Counterexample**: On the 2-action, 2-hypothesis countable model `Papers.arxiv_2310_17223.crossMomentCounterexModel` (`crossMomentCounterexModel_assumptions`), `Papers.arxiv_2310_17223.counterexample_assumpA1_without_cross` proves `SupportEquiv`, diagonal `AssumpA1`, `AssumpA2`, and `AssumpA3` all hold, yet `AssumpA1Cross` fails, $\log(f_0^1 / f_0^{\theta_0}) \notin L^1(f_0^0\, d\lambda)$, and for $w = 2$, $q = 1$, $\mathcal{N} = \text{periodicExploreSet } 2\, 1$, $n = 5$ ($1 + 2w \le 5$, $5 \notin \mathcal{N}$), the adaptive LLR increment $\omega \mapsto \Lambda_{5, A^*}^{\hat{\theta}_5}(\omega)$ is neither $P_{1, A^*}^0$-integrable nor in $L^2(P_{1, A^*}^0)$.
- **Formalization**: `Papers.arxiv_2310_17223.AssumpA1Cross` makes this tacit cross-parameter uniform $L^2$ regularity explicit where needed (`lem_lb_exp_repaired_mem`, `lem_lb_exp_repaired_notMem`, `th_aub_nonasymp`, `th_aub`, `wcc_lorden_delay_upper_nonasymp`, `wcc_lorden_delay_upper`, `wcc_asymptotic_optimality`), while `th_LB_proc`, `th_LB`, `lem1`, `lem_cons_repaired`, and `maxBhatCoeff_pos` do not require it.

## Source & Attribution

- **Title**: *Quickest Change Detection with Controlled Sensing*
- **Author(s)**: Venugopal V. Veeravalli, Georgios Fellouris, George V. Moustakides
- **Copyright**: Copyright © 2023 Venugopal V. Veeravalli, Georgios Fellouris, George V. Moustakides (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.17223 (`arXiv:2310.17223v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Formalized scope**: All mathematical definitions, assumptions, lemmas, propositions, theorems, and corollaries in Sections 2–4 and the Appendix of `paper.tex` (`arXiv:2310.17223v1`) are formalized. Section 1 (`Introduction`) is motivational prose, Section 5 (`Simulations`, Figure 1) presents numerical Monte Carlo plots, and Section 6 (`Conclusions`) outlines open directions; none of those prose/simulation sections contain formal mathematical claims.
- **Explicit regularity hypotheses**: The formalization surfaces three regularity conditions used implicitly in `paper.tex`:
  1. `DensityModel.SupportEquiv`: common positive support across $f_a^{\theta_0}$ and $f_a^\theta$ ($\theta \in \Theta, a \in \mathbb{A}$) so log-likelihood ratios do not evaluate $\log 0$.
  2. `AssumpA1Cross`: a uniform bound $\int (\log (f_a^u / f_a^{\theta_0}))^2 f_a^\theta\, d\lambda < V$ across pairs $(\theta, u)$, extending diagonal Assumption A1 (`AssumpA1`) so adaptive increments $\Lambda_{n, A^*}^{\hat{\theta}_n}$ satisfy the conditional $L^1$ and $L^2$ bounds required by Lemma 4 and Proposition `th:appen` (proved necessary on infinite observation spaces in `CrossMomentDiscrepancy.lean`).
  3. `[Nontrivial Θ]`: at least two post-change parameter hypotheses ($|\Theta| \ge 2$), tacitly assumed by $|\Theta| - 1$ and $\max_{\theta' \ne \theta}$.
- **Statement discrepancies and repairs**: Four literal statement/assumption discrepancies in `paper.tex` (`sampling`, the index condition $n > w$ in `lem:cons` / `lemma:LB on Exp`, `lem:worst-case-bd` for arbitrary time-varying policies, and diagonal `ass:a1` without cross-parameter $L^2$ regularity) are refuted by formal counterexamples in `StatementDiscrepancies.lean` and `CrossMomentDiscrepancy.lean` and detailed in [Formalization Notes](#formalization-notes). The sharp amended versions (`WindowExploreSet` using the exact `(sampling)` upper bound plus minimal window lower bound, index range $\nu + 2w \le n$, and direct shifted-filtration bounds bypassing `lem:worst-case-bd`) are proved in full and yield the headline asymptotic optimality corollary `wcc_asymptotic_optimality`.

## Module Map

| Module | Contents | Source section |
|:--- |:--- |:--- |
| `PaperLib.Statistics.Sequential.LaiLowerBound` | Conditional Lebesgue expectations (`condLExp`), conditional Doob maximal inequalities, `lordenDelay`, `lai_lorden_delay_lower_bound` | Shared sequential change-point foundations |
| `Papers.arxiv_2310_17223.AppendixIdentity` | `delayedPartialSum`, `delayedHittingTime`, deterministic Lorden overshoot integral inequality | Appendix (setup) |
| `Papers.arxiv_2310_17223.ControlledSensingBasis` | `PathSpace`, `obs`, `randVar`, `obsFiltration`, `windowSigma`, `ControlPolicy` | Section 2 (`sec:prob_form`) |
| `Papers.arxiv_2310_17223.ControlledSensingModel` | `DensityModel`, `Pinf`, `Ppost`, transition laws, filtration agreement, Radon–Nikodym likelihood ratio | Sections 2–3 |
| `Papers.arxiv_2310_17223.ProblemFormulation` | `inProcClass`, `lordenCost`, `optDelay`, KL divergences, `AssumpA1`–`AssumpA3`, `AssumpA1Cross`, Bhattacharyya coefficients, `multichannelBernoulliWitness` | Section 2 (`sec:prob_form`) |
| `Papers.arxiv_2310_17223.UniversalLowerBound` | `llrStep`, `llrPartialSum`, conditional Doob tail bound, `th_LB_proc`, `th_LB` | Section 3 (`sec:ULB`) |
| `Papers.arxiv_2310_17223.Appendix` | `th_appen_i`, `th_appen_ii_slack`, `th_appen_ii`, `th_appen_iii_slack`, `th_appen_iii` | Appendix (`th:appen`) |
| `Papers.arxiv_2310_17223.WindowedPolicy` | `windowLogLik`, `mleθ`, `WindowExploreSet`, `periodicExploreSet`, `wccPolicy` | Section 4 (`eq:ML`, `sampling`, `eq:Anstar`) |
| `Papers.arxiv_2310_17223.WindowedCuSum` | `wccStat`, `wccStoppingTime`, MTFA lower bound `lem1` | Section 4 (`eq:CuSum_stat`, `eq:Tba`, `lem1`) |
| `Papers.arxiv_2310_17223.WindowedConsistency` | Repaired conditional MLE error bounds `lem_cons_repaired_preRand`, `lem_cons_repaired` ($\nu + 2w \le n$) | Section 4 (`lem:cons`) |
| `Papers.arxiv_2310_17223.WindowedDriftBounds` | Conditional moment bounds and repaired drift bounds `lem_lb_exp_repaired_mem`, `lem_lb_exp_repaired_notMem`, `lem_lb_exp_pos_of_large_q` | Section 4 (`lemma:LB on Exp`) |
| `Papers.arxiv_2310_17223.WindowedChernoffCuSum` | `initActionEvent`, `th_aub_nonasymp`, `th_aub`, `wcc_lorden_delay_upper`, `wcc_asymptotic_optimality`, `exists_joint_wcc_asymptotic_witness` | Section 4 (`th:aub`, `Corollary`) |
| `Papers.arxiv_2310_17223.StatementDiscrepancies` | Concrete counterexamples to literal `sampling`, `lem:cons`/`lemma:LB on Exp` at $n = w + 1$, and `lem:worst-case-bd` | `## Formalization Notes` §§1–3 |
| `Papers.arxiv_2310_17223.CrossMomentDiscrepancy` | Countable counterexample `crossMomentCounterexModel` showing diagonal `AssumpA1` fails `AssumpA1Cross` and adaptive $L^1$/$L^2$ bounds | `## Formalization Notes` §4 |

## Key Formalized Results

- **Standing assumptions & Remark 1 (`rem:a3`)**: `Papers.arxiv_2310_17223.exists_joint_assumptions_multichannel` jointly inhabits `SupportEquiv`, `AssumpA1Cross`, `AssumpA1`, `AssumpA2`, and `AssumpA3` on the 3-channel Bernoulli model `multichannelBernoulliWitness`, while disproving the naive stronger version of Assumption A3 (`∀ θ ≠ θ' ∀ a, 0 < klPost M θ θ' a`).
- **Universal lower bound (`th:LB`, `paper.tex:345-348`)**: `Papers.arxiv_2310_17223.th_LB_proc` and `Papers.arxiv_2310_17223.th_LB`.
- **Appendix delayed hitting-time proposition (`th:appen`, `paper.tex:997-1034`)**: `Papers.arxiv_2310_17223.th_appen_i`, `Papers.arxiv_2310_17223.th_appen_ii_slack`, `Papers.arxiv_2310_17223.th_appen_iii_slack`, `Papers.arxiv_2310_17223.th_appen_iii`.
- **WCC false-alarm bound (`lem1`, `paper.tex:553-556`)**: `Papers.arxiv_2310_17223.lem1`.
- **Repaired MLE consistency & drift bounds (`lem:cons`, `lemma:LB on Exp`)**: `Papers.arxiv_2310_17223.lem_cons_repaired`, `Papers.arxiv_2310_17223.lem_lb_exp_repaired_mem`, `Papers.arxiv_2310_17223.lem_lb_exp_repaired_notMem`, `Papers.arxiv_2310_17223.lem_lb_exp_pos_of_large_q`.
- **Asymptotic upper bound & WCC optimality (`th:aub`, `Corollary`, `paper.tex:831-889`)**: `Papers.arxiv_2310_17223.th_aub`, `Papers.arxiv_2310_17223.wcc_lorden_delay_upper`, `Papers.arxiv_2310_17223.wcc_asymptotic_optimality`, and the concrete asymptotic optimality witness `Papers.arxiv_2310_17223.exists_joint_wcc_asymptotic_witness`.
