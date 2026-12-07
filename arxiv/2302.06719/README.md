# A Worst-Case Approximate Analysis of Peak Age-of-Information Via Robust Queueing Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongdong Liu, Yu Sang, Bin Li, and Bo Ji, *A Worst-Case Approximate Analysis of Peak Age-of-Information Via Robust Queueing Approach*, `arXiv:2302.06719v2`.

## Formalization Notes

All references below are to `main.tex` (`arXiv:2302.06719v2`).

### 1. Domain of $m^{1/\alpha}$ at $m = -1/2$ in Theorem 2

- **Compiled location**: Section IV-B, Theorem 2 (Eq. (26), `main.tex:701, 713-715`) and its proof (`main.tex:816-822`).
- **Note**: Theorem 2 defines
  $$f(m) \triangleq \frac{2(m + 1)}{\mu} - \frac{m}{\lambda} + 2\Gamma_s (m + 1)^{1/\alpha} + \Gamma_a m^{1/\alpha}$$
  for $\alpha \in (1, 2]$ and evaluates $f(-1/2)$ in Eq. (26) to cover the $k = n$ summand $S(n) = 1/\mu + \Gamma_s$ (`m = (n - k - 1)/2 = -1/2`). At $m = -1/2 < 0$, the fractional power $m^{1/\alpha} = (-1/2)^{1/\alpha}$ has a negative base: in standard real arithmetic it is undefined, and under real-branch continuation $\operatorname{Re}((-1/2)^{1/\alpha}) = (1/2)^{1/\alpha} \cos(\pi/\alpha)$ it becomes negative for $\alpha \in (1, 2)$. In that regime, large $\Gamma_a > 0$ can push the raw formula $f(-1/2)$ below $S(n) = 1/\mu + \Gamma_s$ (and even below $0$). For example, at $n = 1$ this makes the raw bound $\max\{f(-1/2), 0\} = 0 < 2 = S_1$.
- **Counterexample (verified in `twoSourceObjective_raw_negHalf_counterexample`)**: Take $\alpha = 3/2 \in (1, 2]$, $\mu = 1$, $\lambda = 1/4$ ($2\lambda/\mu = 1/2 < 1$), $\Gamma_s = 1$, $\Gamma_a = 20$, and $m = -1/2$. All standing hypotheses hold, and $S(n) = 1/\mu + \Gamma_s = 2 > 0$ (achieved at $n = 1$ on $X_1 = 2 \in \mathcal{U}_s$ with `twoSourceBound_raw = 0 < 2 = S_1`), yet
  $$2(-1/2 + 1)/\mu - (-1/2)/\lambda + 2\Gamma_s(-1/2 + 1)^{2/3} + \Gamma_a(-1/2)^{2/3} = 3 + 2(1/2)^{2/3} - 10(1/2)^{2/3} < 0 < 2.$$
- **Formalization repair**: In `Papers.arxiv_2302_06719.twoSourceObjective`, the interarrival fluctuation term is guarded as $\Gamma_a (\max(m, 0))^{1/\alpha}$. For all $m \ge 0$, `twoSourceObjective_of_nonneg` proves exact agreement with the paper's formula $2(m+1)/\mu - m/\lambda + 2\Gamma_s(m+1)^{1/\alpha} + \Gamma_a m^{1/\alpha}$; at $m = -1/2$, the guarded term vanishes (matching the empty suffix interarrival sum $\sum_{i=n+1}^n T_i = 0$ at $k = n$), so $1/\mu + \Gamma_s \le f(-1/2)$ holds unconditionally (`service_last_le_twoSourceObjective_negHalf`). In addition, the candidate set $\mathcal{D} \cap \{m \le n/2 - 1\}$ in `main.tex:717` omits the lower bound $0 \le m$ (so at $\lfloor l \rfloor = 0$ it would include $m = -1$ and $m = -1/2$); `twoSourceCandidateGrid` restricts explicitly to $m \in \mathcal{D} \cap [0, n/2 - 1]$ (`main.tex:825, 847-848`).

### 2. Minor Notational / Typographical Observations in Proofs

- **Missing factor $1/\alpha$ vs $1/2$ in proof prose (`main.tex:833`)**: Inside the proof of Theorem 2 (Section IV-B), Eq. (43) (`main.tex:833`) writes $\frac{1}{2}(2\Gamma_s(M+1)^{(1-\alpha)/\alpha} + \Gamma_a M^{(1-\alpha)/\alpha})$ instead of $\frac{1}{\alpha}(\dots)$, whereas the next displayed equation, Eq. (44) (`main.tex:837`), immediately uses the intended $\frac{1}{\alpha}$. The statement of Theorem 2 and its threshold $l$ in Eq. (25) already use $\alpha$ consistently (`hasDerivAt_twoSourceObjective`).
- **Extraneous $\lambda$ inside $(\dots)^{1/\alpha}$ in Eq. (39) (`main.tex:807`)**: The first line of Eq. (39) (`main.tex:807`) writes $\Gamma_a(\frac{n-k-1}{2\lambda})^{1/\alpha}$, which is corrected in the very next line (`main.tex:809`) to $\Gamma_a(\frac{n-k-1}{2})^{1/\alpha}$, matching Theorem 2.
- **Zero-update suffix convention for $b_s(k)$ (`main.tex:656, 774-776`)**: When source $s$ has no arrivals in $\{k, \dots, n\}$, the index $b_s(k)$ is empty (represented in `sourceStartIdx` as $e_s(n) + 1$, so $e_s(n) - b_s(k) + 1 = 0$ over $\mathbb{Z}$ in `twoSource_suffix_count_conservation`). Similarly, in the convex minimax step (`main.tex:798-803`), the boundary cases $h = 0$ and $h = n - k + 1$ (where one source has no updates in $\{k, \dots, n\}$ and the other carries all $n - k + 1$ updates) are handled directly in `twoSource_suffix_interarrival_lower_bound` via convexity of $\psi(x) = x/\lambda - \Gamma_a x^{1/\alpha}$ between $0$ and $d = n - k$ (`psi_midpoint_le_max_zero_end`).

## Source & Attribution

- **Title**: *A Worst-Case Approximate Analysis of Peak Age-of-Information Via Robust Queueing Approach*
- **Author(s)**: Zhongdong Liu, Yu Sang, Bin Li, Bo Ji
- **Copyright**: Copyright © 2023 Zhongdong Liu, Yu Sang, Bin Li, Bo Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.06719 (`arXiv:2302.06719v2`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical theorems, lemmas, and definitions in Section III (Single-Source System) and Section IV (Two-Source System), together with the second-moment variability parameter definitions from Section V-A, are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorems 1 and 2 are proved for all $\alpha > 1$, strictly generalizing the source range $\alpha \in (1, 2]$.
- The empirical simulation curves, regression-fitted adaptation constants, and numerical error-percentage plots in Section V are experimental evaluations rather than mathematical theorems and are out of scope, aside from the formal algebraic variability-parameter definitions (`adaptedVariabilityInterarrival`, `adaptedVariabilityService`).
- For Theorem 2, at index $k = n$ ($m = -1/2$), the formalization guards $m^{1/\alpha}$ as $(\max m\; 0)^{1/\alpha}$ (`twoSourceObjective`); see `## Formalization Notes` and `twoSourceObjective_raw_negHalf_counterexample` for the compiled counterexample explaining why the unguarded formula fails for $m = -1/2 < 0$.

## Module Map

| Module | Contents | Source Reference (`main.tex`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2302_06719.SystemModel` | FCFS system time $S_n = W_n + X_n$ via `ProbabilityTheory.lindleyWait`, backward-replacement partial-sum identity, AoI/PAoI sawtooth evolution, GCLT uncertainty sets $\mathcal{U}_s, \mathcal{U}_a$, exact worst-case $\hat{S}_n$, variability parameters | Section III-A–C (Eqs. (1)–(9)), Section V-A |
| `Papers.arxiv_2302_06719.SingleSourceBound` | Bandi–Bertsimas relaxation upper bound (Lemma 1), strict concavity and derivative-sign threshold $l$ of $f(m)$, and the two-branch light/heavy-load upper bound (Theorem 1) | Lemma 1 (Eq. (10)), Theorem 1 (Eqs. (11)–(12)) |
| `Papers.arxiv_2302_06719.TwoSourceBound` | Source index projections $b_s(k), e_s(k)$, source uncertainty sets $\mathcal{U}_a^s$, symmetric convex minimax lower bound on merged interarrival suffix sums, closed-form two-source bound (Theorem 2), and $m = -1/2$ boundary counterexample | Section IV (Eqs. (24), (33)–(34), (37)–(38)), Theorem 2 (Eqs. (25)–(26)) |
| `Papers.arxiv_2302_06719` | Umbrella re-exporting all three modules | — |

## Key Formalized Results

- `systemTime_eq_sup'_partialSum` (Eq. (4)): $S_n = \max_{1 \le k \le n} (\sum_{i=k}^n X_i - \sum_{i=k+1}^n T_i)$.
- `peakAoI_eq_interarrival_add_systemTime`, `ageOfInformation_at_delivery`, `ageOfInformation_between_deliveries` (Eqs. (2)–(3), Fig. 2): AoI sawtooth dynamics and $P_n = T_n + S_n$.
- `worstCaseSystemTime_eq_sSup` (Eqs. (8)–(9)): attainment of $\hat{S}_n = \sup_{\mathbf{T}_n \in \mathcal{U}_a, \mathbf{X}_n \in \mathcal{U}_s} S_n$ by explicit telescoping extremal trajectories.
- `bandiBertsimas_worstCaseSystemTime_le` (Lemma 1, Eq. (10)): Bandi–Bertsimas upper bound on $\hat{S}_n$.
- `singleSource_worstCase_le_bound`, `singleSource_worstCase_le_of_isMaxOn` (Theorem 1, Eq. (12)): concavity-based two-branch upper bound across both light and high loads.
- `twoSource_systemTime_le_bound`, `twoSource_worstCase_le_bound` (Theorem 2, Eq. (26)): two-source symmetric FCFS worst-case system-time upper bound with domain-guarded $(\max m\; 0)^{1/\alpha}$.
