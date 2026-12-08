# Analytic Protocol Analysis in ACL2 (`arXiv:2311.08855`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source of *A Case Study in Analytic Protocol Analysis in ACL2* (`arXiv:2311.08855`, the source archive).

### 1. Introductory `rttvar` Steady-State Window Bound (Equation (3))

- **Source location**: `sections/intro.tex`, Section 1.1, Item II / Equation (3) (lines 138–146); `sections/rto-srtt-rttvar.tex`, Section 4, lines 88–105.
- **Note**:
  1. Equation (3) states that for all $0 \le m < n$,
     $$\mathrm{rttvar}_{i+n} \le (1 - \beta)^{n+1-m}\mathrm{rttvar}_{i+m-1} + \big(1 - (1 - \beta)^{n+1-m}\big)\Delta_m,$$
     with $\Delta_m = (1 - \alpha)^{m+1}\mathrm{srtt}_{i-1} + 2r - (1 - \alpha)^{m+1}(c + r)$. When bounding $\lvert \mathrm{srtt}_{j-1} - \mathrm{S}_j \rvert$ for $j \ge i + m$, the earliest prior smoothed RTT is $\mathrm{srtt}_{i+m-1}$, whose steady-state upper bound from Equation (2) has exponent $(1 - \alpha)^m$ rather than $(1 - \alpha)^{m+1}$, and $\lvert \mathrm{srtt}_{j-1} - \mathrm{S}_j \rvert$ also requires the symmetric lower-branch term $\lvert (1 - \alpha)^m \mathrm{srtt}_{i-1} - 2r - (1 - \alpha)^m(c - r) \rvert$. (In addition, `sections/rto-srtt-rttvar.tex` line 104 writes $+ (1 - \alpha)^{j+1}(c - r)$ in place of $- (1 - \alpha)^{j+1}(c - r)$.)
     Under all standing assumptions of the paper, setting $\alpha = 1/2$, $\beta = 1/2$, $c = 10$, $r = 1$, $i = 2$, $m = 0$, $n = 1$, and $\mathrm{S}_1 = 100, \mathrm{S}_2 = \mathrm{S}_3 = 9$ gives $\mathrm{rttvar}_3 = 58 > 379/8$, giving a counterexample to Equation (3).
  2. Even with the corrected two-branch expression `rttvarStepDelta` using $(1 - \alpha)^m$, when the initial smoothed RTT lies strictly inside the steady-state interval ($c - r < \mathrm{srtt}_{i-1} < c + r$), the steady-state interval for $\mathrm{srtt}_{i+j-1}$ expands toward $[c - r, c + r]$ as $j$ increases, so `rttvarStepDelta` at $m$ is strictly less than $2r$ while $\lvert \mathrm{srtt}_{i+j-1} - \mathrm{S}_{i+j} \rvert$ can exceed it for $j > m$. For $\alpha = 1/2$, $\beta = 1/2$, $c = 2$, $r = 1$, $i = 2$, $m = 0$, $j = 1$, $n = 1$, and $\mathrm{S}_1 = 2, \mathrm{S}_2 = 3, \mathrm{S}_3 = 1$, we have $\mathrm{srtt}_1 = 2 \in (1, 3)$, `rttvarStepDelta` at $m = 0$ equals $1$, $\lvert \mathrm{srtt}_2 - \mathrm{S}_3 \rvert = 3/2 > 1$, and $\mathrm{rttvar}_3 = 5/4 > 1$.
- **Lean counterexamples and amended statements** (`Papers/arxiv_2311_08855/RtoAnalysis.lean`):
  - `intro_rttvar_bound_counterexample` and `rttvarStepDelta_window_counterexample`.
  - Repaired unconditional bounds `abs_srtt_sub_sample_le` and `rttvar_le_steadyState_window` using `max (2 * r) (rttvarStepDelta α (srtt α S (i - 1)) c r m)`, and direct `rttvarStepDelta` bounds `abs_srtt_sub_sample_le_of_not_mem_Ioo` and `rttvar_le_steadyState_window_of_not_mem_Ioo` under $\mathrm{srtt}_{i-1} \le c - r \lor c + r \le \mathrm{srtt}_{i-1}$.

### 2. Recurrence Hypothesis in Section 4, Lemma 1

- **Source location**: `sections/rto-srtt-rttvar.tex`, Section 4, Lemma 1 (lines 33–44).
- **Note**: The lemma assumes that for all $0 \le k \le n$, $f(k) = (1 - \alpha)\mathrm{srtt}_{i-1} + \alpha C$ (making $f$ constant in $k$), whereas the intended hypothesis is the inductive recurrence $f(0) = (1 - \alpha)\mathrm{srtt}_{i-1} + \alpha C$ and $f(k + 1) = (1 - \alpha) f(k) + \alpha C$. Under the stated non-recursive hypothesis, taking $\alpha = 1/2$, $\mathrm{srtt}_{i-1} = 2$, $C = 1$, $n = 1$, and $k = 1$ yields $f(1) = 3/2 \neq 5/4 = (1 - \alpha)^2 \mathrm{srtt}_{i-1} + ((\alpha - 1)(1 - \alpha) + 1)C$.
- **Lean counterexample and amended statement** (`Papers/arxiv_2311_08855/RtoAnalysis.lean`):
  - `alpha_summation_literal_counterexample` and amended theorem `alpha_summation_eq`.

### 3. Finite-Horizon Bound Substitution Preceding Theorem 4 (Section 4)

- **Source location**: `sections/rto-srtt-rttvar.tex`, Section 4, Theorem 4 and lines 106–115.
- **Note**: The prose immediately preceding Theorem 4 sets $\Delta = 2r$ in Equation (13) (from Lemma 2) to obtain $(1 - \beta)^{n+1}\mathrm{rttvar}_{i-1} + (1 - (1 - \beta)^{n+1})2r$ as a finite-$n$ upper bound on $\mathrm{rttvar}_{i+n}$ (with $\mathrm{srtt}_{i+n}$ written on line 106 where $\mathrm{rttvar}_{i+n}$ is meant), which requires $\mathrm{srtt}_{i-1} \in [c - r, c + r]$ so that $\lvert \mathrm{srtt}_{j-1} - \mathrm{S}_j \rvert \le 2r$ for all $j \ge i$.
- **Lean formalization** (`Papers/arxiv_2311_08855/RtoAnalysis.lean`):
  - Theorem 4 itself holds unconditionally for arbitrary $\mathrm{srtt}_{i-1}$ by splitting the steady-state window at $m = \lfloor n / 2 \rfloor$; this is formalized constructively via `rttvarAsympUpperBound` and `rttvar_exists_asymp_upper_bound`.

### 4. Side Condition in Lemma C8 (Subsection 3.1.2)

- **Source location**: `sections/rational.tex`, Subsection 3.1.2, Lemma C8 (lines 209–214).
- **Note**:
  1. The statement asserts that for all $n, k \in \mathbb{N}_+$ and $\alpha \in \mathbb{Q}_+$, if $\alpha^{n+1} \le \alpha k \alpha^k / n$ then $\alpha^{n+1} \le k \alpha^k / (1 + n)$, omitting the condition $\alpha \le n / (1 + n)$. Even when $0 < \alpha < 1$, taking $n = 1$, $k = 1$, and $\alpha = 3/4$ gives $(3/4)^2 = 9/16 \le (3/4) \cdot 1 \cdot (3/4)^1 / 1 = 9/16$ while $1 \cdot (3/4)^1 / (1 + 1) = 3/8 < 9/16$.
  2. Minor proof-text notes (statements unaffected): in the proof of Lemma C9 (Subsection 3.1.2), the intermediate bound writes $f_\alpha(k)\alpha$ where $f_\alpha(n)\alpha$ is intended; and in the informal prose sketch at the opening of Subsection 3.1, $\delta$ is written $\lceil k \alpha^k / \varepsilon \rceil$ without the $\max\{k, \cdot\}$ lower bound present in the formal definition $\delta_\alpha(\varepsilon)$ in Subsection 3.1.3.
- **Lean counterexample and amended statement** (`Papers/arxiv_2311_08855/CeilingProof.lean`):
  - `pow_succ_le_div_succ_of_le_counterexample` and amended theorem `pow_succ_le_div_succ_of_le` (with `α ≤ (n : ℚ) / (1 + (n : ℚ))`), which suffices for `pow_succ_le_ceilBoundFn_succ` since $\alpha \le k / (1 + k) \le n / (1 + n)$ when $k = \lceil \alpha / (1 - \alpha) \rceil \le n$.

### 5. Upper-Bound Hypothesis in Lemma BB1 (Subsection 3.2.3) and Helper Proof Variable Swap

- **Source location**: `sections/rational.tex`, Subsection 3.2.3, Lemma BB1 (lines 448–454) and Lemma BB7 proof (lines 485–499).
- **Note**:
  1. Lemma BB1 states that for all $\alpha = x / y \in \mathbb{Q}_+$ with $x, y \in \mathbb{N}_+$, $\alpha \le x / (1 + x)$, omitting the hypothesis $\alpha < 1$ used in its proof via Lemma BA6 (Subsection 3.2.2). For $x = 2$ and $y = 1$, $2 / 1 = 2 \not\le 2 / 3$.
  2. In the prose proof of Lemma BB7 ($\alpha^{\mathrm{numerator}(\alpha)} \le 1/2$ for $0 < \alpha < 1$ in $\mathbb{Q}_+$, lines 488–497), the roles of numerator $x$ and denominator $y$ are transposed in the intermediate steps (writing $2y^y \le (1+y)^y$, $\alpha \le \alpha/(1+\alpha)$, and $\alpha^y < 1/2$, and writing strict $<$ where equality holds at $\alpha = 1/2$), although the stated inequality $\alpha^{\mathrm{numerator}(\alpha)} \le 1/2$ is valid.
- **Lean counterexample and amended statements** (`Papers/arxiv_2311_08855/BinomialProof.lean`):
  - `div_le_self_div_one_add_counterexample`, amended theorem `div_le_self_div_one_add`, and `pow_num_le_half`.

### 6. Finite-$n$ Timeout Avoidance Condition in Section 4

- **Source location**: `sections/rto-srtt-rttvar.tex`, Section 4, lines 118–120.
- **Note**: Section 4 states that when $\mathrm{rttvar}$ is consistently less than $G / 4$ so $\mathrm{rto}_{i+n} \in [L_n + G, H_n + G]$, if $G > 2r$ then timeouts never occur. For any finite $n$, however, if the initial smoothed RTT satisfies $\mathrm{srtt}_{i-1} < c - r$, then $L_n = (1 - \alpha)^{n+1}\mathrm{srtt}_{i-1} + (1 - (1 - \alpha)^{n+1})(c - r) < c - r$, so one can still have $L_n + G \le c + r$ even when $4\,\mathrm{rttvar}_{i+k} < G$ for every $k \ge 0$. Taking $\alpha = 1/2$, $\beta = 1/128$, $G = 3$, $c = 10$, $r = 1$, $i = 2$, $n = 0$, and strictly positive samples $\mathrm{S}_1 = 1$, $\mathrm{S}_j = 10$ ($j \ge 2$) satisfies $2r = 2 < 3 = G$, persistent steady state on $[2, 2 + k]$, and $4\,\mathrm{rttvar}_{2+k} < 3$ for all $k \ge 0$, yet $\mathrm{rto}_2 = 17/2 < 10 = \mathrm{S}_2$.
- **Lean counterexample and amended statements** (`Papers/arxiv_2311_08855/RtoAnalysis.lean`):
  - `rto_gt_sample_unguarded_counterexample` refutes the unguarded finite-$n$ claim.
  - Requiring $\mathrm{srtt}_{i-1} \ge c - r$ (`rto_gt_sample_of_small_rttvar`) or taking $n$ sufficiently large (`rto_gt_sample_eventually_of_small_rttvar`) yields the valid timeout-avoidance guarantee.

## Source & Attribution

- **Title**: *A Case Study in Analytic Protocol Analysis in ACL2*
- **Author(s)**: Max von Hippel, Panagiotis Manolios, Kenneth L. McMillan, Cristina Nita-Rotaru, Lenore Zuck
- **Copyright**: Copyright © 2023 Max von Hippel, Panagiotis Manolios, Kenneth L. McMillan, Cristina Nita-Rotaru, Lenore Zuck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.08855 (`arXiv:2311.08855v1`); DOI: https://doi.org/10.4204/EPTCS.393.6; EPTCS 393, 2023, pp. 50-66
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) the mathematical definitions, lemmas, and theorems of *A Case Study in Analytic Protocol Analysis in ACL2* (`arXiv:2311.08855`).

All formal mathematical statements in the compiled LaTeX source (the source archive) are formalized, including all four proof strategies for $\lim_{n \to \infty} \alpha^n = 0$ ($\alpha \in [0, 1)$) and the steady-state and asymptotic analysis of RFC 6298 / Karn Retransmission TimeOut (`rto`), smoothed round-trip time (`srtt`), and round-trip time variation (`rttvar`). Six statement and proof discrepancies identified during formalization are documented with compiling counterexamples and amended statements in `## Formalization Notes`. Informal prose summarizing earlier Ivy modeling of Karn's algorithm in Section 1.1 is outside the formal theorem inventory.

## Module-to-Section Mapping

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2311_08855/Defs.lean` | Sections 1.1–1.2, 3, 4 | Standard $\varepsilon/\delta$ real sequence limit `SeqLimit` (`seqLimit_iff_tendsto`), rational limit `RatSeqLimit` (`seqLimit_of_ratSeqLimit`), RFC 6298 recurrences `srtt`, `rttvar`, `rto`, steady-state predicate `IsSteadyState`, and bound functions `srttLowerBound`, `srttUpperBound`, `rttvarStepDelta`. |
| `Papers/arxiv_2311_08855/RealProof.lean` | Sections 1.2, 2 | Logarithmic witness `realDelta`, exponential/logarithmic arithmetic lemmas, translational identity `exp_mul_log_eq_rpow`, helper bound `pow_lt_of_gt_realDelta`, and real-analytic proof `pow_seqLimit_zero_real`. |
| `Papers/arxiv_2311_08855/CeilingProof.lean` | Section 3.1 | Ceiling and fraction arithmetic lemmas, hyperbolic envelope `ceilBoundFn`, witness `ceilDelta`, recursion depth `ikn`, intermediary bound `pow_le_ceilBoundFn_of_le`, ceiling proof `ratPow_seqLimit_zero_ceil`, and counterexample `pow_succ_le_div_succ_of_le_counterexample`. |
| `Papers/arxiv_2311_08855/BinomialProof.lean` | Sections 3.2–3.3 | Manual half-step (`ratPow_seqLimit_zero_half_manual`), semi-automatic power-of-two search `mu` (`ratPow_seqLimit_zero_half_semiAuto`), binomial list expansion `binomialExpansionList`, `2 * n ^ n ≤ (1 + n) ^ n`, `pow_num_le_half`, full rational proof `ratPow_seqLimit_zero_binom`, counterexample `div_le_self_div_one_add_counterexample`, and density extension `pow_seqLimit_zero_of_rat_density`. |
| `Papers/arxiv_2311_08855/RtoAnalysis.lean` | Sections 1.1, 4 | Repaired recurrence summation `alpha_summation_eq`, steady-state `srtt` bounds and limits (`srtt_mem_Icc_steadyState`, `srttLowerBound_ratSeqLimit`, `srttUpperBound_ratSeqLimit`), stepwise and windowed `rttvar` bounds (`rttvar_le_of_step_bound`, `rttvar_le_steadyState_window`), explicit asymptotic upper bound `rttvar_exists_asymp_upper_bound`, `rto` containment and timeout avoidance (`rto_mem_Icc_of_four_mul_rttvar_le`, `rto_gt_sample_of_small_rttvar`, `rto_gt_sample_eventually_of_small_rttvar`), periodic $67.5 / 7.5$ spike scenario `spikeSample_infinitely_many_timeouts`, and counterexamples `alpha_summation_literal_counterexample`, `intro_rttvar_bound_counterexample`, `rttvarStepDelta_window_counterexample`, `rto_gt_sample_unguarded_counterexample`. |
| `Papers/arxiv_2311_08855.lean` | All | Public umbrella module and intended-domain joint witness `intended_domain_joint_witness`. |

## Related formalizations

- **Original ACL2 formalization (Max von Hippel, Panagiotis Manolios, Kenneth L. McMillan et al.)** — Original ACL2 formalization described in arXiv:2311.08855; this Lean 4 package is an independent AI-generated formalization from the paper.
