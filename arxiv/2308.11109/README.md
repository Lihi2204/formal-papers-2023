# Formalization of `arXiv:2308.11109`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *A note on a deterministic property to obtain the long run behavior of the range of a stochastic process* (`arXiv:2308.11109`, `2023-08-21`).

## Formalization Notes

All references below are to the compiled text of `Continuous_Range.tex` (`arXiv:2308.11109`, `2023-08-21`), strictly before `\end{document}`.

### 1. Strict Duality Equivalence for First Range Time (Section 1, line 149)

- **Source statement** (`Continuous_Range.tex`, line 149):
  Given $R_t(X) = \sup_{0 \le s \le t} X_s - \inf_{0 \le s \le t} X_s$ and its right-continuous inverse $\theta_X(a) = \inf \{t \ge 0 \mid R_t(X) > a\}$, the first duality bullet writes
  $$R_t(X) < a \iff \theta_X(a) < t.$$
- **Note**:
  Since both $t \mapsto R_t(X)$ and $a \mapsto \theta_X(a)$ are nondecreasing, the inequality signs in the equivalence point in opposite directions. Whenever $\theta_X(a) < t$, monotonicity implies $R_t(X) > a$ (never $R_t(X) < a$). Conversely, $R_t(X) < a$ forces $t < \theta_X(a)$ when $X$ is continuous (and $t \le \theta_X(a)$ in general), so $\theta_X(a) < t$ fails. What actually holds is the flipped pair of equivalences matching right-continuous inverses of nondecreasing functions:
  - for general locally bounded paths, $R_t(X) \le a$ when $t < \theta_X(a)$, and $\theta_X(a) \le t$ when $a < R_t(X)$;
  - for continuous sample paths at positive time $t > 0$, $\theta_X(a) < t \iff a < R_t(X)$ (while at $t = 0$, $R_0(X) = 0 < a$ holds for every $a > 0$ whereas $\theta_X(a) < 0$ is impossible in $[0,\infty)$).
- **Lean counterexamples**:
  - `Papers.arxiv_2308_11109.counterexample_firstRangeTime_linear_path` (`Papers/arxiv-2308.11109/StochasticApplications.lean`): on the continuous deterministic path $X_s = s$, $R_1(X) = 1 < 2$ holds while $\theta_X(2) = 2 \not< 1$, and $\theta_X(1) = 1 < 2$ holds while $R_2(X) = 2 \not< 1$.
  - `Papers.arxiv_2308_11109.counterexample_firstRangeTime_driftedBrownian` (`Papers/arxiv-2308.11109/StochasticApplications.lean`): for every path of drifted Brownian motion $V^\eta$ on canonical Wiener space and every $t \ge 0$, taking $a = R_t(V^\eta) + 1$ gives $R_t(V^\eta) < a$ while $\theta_{V^\eta}(a) < t$ fails.
  - `Papers.arxiv_2308_11109.counterexample_firstRangeTime_driftedBrownian_rev` (`Papers/arxiv-2308.11109/StochasticApplications.lean`): for every drift $\eta \in \mathbb{R}$ and threshold $a \in \mathbb{R}$, almost surely on canonical Wiener space there exists $t > 0$ such that $\theta_{V^\eta}(a) < t$ holds while $R_t(V^\eta) < a$ fails.
- **Amended statements**:
  - `Papers.arxiv_2308_11109.lt_firstRangeTime_of_processRange_lt`: for continuous paths, $R_t(X) < a \implies t < \theta_X(a)$.
  - `Papers.arxiv_2308_11109.lt_processRange_of_firstRangeTime_lt_of_continuous`: for continuous paths, $\theta_X(a) < t \implies a < R_t(X)$.
  - `Papers.arxiv_2308_11109.firstRangeTime_lt_iff_lt_processRange_of_pos`: for continuous paths and $t > 0$, $\theta_X(a) < t \iff a < R_t(X)$.

### 2. Zero-Limit Upper Bound for the Generalized Inverse (Section 2, Eq. (14), line 348)

- **Source statement** (`Continuous_Range.tex`, Eq. (14), line 348):
  In the proof of Proposition 5 ($\xi(x)/x \to \ell \implies \xi^\dagger(x)/x \to 1/\ell$), the $\ell = 0$ case writes that for sufficiently large $x$,
  $$-\frac{x}{\varepsilon} \le \xi^\dagger(x) \le \frac{x}{\varepsilon}.$$
- **Note**:
  When $\ell = 0$ and $\xi$ is nondecreasing on $[0,\infty)$, the limit $\xi(x)/x \to 0$ gives $\xi(x) \le \varepsilon x$ for large $x$. Inverting this inequality bounds $\xi^\dagger(y)$ from **below**, not from above: $\xi^\dagger(y) \ge y / \varepsilon$ for large $y$, which forces $\xi^\dagger(y)/y \to +\infty = 1/0$ (matching the statement of Proposition 5). The stated upper bound $\xi^\dagger(x) \le x / \varepsilon$ goes in the reversed direction whenever $\xi(x)/x \to 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2308_11109.counterexample_rightGenInv_zero_limit_sqrt` (`Papers/arxiv-2308.11109/GeneralizedInverse.lean`): for the continuous nondecreasing function $\xi(x) = \sqrt{x}$ on $[0,\infty)$, $\xi(x)/x \to 0$ and $\xi^\dagger(x) = x^2$ for $x \ge 0$; for every $\varepsilon > 0$ and $T \in \mathbb{R}$ there exists $x \ge T$ with $x > 0$ and $\xi^\dagger(x) > x / \varepsilon$.
  - `Papers.arxiv_2308_11109.counterexample_rightGenInv_zero_limit_sqrt_two` (`Papers/arxiv-2308.11109/GeneralizedInverse.lean`): explicit witness at $\varepsilon = 1, x = 2$, where $\xi^\dagger(2) = 4 > 2/1$.
- **Amended statements**:
  - `Papers.arxiv_2308_11109.tendsto_rightGenInv_div_atTop_of_tendsto_zero` and `Papers.arxiv_2308_11109.tendsto_rightGenInv_toReal_div_atTop_of_tendsto_zero` (`Papers/arxiv-2308.11109/GeneralizedInverse.lean`): formalize the valid $\ell = 0$ divergence $\xi^\dagger(y)/y \to +\infty$ using the lower bound $y/\varepsilon \le \xi^\dagger(y)$.

### 3. Extension of the Running Supremum Ratio Limit to $\ell = 0$ (Section 2, Remark after Corollary 11, lines 561–562)

- **Source statement** (`Continuous_Range.tex`, lines 561–562):
  Following Proposition 10 and Corollary 11, the text remarks:
  > Note that proposition 10 is still valid when $\ell=0$ provided that $f$ becomes eventually positive after certain time.
- **Note**:
  Proposition 10 asserts $\frac{\sup_{0 \le s \le t} f_s}{f(t)} \to 1$. When $\ell = 0$, $f(t)$ is only required to satisfy $f(t)/\psi(t) \to 0$, so $f$ need not diverge to $+\infty$ even if $f(t) > 0$ for all $t \ge 0$ (in the proof of Proposition 10, dividing $\sup_{0 \le s \le T} f_s$ by $f(t)$ uses $f(t) \to +\infty$, which fails here). In fact, $\frac{\sup_{0 \le s \le t} f_s}{f(t)}$ can diverge to $+\infty$, converge to a constant $> 1$, or fail to have a limit. What does remain valid at $\ell = 0$ is the scaled limit in Corollary 11: $\frac{\sup_{0 \le s \le t} f_s}{\psi(t)} \to 0$ and $\frac{R_t(\sup f)}{\psi(t)} \to 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2308_11109.exists_counterexample_runningSup_div_self_zero` (`Papers/arxiv-2308.11109/DeterministicRange.lean`): with $\psi(t) = t + 1$ and $f(t) = (t + 1)^{-1}$ (continuous and strictly positive on $[0, \infty)$), $f(t)/\psi(t) = (t + 1)^{-2} \to 0$, whereas $\sup_{0 \le s \le t} f_s = 1$ for all $t \ge 0$, so $\frac{\sup_{0 \le s \le t} f_s}{f(t)} = t + 1 \to +\infty \ne 1$.
- **Amended statements**:
  - `Papers.arxiv_2308_11109.tendsto_runningSup_div_psi_zero` and `Papers.arxiv_2308_11109.tendsto_contRange_runningSup_div_psi_zero` (`Papers/arxiv-2308.11109/DeterministicRange.lean`): establish the valid $\ell = 0$ limits $\frac{\sup_{0 \le s \le t} f_s}{\psi(t)} \to 0$ and $\frac{R_t(\sup f)}{\psi(t)} \to 0$ without needing eventual positivity.

## Source & Attribution

- **Title**: *A note on a deterministic property to obtain the long run behavior of the range of a stochastic process*
- **Author(s)**: Maher Boudabra, Binghao Wu
- **Copyright**: Copyright © 2023 Maher Boudabra, Binghao Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11109 (`arXiv:2308.11109v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled results in Sections 1 and 2 of `Continuous_Range.tex` (`arXiv:2308.11109`, `2023-08-21`). Three compiled-source statement discrepancies are documented in `## Formalization Notes` with explicit Lean counterexamples and amended theorems. In addition, Theorem 2 (`tendsto_contRange_div_of_tendsto`) explicitly requires local boundedness of `f` on `[0, T]` (used tacitly in the source proof) and bounds directly against `f 0` and `inf_{[0, T]} f` to avoid boundary-term omissions when `inf_{[0, T]} f > 0` or `sup_{[0, T]} f < 0`.

## Section-to-Module Mapping

| Source section / label | Description | Lean module & key declarations |
|:--- |:--- |:--- |
| Sec. 1, Eq. (5) (`lines 176–190`) | Deterministic continuous range `R_t(f)` and symmetry `R_t(f) = R_t(-f)` | [`DeterministicRange.lean`](Papers/arxiv_2308_11109/DeterministicRange.lean): `contRange`, `nnRange`, `contRange_neg`, `monotoneOn_contRange`, `continuousOn_contRange` |
| Sec. 2, Thm 2 & infinite limits (`lines 193–237`) | Scaled range limit `R_t(f) / ψ(t) → |ℓ|` (`ℓ ≠ 0`) and `→ +∞` (`ℓ = ±∞`) | [`DeterministicRange.lean`](Papers/arxiv_2308_11109/DeterministicRange.lean): `tendsto_contRange_div_of_tendsto`, `tendsto_contRange_div_atTop_of_tendsto`, `tendsto_contRange_div_atTop_of_tendsto_atBot`, `tendsto_nnRange_div_of_tendsto` |
| Sec. 2, Thm 3 (`lines 238–268`) | Zero-limit case `R_t(f) / ψ(t) → 0` when `f(t) / ψ(t) → 0` | [`DeterministicRange.lean`](Papers/arxiv_2308_11109/DeterministicRange.lean): `tendsto_contRange_div_zero_of_tendsto`, `tendsto_contRange_div_of_tendsto'`, `tendsto_nnRange_div_of_tendsto` |
| Sec. 2, Prop. 10 & Cor. 11 (`lines 509–563`) | Running supremum asymptotics (`ℓ > 0` and `ℓ ≥ 0`) and `ℓ = 0` counterexample | [`DeterministicRange.lean`](Papers/arxiv_2308_11109/DeterministicRange.lean): `runningSup`, `tendsto_runningSup_div_self`, `tendsto_runningSup_div_psi`, `tendsto_contRange_runningSup_div_psi`, `exists_counterexample_runningSup_div_self_zero` |
| Sec. 1 & 2, Thm 1 (`lines 110–121`, `422–437`) | Discrete nearest-neighbor range via piecewise-linear interpolation | [`DeterministicRange.lean`](Papers/arxiv_2308_11109/DeterministicRange.lean): `discreteRange`, `interpWalk`, `abs_contRange_interpWalk_sub_discreteRange_le`, `tendsto_discreteRange_div_of_tendsto` |
| Sec. 2, Prop. 5 & Remark 6 (`lines 317–370`) | Right/left generalized inverses, continuity, a.e. involution, bidirectional asymptotic inversion (`ℓ ∈ (0,∞), 0, +∞`), `Real.sqrt` counterexample, inverse transform sampling | [`GeneralizedInverse.lean`](Papers/arxiv_2308_11109/GeneralizedInverse.lean): `rightGenInv`, `leftGenInv`, `rightGenInvDual`, `tendsto_rightGenInv_div_of_tendsto`, `tendsto_leftGenInv_div_of_tendsto`, `tendsto_leftGenInv_div_atTop_of_tendsto_zero`, `tendsto_leftGenInv_div_zero_of_tendsto_atTop`, `tendsto_div_of_tendsto_rightGenInv_div`, `counterexample_rightGenInv_zero_limit_sqrt`, `cdf_inverse_sampling` |
| Sec. 2, Eq. (15) (`lines 402–422`) | Renewal counting process `N_t` as right-continuous inverse of `T_n` and ergodic equivalence | [`GeneralizedInverse.lean`](Papers/arxiv_2308_11109/GeneralizedInverse.lean): `renewalCount_eq_rightGenInv`, `tendsto_arrival_div_iff_tendsto_renewalCountNat_div`, `ae_tendsto_renewalCountNat_div_of_isErgodicProcess` |
| Sec. 1, Eq. (4) & bullets (`lines 134–151`) | Process range `R_t(X)` and first range time `θ_X(a)`, duality and line-149 counterexamples | [`StochasticApplications.lean`](Papers/arxiv_2308_11109/StochasticApplications.lean): `processRange`, `firstRangeTime`, `le_firstRangeTime_processRange`, `firstRangeTime_lt_iff_lt_processRange_of_pos`, `counterexample_firstRangeTime_linear_path`, `counterexample_firstRangeTime_driftedBrownian` |
| Sec. 2, Cor. 4, Prop. 7 & Fig. 1 (`lines 273–311`, `372–400`) | Almost-sure range and first-range-time limits for drifted and standard Brownian motion | [`StochasticApplications.lean`](Papers/arxiv_2308_11109/StochasticApplications.lean): `ae_tendsto_processRange_driftedBrownian_div`, `ae_tendsto_processRange_brownian_div_zero`, `ae_tendsto_firstRangeTime_driftedBrownian_div`, `ae_tendsto_firstRangeTime_brownian_div_atTop` |
| Sec. 2, Prop. 8 & Cor. 9 (`lines 439–505`) | Multidimensional Brownian `ℓ^p` norm (`0 < p ≤ ∞`) and Bessel process range laws | [`StochasticApplications.lean`](Papers/arxiv_2308_11109/StochasticApplications.lean): `lpProcessNorm`, `ae_tendsto_processRange_lpProcessNorm_div_zero`, `ae_tendsto_processRange_besselProcess_div_zero_of_start` |
| Sec. 2, Prop. 12 (`lines 564–578`) | Running maximum asymptotics for drifted and standard Brownian motion | [`StochasticApplications.lean`](Papers/arxiv_2308_11109/StochasticApplications.lean): `processRunningMax_eq_nnRunningSup`, `ae_tendsto_processRunningMax_driftedBrownian_div`, `ae_tendsto_processRunningMax_brownian_div_zero` |
| Sec. 1, Eqs. (2) & (3) (`lines 99–131`) | Ergodic and `p`-biased i.i.d. Rademacher random-walk range speeds + canonical probability-space witnesses | [`StochasticApplications.lean`](Papers/arxiv_2308_11109/StochasticApplications.lean): `ae_tendsto_discreteRange_walk_div`, `rademacherWalk_ae_tendsto_discreteRange_div`, `gluedWienerProcess_ae_tendsto_range_and_firstRangeTime`, `piGluedWienerProcess_ae_tendsto_bessel_range`, `coinFlipWalk_ae_tendsto_discreteRange_div` |

## Building and Checking

Run the scoped Lean build, linter, module-system check, and axiom check from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2308_11109'
lake exe axioms --module 'Papers.arxiv_2308_11109'
```
