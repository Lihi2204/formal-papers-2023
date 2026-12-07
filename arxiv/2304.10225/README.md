# Mathematical Modeling of Trend Cycle: Fad, Fashion and Classic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo, and Seok-Bae Yun, *Mathematical modeling of trend cycle: Fad, Fashion and Classic* (`arXiv:2304.10225v1`, 2023-04-20, https://arxiv.org/abs/2304.10225).

## Formalization Notes

All notes below refer to the compiled LaTeX source `fashion_modelling_mono_-_20230201.tex` of Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo, and Seok-Bae Yun, *Mathematical modeling of trend cycle: Fad, Fashion and Classic* (`arXiv:2304.10225v1`, 2023-04-20).

### 1. Theorem 3.6(1) (Classic regime $p > 0$): initial base exponent

- **Source location**: `fashion_modelling_mono_-_20230201.tex`, Section 3, Theorem 3.6(1) (lines 514–520).
- **Note**: For $p > 0$ and $t > t_*$, the displayed inequality in Theorem 3.6(1) writes
  $$
  \frac{1}{\left(a_*^{-1/p} + b(t - t_*)\right)^{1/p}} \le I(t) \le \frac{1}{\left(a_*^{-1/p} - (a_* - c)\left(1 - e^{-p m_1 (t - t_*)}\right)\right)^{1/p}},
  $$
  whereas integrating the Bernoulli differential inequality $I'(t) \ge -C_* I(t)^{p+1}$ (and its upper counterpart via Lemma 3.5) from $t = t_*$ yields initial datum $I(t_*)^{-p} = a_*^{-p}$ and $(a_*^{-p} - c)$, which appear accurately in the proof of Theorem 3.6(1) immediately below the theorem statement.
- **Lean counterexample**: `Papers.arxiv_2304_10225.counterexample_theorem_3_6_classic_printed_exponent` (`Papers/arxiv_2304_10225/MainTheorem.lean`) proves that for every genuine solution `IsRescaledTrendSol` satisfying all standing assumptions of Theorem 3.6 with $p = 2$, evaluating both printed bounds at $t = t_*$ gives
  $$
  L_{\mathrm{printed}}(t_*) = U_{\mathrm{printed}}(t_*) = a_*^{1/4} > a_* = I(t_*),
  $$
  because $0 < a_* = I(t_*) < 1$.
- **Formalized statement**: `Papers.arxiv_2304_10225.theorem_3_6_classic` (and the Classic branch of `Papers.arxiv_2304_10225.theorem_3_6`) establishes the two-sided bounds with $a_*^{-p}$ and $(a_*^{-p} - c)$ for all $t \ge t_*$ and all $p > 0$.

### 2. Theorem 3.6(2) (Fashion regime $p = 0$): sign of $\varepsilon$

- **Source location**: `fashion_modelling_mono_-_20230201.tex`, Section 3, Theorem 3.6(2) (lines 521–534).
- **Note**: Theorem 3.6(2) states $I(t) \le a_2 e^{-\varepsilon(t - t_2)}$ while defining $\varepsilon = \alpha(I(t_2)) S(t_2) - C_*$ on line 534. In the proof of Theorem 3.6(2) directly below, the authors show $\alpha(I(t_2)) S(t_2) - C_* < 0$ and rewrite $I'(t) < -\varepsilon I(t)$ with the positive decay rate $\varepsilon = C_* - \alpha(I(t_2)) S(t_2) > 0$. Under the sign printed in the theorem statement, $\varepsilon_{\mathrm{printed}} < 0$ and $a_2 e^{-\varepsilon_{\mathrm{printed}}(t - t_2)}$ grows exponentially to $+\infty$.
- **Lean counterexample**: `Papers.arxiv_2304_10225.counterexample_theorem_3_6_fashion_printed_epsilon_sign` (`Papers/arxiv_2304_10225/MainTheorem.lean`) proves that for every genuine solution `IsRescaledTrendSol` satisfying all standing assumptions of Theorem 3.6 with $p = 0$ and every $t_2 > t_*$, $\varepsilon_{\mathrm{printed}} = \alpha(I(t_2)) S(t_2) - C_* < 0$ and
  $$
  \lim_{t \to +\infty} \max\{a_*, I(t_2)\} \exp\bigl(-\varepsilon_{\mathrm{printed}}(t - t_2)\bigr) = +\infty,
  $$
  whereas $0 < I(t) < 1$ for all $t \ge 0$.
- **Formalized statement**: `Papers.arxiv_2304_10225.theorem_3_6_fashion_of_gt_transitionTime` and `Papers.arxiv_2304_10225.theorem_3_6_fashion` (and the Fashion branch of `Papers.arxiv_2304_10225.theorem_3_6`) prove the exponential upper bound $I(t) \le a_2 e^{-\varepsilon(t - t_2)}$ with $\varepsilon = C_* - \alpha(I(t_2)) S(t_2) > 0$ for all $t \ge t_*$.

### 3. Theorem 3.6(3) (Fad / Fast-fashion regime $p < 0$): lower-bound positivity domain and extinction endpoint

- **Source location**: `fashion_modelling_mono_-_20230201.tex`, Section 3, Theorem 3.6(3).
- **Note**: For $p < 0$, $b = p C_* < 0$, so the base $a_\tau^{-p} + b(t - \tau)$ in the lower bound $\bigl(a_\tau^{-p} + b(t - \tau)\bigr)^{-1/p}$ can reach zero strictly before the extinction time $T_*$ (whereas the upper-bound base $a_\tau^{-p} + \frac{b}{2}(t - \tau)$ remains positive on $[\tau, T_*)$). Raising a nonpositive base to a general real power $-1/p$ requires clamping at $0$ or restricting to the positive-base domain.
- **Formalized statement**: On the active pre-extinction interval $\tau \le t < T_*$, `Papers.arxiv_2304_10225.theorem_3_6_fad` (and the Fad branch of `Papers.arxiv_2304_10225.theorem_3_6`) gates the unclamped lower bound on $0 < a_\tau^{-p} + b(t - \tau)$ and states the globally valid clamped lower bound using `max 0` on the base, while proving the extinction endpoint identity `I (extinctionTime I) = 0` separately at $t = T_*$ (together with the finite-time extinction bound and the three Section 2 left-hand landing-slope limits as $t \to T_*^-$).

### 4. Active-horizon $[0, T_*)$ scope in Lemmas 3.1 and 3.4

- **Source location**: `fashion_modelling_mono_-_20230201.tex`, Section 3, Lemma 3.1 and Lemma 3.4.
- **Note**: Lemma 3.1 writes $S(t) + I(t) + R(t) = 1$ for $t \ge 0$, and Lemma 3.4 writes the post-transition smallness bound for all $t > \tau$ when $p < 0$. When $p < 0$, the ODE term $I^{p+1}$ is singular after finite-time extinction $T_*$, so trajectories are defined on the active pre-extinction horizon `horizonSet (extinctionTimeEReal I)` ($[0, T_*)$) and extended continuously to $[0, T_*]$.
- **Formalized statement**: `Papers.arxiv_2304_10225.IsRescaledTrendSol.sum_eq_one` proves conservation on $[0, T_*)$ (with `IsRescaledTrendSol.sum_eq_one_Icc` extending it to $[0, T_*]$, and `IsRescaledTrendSol.extinctionTimeEReal_eq_top_of_nonneg` showing $[0, T_*) = [0, \infty)$ whenever $p \ge 0$), and `Papers.arxiv_2304_10225.IsRescaledTrendSol.exists_postTransition_smallness` states the Lemma 3.4 bounds on $\tau \le t < T_*$.

## Source & Attribution

- **Title**: *Mathematical modeling of trend cycle: Fad, Fashion and Classic*
- **Author(s)**: Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo, Seok-Bae Yun
- **Copyright**: Copyright © 2023 Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo, Seok-Bae Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.10225 (`arXiv:2304.10225v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and theorems in `Papers.arxiv_2304_10225` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses:

- **Logistic rate functions and transition/extinction horizons**: Smoothness ($C^\infty$), strict monotonicity, derivatives, and uniform bounds for the adoption rate $\alpha(x) = m_1 / (1 + e^{-m_2(x - \ell_\alpha)})$ and pre-transition rejection rate $\beta_-(x) = m_3 / (1 + e^{-m_4(x - \ell_\beta)})$; extended-real extinction horizon $T_* \in [0, \top]$ and peak transition time $t_* \in [0, T_*]$; piecewise rejection rate $\beta(x, t) = \beta_-(x) \mathbf{1}_{t \le t_*} + C_* x^p \mathbf{1}_{t > t_*}$ with $C_* = \beta_-(x(t_*)) x(t_*)^{-p}$.
- **Unscaled, rescaled, and recurring trend-cycle ODE systems**: Population-$N$ compartmental ODE (`IsUnscaledTrendSol`), normalized simplex ODE (`IsRescaledTrendSol`), exact rescaling equivalence (`isUnscaledTrendSol_iff_isRescaledTrendSol`), time-dependent recurrence modulation $\delta(t)$ (`IsRecurringTrendSolOn`) with smooth periodic rate `sinusoidalRecurrenceRate`, disjoint classification into Fad ($p \le -1$), Fast fashion ($-1 < p < 0$), Fashion ($p = 0$), and Classic ($p > 0$), and explicit solutions of the pure power-law equation $I'(t) = -C_* I(t)^{p+1}$ with soft and hard landing derivative limits.
- **Global active-horizon well-posedness**: Forward simplex invariance on $[0, \infty)$ via inductive Picard–Lindelöf step-gluing, equilibrium characterization when $t_* = 0$, post-transition continuation for $p \ge 0$ and $p < 0$ (via truncated drift limits up to extinction $T_*$), and global active-horizon existence for both rescaled (`exists_isRescaledTrendSol`) and unscaled (`exists_isUnscaledTrendSol`) trajectories.
- **Section 3 lemmas and Appendices A–D**: Mass conservation $S(t) + I(t) + R(t) = 1$ (Lemma 3.1), positivity of $(S, I, R)$ and $T_* = \top$ for $p \ge 0$ (Lemma 3.2, Appendix A), finiteness of $t_* > 0$ under $m_1 S(0) > 2 m_3$ (Lemma 3.3, Appendix B), post-transition smallness $I(\tau) \le \varepsilon$ for $p < 0$ (Lemma 3.4, Appendix C), and Bernoulli differential inequalities for $p > 0$ and $p < 0$ (Lemma 3.5, Appendix D).
- **Theorem 3.6**: Sharp algebraic decay bounds for Classic ($p > 0$), strict post-peak monotonicity and two-sided exponential decay bounds for Fashion ($p = 0$), finite-time extinction with explicit upper bound, two-sided algebraic extinction bounds, and full-system left-hand derivative limits as $t \to T_*^-$ (soft landing $0$, critical hard landing $-C_*$, sub-critical hard landing $-\infty$) for Fad and Fast fashion ($p < 0$), together with compiling ODE counterexamples to two typographical slips in the displayed statement of Theorem 3.6.

Numerical ODE simulations and figures in Section 4 (`Numerical Tests`) lie outside formal theorem scope, while the phase-regime predicates from Section 2 and Section 4 and the periodic recurrence rate `sinusoidalRecurrenceRate` from Section 4.3 are formalized.

## Module Architecture & Source Correspondence

| Module | Source correspondence (`fashion_modelling_mono_-_20230201.tex`) | Main Lean declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2304_10225.Rates` | Section 2 (Eqs. (2.3)–(2.4)): logistic rates $\alpha, \beta_-$ and continuity constant $C_*$ | `adoptionRate`, `preRejectionRate`, `transitionConst`, `contDiff_adoptionRate`, `contDiff_preRejectionRate`, `strictMono_adoptionRate`, `strictMono_preRejectionRate` |
| `Papers.arxiv_2304_10225.Horizons` | Section 2 (Eqs. (2.4), (2.8)): extinction horizon $T_*$, transition time $t_*$, piecewise rejection rate $\beta(x,t)$ | `extinctionTimeEReal`, `extinctionTime`, `horizonSet`, `transitionTimeEReal`, `transitionTime`, `rejectionRate`, `deriv_eq_zero_at_transitionTime`, `continuousAt_rejectionRate_coe` |
| `Papers.arxiv_2304_10225.Model` | Section 2 (Eqs. (2.6)–(2.7)) & Section 4.3: unscaled, rescaled, and recurring ODEs | `IsRescaledTrendSolOn`, `IsRescaledTrendSol`, `IsUnscaledTrendSolOn`, `IsUnscaledTrendSol`, `isUnscaledTrendSol_iff_isRescaledTrendSol`, `IsRecurringTrendSolOn`, `sinusoidalRecurrenceRate` |
| `Papers.arxiv_2304_10225.PhaseBenchmark` | Section 2 (Remark 2.1, Figure 2) & Section 4.1–4.2: regime classification and pure power-law benchmark $I' = -C_* I^{p+1}$ | `IsFadExponent`, `IsFastFashionExponent`, `IsFashionExponent`, `IsClassicExponent`, `IsPeriodicRegime`, `purePowerLawProfile`, `tendsto_deriv_purePowerLawProfile_softLanding`, `tendsto_deriv_purePowerLawProfile_neg_one`, `tendsto_deriv_purePowerLawProfile_lt_neg_one` |
| `Papers.arxiv_2304_10225.SimplexWellPosedness` | Section 2 & Section 3 (Lemmas 3.1–3.2): simplex invariance, step-gluing, pre-transition trajectory | `inSimplex`, `strictInSimplex`, `trendField`, `exists_global_trendField_sol`, `exists_preTransition_global_sol`, `equilibrium_of_transitionTimeEReal_eq_zero` |
| `Papers.arxiv_2304_10225.WellPosedness` | Section 2 (Eqs. (2.6)–(2.7)) & Section 3: global active-horizon ODE existence | `exists_isRescaledTrendSol`, `exists_isUnscaledTrendSol` |
| `Papers.arxiv_2304_10225.Lemmas` | Section 3 & Appendices A–D: Lemmas 3.1–3.5 | `IsRescaledTrendSol.sum_eq_one`, `IsRescaledTrendSol.positivity_of_R_zero`, `IsRescaledTrendSol.positivity_of_init_pos`, `IsRescaledTrendSol.extinctionTimeEReal_eq_top_of_nonneg`, `IsRescaledTrendSol.exists_finite_transitionTime`, `IsRescaledTrendSol.exists_postTransition_smallness`, `bernoulli_inequality_of_p_pos`, `bernoulli_inequality_of_p_neg` |
| `Papers.arxiv_2304_10225.MainTheorem` | Section 3, Theorem 3.6: long-time decay, finite-time extinction, landing slopes, and statement counterexamples | `theorem_3_6_classic`, `theorem_3_6_fashion_of_gt_transitionTime`, `theorem_3_6_fashion`, `theorem_3_6_fad`, `theorem_3_6`, `counterexample_theorem_3_6_classic_printed_exponent`, `counterexample_theorem_3_6_fashion_printed_epsilon_sign` |
| `Papers.arxiv_2304_10225` | Root export module for `arXiv:2304.10225v1` | Re-exports all eight submodules above |

## Formalization Context

Two typographical discrepancies in the displayed statement of Theorem 3.6 in `arXiv:2304.10225v1` are documented in `## Formalization Notes` with compiling ODE counterexamples and amended statements, alongside domain clarifications for Theorem 3.6(3) and Lemmas 3.1 and 3.4:

1. **Theorem 3.6(1) ($p > 0$, Classic regime)**: the displayed inequality writes $a_*^{-1/p}$ and $(a_* - c)$ inside the denominator in place of $a_*^{-p}$ and $(a_*^{-p} - c)$ (which appear correctly in the proof immediately following).
2. **Theorem 3.6(2) ($p = 0$, Fashion regime)**: the parameter list sets $\varepsilon = \alpha(I(t_2)) S(t_2) - C_*$ alongside $a_2 e^{-\varepsilon(t - t_2)}$, with the opposite sign to the positive decay gap $\varepsilon = C_* - \alpha(I(t_2)) S(t_2) > 0$ used in the proof.
