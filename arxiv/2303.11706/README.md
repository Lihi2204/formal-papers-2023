# Lower Bounds for the Trade-Off Between Bias and Mean Absolute Deviation (`arXiv:2303.11706`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All findings below refer to the compiled LaTeX source
`main_StatsAndProbLetters.tex` of Alexis Derumigny and Johannes
Schmidt-Hieber, *Lower bounds for the trade-off between bias and mean absolute deviation*,
Statistics & Probability Letters 213 (2024), 110182 (`arXiv:2303.11706`).

### 1. Constant factor in the finite-space reverse MAD bound (Section 3, eq. (7), lines 495–500 & 537)

* **Source location**: Section 3, second part of the likelihood-ratio lemma, eq. `(7)` (lines
  495–500) and its proof (line 537).
* **Note**:
  In the proof on line 537, for the singleton indicator $X_j(\omega) = \mathbf{1}(\omega = \omega_j)$
  on a finite probability space $\Omega = \{\omega_1, \dots, \omega_M\}$ with $p_j = P(\{\omega_j\})$,
  the paper states
  $$E_P\big[|X_j - E_P[X_j]|\big] = p_j(1 - p_j) \qquad\text{and}\qquad E_Q\big[|X_j - E_Q[X_j]|\big] = q_j(1 - q_j),$$
  and deduces eq. `(7)` with constant $1$:
  $$E_P\big[|X^* - E_P[X^*]|\big] \vee E_Q\big[|X^* - E_Q[X^*]|\big] \le \frac{1}{\bigl\|\tfrac{p - q}{p \vee q}\bigr\|_{L^\infty}} \big|E_P[X^*] - E_Q[X^*]\big|.$$
  The exact mean absolute deviation of $X_j$ receives equal contributions $p_j(1 - p_j)$ from both
  $\{\omega_j\}$ and $\Omega \setminus \{\omega_j\}$, giving
  $$E_P\big[|X_j - E_P[X_j]|\big] = 2 p_j(1 - p_j) \qquad\text{and}\qquad E_Q\big[|X_j - E_Q[X_j]|\big] = 2 q_j(1 - q_j).$$
  While the constant random variable $X^* \equiv 0$ satisfies eq. `(7)` vacuously ($0 \le 0$), under
  the natural non-triviality condition $E_P[X^*] \ne E_Q[X^*]$ (which requires $P \ne Q$), the
  constant-$1$ bound fails even on two-point spaces. For instance, on `Bool` with
  $P = \mathrm{Bernoulli}(1/4)$ and $Q = \mathrm{Bernoulli}(1/3)$, one has
  $\max_\omega \frac{|p(\omega) - q(\omega)|}{p(\omega) \vee q(\omega)} = \frac{1}{4}$, whereas every
  $X \colon \mathrm{Bool} \to \mathbb{R}$ with $E_P[X] \ne E_Q[X]$ satisfies
  $$\max\big(E_P[|X - E_P[X]|],\, E_Q[|X - E_Q[X]|]\big) = \frac{4}{9}\,|X(\mathrm{true}) - X(\mathrm{false})| > \frac{1}{3}\,|X(\mathrm{true}) - X(\mathrm{false})| = 4\,|E_P[X] - E_Q[X]|.$$
* **Lean verification (`Papers/arxiv_2303_11706/FiniteSpaceMad.lean`, inside `namespace Papers.arxiv_2303_11706`)**:
  * `integral_abs_indicator_singleton_sub`: proves the exact formula
    `∫ ω, |Set.indicator {ω₀} (fun _ ↦ (1 : ℝ)) ω - P.real {ω₀}| ∂P = 2 * P.real {ω₀} * (1 - P.real {ω₀})`.
  * `not_exists_bernoulli_mad_le_inv_finiteMaxRelRatio`: disproves eq. `(7)` with constant `1` on
    `Bool` for `bernoulliMeasure true false (1/4)` and `(1/3)` whenever `∫ X ∂P ≠ ∫ X ∂Q`.
  * `exists_mad_le_two_div_finiteMaxRelRatio`: proves the sharp amended bound with constant `2`
    for arbitrary distinct probability measures `P ≠ Q` on any finite space with measurable
    singletons.
  * `finiteMaxRelRatio_const_two_sharp`: proves that constant `2` is sharp by showing that for
    every `c < 2` there exist distinct probability measures on `Bool` violating the constant-`c`
    bound for all `X` with `∫ X ∂P ≠ ∫ X ∂Q`.

## Source & Attribution

- **Title**: *Lower bounds for the trade-off between bias and mean absolute deviation*
- **Author(s)**: Alexis Derumigny, Johannes Schmidt-Hieber
- **Copyright**: Copyright © 2023 Alexis Derumigny, Johannes Schmidt-Hieber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.11706 (`arXiv:2303.11706v2`); DOI: https://doi.org/10.1016/j.spl.2024.110182; Statistics and Probability Letters, Volume 213, 110182, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers the compiled LaTeX source
`main_StatsAndProbLetters.tex` (`\begin{document}` at line 194 to
`\end{document}` at line 671, excluding the `%`-commented draft lines 343–442). Every module is
verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
`sorry` or extra axioms, and all paper declarations reside in `namespace Papers.arxiv_2303_11706`.

* **Sections 1 and 5** (Motivation; Further extensions of the bias-variance trade-off) consist of
  expository context and literature surveys with no formal claims.
* **Sections 2, 3, and 4** are formalized in full, including the Gaussian white noise path-space
  model $P_{\sigma, f}$ on $C([0, 1], \mathbb{R})$ (`PaperLib.Probability.Gaussian.WhiteNoise.CameronMartin`),
  its exact Cameron–Martin Hellinger distance formula (eq. (9)), the abstract Hellinger–MAD lower
  bounds, the rescaling Lemma B.1 in $\beta$-Hölder spaces, and a concrete local-average increment
  estimator verifying joint satisfiability of the hypotheses of Theorem 4.1.
* **Formalization note on eq. (7)**: In Section 3, eq. (7) (lines 495–500) and line 537 omit a
  factor of `2` in the singleton-indicator MAD, so constant `1` does not hold when
  $E_P[X^*] \ne E_Q[X^*]$. Both a `Bool` counterexample and the sharp universal constant-`2` repair
  are included; see `## Formalization Notes`.

## Section-to-Module Map

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 2 (lines 294–331) | `BiasVarianceTradeoff.lean` | `hellingerDist`, Lemma 2.1 / eq. (1) (`sq_integral_sub_div_mul_inv_sub_le_variance_add`), eq. (2) (`model_sq_integral_sub_le_variance_add`), worst-case variance bounds, symmetric Bernoulli attainment witness |
| Section 3 (lines 444–485) | `BiasMadTradeoff.lean` | Lemma 3.1 / eq. (3) (`lintegral_abs_sub_mad_lower_bound`, `abs_sub_mad_lower_bound`), eq. (5) (`mean_centered_mad_lower_bound`), attainment remark (`abs_sub_mad_lower_bound_attainment`) |
| Section 3 (lines 488–494, 503–535) | `LikelihoodRatioMad.lean` | `densityAbsRatioDivMin`, $L^\infty$ likelihood-ratio bound (eq. (6): `mad_lower_bound_of_density_essSup_ennreal`, `mad_lower_bound_of_density_essSup`) |
| Section 3 (lines 495–501, 537–550) | `FiniteSpaceMad.lean` | `finiteMaxRelRatio`, `integral_abs_indicator_singleton_sub`, `Bool` counterexample (`not_exists_bernoulli_mad_le_inv_finiteMaxRelRatio`) and sharp constant-`2` repair (`exists_mad_le_two_div_finiteMaxRelRatio`, `finiteMaxRelRatio_const_two_sharp`), conditional-mean MAD reduction (`condMean_replacement_mad_le`) |
| Section 4 Hölder spaces (lines 580–582) | `HolderSmoothness.lean` | `holderFloor`, `HasHolderDerivsOn`, `eholderNormOn`, `holderNormOn`, `holderClass`, `holderBall`, bridge to `TauCeti.CkHolderSpace`, $L^2([0, 1])$ embedding |
| Section 4 rescaling & kernel (lines 614–620) | `HolderRescaling.lean` | Rescaling Lemma B.1 (`eholderNormOn_rescale_le`, `rescale_mem_holderBall`), smooth compactly supported kernel (`bumpKernel`) |
| Section 4 GWN trade-off (lines 554–642) | `GaussianWhiteNoiseTradeoff.lean` | `HasMedian` & quantile existence (`exists_hasMedian`), eqs. (9)–(10) (`gwn_ehellingerSq_eq`, `gwn_sqHellingerDist_eq`, `gwn_abs_sub_mad_lower_bound`), triangle-inequality $L^1$-risk comparison, Theorem 4.1 for mean & median centering |
| Section 4 witness (lines 584–596) | `LocalAverageEstimator.lean` | `localAvgEst`, Gaussian increment law, concrete estimator witness (`exists_localAvgEst_gwn_mad_lower_bound`) at $\beta = 1, R = 1, C = 1, x_0 = 1/2$ |

Concrete leaf modules: `Papers.arxiv_2303_11706.*` (`Papers/arxiv_2303_11706/*.lean`, no umbrella `.lean`).

## Building & Checking

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2303_11706.BiasVarianceTradeoff \
  Papers.arxiv_2303_11706.BiasMadTradeoff \
  Papers.arxiv_2303_11706.LikelihoodRatioMad \
  Papers.arxiv_2303_11706.FiniteSpaceMad \
  Papers.arxiv_2303_11706.HolderSmoothness \
  Papers.arxiv_2303_11706.HolderRescaling \
  Papers.arxiv_2303_11706.GaussianWhiteNoiseTradeoff \
  Papers.arxiv_2303_11706.LocalAverageEstimator
lake exe module-system \
  Papers.arxiv_2303_11706.BiasVarianceTradeoff \
  Papers.arxiv_2303_11706.BiasMadTradeoff \
  Papers.arxiv_2303_11706.LikelihoodRatioMad \
  Papers.arxiv_2303_11706.FiniteSpaceMad \
  Papers.arxiv_2303_11706.HolderSmoothness \
  Papers.arxiv_2303_11706.HolderRescaling \
  Papers.arxiv_2303_11706.GaussianWhiteNoiseTradeoff \
  Papers.arxiv_2303_11706.LocalAverageEstimator
lake exe axioms \
  --module Papers.arxiv_2303_11706.FiniteSpaceMad \
  --module Papers.arxiv_2303_11706.LocalAverageEstimator
```
