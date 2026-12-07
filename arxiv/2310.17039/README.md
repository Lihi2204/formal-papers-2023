# Formalization of `arXiv:2310.17039v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Javier Chico Vázquez and Andrew J. Horning, *The limiting distribution of a random variable transformed by Chebyshev Polynomials*, [`arXiv:2310.17039v1`](https://arxiv.org/abs/2310.17039) (2023-10-25).

## Formalization Notes

All line references below refer to the compiled LaTeX source `main.tex` in [`arXiv:2310.17039v1`](https://arxiv.org/abs/2310.17039) (2023-10-25).

### 1. Missing Positivity Hypothesis $k \ge 1$ in Lemma 3.2 and Theorem 5.1 ("The invariant measure")

- **Source location**: `main.tex`, Lemma 3.2 (lines 101–120) and Theorem 5.1 ("The invariant measure", lines 151–163).
- **Issue**: Both statements quantify over integer degree $k$ without requiring $k \ge 1$. For $k = 0$, $T_0(X) = 1$ identically, so the pushforward law of $T_0(X)$ is the Dirac point mass $\delta_1$ (`Measure.dirac 1`), which has no density with respect to Lebesgue measure; moreover, the formula $f_{\Psi_0}(\psi) = \frac{1}{0} f_X(\cos(\psi/0))\sin(\psi/0)$ divides by zero, and the empty sum for $k = 0$ evaluates to $0$ rather than a probability density.
- **Formalization repair**: Both `hasLaw_chebyshevT_of_hasLaw_withDensity` / `hasPDF_chebyshevT_of_hasLaw_withDensity` (`ChebyshevLaw.lean`) and `invariant_measure_chebyshevT` / `invariant_measure_shifted_beta` (`InvariantMeasure.lean`) include the explicit hypothesis `(hk : 1 ≤ k)`. The degeneracy at $k = 0$ is formally verified in `erratum_deg_zero_degenerate` (`Errata.lean`).

### 2. Unguarded Division by $\sin(x/2)$ in Trigonometric Sums (Eq. (2.4))

- **Source location**: `main.tex`, Section 2, Eq. (2.4) (lines 76–77).
- **Issue**: The identities
  $$\sum_{j=1}^n \cos(jx) = \frac{\sin(nx/2)\cos((n+1)x/2)}{\sin(x/2)}, \qquad \sum_{j=1}^n \sin(jx) = \frac{\sin(nx/2)\sin((n+1)x/2)}{\sin(x/2)}$$
  are stated without excluding points where $\sin(x/2) = 0$ (i.e., $x \in 2\pi\mathbb{Z}$). At $x = 0$ and $n = 1$, the left-hand side of the cosine sum equals $\cos(0) = 1$, whereas the right-hand side has vanishing denominator $\sin(0/2) = 0$.
- **Formalization repair**: `sum_cos_eq` and `sum_sin_eq` (`Preliminaries.lean`) include the hypothesis `(hsin : Real.sin (x / 2) ≠ 0)`. The counterexample at $x = 0, n = 1$ is formally proved in `erratum_sum_cos_degenerate_at_zero` (`Errata.lean`).

### 3. Notation Typo $\beta_k = \cos^{-1}(z)$ in Series Expansion

- **Source location**: `main.tex`, Section 5, line 195.
- **Issue**: Line 195 writes *"defining $\beta_k = \cos^{-1}(z)$ as before and $x_k = \frac{2\pi}{k}$"*, whereas lines 193 and 197 use $\beta_k$ for $\frac{\cos^{-1}(z)}{k}$ (while $x_k j = \frac{2\pi j}{k}$ already includes the $1/k$ scaling).
- **Formalization repair**: `ModeExpansion.lean` uses the exact scaled angle `Real.arccos z / (2 * (m : ℝ))` (where $k = 2m$) throughout `chebyshevModeSum` and `chebyshevSumEven_eq_tsum_modeSum`.

### 4. Omitted Summation and Mode Coefficients in Eq. (5.3)

- **Source location**: `main.tex`, Section 5, Eq. (5.3) (lines 234–238).
- **Issue**: When reassembling the mode-by-mode expressions into Eq. (5.3) for $S_k(z)$, the source omits both the $\mu_0$ factor on the $l = 0$ term and the $\sum_{l=2}^\infty \mu_l$ summation/coefficient on the $l \ge 2$ term (writing a free variable $l$ on the right-hand side).
- **Formalization repair**: `chebyshevSumEven_eq_tsum_modeSum` (`ModeExpansion.lean`) formalizes the exact series identity
  $$S_{2m}(z) = \sum_{l=0}^\infty \mu_l \, I_{2m, l}(z)$$
  with each mode $I_{2m, l}(z)$ evaluated in `chebyshevModeSum_zero` ($l = 0$), `chebyshevModeSum_one` ($l = 1$), and `chebyshevModeSum_ge_two` ($l \ge 2$).

### 5. Resonant Denominators ($2m \le l + 1$) and Quantitative Summability Condition in Section 3.1 / Section 5

- **Source location**: `main.tex`, Section 3.1 (lines 122–131) and Section 5 (lines 213–216, 234–238).
- **Issue**:
  1. The four-sine closed form for $I_{2m, l}(z)$ has denominator $2k \sin\bigl(\frac{\pi}{k}(l+1)\bigr) \sin\bigl(\frac{\pi}{k}(1-l)\bigr)$. For a fixed $k = 2m$, whenever $2m \mid (l + 1)$ or $2m \mid (l - 1)$ (in particular at the resonance $2m = l + 1$), one of the sine factors in the denominator vanishes, even though the finite trigonometric sum $I_{2m, l}(z)$ is well-defined and bounded by $1$ for all $m \ge 1, l \ge 0$.
  2. In Section 3.1 (lines 126–128), the source derives the quadratic convergence rate $S_{2m}(z) - \frac{1}{\pi} = \mathcal{O}((2m)^{-2})$ while stating only $\sum_{l=0}^\infty |\mu_l| < \infty$ in Section 3 (line 87). While the pointwise and distributional convergence theorems (`tendsto_chebyshevSumEven`, `tendsto_chebyshevSum`, `tendsto_chebyshevTransformedPDFReal`, `tendsto_probabilityMeasure_chebyshevT`, `tendstoInDistribution_chebyshevT`) hold under `(hsum : Summable μ)` alone (via dominated convergence), the quantitative $\mathcal{O}((2m)^{-2})$ asymptotic bound requires finite second Chebyshev moments $\sum_{l=0}^\infty l^2 |\mu_l| < \infty$ so that the linear-in-$l$ trigonometric remainder bounds are summable uniformly in $m$.
- **Formalization repair**: `chebyshevModeSum_ge_two` (`ModeExpansion.lean`) includes the non-resonance hypothesis `(hml : l + 1 < 2 * m)` (and `erratum_modeSum_resonance_denominator` in `Errata.lean` exhibits the vanishing denominator at $l = 3, m = 2$). The convergence theorems `tendsto_chebyshevSumEven` and `tendstoInDistribution_chebyshevT` (`Convergence.lean`) require only `(hsum : Summable μ)`. For Section 3.1, `asymptotic_chebyshevSumEven` (`Convergence.lean`) proves the $\mathcal{O}((2m)^{-2})$ rate under `Summable (fun l : ℕ ↦ (l : ℝ) ^ 2 * ‖μ l‖)` (satisfied e.g. when $f_X \in C^4([-1, 1])$), while `asymptotic_chebyshevSumEven_two_term` and `asymptotic_chebyshevSumEven_two_term_cos_sq` (`Convergence.lean`) prove the full explicit two-term expansion with $\mathcal{O}((2m)^{-4})$ remainder under the fourth-moment summability hypothesis `Summable (fun l : ℕ ↦ (l : ℝ) ^ 4 * ‖μ l‖)` (satisfied e.g. when $f_X \in C^6([-1, 1])$ or $f_X$ is analytic on $[-1, 1]$, and verified on concrete witnesses in `Errata.lean`).

### 6. Domain-Shift Convention for $\mathrm{Beta}(1/2, 1/2)$ in Theorem 5.1

- **Source location**: `main.tex`, Section 3 (line 96) and Section 5, Theorem 5.1 ("The invariant measure", lines 151–155).
- **Issue**: In Section 5 (lines 151–155), the paper writes $X \sim \mathrm{Beta}(1/2, 1/2)$ for the distribution on $[-1, 1]$ with density $(\pi\sqrt{1 - x^2})^{-1}$, whereas Section 3 (line 96) clarifies that $\Gamma = 2Y - 1$ for $Y \sim \mathrm{Beta}(1/2, 1/2)$ supported on $[0, 1]$.
- **Formalization repair**: `InvariantMeasure.lean` proves both formulations for all $k \ge 1$: `invariant_measure_chebyshevT` directly for `ProbabilityTheory.equilibriumArcsineMeasure` on $[-1, 1]$, and `invariant_measure_shifted_beta` for $2Y - 1$ with $Y \sim \mathrm{Beta}(1/2, 1/2)$ on $[0, 1]$ (via `equilibriumArcsineMeasure_eq_map_arcsineMeasure` and `arcsineMeasure_eq_betaMeasure`).

### 7. Even-Degree Restriction in Section 3.1 Two-Term Asymptotic Expansion

- **Source location**: `main.tex`, Section 3.1 (lines 122–131) and Section 5 (lines 191, 234–239).
- **Issue**: Section 3.1 states the two-term asymptotic expansion for $S_k(z)$ by expanding the general-case expression from Section 5 (derived on line 191 under the assumption $k = 2m$ is even). For odd degrees $k = 2m + 1$, even on the uniform density $f_X(x) = \frac{1}{2}\mathbf{1}_{[-1, 1]}(x)$ ($\mu_0 = 1/2$, $\mu_l = 0$ for $l \ge 1$) at $z = 1/2$, the $k^{-2}$ coefficient of $S_{2m+1}(z) - \frac{1}{\pi}$ is $\frac{1}{2}\bigl(\frac{\pi}{3} - \frac{(\arccos z)^2 + (\pi - \arccos z)^2}{2\pi}\bigr) = \frac{\pi}{36}$ rather than $\frac{1}{2}\bigl(\frac{\pi}{3} - \frac{(\pi - \arccos z)^2}{\pi}\bigr) = -\frac{\pi}{18}$ (and odd Chebyshev modes $\mu_{2l+1}$ also contribute at order $k^{-2}$ when $k$ is odd).
- **Formalization repair**: `asymptotic_chebyshevSumEven_two_term` and `asymptotic_chebyshevSumEven_two_term_cos_sq` (`Convergence.lean`) prove the exact Section 3.1 two-term expansion for even degrees $k = 2m$, while `erratum_asymptotic_odd_uniform_ne` (`Errata.lean`) formally verifies that the same expansion fails for odd degrees $k = 2m + 1$ on `uniformIccPDFReal` at $z = 1/2$.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from: Javier Chico Vázquez, Andrew J. Horning, *"The limiting distribution of a random variable transformed by Chebyshev Polynomials"*, `arXiv:2310.17039v1`, https://arxiv.org/abs/2310.17039. Original paper copyright © 2023 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and proofs translated and formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no endorsement by the original authors is implied.

## Architecture & Canonical Upstream Carriers

All formalization declarations live strictly inside `namespace Papers.arxiv_2310_17039` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Chebyshev polynomials & orthogonality measure**: `Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.T_real_cos`, `Polynomial.Chebyshev.measureT`, `TauCeti.chebyshevMeasureT_eq_withDensity`.
- **Equilibrium arcsine & Beta$(1/2, 1/2)$ laws & affine pushforwards**: `ProbabilityTheory.equilibriumArcsineDensity`, `ProbabilityTheory.equilibriumArcsineMeasure`, `ProbabilityTheory.equilibriumArcsineProbMeasure`, `ProbabilityTheory.equilibriumArcsineMeasure_eq_map_arcsineMeasure`, `ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)`, `TauCeti.Probability.arcsineMeasure`, `TauCeti.Probability.arcsineMeasure_eq_betaMeasure`.
- **Probability densities, Scheffé's theorem & convergence in distribution**: `MeasureTheory.HasPDF`, `MeasureTheory.pdf`, `ProbabilityTheory.HasLaw`, `TauCeti.Probability.hasPDF_of_hasLaw_withDensity`, `MeasureTheory.tendsto_probabilityMeasure_withDensity_of_tendsto_ae` (Scheffé's lemma), `MeasureTheory.TendstoInDistribution`, `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto`.

### Module Overview

| Module | Contents |
|:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2310_17039/Preliminaries.lean) | Chebyshev polynomial trigonometric formula (Eq. (2.1)), orthogonality, integral formula (Eq. (2.3)), three-term recurrence, and trigonometric sums (Eq. (2.4)) |
| [`TransformedDensity.lean`](Papers/arxiv_2310_17039/TransformedDensity.lean) | Densities of $\Theta = \arccos(X)$ and $\Psi_k = k \arccos(X)$, branch sums $S_{2m}(z)$ and $S_k(z)$, and candidate transformed density $f_k(z)$ |
| [`ChebyshevLaw.lean`](Papers/arxiv_2310_17039/ChebyshevLaw.lean) | Exact pushforward law and `HasPDF` witness for $T_k(X)$ (`1 ≤ k`, Lemma 3.2 and Section 7 Appendix) |
| [`InvariantMeasure.lean`](Papers/arxiv_2310_17039/InvariantMeasure.lean) | Invariance of `ProbabilityTheory.equilibriumArcsineMeasure` (and shifted $\mathrm{Beta}(1/2, 1/2)$) under $T_k$ (Theorem 5.1, Section 5) |
| [`ModeExpansion.lean`](Papers/arxiv_2310_17039/ModeExpansion.lean) | Normalization constraint (Eq. (5.1)), series-sum exchange (Eq. (5.3)), closed-form mode sums $I_{2m, l}(z)$, and mode-wise limits as $m \to \infty$ |
| [`Convergence.lean`](Papers/arxiv_2310_17039/Convergence.lean) | Theorem 3.1 (Eq. (3.1)) proving weak and distributional convergence of $T_k(X)$ to `ProbabilityTheory.equilibriumArcsineMeasure` (and shifted $\mathrm{Beta}(1/2, 1/2)$) as $k \to \infty$, plus the Section 3.1 two-term asymptotic expansion and $\mathcal{O}(1/k^2)$ convergence rate |
| [`Errata.lean`](Papers/arxiv_2310_17039/Errata.lean) | Counterexamples illustrating the boundary hypotheses in `## Formalization Notes` (including `erratum_asymptotic_odd_uniform_ne`) and non-vacuity witnesses (`uniformIccPDFReal`, `linearIccPDFReal`) |

## Paper-to-Lean Fidelity Table

| Source Location (`main.tex`, `arXiv:2310.17039v1`) | Source Item | Lean Declaration (`Papers.arxiv_2310_17039.*`) | Carriers | Hypotheses / Strengthening | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 2, Eq. (2.1) (l. 64) | $T_k(x) = \cos(k \arccos(x))$ | `chebyshevT_eq_cos_arccos` | `Polynomial.Chebyshev.T`, `Real.cos`, `Real.arccos` | $x \in [-1, 1]$ | Proved | Exact identity on $[-1, 1]$ |
| Sec. 2, Eq. (2.2) (l. 67) | Orthogonality $\int_{-1}^1 T_k(x) T_l(x) w(x)\,dx = 0$ | `chebyshevT_orthogonal` | `Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.measureT` | $k \neq l$ | Proved | Bridged to `measureT` |
| Sec. 2, Eq. (2.3) (l. 71) | $\int_{-1}^1 T_k(x)\,dx$ piecewise formula | `integral_chebyshevT_Icc` | `Polynomial.Chebyshev.T`, `intervalIntegral` | None ($k \in \mathbb{N}$) | Proved | Exact cases $k = 1$ and $k \neq 1$ |
| Sec. 2, Eq. (2.4) (ll. 76–77) | Trigonometric Dirichlet sums $\sum_{j=1}^n \cos(jx)$, $\sum_{j=1}^n \sin(jx)$ | `sum_cos_eq`, `sum_sin_eq` | `Finset.Icc`, `Real.sin`, `Real.cos` | $\sin(x/2) \neq 0$ | Proved | Guards removable singularity at $x \in 2\pi\mathbb{Z}$ (Note 2) |
| Sec. 3, Theorem 3.1, Eq. (3.1) (ll. 86–93) | $T_k(X) \xrightarrow{d} \Gamma$ with $f_\Gamma(z) = \frac{1}{\pi\sqrt{1-z^2}}$ | `tendstoInDistribution_chebyshevT`, `tendsto_probabilityMeasure_chebyshevT` | `ProbabilityTheory.equilibriumArcsineMeasure`, `ProbabilityTheory.HasLaw`, `MeasureTheory.TendstoInDistribution`, `ProbabilityMeasure` | `Summable μ` | Proved | Proved via `tendsto_tsum_of_dominated_convergence` + Scheffé's theorem under `Summable μ` alone |
| Sec. 3, Shifted Beta remark (l. 96) | $\Gamma = 2Y - 1$ for $Y \sim \mathrm{Beta}(1/2, 1/2)$ | `tendstoInDistribution_chebyshevT_shifted_beta` | `ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)`, `ProbabilityTheory.equilibriumArcsineMeasure` | Same as Theorem 3.1 (`Summable μ`) | Proved | Uses `equilibriumArcsineMeasure_eq_map_arcsineMeasure` and `arcsineMeasure_eq_betaMeasure` |
| Sec. 3, Lemma 3.2 & Sec. 7 Appendix (ll. 101–120, 276–324) | Analytic PDF $f_k(z)$ of $T_k(X)$ for even and odd $k$ | `hasLaw_chebyshevT_of_hasLaw_withDensity`, `hasPDF_chebyshevT_of_hasLaw_withDensity`, `pdf_chebyshevT_even`, `pdf_chebyshevT_odd` | `MeasureTheory.HasPDF`, `ProbabilityTheory.HasLaw`, `volume.withDensity` | $1 \le k$ | Proved | Repairs $k = 0$ degeneracy (`Measure.dirac 1`, Note 1) |
| Sec. 3.1, Asymptotic analysis (ll. 122–131) | $S_{2m}(z) = \frac{1}{\pi} + \frac{1}{(2m)^2}\bigl(\frac{\pi}{3} - \frac{(\pi - \arccos z)^2}{\pi}\bigr)\sum_{l=0}^\infty \mu_{2l} + \mathcal{O}((2m)^{-4})$ | `asymptotic_chebyshevSumEven_two_term`, `asymptotic_chebyshevSumEven_two_term_cos_sq`, `asymptotic_chebyshevSumEven` | `Asymptotics.IsBigO`, `Filter.atTop`, `tsum` | $z \in (-1, 1)$, `Summable (fun l ↦ (l : ℝ) ^ 4 * ‖μ l‖)` (and `l ^ 2` for $\mathcal{O}((2m)^{-2})$) | Proved | Full two-term expansion with $\mathcal{O}((2m)^{-4})$ remainder for even degrees (Notes 5 & 7) |
| Sec. 5, Theorem 5.1 ("The invariant measure", ll. 151–163) | Invariance of $\mathrm{Beta}(1/2, 1/2)$ / arcsine law under $T_k$ | `invariant_measure_chebyshevT`, `invariant_measure_shifted_beta` | `ProbabilityTheory.equilibriumArcsineMeasure`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)` | $1 \le k$ | Proved | Proved for both even and odd $k \ge 1$ (Note 6) |
| Sec. 5, Eq. (5.1) (ll. 174–181) | Normalization $2\mu_0 + \sum_{l=2}^\infty \mu_l \frac{(-1)^l + 1}{1 - l^2} = 1$ | `chebyshevNormalization_constraint` | `Summable`, `tsum` | `Summable μ`, $\int_{-1}^1 f_X = 1$ | Proved | Dominated convergence on $[-1, 1]$ |
| Sec. 5, Mode expansion & Eq. (5.3) (ll. 191–239) | Series exchange $S_{2m}(z) = \sum_{l=0}^\infty \mu_l I_{2m, l}(z)$ and closed forms for $l=0, 1, \ge 2$ | `chebyshevSumEven_eq_tsum_modeSum`, `chebyshevModeSum_zero`, `chebyshevModeSum_one`, `chebyshevModeSum_ge_two`, `tendsto_chebyshevModeSum` | `chebyshevModeSum`, `tsum`, `Filter.Tendsto` | $l + 1 < 2m$ for four-sine formula | Proved | Restores omitted $\mu_0$ and $\sum_{l=2}^\infty \mu_l$ factors (Note 4) and resonance bound (Note 5) |
| Sec. 6, Eq. (6.1) (ll. 269–273) | Three-term recurrence $T_{k+1}(x) = 2x T_k(x) - T_{k-1}(x)$ | `chebyshevT_three_term_recurrence` | `Polynomial.Chebyshev.T` | None | Proved | Exact polynomial identity |
| Sec. 7 Appendix, Eq. (7.3) (ll. 325–333) | Pointwise limit $\lim_{k \to \infty} S_k(z) = \frac{1}{\pi}$ | `tendsto_chebyshevSumEven`, `tendsto_chebyshevSum`, `tendsto_chebyshevTransformedPDFReal` | `ProbabilityTheory.equilibriumArcsineDensity`, `Filter.Tendsto`, `nhds` | $z \in (-1, 1)$, `Summable μ` | Proved | Both even and odd subsequences unified under `Summable μ` |

## Verification

All declarations compile cleanly with zero `sorry`s and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2310_17039'
lake exe axioms --module 'Papers.arxiv_2310_17039'
```
