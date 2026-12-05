# Power Means of Random Variables and Characterizations of Distributions via Fractional Calculus

Lean 4 formalization of Kazuki Okamura and Yoshiki Otobe, *Power means of random variables and characterizations of distributions via fractional calculus* (`arXiv:2312.02698`, published in *Probability and Mathematical Statistics*, 44(1) (2024) 133–156, DOI `10.37190/0208-4147.00175`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following notes record three typographical discrepancies in the compiled LaTeX source (`main.tex`, `arXiv:2312.02698v2`, *Probability and Mathematical Statistics* 44(1) (2024) 133–156)—each accompanied by a compiling counterexample in `Papers.«arxiv-2312.02698».AppendixAndErrata` and its corrected statement in the corresponding module—together with explicit domain and regularity conditions required in Proposition A.1 and Example 4.3.

### 1. Sign of the Exponent in Corollary 2.7 (i) (`cor:neg-gen-real`, `main.tex:344`)

- **Source statement**: Corollary 2.7 (i) states
  $$\left.\frac{\partial^{1/p}}{\partial t^{1/p}} E\!\left[\exp\!\left(i \frac{t}{n} (X_1 + \alpha)^p\right)\right]^n\right|_{t=0} = (-i)^{1/p} E\!\left[\left(\frac{1}{n} \sum_{j=1}^n (X_j + \alpha)^p\right)^{1/p}\right]$$
  for $-1 \le p < 0$, $n \ge 2$, and $\alpha \in \mathbb{H}$.
- **Note**: Because $\alpha \in \mathbb{H}$ and $-1 \le p < 0$, the random variable $Z = \frac{1}{n} \sum_{j=1}^n (X_j + \alpha)^p$ takes values in $-\mathbb{H}$, so Theorem 2.5 (`thm:QAM-nega-upper`) applies with prefactor $(-i)^{-1/p}$ rather than $(-i)^{1/p}$.
- **Counterexample**: For $p = -1$, $n = 2$, $\alpha = i \in \mathbb{H}$, and $X_1 = X_2 = 0$ almost surely, the expected power mean is $i$ and the left-hand fractional derivative equals $1$, whereas $(-i)^{1/(-1)} \cdot i = i \cdot i = -1 \ne 1$. Formalized in `erratum_cor2_7_i_counterexample` (`Papers/arxiv-2312.02698/AppendixAndErrata.lean`); the corrected identity is proved in `leftFracDerivNeg_powerMean_real_shift` (`Papers/arxiv-2312.02698/NegativeOrder.lean`).

### 2. Branch-Cut Boundary $(-\infty, 0)$ in Lemma 3.2 (ii) (`lem:positive-basic-1`, `main.tex:407-410`)

- **Source statement**: Lemma 3.2 (ii) states that for $\lambda \in V$ ($\operatorname{Re}(\lambda) > 0$, $\operatorname{Re}(\lambda) \notin \mathbb{N}$) and any $-\overline{\mathbb{H}}$-valued random variable $Z$ with $E[|Z|^{\operatorname{Re}(\lambda)}] < \infty$,
  $$\left.\frac{\partial^\lambda}{\partial t^\lambda} E[\exp(i t Z)]\right|_{t=0} = i^\lambda E[Z^\lambda].$$
- **Note**: Under the paper's principal branch $\arg(z) \in (-\pi, \pi]$ (`main.tex:147`), points $z \in (-\infty, 0) \subset -\overline{\mathbb{H}}$ satisfy $\arg(z) = +\pi$ rather than $-\pi$, so $(-z)^\lambda = z^\lambda e^{-i\pi\lambda}$ rather than $z^\lambda e^{i\pi\lambda}$. Consequently, the identity requires $Z$ to avoid the branch cut $(-\infty, 0)$ (i.e. $\arg(Z) \ne \pi$ almost surely).
- **Counterexample**: For $\lambda = \frac{1}{2} + i \in V$ and $Z \equiv -1 \in -\overline{\mathbb{H}}$, the left-hand Marchaud derivative equals $(-i)^\lambda = e^{\pi/2 - i\pi/4}$ (norm $e^{\pi/2}$), whereas $i^\lambda E[Z^\lambda] = i^\lambda (-1)^\lambda = e^{-3\pi/2 + 3i\pi/4}$ (norm $e^{-3\pi/2} \ne e^{\pi/2}$). Formalized in `erratum_lem3_2_ii_counterexample` (`Papers/arxiv-2312.02698/AppendixAndErrata.lean`); the sharp statement away from $(-\infty, 0)$ is proved in `marchaudDerivPos_charFun_closedLowerHalfPlane` (`Papers/arxiv-2312.02698/PositiveOrder.lean`).

### 3. Scale Factor $\sigma^k$ and Range of $p$ in Equation `(5.7)` (`eq:t3`, `main.tex:888` and `893`)

- **Source statement**: For i.i.d. Student-$t_3$ random variables $X_1, \dots, X_n$ with location $\mu \in \mathbb{R}$, scale $\sigma > 0$, $\gamma = \mu + \sigma i$, $\alpha \in \mathbb{H}$, and $p < 0$, Equation `(5.7)` prints
  $$E\!\left[\left(\frac{1}{n}\sum_{j=1}^n (X_j + \alpha)^p\right)^{1/p}\right] = \frac{\gamma + \alpha}{\Gamma(-1/p)} \sum_{k=0}^n \binom{n}{k} \left(\frac{ip}{n(\gamma + \alpha)}\right)^k \Gamma\!\left(k - \frac{1}{p}\right),$$
  with leading coefficient $\frac{(n-1)! i^n}{n^n (\gamma + \alpha)^{n-1}}$ (`main.tex:893`).
- **Note**:
  1. Expanding the $n$-th power of the unnumbered characteristic-function display (`main.tex:877`), where the linear term in $t$ carries the factor $p \sigma (\gamma + \alpha)^{p-1}$, yields $\left(\frac{i p \sigma}{n(\gamma + \alpha)}\right)^k$ in `(5.7)` and leading coefficient $\frac{(n-1)! i^n \sigma^n}{n^n (\gamma + \alpha)^{n-1}}$ in `main.tex:893`; the factor $\sigma^k$ (respectively $\sigma^n$) was omitted when substituting `main.tex:877` into the unnumbered expansion at `main.tex:881` and the integral at `main.tex:884`.
  2. The identity $((\gamma + \alpha)^p)^{1/p - k} = (\gamma + \alpha)^{1 - pk}$ used to derive `(5.7)` from `main.tex:881` holds on the principal branch for $-1 \le p < 0$ (where $p \arg(\gamma + \alpha) \in (-\pi, 0)$), whereas for $p < -1$ the principal argument wraps modulo $2\pi$.
- **Counterexample**: For $\mu = 0$, $\sigma = 2$, $\alpha = i \in \mathbb{H}$, $p = -1$, and $n = 2$, the true expectation is $\frac{5}{3} i$, whereas `(5.7)` without $\sigma^k$ evaluates to $\frac{13}{6} i \ne \frac{5}{3} i$. Formalized in `erratum_eq5_13_studentT3_counterexample` (`Papers/arxiv-2312.02698/AppendixAndErrata.lean`); the corrected formula and polynomial non-constancy theorem are proved in `expect_powerMean_studentT3` and `not_const_expect_powerMean_studentT3` (`Papers/arxiv-2312.02698/ApplicationsStudentT3.lean`).

### 4. Branch-Cut Exclusion and Quotient Range in Proposition A.1 (`prop:frac-abs-compare`, `main.tex:1067-1074`)

- **Branch-cut exclusion on $-\overline{\mathbb{H}}$**: Under the principal branch $\arg(z) \in (-\pi, \pi]$, points $z \in (-\infty, 0) \subset -\overline{\mathbb{H}}$ satisfy $\arg(z) = +\pi$, so the phase-projection inequality fails for $-\overline{\mathbb{H}}$-valued random variables charging $(-\infty, 0)$ (for example, $P(Z = -1) = P(Z = -i) = 1/2$ at $p = 1/2$). Both `cos_mul_expect_norm_rpow_le_norm_expect_cpow` and `expect_norm_rpow_le_norm_expect_cpow_div_cos` (`Papers/arxiv-2312.02698/AppendixAndErrata.lean`) therefore include `(Z ω).arg ≠ Real.pi` in the `closedLowerHalfPlane` case.
- **Quotient range $|p| < 1$**: In the quotient form `expect_norm_rpow_le_norm_expect_cpow_div_cos`, the exponent is restricted to $|p| < 1$ because $\cos(\pm \pi/2) = 0$; the cleared-denominator form `cos_mul_expect_norm_rpow_le_norm_expect_cpow` holds for all $|p| \le 1$.

### 5. Injectivity and Strip Non-Blaschke Conditions in Example 4.3 (`exa:determine`, `main.tex:580-600`)

- **Example 4.3 (ii) (`isDeterminingSet_cayley_nonBlaschke`)**: The sequence $(z_n)$ in $\mathbb{H}_a$ is explicitly assumed injective (`hz_inj : Function.Injective z`) in `Papers/arxiv-2312.02698/CharacterizationNeg.lean` so that distinct indices yield distinct zeros in the Blaschke-divisor argument.
- **Example 4.3 (iii) (`isDeterminingSet_muntzSzasz`)**: The exponent sequence $(\lambda_n)$ in $U$ is explicitly assumed injective (`hlam_inj : Function.Injective lam`) and bounded in imaginary part inside a horizontal half-strip $|\operatorname{Im}(\lambda_n)| < B$ (`hlam_im : ∀ n, |(lam n).im| < B`) whose conformal disk image `cayleyHalfStripToDisk B (lam n)` violates the Blaschke condition (`¬ Complex.IsBlaschkeSeq (fun n ↦ cayleyHalfStripToDisk B (lam n))`), matching the bounded-strip hypothesis $\sup_{n \ge 1} |\operatorname{Im}(\lambda_n)| < +\infty$ in `main.tex:597`.

## Source & Attribution

- **Title**: *Power means of random variables and characterizations of distributions via fractional calculus*
- **Author(s)**: Kazuki Okamura, Yoshiki Otobe
- **Copyright**: Copyright © 2023 Kazuki Okamura, Yoshiki Otobe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02698v2 (`arXiv:2312.02698v2`); DOI: https://doi.org/10.37190/0208-4147.00175; Probability and Mathematical Statistics, 44(1) (2024) 133-156
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live in `namespace Papers.«arxiv-2312.02698»` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers Sections 1–5 and Appendix A of `arXiv:2312.02698`:

- **Section 1 (Preliminaries & Complex Power Means)**: Half-plane and vertical-strip domains, principal-branch complex power inequalities and power-composition identities, complex-argument Gamma identities, and complex power means `complexPowerMean`.
- **Section 2 (Negative-Order Fractional Derivatives)**: Left fractional derivatives of order $\lambda \in \mathbb{C}$ with $\operatorname{Re}(\lambda) < 0$, characteristic-function formulas on $\mathbb{H}$ and $-\mathbb{H}$, integral representations for shifted real random variables, and fractional differentiation and continuity on $[-1, 0]$ of expected complex power means (with the repaired prefactor $(-i)^{-1/p}$ in Corollary 2.7 (i); see `## Formalization Notes`).
- **Section 3 (Positive-Order Marchaud Fractional Derivatives)**: Marchaud left fractional derivatives for $\operatorname{Re}(\lambda) > 0$, characteristic-function formulas on $\overline{\mathbb{H}}$ and $\overline{-\mathbb{H}} \setminus (-\infty, 0)$ (see `## Formalization Notes` regarding the branch cut $(-\infty, 0)$), integral representations for shifted real random variables, and fractional differentiation and continuity on $[0, 1]$ of expected complex power means.
- **Section 4 (Characterizations of Distributions on $\mathbb{R}$)**: Holomorphicity of fractional moment transforms in the exponent and complex shift, determining sets (via accumulation points, non-Blaschke Cayley sequences on $\mathbb{H}_a$, and Müntz–Szász sequences on $U$), and uniqueness theorems for Borel probability measures on $\mathbb{R}$ in both negative-order (moment-free) and positive-order ($L^M$) regimes.
- **Section 5 (Applications)**: Exact expectations of complex power means for Cauchy distributions (Theorem 5.1), Student-$t_3$ distributions (Section 5.2, with the scale factor $\sigma^k$ restored and polynomial non-constancy in $p$; see `## Formalization Notes`), and Poincaré distributions on $\mathbb{H}$ (Proposition 5.3, Theorem 5.4, Lemma 5.5).
- **Appendix A (Fractional Absolute Moment Comparisons & Geometric Mean SLLN)**: Sharp upper bounds comparing $E[|Z|^p]$ and $|E[Z^p]|$ (Propositions A.1 and A.2, Remark A.3), the normalized fractional-power product martingale, and the strong law of large numbers for geometric means.

Standard measurability and integrability side conditions left implicit in the prose are stated explicitly as hypotheses on the relevant theorems.

## Module Map

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 | `Papers.«arxiv-2312.02698».Basic` | `upperHalfPlane`, `lowerHalfPlane`, `closedUpperHalfPlane`, `closedLowerHalfPlane`, `leftHalfPlane`, `rightHalfPlane`, `leftHalfStrip`, `rightHalfStrip`, `norm_cpow_le_im_rpow`, `integral_cpow_mul_exp_I_mul_upperHalfPlane`, `complexPowerMean`, `tendsto_complexPowerMean_nhdsWithin_zero` |
| Section 2 | `Papers.«arxiv-2312.02698».NegativeOrder` | `leftFracDerivNeg`, `leftFracDerivNeg_charFun_upperHalfPlane`, `leftFracDerivNeg_charFun_lowerHalfPlane`, `expect_add_cpow_eq_integral_charFun_neg`, `leftFracDerivNeg_powerMean_upperHalfPlane`, `continuousAt_expect_complexPowerMean_neg`, `leftFracDerivNeg_powerMean_real_shift`, `continuousOn_expect_complexPowerMean_real_shift` |
| Section 3 | `Papers.«arxiv-2312.02698».PositiveOrder` | `integral_one_sub_exp_I_mul_div_cpow`, `marchaudDerivPos`, `leftFracDerivPos`, `marchaudDerivPos_charFun_closedUpperHalfPlane`, `marchaudDerivPos_charFun_closedLowerHalfPlane`, `expect_add_cpow_eq_integral_charFun_pos`, `leftFracDerivPos_powerMean_closedUpperHalfPlane`, `continuousOn_expect_complexPowerMean_pos`, `leftFracDerivPos_powerMean_shift`, `continuousOn_expect_complexPowerMean_shift` |
| Section 4 (Negative Order) | `Papers.«arxiv-2312.02698».CharacterizationNeg` | `differentiableOn_expect_cpow_leftHalfStrip`, `deriv_expect_cpow_leftHalfStrip`, `differentiableOn_expect_add_cpow_neg`, `deriv_expect_add_cpow_neg`, `fracMomentTransform`, `IsDeterminingSet`, `isDeterminingSet_of_accPt`, `isDeterminingSet_cayley_nonBlaschke`, `isDeterminingSet_muntzSzasz`, `ProbabilityMeasure.eq_of_fracMomentTransform_neg_shift`, `ProbabilityMeasure.eq_of_fracMomentTransform_neg_exp` |
| Section 4 (Positive Order) | `Papers.«arxiv-2312.02698».CharacterizationPos` | `differentiableOn_expect_cpow_rightHalfStrip`, `deriv_expect_cpow_rightHalfStrip`, `differentiableOn_expect_add_cpow_pos`, `deriv_expect_add_cpow_pos`, `ProbabilityMeasure.eq_of_fracMomentTransform_pos_shift`, `ProbabilityMeasure.eq_of_fracMomentTransform_pos_exp` |
| Section 5 | `Papers.«arxiv-2312.02698».Applications` (`ApplicationsCauchy`, `ApplicationsStudentT3`, `ApplicationsPoincareBasic`, `ApplicationsPoincare`) | `expect_powerMean_cauchy_neg`, `studentT3Measure`, `expect_add_cpow_studentT3`, `charFun_add_cpow_studentT3`, `expect_powerMean_studentT3`, `not_const_expect_powerMean_studentT3`, `PoincareParam`, `poincareMeasure`, `halfCharFun_poincare`, `integrable_exp_norm_poincare`, `expect_cpow_poincare`, `integrable_exp_norm_cpow_poincare`, `expect_powerMean_poincare` |
| Appendix A & Formalization notes | `Papers.«arxiv-2312.02698».AppendixAndErrata` | `cos_mul_expect_norm_rpow_le_norm_expect_cpow`, `expect_norm_rpow_le_norm_expect_cpow_div_cos`, `expect_norm_rpow_le_norm_expect_cpow_div_cos_complex`, `remark_A3_sharpness`, `remark_A3_zero_expect`, `geomMeanMartingale`, `expect_geomMeanMartingale`, `tendsto_geomMean_ae`, `erratum_cor2_7_i_counterexample`, `erratum_lem3_2_ii_counterexample`, `erratum_eq5_13_studentT3_counterexample` |
