# Arithmetic of a certain semigroup of probability distributions on the group $\mathbb{R}\times \mathbb{Z}(2)$

Lean 4 formalization of Gennadiy Feldman, *Arithmetic of a certain semigroup of probability distributions on the group $\mathbb{R}\times \mathbb{Z}(2)$* (`arXiv:2312.08637`, accepted in *Journal of Mathematical Physics, Analysis, Geometry*, 2023).

## Formalization Notes

Source: Gennadiy Feldman, *Arithmetic of a certain semigroup of probability distributions on the group $\mathbb{R}\times \mathbb{Z}(2)$*, `arXiv:2312.08637` (`main.tex`).

### 1. Omitted $\kappa = 0$ Case in Lemma 2.1 (`main.tex`, lines 202–209)

#### Statement in Source

Lemma 2.1 considers the function on $\mathbb{R} \times \mathbb{Z}(2)$ defined by
$$
f(s, l) = \begin{cases}
\exp\{-\sigma s^2 + i\beta s\}, & s \in \mathbb{R},\ l = 0, \\
\kappa\exp\{-\sigma' s^2 + i\beta' s\}, & s \in \mathbb{R},\ l = 1,
\end{cases}
$$
where $\sigma \ge 0$, $\sigma' \ge 0$, and $\beta, \beta', \kappa \in \mathbb{R}$, and asserts that the associated signed measure $\mu$ on $\mathbb{R} \times \mathbb{Z}(2)$ is a nonnegative measure if and only if either
- Condition `(5)` (`Cond15_3`): $0 < \sigma' < \sigma$ and $0 < |\kappa| \le \sqrt{\sigma'/\sigma}\exp\{-(\beta-\beta')^2/(4(\sigma-\sigma'))\}$, or
- Condition `(6)` (`Cond15_4`): $\sigma = \sigma'$, $\beta = \beta'$, and $|\kappa| \le 1$.

#### Mathematical Issue

When $\kappa = 0$, $f(s, 0) = \exp\{-\sigma s^2 + i\beta s\}$ and $f(s, 1) = 0$ is the characteristic function of the probability distribution $\gamma * m_{\mathbb{Z}(2)}$ on $\mathbb{R} \times \mathbb{Z}(2)$ (where $\gamma$ is the Gaussian distribution on $\mathbb{R}$ with parameters $(\beta, \sigma)$, or $E_\beta$ if $\sigma = 0$, and $m_{\mathbb{Z}(2)}$ is the Haar probability measure on $\mathbb{Z}(2)$), regardless of the values of $\sigma' \ge 0$ and $\beta' \in \mathbb{R}$. Indeed, the proof in `main.tex` (lines 214–217) explicitly handles $\kappa = 0$ first before assuming $\kappa \ne 0$. Consequently, whenever $\kappa = 0$ and $(\sigma, \beta) \ne (\sigma', \beta')$, $\mu$ is a genuine nonnegative measure even though neither `(5)` nor `(6)` holds.

#### Counterexample and Adjusted Formulation

- **Counterexample**: `Papers.arxiv_2312_08637.erratum_lem6_counterexample` in [`Papers/arxiv_2312_08637/MainTheorem.lean`](Papers/arxiv_2312_08637/MainTheorem.lean) instantiates $(\sigma, \sigma', \beta, \beta', \kappa) = (1, 0, 0, 0, 0)$ and proves:
  `0 ≤ thetaSignedMeasure 1 0 0 0 0 ∧ ¬ Cond15_3 1 0 0 0 0 ∧ ¬ Cond15_4 1 0 0 0 0`.
- **Formalization**: `Papers.arxiv_2312_08637.zero_le_thetaSignedMeasure_iff` in [`Papers/arxiv_2312_08637/SignedMeasureLemma.lean`](Papers/arxiv_2312_08637/SignedMeasureLemma.lean) establishes the exact equivalence for all $\sigma, \sigma' \ge 0$ and $\beta, \beta', \kappa \in \mathbb{R}$:
  `0 ≤ thetaSignedMeasure σ σ' β β' κ ↔ κ = 0 ∨ Cond15_3 σ σ' β β' κ ∨ Cond15_4 σ σ' β β' κ`.

## Source & Attribution

- **Title**: Arithmetic of a certain semigroup of probability distributions on the group $\mathbb{R}\times \mathbb{Z}(2)$
- **Author**: Gennadiy Feldman
- **Source**: `arXiv:2312.08637` (<https://arxiv.org/abs/2312.08637>)
- **License**: CC0 1.0 Universal Public Domain Dedication (<http://creativecommons.org/publicdomain/zero/1.0/>, legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>). The author has dedicated the source work to the public domain by waiving all copyright and related rights worldwide to the extent allowed by law.
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from `arXiv:2312.08637`. In accordance with CC0 1.0 §4, this work is provided as-is without warranties of any kind, and no endorsement by the original author is implied.

## Scope

Every definition, lemma, proposition, remark, corollary, and theorem in `main.tex` (Sections 1–3, lines 1–767) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.Measure (ℝ × ZMod 2)`, `MeasureTheory.Measure.conv`, `MeasureTheory.Measure.convolutionPower`, `MeasureTheory.SignedMeasure`, `ProbabilityTheory.gaussianReal`, and entire functions of growth order `≤ 2`). All proofs are complete (`0` `sorry`s) and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One minor omission in the statement of Lemma 2.1 (`\kappa = 0` when `(\sigma, \beta) \ne (\sigma', \beta')`) is documented with a verified counterexample and sharp characterization in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2312_08637.lean`](Papers/arxiv_2312_08637/): Root umbrella importing all modules below.
- [`Papers/arxiv_2312_08637/Defs.lean`](Papers/arxiv_2312_08637/Defs.lean): Group characters and Fourier transform on `ℝ × ZMod 2`, Fourier uniqueness (`ext_of_charFunRZ2`), Gaussian and `ZMod 2` embeddings, arithmetic semigroup predicates (`IsFactor`, `IsDegenerate`, `IsIndecomposable`, `IsDecomposable`, `IsShiftInfinitelyDivisible`), the semigroup `Θ` (`InTheta`), and parameter conditions (`Cond15_3`, `Cond15_4`, `Cond11_12_7`, `Cond14_12_2`).
- [`Papers/arxiv_2312_08637/SignedMeasureLemma.lean`](Papers/arxiv_2312_08637/SignedMeasureLemma.lean): Explicit Jordan construction `thetaSignedMeasure`, sharp nonnegativity characterization `zero_le_thetaSignedMeasure_iff` (Lemma 2.1), probability measure realization `exists_probMeasure_thetaCharFun`, and convolution closure `InTheta.conv` and `InTheta.convolutionPower` (Section 2, following Definition 2.2).
- [`Papers/arxiv_2312_08637/CramerReal.lean`](Papers/arxiv_2312_08637/CramerReal.lean): Fourier–Laplace extension of probability measures with Gaussian decay, order-`≤ 2` entire function analysis via Hadamard factorization, Cramér's decomposition theorem on `ℝ` (`cramer_gaussianRealParam`, used in Lemma 3.1, Step 1), and Gaussianity of the `l = 0` slice of factors in `Θ` (`eq_thetaCharFun_of_charFunRZ2_zero_eq_gaussian`, Lemma 3.1, Step 1).
- [`Papers/arxiv_2312_08637/Indecomposable.lean`](Papers/arxiv_2312_08637/Indecomposable.lean): Parameter uniqueness for `thetaCharFun`, closure of `Θ` under factors with nonvanishing characteristic function (`InTheta.factor_inTheta_of_ne_zero`, Lemma 3.1, Step 1), sufficiency of `Cond11_12_7` for indecomposability (`InTheta.isIndecomposable_of_cond11_12_7`, Lemma 3.1), infinite divisibility in `Θ` vs. `M¹(ℝ × ℤ(2))` (`InTheta.isInfinitelyDivisibleInTheta_of_isShiftInfinitelyDivisible`, Remark 3.2), and nonvanishing of characteristic functions of indecomposable elements of `Θ` (`InTheta.charFunRZ2_ne_zero_of_isIndecomposable`, Remark 3.2).
- [`Papers/arxiv_2312_08637/Decomposition.lean`](Papers/arxiv_2312_08637/Decomposition.lean): Decomposition structure of distributions in `Θ` (Proposition 3.3, Corollary 3.4, Proposition 3.5, and Remark 3.6).
- [`Papers/arxiv_2312_08637/MainTheorem.lean`](Papers/arxiv_2312_08637/MainTheorem.lean): Main classification theorem (Theorem 3.7, items 1–3), explicit non-vacuity witnesses (`nonvacuity_indecomposable_in_theta`, `nonvacuity_decomposable_not_gaussianConvZ2`), and the Lemma 2.1 counterexample (`erratum_lem6_counterexample`).

## Source Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2312_08637`) |
| --- | --- |
| Lemma 3.1, Step 1 (Cramér's theorem on `ℝ`) | `cramer_gaussianRealParam` |
| Lemma 2.1 (measure characterization for `(4)`) | `zero_le_thetaSignedMeasure_iff`, `exists_probMeasure_thetaCharFun`, `inTheta_of_cond15_4_isGaussianConvZ2` |
| Section 2, following Definition 2.2 (`Θ` is a convolution semigroup) | `InTheta.conv`, `InTheta.convolutionPower` |
| Lemma 3.1, Step 1 (`l = 0` Gaussian slice implies `(11)`) | `eq_thetaCharFun_of_charFunRZ2_zero_eq_gaussian` |
| Lemma 3.1, Step 1 (factorization closure in `Θ` when `\hat{\mu} \ne 0`) | `InTheta.factor_inTheta_of_ne_zero` |
| Lemma 3.1 (boundary condition `(11.12.7)` implies indecomposability) | `InTheta.isIndecomposable_of_cond11_12_7` |
| Remark 3.2 (infinite divisibility in `M¹(G)` vs. `Θ`) | `InTheta.isInfinitelyDivisibleInTheta_of_isShiftInfinitelyDivisible` |
| Remark 3.2 (nonvanishing of `\hat{\mu}` for `\mu \in \mathrm{Ind}(\Theta)`) | `InTheta.isDecomposable_of_charFunRZ2_eq_zero`, `InTheta.charFunRZ2_ne_zero_of_isIndecomposable` |
| Proposition 3.3 (trichotomy for nondegenerate `\mu \in \Theta`) | `proposition_3` |
| Corollary 3.4 (existence of an indecomposable factor outside `\Gamma(\mathbb{R})*\mathrm{M}^1(\mathbb{Z}(2))`) | `corollary_2` |
| Proposition 3.5 (`n`-fold indecomposable extraction for decomposable `\mu \in \Theta \setminus (\Gamma(\mathbb{R})*\mathrm{M}^1(\mathbb{Z}(2)))`) | `proposition_4` |
| Remark 3.6 (splitting `\mu = \lambda * \pi` and absence of indecomposable factors on `\{0\}\times\mathbb{Z}(2)`) | `remark_2_split`, `z2_measure_no_indecomposable_factor` |
| Theorem 3.7, Item 1 (`I(\Theta) = \Gamma(\mathbb{R})*\mathrm{M}^1(\mathbb{Z}(2))`) | `theorem_1_item1` |
| Theorem 3.7, Item 2 (`I_0(\Theta)` characterization) | `theorem_1_item2` |
| Theorem 3.7, Item 3 (`\mathrm{Ind}(\Theta)` characterization) | `theorem_1_item3` |
| Theorem 3.7 (combined main theorem) | `theorem_1` |
