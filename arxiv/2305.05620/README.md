# Normalized logistic wavelets: Applications to COVID-19 data in Italy

Lean 4 formalization of Grzegorz Rządkowski, *Normalized logistic wavelets: Applications to COVID-19 data in Italy* (`arXiv:2305.05620v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization target: Grzegorz Rządkowski, *Normalized logistic wavelets: Applications to COVID-19 data in Italy*, `arXiv:2305.05620v1` (`logist_norm_gr.tex`).

None.

## Source & Attribution

- **Title**: *Normalized logistic wavelets: Applications to COVID-19 data in Italy*
- **Author(s)**: Grzegorz Rządkowski
- **Copyright**: Copyright © 2023 Grzegorz Rządkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05620 (`arXiv:2305.05620v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, differential equations, Eulerian and Bernoulli identities, wavelet admissibility criteria, $L^2(\mathbb{R})$ normalization formulas, continuous wavelet transform projection identities, quantile interval width formulas, and multi-logistic time-series model operators in Sections 1–4 of `logist_norm_gr.tex` (`arXiv:2305.05620v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical COVID-19 mortality tables (which are external to the arXiv source bundle) and numerical scalogram plots are outside the scope of mathematical theorem formalization.

## Module Map

### Reusable Prerequisites (`PaperLib`)

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/Enumerative/EulerianNumber.lean` | Eulerian numbers $\left\langle\begin{smallmatrix}n\\k\end{smallmatrix}\right\rangle$, Pascal-type recurrence, triangular vanishing, reflection symmetry, row factorial sum, and bijection with permutation ascents. |
| `PaperLib/Analysis/SpecialFunctions/SechBernoulliIntegral.lean` | Grosset–Veselov $L^2(\mathbb{R})$ integral identity $\int_{-\infty}^{\infty} \bigl(\frac{d^{n-1}}{dt^{n-1}} \operatorname{sech}^2 t\bigr)^2\,dt = (-1)^{n-1} 2^{2n+1} B_{2n}$ for all $n \ge 1$ and sign/positivity of even Bernoulli numbers. |

### Paper Formalization (`Papers/arxiv_2305_05620/`)

| Module | Source Coverage | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2305_05620/RiccatiLogistic.lean` | Section 1 (`\label{1a}`–`\label{2a}`) | General logistic function, inflection time, logistic ODE, higher derivatives of constant-coefficient Riccati solutions via Eulerian numbers, and higher derivatives of the general logistic function. |
| `Papers/arxiv_2305_05620/WaveletTransform.lean` | Section 2.1 (`\label{3a}`–`\label{3bb}`) | Unitary Fourier transform on $\mathbb{R}$, admissibility constant $C_\psi$, zero-mean necessity and Daubechies weighted-$L^1$ sufficiency for admissibility, $L^2$ invariance under dilation-translation, and continuous wavelet transform. |
| `Papers/arxiv_2305_05620/LogisticWavelet.lean` | Section 2.2 (`\label{3b}`–`\label{3h}`) | Standard logistic function, exponential decay and vanishing integrals of higher derivatives ($n \ge 2$), $L^2$ norm $\int_{-\infty}^{\infty} (\sigma^{(n)}(t))^2\,dt = (-1)^{n-1} B_{2n} = \lvert B_{2n}\rvert$, normalized mother wavelets $\psi_n$ ($n \ge 2$), admissibility of $\psi_n$ for $n \ge 2$ (and non-admissibility at $n = 1$), $L^2$ unit norm of children $\psi_n^{a,b}$, and explicit second-order formula $\psi_2(t) = \frac{\sqrt{30}(e^{-2t} - e^{-t})}{(1 + e^{-t})^3}$. |
| `Papers/arxiv_2305_05620/TimeSeriesModel.lean` | Sections 3–4 (`\label{4a}`–`\label{4d}`) | First and central second differences, exact second-derivative identity for scaled logistic curves, CWT projection and saturation-level inversion formula, exact central $95\%$ interval width $2 a \log 39$ with rational bounds $7.3271 < 2 \log 39 < 7.32714$, sum-of-logistics model, residual wave peeling, RMSE functional, and parameter consistency bounds for the five-wave Italian COVID-19 model. |
| `Papers/arxiv_2305_05620.lean` | Umbrella export | Re-exports all four intra-paper modules under `Papers.arxiv_2305_05620`. |
| `## Formalization Notes` | Formalization notes | Notes that all mathematical statements and identities in `arXiv:2305.05620v1` hold as stated. |
