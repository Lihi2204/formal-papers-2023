# Extremal Problems of Weighted Approximation on the Real Axis (`arXiv:2310.13531v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

* **Authors**: V. V. Savchuk, S. O. Chaichenko, A. L. Shidlich
* **Title**: *Extremal problems of weighted approximation on the real axis*
* **Preprint**: [`arXiv:2310.13531v1`](https://arxiv.org/abs/2310.13531) (`math.CV`)

## Scope and Formalized Results

This formalization covers all definitions, intermediate lemmas, and main theorems of the compiled paper (`arXiv:2310.13531v1`, Section 1) under standard Lean axioms, built directly on canonical `Mathlib` carriers (`ℂ`, `ℝ`, `Polynomial ℂ`, `MeasureTheory.volume`) and `PaperLib.Analysis.Complex.HardySpace.HalfPlane`:

1. **Upper-half-plane Takenaka–Malmquist system and $H_2(\mathbb{C}_+)$ representation (`Papers.arxiv_2310_13531.TakenakaMalmquist`)**:
   * Blaschke phase factors $\chi_k = \frac{|1 + a_k^2|}{1 + a_k^2}$ (regularized to $1$ when $1 + a_k^2 = 0$), finite Blaschke products $B_n(z) = \prod_{k < n} \chi_k \frac{z - a_k}{z - \overline{a_k}}$, and orthonormal rational functions $\Phi_n(z) = \frac{\sqrt{\operatorname{Im} a_n}}{z - \overline{a_n}} B_n(z)$ (Eq. `(1.1)`).
   * **Lemma 1.1 (Eq. `(1.2)`)**: Dzhrbashyan's Christoffel–Darboux identity (`dzhrbashyan_identity` and `dzhrbashyan_identity_of_im_nonneg`).
   * **Boundary orthonormality on $\mathbb{R}$**: $\frac{1}{\pi} \int_{-\infty}^\infty \Phi_n(t)\overline{\Phi_m(t)}\,\mathrm{d}t = \delta_{n,m}$ (`takenakaMalmquistReal_norm_sq_integral` and `takenakaMalmquistReal_orthonormal`).
   * **Theorem 1.1 (Eq. `(1.4)`)**: exact partial-sum remainder representation for every $f \in H_2(\mathbb{C}_+)$ (`takenakaMalmquist_representation`), proved via Cauchy's integral formula on $\mathbb{C}_+$ (Eq. `(1.3)`).

2. **Residue expansion and explicit formula for the extremal polynomial $T_{n-1}(z; \lambda)$ (`Papers.arxiv_2310_13531.ResidueExpansion`)**:
   * Pole polynomials $\nu_n(z) = \prod_{k < n}(z - a_k)$ and $\tau_n(z) = \prod_{k < n}(z - \overline{a_k})$ (Eq. `(1.5)`), rational target $R_n(z, \lambda) = \frac{A + Bz}{(z^2 + \lambda^2)^2 \tau_n(z)}$ (Eq. `(1.6)`), and pole sum $\Sigma_{n,\lambda} = \sum_{k < n} \frac{a_k + \mathrm{i}\lambda}{\alpha_k^2 + (\beta_k + \lambda)^2}$ (Eq. `(1.8)`).
   * **Lemma 1.2 (Eq. `(1.7)`)**: exact remainder identity for $R_n(z, \lambda) - S_n(z; R_n)$ for all $z \in \mathbb{C}_+$ (`rationalTarget_sub_partialSum_eq`).
   * **Lemma 1.3 (Eq. `(1.27)`–`(1.28)`)**: exact remainder formula (`weightedKernel_sub_extremalPolyVal_eq`) and explicit representation of $T_{n-1}(z; \lambda) = \tau_n(z) S_n(z; R_n)$ (Eq. `(1.24)`) in terms of $L_{n-1}$ (Eq. `(1.25)`) and $M_{n-2}$ (Eq. `(1.26)`) (`extremalPolyVal_eq_explicit`, including the boundary cancellation terms $-(\mathrm{i}\lambda - z)^{-1}$ and $-(\mathrm{i}\lambda + z)^{-1}$; see `## Formalization Notes`), together with its realization as a polynomial in `ℂ[X]` of degree strictly less than $n$ (`extremalPolynomial`, `degree_extremalPolynomial_lt`, `eval_extremalPolynomial_of_im_nonneg`).

3. **Boundary extension, $L^2(\mathbb{R})$ remainder norm-square, and Theorem 1.2 (`Papers.arxiv_2310_13531.ExtremalApproximation` and `Papers.arxiv_2310_13531.ExtremalTheorem`)**:
   * Radial boundary limit $z_m = t + \frac{\mathrm{i}}{m+1} \to t$ extending Lemma 1.2 to all $t \in \mathbb{R}$ (`rationalTarget_sub_partialSum_ofReal`).
   * Exact $L^2(\mathbb{R})$ norm-square identity (`integral_norm_sq_rationalTarget_sub_partialSum`, Eq. `(1.51)`), proved via upper-half-plane Hardy orthogonality and Cauchy residue evaluations.
   * Takenaka–Malmquist polynomial basis expansion for every $p \in \mathbb{C}[X]$ with $\deg p < n$ (`exists_takenakaMalmquist_coeff_of_degree_lt`, Eq. `(1.52)`) and Bessel orthogonality decomposition (`integral_norm_sq_rationalTarget_sub_sum`).
   * **Theorem 1.2 (Eq. `(1.31)` and `(1.53)`)**: lower bound $\mathcal{F}_n(p, \lambda) \ge \mathcal{F}_n(T_{n-1}, \lambda)$ (`weightedL2Functional_ge_exactInfimumValue`), attainment by $T_{n-1}$ (`weightedL2Functional_extremalPolynomial_eq`), exact infimum (`sInf_weightedL2Functional_eq`, including the normalizing factor $(16\lambda^4 |\rho_0|^2)^{-1}$; see `## Formalization Notes`), and uniqueness of the extremal polynomial (`eq_extremalPolynomial_of_weightedL2Functional_eq`).

4. **Compiled-source counterexamples (`Papers.arxiv_2310_13531.ErrataCounterexamples`)**:
   * Formal Lean 4 counterexamples on genuine carriers for the three discrepancies in `arXiv:2310.13531v1` documented in `## Formalization Notes`.

## Module Map

| Source Section / Result | Lean 4 Module | Key Declarations |
|---|---|---|
| Section 1, Eq. `(1.1)`–`(1.4)`, Lemma 1.1, Theorem 1.1 | [`TakenakaMalmquist.lean`](Papers/arxiv_2310_13531/TakenakaMalmquist.lean) | `blaschkeChi`, `blaschkeProd`, `takenakaMalmquistReal`, `dzhrbashyan_identity`, `takenakaMalmquistReal_orthonormal`, `takenakaMalmquist_representation` |
| Section 1, Eq. `(1.5)`–`(1.28)`, Lemmas 1.2–1.3 | [`ResidueExpansion.lean`](Papers/arxiv_2310_13531/ResidueExpansion.lean) | `nuPolyVal`, `tauPolyVal`, `rationalTarget`, `sigmaSum`, `rationalTarget_sub_partialSum_eq`, `extremalPolyVal_eq_explicit`, `extremalPolynomial`, `degree_extremalPolynomial_lt` |
| Section 1, Eq. `(1.29)`–`(1.51)` | [`ExtremalApproximation.lean`](Papers/arxiv_2310_13531/ExtremalApproximation.lean) | `weightPolyVal`, `weightedL2Functional`, `muProd`, `sigmaRe`, `sigmaIm`, `exactInfimumValue`, `rationalTarget_sub_partialSum_ofReal`, `integral_norm_sq_rationalTarget_sub_partialSum` |
| Section 1, Eq. `(1.52)`–`(1.53)`, Theorem 1.2 | [`ExtremalTheorem.lean`](Papers/arxiv_2310_13531/ExtremalTheorem.lean) | `exists_takenakaMalmquist_coeff_of_degree_lt`, `weightedL2Functional_ge_exactInfimumValue`, `weightedL2Functional_extremalPolynomial_eq`, `sInf_weightedL2Functional_eq`, `eq_extremalPolynomial_of_weightedL2Functional_eq` |
| Formalization notes witnesses | [`ErrataCounterexamples.lean`](Papers/arxiv_2310_13531/ErrataCounterexamples.lean) | `erratum1_printedChi_zero_den`, `erratum1_printed_blaschkeProd_violates_dzhrbashyan`, `erratum2_printed_T_formula_discrepancy`, `erratum3_printed_infimum_discrepancy` |

## Formalization Notes

The following discrepancies occur in the compiled LaTeX source of V. V. Savchuk, S. O. Chaichenko, and A. L. Shidlich, *"Extremal problems of weighted approximation on the real axis"* (`arXiv:2310.13531v1`):

1. **Upper product limit in the Blaschke product $B_n(z)$ and phase factor $\chi_k$ at $a_k = \mathrm{i}$ (`arXiv:2310.13531v1`, Section 1, Eq. `(1.1)`)**:
   * **Note**: Eq. `(1.1)` defines $B_1(z) := 1$ and $B_n(z) := \prod_{k=1}^{n-1} \chi_k \frac{z - a_k}{z - \overline{a_k}}$, $\chi_k := \frac{|1 + a_k^2|}{1 + a_k^2}$ for $n = 2, 3, \ldots$, while the next line refers to $B_n$ as the "$n$-Blaschke product with zeros at $a_k$, $k = 1, \ldots, n$". With the upper limit $n - 1$, $B_2(z)$ has only one factor ($B_2 = B_1^{\text{true}}$), so Dzhrbashyan's identity (Lemma 1.1, Eq. `(1.2)`) fails at $n = 2$. In addition, at $a_k = \mathrm{i} \in \mathbb{C}_+$, the denominator $1 + a_k^2$ in $\chi_k$ vanishes.
   * **Counterexample (`Papers.arxiv_2310_13531.ErrataCounterexamples`)**: `erratum1_printedChi_zero_den` exhibits $1 + a_0^2 = 0$ at $a_0 = \mathrm{i} \in \mathbb{C}_+$; `erratum1_printed_blaschkeProd_violates_dzhrbashyan` shows that for $a_k = 2\mathrm{i} \in \mathbb{C}_+$ and $z = \zeta = 3\mathrm{i} \in \mathbb{C}_+$, the left-hand side of Eq. `(1.2)` at $n = 2$ equals $\frac{1}{12}$ whereas the right-hand side using $\prod_{k=1}^{n-1}$ equals $\frac{649}{7500}$.
   * **Amended Statement (`Papers.arxiv_2310_13531.TakenakaMalmquist`)**: `blaschkeChi` sets $\chi_k = 1$ when $1 + a_k^2 = 0$, and `blaschkeProd a n` takes the $n$-fold product over $k < n$, under which `dzhrbashyan_identity` holds for all $n \in \mathbb{N}$ and all sequences in $\mathbb{C}_+$.

2. **Boundary cancellation terms $-(\mathrm{i}\lambda \mp z)^{-1}$ in the explicit formula for $T_{n-1}(z; \lambda)$ (`arXiv:2310.13531v1`, Section 1, Lemma 1.3, Eq. `(1.28)`)**:
   * **Note**: In Eq. `(1.28)`, the coefficients multiplying $(A + \mathrm{i}\lambda B)\Sigma_{n,\lambda}$ and $-(A - \mathrm{i}\lambda B)\overline{\Sigma_{n,\lambda}}$ are written as $L_{n-1}(z, \mathrm{i}\lambda)$ and $L_{n-1}(z, -\mathrm{i}\lambda)$, without the boundary cancellation terms $-(\mathrm{i}\lambda - z)^{-1}$ (from $\frac{\tau_n(\mathrm{i}\lambda) - \tau_n(z)}{(\mathrm{i}\lambda - z)\tau_n(\mathrm{i}\lambda)} - \frac{1}{\mathrm{i}\lambda - z} = -\frac{\tau_n(z)}{(\mathrm{i}\lambda - z)\tau_n(\mathrm{i}\lambda)}$) and $-(\mathrm{i}\lambda + z)^{-1}$ (from $\frac{\nu_n(-\mathrm{i}\lambda) - \nu_n(z)}{(z + \mathrm{i}\lambda)\nu_n(-\mathrm{i}\lambda)} - \frac{1}{\mathrm{i}\lambda + z} = -\frac{\nu_n(z)}{(\mathrm{i}\lambda + z)\nu_n(-\mathrm{i}\lambda)}$) in Eq. `(1.27)`. Without those terms, the right-hand side of Eq. `(1.28)` has simple poles at $z = \pm\mathrm{i}\lambda$ rather than being a polynomial in $z$.
   * **Counterexample (`Papers.arxiv_2310_13531.ErrataCounterexamples`)**: `erratum2_printed_T_formula_discrepancy` shows that for $n = 1$, $a_0 = \mathrm{i} \in \mathbb{C}_+$, $\lambda = 1 > 0$, $A = 1$, and $B = 0$, the true extremal polynomial evaluates at $z = 2\mathrm{i} \in \mathbb{C}_+$ to $T_0(2\mathrm{i}; 1) = \frac{3}{8}$, whereas `printedExtremalPolyVal` (printed Eq. `(1.28)` using literal Eq. `(1.25)` `lagrangeKernelL`) evaluates at $z = 2\mathrm{i}$ to $\frac{7}{24}$.
   * **Amended Statement (`Papers.arxiv_2310_13531.ResidueExpansion`)**: `extremalPolyVal_eq_explicit` includes the boundary terms $-(\mathrm{i}\lambda - z)^{-1}$ and $-(\mathrm{i}\lambda + z)^{-1}$ and agrees identically with $T_{n-1}(z; \lambda)$ (`extremalPolynomial` in `ℂ[X]`).

3. **Normalizing factor $(16\lambda^4 |\rho_0|^2)^{-1}$ in the minimum value of $\mathcal{F}_n(p, \lambda)$ (`arXiv:2310.13531v1`, Section 1, Theorem 1.2, Eq. `(1.31)` and Eq. `(1.53)`)**:
   * **Note**: From $\rho_n(t) = \rho_0 \nu_n(t)$ in Eq. `(1.29)`, $\mathcal{F}_n(p, \lambda) = |\rho_0|^{-2} \int_{-\infty}^\infty |R_n(t, \lambda) - \sum_{k=1}^n b_k \Phi_k(t)|^2\,\mathrm{d}t$ (Eq. `(1.52)` prints $|\rho_0|^2$ instead of $|\rho_0|^{-2}$), and Eq. `(1.51)` evaluates $\int_{-\infty}^\infty |R_n(t, \lambda) - S_n(t, R_n)|^2\,\mathrm{d}t$, which does not involve $\rho_0$ and misses only the prefactor $\frac{1}{16\lambda^4}$ from Eq. `(1.37)`. Consequently, both $\frac{1}{16\lambda^4}$ and $|\rho_0|^{-2}$ are omitted from Eq. `(1.31)` and Eq. `(1.53)`, where the prefactor is written as $\frac{2\pi}{\lambda \mu_n}$ instead of $\frac{\pi}{8 \lambda^5 |\rho_0|^2 \mu_n}$.
   * **Counterexample (`Papers.arxiv_2310_13531.ErrataCounterexamples`)**: `erratum3_printed_infimum_discrepancy` shows that for $n = 1$, $a_0 = 2\mathrm{i} \in \mathbb{C}_+$ (satisfying $1 + a_0^2 = -3 \neq 0$), $A = 1$, $B = 0$, $\lambda = 2 > 0$, and $\rho_0 = 2 \neq 0$, the exact infimum $\inf_{p \in P_0} \mathcal{F}_1(p, 2)$ equals $\frac{17\pi}{262144}$, whereas the printed Eq. `(1.31)` evaluates to $\frac{17\pi}{256}$.
   * **Amended Statement (`Papers.arxiv_2310_13531.ExtremalApproximation` and `Papers.arxiv_2310_13531.ExtremalTheorem`)**: `exactInfimumValue` includes the factor $\frac{1}{16\lambda^4}$ (giving $\frac{\pi}{8\lambda^5 \mu_n}$), and `sInf_weightedL2Functional_eq` establishes $\inf_{\deg p < n} \mathcal{F}_n(p, \lambda) = \mathrm{exactInfimumValue}(A, B, \lambda, a, n) / |\rho_0|^2$.

## Source & Attribution

* **Title**: *Extremal problems of weighted approximation on the real axis*
* **Authors**: V. V. Savchuk, S. O. Chaichenko, A. L. Shidlich
* **Copyright**: Copyright © 2023 V. V. Savchuk, S. O. Chaichenko, A. L. Shidlich (retained under the Creative Commons Attribution 4.0 International license)
* **Source URL**: https://arxiv.org/abs/2310.13531 (`arXiv:2310.13531v1`)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind, in accordance with Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Adaptation Notice**: The Lean 4 formalization files in `Papers/arxiv_2310_13531/` and `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2310.13531v1`.
* **Non-Endorsement Notice**: This adaptation and formalization was produced independently by the Formal Papers contributors and is not endorsed by the original authors.
