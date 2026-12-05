# Sharp constants for a class of linear integral operators on higher-dimensional product spaces

## Formalization Notes

All references below are to the compiled source `main.tex` (`arXiv:2305.09461v1`, submitted 2023-05-16). Explicit Lean 4 counterexamples for each item are formalized in [ErrataCounterexamples.lean](Papers/arxiv_2305_09461/ErrataCounterexamples.lean).

### 1. Radial Weight Exponent in Lemma 1 (eq. (4))

- **Source statement**: In Section 1, Lemma 1 (eq. (4); lines 67–70 of `main.tex`), the one-factor Stein–Weiss / Beckner optimal constant is written
  $$C = \int_{\mathbb{R}^n} K(e_1, y)|y|^{-\frac{n}{p'}}\, dy,$$
  with conjugate exponent $p'$ in place of $p$ (whereas Theorem 1, eq. (8), uses $|y_i|^{-n_i / p}$).
- **Discrepancy & counterexample**: For $n = 1$, $p = 4$ ($p' = 4/3$), and the nonnegative homogeneous degree-$-1$, $\mathrm{O}(1)$-invariant kernel $K(x, y) = \mathbf{1}_{|y| < |x|}\, |x|^{-1}$, the true sharp $L^4(\mathbb{R}) \to L^4(\mathbb{R})$ norm is $\int_{\mathbb{R}} K(1, y)|y|^{-1/4}\,dy = 8/3$, whereas eq. (4) (line 69 of `main.tex`) evaluates to $\int_{\mathbb{R}} K(1, y)|y|^{-3/4}\,dy = 8$.
- **Formalization**: Proved in `erratum_steinWeiss_exponent_counterexample` (`ErrataCounterexamples.lean`). Lemma 1 (`steinWeiss_sharp_norm_of_orthogonalGroup` and `steinWeiss_sharp_norm_of_specialOrthogonalGroup` in `ProductIntegralSharp.lean`) is formalized with the corrected weight $\|y\|^{-d / p}$.

### 2. Rotation Group at Dimension $n_i = 1$ in Lemma 1 and Theorem 1

- **Source statement**: Lemma 1 (eq. (2); line 59 of `main.tex`) and Theorem 1 (invoking spherical slice invariance in Section 3, e.g., in the unnumbered displays following eq. (14) and preceding eq. (18), line 295 of `main.tex`) assume rotation invariance under the special orthogonal group $\mathrm{SO}(n_i)$ for all $n_i \in \mathbb{N}$.
- **Discrepancy & counterexample**: At $n = 1$, $\mathrm{SO}(1) = \{I_1\}$ is trivial and does not act transitively on $\mathbb{S}^0 = \{-1, +1\}$. Taking the nonnegative homogeneous degree-$-1$ kernel $K(x, y) = \mathbf{1}_{x > 0, y > 0}\, x^{-1}$ on $\mathbb{R} \times \mathbb{R}$, $K$ is trivially $\mathrm{SO}(1)$-invariant, yet its spherical slice integral at $x' = +1$ equals $1$ while at $x' = -1$ it equals $0$, and its $L^2(\mathbb{R}) \to L^2(\mathbb{R})$ norm is $2$ whereas the formula $C = \int_{\mathbb{R}} K(e_1, y)|y|^{-1/2}\,dy$ gives $0$.
- **Formalization**: Proved in `erratum_so1_nontransitivity_counterexample` (`ErrataCounterexamples.lean`). Both Lemma 1 and Theorem 1 are formalized in full generality under two exact hypotheses: full orthogonal invariance $\mathrm{O}(n_i)$ for all $n_i \ge 1$ (`productIntegralOp_sharp_norm_of_orthogonalGroup`, `steinWeiss_sharp_norm_of_orthogonalGroup`) and special orthogonal invariance $\mathrm{SO}(n_i)$ for all $n_i \ge 2$ (`productIntegralOp_sharp_norm_of_specialOrthogonalGroup`, `steinWeiss_sharp_norm_of_specialOrthogonalGroup`).

### 3. Scalar Field and Exponent Ordering in Riesz–Thorin Interpolation (Lemma 6)

- **Source statement**: In Section 2, Lemma 6 (lines 162–179 of `main.tex`), the Riesz–Thorin interpolation inequality $\|T(f)\|_{L^q} \le M_0^{1-\theta} M_1^\theta \|f\|_{L^p}$ is stated without specifying complex scalars or restricting to $p \le q$ over real scalars.
- **Discrepancy & counterexample**: Over real scalars without positivity or $p \le q$, the sharp interpolation constant can strictly exceed $M_0^{1-\theta} M_1^\theta$. For the linear map $T(x_0, x_1) = (x_0 + x_1, x_0 - x_1)$ on a two-point counting measure space with $(p_0, q_0) = (2, 2)$, $(p_1, q_1) = (\infty, 1)$, and $\theta = 1/3$ ($p = 3 > 3/2 = q$), $\|T\|_{L^2 \to L^2} = \sqrt{2}$ and $\|T\|_{L^\infty \to L^1} = 2$, so $M_0^{1-\theta} M_1^\theta = 2^{2/3}$, whereas $\|T(1, 1/2)\|_{\ell^{3/2}} / \|(1, 1/2)\|_{\ell^3} > 2^{2/3}$.
- **Formalization**: Proved in `erratum_real_rieszThorin_counterexample` (`ErrataCounterexamples.lean`). `InterpolationAndConv.lean` formalizes complex Riesz–Thorin interpolation (`rieszThorin_simpleFunc`, `rieszThorin_exists_unique_clm`), the exact real-scalar version for positive operators (`rieszThorin_positive_real`), and the general real-scalar bound with factor $2$ (`rieszThorin_real_two`).

### 4. Product Power vs. Linear Factor $m$ in Theorem 2

- **Source statement**: In Section 4, Theorem 2 (unnumbered displays within lines 400–410 of `main.tex`), the first inequality (line 401 of `main.tex`) omits the $\|f\|_{L^p}$ factor on the right-hand side, and the formula for the sharp constant (line 409 of `main.tex`) writes
  $$A = \prod_{i=1}^m \frac{2\pi^{n_i/2}}{\Gamma(n_i/2)\, n_i}\, m\, \Gamma\left(1 - \frac{1}{p}\right)\Gamma\left(\frac{1}{p}\right),$$
  with a linear factor $m$ in front of a single copy of $\Gamma(1 - 1/p)\Gamma(1/p)$ (arising in the proof at $m = 2$ from replacing the product of two Beta integrals in the unnumbered display at line 439 by $2 B(1 - \beta, \beta)$ at line 440 of `main.tex`).
- **Discrepancy & counterexample**: Integrating the product kernel over $\prod_{i=1}^m \mathbb{R}^{n_i}$ multiplies $m$ independent Beta integrals, yielding $\left(\Gamma(1 - 1/p)\Gamma(1/p)\right)^m$. At $m = 2$, $n_1 = n_2 = 1$, and $p = 2$, the true sharp constant is $4\pi^2$, whereas the formula in Theorem 2 (line 409 of `main.tex`) evaluates to $8\pi \ne 4\pi^2$.
- **Formalization**: Proved in `erratum_hilbert_constant_counterexample` (`ErrataCounterexamples.lean`). Theorem 2 (`hilbertSharpConst`, `eLpNorm_hilbertOp_le`, and `hilbertOp_sharp_norm` in `LinearHilbert.lean`) is formalized with the exact constant $\left(\prod_{i=1}^m \frac{2\pi^{n_i/2}}{\Gamma(n_i/2)\, n_i}\right) \left(\Gamma(1 - 1/p)\Gamma(1/p)\right)^m$ and the $\|f\|_{L^p}$ factor restored.

## Source & Attribution

- **Title**: *Sharp constants for a class of linear integral operators on higher-dimensional product spaces*
- **Author(s)**: Xiang Li, Zunwei Fu, Zhongci Hang
- **Copyright**: Copyright © 2023 Xiang Li, Zunwei Fu, Zhongci Hang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.09461 (`arXiv:2305.09461v1`, submitted 2023-05-16); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization translates and proves the definitions, auxiliary lemmas, main product-space sharp-constant theorem, and multi-factor linear Hilbert operator application from `arXiv:2305.09461` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Section 3 (Product-Space Stein–Weiss / Beckner Theorem)**:
  - Multi-factor linear integral operator $(T_m f)(x) = \int_{\prod_{i=1}^m \mathbb{R}^{n_i}} \left(\prod_{i=1}^m K_i(x_i, y_i)\right) f(y)\,dy$ on `ProdSpace n = ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i))`.
  - Exact $L^p(\prod_{i=1}^m \mathbb{R}^{n_i}) \to L^p(\prod_{i=1}^m \mathbb{R}^{n_i})$ operator norm identity ($1 < p < \infty$) equal to
    $$C = \int_{\prod_{i=1}^m \mathbb{R}^{n_i}} \left(\prod_{i=1}^m K_i(e_i, y_i) \|y_i\|^{-n_i / p}\right) dy,$$
    proved both under full orthogonal group $\mathrm{O}(n_i)$ invariance for all $n_i \ge 1$ and under special orthogonal group $\mathrm{SO}(n_i)$ invariance for all $n_i \ge 2$, together with the one-factor ($m = 1$) Stein–Weiss / Beckner specialization.
- **Section 2 (Topological Groups, Haar Measure, Interpolation & Convolution)**:
  - Characterization of locally compact topological groups via compact neighborhoods of the identity, finite-product closure, existence and uniqueness up to positive scaling of regular left Haar measure, and construction of the $\sigma$-finite inversion-invariant multiplicative Haar measure $dx_1 \cdots dx_n / (x_1 \cdots x_n)$ on $(0, \infty)^n$.
  - Complex Riesz–Thorin interpolation on simple functions and unique bounded linear extension for $p < \infty$, real-scalar variants, symmetric $(1, 1)$–$(\infty, \infty)$ interpolation, Schur's test, and sharp $L^p \to L^p$ operator norms for additive convolution on $\mathbb{R}^n$ and multiplicative convolution on $(0, \infty)^n$.
- **Section 4 (Linear Hilbert Operator on Higher-Dimensional Product Spaces)**:
  - Multi-factor linear Hilbert operator $(T^*_m f)(x) = \int_{\prod_{i=1}^m \mathbb{R}^{n_i}} \left(\prod_{i=1}^m (\|x_i\|^{n_i} + \|y_i\|^{n_i})^{-1}\right) f(y)\,dy$ and exact evaluation of its sharp $L^p \to L^p$ operator norm ($1 < p < \infty$, $n_i \ge 1$):
    $$\|T^*_m\|_{L^p \to L^p} = \left(\prod_{i=1}^m \frac{2\pi^{n_i/2}}{\Gamma(n_i/2)\, n_i}\right) \left(\Gamma\left(1 - \frac{1}{p}\right)\Gamma\left(\frac{1}{p}\right)\right)^m.$$

Four statement discrepancies in the preprint are documented in `## Formalization Notes` with explicit counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2305_09461/ErrataCounterexamples.lean).

## Module Structure

- [Papers/arxiv_2305_09461.lean](Papers/arxiv_2305_09461/): Root umbrella importing all submodules.
- [LocallyCompactHaar.lean](Papers/arxiv_2305_09461/LocallyCompactHaar.lean): Locally compact topological groups, Haar measure existence/uniqueness, and `multHaarPi` on `(0, ∞)^n`.
- [InterpolationAndConv.lean](Papers/arxiv_2305_09461/InterpolationAndConv.lean): Riesz–Thorin interpolation, symmetric $(1, 1)$–$(\infty, \infty)$ interpolation, Schur's test, and sharp additive/multiplicative convolution norms.
- [SphericalPolar.lean](Papers/arxiv_2305_09461/SphericalPolar.lean): Transitivity of $\mathrm{O}(d)$ ($d \ge 1$) and $\mathrm{SO}(d)$ ($d \ge 2$) on $\mathbb{S}^{d-1}$, unit sphere surface area $2\pi^{d/2}/\Gamma(d/2)$, and multi-factor polar coordinates on $\prod_i \mathbb{R}^{n_i}$.
- [SphericalSlice.lean](Papers/arxiv_2305_09461/SphericalSlice.lean): Spherical slice symmetry, reduced radial kernel `reducedRadialKernel`, and $L^p(\prod_i \mathbb{S}^{n_i-1})$ bounds.
- [ProductIntegralOp.lean](Papers/arxiv_2305_09461/ProductIntegralOp.lean): Product integral operator `productIntegralOp` and the sharp $L^p(\prod_i \mathbb{R}^{n_i})$ upper bound `eLpNorm_productIntegralOp_le`.
- [ProductIntegralSharp.lean](Papers/arxiv_2305_09461/ProductIntegralSharp.lean): Radial extremizing family `radialTestFunc` and sharp $L^p \to L^p$ operator norm theorems (`productIntegralOp_sharp_norm_of_orthogonalGroup`, `productIntegralOp_sharp_norm_of_specialOrthogonalGroup`, `steinWeiss_sharp_norm_of_orthogonalGroup`, `steinWeiss_sharp_norm_of_specialOrthogonalGroup`).
- [LinearHilbert.lean](Papers/arxiv_2305_09461/LinearHilbert.lean): Multi-factor linear Hilbert operator `hilbertOp`, sharp constant `hilbertSharpConst`, Beta/Gamma integral evaluation, `eLpNorm_hilbertOp_le`, `hilbertOp_sharp_norm`, and a concrete evaluation on $\mathbb{R}^2 \times \mathbb{R}^3$ at $p = 2$.
- [ErrataCounterexamples.lean](Papers/arxiv_2305_09461/ErrataCounterexamples.lean): Self-contained Lean 4 counterexamples verifying the four statement discrepancies noted in `## Formalization Notes`.
