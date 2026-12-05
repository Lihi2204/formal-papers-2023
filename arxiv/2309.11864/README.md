# A Golub–Welsch Version for Simultaneous Gaussian Quadrature

## Formalization Notes

This file records four mathematical statement discrepancies identified in the compiled LaTeX source `main.tex` of Walter Van Assche, *A Golub-Welsch version for simultaneous Gaussian quadrature* (`arXiv:2309.11864v1`, dated `2023-09-21`, DOI `10.1007/s11075-024-01767-2`), each paired with a formal Lean counterexample on the paper's actual measures and weights; Items 1, 2, and 4 are paired with full proved repaired theorems, while Item 3 (an unnumbered background citation) proves the repaired `+1` residue factor together with convergence and strict positivity of the repaired series.

---

### 1. Missing Normalization Factor in the Type I Rodrigues Formula (`Property 1`)

- **Source location (`arXiv:2309.11864v1`)**: Section 2.2, `Property 1` (lines 213–217), compared with the standing normalization `(2.1)` (lines 121–126), `Property 2` (lines 228–229), and Section 6.1 (lines 595–601).
- **Printed statement**:
  $$x^\alpha q_{n,n}^\alpha = \frac{d^{2n-1}}{dx^{2n-1}}\bigl[x^{2n-1+\alpha} \rho_\nu(x)\bigr], \qquad x^\alpha q_{n,n-1}^\alpha = \frac{d^{2n-2}}{dx^{2n-2}}\bigl[x^{2n+\alpha-2} \rho_\nu(x)\bigr].$$
- **Discrepancy**: Throughout the paper (lines 121–126), Type I multiple orthogonal polynomials satisfy the normalization `(2.1)`:
  $$\sum_{j=1}^r \int_{\mathbb{R}} x^{|\vec{n}|-1} A_{\vec{n},j}(x)\, d\mu_j(x) = 1.$$
  This normalization is essential for both the dual recurrence `Property 2` (lines 228–229, where `Q_{n-1}` has coefficient `1`) and the matrix `A` in Section 6.1 (lines 595–601). Integrating by parts `m` times against `x^m` shows that
  $$\int_0^\infty x^m \frac{d^m}{dx^m}\bigl[x^{m+\alpha}\rho_\nu(x)\bigr]\,dx = (-1)^m m! \int_0^\infty x^{m+\alpha}\rho_\nu(x)\,dx = (-1)^m m!\,\Gamma(m+\alpha+\nu+1)\,\Gamma(m+\alpha+1),$$
  so the unnormalized Rodrigues formula differs from the normalized Type I function by the factor `(-1)^m m! \Gamma(m+\alpha+\nu+1) \Gamma(m+\alpha+1)`. Even at `m = 1` (`(1, 1)`), `A_{1,1} = -(\alpha+\nu+1)/(\Gamma(\alpha+\nu+2)\Gamma(\alpha+2))` rather than `-(\alpha+\nu+1)`.
- **Lean counterexamples**: [`Papers.arxiv_2309_11864.not_rodrigues_besselK_unnormalized_eq_normalized`](Papers/arxiv_2309_11864/BesselKMOP.lean) proves that for the genuine `(K_0, K_1)` pair at `α = 1`, `ν = 0`, `n = 1`, `x = 1`,
  $$\left.\frac{d}{dt}\bigl(t\,w_{1,0}(t)\bigr)\right|_{t=1} = -4\,q_{1,1}^1(1) \neq q_{1,1}^1(1),$$
  and [`Papers.arxiv_2309_11864.not_forall_rodrigues_besselK_paper`](Papers/arxiv_2309_11864/BesselKMOP.lean) refutes both printed unnormalized Rodrigues equations `(n, n)` and `(n, n - 1)` in universal `¬ ∀` form.
- **Repaired theorems**: [`Papers.arxiv_2309_11864.typeIMOP_besselKPair_eq_smul_rodriguesKPair`](Papers/arxiv_2309_11864/BesselKMOP.lean), [`Papers.arxiv_2309_11864.typeIFunction_besselKPair_eq_iteratedDeriv`](Papers/arxiv_2309_11864/BesselKMOP.lean), and [`Papers.arxiv_2309_11864.mul_typeIFunction_macdonaldWeight_eq_iteratedDeriv`](Papers/arxiv_2309_11864/BesselKMOP.lean) prove the exact normalized Rodrigues identities with the factor `((-1)^m m!\,\Gamma(m+\alpha+\nu+1)\,\Gamma(m+\alpha+1))^{-1}` for all `-1 < α`, `0 ≤ ν`, `1 ≤ n`, and `0 < x`.

---

### 2. Missing `+1` Diagonal Terms in the `(I_ν, I_{ν+1})` Vector Pearson Equation

- **Source location (`arXiv:2309.11864v1`)**: Section 2.3, vector Pearson equation (lines 241–243).
- **Printed statement**:
  $$\left[ x \begin{pmatrix} w_1 \\ w_2 \end{pmatrix} \right]' = \begin{pmatrix} \nu - cx & 1 \\ x & -cx \end{pmatrix} \begin{pmatrix} w_1 \\ w_2 \end{pmatrix}.$$
- **Discrepancy**: For `w₁(x) = x^{\nu/2} I_\nu(2\sqrt{x}) e^{-cx}` and `w₂(x) = x^{(\nu+1)/2} I_{\nu+1}(2\sqrt{x}) e^{-cx}`, the printed right-hand side equals `x (w₁', w₂')^T` rather than `(x w₁, x w₂)'`. By the product rule, `(x w_j)' = x w_j' + w_j`, so the diagonal entries of `[x (w₁, w₂)^T]'` must be `(\nu + 1 - cx, 1 - cx)`. Since `w₁(x) > 0` and `w₂(x) > 0` for all `-1 < \nu` and `x > 0`, both printed components fail at every `x > 0`.
- **Lean counterexamples**: [`Papers.arxiv_2309_11864.not_hasDerivAt_mul_besselIWeight_fst_paper`](Papers/arxiv_2309_11864/BesselIWeights.lean), [`Papers.arxiv_2309_11864.not_hasDerivAt_mul_besselIWeight_snd_paper`](Papers/arxiv_2309_11864/BesselIWeights.lean), and [`Papers.arxiv_2309_11864.not_forall_hasDerivAt_mul_besselIWeight_paper`](Papers/arxiv_2309_11864/BesselIWeights.lean) refute both printed equations for every `-1 < ν`, `c : ℝ`, and `0 < x` and in universal `¬ ∀` form.
- **Repaired theorems**: [`Papers.arxiv_2309_11864.hasDerivAt_mul_besselIWeight_fst`](Papers/arxiv_2309_11864/BesselIWeights.lean) and [`Papers.arxiv_2309_11864.hasDerivAt_mul_besselIWeight_snd`](Papers/arxiv_2309_11864/BesselIWeights.lean) prove `(x w₁)' = (\nu + 1 - cx) w₁ + w₂` and `(x w₂)' = x w₁ + (1 - cx) w₂`, alongside [`Papers.arxiv_2309_11864.mul_deriv_besselIWeight_fst`](Papers/arxiv_2309_11864/BesselIWeights.lean) and [`Papers.arxiv_2309_11864.mul_deriv_besselIWeight_snd`](Papers/arxiv_2309_11864/BesselIWeights.lean) for `x w₁'` and `x w₂'`.

---

### 3. Sign Error in the Mittag-Leffler Series for `w₁(x) / w₂(x)`

- **Source location (`arXiv:2309.11864v1`)**: Section 2.3, Nikishin ratio expansion (lines 244–246, unnumbered background citation).
- **Printed statement**:
  $$\frac{w_1(x)}{w_2(x)} = \frac{\nu+1}{x} + \sum_{n=1}^\infty \frac{1}{x + j_{\nu+1,n}^2/4}\,\frac{J_{\nu+2}(j_{\nu+1,n})}{J_{\nu+1}'(j_{\nu+1,n})}.$$
- **Discrepancy**: Using `J_\mu'(z) = (\mu/z) J_\mu(z) - J_{\mu+1}(z)`, at every positive zero `j = j_{\nu+1,n}` of `J_{\nu+1}` one has `J_{\nu+1}'(j) = -J_{\nu+2}(j) \neq 0`, so
  $$\frac{J_{\nu+2}(j_{\nu+1,n})}{J_{\nu+1}'(j_{\nu+1,n})} = -1.$$
  Therefore every summand on the right-hand side of lines 245–246 is strictly negative, so the printed sum is strictly less than `(\nu + 1)/x`. By contrast, the Bessel recurrence gives `w₁(x) / w₂(x) = (\nu + 1)/x + \omega_{\nu+2,c}(x) / (x \omega_{\nu+1,c}(x)) > (\nu + 1)/x` for all `-1 < \nu`, `c : ℝ`, and `0 < x`. Using `J_\nu(j) + J_{\nu+2}(j) = 0`, the true residue numerator is `-J_{\nu+2}(j)/J_{\nu+1}'(j) = J_\nu(j)/J_{\nu+1}'(j) = +1`.
- **Lean counterexamples**: [`Papers.arxiv_2309_11864.besselJ_add_two_div_deriv_besselJ_add_one_eq_neg_one`](Papers/arxiv_2309_11864/BesselIWeights.lean), [`Papers.arxiv_2309_11864.summable_besselIWeight_paper_series`](Papers/arxiv_2309_11864/BesselIWeights.lean), [`Papers.arxiv_2309_11864.paper_series_lt_besselIWeight_ratio`](Papers/arxiv_2309_11864/BesselIWeights.lean), [`Papers.arxiv_2309_11864.besselIWeight_ratio_ne_paper_series`](Papers/arxiv_2309_11864/BesselIWeights.lean), and [`Papers.arxiv_2309_11864.not_forall_besselIWeight_ratio_eq_paper_series`](Papers/arxiv_2309_11864/BesselIWeights.lean) prove strict inequality between the printed series and `w₁(x) / w₂(x)` for all `-1 < ν`, `c : ℝ`, and `0 < x` and in universal `¬ ∀` form.
- **Repaired residue factor and series properties**: [`Papers.arxiv_2309_11864.besselJ_div_deriv_besselJ_add_one_eq_one`](Papers/arxiv_2309_11864/BesselIWeights.lean) proves `J_ν(j)/J_{ν+1}'(j) = 1`, [`Papers.arxiv_2309_11864.summable_besselIWeight_repaired_series`](Papers/arxiv_2309_11864/BesselIWeights.lean) and [`Papers.arxiv_2309_11864.besselIWeight_repaired_series_pos`](Papers/arxiv_2309_11864/BesselIWeights.lean) prove convergence and strict positivity of the repaired positive-residue series, and [`Papers.arxiv_2309_11864.besselIWeight_ratio_gt_div`](Papers/arxiv_2309_11864/BesselIWeights.lean) proves `(ν + 1)/x < w₁(x)/w₂(x)` (while the external Mittag-Leffler partial-fraction identity itself is outside the scope of this formalization, as stepline normality is proved directly in `BesselIMOP.lean`).

---

### 4. Missing Factor `-n` in the Type I Raising-Lowering Relation (`Property 3`)

- **Source location (`arXiv:2309.11864v1`)**: Section 2.3, `Property 3` (lines 253–257), under the standing Type I normalization `(2.1)` (lines 121–126) and `Property 4` recurrence (lines 258–269; see also Section 6.2, line 698).
- **Printed statement**:
  $$\frac{d}{dx} Q_n^{\nu+1}(x) = Q_{n+1}^\nu(x), \qquad \text{and} \qquad \frac{d}{dx} P_n^\nu(x) = n P_{n-1}^{\nu+1}(x).$$
- **Discrepancy**: While the Type II identity `(P_n^\nu)' = n P_{n-1}^{\nu+1}` holds as stated, differentiating a normalized Type I function `Q_n^{\nu+1}` (`n ≥ 1`) under `(2.1)` yields
  $$\frac{d}{dx} Q_n^{\nu+1}(x) = -n\,Q_{n+1}^\nu(x),$$
  because integration by parts against `x^n` flips the sign and multiplies by `n`:
  $$\int_0^\infty x^n (Q_n^{\nu+1})'(x)\,dx = -n \int_0^\infty x^{n-1} Q_n^{\nu+1}(x)\,dx = -n.$$
  Furthermore, no nonzero scalar rescaling `\tilde{Q}_n^\nu = \beta(n, \nu) Q_n^\nu` can simultaneously satisfy `(\tilde{Q}_n^{\nu+1})' = \tilde{Q}_{n+1}^\nu` and preserve the unscaled `Property 4` recurrence coefficients `(1, b_{n-1}, c_n, d_{n+1})`.
- **Lean counterexamples**: [`Papers.arxiv_2309_11864.not_hasDerivAt_besselITypeIFunction_paper`](Papers/arxiv_2309_11864/BesselIGolubWelsch.lean), [`Papers.arxiv_2309_11864.not_forall_hasDerivAt_besselITypeIFunction_paper`](Papers/arxiv_2309_11864/BesselIGolubWelsch.lean), and [`Papers.arxiv_2309_11864.deriv_besselITypeIFunction_ne_paper`](Papers/arxiv_2309_11864/BesselIGolubWelsch.lean) refute `(Q_1^1)'(1) = Q_2^0(1)` at `ν = 0, c = 1, n = 1, x = 1` (since `Q_2^0(1) < 0`) and in universal `¬ ∀` form, and [`Papers.arxiv_2309_11864.not_exists_scaling_prop3_prop4_besselI`](Papers/arxiv_2309_11864/BesselIGolubWelsch.lean) proves that no scalar rescaling `β` (`β 1 0 ≠ 0`) can reconcile unscaled `Property 3` and `Property 4`.
- **Repaired theorems**: [`Papers.arxiv_2309_11864.hasDerivAt_besselITypeIFunction`](Papers/arxiv_2309_11864/BesselIGolubWelsch.lean) proves `(Q_n^{\nu+1})'(x) = -n\,Q_{n+1}^\nu(x)` for all `-1 < ν`, `0 < c`, `1 ≤ n`, and `0 < x`, alongside [`Papers.arxiv_2309_11864.derivative_typeIIMOP_besselIPair`](Papers/arxiv_2309_11864/BesselIMOP.lean) for the Type II identity `(P_n^\nu)' = n P_{n-1}^{\nu+1}`.

## Source & Attribution

- **Title**: *A Golub-Welsch version for simultaneous Gaussian quadrature*
- **Author(s)**: Walter Van Assche (KU Leuven)
- **Copyright**: Copyright © 2023 Walter Van Assche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.11864 (`arXiv:2309.11864v1`, dated `2023-09-21`); DOI: https://doi.org/10.1007/s11075-024-01767-2; compiled text in `main.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Umbrella module**: [`Papers.arxiv_2309_11864`](Papers/arxiv_2309_11864/) (all paper declarations live in `namespace Papers.arxiv_2309_11864`)

## Formalization Scope

This formalization covers all mathematical definitions, properties, recurrence relations, spectral characterizations, Borges exactness and Golub–Welsch theorems, stepline normality proofs for both modified Bessel weight systems, exact base matrices, and symbolic `N = 2` witnesses in Sections 2, 2.1, 2.2, 2.3, 3, 4, 5, 6.1, and 6.2 of `arXiv:2309.11864v1`.

In Section 3 (lines 325–329), the Cauchy contour integral quadrature error formula is formalized on circular contours `|z| = r₀` enclosing compactly supported measures and quadrature nodes.

Four statement discrepancies in the compiled source text are documented with Lean counterexamples in `README.md` (`## Formalization Notes`), together with full proved repaired theorems for Items 1, 2, and 4 and the repaired `+1` residue factor plus convergence and strict positivity of the repaired series for Item 3.

The following prose background remarks and numerical experiments lie outside the scope of this formalization:
- **External background theorems cited in prose**: general perfectness of Angelesco and Nikishin systems (Section 2, lines 155–165), the Stieltjes integral identity for `ρ_ν(x) / ρ_{ν+1}(x)` (Section 2.2, lines 206–209), and the external Mittag-Leffler partial-fraction identity for `w₁(x) / w₂(x)` (Section 2.3, lines 245–247; note that `BesselIWeights.lean` formally refutes the printed negative-residue series and proves the repaired `+1` residue factor `J_ν(j)/J_{ν+1}'(j) = 1` together with convergence and positivity of the repaired series, while the Mittag-Leffler identity itself remains outside scope). For both modified Bessel pairs `(K_ν, K_{ν+1})` and `(I_ν, I_{ν+1})`, stepline normality for every `N : ℕ` is proved directly without appealing to Nikishin system theory.
- **Section 2.1 classical examples**: Borel weight measures and finite moments are proved for multiple Hermite, multiple Laguerre of the first and second kinds, and Jacobi–Piñeiro weights; explicit moments and `![1, 1]` normality witnesses are proved for multiple Laguerre of the second kind and Jacobi–Piñeiro (alongside `m ≤ 4` stepline normality and an `N = 2` Golub–Welsch witness for Laguerre of the second kind), whereas all-multi-index perfectness for these three families is not proved here.
- **Numerical floating-point outputs and concluding remarks**: Maple/Matlab scripts (`Algorithm 1` and `Algorithm 2`), floating-point node/weight/quadrature tables (`Figures 6.1–6.4`), and the Section 7 discussion of bidiagonal total positivity (lines 777–810).

## Module Map

| Source section(s) | Lean module | Main formalized results |
| :--- | :--- | :--- |
| Sections 2, 2.1, 3 (Theorem 1), 4 (Properties 5–6), and 5 (Theorem 2) | [GeneralTheory.lean](Papers/arxiv_2309_11864/GeneralTheory.lean) | Classical weight measures and finite moments (`multipleHermiteMeasure`, `multipleLaguerreFirstMeasure`, `multipleLaguerreSecondMeasure`, `jacobiPineiroMeasure`), `![1, 1]` normality witnesses, `multipleOrthogonal_hermitePade_theory`, `borges_simultaneous_quadrature` (including circular-contour `|z| = r₀` Cauchy error), `stepline_two_recurrence_and_hessenberg`, `golubWelsch_simultaneous_quadrature`, and `golubWelsch_multipleLaguerreSecond_witness` |
| Section 2.2 (lines 191–205) | [BesselKWeights.lean](Papers/arxiv_2309_11864/BesselKWeights.lean) | Macdonald integral representation (`besselK_eq_integral_exp_sub_div`), weight `ρ_ν` (`macdonaldWeight`), shifted weights `x^α ρ_ν` (`besselKAlphaWeight`), Borel measures and Mellin moments (`besselKMeasure`, `besselKPair`, `integral_pow_besselKMeasure`), vector Pearson ODE (`hasDerivAt_mul_besselKAlphaWeight_fst`/`snd`), and `0⁺`/`+∞` boundary limits |
| Section 2.2 (Properties 1–2, lines 210–230), Section 6.1 (lines 587–605) | [BesselKMOP.lean](Papers/arxiv_2309_11864/BesselKMOP.lean) | Vandermonde stepline normality for all `N` (`isNormalMultiIndex_besselKPair_stepline`), explicit `P_n` (`besselKSteplinePoly`) and `Property 2` recurrences (`typeIIMOP_besselKPair_recurrence`, `typeIFunction_besselKPair_recurrence`), repaired normalized `Property 1` Rodrigues formulas (`typeIMOP_besselKPair_eq_smul_rodriguesKPair`, `typeIFunction_besselKPair_eq_iteratedDeriv`, `mul_typeIFunction_macdonaldWeight_eq_iteratedDeriv`) and refutations (`not_rodrigues_besselK_unnormalized_eq_normalized`, `not_forall_rodrigues_besselK_paper`), Section 6.1 `A, D` matrices, `golubWelsch_besselKPair`, and `N = 2` witness (`golubWelsch_besselKPair_one_zero_witness`) |
| Section 2.3 (lines 232–247) | [BesselIWeights.lean](Papers/arxiv_2309_11864/BesselIWeights.lean) | Modified Bessel weights `ω_{ν,c}` (`besselIWeight`), measures `besselIMeasure` / `besselIPair`, noncentral `χ²` density bridge (`noncentralChiSquaredPDFReal_eq_mul_besselIWeight`), series moments (`hasSum_integral_pow_besselIMeasure`), `0⁺`/`+∞` limits, Pearson ODE repairs and counterexamples (`hasDerivAt_mul_besselIWeight_fst`/`snd`, `not_hasDerivAt_mul_besselIWeight_*_paper`, `not_forall_hasDerivAt_mul_besselIWeight_paper`), Mittag-Leffler ratio sign refutation (`paper_series_lt_besselIWeight_ratio`, `besselIWeight_ratio_ne_paper_series`, `not_forall_besselIWeight_ratio_eq_paper_series`), and repaired `+1` residue series convergence/positivity (`besselJ_div_deriv_besselJ_add_one_eq_one`, `summable_besselIWeight_repaired_series`, `besselIWeight_repaired_series_pos`) |
| Section 2.3 (Properties 3–4, Type II) | [BesselIMOP.lean](Papers/arxiv_2309_11864/BesselIMOP.lean) | Stepline normality for all `N` (`isNormalMultiIndex_besselIPair_stepline`), `Property 3` Type II raising (`derivative_typeIIMOP_besselIPair`), second moment (`integral_sq_besselIMeasure`), explicit `P_n^ν` (`besselISteplinePoly`), and `Property 4` Type II recurrence (`typeIIMOP_besselIPair_recurrence`, `steplineRecCoeff_besselIPair_zero`/`_one`/`_two`) |
| Section 2.3 (Properties 3–4, Type I), Section 6.2 (lines 692–702) | [BesselIGolubWelsch.lean](Papers/arxiv_2309_11864/BesselIGolubWelsch.lean) | Normalized Type I functions `Q_n^ν` (`besselITypeIFunction`), `Property 4` Type I recurrence (`typeIFunction_besselIPair_recurrence`), repaired Type I `Property 3` (`hasDerivAt_besselITypeIFunction`), counterexamples (`not_hasDerivAt_besselITypeIFunction_paper`, `not_forall_hasDerivAt_besselITypeIFunction_paper`, `not_exists_scaling_prop3_prop4_besselI`), Section 6.2 `A, D` matrices, `golubWelsch_besselIPair`, and exact `N = 2` witness (`golubWelsch_besselIPair_zero_one_witness`) |
| Formalization notes | `README.md` (`## Formalization Notes`) | Four verified statement discrepancies in `arXiv:2309.11864v1` with Lean counterexamples, full proved repairs for Items 1, 2, and 4, and repaired `+1` residue series properties for Item 3 |

## Verification

All modules compile without `sorry` or custom axioms, pass the Lean module-system and declaration linters, and verify three complete `N = 2` Golub–Welsch quadrature witnesses (`multipleLaguerreSecondMeasure`, `besselKPair 1 0`, and `besselIPair 0 1`) under standard Lean axioms.
