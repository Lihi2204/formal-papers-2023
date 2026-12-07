# Roundoff Error Analysis of the Double-Exponential Formula-Based Method for the Matrix Sign Function (`arXiv:2309.17228v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomoya Miyashita, Shuhei Kudo, and Yusaku Yamamoto, *Roundoff error analysis of the double exponential formula-based method for the matrix sign function* (`arXiv:2309.17228v2`, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on explicit asymptotic approximations, source domain refinements, and conventions in Tomoya Miyashita, Shuhei Kudo, and Yusaku Yamamoto, *Roundoff error analysis of the double exponential formula-based method for the matrix sign function* (`arXiv:2309.17228v2`, 2023; compiled source `JSIAML_instructions_arXiv.tex`).

1. **First-order $O(\mathbf{u}^2)$ truncation in the LU backward-error bound (Eq. (13), `JSIAML_instructions_arXiv.tex:247`)**:
   - Combining $\|\hat{U}\|_F \le n \hat{\rho}_n \|\tilde{B}\|_2$ with $\|\tilde{B}\|_2 \le \|B\|_2 + \gamma_n \|A\|_F^2$ yields the exact upper bound
     $$\|\Delta B_j''\|_F \le n^2 \gamma_{3n} \hat{\rho}_n \bigl(\|t^2 I + A^2\|_2 + \gamma_n \|A\|_F^2\bigr),$$
     from which the preprint explicitly drops the second-order $O(\mathbf{u}^2)$ term $n^2 \gamma_{3n} \hat{\rho}_n \gamma_n \|A\|_F^2$ via $\simeq$ to state the first-order bound $n^2 \gamma_{3n} \hat{\rho}_n \|t^2 I + A^2\|_2$.
   - In `Papers/arxiv_2309_17228/TermwiseError.lean`, `frobenius_luBackwardError_exact_le` establishes $\|\Delta B_j''\|_F \le n^2 \gamma_{3n}(u) \hat{\rho}_n \|\tilde{B}\|_2$ in terms of the perturbed matrix $\tilde{B}$, and `frobenius_luBackwardError_firstOrder_le` combines this with $\|\tilde{B} - B\|_F \le \gamma_n(u) \|A\|_F^2$ to prove the exact inequality $\|\Delta B_j''\|_F \le n^2 \gamma_{3n}(u) \hat{\rho}_n (\|t^2 I + A^2\|_2 + \gamma_n(u) \|A\|_F^2)$ retaining the $O(\mathbf{u}^2)$ term.

2. **Double-exponential quadrature approximation of the discrete roundoff sums (Eqs. (22) and (38), `JSIAML_instructions_arXiv.tex:297,374`)**:
   - In Sections 3.3 and 3.4, the preprint bounds the discrete DE quadrature sums $\|E_1\|_F$ and $\|E_2\|_F$ and then replaces the trapezoidal sums $\frac{2}{\pi} h \sum_{k=N^-}^{N^+} \cdots \phi'(kh)$ by the continuous integrals $\frac{2}{\pi} \int_{-\infty}^\infty \cdots \phi'(x)\,dx = \frac{2}{\pi} \int_0^\infty \cdots dt$ (marked $\simeq$ in Eqs. (22) and (38)).
   - In `Papers/arxiv_2309_17228/DEQuadrature.lean`, `TermwiseError.lean`, and `SummationError.lean`, we formalize the exact discrete sum upper bounds (`frobenius_termwiseErrorMatrix_le`, `frobenius_summationErrorMatrix_le`, `frobenius_simplifiedRoundoffError_le`), the exact change-of-variables identity (`integral_deTransformDeriv_smul_comp_eq_integral_Ioi`), and the exact continuous integral upper bounds (`two_div_pi_mul_integral_Ioi_termwiseBound_le`, `two_div_pi_mul_gammaFactor_mul_integral_Ioi_frobenius_le`) separately so no approximate step is conflated with an exact inequality.

3. **Singular endpoint $c = -a^2$ in Appendix A, Lemma 2 (`JSIAML_instructions_arXiv.tex:521-533`)**:
   - Lemma 2 in the preprint states $\int_0^\infty (x^4 + 2 c x^2 + a^4)^{-1/2}\,dx = a^{-1} K(\sqrt{a^2 - c}/(a\sqrt{2}))$ for $a > 0$ and $|c| \le a^2$. At the endpoint $c = -a^2$, the integrand becomes $|x^2 - a^2|^{-1}$, which has a non-integrable singularity at $x = a$, and the elliptic modulus equals $k = 1$, where $K(1) = \int_0^{\pi/2} (\cos\theta)^{-1}\,d\theta$ also diverges (`appendix_lemma2_not_integrableOn_neg_sq` and `not_intervalIntegrable_legendreK_one`).
   - Accordingly, `appendix_lemma2_integrableOn` and `appendix_lemma2` sharpen the hypothesis to $-a^2 < c \le a^2$ (excluding the singular endpoint $c = -a^2$ while retaining the convergent endpoint $c = a^2$). Every application in Section 3.4 satisfies $-a^2 < c$ because $\mathrm{Re}(\lambda_j) \ne 0$ implies $c = \mu_j^2 - \nu_j^2 > -(\mu_j^2 + \nu_j^2) = -a^2$.

## Source & Attribution

- **Title**: *Roundoff error analysis of the double exponential formula-based method for the matrix sign function*
- **Author(s)**: Tomoya Miyashita, Shuhei Kudo, Yusaku Yamamoto
- **Copyright**: Copyright © 2023 Tomoya Miyashita, Shuhei Kudo, Yusaku Yamamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.17228 (`arXiv:2309.17228v2`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization formalizes the general Jordan-form matrix sign definition and integral representation in Section 1, the analytical derivations in Sections 2–3 (following the paper's restriction to diagonalizable matrices for the roundoff error analysis), the condition-number sandwich in Section 4, and all three auxiliary integral lemmas in Appendix A of `arXiv:2309.17228v2` (compiled source `JSIAML_instructions_arXiv.tex`) under standard Lean axioms:

- **Section 1 (Matrix sign function and integral representation)**:
  - Scalar sign function $\mathrm{sign}(z)$ on $\{z \in \mathbb{C} \mid \mathrm{Re}(z) \neq 0\}$ (`scalarSign`), general Jordan-decomposition matrix sign function $\mathrm{sign}(A) = X(\bigoplus_b \mathrm{sign}(\mu_b) I_{s_b}) X^{-1}$ (`jordanMatrixSign`, Eq. (2)), and its diagonalizable specialization `matrixSign`, including involution, commutation with $A$, basis/Jordan-decomposition independence (`jordanMatrixSign_eq_of_conj_jordanMatrix_eq`, `matrixSign_eq_of_conj_diagonal_eq`), and a non-diagonalizable $2 \times 2$ Jordan block witness (`exists_jordanBlock_fin_two_matrixSign_witness`).
  - Improper Bochner integral representation $\mathrm{sign}(A) = \frac{2}{\pi} \int_0^\infty (t^2 I + A^2)^{-1} A \, dt$ proved both for general Jordan decompositions (`jordanMatrixSign_eq_two_div_pi_smul_integral_Ioi`) and for diagonalizable matrices (`matrixSign_eq_two_div_pi_smul_integral_Ioi`, Eq. (3)).
- **Section 2 (Double-exponential quadrature)**:
  - Variable transformation $\phi(x) = \exp(\frac{\pi}{2}\sinh x)$ (`deTransform`), positivity, strict monotonicity, asymptotic limits at $\pm\infty$, Bochner change of variables $\int_{-\infty}^\infty \phi'(x) f(\phi(x)) \, dx = \int_0^\infty f(t) \, dt$ (`integral_deTransformDeriv_smul_comp_eq_integral_Ioi`), and the truncated DE quadrature sum (`deQuadratureSum`).
- **Section 3.1 (Roundoff error decomposition)**:
  - True outer-rounded error $E_{\mathrm{true}}$ (`trueRoundoffError`), reduction to $E$ under exact scalar operations (`trueRoundoffError_eq_simplifiedRoundoffError_of_exact_scalar`), algebraic decomposition $E = E_{\mathrm{sum}} + E_{\mathrm{term}}$ (`simplifiedRoundoffError_eq_add`), and Frobenius majorization by $E_1$ (`frobenius_weighted_termwise_error_le`, `frobenius_termwiseErrorMatrix_le`).
- **Sections 3.2–3.3 (Termwise resolvent error $E_1$)**:
  - Matrix-product formation error $\|\Delta B'\|_F \le \gamma_n(u)\|A\|_F^2$ (`frobenius_formationError_le`), GEPP LU backward error with growth factor $\hat{\rho}_n$ (`frobenius_luBackwardError_exact_le` and first-order `frobenius_luBackwardError_firstOrder_le`), columnwise and Frobenius forward error bounds for $\tilde{E}_1(t) = \hat{Y}(t) - Y(t)$ (`norm_col_sub_le`, `frobenius_resolventError_le`), similarity bounds in terms of $\kappa_2(X)$ (`frobenius_sq_le_l2CondNumber_sq_mul`, `l2_opNorm_resolvent_poly_le`, `l2_opNorm_resolvent_inv_le`, `frobenius_resolventIntegrand_le`), interval splitting at $t_1 = \sqrt{2}\|\Lambda\|_F$, and the main $O(n^3 \kappa_2(X)^4)$ integral upper bound (`two_div_pi_mul_integral_Ioi_termwiseBound_le`).
- **Sections 3.4–3.5 (Summation error $E_2$, total error scaling, and non-vacuity)**:
  - Higham's refined componentwise summation bound (`entryAbs_sum_sub_flMatSum_refined_le`) and Frobenius summation bound (`frobenius_sum_sub_flMatSum_refined_le`, `frobenius_summationErrorMatrix_le`), elliptic-integral evaluation and logarithmic bound (`integral_Ioi_zero_inv_norm_add_sq_eq_and_le`), the $O(n \kappa_2(X))$ integral upper bound on $E_2$ (`two_div_pi_mul_gammaFactor_mul_integral_Ioi_frobenius_le`), unconditional asymptotic dominance of $E_1$ over $E_2$ as $\kappa_2(X) \to +\infty$ (`tendsto_summationErrorBound_div_termwiseErrorBound_atTop_kappaX`, `eventually_summationErrorBound_le_termwiseErrorBound_atTop_kappaX`), explicit polynomial scaling threshold (`summationErrorBound_le_termwiseErrorBound_scaling`), spectral singularity comparison as $|\mathrm{Re}(\lambda_j)| \to 0^+$ (`tendsto_summationSpectralFactor_div_termwiseSpectralFactor_nhdsGT_zero`), and a concrete $2 \times 2$ nonnormal witness (`exists_nonnormal_matrixSign_witness`).
- **Section 4 & Appendix A**:
  - Condition-number sandwich $\kappa_2(A) \le \kappa_F(A) \le n\,\kappa_2(A)$ (`frobeniusCondNumber_sandwich`) and Appendix A Lemmas 1–3 (`appendix_lemma1`, `appendix_lemma2_integrableOn`, `appendix_lemma2`, `appendix_lemma2_not_integrableOn_neg_sq`, `not_intervalIntegrable_legendreK_one`, `appendix_lemma3`). Empirical hardware timings and log-log regression slopes in Section 4 are experimental measurements and outside the scope of deductive proof.

## Module Structure

- `Papers/arxiv_2309_17228/MatrixSign.lean`: Section 1 definitions (including general Jordan decomposition and diagonalizable specialization), basis/Jordan independence, improper integral representations, Section 4 condition-number sandwich, and Appendix A Lemmas 1–3.
- `Papers/arxiv_2309_17228/DEQuadrature.lean`: Section 2 double-exponential change of variables and Section 3.1 roundoff error decomposition.
- `Papers/arxiv_2309_17228/TermwiseError.lean`: Sections 3.2–3.3 formation/GEPP backward error analysis, $\kappa_2(X)$ similarity bounds, and interval-split bound on $E_1$.
- `Papers/arxiv_2309_17228/SummationError.lean`: Sections 3.4–3.5 summation error bound on $E_2$, total roundoff error scaling comparison, and nonnormal $2 \times 2$ witness.

All declarations in `Papers/arxiv_2309_17228/` are scoped inside `namespace Papers.arxiv_2309_17228`. See `## Formalization Notes` for formalization notes regarding explicit asymptotic approximations and endpoint domain refinements in the preprint.
