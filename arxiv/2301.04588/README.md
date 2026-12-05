# Integration of the Nonlinear Schrödinger Equation with a Self-Consistent Source and Nonzero Boundary Conditions (`arXiv:2301.04588v1`)

Lean 4 formalization of Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a self-consistent source and nonzero boundary conditions* (`arXiv:2301.04588v1`, 2023).

## Canonical Carriers

All definitions, lemmas, theorems, examples, joint non-vacuity witnesses, repairs, and counterexamples in `main.tex` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix (Fin 2) (Fin 2) ℂ`, `Fin 2 → ℂ`, `TauCeti.pauli`, `TauCeti.eqOn_zero_of_zero_on_real_axis`, `PaperLib.Analysis.PDE.ZeroCurvature`, `MeasureTheory.IntegrableOn`, and `MeasureTheory.MemLp`).

## Module Map

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2301_04588.lean` | Umbrella export | Re-exports all eleven modules |
| `Papers/arxiv_2301_04588/Defs.lean` | Sections 2–3 (lines 73–300), Definition 1 | `BoundaryParams`, `SatisfiesNLSWithSourceAt`, `SatisfiesSpectralVecAt`, `SatisfiesAdjointSpectralVecAt`, `SatisfiesConditionA`, `SatisfiesConditionB`, `zsOperatorMat`, `jostModelMatrix`, `scatteringMatrix`, `ScatteringData`, `IsScatteringDataFor`, `SatisfiesGLMEquation` |
| `Papers/arxiv_2301_04588/ScatteringPreliminaries.lean` | Section 3 (lines 119–300) | `det_eq_of_satisfiesSpectralMatAt`, `det_jostSolution_of_tendsto`, `isInvolutionInvariant_jostModelMatrix`, `scattering_unimodular`, `scatteringCoeff_a_wronskian`, `scatteringCoeff_b_wronskian`, `wronskian_deriv_solution_eq`, `uniformXi_sq_sub_uniformP_sq` |
| `Papers/arxiv_2301_04588/LaxLemma.lean` | Section 4 (lines 301–330), Lemma 1 (Eqs. (32)–(34)) | `zsTimeMatrix`, `laxCurvatureMatrix_eq_sourceCommutatorSum_iff`, `lemma1_eq30_of_tendsto_zero`, `hasDerivAt_phi_of_eq30`, `lemma1_laxEvolutionVec_satisfiesSpectralVecAt_of_sum_zero`, `lemma1_laxEvolutionVec_satisfiesSpectralVecAt`, `lemma1_laxEvolutionMat_satisfiesSpectralMatAt`, `lemma1_literal_counterexample` |
| `Papers/arxiv_2301_04588/ScatteringEvolution.lean` | Section 4 (lines 355–405, 495–523) | `entrywiseDeriv_jostModelMatrix_sub_mul`, `eq_mul_of_satisfiesSpectralMatAt_of_tendsto`, `curlyH_eq_commutator`, `curlyH_eq_fPlus_mul_deriv_S`, `scatteringMatrix_ode_of_lax`, `scattering_a_const_of_deriv_zero`, `scattering_b_evolution`, `discrete_eigenvalue_const_of_isolated_zeros` |
| `Papers/arxiv_2301_04588/EvolutionCaseA.lean` | Section 4.1 (lines 334–450), Theorem 1 | `auxPhiMinusVec`, `auxPhiPlusVec`, `integral_vecDot_eq_zero_of_ne`, `curlyHm_eq_caseA`, `deriv_c_caseA`, `evolution_c_caseA`, `theorem1_evolution_caseA` |
| `Papers/arxiv_2301_04588/EvolutionCaseB.lean` | Section 4.2 (lines 452–570), Theorem 2 | `alpha_eq_of_conditionB`, `sourceAsympPlus_add_eq_zero`, `sourceAsympMinus_add_eq_zero`, `laxEvolutionMat_eq_caseB_atTop`, `laxEvolutionMat_eq_caseB_atBot`, `wronskian_vecInvolution_hm_eq_zero`, `curlyHm_eq_caseB`, `evolution_c_caseB`, `theorem2_evolution_caseB`, `theorem2_literal_eq_false_at_zero`, `theorem2_literal_eq_counterexample` |
| `Papers/arxiv_2301_04588/SolitonExample.lean` | Section 4, Example 1 (lines 572–608) | `SolitonParams`, `exampleSolitonParams`, `solitonU`, `nlsLHS_solitonU`, `solitonCaseA_satisfiesNLSWithSourceAt`, `solitonCaseA_satisfiesConditionA`, `solitonCaseB_satisfiesNLSWithSourceAt`, `solitonCaseB_satisfiesConditionB`, `solitonScatteringData_caseA_evolution`, `solitonScatteringData_caseB_evolution`, `example1_literal_u0_limit_ne`, `example1_literal_G1B_not_solution` |
| `Papers/arxiv_2301_04588/SolitonScattering.lean` | Section 4, Example 1 (lines 574–590) | `solitonU0_satisfiesInitialDecay`, `solitonU_inPotentialClass`, `solitonPhiVec`, `solitonPsiVec`, `solitonFMinus`, `solitonFPlus`, `solitonA_cont_props`, `solitonFMinus_eq_solitonFPlus_mul_scatteringMatrix`, `solitonU_isScatteringDataFor` |
| `Papers/arxiv_2301_04588/SolitonNonVacuityA.lean` | Theorem 1 & Example 1 Case (A) non-vacuity | `solitonAU`, `theorem1_evolution_caseA_example1` |
| `Papers/arxiv_2301_04588/SolitonCaseBAsymptotics.lean` | Theorem 2 & Example 1 Case (B) asymptotics | `solitonCaseBGConst`, `solQ`, `tendsto_solQ_C`, `solitonPhiVec_mixed_and_diff`, `solitonPsiVec_mixed_and_diff`, `solitonCaseBAU`, `solitonCaseBHalfPlane`, `soliton_cont_model_and_deriv_lim`, `soliton_laxDiff_lim` |
| `Papers/arxiv_2301_04588/SolitonNonVacuityB.lean` | Theorem 2 & Example 1 Case (B) non-vacuity | `theorem2_evolution_caseB_soliton`, `theorem2_evolution_caseB_example1` |

## Main Results

- **Definition 1 (Section 3, `main.tex:246–248`)**: `Papers.arxiv_2301_04588.ScatteringData` and `Papers.arxiv_2301_04588.IsScatteringDataFor`.
- **Lemma 1 (Section 4, Eqs. (32)–(34), `main.tex:316–330`)**: `Papers.arxiv_2301_04588.lemma1_eq30_of_tendsto_zero`, `Papers.arxiv_2301_04588.hasDerivAt_phi_of_eq30`, `Papers.arxiv_2301_04588.lemma1_laxEvolutionVec_satisfiesSpectralVecAt`, `Papers.arxiv_2301_04588.lemma1_laxEvolutionVec_satisfiesSpectralVecAt_of_sum_zero`, and `Papers.arxiv_2301_04588.lemma1_laxEvolutionMat_satisfiesSpectralMatAt`, together with literal-reading counterexample `Papers.arxiv_2301_04588.lemma1_literal_counterexample`.
- **Theorem 1 (Section 4.1, `main.tex:443–449`)**: `Papers.arxiv_2301_04588.theorem1_evolution_caseA`, with joint non-vacuity witness `Papers.arxiv_2301_04588.theorem1_evolution_caseA_example1` on `exampleSolitonParams` ($A_1 \equiv 1$, $\alpha_1 \equiv 1$).
- **Theorem 2 (Section 4.2, `main.tex:565–570`)**: Sharp repaired `Papers.arxiv_2301_04588.theorem2_evolution_caseB`, literal-display counterexamples `Papers.arxiv_2301_04588.theorem2_literal_eq_false_at_zero` and `Papers.arxiv_2301_04588.theorem2_literal_eq_counterexample`, and joint non-vacuity witnesses `Papers.arxiv_2301_04588.theorem2_evolution_caseB_soliton` and `Papers.arxiv_2301_04588.theorem2_evolution_caseB_example1` on `exampleSolitonParams` ($\beta_1 \equiv i$, $B_1 \equiv 1$).
- **Example 1 (Section 4, `main.tex:574–608`)**: Exact one-soliton PDE, spectral, condition, direct scattering, and scattering-evolution verification for Cases (A) and (B) (`solitonU_isScatteringDataFor`, `solitonCaseA_satisfiesNLSWithSourceAt`, `solitonCaseA_satisfiesConditionA`, `solitonCaseB_satisfiesNLSWithSourceAt`, `solitonCaseB_satisfiesConditionB`, `solitonScatteringData_caseA_evolution`, `solitonScatteringData_caseB_evolution`) on `exampleSolitonParams`, together with counterexamples `example1_literal_u0_limit_ne` and `example1_literal_G1B_not_solution`.

## Source & Attribution

- **Title**: *Integration of the nonlinear Schrödinger equation with a self-consistent source and nonzero boundary conditions*
- **Author(s)**: Anvar Reyimberganov
- **Copyright**: Copyright © 2023 Anvar Reyimberganov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.04588 (`arXiv:2301.04588v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), compiled file `main.tex`.

Four minor discrepancies appear in the compiled LaTeX source of `arXiv:2301.04588v1`. Each is witnessed by a formal counterexample and sharply repaired under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all downstream claims proved in full.

### 1. Unnormalized integration constant in Lemma 1 (Section 4, Eqs. (32)–(34), `main.tex:316–330`)

- **Compiled statement (`main.tex:317–329`)**: Lemma 1 asserts that for *any* functions $\phi_n(x, \xi, t)$ ($n = 1, \dots, 2N$) satisfying Eq. (32) ($\partial_x \phi_n = G_n^T f$), Eq. (33) ($G_n^T \sigma_3 f + i(\xi - \xi_n)\phi_n = 0$) and the Zakharov–Shabat equation $(L(t) - \xi I)H = 0$ for Eq. (34) ($H = \partial_t f - A f + \sum_{n=1}^{2N} F_n \phi_n$) follow automatically.
- **Discrepancy**: Eq. (32) specifies $\partial_x \phi_n = G_n^T f$ only up to an $x$-independent function $c_n(\xi, t)$, whereas the subsequent proof in the paper (`main.tex:345–349`) fixes $\phi_n$ via $\phi_n^\pm \in L^2(\mathbb{R})$ / vanishing asymptotics $\phi_n^\pm \to 0$ as $x \to \pm\infty$ (equivalently Eq. (33) at one point). Shifting $\phi_n$ by a nonzero constant preserves Eq. (32) while breaking Eq. (33) and producing a nonzero mismatch $i\sum_n (\xi - \xi_n) c_n(\xi, t) \sigma_3 F_n$ in $(L(t) - \xi I)H$.
- **Counterexample**:
  - `Papers.arxiv_2301_04588.lemma1_literal_counterexample` (`LaxLemma.lean`): concrete one-soliton solution (`exampleSolitonParams` with $\rho = 1$, $\nu = 4/5$, $\zeta = 3/5$, $c = 1$, $A_1 \equiv 1$, $\alpha_1 \equiv 1$, $g(t) = 2t$, $\xi = 2 \in \Sigma$, $\xi_1 = 3/5 \in (-1, 1)$) satisfying `InPotentialClass` Eq. (7), `SatisfiesInitialDecay` Eq. (6), Eq. (2), Condition (A) (Eq. (8)) with $F_1, G_1 \in L^2(\mathbb{R})$ solving Eqs. (3)–(4), Eq. (10) for $f$, and Eq. (32) for $\phi$ (shifted by $+1$ on the first index), for which Eq. (33) and $(L(t) - \xi I)H = 0$ for Eq. (34) both fail.
- **Sharp repair**: Fix the integration constant via vanishing asymptotics as $x \to \pm\infty$ (`Papers.arxiv_2301_04588.lemma1_eq30_of_tendsto_zero`) or directly by the Eq. (33) algebraic formula (`Papers.arxiv_2301_04588.hasDerivAt_phi_of_eq30`), under which Eq. (34) satisfies $(L(t) - \xi I)H = 0$ (`Papers.arxiv_2301_04588.lemma1_laxEvolutionVec_satisfiesSpectralVecAt`, `Papers.arxiv_2301_04588.lemma1_laxEvolutionMat_satisfiesSpectralMatAt`, and `Papers.arxiv_2301_04588.lemma1_laxEvolutionVec_satisfiesSpectralVecAt_of_sum_zero`).

### 2. Missing time factor $t$ in Theorem 2 (Section 4.2, `main.tex:569`)

- **Compiled statement (`main.tex:569`)**:
  $$c_k(t) = c_k(0) \exp\left(-2i\rho^2 - 4i\xi_k p_k + i \int_0^t (\beta_k(\tau) - \beta_k^*(\tau)) B_k(\tau)\,d\tau\right)$$
  (also missing the closing parenthesis in the display).
- **Discrepancy**: The factor $t$ is omitted from $-2i\rho^2 - 4i\xi_k p_k$, contradicting the immediately preceding ODE on `main.tex:561` ($\frac{dc_m}{dt} = (-2i\rho^2 - 4i\xi_m p_m + i(\beta_m(t) - \beta_m^*(t)) B_m(t)) c_m(t)$) and failing at $t = 0$ whenever $\rho^2 + 2\xi_k p_k \notin \pi \mathbb{Z}$ and $c_k(0) \neq 0$.
- **Counterexamples**:
  - `Papers.arxiv_2301_04588.theorem2_literal_eq_false_at_zero` (`EvolutionCaseB.lean`): concrete $t = 0$ witness ($\rho = 1$, $\xi_0 = 0$, $c_0 = 1$, $B \equiv 0$) where $c_0 \neq c_0 \exp(-2i)$.
  - `Papers.arxiv_2301_04588.theorem2_literal_eq_counterexample` (`EvolutionCaseB.lean`): refutes the literal evolution identity against the exact ODE solution.
- **Sharp repair**: Restore the factor $t$ on $-2i\rho^2 t - 4i\xi_k p_k t$, proved in `Papers.arxiv_2301_04588.evolution_c_caseB` and `Papers.arxiv_2301_04588.theorem2_evolution_caseB` (`EvolutionCaseB.lean`).

### 3. Missing factor $c$ in Example 1 initial data (Section 4, `main.tex:576`)

- **Compiled statement (`main.tex:576`)**:
  $$u_0(x) = \rho \cdot \frac{e^{i\alpha_+} e^{\nu x} + e^{i\alpha_-} e^{-\nu x}}{e^{\nu x} + c e^{-\nu x}}.$$
- **Discrepancy**: The factor $c$ is omitted before $e^{i\alpha_-} e^{-\nu x}$ in the numerator. Consequently, as $x \to -\infty$, the literal expression converges to $(\rho / c) e^{i\alpha_-}$ rather than $\rho e^{i\alpha_-}$, violating the initial boundary-decay condition Eq. (6) (`main.tex:91`) whenever $c \neq 1$, and disagreeing with $u(x, 0)$ in the subsequent one-soliton formulas on `main.tex:592` and `main.tex:599` (which include the factor $c$). In addition, the boundary phases satisfy the reflectionless trace-formula compatibility $e^{-i(\alpha_+ - \alpha_-)} = (\zeta + i\nu)/(\zeta - i\nu)$ from Section 3 (`main.tex:276`).
- **Counterexamples**:
  - `Papers.arxiv_2301_04588.solitonU0Literal_tendsto_atBot` (`SolitonExample.lean`): proves the left limit is $(\rho / c) e^{i\alpha_-}$.
  - `Papers.arxiv_2301_04588.example1_literal_u0_limit_ne` (`SolitonExample.lean`): concrete witness ($c = 2$, $\rho = 1$, $\nu = 4/5$) where the left limit disagrees with $\rho e^{i\alpha_-}$, `solitonU0Literal S 0 ≠ solitonU S 0 0 0`, and `SatisfiesInitialDecay` fails.
- **Sharp repair**: Include the factor $c$ in the second numerator term (`Papers.arxiv_2301_04588.solitonU` at $t = 0$, matching `main.tex:592` and `main.tex:599`), verified in `SolitonExample.lean`.

### 4. Sign of $e^{i\theta}$ in Example 1, Case (B) adjoint vector $G_1$ (Section 4, `main.tex:606`)

- **Compiled statement (`main.tex:606`)**: The third summand of $G_1$ in Case (B) is printed with second component $+e^{i\theta}$:
  $$\begin{pmatrix} -\frac{i(\zeta - i\nu)}{\rho} e^{i\alpha_- - 2i\rho^2 t} \\ e^{i\theta} \end{pmatrix} \frac{c^2 e^{-2\nu x + 8\zeta\nu t - 2g(t)}}{e^{\nu x} + c e^{-\nu x + 4\zeta\nu t - g(t)}}.$$
- **Discrepancy**: With $+e^{i\theta}$, the pairing $G_1^T \sigma_3 F_1$ fails to equal $B_1(t)$ at every $(x, t)$ whenever $B_1(t) \neq 0$, violating Condition (B) (Eq. (9), `main.tex:112`).
- **Counterexamples**:
  - `Papers.arxiv_2301_04588.solitonGVecBLiteral_sigma3Pairing_ne` (`SolitonExample.lean`): proves `sigma3Pairing (solitonGVecBLiteral ...) (solitonFB ...) ≠ B₁ t` at every $(x, t)$ with $B_1(t) \neq 0$.
  - `Papers.arxiv_2301_04588.example1_literal_G1B_not_solution` (`SolitonExample.lean`): concrete refutation of `SatisfiesConditionB` on `exampleSolitonParams` with $\beta_1 \equiv 0$, $B_1 \equiv 1$.
- **Sharp repair**: Replace $+e^{i\theta}$ with $-e^{i\theta}$ in `Papers.arxiv_2301_04588.solitonGVecB` (`SolitonExample.lean`), verified to satisfy the adjoint spectral equation Eq. (4) (`solitonGVecB_satisfiesAdjointSpectralVecAt`), Condition (B) (`solitonCaseB_satisfiesConditionB`), and the defocusing NLS equation with self-consistent source Eq. (2) (`solitonCaseB_satisfiesNLSWithSourceAt`).
