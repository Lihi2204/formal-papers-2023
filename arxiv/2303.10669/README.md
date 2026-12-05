# Formalization of `arXiv:2303.10669v1`: Inverse Problem of Determining the Order of the Fractional Derivative in the Rayleigh–Stokes Equation

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Ravshan Ashurov and Oqila Mukhiddinova, *Inverse problem of determining the order of the fractional derivative in the Rayleigh-Stokes equation* (`arXiv:2303.10669v1`), together with compiling Lean counterexamples and amended statements (all inside `namespace Papers.arxiv_2303_10669`).

### 1. Section 3, Lemma 3.1 (2) — Time derivative at $t = 0$

- **Source location**: `arXiv:2303.10669v1`, Section 3, Lemma 3.1, item (2).
- **Note**: Item (2) states $\partial_t B_\alpha(\lambda, t) < 0$ for all $t \ge 0$. While $B_\alpha(\lambda, t)$ is strictly decreasing on $[0, \infty)$ and differentiable with $\partial_t B_\alpha(\lambda, t) < 0$ for every $t > 0$, it is not differentiable at $t = 0$: its right-hand difference quotient $\frac{B_\alpha(\lambda, t) - B_\alpha(\lambda, 0)}{t}$ diverges to $-\infty$ as $t \to 0^+$.
- **Lean counterexample**: `tendsto_slope_propagator_zero_atBot` and `not_differentiableWithinAt_propagator_zero` in `Papers/arxiv_2303_10669/PropagatorRegularity.lean`.
- **Amended formalization**: `hasDerivAt_propagator` and `deriv_propagator_neg` in `Papers/arxiv_2303_10669/PropagatorRegularity.lean` state and prove $\partial_t B_\alpha(\lambda, t) < 0$ for all $t > 0$.

### 2. Section 4, Lemma 4.3 — Constant in the short-time upper bound for $F(\xi, t_0, \alpha)$

- **Source location**: `arXiv:2303.10669v1`, Section 4, Lemma 4.3.
- **Note**: For $0 \le \xi \le c_0 t_0$ with $t_0 \ge 1$ and $\alpha \in [\alpha_0, 1)$, Lemma 4.3 states $F(\xi, t_0, \alpha) \le -\frac{3}{4}\lambda^2 t_0^{2\alpha}$. While $F(0, t_0, \alpha) = -\lambda^2 t_0^{2\alpha}$, near the cutoff $\xi = c_0 t_0$ the quantity $F(\xi, t_0, \alpha) = (\lambda\gamma\xi^\alpha)^2 - (\lambda t_0^\alpha - \xi t_0^{\alpha-1})^2$ can exceed $-\frac{3}{4}\lambda^2 t_0^{2\alpha}$, so the constant $-\frac{3}{4}$ is too negative.
- **Lean counterexample**: `exists_principalNumer_gt_neg_three_fourths` in `Papers/arxiv_2303_10669/KernelDefs.lean`.
- **Amended formalization**: `principalNumer_le` in `Papers/arxiv_2303_10669/KernelDefs.lean` establishes the sharp bound $F(\xi, t_0, \alpha) \le -\frac{1}{4}\lambda^2 t_0^{2\alpha}$ for all $0 \le \xi \le c_0 t_0$, which is sufficient for all subsequent estimates in Section 5.

### 3. Section 4, Lemma 4.6 — Factor in the large-$\xi$ upper bound for $|F(\xi, t_0, \alpha)|$

- **Source location**: `arXiv:2303.10669v1`, Section 4, Lemma 4.6.
- **Note**: For $\xi > c_0 t_0$ with $t_0 \ge 1$ and $\alpha \in (0, 1)$, Lemma 4.6 states $|F(\xi, t_0, \alpha)| \le 2(\gamma + 1)^2 (\lambda^2 \xi^{2\alpha} + \xi^2)$. Because $c_0 = c_0(\gamma, \alpha_0, \lambda_1)$ can be strictly smaller than $1$ (for instance, $c_0 = 1 / 64$ when $\gamma = 1$, $\alpha_0 = 1/2$, $\lambda_1 = 1$), substituting $t_0 < \xi / c_0$ introduces a factor $c_0^{-\alpha} > 1$, so the coefficient $2(\gamma + 1)^2$ can be exceeded.
- **Lean counterexample**: `exists_abs_principalNumer_gt_two_mul_gamma_add_one_sq` in `Papers/arxiv_2303_10669/KernelDefs.lean`.
- **Amended formalization**: `abs_principalNumer_le_of_gt` in `Papers/arxiv_2303_10669/KernelDefs.lean` proves $|F(\xi, t_0, \alpha)| \le 2(\gamma + \max(1, c_0^{-\alpha}))^2 (\lambda^2 \xi^{2\alpha} + \xi^2)$ for all $\xi > c_0 t_0$.

### 4. Section 2, Theorems 2.2 and 2.3 — Nonzero datum $\varphi \neq 0$, compact subintervals $[\alpha_0, \alpha_1] \subset (0, 1)$, and endpoint inequalities

- **Source location**: `arXiv:2303.10669v1`, Section 2, Theorems 2.2 and 2.3.
- **Note**:
  1. Theorem 2.2 states strict decrease of $U(t_0, \alpha) = \|u(t_0)\|^2$ for every $\varphi \in H$, and Theorem 2.3 asserts uniqueness of $\alpha$ for every $\varphi \in H$. When $\varphi = 0$, $U(t_0, \alpha) = 0$ is identically zero in $\alpha$.
  2. Both theorems state a threshold $T_0$ independent of $\alpha \in (0, 1)$ across the entire open interval $(0, 1)$. For any fixed $t_0 \ge 100$ and $\varphi \neq 0$, $U(t_0, \alpha) \to 0$ as $\alpha \to 0^+$, whereas $U(t_0, 1/2)$ scales with $\|\varphi\|^2$ and satisfies $U(t_0, 1/2) > 10^{-4} \|\varphi\|^2 t_0^{-3}$ (for instance, for the first-mode unit datum $\varphi = v_1$ with $\gamma = 1, \lambda_1 = 1$, $U(t_0, \alpha) \to e^{-t_0}$ as $\alpha \to 1^-$ and $U(t_0, 1/2) > 10^{-4} t_0^{-3}$), so $U(t_0, \cdot)$ cannot be monotone on all of $(0, 1)$.
  3. On an open interval $(\alpha_0, \alpha_1)$, a strictly decreasing continuous function does not attain its boundary infimum or supremum on $(\alpha_0, \alpha_1)$, so existence on $(\alpha_0, \alpha_1)$ requires strict inequalities $\inf < d_0 < \sup$, whereas non-strict inequalities $\inf \le d_0 \le \sup$ characterize existence on the closed subinterval $[\alpha_0, \alpha_1]$.
- **Lean counterexamples**: `solutionNormSq_zero` and `exists_solutionNormSq_lt_half_harmonicDiagOp` in `Papers/arxiv_2303_10669/InverseOrderDetermination.lean`.
- **Amended formalization**: `antitoneOn_solutionNormSq`, `strictAntiOn_solutionNormSq`, `inverseSolution_Icc_iff`, `inverseSolution_pair_unique_of_Icc`, `existsUnique_order_inverseSolution_Icc`, and `inverseSolution_Ioo_iff` in `Papers/arxiv_2303_10669/InverseOrderDetermination.lean`.

### 5. Section 7.3 (Equation (7.1)) — Domain inclusion between $D(A)$ and $D(\Phi(A))$

- **Source location**: `arXiv:2303.10669v1`, Section 7.3, Equation (7.1) and surrounding text.
- **Note**: Section 7.3 assumes $D(\Phi(A)) \subseteq D(A)$ and immediately specializes to $\Phi(\lambda) \equiv 1$, for which $\Phi(A) = I$ has domain $D(\Phi(A)) = H \not\subseteq D(A)$ whenever $A$ is unbounded. In fact, evaluating $\|\Phi(A) u(t_0)\|^2$ for $t_0 > 0$ using $u(t_0) \in D(A)$ uses the reverse inclusion $D(A) \subseteq D(\Phi(A))$.
- **Lean counterexample**: `not_spectralMap_const_one_domain_le_domain_harmonicDiagOp` in `Papers/arxiv_2303_10669/SpectralOperator.lean`.
- **Amended formalization**: `forwardSolution_mem_spectralMap_domain`, `observableNormSq_eq_norm_sq`, and `observableNormSq_eq_tsum` in `Papers/arxiv_2303_10669/ForwardEvolution.lean`, and `antitoneOn_observableNormSq`, `strictAntiOn_observableNormSq`, `inverseObservableSolution_Icc_iff`, `inverseObservableSolution_pair_unique_of_Icc`, and `inverseObservableSolution_id_iff` in `Papers/arxiv_2303_10669/InverseOrderDetermination.lean`, formulated under `A.domain ≤ (spectralMap A hA Φ).domain`.

## Source & Attribution

- **Title**: *Inverse problem of determining the order of the fractional derivative in the Rayleigh-Stokes equation*
- **Author(s)**: Ravshan Ashurov, Oqila Mukhiddinova
- **Copyright**: Copyright © 2023 Ravshan Ashurov, Oqila Mukhiddinova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10669 (`arXiv:2303.10669v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization proves the mathematical results of Ravshan Ashurov and Oqila Mukhiddinova (*Inverse problem of determining the order of the fractional derivative in the Rayleigh-Stokes equation*, `arXiv:2303.10669v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations isolated inside `namespace Papers.arxiv_2303_10669`.

Given a Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, an unbounded positive self-adjoint operator $A : D(A) \subseteq H \to H$ with compact inverse, a viscosity parameter $\gamma > 0$, a fractional derivative order $\alpha \in (0, 1)$, and an initial datum $\varphi \in H$, the forward Rayleigh–Stokes Cauchy problem is
$$u'(t) + A u(t) + \gamma\,\partial_t^\alpha (A u)(t) = 0 \quad (0 < t \le T), \qquad u(0) = \varphi,$$
where $\partial_t^\alpha$ denotes the left-sided Riemann–Liouville fractional derivative of order $\alpha$ with basepoint $0$. The inverse problem asks to recover the pair $(u(t), \alpha)$ from the additional squared-norm measurement
$$U(t_0, \alpha) := \|u(t_0)\|^2 = d_0 \qquad (t_0 \ge T_0),$$
or more generally from the spectral observable $\|\Phi(A) u(t_0)\|^2 = d_0$ for a real-valued symbol $\Phi$ with $D(A) \subseteq D(\Phi(A))$.

### Scope & Precision Notes

- **Compact subintervals $[\alpha_0, \alpha_1] \subset (0, 1)$ and nonzero datum $\varphi \neq 0$**: The strict decrease of $U(t_0, \alpha)$ and uniqueness of the recovered order $\alpha$ hold on any prescribed compact subinterval $[\alpha_0, \alpha_1] \subset (0, 1)$ for $t_0 \ge T_0(\gamma, \alpha_0, \alpha_1, \lambda_1)$ and $\varphi \neq 0$. Explicit Lean counterexamples show that $U(t_0, \alpha)$ is constant when $\varphi = 0$ and cannot be uniformly decreasing across the entire open interval $(0, 1)$ for any fixed $t_0 \ge 100$.
- **Boundary-point regularity and kernel estimates**: All sharp adjustments to endpoint statements and intermediate kernel bounds are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module & Section Correspondence

Root entry module: `Papers/arxiv_2303_10669.lean` (re-exports all 9 submodules below).

| Source (`arXiv:2303.10669v1`) | Lean Module | Key Declarations |
|---|---|---|
| Section 2, Equation (2.1) (unbounded positive self-adjoint operator with compact inverse) | `Papers/arxiv_2303_10669/SpectralOperator.lean` | `IsUnbounded`, `firstEigenvalue`, `IsEigenbasisOf`, `IsPositiveCompactInv`, `exists_nat_eigenbasis` |
| Section 2 & Section 6, Equation (2.2) (abstract forward Rayleigh–Stokes Cauchy problem) | `Papers/arxiv_2303_10669/ForwardEvolution.lean` | `applyCurve`, `IsForwardSolution`, `IsForwardSolutionIci`, `forwardSolution`, `isForwardSolution_forwardSolution`, `eq_forwardSolution_of_isForwardSolution` |
| Section 2, Definition 2.1 & Equation (2.3) (inverse problem and squared-norm datum) | `Papers/arxiv_2303_10669/ForwardEvolution.lean`, `Papers/arxiv_2303_10669/InverseOrderDetermination.lean` | `solutionNormSq`, `IsInverseSolution` |
| Section 2, Theorem 2.2 & Section 6 (continuity and monotonicity of $U(t_0, \alpha)$) | `Papers/arxiv_2303_10669/InverseOrderDetermination.lean` | `continuousOn_solutionNormSq_alpha`, `antitoneOn_solutionNormSq`, `strictAntiOn_solutionNormSq`, `solutionNormSq_zero`, `exists_solutionNormSq_lt_half_harmonicDiagOp` |
| Section 2, Theorem 2.3 & Remark (existence, uniqueness, and two-time consistency) | `Papers/arxiv_2303_10669/InverseOrderDetermination.lean` | `inverseSolution_Icc_iff`, `inverseSolution_pair_unique_of_Icc`, `existsUnique_order_inverseSolution_Icc`, `inverseSolution_Ioo_iff`, `eq_alpha_of_two_observation_times` |
| Section 3, Equation (3.2), Lemma 3.1, Lemma 3.2 (contour spectral density, mode propagator, ODE, decay) | `Papers/arxiv_2303_10669/KernelDefs.lean`, `Papers/arxiv_2303_10669/PropagatorRegularity.lean`, `Papers/arxiv_2303_10669/PropagatorODE.lean`, `Papers/arxiv_2303_10669/VolterraUniqueness.lean` | `spectralDensity`, `propagator`, `integral_spectralDensity_eq_one`, `propagator_zero`, `propagator_pos`, `deriv_propagator_neg`, `tendsto_slope_propagator_zero_atBot`, `volterra_propagator`, `isScalarCauchySolution_mul_propagator`, `eq_mul_propagator_of_isScalarCauchySolution`, `mul_propagator_lt_min`, `integral_propagator_le_inv` |
| Section 3 (Equation (3.6)) & Section 4 (Equation (4.1), Lemma 4.1, Equation (4.2), Lemmas 4.2–4.6) | `Papers/arxiv_2303_10669/KernelDefs.lean` | `rescaledNum`, `rescaledShift`, `rescaledDensity`, `principalNumer`, `gamma_add_one_eq_integral`, `isBigO_integral_exp_neg_mul_rpow`, `cutoffConst`, `rescaledShift_ge`, `principalNumer_le`, `rescaledDensity_ge`, `rescaledDensity_le_of_gt`, `abs_principalNumer_le_of_gt` |
| Section 5 (with Equation (3.7) & Lemma 3.3: $\alpha$-derivative and strict monotonicity of $B_\alpha(\lambda, t_0)$ for $t_0 \ge T_0$) | `Papers/arxiv_2303_10669/PropagatorAlphaDeriv.lean`, `Papers/arxiv_2303_10669/PropagatorAlphaMonotone.lean` | `derivTerm1`..`derivTerm5`, `hasDerivAt_propagator_alpha`, `differentiableOn_propagator_alpha`, `thresholdTime`, `one_le_thresholdTime`, `deriv_propagator_alpha_neg`, `strictAntiOn_propagator_alpha` |
| Sections 7.1–7.2 (concrete elliptic Sturm–Liouville, harmonic oscillator, and matrix models) | `Papers/arxiv_2303_10669/SpectralOperator.lean`, `Papers/arxiv_2303_10669/ForwardEvolution.lean`, `Papers/arxiv_2303_10669/InverseOrderDetermination.lean` | `harmonicDiagOp`, `TauCeti.harmonicOscillator1D`, `matrixRayleighOp`, `existsUnique_order_inverseSolution_harmonicDiagOp`, `existsUnique_order_inverseSolution_harmonicOscillator1D`, `existsUnique_order_inverseSolution_matrixRayleighOp` |
| Section 7.3, Equation (7.1) (generalized spectral observable $\|\Phi(A) u(t_0)\|^2 = d_0$) | `Papers/arxiv_2303_10669/SpectralOperator.lean`, `Papers/arxiv_2303_10669/ForwardEvolution.lean`, `Papers/arxiv_2303_10669/InverseOrderDetermination.lean` | `spectralMap`, `observableNormSq`, `IsInverseObservableSolution`, `antitoneOn_observableNormSq`, `strictAntiOn_observableNormSq`, `inverseObservableSolution_Icc_iff`, `inverseObservableSolution_pair_unique_of_Icc`, `inverseObservableSolution_id_iff` |
