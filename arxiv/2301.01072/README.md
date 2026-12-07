# Splitting-Type Variational Problems with Asymmetrical Growth Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Michael Bildhauer and Martin Fuchs**, *"Splitting-type variational problems with asymmetrical growth conditions"*, `arXiv:2301.01072v1` (`2023-01-03`, `math.AP`).

## Source & Attribution

- **Title**: *Splitting-type variational problems with asymmetrical growth conditions*
- **Author(s)**: Michael Bildhauer, Martin Fuchs
- **Copyright**: Copyright © 2023 Michael Bildhauer, Martin Fuchs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01072 (`arXiv:2301.01072v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All citations below refer to the compiled LaTeX source `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`, 2023-01-03).

### 1. Uniform Lower Growth Bound on $\{|t| > 1\}$ in Eq. (1.13)

- **Source location**: `asymmetrical_splitting.tex`, Section 1, Eqs. (1.9)–(1.13) (lines 263–304 of `arXiv:2301.01072v1`).
- **Note**: Eqs. (1.9)–(1.11) assume only that $f_i \in C^2(\mathbb{R}, [0, \infty))$ satisfies $h_i(t) \le f_i''(t) \le H_i(t)$ with $h_i(t) \ge \underline{a}_i \Gamma^{(q_i^\pm - 2)/2}(|t|)$ and $H_i(t) \le \overline{a}_i \Gamma^{(q_i^\pm - 2)/2}(|t|)$ for $|t| > 1$. Eq. (1.13) then asserts the existence of constants $\underline{c}_i, \overline{c}_i > 0$ such that
  $$\underline{c}_i \Gamma^{q_i^-/2}(|t|) \le f_i(t) \le \overline{c}_i \Gamma^{q_i^-/2}(|t|) \quad (t < -1), \qquad \underline{c}_i \Gamma^{q_i^+/2}(|t|) \le f_i(t) \le \overline{c}_i \Gamma^{q_i^+/2}(|t|) \quad (t > 1).$$
  Because Eqs. (1.9)–(1.11) place no restriction on the location of zeros of $f_i$, $f_i$ may vanish at a point $t_0$ with $|t_0| > 1$, preventing any positive constant $\underline{c}_i > 0$ from bounding $f_i(t)$ from below throughout $\{|t| > 1\}$.
- **Formalized counterexample**: `Papers.arxiv_2301_01072.asymmetrical_splitting_eq_in13_counterexample` in `Papers/arxiv_2301_01072/ModelBounds.lean` shows that $f(t) = (t - 2)^2$ with $h(t) = H(t) = 2$ and $q^+ = q^- = 2$ ($\underline{a} = \overline{a} = 2$) satisfies `IsAsymmetricModelComponent f h H 2 2 2 2`, whereas $f(2) = 0$ refutes $\exists \underline{c} > 0,\, \forall t > 1,\, \underline{c}\,\Gamma(|t|) \le f(t)$.
- **Formalized statement**: Integrating $f_i'' \ge h_i$ twice yields the two-sided asymptotic bound
  $$\underline{c}_i \Gamma^{q_i^\pm/2}(|t|) \le f_i(t) \le \overline{c}_i \Gamma^{q_i^\pm/2}(|t|) \qquad \text{for all } |t| \ge T$$
  for a sufficiently large threshold $T \ge 1$ (`IsAsymmetricModelComponent.val_bounds_large` in `Papers/arxiv_2301_01072/ModelBounds.lean`), which suffices for Assumption 2.1 (`IsAsymmetricModelComponent.toIsRegularGrowthComponent`) and Theorems 1.1 and 2.1.

### 2. Component Indexing, Omitted Numerator Term, and Parameter Range in Eqs. (2.5)–(2.6) and (5.1)–(5.2)

- **Source location**: `asymmetrical_splitting.tex`, Section 2, Theorem 2.1, Eqs. (2.5)–(2.6) (lines 433–441), and Section 5, Proposition 5.1, Eqs. (5.1)–(5.2) (lines 752–763 of `arXiv:2301.01072v1`).
- **Note**:
  1. In Eqs. (2.5)–(2.6), the right-hand sides are written with $\delta_i$ in place of $\delta_j$ (and similarly Eqs. (5.1)–(5.2) define $\vartheta_i := 1 - \delta_i$ rather than $\vartheta_j := 1 - \delta_j$). In the proof (Eqs. (5.3)–(5.6), lines 812–873), the component-$j$ structure inequality (2.2) supplies $\Gamma^{\delta_j - 1}(|\partial_j u|)$, which requires $\vartheta_j = 1 - \delta_j$.
  2. In Eq. (2.5), the forward gap inequality is written as
     $$\overline{q}_j < \frac{2\underline{q}_i(1 - \delta_i)}{1 + 2\theta_i} + 2(1 - \delta_i) \qquad (i < j \le n),$$
     omitting the $-2\theta_i \overline{q}_j$ numerator term coming from $\varepsilon_i \searrow \theta_i$ in Eq. (5.1) at $\tau = 0$. Clearing the positive denominator $\overline{q}_j - 2\vartheta_j > 0$ yields $(1 + 4\theta_i)\overline{q}_j < 2(\underline{q}_i + 1 + 2\theta_i)(1 - \delta_j)$, equivalently
     $$\overline{q}_j < \frac{2\underline{q}_i(1 - \delta_j) - 2\theta_i \overline{q}_j}{1 + 2\theta_i} + 2(1 - \delta_j).$$
  3. In Eq. (2.1) and Proposition 5.1 (Eqs. (5.1)–(5.2)), the standing condition $\theta_i < 1 - \delta_i$ does not guarantee $\theta_i < \underline{q}_i / 2$, which is needed so that $\omega_i^\pm - \beta_i = \frac{q_i^\pm}{2} - \varepsilon_i > 0$ remains positive for $\varepsilon_i > \theta_i$ (required both for the Young conjugate exponent $\hat{\kappa}_i^\pm = \frac{1 + \omega_i^\pm}{\omega_i^\pm - \beta_i}$ in Eq. (5.4) and for the $\tau$-coefficient in Eq. (5.1)).
- **Formalized counterexample**: `Papers.arxiv_2301_01072.asymmetrical_splitting_eq_pre4_counterexample` in `Papers/arxiv_2301_01072/Assumptions.lean` constructs three concrete witnesses:
  - $(\theta_0, \delta_0, \delta_1, \underline{q}_0, \overline{q}_1) = (3/4, 0, 0, 2, 3)$, where $3 < \frac{2 \cdot 2}{1 + 3/2} + 2 = \frac{18}{5}$ satisfies literal Eq. (2.5), yet $\overline{q}_1 = 3 > \frac{9}{5}$ violates `IsAdmissibleExponentGap` and no $(\varepsilon_0, \gamma_0)$ with $\theta_0 < \varepsilon_0 < 1 - \delta_0$ and $\gamma_0 > -\frac{1}{2} + \theta_0$ satisfies Eq. (5.2) at $\tau = 0$;
  - $(\theta_0, \delta_0, \delta_1, \underline{q}_0, \overline{q}_1) = (0, 0, 1/2, 3, 7)$, where $\delta_0 = 0$ gives $7 < 2 \cdot 3 + 2 = 8$ in literal Eq. (2.5), yet $\vartheta_1 = 1 - \delta_1 = 1/2$ forces every $(\varepsilon_0, \gamma_0)$ with $0 < \varepsilon_0 < 1$ and $\gamma_0 > -\frac{1}{2}$ to violate Eq. (5.2) at $\tau = 0$;
  - $(q_0, \delta_0, \theta_0) = (3/2, 0, 4/5)$, which satisfies $0 \le \delta_0$, $0 \le \theta_0 < 1 - \delta_0$, and $1 < q_0$, yet every $\varepsilon_0 > \theta_0$ gives $q_0 / 2 - \varepsilon_0 < 0$.
- **Formalized statement**: `IsAdmissibleExponentGap` (`Papers/arxiv_2301_01072/Assumptions.lean`) requires $\theta_i < \underline{q}_i / 2$ together with the repaired forward and backward gap inequalities using $\delta_j$ and the $-2\theta_i \overline{q}_j$ numerator term. With `IsAdmissibleExponentGap`, `iteration_exponent_inequality` (`Proposition 5.1`) and `higher_integrability_general` (`Theorem 2.1`) hold unconditionally, and `IsAdmissibleExponentGap.of_isModelExponentGap` recovers Eqs. (1.14)–(1.15) when $\delta = \theta = 0$.

### 3. Additive Constant in Eq. (4.7) of Proposition 4.2

- **Source location**: `asymmetrical_splitting.tex`, Section 4, Proposition 4.2, Eq. (4.7) (lines 650–653) versus its proof, Eqs. (4.8)–(4.16) (lines 656–733 of `arXiv:2301.01072v1`).
- **Note**: While every intermediate estimate in the proof (Eqs. (4.8), (4.10), (4.11), (4.13), (4.14), (4.16)) carries additive constants $c(\varepsilon, r)$ from Proposition 4.1 and Lemma 4.2, the final display (4.7) omits the additive constant on the right-hand side. For $n = 1$, the off-diagonal sum $\sum_{j \ne i}$ is empty ($= 0$), so a purely multiplicative estimate cannot hold when $f_1(0) > 0$.
- **Formalized witness & statement**: `Papers.arxiv_2301_01072.off_diagonal_hessian_bound_additive_const_necessary` (`Papers/arxiv_2301_01072/OffDiagonalBound.lean`) verifies the $n = 1$ obstruction explicitly, and `off_diagonal_hessian_bound` proves the uniform a priori estimate with $C \big(1 + \sum_{j \ne i} \cdots\big)$.

### 4. Positive-Integer Convention $l \ge 1$ in Lemma 4.1

- **Source location**: `asymmetrical_splitting.tex`, Section 4, Lemma 4.1 (`arXiv:2301.01072v1`).
- **Note**: Lemma 4.1 fixes $l \in \mathbb{N}$ and uses the cutoff factor $\eta^{2l - 2}$, following the convention $\mathbb{N} = \{1, 2, \dots\}$. Because Lean's `ℕ` includes `0`, the formalized statements `Papers.arxiv_2301_01072.weighted_caccioppoli_neg_exp` and `Papers.arxiv_2301_01072.splitting_weighted_caccioppoli` in `Papers/arxiv_2301_01072/Caccioppoli.lean` explicitly record the hypothesis `1 ≤ l`.

## Scope & Verification

- **Mathematical coverage (`arXiv:2301.01072v1`)**:
  - **Section 1**: Asymmetrical power-growth model class (`IsAsymmetricModelComponent`), model growth estimates and embedding into general regular growth (`ModelBounds.lean`), exponent gap condition (`IsModelExponentGap`), and unconditional higher integrability (`higher_integrability_model`, `higher_integrability_model_ball`, corresponding to Theorem 1.1) for any local minimizer $u \in L^\infty(\Omega) \cap E_f(\Omega)$.
  - **Section 2**: General asymmetrical growth and ellipticity hypotheses (`IsRegularGrowthComponent`), repaired admissible exponent gap conditions (`IsAdmissibleExponentGap`), small-parameter reduction (`isAdmissibleExponentGap_of_small_params`, Remark 2.2), and unconditional higher integrability (`higher_integrability_general`, `higher_integrability_general_ball`, `higher_integrability_general_of_memLp`, corresponding to Theorem 2.1).
  - **Section 3**: Full regularization pipeline (Lemma 3.1): Bounded Slope Condition and Hilbert–Haar existence/uniqueness/maximum principle/zero-trace/local minimality on Euclidean balls (`HilbertHaarBasic.lean`, `HilbertHaar.lean`), difference-quotient $W^{2,2}_{\mathrm{loc}}$ regularity (`DifferenceQuotientW22.lean`), De Giorgi–Nash–Moser and Campanato frozen-coefficient $C^{1,\alpha}_{\mathrm{loc}}$ regularity for every $\alpha \in (0, 1)$ (`HilbertHaarRegularity.lean`), smooth mollification and coercivity (`RegularizationMollify.lean`), weak $W^{1,\underline{q}}(D)$ convergence, energy convergence, strict-convexity a.e. gradient convergence, and Fatou limit passage (`RegularizationLimit.lean`, `Regularization.lean`).
  - **Section 4**: First- and second-variation Euler–Lagrange equations (`FirstVariation.lean`, `EulerLagrange.lean`), weighted negative-exponent Caccioppoli inequality (`weighted_caccioppoli_neg_exp`, Lemma 4.1), polynomial weight domination (`poly_weight_rpow_bound`, Lemma 4.2), uniform a priori starting inequality (`starting_inequality`, Proposition 4.1), and uniform a priori off-diagonal Hessian estimate (`off_diagonal_hessian_bound`, Proposition 4.2).
  - **Section 5**: Iteration exponent inequality (`iteration_exponent_inequality`, Proposition 5.1), parameter selection (`exists_params_of_admissible_gap`), uniform single-step recursion (`iteration_step_integral_bound`), uniform $n$-component nested-cutoff exhaustion (`higher_integrability_general_apriori`), and the unrestricted two-component symmetric no-gap remarks and theorem (`two_component_no_gap_remark`, `higher_integrability_two_component_apriori`, `higher_integrability_two_component_no_gap`, `higher_integrability_two_component_no_gap_ball`, Remarks 1.1, 5.1, 5.2).
  - **Non-vacuity**: Concrete asymmetrical witness on the unit disk $B_1(0) \subset \mathbb{R}^2$ (`exists_nontrivial_model_and_minimizer` in `ModelBounds.lean` and `exists_nontrivial_higher_integrability_witness` in `MainTheorems.lean`).

## Module Map

| Module | Source Reference (`asymmetrical_splitting.tex`, `arXiv:2301.01072v1`) | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2301_01072/Assumptions.lean` | Sections 1–2 (Eqs. (1.1)–(1.11), (1.14)–(1.15), Assumption 2.1, Eqs. (2.5)–(2.6)) | `gammaWeight`, `splittingIntegrand`, `splittingEnergy`, `IsInEnergyClass`, `IsLocalMinimizer`, `IsAsymmetricModelComponent`, `IsRegularGrowthComponent`, `IsModelExponentGap`, `IsAdmissibleExponentGap`, `asymmetrical_splitting_eq_pre4_counterexample` |
| `Papers/arxiv_2301_01072/ModelBounds.lean` | Section 1 (Eqs. (1.12)–(1.13)), Section 2 (Remark 2.1(i)) | `IsAsymmetricModelComponent.{deriv_bound,val_upper_bound,val_bounds_large,toIsRegularGrowthComponent}`, `asymmetrical_splitting_eq_in13_counterexample`, `exists_nontrivial_model_and_minimizer` |
| `Papers/arxiv_2301_01072/FirstVariation.lean` | Sections 3–4 (regular Sobolev class, first variation) | `IsRegularSobolevFun`, `IsGeneralLocalMinimizer`, `eulerLagrange_testFunction`, `smooth_second_variation_ibp` |
| `Papers/arxiv_2301_01072/EulerLagrange.lean` | Sections 3–4 (differentiated Euler–Lagrange equation) | `second_variation_eulerLagrange` |
| `Papers/arxiv_2301_01072/Caccioppoli.lean` | Section 4 (Lemma 4.1) | `weighted_caccioppoli_neg_exp`, `splitting_weighted_caccioppoli` |
| `Papers/arxiv_2301_01072/WeightedLemmas.lean` | Section 4 (Lemma 4.2, IBP & Young helpers) | `poly_weight_rpow_bound`, `poly_weight_rpow_bound_real`, `setIntegral_gradient_mul_eq_neg_of_mem_w1p0`, `starting_inequality_pointwise` |
| `Papers/arxiv_2301_01072/DifferentialInequalities.lean` | Section 4 (Proposition 4.1, Eqs. (4.1)–(4.6)) | `starting_inequality` |
| `Papers/arxiv_2301_01072/OffDiagonalBound.lean` | Section 4 (Proposition 4.2, Eqs. (4.7)–(4.16)) | `off_diagonal_hessian_bound`, `off_diagonal_hessian_bound_additive_const_necessary` |
| `Papers/arxiv_2301_01072/IterationBounds.lean` | Section 5 (Proposition 5.1, Eqs. (5.1)–(5.16)) | `iteration_exponent_inequality`, `exists_params_of_admissible_gap`, `mixed_term_pointwise_bound`, `iteration_step_integral_bound` |
| `Papers/arxiv_2301_01072/AprioriEstimates.lean` | Section 5 (uniform nested-cutoff induction) | `exists_enlarged_opens_with_cutoff`, `integrableOn_weighted_grad_cutoff`, `higher_integrability_general_apriori` |
| `Papers/arxiv_2301_01072/TwoComponentNoGap.lean` | Sections 1, 5 (Remarks 1.1, 5.1, 5.2) | `two_component_no_gap_remark`, `higher_integrability_two_component_apriori` |
| `Papers/arxiv_2301_01072/HilbertHaarBasic.lean` | Section 3 (Bounded Slope Condition on balls, Lipschitz direct method) | `bounded_slope_condition_ball`, `existsUnique_lipschitz_minimizer_ball` |
| `Papers/arxiv_2301_01072/HilbertHaar.lean` | Section 3 (Hilbert–Haar comparison, maximum principle, local minimality) | `exists_hilbertHaar_minimizer_ball` |
| `Papers/arxiv_2301_01072/DifferenceQuotientW22.lean` | Section 3 (Lemma 3.1 (iii): $W^{2,2}_{\mathrm{loc}}$ via difference quotients) | `isRegularSobolevFun_of_lipschitz_localMinimizer` |
| `Papers/arxiv_2301_01072/HilbertHaarRegularity.lean` | Section 3 (Lemma 3.1 (iii): $C^{1,\alpha}_{\mathrm{loc}}$ for all $\alpha < 1$) | `exists_c1alpha_of_lipschitz_localMinimizer` |
| `Papers/arxiv_2301_01072/RegularizationMollify.lean` | Section 3 (mollified boundary data and $W^{1,\underline{q}}$ coercivity) | `exists_mollified_seq_of_energy_class`, `integrableOn_and_integral_le_of_ae_tendsto_gradient` |
| `Papers/arxiv_2301_01072/RegularizationLimit.lean` | Section 3 (Lemma 3.1 (i): weak $W^{1,\underline{q}}$ & energy convergence, a.e. gradient limit) | `weak_convergence_and_ae_grad_of_energy_limit` |
| `Papers/arxiv_2301_01072/Regularization.lean` | Section 3 (Lemma 3.1) | `regularization_lemma` |
| `Papers/arxiv_2301_01072/MainTheorems.lean` | Sections 1, 2, 5 (Theorem 1.1, Theorem 2.1, Remarks 1.1, 5.1–5.2) | `higher_integrability_general`, `higher_integrability_general_ball`, `higher_integrability_general_of_memLp`, `higher_integrability_model`, `higher_integrability_model_ball`, `higher_integrability_two_component_no_gap`, `higher_integrability_two_component_no_gap_ball`, `exists_nontrivial_higher_integrability_witness` |

## Building

```bash
lake build
```
