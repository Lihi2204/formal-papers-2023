# On the Convergence of Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **B. Jin and Z. Kereta**, *On the Convergence of Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces* (`arXiv:2302.05197v1`, compiled from `SGD.tex`).

## Source & Attribution

- **Title**: *On the Convergence of Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces*
- **Author(s)**: B. Jin, Z. Kereta
- **Copyright**: Copyright © 2023 B. Jin, Z. Kereta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.05197 (`arXiv:2302.05197v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and analytical remarks in Sections 2–4 and Appendix A of `SGD.tex` (`arXiv:2302.05197v1`) are formalized in `namespace Papers.arxiv_2302_05197`. Section 5 of `SGD.tex` reports numerical experiments and plots without additional theorem statements.

Theorem statements are formulated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`NormedSpace.IsPConvex`, `NormedSpace.IsQSmooth`, `NormedSpace.IsQSmoothBregmanWith`, `NormedSpace.dualitySetP`, `NormedSpace.dualityMapP`, `PiLp`, `lp`, `StrongDual`, `Filtration`, and `ProbabilityTheory.Indep`), supported by reusable Banach-space modules `PaperLib.Analysis.NormedSpace.PowerSmoothness` and `PaperLib.Analysis.NormedSpace.PowerConvexity`.

## Module Map & Source Correspondence

| Module | `SGD.tex` Section | Key Declarations & Source Labels |
| :--- | :--- | :--- |
| [`BanachPreliminaries.lean`](Papers/arxiv_2302_05197/BanachPreliminaries.lean) | Sections 2 & 3.1 | `dualitySelectionP`, `dualitySetP_nonempty_convex_weakStarClosed` (`rem:dmap_properties`(i)), `duality_smooth_convex_iff` (`rem:dmap_properties`(ii)), `reducedModulusOfSmoothness`, `bregman`, `bregman_properties_pConvex` & `bregman_properties_qSmooth_strongDual` (`thm:bregman_properties`), `bregman_coercivity` (`lem:bregman_bound_xk_bound`), `dualInvMap`, `norm_dualityMapP_sub_rpow_le_reducedModulusOfSmoothness` (`rem:dmap_properties`(iv)), `IsMinNormSolution`, `exists_unique_minNormSolution` & `minNormSolution_eq_of_mem_closure` (`lem:minnorm`) |
| [`KaczmarzModel.lean`](Papers/arxiv_2302_05197/KaczmarzModel.lean) | Sections 2 & 3.1 | `maxBlockNorm`, `kaczmarzOp`, `blockObj`, `totalObj`, `stochGrad`, `fullSubgrad`, `kaczmarzNormConst`, `exists_kaczmarz_norm_equiv_const` (`lem:Kaczmarz-basic`), `sgdStep`, `sgdIterates`, `bregman_sgdStep_le` (`lem:descent_property`), `bregman_sgdIterates_antitone`, `bregman_sgdIterates_le_initial` (`lem:iterate_boundedness`), `pathPrefix`, `condExp_comp_pathPrefix` |
| [`ExactConvergence.lean`](Papers/arxiv_2302_05197/ExactConvergence.lean) | Section 3.1 | `sgdStep_eq_self_of_sol`, `pathwise_sgd_convergence` & `as_convergence_kaczmarz` (`thm:as_lin_convergence`), `summable_polyStepsize`, `L1_convergence_kaczmarz` (`thm:L1_lin_convergence`) |
| [`GeneralizedKaczmarz.lean`](Papers/arxiv_2302_05197/GeneralizedKaczmarz.lean) | Section 3.2 | `bounded_q_kaczmarz` (`lem:bounded_q_kaczmarz`), `convergence_q_kaczmarz` (`thm:L1_q_Kaczmarz_convergence`) |
| [`ConditionalStabilityRates.lean`](Papers/arxiv_2302_05197/ConditionalStabilityRates.lean) | Section 3.3 | `polyak_series_ineq` (`lem:polyak_series`), `IsConditionallyStable`, `IsLocallyConditionallyStable`, `isLocallyConditionallyStable_one_of_le_one` (Remark 3.15(ii)), `not_summable_stepsize_mul_condStabConst` (`SGD.tex:860–864`), `local_conditional_stability_rates` (Remark 3.16), `conditional_stability_rates` (`thm:lin-main`), `tendsto_polyak_rate_at_one` (Remark 3.15(i)), `const_stepsize_exp_rate` (`SGD.tex:865–870`) |
| [`Regularisation.lean`](Papers/arxiv_2302_05197/Regularisation.lean) | Section 4 & Appendix A | `norm_sgdStep_rpow_le` (`SGD.tex:1346–1355`), `uniform_bounded_on_filtration` (`lem:uniform_bounded_on_filtration`), `coupled_noise_convergence` (`lem:coupled_noise_convergence`), `regularisation_property` (`thm:regularisation_property`), `const_stepsize_stopping_rule`, `poly_stepsize_stopping_rule`, `harmonic_stepsize_stopping_rule` (`SGD.tex:1008–1011`) |
| [`Witnesses.lean`](Papers/arxiv_2302_05197/Witnesses.lean) | Non-vacuity & [Formalization Notes](#formalization-notes) | `witness_ell3Fin2_non_degenerate_convergence`, `witness_ell3Fin2_nonsmooth_codomain`, `witness_ell3Fin2_conditional_stability_and_exp_rate`, `erratum_dualityMapP_not_uniformContinuous`, `erratum_const_stepsize_exp_rate_exponent`, `erratum_regularisation_without_range_closure`, `erratum_rpow_subadditivity_gt_two` |

## Formalization Notes

All references below correspond to the compiled LaTeX source `SGD.tex` of **B. Jin and Z. Kereta**, *On the Convergence of Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces* (`arXiv:2302.05197v1`).

### 1. Global vs. Bounded-Set Uniform Continuity of $J_p^X$ (`SGD.tex:274`, `rem:dmap_properties`(iii))

- **Source statement (`arXiv:2302.05197v1`)**: Theorem 2.3(iii) (`rem:dmap_properties`) states that if $X$ is uniformly smooth and uniformly convex, then for $p > 1$ the $p$-duality mapping $J_p^X : X \to X^*$ is single-valued and uniformly continuous on $X$.
- **Mathematical note**: Because $\|J_p^X(x)\|_{X^*} = \|x\|_X^{p-1}$, $J_p^X$ is homogeneous of degree $p - 1$; for $p \neq 2$ it is uniformly continuous on every **bounded** subset of $X$, rather than globally uniformly continuous on all of $X$.
- **Counterexample & repair**: On the $2$-dimensional $3$-convex and $2$-smooth Banach space $X = \ell_3^2(\mathbb{R})$ (`Ell3Fin2`), `erratum_dualityMapP_not_uniformContinuous` in [`Witnesses.lean`](Papers/arxiv_2302_05197/Witnesses.lean) proves `¬ UniformContinuous (NormedSpace.dualityMapP (E := Ell3Fin2) 3)`. The formalization proves continuity on all of $X$ (`continuous_dualityMapP` in [`BanachPreliminaries.lean`](Papers/arxiv_2302_05197/BanachPreliminaries.lean)) together with uniform continuity on bounded balls (`NormedSpace.uniformContinuousOn_dualityMapP`).

### 2. Conjugate-Ratio Exponent in the Constant Step-Size Contraction Rate (`SGD.tex:868–869`)

- **Source statement (`arXiv:2302.05197v1`)**: In the constant step-size discussion following Theorem 3.14 (`thm:lin-main`, `SGD.tex:865–870`), choosing $\mu_0 > 0$ so that $1 - L_{\max}^{p^*} \frac{G_{p^*}}{p^*} \mu_0^{p^* - 1} = \frac{1}{2}$ yields a per-step contraction factor written with exponent $p^* / p$:
  $$1 - 2^{-p} L_{\max}^{-p} \left(\frac{p^*}{G_{p^*}}\right)^{p^*/p} C_N C_1.$$
- **Mathematical note**: Since $p^* - 1 = \frac{p^*}{p}$, solving $L_{\max}^{p^*} \frac{G_{p^*}}{p^*} \mu_0^{p^* - 1} = \frac{1}{2}$ gives $\mu_0 = 2^{-p/p^*} L_{\max}^{-p} \left(\frac{p^*}{G_{p^*}}\right)^{p/p^*}$. Multiplying by $\frac{1}{2} C_N C_1$ in the single-step expectation bound $\mathbb{E}[B_p(x_{k+1}, x^\dagger)] \le \left(1 - \frac{1}{2}\mu_0 C_N C_1\right)\mathbb{E}[B_p(x_k, x^\dagger)]$ (using $2^{-p/p^*} \cdot 2^{-1} = 2^{-p}$) yields $2^{-p} L_{\max}^{-p} \left(\frac{p^*}{G_{p^*}}\right)^{p/p^*} C_N C_1$, with exponent $p / p^*$ rather than $p^* / p$.
- **Counterexample & repair**: On $X = Y = \ell_3^2(\mathbb{R})$ (`Ell3Fin2`, $p = 3$, $p^* = 3/2$, $p / p^* = 2$, $p^* / p = 1/2$) with $N = 1$, $r = 3$, $A_0 = \mathrm{id}$, $y_0 = 0$, $x^\dagger = 0$, $x_0 = (1, 0)$, $C_1 = 3/2$, dual Bregman smoothness constant $G \ge 100$, and $\mu_0 = (3 / (4 G))^2$, `erratum_const_stepsize_exp_rate_exponent` in [`Witnesses.lean`](Papers/arxiv_2302_05197/Witnesses.lean) proves that after $k = 1$ step the formula with $(p^* / G)^{p^* / p}$ strictly underestimates $B_3(x_1, 0)$. Theorem `const_stepsize_exp_rate` in [`ConditionalStabilityRates.lean`](Papers/arxiv_2302_05197/ConditionalStabilityRates.lean) establishes the contraction bound with the sharp exponent $p / p^*$.

### 3. Range-Closure Initialization Condition in the Regularisation Property (`SGD.tex:940`, `thm:regularisation_property`)

- **Source statement (`arXiv:2302.05197v1`)**: Theorem 4.3 (`thm:regularisation_property`, `SGD.tex:940–949`) states $\lim_{\delta \to 0^+} \mathbb{E}[B_p(x_{k(\delta)}^\delta, x^\dagger)] = 0$ toward the minimum-norm solution $x^\dagger$ without repeating the range-closure initialization assumption $J_p^X(x_0) \in \overline{\mathrm{Ran}(A^*)}$ assumed in the exact-data convergence theorems (`thm:as_lin_convergence`, `thm:L1_lin_convergence`).
- **Mathematical note**: Each dual SGD update adds an element of $\mathrm{Ran}(A^*)$ to $J_p^X(x_k^\delta)$. If $J_p^X(x_0) \notin \overline{\mathrm{Ran}(A^*)}$ and $\ker(A) \neq \{0\}$, then even for zero noise ($y^\delta = y$), $J_p^X(x_k^\delta)$ stays in the translated coset $J_p^X(x_0) + \overline{\mathrm{Ran}(A^*)}$ and cannot converge to $J_p^X(x^\dagger) \in \overline{\mathrm{Ran}(A^*)}$.
- **Counterexample & repair**: On $X = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`, $p = 2$) with $A_0(x_0, x_1) = x_0$, $y_0 = 0$, minimum-norm solution $x^\dagger = (0, 0)$, and $x_0 = (0, 1) \notin \overline{\mathrm{Ran}(A^*)}$, `erratum_regularisation_without_range_closure` in [`Witnesses.lean`](Papers/arxiv_2302_05197/Witnesses.lean) verifies all stated step-size and stopping-index hypotheses while $B_2(x_{k(\delta)}^\delta, x^\dagger) = \frac{1}{2}$ for every $\delta > 0$. Theorem `regularisation_property` in [`Regularisation.lean`](Papers/arxiv_2302_05197/Regularisation.lean) includes the hypothesis `NormedSpace.dualityMapP p x₀ ∈ closure (range (precomp ℝ (kaczmarzOp r A)))`.

### 4. Power Triangle Inequality for $p > 2$ in Appendix A (`SGD.tex:1353`, proof of `lem:uniform_bounded_on_filtration`)

- **Source statement (`arXiv:2302.05197v1`)**: In the proof of Lemma A.4 (`lem:uniform_bounded_on_filtration`, Appendix A, `SGD.tex:1353`), the difference norm raised to $p - 1$ is bounded via $\|x_k^\delta - x^\dagger\|_X^{p-1} \le \|x_k^\delta\|_X^{p-1} + \|x^\dagger\|_X^{p-1}$.
- **Mathematical note**: For $p > 2$ ($p - 1 > 1$), $t \mapsto t^{p-1}$ is strictly convex on $[0, \infty)$ rather than subadditive; by convexity, $(a + b)^{p-1} \le 2^{p-2}(a^{p-1} + b^{p-1})$, giving $\|x_k^\delta - x^\dagger\|_X^{p-1} \le 2^{\max(p - 2, 0)}(\|x_k^\delta\|_X^{p-1} + \|x^\dagger\|_X^{p-1})$ for all $p > 1$.
- **Counterexample & repair**: On $X = \ell_3^2(\mathbb{R})$ (`Ell3Fin2`, $p = 3$), `erratum_rpow_subadditivity_gt_two` in [`Witnesses.lean`](Papers/arxiv_2302_05197/Witnesses.lean) exhibits $x_k = (1, 0)$ and $x^\dagger = (-1, 0)$ with $\|x_k - x^\dagger\|_X^{p-1} = 4 > 2 = \|x_k\|_X^{p-1} + \|x^\dagger\|_X^{p-1}$. Lemma `norm_sgdStep_rpow_le` and Lemma `uniform_bounded_on_filtration` in [`Regularisation.lean`](Papers/arxiv_2302_05197/Regularisation.lean) establish the uniform filtration bound for all $p > 1$ using the sharp factor $2^{\max(p - 2, 0)}$.
