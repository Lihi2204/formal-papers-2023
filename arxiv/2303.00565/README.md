# Formalization of AdaSAM (`arXiv:2303.00565v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the AdaSAM algorithm and
its stochastic nonconvex convergence theory from `arXiv:2303.00565v1`, carried out under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Formalization Notes

The notes below record mathematical discrepancies found between compiled statements/proofs in
`arXiv:2303.00565v1` (the source archive) and their formalized counterparts.

1. **Missing factor of $L$ in Lemma 10 (`6-appendix.tex`, , lines 354–389)**
   - *Source statement (`arXiv:2303.00565v1`)*: Lemma 10 states
     $$\frac{L}{2}\mathbb{E}\|z_{t+1}-z_t\|^2 \le \frac{L G^2 \gamma^2 \beta_1^2}{(1-\beta_1)^2}\mathbb{E}\|\eta_t-\eta_{t-1}\|^2 + \gamma^2 L \left(\frac{3(1+\beta)}{\beta\epsilon}\left(\mathbb{E}\|\nabla f(x_t)\odot\sqrt{\eta_{t-1}}\|^2 + \frac{L\rho_t^2}{\epsilon} + \frac{\sigma^2}{b\epsilon}\right) + (1+\beta)G^2\mathbb{E}\|\eta_t-\eta_{t-1}\|^2\right).$$
   - *Discrepancy*: At `6-appendix.tex` lines 384–386, the perturbation difference satisfies $\|\nabla f_i(x_t + \delta) - \nabla f_i(x_t)\|^2 \le L^2 \|\delta\|^2 \le L^2 \rho_t^2$, so dividing by $\epsilon$ yields $\frac{L^2 \rho_t^2}{\epsilon}$ rather than $\frac{L \rho_t^2}{\epsilon}$. Omitting one factor of $L$ causes Lemma 10 to fail when $L > 1$ and $\nabla f(x_t)$ is small relative to $L\rho_t$. (Note that Theorem 1's printed bound at `3-method.tex` line 119 still holds verbatim as proved in `adaSAM_convergence_rate`, because the extra $\frac{L^2\rho^2}{\epsilon}$ term is absorbed into the printed $45 G L^2 \rho^2 / \epsilon$ term.)
   - *Counterexample*: Verified in `Papers.arxiv_2303_00565.erratum_lemma10_missing_L_factor` (`Papers/arxiv_2303_00565/WitnessesAndErrata.lean`) under all standing assumptions ($d = 1$, $b = 1$, $L = 200$, $G = 2$, $\epsilon = 1$, $\sigma = 0$, $\beta_1 = 0$, $\beta_2 = 1$, $\beta = 3$, $\rho = 99/10000$, $\gamma = 1/3200$, $f(x) = \frac{1}{50}(1 - \cos(100x))$, $x_0 = 10^{-4}$), where the left-hand side of Lemma 10 strictly exceeds the printed right-hand side.
   - *Amended statement*: `Papers.arxiv_2303_00565.term4_repaired_le` (`Papers/arxiv_2303_00565/StepBounds.lean`) replaces $\frac{L\rho^2}{\epsilon}$ by $\frac{L^2\rho^2}{\epsilon}$.

2. **Auxiliary-sequence boundary convention $x_{-1} = 0$ vs. $x_{-1} = x_0$ (`6-appendix.tex`, lines 56–65 and 181–183)**
   - *Source statement (`arXiv:2303.00565v1`)*: Line 56 defines $z_t = x_t + \frac{\beta_1}{1-\beta_1}(x_t - x_{t-1})$ for $t \ge 0$ with $x_{-1} = 0$ and $m_{-1} = 0$, and lines 62–64 substitute $x_t - x_{t-1} = -\gamma m_{t-1} \odot \eta_{t-1}$ for all $t \ge 0$ while line 183 telescopes $f(z_0)$ to $f(x_0)$.
   - *Discrepancy*: If $x_{-1} = 0$ while $x_0 \neq 0$ and $\beta_1 \in (0, 1)$, then $x_0 - x_{-1} = x_0 \neq 0 = -\gamma m_{-1} \odot \eta_{-1}$, so $z_0 = \frac{1}{1-\beta_1} x_0 \neq x_0$, breaking line 64 at $t = 0$ and allowing $f(z_0) - \mathbb{E}[f(z_T)] > f(x_0) - f^*$.
   - *Counterexample*: Verified in `Papers.arxiv_2303_00565.erratum_auxSeq_x_neg_one_zero` (`Papers/arxiv_2303_00565/WitnessesAndErrata.lean`) for $d = 1$, $b = 1$, $L = 200$, $G = 2$, $\epsilon = 1$, $\sigma = 0$, $\beta_1 = 1/3$, $\beta_2 = 1$, $\rho = 1/100$, $\gamma = 1/3200$, $f(x) = \frac{1}{50}(1 - \cos(100x))$, $x_0 = \pi/50$, and $x_{-1} = 0$.
   - *Repaired convention*: Setting $x_{-1} = x_0$ yields $z_0 = x_0$ (`auxSeq_zero`) and makes `auxSeq_sub_params` and `auxSeq_succ_sub` (`Papers/arxiv_2303_00565/StochasticStep.lean`) hold uniformly for all $t \ge 0$, justifying the telescoping step in `adaSAM_convergence_rate`.

3. **Typographical $x_{t+1}, x_t$ in place of $z_{t+1}, z_t$ in the one-step descent inequality (`3-method.tex`, lines 332 and 350; `6-appendix.tex`, lines 167, 175, and 181)**
   - *Source statement (`arXiv:2303.00565v1`)*: After substituting the bounds for $z_{t+1} - z_t$ into $\mathbb{E} f(z_{t+1}) - \mathbb{E} f(z_t)$, the display equations write $\mathbb{E} f(x_{t+1}) - \mathbb{E} f(x_t)$ on the left-hand side (and $\mathbb{E} f(x_0) - \mathbb{E} f(x_{t+1})$ in the telescoped sum at `6-appendix.tex`, line 181).
   - *Discrepancy*: For $\beta_1 \in (0, 1)$, the one-step bound applies to the auxiliary sequence $z_t$ rather than $x_t$ directly; the literal inequality with $x_{t+1}, x_t$ fails when momentum is active.
   - *Counterexample*: Verified in `Papers.arxiv_2303_00565.erratum_one_step_x_in_place_of_z` (`Papers/arxiv_2303_00565/WitnessesAndErrata.lean`) on $f(x) = \sin(x_0)$ ($d = 1$, $L = 1$, $G = 1$, $\sigma = 0$, $\beta_1 = 3/4$, $\beta_2 = 1$, $\gamma = 1/1000$, $\rho = 0$, $\epsilon = 1$, $x_0 = 0$) at $t = 0$.
   - *Amended statement*: `Papers.arxiv_2303_00565.one_step_weighted_descent` (`Papers/arxiv_2303_00565/Convergence.lean`) states the bound on $\mathbb{E} f(z_{t+1}) - \mathbb{E} f(z_t)$ and telescopes to $f(z_0) - \mathbb{E} f(z_T) = f(x_0) - \mathbb{E} f(z_T) \le f(x_0) - f^*$.

4. **Informal remark on $\beta_2 = 1$ (`3-method.tex`, Remark 1, line 55)**
   - *Source statement (`arXiv:2303.00565v1`)*: `3-method.tex` line 55 remarks that when $\beta_2 = 1$, the adaptive learning rate reduces to a diminishing schedule.
   - *Discrepancy*: Under Algorithm 1 (`3-method.tex`, lines 10 and 21–24), setting $\beta_2 = 1$ keeps $v_t = 0$, $\hat{v}_t = \epsilon^2$, and $\eta_t = \epsilon^{-1}$ constant (`Papers.arxiv_2303_00565.adaSAMTraj_effStep_eq_inv_eps_of_beta2_eq_one`), while Theorem 1 still holds for $\beta_2 = 1$.

## Source & Attribution

- **Title**: *AdaSAM: Boosting Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum for Training Deep Neural Networks*
- **Author(s)**: Hao Sun, Li Shen, Qihuang Zhong, Liang Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao
- **Copyright**: Copyright © 2023 Hao Sun, Li Shen, Qihuang Zhong, Liang Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.00565 (`arXiv:2303.00565v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All mathematical definitions, assumptions, technical lemmas (`Lemmas 1–10`), the main nonconvex
convergence theorem (`Theorem 1`), and the mini-batch linear speedup corollary (`Corollary 1`) from
Sections 2, 3, and Appendix B of `arXiv:2303.00565v1` are formalized inside
`namespace Papers.arxiv_2303_00565` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero extra axioms. Section 4 and Appendices A/C describe empirical NLP
benchmarks on GLUE and contain no mathematical theorems.

Compiled-source statement discrepancies (`Lemma 10` missing factor of `L`, the
auxiliary-sequence boundary convention `x_{-1} = 0` vs. `x_{-1} = x₀`, and the `x_{t+1}, x_t`
notation slips for `z_{t+1}, z_t` in the one-step descent inequality) are documented with
compiling Lean counterexamples and amended statements, while `Theorem 1` is proved with its
exact printed bound; see `## Formalization Notes`.

## Canonical Shared Carriers

- `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) for parameter vectors,
  gradients, and adaptive step vectors.
- `EuclideanSpace.l1Norm` and `EuclideanSpace.pi_norm_le_norm`
  (`PaperLib.Optimization.SparseSphere.Basic`) for `ℓ₁` and `ℓ_∞` bounds.
- `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`) for
  $L$-smoothness of individual stochastic objectives and the population objective.
- `MeasureTheory.Filtration`, `MeasureTheory.condExp`, `ProbabilityTheory.iIndepFun`, and
  `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`
  (`TauCeti.Probability.Independence.CondExp`) for adapted filtrations and stochastic freezing.
- `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`) for the asymptotic mini-batch linear
  speedup statement.

## Section-to-Module Mapping

| Source Location (`arXiv:2303.00565v1`) | Formalized Content | Lean Module / Declarations |
|:--- |:--- |:--- |
| Section 2 (`2-relatedwork.tex`), Appendix B (`lemma:innerineq`, `lemma:baseineq2`) | Hadamard product, `elemSqrt`, Young's inequality (`Lemma 1`), Hadamard norm bound (`Lemma 2`) | `Papers/arxiv_2303_00565/CoordinateCalculus.lean` (`hadamard`, `elemSqrt`, `inner_le_young`, `inner_le_young_of_gt_one`, `norm_hadamard_sq_le_norm_sq_mul_norm_sq`) |
| Section 3 (`alg:SAM-adaptive-final`), Appendix B (`lemma:boundeta`, `Lemma 4`, line 185) | `AdaSAMParams`, `AdaSAMState`, `samPerturb`, `batchGrad`, `adaSAMStep`, `adaSAMTraj`, `Lemma 3`, `Lemma 4`, trajectory measurability | `Papers/arxiv_2303_00565/Algorithm.lean` (`AdaSAMParams.IsAdmissible`, `adaSAMTraj`, `adaSAMTraj_effStep_bounds`, `sum_l1Norm_effStep_sub_le`, `integral_sum_l1Norm_effStep_sub_le`, `sum_norm_sq_effStep_sub_le`, `measurable_adaSAMTraj`) |
| Section 3 (`assumption-smooth`, `assumption-variance`, `assumption-gradient`, Proof Sketch), Appendix B (lines 56–65) | Auxiliary sequence `auxSeq` (`z_t`), Carathéodory joint measurability, mini-batch unbiasedness & variance reduction, conditional expectation freezing | `Papers/arxiv_2303_00565/StochasticStep.lean` (`auxSeq`, `auxSeq_sub_params`, `auxSeq_succ_sub`, `stronglyMeasurable_uncurry_of_hasLipschitzGrad`, `integral_batchGrad_eq`, `integral_norm_batchGrad_sub_sq_le`, `condExp_inner_hadamard_batchGrad_ae_eq`, `integral_inner_hadamard_batchGrad_eq`, `integral_norm_hadamard_batchGrad_sub_sq_le`) |
| Appendix B (`lemma:term1`, `lemma:term1-1`, `lemma:term2`, `lemma:term3`, `lemma:term-m`, `lemma:term4-0`) | One-step term bounds (`Lemmas 5–10`, with repaired `Lemma 10`) | `Papers/arxiv_2303_00565/StepBounds.lean` (`term1_le`, `term1_momentum_le`, `term2_le`, `term3_le`, `term_m_le`, `term4_repaired_le`) |
| Section 3 (, , `Corollary 1`), Appendix B (lines 154–189) | One-step descent, `Theorem 1` convergence rate, `Corollary 1` finite-`T` & asymptotic mini-batch linear speedup | `Papers/arxiv_2303_00565/Convergence.lean` (`one_step_auxSeq_descent`, `one_step_weighted_descent`, `adaSAM_convergence_rate`, `adaSAM_convergence_rate_of_le_div`, `adaSAM_minibatch_rate_bound`, `adaSAM_minibatch_linear_speedup_finite`, `adaSAM_minibatch_linear_speedup`) |
| Joint non-vacuity, sharpness & compiled formalization notes | Nonconvex `EuclideanSpace ℝ (Fin 2)` witness satisfying all hypotheses of `Theorem 1`; counterexamples for `Lemma 10`, `x_{-1} = 0`, and `x` vs. `z`; exponent sharpness & `β₂ = 1` schedule | `Papers/arxiv_2303_00565/WitnessesAndErrata.lean` (`adaSAM_intended_domain_witness`, `erratum_lemma10_missing_L_factor`, `erratum_auxSeq_x_neg_one_zero`, `erratum_one_step_x_in_place_of_z`, `adaSAMTraj_effStep_eq_inv_eps_of_beta2_eq_one`, `not_norm_hadamard_sq_le_norm_mul_norm`) |
| Top-level export | Umbrella import re-exporting all modules | `Papers/arxiv_2303_00565.lean` |
