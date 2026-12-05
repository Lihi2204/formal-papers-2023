# Convergence of the OGAProx (`arXiv:2310.20146v1`)

Lean 4 formalization of Hui Ouyang, *"A Note on the Convergence of the OGAProx"*
(`arXiv:2310.20146v1`, 2023), formalized in `Papers.arxiv_2310_20146` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) across real Hilbert spaces (`H₁`, `H₂`)
using canonical `Mathlib`, `TauCeti`, and `PaperLib` variational and convex-analytic carriers.

## Source & Attribution

- **Title**: *A Note on the Convergence of the OGAProx*
- **Author(s)**: Hui Ouyang
- **Copyright**: Copyright © 2023 Hui Ouyang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.20146 (`arXiv:2310.20146v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, facts, propositions, lemmas, and theorems in
`fconvergence.tex`
are proved in Lean under standard Lean axioms, with six minor typographical/statement discrepancies
in `arXiv:2310.20146v1` documented with explicit counterexamples and proved in repaired form (see
`## Formalization Notes` below):

- **Section 1 & Fact 3.1** ([`SaddleAndErgodic.lean`](Papers/arxiv_2310_20146/SaddleAndErgodic.lean)): global saddle-point
  equivalence (`IsSaddlePointOn`), weighted ergodic averages (`ergodicAvg`), convex-domain and
  boundedness transfer, and the extended-real and real-valued ergodic duality bounds and squeeze
  convergence limits (`ereal_ergodic_sub_saddle_le`, `ereal_saddle_sub_ergodic_le`,
  `toReal_ergodic_sub_saddle_le`, `toReal_saddle_sub_ergodic_le`, `tendsto_ergodic_saddle_ereal`,
  their `Set.univ` specializations `*_univ`, and real-valued specializations).
- **Section 2, Example 2.1** ([`Counterexample.lean`](Papers/arxiv_2310_20146/Counterexample.lean)): two-dimensional
  bilinear saddle-point problem `f(x, y) = x y`, proximal-operator realization of OGAProx
  (`TauCeti.proximalMap`), vanishing of the minimax gap (`example_counterexample_minimax_gap_eq_zero`),
  repaired constant-parameter `\mathcal{O}(1/k^2)` convergence under `\tau \sigma < 1`
  (`example_counterexample_ii_repaired`), and the adaptive positive step-size counterexample showing
  `f(\hat{x}_{k+1}, \hat{y}_{k+1}) > (1 - \varepsilon^2)/2 > 0` does not converge to `f(0, 0) = 0`
  (`example_counterexample_assump2_not_tendsto`).
- **Section 2–Section 3 Coupling Bridge** ([`BilinearBridge.lean`](Papers/arxiv_2310_20146/BilinearBridge.lean)): verifies
  that `\Phi(x, y) = x y` and `g(y) \equiv 0` satisfy `IsOGAProxCoupling` with `(\nu, L_{yx},
  L_{yy}) = (0, 1, 0)` (`bilinearPhi_isOGAProxCoupling`), identifies `ogaProxIter` and `ergodicAvg`
  on `(bilinearPhi, bilinearRegG)` with `bilinearOGAProxIter` and `bilinearErgodicX`/`Y`
  (`ogaProxIter_bilinear_eq`, `ergodicAvg_bilinear_eq`), connects Example 2.1(ii) to
  `theorem_convexconcave` under `\tau \sigma < 1` (`example_counterexample_ii_ogaProx_convergence`),
  and lifts Example 2.1(iii) directly to general Hilbert-space `ogaProxIter`
  (`example_counterexample_assump2_ogaProx`).
- **Section 3, Assumption 1, OGAProx, and Master Descent Inequality**
  ([`CouplingAndIteration.lean`](Papers/arxiv_2310_20146/CouplingAndIteration.lean)): coupling objective
  `saddleObj Φ g x y = Φ x y - g y`, regularity assumptions `IsOGAProxCoupling`, Hilbert-space
  OGAProx iteration (`ogaProxIter`, `ogaProxX`, `ogaProxY`) with domain invariance, Lyapunov
  sequences `ogaProxA`, `ogaProxB`, `ogaProxC`, and the unified one-step descent inequality for all
  `\mu \ge 0` (`ogaProx_oneStep_toReal_le`, `ogaProx_oneStep_ereal_le`).
- **Section 3.1, Adaptive Schedule & Fact 3.2** ([`AdaptiveSchedule.lean`](Papers/arxiv_2310_20146/AdaptiveSchedule.lean)):
  adaptive step-size recurrence `(θ_k, τ_k, σ_k)`, auxiliary sequence `α_k`, margin `δ`
  (`ogaProxDelta`), schedule admissibility (`IsOGAProxScheduleParams`), and all six parts of
  Fact 3.2 (`ogaProx_preliminaries_{sigma,tk,qk,f_ereal,f_toReal,fhatxy_ereal,fhatxy_toReal,bc}`).
- **Section 3.1, Proposition 3.3, Theorem 3.4 & Theorem 3.5**
  ([`ConvexConcaveConvergence.lean`](Papers/arxiv_2310_20146/ConvexConcaveConvergence.lean)): telescoping saddle-gap
  inequalities (`proposition_finequalities_fxy_toReal`, `proposition_finequalities_fxy_ereal`,
  `proposition_finequalities_fhatxy`), `\mathcal{O}(1/k)` convergence in the convex–concave
  setting `\nu = 0` (`theorem_convexconcave_bound`, `theorem_convexconcave`), iterate
  boundedness plus repaired `\mathcal{O}(1/k^2)` convergence in the convex–strongly concave
  setting `\nu > 0` (`theorem_convexstronglyconcave_bounded`, `theorem_convexstronglyconcave_bound`,
  `theorem_convexstronglyconcave`), and Section 3.1 discrepancy counterexamples
  (`errata_assumption_convex_y_not_saddle`, `errata_fact_preliminaries_bc_sigma_ne_delta`,
  `errata_fact_preliminaries_bc_printed_ineq_false`,
  `errata_theorem_convexstronglyconcave_minus_sign`).
- **Section 3.2, Lemma 3.6 & Theorem 3.7**
  ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean)): constant-parameter
  telescoping bounds in both `.toReal` and global `EReal` form
  (`lemma_sconvexsconcave_{tk,sum,leq,sum_ereal,leq_ereal}`), parameter verification
  (`ogaProx_stronglyConvex_params_valid`), boundedness, repaired two-sided exponential bound, and
  linear `\mathcal{O}(\theta^k)` convergence in the strongly convex–strongly concave setting
  (`theorem_stronglyconvexstronglyconcave_{bounded,bound,}`), plus Section 3.2 discrepancy
  counterexamples (`errata_lemma_sconvexsconcave_fixed_index`,
  `errata_lemma_sconvexsconcave_printed_ineq_false`,
  `errata_theorem_stronglyconvexstronglyconcave_minus_sign`).
- **Joint Intended-Domain Non-Vacuity Witnesses** ([`NonVacuity.lean`](Papers/arxiv_2310_20146/NonVacuity.lean)):
  explicit infinite-dimensional `\ell^2(\mathbb{N}, \mathbb{R})` witnesses verifying all standing
  and regime hypotheses simultaneously for all three convergence regimes
  (`nonvacuity_ell2_stronglyConvexStronglyConcave`, `nonvacuity_ell2_convexConcave`,
  `nonvacuity_ell2_convexStronglyConcave`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2310_20146.lean`](Papers/arxiv_2310_20146/) | Public umbrella exporting all eight submodules |
| [`Counterexample.lean`](Papers/arxiv_2310_20146/Counterexample.lean) | Section 2 bilinear OGAProx counterexample and constant-step discrepancies |
| [`BilinearBridge.lean`](Papers/arxiv_2310_20146/BilinearBridge.lean) | Coupling, trajectory, and schedule bridge between Section 2 and Section 3 |
| [`SaddleAndErgodic.lean`](Papers/arxiv_2310_20146/SaddleAndErgodic.lean) | Section 1 saddle-point setup, `ergodicAvg`, and Fact 3.1 |
| [`CouplingAndIteration.lean`](Papers/arxiv_2310_20146/CouplingAndIteration.lean) | Section 3 Assumption 1, OGAProx iteration, and master one-step descent |
| [`AdaptiveSchedule.lean`](Papers/arxiv_2310_20146/AdaptiveSchedule.lean) | Section 3.1 adaptive schedule and Fact 3.2(i)–(vi) |
| [`ConvexConcaveConvergence.lean`](Papers/arxiv_2310_20146/ConvexConcaveConvergence.lean) | Section 3.1 Prop 3.3, Theorems 3.4 & 3.5, and Section 3.1 counterexamples |
| [`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean) | Section 3.2 Lemma 3.6, Theorem 3.7, and Section 3.2 counterexamples |
| [`NonVacuity.lean`](Papers/arxiv_2310_20146/NonVacuity.lean) | Joint intended-domain non-vacuity witnesses on `\ell^2(\mathbb{N}, \mathbb{R})` |

## Formalization Notes

The following minor typographical and statement discrepancies in Hui Ouyang, *"A Note on the
Convergence of the OGAProx"* (`arXiv:2310.20146v1`,
`fconvergence.tex`)
are repaired in `Papers.arxiv_2310_20146` and accompanied by machine-checked counterexample
theorems under standard Lean axioms:

1. **Constant-parameter closed-form identity and omitted step-size bound in Example 2.1(ii)**
   (`\label{example:counterexample:assump1}`, `fconvergence.tex:422-430, 460-464, 492-501`,
   `arXiv:2310.20146v1`):
   - **Index slip in the algebraic formula**: Line 493 substitutes the cumulative dual sum
     `\sum_{i=0}^{k-1} y^{i+1} = \frac{1}{\tau}(x^0 - x^{k+1}) - y^{k+1}` from line 480
     with `x^k` in place of `x^{k+1}`, yielding `(x^0 - x^k - \tau y^{k+1})` on lines 428 and
     499. Since `x^{k+1} = x^k - \tau y^{k+1}`, the exact factor is
     `x^0 - x^k = x^0 - x^{k+1} - \tau y^{k+1}`.
     *Counterexample*: `Papers.arxiv_2310_20146.errata_example_counterexample_ii_formula_ne`
     ([`Counterexample.lean`](Papers/arxiv_2310_20146/Counterexample.lean#L590)) shows that for `(x^0, y^0) = (1, 1)`,
     `\tau = \sigma = 1/4`, `\theta_k \equiv 1`, `t_k \equiv 1`, and `k = 1`,
     `f(\hat{x}_1, \hat{y}_1) = 55/64` whereas the printed expression evaluates to `-33/512 \neq 55/64`.
     *Repair*: `Papers.arxiv_2310_20146.example_counterexample_ii_formula`
     ([`Counterexample.lean`](Papers/arxiv_2310_20146/Counterexample.lean#L572)) establishes both equivalent exact
     identities (`x^0 - x^k` and `x^0 - x^{k+1} - \tau y^{k+1}`).
   - **Omitted step-size condition `\tau \sigma < 1`**: Lines 422–430 state boundedness and
     convergence `f(\hat{x}_k, \hat{y}_k) \to f(0, 0)` for arbitrary positive constant step
     sizes `\tau, \sigma \in \mathbf{R}_{++}`, citing Boț–Csetnek–Sedlmayer (*Comput. Optim.
     Appl.* 2022, Theorem 9) on line 461 without recording its step-size condition `\tau \sigma < 1`
     (for `f(x, y) = x y`, `L_{yx} = 1` and `L_{yy} = 0`).
     *Counterexample*:
     `Papers.arxiv_2310_20146.errata_example_counterexample_ii_not_tendsto_of_large_steps`
     ([`Counterexample.lean`](Papers/arxiv_2310_20146/Counterexample.lean#L689)) proves that for `(x^0, y^0) = (1, 1)`,
     `\tau = \sigma = 2`, `\theta_k \equiv 1`, and `t_k \equiv 1`,
     `f(\hat{x}_{k+1}, \hat{y}_{k+1}) \le -4` for all `k` and hence does not converge to `f(0, 0) = 0`.
     *Repair*: `Papers.arxiv_2310_20146.bilinearOGAProxIter_isBounded_of_mul_lt_one`
     ([`Counterexample.lean`](Papers/arxiv_2310_20146/Counterexample.lean#L824)),
     `Papers.arxiv_2310_20146.example_counterexample_ii_repaired`
     ([`Counterexample.lean`](Papers/arxiv_2310_20146/Counterexample.lean#L955)), and
     `Papers.arxiv_2310_20146.example_counterexample_ii_ogaProx_convergence`
     ([`BilinearBridge.lean`](Papers/arxiv_2310_20146/BilinearBridge.lean#L253)) prove iterate boundedness and
     `\mathcal{O}(1/k^2)` convergence under `0 < \tau`, `0 < \sigma`, and `\tau \sigma < 1`.

2. **Convexity vs. concavity typo in Assumption 1(iii)** (`\label{assumption}`,
   `fconvergence.tex:652`, `arXiv:2310.20146v1`):
   Line 652 states that `\Phi(x, \cdot) : \mathcal{H}_2 \to \mathbf{R}` is "convex and Fréchet
   differentiable", whereas concavity in `y` is intended throughout (cf. line 699, "the coupling
   function `\Phi` is convex-concave", and Boț–Csetnek–Sedlmayer 2022, Section 1.1).
   *Counterexample*: `Papers.arxiv_2310_20146.errata_assumption_convex_y_not_saddle`
   ([`ConvexConcaveConvergence.lean`](Papers/arxiv_2310_20146/ConvexConcaveConvergence.lean#L1200)) shows that on
   `\mathbb{R} \times \mathbb{R}`, `\Phi(x, y) = \frac{1}{2} y^2` with `g(y) = 0` is convex in `y`
   and admits no global saddle point.
   *Repair*: `Papers.arxiv_2310_20146.IsOGAProxCoupling`
   ([`CouplingAndIteration.lean`](Papers/arxiv_2310_20146/CouplingAndIteration.lean#L128)) requires
   `ConcaveOn ℝ Set.univ (fun y ↦ (Φ x y).toReal)` for `x \in \mathrm{dom}_1 \Phi`.

3. **Parameter symbol `\sigma` instead of `\delta` in Fact 3.2(vi)**
   (`\label{fact:preliminaries:bc}`, `fconvergence.tex:814, 881`, `arXiv:2310.20146v1`):
   Lines 814 and 881 print the symbol `\sigma` instead of the margin constant
   `\delta := \min\{1 - L_{yx}/c_\alpha, 1 - (c_\alpha L_{yx} \tau_0 + 2 L_{yy})\sigma_0\}`
   defined on line 757.
   *Counterexamples*:
   `Papers.arxiv_2310_20146.errata_fact_preliminaries_bc_sigma_ne_delta`
   ([`ConvexConcaveConvergence.lean`](Papers/arxiv_2310_20146/ConvexConcaveConvergence.lean#L1224)) exhibits admissible
   schedule parameters `(0, 0, 0, 1, 1, 1/2)` for which `\delta = 1` whereas `\sigma_0 = 1/2`, and
   `Papers.arxiv_2310_20146.errata_fact_preliminaries_bc_printed_ineq_false`
   ([`ConvexConcaveConvergence.lean`](Papers/arxiv_2310_20146/ConvexConcaveConvergence.lean#L1238)) proves that on
   `\mathbb{R} \times \mathbb{R}` with `\Phi(x, y) = x y`, `g(y) = 0`,
   `(\nu, L_{yx}, L_{yy}, c_\alpha, \tau_0, \sigma_0) = (0, 1, 0, 2, 1/4, 3/2)`,
   `(x^0, y^0) = (1, 1)`, and `k = 0`, all standing hypotheses of Fact 3.2 and Assumption 1 hold
   while `c_0 = 37/64 < 147/64 = \sigma_0 (\frac{1}{2\tau_0} \lVert x^1 - x^0 \rVert^2 +
   \frac{1}{2\sigma_0} \lVert y^1 - y^0 \rVert^2)`, refuting the printed inequality.
   *Repair*: `Papers.arxiv_2310_20146.ogaProx_preliminaries_bc`
   ([`AdaptiveSchedule.lean`](Papers/arxiv_2310_20146/AdaptiveSchedule.lean#L382)) states and proves the coercivity lower
   bound with `ogaProxDelta`.

4. **Sign slip in the lower bound of Theorem 3.5(ii)**
   (`\label{theorem:convexstronglyconcave:convergence}`, `fconvergence.tex:1067-1069, 1170-1172`,
   `arXiv:2310.20146v1`):
   Lines 1069 and 1172 print `-(6 / (\nu \sigma_0 k^2)) ((1/\tau_0) \lVert \hat{x}_k - x^0 \rVert^2
   - (1/\sigma_0) \lVert y^* - y^0 \rVert^2)` with a minus sign before `(1/\sigma_0) \lVert y^* -
   y^0 \rVert^2`, whereas the derivation on line 1165 has `+(t_0 / (2\sigma_0)) \lVert y^* - y^0
   \rVert^2` inside the negated parenthetical.
   *Counterexample*:
   `Papers.arxiv_2310_20146.errata_theorem_convexstronglyconcave_minus_sign`
   ([`ConvexConcaveConvergence.lean`](Papers/arxiv_2310_20146/ConvexConcaveConvergence.lean#L1351)) shows that on
   `\mathbb{R} \times \mathbb{R}` with `\Phi(x, y) = 0`, `g(y) = \frac{1}{2} y^2`,
   `(\nu, L_{yx}, L_{yy}, c_\alpha, \tau_0, \sigma_0) = (1, 0, 0, 1, 1, 1)`, `(x^0, y^0) = (0, 1)`,
   `(x^*, y^*) = (0, 0)`, and `k = 1`, all standing assumptions hold, `f(\hat{x}_1, \hat{y}_1) -
   f(0, 0) = -1/8`, while the printed lower bound evaluates to `6 > -1/8`.
   *Repair*: `Papers.arxiv_2310_20146.theorem_convexstronglyconcave_bound`
   ([`ConvexConcaveConvergence.lean`](Papers/arxiv_2310_20146/ConvexConcaveConvergence.lean#L1021)) and
   `Papers.arxiv_2310_20146.theorem_convexstronglyconcave`
   ([`ConvexConcaveConvergence.lean`](Papers/arxiv_2310_20146/ConvexConcaveConvergence.lean#L1110)) prove the repaired
   bound with `+ (1 / σ0) * ‖yStar - y0‖ ^ 2`.

5. **Fixed outer index `k + 1` in the summand of Lemma 3.6(ii)–(iii)**
   (`\label{lemma:sconvexsconcave:sum}` and `\label{lemma:sconvexsconcave:leq}`,
   `fconvergence.tex:1220, 1233-1237, 1265`, `arXiv:2310.20146v1`):
   Lines 1220, 1233–1237, and 1265 print the summand inside `\sum_{i=0}^{k-1} t_i (\cdots)` with
   the outer upper summation limit `k+1` (`f(x^{k+1}, y) - f(x, y^{k+1})`) rather than the
   running summation index `i+1` (`f(x^{i+1}, y) - f(x, y^{i+1})`).
   *Counterexamples*:
   `Papers.arxiv_2310_20146.errata_lemma_sconvexsconcave_fixed_index`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L1068)) shows that on
   `\mathbb{R} \times \mathbb{R}` with `\Phi(x, y) = \frac{1}{2}(x - 1)^2`,
   `g(y) = \frac{1}{2} y^2`, `\mu = \nu = \alpha = \tau = \sigma = 1`, `\theta = 1/2`,
   `(x^0, y^0) = (0, 0)`, `(x, y) = (3/4, 0)`, and `k = 2`, all standing assumptions hold, the
   running-index (`i + 1`) sum equals `3/32 > 0`, while the printed fixed-index (`2 + 1`) sum
   equals `-9/128 < 0`; and
   `Papers.arxiv_2310_20146.errata_lemma_sconvexsconcave_printed_ineq_false`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L1179)) shows that on
   `\mathbb{R} \times \mathbb{R}` with `\Phi(x, y) = x y + \frac{1}{2} x^2`,
   `g(y) = \frac{1}{2} y^2`, `\mu = \nu = L_{yx} = \sigma = \tau = \alpha = 1`, `L_{yy} = 0`,
   `\theta = 1/2`, `(x^0, y^0) = (1, 1)`, `(x, y) = (1, 0)`, and `k = 1`, all standing assumptions
   hold, the printed fixed-index sum equals `-91/128`, and both printed right-hand sides evaluate
   to `-1 < -91/128`, refuting both printed inequalities in Lemma 3.6(ii)–(iii).
   *Repair*: `Papers.arxiv_2310_20146.lemma_sconvexsconcave_sum`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L218)),
   `Papers.arxiv_2310_20146.lemma_sconvexsconcave_sum_ereal`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L483)),
   `Papers.arxiv_2310_20146.lemma_sconvexsconcave_leq`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L353)), and
   `Papers.arxiv_2310_20146.lemma_sconvexsconcave_leq_ereal`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L513)) state and prove Lemma
   3.6(ii)–(iii) with the running index `i + 1`.

6. **Sign slip in the lower bound of Theorem 3.7**
   (`\label{theorem:stronglyconvexstronglyconcave}`, `fconvergence.tex:1295-1296, 1346, 1375-1378`,
   `arXiv:2310.20146v1`):
   Lines 1295–1296, 1346, and 1375–1378 print `-\theta^{k-1} (\frac{1}{2\tau} \lVert \hat{x}_k -
   x^0 \rVert^2 - \frac{1}{2\sigma} \lVert y^* - y^0 \rVert^2)` with a minus sign before
   `\frac{1}{2\sigma} \lVert y^* - y^0 \rVert^2`, whereas the substitution from Lemma 3.6(iii)
   gives `+\frac{1}{2\sigma} \lVert y^* - y^0 \rVert^2`.
   *Counterexample*:
   `Papers.arxiv_2310_20146.errata_theorem_stronglyconvexstronglyconcave_minus_sign`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L1262)) shows that on
   `\mathbb{R} \times \mathbb{R}` with `\Phi(x, y) = \frac{1}{2} x^2`,
   `g(y) = \frac{1}{2} y^2`, `\mu = \nu = \alpha = \tau = \sigma = 1`, `\theta = 1/2`,
   `(x^0, y^0) = (0, 1)`, `(x^*, y^*) = (0, 0)`, and `k = 1`, all standing assumptions hold,
   `f(\hat{x}_1, \hat{y}_1) - f(0, 0) = -1/8`, while the printed lower bound evaluates to `1/2`,
   contradicting the printed inequality.
   *Repair*: `Papers.arxiv_2310_20146.theorem_stronglyconvexstronglyconcave_bound`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L770)) and
   `Papers.arxiv_2310_20146.theorem_stronglyconvexstronglyconcave`
   ([`StronglyConvexConvergence.lean`](Papers/arxiv_2310_20146/StronglyConvexConvergence.lean#L866)) prove the repaired
   two-sided bound with `+ (1 / (2 * ((1 / ν) * ((1 - θ) / θ)))) * ‖yStar - y0‖ ^ 2`.
