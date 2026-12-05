# Distinguishing Risk Preferences using Repeated Gambles

Lean 4 formalization of James Price and Colm Connaughton, *Distinguishing Risk Preferences using Repeated Gambles* (`arXiv:2308.07054v1`).

## Source & Attribution

- **Title**: *Distinguishing Risk Preferences using Repeated Gambles*
- **Author(s)**: James Price, Colm Connaughton
- **Copyright**: Copyright © 2023 James Price, Colm Connaughton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.07054 (`arXiv:2308.07054v1`); arXiv cs.AI (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem in `Papers.«arxiv-2308.07054»` is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- **Mathematical coverage**: Formalizes the analytical and probabilistic theory of Sections 1–3 and Appendices A–B of `arXiv:2308.07054v1`: the two-sided Yeo–Johnson transform `Ψ_γ` and its inverse `Ψ_γ⁻¹`, long-term time-averaged growth rates and strong laws of large numbers (including Kolmogorov's `L^2` criterion), expected utility decision rules and asymptotic time-optimality of `η = γ`, pushforward utility densities under Gaussian payoffs, the two-gamble logarithmic decision convergence example, general decision convergence for `γ ∈ [0, 1)` and its failure at `γ = 1`, indifference thresholds `λ_T(x)`, agent disagreement intervals, and informative-gamble fixed points. Numerical Monte Carlo simulations and empirical CDF plots (Sections 3.3 and 4) are outside the scope of this formalization.
- **Statement discrepancies**: Four minor formula/ordering discrepancies identified in the compiled LaTeX source (`arXiv:2308.07054v1`) are documented in [Formalization Notes](#formalization-notes) and proved via explicit counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2308_07054/ErrataCounterexamples.lean), with corrected statements formalized in the corresponding modules.

## Module Map

All declarations live inside `namespace Papers.«arxiv-2308.07054»` and are re-exported by [Papers/arxiv-2308.07054.lean](Papers/arxiv_2308_07054/):

1. **[YeoJohnson.lean](Papers/arxiv_2308_07054/YeoJohnson.lean)** (Section 2, Eqs. (4)–(5), Appendix B):
   - `isoelasticTransform`, `isoelasticTransform_gt_neg_inv`: isoelastic (CRRA) utility transform and its lower-bound restriction on `(0, ∞)`.
   - `yeoJohnson`, `yeoJohnson_neg_neg`, `yeoJohnsonDeriv`, `yeoJohnsonDeriv2`, `hasDerivAt_yeoJohnson`, `hasDerivAt_yeoJohnsonDeriv`: two-sided Yeo–Johnson transform `Ψ_γ : ℝ → ℝ`, antisymmetric reflection `Ψ_{-γ}(-x) = -Ψ_γ(x)`, and `C^2` regularity across `0`.
   - `yeoJohnsonInv`, `yeoJohnsonOrderIso`, `yeoJohnsonHomeomorph`: explicit inverse `Ψ_γ⁻¹ : ℝ → ℝ` and bundled order isomorphism and homeomorphism `ℝ ≃ ℝ` for `γ ∈ [-1, 1]`.
   - `yjComposite`, `strictConvexOn_yjComposite_Ici`, `strictConcaveOn_yjComposite_Ici`: strict convexity (`η < γ`) and strict concavity (`γ < η`) of `Ψ_η ∘ Ψ_γ⁻¹` on `[0, ∞)`.

2. **[RepeatedGambles.lean](Papers/arxiv_2308_07054/RepeatedGambles.lean)** (Sections 1, 3, 3.1, and 3.3):
   - `timeAverageIncrement`, `HasGrowthRate`, `additiveProcess_hasGrowthRate`, `multiplicativeProcess_log_hasGrowthRate`, `kolmogorov_slln_of_summable_variance_div_sq`: time-averaged growth rates and almost-sure limits via the Strong Law of Large Numbers, including Kolmogorov's criterion `∑ Var(Z_t) / t^2 < ∞`.
   - `yjStep`, `yjTrajectory`, `yjStep_one_of_nonneg`, `yeoJohnson_yjTrajectory`: single-step and multi-step Yeo–Johnson wealth evolution (Section 3).
   - `safeUtilityChange`, `riskyExpectedUtilityChange`, `prefersSafe`, `prefersRisky`, `prefersSafe_self_iff`, `prefersRisky_self_iff`: expected utility decision rules (Section 3.1) and alignment with growth-rate maximization when `η = γ`.
   - `policyStepPayoff`, `policyTrajectory`, `optimalPolicy`, `integral_policyStepPayoff_le`, `integral_policyStepPayoff_optimalPolicy`: almost-sure asymptotic time-optimality of the `η = γ` policy.
   - `uniformIntervalMeasure`, `uniformIntervalMeasure_variance`, `uniformIntervalMeasure_symmetric_variance`, `optimalAgentGrowthRate`, `optimalAgentGrowthRate_eq_zero_iff`: uniform safe payoff distribution and zero-growth-rate condition `μ = -(c * σ^2) / 4` (Section 3.3).

3. **[UtilityDensity.lean](Papers/arxiv_2308_07054/UtilityDensity.lean)** (Appendix A):
   - `riskyUtilityMap`, `riskyUtilityMapInv`, `riskyUtilityMapOrderIso`, `riskyUtilityMapHomeomorph`, `riskyUtilityMapMeasurableEquiv`, `hasDerivAt_riskyUtilityMapInv`: next-period utility map `g(w) = Ψ_η(Ψ_γ⁻¹(Ψ_γ(x) + w))`, explicit inverse, and derivative.
   - `riskyUtilityPDF`, `integral_riskyUtilityPDF_eq_one`, `gaussianReal_map_riskyUtilityMap_apply`, `gaussianReal_map_riskyUtilityMap_eq_withDensity`, `integral_riskyUtilityMap_eq_integral_mul_pdf`: pushforward Lebesgue density `f_Y(y)` under `Π ~ Normal(μ, v)` and expectation identity.
   - `expectedRiskyUtilityChange`, `expectedRiskyUtilityChange_eq_integral_mul_pdf_sub`, `expectedRiskyUtilityChange_self`: conditional expected utility change for the risky option.

4. **[TwoGambleExample.lean](Papers/arxiv_2308_07054/TwoGambleExample.lean)** (Section 3.2):
   - `twoGambleGamble1ExpectedLinearChange_eq`, `twoGambleLinearPrefersOne_iff`: linear expected utility change (`55`) and preference criterion `x < 55`.
   - `twoGambleGamble1ExpectedLogChange_eq`, `twoGambleLogPrefersOne_iff`: exact finite-wealth logarithmic preference inequality `X + x < √((X + 55)^2 - 2025)`.
   - `tendsto_twoGamble_sqrt_div_atTop`, `tendsto_twoGamble_sqrt_sub_atTop`, `twoGamble_decision_convergence_lt`, `twoGamble_decision_convergence_ge`: asymptotic alignment of logarithmic and linear preferences as `X → +∞`.

5. **[DecisionConvergence.lean](Papers/arxiv_2308_07054/DecisionConvergence.lean)** (Appendix B):
   - `yjUtilityStepMap`, `hasDerivAt_yjUtilityStepMap_of_lt_one`, `hasDeriv2At_yjUtilityStepMap_of_lt_one`, `yjUtilityStepMap_deriv_zero_of_lt_one`, `yjUtilityStepMap_deriv2_zero_of_lt_one`, `tendsto_yjUtilityStepMap_deriv2_div_deriv_atTop`: derivatives and curvature-to-slope ratio `W''(0) / W'(0) → 0` as `X → ±∞` for `γ ∈ [0, 1)`.
   - `decision_convergence_atTop_of_lt_one`, `decision_convergence_atBot_of_lt_one`: general Yeo–Johnson decision convergence as `X → +∞` and `X → -∞` for `γ ∈ [0, 1)` via second-order Lagrange Taylor bounds.
   - `hasDerivAt_yjUtilityStepMap_one`, `yjUtilityStepMap_deriv_zero_one`, `yjUtilityStepMap_deriv2_zero_one`, `no_decision_convergence_at_one`: constant ratio `W''(0) / W'(0) = 1 - η` and persistent preference reversal at `γ = 1` for `η ∈ [0, 1)`.

6. **[InformativeGambles.lean](Papers/arxiv_2308_07054/InformativeGambles.lean)** (Section 3.4, indifference equation):
   - `indifferenceThreshold`, `safeUtilityChange_indifferenceThreshold_eq`, `indifferenceThreshold_eq_of_eq`, `prefersSafe_iff_gt_indifferenceThreshold`, `prefersRisky_iff_lt_indifferenceThreshold`: indifference threshold `λ_T(x)` and strict preference thresholds.
   - `agentsDisagree`, `agentsDisagree_iff_between_indifferenceThreshold`, `agentsAgree_of_lt_min_indifferenceThreshold`, `agentsAgree_of_gt_max_indifferenceThreshold`: pairwise disagreement and agreement regions.
   - `le_indifferenceThreshold_of_lt`, `indifferenceThreshold_le_of_gt`: Jensen-inequality ordering between `λ_T(x)` and `𝔼[Π]` on nonnegative transformed wealth.
   - `halfWidthCovering`, `halfWidthCovering_iff_max_div_sq`, `IsInformativeGambleFixedPoint`, `isInformativeGambleFixedPoint_covering`: minimal symmetric covering half-width and informative-gamble fixed points `(μ, c)`.

7. **[ErrataCounterexamples.lean](Papers/arxiv_2308_07054/ErrataCounterexamples.lean)**:
   - `erratum_uniform_variance_counterexample`, `erratum_yeoJohnson_reflection_sign_counterexample`, `erratum_appendixB_deriv_formula_counterexample`, `erratum_lambda_pq_ordering_counterexample`: verified counterexamples for the four statement discrepancies in `arXiv:2308.07054v1`.

## Formalization Notes

During formalization of James Price and Colm Connaughton, *Distinguishing Risk Preferences using Repeated Gambles* (`arXiv:2308.07054v1`, `main.tex`), four minor formula and ordering discrepancies were identified in the compiled text. Each discrepancy is illustrated by a concrete counterexample in [ErrataCounterexamples.lean](Papers/arxiv_2308_07054/ErrataCounterexamples.lean) and resolved in the corresponding formalized results.

### 1. Variance of the Uniform Safe-Payoff Distribution (Section 3.3, `main.tex:318`)

- **Compiled statement**: For `λ_t ~ Uniform(μ - c σ^2, μ + c σ^2)`, Section 3.3 (`main.tex:318`) states `Var(λ_t) = c σ^2 / 6`.
- **Mathematical note**: A continuous uniform distribution on `[a, b]` has variance `(b - a)^2 / 12`. Setting `a = μ - c σ^2` and `b = μ + c σ^2` gives `b - a = 2 c σ^2`, so `Var(λ_t) = (2 c σ^2)^2 / 12 = c^2 σ^4 / 3`.
- **Counterexample & formalization**: `Papers.«arxiv-2308.07054».erratum_uniform_variance_counterexample` evaluates `μ = 0`, `σ = 1`, `c = 1`, where `Var(λ_t) = 1 / 3 ≠ 1 / 6`. The exact variance formulas are proved in `uniformIntervalMeasure_variance` and `uniformIntervalMeasure_symmetric_variance` in [RepeatedGambles.lean](Papers/arxiv_2308_07054/RepeatedGambles.lean).

### 2. Sign Omission in the Yeo–Johnson Antisymmetric Reflection Identity (Appendix B, `main.tex:553`)

- **Compiled statement**: Appendix B (`main.tex:553`) writes `Ψ_η(x) = Ψ_{-η}(-x)` when relating the negative-wealth branch to the positive-wealth branch.
- **Mathematical note**: Because `Ψ_η(x) ≥ 0` for `x ≥ 0` and `Ψ_{-η}(-x) ≤ 0` for `-x ≤ 0`, the reflection identity carries a minus sign: `Ψ_{-η}(-x) = -Ψ_η(x)` for all `η, x ∈ ℝ`.
- **Counterexample & formalization**: `Papers.«arxiv-2308.07054».erratum_yeoJohnson_reflection_sign_counterexample` checks `η = 0`, `x = 1`, where `Ψ_0(1) = 1 ≠ -1 = Ψ_{-0}(-1)`. The corrected identity `yeoJohnson_neg_neg` is proved in [YeoJohnson.lean](Papers/arxiv_2308_07054/YeoJohnson.lean) and used in `decision_convergence_atBot_of_lt_one` in [DecisionConvergence.lean](Papers/arxiv_2308_07054/DecisionConvergence.lean).

### 3. Derivative Formula for `W(z)` in Appendix B (`main.tex:569–570`)

- **Compiled statement**: For `W(z) = Ψ_η(Ψ_γ⁻¹(Ψ_γ(X_t) + z))` with `γ ∈ [0, 1)` and `Ψ_γ(X_t) + z ≥ 0`, Appendix B (`main.tex:569–570`) writes
  `W'(z) = ((1 - γ)(Ψ_γ(X_t) + z))^((1 - η)/(1 - γ))`.
- **Mathematical note**: Differentiating `Ψ_η(Ψ_γ⁻¹(y)) = ((1 + (1 - γ) y)^((1 - η)/(1 - γ)) - 1)/(1 - η)` with respect to `y = Ψ_γ(X_t) + z` via the chain rule yields the leading `+ 1` inside the base and exponent `(γ - η)/(1 - γ)`:
  `W'(z) = (1 + (1 - γ)(Ψ_γ(X_t) + z))^((γ - η)/(1 - γ))` (which at `z = 0` simplifies to `(X_t + 1)^(γ - η)` when `X_t ≥ 0`).
- **Counterexample & formalization**: `Papers.«arxiv-2308.07054».erratum_appendixB_deriv_formula_counterexample` evaluates `γ = 1/2`, `η = 0`, `X_t = 3`, `z = 0`, where `W'(0) = 2 ≠ 1`. The exact first and second derivatives are proved in `hasDerivAt_yjUtilityStepMap_of_lt_one`, `yjUtilityStepMap_deriv_zero_of_lt_one`, and `yjUtilityStepMap_deriv2_zero_of_lt_one` in [DecisionConvergence.lean](Papers/arxiv_2308_07054/DecisionConvergence.lean).

### 4. Ordering of Zero-Wealth Indifference Thresholds `[λ_p, λ_q]` (Section 3.4, `main.tex:373`)

- **Compiled statement**: For two agents with `η_p ≤ η_q`, Section 3.4 (`main.tex:373`) refers to the disagreement interval as `[λ_p, λ_q]` and states that the agents agree outside `[λ_p, λ_q]` (`λ_t < λ_p` or `λ_t > λ_q`).
- **Mathematical note**: Higher `η` corresponds to greater concavity (stronger risk aversion) of `Ψ_η ∘ Ψ_γ⁻¹` on `[0, ∞)`, so by Jensen's inequality a more risk-averse agent requires a *smaller* guaranteed safe payoff to match a zero-mean risky gamble: `λ_q ≤ μ ≤ λ_p` whenever `η_p ≤ γ ≤ η_q` (and `λ_q ≤ λ_p` more generally for concave compositions). Thus the non-degenerate interval between the thresholds is `[λ_q, λ_p]` rather than `[λ_p, λ_q]`.
- **Counterexample & formalization**: `Papers.«arxiv-2308.07054».erratum_lambda_pq_ordering_counterexample` constructs `γ = 0`, `η_p = 0`, `η_q = 1`, and a symmetric `±1` coin flip (`μ = 0`), showing `λ_q < 0 = λ_p` and strict disagreement at `λ_t = -1 / 100 < λ_p`. The corrected ordering and interval characterization are proved in `agentsDisagree_iff_between_indifferenceThreshold`, `le_indifferenceThreshold_of_lt`, `indifferenceThreshold_le_of_gt`, and `halfWidthCovering_iff_max_div_sq` in [InformativeGambles.lean](Papers/arxiv_2308_07054/InformativeGambles.lean).
