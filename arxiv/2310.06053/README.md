# New Retarded Nonlinear Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications (`arXiv:2310.06053v1`)

Lean 4 formalization of Nagesh Kale, *New Retarded Nonlinear Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications* (`arXiv:2310.06053v1`, `Retarded_Integral_Inequalities_NRK.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record typographical slips, implicit standing hypotheses, and formula discrepancies identified in the compiled LaTeX source (`Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`) during Lean 4 formalization, together with how each item is addressed in `Papers/arxiv-2310.06053/`.

---

### 1. Theorem 1.2 (`arXiv:2310.06053v1`) — Omitted Weight Continuity, Weight Nonnegativity, and Interval Ordering
- **Source statement**: Theorem 1.2 states Bellman's inequality for continuous `x` on `[h₁, h₂]` (`h₁ < h₂`) without stating continuity or nonnegativity of `w` (`0 ≤ w(δ)`) on `[h₁, h₂]`.
- **Issue**: Without nonnegativity of `w`, monotonicity of the integral bound fails. For `h₁ = 0`, `h₂ = 1`, `h = 3`, `w(δ) = -2`, and `x(δ) = 1`, the inequality `x(δ) ≤ 3 + ∫_0^δ (-2) x(ξ) dξ` holds everywhere on `[0, 1]`, yet at `δ = 1` we have `x(1) = 1 > 3 e^{-2} = h exp(∫_0^1 w(ξ) dξ)`.
- **Formalization**: `bellman_theorem_1_2` includes the explicit hypotheses `ContinuousOn w (Set.Icc h₁ h₂)`, `∀ δ ∈ Set.Icc h₁ h₂, 0 ≤ w δ`, and `h₁ ≤ h₂` (while generalizing away `0 ≤ h₁` and `0 ≤ x`), and `bellman_theorem_1_2_neg_weight_counterexample` formally exhibits the counterexample when `w` is allowed to be negative.

### 2. Theorem 1.3 (`arXiv:2310.06053v1`) — Inner Integral Upper Limit Typo
- **Source statement**: The outer integral in Theorem 1.3 is written over `\tilde{\delta} \in [0, \delta]` while the inner integral upper limit is printed as `s` (`\int_0^s w(\xi)\,d\xi`).
- **Issue**: `s` is unbound in the formula; the iterated integral of Pachpatte's inequality integrates the inner variable `\xi` from `0` to the outer dummy variable `\tilde{\delta}`.
- **Formalization**: `pachpatte_theorem_1_3` uses `∫ ξ in (0 : ℝ)..δ', w ξ` inside the outer integral over `δ' ∈ [0, δ]`.

### 3. Theorem 1.4 (`arXiv:2310.06053v1`) — Missing Exponential Argument, Delay Invertibility, and Zero-Coefficient Collapse
- **Source statement**: Theorem 1.4 states an integro-differential bound for `x(\delta)` using `\alpha^{-1}` and prints `\operatorname{ex\lambda_1}\left(\int_0^{\alpha^{-1}(\delta)} \dots\right)` without specifying what `\alpha^{-1}` means when `\alpha` is merely nondecreasing (`\alpha(\delta) \le \delta`), and with a `g_3(\delta)` factor outside the exponential so that the right-hand side vanishes identically whenever `g_3 \equiv 0`.
- **Issues**:
  1. `\operatorname{ex\lambda_1}` is a typographical corruption of `\exp` (and `\lambda_1` has no exponential base).
  2. When `\alpha \in Cf_{\mathbb{R}_+}` is only assumed nondecreasing with `\alpha(\delta) \le \delta`, `\alpha` need not be injective or surjective onto `[0, \alpha(\delta)]`, so `\alpha^{-1}` is undefined without strict monotonicity and `\alpha(0) = 0`.
  3. Setting `g_1 = g_2 = g_3 = 0` and `x(\delta) = \delta` satisfies all hypotheses of Theorem 1.4 (`x'(\delta) = 1 \le 1`), yet the printed upper bound evaluates to `0 < 1 = x(1)`.
- **Formalization**: `shakoor_theorem_1_4_counterexample` formally proves that the printed upper bound collapses to `0` for `x(δ) = δ` when `g₃ ≡ 0`, and `remark_2_1_shakoor_specialization` formalizes the corrected specialization of Theorem 2.4 (`γ₁ = γ₂ = 1`, `γ₃ = p`) on `retardedInv f`.

### 4. Theorem 2.3 (Eq. (2.2), `arXiv:2310.06053v1`) — Missing Differential `dθ`, Exponent Order `γ₂ > γ₃`, Delay Invertibility, and Singular Change of Variables
- **Source statement**: In Eq. (2.2), the inner integral omits `dθ`, the hypothesis writes `\gamma_2 \ne \gamma_3`, `\alpha^{-1}` / `f^{-1}` is used without strict monotonicity or `f(0) = 0`, and the change of variables `\theta = f^{-1}(\xi)` drops the lower boundary value `f^{-1}(0)` while introducing a `1 / f^{-1}(\theta)` factor.
- **Issues**:
  1. The inner integral in Eq. (2.2) omits its integration differential `dθ`.
  2. Lemma 2.2 (Zhao's inequality `x^{\gamma_3} \le \frac{\gamma_3}{\gamma_2}\kappa^{(\gamma_3-\gamma_2)/\gamma_2} x^{\gamma_2} + \frac{\gamma_2-\gamma_3}{\gamma_2}\kappa^{\gamma_3/\gamma_2}`) requires `\gamma_2 > \gamma_3 > 0` so that the second coefficient `(\gamma_2 - \gamma_3)/\gamma_2` is positive; `\gamma_2 \ne \gamma_3` allows `\gamma_2 < \gamma_3`, where the inequality reverses.
  3. Dividing by `w^{\gamma_2 - 1}(\delta)` in Eqs. (2.7)–(2.8) introduces a singular `\delta^{-1}` term at `\delta = 0`, and under `f(0) = 0` with `f(\delta) = \delta` and `\Psi_1 = \Psi_2 = \Psi_3 = 0`, `u(\delta) = \delta` satisfies all hypotheses of Theorem 2.3 whereas the printed RHS of Eq. (2.2) evaluates to `0` at `\delta = 1`.
- **Formalization**: Both the un-substituted direct bound (`theorem_2_3_direct`) and the valid `retardedInv f` change-of-variables bound (`theorem_2_3_inv`) are proved under `1 ≤ γ₃`, `γ₃ < γ₂`, and `StrictMonoOn f (Set.Ici 0)` with `f 0 = 0`, while `theorem_2_3_counterexample` formally verifies the failure of the printed Eq. (2.2) formula.

### 5. Theorem 2.4 (Eq. (2.12), `arXiv:2310.06053v1`) — Typo in Constant `ζ₆`, Missing `ζ₃` Factor, Un-substituted `a'` Term, and Delay Invertibility
- **Source statement**: Following Eq. (2.12), the paper defines `\zeta_6 = \frac{\gamma_3 - 1}{\gamma_1}\kappa^{1/\gamma_3}` (with denominator `\gamma_1` instead of `\gamma_3`), omits the `\zeta_3` factor on `\zeta_6 \Psi_2(\xi)` in Eq. (2.12), and substitutes `\xi = f(s)` in `\int_0^\delta \zeta_3 a'(s)\,ds` without a `1 / f'(f^{-1}(\xi))` Jacobian.
- **Issues**:
  1. Applying Lemma 2.2 to `x^{1/\gamma_3}` (`\gamma_3 \ge 1`) requires `\zeta_5 = \frac{1}{\gamma_3}\kappa^{(1-\gamma_3)/\gamma_3}` and `\zeta_6 = \frac{\gamma_3 - 1}{\gamma_3}\kappa^{1/\gamma_3}` so that `x^{1/\gamma_3} \le \zeta_5 x + \zeta_6`. With `\gamma_1` in the denominator of `\zeta_6`, taking `\omega = 2`, `\gamma_1 = 4`, `\gamma_3 = 2`, and `\kappa = 1` gives `\zeta_5 \omega + \zeta_6^{\mathrm{paper}} = 5 / 4 < \sqrt{2} = \omega^{1/\gamma_3}`, whereas `\zeta_5 \omega + \zeta_6 = 3 / 2 \ge \sqrt{2}`.
  2. Multiplying the bound on `\Phi(f(s))` by `\zeta_3` in the differential inequality for `\mathfrak{z}` produces `\zeta_3 \zeta_6 \Psi_2` rather than `\zeta_6 \Psi_2`.
  3. Changing variables in `\int_0^\delta \zeta_3 a'(s) \exp(\dots)\,ds` without `1 / f'(f^{-1}(\xi))` is invalid when `f' \ne 1`; moreover `f^{-1}` requires `StrictMonoOn f (Set.Ici 0)` and `f 0 = 0`.
- **Formalization**: `theorem_2_4_direct` and `theorem_2_4_inv` use the corrected `zeta6` (`((γ₃ - 1) / γ₃) * κ ^ (1 / γ₃)`) and restore the `ζ₃` factor in `ζ₃ * ζ₆ * Ψ₂`; `theorem_2_4_inv` adds `StrictMonoOn f (Set.Ici 0)` and `f 0 = 0` and keeps the `∫ s in 0..δ, (ζ₃ * a' s) * Real.exp (∫ θ in f s..f δ, H θ)` term un-substituted to avoid the missing `1 / f'` Jacobian; and `theorem_2_4_zeta6Paper_step_counterexample` formally proves that the printed `zeta6Paper` violates the Lemma 2.2 step for `ω = 2, γ₁ = 4, γ₃ = 2, κ = 1`.

### 6. Theorem 2.5 (Eq. (2.20), `arXiv:2310.06053v1`) — Unused Hypothesis `u'`, Delay Invertibility, Lower Bound `γ₂ ≥ 1`, and Jacobian `1 / f'(f⁻¹(θ))`
- **Source statement**: Theorem 2.5 assumes `u, u' \in Cf_{\mathbb{R}_+}`, omits strict monotonicity, `f(0) = 0`, and `f'(s) > 0` for `f^{-1}`, omits `1 ≤ γ₂`, omits the change-of-variables Jacobian `1 / f'(f^{-1}(\theta))` on `a'(f^{-1}(\theta))` in Eq. (2.20), and prints `\exp\left(\int_0^{f(\delta)} \dots\right)` in the second integral of Eq. (2.20).
- **Issues**:
  1. `u'` never appears in Eq. (2.19) or Eq. (2.20) (Theorem 2.5 is a pure Volterra integral inequality, unlike Theorems 2.3 and 2.4), while the monotonicity step `v^{\gamma_2 - 1} \le w^{\gamma_2 - 1}` for `1 \le v \le w` uses `1 \le \gamma_2`.
  2. Changing variables `\theta = f(s)` in `\int_0^\delta a'(s)\,ds` yields `\int_0^{f(\delta)} (a'(f^{-1}(\theta)) / f'(f^{-1}(\theta)))\,d\theta`, which requires `StrictMonoOn f (Set.Ici 0)`, `f 0 = 0`, and `0 < derivWithin f (Set.Ici 0) s`. Without dividing by `f'(f^{-1}(\theta))`, taking `\gamma_1 = \gamma_4 = 1`, `\gamma_2 = 2`, `\gamma_3 = 1`, `\kappa = 1`, `\Psi_1 = \Psi_2 = \Psi_3 = 0`, `a(\delta) = 1 + \delta`, `f(\delta) = \delta / 2`, and `u(\delta) = 1 + \delta` gives `u(2) = 3`, whereas the literal Eq. (2.20) expression evaluates at `\delta = 2` to `\exp(1) < 3`.
  3. Replacing `\int_\xi^{f(\delta)}` by `\int_0^{f(\delta)}` in the second exponential is a valid coarser upper bound when the integrand is nonnegative, whereas the integrating-factor proof yields the sharper tail integral `\int_\xi^{f(\delta)}`.
- **Formalization**: `theorem_2_5_direct` proves the direct bound without requiring differentiability of `u`, `theorem_2_5_inv_sharp` proves the sharper `retardedInv f` bound with `\int ξ..f δ`, `0 < derivWithin f (Set.Ici 0) s`, and Jacobian `1 / derivWithin f (Set.Ici 0) (retardedInv f θ)`, `theorem_2_5_inv` deduces the coarser `\int 0..f δ` bound, and `theorem_2_5_counterexample` formally verifies the failure of Eq. (2.20) without `1 / f'(f⁻¹(θ))`.

### 7. Theorem 2.6 (Eq. (2.31), `arXiv:2310.06053v1`) — Outer Exponent `1 / p` Typo and Jacobian `1 / f'(f⁻¹(ξ))`
- **Source statement**: Equation (2.31) raises the entire right-hand side to the power `1 / p` instead of `1 / \gamma_1` and omits `1 / f'(f^{-1}(\xi))` on `a'(f^{-1}(\xi))` (as well as `StrictMonoOn f`, `f(0) = 0`, and `0 < derivWithin f (Set.Ici 0)`).
- **Issues**:
  1. The parameter `p` is never introduced in Theorem 2.6 (`\gamma_1 \ge 1` is the exponent on `u^{\gamma_1}(\delta)` in Eq. (2.30)).
  2. Changing variables `\xi = f(s)` in `\int_0^\delta a'(s)\,ds` introduces `1 / f'(f^{-1}(\xi))` (requiring `StrictMonoOn f`, `f(0) = 0`, and `0 < derivWithin f (Set.Ici 0)`); without it (even with outer exponent `1 / \gamma_1 = 1`), taking `\gamma_1 = \gamma_2 = 1`, `\kappa = 1`, `\Psi_1 = \dots = \Psi_6 = 0`, `a(\delta) = 1 + \delta`, `f(\delta) = \delta / 2`, and `u(\delta) = 1 + \delta` gives `2 < 3 = u(2)`.
- **Formalization**: `theorem_2_6_direct` and `theorem_2_6_inv` state Eq. (2.31) with outer exponent `1 / γ₁`, and `theorem_2_6_inv` adds `StrictMonoOn f (Set.Ici 0)`, `f 0 = 0`, `0 < derivWithin f (Set.Ici 0) s`, and the `1 / derivWithin f (Set.Ici 0) (retardedInv f ξ)` factor on `a'`, while `theorem_2_6_counterexample` formally verifies the failure without `1 / f'(f⁻¹(ξ))`.

### 8. Theorem 2.7 (Eq. (2.37), `arXiv:2310.06053v1`) — Missing Parentheses, `a⁻¹(ξ)` Substitution, Missing Jacobians, and Sharpened Tail Integral
- **Source statement**: Equation (2.37) omits grouping parentheses around the four forcing terms multiplying `\exp(\dots)`, replaces `f^{-1}(\xi)` by `a^{-1}(\xi)` in the forcing integral, omits `1 / f'(f^{-1}(\cdot))` on the `\Phi'` and `a'` terms (as well as `StrictMonoOn f`, `f(0) = 0`, and `0 < derivWithin f (Set.Ici 0)`), and writes `\int_0^{f(\delta)}` in the second exponential.
- **Issues**:
  1. Without parentheses around the four forcing terms in Eq. (2.37), `\exp(\dots)` multiplies only the fourth term.
  2. Even with grouping parentheses, substituting `a^{-1}(\xi)` instead of `f^{-1}(\xi)` and omitting `1 / f'(f^{-1}(\cdot))` fails: for `\gamma_1 = \gamma_2 = 1`, `\kappa = 1`, `\Psi_1 = \Psi_2 = \Psi_3 = 0`, `a(\delta) = 1 + \delta`, `\Phi(\delta) = 1 + \delta`, `f(\delta) = \delta / 2`, and `u(\delta) = (1 + \delta)^2`, all hypotheses of Theorem 2.7 hold and `u(2) = 9`, whereas the literal parenthesized Eq. (2.37) formula evaluates at `\delta = 2` to `(3\sqrt{3}) / 2 < 9`.
- **Formalization**: `theorem_2_7_direct` proves the grouped direct bound, `theorem_2_7_inv` proves the grouped `retardedInv f` bound under `StrictMonoOn f (Set.Ici 0)`, `f 0 = 0`, and `0 < derivWithin f (Set.Ici 0) s` with proper `1 / derivWithin f (Set.Ici 0) (retardedInv f ·)` Jacobians and the sharpened tail integral `∫ θ in ξ..f δ`, and `theorem_2_7_counterexample` formally verifies the failure of the literal Eq. (2.37) expression.

### 9. Examples 3.1 & 3.2 (Eqs. (3.1)–(3.3), Eqs. (3.4)–(3.6), `arXiv:2310.06053v1`) — Delay Condition `f(δ) ≤ δ` on `[0, 1)` and Dummy Variable Typo `t`
- **Source statement**: Example 3.1 chooses `a(\delta) = \delta` and `f(\delta) = \sqrt{\delta}`, and Example 3.2 chooses `f(\delta) = \delta^{1/3}`, invoking Theorems 2.5 and 2.6 on `\mathbb{R}_+ = [0, \infty)`. In addition, the inline text immediately following Eq. (3.3) and Eq. (3.6) prints `t` instead of `\delta` (`\text{for all } t \in \mathbb{R}_+`).
- **Issues**:
  1. On `(0, 1)`, `\sqrt{\delta} > \delta` and `\delta^{1/3} > \delta`, and in Example 3.1 `a(\delta) = \delta < 1` on `[0, 1)`, violating the standing hypotheses `f(\delta) \le \delta` and `a(\delta) \ge 1` of Theorems 2.5 and 2.6 near `\delta = 0` (while `f(\delta) \le \delta` holds for all `\delta \ge 1`).
  2. Despite the violation near `\delta = 0`, the qualitative conclusion of Examples 3.1 and 3.2—that no finite-time blow-up occurs on `[0, \infty)`—remains true unconditionally for every continuous nonnegative solution.
- **Formalization**: `example_3_1_bound_integral_eval` and `example_3_2_bound_integral_eval` formally verify the closed-form upper bounds Eq. (3.3) and Eq. (3.6); `example_3_1_hypothesis_violations` and `example_3_2_hypothesis_violation` formalize the failure of `f(δ) ≤ δ` on `(0, 1)` and its validity for `δ ≥ 1`; and `example_3_1_global_bound` and `example_3_2_global_bound` prove unconditional uniform boundedness on every compact interval `[0, T]` (`0 ≤ T`).

## Source & Attribution

- **Title**: *New Retarded Nonlinear Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications*
- **Author(s)**: Nagesh Kale
- **Copyright**: Copyright © 2023 Nagesh Kale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.06053 (`arXiv:2310.06053v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- Every formalizable definition, lemma, theorem, remark specialization, and application example in `Retarded_Integral_Inequalities_NRK.tex` (`arXiv:2310.06053v1`) is proved in `namespace Papers.«arxiv-2310.06053»` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical `Mathlib`, `TauCeti.Analysis.ODE.Gronwall`, and `PaperLib.Analysis.ODE.MonotoneWeightGronwall` carriers (`ℝ → ℝ` on `Set.Ici 0` / `Set.Icc`, `ContinuousOn`, `ContDiffOn ℝ 1`, `derivWithin · (Set.Ici 0)`, `MonotoneOn`, and `intervalIntegral`).
- Where the compiled preprint contains typographical slips, missing change-of-variables Jacobian factors, or implicit standing hypotheses (such as weight nonnegativity in Bellman's inequality, strict monotonicity and `f(0) = 0` for delay inversion `retardedInv f`, `ζ₆ = ((γ₃ - 1)/γ₃) κ^{1/γ₃}` in Theorem 2.4, outer exponent `1 / γ₁` in Theorem 2.6, or grouping parentheses and `f⁻¹(ξ) / f'(f⁻¹(ξ))` in Theorem 2.7), the formalization proves the mathematically valid statements and includes machine-checked counterexamples for the literal printed expressions; see `## Formalization Notes`.
- Joint non-vacuity of the main hypotheses on concrete non-degenerate retarded functions is verified in `integro_diff_hypotheses_inhabited` and `nonlinear_integral_hypotheses_inhabited`.

## Module Map

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`Papers.«arxiv-2310.06053».Defs`](Papers/arxiv_2310_06053/Defs.lean) | Section 2, Lemmas 2.1–2.2 & constants | `zeta1`–`zeta10`, `zeta6Paper`, `rpow_add_le_two_rpow_mul_add`, `zhao_rpow_le`, `retardedInv`, `le_mul_exp_add_integral_of_hasDerivAt_le`, `integral_mul_comp_f_deriv_eq_integral_retardedInv` |
| [`Papers.«arxiv-2310.06053».ClassicalAndRetardedHelpers`](Papers/arxiv_2310_06053/ClassicalAndRetardedHelpers.lean) | Section 1, Theorems 1.1–1.4 | `gronwall_theorem_1_1`, `bellman_theorem_1_2`, `bellman_theorem_1_2_neg_weight_counterexample`, `pachpatte_theorem_1_3`, `shakoor_theorem_1_4_counterexample`, `retardedPotential` |
| [`Papers.«arxiv-2310.06053».Theorem23`](Papers/arxiv_2310_06053/Theorem23.lean) | Section 2, Theorem 2.3 | `theorem_2_3_direct`, `theorem_2_3_inv`, `theorem_2_3_counterexample` |
| [`Papers.«arxiv-2310.06053».Theorem24`](Papers/arxiv_2310_06053/Theorem24.lean) | Section 2, Theorem 2.4 & Remark 2.1 | `theorem_2_4_direct`, `theorem_2_4_inv`, `theorem_2_4_zeta6Paper_step_counterexample`, `remark_2_1_shakoor_specialization`, `integro_diff_hypotheses_inhabited` |
| [`Papers.«arxiv-2310.06053».NonlinearIntegralHelpers`](Papers/arxiv_2310_06053/NonlinearIntegralHelpers.lean) | Section 2, Theorems 2.5–2.7 shared lemmas | Continuity, monotonicity, differentiation, and `retardedInv` integral transfer helpers |
| [`Papers.«arxiv-2310.06053».Theorem25`](Papers/arxiv_2310_06053/Theorem25.lean) | Section 2, Theorem 2.5 & Remark 2.2 | `theorem_2_5_direct`, `theorem_2_5_inv_sharp`, `theorem_2_5_inv`, `theorem_2_5_counterexample`, `remark_2_2_specializations` |
| [`Papers.«arxiv-2310.06053».Theorem26`](Papers/arxiv_2310_06053/Theorem26.lean) | Section 2, Theorem 2.6 & Remark 2.3 | `theorem_2_6_direct`, `theorem_2_6_inv`, `theorem_2_6_counterexample`, `remark_2_3_specializations` |
| [`Papers.«arxiv-2310.06053».Theorem27`](Papers/arxiv_2310_06053/Theorem27.lean) | Section 2, Theorem 2.7 & Remark 2.4 | `theorem_2_7_direct`, `theorem_2_7_inv`, `theorem_2_7_counterexample`, `remark_2_4_specializations`, `nonlinear_integral_hypotheses_inhabited` |
| [`Papers.«arxiv-2310.06053».Example31`](Papers/arxiv_2310_06053/Example31.lean) | Section 3, Example 3.1 (Eqs. (3.1)–(3.3)) | `example31RHS`, `example31Bound`, `example_3_1_bound_integral_eval`, `example_3_1_hypothesis_violations`, `example_3_1_global_bound` |
| [`Papers.«arxiv-2310.06053».Example32`](Papers/arxiv_2310_06053/Example32.lean) | Section 3, Example 3.2 (Eqs. (3.4)–(3.6), Fig. `im2.jpg`) | `example32RHS`, `example32Bound`, `example_3_2_bound_integral_eval`, `example_3_2_hypothesis_violation`, `example_3_2_global_bound` |
| [`Papers.«arxiv-2310.06053»`](Papers/arxiv_2310_06053/) | Root re-export module | Re-exports all modules in `Papers.«arxiv-2310.06053»` |
