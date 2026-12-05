module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Price, Colm Connaughton,
   "Distinguishing Risk Preferences using Repeated Gambles", arXiv:2308.07054 (v1),
   https://arxiv.org/abs/2308.07054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07054.YeoJohnson
public import Papers.arxiv_2308_07054.RepeatedGambles

/-!
# Counterexamples for Compiled-TeX Statement Discrepancies

Provides compiling, genuine-carrier counterexamples for four statement discrepancies identified in
Price and Connaughton (`arXiv:2308.07054v1`):

1. `erratum_uniform_variance_counterexample`: Section 3.3 (line 318) writes
   `Var(λ_t) = c * σ^2 / 6` for `λ_t ~ Unif(μ - c * σ^2, μ + c * σ^2)`; the exact variance is
   `c^2 * σ^4 / 3`, which differs at `μ = 0`, `σ = 1`, `c = 1` (`1 / 3 ≠ 1 / 6`).
2. `erratum_yeoJohnson_reflection_sign_counterexample`: Appendix B (line 553) writes
   `Ψ_η(x) = Ψ_{-η}(-x)` omitting the leading minus sign of `Ψ_{-η}(-x) = -Ψ_η(x)`, which fails
   at `η = 0`, `x = 1` (`1 ≠ -1`).
3. `erratum_appendixB_deriv_formula_counterexample`: Appendix B (lines 569–570) writes
   `W'(z) = ((1 - γ) * (Ψ_γ(X_t) + z))^((1 - η) / (1 - γ))` instead of
   `(1 + (1 - γ) * (Ψ_γ(X_t) + z))^((γ - η) / (1 - γ))`, which fails at `γ = 1 / 2`, `η = 0`,
   `X = 3`, `z = 0` (`2 ≠ 1`).
4. `erratum_lambda_pq_ordering_counterexample`: Section 3.4 (line 373) claims that for `η_p ≤ η_q`,
   the zero-wealth indifference thresholds satisfy `λ_p ≤ λ_q` and all agents agree outside
   `[λ_p, λ_q]`; for `γ = 0`, `η_p = 0`, `η_q = 1`, and a symmetric `±1` coin flip,
   `λ_q < 0 = λ_p` and the two agents strictly disagree at `λ_t = -1 / 100 < λ_p`.

## Source correspondence
- Section 3.3 (line 318), Section 3.4 (line 373), and Appendix B (lines 553, 569–570) of
  `arXiv:2308.07054v1`.
-/

public section

namespace Papers.arxiv_2308_07054

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### 1. Variance of the Uniform Safe-Payoff Distribution (Section 3.3, Line 318) -/

/-- Counterexample to Section 3.3 (line 318): for `λ_t ~ Unif(μ - c * σ^2, μ + c * σ^2)` with
`μ = 0`, `σ = 1`, and `c = 1 ∈ [0, 1]`, the true variance is `c^2 * σ^4 / 3 = 1 / 3`, not
`c * σ^2 / 6 = 1 / 6`. -/
theorem erratum_uniform_variance_counterexample :
    ProbabilityTheory.variance id (uniformIntervalMeasure (0 - 1 * 1 ^ 2) (0 + 1 * 1 ^ 2)) ≠
      (1 * 1 ^ 2) / 6 := by
  rw [uniformIntervalMeasure_symmetric_variance 0 (by norm_num)]
  norm_num

/-! ### 2. Sign Omission in the Yeo-Johnson Reflection Identity (Appendix B, Line 553) -/

/-- Counterexample to Appendix B (line 553): `Ψ_η(x) = Ψ_{-η}(-x)` fails at `η = 0`, `x = 1`
because `Ψ_0(1) = 1 ≠ -1 = Ψ_{-0}(-1)` (the true identity is `Ψ_{-η}(-x) = -Ψ_η(x)`). -/
theorem erratum_yeoJohnson_reflection_sign_counterexample :
    yeoJohnson 0 1 ≠ yeoJohnson (-0) (-1) := by
  simp only [yeoJohnson_zero_left, neg_zero]
  norm_num

/-! ### 3. Derivative Formula for `W(z)` in Appendix B (Lines 569–570) -/

private lemma yeoJohnson_half_three : yeoJohnson (1 / 2) 3 = 2 := by
  rw [yeoJohnson_nonneg_of_ne_one (by norm_num) (by norm_num)]
  have h4 : ((3 : ℝ) + 1) ^ (1 - (1 / 2 : ℝ)) = 2 := by
    have h1 : (3 : ℝ) + 1 = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4]
  norm_num

private lemma deriv_yjStep_half_three_zero : deriv (yjStep (1 / 2) 3) 0 = 2 := by
  have hev : yjStep (1 / 2) 3 =ᶠ[𝓝 (0 : ℝ)] fun w ↦ (2 + (1 / 2) * w) ^ (2 : ℕ) - 1 := by
    filter_upwards [eventually_gt_nhds (by norm_num : (-2 : ℝ) < 0)] with w hw
    rw [yjStep_def, yeoJohnson_half_three, yeoJohnsonInv_def]
    have hpos : 0 ≤ 2 + w := by linarith
    simp only [hpos, ↓reduceIte, show (1 / 2 : ℝ) ≠ 1 by norm_num]
    have hbase : 1 + (1 - (1 / 2 : ℝ)) * (2 + w) = 2 + (1 / 2) * w := by ring
    have hexp : (1 : ℝ) / (1 - 1 / 2) = (2 : ℕ) := by norm_num
    rw [hbase, hexp, Real.rpow_natCast]
  have hd_lin : HasDerivAt (fun w : ℝ ↦ 2 + (1 / 2) * w) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).const_add 2
  have hd_poly : HasDerivAt (fun w : ℝ ↦ (2 + (1 / 2) * w) ^ (2 : ℕ) - 1)
      ((2 : ℕ) * (2 + (1 / 2) * (0 : ℝ)) ^ (2 - 1) * (1 / 2)) 0 :=
    (hd_lin.pow 2).sub_const 1
  have hd_step : HasDerivAt (yjStep (1 / 2) 3) 2 0 := by
    convert hd_poly.congr_of_eventuallyEq hev using 1
    norm_num
  exact hd_step.deriv

/-- Counterexample to Appendix B (lines 569–570): for `γ = 1 / 2 ∈ [0, 1)`, `η = 0`, `X = 3 > 0`,
and `z = 0`, the true derivative `W'(0)` equals `(3 + 1)^(1 / 2) = 2`, whereas the paper's formula
`((1 - γ) * (Ψ_γ(X) + z))^((1 - η) / (1 - γ))` evaluates to `((1 / 2) * 2)^2 = 1`. -/
theorem erratum_appendixB_deriv_formula_counterexample :
    deriv (fun w ↦ yeoJohnson 0 (yjStep (1 / 2) 3 w)) 0 ≠
      ((1 - (1 / 2 : ℝ)) * (yeoJohnson (1 / 2) 3 + 0)) ^ ((1 - (0 : ℝ)) / (1 - (1 / 2 : ℝ))) := by
  have hfun : (fun w ↦ yeoJohnson 0 (yjStep (1 / 2) 3 w)) = yjStep (1 / 2) 3 := by
    ext w
    exact yeoJohnson_zero_left _
  rw [hfun, deriv_yjStep_half_three_zero, yeoJohnson_half_three]
  norm_num

/-! ### 4. Ordering of Zero-Wealth Indifference Thresholds `[λ_p, λ_q]` (Section 3.4, Line 373) -/

private lemma isProbabilityMeasure_uniformBool :
    IsProbabilityMeasure ((1 / 2 : ENNReal) • (Measure.count : Measure Bool)) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.count_univ]
  simp [Fintype.card_bool, ENNReal.inv_mul_cancel]

private lemma integral_uniformBool (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂((1 / 2 : ENNReal) • (Measure.count : Measure Bool)) =
      (1 / 2) * (f true + f false) := by
  have : IsFiniteMeasure (Measure.count : Measure Bool) := ⟨by rw [Measure.count_univ]; simp⟩
  rw [integral_smul_measure, integral_fintype .of_finite]
  simp [Measure.real]

/-- Counterexample to Section 3.4 (line 373): on `Ω = Bool` with uniform probability measure `P`,
additive dynamics `γ = 0`, risk preferences `η_p = 0 ≤ 1 = η_q`, and zero-mean symmetric payoff
`payoff b = if b then 1 else -1`, the zero-wealth indifference thresholds satisfy `λ_q < 0 = λ_p`,
so `[λ_p, λ_q]` is empty and at `λ_t = -1 / 100 < λ_p` the `η_q = 1` agent strictly prefers the
safe option while the `η_p = 0` agent strictly prefers the risky option. -/
theorem erratum_lambda_pq_ordering_counterexample :
    let P : Measure Bool := (1 / 2 : ENNReal) • Measure.count
    let payoff : Bool → ℝ := fun b ↦ if b then 1 else -1
    let lamP : ℝ :=
      yeoJohnson 0 (yeoJohnsonInv 0 (∫ b, yeoJohnson 0 (yjStep 0 0 (payoff b)) ∂P)) -
        yeoJohnson 0 0
    let lamQ : ℝ :=
      yeoJohnson 0 (yeoJohnsonInv 1 (∫ b, yeoJohnson 1 (yjStep 0 0 (payoff b)) ∂P)) -
        yeoJohnson 0 0
    IsProbabilityMeasure P ∧
      (∫ b, payoff b ∂P = 0) ∧
      lamP = 0 ∧
      lamQ < 0 ∧
      lamQ < lamP ∧
      (-1 / 100 : ℝ) < lamP ∧
      prefersSafe P 0 1 0 (-1 / 100) payoff ∧
      prefersRisky P 0 0 0 (-1 / 100) payoff := by
  dsimp only
  have hP : IsProbabilityMeasure ((1 / 2 : ENNReal) • (Measure.count : Measure Bool)) :=
    isProbabilityMeasure_uniformBool
  let payoff : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmean : ∫ b, payoff b ∂((1 / 2 : ENNReal) • (Measure.count : Measure Bool)) = 0 := by
    rw [integral_uniformBool]
    simp [payoff]
  have hlamP :
      yeoJohnson 0 (yeoJohnsonInv 0
        (∫ b, yeoJohnson 0 (yjStep 0 0 (payoff b)) ∂((1 / 2 : ENNReal) • Measure.count))) -
        yeoJohnson 0 0 = 0 := by
    simp [payoff]
  have hyj1_true : yeoJohnson 1 1 = Real.log 2 := by
    rw [yeoJohnson_nonneg_one (by norm_num)]
    norm_num
  have hyj1_false : yeoJohnson 1 (-1) = -3 / 2 := by
    rw [yeoJohnson_neg_of_ne_neg_one (by norm_num) (by norm_num)]
    norm_num
  have hint_q :
      ∫ b, yeoJohnson 1 (yjStep 0 0 (payoff b)) ∂((1 / 2 : ENNReal) • Measure.count) =
        (Real.log 2 - 3 / 2) / 2 := by
    rw [integral_uniformBool]
    simp only [yjStep_zero, zero_add, payoff, ↓reduceIte, Bool.false_eq_true, hyj1_true, hyj1_false]
    ring
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have huq_neg :
      ∫ b, yeoJohnson 1 (yjStep 0 0 (payoff b)) ∂((1 / 2 : ENNReal) • Measure.count) < 0 := by
    rw [hint_q]
    linarith
  have hlamQ :
      yeoJohnson 0 (yeoJohnsonInv 1
        (∫ b, yeoJohnson 1 (yjStep 0 0 (payoff b)) ∂((1 / 2 : ENNReal) • Measure.count))) -
        yeoJohnson 0 0 < 0 := by
    simp only [yeoJohnson_zero_left, yeoJohnson_zero_right, sub_zero]
    rw [yeoJohnsonInv_def]
    simp only [not_le.mpr huq_neg, ↓reduceIte, show (1 : ℝ) ≠ -1 by norm_num]
    have hbase : 1 < 1 - (1 + (1 : ℝ)) *
        ∫ b, yeoJohnson 1 (yjStep 0 0 (payoff b)) ∂((1 / 2 : ENNReal) • Measure.count) := by
      linarith
    have hrpow : 1 < (1 - (1 + (1 : ℝ)) *
        ∫ b, yeoJohnson 1 (yjStep 0 0 (payoff b)) ∂((1 / 2 : ENNReal) • Measure.count)) ^
          ((1 : ℝ) / (1 + 1)) :=
      Real.one_lt_rpow hbase (by norm_num)
    linarith
  have hsafe_q :
      prefersSafe ((1 / 2 : ENNReal) • Measure.count) 0 1 0 (-1 / 100) payoff := by
    rw [prefersSafe_def, riskyExpectedUtilityChange_def, safeUtilityChange_def,
      integral_uniformBool]
    simp only [yjStep_zero, zero_add, yeoJohnson_zero_right, sub_zero, payoff, ↓reduceIte,
      Bool.false_eq_true, hyj1_true, hyj1_false]
    rw [yeoJohnson_neg_of_ne_neg_one (by norm_num) (by norm_num)]
    norm_num at *
    linarith
  have hrisky_p :
      prefersRisky ((1 / 2 : ENNReal) • Measure.count) 0 0 0 (-1 / 100) payoff := by
    rw [prefersRisky_self_iff (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1), hmean]
    norm_num
  exact ⟨hP, hmean, hlamP, hlamQ, by linarith [hlamP, hlamQ], by linarith [hlamP],
    hsafe_q, hrisky_p⟩

end Papers.arxiv_2308_07054
