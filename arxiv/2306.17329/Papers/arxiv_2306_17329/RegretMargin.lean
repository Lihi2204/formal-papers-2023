module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2306_17329.EstimationFinite

/-!
# Margin Condition, Theorem 5 Expected Regret, and Remark 4 Rate Analysis

Formalizes Assumption $(\mathcal{A}_6)$, tie-breaking-free two-arm pointwise margin bounds, Theorem
5 (`\label{theorem: finite_dim_with_Margin_condition}`, Section 7.5 `\label{proof: thm6}`), and
Remark 4 rate balancing from Arya and Sriperumbudur,
*Kernel $\epsilon$-Greedy for Multi-Armed Bandits with Covariates*, under standard Lean axioms.

## Source correspondence
* Assumption $(\mathcal{A}_6)$: `HasMarginCondition`,
  `hasMarginCondition_def`, `HasMarginCondition.c_pos`, `HasMarginCondition.measureReal_le`,
  `abs_sub_apply_eq_abs_inner_rkhsFeature`.
* Section 7.5: `signMismatchInd`, `instantaneousRegret_two_arm_le_abs_diff`,
  `instantaneousRegret_two_arm_le_rpow_of_margin`, `marginRegretConstA`,
  `theorem5_finite_rkhs_margin_expected_regret`,
  `theorem5_finite_rkhs_margin_expected_regret_of_one_le_kappa`.
* Remark 4: `marginRateExp1`–`marginOptimalZeta`,
  `counterexample_remark4_zeta_ge_one_of_three_sevenths_le`, `remark4_repaired_valid_beta_iff`,
  `remark4_repaired_balanced_exponents`, `counterexample_margin_exploration_prob_ne_half`.

## Formalization notes
1. **Remark 4 $\beta$-interval (line 791):** $\zeta = (3\beta - 1)/(2 - 4\beta) < 1 \iff
   \beta < 3/7$ (for $\beta < 1/2$); $\beta \in [3/7, 1/2)$ gives $\zeta \ge 1$. Valid regime:
   $[1/3, 3/7)$.
2. **Exploration probability (`\label{eq: RT1_margin}`, line 2185):** For $L = 2$, $P(\hat{a}_s \ne
   A_s \mid \mathcal{F}_{s-1}, X_s) = \epsilon_s$, not $\epsilon_s / 2$.
3. **Sharp $\sqrt{\kappa}$ / $2^\zeta$ factors & unused $\delta$:** Reproducing gives $|f(x)| \le
   \sqrt{\kappa}\|f\|_{\mathcal{H}}$ and $(a + b)^{1+\zeta} \le 2^\zeta(a^{1+\zeta} + b^{1+\zeta})$;
   Theorem 5 follows directly from `IsEpsGreedyMABCFiltration` without the unused $\delta$-bound.
-/

public section

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory ContinuousLinearMap
  InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct NNReal

namespace Papers.arxiv_2306_17329

/-! ### 1. Margin condition $(\mathcal{A}_6)$ and tie-breaking-free pointwise bounds -/

section MarginConditionAndPointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {X : Type*} [RKHS ℝ H X ℝ]

/-- **Assumption $(\mathcal{A}_6)$: Margin Condition.** -/
def HasMarginCondition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X_cov : Ω → X)
    (f₀ f₁ : H) (C : ℝ) : Prop :=
  0 < C ∧ ∀ {l : ℝ}, 0 < l → μ.real {ω | 0 < |⟪f₁ - f₀, rkhsFeature H (X_cov ω)⟫_ℝ| ∧
    |⟪f₁ - f₀, rkhsFeature H (X_cov ω)⟫_ℝ| ≤ l} ≤ C * l

theorem hasMarginCondition_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X_cov : Ω → X)
    (f₀ f₁ : H) (C : ℝ) :
    HasMarginCondition μ X_cov f₀ f₁ C ↔ 0 < C ∧ ∀ {l : ℝ}, 0 < l →
      μ.real {ω | 0 < |⟪f₁ - f₀, rkhsFeature H (X_cov ω)⟫_ℝ| ∧
        |⟪f₁ - f₀, rkhsFeature H (X_cov ω)⟫_ℝ| ≤ l} ≤ C * l := Iff.rfl

theorem HasMarginCondition.c_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X_cov : Ω → X} {f₀ f₁ : H} {C : ℝ} (h : HasMarginCondition μ X_cov f₀ f₁ C) : 0 < C := h.1

theorem HasMarginCondition.measureReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X_cov : Ω → X} {f₀ f₁ : H} {C : ℝ} (h : HasMarginCondition μ X_cov f₀ f₁ C) {l : ℝ}
    (hl : 0 < l) : μ.real {ω | 0 < |⟪f₁ - f₀, rkhsFeature H (X_cov ω)⟫_ℝ| ∧
      |⟪f₁ - f₀, rkhsFeature H (X_cov ω)⟫_ℝ| ≤ l} ≤ C * l := h.2 hl

/-- Reproducing-property form: $|(f_1 - f_0)(x)| = |\langle f_1 - f_0, k(\cdot, x)
\rangle_{\mathcal{H}}|$. -/
theorem abs_sub_apply_eq_abs_inner_rkhsFeature (f₀ f₁ : H) (x : X) :
    |(f₁ - f₀) x| = |⟪f₁ - f₀, rkhsFeature H x⟫_ℝ| := by rw [inner_rkhsFeature]

/-- Sign-mismatch indicator $(I\{\hat{y} \ge 0\} - I\{y \ge 0\}) I\{y \ne 0\}$ from Section 7.5. -/
noncomputable def signMismatchInd (yHat y : ℝ) : ℝ :=
  ((if 0 ≤ yHat then (1 : ℝ) else 0) - (if 0 ≤ y then (1 : ℝ) else 0)) *
    (if y ≠ 0 then (1 : ℝ) else 0)

theorem signMismatchInd_def (yHat y : ℝ) : signMismatchInd yHat y =
    ((if 0 ≤ yHat then (1 : ℝ) else 0) - (if 0 ≤ y then (1 : ℝ) else 0)) *
      (if y ≠ 0 then (1 : ℝ) else 0) := by rfl

theorem nonneg_neg_signMismatchInd_mul (yHat y : ℝ) : 0 ≤ -(signMismatchInd yHat y * y) := by
  rw [signMismatchInd_def]; by_cases h1 : 0 ≤ yHat <;> by_cases h2 : 0 ≤ y <;>
    by_cases h3 : y = 0 <;> simp only [h1, h2, h3, ne_eq, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false] <;> linarith

theorem nonneg_signMismatchInd_mul_hat (yHat y : ℝ) : 0 ≤ signMismatchInd yHat y * yHat := by
  rw [signMismatchInd_def]; by_cases h1 : 0 ≤ yHat <;> by_cases h2 : 0 ≤ y <;>
    by_cases h3 : y = 0 <;> simp only [h1, h2, h3, ne_eq, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false] <;> linarith

theorem neg_signMismatchInd_mul_le_sub (yHat y : ℝ) :
    -(signMismatchInd yHat y * y) ≤ signMismatchInd yHat y * (yHat - y) := by
  have h := nonneg_signMismatchInd_mul_hat yHat y; linarith

theorem signMismatchInd_mul_sub_le_abs (yHat y : ℝ) :
    signMismatchInd yHat y * (yHat - y) ≤ |yHat - y| := by
  have hpos := le_abs_self (yHat - y); have hneg := neg_le_abs (yHat - y)
  rw [signMismatchInd_def]; by_cases h1 : 0 ≤ yHat <;> by_cases h2 : 0 ≤ y <;>
    by_cases h3 : y = 0 <;> simp only [h1, h2, h3, ne_eq, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, mul_zero, zero_mul] <;> first | positivity | linarith

theorem abs_le_abs_sub_of_signMismatchInd_ne_zero {yHat y : ℝ} (h : signMismatchInd yHat y ≠ 0) :
    |y| ≤ |yHat - y| := by
  rw [signMismatchInd_def] at h; by_cases h1 : 0 ≤ yHat <;> by_cases h2 : 0 ≤ y <;>
    by_cases h3 : y = 0 <;> simp only [h1, h2, h3, ne_eq, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false] at h <;> try (exfalso; apply h; norm_num; done)
  · push Not at h2; rw [abs_of_neg h2, abs_of_pos (by linarith)]; linarith
  · push Not at h1; rw [abs_of_pos (lt_of_le_of_ne h2 (Ne.symm h3)), abs_of_neg (by linarith)]
    linarith

private theorem le_rpow_mul_rpow_of_le {a d m ζ : ℝ} (hm : 0 < m) (hζ : 0 ≤ ζ)
    (h1 : a ≤ d) (h2 : m ≤ d) : a ≤ m ^ (-ζ) * d ^ (1 + ζ) := by
  have hd : 0 < d := hm.trans_le h2
  have hpow : 1 ≤ m ^ (-ζ) * d ^ ζ := calc
    (1 : ℝ) = (d / d) ^ ζ := by rw [div_self hd.ne', Real.one_rpow]
    _ ≤ (d / m) ^ ζ := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hd.le hm h2) hζ
    _ = m ^ (-ζ) * d ^ ζ := by
        rw [div_eq_mul_inv, Real.mul_rpow hd.le (inv_nonneg.mpr hm.le), Real.inv_rpow hm.le,
          ← Real.rpow_neg hm.le, mul_comm]
  calc a ≤ 1 * d := by rwa [one_mul]
    _ ≤ (m ^ (-ζ) * d ^ ζ) * d := mul_le_mul_of_nonneg_right hpow hd.le
    _ = m ^ (-ζ) * (d ^ ζ * d ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
    _ = m ^ (-ζ) * d ^ (1 + ζ) := by rw [← Real.rpow_add hd, add_comm]

theorem signMismatchInd_mul_sub_le_rpow_of_margin {yHat y m ζ : ℝ} (hm : 0 < m)
    (hy : m ≤ |y|) (hζ : 0 ≤ ζ) :
    signMismatchInd yHat y * (yHat - y) ≤ m ^ (-ζ) * |yHat - y| ^ (1 + ζ) := by
  by_cases h0 : signMismatchInd yHat y = 0
  · rw [h0, zero_mul]; positivity
  · exact le_rpow_mul_rpow_of_le hm hζ (signMismatchInd_mul_sub_le_abs yHat y)
      (hy.trans (abs_le_abs_sub_of_signMismatchInd_ne_zero h0))

private theorem two_arm_abs_le_abs_diff {H' X' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [RKHS ℝ H' X' ℝ] (f₀ f₁ fHat₀ fHat₁ : H') (x : X')
    {aStar A : Fin 2} (hne : aStar ≠ A) (haStar : IsOptimalArm ![f₀, f₁] x aStar)
    (hGreedy : ∀ a : Fin 2, ![fHat₀, fHat₁] a x ≤ ![fHat₀, fHat₁] A x) :
    |(f₁ - f₀) x| ≤ |(fHat₁ - fHat₀) x - (f₁ - f₀) x| := by
  rw [isOptimalArm_iff] at haStar
  have hfg : ∀ u v : H', (u - v) x = u x - v x := fun u v ↦ by rw [RKHS.coe_sub, Pi.sub_apply]
  simp_rw [hfg]; rcases eq_or_ne aStar 0 with rfl | _ <;> rcases eq_or_ne A 0 with rfl | _
  · exact absurd rfl hne
  · have hA : A = 1 := Fin.ext (by omega); subst hA
    have hf : f₁ x ≤ f₀ x := haStar 1; have hfh : fHat₀ x ≤ fHat₁ x := hGreedy 0
    rw [abs_of_nonpos (sub_nonpos.mpr hf)]
    exact (by linarith : -(f₁ x - f₀ x) ≤ _).trans (le_abs_self _)
  · have ha : aStar = 1 := Fin.ext (by omega); subst ha
    have hf : f₀ x ≤ f₁ x := haStar 0; have hfh : fHat₁ x ≤ fHat₀ x := hGreedy 1
    rw [abs_of_nonneg (sub_nonneg.mpr hf)]
    exact (by linarith : f₁ x - f₀ x ≤ -_).trans (neg_le_abs _)
  · exact absurd (Fin.ext (by omega)) hne

omit [CompleteSpace H] in
/-- **Tie-breaking-free two-arm pointwise estimation regret bound.** -/
theorem instantaneousRegret_two_arm_le_abs_diff (f₀ f₁ fHat₀ fHat₁ : H) (x : X)
    {aStar A : Fin 2} (haStar : IsOptimalArm ![f₀, f₁] x aStar)
    (hGreedy : ∀ a : Fin 2, ![fHat₀, fHat₁] a x ≤ ![fHat₀, fHat₁] A x) :
    instantaneousRegret ![f₀, f₁] x aStar A ≤ |(fHat₁ - fHat₀) x - (f₁ - f₀) x| := by
  by_cases hEq : aStar = A
  · subst hEq; rw [instantaneousRegret_self]; exact abs_nonneg _
  · have hreg : instantaneousRegret ![f₀, f₁] x aStar A = |(f₁ - f₀) x| := by
      rw [isOptimalArm_iff] at haStar; rw [instantaneousRegret_def, RKHS.coe_sub, Pi.sub_apply]
      rcases eq_or_ne aStar 0 with rfl | _ <;> rcases eq_or_ne A 0 with rfl | _
      · exact absurd rfl hEq
      · have hA : A = 1 := Fin.ext (by omega); subst hA
        have hf : f₁ x ≤ f₀ x := haStar 1
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [abs_of_nonpos (sub_nonpos.mpr hf)]; ring
      · have ha : aStar = 1 := Fin.ext (by omega); subst ha
        have hf : f₀ x ≤ f₁ x := haStar 0
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val_zero]
        rw [abs_of_nonneg (sub_nonneg.mpr hf)]
      · exact absurd (Fin.ext (by omega)) hEq
    rw [hreg]; exact two_arm_abs_le_abs_diff f₀ f₁ fHat₀ fHat₁ x hEq haStar hGreedy

omit [CompleteSpace H] in
/-- **Tie-breaking-free two-arm pointwise large-margin power bound.** -/
theorem instantaneousRegret_two_arm_le_rpow_of_margin (f₀ f₁ fHat₀ fHat₁ : H) (x : X)
    {aStar A : Fin 2} (haStar : IsOptimalArm ![f₀, f₁] x aStar)
    (hGreedy : ∀ a : Fin 2, ![fHat₀, fHat₁] a x ≤ ![fHat₀, fHat₁] A x)
    {m ζ : ℝ} (hm : 0 < m) (hζ : 0 ≤ ζ) (hy : m ≤ |(f₁ - f₀) x|) :
    instantaneousRegret ![f₀, f₁] x aStar A ≤
      m ^ (-ζ) * |(fHat₁ - fHat₀) x - (f₁ - f₀) x| ^ (1 + ζ) := by
  by_cases hEq : aStar = A
  · subst hEq; rw [instantaneousRegret_self]; positivity
  · exact le_rpow_mul_rpow_of_le hm hζ
      (instantaneousRegret_two_arm_le_abs_diff f₀ f₁ fHat₀ fHat₁ x haStar hGreedy)
      (hy.trans (two_arm_abs_le_abs_diff f₀ f₁ fHat₀ fHat₁ x hEq haStar hGreedy))

/-- Margin expected-regret constant in its sharp $\sqrt{\kappa}$ form. -/
noncomputable def marginRegretConstA (ζ κ C0tilde C Cstartilde : ℝ) : ℝ :=
  4 * max (C * Real.sqrt κ * finiteExpectationConstB C0tilde Cstartilde 0)
    ((Real.sqrt κ) ^ (1 + ζ) * finiteExpectationConstB C0tilde Cstartilde ζ)
theorem marginRegretConstA_def (ζ κ C0tilde C Cstartilde : ℝ) :
    marginRegretConstA ζ κ C0tilde C Cstartilde =
      4 * max (C * Real.sqrt κ * finiteExpectationConstB C0tilde Cstartilde 0)
        ((Real.sqrt κ) ^ (1 + ζ) * finiteExpectationConstB C0tilde Cstartilde ζ) := by rfl

/-- Margin expected-regret constant in its $\kappa \ge 1$ paper form. -/
noncomputable def marginRegretConstAKappa (ζ κ C0tilde C Cstartilde : ℝ) : ℝ :=
  4 * max (C * κ * finiteExpectationConstB C0tilde Cstartilde 0)
    (κ ^ (1 + ζ) * finiteExpectationConstB C0tilde Cstartilde ζ)
theorem marginRegretConstAKappa_def (ζ κ C0tilde C Cstartilde : ℝ) :
    marginRegretConstAKappa ζ κ C0tilde C Cstartilde =
      4 * max (C * κ * finiteExpectationConstB C0tilde Cstartilde 0)
        (κ ^ (1 + ζ) * finiteExpectationConstB C0tilde Cstartilde ζ) := by rfl

theorem marginRegretConstA_le_marginRegretConstAKappa {ζ κ C0tilde C Cstartilde : ℝ}
    (hκ1 : 1 ≤ κ) (hC : 0 ≤ C) (hC0 : 0 ≤ C0tilde) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    marginRegretConstA ζ κ C0tilde C Cstartilde ≤
      marginRegretConstAKappa ζ κ C0tilde C Cstartilde := by
  have hsqrt_le : Real.sqrt κ ≤ κ := by
    have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt (zero_le_one.trans hκ1)
    have h1 : 1 ≤ Real.sqrt κ := by simpa using Real.sqrt_le_sqrt hκ1
    nlinarith
  have hB_nn : ∀ r : ℝ, r < 1 → 0 ≤ finiteExpectationConstB C0tilde Cstartilde r := fun r hr ↦ by
    rw [finiteExpectationConstB_def]
    exact mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hr).le)
      (Real.rpow_nonneg (mul_nonneg (by norm_num) (hC0.trans (le_max_left _ _))) _)
  rw [marginRegretConstA_def, marginRegretConstAKappa_def]
  exact mul_le_mul_of_nonneg_left (max_le_max
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC) (hB_nn 0 zero_lt_one))
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Real.sqrt_nonneg κ) hsqrt_le (by linarith))
      (hB_nn ζ hζ1))) (by norm_num)

end MarginConditionAndPointwise

/-! ### 2. Callback-free Theorem 5 directly from `IsEpsGreedyMABCFiltration` -/

section Theorem5MarginExpectedRegret

private theorem rpow_add_le_two_rpow_mul_add {a b ζ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ) :
    (a + b) ^ (1 + ζ) ≤ 2 ^ ζ * (a ^ (1 + ζ) + b ^ (1 + ζ)) := by
  have hconv := (convexOn_rpow (by linarith : (1 : ℝ) ≤ 1 + ζ)).2 (Set.mem_Ici.mpr ha)
    (Set.mem_Ici.mpr hb) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2 : (0 : ℝ) < 2 ^ (1 + ζ) := Real.rpow_pos_of_pos zero_lt_two _
  have hm := mul_le_mul_of_nonneg_left hconv h2.le
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two, mul_div_cancel₀ _ h2.ne'] at hm
  refine hm.trans_eq ?_; rw [mul_add, ← mul_assoc, ← mul_assoc,
    show (2 : ℝ) ^ (1 + ζ) * (1 / 2) = 2 ^ ζ by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add zero_lt_two]; ring_nf]; ring

private theorem finiteExpectationConstB_nonneg {C0 Cstar ζ : ℝ} (hC0 : 0 ≤ C0) (hζ1 : ζ < 1) :
    0 ≤ finiteExpectationConstB C0 Cstar ζ := by
  rw [finiteExpectationConstB_def]; exact mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hζ1).le)
    (Real.rpow_nonneg (mul_nonneg (by norm_num) (hC0.trans (le_max_left _ _))) _)

private theorem finiteExpectationConstB_mono_arm {C0 Ci Cstar ζ : ℝ} (hC0 : 0 ≤ C0)
    (hCi : Ci ≤ Cstar) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    finiteExpectationConstB C0 Ci ζ ≤ finiteExpectationConstB C0 Cstar ζ := by
  rw [finiteExpectationConstB_def, finiteExpectationConstB_def]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (by norm_num) (hC0.trans
    (le_max_left _ _))) (mul_le_mul_of_nonneg_left (max_le_max le_rfl hCi) (by norm_num))
    (by linarith)) (div_nonneg (by norm_num) (sub_pos.mpr hζ1).le)

private theorem fin2_vec_eta {H : Type*} (f : Fin 2 → H) : ![f 0, f 1] = f := by
  ext a; fin_cases a <;> rfl

private theorem norm_sub_le_fin2_diff {H : Type*} [NormedAddCommGroup H] (f : Fin 2 → H)
    (a b : Fin 2) : ‖f a - f b‖ ≤ ‖f 1 - f 0‖ := by
  fin_cases a <;> fin_cases b <;> simp [norm_sub_rev]

private theorem instantaneousRegret_fin2_le {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    (f : Fin 2 → H) (x : X) (aStar a : Fin 2) :
    instantaneousRegret f x aStar a ≤ Real.sqrt κ * ‖f 1 - f 0‖ :=
  (hκ.instantaneousRegret_le f x aStar a).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le_fin2_diff f aStar a) (Real.sqrt_nonneg κ))

private theorem eq_max_of_isOptimalArm_fin2 {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {f : Fin 2 → H} {x : X} {aStar : Fin 2}
    (ha : IsOptimalArm f x aStar) : f aStar x = max (f 0 x) (f 1 x) := by
  rw [isOptimalArm_iff] at ha; refine le_antisymm ?_ (max_le (ha 0) (ha 1))
  rcases eq_or_ne aStar 0 with rfl | _
  · exact le_max_left _ _
  · rw [show aStar = 1 from Fin.ext (by omega)]; exact le_max_right _ _

private theorem integrable_instantaneousRegret_fin2 {Ω X H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    (hFeat : ∀ f : H, Measurable (fun x : X ↦ f x)) (fVec : Fin 2 → H) {X_s : Ω → X}
    (hX : Measurable X_s) (aStar : Ω → Fin 2) (haStar : ∀ ω, IsOptimalArm fVec (X_s ω) (aStar ω))
    {a : Ω → Fin 2} (ha : Measurable a) :
    Integrable (fun ω ↦ instantaneousRegret fVec (X_s ω) (aStar ω) (a ω)) μ := by
  have heq : (fun ω ↦ instantaneousRegret fVec (X_s ω) (aStar ω) (a ω)) = fun ω ↦
      max (fVec 0 (X_s ω)) (fVec 1 (X_s ω)) -
        if a ω = 0 then fVec 0 (X_s ω) else fVec 1 (X_s ω) := by
    ext ω; rw [instantaneousRegret_def, eq_max_of_isOptimalArm_fin2 (haStar ω)]
    by_cases h : a ω = 0
    · simp [h]
    · have h1 : a ω = 1 := Fin.ext (by omega); simp [h1]
  have hm : Measurable (fun ω ↦ instantaneousRegret fVec (X_s ω) (aStar ω) (a ω)) := by
    rw [heq]; exact (((hFeat (fVec 0)).comp hX).max ((hFeat (fVec 1)).comp hX)).sub
      (Measurable.ite (ha (MeasurableSet.singleton 0)) ((hFeat (fVec 0)).comp hX)
        ((hFeat (fVec 1)).comp hX))
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt κ * ‖fVec 1 - fVec 0‖)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (instantaneousRegret_nonneg_of_isOptimalArm (haStar ω) (a ω))]
  exact instantaneousRegret_fin2_le hκ fVec (X_s ω) (aStar ω) (a ω)

private theorem coercivityEstError_sum_rpow_le {Ω X H : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] [FiniteDimensional ℝ H] {T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X} {A aHat : Fin T → Ω → Fin 2}
    {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H} {σSq κ η : ℝ}
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η) (fVec : Fin 2 → H)
    {k : ℕ} (hk : 0 < k) (hk_le : k ≤ T) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ ω, coercivityEstError hk_le X_cov A aHat ε e SigmaCov fVec 0 ω ^ (1 + r) +
        coercivityEstError hk_le X_cov A aHat ε e SigmaCov fVec 1 ω ^ (1 + r) ∂μ) ≤
      2 * finiteExpectationConstB (finiteEstConstZero 2 (Module.finrank ℝ H) σSq η)
          (max (finiteEstConstArm (fVec 0) η) (finiteEstConstArm (fVec 1) η)) r *
        ((1 / (k : ℝ) ^ 2) * ∑ j : Fin k, 1 / ε (Fin.castLE hk_le j)) ^ ((1 + r) / 2) := by
  have hC0 := finiteEstConstZero_nonneg 2 (Module.finrank ℝ H) σSq η
  have hsum_nn : 0 ≤ (1 / (k : ℝ) ^ 2) * ∑ j : Fin k, 1 / ε (Fin.castLE hk_le j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (hFilt.eps_pos _).le)
  have hterm : ∀ i : Fin 2,
      (∫ ω, coercivityEstError hk_le X_cov A aHat ε e SigmaCov fVec i ω ^ (1 + r) ∂μ) ≤
        finiteExpectationConstB (finiteEstConstZero 2 (Module.finrank ℝ H) σSq η)
            (max (finiteEstConstArm (fVec 0) η) (finiteEstConstArm (fVec 1) η)) r *
          ((1 / (k : ℝ) ^ 2) * ∑ j : Fin k, 1 / ε (Fin.castLE hk_le j)) ^ ((1 + r) / 2) :=
    fun i ↦ (integral_rpow_coercivityEstError_le_tail hFilt hκ hSigma fVec i hk hk_le hr0
      hr1).trans (mul_le_mul_of_nonneg_right (finiteExpectationConstB_mono_arm hC0
        (by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]) hr0 hr1)
        (Real.rpow_nonneg hsum_nn _))
  rw [integral_add (integrable_rpow_coercivityEstError hFilt hκ hSigma fVec 0 hk hk_le hr0 hr1.le)
    (integrable_rpow_coercivityEstError hFilt hκ hSigma fVec 1 hk hk_le hr0 hr1.le)]
  exact (add_le_add (hterm 0) (hterm 1)).trans_eq (by ring)

private theorem integral_post_step_margin_le {Ω X H : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] [FiniteDimensional ℝ H] {T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X} {A aHat : Fin T → Ω → Fin 2}
    {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H} {σSq : ℝ}
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η C : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin 2 → H) (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (s : Fin T) (hs : t₀ ≤ (s : ℕ))
    (hMargin_s : HasMarginCondition μ (X_cov s) (fVec 0) (fVec 1) C)
    (aStar : Ω → Fin 2) (haStar : ∀ ω, IsOptimalArm fVec (X_cov s ω) (aStar ω))
    (hGreedy_s : ∀ ω (a : Fin 2),
      ipwkrEstimator H (fun r ↦ X_cov (Fin.castLE s.isLt.le r) ω)
        (fun r ↦ ipwWeight (epsGreedyPropensity 2 (ε (Fin.castLE s.isLt.le r))
          (A (Fin.castLE s.isLt.le r) ω)) (aHat (Fin.castLE s.isLt.le r) ω) a)
        (fun r ↦ banditReward fVec (X_cov (Fin.castLE s.isLt.le r) ω)
          (aHat (Fin.castLE s.isLt.le r) ω) (e (Fin.castLE s.isLt.le r) ω))
        (regParamFinite (prefixFin s.isLt.le ε)) (X_cov s ω) ≤
      ipwkrEstimator H (fun r ↦ X_cov (Fin.castLE s.isLt.le r) ω)
        (fun r ↦ ipwWeight (epsGreedyPropensity 2 (ε (Fin.castLE s.isLt.le r))
          (A (Fin.castLE s.isLt.le r) ω)) (aHat (Fin.castLE s.isLt.le r) ω) (A s ω))
        (fun r ↦ banditReward fVec (X_cov (Fin.castLE s.isLt.le r) ω)
          (aHat (Fin.castLE s.isLt.le r) ω) (e (Fin.castLE s.isLt.le r) ω))
        (regParamFinite (prefixFin s.isLt.le ε)) (X_cov s ω))
    (θ : ℝ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    (∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar ω) (A s ω) ∂μ) ≤
      8 * Real.sqrt κ * ‖fVec 1 - fVec 0‖ * ((Module.finrank ℝ H : ℝ) * κ / η) *
        ((1 / ((s : ℕ) : ℝ) ^ 2) * ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) +
      marginRegretConstA ζ κ (finiteEstConstZero 2 (Module.finrank ℝ H) σSq η) C
          (max (finiteEstConstArm (fVec 0) η) (finiteEstConstArm (fVec 1) η)) *
        ((T : ℝ) ^ (-θ) * ((1 / ((s : ℕ) : ℝ) ^ 2) *
            ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) ^ (1 / (2 : ℝ)) +
          (T : ℝ) ^ (θ * ζ) * ((1 / ((s : ℕ) : ℝ) ^ 2) *
            ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) ^ ((1 + ζ) / 2)) := by
  set k : ℕ := (s : ℕ); have hk : 0 < k := lt_of_lt_of_le ht₀ hs
  have hk_le : k ≤ T := s.isLt.le; have hT : 0 < T := lt_of_lt_of_le hk hk_le
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hm_pos : 0 < (T : ℝ) ^ (-θ) := Real.rpow_pos_of_pos hT_pos (-θ)
  set lam := regParamFinite (prefixFin hk_le ε)
  have hlam : 0 < lam := regParamFinite_pos hk fun r ↦ by
    rw [prefixFin_apply]; exact hFilt.eps_pos _
  set avgEps : ℝ := (1 / (k : ℝ) ^ 2) * ∑ r : Fin k, 1 / ε (Fin.castLE hk_le r)
  have havg_nn : 0 ≤ avgEps := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (hFilt.eps_pos _).le)
  set C0 := finiteEstConstZero 2 (Module.finrank ℝ H) σSq η
  set Cstar := max (finiteEstConstArm (fVec 0) η) (finiteEstConstArm (fVec 1) η)
  have hC0_nn : 0 ≤ C0 := finiteEstConstZero_nonneg _ _ _ _
  let B : Fin 2 → Ω → H →L[ℝ] H := fun i ω ↦ covDeviationOp
    (empiricalCovOp H (fun r ↦ X_cov (Fin.castLE hk_le r) ω) (fun r ↦ ipwWeight
      (epsGreedyPropensity 2 (ε (Fin.castLE hk_le r)) (A (Fin.castLE hk_le r) ω))
      (aHat (Fin.castLE hk_le r) ω) i)) SigmaCov lam
  let fHat : Fin 2 → Ω → H := fun i ω ↦ ipwkrEstimator H (fun r ↦ X_cov (Fin.castLE hk_le r) ω)
    (fun r ↦ ipwWeight (epsGreedyPropensity 2 (ε (Fin.castLE hk_le r))
      (A (Fin.castLE hk_le r) ω)) (aHat (Fin.castLE hk_le r) ω) i)
    (fun r ↦ banditReward fVec (X_cov (Fin.castLE hk_le r) ω)
      (aHat (Fin.castLE hk_le r) ω) (e (Fin.castLE hk_le r) ω)) lam
  let Z : Fin 2 → Ω → ℝ := fun i ω ↦ coercivityEstError hk_le X_cov A aHat ε e SigmaCov fVec i ω
  have hZnn : ∀ i ω, 0 ≤ Z i ω := fun _ _ ↦ coercivityEstError_nonneg _ _ _ _ _ _ _ _ _ _
  have hB_sm : ∀ i : Fin 2, StronglyMeasurable[ℱ s.castSucc] (B i) := fun i ↦ by
    simpa only [prefixFin_apply] using
      hFilt.base.stronglyMeasurable_covDeviationOp_prefix hk_le i lam
  have hfHat_sm : ∀ i : Fin 2, StronglyMeasurable[ℱ s.castSucc] (fHat i) := fun i ↦ by
    simpa only [prefixFin_apply] using hFilt.base.stronglyMeasurable_ipwkrEstimator_prefix hk_le i
      (fun r ω ↦ banditReward fVec (X_cov r ω) (aHat r ω) (e r ω))
      (fun r ↦ hFilt.base.measurable_banditReward fVec r) hlam
  have hZ_meas : ∀ i : Fin 2, Measurable[ℱ s.castSucc] (Z i) := fun i ↦ by
    change Measurable[ℱ s.castSucc]
      (fun ω ↦ coercivityEstError hk_le X_cov A aHat ε e SigmaCov fVec i ω)
    simp_rw [coercivityEstError_def]
    exact Measurable.ite ((hB_sm i).norm.measurable measurableSet_Iic)
      ((hfHat_sm i).sub stronglyMeasurable_const).norm.measurable measurable_const
  let G : Set Ω := {ω | ‖B 0 ω‖ ≤ 1 / 2 ∧ ‖B 1 ω‖ ≤ 1 / 2}
  have hG_meas : MeasurableSet G := (ℱ.le s.castSucc) G
    (((hB_sm 0).norm.measurable measurableSet_Iic).inter
      ((hB_sm 1).norm.measurable measurableSet_Iic))
  let φ : X → ℝ := fun x ↦ if 0 < |⟪fVec 1 - fVec 0, rkhsFeature H x⟫_ℝ| ∧
      |⟪fVec 1 - fVec 0, rkhsFeature H x⟫_ℝ| ≤ (T : ℝ) ^ (-θ) then 1 else 0
  have hmX : Measurable (fun x : X ↦ |⟪fVec 1 - fVec 0, rkhsFeature H x⟫_ℝ|) := by
    simp only [inner_rkhsFeature]
    exact continuous_abs.measurable.comp (hFilt.base.feat_measurable (fVec 1 - fVec 0))
  have hφ : Measurable φ := Measurable.ite
    ((hmX measurableSet_Ioi).inter (hmX measurableSet_Iic)) measurable_const measurable_const
  let I₁ : Ω → ℝ := fun ω ↦ φ (X_cov s ω)
  have hI₁_meas_X : Measurable[MeasurableSpace.comap (X_cov s) inferInstance] I₁ :=
    hφ.comp (Measurable.of_comap_le le_rfl)
  have hX_meas : Measurable (X_cov s) := (hFilt.base.cov_measurable s).mono (ℱ.le s.succ) le_rfl
  have hI₁_meas : Measurable I₁ := hI₁_meas_X.mono (measurable_iff_comap_le.mp hX_meas) le_rfl
  have hZ_pow_int : ∀ (i : Fin 2) {r : ℝ}, 0 ≤ r → r < 1 →
      Integrable (fun ω ↦ (Z i ω) ^ (1 + r)) μ := fun i r hr0 hr1 ↦
    integrable_rpow_coercivityEstError hFilt hκ hSigma fVec i hk hk_le hr0 hr1.le
  have hZ_int : ∀ i : Fin 2, Integrable (Z i) μ := fun i ↦ by
    simpa only [add_zero, Real.rpow_one] using hZ_pow_int i le_rfl zero_lt_one
  let t1 : Ω → ℝ := Gᶜ.indicator (fun _ ↦ Real.sqrt κ * ‖fVec 1 - fVec 0‖)
  let t2 : Ω → ℝ := fun ω ↦ Real.sqrt κ * ((Z 0 ω + Z 1 ω) * I₁ ω)
  let t3 : Ω → ℝ := fun ω ↦ (T : ℝ) ^ (θ * ζ) * (Real.sqrt κ) ^ (1 + ζ) * 2 ^ ζ *
    (Z 0 ω ^ (1 + ζ) + Z 1 ω ^ (1 + ζ))
  have ht1_int : Integrable t1 μ := (integrable_const _).indicator hG_meas.compl
  have ht2_int : Integrable t2 μ :=
    ((((hZ_int 0).add (hZ_int 1)).bdd_mul (c := 1) hI₁_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp [I₁, φ]; split_ifs <;> norm_num)).const_mul
      (Real.sqrt κ)).congr (Eventually.of_forall fun ω ↦ by dsimp [t2]; ring)
  have ht3_int : Integrable t3 μ := ((hZ_pow_int 0 hζ0 hζ1).add (hZ_pow_int 1 hζ0 hζ1)).const_mul _
  have hpoint : ∀ ω, instantaneousRegret fVec (X_cov s ω) (aStar ω) (A s ω) ≤
      t1 ω + t2 ω + t3 ω := fun ω ↦ by
    have ht2_nn : 0 ≤ t2 ω := mul_nonneg (Real.sqrt_nonneg κ) (mul_nonneg
      (add_nonneg (hZnn 0 ω) (hZnn 1 ω)) (by dsimp [I₁, φ]; split_ifs <;> norm_num))
    have ht3_nn : 0 ≤ t3 ω := mul_nonneg (by positivity)
      (add_nonneg (Real.rpow_nonneg (hZnn 0 ω) _) (Real.rpow_nonneg (hZnn 1 ω) _))
    by_cases hGω : ω ∈ G
    · have ht1_nn : 0 ≤ t1 ω := Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
      have hZi : ∀ i : Fin 2, ‖fHat i ω - fVec i‖ = Z i ω := fun i ↦ by
        dsimp [Z]; rw [coercivityEstError_def]; split_ifs with hBi
        · rfl
        · exact absurd (by fin_cases i <;> [exact hGω.1; exact hGω.2]) hBi
      have hdiff_le : |(fHat 1 ω - fHat 0 ω) (X_cov s ω) - (fVec 1 - fVec 0) (X_cov s ω)| ≤
          Real.sqrt κ * (Z 0 ω + Z 1 ω) := by
        rw [show (fHat 1 ω - fHat 0 ω) (X_cov s ω) - (fVec 1 - fVec 0) (X_cov s ω) =
          ((fHat 1 ω - fVec 1) - (fHat 0 ω - fVec 0)) (X_cov s ω) by
            simp only [RKHS.coe_sub, Pi.sub_apply]; ring]
        calc |((fHat 1 ω - fVec 1) - (fHat 0 ω - fVec 0)) (X_cov s ω)|
            ≤ Real.sqrt κ * ‖(fHat 1 ω - fVec 1) - (fHat 0 ω - fVec 0)‖ :=
              hκ.abs_apply_le_sqrt_mul_norm _ _
          _ ≤ Real.sqrt κ * (‖fHat 1 ω - fVec 1‖ + ‖fHat 0 ω - fVec 0‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg κ)
          _ = Real.sqrt κ * (Z 0 ω + Z 1 ω) := by rw [hZi 0, hZi 1, add_comm]
      have haStar' : IsOptimalArm ![fVec 0, fVec 1] (X_cov s ω) (aStar ω) := by
        simpa only [fin2_vec_eta] using haStar ω
      have hGr' : ∀ a : Fin 2, ![fHat 0 ω, fHat 1 ω] a (X_cov s ω) ≤
          ![fHat 0 ω, fHat 1 ω] (A s ω) (X_cov s ω) := fun a ↦ by
        have h1 : ![fHat 0 ω, fHat 1 ω] a = fHat a ω := by fin_cases a <;> rfl
        have h2 : ![fHat 0 ω, fHat 1 ω] (A s ω) = fHat (A s ω) ω := by
          rcases eq_or_ne (A s ω) 0 with hA | hA
          · rw [hA]; rfl
          · rw [show A s ω = 1 from Fin.ext (by omega)]; rfl
        rw [h1, h2]; exact hGreedy_s ω a
      rw [show instantaneousRegret fVec (X_cov s ω) (aStar ω) (A s ω) =
        instantaneousRegret ![fVec 0, fVec 1] (X_cov s ω) (aStar ω) (A s ω) by rw [fin2_vec_eta]]
      by_cases hm0 : |⟪fVec 1 - fVec 0, rkhsFeature H (X_cov s ω)⟫_ℝ| = 0
      · have h0 : fVec 1 (X_cov s ω) = fVec 0 (X_cov s ω) := by
          rw [inner_sub_left, inner_rkhsFeature, inner_rkhsFeature] at hm0
          exact sub_eq_zero.mp (abs_eq_zero.mp hm0)
        have hz : instantaneousRegret ![fVec 0, fVec 1] (X_cov s ω) (aStar ω) (A s ω) = 0 := by
          rw [instantaneousRegret_def]
          rcases eq_or_ne (aStar ω) 0 with ha | ha <;> rcases eq_or_ne (A s ω) 0 with hb | hb
          · simp [ha, hb]
          · simp [ha, show A s ω = 1 from Fin.ext (by omega), h0]
          · simp [show aStar ω = 1 from Fin.ext (by omega), hb, h0]
          · simp [show aStar ω = 1 from Fin.ext (by omega), show A s ω = 1 from Fin.ext (by omega)]
        linarith
      · have hm_pos' : 0 < |⟪fVec 1 - fVec 0, rkhsFeature H (X_cov s ω)⟫_ℝ| :=
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm hm0)
        rcases le_or_gt |⟪fVec 1 - fVec 0, rkhsFeature H (X_cov s ω)⟫_ℝ| ((T : ℝ) ^ (-θ)) with
            hle | hgt
        · have h1 := (instantaneousRegret_two_arm_le_abs_diff (fVec 0) (fVec 1) (fHat 0 ω)
            (fHat 1 ω) (X_cov s ω) haStar' hGr').trans hdiff_le
          have h2 : t2 ω = Real.sqrt κ * (Z 0 ω + Z 1 ω) := by
            dsimp [t2, I₁, φ]; split_ifs with hI
            · rw [mul_one]
            · exact absurd ⟨hm_pos', hle⟩ hI
          linarith
        · have h2 := (instantaneousRegret_two_arm_le_rpow_of_margin (fVec 0) (fVec 1) (fHat 0 ω)
            (fHat 1 ω) (X_cov s ω) haStar' hGr' hm_pos hζ0
            (by rw [abs_sub_apply_eq_abs_inner_rkhsFeature]; exact hgt.le)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff_le (by linarith))
              (Real.rpow_nonneg hm_pos.le _))
          have hpowZ : (Real.sqrt κ * (Z 0 ω + Z 1 ω)) ^ (1 + ζ) ≤
              (Real.sqrt κ) ^ (1 + ζ) * (2 ^ ζ * (Z 0 ω ^ (1 + ζ) + Z 1 ω ^ (1 + ζ))) := by
            rw [Real.mul_rpow (Real.sqrt_nonneg κ) (add_nonneg (hZnn 0 ω) (hZnn 1 ω))]
            exact mul_le_mul_of_nonneg_left (rpow_add_le_two_rpow_mul_add (hZnn 0 ω) (hZnn 1 ω)
              hζ0) (by positivity)
          have h3 : instantaneousRegret ![fVec 0, fVec 1] (X_cov s ω) (aStar ω) (A s ω) ≤ t3 ω :=
            (h2.trans (mul_le_mul_of_nonneg_left hpowZ (Real.rpow_nonneg hm_pos.le _))).trans_eq
              (by rw [← Real.rpow_mul hT_pos.le, neg_mul_neg]; dsimp [t3]; ring)
          linarith
    · have ht1_eq : t1 ω = Real.sqrt κ * ‖fVec 1 - fVec 0‖ := Set.indicator_of_mem hGω _
      linarith [instantaneousRegret_fin2_le hκ fVec (X_cov s ω) (aStar ω) (A s ω)]
  have ht1_le : (∫ ω, t1 ω ∂μ) ≤
      8 * Real.sqrt κ * ‖fVec 1 - fVec 0‖ * ((Module.finrank ℝ H : ℝ) * κ / η) * avgEps := by
    rw [integral_indicator hG_meas.compl, setIntegral_const, smul_eq_mul]
    have hB_tail : ∀ i : Fin 2, μ.real {ω | (1 / 2 : ℝ) < ‖B i ω‖} ≤
        4 * ((Module.finrank ℝ H : ℝ) * κ / η) * avgEps := fun i ↦ by
      have hvar := hFilt.integral_sq_norm_covDeviationOp_le hSigma.SigmaCov_nonneg
        (summable_singularValue_of_finiteDimensional SigmaCov) hκ hk hk_le i hlam
      simp only [prefixFin_apply, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_div] at hvar
      have hint_B := by simpa only [prefixFin_apply] using
        hFilt.integrable_sq_norm_covDeviationOp hκ hk_le i lam
      have hpre_eq : ((k : ℝ) ^ 2)⁻¹ * ∑ r : Fin k, (ε (Fin.castLE hk_le r))⁻¹ = avgEps := by
        dsimp [avgEps]; simp only [one_div]
      calc μ.real {ω | (1 / 2 : ℝ) < ‖B i ω‖}
          ≤ (∫ ω, ‖B i ω‖ ^ 2 ∂μ) / (1 / 2 : ℝ) ^ 2 :=
            measureReal_gt_le_integral_sq_div hint_B (by norm_num)
        _ = 4 * ∫ ω, ‖B i ω‖ ^ 2 ∂μ := by ring
        _ ≤ 4 * (avgEps * effectiveDimOne SigmaCov lam * (‖resolventOp SigmaCov lam‖ * κ)) := by
            rw [← hpre_eq]; exact mul_le_mul_of_nonneg_left hvar (by norm_num)
        _ ≤ 4 * (avgEps * (Module.finrank ℝ H : ℝ) * ((1 / η) * κ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
              (effectiveDimOne_le_finrank SigmaCov hlam) havg_nn)
              (mul_le_mul_of_nonneg_right (hSigma.norm_resolventOp_le hlam.le) hκ.kappa_nonneg)
              (mul_nonneg (norm_nonneg _) hκ.kappa_nonneg)
              (mul_nonneg havg_nn (Nat.cast_nonneg _))) (by norm_num)
        _ = 4 * ((Module.finrank ℝ H : ℝ) * κ / η) * avgEps := by ring
    have hGc_sub : Gᶜ ⊆ {ω | (1 / 2 : ℝ) < ‖B 0 ω‖} ∪ {ω | (1 / 2 : ℝ) < ‖B 1 ω‖} := by
      intro ω hω; by_contra hnot
      rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at hnot
      exact hω hnot
    have hGc : μ.real Gᶜ ≤ 8 * ((Module.finrank ℝ H : ℝ) * κ / η) * avgEps :=
      (measureReal_mono hGc_sub).trans ((measureReal_union_le _ _).trans
        ((add_le_add (hB_tail 0) (hB_tail 1)).trans_eq (by ring)))
    exact (mul_le_mul_of_nonneg_right hGc (by positivity)).trans_eq (by ring)
  have hB0 : 0 ≤ finiteExpectationConstB C0 Cstar 0 :=
    finiteExpectationConstB_nonneg hC0_nn zero_lt_one
  have ht2_le : (∫ ω, t2 ω ∂μ) ≤ 2 * C * Real.sqrt κ * finiteExpectationConstB C0 Cstar 0 *
      (T : ℝ) ^ (-θ) * avgEps ^ (1 / (2 : ℝ)) := by
    have hInd : IndepFun (fun ω ↦ Z 0 ω + Z 1 ω) I₁ μ := indep_of_indep_of_le
      (hFilt.base.cov_indep s) (measurable_iff_comap_le.mp ((hZ_meas 0).add (hZ_meas 1)))
      (measurable_iff_comap_le.mp hI₁_meas_X)
    have hmul := hInd.integral_mul_eq_mul_integral (((hZ_meas 0).add (hZ_meas 1)).mono
      (ℱ.le s.castSucc) le_rfl |>.aestronglyMeasurable) hI₁_meas.aestronglyMeasurable
    have hI_val : (∫ ω, I₁ ω ∂μ) ≤ C * (T : ℝ) ^ (-θ) := by
      have hm := hmX.comp hX_meas
      have hS_meas : MeasurableSet {ω | 0 < |⟪fVec 1 - fVec 0, rkhsFeature H (X_cov s ω)⟫_ℝ| ∧
          |⟪fVec 1 - fVec 0, rkhsFeature H (X_cov s ω)⟫_ℝ| ≤ (T : ℝ) ^ (-θ)} :=
        (hm measurableSet_Ioi).inter (hm measurableSet_Iic)
      rw [show I₁ = {ω | 0 < |⟪fVec 1 - fVec 0, rkhsFeature H (X_cov s ω)⟫_ℝ| ∧
          |⟪fVec 1 - fVec 0, rkhsFeature H (X_cov s ω)⟫_ℝ| ≤ (T : ℝ) ^ (-θ)}.indicator
          (fun _ ↦ (1 : ℝ)) from funext fun ω ↦ by simp [I₁, φ, Set.indicator_apply],
        integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
      exact hMargin_s.measureReal_le hm_pos
    have hZ_sum := coercivityEstError_sum_rpow_le hFilt hκ hSigma fVec hk hk_le le_rfl zero_lt_one
    simp only [add_zero, Real.rpow_one] at hZ_sum
    have hI_nn : 0 ≤ ∫ ω, I₁ ω ∂μ := integral_nonneg fun ω ↦ by
      dsimp [I₁, φ]; split_ifs <;> norm_num
    dsimp [t2]; rw [MeasureTheory.integral_const_mul]
    change Real.sqrt κ * μ[(fun ω ↦ Z 0 ω + Z 1 ω) * I₁] ≤ _
    rw [hmul]; change Real.sqrt κ * ((∫ ω, Z 0 ω + Z 1 ω ∂μ) * (∫ ω, I₁ ω ∂μ)) ≤ _
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hZ_sum hI_val hI_nn
      (mul_nonneg (mul_nonneg zero_le_two hB0) (Real.rpow_nonneg havg_nn _)))
      (Real.sqrt_nonneg κ)).trans_eq (by ring)
  have ht3_le : (∫ ω, t3 ω ∂μ) ≤ 2 ^ (1 + ζ) * (Real.sqrt κ) ^ (1 + ζ) *
      finiteExpectationConstB C0 Cstar ζ * (T : ℝ) ^ (θ * ζ) * avgEps ^ ((1 + ζ) / 2) := by
    have hZ_sum := coercivityEstError_sum_rpow_le hFilt hκ hSigma fVec hk hk_le hζ0 hζ1
    dsimp [t3]; rw [MeasureTheory.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hZ_sum (by positivity)).trans_eq ?_
    rw [show 2 ^ (1 + ζ) = (2 : ℝ) ^ ζ * 2 by rw [Real.rpow_add zero_lt_two, Real.rpow_one,
      mul_comm]]; ring
  have ht23_le : (∫ ω, t2 ω ∂μ) + (∫ ω, t3 ω ∂μ) ≤ marginRegretConstA ζ κ C0 C Cstar *
      ((T : ℝ) ^ (-θ) * avgEps ^ (1 / (2 : ℝ)) + (T : ℝ) ^ (θ * ζ) * avgEps ^ ((1 + ζ) / 2)) := by
    have hC_pos := hMargin_s.c_pos
    have h2_le_4 : (2 : ℝ) ^ (1 + ζ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 + ζ ≤ 2)).trans_eq
        (by norm_num)
    have hA1 : 2 * C * Real.sqrt κ * finiteExpectationConstB C0 Cstar 0 ≤
        marginRegretConstA ζ κ C0 C Cstar := by
      rw [marginRegretConstA_def]
      nlinarith [le_max_left (C * Real.sqrt κ * finiteExpectationConstB C0 Cstar 0)
        ((Real.sqrt κ) ^ (1 + ζ) * finiteExpectationConstB C0 Cstar ζ),
        mul_nonneg (mul_nonneg hC_pos.le (Real.sqrt_nonneg κ)) hB0]
    have hA2 : 2 ^ (1 + ζ) * (Real.sqrt κ) ^ (1 + ζ) * finiteExpectationConstB C0 Cstar ζ ≤
        marginRegretConstA ζ κ C0 C Cstar := by
      rw [marginRegretConstA_def]
      have hBζ := finiteExpectationConstB_nonneg (Cstar := Cstar) hC0_nn hζ1
      simpa only [← mul_assoc] using (mul_le_mul_of_nonneg_right h2_le_4
        (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hBζ)).trans
        (mul_le_mul_of_nonneg_left (le_max_right
          (C * Real.sqrt κ * finiteExpectationConstB C0 Cstar 0)
          ((Real.sqrt κ) ^ (1 + ζ) * finiteExpectationConstB C0 Cstar ζ)) (by norm_num))
    rw [mul_add]; exact add_le_add
      (ht2_le.trans ((mul_le_mul_of_nonneg_right hA1
        (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg havg_nn _))).trans_eq'
        (by ring)))
      (ht3_le.trans ((mul_le_mul_of_nonneg_right hA2
        (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg havg_nn _))).trans_eq'
        (by ring)))
  have hReg_int := integrable_instantaneousRegret_fin2 (μ := μ) hκ hFilt.base.feat_measurable
    fVec hX_meas aStar haStar ((hFilt.greedy_measurable s).mono (stepCovSigmaAlg_le ℱ
      (hFilt.base.cov_measurable s)) le_rfl)
  have hint_mono : (∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar ω) (A s ω) ∂μ) ≤
      (∫ ω, t1 ω ∂μ) + (∫ ω, t2 ω ∂μ) + ∫ ω, t3 ω ∂μ := by
    refine (integral_mono hReg_int ((ht1_int.add ht2_int).add ht3_int) hpoint).trans_eq ?_
    change (∫ ω, ((t1 + t2) ω + t3 ω) ∂μ) = _
    rw [integral_add (ht1_int.add ht2_int) ht3_int]
    change (∫ ω, t1 ω + t2 ω ∂μ) + _ = _
    rw [integral_add ht1_int ht2_int]
  linarith

/-- **Theorem 5: Expected cumulative regret
bound in finite-dimensional RKHS under Assumption $(\mathcal{A}_6)$,** proved directly from
`IsEpsGreedyMABCFiltration` with zero callbacks and without the unused $\delta$-constraint. -/
theorem theorem5_finite_rkhs_margin_expected_regret {Ω X H : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] [FiniteDimensional ℝ H] {T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X} {A aHat : Fin T → Ω → Fin 2}
    {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H} {σSq : ℝ}
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η C : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin 2 → H) (hMargin : ∀ s : Fin T, HasMarginCondition μ (X_cov s) (fVec 0) (fVec 1) C)
    (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (aStar : Fin T → Ω → Fin 2)
    (haStar : ∀ ω (s : Fin T), IsOptimalArm fVec (X_cov s ω) (aStar s ω))
    (hGreedy : ∀ ω (s : Fin T), t₀ ≤ (s : ℕ) → ∀ a : Fin 2,
      ipwkrEstimator H (fun r ↦ X_cov (Fin.castLE s.isLt.le r) ω)
        (fun r ↦ ipwWeight (epsGreedyPropensity 2 (ε (Fin.castLE s.isLt.le r))
          (A (Fin.castLE s.isLt.le r) ω)) (aHat (Fin.castLE s.isLt.le r) ω) a)
        (fun r ↦ banditReward fVec (X_cov (Fin.castLE s.isLt.le r) ω)
          (aHat (Fin.castLE s.isLt.le r) ω) (e (Fin.castLE s.isLt.le r) ω))
        (regParamFinite (prefixFin s.isLt.le ε)) (X_cov s ω) ≤
      ipwkrEstimator H (fun r ↦ X_cov (Fin.castLE s.isLt.le r) ω)
        (fun r ↦ ipwWeight (epsGreedyPropensity 2 (ε (Fin.castLE s.isLt.le r))
          (A (Fin.castLE s.isLt.le r) ω)) (aHat (Fin.castLE s.isLt.le r) ω) (A s ω))
        (fun r ↦ banditReward fVec (X_cov (Fin.castLE s.isLt.le r) ω)
          (aHat (Fin.castLE s.isLt.le r) ω) (e (Fin.castLE s.isLt.le r) ω))
        (regParamFinite (prefixFin s.isLt.le ε)) (X_cov s ω))
    (θ : ℝ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    ∑ s : Fin T, ∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ ≤
      Real.sqrt κ * ‖fVec 1 - fVec 0‖ * (t₀ : ℝ) +
      Real.sqrt κ * ‖fVec 1 - fVec 0‖ *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ)), ε s +
      8 * Real.sqrt κ * ‖fVec 1 - fVec 0‖ * ((Module.finrank ℝ H : ℝ) * κ / η) *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ)),
          (1 / ((s : ℕ) : ℝ) ^ 2) * ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r) +
      marginRegretConstA ζ κ (finiteEstConstZero 2 (Module.finrank ℝ H) σSq η) C
          (max (finiteEstConstArm (fVec 0) η) (finiteEstConstArm (fVec 1) η)) *
        ((T : ℝ) ^ (-θ) *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ)),
              ((1 / ((s : ℕ) : ℝ) ^ 2) * ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) ^
                (1 / (2 : ℝ)) +
          (T : ℝ) ^ (θ * ζ) *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ)),
              ((1 / ((s : ℕ) : ℝ) ^ 2) * ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) ^
                ((1 + ζ) / 2)) := by
  set S_init : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t₀)
  set S_post : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ))
  have hsplit : (∑ s : Fin T, ∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ) =
      (∑ s ∈ S_init, ∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ) +
        ∑ s ∈ S_post, ∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ (s : ℕ) < t₀)]
    dsimp [S_init, S_post]; congr 2; ext s; simp
  have hinit : (∑ s ∈ S_init, ∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ)
      ≤ Real.sqrt κ * ‖fVec 1 - fVec 0‖ * (t₀ : ℝ) := by
    have hcard : S_init.card ≤ t₀ := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective, ← Finset.card_range t₀]
      exact Finset.card_le_card fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
    calc (∑ s ∈ S_init, ∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ)
        ≤ ∑ _s ∈ S_init, (Real.sqrt κ * ‖fVec 1 - fVec 0‖) := Finset.sum_le_sum fun s _ ↦
          (integral_mono (integrable_instantaneousRegret_fin2 hκ hFilt.base.feat_measurable fVec
            ((hFilt.base.cov_measurable s).mono (ℱ.le s.succ) le_rfl) (aStar s)
            (fun ω ↦ haStar ω s) ((hFilt.base.arm_measurable s).mono (ℱ.le s.succ) le_rfl))
            (integrable_const _) fun ω ↦ instantaneousRegret_fin2_le hκ fVec (X_cov s ω)
            (aStar s ω) (aHat s ω)).trans_eq (by simp)
      _ ≤ (t₀ : ℝ) * (Real.sqrt κ * ‖fVec 1 - fVec 0‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = Real.sqrt κ * ‖fVec 1 - fVec 0‖ * (t₀ : ℝ) := by ring
  have hpost_step : ∀ s ∈ S_post,
      (∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ) ≤
        (∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (A s ω) ∂μ) +
          Real.sqrt κ * ‖fVec 1 - fVec 0‖ * ε s := fun s _ ↦ by
    have hX := (hFilt.base.cov_measurable s).mono (ℱ.le s.succ) le_rfl
    have hA := (hFilt.greedy_measurable s).mono
      (stepCovSigmaAlg_le ℱ (hFilt.base.cov_measurable s)) le_rfl
    have ha := (hFilt.base.arm_measurable s).mono (ℱ.le s.succ) le_rfl
    have hI_int : Integrable (fun ω ↦ explorationMismatchInd (A s ω) (aHat s ω)) μ := by
      refine Integrable.of_bound ((hFilt.measurable_explorationMismatchInd s).mono
        (ℱ.le s.succ) le_rfl).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (explorationMismatchInd_nonneg _ _)]
      exact explorationMismatchInd_le_one _ _
    have hpt : ∀ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ≤
        instantaneousRegret fVec (X_cov s ω) (aStar s ω) (A s ω) +
          Real.sqrt κ * ‖fVec 1 - fVec 0‖ * explorationMismatchInd (A s ω) (aHat s ω) := fun ω ↦ by
      have hrand : fVec (A s ω) (X_cov s ω) - fVec (aHat s ω) (X_cov s ω) ≤
          Real.sqrt κ * ‖fVec 1 - fVec 0‖ * explorationMismatchInd (A s ω) (aHat s ω) := by
        rw [explorationMismatchInd_def]; split_ifs with hne
        · rw [mul_one, show fVec (A s ω) (X_cov s ω) - fVec (aHat s ω) (X_cov s ω) =
            (fVec (A s ω) - fVec (aHat s ω)) (X_cov s ω) by simp]
          exact ((le_abs_self _).trans (hκ.abs_apply_le_sqrt_mul_norm _ _)).trans
            (mul_le_mul_of_nonneg_left (norm_sub_le_fin2_diff fVec _ _) (Real.sqrt_nonneg κ))
        · push Not at hne; rw [hne, sub_self, mul_zero]
      rw [instantaneousRegret_def, instantaneousRegret_def]; linarith
    have hint := integral_mono (integrable_instantaneousRegret_fin2 hκ hFilt.base.feat_measurable
      fVec hX (aStar s) (fun ω ↦ haStar ω s) ha)
      ((integrable_instantaneousRegret_fin2 hκ hFilt.base.feat_measurable fVec hX (aStar s)
        (fun ω ↦ haStar ω s) hA).add (hI_int.const_mul _)) hpt
    simp only [Pi.add_apply] at hint
    rwa [integral_add (integrable_instantaneousRegret_fin2 hκ hFilt.base.feat_measurable fVec hX
        (aStar s) (fun ω ↦ haStar ω s) hA) (hI_int.const_mul _),
      MeasureTheory.integral_const_mul, hFilt.integral_explorationMismatchInd s] at hint
  have hpost : (∑ s ∈ S_post, ∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ)
      ≤ Real.sqrt κ * ‖fVec 1 - fVec 0‖ * ∑ s ∈ S_post, ε s +
        8 * Real.sqrt κ * ‖fVec 1 - fVec 0‖ * ((Module.finrank ℝ H : ℝ) * κ / η) *
          ∑ s ∈ S_post, (1 / ((s : ℕ) : ℝ) ^ 2) *
            ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r) +
        marginRegretConstA ζ κ (finiteEstConstZero 2 (Module.finrank ℝ H) σSq η) C
            (max (finiteEstConstArm (fVec 0) η) (finiteEstConstArm (fVec 1) η)) *
          ((T : ℝ) ^ (-θ) * ∑ s ∈ S_post, ((1 / ((s : ℕ) : ℝ) ^ 2) *
              ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) ^ (1 / (2 : ℝ)) +
            (T : ℝ) ^ (θ * ζ) * ∑ s ∈ S_post, ((1 / ((s : ℕ) : ℝ) ^ 2) *
              ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) ^ ((1 + ζ) / 2)) := by
    refine (Finset.sum_le_sum fun s hs ↦ (hpost_step s hs).trans (add_le_add
      (integral_post_step_margin_le hFilt hκ hSigma fVec t₀ ht₀ s (Finset.mem_filter.mp hs).2
        (hMargin s) (aStar s) (fun ω ↦ haStar ω s)
        (fun ω a ↦ hGreedy ω s (Finset.mem_filter.mp hs).2 a) θ hζ0 hζ1) le_rfl)).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  linarith

/-- **Theorem 5 in its $\kappa \ge 1$ paper form** (`1 ≤ κ`). -/
theorem theorem5_finite_rkhs_margin_expected_regret_of_one_le_kappa {Ω X H : Type*}
    [m₀ : MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] [FiniteDimensional ℝ H] {T : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X}
    {A aHat : Fin T → Ω → Fin 2} {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H}
    {σSq : ℝ} (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η C : ℝ} (hκ : IsBoundedRKHS H κ) (hκ1 : 1 ≤ κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin 2 → H) (hMargin : ∀ s : Fin T, HasMarginCondition μ (X_cov s) (fVec 0) (fVec 1) C)
    (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (aStar : Fin T → Ω → Fin 2)
    (haStar : ∀ ω (s : Fin T), IsOptimalArm fVec (X_cov s ω) (aStar s ω))
    (hGreedy : ∀ ω (s : Fin T), t₀ ≤ (s : ℕ) → ∀ a : Fin 2,
      ipwkrEstimator H (fun r ↦ X_cov (Fin.castLE s.isLt.le r) ω)
        (fun r ↦ ipwWeight (epsGreedyPropensity 2 (ε (Fin.castLE s.isLt.le r))
          (A (Fin.castLE s.isLt.le r) ω)) (aHat (Fin.castLE s.isLt.le r) ω) a)
        (fun r ↦ banditReward fVec (X_cov (Fin.castLE s.isLt.le r) ω)
          (aHat (Fin.castLE s.isLt.le r) ω) (e (Fin.castLE s.isLt.le r) ω))
        (regParamFinite (prefixFin s.isLt.le ε)) (X_cov s ω) ≤
      ipwkrEstimator H (fun r ↦ X_cov (Fin.castLE s.isLt.le r) ω)
        (fun r ↦ ipwWeight (epsGreedyPropensity 2 (ε (Fin.castLE s.isLt.le r))
          (A (Fin.castLE s.isLt.le r) ω)) (aHat (Fin.castLE s.isLt.le r) ω) (A s ω))
        (fun r ↦ banditReward fVec (X_cov (Fin.castLE s.isLt.le r) ω)
          (aHat (Fin.castLE s.isLt.le r) ω) (e (Fin.castLE s.isLt.le r) ω))
        (regParamFinite (prefixFin s.isLt.le ε)) (X_cov s ω))
    (θ : ℝ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    ∑ s : Fin T, ∫ ω, instantaneousRegret fVec (X_cov s ω) (aStar s ω) (aHat s ω) ∂μ ≤
      κ * ‖fVec 1 - fVec 0‖ * (t₀ : ℝ) +
      κ * ‖fVec 1 - fVec 0‖ *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ)), ε s +
      8 * κ * ‖fVec 1 - fVec 0‖ * ((Module.finrank ℝ H : ℝ) * κ / η) *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ)),
          (1 / ((s : ℕ) : ℝ) ^ 2) * ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r) +
      marginRegretConstAKappa ζ κ (finiteEstConstZero 2 (Module.finrank ℝ H) σSq η) C
          (max (finiteEstConstArm (fVec 0) η) (finiteEstConstArm (fVec 1) η)) *
        ((T : ℝ) ^ (-θ) *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ)),
              ((1 / ((s : ℕ) : ℝ) ^ 2) * ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) ^
                (1 / (2 : ℝ)) +
          (T : ℝ) ^ (θ * ζ) *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t₀ ≤ (s : ℕ)),
              ((1 / ((s : ℕ) : ℝ) ^ 2) * ∑ r : Fin (s : ℕ), 1 / ε (Fin.castLE s.isLt.le r)) ^
                ((1 + ζ) / 2)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.filter_empty, mul_zero,
      Nat.cast_zero, add_zero]; positivity
  · have hsqrt_le : Real.sqrt κ ≤ κ := by
      have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.kappa_nonneg
      have h1 : 1 ≤ Real.sqrt κ := by simpa using Real.sqrt_le_sqrt hκ1
      nlinarith
    have hε_nn : ∀ s : Fin T, 0 ≤ ε s := fun s ↦ (hFilt.eps_pos s).le
    have hA_le := marginRegretConstA_le_marginRegretConstAKappa (ζ := ζ) (κ := κ)
      (C0tilde := finiteEstConstZero 2 (Module.finrank ℝ H) σSq η) (C := C)
      (Cstartilde := max (finiteEstConstArm (fVec 0) η) (finiteEstConstArm (fVec 1) η)) hκ1
      (hMargin ⟨0, hT⟩).c_pos.le (finiteEstConstZero_nonneg _ _ _ _) hζ0 hζ1
    refine (theorem5_finite_rkhs_margin_expected_regret hFilt hκ hSigma fVec hMargin t₀ ht₀
      aStar haStar hGreedy θ hζ0 hζ1).trans ?_
    refine add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _))
        (Nat.cast_nonneg t₀))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _))
        (Finset.sum_nonneg fun s _ ↦ hε_nn s)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) (norm_nonneg _))
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ.kappa_nonneg) hSigma.eta_pos.le))
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun r _ ↦ one_div_nonneg.mpr (hε_nn _)))))
      (mul_le_mul_of_nonneg_right hA_le (add_nonneg
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _) (Finset.sum_nonneg fun s _ ↦
          Real.rpow_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun r _ ↦ one_div_nonneg.mpr (hε_nn _))) _))
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _) (Finset.sum_nonneg fun s _ ↦
          Real.rpow_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun r _ ↦ one_div_nonneg.mpr (hε_nn _))) _))))

end Theorem5MarginExpectedRegret

/-! ### 3. Remark 4 rate balancing and Discrepancies 3b and 4 -/

section Remark4RateAnalysis

/-- Randomization-rate regret exponent $1 - \beta$ in Remark 4. -/
def marginRateExp1 (β : ℝ) : ℝ := 1 - β
theorem marginRateExp1_def (β : ℝ) : marginRateExp1 β = 1 - β := by rfl

/-- Small-margin estimation-rate regret exponent $-\theta + (\beta + 1)/2$ in Remark 4. -/
noncomputable def marginRateExp2 (β θ : ℝ) : ℝ := -θ + (β + 1) / 2
theorem marginRateExp2_def (β θ : ℝ) : marginRateExp2 β θ = -θ + (β + 1) / 2 := by rfl

/-- Large-margin estimation-rate regret exponent $(\beta - 1)(1 + \zeta)/2 + \theta \zeta + 1$ in
Remark 4. -/
noncomputable def marginRateExp3 (β θ ζ : ℝ) : ℝ := (β - 1) * (1 + ζ) / 2 + θ * ζ + 1
theorem marginRateExp3_def (β θ ζ : ℝ) :
    marginRateExp3 β θ ζ = (β - 1) * (1 + ζ) / 2 + θ * ζ + 1 := by rfl

/-- Optimal threshold exponent $\theta^* = \zeta (1 - \beta) / (2 (1 + \zeta))$ balancing small-
and large-margin regret exponents in Remark 4. -/
noncomputable def marginOptimalTheta (β ζ : ℝ) : ℝ := ζ * (1 - β) / (2 * (1 + ζ))
theorem marginOptimalTheta_def (β ζ : ℝ) :
    marginOptimalTheta β ζ = ζ * (1 - β) / (2 * (1 + ζ)) := by rfl

/-- Optimal moment parameter $\zeta^* = (3\beta - 1) / (2 - 4\beta)$ balancing Remark 4 regret
exponents with $1 - \beta$. -/
noncomputable def marginOptimalZeta (β : ℝ) : ℝ := (3 * β - 1) / (2 - 4 * β)
theorem marginOptimalZeta_def (β : ℝ) : marginOptimalZeta β = (3 * β - 1) / (2 - 4 * β) := by rfl

theorem marginRateExp2_eq_marginRateExp3_iff {β θ ζ : ℝ} (hζ : -1 < ζ) :
    marginRateExp2 β θ = marginRateExp3 β θ ζ ↔ θ = marginOptimalTheta β ζ := by
  have h1ζ : 0 < 2 * (1 + ζ) := by linarith
  rw [marginRateExp2_def, marginRateExp3_def, marginOptimalTheta_def, eq_div_iff h1ζ.ne']
  constructor <;> intro h <;> nlinarith

theorem marginRateExp2_optimalTheta_eq_marginRateExp1_iff {β ζ : ℝ} (hβ : β < 1 / 2) (hζ : -1 < ζ) :
    marginRateExp2 β (marginOptimalTheta β ζ) = marginRateExp1 β ↔ ζ = marginOptimalZeta β := by
  have h1ζ : 2 * (1 + ζ) ≠ 0 := by linarith
  have h24β : 2 - 4 * β ≠ 0 := by linarith
  have hkey : (-((ζ * (1 - β)) / (2 * (1 + ζ))) + (β + 1) / 2 = 1 - β) ↔
      ζ * (2 - 4 * β) = 3 * β - 1 := by
    rw [← sub_eq_zero, ← mul_eq_zero_iff_right h1ζ]
    rw [show (-((ζ * (1 - β)) / (2 * (1 + ζ))) + (β + 1) / 2 - (1 - β)) * (2 * (1 + ζ)) =
        -((ζ * (1 - β)) / (2 * (1 + ζ)) * (2 * (1 + ζ))) +
          ((β + 1) / 2 - (1 - β)) * (2 * (1 + ζ)) by ring, div_mul_cancel₀ _ h1ζ]
    constructor <;> intro h <;> linarith
  rw [marginRateExp2_def, marginOptimalTheta_def, marginRateExp1_def, marginOptimalZeta_def,
    hkey, eq_div_iff h24β]

/-- **Discrepancy 4 counterexample:** For $\beta \in [3/7, 1/2)$, $\zeta \ge 1$. -/
theorem counterexample_remark4_zeta_ge_one_of_three_sevenths_le {β : ℝ} (hβ1 : 3 / 7 ≤ β)
    (hβ2 : β < 1 / 2) :
    1 ≤ marginOptimalZeta β ∧ ¬(0 ≤ marginOptimalZeta β ∧ marginOptimalZeta β < 1) := by
  have hge : 1 ≤ marginOptimalZeta β := by
    rw [marginOptimalZeta_def, one_le_div (by linarith)]; linarith
  exact ⟨hge, fun h ↦ not_lt_of_ge hge h.2⟩

theorem counterexample_remark4_zeta_gt_one_of_three_sevenths_lt {β : ℝ} (hβ1 : 3 / 7 < β)
    (hβ2 : β < 1 / 2) : 1 < marginOptimalZeta β := by
  rw [marginOptimalZeta_def, one_lt_div (by linarith)]; linarith

/-- **Repaired valid Remark 4 $\beta$-interval:** $0 \le \zeta < 1 \iff \frac{1}{3} \le \beta <
\frac{3}{7}$. -/
theorem remark4_repaired_valid_beta_iff {β : ℝ} (hβ : β < 1 / 2) :
    (0 ≤ marginOptimalZeta β ∧ marginOptimalZeta β < 1) ↔ (1 / 3 ≤ β ∧ β < 3 / 7) := by
  have hden : 0 < 2 - 4 * β := by linarith
  rw [marginOptimalZeta_def, div_nonneg_iff, div_lt_iff₀ hden]
  exact ⟨by rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, h3⟩ <;> [exact ⟨by linarith, by linarith⟩; linarith],
    fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨by linarith, hden.le⟩, by linarith⟩⟩

theorem remark4_repaired_pos_valid_beta_iff {β : ℝ} (hβ : β < 1 / 2) :
    (0 < marginOptimalZeta β ∧ marginOptimalZeta β < 1) ↔ (1 / 3 < β ∧ β < 3 / 7) := by
  have hden : 0 < 2 - 4 * β := by linarith
  rw [marginOptimalZeta_def, div_pos_iff, div_lt_iff₀ hden]
  exact ⟨by rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, h3⟩ <;> [exact ⟨by linarith, by linarith⟩; linarith],
    fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨by linarith, hden⟩, by linarith⟩⟩

theorem remark4_repaired_balanced_exponents {β : ℝ} (hβ1 : 1 / 3 < β) (hβ2 : β < 3 / 7) :
    let ζ := marginOptimalZeta β; let θ := marginOptimalTheta β ζ
    0 < ζ ∧ ζ < 1 ∧ θ = (3 * β - 1) / 2 ∧ 0 < θ ∧ marginRateExp2 β θ = 1 - β ∧
      marginRateExp3 β θ ζ = 1 - β ∧ 4 / 7 < 1 - β ∧ 1 - β < 2 / 3 := by
  intro ζ θ; have hβ_half : β < 1 / 2 := by linarith
  have hζ_bounds := (remark4_repaired_pos_valid_beta_iff hβ_half).mpr ⟨hβ1, hβ2⟩
  have h1ζ : -1 < ζ := by linarith [hζ_bounds.1]
  have hexp2 : marginRateExp2 β θ = 1 - β := by
    rw [← marginRateExp1_def]; exact (marginRateExp2_optimalTheta_eq_marginRateExp1_iff hβ_half
      h1ζ).mpr rfl
  have hθ_eq : θ = (3 * β - 1) / 2 := by rw [marginRateExp2_def] at hexp2; linarith
  exact ⟨hζ_bounds.1, hζ_bounds.2, hθ_eq, by rw [hθ_eq]; linarith, hexp2,
    by rw [← (marginRateExp2_eq_marginRateExp3_iff h1ζ).mpr rfl, hexp2], by linarith, by linarith⟩

/-- **Discrepancy 3b:** For $L = 2$ and $\epsilon > 0$, the total
non-greedy exploration probability equals $\epsilon$, strictly exceeding $\epsilon / 2$. -/
theorem counterexample_margin_exploration_prob_ne_half {ε : ℝ} (hε : 0 < ε) (A : Fin 2) :
    ∑ a ∈ Finset.univ.erase A, epsGreedyPropensity 2 ε A a = ε ∧
      ε / 2 < ∑ a ∈ Finset.univ.erase A, epsGreedyPropensity 2 ε A a ∧
      ∑ a ∈ Finset.univ.erase A, epsGreedyPropensity 2 ε A a ≠ ε / 2 := by
  rw [sum_epsGreedyPropensity_ne_greedy (by decide) ε A]; exact ⟨rfl, by linarith, by linarith⟩

end Remark4RateAnalysis

end Papers.arxiv_2306_17329
