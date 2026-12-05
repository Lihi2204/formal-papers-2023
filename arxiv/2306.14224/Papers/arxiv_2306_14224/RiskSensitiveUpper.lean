module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.RiskSensitivePoisson
public import Papers.arxiv_2306_14224.RiskSensitiveStationary

/-!
# Positive Risk Upper Bounds (`Theorem 4`, `Corollary 8`, `Remark 5`)

Formalization of Theorem `\ref{thm4}`, Corollary `\ref{cor8}`, and Remark `\ref{rem5}` of
Łukasz Stettner, *Long run stochastic control problems with general discounting*
(`arXiv:2306.14224`, Section 3).

## Main declarations

- `Papers.«arxiv-2306.14224».thm4`: upper bound $v^{\gamma, g}(k, x) \le \lambda^\gamma$ for
  positive risk aversion $\gamma > 0$ via conditional Hölder/Young supermartingale bounds.
- `Papers.«arxiv-2306.14224».cor8`: upper bound $I_{k, x}^{\gamma, g}(u) \le \lambda^{u, \gamma}$
  for stationary Markov controls and $\gamma > 0$.
- `Papers.«arxiv-2306.14224».rem5Factor`: the telescoping remainder factor $d_k^n$ in Remark
  `\ref{rem5}`.
- `Papers.«arxiv-2306.14224».rem5`: exact telescoping identity for the exponential reward
  expectation under an optimal stationary Markov strategy (`Ge.tex`, `\eqref{innq0}` and Remark
  `\ref{rem5}`).

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 3 lines
619–692, Equations `\eqref{posrisk}`–`\eqref{innq3}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

section PositiveRiskBounds

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [Nonempty E] [MetricSpace U] [MeasurableSpace U]

omit [OpensMeasurableSpace E] [Nonempty E] in
private lemma abs_riskDiscountPartial_le [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) (x : E) (V : AdmissibleStrategy E U) (n : ℕ) :
    |(γ * discountPartialSum φ k n)⁻¹ *
      Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
        ∂trajMeasure P x V)| ≤ ‖c‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [discountPartialSum_def]
  · have hsum_pos := hφ.partialSum_pos k hn
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
    have hYn_meas : Measurable Yn :=
      Finset.measurable_sum (Finset.range n) fun j _ ↦
        (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
    have hYn_abs_le : ∀ ω, |Yn ω| ≤ discountPartialSum φ k n * ‖c‖ := by
      intro ω
      calc
        |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
              exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg (k + j))
        _ = (∑ j ∈ Finset.range n, φ (k + j)) * ‖c‖ := by rw [Finset.sum_mul]
        _ = discountPartialSum φ k n * ‖c‖ := by rw [sum_range_discount_eq]
    have hint_exp : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
      Integrable.of_bound
        ((Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable)
        (Real.exp (|γ| * (discountPartialSum φ k n * ‖c‖))) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ))))
    have hZ_le : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
        Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) := by
      calc
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
          ≤ ∫ _ω, Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) ∂trajMeasure P x V :=
            integral_mono hint_exp (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr (by
              have h1 : γ * Yn ω ≤ |γ| * |Yn ω| := (le_abs_self _).trans_eq (abs_mul _ _)
              have h2 : |γ| * |Yn ω| ≤ |γ| * (discountPartialSum φ k n * ‖c‖) :=
                mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ)
              linarith [show |γ| * (discountPartialSum φ k n * ‖c‖) =
                |γ| * discountPartialSum φ k n * ‖c‖ by ring])
        _ = Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) := by simp
    have hZ_low : Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖)) ≤
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
      calc
        Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖))
          = ∫ _ω, Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖)) ∂trajMeasure P x V := by simp
        _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
            integral_mono (integrable_const _) hint_exp fun ω ↦ Real.exp_le_exp.mpr (by
              have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
              have h2 : |γ| * |Yn ω| ≤ |γ| * discountPartialSum φ k n * ‖c‖ := by
                have := mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ)
                linarith [show |γ| * (discountPartialSum φ k n * ‖c‖) =
                  |γ| * discountPartialSum φ k n * ‖c‖ by ring]
              linarith)
    have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
      lt_of_lt_of_le (Real.exp_pos _) hZ_low
    have hlog_abs : |Real.log (∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V)| ≤
        |γ| * discountPartialSum φ k n * ‖c‖ := by
      rw [abs_le]
      constructor
      · have := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at this
      · have := Real.log_le_log hZ_pos hZ_le; rwa [Real.log_exp] at this
    rw [abs_mul, abs_inv, abs_mul, abs_of_pos hsum_pos]
    have hs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
    have ha_ne : |γ| ≠ 0 := abs_ne_zero.mpr hγ
    calc
      (|γ| * discountPartialSum φ k n)⁻¹ * |Real.log (∫ ω, Real.exp
        (γ * Yn ω) ∂trajMeasure P x V)|
        ≤ (|γ| * discountPartialSum φ k n)⁻¹ * (|γ| * discountPartialSum φ k n * ‖c‖) :=
          mul_le_mul_of_nonneg_left hlog_abs
            (inv_nonneg.mpr (mul_nonneg (abs_nonneg γ) hsum_pos.le))
      _ = ‖c‖ := by field_simp

omit [TopologicalSpace E] [OpensMeasurableSpace E] [Nonempty E] in
/-- Conditional Hölder/Young inequality for non-negative bounded measurable functions:
when $w \ge 0$ and $0 \le \beta \le \alpha \le 1$,
$$\int_E e^{\beta w(y)}\,\mu(dy) \le \left(\int_E e^{w(y)}\,\mu(dy)\right)^\alpha.$$ -/
lemma integral_exp_rpow_le_rpow_integral_exp (μ : Measure E) [IsProbabilityMeasure μ]
    {w : E → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    {Cw : ℝ} (hw_bd : ∀ y, w y ≤ Cw) {α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβα : β ≤ α) :
    ∫ y, Real.exp (β * w y) ∂μ ≤ (∫ y, Real.exp (w y) ∂μ) ^ α := by
  have hint1 : Integrable (fun y ↦ Real.exp (w y)) μ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hw_meas).aestronglyMeasurable
      (Real.exp Cw) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (hw_bd y))
  have hZ_ge_one : 1 ≤ ∫ y, Real.exp (w y) ∂μ := by
    calc
      (1 : ℝ) = ∫ _y, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ y, Real.exp (w y) ∂μ :=
        integral_mono (integrable_const 1) hint1 fun y ↦ Real.one_le_exp (hw_nonneg y)
  have hZ_pos : 0 < ∫ y, Real.exp (w y) ∂μ := lt_of_lt_of_le zero_lt_one hZ_ge_one
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hZ_ge_one hβα)
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · simp
  · rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt1
    · simp
    · let Z : ℝ := ∫ y, Real.exp (w y) ∂μ
      have hZβ_pos : 0 < Z ^ β := Real.rpow_pos_of_pos hZ_pos β
      have hintβ : Integrable (fun y ↦ Real.exp (β * w y)) μ :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp (hw_meas.const_mul β)).aestronglyMeasurable
          (Real.exp (β * Cw)) (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw_bd y) hβ0))
      have hyoung : ∀ y : E,
          Real.exp (β * w y) / Z ^ β ≤ β * (Real.exp (w y) / Z) + (1 - β) := by
        intro y
        have h : (Real.exp (w y) / Z) ^ β * (1 : ℝ) ^ (1 - β) ≤
            β * (Real.exp (w y) / Z) + (1 - β) * 1 :=
          Real.geom_mean_le_arith_mean2_weighted hβ0 (sub_nonneg.mpr hβ1)
            (div_nonneg (Real.exp_pos _).le hZ_pos.le) zero_le_one (add_sub_cancel β 1)
        rw [Real.div_rpow (Real.exp_pos _).le hZ_pos.le, ← Real.exp_mul, mul_comm (w y) β,
          Real.one_rpow, mul_one, mul_one] at h
        exact h
      have hint_div :
          ∫ y, (Real.exp (β * w y) / Z ^ β) ∂μ ≤
            ∫ y, (β * (Real.exp (w y) / Z) + (1 - β)) ∂μ :=
        integral_mono (hintβ.div_const _)
          ((hint1.div_const _).const_mul β |>.add (integrable_const _)) hyoung
      rw [integral_div, integral_add ((hint1.div_const _).const_mul β) (integrable_const _),
        integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] at hint_div
      have hZ_ne : Z ≠ 0 := hZ_pos.ne'
      have hrhs : β * (Z / Z) + (1 - β) = 1 := by
        change β * ((∫ y, Real.exp (w y) ∂μ) / (∫ y, Real.exp (w y) ∂μ)) + (1 - β) = 1
        rw [div_self hZ_ne]
        ring
      rw [hrhs] at hint_div
      exact (div_le_one hZβ_pos).mp hint_div

private lemma sum_Iic_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ j : Finset.Iic n, f j.1) = ∑ j ∈ Finset.range (n + 1), f j := by
  rw [← Nat.range_succ_eq_Iic, Finset.sum_coe_sort]

omit [TopologicalSpace E] [OpensMeasurableSpace E] [Nonempty E] [MetricSpace U] in
private lemma integral_exp_discounted_zero [MeasurableSingletonClass E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {w : E → ℝ} (hw_meas : Measurable w) (a : ℝ) (x : E) (V : AdmissibleStrategy E U) :
    ∫ ω, Real.exp (a * w (ω 0).1) ∂trajMeasure P x V = Real.exp (a * w x) := by
  have hmap0 : (trajMeasure P x V).map (fun ω : ℕ → E × U ↦ (ω 0).1) = Measure.dirac x :=
    trajMeasure_map_state_zero P x V
  have hmeas0 : Measurable (fun y : E ↦ Real.exp (a * w y)) :=
    Real.continuous_exp.measurable.comp (hw_meas.const_mul _)
  have heq0 : ∫ ω, Real.exp (a * w (ω 0).1) ∂trajMeasure P x V =
      ∫ y, Real.exp (a * w y) ∂(trajMeasure P x V).map (fun ω ↦ (ω 0).1) :=
    (integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      hmeas0.aestronglyMeasurable).symm
  rw [heq0, hmap0, integral_dirac]

omit [OpensMeasurableSpace E] [Nonempty E] in
private lemma integrable_exp_discounted_reward [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (γ : ℝ) (k n : ℕ) (x : E) (V : AdmissibleStrategy E U) :
    Integrable (fun ω : ℕ → E × U ↦ Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)))
      (trajMeasure P x V) := by
  let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
  have hYn_meas : Measurable Yn :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable
    (Real.exp (|γ| * (discountPartialSum φ k n * ‖c‖))) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
  calc
    |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _)
    _ = discountPartialSum φ k n * ‖c‖ := by rw [← Finset.sum_mul, sum_range_discount_eq]

omit [OpensMeasurableSpace E] [Nonempty E] in
private lemma integrable_exp_discounted_potential [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (γ lam : ℝ) {w : E → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    {Cw : ℝ} (hw_bd : ∀ y, w y ≤ Cw) (k n : ℕ) (x : E) (V : AdmissibleStrategy E U) :
    Integrable (fun ω : ℕ → E × U ↦
      Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
        φ (k + n) * w (ω n).1)) (trajMeasure P x V) := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum (Finset.range n) fun j _ ↦
        ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
          measurable_const).const_mul _).add
        ((hw_meas.const_mul _).comp
          (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
    (Real.exp ((∑ j ∈ Finset.range n, |γ * φ (k + j)| * (‖c‖ + |lam|)) + Cw))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl)) (abs_nonneg _)
  · rw [abs_of_nonneg (mul_nonneg (hφ.nonneg _) (hw_nonneg _))]
    calc
      φ (k + n) * w (ω n).1 ≤ 1 * Cw :=
        mul_le_mul (hφ.le_one _) (hw_bd _) (hw_nonneg _) zero_le_one
      _ = Cw := one_mul _

omit [OpensMeasurableSpace E] [Nonempty E] in
/-- Supermartingale upper bound for discounted exponential rewards under a positive-risk
sub-optimality inequality (`Ge.tex`, `\eqref{innq0}`–`\eqref{innq3}`). -/
lemma integral_exp_discounted_supermartingale [OpensMeasurableSpace (E × U)]
    [MeasurableSingletonClass E]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (γ lam : ℝ) {w : E → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    {Cw : ℝ} (hw_bd : ∀ y, w y ≤ Cw)
    (k : ℕ)
    (hstep : ∀ j : ℕ, ∀ y : E, ∀ a : U,
      Real.exp (γ * φ (k + j) * (c (y, a) - lam)) *
        (∫ z, Real.exp (w z) ∂P (y, a)) ^ φ (k + j) ≤
      Real.exp (φ (k + j) * w y))
    (n : ℕ) (x : E) (V : AdmissibleStrategy E U) :
    ∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
        φ (k + n) * w (ω n).1) ∂trajMeasure P x V ≤
      Real.exp (φ k * w x) := by
  let μ := trajMeasure P x V
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero]
    exact (integral_exp_discounted_zero P hw_meas (φ k) x V).le
  | succ n ih =>
    let G : (Π _ : Finset.Iic n, E × U) → ℝ := fun h ↦
      Real.exp (∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (h j) - lam))
    have hGm : Measurable G := by
      refine Real.continuous_exp.measurable.comp ?_
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
        measurable_const).const_mul _
    let B_sum : ℝ := ∑ j ∈ Finset.range (n + 1), |γ * φ (k + j)| * (‖c‖ + |lam|)
    have hGb : ∀ h, |G h| ≤ Real.exp B_sum := by
      intro h
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      let f_ext : ℕ → ℝ := fun j ↦
        if hj : j ≤ n then γ * φ (k + j) * (c (h ⟨j, Finset.mem_Iic.mpr hj⟩) - lam) else 0
      have hsum_eq :
          (∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (h j) - lam)) =
            ∑ j ∈ Finset.range (n + 1), f_ext j := by
        rw [← sum_Iic_eq_sum_range n f_ext]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f_ext]
        split_ifs with hjn
        · rfl
        · exact absurd (Finset.mem_Iic.mp j.2) hjn
      have hs1 : |∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (h j) - lam)| ≤ B_sum := by
        rw [hsum_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        dsimp only [f_ext]
        split_ifs with hj
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl)
        · rw [abs_zero]
          exact mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg c) (abs_nonneg _))
      exact (le_abs_self _).trans hs1
    have hgm : Measurable (fun y : E ↦ Real.exp (φ (k + (n + 1)) * w y)) :=
      Real.continuous_exp.measurable.comp (hw_meas.const_mul _)
    have hgb : ∀ y : E, |Real.exp (φ (k + (n + 1)) * w y)| ≤ Real.exp Cw := fun y ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc
        φ (k + (n + 1)) * w y ≤ 1 * Cw :=
          mul_le_mul (hφ.le_one _) (hw_bd y) (hw_nonneg y) zero_le_one
        _ = Cw := one_mul _
    have htower := integral_trajMeasure_mul_state P x V n hGm hGb hgm hgb
    have hprod_lhs :
        (fun ω : ℕ → E × U ↦
          G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
            Real.exp (φ (k + (n + 1)) * w (ω (n + 1)).1)) =
        fun ω : ℕ → E × U ↦
          Real.exp ((∑ j ∈ Finset.range (n + 1), γ * φ (k + j) * (c (ω j) - lam)) +
            φ (k + (n + 1)) * w (ω (n + 1)).1) := by
      ext ω
      dsimp only [G, Preorder.frestrictLe]
      rw [← Real.exp_add]
      congr 1
      change (∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (ω j.1) - lam)) +
        φ (k + (n + 1)) * w (ω (n + 1)).1 = _
      rw [sum_Iic_eq_sum_range n (fun j ↦ γ * φ (k + j) * (c (ω j) - lam))]
    rw [hprod_lhs] at htower
    have hint_rhs : Integrable (fun ω : ℕ → E × U ↦
        G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
          (∫ y, Real.exp (φ (k + (n + 1)) * w y) ∂P (ω n))) μ := by
      have hm_ker : Measurable (fun q : E × U ↦ ∫ y, Real.exp (φ (k + (n + 1)) * w y) ∂P q) :=
        ((hgm.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable
      refine Integrable.of_bound
        ((hGm.comp (Preorder.measurable_frestrictLe n)).mul
          (hm_ker.comp (measurable_pi_apply n))).aestronglyMeasurable
        (Real.exp B_sum * Real.exp Cw) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hGb _) ?_ (abs_nonneg _) (Real.exp_pos _).le
      exact (abs_integral_le_integral_abs).trans
        ((integral_mono (Integrable.of_bound hgm.aestronglyMeasurable (Real.exp Cw)
          (ae_of_all _ hgb)).abs (integrable_const (Real.exp Cw)) hgb).trans (by simp))
    have hint_prev : Integrable (fun ω : ℕ → E × U ↦
        Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
          φ (k + n) * w (ω n).1)) μ :=
      integrable_exp_discounted_potential P hφ c γ lam hw_meas hw_nonneg hw_bd k n x V
    have hstep_le :
        (∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
          (∫ y, Real.exp (φ (k + (n + 1)) * w y) ∂P (ω n)) ∂μ) ≤
        ∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
          φ (k + n) * w (ω n).1) ∂μ := by
      refine integral_mono hint_rhs hint_prev fun ω ↦ ?_
      have hanti : φ (k + (n + 1)) ≤ φ (k + n) :=
        hφ.antitone (Nat.add_le_add_left (Nat.le_succ n) k)
      have hholder := integral_exp_rpow_le_rpow_integral_exp (P (ω n)) hw_meas hw_nonneg hw_bd
        (hφ.nonneg _) (hφ.le_one _) hanti
      have hbell_n := hstep n (ω n).1 (ω n).2
      have hG_eq : G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) =
          Real.exp (∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) *
            Real.exp (γ * φ (k + n) * (c (ω n) - lam)) := by
        dsimp only [G, Preorder.frestrictLe]
        rw [← Real.exp_add]
        congr 1
        change (∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (ω j.1) - lam)) = _
        rw [sum_Iic_eq_sum_range n (fun j ↦ γ * φ (k + j) * (c (ω j) - lam)), Finset.sum_range_succ]
      rw [hG_eq, Real.exp_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_left hholder (Real.exp_pos _).le).trans hbell_n
    rw [htower]
    exact hstep_le.trans ih

omit [OpensMeasurableSpace E] [Nonempty E] in
/-- From the supermartingale inequality for $\gamma > 0$, every admissible strategy satisfies
$I_{k, x}^{\gamma, g}(V) \le \lambda$. -/
lemma riskDiscountValue_le_of_bellman_supermartingale [OpensMeasurableSpace (E × U)]
    [MeasurableSingletonClass E]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ)
    {w : E → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    {Cw : ℝ} (hw_bd : ∀ y, w y ≤ Cw)
    (hbell : ∀ y : E, ∀ a : U,
      (c (y, a) - lam) * γ + Real.log (∫ z, Real.exp (w z) ∂P (y, a)) ≤ w y)
    (k : ℕ) (x : E) (V : AdmissibleStrategy E U) :
    riskDiscountedReward P φ c γ k x V ≤ lam := by
  have hstep : ∀ j : ℕ, ∀ y : E, ∀ a : U,
      Real.exp (γ * φ (k + j) * (c (y, a) - lam)) *
        (∫ z, Real.exp (w z) ∂P (y, a)) ^ φ (k + j) ≤
      Real.exp (φ (k + j) * w y) := by
    intro j y a
    have h1 : Real.exp ((c (y, a) - lam) * γ) * ∫ z, Real.exp (w z) ∂P (y, a) ≤ Real.exp (w y) := by
      have hexp := Real.exp_le_exp.mpr (hbell y a)
      let wBM : BoundedMeasurable E :=
        { toFun := w
          measurable_toFun := hw_meas
          bdd_range := ⟨max Cw 0, fun z ↦ abs_le.mpr ⟨by linarith [hw_nonneg z, le_max_right Cw 0],
            (hw_bd z).trans (le_max_left Cw 0)⟩⟩ }
      rw [Real.exp_add, Real.exp_log (integral_exp_pos_bm (P (y, a)) wBM)] at hexp
      exact hexp
    have h2 := Real.rpow_le_rpow
      (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
      h1 (hφ.nonneg (k + j))
    rw [Real.mul_rpow (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ← Real.exp_mul, ← Real.exp_mul] at h2
    have harg1 : (c (y, a) - lam) * γ * φ (k + j) = γ * φ (k + j) * (c (y, a) - lam) := by ring
    have harg2 : w y * φ (k + j) = φ (k + j) * w y := by ring
    rwa [harg1, harg2] at h2
  have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
  rw [← hconst_lim]
  refine liminf_le_liminf_of_eventually_le_add (B := ‖c‖ + |lam|)
    (fun n ↦ (abs_riskDiscountPartial_le P hφ c hγ.ne' k x V n).trans
      (le_add_of_nonneg_right (abs_nonneg lam)))
    (fun _ ↦ le_add_of_nonneg_left (norm_nonneg c))
    (tendsto_const_mul_inv_of_tendsto_atTop
      (hφ.tendsto_partialSum_atTop k) (φ k * w x * γ⁻¹)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsum_pos := hφ.partialSum_pos k hn
  have hhs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
  let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
  have hYn_meas : Measurable Yn :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
  have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
    have hlow : Real.exp (-(γ * (discountPartialSum φ k n * ‖c‖))) ≤
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
      calc
        Real.exp (-(γ * (discountPartialSum φ k n * ‖c‖))) =
            ∫ _ω, Real.exp (-(γ * (discountPartialSum φ k n * ‖c‖))) ∂trajMeasure P x V := by simp
        _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
          integral_mono (integrable_const _) (integrable_exp_discounted_reward P hφ c γ k n x V)
            fun ω ↦ Real.exp_le_exp.mpr (by
              have hYn_ge : -(discountPartialSum φ k n * ‖c‖) ≤ Yn ω := by
                have hYn_le : |Yn ω| ≤ discountPartialSum φ k n * ‖c‖ := by
                  calc
                    |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
                        Finset.sum_le_sum fun j _ ↦ by
                          rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
                          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _)
                    _ = discountPartialSum φ k n * ‖c‖ := by
                        rw [← Finset.sum_mul, sum_range_discount_eq]
                exact (abs_le.mp hYn_le).1
              nlinarith)
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  have hsuper := integral_exp_discounted_supermartingale hφ c γ lam hw_meas hw_nonneg hw_bd
    k hstep n x V
  have hexp_bound : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
      Real.exp (γ * (discountPartialSum φ k n * lam) + φ k * w x) := by
    calc
      ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
        = (∫ ω, Real.exp (γ * Yn ω - γ * (discountPartialSum φ k n * lam)) ∂trajMeasure P x V) *
            Real.exp (γ * (discountPartialSum φ k n * lam)) := by
          rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; rw [← Real.exp_add]; congr 1; ring
      _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
            φ (k + n) * w (ω n).1) ∂trajMeasure P x V) *
            Real.exp (γ * (discountPartialSum φ k n * lam)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine integral_mono
            (Integrable.of_bound
              (Real.continuous_exp.measurable.comp
                ((hYn_meas.const_mul γ).sub measurable_const)).aestronglyMeasurable
              (Real.exp (γ * (discountPartialSum φ k n * ‖c‖) +
                |γ * (discountPartialSum φ k n * lam)|))
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_sub _ _).trans ?_))
                have hYn_le : |Yn ω| ≤ discountPartialSum φ k n * ‖c‖ := by
                  calc
                    |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
                        Finset.sum_le_sum fun j _ ↦ by
                          rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
                          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _)
                    _ = discountPartialSum φ k n * ‖c‖ := by
                        rw [← Finset.sum_mul, sum_range_discount_eq]
                rw [abs_mul, abs_of_pos hγ]
                nlinarith))
            (integrable_exp_discounted_potential P hφ c γ lam hw_meas hw_nonneg hw_bd k n x V)
            fun ω ↦ Real.exp_le_exp.mpr ?_
          have hsum_split : ∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam) =
              γ * Yn ω - γ * (discountPartialSum φ k n * lam) := by
            dsimp only [Yn]
            rw [← sum_range_discount_eq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          have hwn : 0 ≤ φ (k + n) * w (ω n).1 := mul_nonneg (hφ.nonneg _) (hw_nonneg _)
          linarith
      _ ≤ Real.exp (φ k * w x) * Real.exp (γ * (discountPartialSum φ k n * lam)) :=
          mul_le_mul_of_nonneg_right hsuper (Real.exp_pos _).le
      _ = Real.exp (γ * (discountPartialSum φ k n * lam) + φ k * w x) := by
          rw [← Real.exp_add]; congr 1; ring
  have hlog_le := Real.log_le_log hZ_pos hexp_bound
  rw [Real.log_exp] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (mul_pos hγ hsum_pos).le)
  refine hmul.trans ?_
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have halg : (γ * discountPartialSum φ k n)⁻¹ *
      (γ * (discountPartialSum φ k n * lam) + φ k * w x) =
      lam + (φ k * w x * γ⁻¹) * (discountPartialSum φ k n)⁻¹ := by
    field_simp [hγ_ne, hhs_ne]
  exact halg.le

/-- **Theorem 4** (`Ge.tex`, `\label{thm4}`): Under `(A.1)`, `(A.2)`, and either `(B.1)` for
$\gamma > 0$ or `(B.2)` for $\gamma > 0$ satisfying `(B.2)`, the optimal general-discount
risk-sensitive value is bounded above by the ergodic risk-sensitive optimal value $\lambda^\gamma$:
$$v^{\gamma, g}(k, x) = \sup_V I_{k, x}^{\gamma, g}(V) \le \lambda^\gamma.$$ -/
theorem thm4 [CompactSpace U] [Nonempty U] [BorelSpace U] [OpensMeasurableSpace (E × U)]
    [MeasurableSingletonClass E]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hreg : RiskBellmanRegime P c Δ γ)
    (k : ℕ) (x : E) :
    ∃ (w : E →ᵇ ℝ) (lam : ℝ),
      (∀ y : E,
        w y = ⨆ a : U, ((c (y, a) - lam) * γ + Real.log (∫ z, Real.exp (w z) ∂P (y, a)))) ∧
      riskValue P c γ x = lam ∧
      riskDiscountedValue P φ c γ k x ≤ lam := by
  obtain ⟨w, lam, _, _, _, _, _, _, hbell, _, hval⟩ := cor6 hA1 hA2 c hγ.ne' hreg
  let m : ℝ := ⨅ y : E, w y
  let w0 : E → ℝ := fun y ↦ w y - m
  have hw0_meas : Measurable w0 := w.continuous.measurable.sub measurable_const
  have hw0_nonneg : ∀ y : E, 0 ≤ w0 y := fun y ↦
    sub_nonneg.mpr (ciInf_le w.isBounded_range.bddBelow y)
  have hw0_bd : ∀ y : E, w0 y ≤ ‖w‖ + |m| := fun y ↦
    (abs_le.mp ((abs_sub _ _).trans (add_le_add (w.norm_coe_le_norm y) le_rfl))).2
  have hbell0 : ∀ y : E, ∀ a : U,
      (c (y, a) - lam) * γ + Real.log (∫ z, Real.exp (w0 z) ∂P (y, a)) ≤ w0 y := by
    intro y a
    have hb := hbell y
    simp only [hγ, ↓reduceIte] at hb
    have hcont_a : Continuous (fun b : U ↦
        (c (y, b) - lam) * γ + Real.log (∫ z, Real.exp (w z) ∂P (y, b))) := by
      refine ((c.continuous.comp (continuous_const.prodMk continuous_id)).sub
        continuous_const |>.mul continuous_const).add ?_
      let expW : E →ᵇ ℝ :=
        { toFun := fun z ↦ Real.exp (w z)
          continuous_toFun := Real.continuous_exp.comp w.continuous
          map_bounded' := ⟨2 * Real.exp ‖w‖, fun z₁ z₂ ↦ by
            rw [Real.dist_eq]
            have h1 : |Real.exp (w z₁)| ≤ Real.exp ‖w‖ := by
              rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr ((le_abs_self _).trans (w.norm_coe_le_norm z₁))
            have h2 : |Real.exp (w z₂)| ≤ Real.exp ‖w‖ := by
              rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr ((le_abs_self _).trans (w.norm_coe_le_norm z₂))
            linarith [abs_sub (Real.exp (w z₁)) (Real.exp (w z₂))]⟩ }
      exact ((hA2 expW).comp (continuous_const.prodMk continuous_id)).log
        fun b ↦ (integral_exp_pos (P (y, b)) w).ne'
    have hbdd : BddAbove (Set.range fun b : U ↦
        (c (y, b) - lam) * γ + Real.log (∫ z, Real.exp (w z) ∂P (y, b))) := by
      simpa using isCompact_univ.bddAbove_image hcont_a.continuousOn
    have hle := (le_ciSup hbdd a).trans_eq hb.symm
    let w0_bcf : E →ᵇ ℝ := w - BoundedContinuousFunction.const E m
    have hw_shift : w = w0_bcf + BoundedContinuousFunction.const E m := by ext z; simp [w0_bcf]
    rw [hw_shift, log_integral_exp_add_const (P (y, a)) w0_bcf m] at hle
    rw [← hw_shift] at hle
    dsimp only [w0, w0_bcf] at hle ⊢
    simp only [FunLike.coe_sub, BoundedContinuousFunction.const_apply, Pi.sub_apply] at hle
    linarith
  refine ⟨w, lam, ?_, (hval x).1, ?_⟩
  · intro y
    have hb := hbell y
    simp only [hγ, ↓reduceIte] at hb
    exact hb
  · rw [riskDiscountedValue_def]
    have hnonempty : Nonempty (AdmissibleStrategy E U) :=
      ⟨AdmissibleStrategy.ofStationary (fun _ ↦ Classical.arbitrary U) measurable_const⟩
    refine ciSup_le fun V ↦
      riskDiscountValue_le_of_bellman_supermartingale hφ c hγ lam hw0_meas hw0_nonneg hw0_bd
        hbell0 k x V

omit [OpensMeasurableSpace E] [Nonempty E] in
/-- Supermartingale upper bound specialized to a stationary Markov strategy `u : E → U`
(`Ge.tex`, Corollary `\ref{cor8}`). -/
lemma integral_exp_discounted_supermartingale_ofStationary [OpensMeasurableSpace (E × U)]
    [MeasurableSingletonClass E] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (γ lam : ℝ) {w : E → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    {Cw : ℝ} (hw_bd : ∀ y, w y ≤ Cw)
    (u : E → U) (hu : Measurable u)
    (k : ℕ)
    (hstep : ∀ j : ℕ, ∀ y : E,
      Real.exp (γ * φ (k + j) * (c (y, u y) - lam)) *
        (∫ z, Real.exp (w z) ∂P (y, u y)) ^ φ (k + j) ≤
      Real.exp (φ (k + j) * w y))
    (n : ℕ) (x : E) :
    ∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
        φ (k + n) * w (ω n).1) ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) ≤
      Real.exp (φ k * w x) := by
  let V := AdmissibleStrategy.ofStationary u hu
  let μ := trajMeasure P x V
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero]
    exact (integral_exp_discounted_zero P hw_meas (φ k) x V).le
  | succ n ih =>
    let G : (Π _ : Finset.Iic n, E × U) → ℝ := fun h ↦
      Real.exp (∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (h j) - lam))
    have hGm : Measurable G := by
      refine Real.continuous_exp.measurable.comp ?_
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
        measurable_const).const_mul _
    let B_sum : ℝ := ∑ j ∈ Finset.range (n + 1), |γ * φ (k + j)| * (‖c‖ + |lam|)
    have hGb : ∀ h, |G h| ≤ Real.exp B_sum := by
      intro h
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      let f_ext : ℕ → ℝ := fun j ↦
        if hj : j ≤ n then γ * φ (k + j) * (c (h ⟨j, Finset.mem_Iic.mpr hj⟩) - lam) else 0
      have hsum_eq :
          (∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (h j) - lam)) =
            ∑ j ∈ Finset.range (n + 1), f_ext j := by
        rw [← sum_Iic_eq_sum_range n f_ext]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f_ext]
        split_ifs with hjn
        · rfl
        · exact absurd (Finset.mem_Iic.mp j.2) hjn
      have hs1 : |∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (h j) - lam)| ≤ B_sum := by
        rw [hsum_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        dsimp only [f_ext]
        split_ifs with hj
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl)
        · rw [abs_zero]
          exact mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg c) (abs_nonneg _))
      exact (le_abs_self _).trans hs1
    have hgm : Measurable (fun y : E ↦ Real.exp (φ (k + (n + 1)) * w y)) :=
      Real.continuous_exp.measurable.comp (hw_meas.const_mul _)
    have hgb : ∀ y : E, |Real.exp (φ (k + (n + 1)) * w y)| ≤ Real.exp Cw := fun y ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc
        φ (k + (n + 1)) * w y ≤ 1 * Cw :=
          mul_le_mul (hφ.le_one _) (hw_bd y) (hw_nonneg y) zero_le_one
        _ = Cw := one_mul _
    have htower := integral_trajMeasure_mul_state P x V n hGm hGb hgm hgb
    have hprod_lhs :
        (fun ω : ℕ → E × U ↦
          G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
            Real.exp (φ (k + (n + 1)) * w (ω (n + 1)).1)) =
        fun ω : ℕ → E × U ↦
          Real.exp ((∑ j ∈ Finset.range (n + 1), γ * φ (k + j) * (c (ω j) - lam)) +
            φ (k + (n + 1)) * w (ω (n + 1)).1) := by
      ext ω
      dsimp only [G, Preorder.frestrictLe]
      rw [← Real.exp_add]
      congr 1
      change (∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (ω j.1) - lam)) +
        φ (k + (n + 1)) * w (ω (n + 1)).1 = _
      rw [sum_Iic_eq_sum_range n (fun j ↦ γ * φ (k + j) * (c (ω j) - lam))]
    rw [hprod_lhs] at htower
    have hint_rhs : Integrable (fun ω : ℕ → E × U ↦
        G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
          (∫ y, Real.exp (φ (k + (n + 1)) * w y) ∂P (ω n))) μ := by
      have hm_ker : Measurable (fun q : E × U ↦ ∫ y, Real.exp (φ (k + (n + 1)) * w y) ∂P q) :=
        ((hgm.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable
      refine Integrable.of_bound
        ((hGm.comp (Preorder.measurable_frestrictLe n)).mul
          (hm_ker.comp (measurable_pi_apply n))).aestronglyMeasurable
        (Real.exp B_sum * Real.exp Cw) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hGb _) ?_ (abs_nonneg _) (Real.exp_pos _).le
      exact (abs_integral_le_integral_abs).trans
        ((integral_mono (Integrable.of_bound hgm.aestronglyMeasurable (Real.exp Cw)
          (ae_of_all _ hgb)).abs (integrable_const (Real.exp Cw)) hgb).trans (by simp))
    have hint_prev : Integrable (fun ω : ℕ → E × U ↦
        Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
          φ (k + n) * w (ω n).1)) μ :=
      integrable_exp_discounted_potential P hφ c γ lam hw_meas hw_nonneg hw_bd k n x V
    have hae_n : ∀ᵐ ω ∂μ, (ω n).2 = u (ω n).1 :=
      trajMeasure_ae_ofMarkov P x 0 (fun _ ↦ u) (fun _ ↦ hu) n
    have hstep_le :
        (∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
          (∫ y, Real.exp (φ (k + (n + 1)) * w y) ∂P (ω n)) ∂μ) ≤
        ∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
          φ (k + n) * w (ω n).1) ∂μ := by
      refine integral_mono_ae hint_rhs hint_prev ?_
      filter_upwards [hae_n] with ω hωn
      have hpair_eq : ω n = ((ω n).1, u (ω n).1) := Prod.ext rfl hωn
      have hanti : φ (k + (n + 1)) ≤ φ (k + n) :=
        hφ.antitone (Nat.add_le_add_left (Nat.le_succ n) k)
      have hholder := integral_exp_rpow_le_rpow_integral_exp (P (ω n)) hw_meas hw_nonneg hw_bd
        (hφ.nonneg _) (hφ.le_one _) hanti
      have hbell_n := hstep n (ω n).1
      rw [← hpair_eq] at hbell_n
      have hG_eq : G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) =
          Real.exp (∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) *
            Real.exp (γ * φ (k + n) * (c (ω n) - lam)) := by
        dsimp only [G, Preorder.frestrictLe]
        rw [← Real.exp_add]
        congr 1
        change (∑ j : Finset.Iic n, γ * φ (k + j.1) * (c (ω j.1) - lam)) = _
        rw [sum_Iic_eq_sum_range n (fun j ↦ γ * φ (k + j) * (c (ω j) - lam)), Finset.sum_range_succ]
      rw [hG_eq, Real.exp_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_left hholder (Real.exp_pos _).le).trans hbell_n
    rw [htower]
    exact hstep_le.trans ih

omit [OpensMeasurableSpace E] [Nonempty E] in
lemma riskDiscountedReward_le_of_stationary_bellman [OpensMeasurableSpace (E × U)]
    [MeasurableSingletonClass E] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ)
    {w : E → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    {Cw : ℝ} (hw_bd : ∀ y, w y ≤ Cw)
    (u : E → U) (hu : Measurable u)
    (k : ℕ)
    (hstep : ∀ j : ℕ, ∀ y : E,
      Real.exp (γ * φ (k + j) * (c (y, u y) - lam)) *
        (∫ z, Real.exp (w z) ∂P (y, u y)) ^ φ (k + j) ≤
      Real.exp (φ (k + j) * w y))
    (x : E) :
    riskDiscountedReward P φ c γ k x (AdmissibleStrategy.ofStationary u hu) ≤ lam := by
  let V := AdmissibleStrategy.ofStationary u hu
  have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
  rw [← hconst_lim]
  refine liminf_le_liminf_of_eventually_le_add (B := ‖c‖ + |lam|)
    (fun n ↦ (abs_riskDiscountPartial_le P hφ c hγ.ne' k x V n).trans
      (le_add_of_nonneg_right (abs_nonneg lam)))
    (fun _ ↦ le_add_of_nonneg_left (norm_nonneg c))
    (tendsto_const_mul_inv_of_tendsto_atTop
      (hφ.tendsto_partialSum_atTop k) (φ k * w x * γ⁻¹)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsum_pos := hφ.partialSum_pos k hn
  have hhs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
  let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
  have hYn_meas : Measurable Yn :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
  have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
    have hlow : Real.exp (-(γ * (discountPartialSum φ k n * ‖c‖))) ≤
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
      calc
        Real.exp (-(γ * (discountPartialSum φ k n * ‖c‖))) =
            ∫ _ω, Real.exp (-(γ * (discountPartialSum φ k n * ‖c‖))) ∂trajMeasure P x V := by simp
        _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
          integral_mono (integrable_const _) (integrable_exp_discounted_reward P hφ c γ k n x V)
            fun ω ↦ Real.exp_le_exp.mpr (by
              have hYn_ge : -(discountPartialSum φ k n * ‖c‖) ≤ Yn ω := by
                have hYn_le : |Yn ω| ≤ discountPartialSum φ k n * ‖c‖ := by
                  calc
                    |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
                        Finset.sum_le_sum fun j _ ↦ by
                          rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
                          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _)
                    _ = discountPartialSum φ k n * ‖c‖ := by
                        rw [← Finset.sum_mul, sum_range_discount_eq]
                exact (abs_le.mp hYn_le).1
              nlinarith)
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  have hsuper := integral_exp_discounted_supermartingale_ofStationary hφ c γ lam hw_meas hw_nonneg
    hw_bd u hu k hstep n x
  have hexp_bound : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
      Real.exp (γ * (discountPartialSum φ k n * lam) + φ k * w x) := by
    calc
      ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
        = (∫ ω, Real.exp (γ * Yn ω - γ * (discountPartialSum φ k n * lam)) ∂trajMeasure P x V) *
            Real.exp (γ * (discountPartialSum φ k n * lam)) := by
          rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; rw [← Real.exp_add]; congr 1; ring
      _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam)) +
            φ (k + n) * w (ω n).1) ∂trajMeasure P x V) *
            Real.exp (γ * (discountPartialSum φ k n * lam)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine integral_mono
            (Integrable.of_bound
              (Real.continuous_exp.measurable.comp
                ((hYn_meas.const_mul γ).sub measurable_const)).aestronglyMeasurable
              (Real.exp (γ * (discountPartialSum φ k n * ‖c‖) +
                |γ * (discountPartialSum φ k n * lam)|))
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_sub _ _).trans ?_))
                have hYn_le : |Yn ω| ≤ discountPartialSum φ k n * ‖c‖ := by
                  calc
                    |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
                        Finset.sum_le_sum fun j _ ↦ by
                          rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
                          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _)
                    _ = discountPartialSum φ k n * ‖c‖ := by
                        rw [← Finset.sum_mul, sum_range_discount_eq]
                rw [abs_mul, abs_of_pos hγ]
                nlinarith))
            (integrable_exp_discounted_potential P hφ c γ lam hw_meas hw_nonneg hw_bd k n x V)
            fun ω ↦ Real.exp_le_exp.mpr ?_
          have hsum_split : ∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam) =
              γ * Yn ω - γ * (discountPartialSum φ k n * lam) := by
            dsimp only [Yn]
            rw [← sum_range_discount_eq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          have hwn : 0 ≤ φ (k + n) * w (ω n).1 := mul_nonneg (hφ.nonneg _) (hw_nonneg _)
          linarith
      _ ≤ Real.exp (φ k * w x) * Real.exp (γ * (discountPartialSum φ k n * lam)) :=
          mul_le_mul_of_nonneg_right hsuper (Real.exp_pos _).le
      _ = Real.exp (γ * (discountPartialSum φ k n * lam) + φ k * w x) := by
          rw [← Real.exp_add]; congr 1; ring
  have hlog_le := Real.log_le_log hZ_pos hexp_bound
  rw [Real.log_exp] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (mul_pos hγ hsum_pos).le)
  refine hmul.trans ?_
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have halg : (γ * discountPartialSum φ k n)⁻¹ *
      (γ * (discountPartialSum φ k n * lam) + φ k * w x) =
      lam + (φ k * w x * γ⁻¹) * (discountPartialSum φ k n)⁻¹ := by
    field_simp [hγ_ne, hhs_ne]
  exact halg.le

end PositiveRiskBounds

section PositiveRiskStationary

variable {E U : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  [Nonempty E] [MetricSpace U] [MeasurableSpace U]

/-- **Corollary 8** (`Ge.tex`, `\label{cor8}`): Under `(A.1)` and either action-uniform `(B.1)`
for $\gamma > 0$ or `(B.2)` for $\gamma > 0$ satisfying `(B.2)`, for any measurable stationary
Markov control $u : E \to U$,
$$I_{k, x}^{\gamma, g}(u) \le \lambda^{u, \gamma} = I_x^\gamma(u).$$ -/
theorem cor8 [CompactSpace U] [Nonempty U] [BorelSpace U] [MeasurableSingletonClass E]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    (c : (E × U) →ᵇ ℝ) {γ : ℝ} (hγ : 0 < γ) (hreg : RiskPoissonRegime P c Δ γ)
    (u : E → U) (hu : Measurable u) (k : ℕ) (x : E) :
    riskDiscountedReward P φ c γ k x (AdmissibleStrategy.ofStationary u hu) ≤
      riskReward P c γ x (AdmissibleStrategy.ofStationary u hu) := by
  obtain ⟨w, lam, hw_inf, hpois, _, _, havg⟩ := cor7 hA1 c hγ.ne' hreg u hu
  rw [(havg x).1]
  have hw_nonneg : ∀ y : E, 0 ≤ w y := by
    intro y
    rw [← hw_inf]
    exact ciInf_le w.bddBelow_range y
  have hstep : ∀ j : ℕ, ∀ y : E,
      Real.exp (γ * φ (k + j) * (c (y, u y) - lam)) *
        (∫ z, Real.exp (w z) ∂P (y, u y)) ^ φ (k + j) ≤
      Real.exp (φ (k + j) * w y) := by
    intro j y
    have h1 : Real.exp ((c (y, u y) - lam) * γ) * ∫ z, Real.exp (w z) ∂P (y, u y) ≤
        Real.exp (w y) := (hpois y).symm.le
    have h2 := Real.rpow_le_rpow
      (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
      h1 (hφ.nonneg (k + j))
    rw [Real.mul_rpow (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ← Real.exp_mul, ← Real.exp_mul] at h2
    have harg1 : (c (y, u y) - lam) * γ * φ (k + j) = γ * φ (k + j) * (c (y, u y) - lam) := by ring
    have harg2 : w y * φ (k + j) = φ (k + j) * w y := by ring
    rwa [harg1, harg2] at h2
  exact riskDiscountedReward_le_of_stationary_bellman hφ c hγ lam w.measurable_toFun hw_nonneg
    (fun y ↦ (le_abs_self _).trans (w.abs_coe_le_supNorm y)) u hu k hstep x

/-! ### 3. Telescoping Identity for Optimal Stationary Strategies (`Remark 5`) -/

/-- Telescoping remainder expectation $d_k^{m+1}$ in Remark `\ref{rem5}` (`Ge.tex`, line 684). -/
def rem5Factor
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (w : E →ᵇ ℝ) (k : ℕ) (x : E)
    (u : E → U) (hu : Measurable u) (m : ℕ) : ℝ :=
  ∫ ω,
    ((∫ z, Real.exp (w z) ∂P ((ω m).1, u (ω m).1)) ^ φ (k + m))⁻¹ *
      ∏ j ∈ Finset.range m,
        (Real.exp (φ (k + j + 1) * w (ω (j + 1)).1) /
          (∫ z, Real.exp (w z) ∂P ((ω j).1, u (ω j).1)) ^ φ (k + j))
    ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)

omit [PolishSpace E] [Nonempty E] in
/-- **Remark 5** (`Ge.tex`, `\label{rem5}`): For a stationary optimal policy $\hat{u}$ solving
the positive-risk ergodic Bellman equation `\eqref{B4p}`, the $(m+1)$-step exponential discounted
reward expectation factors identically as
$$\mathbb{E}_x^{\hat{u}}\left[\exp\left(\gamma \sum_{i=k}^{k+m} \phi(i)
  c(X_{i-k}, \hat{u}(X_{i-k}))\right)\right]
  = e^{\lambda^\gamma \gamma \sum_{i=k}^{k+m} \phi(i)} e^{\phi(k) w^\gamma(x)} d_k^{m+1}.$$ -/
theorem rem5 [MeasurableSingletonClass E] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (w : E →ᵇ ℝ) (lam : ℝ) (u : E → U) (hu : Measurable u)
    (hbell_u : ∀ y : E,
      w y = (c (y, u y) - lam) * γ + Real.log (∫ z, Real.exp (w z) ∂P (y, u y)))
    (k m : ℕ) (x : E) :
    ∫ ω, Real.exp (γ * ∑ j ∈ Finset.range (m + 1), φ (k + j) * c (ω j))
        ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) =
      Real.exp (lam * γ * discountPartialSum φ k (m + 1)) *
        Real.exp (φ k * w x) * rem5Factor P φ w k x u hu m := by
  let μ := trajMeasure P x (AdmissibleStrategy.ofStationary u hu)
  have hmap0 : μ.map (fun ω : ℕ → E × U ↦ (ω 0).1) = Measure.dirac x :=
    trajMeasure_map_state_zero P x (AdmissibleStrategy.ofStationary u hu)
  have hae_x0 : ∀ᵐ ω ∂μ, (ω 0).1 = x := by
    have hsingleton : MeasurableSet ({x} : Set E) := measurableSet_singleton x
    have hmeas0 : Measurable (fun ω : ℕ → E × U ↦ (ω 0).1) :=
      measurable_fst.comp (measurable_pi_apply 0)
    have hm1 : μ ((fun ω : ℕ → E × U ↦ (ω 0).1) ⁻¹' {x}) = (Measure.dirac x) {x} := by
      have hm_eval : (μ.map (fun ω : ℕ → E × U ↦ (ω 0).1)) {x} =
          μ ((fun ω : ℕ → E × U ↦ (ω 0).1) ⁻¹' {x}) :=
        Measure.map_apply hmeas0 hsingleton
      rw [← hm_eval, hmap0]
    rw [Measure.dirac_apply' x hsingleton, Set.indicator_of_mem (Set.mem_singleton x)] at hm1
    rw [ae_iff]
    have hcomp : {ω : ℕ → E × U | ¬(ω 0).1 = x} =
        ((fun ω : ℕ → E × U ↦ (ω 0).1) ⁻¹' {x})ᶜ := by ext ω; simp
    rw [hcomp, prob_compl_eq_one_sub (hmeas0 hsingleton), hm1]
    simp
  have hae_act : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range (m + 1), (ω j).2 = u (ω j).1 := by
    have h1 : ∀ j ∈ Finset.range (m + 1), ∀ᵐ ω ∂μ, (ω j).2 = u (ω j).1 := fun j _ ↦
      trajMeasure_ae_ofMarkov P x 0 (fun _ ↦ u) (fun _ ↦ hu) j
    exact (MeasureTheory.ae_ball_iff (Finset.countable_toSet _)).mpr h1
  have hstep_id : ∀ j : ℕ, ∀ y : E,
      Real.exp (γ * φ (k + j) * (c (y, u y) - lam)) =
        Real.exp (φ (k + j) * w y) /
          (∫ z, Real.exp (w z) ∂P (y, u y)) ^ φ (k + j) := by
    intro j y
    have hZ_pos := integral_exp_pos (P (y, u y)) w
    have h1 : Real.exp ((c (y, u y) - lam) * γ) * ∫ z, Real.exp (w z) ∂P (y, u y) =
        Real.exp (w y) := by
      have hexp := congrArg Real.exp (hbell_u y)
      rw [Real.exp_add, Real.exp_log hZ_pos] at hexp
      exact hexp.symm
    have h2 := congrArg (fun t : ℝ ↦ t ^ φ (k + j)) h1
    rw [Real.mul_rpow (Real.exp_pos _).le hZ_pos.le, ← Real.exp_mul, ← Real.exp_mul] at h2
    have harg1 : (c (y, u y) - lam) * γ * φ (k + j) = γ * φ (k + j) * (c (y, u y) - lam) := by ring
    have harg2 : w y * φ (k + j) = φ (k + j) * w y := by ring
    rw [harg1, harg2] at h2
    exact eq_div_of_mul_eq (Real.rpow_pos_of_pos hZ_pos _).ne' h2
  have hae_eq :
      (fun ω : ℕ → E × U ↦
        Real.exp (γ * ∑ j ∈ Finset.range (m + 1), φ (k + j) * c (ω j))) =ᵐ[μ]
      fun ω : ℕ → E × U ↦
        (Real.exp (lam * γ * discountPartialSum φ k (m + 1)) * Real.exp (φ k * w x)) *
          (((∫ z, Real.exp (w z) ∂P ((ω m).1, u (ω m).1)) ^ φ (k + m))⁻¹ *
            ∏ j ∈ Finset.range m,
              (Real.exp (φ (k + j + 1) * w (ω (j + 1)).1) /
                (∫ z, Real.exp (w z) ∂P ((ω j).1, u (ω j).1)) ^ φ (k + j))) := by
    filter_upwards [hae_x0, hae_act] with ω hx0 hact
    have hsum_split :
        γ * ∑ j ∈ Finset.range (m + 1), φ (k + j) * c (ω j) =
          lam * γ * discountPartialSum φ k (m + 1) +
            ∑ j ∈ Finset.range (m + 1), γ * φ (k + j) * (c ((ω j).1, u (ω j).1) - lam) := by
      rw [← sum_range_discount_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpair : ω j = ((ω j).1, u (ω j).1) := Prod.ext rfl (hact j hj)
      rw [hpair]
      ring
    rw [hsum_split, Real.exp_add, Real.exp_sum]
    simp_rw [hstep_id]
    let a : ℕ → ℝ := fun j ↦ Real.exp (φ (k + j) * w (ω j).1)
    let b : ℕ → ℝ := fun j ↦ (∫ z, Real.exp (w z) ∂P ((ω j).1, u (ω j).1)) ^ φ (k + j)
    change Real.exp (lam * γ * discountPartialSum φ k (m + 1)) *
        (∏ j ∈ Finset.range (m + 1), (a j / b j)) =
      (Real.exp (lam * γ * discountPartialSum φ k (m + 1)) * Real.exp (φ k * w x)) *
        ((b m)⁻¹ * ∏ j ∈ Finset.range m, (a (j + 1) / b j))
    have hprod_div : ∏ j ∈ Finset.range (m + 1), (a j / b j) =
        (∏ j ∈ Finset.range (m + 1), a j) / (∏ j ∈ Finset.range (m + 1), b j) :=
      Finset.prod_div_distrib a b
    have hprod_a : ∏ j ∈ Finset.range (m + 1), a j = a 0 * ∏ j ∈ Finset.range m, a (j + 1) := by
      rw [Finset.prod_range_succ' a m, mul_comm]
    have hprod_b : ∏ j ∈ Finset.range (m + 1), b j = (∏ j ∈ Finset.range m, b j) * b m :=
      Finset.prod_range_succ b m
    have hprod_shift :
        (∏ j ∈ Finset.range m, a (j + 1)) / (∏ j ∈ Finset.range m, b j) =
          ∏ j ∈ Finset.range m, (a (j + 1) / b j) :=
      (Finset.prod_div_distrib (s := Finset.range m) (f := fun j ↦ a (j + 1)) (g := b)).symm
    have ha0 : a 0 = Real.exp (φ k * w x) := by dsimp only [a]; rw [hx0, Nat.add_zero]
    rw [hprod_div, hprod_a, hprod_b, ha0, div_eq_mul_inv, mul_inv, ← hprod_shift, div_eq_mul_inv]
    ring
  rw [integral_congr_ae hae_eq, integral_const_mul]
  rfl

end PositiveRiskStationary

end Papers.arxiv_2306_14224
