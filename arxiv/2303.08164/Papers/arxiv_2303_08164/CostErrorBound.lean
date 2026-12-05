module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.StepErrorDecomposition
public import Papers.arxiv_2303_08164.WlsEstimator

/-!
# Proposition 2: Cost Error Bound upon Loss of Persistent Excitation

Formalization of the repaired Proposition 2 cost-error bounds from Section VI
(`ACC_2023_Extended_Voltage_control.tex`, lines 699–739, `\label{excitation_loss}` = eq (47),
`\label{prop_result}` = eq (48) at line 715) of Domínguez-García, Zholbaryssov, Amuda, and Ajala,
*An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
Distribution Networks* (`arXiv:2303.08164v1`), together with a two-bus, two-DER non-vacuity
witness and two small compiled-source statement-discrepancy counterexamples (Section IV Footnote 1
at `k = m`, and Section V eq (33)):

1. **Repaired Proposition 2**:
   - `Papers.arxiv_2303_08164.norm_lt_sqrt_mul_of_posDef_sub_wlsGram`: step-norm bound
     `‖dq T‖ < √(m * α)` from the excitation-loss condition `\label{excitation_loss}` (eq (47)).
   - `Papers.arxiv_2303_08164.eq_of_lt_boxClamp_lt`: interiority unwrapping lemma for `boxClamp`.
   - `Papers.arxiv_2303_08164.prop2_cost_bound_prev`,
     `Papers.arxiv_2303_08164.prop2_cost_bound_prev_of_gamma_le_one`,
     `Papers.arxiv_2303_08164.prop2_cost_bound_prev_of_seq`,
     `Papers.arxiv_2303_08164.prop2_cost_bound_prev_onlineFeedbackNext`,
     `Papers.arxiv_2303_08164.prop2_cost_bound_prev_internal`: repaired bounds on
     `f(q_{T-1}) - f(q^*)`.
   - `Papers.arxiv_2303_08164.prop2_cost_bound_curr`,
     `Papers.arxiv_2303_08164.prop2_cost_bound_curr_of_seq`,
     `Papers.arxiv_2303_08164.prop2_cost_bound_curr_onlineFeedbackNext`,
     `Papers.arxiv_2303_08164.prop2_cost_bound_curr_internal`: repaired bounds on
     `f(q_T) - f(q^*)` incorporating the gradient Lipschitz increment.
   - `Papers.arxiv_2303_08164.exists_prop2_repaired_nontrivial_witness`: concrete two-bus, two-DER
     (`n = 2, m = 2, d = 2`) non-diagonal witness satisfying all hypotheses and conclusions of
     repaired Proposition 2 (both `onlineFeedbackNext true` and internal-projection `pe = false`
     with nonzero `αPert` and `ν`).
2. **Additional compiled-source statement-discrepancy counterexamples**:
   - `Papers.arxiv_2303_08164.exists_wlsGram_singular_at_m_of_isPersistentlyExciting`: refutes
     Section IV (line 298), showing Footnote 1 persistent excitation plus `k = m = 2` need not
     make `wlsGram lam dq 2` invertible (`IsUnit`) or positive definite.
   - `exists_eq33_box_exit_counterexample`: refutes Section V eq (33), showing that bounding `-γ
     α ν` with random `α`
     rather than `±γ b ν` permits box violation when `α < 0`.

## Main declarations

- `Papers.arxiv_2303_08164.norm_lt_sqrt_mul_of_posDef_sub_wlsGram`
- `Papers.arxiv_2303_08164.eq_of_lt_boxClamp_lt`
- `Papers.arxiv_2303_08164.prop2_cost_bound_prev`
- `Papers.arxiv_2303_08164.prop2_cost_bound_prev_of_gamma_le_one`
- `Papers.arxiv_2303_08164.prop2_cost_bound_curr`
- `Papers.arxiv_2303_08164.prop2_cost_bound_prev_of_seq`
- `Papers.arxiv_2303_08164.prop2_cost_bound_curr_of_seq`
- `Papers.arxiv_2303_08164.prop2_cost_bound_prev_onlineFeedbackNext`
- `Papers.arxiv_2303_08164.prop2_cost_bound_curr_onlineFeedbackNext`
- `Papers.arxiv_2303_08164.prop2_cost_bound_prev_internal`
- `Papers.arxiv_2303_08164.prop2_cost_bound_curr_internal`
- `Papers.arxiv_2303_08164.exists_prop2_repaired_nontrivial_witness`
- `Papers.arxiv_2303_08164.exists_wlsGram_singular_at_m_of_isPersistentlyExciting`
- `Papers.arxiv_2303_08164.exists_eq33_box_exit_counterexample`

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):

- Section IV (line 298, Footnote 1):
  `Papers.arxiv_2303_08164.exists_wlsGram_singular_at_m_of_isPersistentlyExciting`.
- Section V (line 381, eq (33)):
  `Papers.arxiv_2303_08164.exists_eq33_box_exit_counterexample`.
- Section VI (lines 488–492, 707–739, `\label{excitation_loss}` = eq (47),
  `\label{prop_result}` = eq (48) at line 715):
  `Papers.arxiv_2303_08164.norm_lt_sqrt_mul_of_posDef_sub_wlsGram`,
  `Papers.arxiv_2303_08164.eq_of_lt_boxClamp_lt`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_prev`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_prev_of_gamma_le_one`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_curr`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_prev_of_seq`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_curr_of_seq`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_prev_onlineFeedbackNext`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_curr_onlineFeedbackNext`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_prev_internal`,
  `Papers.arxiv_2303_08164.prop2_cost_bound_curr_internal`,
  `Papers.arxiv_2303_08164.exists_prop2_repaired_nontrivial_witness`.

## Formalization notes

- **Repaired Proposition 2**: Replaces `(u - l)` by `‖u - l‖`, aligns the gradient and step
  error to step `T - 1` (with `γ_T` dividing only `√(m * α)` in general, or the full numerator
  when `γ_T ≤ 1`), and adds the gradient Lipschitz increment `‖Sφᵀ Sφ‖ * √(m * α)` when
  bounding `f(q_T) - f(q^*)` directly.
- **Persistent excitation window vs `k ≥ m`**: Footnote 1 guarantees invertibility from some
  shifted horizon, not necessarily at `k = m`.
- **Box-feasibility constraint eq (33)**: The constraint must use symmetric amplitude `±b_k`
  rather than sampled `α_k` when `α_k < 0`.
-/

public section

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_08164

section Proposition2

variable {n m d : ℕ}

/-- Under the excitation-loss condition `(α • 1 - wlsGram lam dq T).PosDef` with `0 < m`,
`0 ≤ lam`, and `0 < T`, the final increment norm satisfies `‖WithLp.toLp 2 (dq T)‖ < √(m * α)`. -/
theorem norm_lt_sqrt_mul_of_posDef_sub_wlsGram {m : ℕ} (hm : 0 < m) {lam α : ℝ}
    (hlam : 0 ≤ lam) (dq : ℕ → Fin m → ℝ) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef) :
    ‖WithLp.toLp 2 (dq T)‖ < Real.sqrt ((m : ℝ) * α) := by
  have htr_pos : 0 < (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).trace := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply]
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let ei : Fin m → ℝ := Pi.single i 1
    have hei : ei ≠ 0 := fun h ↦ by
      have h0 := congrFun h i
      simp [ei] at h0
    have hpos := hloss.dotProduct_mulVec_pos hei
    simpa [ei, star_trivial, dotProduct_single, Matrix.mulVec_single] using hpos
  have htr_diff : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).trace =
      (m : ℝ) * α - ∑ l ∈ Finset.Icc 1 T, lam ^ (T - l) * ‖WithLp.toLp 2 (dq l)‖ ^ 2 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, mul_comm α (m : ℝ)]
    congr 1
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, wlsGram_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
    refine congrArg (lam ^ (T - l) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    change dq l i * dq l i = (dq l i) ^ 2
    ring
  have hT_mem : T ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hT, le_rfl⟩
  have hsum_ge : ‖WithLp.toLp 2 (dq T)‖ ^ 2 ≤
      ∑ l ∈ Finset.Icc 1 T, lam ^ (T - l) * ‖WithLp.toLp 2 (dq l)‖ ^ 2 := by
    have hsingle := Finset.single_le_sum
      (f := fun l ↦ lam ^ (T - l) * ‖WithLp.toLp 2 (dq l)‖ ^ 2)
      (fun l _ ↦ mul_nonneg (pow_nonneg hlam _) (sq_nonneg _)) hT_mem
    simpa [Nat.sub_self] using hsingle
  have hsq_lt : ‖WithLp.toLp 2 (dq T)‖ ^ 2 < (m : ℝ) * α := by linarith
  exact (Real.lt_sqrt (norm_nonneg _)).mpr hsq_lt

/-- Interiority unwrapping for `boxClamp`: if every coordinate of `boxClamp l u x` lies strictly
between `l i` and `u i`, then `boxClamp l u x = x`. -/
theorem eq_of_lt_boxClamp_lt {l u x : EuclideanSpace ℝ (Fin m)}
    (hlo : ∀ i, l i < boxClamp l u x i) (hhi : ∀ i, boxClamp l u x i < u i) :
    boxClamp l u x = x := by
  ext i
  have h1 : l i < max (min (x i) (u i)) (l i) := hlo i
  have h2 : max (min (x i) (u i)) (l i) < u i := hhi i
  have hmin_gt : l i < min (x i) (u i) := by
    by_contra hle
    push Not at hle
    rw [max_eq_right hle] at h1
    exact lt_irrefl _ h1
  rw [max_eq_left hmin_gt.le] at h2
  rw [boxClamp_apply, max_eq_left hmin_gt.le]
  have hx_lt : x i < u i := by
    by_contra hle
    push Not at hle
    rw [min_eq_right hle] at h2
    exact lt_irrefl _ h2
  exact min_eq_left hx_lt.le

/-- **Repaired Proposition 2 (previous-step cost bound, Section VI,
eq (48) at line 715)**: under the excitation-loss condition `\label{excitation_loss}` (eq (47)) at
time `T > 0` with `0 < m`, `0 ≤ lam`, `0 < γ_T`, interiority `l + ηLo_T < q_T < u - ηHi_T` of the
shrunk-box iterate `q_T = boxClamp (l + ηLo_T) (u - ηHi_T) (q_{T-1} - γ_T (g_{T-1} + ζ_{T-1}))`,
step-error bound `‖ζ_{T-1}‖ ≤ B`, and `q_{T-1} ∈ [l, u]`, any `q^* ∈ optimalSetpointSet`
satisfies `f(q_{T-1}) - f(q^*) < ‖u - l‖ * (√(m * α) / γ_T + B)`. -/
theorem prop2_cost_bound_prev (hm : 0 < m) {Sφ : Matrix (Fin n) (Fin m) ℝ}
    {μc vStar : EuclideanSpace ℝ (Fin n)}
    {l u qPrev qCurr qStar ηLo ηHi ζPrev : EuclideanSpace ℝ (Fin m)}
    {lam γ α B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (dq : ℕ → Fin m → ℝ) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqPrev : qPrev ∈ reactivePowerBox l u)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hqCurr_eq : qCurr =
      boxClamp (l + ηLo) (u - ηHi) (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev + ζPrev)))
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ‖ζPrev‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qPrev - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B) := by
  have hdq_norm : ‖qCurr - qPrev‖ < Real.sqrt ((m : ℝ) * α) := by
    have heq : WithLp.toLp 2 (dq T) = qCurr - qPrev := by
      ext i; exact congrFun hdqT i
    rw [← heq]
    exact norm_lt_sqrt_mul_of_posDef_sub_wlsGram hm hlam dq hT hloss
  have hunwrap : qCurr = qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev + ζPrev) := by
    rw [hqCurr_eq]
    exact eq_of_lt_boxClamp_lt (hqCurr_eq ▸ hlo) (hqCurr_eq ▸ hhi)
  have hstep_norm : γ * ‖voltageRegGrad Sφ μc vStar qPrev + ζPrev‖ <
      Real.sqrt ((m : ℝ) * α) := by
    have hdiff : qCurr - qPrev = -(γ • (voltageRegGrad Sφ μc vStar qPrev + ζPrev)) := by
      rw [hunwrap]; abel
    rwa [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le] at hdq_norm
  have hgrad_lt : ‖voltageRegGrad Sφ μc vStar qPrev‖ < Real.sqrt ((m : ℝ) * α) / γ + B := by
    have hdiv : ‖voltageRegGrad Sφ μc vStar qPrev + ζPrev‖ < Real.sqrt ((m : ℝ) * α) / γ := by
      rw [lt_div_iff₀ hγ, mul_comm]
      exact hstep_norm
    have htri : ‖voltageRegGrad Sφ μc vStar qPrev‖ ≤
        ‖voltageRegGrad Sφ μc vStar qPrev + ζPrev‖ + ‖ζPrev‖ := by
      calc ‖voltageRegGrad Sφ μc vStar qPrev‖
          = ‖(voltageRegGrad Sφ μc vStar qPrev + ζPrev) - ζPrev‖ := by abel_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hqdiff_le : ‖qPrev - qStar‖ ≤ ‖u - l‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mem_reactivePowerBox_iff] at hqPrev
    rw [mem_optimalSetpointSet_iff, mem_reactivePowerBox_iff] at hqStar
    have h1 := hqPrev i
    have h2 := hqStar.1 i
    have habs : |qPrev i - qStar i| ≤ |u i - l i| := abs_le.mpr
      ⟨by rw [abs_of_nonneg (by linarith [h1.1, h1.2])]; linarith [h1.1, h2.2],
        by rw [abs_of_nonneg (by linarith [h1.1, h1.2])]; linarith [h1.2, h2.1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hul_pos : 0 < ‖u - l‖ := by
    have i0 : Fin m := ⟨0, hm⟩
    have hlt : l i0 < u i0 := by
      have h1 := hlo i0
      have h2 := hhi i0
      simp only [PiLp.add_apply, PiLp.sub_apply] at h1 h2
      linarith [hηLo i0, hηHi i0]
    exact norm_pos_iff.mpr fun h0 ↦
      hlt.ne (sub_eq_zero.mp (congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i0) h0)).symm
  have hobj_le : voltageRegMeanObj Sφ μc vStar qPrev - voltageRegMeanObj Sφ μc vStar qStar ≤
      ‖voltageRegGrad Sφ μc vStar qPrev‖ * ‖qPrev - qStar‖ := by
    have h1 := inner_voltageRegGrad_sub_le Sφ μc vStar qPrev qStar
    have h2 := real_inner_le_norm (voltageRegGrad Sφ μc vStar qPrev) (qPrev - qStar)
    linarith
  calc voltageRegMeanObj Sφ μc vStar qPrev - voltageRegMeanObj Sφ μc vStar qStar
      ≤ ‖voltageRegGrad Sφ μc vStar qPrev‖ * ‖qPrev - qStar‖ := hobj_le
    _ ≤ ‖voltageRegGrad Sφ μc vStar qPrev‖ * ‖u - l‖ :=
        mul_le_mul_of_nonneg_left hqdiff_le (norm_nonneg _)
    _ < (Real.sqrt ((m : ℝ) * α) / γ + B) * ‖u - l‖ :=
        mul_lt_mul_of_pos_right hgrad_lt hul_pos
    _ = ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B) := mul_comm _ _

/-- When `γ ≤ 1`, `prop2_cost_bound_prev` implies the common-denominator form
`‖u - l‖ * ((√(m * α) + B) / γ)`. -/
theorem prop2_cost_bound_prev_of_gamma_le_one (hm : 0 < m) {Sφ : Matrix (Fin n) (Fin m) ℝ}
    {μc vStar : EuclideanSpace ℝ (Fin n)}
    {l u qPrev qCurr qStar ηLo ηHi ζPrev : EuclideanSpace ℝ (Fin m)}
    {lam γ α B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) (hγ_le : γ ≤ 1)
    (dq : ℕ → Fin m → ℝ) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqPrev : qPrev ∈ reactivePowerBox l u)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hqCurr_eq : qCurr =
      boxClamp (l + ηLo) (u - ηHi) (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev + ζPrev)))
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ‖ζPrev‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qPrev - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * ((Real.sqrt ((m : ℝ) * α) + B) / γ) := by
  have hprev := prop2_cost_bound_prev hm hlam hγ dq hT hloss hqPrev hqStar hηLo hηHi
    hqCurr_eq hdqT hlo hhi hB
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans hB
  have hB_le : B ≤ B / γ := le_div_self hB_nn hγ hγ_le
  have hadd : Real.sqrt ((m : ℝ) * α) / γ + B ≤ (Real.sqrt ((m : ℝ) * α) + B) / γ := by
    rw [add_div]
    linarith
  exact hprev.trans_le (mul_le_mul_of_nonneg_left hadd (norm_nonneg _))

/-- **Repaired Proposition 2 (current-step cost bound)**: under the hypotheses of
`prop2_cost_bound_prev`, the current-step suboptimality satisfies
`f(q_T) - f(q^*) < ‖u - l‖ * (√(m * α) / γ_T + B + ‖Sφᵀ * Sφ‖ * √(m * α))`. -/
theorem prop2_cost_bound_curr (hm : 0 < m) {Sφ : Matrix (Fin n) (Fin m) ℝ}
    {μc vStar : EuclideanSpace ℝ (Fin n)}
    {l u qPrev qCurr qStar ηLo ηHi ζPrev : EuclideanSpace ℝ (Fin m)}
    {lam γ α B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (dq : ℕ → Fin m → ℝ) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hqCurr_eq : qCurr =
      boxClamp (l + ηLo) (u - ηHi) (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev + ζPrev)))
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ‖ζPrev‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qCurr - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B +
        ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((m : ℝ) * α)) := by
  have hdq_norm : ‖qCurr - qPrev‖ < Real.sqrt ((m : ℝ) * α) := by
    have heq : WithLp.toLp 2 (dq T) = qCurr - qPrev := by
      ext i; exact congrFun hdqT i
    rw [← heq]
    exact norm_lt_sqrt_mul_of_posDef_sub_wlsGram hm hlam dq hT hloss
  have hunwrap : qCurr = qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev + ζPrev) := by
    rw [hqCurr_eq]
    exact eq_of_lt_boxClamp_lt (hqCurr_eq ▸ hlo) (hqCurr_eq ▸ hhi)
  have hstep_norm : γ * ‖voltageRegGrad Sφ μc vStar qPrev + ζPrev‖ <
      Real.sqrt ((m : ℝ) * α) := by
    have hdiff : qCurr - qPrev = -(γ • (voltageRegGrad Sφ μc vStar qPrev + ζPrev)) := by
      rw [hunwrap]; abel
    rwa [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le] at hdq_norm
  have hgradPrev_lt : ‖voltageRegGrad Sφ μc vStar qPrev‖ <
      Real.sqrt ((m : ℝ) * α) / γ + B := by
    have hdiv : ‖voltageRegGrad Sφ μc vStar qPrev + ζPrev‖ < Real.sqrt ((m : ℝ) * α) / γ := by
      rw [lt_div_iff₀ hγ, mul_comm]
      exact hstep_norm
    have htri : ‖voltageRegGrad Sφ μc vStar qPrev‖ ≤
        ‖voltageRegGrad Sφ μc vStar qPrev + ζPrev‖ + ‖ζPrev‖ := by
      calc ‖voltageRegGrad Sφ μc vStar qPrev‖
          = ‖(voltageRegGrad Sφ μc vStar qPrev + ζPrev) - ζPrev‖ := by abel_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hlip : ‖voltageRegGrad Sφ μc vStar qCurr - voltageRegGrad Sφ μc vStar qPrev‖ ≤
      ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * ‖qCurr - qPrev‖ :=
    norm_voltageRegGrad_sub_le Sφ μc vStar qCurr qPrev
  have hgradCurr_lt : ‖voltageRegGrad Sφ μc vStar qCurr‖ <
      Real.sqrt ((m : ℝ) * α) / γ + B +
        ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((m : ℝ) * α) := by
    have htri : ‖voltageRegGrad Sφ μc vStar qCurr‖ ≤
        ‖voltageRegGrad Sφ μc vStar qPrev‖ +
          ‖voltageRegGrad Sφ μc vStar qCurr - voltageRegGrad Sφ μc vStar qPrev‖ := by
      calc ‖voltageRegGrad Sφ μc vStar qCurr‖
          = ‖voltageRegGrad Sφ μc vStar qPrev +
              (voltageRegGrad Sφ μc vStar qCurr - voltageRegGrad Sφ μc vStar qPrev)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    have hmul : ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * ‖qCurr - qPrev‖ ≤
        ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((m : ℝ) * α) :=
      mul_le_mul_of_nonneg_left hdq_norm.le (norm_nonneg _)
    linarith
  have hqCurr_box : qCurr ∈ reactivePowerBox l u := by
    rw [mem_reactivePowerBox_iff]
    intro i
    have h1 := hlo i
    have h2 := hhi i
    simp only [PiLp.add_apply, PiLp.sub_apply] at h1 h2
    exact ⟨by linarith [hηLo i], by linarith [hηHi i]⟩
  have hqdiff_le : ‖qCurr - qStar‖ ≤ ‖u - l‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mem_reactivePowerBox_iff] at hqCurr_box
    rw [mem_optimalSetpointSet_iff, mem_reactivePowerBox_iff] at hqStar
    have h1 := hqCurr_box i
    have h2 := hqStar.1 i
    have habs : |qCurr i - qStar i| ≤ |u i - l i| := abs_le.mpr
      ⟨by rw [abs_of_nonneg (by linarith [h1.1, h1.2])]; linarith [h1.1, h2.2],
        by rw [abs_of_nonneg (by linarith [h1.1, h1.2])]; linarith [h1.2, h2.1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hul_pos : 0 < ‖u - l‖ := by
    have i0 : Fin m := ⟨0, hm⟩
    have hlt : l i0 < u i0 := by
      have h1 := hlo i0
      have h2 := hhi i0
      simp only [PiLp.add_apply, PiLp.sub_apply] at h1 h2
      linarith [hηLo i0, hηHi i0]
    exact norm_pos_iff.mpr fun h0 ↦
      hlt.ne (sub_eq_zero.mp (congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i0) h0)).symm
  have hobj_le : voltageRegMeanObj Sφ μc vStar qCurr - voltageRegMeanObj Sφ μc vStar qStar ≤
      ‖voltageRegGrad Sφ μc vStar qCurr‖ * ‖qCurr - qStar‖ := by
    have h1 := inner_voltageRegGrad_sub_le Sφ μc vStar qCurr qStar
    have h2 := real_inner_le_norm (voltageRegGrad Sφ μc vStar qCurr) (qCurr - qStar)
    linarith
  calc voltageRegMeanObj Sφ μc vStar qCurr - voltageRegMeanObj Sφ μc vStar qStar
      ≤ ‖voltageRegGrad Sφ μc vStar qCurr‖ * ‖qCurr - qStar‖ := hobj_le
    _ ≤ ‖voltageRegGrad Sφ μc vStar qCurr‖ * ‖u - l‖ :=
        mul_le_mul_of_nonneg_left hqdiff_le (norm_nonneg _)
    _ < (Real.sqrt ((m : ℝ) * α) / γ + B +
          ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((m : ℝ) * α)) *
          ‖u - l‖ :=
        mul_lt_mul_of_pos_right hgradCurr_lt hul_pos
    _ = ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B +
          ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((m : ℝ) * α)) :=
        mul_comm _ _

/-- Sequence-indexed Proposition 2 previous-step bound matching `"where B is an upper bound for
‖ζ_l‖, l ≥ 1"` (with 0-indexed `ζ : ℕ → EuclideanSpace ℝ (Fin m)` evaluated at `T - 1` for
`T > 0`). -/
theorem prop2_cost_bound_prev_of_seq (hm : 0 < m) {Sφ : Matrix (Fin n) (Fin m) ℝ}
    {μc vStar : EuclideanSpace ℝ (Fin n)}
    {l u qPrev qCurr qStar ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {lam γ α B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (dq : ℕ → Fin m → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin m)) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqPrev : qPrev ∈ reactivePowerBox l u)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hqCurr_eq : qCurr =
      boxClamp (l + ηLo) (u - ηHi) (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev + ζ (T - 1))))
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ∀ l, ‖ζ l‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qPrev - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B) :=
  prop2_cost_bound_prev hm hlam hγ dq hT hloss hqPrev hqStar hηLo hηHi hqCurr_eq hdqT hlo hhi
    (hB (T - 1))

/-- Sequence-indexed Proposition 2 current-step bound matching `"where B is an upper bound for
‖ζ_l‖, l ≥ 1"` (with 0-indexed `ζ : ℕ → EuclideanSpace ℝ (Fin m)` evaluated at `T - 1` for
`T > 0`). -/
theorem prop2_cost_bound_curr_of_seq (hm : 0 < m) {Sφ : Matrix (Fin n) (Fin m) ℝ}
    {μc vStar : EuclideanSpace ℝ (Fin n)}
    {l u qPrev qCurr qStar ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {lam γ α B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (dq : ℕ → Fin m → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin m)) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hqCurr_eq : qCurr =
      boxClamp (l + ηLo) (u - ηHi) (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev + ζ (T - 1))))
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ∀ l, ‖ζ l‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qCurr - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B +
        ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((m : ℝ) * α)) :=
  prop2_cost_bound_curr hm hlam hγ dq hT hloss hqStar hηLo hηHi hqCurr_eq hdqT hlo hhi
    (hB (T - 1))

/-- Specialization of `prop2_cost_bound_prev` directly to the `onlineFeedbackNext` update (`c = 0`,
`pe = true`) under the affine voltage model `vPrev = linearVoltageMap Sφ Sw μc qPrev ξPrev`. -/
theorem prop2_cost_bound_prev_onlineFeedbackNext (hm : 0 < m)
    {Sφ Shat : Matrix (Fin n) (Fin m) ℝ} {Sw : Matrix (Fin n) (Fin d) ℝ}
    {μc vStar vPrev : EuclideanSpace ℝ (Fin n)} {ξPrev : EuclideanSpace ℝ (Fin d)}
    {l u qPrev qCurr qStar ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {lam γ α B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (dq : ℕ → Fin m → ℝ) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqPrev : qPrev ∈ reactivePowerBox l u)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hvPrev : vPrev = linearVoltageMap Sφ Sw μc qPrev ξPrev)
    (hqCurr_eq : qCurr =
      onlineFeedbackNext true γ 0 Shat (vStar - vPrev) 0 qPrev l u ηLo ηHi 0 0)
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ‖feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev 0 0‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qPrev - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B) := by
  have hclamp : qCurr = boxClamp (l + ηLo) (u - ηHi)
      (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev +
        feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev 0 0)) := by
    rw [hqCurr_eq]
    exact onlineFeedbackNext_true_eq_boxClamp_grad_add_error γ Sφ Shat Sw 0 qPrev l u ηLo ηHi
      ξPrev μc 0 vStar vPrev 0 0 (by rw [hvPrev, linearVoltageMap_apply, add_zero])
  exact prop2_cost_bound_prev hm hlam hγ dq hT hloss hqPrev hqStar hηLo hηHi hclamp hdqT hlo hhi hB

/-- Specialization of `prop2_cost_bound_curr` directly to the `onlineFeedbackNext` update (`c = 0`,
`pe = true`) under the affine voltage model `vPrev = linearVoltageMap Sφ Sw μc qPrev ξPrev`. -/
theorem prop2_cost_bound_curr_onlineFeedbackNext (hm : 0 < m)
    {Sφ Shat : Matrix (Fin n) (Fin m) ℝ} {Sw : Matrix (Fin n) (Fin d) ℝ}
    {μc vStar vPrev : EuclideanSpace ℝ (Fin n)} {ξPrev : EuclideanSpace ℝ (Fin d)}
    {l u qPrev qCurr qStar ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {lam γ α B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (dq : ℕ → Fin m → ℝ) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hvPrev : vPrev = linearVoltageMap Sφ Sw μc qPrev ξPrev)
    (hqCurr_eq : qCurr =
      onlineFeedbackNext true γ 0 Shat (vStar - vPrev) 0 qPrev l u ηLo ηHi 0 0)
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ‖feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev 0 0‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qCurr - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B +
        ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((m : ℝ) * α)) := by
  have hclamp : qCurr = boxClamp (l + ηLo) (u - ηHi)
      (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev +
        feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev 0 0)) := by
    rw [hqCurr_eq]
    exact onlineFeedbackNext_true_eq_boxClamp_grad_add_error γ Sφ Shat Sw 0 qPrev l u ηLo ηHi
      ξPrev μc 0 vStar vPrev 0 0 (by rw [hvPrev, linearVoltageMap_apply, add_zero])
  exact prop2_cost_bound_curr hm hlam hγ dq hT hloss hqStar hηLo hηHi hclamp hdqT hlo hhi hB

/-- Companion previous-step Proposition 2 bound for the Section VI eq (38) (line 488)
internal-projection controller step `qCurr = boxClamp (l + ηLo) (u - ηHi)
(qPrev + γ • Shatᵀ (vStar - vPrev) + (if pe then 0 else (γ * αPert) • ν))`. -/
theorem prop2_cost_bound_prev_internal (hm : 0 < m)
    {Sφ Shat : Matrix (Fin n) (Fin m) ℝ} {Sw : Matrix (Fin n) (Fin d) ℝ}
    {μc vStar vPrev : EuclideanSpace ℝ (Fin n)} {ξPrev : EuclideanSpace ℝ (Fin d)}
    {l u qPrev qCurr qStar ηLo ηHi ν : EuclideanSpace ℝ (Fin m)}
    {pe : Bool} {lam γ α αPert B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (dq : ℕ → Fin m → ℝ) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqPrev : qPrev ∈ reactivePowerBox l u)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hvPrev : vPrev = linearVoltageMap Sφ Sw μc qPrev ξPrev)
    (hqCurr_eq : qCurr = boxClamp (l + ηLo) (u - ηHi)
      (qPrev + γ • Shatᵀ.toEuclideanLin (vStar - vPrev) +
        (if pe then 0 else (γ * αPert) • ν)))
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ‖feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev
      (if pe then 0 else αPert) ν‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qPrev - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B) := by
  have hclamp : qCurr = boxClamp (l + ηLo) (u - ηHi)
      (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev +
        feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev (if pe then 0 else αPert) ν)) := by
    have hpert : (if pe then (0 : EuclideanSpace ℝ (Fin m)) else (γ * αPert) • ν) =
        (γ * (if pe then 0 else αPert)) • ν := by
      split_ifs <;> simp
    rw [hqCurr_eq, hpert]
    exact modifiedStep_eq_boxClamp_grad_add_error γ Sφ Shat Sw qPrev l u ηLo ηHi ξPrev μc 0
      vStar vPrev (if pe then 0 else αPert) ν (by rw [hvPrev, linearVoltageMap_apply, add_zero])
  exact prop2_cost_bound_prev hm hlam hγ dq hT hloss hqPrev hqStar hηLo hηHi hclamp hdqT hlo hhi hB

/-- Companion current-step Proposition 2 bound for the Section VI eq (38) (line 488)
internal-projection controller step `qCurr = boxClamp (l + ηLo) (u - ηHi)
(qPrev + γ • Shatᵀ (vStar - vPrev) + (if pe then 0 else (γ * αPert) • ν))`. -/
theorem prop2_cost_bound_curr_internal (hm : 0 < m)
    {Sφ Shat : Matrix (Fin n) (Fin m) ℝ} {Sw : Matrix (Fin n) (Fin d) ℝ}
    {μc vStar vPrev : EuclideanSpace ℝ (Fin n)} {ξPrev : EuclideanSpace ℝ (Fin d)}
    {l u qPrev qCurr qStar ηLo ηHi ν : EuclideanSpace ℝ (Fin m)}
    {pe : Bool} {lam γ α αPert B : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (dq : ℕ → Fin m → ℝ) {T : ℕ} (hT : 0 < T)
    (hloss : (α • (1 : Matrix (Fin m) (Fin m) ℝ) - wlsGram lam dq T).PosDef)
    (hqStar : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u)
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i)
    (hvPrev : vPrev = linearVoltageMap Sφ Sw μc qPrev ξPrev)
    (hqCurr_eq : qCurr = boxClamp (l + ηLo) (u - ηHi)
      (qPrev + γ • Shatᵀ.toEuclideanLin (vStar - vPrev) +
        (if pe then 0 else (γ * αPert) • ν)))
    (hdqT : dq T = (qCurr - qPrev).ofLp)
    (hlo : ∀ i, (l + ηLo) i < qCurr i) (hhi : ∀ i, qCurr i < (u - ηHi) i)
    (hB : ‖feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev
      (if pe then 0 else αPert) ν‖ ≤ B) :
    voltageRegMeanObj Sφ μc vStar qCurr - voltageRegMeanObj Sφ μc vStar qStar <
      ‖u - l‖ * (Real.sqrt ((m : ℝ) * α) / γ + B +
        ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((m : ℝ) * α)) := by
  have hclamp : qCurr = boxClamp (l + ηLo) (u - ηHi)
      (qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev +
        feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev (if pe then 0 else αPert) ν)) := by
    have hpert : (if pe then (0 : EuclideanSpace ℝ (Fin m)) else (γ * αPert) • ν) =
        (γ * (if pe then 0 else αPert)) • ν := by
      split_ifs <;> simp
    rw [hqCurr_eq, hpert]
    exact modifiedStep_eq_boxClamp_grad_add_error γ Sφ Shat Sw qPrev l u ηLo ηHi ξPrev μc 0
      vStar vPrev (if pe then 0 else αPert) ν (by rw [hvPrev, linearVoltageMap_apply, add_zero])
  exact prop2_cost_bound_curr hm hlam hγ dq hT hloss hqStar hηLo hηHi hclamp hdqT hlo hhi hB

end Proposition2

section Prop2WitnessAndCounterexamples

/-- **Non-vacuity witness for repaired Proposition 2**: concrete `2`-bus, `2`-DER (`n = 2, m = 2,
d = 2`) distribution model with non-diagonal true sensitivity `Sφ = !![1, 1 / 2; 0, 1]`,
`Shat = 1`, `qPrev = !₂[-1 / 2, -1 / 2]` inside `[-1, 0]^2`, `qCurr` and `qCurrInt` strictly inside
the shrunk box `(l + ηLo, u - ηHi)`, `α = 1 / 4`, `lam = 1 / 2`, and `γ = 1 / 2`, verifying every
hypothesis and strict cost bound of `prop2_cost_bound_prev_onlineFeedbackNext`,
`prop2_cost_bound_curr_onlineFeedbackNext`, and `prop2_cost_bound_curr_internal` (for `pe = false`
with nonzero `αPert = 1 / 2` and nonzero `ν = !₂[0, 1 / 5]`). -/
theorem exists_prop2_repaired_nontrivial_witness :
    ∃ (Sφ Shat Sw : Matrix (Fin 2) (Fin 2) ℝ)
      (μc vStar vPrev ξPrev l u qPrev qCurr qCurrInt qStar ηLo ηHi ν :
        EuclideanSpace ℝ (Fin 2))
      (lam γ α αPert B : ℝ) (dq dqInt : ℕ → Fin 2 → ℝ),
      Sφ 0 1 ≠ 0 ∧ 0 < lam ∧ lam < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - wlsGram lam dq 1).PosDef ∧
      qPrev ∈ reactivePowerBox l u ∧
      qPrev ∉ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u ∧
      qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u ∧
      (∀ i, 0 ≤ ηLo i) ∧ (∀ i, 0 ≤ ηHi i) ∧
      vPrev = linearVoltageMap Sφ Sw μc qPrev ξPrev ∧
      qCurr = onlineFeedbackNext true γ 0 Shat (vStar - vPrev) 0 qPrev l u ηLo ηHi 0 0 ∧
      dq 1 = (qCurr - qPrev).ofLp ∧
      (∀ i, (l + ηLo) i < qCurr i) ∧ (∀ i, qCurr i < (u - ηHi) i) ∧
      ‖feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev 0 0‖ ≤ B ∧
      voltageRegMeanObj Sφ μc vStar qPrev - voltageRegMeanObj Sφ μc vStar qStar <
        ‖u - l‖ * (Real.sqrt ((2 : ℝ) * α) / γ + B) ∧
      voltageRegMeanObj Sφ μc vStar qCurr - voltageRegMeanObj Sφ μc vStar qStar <
        ‖u - l‖ * (Real.sqrt ((2 : ℝ) * α) / γ + B +
          ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((2 : ℝ) * α)) ∧
      αPert ≠ 0 ∧ ν ≠ 0 ∧
      (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - wlsGram lam dqInt 1).PosDef ∧
      qCurrInt = boxClamp (l + ηLo) (u - ηHi)
        (qPrev + γ • Shatᵀ.toEuclideanLin (vStar - vPrev) +
          (if false then 0 else (γ * αPert) • ν)) ∧
      dqInt 1 = (qCurrInt - qPrev).ofLp ∧
      (∀ i, (l + ηLo) i < qCurrInt i) ∧ (∀ i, qCurrInt i < (u - ηHi) i) ∧
      ‖feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev
        (if false then 0 else αPert) ν‖ ≤ B ∧
      voltageRegMeanObj Sφ μc vStar qCurrInt - voltageRegMeanObj Sφ μc vStar qStar <
        ‖u - l‖ * (Real.sqrt ((2 : ℝ) * α) / γ + B +
          ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt ((2 : ℝ) * α)) := by
  let Sφ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![0, 1]]
  let Shat : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Sw : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μc : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let vStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let ξPrev : EuclideanSpace ℝ (Fin 2) := !₂[1 / 10, 0]
  let l : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let qPrev : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, -1 / 2]
  let qStar : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let ηLo : EuclideanSpace ℝ (Fin 2) := !₂[1 / 10, 1 / 10]
  let ηHi : EuclideanSpace ℝ (Fin 2) := !₂[1 / 10, 1 / 10]
  let ν : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 5]
  let lam : ℝ := 1 / 2
  let γ : ℝ := 1 / 2
  let α : ℝ := 1 / 4
  let αPert : ℝ := 1 / 2
  let B : ℝ := 1
  let vPrev : EuclideanSpace ℝ (Fin 2) := linearVoltageMap Sφ Sw μc qPrev ξPrev
  let qCurr : EuclideanSpace ℝ (Fin 2) :=
    onlineFeedbackNext true γ 0 Shat (vStar - vPrev) 0 qPrev l u ηLo ηHi 0 0
  let qCurrInt : EuclideanSpace ℝ (Fin 2) :=
    boxClamp (l + ηLo) (u - ηHi)
      (qPrev + γ • Shatᵀ.toEuclideanLin (vStar - vPrev) +
        (if false then 0 else (γ * αPert) • ν))
  let dq : ℕ → Fin 2 → ℝ := fun _ ↦ (qCurr - qPrev).ofLp
  let dqInt : ℕ → Fin 2 → ℝ := fun _ ↦ (qCurrInt - qPrev).ofLp
  have hSφ01 : Sφ 0 1 ≠ 0 := by simp [Sφ]
  have hqPrev_box : qPrev ∈ reactivePowerBox l u := by
    rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [l, u, qPrev]
  have hqStar_opt : qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u := by
    rw [mem_optimalSetpointSet_iff]
    refine ⟨by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [l, u, qStar],
      fun φ _ ↦ ?_⟩
    have h0 : voltageRegMeanObj Sφ μc vStar qStar = 0 := by
      simp [voltageRegMeanObj_apply, qStar, Sφ, μc, vStar, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
    rw [h0, voltageRegMeanObj_apply]; positivity
  have hvPrev_val : vPrev = !₂[7 / 20, 1 / 2] := by
    ext i; fin_cases i <;>
    · simp only [vPrev, linearVoltageMap_apply, Sφ, Sw, μc, qPrev, ξPrev, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, PiLp.add_apply]
      norm_num
  have hqCurr_val : qCurr = !₂[-7 / 40, -1 / 4] := by
    ext i; fin_cases i <;>
    · simp only [qCurr, onlineFeedbackNext_true, modifiedStepTilde_eq_sub, zero_smul, add_zero,
        boxClamp_apply, hvPrev_val, Shat, vStar, qPrev, l, u, ηLo, ηHi, γ,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_one, Matrix.one_mulVec,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num
  have hlo : ∀ i, (l + ηLo) i < qCurr i := fun i ↦ by
    fin_cases i <;> simp [hqCurr_val, l, ηLo] <;> norm_num
  have hhi : ∀ i, qCurr i < (u - ηHi) i := fun i ↦ by
    fin_cases i <;> simp [hqCurr_val, u, ηHi] <;> norm_num
  have hloss : (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - wlsGram lam dq 1).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub (wlsGram_isHermitian _ _ _),
      fun x hx ↦ ?_⟩
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    have hcalc : star x ⬝ᵥ ((α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - wlsGram lam dq 1) *ᵥ x) =
        (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - ((13 / 40 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, wlsGram_apply, Finset.Icc_self,
        dq, hqCurr_val, qPrev, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, smul_eq_mul, α]
      norm_num; ring
    have hcs : ((13 / 40 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1) ^ 2 ≤
        ((13 / 40 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg ((1 / 4 : ℝ) * x 0 - (13 / 40 : ℝ) * x 1)]
    rw [hcalc]
    nlinarith
  have herr_val : feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev 0 0 = !₂[1 / 10, 3 / 8] := by
    ext i; fin_cases i <;>
    · simp only [feedbackStepError_apply, Sφ, Shat, Sw, ξPrev, vStar, hvPrev_val,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Matrix.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, PiLp.sub_apply,
        PiLp.zero_apply, zero_mul]
      norm_num
  have hB : ‖feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev 0 0‖ ≤ B := by
    rw [herr_val]
    refine le_of_sq_le_sq ?_ (by norm_num [B])
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, B]
    norm_num
  have hbnd_prev := prop2_cost_bound_prev_onlineFeedbackNext (by norm_num : 0 < 2)
    (by norm_num : (0 : ℝ) ≤ lam) (by norm_num : (0 : ℝ) < γ) dq (by norm_num : 0 < 1)
    hloss hqPrev_box hqStar_opt (fun i ↦ by fin_cases i <;> norm_num [ηLo])
    (fun i ↦ by fin_cases i <;> norm_num [ηHi]) rfl rfl rfl hlo hhi hB
  have hbnd_curr := prop2_cost_bound_curr_onlineFeedbackNext (by norm_num : 0 < 2)
    (by norm_num : (0 : ℝ) ≤ lam) (by norm_num : (0 : ℝ) < γ) dq (by norm_num : 0 < 1)
    hloss hqStar_opt (fun i ↦ by fin_cases i <;> norm_num [ηLo])
    (fun i ↦ by fin_cases i <;> norm_num [ηHi]) rfl rfl rfl hlo hhi hB
  have hν_ne : ν ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    norm_num [ν] at h1
  have hqCurrInt_val : qCurrInt = !₂[-7 / 40, -1 / 5] := by
    dsimp only [qCurrInt]
    rw [ite_eq_right Bool.false_ne_true]
    ext i; fin_cases i <;>
    · simp only [boxClamp_apply, hvPrev_val, Shat, vStar, qPrev, l, u, ηLo, ηHi, γ, αPert, ν,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_one, Matrix.one_mulVec,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num
  have hloInt : ∀ i, (l + ηLo) i < qCurrInt i := fun i ↦ by
    fin_cases i <;> simp [hqCurrInt_val, l, ηLo] <;> norm_num
  have hhiInt : ∀ i, qCurrInt i < (u - ηHi) i := fun i ↦ by
    fin_cases i <;> simp [hqCurrInt_val, u, ηHi] <;> norm_num
  have hlossInt : (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - wlsGram lam dqInt 1).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub (wlsGram_isHermitian _ _ _),
      fun x hx ↦ ?_⟩
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    have hcalc : star x ⬝ᵥ ((α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - wlsGram lam dqInt 1) *ᵥ x) =
        (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - ((13 / 40 : ℝ) * x 0 + (3 / 10 : ℝ) * x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, wlsGram_apply, Finset.Icc_self,
        dqInt, hqCurrInt_val, qPrev, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, smul_eq_mul, α]
      norm_num; ring
    have hcs : ((13 / 40 : ℝ) * x 0 + (3 / 10 : ℝ) * x 1) ^ 2 ≤
        ((13 / 40 : ℝ) ^ 2 + (3 / 10 : ℝ) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg ((3 / 10 : ℝ) * x 0 - (13 / 40 : ℝ) * x 1)]
    rw [hcalc]
    nlinarith
  have herrInt_val :
      feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev (if false then 0 else αPert) ν =
        !₂[1 / 10, 11 / 40] := by
    rw [ite_eq_right Bool.false_ne_true]
    ext i; fin_cases i <;>
    · simp only [feedbackStepError_apply, Sφ, Shat, Sw, ξPrev, vStar, hvPrev_val, αPert, ν,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Matrix.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, PiLp.sub_apply, PiLp.zero_apply]
      norm_num
  have hBInt :
      ‖feedbackStepError Sφ Shat Sw ξPrev 0 vStar vPrev (if false then 0 else αPert) ν‖ ≤ B := by
    rw [herrInt_val]
    refine le_of_sq_le_sq ?_ (by norm_num [B])
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, B]
    norm_num
  have hbnd_currInt := prop2_cost_bound_curr_internal (by norm_num : 0 < 2)
    (by norm_num : (0 : ℝ) ≤ lam) (by norm_num : (0 : ℝ) < γ) dqInt (by norm_num : 0 < 1)
    hlossInt hqStar_opt (fun i ↦ by fin_cases i <;> norm_num [ηLo])
    (fun i ↦ by fin_cases i <;> norm_num [ηHi]) rfl rfl rfl hloInt hhiInt hBInt
  have hqPrev_not_opt : qPrev ∉ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u := by
    intro hopt
    have hle := (mem_optimalSetpointSet_iff.mp hopt).2 qStar hqStar_opt.1
    have h0 : voltageRegMeanObj Sφ μc vStar qStar = 0 := by
      simp [voltageRegMeanObj_apply, qStar, Sφ, μc, vStar, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
    have hp : voltageRegMeanObj Sφ μc vStar qPrev = 13 / 32 := by
      simp only [voltageRegMeanObj_apply, qPrev, Sφ, μc, vStar, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, PiLp.add_apply,
        PiLp.sub_apply]
      norm_num
    linarith
  exact ⟨Sφ, Shat, Sw, μc, vStar, vPrev, ξPrev, l, u, qPrev, qCurr, qCurrInt, qStar, ηLo, ηHi, ν,
    lam, γ, α, αPert, B, dq, dqInt, hSφ01, by norm_num [lam], by norm_num [lam], by norm_num,
    by norm_num, hloss, hqPrev_box, hqPrev_not_opt, hqStar_opt,
    fun i ↦ by fin_cases i <;> norm_num [ηLo], fun i ↦ by fin_cases i <;> norm_num [ηHi],
    rfl, rfl, rfl, hlo, hhi, hB, hbnd_prev, hbnd_curr, by norm_num [αPert], hν_ne, hlossInt, rfl,
    rfl, hloInt, hhiInt, hBInt, hbnd_currInt⟩

/-- **Section IV Footnote 1 / line 298 counterexample**: even when `{dq_t}` satisfies
`IsPersistentlyExciting dq` and `m = 2 ≤ k`, `wlsGram lam dq k` at `k = m = 2` can still be
singular (neither invertible/`IsUnit` nor positive definite) when persistent excitation only
takes effect after index `2`. -/
theorem exists_wlsGram_singular_at_m_of_isPersistentlyExciting :
    ∃ (lam : ℝ) (dq : ℕ → Fin 2 → ℝ),
      0 < lam ∧ lam < 1 ∧
      IsPersistentlyExciting dq ∧
      ¬ IsUnit (wlsGram lam dq 2) ∧ ¬ (wlsGram lam dq 2).PosDef := by
  let lam : ℝ := 1 / 2
  let dq : ℕ → Fin 2 → ℝ := fun t ↦
    if t ≤ 2 then ![1, 0] else if t % 2 = 1 then ![1, 0] else ![0, 1]
  have hpe : IsPersistentlyExciting dq := by
    rw [isPersistentlyExciting_iff]
    intro k _
    have hsym : ∀ t : ℕ, (Matrix.vecMulVec (dq t) (dq t)).IsHermitian := fun t ↦ by
      ext i j; simp [Matrix.vecMulVec, mul_comm]
    have hsum_herm : (∑ t ∈ Finset.Icc k (k + 4), Matrix.vecMulVec (dq t) (dq t)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun t _ ↦ hsym t
    have hterm (t : ℕ) (x : Fin 2 → ℝ) :
        star x ⬝ᵥ (Matrix.vecMulVec (dq t) (dq t) *ᵥ x) =
          if t ≤ 2 ∨ t % 2 = 1 then x 0 ^ 2 else x 1 ^ 2 := by
      have hvec : star x ⬝ᵥ (Matrix.vecMulVec (dq t) (dq t) *ᵥ x) = (dq t ⬝ᵥ x) ^ 2 := by
        simp [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
        ring
      rw [hvec]
      by_cases ht2 : t ≤ 2
      · simp [dq, ht2, dotProduct, Fin.sum_univ_two]
      · by_cases hodd : t % 2 = 1
        · simp [dq, ht2, hodd, dotProduct, Fin.sum_univ_two]
        · simp [dq, ht2, hodd, dotProduct, Fin.sum_univ_two]
    have hsum_eq (x : Fin 2 → ℝ) :
        star x ⬝ᵥ ((∑ t ∈ Finset.Icc k (k + 4), Matrix.vecMulVec (dq t) (dq t)) *ᵥ x) =
          ∑ t ∈ Finset.Icc k (k + 4),
            if t ≤ 2 ∨ t % 2 = 1 then x 0 ^ 2 else x 1 ^ 2 := by
      simp_rw [Matrix.sum_mulVec, dotProduct_sum, hterm]
    have hne01 : ∃ t ∈ Finset.Icc k (k + 4), ¬ (t ≤ 2 ∨ t % 2 = 1) := by
      by_cases hk2 : k ≤ 2
      · exact ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num⟩
      · by_cases heven : k % 2 = 0
        · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
        · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hne10 : ∃ t ∈ Finset.Icc k (k + 4), t ≤ 2 ∨ t % 2 = 1 := by
      by_cases hk : k ≤ 2
      · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl hk⟩
      · by_cases hodd : k % 2 = 1
        · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inr hodd⟩
        · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr (by omega)⟩
    obtain ⟨t₁, ht₁_mem, ht₁⟩ := hne10
    obtain ⟨t₂, ht₂_mem, ht₂⟩ := hne01
    have hcard : (Finset.Icc k (k + 4)).card = 5 := by rw [Nat.card_Icc]; omega
    have hlo (x : Fin 2 → ℝ) :
        x 0 ^ 2 + x 1 ^ 2 ≤
          ∑ t ∈ Finset.Icc k (k + 4), if t ≤ 2 ∨ t % 2 = 1 then x 0 ^ 2 else x 1 ^ 2 := by
      have hdisj : t₁ ≠ t₂ := fun h ↦ ht₂ (h ▸ ht₁)
      have hsub : {t₁, t₂} ⊆ Finset.Icc k (k + 4) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have h12 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun t ↦ if t ≤ 2 ∨ t % 2 = 1 then x 0 ^ 2 else x 1 ^ 2) fun t _ _ ↦ by
        split_ifs <;> exact sq_nonneg _
      have heq1 : (if t₁ ≤ 2 ∨ t₁ % 2 = 1 then x 0 ^ 2 else x 1 ^ 2) = x 0 ^ 2 := by simp [ht₁]
      have heq2 : (if t₂ ≤ 2 ∨ t₂ % 2 = 1 then x 0 ^ 2 else x 1 ^ 2) = x 1 ^ 2 := by simp [ht₂]
      rw [Finset.sum_pair hdisj, heq1, heq2] at h12
      exact h12
    have hhi (x : Fin 2 → ℝ) :
        ∑ t ∈ Finset.Icc k (k + 4), (if t ≤ 2 ∨ t % 2 = 1 then x 0 ^ 2 else x 1 ^ 2) ≤
          5 * (x 0 ^ 2 + x 1 ^ 2) := by
      have h_all : ∀ t ∈ Finset.Icc k (k + 4),
          (if t ≤ 2 ∨ t % 2 = 1 then x 0 ^ 2 else x 1 ^ 2) ≤ x 0 ^ 2 + x 1 ^ 2 := fun t _ ↦ by
        split_ifs <;> linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      calc ∑ t ∈ Finset.Icc k (k + 4),
            (if t ≤ 2 ∨ t % 2 = 1 then x 0 ^ 2 else x 1 ^ 2)
          ≤ ∑ _t ∈ Finset.Icc k (k + 4), (x 0 ^ 2 + x 1 ^ 2) := Finset.sum_le_sum h_all
        _ = 5 * (x 0 ^ 2 + x 1 ^ 2) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    have hx_pos : ∀ {x : Fin 2 → ℝ}, x ≠ 0 → 0 < x 0 ^ 2 + x 1 ^ 2 := fun {x} hx ↦ by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    have hdot_one (x : Fin 2 → ℝ) :
        star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
      simp [star_trivial, dotProduct, Fin.sum_univ_two]; ring
    refine ⟨4, 6, 1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hsum_herm, fun x hx ↦ ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hdot_one, hsum_eq]
      linarith [hhi x, hx_pos hx]
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hsum_herm.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun x hx ↦ ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hdot_one, hsum_eq]
      linarith [hlo x, hx_pos hx]
  have hmul : wlsGram lam dq 2 *ᵥ (![0, 1] : Fin 2 → ℝ) = 0 := by
    have h12 : Finset.Icc 1 2 = {1, 2} := by ext t; simp; omega
    ext i
    fin_cases i <;>
    · simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, wlsGram_apply, h12,
        Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton, dq]
      norm_num
  have hnot_unit : ¬ IsUnit (wlsGram lam dq 2) := fun hunit ↦ by
    have hdet : IsUnit (wlsGram lam dq 2).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    exact (by simp : (![0, 1] : Fin 2 → ℝ) ≠ 0) (by
      calc (![0, 1] : Fin 2 → ℝ)
          = (wlsGram lam dq 2)⁻¹ *ᵥ (wlsGram lam dq 2 *ᵥ ![0, 1]) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero])
  exact ⟨lam, dq, by norm_num [lam], by norm_num [lam], hpe, hnot_unit,
    fun hpd ↦ hnot_unit hpd.isUnit⟩

/-- **Section V eq (33) counterexample**: imposing `Δq_lo ≤ w - γ α ν ≤ Δq_hi` with sampled
`α ∈ (-b, b)` (instead of `±b` as in `onlineFeedbackNext_false_mem_box`) alongside full M2/M3
shrunk-box origin (`w = modifiedStepTilde ...`) and null-space excitation hypotheses fails to
guarantee `qPrev + w + (γ * α) • ν ∈ reactivePowerBox l u` when `α < 0`. -/
theorem exists_eq33_box_exit_counterexample :
    ∃ (Shat : Matrix (Fin 1) (Fin 2) ℝ) (vStar vPrev : EuclideanSpace ℝ (Fin 1))
      (l u qPrev w ν ηLo ηHi : EuclideanSpace ℝ (Fin 2)) (γ α b a₂ : ℝ),
      qPrev ∈ reactivePowerBox l u ∧ 0 < γ ∧ 0 < a₂ ∧ a₂ < 1 ∧ 0 < b ∧ |α| < b ∧
      (∀ i, 0 < ηLo i ∧ ηLo i < a₂ * |l i - qPrev i|) ∧
      (∀ i, 0 < ηHi i ∧ ηHi i < a₂ * |u i - qPrev i|) ∧
      w = modifiedStepTilde γ 0 Shat (vStar - vPrev) 0 qPrev l u ηLo ηHi ∧
      w ∈ reactivePowerBox ((l - qPrev) + ηLo) ((u - qPrev) - ηHi) ∧
      w ∈ reactivePowerBox (l - qPrev) (u - qPrev) ∧
      ν ∈ nullSpace Shat ∧ ν ≠ 0 ∧
      w + (γ * b) • ν ∈ reactivePowerBox (l - qPrev) (u - qPrev) ∧
      w - (γ * α) • ν ∈ reactivePowerBox (l - qPrev) (u - qPrev) ∧
      qPrev + w + (γ * α) • ν ∉ reactivePowerBox l u ∧
      onlineFeedbackNext false γ 0 Shat (vStar - vPrev) 0 qPrev l u ηLo ηHi α ν ∉
        reactivePowerBox l u := by
  let Shat : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let vStar : EuclideanSpace ℝ (Fin 1) := !₂[3 / 4]
  let vPrev : EuclideanSpace ℝ (Fin 1) := !₂[0]
  let l : EuclideanSpace ℝ (Fin 2) := !₂[-1, -2]
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
  let qPrev : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let ηLo : EuclideanSpace ℝ (Fin 2) := !₂[1 / 8, 1 / 8]
  let ηHi : EuclideanSpace ℝ (Fin 2) := !₂[1 / 8, 1 / 8]
  let w : EuclideanSpace ℝ (Fin 2) := !₂[3 / 4, 3 / 4]
  let ν : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 1 / 2]
  let γ : ℝ := 1
  let b : ℝ := 1
  let α : ℝ := -3 / 4
  let a₂ : ℝ := 1 / 2
  have hw_eq : w = modifiedStepTilde γ 0 Shat (vStar - vPrev) 0 qPrev l u ηLo ηHi := by
    rw [modifiedStepTilde_def]
    ext i
    fin_cases i <;>
    · simp only [boxClamp_apply, zero_smul, add_zero, one_smul, γ, Shat, vStar, vPrev, qPrev, l, u,
        ηLo, ηHi, w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Fin.isValue, PiLp.add_apply, PiLp.sub_apply]
      norm_num
  have hν_mem : ν ∈ nullSpace Shat := by
    rw [mem_nullSpace_iff]
    ext i
    fin_cases i
    simp [Shat, ν, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    norm_num
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    norm_num [ν] at h
  have hexit : qPrev + w + (γ * α) • ν ∉ reactivePowerBox l u := by
    intro hmem
    have h0 := (mem_reactivePowerBox_iff.mp hmem) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qPrev, w, γ, α, ν, l, u,
      Matrix.cons_val_zero, Fin.isValue] at h0
    norm_num at h0
  have hexit_next :
      onlineFeedbackNext false γ 0 Shat (vStar - vPrev) 0 qPrev l u ηLo ηHi α ν ∉
        reactivePowerBox l u := by
    rw [onlineFeedbackNext_false, ← hw_eq]
    exact hexit
  refine ⟨Shat, vStar, vPrev, l, u, qPrev, w, ν, ηLo, ηHi, γ, α, b, a₂,
    by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [l, u, qPrev],
    by norm_num [γ], by norm_num [a₂], by norm_num [a₂], by norm_num [b], by norm_num [α, b],
    fun i ↦ by fin_cases i <;> norm_num [ηLo, a₂, l, qPrev],
    fun i ↦ by fin_cases i <;> norm_num [ηHi, a₂, u, qPrev],
    hw_eq,
    by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [w, l, u, qPrev, ηLo, ηHi],
    by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [w, l, u, qPrev],
    hν_mem, hν_ne,
    by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [w, γ, b, ν, l, u, qPrev],
    by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [w, γ, α, ν, l, u, qPrev],
    hexit, hexit_next⟩

end Prop2WitnessAndCounterexamples

end Papers.arxiv_2303_08164

end
