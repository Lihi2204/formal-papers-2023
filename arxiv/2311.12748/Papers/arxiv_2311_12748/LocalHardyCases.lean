module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kline, Antti V. Vähäkangas,
   "Characterization of the upper Assouad codimension", arXiv:2311.12748v1,
   https://arxiv.org/abs/2311.12748v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12748.LocalHardyVitali
public import PaperLib.Analysis.MetricMeasure.MaximalFunction

/-!
# Pointwise Ball Case Analysis for Local Fractional Hardy Inequality

Case 1 (`avg_star < 1 - δ`, telescoping Poincaré-maximal chain) and Case 2 (`1 - δ ≤ avg_star`,
local upper Aikawa big-piece maximal estimate) in the proof of Theorem 4.2.

## Main declarations

- `Papers.arxiv_2311_12748.local_fractional_hardy_ball_pt_case1`: Telescoping Poincaré-maximal
  pointwise bound when the star-ball average of `u_k` is strictly below `1 - δ`.
- `Papers.arxiv_2311_12748.local_fractional_hardy_ball_pt_case2`: Big-piece maximal pointwise
  bound when the star-ball average of `u_k` is at least `1 - δ`.

## Source correspondence

- Theorem 4.2 (`\label{p.maz'ya_local}`, Cases 1 and 2 of the per-ball pointwise estimate):
  `local_fractional_hardy_ball_pt_case1`, `local_fractional_hardy_ball_pt_case2`.
-/

public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section LocalHardyCases

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma integrableOn_mazyaTrunc_of_measure_lt_top {μ : Measure X}
    {v : X → ℝ} (hv_cont : Continuous v) (k : ℤ) {S : Set X} (hS : μ S < ⊤) :
    IntegrableOn (mazyaTrunc v k) S μ :=
  IntegrableOn.of_bound hS
    ((continuous_const.max (continuous_const.min
      ((hv_cont.norm.div_const _).sub continuous_const))).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mazyaTrunc_nonneg _ _ _)]
      exact mazyaTrunc_le_one _ _ _)

private lemma local_hardy_case2_compl_K {μ : Measure X} {B_8r : Set X} (hB8_open : IsOpen B_8r)
    {x_i : X} {R_star : ℝ} (hBstar_pos : 0 < μ (Metric.ball x_i R_star))
    (hBstar_fin : μ (Metric.ball x_i R_star) < ⊤)
    (hBstar_sub : Metric.ball x_i R_star ⊆ B_8r)
    {v : X → ℝ} (hv_cont : Continuous v) (k : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (h_case2 : 1 - δ ≤ ⨍ y in Metric.ball x_i R_star, mazyaTrunc v k y ∂μ) :
    let K : Set X := {y ∈ B_8r | (2 : ℝ) ^ k < |v y|}
    MeasurableSet[borel X] K ∧
      (⨍⁻ y in Metric.ball x_i R_star, (Metric.ball x_i R_star \ K).indicator 1 y ∂μ) ≤
        ENNReal.ofReal δ := by
  intro K
  let B_star := Metric.ball x_i R_star
  let vk := mazyaTrunc v k
  have hK_open : IsOpen K := hB8_open.inter (isOpen_lt continuous_const hv_cont.norm)
  have hK_meas : MeasurableSet K := hK_open.measurableSet
  have hK_borel : MeasurableSet[borel X] K := MeasurableSpace.measurableSet_generateFrom hK_open
  have hvk_int_star : IntegrableOn vk B_star μ :=
    integrableOn_mazyaTrunc_of_measure_lt_top hv_cont k hBstar_fin
  have h_compl_K : μ (B_star \ K) ≤ ENNReal.ofReal δ * μ B_star := by
    have hBstar_real_pos : 0 < μ.real B_star := ENNReal.toReal_pos hBstar_pos.ne' hBstar_fin.ne
    have hvk_le_ind : ∀ y ∈ B_star, vk y ≤ K.indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y hy
      by_cases hyK : y ∈ K
      · rw [indicator_of_mem hyK]; exact mazyaTrunc_le_one v k y
      · rw [indicator_of_notMem hyK]
        have hvy_le : |v y| ≤ (2 : ℝ) ^ k := by
          by_contra! hgt; exact hyK ⟨hBstar_sub hy, hgt⟩
        exact (mazyaTrunc_eq_zero_of_le hvy_le).le
    have h_int_vk_le : ∫ y in B_star, vk y ∂μ ≤ μ.real (B_star ∩ K) := by
      calc ∫ y in B_star, vk y ∂μ
        _ ≤ ∫ y in B_star, K.indicator (fun _ ↦ (1 : ℝ)) y ∂μ :=
          setIntegral_mono_on hvk_int_star
            ((integrableOn_const hBstar_fin.ne).indicator hK_meas)
            Metric.isOpen_ball.measurableSet hvk_le_ind
        _ = μ.real (B_star ∩ K) := by
          rw [integral_indicator hK_meas, Measure.restrict_restrict hK_meas,
            setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have h_part : μ.real (B_star ∩ K) + μ.real (B_star \ K) = μ.real B_star :=
      measureReal_inter_add_sdiff (s := B_star) hK_meas
    have h_real_ineq : μ.real (B_star \ K) ≤ δ * μ.real B_star := by
      have h1 : (1 - δ) * μ.real B_star ≤ ∫ y in B_star, vk y ∂μ := by
        have havg := h_case2
        rw [setAverage_eq, smul_eq_mul] at havg
        exact (mul_le_mul_of_nonneg_right havg hBstar_real_pos.le).trans_eq
          (by rw [mul_comm ((μ.real B_star)⁻¹), inv_mul_cancel_right₀ hBstar_real_pos.ne'])
      linarith
    have h_fin_diff : μ (B_star \ K) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hBstar_fin).ne
    rw [← ENNReal.ofReal_toReal h_fin_diff, ← ENNReal.ofReal_toReal hBstar_fin.ne,
      ← ENNReal.ofReal_mul hδ.le]
    exact ENNReal.ofReal_le_ofReal h_real_ineq
  refine ⟨hK_borel, ?_⟩
  rw [setLAverage_eq,
    lintegral_indicator_one (Metric.isOpen_ball.measurableSet.diff hK_meas),
    Measure.restrict_apply (Metric.isOpen_ball.measurableSet.diff hK_meas),
    Set.inter_eq_left.mpr sdiff_subset]
  exact (ENNReal.div_le_div_right h_compl_K _).trans_eq
    (ENNReal.mul_div_cancel_right hBstar_pos.ne' hBstar_fin.ne)

private lemma local_hardy_case2_ind_hk {μ : Measure X} {q s : ℝ} (hq0 : 0 < q) (hs0 : 0 < s)
    {B_8r F : Set X} (hF_closed : IsClosed F) {z : X} (hzF : z ∈ F)
    {v : X → ℝ} {τ : ℝ} (hτ : 0 < τ) (hv_thick : ∀ x ∈ Metric.thickening τ F, v x = 0)
    (k : ℤ) {x_i x : X} {R_star : ℝ} (hx_star : x ∈ Metric.ball x_i R_star) :
    let K : Set X := {y ∈ B_8r | (2 : ℝ) ^ k < |v y|}
    let hk_q : X → ℝ≥0∞ :=
      (B_8r \ F).indicator fun y ↦
        ENNReal.ofReal (mazyaTrunc v (k - 1) y ^ q) /
          ENNReal.ofReal (Metric.infDist y F ^ (s * q))
    (⨍⁻ y in Metric.ball x_i R_star,
      K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y F))⁻¹ ^ (s * q)) y ∂μ) ≤
      TauCeti.uncenteredMaximalFunction μ hk_q x := by
  intro K hk_q
  have hsq0 : 0 < s * q := mul_pos hs0 hq0
  have h_pt_hk : ∀ y ∈ Metric.ball x_i R_star,
      K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y F))⁻¹ ^ (s * q)) y ≤ hk_q y := by
    intro y _
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK]
      have hy_not_F : y ∉ F := fun hyF ↦ by
        have hvy0 : v y = 0 :=
          hv_thick y (Metric.mem_thickening_iff.mpr ⟨y, hyF, by simpa using hτ⟩)
        have hgt := hyK.2
        rw [hvy0, abs_zero] at hgt
        linarith [zpow_pos (zero_lt_two (α := ℝ)) k]
      have hy_inf_pos : 0 < Metric.infDist y F :=
        (hF_closed.notMem_iff_infDist_pos ⟨z, hzF⟩).mp hy_not_F
      have hvkm1_one : mazyaTrunc v (k - 1) y = 1 :=
        mazyaTrunc_eq_one_of_le (by rw [show (k - 1) + 1 = k by ring]; exact hyK.2.le)
      dsimp [hk_q]
      rw [indicator_of_mem (⟨hyK.1, hy_not_F⟩ : y ∈ B_8r \ F), hvkm1_one, Real.one_rpow,
        ENNReal.ofReal_one, ← ENNReal.ofReal_rpow_of_nonneg hy_inf_pos.le hsq0.le,
        ENNReal.inv_rpow, one_div]
    · simp [indicator_of_notMem hyK]
  have h_avg_le :
      (⨍⁻ y in Metric.ball x_i R_star,
        K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y F))⁻¹ ^ (s * q)) y ∂μ) ≤
      ⨍⁻ y in Metric.ball x_i R_star, hk_q y ∂μ := by
    rw [setLAverage_eq, setLAverage_eq]
    exact ENNReal.div_le_div_right
      (setLIntegral_mono' Metric.isOpen_ball.measurableSet h_pt_hk) _
  have h_max_hk := TauCeti.setLAverage_le_uncenteredMaximalFunction μ hk_q hx_star
  simp only [eNorm_eq_self] at h_max_hk
  exact h_avg_le.trans h_max_hk

/-- Case 2 (`1 - δ ≤ avg_star`) of the per-ball pointwise maximal estimate. -/
theorem local_fractional_hardy_ball_pt_case2 {μ : Measure X} {c_μ : ℝ}
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s)
    {E : Set X} (hE : IsClosed E)
    {ε δ : ℝ} (hδ : 0 < δ)
    (h_bigpiece :
      ∀ {z : X}, z ∈ E → ∀ {r : ℝ}, 0 < r →
        ∀ (m : ℕ) {x : X},
          Metric.infDist x (truncationSet E z r) < (2 : ℝ) ^ (-(m : ℝ) + 1) * r →
          ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ) - 1) * r) / 4) < scaleBound E →
          ∀ K : Set X, MeasurableSet[borel X] K →
            (⨍⁻ y in Metric.ball x (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)),
              (Metric.ball x (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)) \ K).indicator 1 y ∂μ) ≤
              ENNReal.ofReal δ →
            ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ) - 1) * r) ^ (-(s * q))) ≤
              ENNReal.ofReal ε *
                ⨍⁻ y in Metric.ball x (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)),
                  K.indicator
                    (fun y ↦
                      (ENNReal.ofReal (Metric.infDist y (truncationSet E z r)))⁻¹ ^ (s * q)) y
                  ∂μ)
    {z : X} (hz : z ∈ E) {r : ℝ} (hr : 0 < r) (hr_bound : ENNReal.ofReal r < scaleBound E)
    {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v)
    {τ : ℝ} (hτ : 0 < τ)
    (hv_thick : ∀ x ∈ Metric.thickening τ (truncationSet E z r), v x = 0)
    (k : ℤ) {x_i : X} (hx_i : x_i ∈ Metric.ball z (2 * r) \ truncationSet E z r)
    {x : X}
    (hx : x ∈ Metric.ball z (2 * r) ∩
      Metric.ball x_i (Metric.infDist x_i (truncationSet E z r) / 2))
    (m : ℕ)
    (h_inf_lt_m : Metric.infDist x_i (truncationSet E z r) < (2 : ℝ) ^ (-(m : ℝ) + 1) * r)
    (hrm_le_ri :
      (2 : ℝ) ^ (-(m : ℝ) - 1) * r ≤ Metric.infDist x_i (truncationSet E z r) / 2)
    (h_case2 :
      1 - δ ≤
        ⨍ y in Metric.ball x_i (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)), mazyaTrunc v k y ∂μ) :
    let F : Set X := truncationSet E z r
    let C_poinc : ℝ := (2 : ℝ) ^ s * c_μ ^ (2 / p)
    let C_step0 : ℝ := c_μ ^ 3 * C_poinc * (8 : ℝ) ^ s
    let C_geom_s : ℝ := (1 - (2 : ℝ) ^ (-s))⁻¹
    let C_step_j : ℝ := c_μ * C_poinc * (2 : ℝ) ^ s * C_geom_s
    let C_case1 : ℝ := ((2 / δ) * (C_step0 + C_step_j)) ^ p
    let K_op : (X → ℝ) → X → X → ℝ≥0∞ := fun w x y ↦
      ENNReal.ofReal (|w x - w y| ^ p) /
        (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
    let gk_q : X → ℝ≥0∞ :=
      (Metric.ball z (8 * r)).indicator fun y ↦
        (∫⁻ w in Metric.ball z (8 * r), K_op (mazyaTrunc v k) y w ∂μ) ^ (q / p)
    let hk_q : X → ℝ≥0∞ :=
      (Metric.ball z (8 * r) \ F).indicator fun y ↦
        ENNReal.ofReal (mazyaTrunc v (k - 1) y ^ q) /
          ENNReal.ofReal (Metric.infDist y F ^ (s * q))
    let r_i : ℝ := Metric.infDist x_i F / 2
    ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) ≤
      ENNReal.ofReal (C_case1 * r_i ^ (s * p)) *
        TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
      ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q) * r_i ^ (s * p)) *
        TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) := by
  intro F C_poinc C_step0 C_geom_s C_step_j C_case1 K_op gk_q hk_q r_i
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp0 : 0 < p := zero_lt_one.trans (hq1.trans hqp)
  have hsq0 : 0 < s * q := mul_pos hs0 hq0
  have hpq0 : 0 < p / q := div_pos hp0 hq0
  obtain ⟨hzF, _, _⟩ := truncationSet_mem_and_subset hE hz hr
  have hF_closed : IsClosed F := isClosed_closure
  set B_8r : Set X := Metric.ball z (8 * r)
  have hxi_inf_pos : 0 < Metric.infDist x_i F :=
    (hF_closed.notMem_iff_infDist_pos ⟨z, hzF⟩).mp hx_i.2
  have hri_pos : 0 < r_i := by dsimp [r_i]; positivity
  let r_m : ℝ := (2 : ℝ) ^ (-(m : ℝ) - 1) * r
  have hrm_pos : 0 < r_m := by dsimp [r_m]; positivity
  let B_star : Set X := Metric.ball x_i (8 * r_m)
  have hBstar_sub_B8r : B_star ⊆ B_8r := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have h8rm : 8 * r_m ≤ 4 * r := by
      have h1 : (2 : ℝ) ^ (-(m : ℝ) - 1) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      norm_num at h1; dsimp [r_m]; nlinarith
    calc dist y z ≤ dist y x_i + dist x_i z := dist_triangle y x_i z
      _ < 8 * r_m + 2 * r := add_lt_add hy (Metric.mem_ball.mp hx_i.1)
      _ ≤ 8 * r := by linarith
  have hx_in_Bstar : x ∈ B_star := by
    have hri_lt_2rm : r_i < 2 * r_m := by
      have h1 : (2 : ℝ) ^ (-(m : ℝ) + 1) * r = 4 * r_m := by
        dsimp [r_m]
        rw [show -(m : ℝ) + 1 = (-(m : ℝ) - 1) + 2 by ring, Real.rpow_add zero_lt_two]
        norm_num; ring
      have hinf_lt : Metric.infDist x_i F < 4 * r_m := by rw [← h1]; exact h_inf_lt_m
      change Metric.infDist x_i F / 2 < 2 * r_m; linarith
    exact Metric.ball_subset_ball (by linarith : r_i ≤ 8 * r_m) hx.2
  obtain ⟨hK_borel, hK_avg⟩ := local_hardy_case2_compl_K Metric.isOpen_ball
    (hball_pos x_i (by positivity)) (hball_fin x_i (by positivity)) hBstar_sub_B8r
    hv.continuous k hδ h_case2
  have hscale_rm : ENNReal.ofReal (r_m / 4) < scaleBound E := by
    have hrm_le_r : r_m / 4 ≤ r := by
      have h1 : (2 : ℝ) ^ (-(m : ℝ) - 1) ≤ 1 := by
        rw [Real.rpow_def_of_pos zero_lt_two, Real.exp_le_one_iff]
        nlinarith [Real.log_nonneg one_le_two, show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      dsimp [r_m]; nlinarith
    exact (ENNReal.ofReal_le_ofReal hrm_le_r).trans_lt hr_bound
  have h_bp := h_bigpiece hz hr m h_inf_lt_m hscale_rm
    {y ∈ B_8r | (2 : ℝ) ^ k < |v y|} hK_borel hK_avg
  have h_ind_le_hk := local_hardy_case2_ind_hk (μ := μ) (B_8r := B_8r)
    hq0 hs0 hF_closed hzF hτ hv_thick k hx_in_Bstar
  have h2sq_pos : 0 < (2 : ℝ) ^ (s * q) := Real.rpow_pos_of_pos zero_lt_two _
  have hri_sq_pos : 0 < r_i ^ (s * q) := Real.rpow_pos_of_pos hri_pos _
  have hrm_nsq_pos : 0 < r_m ^ (-(s * q)) := Real.rpow_pos_of_pos hrm_pos _
  have hε0 : 0 ≤ ε := by
    by_contra! hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le, zero_mul] at h_bp
    exact not_lt_of_ge h_bp (ENNReal.ofReal_pos.mpr hrm_nsq_pos)
  have h_1_le_hk : (1 : ℝ≥0∞) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) * r_i ^ (s * q)) *
        TauCeti.uncenteredMaximalFunction μ hk_q x := by
    have h1 : ENNReal.ofReal (r_m ^ (-(s * q))) ≤
        ENNReal.ofReal ε * TauCeti.uncenteredMaximalFunction μ hk_q x :=
      h_bp.trans (mul_le_mul_right h_ind_le_hk _)
    have h2 := mul_le_mul_left h1 (ENNReal.ofReal ((2 : ℝ) ^ (s * q) * r_i ^ (s * q)))
    rw [← ENNReal.ofReal_mul hrm_nsq_pos.le, mul_assoc (ENNReal.ofReal ε),
      mul_comm (TauCeti.uncenteredMaximalFunction μ hk_q x), ← mul_assoc (ENNReal.ofReal ε),
      ← ENNReal.ofReal_mul hε0] at h2
    have h_one_le : (1 : ℝ) ≤ r_m ^ (-(s * q)) * ((2 : ℝ) ^ (s * q) * r_i ^ (s * q)) := by
      have h_inv : r_m ^ (s * q) * r_m ^ (-(s * q)) = 1 := by
        rw [← Real.rpow_add hrm_pos, add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = r_m ^ (s * q) * r_m ^ (-(s * q)) := h_inv.symm
        _ ≤ (2 : ℝ) ^ (s * q) * r_i ^ (s * q) * r_m ^ (-(s * q)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (Real.one_le_rpow one_le_two hsq0.le)
              (Real.rpow_le_rpow hrm_pos.le hrm_le_ri hsq0.le)
              (Real.rpow_nonneg hrm_pos.le _) h2sq_pos.le |>.trans_eq' (one_mul _))
            hrm_nsq_pos.le
        _ = r_m ^ (-(s * q)) * ((2 : ℝ) ^ (s * q) * r_i ^ (s * q)) := by ring
    rw [show ε * ((2 : ℝ) ^ (s * q) * r_i ^ (s * q)) =
      ((2 : ℝ) ^ (s * q) * ε) * r_i ^ (s * q) by ring] at h2
    exact ((ENNReal.ofReal_one.symm).trans_le (ENNReal.ofReal_le_ofReal h_one_le)).trans h2
  have h_pow_pq := ENNReal.rpow_le_rpow h_1_le_hk hpq0.le
  rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hpq0.le,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg h2sq_pos.le hε0) hri_sq_pos.le)
      hpq0.le,
    Real.mul_rpow (mul_nonneg h2sq_pos.le hε0) hri_sq_pos.le, ← Real.rpow_mul hri_pos.le,
    show s * q * (p / q) = s * p by field_simp [hq0.ne']] at h_pow_pq
  have h_vk1_le1 : ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have habs1 : |mazyaTrunc v (k + 1) x| ≤ 1 := abs_le.mpr
      ⟨by linarith [mazyaTrunc_nonneg v (k + 1) x], mazyaTrunc_le_one v (k + 1) x⟩
    exact (Real.rpow_le_rpow (abs_nonneg _) habs1 hp0.le).trans_eq (Real.one_rpow p)
  exact (h_vk1_le1.trans h_pow_pq).trans (le_add_of_nonneg_left zero_le)

omit [MetricSpace X] [OpensMeasurableSpace X] in
private lemma ofReal_abs_setAverage_sub_le {μ : Measure X} {B_sub B_sup : Set X}
    (h_sub : B_sub ⊆ B_sup) (hsub_pos : 0 < μ B_sub) (hsub_fin : μ B_sub < ⊤)
    (hsup_pos : 0 < μ B_sup) (hsup_fin : μ B_sup < ⊤) {C_vol : ℝ}
    (hμ_le : μ B_sup ≤ ENNReal.ofReal C_vol * μ B_sub) {f : X → ℝ}
    (hf_sup : IntegrableOn f B_sup μ) :
    ENNReal.ofReal (|(⨍ y in B_sub, f y ∂μ) - (⨍ y in B_sup, f y ∂μ)|) ≤
      ENNReal.ofReal C_vol *
        ENNReal.ofReal (⨍ y in B_sup, |f y - ⨍ w in B_sup, f w ∂μ| ∂μ) := by
  let avg_sup : ℝ := ⨍ w in B_sup, f w ∂μ
  have hf_sub : IntegrableOn f B_sub μ := hf_sup.mono_set h_sub
  have hsub_real_pos : 0 < μ.real B_sub := ENNReal.toReal_pos hsub_pos.ne' hsub_fin.ne
  have hsup_real_pos : 0 < μ.real B_sup := ENNReal.toReal_pos hsup_pos.ne' hsup_fin.ne
  have h_avg_diff : |(⨍ y in B_sub, f y ∂μ) - avg_sup| ≤ ⨍ y in B_sub, |f y - avg_sup| ∂μ := by
    have h1 : (⨍ y in B_sub, f y ∂μ) - avg_sup = ⨍ y in B_sub, (f y - avg_sup) ∂μ := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
        integral_sub hf_sub (integrableOn_const hsub_fin.ne),
        setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hsub_real_pos.ne']
    rw [h1, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      abs_mul, abs_of_pos (inv_pos.mpr hsub_real_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsub_real_pos.le)
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun y ↦ f y - avg_sup)
  have hint_sub : IntegrableOn (fun y ↦ |f y - avg_sup|) B_sub μ :=
    (hf_sub.sub (integrableOn_const hsub_fin.ne)).norm
  have hint_sup : IntegrableOn (fun y ↦ |f y - avg_sup|) B_sup μ :=
    (hf_sup.sub (integrableOn_const hsup_fin.ne)).norm
  have h_lint_sub :
      ENNReal.ofReal (⨍ y in B_sub, |f y - avg_sup| ∂μ) ≤
        ENNReal.ofReal C_vol * ⨍⁻ y in B_sup, ENNReal.ofReal |f y - avg_sup| ∂μ := by
    rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hsub_real_pos.le),
      ofReal_integral_eq_lintegral_ofReal hint_sub
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.ofReal_inv_of_pos hsub_real_pos, Measure.real, ENNReal.ofReal_toReal hsub_fin.ne]
    have h_mono :
        (∫⁻ y in B_sub, ENNReal.ofReal |f y - avg_sup| ∂μ) ≤
          μ B_sup * ⨍⁻ y in B_sup, ENNReal.ofReal |f y - avg_sup| ∂μ := by
      rw [setLAverage_eq, ENNReal.mul_div_cancel hsup_pos.ne' hsup_fin.ne]
      exact lintegral_mono_set h_sub
    calc (μ B_sub)⁻¹ * ∫⁻ y in B_sub, ENNReal.ofReal |f y - avg_sup| ∂μ
      _ = (∫⁻ y in B_sub, ENNReal.ofReal |f y - avg_sup| ∂μ) / μ B_sub := by
        rw [← ENNReal.div_eq_inv_mul]
      _ ≤ (μ B_sup * ⨍⁻ y in B_sup, ENNReal.ofReal |f y - avg_sup| ∂μ) / μ B_sub :=
        ENNReal.div_le_div_right h_mono _
      _ ≤ ((ENNReal.ofReal C_vol * μ B_sub) *
            ⨍⁻ y in B_sup, ENNReal.ofReal |f y - avg_sup| ∂μ) / μ B_sub :=
        ENNReal.div_le_div_right (mul_le_mul_left hμ_le _) _
      _ = ENNReal.ofReal C_vol * ⨍⁻ y in B_sup, ENNReal.ofReal |f y - avg_sup| ∂μ := by
        rw [mul_assoc, mul_comm (μ B_sub), ← mul_assoc,
          ENNReal.mul_div_cancel_right hsub_pos.ne' hsub_fin.ne]
  have h_lint_eq_sup :
      (⨍⁻ y in B_sup, ENNReal.ofReal |f y - avg_sup| ∂μ) =
        ENNReal.ofReal (⨍ y in B_sup, |f y - avg_sup| ∂μ) := by
    rw [setLAverage_eq, setAverage_eq, smul_eq_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hsup_real_pos.le),
      ofReal_integral_eq_lintegral_ofReal hint_sup
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.ofReal_inv_of_pos hsup_real_pos, Measure.real, ENNReal.ofReal_toReal hsup_fin.ne,
      ← ENNReal.div_eq_inv_mul]
  exact (ENNReal.ofReal_le_ofReal h_avg_diff).trans
    (h_lint_sub.trans_eq (congrArg (ENNReal.ofReal C_vol * ·) h_lint_eq_sup))

omit [OpensMeasurableSpace X] in
private noncomputable def case1MaxG (μ : Measure X) (B_8r : Set X) (s p q : ℝ) (vk : X → ℝ) :
    X → ℝ≥0∞ :=
  B_8r.indicator fun y ↦
    (∫⁻ w in B_8r,
      ENNReal.ofReal (|vk y - vk w| ^ p) /
        (ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w))) ∂μ) ^ (q / p)

private lemma local_hardy_case1_poincare_sub {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s)
    {B_8r : Set X} {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) (k : ℤ)
    {x y₀ : X} {R_b : ℝ} (hRb : 0 < R_b) (hx_in : x ∈ Metric.ball y₀ R_b)
    (hB_sub8 : Metric.ball y₀ R_b ⊆ B_8r) :
    let C_poinc : ℝ := (2 : ℝ) ^ s * c_μ ^ (2 / p)
    ENNReal.ofReal
        (⨍ y in Metric.ball y₀ R_b,
          |mazyaTrunc v k y - ⨍ w in Metric.ball y₀ R_b, mazyaTrunc v k w ∂μ| ∂μ) ≤
      ENNReal.ofReal (C_poinc * R_b ^ s) *
        TauCeti.uncenteredMaximalFunction μ (case1MaxG μ B_8r s p q (mazyaTrunc v k)) x ^
          (1 / q) := by
  intro C_poinc
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp0 : 0 < p := zero_lt_one.trans (hq1.trans hqp)
  have hqp0 : 0 < q / p := div_pos hq0 hp0
  let vk : X → ℝ := mazyaTrunc v k
  have hvk_lip : LipschitzWith (Real.toNNReal ((2 : ℝ) ^ (-k)) * L) vk :=
    lipschitzWith_mazyaTrunc hv k
  have hRb_pos : 0 < μ (Metric.ball y₀ R_b) := hball_pos y₀ hRb
  have hRb_fin : μ (Metric.ball y₀ R_b) < ⊤ := hball_fin y₀ hRb
  have hvk_int_Rb : IntegrableOn vk (Metric.ball y₀ R_b) μ :=
    integrableOn_mazyaTrunc_of_measure_lt_top hv.continuous k hRb_fin
  have hint_osc : IntegrableOn (fun y ↦ |vk y - ⨍ w in Metric.ball y₀ R_b, vk w ∂μ|)
      (Metric.ball y₀ R_b) μ :=
    (hvk_int_Rb.sub (integrableOn_const hRb_fin.ne)).norm
  have h_eq_lint :
      ENNReal.ofReal
          (⨍ y in Metric.ball y₀ R_b, |vk y - ⨍ w in Metric.ball y₀ R_b, vk w ∂μ| ∂μ) =
        ⨍⁻ y in Metric.ball y₀ R_b,
          ENNReal.ofReal |vk y - ⨍ w in Metric.ball y₀ R_b, vk w ∂μ| ∂μ := by
    have hμ_real_pos : 0 < μ.real (Metric.ball y₀ R_b) :=
      ENNReal.toReal_pos hRb_pos.ne' hRb_fin.ne
    rw [setLAverage_eq, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul,
      ENNReal.ofReal_div_of_pos hμ_real_pos,
      ofReal_integral_eq_lintegral_ofReal hint_osc
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
      Measure.real, ENNReal.ofReal_toReal hRb_fin.ne, ENNReal.div_eq_inv_mul]
  rw [h_eq_lint]
  have h_poinc :=
    fractional_poincare_ball hcμ hball_pos hball_fin hdoub hs0 hq1.le hqp.le y₀ hRb hvk_lip
  have h_inner_gk :
      (⨍⁻ y in Metric.ball y₀ R_b,
        (∫⁻ w in Metric.ball y₀ R_b,
          ENNReal.ofReal (|vk y - vk w| ^ p) /
            (ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w))) ∂μ) ^
          (q / p) ∂μ) ≤
      TauCeti.uncenteredMaximalFunction μ (case1MaxG μ B_8r s p q vk) x := by
    have h_le_gk :
        (⨍⁻ y in Metric.ball y₀ R_b,
          (∫⁻ w in Metric.ball y₀ R_b,
            ENNReal.ofReal (|vk y - vk w| ^ p) /
              (ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w))) ∂μ) ^
            (q / p) ∂μ) ≤
        ⨍⁻ y in Metric.ball y₀ R_b, case1MaxG μ B_8r s p q vk y ∂μ := by
      rw [setLAverage_eq, setLAverage_eq]
      apply ENNReal.div_le_div_right
      refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
      dsimp [case1MaxG]
      rw [indicator_of_mem (hB_sub8 hy)]
      exact ENNReal.rpow_le_rpow (lintegral_mono_set hB_sub8) hqp0.le
    have h_max_gk :=
      TauCeti.setLAverage_le_uncenteredMaximalFunction μ (case1MaxG μ B_8r s p q vk) hx_in
    simp only [eNorm_eq_self] at h_max_gk
    exact h_le_gk.trans h_max_gk
  exact h_poinc.trans (mul_le_mul_right (ENNReal.rpow_le_rpow h_inner_gk (by positivity)) _)

private lemma local_hardy_case1_head_J {μ : Measure X}
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    {δ R0 : ℝ} (hδ : 0 < δ) (hR0_pos : 0 < R0)
    {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) (k : ℤ) (x : X) :
    ∃ J : ℕ, |mazyaTrunc v k x -
      ⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), mazyaTrunc v k y ∂μ| ≤ δ / 2 := by
  let vk : X → ℝ := mazyaTrunc v k
  let Lk : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ (-k)) * L
  have hvk_lip : LipschitzWith Lk vk := lipschitzWith_mazyaTrunc hv k
  let R_j : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℝ)) * R0
  have hRj_pos : ∀ j : ℕ, 0 < R_j j := fun j ↦ by dsimp [R_j]; positivity
  have h_tendsto : Filter.Tendsto (fun n : ℕ ↦ (Lk : ℝ) * R_j n) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : (fun n : ℕ ↦ (Lk : ℝ) * R_j n) = fun n : ℕ ↦ ((Lk : ℝ) * R0) * ((2 : ℝ)⁻¹) ^ n := by
      ext n; dsimp [R_j]
      rw [← Real.rpow_natCast, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; ring
    rw [h2]; simpa using h1.const_mul ((Lk : ℝ) * R0)
  obtain ⟨J, hJ_tend⟩ := Metric.tendsto_atTop.mp h_tendsto (δ / 2) (by positivity)
  have hJ_le : (Lk : ℝ) * R_j J ≤ δ / 2 := by
    have h1 := hJ_tend J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  refine ⟨J, ?_⟩
  have hBJ_pos : 0 < μ (Metric.ball x (R_j J)) := hball_pos x (hRj_pos J)
  have hBJ_fin : μ (Metric.ball x (R_j J)) < ⊤ := hball_fin x (hRj_pos J)
  have hμJ_pos : 0 < μ.real (Metric.ball x (R_j J)) := ENNReal.toReal_pos hBJ_pos.ne' hBJ_fin.ne
  have hvk_int_J : IntegrableOn vk (Metric.ball x (R_j J)) μ :=
    integrableOn_mazyaTrunc_of_measure_lt_top hv.continuous k hBJ_fin
  have h1 : vk x - ⨍ y in Metric.ball x (R_j J), vk y ∂μ =
      ⨍ y in Metric.ball x (R_j J), (vk x - vk y) ∂μ := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      integral_sub (integrableOn_const hBJ_fin.ne) hvk_int_J,
      setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hμJ_pos.ne']
  rw [h1, setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hμJ_pos)]
  have h_bound_J : ∀ y ∈ Metric.ball x (R_j J), ‖vk x - vk y‖ ≤ (Lk : ℝ) * R_j J := by
    intro y hy
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    have hdist_le : dist x y ≤ R_j J := by rw [dist_comm]; exact (Metric.mem_ball.mp hy).le
    exact (hvk_lip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hdist_le Lk.coe_nonneg)
  have h_int_le := norm_setIntegral_le_of_norm_le_const hBJ_fin h_bound_J
  calc (μ.real (Metric.ball x (R_j J)))⁻¹ * ‖∫ y in Metric.ball x (R_j J), (vk x - vk y) ∂μ‖
    _ ≤ (μ.real (Metric.ball x (R_j J)))⁻¹ * ((Lk : ℝ) * R_j J * μ.real (Metric.ball x (R_j J))) :=
      mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hμJ_pos.le)
    _ = (Lk : ℝ) * R_j J := by field_simp [hμJ_pos.ne']
    _ ≤ δ / 2 := hJ_le

private lemma local_hardy_case1_term_j {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s)
    {B_8r : Set X} {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) (k : ℤ)
    {x : X} {R0 r_i : ℝ} (hR0_pos : 0 < R0) (hri_pos : 0 < r_i) (hR0_le : R0 ≤ 2 * r_i)
    (hB0_sub8 : Metric.ball x R0 ⊆ B_8r) (J : ℕ) :
    let C_poinc : ℝ := (2 : ℝ) ^ s * c_μ ^ (2 / p)
    let C_geom_s : ℝ := (1 - (2 : ℝ) ^ (-s))⁻¹
    let C_step_j : ℝ := c_μ * C_poinc * (2 : ℝ) ^ s * C_geom_s
    ENNReal.ofReal
        (|(⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), mazyaTrunc v k y ∂μ) -
          (⨍ y in Metric.ball x R0, mazyaTrunc v k y ∂μ)|) ≤
      ENNReal.ofReal (C_step_j * r_i ^ s) *
        TauCeti.uncenteredMaximalFunction μ (case1MaxG μ B_8r s p q (mazyaTrunc v k)) x ^
          (1 / q) := by
  intro C_poinc C_geom_s C_step_j
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hCgeoms_pos : 0 < C_geom_s := inv_pos.mpr
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs0)))
  let vk : X → ℝ := mazyaTrunc v k
  let gk_q : X → ℝ≥0∞ := case1MaxG μ B_8r s p q vk
  let R_j : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℝ)) * R0
  let B'_j : ℕ → Set X := fun j ↦ Metric.ball x (R_j j)
  have hRj_pos : ∀ j : ℕ, 0 < R_j j := fun j ↦ by dsimp [R_j]; positivity
  have hBj_sub_B0 : ∀ j : ℕ, B'_j j ⊆ Metric.ball x R0 := fun j ↦ by
    refine Metric.ball_subset_ball ?_
    have h1 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 := by
      rw [Real.rpow_def_of_pos zero_lt_two, Real.exp_le_one_iff]
      nlinarith [Real.log_nonneg one_le_two, show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    dsimp [R_j]; nlinarith
  have h_telesc : ∀ n : ℕ,
      |(⨍ y in B'_j n, vk y ∂μ) - (⨍ y in B'_j 0, vk y ∂μ)| ≤
        ∑ j ∈ Finset.range n, |(⨍ y in B'_j (j + 1), vk y ∂μ) - (⨍ y in B'_j j, vk y ∂μ)| := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc |(⨍ y in B'_j (n + 1), vk y ∂μ) - (⨍ y in B'_j 0, vk y ∂μ)|
        _ ≤ |(⨍ y in B'_j (n + 1), vk y ∂μ) - (⨍ y in B'_j n, vk y ∂μ)| +
              |(⨍ y in B'_j n, vk y ∂μ) - (⨍ y in B'_j 0, vk y ∂μ)| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
  have h_step_j : ∀ j : ℕ,
      ENNReal.ofReal (|(⨍ y in B'_j (j + 1), vk y ∂μ) - (⨍ y in B'_j j, vk y ∂μ)|) ≤
        ENNReal.ofReal (c_μ * C_poinc * R0 ^ s * ((2 : ℝ) ^ (-s)) ^ j) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := by
    intro j
    have hRj_double : R_j j = 2 * R_j (j + 1) := by
      dsimp [R_j]; rw [show -((j : ℝ)) = -((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.rpow_add zero_lt_two, Real.rpow_one]; ring
    have hμ_step : μ (B'_j j) ≤ ENNReal.ofReal c_μ * μ (B'_j (j + 1)) := by
      rw [show B'_j j = Metric.ball x (2 * R_j (j + 1)) by dsimp [B'_j]; rw [hRj_double]]
      exact hdoub x (hRj_pos (j + 1))
    have hRj_pow : (R_j j) ^ s = R0 ^ s * ((2 : ℝ) ^ (-s)) ^ j := by
      dsimp [R_j]
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hR0_pos.le,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        mul_comm (R0 ^ s)]
      congr 2; ring
    have h_avg_le := ofReal_abs_setAverage_sub_le
      (Metric.ball_subset_ball (by linarith [hRj_pos (j + 1)] : R_j (j + 1) ≤ R_j j))
      (hball_pos x (hRj_pos (j + 1))) (hball_fin x (hRj_pos (j + 1)))
      (hball_pos x (hRj_pos j)) (hball_fin x (hRj_pos j)) hμ_step
      (integrableOn_mazyaTrunc_of_measure_lt_top hv.continuous k (hball_fin x (hRj_pos j)))
    have h_poinc := local_hardy_case1_poincare_sub hcμ hball_pos hball_fin hdoub hq1 hqp hs0
      hv k (hRj_pos j) (Metric.mem_ball_self (hRj_pos j)) ((hBj_sub_B0 j).trans hB0_sub8)
    refine h_avg_le.trans ((mul_le_mul_right h_poinc _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc0.le, hRj_pow]; congr 2; ring
  have hB0_eq : B'_j 0 = Metric.ball x R0 := by dsimp [B'_j, R_j]; simp
  rw [← hB0_eq]
  refine (ENNReal.ofReal_le_ofReal (h_telesc J)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  calc ∑ j ∈ Finset.range J,
        ENNReal.ofReal (|(⨍ y in B'_j (j + 1), vk y ∂μ) - (⨍ y in B'_j j, vk y ∂μ)|)
    _ ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal (c_μ * C_poinc * R0 ^ s * ((2 : ℝ) ^ (-s)) ^ j) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) :=
      Finset.sum_le_sum fun j _ ↦ h_step_j j
    _ = ENNReal.ofReal (∑ j ∈ Finset.range J, c_μ * C_poinc * R0 ^ s * ((2 : ℝ) ^ (-s)) ^ j) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    _ ≤ ENNReal.ofReal (C_step_j * r_i ^ s) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [← Finset.mul_sum]
      have hq0_s : 0 ≤ (2 : ℝ) ^ (-s) := Real.rpow_nonneg zero_le_two _
      have hq1_s : (2 : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs0)
      have hgeom_le : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-s)) ^ j ≤ C_geom_s := by
        dsimp [C_geom_s]
        exact ((summable_geometric_of_lt_one hq0_s hq1_s).sum_le_tsum (Finset.range J)
          (fun _ _ ↦ by positivity)).trans_eq (tsum_geometric_of_lt_one hq0_s hq1_s)
      have hR0_pow : R0 ^ s ≤ (2 : ℝ) ^ s * r_i ^ s := by
        have h1 : R0 ^ s ≤ (2 * r_i) ^ s := Real.rpow_le_rpow hR0_pos.le hR0_le hs0.le
        rwa [Real.mul_rpow zero_le_two hri_pos.le] at h1
      dsimp [C_step_j]
      calc c_μ * C_poinc * R0 ^ s * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-s)) ^ j
        _ ≤ c_μ * C_poinc * R0 ^ s * C_geom_s := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
        _ ≤ c_μ * C_poinc * ((2 : ℝ) ^ s * r_i ^ s) * C_geom_s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR0_pow (by positivity))
            hCgeoms_pos.le
        _ = c_μ * C_poinc * (2 : ℝ) ^ s * C_geom_s * r_i ^ s := by ring

private lemma local_hardy_case1_term0 {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s)
    {B_8r : Set X} {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) (k : ℤ)
    {x_i x : X} {r_m r_i : ℝ} (hrm_pos : 0 < r_m) (hri_pos : 0 < r_i)
    (hrm_le_ri : r_m ≤ r_i) (hri_lt_2rm : r_i < 2 * r_m)
    (hx_ball : dist x x_i < r_i) (hBstar_sub8 : Metric.ball x_i (8 * r_m) ⊆ B_8r) :
    let C_poinc : ℝ := (2 : ℝ) ^ s * c_μ ^ (2 / p)
    let C_step0 : ℝ := c_μ ^ 3 * C_poinc * (8 : ℝ) ^ s
    ENNReal.ofReal
        (|(⨍ y in Metric.ball x (2 * r_m), mazyaTrunc v k y ∂μ) -
          (⨍ y in Metric.ball x_i (8 * r_m), mazyaTrunc v k y ∂μ)|) ≤
      ENNReal.ofReal (C_step0 * r_i ^ s) *
        TauCeti.uncenteredMaximalFunction μ (case1MaxG μ B_8r s p q (mazyaTrunc v k)) x ^
          (1 / q) := by
  intro C_poinc C_step0
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  let gk_q : X → ℝ≥0∞ := case1MaxG μ B_8r s p q (mazyaTrunc v k)
  let R0 : ℝ := 2 * r_m
  have hR0_pos : 0 < R0 := by dsimp [R0]; positivity
  let B'_0 : Set X := Metric.ball x R0
  let B_star : Set X := Metric.ball x_i (8 * r_m)
  have hB'0_sub : B'_0 ⊆ B_star := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x_i ≤ dist y x + dist x x_i := dist_triangle y x x_i
      _ < R0 + r_i := add_lt_add hy hx_ball
      _ ≤ 8 * r_m := by dsimp [R0]; linarith
  have hBstar_sub : B_star ⊆ Metric.ball x ((2 : ℝ) ^ (3 : ℕ) * R0) := fun w hw ↦ by
    rw [Metric.mem_ball] at hw ⊢
    calc dist w x ≤ dist w x_i + dist x_i x := dist_triangle w x_i x
      _ < 8 * r_m + r_i := add_lt_add hw (by rw [dist_comm]; exact hx_ball)
      _ < (2 : ℝ) ^ (3 : ℕ) * R0 := by dsimp [R0]; norm_num; linarith
  have hμ_star_le : μ B_star ≤ ENNReal.ofReal (c_μ ^ 3) * μ B'_0 :=
    (measure_mono hBstar_sub).trans (measure_ball_two_pow_mul_le hc0.le hdoub 3 x hR0_pos)
  have h_avg_le := ofReal_abs_setAverage_sub_le hB'0_sub
    (hball_pos x hR0_pos) (hball_fin x hR0_pos)
    (hball_pos x_i (by positivity)) (hball_fin x_i (by positivity)) hμ_star_le
    (integrableOn_mazyaTrunc_of_measure_lt_top hv.continuous k (hball_fin x_i (by positivity)))
  have h_poinc := local_hardy_case1_poincare_sub hcμ hball_pos hball_fin hdoub hq1 hqp hs0
    hv k (by positivity : 0 < 8 * r_m)
    (Metric.mem_ball.mpr (by linarith : dist x x_i < 8 * r_m)) hBstar_sub8
  have h_cstep0 : c_μ ^ 3 * (C_poinc * (8 * r_m) ^ s) ≤ C_step0 * r_i ^ s := by
    dsimp [C_step0]
    have hr_pow : (8 * r_m) ^ s ≤ (8 * r_i) ^ s :=
      Real.rpow_le_rpow (by positivity) (by linarith) hs0.le
    rw [Real.mul_rpow (by norm_num) hri_pos.le] at hr_pow
    have hCpoinc_pos : 0 < C_poinc := by dsimp [C_poinc]; positivity
    nlinarith [show 0 < c_μ ^ 3 * C_poinc by positivity]
  calc ENNReal.ofReal (|(⨍ y in B'_0, mazyaTrunc v k y ∂μ) -
        (⨍ y in B_star, mazyaTrunc v k y ∂μ)|)
    _ ≤ ENNReal.ofReal (c_μ ^ 3) *
          (ENNReal.ofReal (C_poinc * (8 * r_m) ^ s) *
            TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q)) :=
      h_avg_le.trans (mul_le_mul_right h_poinc _)
    _ = ENNReal.ofReal (c_μ ^ 3 * (C_poinc * (8 * r_m) ^ s)) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C_step0 * r_i ^ s) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal h_cstep0) _

/-- Case 1 (`avg_star < 1 - δ`) of the per-ball pointwise maximal estimate. -/
theorem local_fractional_hardy_ball_pt_case1 {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s)
    {E : Set X} (hE : IsClosed E)
    {ε δ : ℝ} (hδ : 0 < δ)
    {z : X} (hz : z ∈ E) {r : ℝ} (hr : 0 < r)
    {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v)
    (k : ℤ) {x_i : X} (hx_i : x_i ∈ Metric.ball z (2 * r) \ truncationSet E z r)
    {x : X}
    (hx : x ∈ Metric.ball z (2 * r) ∩
      Metric.ball x_i (Metric.infDist x_i (truncationSet E z r) / 2))
    (hvk1_zero : mazyaTrunc v (k + 1) x ≠ 0)
    (m : ℕ)
    (h_inf_ge_m : (2 : ℝ) ^ (-(m : ℝ)) * r ≤ Metric.infDist x_i (truncationSet E z r))
    (h_inf_lt_m : Metric.infDist x_i (truncationSet E z r) < (2 : ℝ) ^ (-(m : ℝ) + 1) * r)
    (h_case1 :
      (⨍ y in Metric.ball x_i (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)), mazyaTrunc v k y ∂μ) <
        1 - δ) :
    let F : Set X := truncationSet E z r
    let C_poinc : ℝ := (2 : ℝ) ^ s * c_μ ^ (2 / p)
    let C_step0 : ℝ := c_μ ^ 3 * C_poinc * (8 : ℝ) ^ s
    let C_geom_s : ℝ := (1 - (2 : ℝ) ^ (-s))⁻¹
    let C_step_j : ℝ := c_μ * C_poinc * (2 : ℝ) ^ s * C_geom_s
    let C_case1 : ℝ := ((2 / δ) * (C_step0 + C_step_j)) ^ p
    let K_op : (X → ℝ) → X → X → ℝ≥0∞ := fun w x y ↦
      ENNReal.ofReal (|w x - w y| ^ p) /
        (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
    let gk_q : X → ℝ≥0∞ :=
      (Metric.ball z (8 * r)).indicator fun y ↦
        (∫⁻ w in Metric.ball z (8 * r), K_op (mazyaTrunc v k) y w ∂μ) ^ (q / p)
    let hk_q : X → ℝ≥0∞ :=
      (Metric.ball z (8 * r) \ F).indicator fun y ↦
        ENNReal.ofReal (mazyaTrunc v (k - 1) y ^ q) /
          ENNReal.ofReal (Metric.infDist y F ^ (s * q))
    let r_i : ℝ := Metric.infDist x_i F / 2
    ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) ≤
      ENNReal.ofReal (C_case1 * r_i ^ (s * p)) *
        TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
      ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q) * r_i ^ (s * p)) *
        TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) := by
  intro F C_poinc C_step0 C_geom_s C_step_j C_case1 K_op gk_q hk_q r_i
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp0 : 0 < p := zero_lt_one.trans (hq1.trans hqp)
  have hCstep0_pos : 0 < C_step0 := by
    have : 0 < C_poinc := by dsimp [C_poinc]; positivity
    dsimp [C_step0]; positivity
  have hCstepj_pos : 0 < C_step_j := by
    have : 0 < C_poinc := by dsimp [C_poinc]; positivity
    have : 0 < C_geom_s :=
      inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs0)))
    dsimp [C_step_j]; positivity
  obtain ⟨hzF, _, _⟩ := truncationSet_mem_and_subset hE hz hr
  have hF_closed : IsClosed F := isClosed_closure
  set B_8r : Set X := Metric.ball z (8 * r)
  let vk : X → ℝ := mazyaTrunc v k
  have hxi_inf_pos : 0 < Metric.infDist x_i F :=
    (hF_closed.notMem_iff_infDist_pos ⟨z, hzF⟩).mp hx_i.2
  have hri_pos : 0 < r_i := by dsimp [r_i]; positivity
  let r_m : ℝ := (2 : ℝ) ^ (-(m : ℝ) - 1) * r
  have hrm_pos : 0 < r_m := by dsimp [r_m]; positivity
  have hrm_le_ri : r_m ≤ r_i := by
    dsimp [r_m, r_i]
    have hpow : (2 : ℝ) ^ (-(m : ℝ)) * r = 2 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r) := by
      conv_lhs =>
        rw [show -(m : ℝ) = (-(m : ℝ) - 1) + 1 by ring, Real.rpow_add zero_lt_two,
          Real.rpow_one]
      ring
    linarith
  let B_star : Set X := Metric.ball x_i (8 * r_m)
  have hBstar_sub_B8r : B_star ⊆ B_8r := by
    intro y hy; rw [Metric.mem_ball] at hy ⊢
    have h8rm : 8 * r_m ≤ 4 * r := by
      have h1 : (2 : ℝ) ^ (-(m : ℝ) - 1) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      norm_num at h1; dsimp [r_m]; nlinarith
    calc dist y z ≤ dist y x_i + dist x_i z := dist_triangle y x_i z
      _ < 8 * r_m + 2 * r := add_lt_add hy (Metric.mem_ball.mp hx_i.1)
      _ ≤ 8 * r := by linarith
  have hri_lt_2rm : r_i < 2 * r_m := by
    have h1 : (2 : ℝ) ^ (-(m : ℝ) + 1) * r = 4 * r_m := by
      dsimp [r_m]; rw [show -(m : ℝ) + 1 = (-(m : ℝ) - 1) + 2 by ring, Real.rpow_add zero_lt_two]
      norm_num; ring
    have hinf_lt : Metric.infDist x_i F < 4 * r_m := by rw [← h1]; exact h_inf_lt_m
    change Metric.infDist x_i F / 2 < 2 * r_m; linarith
  let avg_star : ℝ := ⨍ y in B_star, vk y ∂μ
  have hvk_x_one : vk x = 1 := mazyaTrunc_eq_one_of_le (by
    by_contra! hle; exact hvk1_zero (mazyaTrunc_eq_zero_of_le hle.le))
  have h_delta_lt : δ < |vk x - avg_star| := by
    rw [hvk_x_one, abs_of_pos (by linarith [h_case1])]; linarith [h_case1]
  let R0 : ℝ := (2 : ℝ) ^ (-(m : ℝ)) * r
  have hR0_pos : 0 < R0 := by dsimp [R0]; positivity
  have hR0_le : R0 ≤ 2 * r_i := by dsimp [R0, r_i]; linarith
  have hR0_eq : R0 = 2 * r_m := by
    dsimp [R0, r_m]
    conv_lhs =>
      rw [show -(m : ℝ) = (-(m : ℝ) - 1) + 1 by ring, Real.rpow_add zero_lt_two,
        Real.rpow_one]
    ring
  let B'_0 : Set X := Metric.ball x R0
  have hB'0_sub8 : B'_0 ⊆ B_8r := fun y hy ↦ hBstar_sub_B8r (by
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x_i ≤ dist y x + dist x x_i := dist_triangle y x x_i
      _ < R0 + r_i := add_lt_add hy (Metric.mem_ball.mp hx.2)
      _ ≤ 8 * r_m := by linarith)
  have h_term0 : ENNReal.ofReal (|(⨍ y in B'_0, vk y ∂μ) - avg_star|) ≤
      ENNReal.ofReal (C_step0 * r_i ^ s) *
        TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := by
    have h0 := local_hardy_case1_term0 hcμ hball_pos hball_fin hdoub hq1 hqp hs0 hv k
      hrm_pos hri_pos hrm_le_ri hri_lt_2rm (Metric.mem_ball.mp hx.2) hBstar_sub_B8r
    dsimp only [case1MaxG] at h0
    simpa only [B'_0, hR0_eq] using h0
  obtain ⟨J, h_head_J⟩ := local_hardy_case1_head_J hball_pos hball_fin hδ hR0_pos hv k x
  have h_term_j :
      ENNReal.ofReal (|(⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), vk y ∂μ) -
          (⨍ y in B'_0, vk y ∂μ)|) ≤
        ENNReal.ofReal (C_step_j * r_i ^ s) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := by
    have hj := local_hardy_case1_term_j hcμ hball_pos hball_fin hdoub hq1 hqp hs0
      hv k hR0_pos hri_pos hR0_le hB'0_sub8 J
    dsimp only [case1MaxG] at hj
    exact hj
  have h_half_delta :
      δ / 2 ≤ |(⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), vk y ∂μ) -
          (⨍ y in B'_0, vk y ∂μ)| + |(⨍ y in B'_0, vk y ∂μ) - avg_star| := by
    have htri : |vk x - avg_star| ≤
        |vk x - ⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), vk y ∂μ| +
          |(⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), vk y ∂μ) -
            (⨍ y in B'_0, vk y ∂μ)| + |(⨍ y in B'_0, vk y ∂μ) - avg_star| := by
      rw [show vk x - avg_star =
        (vk x - ⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), vk y ∂μ) +
          ((⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), vk y ∂μ) -
            (⨍ y in B'_0, vk y ∂μ)) + ((⨍ y in B'_0, vk y ∂μ) - avg_star) by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    linarith
  have h_1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 / δ) * (C_step0 + C_step_j) * r_i ^ s) *
      TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := by
    have h_step_sum : ENNReal.ofReal (δ / 2) ≤ ENNReal.ofReal ((C_step0 + C_step_j) * r_i ^ s) *
        TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) :=
      calc ENNReal.ofReal (δ / 2)
        _ ≤ ENNReal.ofReal (|(⨍ y in Metric.ball x ((2 : ℝ) ^ (-(J : ℝ)) * R0), vk y ∂μ) -
              (⨍ y in B'_0, vk y ∂μ)|) + ENNReal.ofReal (|(⨍ y in B'_0, vk y ∂μ) - avg_star|) :=
          (ENNReal.ofReal_le_ofReal h_half_delta).trans (ENNReal.ofReal_add (abs_nonneg _)
            (abs_nonneg _)).le
        _ ≤ ENNReal.ofReal (C_step_j * r_i ^ s) *
              TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) +
            ENNReal.ofReal (C_step0 * r_i ^ s) *
              TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := add_le_add h_term_j h_term0
        _ = ENNReal.ofReal ((C_step0 + C_step_j) * r_i ^ s) *
              TauCeti.uncenteredMaximalFunction μ gk_q x ^ (1 / q) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
    have h_mul := mul_le_mul_left h_step_sum (ENNReal.ofReal (2 / δ))
    rw [← ENNReal.ofReal_mul (by positivity),
      mul_right_comm (ENNReal.ofReal ((C_step0 + C_step_j) * r_i ^ s)) _ _,
      ← ENNReal.ofReal_mul (by positivity), show (δ / 2) * (2 / δ) = 1 by field_simp [hδ.ne'],
      ENNReal.ofReal_one, show ((C_step0 + C_step_j) * r_i ^ s) * (2 / δ) =
        (2 / δ) * (C_step0 + C_step_j) * r_i ^ s by ring] at h_mul
    exact h_mul
  have h_pow_p := ENNReal.rpow_le_rpow h_1_le hp0.le
  rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
    ← ENNReal.rpow_mul, one_div_mul_eq_div q p,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hri_pos.le _),
    ← Real.rpow_mul hri_pos.le] at h_pow_p
  have h_vk1_le1 : ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    have habs1 : |mazyaTrunc v (k + 1) x| ≤ 1 := abs_le.mpr
      ⟨by linarith [mazyaTrunc_nonneg v (k + 1) x], mazyaTrunc_le_one v (k + 1) x⟩
    exact (Real.rpow_le_rpow (abs_nonneg _) habs1 hp0.le).trans_eq (Real.one_rpow p)
  exact (h_vk1_le1.trans h_pow_p).trans le_self_add

end LocalHardyCases

end Papers.arxiv_2311_12748
