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

public import Papers.arxiv_2311_12748.LocalHardyCases

/-!
# Per-Level Vitali-Maximal Bound for Local Fractional Hardy Inequality

Per-level $k \in \mathbb{Z}$ integral estimate on $B(z, 2r) \setminus F$ via the bounded-overlap
Vitali $5r$-covering, the $(s, 1, q, p)$-Poincaré inequality, the local upper Aikawa big-piece
lemma, and the strong-type uncentered Hardy–Littlewood maximal theorem (Theorem 4.2).

## Main declarations

- `Papers.arxiv_2311_12748.local_fractional_hardy_level_2r`: Per-level $k \in \mathbb{Z}$ bound
  on $\int_{B(z, 2r) \setminus F} |u_{k+1}|^p \mathrm{dist}(\cdot, F)^{-sp}\,d\mu$.

## Source correspondence

- Theorem 4.2 (`\label{p.maz'ya_local}`, per-level $B(z, 2r) \setminus F$ estimate):
  `local_fractional_hardy_level_2r`.
-/

public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section LocalHardyLevel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma dyadic_index_infDist_shell {F : Set X} {x_i : X} {r : ℝ}
    (hr : 0 < r) (hxi_pos : 0 < Metric.infDist x_i F)
    (hxi_lt : Metric.infDist x_i F < 2 * r) :
    ∃ m : ℕ,
      (2 : ℝ) ^ (-(m : ℝ)) * r ≤ Metric.infDist x_i F ∧
      Metric.infDist x_i F < (2 : ℝ) ^ (-(m : ℝ) + 1) * r ∧
      (2 : ℝ) ^ (-(m : ℝ) - 1) * r ≤ Metric.infDist x_i F / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let tm : ℝ := -Real.log (Metric.infDist x_i F / r) / Real.log 2
  have htm_gt : -1 < tm := by
    have h1 : Metric.infDist x_i F / r < 2 := (div_lt_iff₀ hr).mpr hxi_lt
    have h2 : Real.log (Metric.infDist x_i F / r) < Real.log 2 :=
      Real.log_lt_log (by positivity) h1
    dsimp [tm]
    rw [lt_div_iff₀ hlog2]; linarith
  have hm_nonneg : (0 : ℤ) ≤ Int.ceil tm := by
    have h1 : (-1 : ℝ) < (Int.ceil tm : ℝ) := htm_gt.trans_le (Int.le_ceil tm)
    have h2 : (-1 : ℤ) < Int.ceil tm := by exact_mod_cast h1
    omega
  let m : ℕ := (Int.ceil tm).toNat
  have hm_cast : (m : ℝ) = (Int.ceil tm : ℝ) := by
    dsimp [m]; exact_mod_cast Int.toNat_of_nonneg hm_nonneg
  have hm_ge : tm ≤ (m : ℝ) := hm_cast ▸ Int.le_ceil tm
  have hm_lt : (m : ℝ) < tm + 1 := hm_cast ▸ Int.ceil_lt_add_one tm
  have h_inf_ge_m : (2 : ℝ) ^ (-(m : ℝ)) * r ≤ Metric.infDist x_i F := by
    have h1 : -(m : ℝ) * Real.log 2 ≤ Real.log (Metric.infDist x_i F / r) := by
      have h2 : (-Real.log (Metric.infDist x_i F / r)) / Real.log 2 ≤ (m : ℝ) := hm_ge
      have h3 := (div_le_iff₀ hlog2).mp h2
      linarith
    calc (2 : ℝ) ^ (-(m : ℝ)) * r
      _ = Real.exp (-(m : ℝ) * Real.log 2) * r := by
        rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
      _ ≤ Real.exp (Real.log (Metric.infDist x_i F / r)) * r :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hr.le
      _ = Metric.infDist x_i F := by
        rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hr.ne']
  have h_inf_lt_m : Metric.infDist x_i F < (2 : ℝ) ^ (-(m : ℝ) + 1) * r := by
    have h1 : Real.log (Metric.infDist x_i F / r) < (-(m : ℝ) + 1) * Real.log 2 := by
      have h2 : (m : ℝ) - 1 < (-Real.log (Metric.infDist x_i F / r)) / Real.log 2 :=
        sub_lt_iff_lt_add.mpr hm_lt
      have h3 := (lt_div_iff₀ hlog2).mp h2
      linarith
    have h2 : Metric.infDist x_i F / r < (2 : ℝ) ^ (-(m : ℝ) + 1) := by
      calc Metric.infDist x_i F / r
        _ = Real.exp (Real.log (Metric.infDist x_i F / r)) :=
          (Real.exp_log (by positivity)).symm
        _ < Real.exp ((-(m : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr h1
        _ = (2 : ℝ) ^ (-(m : ℝ) + 1) := by
          rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
    exact (div_lt_iff₀ hr).mp h2
  have hrm_le_ri : (2 : ℝ) ^ (-(m : ℝ) - 1) * r ≤ Metric.infDist x_i F / 2 := by
    have h1 : (2 : ℝ) ^ (-(m : ℝ) - 1) * r = (1 / 2) * ((2 : ℝ) ^ (-(m : ℝ)) * r) := by
      have hexp : -(m : ℝ) - 1 = -(m : ℝ) + (-1 : ℝ) := by ring
      rw [hexp, Real.rpow_add zero_lt_two]; norm_num; ring
    linarith
  exact ⟨m, h_inf_ge_m, h_inf_lt_m, hrm_le_ri⟩

/-- Per-ball pointwise maximal estimate on `ball z (2 * r) \ F` combining Cases 1 and 2. -/
private theorem local_fractional_hardy_ball_pt {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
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
    (k : ℤ) :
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
    ∀ {x_i : X}, x_i ∈ Metric.ball z (2 * r) \ F →
      let r_i : ℝ := Metric.infDist x_i F / 2
      ∀ x ∈ Metric.ball z (2 * r) ∩ Metric.ball x_i r_i,
        ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) ≤
          ENNReal.ofReal (C_case1 * r_i ^ (s * p)) *
            TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
          ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q) * r_i ^ (s * p)) *
            TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) := by
  intro F C_poinc C_step0 C_geom_s C_step_j C_case1 K_op gk_q hk_q x_i hx_i r_i x hx
  have hp0 : 0 < p := zero_lt_one.trans (hq1.trans hqp)
  obtain ⟨hzF, _, _⟩ := truncationSet_mem_and_subset hE hz hr
  have hF_closed : IsClosed F := isClosed_closure
  by_cases hvk1_zero : mazyaTrunc v (k + 1) x = 0
  · simp [hvk1_zero, Real.zero_rpow hp0.ne']
  · have hxi_inf_pos : 0 < Metric.infDist x_i F :=
      (hF_closed.notMem_iff_infDist_pos ⟨z, hzF⟩).mp hx_i.2
    have hxi_inf_lt : Metric.infDist x_i F < 2 * r :=
      (Metric.infDist_le_dist_of_mem hzF).trans_lt (Metric.mem_ball.mp hx_i.1)
    obtain ⟨m, h_inf_ge_m, h_inf_lt_m, hrm_le_ri⟩ :=
      dyadic_index_infDist_shell hr hxi_inf_pos hxi_inf_lt
    let avg_star : ℝ :=
      ⨍ y in Metric.ball x_i (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)), mazyaTrunc v k y ∂μ
    by_cases h_case1 : avg_star < 1 - δ
    · exact local_fractional_hardy_ball_pt_case1 hcμ hball_pos hball_fin hdoub hq1 hqp hs0
        hE hδ hz hr hv k hx_i hx hvk1_zero m h_inf_ge_m h_inf_lt_m h_case1
    · push Not at h_case1
      exact local_fractional_hardy_ball_pt_case2 hball_pos hball_fin hq1 hqp hs0 hE hδ
        h_bigpiece hz hr hr_bound hv hτ hv_thick k hx_i hx m h_inf_lt_m hrm_le_ri h_case1

omit [OpensMeasurableSpace X] in
private lemma local_hardy_level_div_pt {μ : Measure X}
    {s p q ε C_case1 : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) (hCcase1_pos : 0 < C_case1) (hε0 : 0 ≤ ε)
    {F B_2r : Set X} (hF_closed : IsClosed F) {z x_i x : X} (hzF : z ∈ F)
    (hxi_mem : x_i ∈ B_2r \ F) (hx : x ∈ (B_2r \ F) ∩ Metric.ball x_i (Metric.infDist x_i F / 2))
    {vk1 : X → ℝ} {gk_q hk_q : X → ℝ≥0∞}
    (h_ball_pt :
      ENNReal.ofReal (|vk1 x| ^ p) ≤
        ENNReal.ofReal (C_case1 * (Metric.infDist x_i F / 2) ^ (s * p)) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
        ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q) *
            (Metric.infDist x_i F / 2) ^ (s * p)) *
          TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q)) :
    ENNReal.ofReal (|vk1 x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ≤
      ENNReal.ofReal C_case1 * TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
      ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
        TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) := by
  let r_i : ℝ := Metric.infDist x_i F / 2
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  have hxi_inf_pos : 0 < Metric.infDist x_i F :=
    (hF_closed.notMem_iff_infDist_pos ⟨z, hzF⟩).mp hxi_mem.2
  have hri_pos : 0 < r_i := by dsimp [r_i]; positivity
  have hri_lt_inf : r_i < Metric.infDist x F := by
    have htri : Metric.infDist x_i F ≤ Metric.infDist x F + dist x_i x :=
      Metric.infDist_le_infDist_add_dist
    have hdist : dist x_i x < r_i := by rw [dist_comm]; exact Metric.mem_ball.mp hx.2
    dsimp [r_i] at hdist ⊢; linarith
  have hden_pos : 0 < ENNReal.ofReal (r_i ^ (s * p)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hri_pos _)
  have hden_ne_top : ENNReal.ofReal (r_i ^ (s * p)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hden_le :
      ENNReal.ofReal (r_i ^ (s * p)) ≤ ENNReal.ofReal (Metric.infDist x F ^ (s * p)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hri_pos.le hri_lt_inf.le hsp0.le)
  calc ENNReal.ofReal (|vk1 x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
    _ ≤ ENNReal.ofReal (|vk1 x| ^ p) / ENNReal.ofReal (r_i ^ (s * p)) :=
      ENNReal.div_le_div_left hden_le _
    _ ≤ (ENNReal.ofReal (C_case1 * r_i ^ (s * p)) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
        ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q) * r_i ^ (s * p)) *
          TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q)) /
        ENNReal.ofReal (r_i ^ (s * p)) := ENNReal.div_le_div_right h_ball_pt _
    _ = (ENNReal.ofReal C_case1 * ENNReal.ofReal (r_i ^ (s * p)) *
          TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q)) /
          ENNReal.ofReal (r_i ^ (s * p)) +
        (ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) * ENNReal.ofReal (r_i ^ (s * p)) *
          TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q)) /
          ENNReal.ofReal (r_i ^ (s * p)) := by
      rw [ENNReal.add_div, ENNReal.ofReal_mul hCcase1_pos.le, ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal C_case1 * TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
        ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
          TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) := by
      congr 1
      · rw [mul_right_comm _ (ENNReal.ofReal (r_i ^ (s * p))) _,
          ENNReal.mul_div_cancel_right hden_pos.ne' hden_ne_top]
      · rw [mul_right_comm _ (ENNReal.ofReal (r_i ^ (s * p))) _,
          ENNReal.mul_div_cancel_right hden_pos.ne' hden_ne_top]

private lemma local_hardy_level_int_B2 {μ : Measure X}
    {s p q ε C_case1 C_ov : ℝ}
    {F B_2r : Set X} (hB2F_meas : MeasurableSet (B_2r \ F))
    {vk1 : X → ℝ} {gk_q hk_q : X → ℝ≥0∞} {u_cov : Set X}
    (hu_cov : B_2r \ F ⊆ ⋃ x ∈ u_cov, Metric.ball x (Metric.infDist x F / 2))
    (hu_ov : ∀ y : X,
      (∑' x : u_cov,
        (Metric.ball (x : X) (Metric.infDist (x : X) F / 2)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) y) ≤ ENNReal.ofReal C_ov)
    (h_div_pt : ∀ (i : u_cov) (x : X),
      x ∈ (B_2r \ F) ∩ Metric.ball (i : X) (Metric.infDist (i : X) F / 2) →
        ENNReal.ofReal (|vk1 x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ≤
          ENNReal.ofReal C_case1 * TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
          ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
            TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q)) :
    (∫⁻ x in B_2r \ F,
      ENNReal.ofReal (|vk1 x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ) ≤
      ENNReal.ofReal C_ov *
        (ENNReal.ofReal C_case1 *
            ∫⁻ x, TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) ∂μ +
          ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
            ∫⁻ x, TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) ∂μ) := by
  let H_op_x : X → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (|vk1 x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
  let RHS_pt : X → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal C_case1 * TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
    ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
      TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q)
  have h_cover_pt : ∀ x ∈ B_2r \ F,
      H_op_x x ≤
        (∑' i : u_cov,
          (Metric.ball (i : X) (Metric.infDist (i : X) F / 2)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) x) * RHS_pt x := by
    intro x hx
    obtain ⟨i, hi_mem, hx_ball⟩ := mem_iUnion₂.mp (hu_cov hx)
    let i_sub : u_cov := ⟨i, hi_mem⟩
    have hind1 :
        (1 : ℝ≥0∞) ≤
          ∑' j : u_cov,
            (Metric.ball (j : X) (Metric.infDist (j : X) F / 2)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) x := by
      have hterm :
          (1 : ℝ≥0∞) =
            (Metric.ball (i_sub : X) (Metric.infDist (i_sub : X) F / 2)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) x :=
        (indicator_of_mem hx_ball (fun _ ↦ (1 : ℝ≥0∞))).symm
      conv_lhs => rw [hterm]
      exact le_tsum (f := fun j : u_cov ↦
        (Metric.ball (j : X) (Metric.infDist (j : X) F / 2)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) x) i_sub
    calc H_op_x x
      _ ≤ RHS_pt x := h_div_pt i_sub x ⟨hx, hx_ball⟩
      _ = 1 * RHS_pt x := (one_mul _).symm
      _ ≤ (∑' j : u_cov,
            (Metric.ball (j : X) (Metric.infDist (j : X) F / 2)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) x) * RHS_pt x := mul_le_mul_left hind1 _
  have hMg_meas : Measurable (TauCeti.uncenteredMaximalFunction μ gk_q) :=
    TauCeti.measurable_uncenteredMaximalFunction μ gk_q
  have hMh_meas : Measurable (TauCeti.uncenteredMaximalFunction μ hk_q) :=
    TauCeti.measurable_uncenteredMaximalFunction μ hk_q
  calc ∫⁻ x in B_2r \ F, H_op_x x ∂μ
    _ ≤ ∫⁻ x in B_2r \ F, ENNReal.ofReal C_ov * RHS_pt x ∂μ :=
      setLIntegral_mono' hB2F_meas fun x hx ↦
        (h_cover_pt x hx).trans (mul_le_mul_left (hu_ov x) _)
    _ ≤ ∫⁻ x, ENNReal.ofReal C_ov * RHS_pt x ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C_ov * ∫⁻ x, RHS_pt x ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C_ov *
          (ENNReal.ofReal C_case1 *
              ∫⁻ x, TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) ∂μ +
            ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
              ∫⁻ x, TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) ∂μ) := by
      congr 1
      dsimp [RHS_pt]
      rw [lintegral_add_left ((hMg_meas.pow_const _).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma local_hardy_level_max_gk [SecondCountableTopology X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {c_μ q p s : ℝ}
    (hDoubWith : IsDoublingMeasureWith (Real.toNNReal (c_μ ^ 2)) μ)
    (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s)
    {B_8r : Set X} (hB8_meas : MeasurableSet B_8r) {vk : X → ℝ} (hvk_meas : Measurable vk) :
    let C_max : ℝ := ((p / q) * (2 : ℝ) ^ (p / q) / (p / q - 1)) * (c_μ ^ 2) ^ 6
    let K_op : X → X → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (|vk x - vk y| ^ p) /
        (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
    let gk_q : X → ℝ≥0∞ := B_8r.indicator fun y ↦ (∫⁻ w in B_8r, K_op y w ∂μ) ^ (q / p)
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) ∂μ ≤
      ENNReal.ofReal C_max * fracEnergy μ s p B_8r vk := by
  intro C_max K_op gk_q
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp0 : 0 < p := zero_lt_one.trans (hq1.trans hqp)
  have hpq1 : 1 < p / q := (one_lt_div hq0).mpr hqp
  have hpq0 : 0 < p / q := zero_lt_one.trans hpq1
  have hpq_sub : 0 < p / q - 1 := sub_pos.mpr hpq1
  have hK_meas : Measurable fun r : X × X ↦ K_op r.1 r.2 :=
    measurable_fracEnergy_kernel hs0.le hp0.le hvk_meas
  have hgk_meas : Measurable gk_q :=
    ((Measurable.lintegral_prod_right' hK_meas).pow_const _).indicator hB8_meas
  have hCmax_eq :
      ENNReal.ofReal ((p / q) * (2 : ℝ) ^ (p / q) / (p / q - 1)) *
          ((Real.toNNReal (c_μ ^ 2) : ℝ≥0∞) ^ 6) = ENNReal.ofReal C_max := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (sq_nonneg c_μ),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have h1 := hDoubWith.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
    hgk_meas.aemeasurable hpq1
  rw [hCmax_eq] at h1
  have h2 : ∫⁻ x, gk_q x ^ (p / q) ∂μ = fracEnergy μ s p B_8r vk := by
    have heq : (fun x : X ↦ gk_q x ^ (p / q)) =
        B_8r.indicator fun y ↦ ∫⁻ w in B_8r, K_op y w ∂μ := by
      ext y
      dsimp [gk_q]
      by_cases hy : y ∈ B_8r
      · rw [indicator_of_mem hy, indicator_of_mem hy, ← ENNReal.rpow_mul,
          div_mul_div_cancel₀ hp0.ne', div_self hq0.ne', ENNReal.rpow_one]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hpq0]
    rw [heq, lintegral_indicator hB8_meas, fracEnergy_def]
  rwa [h2] at h1

private lemma local_hardy_level_max_hk [SecondCountableTopology X]
    {μ : Measure X} {c_μ q p s : ℝ}
    (hDoubWith : IsDoublingMeasureWith (Real.toNNReal (c_μ ^ 2)) μ)
    (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s)
    {B_8r F : Set X} (hB8F_meas : MeasurableSet (B_8r \ F))
    {v : X → ℝ} (hv_cont : Continuous v) (k : ℤ) :
    let C_max : ℝ := ((p / q) * (2 : ℝ) ^ (p / q) / (p / q - 1)) * (c_μ ^ 2) ^ 6
    let vkm1 : X → ℝ := mazyaTrunc v (k - 1)
    let H_op : X → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (|vkm1 x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
    let hk_q : X → ℝ≥0∞ :=
      (B_8r \ F).indicator fun y ↦
        ENNReal.ofReal (vkm1 y ^ q) / ENNReal.ofReal (Metric.infDist y F ^ (s * q))
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) ∂μ ≤
      ENNReal.ofReal C_max * ∫⁻ x in B_8r \ F, H_op x ∂μ := by
  intro C_max vkm1 H_op hk_q
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp0 : 0 < p := zero_lt_one.trans (hq1.trans hqp)
  have hsq0 : 0 < s * q := mul_pos hs0 hq0
  have hpq1 : 1 < p / q := (one_lt_div hq0).mpr hqp
  have hpq0 : 0 < p / q := zero_lt_one.trans hpq1
  have hpq_sub : 0 < p / q - 1 := sub_pos.mpr hpq1
  have hhk_meas : Measurable hk_q := by
    have hvkm1_meas : Measurable vkm1 :=
      measurable_const.max
        (measurable_const.min ((hv_cont.measurable.norm.div_const _).sub measurable_const))
    have hnum : Measurable fun y : X ↦ ENNReal.ofReal (vkm1 y ^ q) := by
      have heq : (fun y : X ↦ ENNReal.ofReal (vkm1 y ^ q)) =
          fun y : X ↦ (ENNReal.ofReal (vkm1 y)) ^ q :=
        funext fun y ↦ (ENNReal.ofReal_rpow_of_nonneg (mazyaTrunc_nonneg _ _ y) hq0.le).symm
      rw [heq]
      exact (ENNReal.continuous_rpow_const (y := q)).measurable.comp
        (ENNReal.measurable_ofReal.comp hvkm1_meas)
    have hden : Measurable fun y : X ↦ ENNReal.ofReal (Metric.infDist y F ^ (s * q)) := by
      have heq : (fun y : X ↦ ENNReal.ofReal (Metric.infDist y F ^ (s * q))) =
          fun y : X ↦ (ENNReal.ofReal (Metric.infDist y F)) ^ (s * q) :=
        funext fun y ↦ (ENNReal.ofReal_rpow_of_nonneg Metric.infDist_nonneg hsq0.le).symm
      rw [heq]
      exact (ENNReal.continuous_rpow_const (y := s * q)).measurable.comp
        (ENNReal.measurable_ofReal.comp (Metric.continuous_infDist_pt F).measurable)
    exact (hnum.div hden).indicator hB8F_meas
  have hCmax_eq :
      ENNReal.ofReal ((p / q) * (2 : ℝ) ^ (p / q) / (p / q - 1)) *
          ((Real.toNNReal (c_μ ^ 2) : ℝ≥0∞) ^ 6) = ENNReal.ofReal C_max := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (sq_nonneg c_μ),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have h1 := hDoubWith.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
    hhk_meas.aemeasurable hpq1
  rw [hCmax_eq] at h1
  have h2 : ∫⁻ x, hk_q x ^ (p / q) ∂μ = ∫⁻ x in B_8r \ F, H_op x ∂μ := by
    have heq : (fun x : X ↦ hk_q x ^ (p / q)) = (B_8r \ F).indicator H_op := by
      ext y
      dsimp [hk_q, H_op]
      by_cases hy : y ∈ B_8r \ F
      · rw [indicator_of_mem hy, indicator_of_mem hy,
          ENNReal.div_rpow_of_nonneg _ _ hpq0.le,
          ENNReal.ofReal_rpow_of_nonneg
            (Real.rpow_nonneg (mazyaTrunc_nonneg _ _ y) _) hpq0.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg _) hpq0.le,
          ← Real.rpow_mul (mazyaTrunc_nonneg _ _ y), ← Real.rpow_mul Metric.infDist_nonneg,
          abs_of_nonneg (mazyaTrunc_nonneg _ _ y)]
        have hq_pq : q * (p / q) = p := mul_div_cancel₀ p hq0.ne'
        have hsq_pq : s * q * (p / q) = s * p := by rw [mul_assoc, hq_pq]
        rw [hq_pq, hsq_pq]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hpq0]
    rw [heq, lintegral_indicator hB8F_meas]
  rwa [h2] at h1

/-- Per-level `k : ℤ` integral bound on `Metric.ball z (2 * r) \ F` for truncated functions. -/
theorem local_fractional_hardy_level_2r {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s)
    {E : Set X} (hE : IsClosed E)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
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
    (k : ℤ) :
    let F : Set X := truncationSet E z r
    let H_op : (X → ℝ) → X → ℝ≥0∞ := fun w x ↦
      ENNReal.ofReal (|w x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
    let C_max : ℝ := ((p / q) * (2 : ℝ) ^ (p / q) / (p / q - 1)) * (c_μ ^ 2) ^ 6
    let C_ov : ℝ := c_μ ^ 6
    let C_poinc : ℝ := (2 : ℝ) ^ s * c_μ ^ (2 / p)
    let C_step0 : ℝ := c_μ ^ 3 * C_poinc * (8 : ℝ) ^ s
    let C_geom_s : ℝ := (1 - (2 : ℝ) ^ (-s))⁻¹
    let C_step_j : ℝ := c_μ * C_poinc * (2 : ℝ) ^ s * C_geom_s
    let C_case1 : ℝ := ((2 / δ) * (C_step0 + C_step_j)) ^ p
    (∫⁻ x in Metric.ball z (2 * r) \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ) ≤
      ENNReal.ofReal (C_ov * C_max * C_case1) *
        fracEnergy μ s p (Metric.ball z (8 * r)) (mazyaTrunc v k) +
      ENNReal.ofReal (C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
        ∫⁻ x in Metric.ball z (8 * r) \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ := by
  intro F H_op C_max C_ov C_poinc C_step0 C_geom_s C_step_j C_case1
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hp0 : 0 < p := zero_lt_one.trans (hq1.trans hqp)
  have hCcase1_pos : 0 < C_case1 := by
    have : 0 < C_poinc := by dsimp [C_poinc]; positivity
    have : 0 < C_step0 := by dsimp [C_step0]; positivity
    have : 0 < C_geom_s :=
      inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs0)))
    have : 0 < C_step_j := by dsimp [C_step_j]; positivity
    dsimp [C_case1]; positivity
  have hCov_pos : 0 < C_ov := by dsimp [C_ov]; positivity
  have hDoubWith := isDoublingMeasureWith_of_openBall hc0.le hdoub
  obtain ⟨hzF, _, _⟩ := truncationSet_mem_and_subset hE hz hr
  have hF_closed : IsClosed F := isClosed_closure
  have hSecondCount : SecondCountableTopology X :=
    secondCountableTopology_of_openBall_doubling hcμ hball_pos hball_fin hdoub z
  have hLocFin : IsLocallyFiniteMeasure μ :=
    ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, hball_fin x zero_lt_one⟩⟩
  obtain ⟨u_cov, _, hu_sub, hu_cov, hu_ov⟩ :=
    vitali_5r_cover_diff hcμ hball_pos hball_fin hdoub hF_closed hzF
  set B_8r : Set X := Metric.ball z (8 * r)
  set B_2r : Set X := Metric.ball z (2 * r)
  have hB8_meas : MeasurableSet B_8r := Metric.isOpen_ball.measurableSet
  have hB8F_meas : MeasurableSet (B_8r \ F) := hB8_meas.diff hF_closed.measurableSet
  have hB2F_meas : MeasurableSet (B_2r \ F) :=
    Metric.isOpen_ball.measurableSet.diff hF_closed.measurableSet
  let K_op : (X → ℝ) → X → X → ℝ≥0∞ := fun w x y ↦
    ENNReal.ofReal (|w x - w y| ^ p) /
      (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
  let vk1 : X → ℝ := mazyaTrunc v (k + 1)
  let vk : X → ℝ := mazyaTrunc v k
  let gk_q : X → ℝ≥0∞ := B_8r.indicator fun y ↦ (∫⁻ w in B_8r, K_op vk y w ∂μ) ^ (q / p)
  let hk_q : X → ℝ≥0∞ :=
    (B_8r \ F).indicator fun y ↦
      ENNReal.ofReal (mazyaTrunc v (k - 1) y ^ q) / ENNReal.ofReal (Metric.infDist y F ^ (s * q))
  have h_ball_pt : ∀ (i : u_cov),
      let r_i : ℝ := Metric.infDist (i : X) F / 2
      ∀ x ∈ B_2r ∩ Metric.ball (i : X) r_i,
        ENNReal.ofReal (|vk1 x| ^ p) ≤
          ENNReal.ofReal (C_case1 * r_i ^ (s * p)) *
            TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
          ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q) * r_i ^ (s * p)) *
            TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) := fun i ↦
    local_fractional_hardy_ball_pt hcμ hball_pos hball_fin hdoub hq1 hqp hs0 hE
      hδ h_bigpiece hz hr hr_bound hv hτ hv_thick k (hu_sub i.2)
  have h_div_pt : ∀ (i : u_cov) (x : X),
      x ∈ (B_2r \ F) ∩ Metric.ball (i : X) (Metric.infDist (i : X) F / 2) →
        H_op vk1 x ≤
          ENNReal.ofReal C_case1 * TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) +
          ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
            TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) := fun i x hx ↦
    local_hardy_level_div_pt hs0 hp0 hCcase1_pos hε.le hF_closed hzF (hu_sub i.2) hx
      (h_ball_pt i x ⟨hx.1.1, hx.2⟩)
  have h_int_B2 := local_hardy_level_int_B2 hB2F_meas hu_cov hu_ov h_div_pt
  have h_max_gk :
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) ∂μ ≤
        ENNReal.ofReal C_max * fracEnergy μ s p B_8r vk :=
    local_hardy_level_max_gk hDoubWith hq1 hqp hs0 hB8_meas
      (lipschitzWith_mazyaTrunc hv k).continuous.measurable
  have h_max_hk :
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) ∂μ ≤
        ENNReal.ofReal C_max * ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ :=
    local_hardy_level_max_hk hDoubWith hq1 hqp hs0 hB8F_meas hv.continuous k
  have h_comb :
      ENNReal.ofReal C_case1 * ∫⁻ x, TauCeti.uncenteredMaximalFunction μ gk_q x ^ (p / q) ∂μ +
        ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
          ∫⁻ x, TauCeti.uncenteredMaximalFunction μ hk_q x ^ (p / q) ∂μ ≤
      ENNReal.ofReal C_case1 * (ENNReal.ofReal C_max * fracEnergy μ s p B_8r vk) +
        ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
          (ENNReal.ofReal C_max * ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ) :=
    add_le_add (mul_le_mul_right h_max_gk _) (mul_le_mul_right h_max_hk _)
  have hCov1_nonneg : 0 ≤ C_ov * C_case1 := mul_nonneg hCov_pos.le hCcase1_pos.le
  have hCov2_nonneg : 0 ≤ C_ov * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q) :=
    mul_nonneg hCov_pos.le (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hε.le) _)
  calc ∫⁻ x in B_2r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ
    _ ≤ ENNReal.ofReal C_ov *
          (ENNReal.ofReal C_case1 * (ENNReal.ofReal C_max * fracEnergy μ s p B_8r vk) +
            ENNReal.ofReal (((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
              (ENNReal.ofReal C_max * ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ)) :=
      h_int_B2.trans (mul_le_mul_right h_comb _)
    _ = ENNReal.ofReal (C_ov * C_max * C_case1) * fracEnergy μ s p B_8r (mazyaTrunc v k) +
        ENNReal.ofReal (C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
          ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul hCov_pos.le, ← ENNReal.ofReal_mul hCov1_nonneg,
        ← ENNReal.ofReal_mul hCov_pos.le, ← ENNReal.ofReal_mul hCov2_nonneg]
      dsimp [vk]
      rw [show C_ov * C_case1 * C_max = C_ov * C_max * C_case1 by ring,
        show C_ov * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q) * C_max =
          C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q) by ring]

end LocalHardyLevel

end Papers.arxiv_2311_12748
