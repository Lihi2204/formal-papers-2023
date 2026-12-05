module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11554.BallBoundarySplit

/-!
# Boundary Vanishing of Limit Solutions on the Unit Sphere

Blowup barrier argument establishing that a nonnegative limit solution $u_{\lim}$ of
$(\partial_t - \Delta)^s u_{\lim} = f(u_{\lim})$ in $B_1(0) \times \mathbb{R}$ vanishing outside
$B_1(0)$ cannot remain strictly positive at any boundary point $x^0 \in \partial B_1(0)$, used in
Section 4.1 of Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and
Liouville theorem for master equations* (`arXiv:2306.11554`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology

/-! ### Private Local Hölder and Tail Helpers -/

private lemma boundary_symm_ball_slice {n : ℕ} {s M r_half σ : ℝ}
    (hσ0 : 0 < σ)
    {xm : EuclideanSpace ℝ (Fin n)}
    {u_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v_lim : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv_cont : Continuous v_lim)
    (hu_eq_v : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      u_lim x t = v_lim (x, t))
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u_lim x t = 0)
    (hu_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ u_lim x t ∧ u_lim x t ≤ M) :
    (∫ y in Metric.ball xm r_half,
      (u_lim xm 0 - u_lim y (-σ)) * fractionalHeatKernel n s xm 0 y (-σ)) =
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half,
      ((u_lim xm 0 - u_lim xm (-σ)) +
        (1 / 2 : ℝ) * (2 * u_lim xm (-σ) - u_lim (xm - z) (-σ) - u_lim (xm + z) (-σ))) *
      (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s)) := by
  classical
  have h_ball_xm : MeasurableSet (Metric.ball xm r_half) :=
    (Metric.isOpen_ball (x := xm) (ε := r_half)).measurableSet
  have h_ball_0 : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half) :=
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := r_half)).measurableSet
  have hslice_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      (u_lim xm 0 - u_lim y (-σ)) * fractionalHeatKernel n s xm 0 y (-σ))
      (Metric.ball xm r_half) := by
    have ha : 0 < 1 / (4 * σ) := by positivity
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * M / σ ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * σ)) * ‖xm - y‖ ^ 2)) :=
      (integrable_gaussian_euclidean n ha xm).const_mul _
    have hu_sl : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u_lim y (-σ)) := by
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ u_lim y (-σ)) =
          fun y ↦ if y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then
            v_lim (y, -σ) else 0 := by
        ext y
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
        · simp [hy, hu_eq_v y hy (-σ)]
        · simp [hy, hu_zero_out y hy (-σ)]
      rw [heq]
      exact Measurable.ite
        (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).measurableSet
        (hv_cont.measurable.comp (measurable_id.prodMk measurable_const)) measurable_const
    refine hdom.integrableOn.mono'
      (((measurable_const.sub hu_sl).mul ?_).aestronglyMeasurable.restrict) ?_
    · simp_rw [fractionalHeatKernel_def, zero_sub, neg_neg]
      exact (Real.measurable_exp.comp
        (((measurable_const.sub measurable_id).norm.pow_const 2).neg.div
          (measurable_const.mul (measurable_const (a := σ))))).div
        (measurable_const (a := σ ^ ((n : ℝ) / 2 + 1 + s)))
    · filter_upwards [ae_restrict_mem h_ball_xm] with y _
      simp only [fractionalHeatKernel_def, zero_sub, neg_neg, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hσ0 _))]
      have hdiff : |u_lim xm 0 - u_lim y (-σ)| ≤ 2 * M := by
        have h1 := hu_bdd xm 0; have h2 := hu_bdd y (-σ)
        rw [abs_le]; constructor <;> linarith
      calc |u_lim xm 0 - u_lim y (-σ)| *
            (Real.exp (-‖xm - y‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s))
          ≤ (2 * M) *
            (Real.exp (-‖xm - y‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s)) :=
            mul_le_mul_of_nonneg_right hdiff (by positivity)
        _ = (2 * M / σ ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * σ)) * ‖xm - y‖ ^ 2) := by
            have hexp : -‖xm - y‖ ^ 2 / (4 * σ) = -(1 / (4 * σ)) * ‖xm - y‖ ^ 2 := by ring
            rw [hexp]; ring
  have hpre_ball : (fun z : EuclideanSpace ℝ (Fin n) ↦ xm - z) ⁻¹'
      Metric.ball xm r_half = Metric.ball 0 r_half := by
    ext z; simp [Metric.mem_ball, dist_eq_norm]
  have h_trans : (∫ y in Metric.ball xm r_half,
        (u_lim xm 0 - u_lim y (-σ)) * fractionalHeatKernel n s xm 0 y (-σ)) =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half,
        (u_lim xm 0 - u_lim (xm - z) (-σ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s)) := by
    rw [← hpre_ball,
      ← (Measure.measurePreserving_sub_left volume xm).setIntegral_preimage_emb
        (Homeomorph.subLeft xm).measurableEmbedding, hpre_ball]
    refine setIntegral_congr_fun h_ball_0 fun z _ ↦ ?_
    simp [fractionalHeatKernel_def]
  have h_neg_ball : Neg.neg ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half =
      Metric.ball 0 r_half := by
    ext z; simp [Metric.mem_ball, dist_eq_norm]
  have h_neg : (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half,
        (u_lim xm 0 - u_lim (xm + z) (-σ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s))) =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half,
        (u_lim xm 0 - u_lim (xm - z) (-σ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s)) := by
    have h_mp_neg : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin n) ↦ -z) volume volume :=
      Measure.measurePreserving_neg volume
    have h_step1 := h_mp_neg.setIntegral_preimage_emb
      (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).measurableEmbedding
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (u_lim xm 0 - u_lim (xm - z) (-σ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s)))
      (Metric.ball 0 r_half)
    rw [h_neg_ball] at h_step1
    rw [← h_step1]
    refine setIntegral_congr_fun h_ball_0 fun z _ ↦ ?_
    simp [sub_neg_eq_add]
  have h_half : (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half,
        (u_lim xm 0 - u_lim (xm - z) (-σ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s))) =
      (1 / 2 : ℝ) * ((∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half,
        (u_lim xm 0 - u_lim (xm - z) (-σ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s))) +
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_half,
        (u_lim xm 0 - u_lim (xm + z) (-σ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s)))) := by
    rw [h_neg]; ring
  have hint_z1 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      (u_lim xm 0 - u_lim (xm - z) (-σ)) *
        (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s)))
      (Metric.ball 0 r_half) := by
    rw [← hpre_ball]
    have h1 := ((Measure.measurePreserving_sub_left volume xm).integrableOn_comp_preimage
      (Homeomorph.subLeft xm).measurableEmbedding).mpr hslice_int
    refine h1.congr_fun (fun z _ ↦ ?_) (by rw [hpre_ball]; exact h_ball_0)
    simp [fractionalHeatKernel_def]
  have hint_z2 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      (u_lim xm 0 - u_lim (xm + z) (-σ)) *
        (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s)))
      (Metric.ball 0 r_half) := by
    rw [← h_neg_ball]
    have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).measurableEmbedding).mpr hint_z1
    refine h1.congr_fun (fun z _ ↦ ?_) (by rw [h_neg_ball]; exact h_ball_0)
    simp [sub_neg_eq_add]
  rw [h_trans, h_half, ← integral_add hint_z1 hint_z2, ← integral_const_mul]
  refine setIntegral_congr_fun h_ball_0 fun z _ ↦ ?_
  ring

private lemma boundary_local_holder_integral_bound {n : ℕ} {s β r_hol M C₁ C₂ ρ r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hsβ : s < β)
    (hr_hol0 : 0 < r_hol) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hρ0 : 0 < ρ) (hρ_le_quarter : ρ ≤ 1 / 4) (hρ_le_rhol : ρ ≤ r_hol / 2)
    (hr_pos : 0 < r) (hr_lt : r < ρ / 8)
    {x₀ xm : EuclideanSpace ℝ (Fin n)} (hx₀_norm : ‖x₀‖ = 1) (hxm_def : xm = (1 - r) • x₀)
    {u_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v_lim : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv_cont : Continuous v_lim)
    (hu_eq_v : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      u_lim x t = v_lim (x, t))
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u_lim x t = 0)
    (hu_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ u_lim x t ∧ u_lim x t ≤ M)
    (hu_loc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ z : EuclideanSpace ℝ (Fin n), ∀ σ : ℝ,
      ‖z‖ < r_hol → x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      x + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      0 < σ → σ < r_hol ^ 2 →
      |u_lim x 0 - u_lim x (-σ)| ≤ C₁ * σ ^ β ∧
      |2 * u_lim x (-σ) - u_lim (x - z) (-σ) - u_lim (x + z) (-σ)| ≤ C₂ * ‖z‖ ^ (2 * β)) :
    |fractionalHeatConst n s *
      ∫ τ in Set.Ioo (-(r / 2) ^ 2) 0, ∫ y in Metric.ball xm (r / 2),
        (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ| ≤
    fractionalHeatConst n s *
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ in Set.univ ×ˢ Set.Ioo (0 : ℝ) ((ρ / 16) ^ 2),
        (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
          (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s)) := by
  classical
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  have hrm2_pos : 0 < r / 2 := half_pos hr_pos
  have hrm_lt_hol : r / 2 < r_hol := by linarith
  have hrm_sq_hol : (r / 2) ^ 2 < r_hol ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hrm2_pos, abs_of_pos hr_hol0]; exact hrm_lt_hol)
  have hxm_norm : ‖xm‖ = 1 - r := by
    rw [hxm_def, norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hxm_ball : xm ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hr_pos]
  have h_sub_B1 : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r / 2 →
      xm - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      xm + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      calc ‖xm - z‖ ≤ ‖xm‖ + ‖z‖ := norm_sub_le _ _
        _ < 1 := by linarith [hr_pos]
    · rw [Metric.mem_ball, dist_zero_right]
      calc ‖xm + z‖ ≤ ‖xm‖ + ‖z‖ := norm_add_le _ _
        _ < 1 := by linarith [hr_pos]
  have h_near_int := integrableOn_symm_shifted_near (n := n) hs0 hsβ hrm2_pos hC₁0 hC₂0
  let Φm : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    ((u_lim xm 0 - u_lim xm (-p.2)) +
      (1 / 2 : ℝ) * (2 * u_lim xm (-p.2) - u_lim (xm - p.1) (-p.2) -
        u_lim (xm + p.1) (-p.2))) *
    (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))
  have hpre_t : (fun σ : ℝ ↦ -σ) ⁻¹' Set.Ioo (-(r / 2) ^ 2) 0 =
      Set.Ioo (0 : ℝ) ((r / 2) ^ 2) := by
    ext σ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have h_Φm_bound : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ×ˢ
      Set.Ioo (0 : ℝ) ((r / 2) ^ 2),
      ‖Φm p‖ ≤ (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
        (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s)) := by
    rintro ⟨z, σ⟩ ⟨hz, hσ⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsub := h_sub_B1 z hz
    have hloc := hu_loc xm hxm_ball z σ (hz.trans hrm_lt_hol) hsub.1 hsub.2
      hσ.1 (hσ.2.trans hrm_sq_hol)
    have hk_pos : 0 ≤ Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s) :=
      div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hσ.1 _).le
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hσ.1 _))]
    refine mul_le_mul_of_nonneg_right ?_ hk_pos
    calc |(u_lim xm 0 - u_lim xm (-σ)) +
          (1 / 2 : ℝ) * (2 * u_lim xm (-σ) - u_lim (xm - z) (-σ) - u_lim (xm + z) (-σ))|
        ≤ |u_lim xm 0 - u_lim xm (-σ)| +
          |(1 / 2 : ℝ) * (2 * u_lim xm (-σ) - u_lim (xm - z) (-σ) - u_lim (xm + z) (-σ))| :=
          abs_add_le _ _
      _ = |u_lim xm 0 - u_lim xm (-σ)| +
          (1 / 2 : ℝ) * |2 * u_lim xm (-σ) - u_lim (xm - z) (-σ) - u_lim (xm + z) (-σ)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      _ ≤ C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂ * ‖z‖ ^ (2 * β)) :=
          add_le_add hloc.1 (mul_le_mul_of_nonneg_left hloc.2 (by positivity))
  have hΦm_int : IntegrableOn Φm
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ×ˢ
        Set.Ioo (0 : ℝ) ((r / 2) ^ 2)) := by
    have hu_m : Measurable (Function.uncurry u_lim) := by
      have heq : Function.uncurry u_lim =
          fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            if p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then v_lim p else 0 := by
        ext ⟨y, t⟩
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
        · simp [hy, hu_eq_v y hy t]
        · simp [hy, hu_zero_out y hy t]
      rw [heq]
      exact Measurable.ite (Metric.isOpen_ball.measurableSet.preimage measurable_fst)
        hv_cont.measurable measurable_const
    refine (h_near_int.mono_set (prod_mono_left (subset_univ _))).mono' ?_ ?_
    · have h1 : Measurable Φm := by
        dsimp only [Φm]
        exact (((measurable_const.sub (hu_m.comp (measurable_const.prodMk measurable_snd.neg))).add
          (measurable_const.mul
            (((measurable_const.mul (hu_m.comp (measurable_const.prodMk measurable_snd.neg))).sub
              (hu_m.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd.neg))).sub
              (hu_m.comp ((measurable_const.add measurable_fst).prodMk measurable_snd.neg))))).mul
          ((Real.measurable_exp.comp
            ((measurable_fst.norm.pow_const 2).neg.div
              (measurable_const.mul measurable_snd))).div
            (measurable_snd.pow_const ((n : ℝ) / 2 + 1 + s))))
      exact h1.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem
        (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)] with p hp
      exact h_Φm_bound p hp
  have h_rew_t : (∫ τ in Set.Ioo (-(r / 2) ^ 2) 0, ∫ y in Metric.ball xm (r / 2),
        (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ) =
      ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ×ˢ
        Set.Ioo (0 : ℝ) ((r / 2) ^ 2), Φm p := by
    have hmp_neg : MeasurePreserving (fun σ : ℝ ↦ -σ) volume volume :=
      Measure.measurePreserving_neg volume
    rw [← hpre_t, ← hmp_neg.setIntegral_preimage_emb (Homeomorph.neg _).measurableEmbedding,
      hpre_t, setIntegral_congr_fun measurableSet_Ioo (fun σ hσ ↦
        boundary_symm_ball_slice hσ.1 hv_cont hu_eq_v hu_zero_out hu_bdd)]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hΦm_int
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hΦm_int]
  rw [abs_mul, abs_of_pos hC_pos]
  refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
  rw [h_rew_t]
  have hsub_t : Set.Ioo (0 : ℝ) ((r / 2) ^ 2) ⊆ Set.Ioo (0 : ℝ) ((ρ / 16) ^ 2) := by
    intro σ hσ
    have h1 : r / 2 < ρ / 16 := by linarith
    have h2 : (r / 2) ^ 2 < (ρ / 16) ^ 2 :=
      sq_lt_sq.mpr
        (by rw [abs_of_pos (half_pos hr_pos), abs_of_pos (by positivity)]; exact h1)
    exact ⟨hσ.1, hσ.2.trans h2⟩
  calc |∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ×ˢ
          Set.Ioo (0 : ℝ) ((r / 2) ^ 2), Φm p|
      ≤ ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ×ˢ
          Set.Ioo (0 : ℝ) ((r / 2) ^ 2), ‖Φm p‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ×ˢ
            Set.Ioo (0 : ℝ) ((r / 2) ^ 2))) Φm
    _ ≤ ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ×ˢ
          Set.Ioo (0 : ℝ) ((r / 2) ^ 2),
          (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
            (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s)) :=
        setIntegral_mono_on hΦm_int.norm
          (h_near_int.mono_set (prod_mono_left (subset_univ _)))
          (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo) h_Φm_bound
    _ ≤ ∫ p in Set.univ ×ˢ Set.Ioo (0 : ℝ) ((ρ / 16) ^ 2),
          (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
            (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s)) := by
        refine setIntegral_mono_set
          (integrableOn_symm_shifted_near (n := n) hs0 hsβ (by positivity : 0 < ρ / 16) hC₁0 hC₂0)
          ?_
          (Filter.Eventually.of_forall fun p hp ↦ ⟨trivial, hsub_t hp.2⟩)
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with p hp
        exact mul_nonneg
          (add_nonneg (mul_nonneg hC₁0 (Real.rpow_nonneg hp.2.1.le _))
            (mul_nonneg (by positivity) (mul_nonneg hC₂0 (Real.rpow_nonneg (norm_nonneg _) _))))
          (div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hp.2.1 _).le)

private lemma boundary_far_ball_const_bound {n : ℕ} {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr_pos : 0 < r)
    {x₀ xm : EuclideanSpace ℝ (Fin n)} (hx₀_norm : ‖x₀‖ = 1) (hxm_def : xm = (1 - r) • x₀) :
    ∃ C_fb : ℝ, 0 ≤ C_fb ∧
      (∀ σ ∈ Set.Iio (0 : ℝ),
        (∫ y in (Metric.ball xm (r / 2))ᶜ, fractionalHeatKernel n s xm 0 y σ) ≤ C_fb) ∧
      IntegrableOn (fun τ : ℝ ↦ ∫ y in leftHalfSpace (-(-x₀)) 1 \ Metric.ball xm (r / 2),
        fractionalHeatKernel n s xm 0 y τ) (Set.Iio (0 : ℝ)) ∧
      (∫ τ in Set.Iio (0 : ℝ), ∫ y in leftHalfSpace (-(-x₀)) 1 \ Metric.ball xm (r / 2),
        fractionalHeatKernel n s xm 0 y τ) ≤
      max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4)) *
        ∫ τ in Set.Iio (0 : ℝ), ∫ y in leftHalfSpace (-(-x₀)) 1,
          fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ := by
  set C_refl : ℝ := max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4))
  have hC_refl_pos : 0 < C_refl := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hν₀_neg : ‖-(-x₀)‖ = 1 := by simp [hx₀_norm]
  set H_int : Set (EuclideanSpace ℝ (Fin n)) := leftHalfSpace (-(-x₀)) 1
  set H_int_far : Set (EuclideanSpace ℝ (Fin n)) := H_int \ Metric.ball xm (r / 2)
  have hH_int_meas : MeasurableSet H_int :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hH_int_far_meas : MeasurableSet H_int_far :=
    hH_int_meas.diff Metric.isOpen_ball.measurableSet
  have hxm_H_int : xm ∈ H_int := by
    change inner ℝ xm (-(-x₀)) < 1
    rw [hxm_def, neg_neg, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hx₀_norm, one_pow, mul_one]
    linarith
  have h_gauss_int : ∀ τ ∈ Set.Iio (0 : ℝ), Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      fractionalHeatKernel n s xm 0 y τ) := by
    intro τ hτ
    have hdt : 0 < 0 - τ := sub_pos.mpr hτ
    have ha : 0 < 1 / (4 * (0 - τ)) := by positivity
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        fractionalHeatKernel n s xm 0 y τ) =
        fun y ↦ (1 / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (0 - τ))) * ‖xm - y‖ ^ 2) := by
      ext y; simp only [fractionalHeatKernel_def]
      have hexp : -‖xm - y‖ ^ 2 / (4 * (0 - τ)) = -(1 / (4 * (0 - τ))) * ‖xm - y‖ ^ 2 := by ring
      rw [hexp]; ring
    rw [heq]; exact (integrable_gaussian_euclidean n ha xm).const_mul _
  have h_gauss_val : ∀ τ ∈ Set.Iio (0 : ℝ), (∫ y : EuclideanSpace ℝ (Fin n),
      fractionalHeatKernel n s xm 0 y τ) =
      (4 * Real.pi) ^ ((n : ℝ) / 2) * (0 - τ) ^ (-(1 + s)) := by
    intro τ hτ
    have hdt : 0 < 0 - τ := sub_pos.mpr hτ
    have ha : 0 < 1 / (4 * (0 - τ)) := by positivity
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        fractionalHeatKernel n s xm 0 y τ) =
        fun y ↦ (1 / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (0 - τ))) * ‖xm - y‖ ^ 2) := by
      ext y; simp only [fractionalHeatKernel_def]
      have hexp : -‖xm - y‖ ^ 2 / (4 * (0 - τ)) = -(1 / (4 * (0 - τ))) * ‖xm - y‖ ^ 2 := by ring
      rw [hexp]; ring
    rw [heq, integral_const_mul, integral_gaussian_euclidean n ha xm]
    have hpi : (Real.pi / (1 / (4 * (0 - τ)))) ^ ((n : ℝ) / 2) =
        (4 * Real.pi) ^ ((n : ℝ) / 2) * (0 - τ) ^ ((n : ℝ) / 2) := by
      have h1 : Real.pi / (1 / (4 * (0 - τ))) = (4 * Real.pi) * (0 - τ) := by field_simp
      rw [h1, Real.mul_rpow (by positivity) hdt.le]
    rw [hpi, Real.rpow_neg hdt.le]
    have hpow : (0 - τ) ^ ((n : ℝ) / 2 + 1 + s) =
        (0 - τ) ^ ((n : ℝ) / 2) * (0 - τ) ^ (1 + s) := by
      rw [← Real.rpow_add hdt]; congr 1; ring
    rw [hpow]
    have hne : (0 - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    field_simp [hne]
  obtain ⟨C_e, hC_e0, hC_e⟩ := rpow_mul_exp_neg_le (by positivity : (0 : ℝ) < 1 + s)
  let a_far : ℝ := (r / 2) ^ 2 / 8
  have ha_far0 : 0 < a_far := by positivity
  let C_fb : ℝ := (C_e / a_far ^ (1 + s)) * (8 * Real.pi) ^ ((n : ℝ) / 2)
  have h_far_ball_const : ∀ σ ∈ Set.Iio (0 : ℝ),
      (∫ y in (Metric.ball xm (r / 2))ᶜ, fractionalHeatKernel n s xm 0 y σ) ≤ C_fb := by
    intro σ hσ
    have hdt : 0 < 0 - σ := sub_pos.mpr hσ
    have hce_app : (a_far / (0 - σ)) ^ (1 + s) * Real.exp (-(a_far / (0 - σ))) ≤ C_e := by
      have h1 := hC_e (by positivity : 0 ≤ a_far / (0 - σ))
      have h2 : Real.exp (-(a_far / (0 - σ)) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [show 0 < a_far / (0 - σ) by positivity])
      nlinarith
    rw [Real.div_rpow ha_far0.le hdt.le] at hce_app
    have hpre_le : Real.exp (-(a_far / (0 - σ))) / (0 - σ) ^ (1 + s) ≤
        C_e / a_far ^ (1 + s) := by
      have h1 : Real.exp (-(a_far / (0 - σ))) / (0 - σ) ^ (1 + s) =
          ((a_far ^ (1 + s) / (0 - σ) ^ (1 + s)) * Real.exp (-(a_far / (0 - σ)))) /
            a_far ^ (1 + s) := by
        field_simp [(Real.rpow_pos_of_pos ha_far0 _).ne']
      rw [h1]
      exact div_le_div_of_nonneg_right hce_app (Real.rpow_nonneg ha_far0.le _)
    have ha8 : 0 < 1 / (8 * (0 - σ)) := by positivity
    have hg8 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (Real.exp (-(a_far / (0 - σ))) / (0 - σ) ^ (1 + s)) *
          ((1 / (0 - σ) ^ ((n : ℝ) / 2)) *
            Real.exp (-(1 / (8 * (0 - σ))) * ‖xm - y‖ ^ 2))) :=
      ((integrable_gaussian_euclidean n ha8 xm).const_mul _).const_mul _
    calc (∫ y in (Metric.ball xm (r / 2))ᶜ, fractionalHeatKernel n s xm 0 y σ)
        ≤ ∫ y in (Metric.ball xm (r / 2))ᶜ,
            (Real.exp (-(a_far / (0 - σ))) / (0 - σ) ^ (1 + s)) *
              ((1 / (0 - σ) ^ ((n : ℝ) / 2)) *
                Real.exp (-(1 / (8 * (0 - σ))) * ‖xm - y‖ ^ 2)) := by
          refine setIntegral_mono_on (h_gauss_int σ hσ).integrableOn hg8.integrableOn
            Metric.isOpen_ball.measurableSet.compl fun y hy ↦ ?_
          have hy_far : r / 2 ≤ ‖xm - y‖ := by
            rw [Set.mem_compl_iff, Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hy
            exact hy
          have hy_sq : a_far ≤ ‖xm - y‖ ^ 2 / 8 := by
            dsimp only [a_far]
            have hsq : (r / 2) ^ 2 ≤ ‖xm - y‖ ^ 2 := by nlinarith [half_pos hr_pos]
            linarith
          have hexp_split : Real.exp (-‖xm - y‖ ^ 2 / (4 * (0 - σ))) ≤
              Real.exp (-(a_far / (0 - σ))) *
                Real.exp (-(1 / (8 * (0 - σ))) * ‖xm - y‖ ^ 2) := by
            have h1 : -‖xm - y‖ ^ 2 / (4 * (0 - σ)) =
                -(‖xm - y‖ ^ 2 / (8 * (0 - σ))) +
                  (-(1 / (8 * (0 - σ))) * ‖xm - y‖ ^ 2) := by ring
            rw [h1, Real.exp_add]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            have h2 : a_far / (0 - σ) ≤ ‖xm - y‖ ^ 2 / (8 * (0 - σ)) := by
              have h3 : (‖xm - y‖ ^ 2 / 8) / (0 - σ) = ‖xm - y‖ ^ 2 / (8 * (0 - σ)) := by ring
              rw [← h3]
              exact div_le_div_of_nonneg_right hy_sq hdt.le
            linarith
          have hpow : (0 - σ) ^ ((n : ℝ) / 2 + 1 + s) =
              (0 - σ) ^ (1 + s) * (0 - σ) ^ ((n : ℝ) / 2) := by
            rw [← Real.rpow_add hdt]; congr 1; ring
          simp only [fractionalHeatKernel_def]
          rw [hpow]
          calc Real.exp (-‖xm - y‖ ^ 2 / (4 * (0 - σ))) /
                ((0 - σ) ^ (1 + s) * (0 - σ) ^ ((n : ℝ) / 2))
              ≤ (Real.exp (-(a_far / (0 - σ))) *
                  Real.exp (-(1 / (8 * (0 - σ))) * ‖xm - y‖ ^ 2)) /
                ((0 - σ) ^ (1 + s) * (0 - σ) ^ ((n : ℝ) / 2)) :=
                div_le_div_of_nonneg_right hexp_split (by positivity)
            _ = (Real.exp (-(a_far / (0 - σ))) / (0 - σ) ^ (1 + s)) *
                  ((1 / (0 - σ) ^ ((n : ℝ) / 2)) *
                    Real.exp (-(1 / (8 * (0 - σ))) * ‖xm - y‖ ^ 2)) := by ring
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n),
            (Real.exp (-(a_far / (0 - σ))) / (0 - σ) ^ (1 + s)) *
              ((1 / (0 - σ) ^ ((n : ℝ) / 2)) *
                Real.exp (-(1 / (8 * (0 - σ))) * ‖xm - y‖ ^ 2)) :=
          setIntegral_le_integral hg8 (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = (Real.exp (-(a_far / (0 - σ))) / (0 - σ) ^ (1 + s)) *
            (8 * Real.pi) ^ ((n : ℝ) / 2) := by
          rw [integral_const_mul, integral_const_mul, integral_gaussian_euclidean n ha8 xm]
          have hpi : (Real.pi / (1 / (8 * (0 - σ)))) ^ ((n : ℝ) / 2) =
              (8 * Real.pi) ^ ((n : ℝ) / 2) * (0 - σ) ^ ((n : ℝ) / 2) := by
            have h1 : Real.pi / (1 / (8 * (0 - σ))) = (8 * Real.pi) * (0 - σ) := by field_simp
            rw [h1, Real.mul_rpow (by positivity) hdt.le]
          rw [hpi]
          have hne : (0 - σ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
          field_simp [hne]
      _ ≤ C_fb := mul_le_mul_of_nonneg_right hpre_le (by positivity)
  have hH_int_far_t_int : IntegrableOn (fun τ : ℝ ↦ ∫ y in H_int_far,
      fractionalHeatKernel n s xm 0 y τ) (Set.Iio (0 : ℝ)) := by
    have hmeas_t : AEStronglyMeasurable (fun τ : ℝ ↦ ∫ y in H_int_far,
        fractionalHeatKernel n s xm 0 y τ) (volume.restrict (Set.Iio (0 : ℝ))) := by
      have hker_m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          fractionalHeatKernel n s xm 0 p.2 p.1) := by
        simp_rw [fractionalHeatKernel_def]
        exact (Real.measurable_exp.comp
          (((measurable_const.sub measurable_snd).norm.pow_const 2).neg.div
            (measurable_const.mul (measurable_const.sub measurable_fst)))).div
          ((measurable_const.sub measurable_fst).pow_const ((n : ℝ) / 2 + 1 + s))
      exact (hker_m.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict H_int_far)).aestronglyMeasurable.restrict
    let b_cut : ℝ := (r / 2) ^ 2
    have hb_cut0 : 0 < b_cut := sq_pos_of_pos (half_pos hr_pos)
    have hsplit : Set.Iio (0 : ℝ) = Set.Iic (-b_cut) ∪ Set.Ioo (-b_cut) 0 := by
      ext τ; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
      rcases le_or_gt τ (-b_cut) with h1 | h1
      · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by linarith⟩
      · exact ⟨fun h2 ↦ Or.inr ⟨h1, h2⟩, fun h ↦ by rcases h with h | ⟨_, h2⟩ <;> linarith⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hpre : (fun τ : ℝ ↦ 0 - τ) ⁻¹' Set.Ici b_cut = Set.Iic (-b_cut) := by
        ext τ; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
      have hint_rpow : IntegrableOn
          (fun τ : ℝ ↦ (4 * Real.pi) ^ ((n : ℝ) / 2) * (0 - τ) ^ (-(1 + s)))
          (Set.Iic (-b_cut)) := by
        have h_ici : IntegrableOn
            (fun σ : ℝ ↦ (4 * Real.pi) ^ ((n : ℝ) / 2) * σ ^ (-(1 + s))) (Set.Ici b_cut) :=
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1)
            (half_pos hb_cut0)).mono_set
            (Set.Ici_subset_Ioi.mpr (half_lt_self hb_cut0))).const_mul _
        rw [← hpre]
        exact ((Measure.measurePreserving_sub_left volume (0 : ℝ)).integrableOn_comp_preimage
          (Homeomorph.subLeft (0 : ℝ)).measurableEmbedding).mpr h_ici
      refine hint_rpow.mono' (hmeas_t.mono_set (Set.Iic_subset_Iio.mpr (by linarith))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
      have hτ0 : τ < 0 := lt_of_le_of_lt hτ (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hH_int_far_meas fun y _ ↦
        (fractionalHeatKernel_pos n s xm y hτ0).le), ← h_gauss_val τ hτ0]
      exact setIntegral_le_integral (h_gauss_int τ hτ0)
        (Filter.Eventually.of_forall fun y ↦ (fractionalHeatKernel_pos n s xm y hτ0).le)
    · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_fb)).mono'
        (hmeas_t.mono_set Ioo_subset_Iio_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hH_int_far_meas fun y _ ↦
        (fractionalHeatKernel_pos n s xm y hτ.2).le)]
      calc (∫ y in H_int_far, fractionalHeatKernel n s xm 0 y τ)
          ≤ ∫ y in (Metric.ball xm (r / 2))ᶜ, fractionalHeatKernel n s xm 0 y τ :=
            setIntegral_mono_set (h_gauss_int τ hτ.2).integrableOn
              (Filter.Eventually.of_forall fun y ↦
                (fractionalHeatKernel_pos n s xm y hτ.2).le)
              (Filter.Eventually.of_forall fun _ hy ↦ hy.2)
        _ ≤ C_fb := h_far_ball_const τ hτ.2
  have hI_refl_int : IntegrableOn (fun τ : ℝ ↦ ∫ y in H_int,
      fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ) (Set.Iio (0 : ℝ)) :=
    integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν₀_neg 1 hxm_H_int 0
  have hprod_far : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fractionalHeatKernel n s xm 0 p.1 p.2) (H_int_far ×ˢ Set.Iio (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Iio] with τ hτ
        exact (h_gauss_int τ hτ).integrableOn
      · refine hH_int_far_t_int.congr_fun (fun τ hτ ↦ ?_) measurableSet_Iio
        refine setIntegral_congr_fun hH_int_far_meas fun y _ ↦ ?_
        exact (Real.norm_of_nonneg (fractionalHeatKernel_pos n s xm y hτ).le).symm
    · have hker_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fractionalHeatKernel n s xm 0 p.1 p.2) := by
        simp_rw [fractionalHeatKernel_def]
        exact (Real.measurable_exp.comp
          (((measurable_const.sub measurable_fst).norm.pow_const 2).neg.div
            (measurable_const.mul (measurable_const.sub measurable_snd)))).div
          ((measurable_const.sub measurable_snd).pow_const ((n : ℝ) / 2 + 1 + s))
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hker_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hprod_refl : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 p.1) p.2)
      (H_int ×ˢ Set.Iio (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Iio] with τ hτ
        exact integrableOn_fractionalHeatKernel_reflect s hν₀_neg 1 hxm_H_int hτ
      · refine hI_refl_int.congr_fun (fun τ hτ ↦ ?_) measurableSet_Iio
        refine setIntegral_congr_fun hH_int_meas fun y _ ↦ ?_
        exact (Real.norm_of_nonneg
          (fractionalHeatKernel_pos n s xm (reflectAcross (-(-x₀)) 1 y) hτ).le).symm
    · have hrefl_cont : Continuous (reflectAcross (-(-x₀)) 1) :=
        (isometry_reflectAcross hν₀_neg 1).continuous
      have hker_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 p.1) p.2) := by
        simp_rw [fractionalHeatKernel_def]
        exact (Real.measurable_exp.comp
          ((((measurable_const.sub (hrefl_cont.measurable.comp measurable_fst)).norm.pow_const
            2).neg).div
            (measurable_const.mul (measurable_const.sub measurable_snd)))).div
          ((measurable_const.sub measurable_snd).pow_const ((n : ℝ) / 2 + 1 + s))
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hker_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  refine ⟨C_fb, by positivity, h_far_ball_const, hH_int_far_t_int, ?_⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_far hprod_refl
  rw [← integral_prod_symm _ hprod_far, ← integral_prod_symm _ hprod_refl,
    integral_prod _ hprod_far, integral_prod _ hprod_refl]
  have h_y_far_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫ τ in Set.Iio (0 : ℝ), fractionalHeatKernel n s xm 0 y τ) H_int_far :=
    hprod_far.integral_prod_left
  have h_y_refl_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫ τ in Set.Iio (0 : ℝ),
        fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ) H_int :=
    hprod_refl.integral_prod_left
  calc (∫ y in H_int_far, ∫ τ in Set.Iio (0 : ℝ), fractionalHeatKernel n s xm 0 y τ)
      ≤ ∫ y in H_int_far, C_refl * ∫ τ in Set.Iio (0 : ℝ),
          fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ :=
        setIntegral_mono_on h_y_far_int ((h_y_refl_int.mono_set sdiff_subset).const_mul _)
          hH_int_far_meas fun y hy ↦ by
            have hy' : y ∈ leftHalfSpace (-(-x₀)) 1 \ Metric.ball xm (r / 2) := hy
            exact boundary_kernel_time_refl_dom hs0 hs1 hr_pos hx₀_norm hxm_def hy'.1 hy'.2
    _ = C_refl * ∫ y in H_int_far, ∫ τ in Set.Iio (0 : ℝ),
          fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ :=
        integral_const_mul _ _
    _ ≤ C_refl * ∫ y in H_int, ∫ τ in Set.Iio (0 : ℝ),
          fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set h_y_refl_int
          (Filter.Eventually.of_forall fun y ↦ setIntegral_nonneg measurableSet_Iio
            fun τ hτ ↦ (fractionalHeatKernel_pos n s xm _ hτ).le)
          (Filter.Eventually.of_forall fun _ hy ↦ hy.1)) hC_refl_pos.le

private lemma boundary_ptwise_outside_bound {n : ℕ} {s M δ₀ tol ρ r : ℝ}
    (hδ₀ : 0 < δ₀) (htol0 : 0 ≤ tol) (htol_le : tol ≤ δ₀ / 16)
    (hρ0 : 0 < ρ) (hr_pos : 0 < r) (hr_lt : r < ρ / 8)
    {x₀ xm : EuclideanSpace ℝ (Fin n)} (hx₀_norm : ‖x₀‖ = 1) (hxm_def : xm = (1 - r) • x₀)
    {u_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v_lim : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_eq_v : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      u_lim x t = v_lim (x, t))
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u_lim x t = 0)
    (hu_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ u_lim x t ∧ u_lim x t ≤ M)
    (hv_near : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      ‖y - x₀‖ < ρ / 2 → |τ| < (ρ / 2) ^ 2 →
      δ₀ - tol ≤ v_lim (y, τ) ∧ v_lim (y, τ) ≤ δ₀ + tol)
    (huxm_ge : δ₀ - tol ≤ u_lim xm 0)
    (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (hτ : τ < 0) :
    ((7 / 8 : ℝ) * δ₀) *
        (reflectAcross (-(-x₀)) 1 '' leftHalfSpace (-(-x₀)) 1).indicator
          (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
      (2 * tol) * (leftHalfSpace (-(-x₀)) 1).indicator
        (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
      (2 * M) * ((1 - spaceCutoff n ((4 / ρ) • (y - xm)) * timeCutoff (τ / (ρ / 4) ^ 2)) *
        fractionalHeatKernel n s xm 0 y τ) ≤
    (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ := by
  have hν₀_neg : ‖-(-x₀)‖ = 1 := by simp [hx₀_norm]
  set H_int : Set (EuclideanSpace ℝ (Fin n)) := leftHalfSpace (-(-x₀)) 1
  set H_ext : Set (EuclideanSpace ℝ (Fin n)) := reflectAcross (-(-x₀)) 1 '' H_int
  set ψ_val : ℝ := spaceCutoff n ((4 / ρ) • (y - xm)) * timeCutoff (τ / (ρ / 4) ^ 2)
  have hK_pos : 0 ≤ fractionalHeatKernel n s xm 0 y τ :=
    (fractionalHeatKernel_pos n s xm y hτ).le
  have hψ_le_one : ψ_val ≤ 1 := by
    calc ψ_val ≤ 1 * 1 :=
          mul_le_mul (spaceCutoff_le_one n _) (timeCutoff_le_one _)
            (timeCutoff_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hdiff_ge_neg2M : -(2 * M) ≤ u_lim xm 0 - u_lim y τ := by
    have h1 := hu_bdd xm 0; have h2 := hu_bdd y τ; linarith
  by_cases hy_ext : y ∈ H_ext
  · have hy_out : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      obtain ⟨z, hz, rfl⟩ := hy_ext
      have hz_lt : inner ℝ z (-(-x₀)) < 1 := hz
      have hrefl_gt : 1 < inner ℝ (reflectAcross (-(-x₀)) 1 z) (-(-x₀)) := by
        rw [inner_reflectAcross hν₀_neg]; linarith
      intro hyb
      rw [Metric.mem_ball, dist_zero_right] at hyb
      have hcs : |inner ℝ (reflectAcross (-(-x₀)) 1 z) (-(-x₀))| ≤
          ‖reflectAcross (-(-x₀)) 1 z‖ := by
        simpa [hν₀_neg, hx₀_norm] using
          abs_real_inner_le_norm (reflectAcross (-(-x₀)) 1 z) (-(-x₀))
      linarith [(abs_le.mp hcs).2]
    have hy_not_int : y ∉ H_int := by
      obtain ⟨z, hz, rfl⟩ := hy_ext
      have hz_lt : inner ℝ z (-(-x₀)) < 1 := hz
      intro hyi
      have hrefl_lt : inner ℝ (reflectAcross (-(-x₀)) 1 z) (-(-x₀)) < 1 := hyi
      rw [inner_reflectAcross hν₀_neg] at hrefl_lt
      linarith
    rw [Set.indicator_of_mem hy_ext, Set.indicator_of_notMem hy_not_int,
      hu_zero_out y hy_out τ, sub_zero]
    have h78 : (7 / 8 : ℝ) * δ₀ ≤ u_lim xm 0 := by linarith
    have hpen : 0 ≤ (2 * M) * ((1 - ψ_val) * fractionalHeatKernel n s xm 0 y τ) :=
      mul_nonneg (by linarith [(hu_bdd xm 0).1, (hu_bdd xm 0).2])
        (mul_nonneg (sub_nonneg.mpr hψ_le_one) hK_pos)
    nlinarith
  · rw [Set.indicator_of_notMem hy_ext, mul_zero, zero_sub]
    by_cases hy_int : y ∈ H_int
    · rw [Set.indicator_of_mem hy_int]
      by_cases hψ_zero : ψ_val = 0
      · rw [hψ_zero, sub_zero, one_mul]
        have h1 : 0 ≤ (2 * tol) * fractionalHeatKernel n s xm 0 y τ :=
          mul_nonneg (by positivity) hK_pos
        nlinarith
      · have h_supp : ‖y - xm‖ < ρ / 4 ∧ |τ| < (ρ / 4) ^ 2 := by
          dsimp only [ψ_val] at hψ_zero
          have hs1_ne : spaceCutoff n ((4 / ρ) • (y - xm)) ≠ 0 := left_ne_zero_of_mul hψ_zero
          have ht1_ne : timeCutoff (τ / (ρ / 4) ^ 2) ≠ 0 := right_ne_zero_of_mul hψ_zero
          refine ⟨?_, ?_⟩
          · by_contra hge; push Not at hge
            refine hs1_ne (spaceCutoff_eq_zero ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 / ρ)]
            calc (1 : ℝ) = (4 / ρ) * (ρ / 4) := by field_simp [hρ0.ne']
              _ ≤ (4 / ρ) * ‖y - xm‖ := mul_le_mul_of_nonneg_left hge (by positivity)
          · by_contra hge; push Not at hge
            refine ht1_ne (timeCutoff_eq_zero ?_)
            rw [abs_div, abs_of_pos (sq_pos_of_pos (by positivity : 0 < ρ / 4)),
              one_le_div (sq_pos_of_pos (by positivity : 0 < ρ / 4))]
            rcases le_or_gt 0 τ with hτ0 | hτ0
            · rw [abs_of_nonneg hτ0] at hge; exact le_abs_self _ |>.trans' hge
            · rw [abs_of_neg hτ0] at hge; exact neg_le_abs _ |>.trans' hge
        have hy_x₀' : ‖y - x₀‖ < ρ / 2 := by
          have hxm_x₀_8 : ‖xm - x₀‖ < ρ / 8 := by
            have heq : xm - x₀ = (-r) • x₀ := by rw [hxm_def]; module
            rw [heq, norm_smul, hx₀_norm, mul_one, norm_neg, Real.norm_eq_abs,
              abs_of_pos hr_pos]
            exact hr_lt
          calc ‖y - x₀‖ ≤ ‖y - xm‖ + ‖xm - x₀‖ := norm_sub_le_norm_sub_add_norm_sub y xm x₀
            _ < ρ / 4 + ρ / 8 := add_lt_add h_supp.1 hxm_x₀_8
            _ < ρ / 2 := by linarith
        have hτ_x₀ : |τ| < (ρ / 2) ^ 2 := by
          have h1 : (ρ / 4) ^ 2 < (ρ / 2) ^ 2 := by nlinarith
          exact h_supp.2.trans h1
        have hu_y_le : u_lim y τ ≤ δ₀ + tol := by
          by_cases hyb : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
          · rw [hu_eq_v y hyb τ]
            exact (hv_near y τ hy_x₀' hτ_x₀).2
          · rw [hu_zero_out y hyb τ]
            linarith
        have hdiff_ge : -(2 * tol) ≤ u_lim xm 0 - u_lim y τ := by linarith
        have hpen : 0 ≤ (2 * M) * ((1 - ψ_val) * fractionalHeatKernel n s xm 0 y τ) :=
          mul_nonneg (by linarith [(hu_bdd xm 0).1, (hu_bdd xm 0).2])
            (mul_nonneg (sub_nonneg.mpr hψ_le_one) hK_pos)
        nlinarith
    · rw [Set.indicator_of_notMem hy_int, mul_zero, neg_zero, zero_sub]
      have hy_out : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        intro hyb
        rw [Metric.mem_ball, dist_zero_right] at hyb
        have hy_ge : 1 ≤ inner ℝ y (-(-x₀)) := by
          by_contra hlt; push Not at hlt; exact hy_int hlt
        have hcs : |inner ℝ y (-(-x₀))| ≤ ‖y‖ := by
          simpa [hν₀_neg, hx₀_norm] using abs_real_inner_le_norm y (-(-x₀))
        linarith [(abs_le.mp hcs).2]
      rw [hu_zero_out y hy_out τ, sub_zero]
      have h1 : 0 ≤ u_lim xm 0 * fractionalHeatKernel n s xm 0 y τ :=
        mul_nonneg (by linarith) hK_pos
      have hpen : 0 ≤ (2 * M) * ((1 - ψ_val) * fractionalHeatKernel n s xm 0 y τ) :=
        mul_nonneg (by linarith [(hu_bdd xm 0).1, (hu_bdd xm 0).2])
          (mul_nonneg (sub_nonneg.mpr hψ_le_one) hK_pos)
      linarith

/-! ### Boundary Vanishing on $\partial B_1(0)$ -/

/-- If a limit solution $u_{\lim}$ of $(\partial_t - \Delta)^s u_{\lim} = f(u_{\lim})$ in
$B_1(0) \times \mathbb{R}$ is nonnegative, bounded, locally $C^{2\beta, \beta}_{x,t}$ ($\beta > s$)
on $B_1(0) \times \mathbb{R}$, continuous up to $\partial B_1(0) \times \mathbb{R}$ via $v_{\lim}$,
and vanishes identically outside $B_1(0)$, then $v_{\lim}(x^0, 0) \le 0$ for every boundary point
$x^0 \in \partial B_1(0)$ (Section 4.1 blowup barrier contradiction, `arXiv:2306.11554`). -/
theorem not_pos_on_sphere_of_ball_eq {n : ℕ} {s β r_hol M C₁ C₂ C_f : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hsβ : s < β)
    (hr_hol0 : 0 < r_hol) (hM0 : 0 ≤ M) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    {u_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v_lim : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {f : ℝ → ℝ}
    (hv_cont : Continuous v_lim)
    (hu_eq_v : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      u_lim x t = v_lim (x, t))
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u_lim x t = 0)
    (hu_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ u_lim x t ∧ u_lim x t ≤ M)
    (hu_loc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ z : EuclideanSpace ℝ (Fin n), ∀ σ : ℝ,
      ‖z‖ < r_hol → x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      x + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      0 < σ → σ < r_hol ^ 2 →
      |u_lim x 0 - u_lim x (-σ)| ≤ C₁ * σ ^ β ∧
      |2 * u_lim x (-σ) - u_lim (x - z) (-σ) - u_lim (x + z) (-σ)| ≤ C₂ * ‖z‖ ^ (2 * β))
    (hu_pde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      fractionalHeatOp n s u_lim x 0 = f (u_lim x 0))
    (hf_bdd : ∀ y ∈ Set.Icc (0 : ℝ) M, |f y| ≤ C_f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_norm : ‖x₀‖ = 1) :
    v_lim (x₀, 0) ≤ 0 := by
  classical
  by_contra hpos
  push Not at hpos
  set δ₀ : ℝ := v_lim (x₀, 0)
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  obtain ⟨c_slab, hc_slab0, h_slab⟩ := fractionalHeatConst_mul_reflect_integral_ge (n := n) hs0 hs1
  let ν₀ : EuclideanSpace ℝ (Fin n) := -x₀
  have hν₀_neg : ‖-ν₀‖ = 1 := by simp [ν₀, hx₀_norm]
  have hix₀ : inner ℝ x₀ ν₀ = -1 := by
    dsimp only [ν₀]
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hx₀_norm, one_pow]
  let C_refl : ℝ := max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4))
  have hC_refl_pos : 0 < C_refl := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  let tol : ℝ := δ₀ / (16 * C_refl)
  obtain ⟨ρ₀, hρ₀0, hρ₀⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt tol (by positivity)
  let ρ : ℝ := min (min ρ₀ (1 / 4 : ℝ)) (min (r_hol / 2) (Real.sqrt (r_hol ^ 2 / 2)))
  have hρ0 : 0 < ρ := by
    refine lt_min (lt_min hρ₀0 (by positivity))
      (lt_min (half_pos hr_hol0) (Real.sqrt_pos.mpr (half_pos (sq_pos_of_pos hr_hol0))))
  have hρ_le_quarter : ρ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_le_rhol : ρ ≤ r_hol / 2 := (min_le_right _ _).trans (min_le_left _ _)
  let r : ℕ → ℝ := fun m ↦ ρ / (8 * ((m : ℝ) + 2))
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by positivity
  have hr_lt : ∀ m : ℕ, r m < ρ / 8 := by
    intro m
    dsimp only [r]
    have h1 : (8 : ℝ) < 8 * ((m : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_lt_div_of_pos_left hρ0 (by positivity) h1
  let xm : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (1 - r m) • x₀
  have hxm_ball : ∀ m : ℕ, xm m ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro m
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [xm]
    have hr1 : r m < 1 := (hr_lt m).trans_le (by linarith)
    rw [norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith [hr_pos m]
  have hxm_H_int : ∀ m : ℕ, xm m ∈ leftHalfSpace (-ν₀) 1 := by
    intro m
    change inner ℝ ((1 - r m) • x₀) (-ν₀) < 1
    rw [inner_neg_right, inner_smul_left, RCLike.conj_to_real, hix₀]
    linarith [hr_pos m]
  have hxm_dist_T : ∀ m : ℕ, (1 : ℝ) - inner ℝ (xm m) (-ν₀) = r m := by
    intro m
    dsimp only [xm]
    rw [inner_neg_right, inner_smul_left, RCLike.conj_to_real, hix₀]
    ring
  have hv_near : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      ‖y - x₀‖ < ρ / 2 → |τ| < (ρ / 2) ^ 2 →
      δ₀ - tol ≤ v_lim (y, τ) ∧ v_lim (y, τ) ≤ δ₀ + tol := by
    intro y τ hy hτ
    have hd : dist (y, τ) (x₀, (0 : ℝ)) < ρ₀ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm]
        exact hy.trans_le
          ((by linarith : ρ / 2 ≤ ρ).trans ((min_le_left _ _).trans (min_le_left _ _)))
      · rw [Real.dist_eq, sub_zero]
        have hsq : (ρ / 2) ^ 2 ≤ ρ := by
          have : ρ ≤ 1 := hρ_le_quarter.trans (by norm_num)
          nlinarith
        exact hτ.trans_le (hsq.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have habs := hρ₀ hd
    rw [Real.dist_eq] at habs
    dsimp only [δ₀] at habs ⊢
    exact ⟨by linarith [(abs_le.mp habs.le).1], by linarith [(abs_le.mp habs.le).2]⟩
  let H_int : Set (EuclideanSpace ℝ (Fin n)) := leftHalfSpace (-ν₀) 1
  let H_ext : Set (EuclideanSpace ℝ (Fin n)) := reflectAcross (-ν₀) 1 '' H_int
  have hH_int_open : IsOpen H_int :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hH_int_meas : MeasurableSet H_int := hH_int_open.measurableSet
  have hH_ext_meas : MeasurableSet H_ext :=
    (measurableEmbedding_reflectAcross hν₀_neg 1).measurableSet_image.mpr hH_int_meas
  let baseCut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y τ ↦ spaceCutoff n y * timeCutoff τ
  have hbase_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) (Function.uncurry baseCut) := by
    have heq : Function.uncurry baseCut =
        fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ spaceCutoff n p.1 * timeCutoff p.2 := rfl
    rw [heq]
    exact ((contDiff_spaceCutoff n).comp contDiff_fst).mul (contDiff_timeCutoff.comp contDiff_snd)
  have hbase_supp : HasCompactSupport (Function.uncurry baseCut) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).prod
        (isCompact_Icc (a := -1) (b := 1))) ?_
    rintro ⟨y, τ⟩ hp
    rw [Function.mem_support, Function.uncurry_apply_pair] at hp
    dsimp only [baseCut] at hp
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      exact left_ne_zero_of_mul hp (spaceCutoff_eq_zero hlt.le)
    · rw [Set.mem_Icc]
      by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
      refine right_ne_zero_of_mul hp (timeCutoff_eq_zero ?_)
      rw [le_abs]
      rcases hnot with h1 | h2
      · right; linarith
      · left; linarith
  obtain ⟨C_cut, hC_cut0, hC_cut⟩ := lemma_2_2_fractionalHeat_cutoff_bound (n := n) hs0 hs1
    (hbase_diff.of_le (WithTop.coe_le_coe.mpr le_top)) hbase_supp
  let ψ_fun : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun m y τ ↦ baseCut ((4 / ρ) • (y - xm m)) (τ / (ρ / 4) ^ 2)
  have hψ_diff : ∀ m : ℕ, ContDiff ℝ 2 (Function.uncurry (ψ_fun m)) := by
    intro m
    have heq : Function.uncurry (ψ_fun m) = Function.uncurry baseCut ∘
        fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ((4 / ρ) • (p.1 - xm m), p.2 * ((ρ / 4) ^ 2)⁻¹) := by
      ext ⟨y, τ⟩; simp [ψ_fun, div_eq_mul_inv]
    rw [heq]
    refine (hbase_diff.of_le (WithTop.coe_le_coe.mpr le_top)).comp ?_
    exact ((contDiff_const (c := 4 / ρ)).smul (contDiff_fst.sub contDiff_const)).prodMk
      (ContDiff.mul contDiff_snd (contDiff_const (c := ((ρ / 4) ^ 2)⁻¹)))
  have hψ_supp : ∀ m : ℕ, HasCompactSupport (Function.uncurry (ψ_fun m)) := by
    intro m
    have hsub : Function.support (Function.uncurry (ψ_fun m)) ⊆
        Metric.closedBall (xm m) (ρ / 4) ×ˢ Set.Icc (-((ρ / 4) ^ 2)) ((ρ / 4) ^ 2) := by
      rintro ⟨y, τ⟩ hp
      rw [Function.mem_support, Function.uncurry_apply_pair] at hp
      dsimp only [ψ_fun, baseCut] at hp
      have h1 : spaceCutoff n ((4 / ρ) • (y - xm m)) ≠ 0 := left_ne_zero_of_mul hp
      have h2 : timeCutoff (τ / (ρ / 4) ^ 2) ≠ 0 := right_ne_zero_of_mul hp
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hlt; push Not at hlt
        refine h1 (spaceCutoff_eq_zero ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 / ρ)]
        calc (1 : ℝ) = (4 / ρ) * (ρ / 4) := by field_simp [hρ0.ne']
          _ ≤ (4 / ρ) * ‖y - xm m‖ := mul_le_mul_of_nonneg_left hlt.le (by positivity)
      · rw [Set.mem_Icc]
        by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
        refine h2 (timeCutoff_eq_zero ?_)
        rw [abs_div, abs_of_pos (sq_pos_of_pos (by positivity : 0 < ρ / 4)),
          one_le_div (sq_pos_of_pos (by positivity : 0 < ρ / 4)), le_abs]
        rcases hnot with h1 | h2
        · right; linarith
        · left; linarith
    exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall _ _).prod isCompact_Icc) hsub
  have h_far_tail : ∀ m : ℕ,
      fractionalHeatConst n s *
        ∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
          (1 - ψ_fun m y τ) * fractionalHeatKernel n s (xm m) 0 y τ ≤
        C_cut / (ρ / 4) ^ (2 * s) := by
    intro m
    have hρ4 : 0 < ρ / 4 := by positivity
    have h_res := hC_cut (xm m) 0 (ρ / 4) hρ4 (xm m) 0
    have h_val : ψ_fun m (xm m) 0 = 1 := by
      simp [ψ_fun, baseCut, spaceCutoff_zero, timeCutoff_eq_one]
    have h_inv : (ρ / 4)⁻¹ = 4 / ρ := by field_simp [hρ0.ne']
    have h_eq : fractionalHeatOp n s (ψ_fun m) (xm m) 0 =
        fractionalHeatConst n s *
          ∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
            (1 - ψ_fun m y τ) * fractionalHeatKernel n s (xm m) 0 y τ := by
      simp [fractionalHeatOp_def, h_val]
    rw [← h_eq]
    calc fractionalHeatOp n s (ψ_fun m) (xm m) 0
        ≤ |fractionalHeatOp n s (ψ_fun m) (xm m) 0| := le_abs_self _
      _ ≤ C_cut / (ρ / 4) ^ (2 * s) := by simpa [h_inv] using h_res
  let C_loc_bound : ℝ := fractionalHeatConst n s *
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ in Set.univ ×ˢ Set.Ioo (0 : ℝ) ((ρ / 16) ^ 2),
      (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
        (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))
  let C_far_bound : ℝ := 2 * M * (C_cut / (ρ / 4) ^ (2 * s))
  let target : ℝ := (8 / (5 * δ₀)) * (C_f + C_loc_bound + C_far_bound + 1)
  have ht_blow : Tendsto (fun m : ℕ ↦ c_slab / (r m) ^ (2 * s)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_atTop]
    let B' : ℝ := max B 1 + 1
    have hB'0 : 0 < B' := by positivity
    have hBB' : B < B' := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    let ε_r : ℝ := (c_slab / B') ^ (1 / (2 * s))
    have hε_r0 : 0 < ε_r := Real.rpow_pos_of_pos (div_pos hc_slab0 hB'0) _
    refine ⟨Nat.ceil (ρ / (8 * ε_r)), fun m hm ↦ ?_⟩
    have hm_ge : ρ / (8 * ε_r) ≤ (m : ℝ) := Nat.ceil_le.mp hm
    have hrm_lt_ε : r m < ε_r := by
      dsimp only [r]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hm_ge
      nlinarith
    have hpow_lt : (r m) ^ (2 * s) < c_slab / B' := by
      calc (r m) ^ (2 * s) < ε_r ^ (2 * s) :=
            Real.rpow_lt_rpow (hr_pos m).le hrm_lt_ε (by positivity)
        _ = c_slab / B' := by
            dsimp only [ε_r]
            rw [← Real.rpow_mul (div_nonneg hc_slab0.le hB'0.le),
              one_div_mul_cancel (by positivity),
              Real.rpow_one]
    have hB'_lt : B' < c_slab / (r m) ^ (2 * s) := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos (hr_pos m) _)]
      rw [lt_div_iff₀ hB'0] at hpow_lt
      linarith
    exact (hBB'.trans hB'_lt).le
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ht_blow.eventually_gt_atTop target)
  have hm_val : target < c_slab / (r m) ^ (2 * s) := hm m le_rfl
  have hI_refl_ge : c_slab / (r m) ^ (2 * s) ≤
      fractionalHeatConst n s *
        ∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int,
          fractionalHeatKernel n s (xm m) 0 (reflectAcross (-ν₀) 1 y) τ :=
    h_slab hν₀_neg 1 (hxm_H_int m) (hr_pos m) (hxm_dist_T m).le 0
  have hxm_near_x₀ : ‖xm m - x₀‖ < ρ / 2 := by
    have heq : xm m - x₀ = (-r m) • x₀ := by dsimp only [xm]; module
    rw [heq, norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs,
      abs_of_neg (neg_lt_zero.mpr (hr_pos m))]
    linarith [hr_lt m]
  have huxm_ge : δ₀ - tol ≤ u_lim (xm m) 0 := by
    rw [hu_eq_v (xm m) (hxm_ball m) 0]
    exact (hv_near (xm m) 0 hxm_near_x₀ (by simp only [abs_zero]; positivity)).1
  have htol_le : tol ≤ δ₀ / 16 := by
    dsimp only [tol, C_refl]
    have h1 : (1 : ℝ) ≤ Real.exp (49 / 4) := by norm_num
    exact div_le_div_of_nonneg_left hpos.le (by positivity)
      (by linarith [le_max_right ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4))])
  let I_refl : ℝ := ∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int,
    fractionalHeatKernel n s (xm m) 0 (reflectAcross (-ν₀) 1 y) τ
  have hI_refl_int : IntegrableOn (fun τ : ℝ ↦ ∫ y in H_int,
      fractionalHeatKernel n s (xm m) 0 (reflectAcross (-ν₀) 1 y) τ) (Set.Iio (0 : ℝ)) :=
    integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν₀_neg 1 (hxm_H_int m) 0
  have h_local_const :
      |fractionalHeatConst n s *
        ∫ τ in Set.Ioo (-(r m / 2) ^ 2) 0, ∫ y in Metric.ball (xm m) (r m / 2),
          (u_lim (xm m) 0 - u_lim y τ) * fractionalHeatKernel n s (xm m) 0 y τ| ≤
      C_loc_bound :=
    boundary_local_holder_integral_bound hs0 hs1 hsβ hr_hol0 hC₁0 hC₂0 hρ0 hρ_le_quarter
      hρ_le_rhol (hr_pos m) (hr_lt m) hx₀_norm rfl hv_cont hu_eq_v hu_zero_out hu_bdd hu_loc
  have h_full_int : ∀ τ ∈ Set.Iio (0 : ℝ), Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (u_lim (xm m) 0 - u_lim y τ) * fractionalHeatKernel n s (xm m) 0 y τ) := by
    intro τ hτ
    have hdt : 0 < 0 - τ := sub_pos.mpr hτ
    have ha : 0 < 1 / (4 * (0 - τ)) := by positivity
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * M / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (0 - τ))) * ‖xm m - y‖ ^ 2)) :=
      (integrable_gaussian_euclidean n ha (xm m)).const_mul _
    have hu_sl : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u_lim y τ) := by
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ u_lim y τ) =
          fun y ↦ if y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then
            v_lim (y, τ) else 0 := by
        ext y
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
        · simp [hy, hu_eq_v y hy τ]
        · simp [hy, hu_zero_out y hy τ]
      rw [heq]
      exact Measurable.ite Metric.isOpen_ball.measurableSet
        (hv_cont.measurable.comp (measurable_id.prodMk measurable_const)) measurable_const
    refine hdom.mono' (((measurable_const.sub hu_sl).mul ?_).aestronglyMeasurable) ?_
    · simp_rw [fractionalHeatKernel_def]
      exact (Real.measurable_exp.comp
        (((measurable_const.sub measurable_id).norm.pow_const 2).neg.div
          (measurable_const.mul (measurable_const (a := 0 - τ))))).div
        (measurable_const (a := (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)))
    · filter_upwards with y
      simp only [fractionalHeatKernel_def, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hdt _))]
      have hdiff : |u_lim (xm m) 0 - u_lim y τ| ≤ 2 * M := by
        have h1 := hu_bdd (xm m) 0; have h2 := hu_bdd y τ
        rw [abs_le]; constructor <;> linarith
      calc |u_lim (xm m) 0 - u_lim y τ| *
            (Real.exp (-‖xm m - y‖ ^ 2 / (4 * (0 - τ))) / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s))
          ≤ (2 * M) *
            (Real.exp (-‖xm m - y‖ ^ 2 / (4 * (0 - τ))) / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)) :=
            mul_le_mul_of_nonneg_right hdiff (by positivity)
        _ = (2 * M / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (0 - τ))) * ‖xm m - y‖ ^ 2) := by
            have hexp : -‖xm m - y‖ ^ 2 / (4 * (0 - τ)) =
                -(1 / (4 * (0 - τ))) * ‖xm m - y‖ ^ 2 := by ring
            rw [hexp]; ring
  have h_op_int : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      (u_lim (xm m) 0 - u_lim y τ) * fractionalHeatKernel n s (xm m) 0 y τ) (Set.Iio (0 : ℝ)) := by
    have hrm2_pos : 0 < r m / 2 := half_pos (hr_pos m)
    have hrm_lt_hol : r m / 2 < r_hol := by linarith [hr_lt m]
    have hrm_sq_hol : (r m / 2) ^ 2 < r_hol ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hrm2_pos, abs_of_pos hr_hol0]; exact hrm_lt_hol)
    have hu_m : Measurable (Function.uncurry u_lim) := by
      have heq : Function.uncurry u_lim =
          fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            if p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then v_lim p else 0 := by
        ext ⟨y, t⟩
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
        · simp [hy, hu_eq_v y hy t]
        · simp [hy, hu_zero_out y hy t]
      rw [heq]
      exact Measurable.ite (Metric.isOpen_ball.measurableSet.preimage measurable_fst)
        hv_cont.measurable measurable_const
    refine integrableOn_fractionalHeatIntegrand_ball (n := n) hs0 hsβ hrm2_pos hC₁0 hC₂0
      hu_m (fun y τ ↦ abs_le.mpr ⟨by linarith [(hu_bdd y τ).1], (hu_bdd y τ).2⟩)
      (xm m) 0 fun z σ hz hσ0 hσ_lt ↦ ?_
    have hxm_norm : ‖xm m‖ = 1 - r m := by
      dsimp only [xm]
      have hr1 : r m < 1 := (hr_lt m).trans_le (by linarith)
      rw [norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hzm : xm m - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖xm m - z‖ ≤ ‖xm m‖ + ‖z‖ := norm_sub_le _ _
        _ < 1 := by linarith
    have hzp : xm m + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖xm m + z‖ ≤ ‖xm m‖ + ‖z‖ := norm_add_le _ _
        _ < 1 := by linarith
    simpa [sub_eq_add_neg] using hu_loc (xm m) (hxm_ball m) z σ
      (hz.trans hrm_lt_hol) hzm hzp hσ0 (hσ_lt.trans hrm_sq_hol)
  let ψm : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := ψ_fun m
  have h_ptwise_outside : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), τ < 0 →
      ((7 / 8 : ℝ) * δ₀) * H_ext.indicator (fun z ↦ fractionalHeatKernel n s (xm m) 0 z τ) y -
        (2 * tol) * H_int.indicator (fun z ↦ fractionalHeatKernel n s (xm m) 0 z τ) y -
        (2 * M) * ((1 - ψm y τ) * fractionalHeatKernel n s (xm m) 0 y τ) ≤
      (u_lim (xm m) 0 - u_lim y τ) * fractionalHeatKernel n s (xm m) 0 y τ := by
    intro y τ hτ
    simpa [H_ext, H_int, ν₀, ψm, ψ_fun, baseCut] using
      boundary_ptwise_outside_bound hpos (by positivity) htol_le hρ0 (hr_pos m) (hr_lt m)
        hx₀_norm rfl hu_eq_v hu_zero_out hu_bdd hv_near huxm_ge y τ hτ
  obtain ⟨C_fb, _, h_far_ball_const, hH_int_far_t_int_raw, hH_int_far_int_le_raw⟩ :=
    boundary_far_ball_const_bound hs0 hs1 (hr_pos m) hx₀_norm rfl
  have h_op_ge : ((5 / 8 : ℝ) * δ₀) * (fractionalHeatConst n s * I_refl) -
      C_loc_bound - C_far_bound ≤ fractionalHeatOp n s u_lim (xm m) 0 := by
    simpa [I_refl, ν₀, C_far_bound, H_int, xm] using boundary_op_lower_bound
      hs0 hs1 hM0 hpos (hr_pos m) hx₀_norm rfl hv_cont hu_eq_v hu_zero_out hu_bdd
      (h_far_tail m) rfl h_local_const h_full_int h_op_int
      (fun y τ hτ ↦ by simpa [H_ext, H_int, ν₀, C_refl, tol, ψm, ψ_fun, baseCut] using
        h_ptwise_outside y τ hτ)
      h_far_ball_const hH_int_far_t_int_raw hH_int_far_int_le_raw (hψ_diff m) (hψ_supp m)
  have h_blow_gt : C_f < fractionalHeatOp n s u_lim (xm m) 0 := by
    have h1 : C_f + C_loc_bound + C_far_bound + 1 ≤
        ((5 / 8 : ℝ) * δ₀) * (fractionalHeatConst n s * I_refl) := by
      have h2 : target < fractionalHeatConst n s * I_refl := hm_val.trans_le hI_refl_ge
      have h3 : ((5 / 8 : ℝ) * δ₀) * target = C_f + C_loc_bound + C_far_bound + 1 := by
        dsimp only [target]; field_simp [hpos.ne']
      have h4 : ((5 / 8 : ℝ) * δ₀) * target ≤
          ((5 / 8 : ℝ) * δ₀) * (fractionalHeatConst n s * I_refl) :=
        mul_le_mul_of_nonneg_left h2.le (by positivity)
      linarith
    linarith
  have h_pde_xm := hu_pde (xm m) (hxm_ball m)
  have h_uxm_mem : u_lim (xm m) 0 ∈ Set.Icc (0 : ℝ) M := hu_bdd (xm m) 0
  have h_f_le : f (u_lim (xm m) 0) ≤ C_f := (abs_le.mp (hf_bdd _ h_uxm_mem)).2
  linarith

end Papers.arxiv_2306_11554

end

end
