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

public import Papers.arxiv_2306_11554.BallLimitHelpers

/-!
# Lower Bound for the Fractional Heat Operator Near the Unit Sphere

Half-space reflection decomposition and time-slab integral lower bound for
$(\partial_t - \Delta)^s u_{\lim}(x^m, 0)$ near $\partial B_1(0)$, supporting Section 4.1 of
Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and Liouville
theorem for master equations* (`arXiv:2306.11554`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology

/-- Lower bound for $(\partial_t - \Delta)^s u_{\lim}(x^m, 0)$ at an interior point
$x^m = (1 - r) x^0 \in B_1(0)$ close to $x^0 \in \partial B_1(0)$, obtained by splitting the
spatiotemporal domain into near-cylinder, reflected exterior half-space, interior half-space,
and cutoff tail regions (Section 4.1, `arXiv:2306.11554`). -/
theorem boundary_op_lower_bound {n : ℕ} {s M δ₀ r ρ C_cut C_loc_bound C_far_bound C_fb : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hM0 : 0 ≤ M) (hδ₀ : 0 < δ₀)
    (hr_pos : 0 < r)
    {x₀ xm : EuclideanSpace ℝ (Fin n)} (hx₀_norm : ‖x₀‖ = 1) (hxm_def : xm = (1 - r) • x₀)
    {u_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v_lim : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv_cont : Continuous v_lim)
    (hu_eq_v : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      u_lim x t = v_lim (x, t))
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u_lim x t = 0)
    (hu_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ u_lim x t ∧ u_lim x t ≤ M)
    (h_far_tail : fractionalHeatConst n s *
      ∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
        (1 - spaceCutoff n ((4 / ρ) • (y - xm)) * timeCutoff (τ / (ρ / 4) ^ 2)) *
          fractionalHeatKernel n s xm 0 y τ ≤ C_cut / (ρ / 4) ^ (2 * s))
    (hC_far_def : C_far_bound = 2 * M * (C_cut / (ρ / 4) ^ (2 * s)))
    (h_local_const : |fractionalHeatConst n s *
      ∫ τ in Set.Ioo (-(r / 2) ^ 2) 0, ∫ y in Metric.ball xm (r / 2),
        (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ| ≤ C_loc_bound)
    (h_full_int : ∀ τ ∈ Set.Iio (0 : ℝ), Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ))
    (h_op_int : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ) (Set.Iio (0 : ℝ)))
    (h_ptwise_outside : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), τ < 0 →
      ((7 / 8 : ℝ) * δ₀) *
          (reflectAcross (-(-x₀)) 1 '' leftHalfSpace (-(-x₀)) 1).indicator
            (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
        (2 * (δ₀ / (16 * max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4))))) *
          (leftHalfSpace (-(-x₀)) 1).indicator
            (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
        (2 * M) * ((1 - spaceCutoff n ((4 / ρ) • (y - xm)) * timeCutoff (τ / (ρ / 4) ^ 2)) *
          fractionalHeatKernel n s xm 0 y τ) ≤
      (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ)
    (h_far_ball_const : ∀ σ ∈ Set.Iio (0 : ℝ),
      (∫ y in (Metric.ball xm (r / 2))ᶜ, fractionalHeatKernel n s xm 0 y σ) ≤ C_fb)
    (hH_int_far_t_int_raw : IntegrableOn (fun τ : ℝ ↦
      ∫ y in leftHalfSpace (-(-x₀)) 1 \ Metric.ball xm (r / 2),
        fractionalHeatKernel n s xm 0 y τ) (Set.Iio (0 : ℝ)))
    (hH_int_far_int_le_raw : (∫ τ in Set.Iio (0 : ℝ),
      ∫ y in leftHalfSpace (-(-x₀)) 1 \ Metric.ball xm (r / 2),
        fractionalHeatKernel n s xm 0 y τ) ≤
      max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4)) *
        ∫ τ in Set.Iio (0 : ℝ), ∫ y in leftHalfSpace (-(-x₀)) 1,
          fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ)
    (hψ_diff : ContDiff ℝ 2 (Function.uncurry (fun y τ ↦
      spaceCutoff n ((4 / ρ) • (y - xm)) * timeCutoff (τ / (ρ / 4) ^ 2))))
    (hψ_supp : HasCompactSupport (Function.uncurry (fun y τ ↦
      spaceCutoff n ((4 / ρ) • (y - xm)) * timeCutoff (τ / (ρ / 4) ^ 2)))) :
    ((5 / 8 : ℝ) * δ₀) * (fractionalHeatConst n s *
      ∫ τ in Set.Iio (0 : ℝ), ∫ y in leftHalfSpace (-(-x₀)) 1,
        fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ) -
      C_loc_bound - C_far_bound ≤ fractionalHeatOp n s u_lim xm 0 := by
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  let ν₀ : EuclideanSpace ℝ (Fin n) := -x₀
  have hν₀_neg : ‖-ν₀‖ = 1 := by simp [ν₀, hx₀_norm]
  let H_int : Set (EuclideanSpace ℝ (Fin n)) := leftHalfSpace (-ν₀) 1
  let H_ext : Set (EuclideanSpace ℝ (Fin n)) := reflectAcross (-ν₀) 1 '' H_int
  have hH_int_meas : MeasurableSet H_int :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hH_ext_meas : MeasurableSet H_ext :=
    (measurableEmbedding_reflectAcross hν₀_neg 1).measurableSet_image.mpr hH_int_meas
  have hxm_H_int : xm ∈ H_int := by
    change inner ℝ xm (-ν₀) < 1
    rw [hxm_def, show -ν₀ = x₀ by simp [ν₀], inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hx₀_norm, one_pow, mul_one]
    linarith
  have hxm_dist_T : 1 - inner ℝ xm (-ν₀) = r := by
    rw [hxm_def, show -ν₀ = x₀ by simp [ν₀], inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hx₀_norm, one_pow, mul_one]
    ring
  let C_refl : ℝ := max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4))
  have hC_refl_pos : 0 < C_refl := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  let tol : ℝ := δ₀ / (16 * C_refl)
  let ψm : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y τ ↦
    spaceCutoff n ((4 / ρ) • (y - xm)) * timeCutoff (τ / (ρ / 4) ^ 2)
  let I_refl : ℝ := ∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int,
    fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ
  have hI_refl_int : IntegrableOn (fun τ : ℝ ↦ ∫ y in H_int,
      fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ) (Set.Iio (0 : ℝ)) :=
    integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν₀_neg 1 hxm_H_int 0
  have h_cutoff_int := integrableOn_fractionalHeatIntegrand_of_contDiff hs0 hs1
    hψ_diff hψ_supp xm 0
  have h_tc0 : timeCutoff 0 = 1 := timeCutoff_eq_one (by norm_num)
  have h_far_y_int : ∀ τ ∈ Set.Iio (0 : ℝ), Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ) := by
    intro τ hτ
    have h1 := h_cutoff_int.1 τ hτ
    simp only [sub_self, smul_zero, zero_div, spaceCutoff_zero, h_tc0, mul_one] at h1
    exact h1
  have h_far_t_int : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ) (Set.Iio (0 : ℝ)) := by
    have h1 := h_cutoff_int.2
    simp only [sub_self, smul_zero, zero_div, spaceCutoff_zero, h_tc0, mul_one] at h1
    exact h1
  let H_int_near : Set (EuclideanSpace ℝ (Fin n)) := H_int ∩ Metric.ball xm (r / 2)
  let H_int_far : Set (EuclideanSpace ℝ (Fin n)) := H_int \ Metric.ball xm (r / 2)
  have hH_int_near_meas : MeasurableSet H_int_near :=
    hH_int_meas.inter Metric.isOpen_ball.measurableSet
  have hH_int_far_meas : MeasurableSet H_int_far :=
    hH_int_meas.diff Metric.isOpen_ball.measurableSet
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
      have hexp : -‖xm - y‖ ^ 2 / (4 * (0 - τ)) =
          -(1 / (4 * (0 - τ))) * ‖xm - y‖ ^ 2 := by ring
      rw [hexp]; ring
    rw [heq]; exact (integrable_gaussian_euclidean n ha xm).const_mul _
  have hH_int_far_t_int : IntegrableOn (fun τ : ℝ ↦ ∫ y in H_int_far,
      fractionalHeatKernel n s xm 0 y τ) (Set.Iio (0 : ℝ)) := by
    simpa [H_int_far, H_int, ν₀] using hH_int_far_t_int_raw
  have hH_int_far_int_le : (∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int_far,
      fractionalHeatKernel n s xm 0 y τ) ≤ C_refl * I_refl := by
    simpa [H_int_far, H_int, ν₀, C_refl, I_refl] using hH_int_far_int_le_raw
  have h_y_step : ∀ τ ∈ Set.Iio (0 : ℝ),
      ((7 / 8 : ℝ) * δ₀ - 2 * tol * C_refl) * (∫ y in H_int,
        fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ) -
      (2 * tol) * (∫ y in H_int_far,
        fractionalHeatKernel n s xm 0 y τ) -
      (2 * M) * (∫ y : EuclideanSpace ℝ (Fin n),
        (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ) +
      (if τ ∈ Set.Ioo (-(r / 2) ^ 2) 0 then
        ∫ y in Metric.ball xm (r / 2),
          (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ else 0) ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ := by
    intro τ hτ
    have hK_refl_y := integrableOn_fractionalHeatKernel_reflect s hν₀_neg 1 hxm_H_int hτ
    have hK_ext_y : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        fractionalHeatKernel n s xm 0 y τ) H_ext :=
      (h_gauss_int τ hτ).integrableOn
    have hK_far_y : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        fractionalHeatKernel n s xm 0 y τ) H_int_far :=
      (h_gauss_int τ hτ).integrableOn
    have h_ext_eq : (∫ y in H_ext, fractionalHeatKernel n s xm 0 y τ) =
        ∫ y in H_int, fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ := by
      simpa [H_ext] using (measurePreserving_reflectAcross hν₀_neg 1).setIntegral_image_emb
        (measurableEmbedding_reflectAcross hν₀_neg 1)
        (fun z : EuclideanSpace ℝ (Fin n) ↦ fractionalHeatKernel n s xm 0 z τ) H_int
    by_cases hτ_in : τ ∈ Set.Ioo (-(r / 2) ^ 2) 0
    · simp only [hτ_in, ↓reduceIte]
      have h_ball_disj_Hext : Disjoint (Metric.ball xm (r / 2)) H_ext := by
        rw [Set.disjoint_left]
        intro y hyb ⟨z, hz, hzy⟩
        subst hzy
        have hz_lt : inner ℝ z (-ν₀) < 1 := hz
        have hy_lt : inner ℝ (reflectAcross (-ν₀) 1 z) (-ν₀) < 1 := by
          have hixm : inner ℝ xm (-ν₀) = 1 - r := by linarith [hxm_dist_T]
          rw [Metric.mem_ball, dist_eq_norm] at hyb
          have hcs : inner ℝ (reflectAcross (-ν₀) 1 z - xm) (-ν₀) ≤
              ‖reflectAcross (-ν₀) 1 z - xm‖ := by
            simpa [hν₀_neg] using real_inner_le_norm (reflectAcross (-ν₀) 1 z - xm) (-ν₀)
          rw [inner_sub_left, hixm] at hcs
          linarith
        rw [inner_reflectAcross hν₀_neg] at hy_lt
        linarith
      have hi1 : IntegrableOn (H_ext.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ))
          (Metric.ball xm (r / 2))ᶜ :=
        (hK_ext_y.integrable_indicator hH_ext_meas).integrableOn
      have hi2 : IntegrableOn
          (H_int_far.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ))
          (Metric.ball xm (r / 2))ᶜ :=
        (hK_far_y.integrable_indicator hH_int_far_meas).integrableOn
      have hi3 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
          (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ)
          (Metric.ball xm (r / 2))ᶜ := (h_far_y_int τ hτ).integrableOn
      have h_ext_ind : (∫ y in (Metric.ball xm (r / 2))ᶜ,
            H_ext.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y) =
          ∫ y in H_ext, fractionalHeatKernel n s xm 0 y τ := by
        rw [setIntegral_indicator hH_ext_meas,
          inter_eq_right.mpr h_ball_disj_Hext.symm.subset_compl_right]
      have h_far_ind : (∫ y in (Metric.ball xm (r / 2))ᶜ,
            H_int_far.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y) =
          ∫ y in H_int_far, fractionalHeatKernel n s xm 0 y τ := by
        rw [setIntegral_indicator hH_int_far_meas,
          inter_eq_right.mpr (fun _ hy ↦ ((Set.mem_sdiff _).mp hy).2)]
      have h_far_compl : (∫ y in (Metric.ball xm (r / 2))ᶜ,
            (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ) ≤
          ∫ y : EuclideanSpace ℝ (Fin n),
            (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ := by
        refine setIntegral_le_integral (h_far_y_int τ hτ) (Filter.Eventually.of_forall fun y ↦ ?_)
        have hψ_le_one : ψm y τ ≤ 1 := by
          calc ψm y τ ≤ 1 * 1 :=
                mul_le_mul (spaceCutoff_le_one n _) (timeCutoff_le_one _)
                  (timeCutoff_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        exact mul_nonneg (sub_nonneg.mpr hψ_le_one)
          (fractionalHeatKernel_pos n s xm y hτ).le
      have h_compl_mono : (∫ y in (Metric.ball xm (r / 2))ᶜ,
            (((7 / 8 : ℝ) * δ₀) *
                H_ext.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
              (2 * tol) * H_int_far.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
              (2 * M) * ((1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ))) ≤
          ∫ y in (Metric.ball xm (r / 2))ᶜ,
            (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ := by
        refine setIntegral_mono_on
          (((hi1.const_mul _).sub (hi2.const_mul _)).sub (hi3.const_mul _))
          (h_full_int τ hτ).integrableOn Metric.isOpen_ball.measurableSet.compl fun y hy ↦ ?_
        have h1 : ((7 / 8 : ℝ) * δ₀) *
              H_ext.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
            (2 * tol) * H_int.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
            (2 * M) * ((1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ) ≤
            (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ := by
          simpa [H_ext, H_int, ν₀, C_refl, tol, ψm] using h_ptwise_outside y τ hτ
        have h_ind_eq : H_int_far.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y =
            H_int.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y := by
          by_cases hyi : y ∈ H_int
          · rw [Set.indicator_of_mem ((Set.mem_sdiff y).mpr ⟨hyi, hy⟩), Set.indicator_of_mem hyi]
          · rw [Set.indicator_of_notMem (fun h ↦ hyi ((Set.mem_sdiff y).mp h).1),
              Set.indicator_of_notMem hyi]
        rwa [h_ind_eq]
      have h_compl_sub2 := integral_sub
        ((hi1.const_mul ((7 / 8 : ℝ) * δ₀)).sub (hi2.const_mul (2 * tol)))
        (hi3.const_mul (2 * M))
      have h_compl_sub1 := integral_sub
        (hi1.const_mul ((7 / 8 : ℝ) * δ₀)) (hi2.const_mul (2 * tol))
      simp only [Pi.sub_apply, integral_const_mul,
        h_ext_ind, h_far_ind, h_ext_eq] at h_compl_sub2 h_compl_sub1
      have h_rhs_split : (∫ y : EuclideanSpace ℝ (Fin n),
            (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ) =
          (∫ y in Metric.ball xm (r / 2),
            (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ) +
          (∫ y in (Metric.ball xm (r / 2))ᶜ,
            (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ) :=
        (integral_add_compl Metric.isOpen_ball.measurableSet (h_full_int τ hτ)).symm
      have h_c3 : (2 * M) * ∫ y in (Metric.ball xm (r / 2))ᶜ,
            (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ ≤
          (2 * M) * ∫ y : EuclideanSpace ℝ (Fin n),
            (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ :=
        mul_le_mul_of_nonneg_left h_far_compl (by positivity)
      have h_refl_nonneg : 0 ≤ (2 * tol * C_refl) * ∫ y in H_int,
          fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ :=
        mul_nonneg (by positivity) (setIntegral_nonneg hH_int_meas fun y _ ↦
          (fractionalHeatKernel_pos n s xm _ hτ).le)
      have h_alg : ((7 / 8 : ℝ) * δ₀ - 2 * tol * C_refl) * ∫ y in H_int,
            fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ ≤
          ((7 / 8 : ℝ) * δ₀) * ∫ y in H_int,
            fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ := by nlinarith
      linarith
    · simp only [hτ_in, ↓reduceIte, add_zero]
      have hτ_far : τ ≤ -(r / 2) ^ 2 := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hτ_in
        rcases hτ_in with h1 | h2
        · exact h1
        · linarith [show τ < 0 from hτ]
      have hK_near_y : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
          fractionalHeatKernel n s xm 0 y τ) H_int_near :=
        (h_gauss_int τ hτ).integrableOn
      have h_near_le : (∫ y in H_int_near, fractionalHeatKernel n s xm 0 y τ) ≤
          C_refl * ∫ y in H_int,
            fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ := by
        calc ∫ y in H_int_near, fractionalHeatKernel n s xm 0 y τ
            ≤ ∫ y in H_int_near,
                C_refl * fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ :=
              setIntegral_mono_on hK_near_y ((hK_refl_y.mono_set inter_subset_left).const_mul _)
                hH_int_near_meas fun y hy ↦ by
                  simpa [ν₀, C_refl] using
                    boundary_kernel_dom_ball_far_t hr_pos hx₀_norm hxm_def hy.1 hy.2 hτ_far
          _ = C_refl * ∫ y in H_int_near,
                fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ :=
              integral_const_mul _ _
          _ ≤ C_refl * ∫ y in H_int,
                fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hK_refl_y
                (Filter.Eventually.of_forall fun y ↦
                  (fractionalHeatKernel_pos n s xm _ hτ).le)
                (Filter.Eventually.of_forall fun _ hy ↦ hy.1)) hC_refl_pos.le
      have h_split_Hint : H_int.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) =
          fun y ↦ H_int_near.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y +
            H_int_far.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y := by
        ext y
        by_cases hyi : y ∈ H_int <;> by_cases hyb : y ∈ Metric.ball xm (r / 2)
        · simp [H_int_near, H_int_far, hyi, hyb]
        · simp [H_int_near, H_int_far, hyi, hyb]
        · simp [H_int_near, H_int_far, hyi, hyb]
        · simp [H_int_near, H_int_far, hyi, hyb]
      have hi1 : Integrable (H_ext.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ)) :=
        hK_ext_y.integrable_indicator hH_ext_meas
      have hi2a : Integrable
          (H_int_near.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ)) :=
        hK_near_y.integrable_indicator hH_int_near_meas
      have hi2b : Integrable
          (H_int_far.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ)) :=
        hK_far_y.integrable_indicator hH_int_far_meas
      have h_mono_all := integral_mono (((hi1.const_mul _).sub ((hi2a.add hi2b).const_mul _)).sub
        ((h_far_y_int τ hτ).const_mul _)) (h_full_int τ hτ)
        fun y ↦ by
          have h1 : ((7 / 8 : ℝ) * δ₀) *
                H_ext.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
              (2 * tol) * H_int.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) y -
              (2 * M) * ((1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ) ≤
              (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ := by
            simpa [H_ext, H_int, ν₀, C_refl, tol, ψm] using h_ptwise_outside y τ hτ
          rwa [h_split_Hint] at h1
      have h_int_sub2 := integral_sub
        ((hi1.const_mul ((7 / 8 : ℝ) * δ₀)).sub ((hi2a.add hi2b).const_mul (2 * tol)))
        ((h_far_y_int τ hτ).const_mul (2 * M))
      have h_int_sub1 := integral_sub
        (hi1.const_mul ((7 / 8 : ℝ) * δ₀))
        ((hi2a.add hi2b).const_mul (2 * tol))
      have h_int_add := integral_add hi2a hi2b
      simp only [integral_const_mul, integral_indicator hH_ext_meas,
        integral_indicator hH_int_near_meas, integral_indicator hH_int_far_meas,
        h_ext_eq] at h_int_sub2 h_int_sub1 h_int_add
      have h_c2a : (2 * tol) * ∫ y in H_int_near, fractionalHeatKernel n s xm 0 y τ ≤
          (2 * tol) * (C_refl * ∫ y in H_int,
            fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ) :=
        mul_le_mul_of_nonneg_left h_near_le (by positivity)
      have h_alg : ((7 / 8 : ℝ) * δ₀ - 2 * tol * C_refl) * (∫ y in H_int,
            fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ) =
          ((7 / 8 : ℝ) * δ₀) * (∫ y in H_int,
            fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ) -
          (2 * tol) * (C_refl * ∫ y in H_int,
            fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ) := by ring
      have h_mono_all_sub : (∫ a : EuclideanSpace ℝ (Fin n),
            ((fun x ↦ ((7 / 8 : ℝ) * δ₀) *
                H_ext.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) x) -
              fun x ↦ (2 * tol) *
                ((H_int_near.indicator fun z ↦ fractionalHeatKernel n s xm 0 z τ) +
                  H_int_far.indicator fun z ↦ fractionalHeatKernel n s xm 0 z τ) x) a -
            (2 * M) * ((1 - ψm a τ) * fractionalHeatKernel n s xm 0 a τ)) ≤
          ∫ x : EuclideanSpace ℝ (Fin n),
            (u_lim xm 0 - u_lim x τ) * fractionalHeatKernel n s xm 0 x τ :=
        h_mono_all
      have h_comb_sub : (∫ a : EuclideanSpace ℝ (Fin n),
            ((fun x ↦ ((7 / 8 : ℝ) * δ₀) *
                H_ext.indicator (fun z ↦ fractionalHeatKernel n s xm 0 z τ) x) -
              fun x ↦ (2 * tol) *
                ((H_int_near.indicator fun z ↦ fractionalHeatKernel n s xm 0 z τ) +
                  H_int_far.indicator fun z ↦ fractionalHeatKernel n s xm 0 z τ) x) a) =
          ((7 / 8 : ℝ) * δ₀) * (∫ y in H_int,
            fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ) -
          (2 * tol) * ((∫ z in H_int_near, fractionalHeatKernel n s xm 0 z τ) +
            (∫ z in H_int_far, fractionalHeatKernel n s xm 0 z τ)) := by
        simp only [Pi.sub_apply]
        rw [h_int_sub1]
        simp only [Pi.add_apply]
        rw [h_int_add]
      linarith
  have h_ind_ioo : IntegrableOn (fun τ : ℝ ↦
      (Set.Ioo (-(r / 2) ^ 2) 0).indicator (fun σ : ℝ ↦
        ∫ y in Metric.ball xm (r / 2),
          (u_lim xm 0 - u_lim y σ) * fractionalHeatKernel n s xm 0 y σ) τ)
      (Set.Iio (0 : ℝ)) := by
    have h_on_ioo : IntegrableOn (fun σ : ℝ ↦
        ∫ y in Metric.ball xm (r / 2),
          (u_lim xm 0 - u_lim y σ) * fractionalHeatKernel n s xm 0 y σ)
        (Set.Ioo (-(r / 2) ^ 2) 0) := by
      have h_compl_ioo : IntegrableOn (fun σ : ℝ ↦
          ∫ y in (Metric.ball xm (r / 2))ᶜ,
            (u_lim xm 0 - u_lim y σ) * fractionalHeatKernel n s xm 0 y σ)
          (Set.Ioo (-(r / 2) ^ 2) 0) := by
        refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (2 * M) * C_fb)).mono'
          ?_ ?_
        · classical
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
          have hker_m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
              (u_lim xm 0 - u_lim p.2 p.1) * fractionalHeatKernel n s xm 0 p.2 p.1) := by
            simp_rw [fractionalHeatKernel_def]
            exact ((measurable_const.sub (hu_m.comp (measurable_snd.prodMk measurable_fst))).mul
              ((Real.measurable_exp.comp
                (((measurable_const.sub measurable_snd).norm.pow_const 2).neg.div
                  (measurable_const.mul (measurable_const.sub measurable_fst)))).div
                ((measurable_const.sub measurable_fst).pow_const
                  ((n : ℝ) / 2 + 1 + s))))
          exact (hker_m.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Metric.ball xm (r / 2))ᶜ)).aestronglyMeasurable.restrict
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          rw [Real.norm_eq_abs]
          calc |∫ y in (Metric.ball xm (r / 2))ᶜ,
                  (u_lim xm 0 - u_lim y σ) * fractionalHeatKernel n s xm 0 y σ|
              ≤ ∫ y in (Metric.ball xm (r / 2))ᶜ,
                  (2 * M) * fractionalHeatKernel n s xm 0 y σ := by
                calc _ ≤ ∫ y in (Metric.ball xm (r / 2))ᶜ,
                        |(u_lim xm 0 - u_lim y σ) *
                          fractionalHeatKernel n s xm 0 y σ| := by
                      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                        (fun y : EuclideanSpace ℝ (Fin n) ↦
                          (u_lim xm 0 - u_lim y σ) * fractionalHeatKernel n s xm 0 y σ)
                        (μ := volume.restrict (Metric.ball xm (r / 2))ᶜ)
                  _ ≤ _ := by
                      refine setIntegral_mono_on (h_full_int σ hσ.2).norm.integrableOn
                        ((h_gauss_int σ hσ.2).integrableOn.const_mul _)
                        Metric.isOpen_ball.measurableSet.compl fun y _ ↦ ?_
                      rw [abs_mul, abs_of_pos (fractionalHeatKernel_pos n s xm y hσ.2)]
                      have hdiff : |u_lim xm 0 - u_lim y σ| ≤ 2 * M := by
                        have h1 := hu_bdd xm 0; have h2 := hu_bdd y σ
                        rw [abs_le]; constructor <;> linarith
                      exact mul_le_mul_of_nonneg_right hdiff
                        (fractionalHeatKernel_pos n s xm y hσ.2).le
            _ = (2 * M) * ∫ y in (Metric.ball xm (r / 2))ᶜ,
                  fractionalHeatKernel n s xm 0 y σ := integral_const_mul _ _
            _ ≤ (2 * M) * C_fb :=
              mul_le_mul_of_nonneg_left (h_far_ball_const σ hσ.2) (by positivity)
      have h_full_ioo := h_op_int.mono_set (Set.Ioo_subset_Iio_self (a := -(r / 2) ^ 2))
      refine (h_full_ioo.sub h_compl_ioo).congr_fun (fun σ hσ ↦ ?_) measurableSet_Ioo
      have h_sp := integral_add_compl (Metric.isOpen_ball (x := xm) (ε := r / 2)).measurableSet
        (h_full_int σ hσ.2)
      simp only [Pi.sub_apply]
      linarith
    exact (h_on_ioo.integrable_indicator measurableSet_Ioo).integrableOn
  have h_t_mono := setIntegral_mono_on
    ((((hI_refl_int.const_mul ((7 / 8 : ℝ) * δ₀ - 2 * tol * C_refl)).sub
        (hH_int_far_t_int.const_mul (2 * tol))).sub
      (h_far_t_int.const_mul (2 * M))).add h_ind_ioo)
    h_op_int measurableSet_Iio fun τ hτ ↦ by
      have h1 := h_y_step τ hτ
      simp only [Pi.add_apply, Pi.sub_apply]
      by_cases hτ_in : τ ∈ Set.Ioo (-(r / 2) ^ 2) 0
      · rw [Set.indicator_of_mem hτ_in]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ_in h] at h1
        exact h1
      · rw [Set.indicator_of_notMem hτ_in]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ_in] at h1
        simpa only [add_zero] using h1
  have h_sub1 := (hI_refl_int.const_mul ((7 / 8 : ℝ) * δ₀ - 2 * tol * C_refl)).sub
    (hH_int_far_t_int.const_mul (2 * tol))
  have h_sub2 := h_sub1.sub (h_far_t_int.const_mul (2 * M))
  have h_int_add_eq := integral_add h_sub2 h_ind_ioo
  have h_int_sub2_eq := integral_sub h_sub1 (h_far_t_int.const_mul (2 * M))
  have h_int_sub1_eq := integral_sub
    (hI_refl_int.const_mul ((7 / 8 : ℝ) * δ₀ - 2 * tol * C_refl))
    (hH_int_far_t_int.const_mul (2 * tol))
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Iio_self]
    at h_t_mono h_int_add_eq h_int_sub2_eq h_int_sub1_eq
  have h_t_comb :
      ((7 / 8 : ℝ) * δ₀ - 2 * tol * C_refl) * (∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int,
        fractionalHeatKernel n s xm 0 (reflectAcross (-ν₀) 1 y) τ) -
      (2 * tol) * (∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int_far,
        fractionalHeatKernel n s xm 0 y τ) -
      (2 * M) * (∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
        (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ) +
      (∫ σ in Set.Ioo (-(r / 2) ^ 2) 0, ∫ y in Metric.ball xm (r / 2),
        (u_lim xm 0 - u_lim y σ) * fractionalHeatKernel n s xm 0 y σ) ≤
      ∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
        (u_lim xm 0 - u_lim y τ) * fractionalHeatKernel n s xm 0 y τ := by
    linarith
  have h_mul_C := mul_le_mul_of_nonneg_left h_t_comb hC_pos.le
  rw [fractionalHeatOp_def]
  have h_loc_neg : -C_loc_bound ≤ fractionalHeatConst n s *
      ∫ σ in Set.Ioo (-(r / 2) ^ 2) 0, ∫ y in Metric.ball xm (r / 2),
        (u_lim xm 0 - u_lim y σ) * fractionalHeatKernel n s xm 0 y σ :=
    (abs_le.mp h_local_const).1
  have h_far_neg : -C_far_bound ≤ -((2 * M) * (fractionalHeatConst n s *
      ∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
        (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ)) := by
    have h2 : (2 * M) * (fractionalHeatConst n s *
        ∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
          (1 - ψm y τ) * fractionalHeatKernel n s xm 0 y τ) ≤ C_far_bound := by
      rw [hC_far_def]
      exact mul_le_mul_of_nonneg_left h_far_tail (by positivity : (0 : ℝ) ≤ 2 * M)
    exact neg_le_neg h2
  have h_hint_far_neg : -((2 * tol * C_refl) * (fractionalHeatConst n s * I_refl)) ≤
      -((2 * tol) * (fractionalHeatConst n s * ∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int_far,
        fractionalHeatKernel n s xm 0 y τ)) := by
    have h1 : fractionalHeatConst n s * ∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int_far,
        fractionalHeatKernel n s xm 0 y τ ≤ C_refl * (fractionalHeatConst n s * I_refl) := by
      have h2 := mul_le_mul_of_nonneg_left hH_int_far_int_le hC_pos.le
      dsimp only [I_refl] at h2 ⊢; linarith
    have h2 : (2 * tol) * (fractionalHeatConst n s * ∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int_far,
        fractionalHeatKernel n s xm 0 y τ) ≤
      (2 * tol * C_refl) * (fractionalHeatConst n s * I_refl) := by
      calc (2 * tol) * (fractionalHeatConst n s * ∫ τ in Set.Iio (0 : ℝ), ∫ y in H_int_far,
            fractionalHeatKernel n s xm 0 y τ)
          ≤ (2 * tol) * (C_refl * (fractionalHeatConst n s * I_refl)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * tol * C_refl) * (fractionalHeatConst n s * I_refl) := by ring
    exact neg_le_neg h2
  have h_coeff_ge : (5 / 8 : ℝ) * δ₀ ≤ (7 / 8 : ℝ) * δ₀ - 4 * tol * C_refl := by
    have htol_eq : tol * C_refl = δ₀ / 16 := by
      dsimp only [tol]; field_simp [hC_refl_pos.ne']
    linarith
  have hI_nonneg : 0 ≤ fractionalHeatConst n s * I_refl :=
    mul_nonneg hC_pos.le (setIntegral_nonneg measurableSet_Iio fun τ hτ ↦
      setIntegral_nonneg hH_int_meas fun y _ ↦
        (fractionalHeatKernel_pos n s xm _ hτ).le)
  have h_lead : ((5 / 8 : ℝ) * δ₀) * (fractionalHeatConst n s * I_refl) ≤
      ((7 / 8 : ℝ) * δ₀ - 4 * tol * C_refl) * (fractionalHeatConst n s * I_refl) :=
    mul_le_mul_of_nonneg_right h_coeff_ge hI_nonneg
  dsimp only [I_refl] at h_lead h_mul_C
  linarith

end Papers.arxiv_2306_11554

end

end
