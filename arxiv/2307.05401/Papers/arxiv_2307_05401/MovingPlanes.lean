module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05401.MovingPlanesPerturbation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Moving-Plane Argument and Hyperplane Symmetry

This module formalizes the symmetry dichotomy when the critical moving-plane threshold
`movingPlaneLambdaBar` is positive (Lemma 4.5), and the vanishing of the critical
threshold together with the resulting reflection symmetry across `{x₀ = 0}`
(Lemma 4.6), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_05401.movingPlaneDiff_eq_zero_of_lambdaBar_pos`.
* `Papers.arxiv_2307_05401.movingPlaneLambdaBar_eq_zero`,
  `Papers.arxiv_2307_05401.movingPlane_symm_zero`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* Lemma 4.5:
  `Papers.arxiv_2307_05401.movingPlaneDiff_eq_zero_of_lambdaBar_pos`.
* Lemma 4.6:
  `Papers.arxiv_2307_05401.movingPlaneLambdaBar_eq_zero`,
  `Papers.arxiv_2307_05401.movingPlane_symm_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open Filter MeasureTheory Metric PaperLib Set TauCeti Topology
open scoped InnerProductSpace

/-! ### Section 4: Symmetry Dichotomy When `movingPlaneLambdaBar > 0` (Lemma 4.5) -/

private theorem movingPlaneKernel_pos_of_ne {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {γ lam : ℝ} (hγ : 0 < γ) {x y : EuclideanSpace ℝ (Fin n)} (hx0 : 0 < ‖x‖) (hxy : x ≠ y) :
    0 < movingPlaneKernel m n hn γ lam x y := by
  set N : ℕ := 2 * m - n; have hN : 1 ≤ N := by omega
  have ha0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hden : 0 < ‖x - y‖ ^ N + ‖reflectPlane n hn lam x - y‖ ^ N := by
    have : 0 < ‖x - y‖ ^ N := pow_pos ha0 N; positivity
  have hpoly : 0 < movingPlanePolyTilde m n hn lam x y := by
    rw [movingPlanePolyTilde_apply]
    have h0 : 0 < ‖x - y‖ ^ (2 * (N - 1 - 0)) * ‖reflectPlane n hn lam x - y‖ ^ (2 * 0) := by
      simp only [Nat.sub_zero, mul_zero, pow_zero, mul_one]; exact pow_pos ha0 _
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (f := fun k ↦ ‖x - y‖ ^ (2 * (N - 1 - k)) * ‖reflectPlane n hn lam x - y‖ ^ (2 * k))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr hN))
  rw [movingPlaneKernel_apply]
  have hnum : 0 < ‖x‖ ^ ((2 : ℝ) + n - 2 * m) := Real.rpow_pos_of_pos hx0 _
  positivity

private theorem limit_integral_nonpos_of_seq {m n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {γ lamBar R C₃ : ℝ} (hγ : 0 < γ) (hlamBar : 0 < lamBar) (hC₃ : 0 < C₃)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : Continuous F) (hF_pos : ∀ y, 0 < F y)
    (hF_sum : ∀ lam ∈ Set.Icc 0 lamBar, ∀ y,
      F (reflectPlane n (by omega) lam y) + F y ≤ C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)))
    (hH_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) / (1 + ‖y‖ ^ (2 * m + n : ℕ))) volume)
    {μ' : ℕ → ℝ} {x' : ℕ → EuclideanSpace ℝ (Fin n)} {x_inf : EuclideanSpace ℝ (Fin n)}
    (hμ'_tend : Tendsto μ' atTop (𝓝 lamBar)) (hx_tend : Tendsto x' atTop (𝓝 x_inf))
    (hμ'_gt : ∀ k, lamBar / 2 < μ' k) (hμ'_lt : ∀ k, μ' k < lamBar)
    (hx'_half : ∀ k, x' k ∈ halfSpace n (by omega) (μ' k))
    (hx'_leR : ∀ k, ‖x' k‖ ≤ R) (hx_inf_pos : 0 < ‖x_inf‖)
    (hGk_int : ∀ k, Integrable (fun y ↦ (halfSpace n (by omega) (μ' k)).indicator (fun w ↦
      (w ⟨0, by omega⟩ - μ' k) * movingPlaneKernel m n (by omega) γ (μ' k) (x' k) w *
        (F (reflectPlane n (by omega) (μ' k) w) - F w)) y) volume)
    (hIk_neg : ∀ k, ∫ y, (halfSpace n (by omega) (μ' k)).indicator (fun w ↦
      (w ⟨0, by omega⟩ - μ' k) * movingPlaneKernel m n (by omega) γ (μ' k) (x' k) w *
        (F (reflectPlane n (by omega) (μ' k) w) - F w)) y < 0) :
    let G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun lam z y ↦
      (halfSpace n (by omega) lam).indicator (fun w ↦
        (w ⟨0, by omega⟩ - lam) * movingPlaneKernel m n (by omega) γ lam z w *
          (F (reflectPlane n (by omega) lam w) - F w)) y
    Integrable (G lamBar x_inf) volume ∧ ∫ y, G lamBar x_inf y ≤ 0 := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  set N : ℕ := 2 * m - n
  let H : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 + ‖y‖ ^ N) / (1 + ‖y‖ ^ (2 * m + n : ℕ))
  have hH_nn : ∀ y, 0 ≤ H y := fun y ↦ by dsimp only [H]; positivity
  let G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun lam z y ↦
    (halfSpace n hn1 lam).indicator (fun w ↦
      (w ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam z w *
        (F (reflectPlane n hn1 lam w) - F w)) y
  have hG_meas : ∀ lam z, AEStronglyMeasurable (G lam z) volume := fun lam z ↦
    (((((EuclideanSpace.proj (⟨0, hn1⟩ : Fin n)).continuous.sub continuous_const).measurable.mul
      (measurable_movingPlaneKernel hn1 γ lam z)).aestronglyMeasurable).mul
      (((hF_cont.comp ((continuous_reflectPlane_prod n hn1).comp
        (continuous_const.prodMk continuous_id))).sub hF_cont).aestronglyMeasurable)).indicator
      (measurableSet_halfSpace hn1 lam)
  have hae_tend : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      Tendsto (fun k ↦ G (μ' k) (x' k) y) atTop (𝓝 (G lamBar x_inf y)) := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_hyperplane_eq_zero hn1 lamBar),
      compl_mem_ae_iff.mpr (measure_singleton x_inf)] with y hy_plane hy_ne
    have hne_pt : x_inf ≠ y := fun h ↦ hy_ne h.symm
    rcases lt_or_gt_of_ne (show y ⟨0, hn1⟩ ≠ lamBar from hy_plane) with hlt | hgt
    · have hev : ∀ᶠ k in atTop, G (μ' k) (x' k) y = 0 :=
        (hμ'_tend.eventually (Ioi_mem_nhds hlt)).mono fun k hk ↦
          indicator_of_notMem (by rw [mem_halfSpace_iff, not_lt]; exact hk.le) _
      rw [show G lamBar x_inf y = 0 from
        indicator_of_notMem (by rw [mem_halfSpace_iff, not_lt]; exact hlt.le) _]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ k in atTop, G (μ' k) (x' k) y = (y ⟨0, hn1⟩ - μ' k) *
          movingPlaneKernel m n hn1 γ (μ' k) (x' k) y * (F (reflectPlane n hn1 (μ' k) y) - F y) :=
        (hμ'_tend.eventually (Iio_mem_nhds hgt)).mono fun k hk ↦
          indicator_of_mem (mem_halfSpace_iff.mpr hk) _
      rw [show G lamBar x_inf y = (y ⟨0, hn1⟩ - lamBar) *
          movingPlaneKernel m n hn1 γ lamBar x_inf y * (F (reflectPlane n hn1 lamBar y) - F y) from
        indicator_of_mem (mem_halfSpace_iff.mpr hgt) _]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hP_tend : Tendsto (fun k ↦ movingPlaneKernel m n hn1 γ (μ' k) (x' k) y) atTop
          (𝓝 (movingPlaneKernel m n hn1 γ lamBar x_inf y)) := by
        simp only [movingPlaneKernel_apply, movingPlanePolyTilde_apply]
        have ha_tend : Tendsto (fun k ↦ ‖x' k - y‖) atTop (𝓝 ‖x_inf - y‖) :=
          (hx_tend.sub tendsto_const_nhds).norm
        have hb_tend : Tendsto (fun k ↦ ‖reflectPlane n hn1 (μ' k) (x' k) - y‖) atTop
            (𝓝 ‖reflectPlane n hn1 lamBar x_inf - y‖) :=
          ((((continuous_reflectPlane_prod n hn1).tendsto (lamBar, x_inf)).comp
            (hμ'_tend.prodMk_nhds hx_tend)).sub tendsto_const_nhds).norm
        have hden_pos : 0 < ‖x_inf - y‖ ^ N + ‖reflectPlane n hn1 lamBar x_inf - y‖ ^ N := by
          have : 0 < ‖x_inf - y‖ ^ N := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_pt)) N
          positivity
        have hsum_tend : Tendsto (fun k ↦ ∑ j ∈ Finset.range N,
            ‖x' k - y‖ ^ (2 * (N - 1 - j)) * ‖reflectPlane n hn1 (μ' k) (x' k) - y‖ ^ (2 * j))
            atTop (𝓝 (∑ j ∈ Finset.range N,
              ‖x_inf - y‖ ^ (2 * (N - 1 - j)) *
                ‖reflectPlane n hn1 lamBar x_inf - y‖ ^ (2 * j))) :=
          ((continuous_finsetSum (Finset.range N) fun j _ ↦
            (continuous_fst.pow (2 * (N - 1 - j))).mul (continuous_snd.pow (2 * j))).tendsto
            (‖x_inf - y‖, ‖reflectPlane n hn1 lamBar x_inf - y‖)).comp
            (ha_tend.prodMk_nhds hb_tend)
        exact (tendsto_const_nhds.mul ((hx_tend.norm.rpow_const (Or.inl hx_inf_pos.ne')).div
          ((ha_tend.pow N).add (hb_tend.pow N)) hden_pos.ne')).mul hsum_tend
      have hF_tend : Tendsto (fun k ↦ F (reflectPlane n hn1 (μ' k) y) - F y) atTop
          (𝓝 (F (reflectPlane n hn1 lamBar y) - F y)) :=
        ((hF_cont.tendsto _).comp (((continuous_reflectPlane_prod n hn1).tendsto (lamBar, y)).comp
          (hμ'_tend.prodMk_nhds tendsto_const_nhds))).sub tendsto_const_nhds
      exact ((tendsto_const_nhds.sub hμ'_tend).mul hP_tend).mul hF_tend
  have hgap_cases : N = 1 ∨ 3 ≤ N := by rcases hn_odd with ⟨k, rfl⟩; omega
  rcases hgap_cases with hgap1 | hgap3
  · let K : ℝ := max (R + 1) (‖x_inf‖ + 1)
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hx'_leK : ∀ k, ‖x' k‖ ≤ K := fun k ↦
      (hx'_leR k).trans (by linarith [le_max_left (R + 1) (‖x_inf‖ + 1)])
    have hx_inf_leK : ‖x_inf‖ ≤ K := by linarith [le_max_right (R + 1) (‖x_inf‖ + 1)]
    have hexp_loc : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (-1 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
    let M_loc : ℝ := (K + 1 + lamBar) * (4 * γ * K) * C₃
    let volB1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let C_loc : ℝ := M_loc * (n : ℝ) * volB1 * (2 : ℝ) ^ (n - 1 : ℕ)
    have hloc_bound : ∀ {lam : ℝ} {z : EuclideanSpace ℝ (Fin n)} {r : ℝ},
        lam ∈ Set.Icc 0 lamBar → ‖z‖ ≤ K → r ∈ Set.Ioo 0 1 → ‖z - x_inf‖ < r →
        IntegrableOn (G lam z) (ball x_inf r) volume ∧
          |∫ y in ball x_inf r, G lam z y| ≤ C_loc * r ^ (n - 1 : ℕ) := by
      intro lam z r hlam hzK hr hzx
      have hsub : ball x_inf r ⊆ ball z (2 * r) := fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        rw [show y - z = (y - x_inf) - (z - x_inf) by abel]
        linarith [norm_sub_le (y - x_inf) (z - x_inf)]
      have hdom_ball : IntegrableOn (fun y ↦ M_loc * ‖z - y‖ ^ (-1 : ℝ)) (ball x_inf r) volume :=
        IntegrableOn.mono_set ((TauCeti.integrableOn_norm_sub_rpow_ball hexp_loc z).const_mul M_loc)
          hsub
      have hle_loc : ∀ᵐ y ∂volume.restrict (ball x_inf r),
          ‖G lam z y‖ ≤ M_loc * ‖z - y‖ ^ (-1 : ℝ) := by
        rw [ae_restrict_iff' measurableSet_ball]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z)] with y hy_ne hy_ball
        have hzy : z ≠ y := fun h ↦ hy_ne h.symm
        by_cases hy_half : y ∈ halfSpace n hn1 lam
        · dsimp only [G]
          rw [indicator_of_mem hy_half, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (sub_pos.mpr (mem_halfSpace_iff.mp hy_half)),
            abs_of_nonneg (movingPlaneKernel_nonneg hn1 hγ.le z y)]
          have hy_norm : ‖y‖ ≤ K + 1 := by
            have : ‖y - x_inf‖ < r := mem_ball.mp hy_ball
            linarith [norm_sub_norm_le y x_inf, hr.2]
          have h2 : movingPlaneKernel m n hn1 γ lam z y ≤ 4 * γ * K * ‖z - y‖ ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
            refine (movingPlaneKernel_upper_bound_one_general hn1 hgap1 hγ.le hzy).trans ?_
            rw [div_eq_mul_inv, ← mul_assoc]; gcongr
          have h3 : |F (reflectPlane n hn1 lam y) - F y| ≤ C₃ := (abs_sub _ _).trans (by
            rw [abs_of_pos (hF_pos _), abs_of_pos (hF_pos _)]
            exact (hF_sum lam hlam y).trans
              (div_le_self hC₃.le (by linarith [pow_nonneg (norm_nonneg y) (2 * m + n)])))
          calc (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam z y *
                |F (reflectPlane n hn1 lam y) - F y|
              ≤ (K + 1 + lamBar) * (4 * γ * K * ‖z - y‖ ^ (-1 : ℝ)) * C₃ :=
                mul_le_mul (mul_le_mul (by linarith [coord_zero_le_norm hn1 y, hlam.1]) h2
                  (movingPlaneKernel_nonneg hn1 hγ.le z y) (by positivity)) h3 (abs_nonneg _)
                  (by positivity)
            _ = M_loc * ‖z - y‖ ^ (-1 : ℝ) := by dsimp only [M_loc]; ring
        · dsimp only [G]; rw [indicator_of_notMem hy_half, norm_zero]; positivity
      have hint_loc : IntegrableOn (G lam z) (ball x_inf r) volume :=
        hdom_ball.mono' (hG_meas lam z).restrict hle_loc
      refine ⟨hint_loc, ?_⟩
      have hvol_nn : 0 ≤ volB1 := measureReal_nonneg
      have hn1_cast : (n : ℝ) + -1 = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn1, Nat.cast_one]; ring
      have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + -1 := by
        have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc |∫ y in ball x_inf r, G lam z y|
          = ‖∫ y in ball x_inf r, G lam z y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in ball x_inf r, ‖G lam z y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in ball x_inf r, M_loc * ‖z - y‖ ^ (-1 : ℝ) :=
            integral_mono_ae hint_loc.norm hdom_ball hle_loc
        _ ≤ ∫ y in ball z (2 * r), M_loc * ‖z - y‖ ^ (-1 : ℝ) :=
            setIntegral_mono_set
              ((TauCeti.integrableOn_norm_sub_rpow_ball hexp_loc z).const_mul M_loc)
              (Filter.Eventually.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
        _ = M_loc * ((n : ℝ) * volB1 * ((2 * r) ^ ((n : ℝ) + -1) / ((n : ℝ) + -1))) := by
            rw [integral_const_mul,
              TauCeti.integral_norm_sub_rpow_ball hexp_loc (by linarith [hr.1]) z,
              finrank_euclideanSpace_fin]
        _ ≤ M_loc * ((n : ℝ) * volB1 * (2 * r) ^ (n - 1 : ℕ)) := by
            rw [hn1_cast, Real.rpow_natCast, ← hn1_cast]
            have := div_le_self (pow_nonneg (by linarith [hr.1] : 0 ≤ 2 * r) (n - 1)) hn1_ge1
            gcongr
        _ = C_loc * r ^ (n - 1 : ℕ) := by rw [mul_pow]; dsimp only [C_loc]; ring
    have hout_step : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        IntegrableOn (G lamBar x_inf) (ball x_inf r)ᶜ volume ∧
          ∫ y in (ball x_inf r)ᶜ, G lamBar x_inf y ≤ C_loc * r ^ (n - 1 : ℕ) := fun r hr ↦ by
      have hr0 : 0 < r := hr.1
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx_tend (r / 2) (by linarith)
      let C_out : ℝ := (8 * γ * K / r) * C₃
      have hout_dom : ∀ k ≥ N₀, ∀ y ∈ (ball x_inf r)ᶜ, ‖G (μ' k) (x' k) y‖ ≤ C_out * H y := by
        intro k hk y hy
        by_cases hy_half : y ∈ halfSpace n hn1 (μ' k)
        · dsimp only [G]
          rw [indicator_of_mem hy_half, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (sub_pos.mpr (mem_halfSpace_iff.mp hy_half)),
            abs_of_nonneg (movingPlaneKernel_nonneg hn1 hγ.le (x' k) y)]
          have hy_dist : r ≤ ‖x_inf - y‖ := by
            rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy
          have hdist_ge : r / 2 ≤ ‖x' k - y‖ := by
            have htri := norm_sub_le_norm_sub_add_norm_sub x_inf (x' k) y
            rw [norm_sub_rev x_inf (x' k)] at htri
            have hxk : ‖x' k - x_inf‖ < r / 2 := by
              simpa only [dist_eq_norm] using hN₀ k hk
            linarith
          have hne_ky : x' k ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hdist_ge; linarith
          have hP_le : movingPlaneKernel m n hn1 γ (μ' k) (x' k) y ≤ 8 * γ * K / r :=
            (movingPlaneKernel_upper_bound_one_general hn1 hgap1 hγ.le hne_ky).trans
              (calc 4 * γ * (‖x' k‖ / ‖x' k - y‖) ≤ 4 * γ * (K / (r / 2)) := by
                      gcongr; exact hx'_leK k
                _ = 8 * γ * K / r := by ring)
          have h1 : y ⟨0, hn1⟩ - μ' k ≤ 1 + ‖y‖ ^ N := by
            rw [hgap1, pow_one]; linarith [coord_zero_le_norm hn1 y, hμ'_gt k]
          have h3 : |F (reflectPlane n hn1 (μ' k) y) - F y| ≤
              C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) :=
            (abs_sub _ _).trans (by
              rw [abs_of_pos (hF_pos _), abs_of_pos (hF_pos _)]
              exact hF_sum (μ' k) ⟨by linarith [hμ'_gt k], (hμ'_lt k).le⟩ y)
          calc (y ⟨0, hn1⟩ - μ' k) * movingPlaneKernel m n hn1 γ (μ' k) (x' k) y *
                |F (reflectPlane n hn1 (μ' k) y) - F y|
              ≤ (1 + ‖y‖ ^ N) * (8 * γ * K / r) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) :=
                mul_le_mul (mul_le_mul h1 hP_le (movingPlaneKernel_nonneg hn1 hγ.le (x' k) y)
                  (by positivity)) h3 (abs_nonneg _) (by positivity)
            _ = C_out * H y := by dsimp only [C_out, H]; ring
        · dsimp only [G]; rw [indicator_of_notMem hy_half, norm_zero]; have := hH_nn y; positivity
      have htend_out : Tendsto
          (fun j : ℕ ↦ ∫ y in (ball x_inf r)ᶜ, G (μ' (j + N₀)) (x' (j + N₀)) y)
          atTop (𝓝 (∫ y in (ball x_inf r)ᶜ, G lamBar x_inf y)) := by
        refine tendsto_integral_of_dominated_convergence (fun y ↦ C_out * H y)
          (fun j ↦ (hG_meas _ _).restrict) (hH_int.const_mul C_out).integrableOn
          (fun j ↦ (ae_restrict_iff' measurableSet_ball.compl).mpr
            (Filter.Eventually.of_forall (hout_dom (j + N₀) (Nat.le_add_left N₀ j)))) ?_
        rw [ae_restrict_iff' measurableSet_ball.compl]
        filter_upwards [hae_tend] with y hy _; exact hy.comp (tendsto_add_atTop_nat N₀)
      have hint_out_inf : IntegrableOn (G lamBar x_inf) (ball x_inf r)ᶜ volume := by
        refine (hH_int.const_mul C_out).integrableOn.mono' (hG_meas lamBar x_inf).restrict ?_
        rw [ae_restrict_iff' measurableSet_ball.compl]
        filter_upwards [hae_tend] with y hy hy_compl
        exact le_of_tendsto (hy.norm.comp (tendsto_add_atTop_nat N₀))
          (Filter.Eventually.of_forall fun j ↦ hout_dom (j + N₀) (Nat.le_add_left N₀ j) y hy_compl)
      refine ⟨hint_out_inf, le_of_tendsto htend_out (Filter.Eventually.of_forall fun j ↦ ?_)⟩
      have hloc_j := hloc_bound (lam := μ' (j + N₀)) (z := x' (j + N₀))
        ⟨by linarith [hμ'_gt (j + N₀)], (hμ'_lt (j + N₀)).le⟩ (hx'_leK (j + N₀)) hr
        (lt_trans (by simpa only [dist_eq_norm] using hN₀ (j + N₀) (Nat.le_add_left N₀ j))
          (by linarith))
      have hsplit_j := integral_add_compl (s := ball x_inf r) measurableSet_ball (hGk_int (j + N₀))
      have hIk_j := hIk_neg (j + N₀)
      change (∫ y in ball x_inf r, G (μ' (j + N₀)) (x' (j + N₀)) y) +
          (∫ y in (ball x_inf r)ᶜ, G (μ' (j + N₀)) (x' (j + N₀)) y) =
          ∫ y, G (μ' (j + N₀)) (x' (j + N₀)) y at hsplit_j
      change ∫ y, G (μ' (j + N₀)) (x' (j + N₀)) y < 0 at hIk_j
      linarith [(abs_le.mp hloc_j.2).1]
    have hloc_half := hloc_bound (lam := lamBar) (z := x_inf) (r := 1 / 2)
      ⟨hlamBar.le, le_rfl⟩ hx_inf_leK (by constructor <;> norm_num)
      (by rw [sub_self, norm_zero]; norm_num)
    have hout_half := hout_step (1 / 2) (by constructor <;> norm_num)
    have hint_inf : Integrable (G lamBar x_inf) volume := by
      rw [← integrableOn_univ, ← union_compl_self (ball x_inf (1 / 2))]
      exact hloc_half.1.union hout_half.1
    refine ⟨hint_inf, ?_⟩
    by_contra hpos; push Not at hpos
    have htend_r : Tendsto (fun r : ℝ ↦ 2 * C_loc * r ^ (n - 1 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun r : ℝ ↦ r ^ (n - 1 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : (0 : ℝ) ^ (n - 1 : ℕ) = 0 := zero_pow (by omega)
        have hcont := ((continuous_pow (n - 1)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [h0] at hcont
      simpa only [mul_zero] using hpow.const_mul (2 * C_loc)
    obtain ⟨r, hr_lt, hr_mem⟩ := ((htend_r.eventually (Iio_mem_nhds hpos)).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hloc_r := hloc_bound (lam := lamBar) (z := x_inf) (r := r)
      ⟨hlamBar.le, le_rfl⟩ hx_inf_leK hr_mem (by rw [sub_self, norm_zero]; exact hr_mem.1)
    have hout_r := hout_step r hr_mem
    have hsplit_inf := integral_add_compl (s := ball x_inf r) measurableSet_ball hint_inf
    linarith [(abs_le.mp hloc_r.2).2, hout_r.2]
  · let C_P : ℝ := 4 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ)
    let C_x : ℝ := max 1 ((lamBar / 2) ^ ((2 : ℝ) + n - 2 * m))
    let C_dom : ℝ := 4 * C_P * C_x * C₃
    have hCx_ge1 : 1 ≤ C_x := le_max_left _ _
    have hCx_nn : 0 ≤ C_x := by linarith
    have hnm3 : (n : ℝ) + 3 ≤ 2 * (m : ℝ) := by exact_mod_cast (show n + 3 ≤ 2 * m by omega)
    have hdom_k : ∀ k y, ‖G (μ' k) (x' k) y‖ ≤ C_dom * H y := fun k y ↦ by
      by_cases hy_half : y ∈ halfSpace n hn1 (μ' k)
      · dsimp only [G]
        rw [indicator_of_mem hy_half, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (sub_pos.mpr (mem_halfSpace_iff.mp hy_half)),
          abs_of_nonneg (movingPlaneKernel_nonneg hn1 hγ.le (x' k) y)]
        have hx'_norm_gt : lamBar / 2 < ‖x' k‖ := lt_of_lt_of_le (hμ'_gt k)
          ((mem_halfSpace_iff.mp (hx'_half k)).le.trans (coord_zero_le_norm hn1 _))
        have hker := movingPlaneKernel_upper_bound_ge_three_general hn1 hgap3 hγ.le
          (by linarith [hμ'_gt k]) (mem_halfSpace_iff.mp (hx'_half k)).le
          (lt_trans (by positivity) hx'_norm_gt) y
        have hx_rpow_le : ‖x' k‖ ^ ((2 : ℝ) + n - 2 * m) ≤ C_x :=
          (Real.rpow_le_rpow_of_nonpos (by positivity) hx'_norm_gt.le (by linarith)).trans
            (le_max_right _ _)
        have hker2 : movingPlaneKernel m n hn1 γ (μ' k) (x' k) y ≤
            C_P * C_x * (1 + ‖y‖ ^ (N - 2 : ℕ)) :=
          hker.trans (by
            have h1 : 1 + ‖x' k‖ ^ ((2 : ℝ) + n - 2 * m) * ‖y‖ ^ (N - 2 : ℕ) ≤
                C_x * (1 + ‖y‖ ^ (N - 2 : ℕ)) := by
              nlinarith [pow_nonneg (norm_nonneg y) (N - 2)]
            have hCP_nn : 0 ≤ C_P := by positivity
            calc C_P * (1 + ‖x' k‖ ^ ((2 : ℝ) + n - 2 * m) * ‖y‖ ^ (N - 2 : ℕ))
                ≤ C_P * (C_x * (1 + ‖y‖ ^ (N - 2 : ℕ))) := mul_le_mul_of_nonneg_left h1 hCP_nn
              _ = C_P * C_x * (1 + ‖y‖ ^ (N - 2 : ℕ)) := by ring)
        have hpow_le : ‖y‖ * (1 + ‖y‖ ^ (N - 2 : ℕ)) ≤ 4 * (1 + ‖y‖ ^ N) := by
          by_cases hy1 : ‖y‖ ≤ 1
          · have h1 : ‖y‖ ^ (N - 2 : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg y) hy1
            have h2 : ‖y‖ * (1 + ‖y‖ ^ (N - 2 : ℕ)) ≤ 1 * (1 + 1) :=
              mul_le_mul hy1 (by linarith) (by positivity) zero_le_one
            linarith [pow_nonneg (norm_nonneg y) N]
          · push Not at hy1
            have h1 : ‖y‖ ≤ ‖y‖ ^ N := by
              have hle : ‖y‖ ^ 1 ≤ ‖y‖ ^ N := pow_le_pow_right₀ hy1.le (by omega)
              rwa [pow_one] at hle
            have h2 : ‖y‖ * ‖y‖ ^ (N - 2 : ℕ) ≤ ‖y‖ ^ N := by
              rw [← pow_succ']; exact pow_le_pow_right₀ hy1.le (by omega)
            nlinarith [pow_nonneg (norm_nonneg y) N]
        have h3 : |F (reflectPlane n hn1 (μ' k) y) - F y| ≤
            C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) :=
          (abs_sub _ _).trans (by
            rw [abs_of_pos (hF_pos _), abs_of_pos (hF_pos _)]
            exact hF_sum (μ' k) ⟨by linarith [hμ'_gt k], (hμ'_lt k).le⟩ y)
        calc (y ⟨0, hn1⟩ - μ' k) * movingPlaneKernel m n hn1 γ (μ' k) (x' k) y *
              |F (reflectPlane n hn1 (μ' k) y) - F y|
            ≤ (‖y‖ * (C_P * C_x * (1 + ‖y‖ ^ (N - 2 : ℕ)))) *
                (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) :=
              mul_le_mul (mul_le_mul (by linarith [coord_zero_le_norm hn1 y, hμ'_gt k]) hker2
                (movingPlaneKernel_nonneg hn1 hγ.le (x' k) y) (norm_nonneg y)) h3 (abs_nonneg _)
                (by positivity)
          _ = C_P * C_x * (‖y‖ * (1 + ‖y‖ ^ (N - 2 : ℕ))) *
                (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by ring
          _ ≤ C_P * C_x * (4 * (1 + ‖y‖ ^ N)) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by gcongr
          _ = C_dom * H y := by dsimp only [C_dom, H]; ring
      · dsimp only [G]; rw [indicator_of_notMem hy_half, norm_zero]
        have := hH_nn y; positivity
    have htend_I := tendsto_integral_of_dominated_convergence (fun y ↦ C_dom * H y)
      (fun k ↦ hG_meas (μ' k) (x' k)) (hH_int.const_mul C_dom)
      (fun k ↦ Filter.Eventually.of_forall (hdom_k k)) hae_tend
    refine ⟨(hH_int.const_mul C_dom).mono' (hG_meas lamBar x_inf) ?_,
      le_of_tendsto htend_I (Filter.Eventually.of_forall fun k ↦ (hIk_neg k).le)⟩
    filter_upwards [hae_tend] with y hy
    exact le_of_tendsto hy.norm (Filter.Eventually.of_forall fun k ↦ hdom_k k y)

private theorem movingPlaneDiff_eq_zero_of_lambdaBar_pos_aux {m n : ℕ} (hn_odd : Odd n)
    (hn : 3 ≤ n) (hnm : n < 2 * m) {γ εStar C α₀ ε α : ℝ} (hγ : 0 < γ) (hεStar0 : 0 < εStar)
    (hC : 1 ≤ C) (hα₀_pos : 0 < α₀) (hε0 : 0 ≤ ε) (hεS : ε ≤ εStar)
    (hα : α ∈ Set.Icc α₀ (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u) (hu_cb : IsConformalBounded m n C u)
    (hu_eq : ∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y)
    (hne : ∃ lam₀ > 0, ∀ μ ≥ lam₀, ∀ x ∈ halfSpace n (by omega) μ,
      0 ≤ movingPlaneDiff n (by omega) u μ x)
    (hlamBar_pos : 0 < movingPlaneLambdaBar n (by omega) u)
    (hF_le : ∀ x ∈ halfSpace n (by omega) (movingPlaneLambdaBar n (by omega) u),
      0 ≤ movingPlaneDiff n (by omega) u (movingPlaneLambdaBar n (by omega) u) x →
        gjmsNonlinearRHS m n ε α u x ≤ gjmsNonlinearRHS m n ε α u
          (reflectPlane n (by omega) (movingPlaneLambdaBar n (by omega) u) x))
    (hF_lt : ∀ x ∈ halfSpace n (by omega) (movingPlaneLambdaBar n (by omega) u),
      0 < movingPlaneDiff n (by omega) u (movingPlaneLambdaBar n (by omega) u) x →
        gjmsNonlinearRHS m n ε α u x < gjmsNonlinearRHS m n ε α u
          (reflectPlane n (by omega) (movingPlaneLambdaBar n (by omega) u) x)) :
    ∀ x ∈ halfSpace n (by omega) (movingPlaneLambdaBar n (by omega) u),
      movingPlaneDiff n (by omega) u (movingPlaneLambdaBar n (by omega) u) x = 0 := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  set lamBar : ℝ := movingPlaneLambdaBar n hn1 u
  have hw_nn : ∀ x ∈ halfSpace n hn1 lamBar, 0 ≤ movingPlaneDiff n hn1 u lamBar x :=
    fun x hx ↦ movingPlaneDiff_nonneg_of_ge_lambdaBar hu_cont hne le_rfl hx
  intro x_target hx_target; by_contra hne_zero
  have hw_pos₀ : ∃ x₀ ∈ halfSpace n hn1 lamBar, 0 < movingPlaneDiff n hn1 u lamBar x₀ :=
    ⟨x_target, hx_target, lt_of_le_of_ne (hw_nn x_target hx_target) (Ne.symm hne_zero)⟩
  obtain ⟨R, _, δ, hδ_mem, hpos_out⟩ :=
    exists_radius_delta_movingPlaneDiff_pos_of_mono hn_odd hn hnm hγ hεStar0 hC hα₀_pos hε0 hεS hα
      hu_cont hu_cb hu_eq hlamBar_pos hF_le hF_lt hw_nn hw_pos₀
  choose μ hμ x hx_half hx_neg using fun k : ℕ ↦
    exists_lt_neg_of_lambdaBar_pos hu_cont hlamBar_pos (lt_min hδ_mem.1
      (by positivity : 0 < lamBar / (2 * ((k : ℝ) + 1))))
  have hx_in_ball : ∀ k : ℕ, x k ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun k ↦ by
    have hμ_δ : μ k ∈ Set.Ioo (lamBar - δ) lamBar :=
      ⟨by linarith [(hμ k).1, min_le_left δ (lamBar / (2 * ((k : ℝ) + 1)))], (hμ k).2⟩
    by_contra hnot
    exact not_lt_of_ge (hpos_out (μ k) hμ_δ (x k)
      ⟨hx_half k, fun hb ↦ hnot (ball_subset_closedBall hb)⟩).le (hx_neg k)
  obtain ⟨x_inf, _, φ, hφ_mono, hx_tend⟩ := (isCompact_closedBall 0 R).tendsto_subseq hx_in_ball
  let μ' : ℕ → ℝ := μ ∘ φ; let x' : ℕ → EuclideanSpace ℝ (Fin n) := x ∘ φ
  have hμ_tend : Tendsto μ atTop (𝓝 lamBar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ ↦ lamBar -
        lamBar / (2 * ((k : ℝ) + 1))) (h := fun _ : ℕ ↦ lamBar) ?_ tendsto_const_nhds
      (Filter.Eventually.of_forall fun k ↦
        by linarith [(hμ k).1, min_le_right δ (lamBar / (2 * ((k : ℝ) + 1)))])
      (Filter.Eventually.of_forall fun k ↦ (hμ k).2.le)
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)))
  have hμ'_tend : Tendsto μ' atTop (𝓝 lamBar) := hμ_tend.comp hφ_mono.tendsto_atTop
  have hμ'_gt : ∀ k : ℕ, lamBar / 2 < μ' k := fun k ↦ by
    change lamBar / 2 < μ (φ k)
    have h1 : lamBar / (2 * ((φ k : ℝ) + 1)) ≤ lamBar / 2 :=
      div_le_div_of_nonneg_left hlamBar_pos.le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
    linarith [(hμ (φ k)).1, min_le_right δ (lamBar / (2 * ((φ k : ℝ) + 1)))]
  have hx_inf_pos : 0 < ‖x_inf‖ := lt_of_lt_of_le hlamBar_pos
    ((le_of_tendsto_of_tendsto' hμ'_tend
      (((EuclideanSpace.proj (⟨0, hn1⟩ : Fin n)).continuous.tendsto x_inf).comp hx_tend)
      fun k ↦ (mem_halfSpace_iff.mp (hx_half (φ k))).le).trans (coord_zero_le_norm hn1 x_inf))
  set F := gjmsNonlinearRHS m n ε α u; set N : ℕ := 2 * m - n
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα.1
  have hu_pos : ∀ y, 0 < u y := pos_of_isConformalBounded hC hu_cb
  have hF_cont : Continuous F := continuous_gjmsNonlinearRHS hu_cont hu_pos
  obtain ⟨c₁, hc₁, C₁, hC₁, hF_bounds⟩ :=
    gjmsNonlinearRHS_bounds_of_isConformalBounded (m := m) (n := n) hnm hεStar0.le hC
  have hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ N) * ‖F y‖) volume :=
    integrable_weighted_gjmsNonlinearRHS_of_isConformalBounded hn1 hnm hε0 hα_pos hα.2 hC
      hu_cont.aestronglyMeasurable hu_cb
  have hH_int := integrable_ratio_of_isConformalBounded hn1 hnm hε0 hα_pos hα.2 hC hc₁ hu_cont hu_cb
    fun y ↦ (hF_bounds hε0 hεS hα_pos hα.2 hu_cb y).1
  obtain ⟨C₃, hC₃, hF_sum⟩ := gjmsNonlinearRHS_sum_bound_uniform (m := m) (lamMax := lamBar) hn1
    hC₁ fun y ↦ (hF_bounds hε0 hεS hα_pos hα.2 hu_cb y).2
  have hGk_int : ∀ k, Integrable (fun y ↦ (halfSpace n hn1 (μ' k)).indicator (fun w ↦
      (w ⟨0, hn1⟩ - μ' k) * movingPlaneKernel m n hn1 γ (μ' k) (x' k) w *
        (F (reflectPlane n hn1 (μ' k) w) - F w)) y) volume := fun k ↦ by
    rw [integrable_indicator_iff (measurableSet_halfSpace hn1 (μ' k))]
    exact (integrableOn_movingPlaneKernel_pm hn1 hnm (γ := γ) (-1) hF_cont.aestronglyMeasurable
      hF_int (hx_half (φ k))).congr_fun
      (fun y _ ↦ by dsimp only [μ', x', F, Function.comp_apply]; ring)
      (measurableSet_halfSpace hn1 (μ' k))
  have hIk_neg : ∀ k, ∫ y, (halfSpace n hn1 (μ' k)).indicator (fun w ↦
      (w ⟨0, hn1⟩ - μ' k) * movingPlaneKernel m n hn1 γ (μ' k) (x' k) w *
        (F (reflectPlane n hn1 (μ' k) w) - F w)) y < 0 := fun k ↦ by
    have hx'0 : 0 < ‖x' k‖ := lt_trans (by positivity) (lt_of_lt_of_le (hμ'_gt k)
      ((mem_halfSpace_iff.mp (hx_half (φ k))).le.trans (coord_zero_le_norm hn1 _)))
    rw [integral_indicator (measurableSet_halfSpace hn1 (μ' k))]
    dsimp only [μ', x', F, Function.comp_apply]
    rw [← (movingPlaneDiff_mul_eq_integral hn1 hnm hε0 hu_pos hu_eq hF_int (hx_half (φ k)) hx'0).2]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx'0 _)
      (div_neg_of_neg_of_pos (hx_neg (φ k)) (sub_pos.mpr (mem_halfSpace_iff.mp (hx_half (φ k)))))
  have hlim_le := limit_integral_nonpos_of_seq hn_odd hn hnm hγ hlamBar_pos hC₃ hF_cont
    (fun y ↦ gjmsNonlinearRHS_pos hε0 (hu_pos y)) hF_sum hH_int hμ'_tend hx_tend hμ'_gt
    (fun k ↦ (hμ (φ k)).2) (fun k ↦ hx_half (φ k))
    (fun k ↦ mem_closedBall_zero_iff.mp (hx_in_ball (φ k))) hx_inf_pos hGk_int hIk_neg
  obtain ⟨x₀, hx₀, hw₀⟩ := hw_pos₀
  have hopen_pos : IsOpen {y : EuclideanSpace ℝ (Fin n) |
      y ∈ halfSpace n hn1 lamBar ∧ 0 < movingPlaneDiff n hn1 u lamBar y} := by
    have hcont_w : Continuous (movingPlaneDiff n hn1 u lamBar) := by
      rw [movingPlaneDiff_def]
      exact hu_cont.sub (hu_cont.comp ((continuous_reflectPlane_prod n hn1).comp
        (continuous_const.prodMk continuous_id)))
    exact (isOpen_halfSpace hn1 lamBar).inter (isOpen_lt continuous_const hcont_w)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_pos x₀ ⟨hx₀, hw₀⟩
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if i = ⟨0, hn1⟩ then 1 else 0
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (⟨0, hn1⟩ : Fin n)
        (fun i _ hi ↦ by simp [e₀, hi]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ : ∃ x₁ ∈ ball x₀ r₀, x₁ ≠ x_inf := by
    by_cases h0 : x₀ = x_inf
    · refine ⟨x₀ + (r₀ / 2) • e₀, ?_, fun heq ↦ ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), he₀_norm, mul_one]; linarith
      · rw [h0] at heq
        have h1 : (r₀ / 2) • e₀ = 0 := by simpa using congrArg (· - x_inf) heq
        have h2 := congrArg norm h1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he₀_norm, mul_one,
          norm_zero] at h2
        linarith
    · exact ⟨x₀, mem_ball_self hr₀_pos, h0⟩
  obtain ⟨hx₁_half, hw₁⟩ := hr₀_sub hx₁_mem
  have hI_inf_pos : 0 < ∫ y in halfSpace n hn1 lamBar, (y ⟨0, hn1⟩ - lamBar) *
      movingPlaneKernel m n hn1 γ lamBar x_inf y * (F (reflectPlane n hn1 lamBar y) - F y) := by
    have hint_on := (integrable_indicator_iff (measurableSet_halfSpace hn1 lamBar)).mp hlim_le.1
    refine setIntegral_pos_of_continuous_on_open hn1 (isOpen_halfSpace hn1 lamBar) hint_on
      (fun y hy ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr (mem_halfSpace_iff.mp hy).le)
        (movingPlaneKernel_nonneg hn1 hγ.le x_inf y))
        (sub_nonneg.mpr (hF_le y hy (hw_nn y hy)))) hx₁_half ?_
      (mul_pos (mul_pos (sub_pos.mpr (mem_halfSpace_iff.mp hx₁_half))
        (movingPlaneKernel_pos_of_ne hn1 hnm hγ hx_inf_pos hx₁_ne.symm))
        (sub_pos.mpr (hF_lt x₁ hx₁_half hw₁)))
    have hP_cont : ContinuousAt (fun w ↦ movingPlaneKernel m n hn1 γ lamBar x_inf w) x₁ := by
      simp only [movingPlaneKernel_def, movingPlanePolyTilde_def]
      have hden_pos : 0 < ‖x_inf - x₁‖ ^ N + ‖reflectPlane n hn1 lamBar x_inf - x₁‖ ^ N := by
        have : 0 < ‖x_inf - x₁‖ ^ N := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₁_ne.symm)) N
        positivity
      exact (continuousAt_const.mul (continuousAt_const.div
        ((((continuous_const.sub continuous_id).norm.pow N).add
          ((continuous_const.sub continuous_id).norm.pow N)).continuousAt) hden_pos.ne')).mul
        (continuous_finsetSum _ fun _ _ ↦
          ((continuous_const.sub continuous_id).norm.pow _).mul
            ((continuous_const.sub continuous_id).norm.pow _)).continuousAt
    exact ((((EuclideanSpace.proj (⟨0, hn1⟩ : Fin n)).continuous.sub
      continuous_const).continuousAt.mul hP_cont).mul
      (((hF_cont.comp ((continuous_reflectPlane_prod n hn1).comp
        (continuous_const.prodMk continuous_id))).sub hF_cont).continuousAt))
  have hle0 := hlim_le.2
  rw [integral_indicator (measurableSet_halfSpace hn1 lamBar)] at hle0
  linarith

/-- Symmetry dichotomy (`\label{lem-barlambda>0}`): there exists `ε_star ∈ (0, εStar)` such that
for every `ε ∈ [0, ε_star)`, `α ∈ [α₀, (n + 2m) / (2m - n)]`, and continuous conformally bounded
integral-equation solution `u`, if `0 < movingPlaneLambdaBar n hn u`, then `movingPlaneDiff`
vanishes identically on `halfSpace n hn (movingPlaneLambdaBar n hn u)`. -/
theorem movingPlaneDiff_eq_zero_of_lambdaBar_pos {m n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {γ εStar C α₀ : ℝ} (hγ : 0 < γ) (hεStar0 : 0 < εStar)
    (hεStar1 : εStar < 1) (hC : 1 ≤ C) (hα₀_pos : 0 < α₀)
    (hα₀_le : α₀ ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    ∃ ε_star ∈ Set.Ioo 0 εStar,
      ∀ ε ∈ Set.Ico 0 ε_star,
        ∀ α ∈ Set.Icc α₀ (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)),
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
            Continuous u → IsConformalBounded m n C u →
            (∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y) →
            0 < movingPlaneLambdaBar n (by omega) u →
            ∀ x ∈ halfSpace n (by omega) (movingPlaneLambdaBar n (by omega) u),
              movingPlaneDiff n (by omega) u (movingPlaneLambdaBar n (by omega) u) x = 0 := by
  obtain ⟨lam₀, hlam₀_ge2, hinit⟩ :=
    exists_lambda0_movingPlaneDiff_nonneg hn_odd hn hnm hγ hεStar0 hεStar1 hC
  obtain ⟨ε_star, hε_star, hmono⟩ :=
    exists_epsStar_gjmsNonlinearRHS_le hn hnm hεStar0 hεStar1 hC hα₀_pos hα₀_le
  refine ⟨ε_star, hε_star, fun ε hε α hα u hu_cont hu_cb hu_eq hlamBar_pos ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα.1
  have hne : ∃ lam₁ > 0, ∀ μ ≥ lam₁, ∀ x ∈ halfSpace n (by omega) μ,
      0 ≤ movingPlaneDiff n (by omega) u μ x :=
    ⟨lam₀, by linarith, fun μ hμ x hx ↦
      (hinit ε ⟨hε.1, hε.2.le.trans hε_star.2.le⟩ α ⟨hα_pos, hα.2⟩ u hu_cb hu_eq μ hμ x hx).2⟩
  obtain ⟨hF_le, hF_lt⟩ := hmono ε hε α hα (movingPlaneLambdaBar n (by omega) u) hlamBar_pos u
    hu_cb (pos_of_isConformalBounded hC hu_cb)
  exact movingPlaneDiff_eq_zero_of_lambdaBar_pos_aux hn_odd hn hnm hγ hεStar0 hC hα₀_pos hε.1
    (hε.2.le.trans hε_star.2.le) hα hu_cont hu_cb hu_eq hne hlamBar_pos hF_le hF_lt

/-! ### Section 5: Vanishing of `movingPlaneLambdaBar` and Hyperplane Symmetry -/

private theorem movingPlaneLambdaBar_eq_zero_aux {m n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {γ εStar C α₀ ε α : ℝ} (hγ : 0 < γ) (hεStar0 : 0 < εStar)
    (hC : 1 ≤ C) (hα₀_pos : 0 < α₀) (hε0 : 0 ≤ ε) (hεS : ε ≤ εStar)
    (hα : α ∈ Set.Icc α₀ (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)))
    (hstrict_param : 0 < ε ∨ α < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u) (hu_cb : IsConformalBounded m n C u)
    (hu_eq : ∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y)
    (hne : ∃ lam₀ > 0, ∀ μ ≥ lam₀, ∀ x ∈ halfSpace n (by omega) μ,
      0 ≤ movingPlaneDiff n (by omega) u μ x)
    (hF_mono_all : ∀ lam > 0,
      (∀ x ∈ halfSpace n (by omega) lam, 0 ≤ movingPlaneDiff n (by omega) u lam x →
        gjmsNonlinearRHS m n ε α u x ≤
          gjmsNonlinearRHS m n ε α u (reflectPlane n (by omega) lam x)) ∧
      (∀ x ∈ halfSpace n (by omega) lam, 0 < movingPlaneDiff n (by omega) u lam x →
        gjmsNonlinearRHS m n ε α u x <
          gjmsNonlinearRHS m n ε α u (reflectPlane n (by omega) lam x))) :
    movingPlaneLambdaBar n (by omega) u = 0 := by
  have hn1 : 1 ≤ n := by omega
  set lamBar : ℝ := movingPlaneLambdaBar n hn1 u
  by_contra hne0
  have hlamBar_pos : 0 < lamBar :=
    lt_of_le_of_ne (movingPlaneLambdaBar_nonneg n hn1 u) (Ne.symm hne0)
  obtain ⟨hF_le, hF_lt⟩ := hF_mono_all lamBar hlamBar_pos
  have hw_zero : ∀ x ∈ halfSpace n hn1 lamBar, movingPlaneDiff n hn1 u lamBar x = 0 :=
    movingPlaneDiff_eq_zero_of_lambdaBar_pos_aux hn_odd hn hnm hγ hεStar0 hC hα₀_pos hε0 hεS hα
      hu_cont hu_cb hu_eq hne hlamBar_pos hF_le hF_lt
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα.1
  have hu_pos : ∀ y, 0 < u y := pos_of_isConformalBounded hC hu_cb
  set F := gjmsNonlinearRHS m n ε α u; set N : ℕ := 2 * m - n
  have hF_cont : Continuous F := continuous_gjmsNonlinearRHS hu_cont hu_pos
  have hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ N) * ‖F y‖) volume :=
    integrable_weighted_gjmsNonlinearRHS_of_isConformalBounded hn1 hnm hε0 hα_pos hα.2 hC
      hu_cont.aestronglyMeasurable hu_cb
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ lamBar + 1
  have hx₀ : x₀ ∈ halfSpace n hn1 lamBar := by
    rw [mem_halfSpace_iff]; change lamBar < lamBar + 1; linarith
  have hzero_int : ∫ y in halfSpace n hn1 lamBar,
      (‖reflectPlane n hn1 lamBar x₀ - y‖ ^ N - ‖x₀ - y‖ ^ N) *
        (F (reflectPlane n hn1 lamBar y) - F y) = 0 := by
    have heq := movingPlaneDiff_eq_setIntegral_halfSpace (lam := lamBar) hn1 hε0 hu_pos hu_eq
      hF_int x₀
    rw [hw_zero x₀ hx₀] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hγ.ne'
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (‖reflectPlane n hn1 lamBar x₀ - y‖ ^ N - ‖x₀ - y‖ ^ N) *
      (F (reflectPlane n hn1 lamBar y) - F y)
  have hψ_int : IntegrableOn ψ (halfSpace n hn1 lamBar) volume := by
    have h1 : Integrable (fun y ↦ (‖reflectPlane n hn1 lamBar x₀ - y‖ ^ N - ‖x₀ - y‖ ^ N) * F y)
        volume :=
      ((integrable_norm_sub_pow_mul hF_cont.aestronglyMeasurable hF_int
        (reflectPlane n hn1 lamBar x₀)).sub
        (integrable_norm_sub_pow_mul hF_cont.aestronglyMeasurable hF_int x₀)).congr
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
    have h2 : Integrable (fun y ↦ (‖reflectPlane n hn1 lamBar x₀ - y‖ ^ N - ‖x₀ - y‖ ^ N) *
        F (reflectPlane n hn1 lamBar y)) volume := by
      have hcomp := (((measurePreserving_reflectPlane n hn1 lamBar).integrable_comp_emb
        (measurableEmbedding_reflectPlane n hn1 lamBar)).mpr h1).neg
      refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [Pi.neg_apply, Function.comp_apply]
      rw [norm_reflectPlane_sub_reflectPlane, norm_reflectPlane_sub]; ring
    exact (h2.sub h1).integrableOn.congr_fun
      (fun y _ ↦ by dsimp only [ψ, Pi.sub_apply]; ring) (measurableSet_halfSpace hn1 lamBar)
  have hψ_pos : ∀ y ∈ halfSpace n hn1 lamBar, 0 < ψ y := fun y hy ↦ by
    have hkern_pos : 0 < ‖reflectPlane n hn1 lamBar x₀ - y‖ ^ N - ‖x₀ - y‖ ^ N :=
      sub_pos.mpr (pow_lt_pow_left₀ (norm_sub_lt_norm_reflectPlane_sub hx₀ hy)
        (norm_nonneg _) (by omega))
    have huy_eq : u (reflectPlane n hn1 lamBar y) = u y := by
      have := hw_zero y hy; rw [movingPlaneDiff_apply] at this; linarith
    have hfy_lt :
        stereoConformalFactor y < stereoConformalFactor (reflectPlane n hn1 lamBar y) := by
      rw [stereoConformalFactor_def, stereoConformalFactor_def]
      have hsq : ‖reflectPlane n hn1 lamBar y‖ ^ 2 < ‖y‖ ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
        exact norm_reflectPlane_lt_of_mem_halfSpace hlamBar_pos hy)
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have hfy_pos : 0 < stereoConformalFactor y := stereoConformalFactor_pos y
    have hF_diff_pos : 0 < F (reflectPlane n hn1 lamBar y) - F y := by
      dsimp only [F]; rw [gjmsNonlinearRHS_def, gjmsNonlinearRHS_def, huy_eq]
      have hterm1_nn : 0 ≤ ε * (stereoConformalFactor (reflectPlane n hn1 lamBar y) ^ (2 * m) -
          stereoConformalFactor y ^ (2 * m)) * u y :=
        mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr (pow_le_pow_left₀ hfy_pos.le hfy_lt.le _)))
          (hu_pos y).le
      have hterm2_nn : 0 ≤ (stereoConformalFactor (reflectPlane n hn1 lamBar y) ^ (-cAlpha m n α) -
          stereoConformalFactor y ^ (-cAlpha m n α)) * (u y) ^ (-α) :=
        mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hfy_pos.le hfy_lt.le
          (by linarith [cAlpha_nonpos hnm hα.2]))) (Real.rpow_pos_of_pos (hu_pos y) _).le
      have hsum_pos : 0 < ε * (stereoConformalFactor (reflectPlane n hn1 lamBar y) ^ (2 * m) -
          stereoConformalFactor y ^ (2 * m)) * u y +
          (stereoConformalFactor (reflectPlane n hn1 lamBar y) ^ (-cAlpha m n α) -
            stereoConformalFactor y ^ (-cAlpha m n α)) * (u y) ^ (-α) := by
        rcases hstrict_param with hε_pos | hα_lt
        · have h1 : 0 < ε * (stereoConformalFactor (reflectPlane n hn1 lamBar y) ^ (2 * m) -
              stereoConformalFactor y ^ (2 * m)) * u y :=
            mul_pos (mul_pos hε_pos (sub_pos.mpr
              (pow_lt_pow_left₀ (n := 2 * m) hfy_lt hfy_pos.le (by omega)))) (hu_pos y)
          linarith
        · have h2 : 0 < (stereoConformalFactor (reflectPlane n hn1 lamBar y) ^ (-cAlpha m n α) -
              stereoConformalFactor y ^ (-cAlpha m n α)) * (u y) ^ (-α) :=
            mul_pos (sub_pos.mpr (Real.rpow_lt_rpow hfy_pos.le hfy_lt
              (by linarith [cAlpha_neg hnm hα_lt]))) (Real.rpow_pos_of_pos (hu_pos y) (-α))
          linarith
      linarith
    exact mul_pos hkern_pos hF_diff_pos
  have hψ_cont : Continuous ψ :=
    (((continuous_const.sub continuous_id).norm.pow N).sub
      ((continuous_const.sub continuous_id).norm.pow N)).mul
      ((hF_cont.comp ((continuous_reflectPlane_prod n hn1).comp
        (continuous_const.prodMk continuous_id))).sub hF_cont)
  linarith [setIntegral_pos_of_continuous_on_open hn1 (isOpen_halfSpace hn1 lamBar) hψ_int
    (fun y hy ↦ (hψ_pos y hy).le) hx₀ hψ_cont.continuousAt (hψ_pos x₀ hx₀)]

/-- Vanishing of the critical moving-plane threshold (`\label{lem-barlambda=0}`, first part):
there exists `ε_star ∈ (0, εStar)` such that for every `ε ∈ [0, ε_star)` and
`α ∈ [α₀, (n + 2m) / (2m - n)]` satisfying `0 < ε ∨ α < (n + 2m) / (2m - n)`, every continuous
conformally bounded integral-equation solution `u` has `movingPlaneLambdaBar n hn u = 0`. -/
theorem movingPlaneLambdaBar_eq_zero {m n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {γ εStar C α₀ : ℝ} (hγ : 0 < γ) (hεStar0 : 0 < εStar) (hεStar1 : εStar < 1) (hC : 1 ≤ C)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    ∃ ε_star ∈ Set.Ioo 0 εStar,
      ∀ ε ∈ Set.Ico 0 ε_star,
        ∀ α ∈ Set.Icc α₀ (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)),
          (0 < ε ∨ α < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) →
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
            Continuous u → IsConformalBounded m n C u →
            (∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y) →
            movingPlaneLambdaBar n (by omega) u = 0 := by
  obtain ⟨lam₀, hlam₀_ge2, hinit⟩ :=
    exists_lambda0_movingPlaneDiff_nonneg hn_odd hn hnm hγ hεStar0 hεStar1 hC
  obtain ⟨ε_star, hε_star, hmono⟩ :=
    exists_epsStar_gjmsNonlinearRHS_le hn hnm hεStar0 hεStar1 hC hα₀_pos hα₀_le
  refine ⟨ε_star, hε_star, fun ε hε α hα hstrict u hu_cont hu_cb hu_eq ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα.1
  have hne : ∃ lam₁ > 0, ∀ μ ≥ lam₁, ∀ x ∈ halfSpace n (by omega) μ,
      0 ≤ movingPlaneDiff n (by omega) u μ x :=
    ⟨lam₀, by linarith, fun μ hμ x hx ↦
      (hinit ε ⟨hε.1, hε.2.le.trans hε_star.2.le⟩ α ⟨hα_pos, hα.2⟩ u hu_cb hu_eq μ hμ x hx).2⟩
  exact movingPlaneLambdaBar_eq_zero_aux hn_odd hn hnm hγ hεStar0 hC hα₀_pos hε.1
    (hε.2.le.trans hε_star.2.le) hα hstrict hu_cont hu_cb hu_eq hne
    (fun lam hlam ↦ hmono ε hε α hα lam hlam u hu_cb (pos_of_isConformalBounded hC hu_cb))

/-- Hyperplane reflection symmetry across `{x₀ = 0}` (`\label{lem-barlambda=0}`, second part):
there exists `ε_star ∈ (0, εStar)` such that for every `ε ∈ [0, ε_star)` and
`α ∈ [α₀, (n + 2m) / (2m - n)]` satisfying `0 < ε ∨ α < (n + 2m) / (2m - n)`, every continuous
conformally bounded integral-equation solution `u` is symmetric under `reflectPlane n hn 0`. -/
theorem movingPlane_symm_zero {m n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {γ εStar C α₀ : ℝ} (hγ : 0 < γ) (hεStar0 : 0 < εStar) (hεStar1 : εStar < 1) (hC : 1 ≤ C)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    ∃ ε_star ∈ Set.Ioo 0 εStar,
      ∀ ε ∈ Set.Ico 0 ε_star,
        ∀ α ∈ Set.Icc α₀ (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)),
          (0 < ε ∨ α < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) →
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
            Continuous u → IsConformalBounded m n C u →
            (∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y) →
            ∀ x : EuclideanSpace ℝ (Fin n), u (reflectPlane n (by omega) 0 x) = u x := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨lam₀, hlam₀_ge2, hinit⟩ :=
    exists_lambda0_movingPlaneDiff_nonneg hn_odd hn hnm hγ hεStar0 hεStar1 hC
  obtain ⟨ε_star, hε_star, hlam_eq_zero⟩ :=
    movingPlaneLambdaBar_eq_zero hn_odd hn hnm hγ hεStar0 hεStar1 hC hα₀_pos hα₀_le
  refine ⟨ε_star, hε_star, fun ε hε α hα hstrict u hu_cont hu_cb hu_eq ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα.1
  have hge_pos : ∀ x ∈ halfSpace n hn1 0, u (reflectPlane n hn1 0 x) ≤ u x := fun x hx ↦ by
    have hne : ∃ lam₁ > 0, ∀ μ ≥ lam₁, ∀ y ∈ halfSpace n hn1 μ,
        0 ≤ movingPlaneDiff n hn1 u μ y :=
      ⟨lam₀, by linarith, fun μ hμ y hy ↦
        (hinit ε ⟨hε.1, hε.2.le.trans hε_star.2.le⟩ α ⟨hα_pos, hα.2⟩ u hu_cb hu_eq μ hμ y hy).2⟩
    have h0 := movingPlaneDiff_nonneg_of_ge_lambdaBar hu_cont hne
      (hlam_eq_zero ε hε α hα hstrict u hu_cont hu_cb hu_eq).le hx
    rw [movingPlaneDiff_apply] at h0; linarith
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u (reflectPlane n hn1 0 x)
  have hu'_cont : Continuous u' :=
    hu_cont.comp ((continuous_reflectPlane_prod n hn1).comp (continuous_const.prodMk continuous_id))
  have hcf_refl : ∀ y : EuclideanSpace ℝ (Fin n),
      stereoConformalFactor (reflectPlane n hn1 0 y) = stereoConformalFactor y := fun y ↦ by
    rw [stereoConformalFactor_def, stereoConformalFactor_def, norm_reflectPlane_zero hn1 y]
  have hu'_cb : IsConformalBounded m n C u' := isConformalBounded_iff.mpr fun x ↦ by
    dsimp only [u']; rw [← hcf_refl x]; exact (isConformalBounded_iff.mp hu_cb) _
  have hu'_eq : ∀ x, u' x =
      γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u' y := fun x ↦ by
    dsimp only [u']; rw [hu_eq (reflectPlane n hn1 0 x)]; congr 1
    have hcomp := (measurePreserving_reflectPlane n hn1 0).integral_comp
      (measurableEmbedding_reflectPlane n hn1 0)
      (fun z ↦ ‖reflectPlane n hn1 0 x - z‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u z)
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hF_eq : gjmsNonlinearRHS m n ε α u' y =
        gjmsNonlinearRHS m n ε α u (reflectPlane n hn1 0 y) := by
      rw [gjmsNonlinearRHS_def, gjmsNonlinearRHS_def, hcf_refl y]
    dsimp only; rw [norm_reflectPlane_sub_reflectPlane, hF_eq]
  have hle_pos : ∀ x ∈ halfSpace n hn1 0, u x ≤ u (reflectPlane n hn1 0 x) := fun x hx ↦ by
    have hne' : ∃ lam₁ > 0, ∀ μ ≥ lam₁, ∀ y ∈ halfSpace n hn1 μ,
        0 ≤ movingPlaneDiff n hn1 u' μ y :=
      ⟨lam₀, by linarith, fun μ hμ y hy ↦
        (hinit ε ⟨hε.1, hε.2.le.trans hε_star.2.le⟩ α ⟨hα_pos, hα.2⟩ u' hu'_cb hu'_eq μ hμ y hy).2⟩
    have h0 := movingPlaneDiff_nonneg_of_ge_lambdaBar hu'_cont hne'
      (hlam_eq_zero ε hε α hα hstrict u' hu'_cont hu'_cb hu'_eq).le hx
    rw [movingPlaneDiff_apply] at h0
    dsimp only [u'] at h0; rw [reflectPlane_reflectPlane] at h0; linarith
  intro x
  rcases lt_trichotomy (0 : ℝ) (x ⟨0, hn1⟩) with hpos | heq | hneg
  · exact le_antisymm (hge_pos x (mem_halfSpace_iff.mpr hpos))
      (hle_pos x (mem_halfSpace_iff.mpr hpos))
  · have hfix : reflectPlane n hn1 0 x = x := by
      ext i; by_cases hi : i = ⟨0, hn1⟩
      · subst hi; rw [reflectPlane_apply_zero, ← heq]; ring
      · exact reflectPlane_apply_ne n hn1 0 x hi
    rw [hfix]
  · have hrefl_pos : reflectPlane n hn1 0 x ∈ halfSpace n hn1 0 := by
      rw [mem_halfSpace_iff, reflectPlane_apply_zero]; linarith
    have h := le_antisymm (hge_pos _ hrefl_pos) (hle_pos _ hrefl_pos)
    rw [reflectPlane_reflectPlane] at h; exact h.symm

end Papers.arxiv_2307_05401

end
