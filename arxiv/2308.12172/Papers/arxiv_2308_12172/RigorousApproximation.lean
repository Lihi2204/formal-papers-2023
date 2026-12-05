module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Kozyreff, "Multiple-scale analysis of the simplest large-delay differential equation",
arXiv:2308.12172 (2023), https://arxiv.org/abs/2308.12172v1. Original paper copyright (c) 2023
Gregory Kozyreff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2308_12172.ResidualBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall

/-!
# Grönwall Error Bounds Against Exact DDE Solutions

This module combines the `O(T⁻³)` DDE residual estimates of `ResidualBounds` with the retarded
Grönwall inequality (`TauCeti.le_mul_exp_of_le_add_mul_integral`) to prove that exact global
solutions `ODE.IsGlobalRetardedSol` of `y'(t) + y(t) = r * y(t - T)` stay within `O(T⁻³)` of
the multiple-scale approximation `multiscaleApprox r T Y` on bounded physical time horizons.

## Main declarations

* `Papers.arxiv_2308_12172.multiscaleApprox_error_le_gronwall`: Grönwall comparison against the
  exact global retarded solution `ODE.IsGlobalRetardedSol` sharing the initial history of
  `y_approx := multiscaleApprox r T Y` on `[-T, 0]` for any `r > 0`, proving
  `‖y t - y_approx t‖ ≤ ((C / T³) * (exp((1 + |r|) * t) - 1)) / (1 + |r|)`.
* `Papers.arxiv_2308_12172.multiscaleApprox_error_le_gronwall_r_one`: specialization to `r = 1`,
  giving `‖y t - y_approx t‖ ≤ ((C / T³) * (exp(2 t) - 1)) / 2`.
* `Papers.arxiv_2308_12172.multiscaleApprox_fourierMode_error_r_one`: concrete application to
  every real Fourier diffusion mode `exp(-2 n² π² z) cos(2 n π s)`.

## Source correspondence

* `KozySIREV2023pourArxiv.tex`:
  - eqs. `\label{sol}` and `\label{intro:diffusion}` (lines 131–140):
    `multiscaleApprox_error_le_gronwall`, `multiscaleApprox_error_le_gronwall_r_one`,
    `multiscaleApprox_fourierMode_error_r_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ODE Real Set
open scoped Real

namespace Papers.arxiv_2308_12172

/-- **Grönwall comparison theorem against the exact DDE solution (`r > 0`)**:
on any fixed physical time horizon `t ∈ [0, t_max]` (for any `t_max ≥ 0`, `r > 0`, and `Z ≥ 0`) and
for any exact global solution `y` of `y'(t) + y(t) = r * y(t - T)` (`ODE.IsGlobalRetardedSol`)
sharing the initial history of `y_approx := multiscaleApprox r T Y` on `[-T, 0]`, the
approximation error satisfies
`‖y t - y_approx t‖ ≤ ((C / T³) * (exp((1 + |r|) * t) - 1)) / (1 + |r|)` for all sufficiently
large `T`, proving `|y t - y_approx t| = O(T⁻³)`. -/
theorem multiscaleApprox_error_le_gronwall {r Z t_max : ℝ} (hr : 0 < r) (hZ : 0 ≤ Z)
    (ht_max : 0 ≤ t_max) {Y Ys Yss Yz : ℝ → ℝ → ℝ} (hsol : PeriodicDiffusionSol Z Y Ys Yss Yz) :
    ∃ T₀ > 0, ∃ C ≥ 0, ∀ {T : ℝ}, T₀ ≤ T → ∀ {y : ℝ → ℝ},
      IsGlobalRetardedSol T (simpleDDEField r T) (multiscaleApprox r T Y) y →
      ∀ t ∈ Icc 0 (min t_max (Z * T ^ 3)),
        ‖y t - multiscaleApprox r T Y t‖ ≤
          ((C / T ^ 3) * (Real.exp ((1 + |r|) * t) - 1)) / (1 + |r|) := by
  obtain ⟨T₀, hT₀, C, hC, hres⟩ := multiscaleApprox_residual_bound hr hZ hsol
  set L : ℝ := Real.log r
  set B_fac : ℝ := Real.exp (|L| * ((2 + |1 + L|) * t_max) + L ^ 2 * t_max / 2)
  refine ⟨max T₀ 1, by positivity, B_fac * C, by positivity, fun {T} hT {y} hy t ht ↦ ?_⟩
  have hTT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  have hcont_approx : Continuous (multiscaleApprox r T Y) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_multiscaleApprox hr T hsol.hasFDeriv_Y u).continuousAt
  have hcont_y : ContinuousOn y (Ici (-T)) := hy.continuousOn
  let w : ℝ → ℝ := y - multiscaleApprox r T Y
  let m : ℝ → ℝ := fun s ↦ historySupNorm T (historySegment w s)
  let K : ℝ := 1 + |r|
  have hKpos : 0 < K := by positivity
  let eps : ℝ := (B_fac * C) / T ^ 3
  have heps : 0 ≤ eps := div_nonneg (by positivity) (by positivity)
  have hm_cont : ContinuousOn m (Icc 0 t) :=
    continuousOn_historySupNorm_historySegment hTpos.le
      ((hcont_y.sub hcont_approx.continuousOn).mono Icc_subset_Ici_self)
  let B : ℝ → ℝ := fun s ↦ eps * s + K * ∫ σ in 0..s, m σ
  have hB_cont : ContinuousOn B (Icc 0 t) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le ht.1 ▸ hm_cont.integrableOn_Icc (μ := volume))
    rw [uIcc_of_le ht.1] at hprim
    exact (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hprim)
  have hB_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt B (eps + K * m s) (Ici s) s := fun s hs ↦ by
    have hmem : Icc 0 t ∈ nhdsWithin s (Ioi s) := Icc_mem_nhdsGT_of_mem hs
    have hsub : uIcc 0 s ⊆ Icc 0 t := uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2.le
    have hint : IntervalIntegrable m volume 0 s :=
      (hm_cont.integrableOn_Icc.mono_set hsub).intervalIntegrable
    have hd : HasDerivWithinAt (fun x ↦ ∫ σ in (0 : ℝ)..x, m σ) (m s) (Ici s) s :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hm_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
          (nhdsWithin_le_of_mem hmem))
        ((hm_cont s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem)
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ eps * x) eps (Ici s) s := by
      simpa using (hasDerivWithinAt_id s (Ici s)).const_mul eps
    exact hlin.add (hd.const_mul K)
  have hw0_eq : w 0 = 0 := by
    simp only [w, Pi.sub_apply]
    rw [hy.apply_zero hTpos.le, sub_self]
  have hw_deriv : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt w
        ((simpleDDEField r T (historySegment y s) -
          simpleDDEField r T (historySegment (multiscaleApprox r T Y) s)) -
          (deriv (multiscaleApprox r T Y) s + multiscaleApprox r T Y s -
            r * multiscaleApprox r T Y (s - T)))
        (Ici s) s := fun s hs ↦ by
    have hy_d := (hy.hasDerivWithinAt s hs.1).mono (Ici_subset_Ici.mpr hs.1)
    have ha_at := hasDerivAt_multiscaleApprox hr T hsol.hasFDeriv_Y s
    have ha_d := ha_at.hasDerivWithinAt (s := Ici s)
    have hsub := hy_d.sub ha_d
    refine hsub.congr_deriv ?_
    simp only [simpleDDEField_historySegment, ha_at.deriv]
    ring
  have hw_deriv_bd : ∀ s ∈ Ico 0 t,
      ‖(simpleDDEField r T (historySegment y s) -
        simpleDDEField r T (historySegment (multiscaleApprox r T Y) s)) -
        (deriv (multiscaleApprox r T Y) s + multiscaleApprox r T Y s -
          r * multiscaleApprox r T Y (s - T))‖ ≤ eps + K * m s := fun s hs ↦ by
    have hcont_seg_y : ContinuousOn (historySegment y s) (Icc (-T) 0) :=
      continuousOn_historySegment_of_continuousOn hcont_y fun _ hθ ↦ by
        simp only [mem_Ici]; linarith [hs.1, hθ.1]
    have hcont_seg_a : ContinuousOn (historySegment (multiscaleApprox r T Y) s) (Icc (-T) 0) :=
      (hcont_approx.comp (continuous_const.add continuous_id)).continuousOn
    have hlip := (isRetardedLipschitz_simpleDDEField r hTpos.le).norm_sub_le
      hcont_seg_y hcont_seg_a
    have hs_mem : s ∈ Icc 0 (Z * T ^ 3) := ⟨hs.1, hs.2.le.trans (ht.2.trans (min_le_right _ _))⟩
    have hs_tmax : s ≤ t_max := hs.2.le.trans (ht.2.trans (min_le_left _ _))
    have hres_s := hres hTT₀ hs_mem
    have hfac_bd :
        multiscaleFactor r (strainedFastTime (-1) (1 + Real.log r) T s) (slowTime T s) ≤ B_fac := by
      rw [multiscaleFactor_def, Real.rpow_def_of_pos hr, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsf_abs : |strainedFastTime (-1) (1 + L) T s| ≤ (2 + |1 + L|) * t_max := by
        rw [strainedFastTime_def, abs_mul, abs_div, abs_of_pos hTpos, abs_of_nonneg hs.1]
        have hc1 : |1 + -1 / T + (1 + L) / T ^ 2| ≤ 2 + |1 + L| := by
          have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
          calc |1 + -1 / T + (1 + L) / T ^ 2|
              ≤ |1 + -1 / T| + |(1 + L) / T ^ 2| := abs_add_le _ _
            _ ≤ (1 + 1 / T) + |1 + L| / T ^ 2 := by
                  gcongr
                  · have := abs_add_le (1 : ℝ) (-1 / T)
                    simpa [abs_div, abs_of_pos hTpos] using this
                  · rw [abs_div, abs_of_pos (by positivity : 0 < T ^ 2)]
            _ ≤ (1 + 1 / 1) + |1 + L| / 1 := by gcongr
            _ = 2 + |1 + L| := by norm_num
        have hsT : s / T ≤ t_max := by
          calc s / T ≤ s / 1 := div_le_div_of_nonneg_left hs.1 zero_lt_one hT1
            _ = s := div_one s
            _ ≤ t_max := hs_tmax
        exact mul_le_mul hc1 hsT (div_nonneg hs.1 hTpos.le) (by linarith [abs_nonneg (1 + L)])
      have hz_bd : |slowTime T s| ≤ t_max := by
        rw [slowTime_def, abs_div, abs_of_nonneg hs.1, abs_of_pos (by positivity : 0 < T ^ 3)]
        have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT1
        calc s / T ^ 3 ≤ s / 1 := div_le_div_of_nonneg_left hs.1 zero_lt_one hT3
          _ = s := div_one s
          _ ≤ t_max := hs_tmax
      have h1 : L * strainedFastTime (-1) (1 + L) T s ≤ |L| * ((2 + |1 + L|) * t_max) := by
        calc L * strainedFastTime (-1) (1 + L) T s
            ≤ |L * strainedFastTime (-1) (1 + L) T s| := le_abs_self _
          _ = |L| * |strainedFastTime (-1) (1 + L) T s| := abs_mul _ _
          _ ≤ |L| * ((2 + |1 + L|) * t_max) :=
                mul_le_mul_of_nonneg_left hsf_abs (abs_nonneg L)
      have h2 : -(L ^ 2) * slowTime T s / 2 ≤ L ^ 2 * t_max / 2 := by
        have hsnn : 0 ≤ slowTime T s := div_nonneg hs.1 (by positivity)
        have hL2nn : 0 ≤ L ^ 2 := sq_nonneg L
        have h2_lhs : -(L ^ 2) * slowTime T s / 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL2nn) hsnn) (by norm_num)
        have h2_rhs : 0 ≤ L ^ 2 * t_max / 2 := by positivity
        exact h2_lhs.trans h2_rhs
      exact add_le_add h1 h2
    rw [← historySegment_sub] at hlip
    have hres_bd :
        ‖deriv (multiscaleApprox r T Y) s + multiscaleApprox r T Y s -
          r * multiscaleApprox r T Y (s - T)‖ ≤ eps := by
      rw [Real.norm_eq_abs]
      calc |deriv (multiscaleApprox r T Y) s + multiscaleApprox r T Y s -
              r * multiscaleApprox r T Y (s - T)|
          ≤ multiscaleFactor r (strainedFastTime (-1) (1 + Real.log r) T s) (slowTime T s) *
              (C / T ^ 3) := hres_s
        _ ≤ B_fac * (C / T ^ 3) := mul_le_mul_of_nonneg_right hfac_bd (by positivity)
        _ = eps := by simp only [eps]; ring
    calc ‖(simpleDDEField r T (historySegment y s) -
            simpleDDEField r T (historySegment (multiscaleApprox r T Y) s)) -
            (deriv (multiscaleApprox r T Y) s + multiscaleApprox r T Y s -
              r * multiscaleApprox r T Y (s - T))‖
        ≤ ‖simpleDDEField r T (historySegment y s) -
            simpleDDEField r T (historySegment (multiscaleApprox r T Y) s)‖ +
            ‖deriv (multiscaleApprox r T Y) s + multiscaleApprox r T Y s -
              r * multiscaleApprox r T Y (s - T)‖ := norm_sub_le _ _
      _ ≤ K * m s + eps := add_le_add hlip hres_bd
      _ = eps + K * m s := by ring
  have hw0 : ‖w 0‖ ≤ B 0 := by simp [B, hw0_eq]
  have hw_le : ∀ ⦃u⦄, u ∈ Icc 0 t → ‖w u‖ ≤ B u :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      ((hcont_y.sub hcont_approx.continuousOn).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hTpos.le))))
      hw_deriv hw0 hB_cont hB_deriv hw_deriv_bd
  have hm_le_B : ∀ u ∈ Icc 0 t, m u ≤ B u := fun u hu ↦ by
    refine historySupNorm_le_of_forall_le hTpos.le fun θ hθ ↦ ?_
    change ‖w (u + θ)‖ ≤ B u
    by_cases hut : u + θ ≤ 0
    · have hmem : u + θ ∈ Icc (-T) 0 := ⟨by linarith [hu.1, hθ.1], hut⟩
      have hwu : w (u + θ) = 0 := by
        simp only [w, Pi.sub_apply]
        rw [hy.eqOn hmem, sub_self]
      rw [hwu, norm_zero]
      have hint_nn : 0 ≤ ∫ σ in 0..u, m σ :=
        intervalIntegral.integral_nonneg hu.1 fun _ _ ↦ historySupNorm_nonneg _ _
      dsimp only [B]
      nlinarith [hu.1, heps, hKpos]
    · have hut_pos : 0 ≤ u + θ := (not_le.mp hut).le
      have hut_le : u + θ ≤ u := by linarith [hθ.2]
      have hB_mono : B (u + θ) ≤ B u := by
        have hlin : eps * (u + θ) ≤ eps * u := mul_le_mul_of_nonneg_left hut_le heps
        have hmono : ∫ σ in 0..(u + θ), m σ ≤ ∫ σ in 0..u, m σ :=
          intervalIntegral.integral_mono_interval le_rfl hut_pos hut_le
            (Filter.Eventually.of_forall fun _ ↦ historySupNorm_nonneg _ _)
            (hm_cont.mono (uIcc_of_le hu.1 ▸ Icc_subset_Icc_right hu.2)).intervalIntegrable
        dsimp only [B]
        nlinarith [hKpos]
      exact (hw_le ⟨hut_pos, hut_le.trans hu.2⟩).trans hB_mono
  let φ : ℝ → ℝ := fun s ↦ m s + eps / K
  have hφ_cont : ContinuousOn φ (Icc 0 t) := hm_cont.add continuousOn_const
  have hφ_int : ∀ u ∈ Icc 0 t, φ u ≤ eps / K + K * ∫ σ in 0..u, φ σ := fun u hu ↦ by
    have hint_m : IntervalIntegrable m volume 0 u :=
      (hm_cont.mono (uIcc_of_le hu.1 ▸ Icc_subset_Icc_right hu.2)).intervalIntegrable
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ eps / K) volume 0 u :=
      intervalIntegrable_const
    have hadd : ∫ σ in 0..u, φ σ = (∫ σ in 0..u, m σ) + (eps / K) * u := by
      simp only [φ]
      rw [intervalIntegral.integral_add hint_m hint_c, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_comm]
    have hm_u := hm_le_B u hu
    have hK_mul : K * ((eps / K) * u) = eps * u := by field_simp [hKpos.ne']
    dsimp only [φ, B] at hm_u hadd ⊢
    rw [hadd]
    linarith
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hKpos.le hφ_int t ⟨ht.1, le_rfl⟩
  simp only [sub_zero, φ] at hgr
  have hpt : ‖w t‖ ≤ m t := by
    have hseg_w : ContinuousOn (historySegment w t) (Icc (-T) 0) :=
      continuousOn_historySegment_of_continuousOn
        (hcont_y.sub hcont_approx.continuousOn) fun _ hθ ↦ by
          simp only [mem_Ici]; linarith [ht.1, hθ.1]
    simpa only [historySegment_apply, add_zero] using norm_apply_le_historySupNorm
      hseg_w ⟨neg_nonpos.mpr hTpos.le, le_rfl⟩
  have hfinal : m t ≤ (eps * (Real.exp (K * t) - 1)) / K := by
    rw [le_div_iff₀ hKpos]
    have hgrK := mul_le_mul_of_nonneg_right hgr hKpos.le
    have hK_eps : (eps / K) * K = eps := div_mul_cancel₀ eps hKpos.ne'
    have hK_mul : (eps / K) * Real.exp (K * t) * K = eps * Real.exp (K * t) := by
      field_simp [hKpos.ne']
    linarith
  exact hpt.trans (by simpa only [eps, K] using hfinal)

/-- Specialization of `multiscaleApprox_error_le_gronwall` to `r = 1`:
`‖y t - multiscaleApprox 1 T Y t‖ ≤ ((C / T³) * (exp(2 t) - 1)) / 2` on
`[0, min t_max (Z * T³)]`. -/
theorem multiscaleApprox_error_le_gronwall_r_one {Z t_max : ℝ} (hZ : 0 ≤ Z) (ht_max : 0 ≤ t_max)
    {Y Ys Yss Yz : ℝ → ℝ → ℝ} (hsol : PeriodicDiffusionSol Z Y Ys Yss Yz) :
    ∃ T₀ > 0, ∃ C ≥ 0, ∀ {T : ℝ}, T₀ ≤ T → ∀ {y : ℝ → ℝ},
      IsGlobalRetardedSol T (simpleDDEField 1 T) (multiscaleApprox 1 T Y) y →
      ∀ t ∈ Icc 0 (min t_max (Z * T ^ 3)),
        ‖y t - multiscaleApprox 1 T Y t‖ ≤
          ((C / T ^ 3) * (Real.exp (2 * t) - 1)) / 2 := by
  obtain ⟨T₀, hT₀, C, hC, hgr⟩ := multiscaleApprox_error_le_gronwall zero_lt_one hZ ht_max hsol
  refine ⟨T₀, hT₀, C, hC, fun {T} hT {y} hy t ht ↦ ?_⟩
  have h := hgr hT hy t ht
  norm_num at h
  exact h

/-- Concrete intended-domain corollary: for every integer mode `n : ℤ` and diffusive horizon
`Z ≥ 0`, the Fourier diffusion mode `exp(-2 n² π² z) cos(2 n π s)` yields an exact global DDE
solution `y` from `multiscaleApprox 1 T Y` on `[-T, 0]` whose error on `[0, min t_max (Z * T³)]`
is `O(T⁻³)`. -/
theorem multiscaleApprox_fourierMode_error_r_one (n : ℤ) {Z t_max : ℝ} (hZ : 0 ≤ Z)
    (ht_max : 0 ≤ t_max) :
    let Λ : ℝ := 2 * n * π
    let Y : ℝ → ℝ → ℝ := fun s z ↦ Real.exp (-(Λ ^ 2 / 2) * z) * Real.cos (Λ * s)
    ∃ T₀ > 0, ∃ C ≥ 0, ∀ {T : ℝ}, T₀ ≤ T →
      ∃ y : ℝ → ℝ, IsGlobalRetardedSol T (simpleDDEField 1 T) (multiscaleApprox 1 T Y) y ∧
        ∀ t ∈ Icc 0 (min t_max (Z * T ^ 3)),
          ‖y t - multiscaleApprox 1 T Y t‖ ≤ ((C / T ^ 3) * (Real.exp (2 * t) - 1)) / 2 := by
  intro Λ Y
  have hsol := periodicDiffusionSol_fourierMode n Z
  obtain ⟨T₀, hT₀, C, hC, hgr⟩ := multiscaleApprox_error_le_gronwall_r_one hZ ht_max hsol
  refine ⟨T₀, hT₀, C, hC, fun {T} hT ↦ ?_⟩
  have hTpos : 0 < T := by linarith
  have hcont : ContinuousOn (multiscaleApprox 1 T Y) (Icc (-T) 0) :=
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_multiscaleApprox zero_lt_one T hsol.hasFDeriv_Y u).continuousAt).continuousOn
  obtain ⟨y, hy⟩ := exists_isGlobalRetardedSol_simpleDDE 1 hTpos.le hcont
  exact ⟨y, hy, fun t ht ↦ hgr hT hy t ht⟩

end Papers.arxiv_2308_12172
