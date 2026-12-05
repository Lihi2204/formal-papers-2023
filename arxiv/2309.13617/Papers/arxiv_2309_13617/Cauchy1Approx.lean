module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy1Error

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Problem 1 Approximation Error Convergence and Landweber Smoothing (`arXiv:2309.13617v1`)

Formalizes the approximation error bound (`fracCauchy.tex:416–420`), `α ↗ 1` convergence via
Dominated Convergence (`fracCauchy.tex:421–424`), the diagonal Landweber smoothing operator
(`eqn:LW`, `eqn:Asmoothing`), and standing-hypothesis non-vacuity.

All declarations live in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section` and use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Set
open scoped InnerProductSpace Real Topology

section ApproxHelpers

private lemma aestronglyMeasurable_uPlus_norm {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (q lbar : ℝ) {uPlus : ℝ → H} {uPlus0 : H}
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y)) :
    AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) q (uPlus y))
      (volume.restrict (Ioo 0 lbar)) := by
  let S : Set ι := Function.support fun j ↦ b.repr uPlus0 j
  let term : ι → ℝ → ℝ := fun j y ↦ (lam j) ^ q * (b.repr uPlus0 j * Real.exp (√(lam j) * y)) ^ 2
  refine (aestronglyMeasurable_sqrt_tsum_of_countable measurableSet_Ioo (S := S)
    (countable_support_repr b uPlus0) (term := term)
    (fun j _ ↦ Continuous.continuousOn (by fun_prop))
    fun y _ j hj ↦ by
      have h0 : b.repr uPlus0 j = 0 := by simpa [S, Function.mem_support] using hj
      dsimp only [term]; rw [h0]; norm_num).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [← Real.sqrt_sq (b.hilbertScaleNorm_nonneg _ _ _), hilbertScaleNorm_eigSqrt_sq b hlam]
  exact congrArg Real.sqrt (tsum_congr fun j ↦ by rw [huP y hy j])

private lemma integrableOn_uPlus_lo {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ j, c ≤ lam j) (σ lbar p : ℝ) {uPlus : ℝ → H} {uPlus0 : H}
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j, b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y))
    (huPlus_mem : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y))
    (huPlus_int : IntegrableOn
      (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y)) ^ 2) (Ioo 0 lbar)) :
    (∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) (σ + 1 / p) (uPlus y)) ∧
      AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) (σ + 1 / p) (uPlus y))
        (volume.restrict (Ioo 0 lbar)) ∧
      IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 / p) (uPlus y)) ^ 2)
        (Ioo 0 lbar) := by
  have heig_pos : 0 < √c := Real.sqrt_pos.mpr hc
  have heig_low : ∀ j, √c ≤ eigSqrt lam j := fun j ↦ by
    rw [eigSqrt_apply]; exact Real.sqrt_le_sqrt (hlow j)
  have hm_lo : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) (σ + 1 / p) (uPlus y) :=
    fun y hy ↦ (huPlus_mem y hy).mono heig_pos heig_low (by linarith)
  have haes_lo := aestronglyMeasurable_uPlus_norm b hlam (σ + 1 / p) lbar huP
  have hint_lo : IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 / p)
      (uPlus y)) ^ 2) (Ioo 0 lbar) := by
    refine (huPlus_int.const_mul ((√c ^ (-1 : ℝ)) ^ 2)).mono' (haes_lo.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd := b.hilbertScaleNorm_le_mul_of_le heig_pos heig_low
      (by linarith : σ + 1 / p ≤ σ + 1 + 1 / p) (huPlus_mem y hy)
    rw [show (σ + 1 / p) - (σ + 1 + 1 / p) = -1 by ring] at hbd
    exact ((sq_le_sq₀ (b.hilbertScaleNorm_nonneg _ _ _) (mul_nonneg (Real.rpow_nonneg heig_pos.le _)
      (b.hilbertScaleNorm_nonneg _ _ _))).mpr hbd).trans_eq (by ring)
  exact ⟨hm_lo, haes_lo, hint_lo⟩

private lemma approxError_rate_setup {lbar p : ℝ} (hl : 0 < lbar) (hp1 : 1 ≤ p) :
    let α₀ : ℝ := max (1 / 2) (1 - 1 / (2 * p))
    α₀ ∈ Ioo (0 : ℝ) 1 ∧ ∃ C > 0, ∀ ⦃α llam : ℝ⦄, α ∈ Ico α₀ 1 → 0 < llam →
      (∀ y ∈ Icc 0 lbar, |mlExpDiff α llam y| ≤ C * llam ^ (1 / p) * (1 - α)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let α₀ : ℝ := max (1 / 2) (1 - 1 / (2 * p))
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hα₀_lt1 : α₀ < 1 := max_lt (by norm_num) (by linarith [show 0 < 1 / (2 * p) by positivity])
  have hp_lt : p < 1 / (1 - α₀) := (lt_div_iff₀ (sub_pos.mpr hα₀_lt1)).mpr <| by
    calc p * (1 - α₀) ≤ p * (1 / (2 * p)) := mul_le_mul_of_nonneg_left
          (by linarith [le_max_right (1 / 2 : ℝ) (1 - 1 / (2 * p))]) hp_pos.le
      _ = 1 / 2 := by field_simp [hp_pos.ne']
      _ < 1 := by norm_num
  obtain ⟨C, hC_pos, hC⟩ := rateE_estimates hα₀_pos hα₀_lt1 hp1 hp_lt hl le_rfl
  exact ⟨⟨hα₀_pos, hα₀_lt1⟩, C, hC_pos, fun _ _ hα hl ↦ (hC hα hl).1⟩

private lemma approxError_mode_ratio_sq_le {α lbar llam p C Ml : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < lbar) (hllam : 0 < llam) (hC : 0 ≤ C)
    (hl_bd : lbar ^ α ≤ Ml) (hGam : (1 - α) * Real.Gamma (1 - α) ≤ 2) {y : ℝ} (hy : y ∈ Ioo 0 lbar)
    (hrE : |mlExpDiff α √llam y| ≤ C * (√llam) ^ (1 / p) * (1 - α)) :
    (1 / (Real.mittagLefflerOne α (-√llam * y ^ α)) ^ 2) * |mlExpDiff α √llam y| ^ 2 ≤
      2 * C ^ 2 * llam ^ (1 / p) + 2 * (2 * C * Ml) ^ 2 * llam ^ (1 + 1 / p) := by
  have hpos := mlOne_neg_pos hα0 hα1 (Real.sqrt_nonneg llam) hy.1.le
  have hrp_nn : 0 ≤ (√llam) ^ (1 / p) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hmul : |mlExpDiff α √llam y| / Real.mittagLefflerOne α (-√llam * y ^ α) ≤
      (C * (√llam) ^ (1 / p) * (1 - α)) * (1 + Real.Gamma (1 - α) * lbar ^ α * √llam) := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul hrE (mlf_stability_est_mode (lam_j := llam) hα0 hα1 hy.1.le hy.2.le)
      (by positivity) (mul_nonneg (mul_nonneg hC hrp_nn) (by linarith))
  have hsqrt_pow : (√llam) ^ (1 + 1 / p) = (√llam) ^ (1 / p) * √llam := by
    rw [Real.rpow_add (Real.sqrt_pos.mpr hllam), Real.rpow_one, mul_comm]
  have h2 : C * (√llam) ^ (1 / p) * (1 - α) * (Real.Gamma (1 - α) * lbar ^ α * √llam) ≤
      2 * C * Ml * ((√llam) ^ (1 / p) * √llam) := by
    calc _ = ((1 - α) * Real.Gamma (1 - α)) * lbar ^ α * (C * ((√llam) ^ (1 / p) * √llam)) := by
            ring
      _ ≤ 2 * Ml * (C * ((√llam) ^ (1 / p) * √llam)) :=
          mul_le_mul (mul_le_mul hGam hl_bd (Real.rpow_nonneg hl.le _) (by positivity)) le_rfl
            (mul_nonneg hC (mul_nonneg hrp_nn (Real.sqrt_nonneg _)))
            (mul_nonneg (by norm_num) ((Real.rpow_nonneg hl.le _).trans hl_bd))
      _ = _ := by ring
  have hratio : |mlExpDiff α √llam y| / Real.mittagLefflerOne α (-√llam * y ^ α) ≤
      C * (√llam) ^ (1 / p) + 2 * C * Ml * (√llam) ^ (1 + 1 / p) := by
    have h1 : C * (√llam) ^ (1 / p) * (1 - α) ≤ C * (√llam) ^ (1 / p) :=
      mul_le_of_le_one_right (mul_nonneg hC hrp_nn) (by linarith)
    rw [hsqrt_pow]; linarith
  have hp_sq : ∀ q : ℝ, ((√llam) ^ q) ^ 2 = llam ^ q := fun q ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hllam.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hllam.le, Nat.cast_ofNat]; congr 1; ring
  have hMl_nn : 0 ≤ Ml := (Real.rpow_nonneg hl.le _).trans hl_bd
  have hsq1 := (sq_le_sq₀ (div_nonneg (abs_nonneg _) hpos.le)
    (add_nonneg (mul_nonneg hC hrp_nn) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC)
      hMl_nn) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)))).mpr hratio
  have hsq2 : (C * (√llam) ^ (1 / p) + 2 * C * Ml * (√llam) ^ (1 + 1 / p)) ^ 2 ≤
      2 * (C * (√llam) ^ (1 / p)) ^ 2 + 2 * (2 * C * Ml * (√llam) ^ (1 + 1 / p)) ^ 2 := by
    nlinarith [sq_nonneg (C * (√llam) ^ (1 / p) - 2 * C * Ml * (√llam) ^ (1 + 1 / p))]
  calc (1 / (Real.mittagLefflerOne α (-√llam * y ^ α)) ^ 2) * |mlExpDiff α √llam y| ^ 2
      = (|mlExpDiff α √llam y| / Real.mittagLefflerOne α (-√llam * y ^ α)) ^ 2 := by ring
    _ ≤ 2 * (C * (√llam) ^ (1 / p)) ^ 2 + 2 * (2 * C * Ml * (√llam) ^ (1 + 1 / p)) ^ 2 :=
        hsq1.trans hsq2
    _ = 2 * C ^ 2 * llam ^ (1 / p) + 2 * (2 * C * Ml) ^ 2 * llam ^ (1 + 1 / p) := by
        rw [mul_pow, hp_sq (1 / p), mul_pow, hp_sq (1 + 1 / p)]; ring

end ApproxHelpers

/-- **Approximation error estimate (`fracCauchy.tex:416–420`):** under
`u_+^† ∈ L^2(0, \bar l; H^{σ + 1 + 1/p})`, `‖u - u^{(α)}‖_{L^2(0, \bar l; H^σ)}` is controlled by
`(1 - α) ‖u_+^†‖_{L^2(H^{σ + 1/p})} + \bar l^α (1 - α) Γ(1 - α) ‖u_+^†‖_{L^2(H^{σ + 1 + 1/p})}`.
-/
theorem approxError_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ j, c ≤ lam j) (σ lbar p : ℝ) (hl : 0 < lbar) (hp1 : 1 ≤ p)
    (u uPlus : ℝ → H) (uPlus0 uMinus0 : H)
    (huPlus0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y))
    (huPlus_mem : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y))
    (huPlus_int : IntegrableOn
      (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y)) ^ 2) (Ioo 0 lbar)) :
    ∃ α₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 →
      (∀ y ∈ Ioo 0 lbar,
        b.MemHilbertScale (eigSqrt lam) σ (u y - facLapTraj b lam α uPlus0 uMinus0 y)) ∧
      AEStronglyMeasurable (fun y ↦ b.hilbertScaleNorm (eigSqrt lam) σ
        (u y - facLapTraj b lam α uPlus0 uMinus0 y)) (volume.restrict (Ioo 0 lbar)) ∧
      IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) σ
        (u y - facLapTraj b lam α uPlus0 uMinus0 y)) ^ 2) (Ioo 0 lbar) ∧
      cylinderScaleNorm b lam σ lbar (fun y ↦ u y - facLapTraj b lam α uPlus0 uMinus0 y) ≤
        C * ((1 - α) * cylinderScaleNorm b lam (σ + 1 / p) lbar uPlus +
          lbar ^ α * (1 - α) * Real.Gamma (1 - α) *
            cylinderScaleNorm b lam (σ + 1 + 1 / p) lbar uPlus) := by
  obtain ⟨⟨hα₀_pos, hα₀_lt1⟩, C, hC_pos, hC⟩ := approxError_rate_setup hl hp1
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ (hlam j).le
  obtain ⟨hm_lo, haes_lo, hint_lo⟩ :=
    integrableOn_uPlus_lo b hlam_nn hc hlow σ lbar p huP huPlus_mem huPlus_int
  have haes_hi := aestronglyMeasurable_uPlus_norm b hlam_nn (σ + 1 + 1 / p) lbar huP
  refine ⟨_, ⟨hα₀_pos, hα₀_lt1⟩, C, hC_pos, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := hα₀_pos.trans_le hα.1
  let c₁ : ℝ := C * (1 - α)
  let c₂ : ℝ := C * lbar ^ α * (1 - α) * Real.Gamma (1 - α)
  have hc₁ : 0 ≤ c₁ := mul_nonneg hC_pos.le (sub_nonneg.mpr hα.2.le)
  have hc₂ : 0 ≤ c₂ := mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le
    (Real.rpow_nonneg hl.le _)) (sub_nonneg.mpr hα.2.le))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)).le
  have hpt : ∀ y ∈ Ioo 0 lbar,
      b.MemHilbertScale (eigSqrt lam) σ (u y - facLapTraj b lam α uPlus0 uMinus0 y) ∧
      b.hilbertScaleNorm (eigSqrt lam) σ (u y - facLapTraj b lam α uPlus0 uMinus0 y) ≤
        c₁ * b.hilbertScaleNorm (eigSqrt lam) (σ + 1 / p) (uPlus y) +
          c₂ * b.hilbertScaleNorm (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y) := fun y hy ↦
    hilbertScaleNorm_le_add_of_repr_le b hlam_nn hc₁ hc₂ (hm_lo y hy) (huPlus_mem y hy)
      (z := u y - facLapTraj b lam α uPlus0 uMinus0 y) fun j ↦ by
        rw [u_sub_facLapTraj_exact_mode_eq b hlam_nn hα0 hα.2 huPlus0 hu huP hy j, abs_mul,
          abs_div, abs_of_pos (mlOne_neg_pos hα0 hα.2 (Real.sqrt_nonneg (lam j)) hy.1.le)]
        have hprod : |mlExpDiff α √(lam j) y| / Real.mittagLefflerOne α (-√(lam j) * y ^ α) ≤
            (C * (√(lam j)) ^ (1 / p) * (1 - α)) *
              (1 + Real.Gamma (1 - α) * lbar ^ α * √(lam j)) := by
          rw [div_eq_mul_inv, ← one_div]
          exact mul_le_mul (hC hα (Real.sqrt_pos.mpr (hlam j)) y (Ioo_subset_Icc_self hy))
            (mlf_stability_est_mode (lam_j := lam j) hα0 hα.2 hy.1.le hy.2.le)
            (one_div_nonneg.mpr (mlOne_neg_pos hα0 hα.2 (Real.sqrt_nonneg _) hy.1.le).le)
            (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
              (sub_nonneg.mpr hα.2.le))
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (abs_nonneg _))
          (Real.rpow_nonneg (hlam_nn j) _)).trans_eq ?_
        rw [← rpow_half_mul_sqrt_rpow (hlam j),
          show (σ + 1 + 1 / p) / 2 = (σ + 1 / p) / 2 + 1 / 2 by ring,
          Real.rpow_add (hlam j), ← Real.sqrt_eq_rpow, ← rpow_half_mul_sqrt_rpow (hlam j)]
        dsimp only [c₁, c₂]; ring
  have haes_h := aestronglyMeasurable_u_sub_facLapTraj b hlam_nn σ lbar α hα0 hα.2 u uPlus
    uPlus0 uPlus0 uMinus0 huPlus0 hu huP
  have hsq := sqrt_integral_sq_mono_add_le measurableSet_Ioo
    (fun _ _ ↦ b.hilbertScaleNorm_nonneg _ _ _)
    (fun _ _ ↦ mul_nonneg hc₁ (b.hilbertScaleNorm_nonneg _ _ _))
    (fun _ _ ↦ mul_nonneg hc₂ (b.hilbertScaleNorm_nonneg _ _ _))
    (fun y hy ↦ (hpt y hy).2) haes_h (haes_lo.const_mul c₁) (haes_hi.const_mul c₂)
    (IntegrableOn.congr_fun (hint_lo.const_mul (c₁ ^ 2)) (fun y _ ↦ by ring) measurableSet_Ioo)
    (IntegrableOn.congr_fun (huPlus_int.const_mul (c₂ ^ 2)) (fun y _ ↦ by ring) measurableSet_Ioo)
  have hnorm_scale : ∀ (q k : ℝ), 0 ≤ k →
      √(∫ y in Ioo 0 lbar, (k * b.hilbertScaleNorm (eigSqrt lam) q (uPlus y)) ^ 2) =
        k * cylinderScaleNorm b lam q lbar uPlus := fun q k hk ↦ by
    rw [show (fun y ↦ (k * b.hilbertScaleNorm (eigSqrt lam) q (uPlus y)) ^ 2) =
          fun y ↦ k ^ 2 * (b.hilbertScaleNorm (eigSqrt lam) q (uPlus y)) ^ 2 by ext y; ring,
      integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk,
      cylinderScaleNorm_def, cylinderScaleNormSq_def]
  refine ⟨fun y hy ↦ (hpt y hy).1, haes_h, hsq.1, ?_⟩
  rw [cylinderScaleNorm_def, cylinderScaleNormSq_def]
  exact hsq.2.trans_eq (by
    rw [hnorm_scale _ _ hc₁, hnorm_scale _ _ hc₂]; dsimp only [c₁, c₂]; ring)

/-- Limit `(1 - α) * Γ(1 - α) → 1` as `α ↗ 1`. -/
theorem tendsto_one_sub_mul_Gamma_nhdsLT_one :
    Tendsto (fun α : ℝ ↦ (1 - α) * Real.Gamma (1 - α)) (𝓝[<] 1) (𝓝 1) := by
  have hc : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hsub : Tendsto (fun α : ℝ ↦ (2 : ℝ) - α) (𝓝[<] 1) (𝓝 1) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      ((tendsto_const_nhds (x := (2 : ℝ))).sub (continuousWithinAt_id (s := Iio 1) (x := 1)))
  have hlim : Tendsto (fun α : ℝ ↦ Real.Gamma (2 - α)) (𝓝[<] 1) (𝓝 1) := by
    simpa [Function.comp_def, Real.Gamma_one] using hc.tendsto.comp hsub
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α < 1)
  rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_pos.mpr hα).ne']

/-- **Approximation error convergence (`fracCauchy.tex:421–424`):** under
`u_+^† ∈ L^2(0, \bar l; H^{σ + 1 + 1/p})`, `‖u - u^{(α)}‖_{L^2(0, \bar l; H^σ)} → 0` as
`α ↗ 1` by Lebesgue's Dominated Convergence Theorem and `(1 - α) Γ(1 - α) → 1`. -/
theorem tendsto_approxError_nhdsLT_one {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ j, c ≤ lam j) (σ lbar p : ℝ) (hl : 0 < lbar) (hp1 : 1 ≤ p)
    (u uPlus : ℝ → H) (uPlus0 uMinus0 : H)
    (huPlus0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y))
    (huPlus_mem : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y))
    (huPlus_int : IntegrableOn
      (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y)) ^ 2) (Ioo 0 lbar)) :
    Tendsto (fun α ↦
        cylinderScaleNorm b lam σ lbar (fun y ↦ u y - facLapTraj b lam α uPlus0 uMinus0 y))
      (𝓝[<] 1) (𝓝 0) := by
  let α₀ : ℝ := max (1 / 2) (1 - 1 / (2 * p))
  obtain ⟨⟨hα₀_pos, hα₀_lt1⟩, C, hC_pos, hC⟩ := approxError_rate_setup hl hp1
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ (hlam j).le
  obtain ⟨hm_lo, _, hint_lo⟩ :=
    integrableOn_uPlus_lo b hlam_nn hc hlow σ lbar p huP huPlus_mem huPlus_int
  let Ml : ℝ := max 1 lbar
  let term : ℝ → ℝ → ι → ℝ := fun α y j ↦ (b.repr (uPlus y) j) ^ 2 * (lam j) ^ σ *
    (1 / (Real.mittagLefflerOne α (-√(lam j) * y ^ α)) ^ 2) * |mlExpDiff α √(lam j) y| ^ 2
  let dom : ℝ → ι → ℝ := fun y j ↦
    2 * C ^ 2 * ((lam j) ^ (σ + 1 / p) * (b.repr (uPlus y) j) ^ 2) +
      2 * (2 * C * Ml) ^ 2 * ((lam j) ^ (σ + 1 + 1 / p) * (b.repr (uPlus y) j) ^ 2)
  have hterm_nn : ∀ α y j, 0 ≤ term α y j := fun α y j ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (sq_nonneg _) (Real.rpow_nonneg (hlam_nn j) _)) (one_div_nonneg.mpr (sq_nonneg _)))
    (sq_nonneg _)
  have hev_Ico : ∀ᶠ α in 𝓝[<] (1 : ℝ), α ∈ Ico α₀ 1 ∧ (1 - α) * Real.Gamma (1 - α) ≤ 2 := by
    filter_upwards [Ioo_mem_nhdsLT hα₀_lt1,
      tendsto_one_sub_mul_Gamma_nhdsLT_one.eventually
        (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with α h1 h2
    exact ⟨⟨h1.1.le, h1.2⟩, h2.le⟩
  have hterm_le_dom : ∀ α y, α ∈ Ico α₀ 1 → (1 - α) * Real.Gamma (1 - α) ≤ 2 → y ∈ Ioo 0 lbar →
      ∀ j, term α y j ≤ dom y j := fun α y hα hGam hy j ↦ by
    have hα0 : 0 < α := hα₀_pos.trans_le hα.1
    have hl_bd : lbar ^ α ≤ Ml :=
      (Real.rpow_le_rpow hl.le (le_max_right 1 lbar) hα0.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 lbar) hα.2.le).trans_eq
          (Real.rpow_one Ml))
    have hr := approxError_mode_ratio_sq_le hα0 hα.2 hl (hlam j) hC_pos.le hl_bd hGam hy
      (hC hα (Real.sqrt_pos.mpr (hlam j)) y (Ioo_subset_Icc_self hy))
    have hs1 : (lam j) ^ σ * (lam j) ^ (1 / p) = (lam j) ^ (σ + 1 / p) :=
      (Real.rpow_add (hlam j) σ (1 / p)).symm
    have hs2 : (lam j) ^ σ * (lam j) ^ (1 + 1 / p) = (lam j) ^ (σ + 1 + 1 / p) := by
      rw [← Real.rpow_add (hlam j)]; congr 1; ring
    calc term α y j = ((b.repr (uPlus y) j) ^ 2 * (lam j) ^ σ) *
            ((1 / (Real.mittagLefflerOne α (-√(lam j) * y ^ α)) ^ 2) *
              |mlExpDiff α √(lam j) y| ^ 2) := by dsimp only [term]; ring
      _ ≤ ((b.repr (uPlus y) j) ^ 2 * (lam j) ^ σ) *
            (2 * C ^ 2 * (lam j) ^ (1 / p) + 2 * (2 * C * Ml) ^ 2 * (lam j) ^ (1 + 1 / p)) :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hlam_nn j) _))
      _ = dom y j := by dsimp only [dom]; rw [← hs1, ← hs2]; ring
  have hdom_sum : ∀ y ∈ Ioo 0 lbar, Summable (dom y) := fun y hy ↦
    (((memHilbertScale_eigSqrt_iff b hlam_nn (σ + 1 / p) (uPlus y)).mp
      (hm_lo y hy)).mul_left (2 * C ^ 2)).add
      (((memHilbertScale_eigSqrt_iff b hlam_nn (σ + 1 + 1 / p) (uPlus y)).mp
        (huPlus_mem y hy)).mul_left (2 * (2 * C * Ml) ^ 2))
  have hF_lim : ∀ y ∈ Ioo 0 lbar, Tendsto (fun α ↦ ∑' j, term α y j) (𝓝[<] 1) (𝓝 0) := by
    intro y hy
    refine (tendsto_tsum_of_dominated_convergence (g := fun _ : ι ↦ (0 : ℝ)) (hdom_sum y hy)
      (fun j ↦ ?_) ?_).trans_eq (by rw [tsum_zero])
    · have hdiff_lim : Tendsto (fun α ↦ mlExpDiff α √(lam j) y) (𝓝[<] 1) (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        have h1α_lim : Tendsto (fun α : ℝ ↦ C * (√(lam j)) ^ (1 / p) * (1 - α))
            (𝓝[<] 1) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := C * (√(lam j)) ^ (1 / p))).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub (continuousWithinAt_id (s := Iio 1) (x := 1)))
        filter_upwards [hev_Ico, Metric.tendsto_nhds.mp h1α_lim ε hε] with α hα hlt
        have hnn : 0 ≤ C * (√(lam j)) ^ (1 / p) * (1 - α) := mul_nonneg (mul_nonneg hC_pos.le
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (sub_nonneg.mpr hα.1.2.le)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
        simpa [Real.dist_eq] using
          (hC hα.1 (Real.sqrt_pos.mpr (hlam j)) y (Ioo_subset_Icc_self hy)).trans_lt hlt
      have hml_lim : Tendsto (fun α ↦ Real.mittagLefflerOne α (-√(lam j) * y ^ α))
          (𝓝[<] 1) (𝓝 (Real.exp (-√(lam j) * y))) := by
        simpa [mlExpDiff_def] using
          (tendsto_const_nhds (x := Real.exp (-√(lam j) * y))).add hdiff_lim
      dsimp only [term]
      simpa using (((tendsto_const_nhds (x := (b.repr (uPlus y) j) ^ 2 * (lam j) ^ σ)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div (hml_lim.pow 2)
          (pow_ne_zero 2 (Real.exp_ne_zero _)))).mul (hdiff_lim.abs.pow 2))
    · filter_upwards [hev_Ico] with α hα j
      rw [Real.norm_of_nonneg (hterm_nn α y j)]
      exact hterm_le_dom α y hα.1 hα.2 hy j
  let F : ℝ → ℝ → ℝ := fun α y ↦ ∑' j, term α y j
  let bound : ℝ → ℝ := fun y ↦
    2 * C ^ 2 * (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 / p) (uPlus y)) ^ 2 +
      2 * (2 * C * Ml) ^ 2 * (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y)) ^ 2
  have hF_meas : ∀ᶠ α in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (F α) (volume.restrict (Ioo 0 lbar)) := by
    filter_upwards [hev_Ico] with α hα
    refine ((aestronglyMeasurable_u_sub_facLapTraj b hlam_nn σ lbar α
      (hα₀_pos.trans_le hα.1.1) hα.1.2 u uPlus uPlus0 uPlus0 uMinus0 huPlus0 hu huP).pow 2).congr
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    dsimp only [Pi.pow_apply, F]
    rw [hilbertScaleNorm_eigSqrt_sq b hlam_nn]
    refine tsum_congr fun j ↦ ?_
    rw [u_sub_facLapTraj_exact_mode_eq b hlam_nn (hα₀_pos.trans_le hα.1.1) hα.1.2
      huPlus0 hu huP hy j]
    dsimp only [term]; rw [sq_abs]; ring
  have hF_bd : ∀ᶠ α in 𝓝[<] (1 : ℝ),
      ∀ᵐ y ∂(volume.restrict (Ioo 0 lbar)), ‖F α y‖ ≤ bound y := by
    filter_upwards [hev_Ico] with α hα
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hle_j : ∀ j, term α y j ≤ dom y j := hterm_le_dom α y hα.1 hα.2 hy
    have hs1 := ((memHilbertScale_eigSqrt_iff b hlam_nn (σ + 1 / p) (uPlus y)).mp
      (hm_lo y hy)).mul_left (2 * C ^ 2)
    have hs2 := ((memHilbertScale_eigSqrt_iff b hlam_nn (σ + 1 + 1 / p) (uPlus y)).mp
      (huPlus_mem y hy)).mul_left (2 * (2 * C * Ml) ^ 2)
    have hsum_term := Summable.of_nonneg_of_le (hterm_nn α y) hle_j (hdom_sum y hy)
    rw [Real.norm_of_nonneg (tsum_nonneg (hterm_nn α y))]
    calc ∑' j, term α y j ≤ ∑' j, dom y j := hsum_term.tsum_le_tsum hle_j (hdom_sum y hy)
      _ = bound y := by
          rw [Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left,
            ← hilbertScaleNorm_eigSqrt_sq b hlam_nn, ← hilbertScaleNorm_eigSqrt_sq b hlam_nn]
  have hF_int : Tendsto (fun α ↦ ∫ y in Ioo 0 lbar, F α y) (𝓝[<] 1) (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bd
      ((hint_lo.const_mul (2 * C ^ 2)).add (huPlus_int.const_mul (2 * (2 * C * Ml) ^ 2)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy; exact hF_lim y hy)
    rwa [integral_zero] at hlim
  have hsqrt := hF_int.sqrt; rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hev_Ico] with α hα
  exact (approxError_modal_eq b hlam_nn σ lbar α (hα₀_pos.trans_le hα.1.1) hα.1.2 u uPlus uPlus0
    uMinus0 huPlus0 hu huP).symm

/-! ### 3. Landweber Smoothing, Non-Vacuity, and Counterexamples (`fracCauchy.tex:429–463`) -/

/-- Spectral smoothing operator `A = μ (-Δ_x)^{-σ̃}` (`eqn:Asmoothing`). -/
def smoothingOp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (μ σTilde : ℝ)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C) : H →L[ℝ] H :=
  b.spectralMultiplier (fun j ↦ μ * (lam j) ^ (-σTilde)) hbd

theorem smoothingOp_def {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (μ σTilde : ℝ)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C) :
    smoothingOp b lam μ σTilde hbd =
      b.spectralMultiplier (fun j ↦ μ * (lam j) ^ (-σTilde)) hbd := by rfl

@[simp]
theorem repr_smoothingOp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (μ σTilde : ℝ)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C) (v : H) (j : ι) :
    b.repr (smoothingOp b lam μ σTilde hbd v) j = μ * (lam j) ^ (-σTilde) * b.repr v j :=
  b.repr_spectralMultiplier _ hbd v j

lemma bounded_smoothingWeights {ι : Type*} {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {μ σTilde : ℝ} (hμ : 0 < μ) (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde) :
    ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C := by
  refine ⟨1, fun j ↦ ?_⟩
  rw [abs_of_nonneg (mul_nonneg hμ.le (Real.rpow_nonneg (hlam j).le _)),
    Real.rpow_neg (hlam j).le, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (hμ_le j) (Real.rpow_pos_of_pos (hlam j) _).le

theorem opNorm_smoothingOp_le_one {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {μ σTilde : ℝ}
    (hμ : 0 < μ) (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C :=
      bounded_smoothingWeights hlam hμ hμ_le) :
    ‖smoothingOp b lam μ σTilde hbd‖ ≤ 1 := by
  refine b.norm_spectralMultiplier_le _ hbd zero_le_one fun j ↦ ?_
  rw [abs_of_nonneg (mul_nonneg hμ.le (Real.rpow_nonneg (hlam j).le _)),
    Real.rpow_neg (hlam j).le, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (hμ_le j) (Real.rpow_pos_of_pos (hlam j) _).le

/-- Landweber smoothing iteration `v^{(0)} = 0`, `v^{(i+1)} = v^{(i)} - A (v^{(i)} - u_{+0}^δ)`
(`eqn:LW`). -/
def smoothingIter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (uPlus0Delta : H) : ℕ → H
  | 0 => 0
  | i + 1 => smoothingIter A uPlus0Delta i - A (smoothingIter A uPlus0Delta i - uPlus0Delta)

@[simp]
theorem smoothingIter_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (uPlus0Delta : H) : smoothingIter A uPlus0Delta 0 = 0 := by rfl

@[simp]
theorem smoothingIter_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (uPlus0Delta : H) (i : ℕ) :
    smoothingIter A uPlus0Delta (i + 1) =
      smoothingIter A uPlus0Delta i - A (smoothingIter A uPlus0Delta i - uPlus0Delta) := by rfl

theorem repr_smoothingIter {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (μ σTilde : ℝ)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C) (uPlus0Delta : H) (i : ℕ) (j : ι) :
    b.repr (smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i) j =
      (1 - (1 - μ * (lam j) ^ (-σTilde)) ^ i) * b.repr uPlus0Delta j := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [smoothingIter_succ, map_sub, lp.coeFn_sub, Pi.sub_apply, repr_smoothingOp,
        map_sub, lp.coeFn_sub, Pi.sub_apply, ih]
      ring

/-- Direct identification of `smoothingIter` with `ContinuousLinearMap.landweberIter` for the
self-adjoint square root `B = μ^{1/2} (-Δ_x)^{-σ̃/2}` satisfying `B ∘L B = A`. -/
theorem smoothingIter_eq_landweberIter {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {μ σTilde : ℝ} (hμ : 0 ≤ μ)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C) (uPlus0Delta : H) (i : ℕ) :
    let B := b.spectralMultiplier (fun j ↦ √(μ * (lam j) ^ (-σTilde)))
      ⟨√(max hbd.choose 0), fun j ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt
          ((le_abs_self _).trans ((hbd.choose_spec j).trans (le_max_left _ _)))⟩
    smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i =
      B.landweberIter 0 (B uPlus0Delta) 0 i := by
  dsimp only
  set hB_bd : ∃ C, ∀ j, |√(μ * (lam j) ^ (-σTilde))| ≤ C :=
    ⟨√(max hbd.choose 0), fun j ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt
        ((le_abs_self _).trans ((hbd.choose_spec j).trans (le_max_left _ _)))⟩
  set B := b.spectralMultiplier (fun j ↦ √(μ * (lam j) ^ (-σTilde))) hB_bd
  have hBB : B.comp B = smoothingOp b lam μ σTilde hbd := by
    rw [b.spectralMultiplier_comp hB_bd hB_bd ⟨hbd.choose, fun j ↦ by
      rw [Real.mul_self_sqrt (mul_nonneg hμ (Real.rpow_nonneg (hlam j) _))]
      exact hbd.choose_spec j⟩, smoothingOp_def]
    refine b.spectralMultiplier_congr _ hbd fun j ↦
      Real.mul_self_sqrt (mul_nonneg hμ (Real.rpow_nonneg (hlam j) _))
  have hadj : B.adjoint = B := b.adjoint_spectralMultiplier _ _
  induction i with
  | zero => rw [smoothingIter_zero, ContinuousLinearMap.landweberIter_zero]
  | succ i ih =>
      rw [smoothingIter_succ, ContinuousLinearMap.landweberIter_succ,
        ContinuousLinearMap.landweberStep_def, hadj, ← ih, zero_add, ← map_sub]
      set A := smoothingOp b lam μ σTilde hbd
      set v := smoothingIter A uPlus0Delta i
      have hcomp : B (B (uPlus0Delta - v)) = A (uPlus0Delta - v) :=
        congrArg (fun T : H →L[ℝ] H ↦ T _) hBB
      rw [hcomp]; simp only [map_sub]; abel

/-- **Standing-hypothesis non-vacuity (`lem:smoothing` and literal Theorem 1.1):** on
`H = ℓ²(ℕ, ℝ)` with `b = stdL2Basis`, `lam n = (n + 1)² π²`, `μ = 1`, `σ = σ̃ = 1`, `l = 1`,
`lbar = 2`, `p = 2`, and `u_{+0} = exp(-π) φ₀`, all standing hypotheses hold simultaneously. -/
theorem nonvacuity_smoothing_and_thm1_1 :
    let b := HilbertBasis.stdL2Basis
    let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
    let uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-Real.pi) • b 0
    let uPlus : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun y ↦ Real.exp (Real.pi * (y - 1)) • b 0
    (∀ n, Real.pi ^ 2 ≤ lam n) ∧
    (∀ n, (1 : ℝ) ≤ (lam n) ^ (1 : ℝ)) ∧
    ‖smoothingOp b lam 1 1 (bounded_smoothingWeights (lam := lam) (fun n ↦ by positivity)
      zero_lt_one (fun n ↦ by
        rw [Real.rpow_one]; dsimp only [lam]
        exact one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
          (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le))))‖ ≤ 1 ∧
    b.MemHilbertScale (eigSqrt lam) 1 uPlus0 ∧
    (∀ y ∈ Ioo (0 : ℝ) 2, ∀ n,
      b.repr (uPlus y) n = b.repr uPlus0 n * Real.exp (√(lam n) * y)) ∧
    (∀ y ∈ Ioo (0 : ℝ) 2, b.MemHilbertScale (eigSqrt lam) (1 + 1 + 1 / (2 : ℝ)) (uPlus y)) ∧
    IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (1 + 1 + 1 / (2 : ℝ))
      (uPlus y)) ^ 2) (Ioo 0 2) ∧
    ‖uPlus 1‖ = 1 := by
  dsimp only
  set b := HilbertBasis.stdL2Basis
  set lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
  have hlow : ∀ n, Real.pi ^ 2 ≤ lam n := fun n ↦ by
    dsimp only [lam]
    exact le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
  have hle1 : ∀ n, (1 : ℝ) ≤ (lam n) ^ (1 : ℝ) := fun n ↦ by
    rw [Real.rpow_one]
    exact (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le)).trans (hlow n)
  refine ⟨hlow, hle1, opNorm_smoothingOp_le_one b hlam_pos zero_lt_one hle1,
    b.memHilbertScale_smul _ _ _ (b.memHilbertScale_basis _ _ 0), ?_, ?_, ?_, ?_⟩
  · intro y _ n
    rw [map_smul, map_smul, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, b.repr_self, lp.single_apply]
    by_cases hn : n = 0
    · subst hn
      have hrt0 : √((((0 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2) = Real.pi := by
        rw [Nat.cast_zero, zero_add, one_pow, one_mul]
        exact Real.sqrt_sq Real.pi_pos.le
      simp only [Pi.single_eq_same, mul_one]
      rw [hrt0, ← Real.exp_add]; congr 1; ring
    · simp [Pi.single_eq_of_ne hn]
  · intro y _; exact b.memHilbertScale_smul _ _ _ (b.memHilbertScale_basis _ _ 0)
  · have heq : EqOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (1 + 1 + 1 / (2 : ℝ))
        (Real.exp (Real.pi * (y - 1)) • b 0)) ^ 2)
        (fun y ↦ Real.exp (Real.pi * (y - 1)) ^ 2 *
          (b.hilbertScaleNorm (eigSqrt lam) (1 + 1 + 1 / (2 : ℝ)) (b 0)) ^ 2) (Ioo 0 2) := by
      intro y _; dsimp only; rw [b.hilbertScaleNorm_smul, mul_pow, sq_abs]
    refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioo
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · simp [b.orthonormal.1 0]


section SmoothingRateHelpers

lemma one_sub_pow_le_exp_neg_mul {x : ℝ} (hx : x ≤ 1) (i : ℕ) :
    (1 - x) ^ i ≤ Real.exp (-(i : ℝ) * x) := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ i ≤ (Real.exp (-x)) ^ i := pow_le_pow_left₀ (sub_nonneg.mpr hx) h i
    _ = Real.exp (-(i : ℝ) * x) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma exp_neg_le_one_sub_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - t / 2 := by
  have h1 : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith
  have h1t : 0 < 1 + t := by linarith
  have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  rw [Real.exp_neg]
  calc (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ h1t hexp
    _ ≤ 1 - t / 2 := (inv_le_iff_one_le_mul₀' h1t).mpr h1

lemma one_sub_one_sub_pow_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (i : ℕ) :
    0 ≤ 1 - (1 - x) ^ i ∧ 1 - (1 - x) ^ i ≤ 1 ∧ 1 - (1 - x) ^ i ≤ (i : ℝ) * x := by
  have hpow0 : 0 ≤ (1 - x) ^ i := pow_nonneg (sub_nonneg.mpr hx1) i
  have hpow1 : (1 - x) ^ i ≤ 1 := pow_le_one₀ (n := i) (sub_nonneg.mpr hx1) (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      have hsub := pow_le_one₀ (n := i) (sub_nonneg.mpr hx1) (by linarith : 1 - x ≤ 1)
      have hnn := pow_nonneg (sub_nonneg.mpr hx1) i
      nlinarith [ih hnn hsub]


lemma tendsto_self_mul_log_div_nhdsGT_zero {M q : ℝ} (hM : 0 < M) (_hq : 0 ≤ q) :
    Tendsto (fun δ : ℝ ↦ δ * (Real.log (M / δ)) ^ q) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun δ : ℝ ↦ M * δ⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_const_nhds (x := M)).pos_mul_atTop hM
      (tendsto_inv_nhdsGT_zero : Tendsto (fun δ : ℝ ↦ δ⁻¹) (𝓝[>] 0) atTop)
  have hlog : Tendsto (fun δ : ℝ ↦ Real.log (M / δ)) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp hinv).congr fun δ ↦ by rw [Function.comp_apply, div_eq_mul_inv]
  let n : ℕ := Nat.ceil q
  have hup : Tendsto (fun δ : ℝ ↦ M * ((Real.log (M / δ)) ^ n * Real.exp (-Real.log (M / δ))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hlog.eventually (Ici_mem_atTop 1), self_mem_nhdsWithin] with δ hL (hδ0 : 0 < δ)
    exact mul_nonneg hδ0.le (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [hlog.eventually (Ici_mem_atTop 1), self_mem_nhdsWithin] with δ hL (hδ0 : 0 < δ)
    have hrp : (Real.log (M / δ)) ^ q ≤ (Real.log (M / δ)) ^ n := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil q)
    have hexp : Real.exp (-Real.log (M / δ)) = δ / M := by
      rw [Real.exp_neg, Real.exp_log (div_pos hM hδ0), inv_div]
    calc δ * (Real.log (M / δ)) ^ q ≤ δ * (Real.log (M / δ)) ^ n :=
          mul_le_mul_of_nonneg_left hrp hδ0.le
      _ = M * ((Real.log (M / δ)) ^ n * Real.exp (-Real.log (M / δ))) := by
          rw [hexp]; field_simp [hM.ne']


end SmoothingRateHelpers

end Papers.arxiv_2309_13617
