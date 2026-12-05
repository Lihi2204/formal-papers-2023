module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.CircleHelmholtz

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Plancherel Identity for Position-Weighted Triple Pushforwards

Plancherel identity for `x ↦ x_j • T(u^{⊗ 3})(x)` on `ℝ²`, relating
`∫ x, ‖x‖^2 * (T(u^{⊗ 3}) x).re^2` to `((2π)^2)⁻¹ * 9 ∫ ξ, (E u ξ)^4 |∇(E u ξ)|^2`
for bounded measurable real-valued antipodal functions `u : ℝ → ℝ` (`arXiv:2304.02345`,
Section 2, lines 142–145).

## Main declarations

- `Papers.arxiv_2304_02345.integral_norm_sq_mul_triplePushforward_re_sq_eq`

## Source correspondence

In `main.tex`:
- Section 2, Steps 3–4 (lines 142–145).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2304_02345

/-! ### 2. Plancherel Identity for `x ↦ x_j • T(u^{⊗ 3})(x)` -/

private lemma triplePushforward_ofReal_im_eq_zero (P : (Fin 3 → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (triplePushforward (fun θ ↦ (P θ : ℂ)) x).im = 0 := by
  rw [triplePushforward_def]
  have hcongr : (∫ t in Ioo 0 (2 * Real.pi),
      if ‖x - circlePoint t‖ < 2 then
        let y := x - circlePoint t
        (((P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] : ℂ) +
            (P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ)) *
          ((twoCircleJacobian y)⁻¹ : ℝ))
      else 0) =
      ∫ t in Ioo 0 (2 * Real.pi),
        Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
            P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) * (twoCircleJacobian y)⁻¹
        else 0) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    split_ifs <;> simp
  rw [hcongr]
  by_cases hint : IntegrableOn (fun t : ℝ ↦
      if ‖x - circlePoint t‖ < 2 then
        let y := x - circlePoint t
        (P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
          P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) * (twoCircleJacobian y)⁻¹
      else 0) (Ioo 0 (2 * Real.pi)) volume
  · rw [Complex.ofRealCLM.integral_comp_comm hint]
    simp
  · have hint1 : ¬ Integrable (fun t : ℝ ↦
        if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
            P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) * (twoCircleJacobian y)⁻¹
        else 0) (volume.restrict (Ioo 0 (2 * Real.pi))) := hint
    have hint2 : ¬ Integrable (fun t : ℝ ↦
        Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
            P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) * (twoCircleJacobian y)⁻¹
        else 0)) (volume.restrict (Ioo 0 (2 * Real.pi))) := by
      intro h2
      have hre := Complex.reCLM.integrable_comp h2
      refine hint1 (hre.congr (ae_of_all _ fun t ↦ ?_))
      simp
    rw [integral_undef hint2]
    simp

/-- Plancherel identity for `x ↦ ‖x‖^2 * (T(u^{⊗ 3})(x).re)^2` on `ℝ²`. -/
theorem integral_norm_sq_mul_triplePushforward_re_sq_eq {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ)
    (hu_anti : ∀ θ, u (θ + Real.pi) = u θ) (hu_bdd : ∀ θ, |u θ| ≤ M) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        ‖x‖ ^ 2 *
          (triplePushforward (fun θ ↦ (u (θ 0) * u (θ 1) * u (θ 2) : ℂ)) x).re ^ 2 =
      ((2 * Real.pi) ^ 2)⁻¹ *
        (9 * ∫ ξ : EuclideanSpace ℝ (Fin 2),
          circleExtensionReal u ξ ^ 4 *
            (circleExtensionPartial0 u ξ ^ 2 + circleExtensionPartial1 u ξ ^ 2)) := by
  let U3 : (Fin 3 → ℝ) → ℂ := fun θ ↦ (u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)
  have hU3_m : Measurable U3 :=
    ((Complex.measurable_ofReal.comp (hu_m.comp (measurable_pi_apply 0))).mul
      (Complex.measurable_ofReal.comp (hu_m.comp (measurable_pi_apply 1)))).mul
      (Complex.measurable_ofReal.comp (hu_m.comp (measurable_pi_apply 2)))
  have hU3_per : IsTwoPiPeriodic3 U3 := fun θ i ↦ by fin_cases i <;> simp [U3, hu_per]
  have hU3_bdd : ∀ θ, ‖U3 θ‖ ≤ M ^ 3 := fun θ ↦ by
    dsimp only [U3]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |u (θ 0)| * |u (θ 1)| * |u (θ 2)| ≤ M * M * M :=
          mul_le_mul (mul_le_mul (hu_bdd _) (hu_bdd _) (abs_nonneg _) hM)
            (hu_bdd _) (abs_nonneg _) (mul_nonneg hM hM)
      _ = M ^ 3 := by ring
  obtain ⟨hTU_int, hTU_L2⟩ :=
    integrable_and_memLp_triplePushforward_of_bdd (by positivity) hU3_m hU3_per hU3_bdd
  let Φj : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ := fun j x ↦ (x j : ℂ) * triplePushforward U3 x
  have hcoord_m : ∀ i : Fin 2, Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous.measurable
  have hΦj_ae_bound : ∀ j : Fin 2, ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      ‖Φj j x‖ ≤ 3 * ‖triplePushforward U3 x‖ := by
    intro j
    filter_upwards [norm_triplePushforward_ae_le_mul_rhoFormula (by positivity) hU3_bdd] with x hx
    dsimp only [Φj]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx3 : ‖x‖ < 3
    · have hxj : |x j| ≤ 3 := by
        have hj_le : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
        linarith
      exact mul_le_mul_of_nonneg_right hxj (norm_nonneg _)
    · have hrho0 : rhoFormula ‖x‖ = 0 := by
        rw [rhoFormula_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hx3)]
      rw [hrho0, mul_zero] at hx
      have hT0 : triplePushforward U3 x = 0 := norm_le_zero_iff.mp hx
      simp [hT0]
  have hΦj_meas : ∀ j : Fin 2, AEStronglyMeasurable (Φj j) volume := fun j ↦
    (Complex.continuous_ofReal.measurable.comp (hcoord_m j)).aestronglyMeasurable.mul hTU_int.1
  have hΦj_int : ∀ j : Fin 2, Integrable (Φj j) volume := fun j ↦
    (hTU_int.norm.const_mul 3).mono' (hΦj_meas j) (hΦj_ae_bound j)
  have hΦj_L2 : ∀ j : Fin 2, MemLp (Φj j) 2 volume := by
    intro j
    rw [memLp_two_iff_integrable_sq_norm (hΦj_meas j)]
    refine (((memLp_two_iff_integrable_sq_norm hTU_int.1).mp hTU_L2).const_mul 9).mono'
      ((hΦj_meas j).norm.pow 2) ?_
    filter_upwards [hΦj_ae_bound j] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (Φj j x), norm_nonneg (triplePushforward U3 x)]
  have hfourier_j : ∀ (j : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)),
      bochnerFourier (Φj j) ξ =
        ((2 * Real.pi : ℂ)⁻¹) *
          (3 * Complex.I * (circleExtensionReal u ξ : ℂ) ^ 2 *
            ((if j = 0 then circleExtensionPartial0 u ξ
              else circleExtensionPartial1 u ξ : ℝ) : ℂ)) := by
    intro j ξ
    rw [bochnerFourier_def]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    rw [hfin]
    push_cast
    have hcoeff : ((2 * Real.pi) ^ (-(2 : ℝ) / 2) : ℝ) = (2 * Real.pi)⁻¹ := by
      rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [hcoeff, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    have hmul_assoc : (∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • Φj j x) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (x j : ℂ)) *
            triplePushforward U3 x := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [Φj]; rw [smul_eq_mul]; ring
    rw [hmul_assoc]
    let Ψj : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (x j : ℂ)
    have hΨj_m : Measurable Ψj :=
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (continuous_id.inner continuous_const).measurable).neg.mul measurable_const)).mul
        (Complex.continuous_ofReal.measurable.comp (hcoord_m j))
    let Ψj_b : EuclideanSpace ℝ (Fin 2) → ℂ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4).indicator Ψj
    have hΨj_b_m : Measurable Ψj_b := hΨj_m.indicator Metric.isOpen_ball.measurableSet
    have hΨj_b_bdd : ∀ x, ‖Ψj_b x‖ ≤ 4 := by
      intro x; dsimp only [Ψj_b]; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4
      · simp only [indicator_of_mem hx, Ψj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have he1 : ‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
          rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I =
              ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hxj : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
        have hx4 : ‖x‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        linarith
      · simp [indicator_of_notMem hx]
    have hae_b : (fun x ↦ Ψj x * triplePushforward U3 x) =ᵐ[volume]
        fun x ↦ Ψj_b x * triplePushforward U3 x := by
      filter_upwards [norm_triplePushforward_ae_le_mul_rhoFormula (by positivity) hU3_bdd]
        with x hx
      by_cases hx4 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4
      · simp [Ψj_b, indicator_of_mem hx4]
      · have hx_ge4 : 4 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx4
        have hrho0 : rhoFormula ‖x‖ = 0 := by
          rw [rhoFormula_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.1])]
        rw [hrho0, mul_zero] at hx
        have hT0 : triplePushforward U3 x = 0 := norm_le_zero_iff.mp hx
        simp [Ψj_b, indicator_of_notMem hx4, hT0]
    rw [integral_congr_ae hae_b,
      integral_mul_triplePushforward_eq zero_le_four hΨj_b_m hΨj_b_bdd
        (by positivity) hU3_m hU3_per hU3_bdd]
    have hsum_lt4 : ∀ t₁ t₂ t₃ : ℝ,
        sumThree ![t₁, t₂, t₃] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
      intro t₁ t₂ t₃
      simp only [Metric.mem_ball, dist_zero_right, sumThree_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      calc
        ‖circlePoint t₁ + circlePoint t₂ + circlePoint t₃‖
          ≤ ‖circlePoint t₁ + circlePoint t₂‖ + ‖circlePoint t₃‖ := norm_add_le _ _
        _ ≤ ‖circlePoint t₁‖ + ‖circlePoint t₂‖ + ‖circlePoint t₃‖ := by
            gcongr; exact norm_add_le _ _
        _ = 3 := by simp [norm_circlePoint]; norm_num
        _ < 4 := by norm_num
    have hpt_cube : ∀ t₁ t₂ t₃ : ℝ,
        Ψj_b (sumThree ![t₁, t₂, t₃]) * U3 ![t₁, t₂, t₃] =
        (circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
          Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
          ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
          ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) +
        ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
          ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) +
        ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
          ((circlePoint t₃ j : ℂ) * (u t₃ : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) := by
      intro t₁ t₂ t₃
      simp only [Ψj_b, indicator_of_mem (hsum_lt4 t₁ t₂ t₃), Ψj]
      have hinner : ⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ =
          ⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ + ⟪circlePoint t₃, ξ⟫_ℝ := by
        simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          inner_add_left]
      have hexp : Complex.exp (-(⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ : ℂ) * Complex.I) =
          Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)) := by
        rw [hinner, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hcoord : (sumThree ![t₁, t₂, t₃] j : ℂ) =
          (circlePoint t₁ j : ℂ) + (circlePoint t₂ j : ℂ) + (circlePoint t₃ j : ℂ) := by
        simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          PiLp.add_apply, Complex.ofReal_add]
      rw [hexp, hcoord]
      dsimp only [U3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hsingle : (∫ t in Ioo 0 (2 * Real.pi),
        (circlePoint t j : ℂ) * (u t : ℂ) *
          Complex.exp (-Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ))) =
        Complex.I * ((if j = 0 then circleExtensionPartial0 u ξ
          else circleExtensionPartial1 u ξ : ℝ) : ℂ) := by
      have hsplit : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
          (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) : Set ℝ) := by
        rw [ae_eq_set]
        constructor
        · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton Real.pi)
          simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx ⊢
          rcases hx with ⟨⟨hx0, hx2pi⟩, h1, h2⟩
          exact mem_singleton_iff.mpr
            (le_antisymm (h2.resolve_right (not_le.mpr hx2pi)) (h1.resolve_left (not_le.mpr hx0)))
        · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
          simp only [Set.mem_sdiff, mem_empty_iff_false] at hx ⊢
          rcases hx with ⟨⟨hx0, hxp⟩ | ⟨hxp, hx2pi⟩, hnot⟩
          · exact hnot ⟨hx0, by linarith [Real.pi_pos]⟩
          · exact hnot ⟨by linarith [Real.pi_pos], hx2pi⟩
      have hint_1 : ∀ a b : ℝ, IntegrableOn (fun t : ℝ ↦
          (circlePoint t j : ℂ) * (u t : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ))) (Ioo a b) volume := by
        intro a b
        have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound ?_ M (ae_of_all _ fun t ↦ ?_))
        · exact (((Complex.continuous_ofReal.measurable.comp
              ((hcoord_m j).comp measurable_circlePoint)).mul
            (Complex.measurable_ofReal.comp hu_m)).mul
            (Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Complex.continuous_ofReal.measurable.comp
                (continuous_circlePoint.inner continuous_const).measurable)))).aestronglyMeasurable
        · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs,
            show -Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ) =
              ((-⟪circlePoint t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          calc |circlePoint t j| * |u t| ≤ 1 * M :=
                mul_le_mul ((PiLp.norm_apply_le (circlePoint t) j).trans_eq (norm_circlePoint t))
                  (hu_bdd t) (abs_nonneg _) zero_le_one
            _ = M := one_mul M
      rw [setIntegral_congr_set hsplit, setIntegral_union
        (Set.disjoint_left.mpr fun x (h1 : x ∈ Ioo 0 Real.pi)
          (h2 : x ∈ Ioo Real.pi (2 * Real.pi)) ↦ lt_asymm h1.2 h2.1)
        measurableSet_Ioo (hint_1 0 Real.pi) (hint_1 Real.pi (2 * Real.pi))]
      have himg : (· + Real.pi) '' Ioo (0 : ℝ) Real.pi = Ioo Real.pi (2 * Real.pi) := by
        ext β; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨θ, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h0, h1⟩ ↦ ⟨β - Real.pi, ⟨by linarith, by linarith⟩, sub_add_cancel β Real.pi⟩⟩
      have hmp := measurePreserving_add_right (volume : Measure ℝ) Real.pi
      have hemb := (Homeomorph.addRight Real.pi).measurableEmbedding
      have hp2 : ∫ t in Ioo Real.pi (2 * Real.pi),
          (circlePoint t j : ℂ) * (u t : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)) =
          ∫ t in Ioo 0 Real.pi,
            -(circlePoint t j : ℂ) * (u t : ℂ) *
              Complex.exp (Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)) := by
        rw [← himg, hmp.setIntegral_image_emb hemb]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [hu_anti t, circlePoint_add_pi, PiLp.neg_apply, inner_neg_left]
        congr 2 <;> push_cast <;> ring
      have hint_2 : IntegrableOn (fun t : ℝ ↦
          -(circlePoint t j : ℂ) * (u t : ℂ) *
            Complex.exp (Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ))) (Ioo 0 Real.pi) volume := by
        have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound ?_ M (ae_of_all _ fun t ↦ ?_))
        · exact (((Complex.continuous_ofReal.measurable.comp
              ((hcoord_m j).comp measurable_circlePoint)).neg.mul
            (Complex.measurable_ofReal.comp hu_m)).mul
            (Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Complex.continuous_ofReal.measurable.comp
                (continuous_circlePoint.inner continuous_const).measurable)))).aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs,
            show Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ) =
              ((⟪circlePoint t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          calc |circlePoint t j| * |u t| ≤ 1 * M :=
                mul_le_mul ((PiLp.norm_apply_le (circlePoint t) j).trans_eq (norm_circlePoint t))
                  (hu_bdd t) (abs_nonneg _) zero_le_one
            _ = M := one_mul M
      rw [hp2, ← integral_add (hint_1 0 Real.pi) hint_2]
      have hsin_pt : (∫ t in Ioo 0 Real.pi,
          ((circlePoint t j : ℂ) * (u t : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)) +
            -(circlePoint t j : ℂ) * (u t : ℂ) *
              Complex.exp (Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)))) =
          ∫ t in Ioo 0 Real.pi,
            Complex.ofRealCLM (-2 * (u t * circlePoint t j *
              Real.sin (⟪circlePoint t, ξ⟫_ℝ))) * Complex.I := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        change _ = (((-2 * (u t * circlePoint t j *
          Real.sin (⟪circlePoint t, ξ⟫_ℝ)) : ℝ) : ℂ)) * Complex.I
        have he1 : Complex.exp (-Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)) =
            (Real.cos (⟪circlePoint t, ξ⟫_ℝ) : ℂ) -
              (Real.sin (⟪circlePoint t, ξ⟫_ℝ) : ℂ) * Complex.I := by
          rw [show -Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ) =
              ((-⟪circlePoint t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
          push_cast; ring
        have he2 : Complex.exp (Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)) =
            (Real.cos (⟪circlePoint t, ξ⟫_ℝ) : ℂ) +
              (Real.sin (⟪circlePoint t, ξ⟫_ℝ) : ℂ) * Complex.I := by
          rw [show Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ) =
              ((⟪circlePoint t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [he1, he2]
        push_cast; ring
      have hint_sin : IntegrableOn (fun t : ℝ ↦
          -2 * (u t * circlePoint t j * Real.sin (⟪circlePoint t, ξ⟫_ℝ)))
          (Ioo 0 Real.pi) volume := by
        have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (2 * M) (ae_of_all _ fun t ↦ ?_))
        · exact (measurable_const.mul ((hu_m.mul ((hcoord_m j).comp measurable_circlePoint)).mul
            (Real.continuous_sin.measurable.comp
              (continuous_circlePoint.inner continuous_const).measurable))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two]
          have h1 : |u t| * |circlePoint t j| ≤ M * 1 :=
            mul_le_mul (hu_bdd t)
              ((PiLp.norm_apply_le (circlePoint t) j).trans_eq (norm_circlePoint t))
              (abs_nonneg _) hM
          have h2 : |u t| * |circlePoint t j| * |Real.sin (⟪circlePoint t, ξ⟫_ℝ)| ≤ M * 1 * 1 :=
            mul_le_mul h1 (Real.abs_sin_le_one (⟪circlePoint t, ξ⟫_ℝ))
              (abs_nonneg _) (mul_nonneg hM zero_le_one)
          linarith
      rw [hsin_pt, integral_mul_const, Complex.ofRealCLM.integral_comp_comm hint_sin]
      change (((∫ t in Ioo 0 Real.pi,
          -2 * (u t * circlePoint t j * Real.sin (⟪circlePoint t, ξ⟫_ℝ)) : ℝ) : ℂ)) *
          Complex.I = _
      rw [integral_const_mul, mul_comm _ Complex.I]
      congr 1; congr 1
      fin_cases j
      · rw [circleExtensionPartial0_def]; simp [circlePoint_apply_zero]
      · rw [circleExtensionPartial1_def]; simp [circlePoint_apply_one]
    have hint_g : IntegrableOn (fun t : ℝ ↦
        (u t : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)))
        (Ioo 0 (2 * Real.pi)) volume := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound ?_ M (ae_of_all _ fun t ↦ ?_))
      · exact ((Complex.measurable_ofReal.comp hu_m).mul
          (Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (continuous_circlePoint.inner continuous_const).measurable)))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ) =
            ((-⟪circlePoint t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hu_bdd t
    have hint_w : IntegrableOn (fun t : ℝ ↦
        (circlePoint t j : ℂ) * (u t : ℂ) *
          Complex.exp (-Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)))
        (Ioo 0 (2 * Real.pi)) volume := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound ?_ M (ae_of_all _ fun t ↦ ?_))
      · exact (((Complex.continuous_ofReal.measurable.comp
            ((hcoord_m j).comp measurable_circlePoint)).mul
          (Complex.measurable_ofReal.comp hu_m)).mul
          (Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (continuous_circlePoint.inner continuous_const).measurable)))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs,
          show -Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ) =
            ((-⟪circlePoint t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        calc |circlePoint t j| * |u t| ≤ 1 * M :=
              mul_le_mul ((PiLp.norm_apply_le (circlePoint t) j).trans_eq (norm_circlePoint t))
                (hu_bdd t) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    simp_rw [hpt_cube]
    have h3_inner : ∀ t₁ t₂ : ℝ,
        (∫ t₃ in Ioo 0 (2 * Real.pi),
          ((circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) +
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) +
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((circlePoint t₃ j : ℂ) * (u t₃ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))))) =
        ((circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (circleExtensionReal u ξ : ℂ)) +
        (((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (circleExtensionReal u ξ : ℂ)) +
        (((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (Complex.I *
              ((if j = 0 then circleExtensionPartial0 u ξ
                else circleExtensionPartial1 u ξ : ℝ) : ℂ))) := by
      intro t₁ t₂
      have hi1 : IntegrableOn (fun t₃ : ℝ ↦
          (circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))))
          (Ioo 0 (2 * Real.pi)) volume :=
        hint_g.const_mul _
      have hi2 : IntegrableOn (fun t₃ : ℝ ↦
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))))
          (Ioo 0 (2 * Real.pi)) volume :=
        hint_g.const_mul _
      have hi3 : IntegrableOn (fun t₃ : ℝ ↦
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((circlePoint t₃ j : ℂ) * (u t₃ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))))
          (Ioo 0 (2 * Real.pi)) volume :=
        hint_w.const_mul _
      have hsplit3 : (∫ t₃ in Ioo 0 (2 * Real.pi),
          ((circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) +
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) +
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            ((circlePoint t₃ j : ℂ) * (u t₃ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))))) =
          (∫ t₃ in Ioo 0 (2 * Real.pi),
            (circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
              ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) +
          (∫ t₃ in Ioo 0 (2 * Real.pi),
            ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
                Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) +
          (∫ t₃ in Ioo 0 (2 * Real.pi),
            ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              ((circlePoint t₃ j : ℂ) * (u t₃ : ℂ) *
                Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) := by
        simpa only [Pi.add_apply] using
          (integral_add (hi1.add hi2) hi3).trans (congr_arg (· + _) (integral_add hi1 hi2))
      rw [hsplit3,
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← circleExtension_def (g := fun θ ↦ (u θ : ℂ)),
        circleExtension_ofReal_antipodal_eq hM hu_m hu_bdd hu_anti ξ,
        hsingle]
    simp_rw [h3_inner]
    have h2_inner : ∀ t₁ : ℝ,
        (∫ t₂ in Ioo 0 (2 * Real.pi),
          (((circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
              ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (circleExtensionReal u ξ : ℂ)) +
            (((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
                Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (circleExtensionReal u ξ : ℂ)) +
            (((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (Complex.I *
                ((if j = 0 then circleExtensionPartial0 u ξ
                  else circleExtensionPartial1 u ξ : ℝ) : ℂ))))) =
        ((circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
            (circleExtensionReal u ξ : ℂ) ^ 2) +
        2 * (((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            (circleExtensionReal u ξ : ℂ) *
            (Complex.I *
              ((if j = 0 then circleExtensionPartial0 u ξ
                else circleExtensionPartial1 u ξ : ℝ) : ℂ))) := by
      intro t₁
      have hi1 : IntegrableOn (fun t₂ : ℝ ↦
          (circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
            Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (circleExtensionReal u ξ : ℂ)) (Ioo 0 (2 * Real.pi)) volume :=
        (hint_g.const_mul _).mul_const _
      have hi2 : IntegrableOn (fun t₂ : ℝ ↦
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (circleExtensionReal u ξ : ℂ)) (Ioo 0 (2 * Real.pi)) volume :=
        (hint_w.const_mul _).mul_const _
      have hi3 : IntegrableOn (fun t₂ : ℝ ↦
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (Complex.I *
              ((if j = 0 then circleExtensionPartial0 u ξ
                else circleExtensionPartial1 u ξ : ℝ) : ℂ))) (Ioo 0 (2 * Real.pi)) volume :=
        (hint_g.const_mul _).mul_const _
      have hsplit_int : (∫ t₂ in Ioo 0 (2 * Real.pi),
          (((circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
              ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (circleExtensionReal u ξ : ℂ)) +
            (((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
                Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (circleExtensionReal u ξ : ℂ)) +
            (((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (Complex.I *
                ((if j = 0 then circleExtensionPartial0 u ξ
                  else circleExtensionPartial1 u ξ : ℝ) : ℂ))))) =
          (∫ t₂ in Ioo 0 (2 * Real.pi),
            (circlePoint t₁ j : ℂ) * (u t₁ : ℂ) *
              Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
              ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (circleExtensionReal u ξ : ℂ)) +
          (∫ t₂ in Ioo 0 (2 * Real.pi),
            ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((circlePoint t₂ j : ℂ) * (u t₂ : ℂ) *
                Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (circleExtensionReal u ξ : ℂ)) +
          (∫ t₂ in Ioo 0 (2 * Real.pi),
            ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (Complex.I *
                ((if j = 0 then circleExtensionPartial0 u ξ
                  else circleExtensionPartial1 u ξ : ℝ) : ℂ))) := by
        simpa only [Pi.add_apply] using
          (integral_add (hi1.add hi2) hi3).trans (congr_arg (· + _) (integral_add hi1 hi2))
      rw [hsplit_int,
        integral_mul_const, integral_const_mul,
        integral_mul_const, integral_const_mul,
        integral_mul_const, integral_const_mul,
        ← circleExtension_def (g := fun θ ↦ (u θ : ℂ)),
        circleExtension_ofReal_antipodal_eq hM hu_m hu_bdd hu_anti ξ,
        hsingle]
      ring
    simp_rw [h2_inner]
    rw [integral_add (hint_w.mul_const _) ((hint_g.mul_const _ |>.mul_const _).const_mul _),
      integral_mul_const, integral_const_mul, integral_mul_const, integral_mul_const,
      ← circleExtension_def (g := fun θ ↦ (u θ : ℂ)),
      circleExtension_ofReal_antipodal_eq hM hu_m hu_bdd hu_anti ξ,
      hsingle]
    ring
  have hcoord_pl : ∀ j : Fin 2,
      ∫ x : EuclideanSpace ℝ (Fin 2),
        (x j) ^ 2 * (triplePushforward U3 x).re ^ 2 =
      ((2 * Real.pi) ^ 2)⁻¹ *
        (9 * ∫ ξ : EuclideanSpace ℝ (Fin 2),
          circleExtensionReal u ξ ^ 4 *
            (if j = 0 then circleExtensionPartial0 u ξ
              else circleExtensionPartial1 u ξ) ^ 2) := by
    intro j
    have hpl := (hΦj_int j).integral_norm_sq_bochnerFourier_eq (hΦj_L2 j)
    simp_rw [hfourier_j j, norm_mul, norm_pow, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le] at hpl
    have hrew_lhs : (∫ ξ : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi)⁻¹ * (3 * 1 * |circleExtensionReal u ξ| ^ 2 *
          |(if j = 0 then circleExtensionPartial0 u ξ
            else circleExtensionPartial1 u ξ)|)) ^ 2) =
        ((2 * Real.pi) ^ 2)⁻¹ * (9 * ∫ ξ : EuclideanSpace ℝ (Fin 2),
          circleExtensionReal u ξ ^ 4 *
            (if j = 0 then circleExtensionPartial0 u ξ
              else circleExtensionPartial1 u ξ) ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      split_ifs <;> simp only [mul_pow, sq_abs] <;> ring
    have hrew_rhs : (∫ x : EuclideanSpace ℝ (Fin 2), ‖Φj j x‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin 2), (x j) ^ 2 * (triplePushforward U3 x).re ^ 2 := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [Φj]
      have hU3_ofReal : U3 = fun θ : Fin 3 → ℝ ↦
          ((u (θ 0) * u (θ 1) * u (θ 2) : ℝ) : ℂ) :=
        funext fun θ ↦ by simp [U3]
      have him0 : (triplePushforward U3 x).im = 0 := by
        rw [hU3_ofReal]
        exact triplePushforward_ofReal_im_eq_zero (fun θ ↦ u (θ 0) * u (θ 1) * u (θ 2)) x
      have hnorm_re : ‖triplePushforward U3 x‖ ^ 2 = (triplePushforward U3 x).re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him0]; ring
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hnorm_re]
    rw [hrew_lhs, hrew_rhs] at hpl
    exact hpl.symm
  have h0 := hcoord_pl 0
  have h1 := hcoord_pl 1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  have hint_coord : ∀ j : Fin 2, Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x j) ^ 2 * (triplePushforward U3 x).re ^ 2) volume := by
    intro j
    have hsq := ((memLp_two_iff_integrable_sq_norm hTU_int.1).mp hTU_L2).const_mul 9
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x j) ^ 2 * (triplePushforward U3 x).re ^ 2) volume :=
      ((hcoord_m j).pow_const 2).aestronglyMeasurable.mul (hTU_int.1.re.pow 2)
    refine hsq.mono' hm ?_
    filter_upwards [norm_triplePushforward_ae_le_mul_rhoFormula (by positivity) hU3_bdd] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hre_le : |(triplePushforward U3 x).re| ≤ ‖triplePushforward U3 x‖ :=
      Complex.abs_re_le_norm _
    have hsq_re : (triplePushforward U3 x).re ^ 2 ≤ ‖triplePushforward U3 x‖ ^ 2 := by
      rw [← sq_abs (triplePushforward U3 x).re]
      nlinarith [abs_nonneg (triplePushforward U3 x).re]
    by_cases hx3 : ‖x‖ < 3
    · have hjle : (x j) ^ 2 ≤ 9 := by
        have : |x j| ≤ 3 := (PiLp.norm_apply_le x j).trans hx3.le
        rw [← sq_abs (x j)]
        nlinarith [abs_nonneg (x j)]
      nlinarith [sq_nonneg (triplePushforward U3 x).re]
    · have hrho0 : rhoFormula ‖x‖ = 0 := by
        rw [rhoFormula_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hx3)]
      rw [hrho0, mul_zero] at hx
      have hT0 : ‖triplePushforward U3 x‖ = 0 := le_antisymm hx (norm_nonneg _)
      have hre0 : (triplePushforward U3 x).re = 0 :=
        abs_eq_zero.mp (le_antisymm (hre_le.trans_eq hT0) (abs_nonneg _))
      simp [hre0, hT0]
  have hsum_x : (∫ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 * (triplePushforward U3 x).re ^ 2) =
      (∫ x : EuclideanSpace ℝ (Fin 2), (x 0) ^ 2 * (triplePushforward U3 x).re ^ 2) +
      ∫ x : EuclideanSpace ℝ (Fin 2), (x 1) ^ 2 * (triplePushforward U3 x).re ^ 2 := by
    rw [← integral_add (hint_coord 0) (hint_coord 1)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hnorm2 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hnorm2]; ring
  rw [hsum_x, h0, h1, ← mul_add, ← mul_add]
  congr 1; congr 1
  have hint_xi : ∀ j : Fin 2, Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      circleExtensionReal u ξ ^ 4 *
        (if j = 0 then circleExtensionPartial0 u ξ
          else circleExtensionPartial1 u ξ) ^ 2) volume := by
    intro j
    have hF_L2 := (hΦj_int j).memLp_bochnerFourier_two (hΦj_L2 j)
    have hF_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ‖bochnerFourier (Φj j) ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hF_L2.aestronglyMeasurable).mp hF_L2
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        circleExtensionReal u ξ ^ 4 *
          (if j = 0 then circleExtensionPartial0 u ξ
            else circleExtensionPartial1 u ξ) ^ 2) =
        fun ξ ↦ ((2 * Real.pi) ^ 2 * 9⁻¹) * ‖bochnerFourier (Φj j) ξ‖ ^ 2 := by
      ext ξ
      rw [hfourier_j j ξ]
      split_ifs <;>
        (simp only [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, mul_pow, sq_abs]
         have h9 : (9 : ℝ) ≠ 0 := by norm_num
         have h2pi : (2 * Real.pi) ^ 2 ≠ 0 :=
           pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
         field_simp [h9, h2pi]; ring)
    rw [hpt]
    exact hF_sq.const_mul _
  have hint_xi0 := hint_xi 0
  have hint_xi1 := hint_xi 1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hint_xi0 hint_xi1
  rw [← integral_add hint_xi0 hint_xi1]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  ring


end Papers.arxiv_2304_02345
