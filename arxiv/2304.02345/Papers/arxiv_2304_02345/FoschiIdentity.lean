module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.CircleFourierPlancherel

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Foschi–Carneiro–Oliveira e Silva–Thiele Laplacian Identity

Formalization of Steps 3–4 of the Carneiro–Foschi–Oliveira e Silva–Thiele (2017) identity
cited in Section 2 (lines 142–145) of Lars Becker, *Sharp Fourier extension for functions with
localized support on the circle* (`arXiv:2304.02345`):

1. **Integration by parts via piecewise-linear tent cutoffs**
   (`five_mul_integral_grad_sq_eq_integral_pow_six`):
   `5 ∫ ξ, (E u ξ)^4 |∇(E u ξ)|^2 = ∫ ξ, (E u ξ)^6`.
2. **Foschi Laplacian identity** (`integral_sq_sub_one_mul_triplePushforward_sq_eq`):
   `∫ x, (‖x‖^2 - 1) (T(u^{⊗ 3}) x).re^2 = (4 / 5) ∫ x, (T(u^{⊗ 3}) x).re^2`.
3. **Evaluation of `Q(u ⊗ u ⊗ u)`** (`quadraticQ_ofReal_antipodal_tensorCube_eq`):
   `Q(u ⊗ u ⊗ u) = ∫_{(0, 2π)³} (‖ω₁ + ω₂ + ω₃‖² - 1) ρ(‖ω₁ + ω₂ + ω₃‖) u(θ₁)² u(θ₂)² u(θ₃)²`
   `- (4 / 5) ∫_{ℝ²} (T(u^{⊗ 3}) x).re²`.

## Main declarations

- `Papers.arxiv_2304_02345.five_mul_integral_grad_sq_eq_integral_pow_six`
- `Papers.arxiv_2304_02345.integral_sq_sub_one_mul_triplePushforward_sq_eq`
- `Papers.arxiv_2304_02345.quadraticQ_ofReal_antipodal_tensorCube_eq`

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
  · have hint2 : ¬ IntegrableOn (fun t : ℝ ↦
        Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
            P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) * (twoCircleJacobian y)⁻¹
        else 0)) (Ioo 0 (2 * Real.pi)) volume := by
      intro h2
      have hre := Complex.reCLM.integrable_comp h2
      refine hint (hre.congr (ae_of_all _ fun t ↦ ?_))
      simp
    rw [integral_undef hint2]
    simp


/-! ### 3. Piecewise-Linear Tent Cutoff Integration by Parts and Foschi's Identity -/

private lemma tensorCube3_props {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ) (hu_bdd : ∀ θ, |u θ| ≤ M) :
    Measurable (fun θ : Fin 3 → ℝ ↦ (u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)) ∧
      IsTwoPiPeriodic3
        (fun θ : Fin 3 → ℝ ↦ (u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)) ∧
      ∀ θ : Fin 3 → ℝ, ‖(u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)‖ ≤ M ^ 3 := by
  refine ⟨((Complex.measurable_ofReal.comp (hu_m.comp (measurable_pi_apply 0))).mul
      (Complex.measurable_ofReal.comp (hu_m.comp (measurable_pi_apply 1)))).mul
      (Complex.measurable_ofReal.comp (hu_m.comp (measurable_pi_apply 2))),
    fun θ i ↦ by fin_cases i <;> simp [hu_per],
    fun θ : Fin 3 → ℝ ↦ ?_⟩
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |u (θ 0)| * |u (θ 1)| * |u (θ 2)| ≤ M * M * M :=
        mul_le_mul (mul_le_mul (hu_bdd _) (hu_bdd _) (abs_nonneg _) hM)
          (hu_bdd _) (abs_nonneg _) (mul_nonneg hM hM)
    _ = M ^ 3 := by ring

private lemma norm_triplePushforward_re_sq_ae_le {U3 : (Fin 3 → ℝ) → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hU3_bdd : ∀ θ, ‖U3 θ‖ ≤ B) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 * (triplePushforward U3 x).re ^ 2 ≤ 9 * (triplePushforward U3 x).re ^ 2 := by
  filter_upwards [norm_triplePushforward_ae_le_mul_rhoFormula hB hU3_bdd] with x hx
  by_cases hx3 : ‖x‖ < 3
  · have h9 : ‖x‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg (triplePushforward U3 x).re]
  · have hrho0 : rhoFormula ‖x‖ = 0 := by
      rw [rhoFormula_def, ite_eq_right_iff]
      intro h; exact False.elim (hx3 h.2.1)
    rw [hrho0, mul_zero] at hx
    have hT0 : ‖triplePushforward U3 x‖ = 0 := le_antisymm hx (norm_nonneg _)
    have hre0 : (triplePushforward U3 x).re = 0 :=
      abs_eq_zero.mp (le_antisymm ((Complex.abs_re_le_norm _).trans_eq hT0) (abs_nonneg _))
    simp [hre0]

/-- **Carneiro–Foschi–Oliveira e Silva–Thiele identity** on `ℝ²`:
for every bounded measurable antipodal `u : ℝ → ℝ`,
`5 ∫ ξ, (E u ξ)^4 |∇(E u ξ)|^2 = ∫ ξ, (E u ξ)^6`. -/
theorem five_mul_integral_grad_sq_eq_integral_pow_six {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ)
    (hu_anti : ∀ θ, u (θ + Real.pi) = u θ) (hu_bdd : ∀ θ, |u θ| ≤ M) :
    5 * ∫ ξ : EuclideanSpace ℝ (Fin 2),
        circleExtensionReal u ξ ^ 4 *
          (circleExtensionPartial0 u ξ ^ 2 + circleExtensionPartial1 u ξ ^ 2) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), circleExtensionReal u ξ ^ 6 := by
  let w := circleExtensionReal u
  let w0 := circleExtensionPartial0 u
  let w1 := circleExtensionPartial1 u
  let w00 := circleExtensionSecond0 u
  let w11 := circleExtensionSecond1 u
  obtain ⟨hw_c, hw0_c, hw1_c, hw00_c, hw11_c⟩ :=
    continuous_circleExtension_family hM hu_m hu_bdd
  -- Integrability of `w^6` and `w^4 (w0^2 + w1^2)` on `ℝ²`
  let U3 : (Fin 3 → ℝ) → ℂ := fun θ ↦ (u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)
  have hU3_ofReal : U3 = fun θ ↦ ((u (θ 0) * u (θ 1) * u (θ 2) : ℝ) : ℂ) := by
    ext θ; dsimp only [U3]; push_cast; ring
  obtain ⟨hU3_m, hU3_per, hU3_bdd⟩ := tensorCube3_props hM hu_m hu_per hu_bdd
  obtain ⟨hTU_int, hTU_L2⟩ :=
    integrable_and_memLp_triplePushforward_of_bdd (by positivity) hU3_m hU3_per hU3_bdd
  let g_c : ℝ → ℂ := fun θ ↦ (u θ : ℂ)
  have hg_m : Measurable g_c := Complex.measurable_ofReal.comp hu_m
  have hg_per : ∀ θ, g_c (θ + 2 * Real.pi) = g_c θ := fun θ ↦ by simp [g_c, hu_per]
  have hg_bdd : ∀ θ, ‖g_c θ‖ ≤ M := fun θ ↦ by
    dsimp only [g_c]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hu_bdd θ
  -- `bochnerFourier (triplePushforward U3) ξ = (2π)⁻¹ * (w ξ)^3`, which is in `L²`!
  have hF_L2 := hTU_int.memLp_bochnerFourier_two hTU_L2
  have hF_sq : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖bochnerFourier (triplePushforward U3) ξ‖ ^ 2)
      volume :=
    (memLp_two_iff_integrable_sq_norm hF_L2.aestronglyMeasurable).mp hF_L2
  have hbf_eq : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      w ξ ^ 6 = (2 * Real.pi) ^ 2 * ‖bochnerFourier (triplePushforward U3) ξ‖ ^ 2 := by
      intro ξ
      rw [bochnerFourier_def]
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
        simp [finrank_euclideanSpace]
      rw [hfin]
      norm_num
      have hint_eq : (∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * triplePushforward U3 x) =
          (circleExtension g_c ξ) ^ 3 := by
        let Ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4).indicator
            (fun y ↦ Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) x
        have hΨ_m : Measurable Ψ :=
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (continuous_id.inner continuous_const).measurable).neg.mul
                measurable_const)).indicator Metric.isOpen_ball.measurableSet
        have hΨ_bdd : ∀ x, ‖Ψ x‖ ≤ 1 := by
          intro x; dsimp only [Ψ]; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4
          · simp only [indicator_of_mem hx]
            rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I =
                ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          · simp [indicator_of_notMem hx]
        have hae : (fun x ↦
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * triplePushforward U3 x) =ᵐ[volume]
            fun x ↦ Ψ x * triplePushforward U3 x := by
          filter_upwards [norm_triplePushforward_ae_le_mul_rhoFormula (by positivity) hU3_bdd]
            with x hx
          dsimp only [Ψ]
          by_cases hx4 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4
          · simp [indicator_of_mem hx4]
          · have hx_ge4 : 4 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx4
            have hrho0 : rhoFormula ‖x‖ = 0 := by
              rw [rhoFormula_def, ite_eq_right_iff]
              intro h; linarith [h.2.1]
            rw [hrho0, mul_zero] at hx
            have hT0 : triplePushforward U3 x = 0 := norm_le_zero_iff.mp hx
            simp [indicator_of_notMem hx4, hT0]
        rw [integral_congr_ae hae,
          integral_mul_triplePushforward_eq zero_le_one hΨ_m hΨ_bdd
            (by positivity) hU3_m hU3_per hU3_bdd]
        have hint_1 : IntegrableOn (fun t : ℝ ↦
            g_c t * Complex.exp (-Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ)))
            (Ioo 0 (2 * Real.pi)) volume := by
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
          refine MemLp.integrable one_le_two (MemLp.of_bound ?_ M (ae_of_all _ fun t ↦ ?_))
          · exact (hg_m.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Complex.continuous_ofReal.measurable.comp
                (continuous_circlePoint.inner continuous_const).measurable)))).aestronglyMeasurable
          · rw [norm_mul,
              show -Complex.I * (⟪circlePoint t, ξ⟫_ℝ : ℂ) =
                ((-⟪circlePoint t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hg_bdd t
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
        have hpt : ∀ t₁ t₂ t₃ : ℝ,
            Ψ (sumThree ![t₁, t₂, t₃]) * U3 ![t₁, t₂, t₃] =
            (g_c t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            (g_c t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (g_c t₃ * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) := by
          intro t₁ t₂ t₃
          simp only [Ψ, indicator_of_mem (hsum_lt4 t₁ t₂ t₃)]
          have hinner : ⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ =
              ⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ + ⟪circlePoint t₃, ξ⟫_ℝ := by
            simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              inner_add_left]
          rw [hinner,
            show -((⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ +
                ⟪circlePoint t₃, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I =
              (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) +
              (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ)) +
              (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)) by push_cast; ring,
            Complex.exp_add, Complex.exp_add]
          dsimp only [U3, g_c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        dsimp only [U3] at hpt
        simp_rw [hpt]
        have h1 : ∀ t₁ t₂ : ℝ,
            (∫ t₃ in Ioo 0 (2 * Real.pi),
              (g_c t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              (g_c t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (g_c t₃ * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) =
            (g_c t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            (g_c t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            circleExtension g_c ξ := by
          intro t₁ t₂; rw [integral_const_mul, ← circleExtension_def]
        have h2 : ∀ t₁ : ℝ,
            (∫ t₂ in Ioo 0 (2 * Real.pi),
              (g_c t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              (g_c t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              circleExtension g_c ξ) =
            (g_c t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            (circleExtension g_c ξ * circleExtension g_c ξ) := by
          intro t₁; rw [integral_mul_const, integral_const_mul, ← circleExtension_def, mul_assoc]
        simp_rw [h1, h2]
        rw [integral_mul_const, ← circleExtension_def]
        ring
      simp_rw [← neg_mul]
      rw [hint_eq, circleExtension_ofReal_antipodal_eq hM hu_m hu_bdd hu_anti ξ,
        norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _),
        Real.rpow_neg_one]
      have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hsq : |w ξ| ^ 6 = w ξ ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
      have hsq3 : (|circleExtensionReal u ξ| ^ 3) ^ 2 = circleExtensionReal u ξ ^ 6 := by
        rw [← pow_mul]; exact hsq
      dsimp only [w]
      rw [mul_pow, mul_pow, hsq3]
      field_simp [hpi]
  have hw6_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ w ξ ^ 6) volume := by
    rw [show (fun ξ ↦ w ξ ^ 6) =
        fun ξ ↦ (2 * Real.pi) ^ 2 * ‖bochnerFourier (triplePushforward U3) ξ‖ ^ 2 from
      funext hbf_eq]
    exact hF_sq.const_mul _
  have hgrad_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      5 * (w ξ ^ 4 * (w0 ξ ^ 2 + w1 ξ ^ 2))) volume := by
    have h1 := integral_norm_sq_mul_triplePushforward_re_sq_eq hM hu_m hu_per hu_anti hu_bdd
    refine Integrable.const_mul ?_ 5
    have haesm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        w ξ ^ 4 * (w0 ξ ^ 2 + w1 ξ ^ 2)) volume :=
      ((hw_c.pow 4).mul ((hw0_c.pow 2).add (hw1_c.pow 2))).aestronglyMeasurable
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    by_cases hM0 : M = 0
    · subst hM0
      have hw0_all : ∀ ξ, w ξ = 0 := fun ξ ↦ by
        dsimp only [w]
        rw [circleExtensionReal_def]
        have hzero : (∫ θ in Ioo 0 Real.pi, u θ * Real.cos (⟪circlePoint θ, ξ⟫_ℝ)) = 0 := by
          refine integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ ?_)
          have hu0 : u θ = 0 := abs_nonpos_iff.mp (hu_bdd θ)
          simp [hu0]
        simp [hzero]
      simp [hw0_all]
    · by_cases hint_w : Integrable
          (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ w ξ ^ 4 * (w0 ξ ^ 2 + w1 ξ ^ 2)) volume
      · exact hint_w.2
      · exfalso
        have h0_rhs :
            ∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 4 * (w0 ξ ^ 2 + w1 ξ ^ 2) = 0 :=
          integral_undef hint_w
        rw [h0_rhs, mul_zero, mul_zero] at h1
        have hae_x : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
            ‖x‖ ^ 2 * (triplePushforward U3 x).re ^ 2 = 0 := by
          refine (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
            ?_).mp h1
          have hsq := ((memLp_two_iff_integrable_sq_norm hTU_int.1).mp hTU_L2).const_mul 9
          refine hsq.mono'
            (((continuous_norm.pow 2).aestronglyMeasurable).mul (hTU_int.1.re.pow 2)) ?_
          filter_upwards [norm_triplePushforward_ae_le_mul_rhoFormula (by positivity) hU3_bdd]
            with x hx
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          have hre_le : |(triplePushforward U3 x).re| ≤ ‖triplePushforward U3 x‖ :=
            Complex.abs_re_le_norm _
          have hsq_re : (triplePushforward U3 x).re ^ 2 ≤ ‖triplePushforward U3 x‖ ^ 2 := by
            calc
              (triplePushforward U3 x).re ^ 2 = |(triplePushforward U3 x).re| ^ 2 :=
                (sq_abs _).symm
              _ ≤ ‖triplePushforward U3 x‖ ^ 2 := by gcongr
          by_cases hx3 : ‖x‖ < 3
          · have h9 : ‖x‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg x]
            nlinarith [sq_nonneg (triplePushforward U3 x).re]
          · have hrho0 : rhoFormula ‖x‖ = 0 := by
              rw [rhoFormula_def, ite_eq_right_iff]
              intro h; exact False.elim (hx3 h.2.1)
            rw [hrho0, mul_zero] at hx
            have hT0 : ‖triplePushforward U3 x‖ = 0 := le_antisymm hx (norm_nonneg _)
            have hre0 : (triplePushforward U3 x).re = 0 :=
              abs_eq_zero.mp (le_antisymm (hre_le.trans_eq hT0) (abs_nonneg _))
            simp [hre0]
        have hTU0 : triplePushforward U3 =ᵐ[volume] 0 := by
          have hzero_pt :
              ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ∈
                ae volume :=
            compl_mem_ae_iff.mpr (measure_singleton _)
          filter_upwards [hae_x, hzero_pt] with x hx hx0
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx0
          have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
          have hre0 : (triplePushforward U3 x).re = 0 :=
            sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hnx)
          have him0 : (triplePushforward U3 x).im = 0 := by
            rw [hU3_ofReal]
            exact triplePushforward_ofReal_im_eq_zero (fun θ ↦ u (θ 0) * u (θ 1) * u (θ 2)) x
          exact Complex.ext hre0 him0
        have hw0_all : ∀ ξ, w ξ = 0 := by
          intro ξ
          have hbf0 : bochnerFourier (triplePushforward U3) ξ = 0 := by
            rw [bochnerFourier_def]
            have hcongr : (∫ x : EuclideanSpace ℝ (Fin 2),
                Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • triplePushforward U3 x) = 0 :=
              integral_eq_zero_of_ae (hTU0.mono fun x hx ↦ by simp [hx])
            rw [hcongr, smul_zero]
          have hsq0 : w ξ ^ 6 = 0 := by
            rw [hbf_eq ξ, hbf0]; simp
          by_contra hne
          exact pow_ne_zero 6 hne hsq0
        exact hint_w ((integrable_zero _ _ _).congr (ae_of_all _ fun ξ ↦ by simp [hw0_all ξ]))
  have hdiff_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      5 * (w ξ ^ 4 * (w0 ξ ^ 2 + w1 ξ ^ 2)) - w ξ ^ 6) volume :=
    hgrad_int.sub hw6_int
  -- Show `∫ ξ, (5 w^4 (w0^2 + w1^2) - w^6) = 0` via `R = n + 1 → ∞`
  suffices hzero_int : ∫ ξ : EuclideanSpace ℝ (Fin 2),
      (5 * (w ξ ^ 4 * (w0 ξ ^ 2 + w1 ξ ^ 2)) - w ξ ^ 6) = 0 by
    rw [integral_sub hgrad_int hw6_int,
      integral_const_mul (5 : ℝ)
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ w ξ ^ 4 * (w0 ξ ^ 2 + w1 ξ ^ 2))] at hzero_int
    dsimp only [w, w0, w1] at hzero_int
    linarith
  let toLpEquiv : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      measurable_toFun := (PiLp.volume_preserving_toLp (Fin 2)).measurable
      measurable_invFun := (PiLp.volume_preserving_ofLp (Fin 2)).measurable }
  let packEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow).symm.trans toLpEquiv
  let pack : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := packEquiv
  have hpack_mp : MeasurePreserving pack volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    5 * (w ξ ^ 4 * (w0 ξ ^ 2 + w1 ξ ^ 2)) - w ξ ^ 6
  let Fseq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ξ ↦
    tentCutoff (n + 1 : ℝ) (ξ 0) * tentCutoff (n + 1 : ℝ) (ξ 1) * G ξ
  have hF_lim : Tendsto (fun n : ℕ ↦ ∫ ξ : EuclideanSpace ℝ (Fin 2), Fseq n ξ)
      atTop (nhds (∫ ξ : EuclideanSpace ℝ (Fin 2), G ξ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ |G ξ|)
      (fun n ↦ (((continuous_tentCutoff _).comp (EuclideanSpace.proj 0).continuous |>.mul
        ((continuous_tentCutoff _).comp (EuclideanSpace.proj 1).continuous)).mul
        (((hw_c.pow 4).mul ((hw0_c.pow 2).add (hw1_c.pow 2))).const_mul 5 |>.sub
          (hw_c.pow 6))).aestronglyMeasurable)
      hdiff_int.norm
      (fun n ↦ ae_of_all _ fun ξ ↦ by
        dsimp only [Fseq]
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h0le : |tentCutoff (n + 1 : ℝ) (ξ 0)| ≤ 1 := by
          rw [abs_of_nonneg (tentCutoff_nonneg _ _)]; exact tentCutoff_le_one _ _
        have h1le : |tentCutoff (n + 1 : ℝ) (ξ 1)| ≤ 1 := by
          rw [abs_of_nonneg (tentCutoff_nonneg _ _)]; exact tentCutoff_le_one _ _
        calc
          |tentCutoff (n + 1 : ℝ) (ξ 0)| * |tentCutoff (n + 1 : ℝ) (ξ 1)| * |G ξ|
            ≤ 1 * 1 * |G ξ| :=
              mul_le_mul (mul_le_mul h0le h1le (abs_nonneg _) zero_le_one) le_rfl (abs_nonneg _)
                (by positivity)
          _ = |G ξ| := by ring)
      (ae_of_all _ fun ξ ↦ by
        have hlim :=
          ((tentCutoff_tendsto_one (ξ 0)).mul (tentCutoff_tendsto_one (ξ 1))).mul_const (G ξ)
        simpa [Fseq] using hlim)
  have hF_bound : ∀ n : ℕ, |∫ ξ : EuclideanSpace ℝ (Fin 2), Fseq n ξ| ≤
      4 * (2 * Real.pi * M) *
        ((Real.sqrt (n + 1 : ℝ))⁻¹ * (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6) +
          16 * ((Real.sqrt (n + 1 : ℝ)) ^ 5)⁻¹ * (n + 1 : ℝ)) := by
    intro n
    let R : ℝ := n + 1
    have hR1 : 1 ≤ R := by dsimp only [R]; linarith
    have hR0 : 0 < R := by linarith
    have hcont_F : Continuous (Fseq n) :=
      (((continuous_tentCutoff R).comp (EuclideanSpace.proj 0).continuous |>.mul
        ((continuous_tentCutoff R).comp (EuclideanSpace.proj 1).continuous)).mul
        (((hw_c.pow 4).mul ((hw0_c.pow 2).add (hw1_c.pow 2))).const_mul 5 |>.sub (hw_c.pow 6)))
    have hsupp_box : Function.support (Fseq n) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (4 * R) := by
      intro ξ hξ
      rw [Function.mem_support] at hξ
      have h0 : |ξ 0| < 2 * R := by
        by_contra! hge
        have ht0 : tentCutoff R (ξ 0) = 0 := tentCutoff_eq_zero_of_abs_ge hR0 hge
        exact hξ (by dsimp only [Fseq]; rw [ht0]; simp)
      have h1 : |ξ 1| < 2 * R := by
        by_contra! hge
        have ht1 : tentCutoff R (ξ 1) = 0 := tentCutoff_eq_zero_of_abs_ge hR0 hge
        exact hξ (by dsimp only [Fseq]; rw [ht1]; simp)
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖ξ‖ ^ 2 ≤ (4 * R) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), sq_abs (ξ 0), sq_abs (ξ 1)]
      nlinarith [norm_nonneg ξ]
    have hint_F : Integrable (Fseq n) volume :=
      hcont_F.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp_box)
    have hcomp_pack : (∫ x : ℝ × ℝ, Fseq n (pack x) ∂(volume.prod volume)) =
        ∫ ξ : EuclideanSpace ℝ (Fin 2), Fseq n ξ := by
      have h0 := hpack_mp.integral_comp' (g := Fseq n)
      rw [Measure.volume_eq_prod ℝ ℝ] at h0
      exact h0
    rw [← hcomp_pack, integral_prod (fun x : ℝ × ℝ ↦ Fseq n (pack x))
      (hpack_mp.integrable_comp_of_integrable hint_F)]
    -- Express the `ℝ × ℝ` double integral via Fubini on `[-2R, 2R]^2`
    have hsplit_F : ∀ x₀ x₁ : ℝ,
        Fseq n (pack (x₀, x₁)) =
          tentCutoff R x₁ * (tentCutoff R x₀ *
            (5 * w (pack (x₀, x₁)) ^ 4 * w0 (pack (x₀, x₁)) ^ 2 +
              w (pack (x₀, x₁)) ^ 5 * w00 (pack (x₀, x₁)))) +
          tentCutoff R x₀ * (tentCutoff R x₁ *
            (5 * w (pack (x₀, x₁)) ^ 4 * w1 (pack (x₀, x₁)) ^ 2 +
              w (pack (x₀, x₁)) ^ 5 * w11 (pack (x₀, x₁)))) := by
      intro x₀ x₁
      dsimp only [Fseq, G]
      have hp0 : (pack (x₀, x₁)) 0 = x₀ := rfl
      have hp1 : (pack (x₀, x₁)) 1 = x₁ := rfl
      have hhelm := circleExtensionSecond_add_eq_neg hM hu_m hu_bdd (pack (x₀, x₁))
      change tentCutoff R ((pack (x₀, x₁)) 0) * tentCutoff R ((pack (x₀, x₁)) 1) *
          (5 * (w (pack (x₀, x₁)) ^ 4 * (w0 (pack (x₀, x₁)) ^ 2 + w1 (pack (x₀, x₁)) ^ 2)) -
            w (pack (x₀, x₁)) ^ 6) = _
      rw [hp0, hp1]
      dsimp only [w, w0, w1, w00, w11] at hhelm ⊢
      linear_combination
        -(tentCutoff R x₀ * tentCutoff R x₁ * circleExtensionReal u (pack (x₀, x₁)) ^ 5) * hhelm
    -- Integrate term 1 in `x₀` first, then `x₁`; integrate term 2 in `x₁` first, then `x₀`
    let T1 : ℝ → ℝ → ℝ := fun x₁ x₀ ↦
      tentCutoff R x₁ * (tentCutoff R x₀ *
        (5 * w (pack (x₀, x₁)) ^ 4 * w0 (pack (x₀, x₁)) ^ 2 +
          w (pack (x₀, x₁)) ^ 5 * w00 (pack (x₀, x₁))))
    let T2 : ℝ → ℝ → ℝ := fun x₀ x₁ ↦
      tentCutoff R x₀ * (tentCutoff R x₁ *
        (5 * w (pack (x₀, x₁)) ^ 4 * w1 (pack (x₀, x₁)) ^ 2 +
          w (pack (x₀, x₁)) ^ 5 * w11 (pack (x₀, x₁))))
    have hpack_cont : Continuous pack := by
      have hfin2 : Continuous (fun p : ℝ × ℝ ↦ (MeasurableEquiv.finTwoArrow.symm p : Fin 2 → ℝ)) :=
        continuous_pi fun i : Fin 2 ↦ by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hfin2
    have hT1_cont : Continuous (Function.uncurry T1) :=
      Continuous.mul ((continuous_tentCutoff R).comp continuous_fst)
        (Continuous.mul ((continuous_tentCutoff R).comp continuous_snd)
          (Continuous.add
            (Continuous.mul
              (Continuous.const_mul
                (Continuous.pow (hw_c.comp (hpack_cont.comp continuous_swap)) 4) 5)
              (Continuous.pow (hw0_c.comp (hpack_cont.comp continuous_swap)) 2))
            (Continuous.mul
              (Continuous.pow (hw_c.comp (hpack_cont.comp continuous_swap)) 5)
              (hw00_c.comp (hpack_cont.comp continuous_swap)))))
    have hT2_cont : Continuous (Function.uncurry T2) :=
      Continuous.mul ((continuous_tentCutoff R).comp continuous_fst)
        (Continuous.mul ((continuous_tentCutoff R).comp continuous_snd)
          (Continuous.add
            (Continuous.mul
              (Continuous.const_mul
                (Continuous.pow (hw_c.comp hpack_cont) 4) 5)
              (Continuous.pow (hw1_c.comp hpack_cont) 2))
            (Continuous.mul
              (Continuous.pow (hw_c.comp hpack_cont) 5)
              (hw11_c.comp hpack_cont))))
    have hT1_int : Integrable (Function.uncurry T1) (volume.prod volume) := by
      refine hT1_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -2 * R) (b := 2 * R)).prod
            (isCompact_Icc (a := -2 * R) (b := 2 * R)))
          fun ⟨x₁, x₀⟩ h ↦ ?_)
      rw [Function.mem_support] at h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> by_contra! hlt <;> simp only at hlt
      · exact h (by simp [Function.uncurry, T1, tentCutoff_eq_zero_of_abs_ge hR0
          (by rw [abs_of_nonpos (by linarith)]; linarith)])
      · exact h (by simp [Function.uncurry, T1, tentCutoff_eq_zero_of_abs_ge hR0
          (by rw [abs_of_nonneg (by linarith)]; linarith)])
      · exact h (by simp [Function.uncurry, T1, tentCutoff_eq_zero_of_abs_ge hR0
          (by rw [abs_of_nonpos (by linarith)]; linarith)])
      · exact h (by simp [Function.uncurry, T1, tentCutoff_eq_zero_of_abs_ge hR0
          (by rw [abs_of_nonneg (by linarith)]; linarith)])
    have hT2_int : Integrable (Function.uncurry T2) (volume.prod volume) := by
      refine hT2_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -2 * R) (b := 2 * R)).prod
            (isCompact_Icc (a := -2 * R) (b := 2 * R)))
          fun ⟨x₀, x₁⟩ h ↦ ?_)
      rw [Function.mem_support] at h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · by_contra! hlt; simp only at hlt
        have ht0 : tentCutoff R x₀ = 0 := tentCutoff_eq_zero_of_abs_ge hR0
          (by rw [abs_of_nonpos (by linarith)]; linarith)
        exact h (by simp [Function.uncurry, T2, ht0])
      · by_contra! hlt; simp only at hlt
        have ht0 : tentCutoff R x₀ = 0 := tentCutoff_eq_zero_of_abs_ge hR0
          (by rw [abs_of_nonneg (by linarith)]; linarith)
        exact h (by simp [Function.uncurry, T2, ht0])
      · by_contra! hlt; simp only at hlt
        have ht1 : tentCutoff R x₁ = 0 := tentCutoff_eq_zero_of_abs_ge hR0
          (by rw [abs_of_nonpos (by linarith)]; linarith)
        exact h (by simp [Function.uncurry, T2, ht1])
      · by_contra! hlt; simp only at hlt
        have ht1 : tentCutoff R x₁ = 0 := tentCutoff_eq_zero_of_abs_ge hR0
          (by rw [abs_of_nonneg (by linarith)]; linarith)
        exact h (by simp [Function.uncurry, T2, ht1])
    have hT1_swap : Integrable (fun p : ℝ × ℝ ↦ T1 p.2 p.1) (volume.prod volume) :=
      (Measure.measurePreserving_swap (μ := volume)
        (ν := volume)).integrable_comp_of_integrable hT1_int
    have hsum_prod : (∫ x₀ : ℝ, ∫ x₁ : ℝ, Fseq n (pack (x₀, x₁))) =
        (∫ x₁ : ℝ, ∫ x₀ : ℝ, T1 x₁ x₀) + (∫ x₀ : ℝ, ∫ x₁ : ℝ, T2 x₀ x₁) := by
      have hcongr : (∫ x₀ : ℝ, ∫ x₁ : ℝ, Fseq n (pack (x₀, x₁))) =
          ∫ x₀ : ℝ, ∫ x₁ : ℝ, (T1 x₁ x₀ + T2 x₀ x₁) := by
        refine integral_congr_ae (.of_forall fun x₀ ↦ integral_congr_ae (.of_forall fun x₁ ↦ ?_))
        exact hsplit_F x₀ x₁
      have hsum_int : Integrable (fun p : ℝ × ℝ ↦ T1 p.2 p.1 + T2 p.1 p.2) (volume.prod volume) :=
        hT1_swap.add hT2_int
      have hadd := integral_add hT1_swap hT2_int
      have hT2_int' : Integrable (fun p : ℝ × ℝ ↦ T2 p.1 p.2) (volume.prod volume) := hT2_int
      dsimp only [Pi.add_apply, Function.uncurry] at hadd
      rw [hcongr, ← integral_prod _ hsum_int, hadd,
        integral_prod _ hT1_swap, integral_prod _ hT2_int',
        integral_integral_swap hT1_int]
    rw [hsum_prod]
    -- Evaluate inner 1D integrals via `integral_tentCutoff_ibp_1d`
    have hinner1 : ∀ x₁ : ℝ, (∫ x₀ : ℝ, T1 x₁ x₀) =
        tentCutoff R x₁ *
          (-(R⁻¹ * ∫ x₀ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))) +
            R⁻¹ * ∫ x₀ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))) := by
      intro x₁
      dsimp only [T1]
      rw [integral_const_mul]
      congr 1
      refine integral_tentCutoff_ibp_1d
        (w := fun x₀ ↦ w (pack (x₀, x₁)))
        (w' := fun x₀ ↦ w0 (pack (x₀, x₁)))
        (w'' := fun x₀ ↦ w00 (pack (x₀, x₁)))
        (fun x₀ ↦ by
          have hd := hasDerivAt_circleExtensionReal_zero hM hu_m hu_bdd (pack (x₀, x₁))
          have hc0 : pack (x₀, x₁) 0 = x₀ := rfl
          have hc1 : pack (x₀, x₁) 1 = x₁ := rfl
          rw [hc0, hc1] at hd; exact hd)
        (fun x₀ ↦ by
          have hd := hasDerivAt_circleExtensionPartial0_zero hM hu_m hu_bdd (pack (x₀, x₁))
          have hc0 : pack (x₀, x₁) 0 = x₀ := rfl
          have hc1 : pack (x₀, x₁) 1 = x₁ := rfl
          rw [hc0, hc1] at hd; exact hd)
        (hw00_c.comp (hpack_cont.comp (continuous_id.prodMk continuous_const))) hR0
    have hinner2 : ∀ x₀ : ℝ, (∫ x₁ : ℝ, T2 x₀ x₁) =
        tentCutoff R x₀ *
          (-(R⁻¹ * ∫ x₁ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))) +
            R⁻¹ * ∫ x₁ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))) := by
      intro x₀
      dsimp only [T2]
      rw [integral_const_mul]
      congr 1
      refine integral_tentCutoff_ibp_1d
        (w := fun x₁ ↦ w (pack (x₀, x₁)))
        (w' := fun x₁ ↦ w1 (pack (x₀, x₁)))
        (w'' := fun x₁ ↦ w11 (pack (x₀, x₁)))
        (fun x₁ ↦ by
          have hd := hasDerivAt_circleExtensionReal_one hM hu_m hu_bdd (pack (x₀, x₁))
          have hc0 : pack (x₀, x₁) 0 = x₀ := rfl
          have hc1 : pack (x₀, x₁) 1 = x₁ := rfl
          rw [hc0, hc1] at hd; exact hd)
        (fun x₁ ↦ by
          have hd := hasDerivAt_circleExtensionPartial1_one hM hu_m hu_bdd (pack (x₀, x₁))
          have hc0 : pack (x₀, x₁) 0 = x₀ := rfl
          have hc1 : pack (x₀, x₁) 1 = x₁ := rfl
          rw [hc0, hc1] at hd; exact hd)
        (hw11_c.comp (hpack_cont.comp (continuous_const.prodMk continuous_id))) hR0
    simp_rw [hinner1, hinner2]
    -- Bound each of the two outer integrals by `2 * (2π M) * R⁻¹ * ∬_{[-2R, 2R]^2} |w|^5`
    have hbox_w5 : (∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5) ≤
        Real.sqrt R * (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6) +
          16 * ((Real.sqrt R) ^ 5)⁻¹ * R ^ 2 := by
      have hw5_cont : Continuous (fun p : ℝ × ℝ ↦ |w (pack p)| ^ 5) :=
        (hw_c.comp hpack_cont).abs.pow 5
      have hw6_cont : Continuous (fun p : ℝ × ℝ ↦ w (pack p) ^ 6) :=
        (hw_c.comp hpack_cont).pow 6
      have hpt_le : ∀ x₀ x₁ : ℝ,
          |w (pack (x₀, x₁))| ^ 5 ≤
            Real.sqrt R * w (pack (x₀, x₁)) ^ 6 + ((Real.sqrt R) ^ 5)⁻¹ := by
        intro x₀ x₁
        have h := abs_pow_five_le_sqrt_mul_pow_six_add (abs_nonneg (w (pack (x₀, x₁)))) hR1
        rwa [show |w (pack (x₀, x₁))| ^ 6 = w (pack (x₀, x₁)) ^ 6 by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs] ] at h
      have h_integrand : Continuous (fun p : ℝ × ℝ ↦
          Real.sqrt R * w (pack p) ^ 6 + ((Real.sqrt R) ^ 5)⁻¹) :=
        Continuous.add (Continuous.const_mul hw6_cont _) continuous_const
      have h1 : (∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5) ≤
          ∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R),
            (Real.sqrt R * w (pack (x₀, x₁)) ^ 6 + ((Real.sqrt R) ^ 5)⁻¹) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x₀ x₁ ↦ |w (pack (x₀, x₁))| ^ 5) hw5_cont (-2 * R) (2 * R)).intervalIntegrable
            (-2 * R) (2 * R))
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x₀ x₁ ↦ Real.sqrt R * w (pack (x₀, x₁)) ^ 6 + ((Real.sqrt R) ^ 5)⁻¹)
            h_integrand (-2 * R) (2 * R)).intervalIntegrable
            (-2 * R) (2 * R))
          fun x₀ _ ↦ intervalIntegral.integral_mono_on (by linarith)
            ((hw5_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
            ((h_integrand.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
            fun x₁ _ ↦ hpt_le x₀ x₁
      have hbox_w6 : (∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R), w (pack (x₀, x₁)) ^ 6) ≤
          ∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6 := by
        rw [← hpack_mp.integral_comp' (fun ξ ↦ w ξ ^ 6), Measure.volume_eq_prod ℝ ℝ]
        have hw6_prod : Integrable (fun p : ℝ × ℝ ↦ w (pack p) ^ 6) (volume.prod volume) :=
          hpack_mp.integrable_comp_of_integrable hw6_int
        simp_rw [intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
        rw [← MeasureTheory.setIntegral_prod _ hw6_prod.integrableOn]
        exact MeasureTheory.setIntegral_le_integral hw6_prod
          (ae_of_all _ fun p ↦ show 0 ≤ w (pack p) ^ 6 from by
            have hsq : w (pack p) ^ 6 = (w (pack p) ^ 2) ^ 3 := by ring
            rw [hsq]; positivity)
      have hconst_box : (∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R),
          ((Real.sqrt R) ^ 5)⁻¹) = 16 * ((Real.sqrt R) ^ 5)⁻¹ * R ^ 2 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hsplit_rhs : (∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R),
          (Real.sqrt R * w (pack (x₀, x₁)) ^ 6 + ((Real.sqrt R) ^ 5)⁻¹)) =
          Real.sqrt R *
            (∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R), w (pack (x₀, x₁)) ^ 6) +
            ∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R), ((Real.sqrt R) ^ 5)⁻¹ := by
        have hint_a : ∀ x₀ : ℝ, IntervalIntegrable
            (fun x₁ ↦ Real.sqrt R * w (pack (x₀, x₁)) ^ 6) volume (-2 * R) (2 * R) := fun x₀ ↦
          ((hw6_cont.comp (continuous_const.prodMk continuous_id)).const_mul
            _).intervalIntegrable _ _
        have hint_b : ∀ x₀ : ℝ, IntervalIntegrable
            (fun _ : ℝ ↦ ((Real.sqrt R) ^ 5)⁻¹) volume (-2 * R) (2 * R) := fun _ ↦
          continuous_const.intervalIntegrable _ _
        have hint_ab : ∀ x₀ : ℝ,
            (∫ x₁ in (-2 * R)..(2 * R),
              (Real.sqrt R * w (pack (x₀, x₁)) ^ 6 + ((Real.sqrt R) ^ 5)⁻¹)) =
            Real.sqrt R * (∫ x₁ in (-2 * R)..(2 * R), w (pack (x₀, x₁)) ^ 6) +
              (∫ x₁ in (-2 * R)..(2 * R), ((Real.sqrt R) ^ 5)⁻¹) := fun x₀ ↦ by
          rw [intervalIntegral.integral_add (hint_a x₀) (hint_b x₀),
            intervalIntegral.integral_const_mul]
        simp_rw [hint_ab]
        rw [intervalIntegral.integral_add
          (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x₀ x₁ ↦ w (pack (x₀, x₁)) ^ 6) hw6_cont (-2 * R) (2 * R)).const_mul
            _).intervalIntegrable (-2 * R) (2 * R))
          (continuous_const.intervalIntegrable (-2 * R) (2 * R)),
          intervalIntegral.integral_const_mul]
      rw [hsplit_rhs, hconst_box] at h1
      have hsR_nn : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
      linarith [mul_le_mul_of_nonneg_left hbox_w6 hsR_nn]
    -- Bound the `x₁`-integral and `x₀`-integral using `|w0|, |w1| ≤ 2π M` and `hbox_w5`
    have hb1 : |∫ x₁ : ℝ, tentCutoff R x₁ *
        (-(R⁻¹ * ∫ x₀ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))) +
          R⁻¹ * ∫ x₀ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁)))| ≤
        2 * (2 * Real.pi * M) * R⁻¹ *
          (∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5) := by
      -- Support in `Ioc (-2R) (2R)`
      let g1 : ℝ → ℝ := fun x₁ ↦ tentCutoff R x₁ *
        (-(R⁻¹ * ∫ x₀ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))) +
          R⁻¹ * ∫ x₀ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁)))
      have hg1_supp : g1 = (Ioc (-2 * R) (2 * R)).indicator g1 := by
        ext x₁; by_cases hx : x₁ ∈ Ioc (-2 * R) (2 * R)
        · exact (indicator_of_mem hx g1).symm
        · have hnot : x₁ ∉ Ioc (-2 * R) (2 * R) := hx
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
          have habs : 2 * R ≤ |x₁| := by
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          rw [indicator_of_notMem hnot]
          dsimp only [g1]
          rw [tentCutoff_eq_zero_of_abs_ge hR0 habs, zero_mul]
      change |∫ x₁ : ℝ, g1 x₁| ≤ _
      rw [hg1_supp, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
      have hpt_g1 : ∀ x₁ ∈ Icc (-2 * R) (2 * R),
          |g1 x₁| ≤ 2 * (2 * Real.pi * M) * R⁻¹ *
            ∫ x₀ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5 := by
        intro x₁ _
        dsimp only [g1]
        rw [abs_mul, abs_of_nonneg (tentCutoff_nonneg R x₁)]
        have hsub_le :
            |-(R⁻¹ * ∫ x₀ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))) +
              R⁻¹ * ∫ x₀ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))| ≤
            R⁻¹ * (∫ x₀ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5 * (2 * Real.pi * M)) +
            R⁻¹ * (∫ x₀ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5 * (2 * Real.pi * M)) := by
          have htri := abs_add_le
            (-(R⁻¹ * ∫ x₀ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))))
            (R⁻¹ * ∫ x₀ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁)))
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR0)] at htri
          have ha_le : |∫ x₀ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))| ≤
              ∫ x₀ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5 * (2 * Real.pi * M) := by
            refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
            refine intervalIntegral.integral_mono_on (by linarith)
              ((((hw_c.comp (hpack_cont.comp (continuous_id.prodMk continuous_const))).pow 5).mul
                (hw0_c.comp (hpack_cont.comp
                  (continuous_id.prodMk continuous_const)))).abs.intervalIntegrable (-2 * R) (-R))
              ((((hw_c.comp (hpack_cont.comp
                (continuous_id.prodMk continuous_const))).abs.pow 5).mul
                continuous_const).intervalIntegrable (-2 * R) (-R))
              fun x₀ _ ↦ ?_
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (abs_circleExtensionPartial_le hM hu_bdd _).1
              (pow_nonneg (abs_nonneg _) 5)
          have hb_le : |∫ x₀ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))| ≤
              ∫ x₀ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5 * (2 * Real.pi * M) := by
            refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
            refine intervalIntegral.integral_mono_on (by linarith)
              ((((hw_c.comp (hpack_cont.comp (continuous_id.prodMk continuous_const))).pow 5).mul
                (hw0_c.comp (hpack_cont.comp
                  (continuous_id.prodMk continuous_const)))).abs.intervalIntegrable R (2 * R))
              ((((hw_c.comp (hpack_cont.comp
                (continuous_id.prodMk continuous_const))).abs.pow 5).mul
                continuous_const).intervalIntegrable R (2 * R))
              fun x₀ _ ↦ ?_
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (abs_circleExtensionPartial_le hM hu_bdd _).1
              (pow_nonneg (abs_nonneg _) 5)
          linarith [mul_le_mul_of_nonneg_left ha_le (inv_nonneg.mpr hR0.le),
            mul_le_mul_of_nonneg_left hb_le (inv_nonneg.mpr hR0.le)]
        have hdom_x₀ : (∫ x₀ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5) +
            (∫ x₀ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5) ≤
            ∫ x₀ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5 := by
          have hw5_1d : Continuous (fun x₀ ↦ |w (pack (x₀, x₁))| ^ 5) :=
            ((hw_c.comp (hpack_cont.comp (continuous_id.prodMk continuous_const))).abs.pow 5)
          rw [← intervalIntegral.integral_add_adjacent_intervals
                (hw5_1d.intervalIntegrable (-2 * R) R) (hw5_1d.intervalIntegrable R (2 * R)),
              ← intervalIntegral.integral_add_adjacent_intervals
                (hw5_1d.intervalIntegrable (-2 * R) (-R)) (hw5_1d.intervalIntegrable (-R) R)]
          have hmid_nn : 0 ≤ ∫ x₀ in (-R)..R, |w (pack (x₀, x₁))| ^ 5 :=
            intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ pow_nonneg (abs_nonneg _) 5
          linarith
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at hsub_le
        have hC_nn : 0 ≤ 2 * Real.pi * M := by positivity
        have hsub2 :
            R⁻¹ * ((∫ x₀ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5) * (2 * Real.pi * M)) +
            R⁻¹ * ((∫ x₀ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5) * (2 * Real.pi * M)) ≤
            2 * (2 * Real.pi * M) * R⁻¹ *
              ∫ x₀ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5 := by
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdom_x₀ hC_nn)
            (inv_nonneg.mpr hR0.le)
          set I1 := ∫ x₀ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5
          set I2 := ∫ x₀ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5
          set I3 := ∫ x₀ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5
          have h2 : R⁻¹ * ((I1 + I2) * (2 * Real.pi * M)) =
              R⁻¹ * (I1 * (2 * Real.pi * M)) + R⁻¹ * (I2 * (2 * Real.pi * M)) := by ring
          have h3 : R⁻¹ * (I3 * (2 * Real.pi * M)) ≤ 2 * (2 * Real.pi * M) * R⁻¹ * I3 := by
            have hI3_nn : 0 ≤ I3 :=
              intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ pow_nonneg (abs_nonneg _) 5
            have hR_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
            nlinarith [mul_nonneg hC_nn (mul_nonneg hR_nn hI3_nn)]
          linarith
        calc
          tentCutoff R x₁ *
              |-(R⁻¹ * ∫ x₀ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))) +
                R⁻¹ * ∫ x₀ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w0 (pack (x₀, x₁))|
            ≤ 1 * (2 * (2 * Real.pi * M) * R⁻¹ *
                ∫ x₀ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5) :=
              mul_le_mul (tentCutoff_le_one R x₁) (hsub_le.trans hsub2) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hg1_cont : Continuous g1 := by
        dsimp only [g1]
        refine (continuous_tentCutoff R).mul (Continuous.add ?_ ?_)
        · refine (continuous_const.mul ?_).neg
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (((hw_c.comp (hpack_cont.comp continuous_swap)).pow 5).mul
              (hw0_c.comp (hpack_cont.comp continuous_swap))) (-2 * R) (-R)
        · refine continuous_const.mul ?_
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (((hw_c.comp (hpack_cont.comp continuous_swap)).pow 5).mul
              (hw0_c.comp (hpack_cont.comp continuous_swap))) R (2 * R)
      have hw5_cont : Continuous (fun p : ℝ × ℝ ↦ |w (pack p)| ^ 5) :=
        (hw_c.comp hpack_cont).abs.pow 5
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      refine (intervalIntegral.integral_mono_on (by linarith)
        (hg1_cont.abs.intervalIntegrable (-2 * R) (2 * R))
        (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x₁ x₀ ↦ |w (pack (x₀, x₁))| ^ 5)
          (hw5_cont.comp continuous_swap) (-2 * R) (2 * R)).const_mul _).intervalIntegrable
            (-2 * R) (2 * R))
        hpt_g1).trans ?_
      have hw5_sq : Integrable (Function.uncurry fun x₁ x₀ ↦ |w (pack (x₀, x₁))| ^ 5)
          ((volume.restrict (Ioc (-2 * R) (2 * R))).prod
            (volume.restrict (Ioc (-2 * R) (2 * R)))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact ((hw5_cont.comp continuous_swap).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [intervalIntegral.integral_const_mul]
      refine le_of_eq (congr_arg (2 * (2 * Real.pi * M) * R⁻¹ * ·) ?_)
      simp_rw [intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
      exact MeasureTheory.integral_integral_swap hw5_sq
    have hb2 : |∫ x₀ : ℝ, tentCutoff R x₀ *
        (-(R⁻¹ * ∫ x₁ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))) +
          R⁻¹ * ∫ x₁ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁)))| ≤
        2 * (2 * Real.pi * M) * R⁻¹ *
          (∫ x₀ in (-2 * R)..(2 * R), ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5) := by
      let g2 : ℝ → ℝ := fun x₀ ↦ tentCutoff R x₀ *
        (-(R⁻¹ * ∫ x₁ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))) +
          R⁻¹ * ∫ x₁ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁)))
      have hg2_supp : g2 = (Ioc (-2 * R) (2 * R)).indicator g2 := by
        ext x₀; by_cases hx : x₀ ∈ Ioc (-2 * R) (2 * R)
        · exact (indicator_of_mem hx g2).symm
        · have hnot : x₀ ∉ Ioc (-2 * R) (2 * R) := hx
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
          have habs : 2 * R ≤ |x₀| := by
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          rw [indicator_of_notMem hnot]
          dsimp only [g2]
          rw [tentCutoff_eq_zero_of_abs_ge hR0 habs, zero_mul]
      change |∫ x₀ : ℝ, g2 x₀| ≤ _
      rw [hg2_supp, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
      have hpt_g2 : ∀ x₀ ∈ Icc (-2 * R) (2 * R),
          |g2 x₀| ≤ 2 * (2 * Real.pi * M) * R⁻¹ *
            ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5 := by
        intro x₀ _
        dsimp only [g2]
        rw [abs_mul, abs_of_nonneg (tentCutoff_nonneg R x₀)]
        have hsub_le :
            |-(R⁻¹ * ∫ x₁ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))) +
              R⁻¹ * ∫ x₁ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))| ≤
            R⁻¹ * (∫ x₁ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5 * (2 * Real.pi * M)) +
            R⁻¹ * (∫ x₁ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5 * (2 * Real.pi * M)) := by
          have htri := abs_add_le
            (-(R⁻¹ * ∫ x₁ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))))
            (R⁻¹ * ∫ x₁ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁)))
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR0)] at htri
          have ha_le : |∫ x₁ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))| ≤
              ∫ x₁ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5 * (2 * Real.pi * M) := by
            refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
            refine intervalIntegral.integral_mono_on (by linarith)
              ((((hw_c.comp (hpack_cont.comp (continuous_const.prodMk continuous_id))).pow 5).mul
                (hw1_c.comp (hpack_cont.comp
                  (continuous_const.prodMk continuous_id)))).abs.intervalIntegrable (-2 * R) (-R))
              ((((hw_c.comp (hpack_cont.comp
                (continuous_const.prodMk continuous_id))).abs.pow 5).mul
                continuous_const).intervalIntegrable (-2 * R) (-R))
              fun x₁ _ ↦ ?_
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (abs_circleExtensionPartial_le hM hu_bdd _).2
              (pow_nonneg (abs_nonneg _) 5)
          have hb_le : |∫ x₁ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))| ≤
              ∫ x₁ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5 * (2 * Real.pi * M) := by
            refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
            refine intervalIntegral.integral_mono_on (by linarith)
              ((((hw_c.comp (hpack_cont.comp (continuous_const.prodMk continuous_id))).pow 5).mul
                (hw1_c.comp (hpack_cont.comp
                  (continuous_const.prodMk continuous_id)))).abs.intervalIntegrable R (2 * R))
              ((((hw_c.comp (hpack_cont.comp
                (continuous_const.prodMk continuous_id))).abs.pow 5).mul
                continuous_const).intervalIntegrable R (2 * R))
              fun x₁ _ ↦ ?_
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (abs_circleExtensionPartial_le hM hu_bdd _).2
              (pow_nonneg (abs_nonneg _) 5)
          linarith [mul_le_mul_of_nonneg_left ha_le (inv_nonneg.mpr hR0.le),
            mul_le_mul_of_nonneg_left hb_le (inv_nonneg.mpr hR0.le)]
        have hdom_x₁ : (∫ x₁ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5) +
            (∫ x₁ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5) ≤
            ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5 := by
          have hw5_1d : Continuous (fun x₁ ↦ |w (pack (x₀, x₁))| ^ 5) :=
            ((hw_c.comp (hpack_cont.comp (continuous_const.prodMk continuous_id))).abs.pow 5)
          rw [← intervalIntegral.integral_add_adjacent_intervals
                (hw5_1d.intervalIntegrable (-2 * R) R) (hw5_1d.intervalIntegrable R (2 * R)),
              ← intervalIntegral.integral_add_adjacent_intervals
                (hw5_1d.intervalIntegrable (-2 * R) (-R)) (hw5_1d.intervalIntegrable (-R) R)]
          have hmid_nn : 0 ≤ ∫ x₁ in (-R)..R, |w (pack (x₀, x₁))| ^ 5 :=
            intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ pow_nonneg (abs_nonneg _) 5
          linarith
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at hsub_le
        have hC_nn : 0 ≤ 2 * Real.pi * M := by positivity
        have hsub2 : R⁻¹ * ((∫ x₁ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5) * (2 * Real.pi * M)) +
            R⁻¹ * ((∫ x₁ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5) * (2 * Real.pi * M)) ≤
            2 * (2 * Real.pi * M) * R⁻¹ *
              ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5 := by
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdom_x₁ hC_nn)
            (inv_nonneg.mpr hR0.le)
          set I1 := ∫ x₁ in (-2 * R)..(-R), |w (pack (x₀, x₁))| ^ 5
          set I2 := ∫ x₁ in R..(2 * R), |w (pack (x₀, x₁))| ^ 5
          set I3 := ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5
          have h2 : R⁻¹ * ((I1 + I2) * (2 * Real.pi * M)) =
              R⁻¹ * (I1 * (2 * Real.pi * M)) + R⁻¹ * (I2 * (2 * Real.pi * M)) := by ring
          have h3 : R⁻¹ * (I3 * (2 * Real.pi * M)) ≤ 2 * (2 * Real.pi * M) * R⁻¹ * I3 := by
            have hI3_nn : 0 ≤ I3 :=
              intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ pow_nonneg (abs_nonneg _) 5
            have hR_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
            nlinarith [mul_nonneg hC_nn (mul_nonneg hR_nn hI3_nn)]
          linarith
        calc
          tentCutoff R x₀ *
              |-(R⁻¹ * ∫ x₁ in (-2 * R)..(-R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))) +
                R⁻¹ * ∫ x₁ in R..(2 * R), w (pack (x₀, x₁)) ^ 5 * w1 (pack (x₀, x₁))|
            ≤ 1 * (2 * (2 * Real.pi * M) * R⁻¹ *
                ∫ x₁ in (-2 * R)..(2 * R), |w (pack (x₀, x₁))| ^ 5) :=
              mul_le_mul (tentCutoff_le_one R x₀) (hsub_le.trans hsub2) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hg2_cont : Continuous g2 := by
        dsimp only [g2]
        refine (continuous_tentCutoff R).mul (Continuous.add ?_ ?_)
        · refine (continuous_const.mul ?_).neg
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (((hw_c.comp hpack_cont).pow 5).mul (hw1_c.comp hpack_cont)) (-2 * R) (-R)
        · refine continuous_const.mul ?_
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (((hw_c.comp hpack_cont).pow 5).mul (hw1_c.comp hpack_cont)) R (2 * R)
      have hw5_cont : Continuous (fun p : ℝ × ℝ ↦ |w (pack p)| ^ 5) :=
        (hw_c.comp hpack_cont).abs.pow 5
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      refine (intervalIntegral.integral_mono_on (by linarith)
        (hg2_cont.abs.intervalIntegrable (-2 * R) (2 * R))
        (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x₀ x₁ ↦ |w (pack (x₀, x₁))| ^ 5)
          hw5_cont (-2 * R) (2 * R)).const_mul _).intervalIntegrable (-2 * R) (2 * R))
        hpt_g2).trans ?_
      rw [intervalIntegral.integral_const_mul]
    have hsum_abs := (abs_add_le _ _).trans (add_le_add hb1 hb2)
    have hcoeff_nn : 0 ≤ 4 * (2 * Real.pi * M) * R⁻¹ := by positivity
    have hmul_box := mul_le_mul_of_nonneg_left hbox_w5 hcoeff_nn
    have hsR_sq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR0.le
    have h_alg : 4 * (2 * Real.pi * M) * R⁻¹ *
        (Real.sqrt R * (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6) +
          16 * ((Real.sqrt R) ^ 5)⁻¹ * R ^ 2) =
        4 * (2 * Real.pi * M) *
          ((Real.sqrt R)⁻¹ * (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6) +
            16 * ((Real.sqrt R) ^ 5)⁻¹ * R) := by
      have hsR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR0).ne'
      have h1 : R⁻¹ * Real.sqrt R = (Real.sqrt R)⁻¹ := by
        calc
          R⁻¹ * Real.sqrt R = (Real.sqrt R * Real.sqrt R)⁻¹ * Real.sqrt R := by
            conv_lhs => arg 1; arg 1; rw [← hsR_sq]
          _ = (Real.sqrt R)⁻¹ := by field_simp [hsR_ne]
      have h2 : R⁻¹ * R ^ 2 = R := by
        have hR_ne : R ≠ 0 := hR0.ne'
        field_simp [hR_ne]
      calc
        4 * (2 * Real.pi * M) * R⁻¹ *
            (Real.sqrt R * (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6) +
              16 * ((Real.sqrt R) ^ 5)⁻¹ * R ^ 2)
          = 4 * (2 * Real.pi * M) *
              ((R⁻¹ * Real.sqrt R) * (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6) +
                16 * ((Real.sqrt R) ^ 5)⁻¹ * (R⁻¹ * R ^ 2)) := by ring
        _ = 4 * (2 * Real.pi * M) *
              ((Real.sqrt R)⁻¹ * (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6) +
                16 * ((Real.sqrt R) ^ 5)⁻¹ * R) := by rw [h1, h2]
    linarith
  -- Let `n → ∞`: RHS `→ 0`
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      4 * (2 * Real.pi * M) *
        ((Real.sqrt (n + 1 : ℝ))⁻¹ * (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6) +
          16 * ((Real.sqrt (n + 1 : ℝ)) ^ 5)⁻¹ * (n + 1 : ℝ))) atTop (nhds 0) := by
    have hs_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht1 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ))⁻¹ *
        (∫ ξ : EuclideanSpace ℝ (Fin 2), w ξ ^ 6)) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hs_top).mul_const _
    have ht2 : Tendsto (fun n : ℕ ↦ 16 * ((Real.sqrt (n + 1 : ℝ)) ^ 5)⁻¹ * (n + 1 : ℝ))
        atTop (nhds 0) := by
      have heq : (fun n : ℕ ↦ 16 * ((Real.sqrt (n + 1 : ℝ)) ^ 5)⁻¹ * (n + 1 : ℝ)) =
          fun n : ℕ ↦ 16 * ((Real.sqrt (n + 1 : ℝ)) ^ 3)⁻¹ := by
        ext n
        have hR0 : (0 : ℝ) < n + 1 := by positivity
        have hsR_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hR0).ne'
        have hR_eq : (n + 1 : ℝ) = Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) :=
          (Real.mul_self_sqrt hR0.le).symm
        have hpow : (Real.sqrt (n + 1 : ℝ)) ^ 5 =
            (Real.sqrt (n + 1 : ℝ)) ^ 3 * (n + 1 : ℝ) := by
          calc
            (Real.sqrt (n + 1 : ℝ)) ^ 5
              = (Real.sqrt (n + 1 : ℝ)) ^ 3 *
                  (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ)) := by ring
            _ = (Real.sqrt (n + 1 : ℝ)) ^ 3 * (n + 1 : ℝ) := by
                  rw [Real.mul_self_sqrt hR0.le]
        rw [hpow]
        field_simp [hsR_ne]
      rw [heq]
      have hpow3 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ)) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hs_top
      simpa using (tendsto_inv_atTop_zero.comp hpow3).const_mul 16
    simpa using ((ht1.add ht2).const_mul (4 * (2 * Real.pi * M)))
  have habs_lim : Tendsto (fun n : ℕ ↦ |∫ ξ : EuclideanSpace ℝ (Fin 2), Fseq n ξ|)
      atTop (nhds |∫ ξ : EuclideanSpace ℝ (Fin 2), G ξ|) :=
    hF_lim.abs
  have hle0 : |∫ ξ : EuclideanSpace ℝ (Fin 2), G ξ| ≤ 0 :=
    le_of_tendsto_of_tendsto' habs_lim hrhs_lim hF_bound
  exact abs_nonpos_iff.mp hle0

/-- **Foschi identity** (`arXiv:2304.02345`, Section 2, Steps 3–4, lines 142–145):
for every bounded measurable real-valued antipodal `u : ℝ → ℝ`,
`∫ x, (‖x‖^2 - 1) (T(u^{⊗ 3}) x).re^2 = (4 / 5) ∫ x, (T(u^{⊗ 3}) x).re^2`. -/
theorem integral_sq_sub_one_mul_triplePushforward_sq_eq {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ)
    (hu_anti : ∀ θ, u (θ + Real.pi) = u θ) (hu_bdd : ∀ θ, |u θ| ≤ M) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        (‖x‖ ^ 2 - 1) *
          (triplePushforward (fun θ ↦ (u (θ 0) * u (θ 1) * u (θ 2) : ℂ)) x).re ^ 2 =
      (4 / 5 : ℝ) *
        ∫ x : EuclideanSpace ℝ (Fin 2),
          (triplePushforward (fun θ ↦ (u (θ 0) * u (θ 1) * u (θ 2) : ℂ)) x).re ^ 2 := by
  let U3 : (Fin 3 → ℝ) → ℂ := fun θ ↦ (u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)
  have hU3_ofReal : U3 = fun θ ↦ ((u (θ 0) * u (θ 1) * u (θ 2) : ℝ) : ℂ) := by
    ext θ; dsimp only [U3]; push_cast; ring
  change ∫ x : EuclideanSpace ℝ (Fin 2), (‖x‖ ^ 2 - 1) * (triplePushforward U3 x).re ^ 2 =
    (4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2
  obtain ⟨hU3_m, hU3_per, hU3_bdd⟩ := tensorCube3_props hM hu_m hu_per hu_bdd
  obtain ⟨hTU_int, hTU_L2⟩ :=
    integrable_and_memLp_triplePushforward_of_bdd (by positivity) hU3_m hU3_per hU3_bdd
  have hsq_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (triplePushforward U3 x).re ^ 2) volume := by
    have hL2 := (memLp_two_iff_integrable_sq_norm hTU_int.1).mp hTU_L2
    refine hL2.mono' (hTU_int.1.re.pow 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hre_le : |(triplePushforward U3 x).re| ≤ ‖triplePushforward U3 x‖ :=
      Complex.abs_re_le_norm _
    calc
      (triplePushforward U3 x).re ^ 2 = |(triplePushforward U3 x).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖triplePushforward U3 x‖ ^ 2 := by gcongr
  have hnorm_sq_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x‖ ^ 2 * (triplePushforward U3 x).re ^ 2) volume := by
    refine (hsq_int.const_mul 9).mono'
      (((continuous_norm.pow 2).aestronglyMeasurable).mul (hTU_int.1.re.pow 2)) ?_
    filter_upwards [norm_triplePushforward_re_sq_ae_le (by positivity) hU3_bdd] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hx
  have hsub_eq : (∫ x : EuclideanSpace ℝ (Fin 2),
      (‖x‖ ^ 2 - 1) * (triplePushforward U3 x).re ^ 2) =
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * (triplePushforward U3 x).re ^ 2) -
        ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by
    rw [← integral_sub hnorm_sq_int hsq_int]
    refine integral_congr_ae (.of_forall fun _ ↦ by ring)
  -- Express `∫ x, (T U3 x).re^2` via `integral_norm_circleExtension_pow_six_eq`
  have hpl6 := integral_norm_circleExtension_pow_six_eq (g := fun θ ↦ (u θ : ℂ)) hM
    (Complex.measurable_ofReal.comp hu_m) (fun θ ↦ by simp [hu_per])
    (fun θ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hu_bdd θ)
  have hpl6_re : (∫ ξ : EuclideanSpace ℝ (Fin 2), circleExtensionReal u ξ ^ 6) =
      (2 * Real.pi) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by
    have hL : (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension (fun θ ↦ (u θ : ℂ)) ξ‖ ^ 6) =
        ∫ ξ : EuclideanSpace ℝ (Fin 2), circleExtensionReal u ξ ^ 6 := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [circleExtension_ofReal_antipodal_eq hM hu_m hu_bdd hu_anti ξ,
        Complex.norm_real, Real.norm_eq_abs,
        show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
    have hR : (∫ x : EuclideanSpace ℝ (Fin 2), ‖triplePushforward U3 x‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have him0 : (triplePushforward U3 x).im = 0 := by
        rw [hU3_ofReal]
        exact triplePushforward_ofReal_im_eq_zero (fun θ ↦ u (θ 0) * u (θ 1) * u (θ 2)) x
      rw [Complex.sq_norm, Complex.normSq_apply, him0]; ring
    rw [hL, hR] at hpl6
    exact hpl6
  have h1 := integral_norm_sq_mul_triplePushforward_re_sq_eq hM hu_m hu_per hu_anti hu_bdd
  have h2 := five_mul_integral_grad_sq_eq_integral_pow_six hM hu_m hu_per hu_anti hu_bdd
  have h2pi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [hsub_eq, h1]
  have hA : 5 * (∫ ξ : EuclideanSpace ℝ (Fin 2),
      circleExtensionReal u ξ ^ 4 *
        (circleExtensionPartial0 u ξ ^ 2 + circleExtensionPartial1 u ξ ^ 2)) =
      (2 * Real.pi) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by
    rw [h2, hpl6_re]
  calc
    ((2 * Real.pi) ^ 2)⁻¹ *
        (9 * ∫ ξ : EuclideanSpace ℝ (Fin 2),
          circleExtensionReal u ξ ^ 4 *
            (circleExtensionPartial0 u ξ ^ 2 + circleExtensionPartial1 u ξ ^ 2)) -
        ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2
      = ((2 * Real.pi) ^ 2)⁻¹ * (9 / 5 : ℝ) *
          (5 * ∫ ξ : EuclideanSpace ℝ (Fin 2),
            circleExtensionReal u ξ ^ 4 *
              (circleExtensionPartial0 u ξ ^ 2 + circleExtensionPartial1 u ξ ^ 2)) -
          ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by ring
    _ = ((2 * Real.pi) ^ 2)⁻¹ * (9 / 5 : ℝ) *
          ((2 * Real.pi) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2) -
          ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by rw [hA]
    _ = (4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by
        field_simp [h2pi]; ring

/-- Evaluation of `quadraticQ (u ⊗ u ⊗ u)` for bounded measurable real-valued antipodal `u`
via Foschi's identity (`arXiv:2304.02345`, lines 142–145). -/
theorem quadraticQ_ofReal_antipodal_tensorCube_eq {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_m : Measurable u) (hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ)
    (hu_anti : ∀ θ, u (θ + Real.pi) = u θ) (hu_bdd : ∀ θ, |u θ| ≤ M) :
    quadraticQ (fun θ ↦ (u (θ 0) * u (θ 1) * u (θ 2) : ℂ)) =
      (∫ θ in cube2Pi3,
        radialKernelWeight ‖sumThree θ‖ * u (θ 0) ^ 2 * u (θ 1) ^ 2 * u (θ 2) ^ 2) -
      (4 / 5 : ℝ) *
        ∫ x : EuclideanSpace ℝ (Fin 2),
          (triplePushforward (fun θ ↦ (u (θ 0) * u (θ 1) * u (θ 2) : ℂ)) x).re ^ 2 := by
  let U3 : (Fin 3 → ℝ) → ℂ := fun θ ↦ (u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)
  have hU3_ofReal : U3 = fun θ ↦ ((u (θ 0) * u (θ 1) * u (θ 2) : ℝ) : ℂ) := by
    ext θ; dsimp only [U3]; push_cast; ring
  change quadraticQ U3 =
    (∫ θ in cube2Pi3,
      radialKernelWeight ‖sumThree θ‖ * u (θ 0) ^ 2 * u (θ 1) ^ 2 * u (θ 2) ^ 2) -
    (4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2
  obtain ⟨hU3_m, hU3_per, hU3_bdd⟩ := tensorCube3_props hM hu_m hu_per hu_bdd
  have hU3_L2 : MemLp U3 2 (volume.restrict cube2Pi3) := by
    have : IsFiniteMeasure (volume.restrict cube2Pi3) := ⟨by
      rw [Measure.restrict_apply_univ, cube2Pi3_def, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
    exact MemLp.of_bound hU3_m.aestronglyMeasurable (M ^ 3) (ae_of_all _ hU3_bdd)
  rw [quadraticQ_def, sesquilinearB_eq_sesquilinearBInt hU3_m hU3_per hU3_L2 hU3_m hU3_per hU3_L2,
    sesquilinearBInt_def]
  have hre_sub : ((∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * U3 θ * starRingEnd ℂ (U3 θ)) -
      ∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward U3 x *
          starRingEnd ℂ (triplePushforward U3 (-x))).re =
      (∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * U3 θ * starRingEnd ℂ (U3 θ)).re -
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward U3 x *
          starRingEnd ℂ (triplePushforward U3 (-x))).re :=
    Complex.sub_re _ _
  rw [hre_sub]
  -- First term: `re` of `cube2Pi3` integral
  have ht1 : (∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * U3 θ * starRingEnd ℂ (U3 θ)).re =
      ∫ θ in cube2Pi3,
        radialKernelWeight ‖sumThree θ‖ * u (θ 0) ^ 2 * u (θ 1) ^ 2 * u (θ 2) ^ 2 := by
    have hcongr : (∫ θ in cube2Pi3,
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * U3 θ * starRingEnd ℂ (U3 θ)) =
        ∫ θ in cube2Pi3, Complex.ofRealCLM
          (radialKernelWeight ‖sumThree θ‖ * u (θ 0) ^ 2 * u (θ 1) ^ 2 * u (θ 2) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ ?_
      change _ =
        ((radialKernelWeight ‖sumThree θ‖ * u (θ 0) ^ 2 * u (θ 1) ^ 2 * u (θ 2) ^ 2 : ℝ) : ℂ)
      dsimp only [U3]
      simp only [map_mul, Complex.conj_ofReal]
      push_cast; ring
    rw [hcongr]
    by_cases hint : IntegrableOn (fun θ : Fin 3 → ℝ ↦
        radialKernelWeight ‖sumThree θ‖ * u (θ 0) ^ 2 * u (θ 1) ^ 2 * u (θ 2) ^ 2) cube2Pi3 volume
    · rw [Complex.ofRealCLM.integral_comp_comm hint]
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_re]
    · have hint2 : ¬ IntegrableOn (fun θ : Fin 3 → ℝ ↦
          Complex.ofRealCLM
            (radialKernelWeight ‖sumThree θ‖ * u (θ 0) ^ 2 * u (θ 1) ^ 2 * u (θ 2) ^ 2))
          cube2Pi3 volume := by
        intro h2
        refine hint ((Complex.reCLM.integrable_comp h2).congr (ae_of_all _ fun _ ↦ ?_))
        simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
      rw [integral_undef hint2, integral_undef hint]
      simp only [Complex.zero_re]
  -- Second term: `T U3 (-x) = T U3 x` a.e. via Bochner–Plancherel symmetry
  obtain ⟨hTU_int, hTU_L2⟩ :=
    integrable_and_memLp_triplePushforward_of_bdd (by positivity) hU3_m hU3_per hU3_bdd
  have hneg_mp :
      MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        volume volume := Measure.measurePreserving_neg volume
  have hTU_neg_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ triplePushforward U3 (-x)) volume :=
    hneg_mp.integrable_comp_of_integrable hTU_int
  have hTU_neg_L2 :
      MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ triplePushforward U3 (-x)) 2 volume :=
    hTU_L2.comp_measurePreserving hneg_mp
  have hbf_U3 : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      bochnerFourier (triplePushforward U3) ξ =
        ((2 * Real.pi : ℂ)⁻¹) * (circleExtensionReal u ξ : ℂ) ^ 3 := by
    intro ξ
    rw [bochnerFourier_def]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    rw [hfin, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    simp_rw [smul_eq_mul]
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4).indicator
        (fun y ↦ Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) x
    have hΨ_m : Measurable Ψ :=
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (continuous_id.inner continuous_const).measurable).neg.mul
            measurable_const)).indicator Metric.isOpen_ball.measurableSet
    have hΨ_bdd : ∀ x, ‖Ψ x‖ ≤ 1 := by
      intro x; dsimp only [Ψ]; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4
      · simp only [indicator_of_mem hx]
        rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I =
            ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      · simp [indicator_of_notMem hx]
    have hae : (fun x ↦
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * triplePushforward U3 x) =ᵐ[volume]
        fun x ↦ Ψ x * triplePushforward U3 x := by
      filter_upwards [norm_triplePushforward_ae_le_mul_rhoFormula (by positivity) hU3_bdd]
        with x hx
      dsimp only [Ψ]
      by_cases hx4 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4
      · simp [indicator_of_mem hx4]
      · have hx_ge4 : 4 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx4
        have hrho0 : rhoFormula ‖x‖ = 0 := by
          rw [rhoFormula_def, ite_eq_right_iff]
          intro h; linarith [h.2.1]
        rw [hrho0, mul_zero] at hx
        have hT0 : triplePushforward U3 x = 0 := norm_le_zero_iff.mp hx
        simp [indicator_of_notMem hx4, hT0]
    rw [integral_congr_ae hae,
      integral_mul_triplePushforward_eq zero_le_one hΨ_m hΨ_bdd
        (by positivity) hU3_m hU3_per hU3_bdd]
    have hint_1 : IntegrableOn (fun t : ℝ ↦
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
    have hpt : ∀ t₁ t₂ t₃ : ℝ,
        Ψ (sumThree ![t₁, t₂, t₃]) * U3 ![t₁, t₂, t₃] =
        ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
        ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
        ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))) := by
      intro t₁ t₂ t₃
      simp only [Ψ, indicator_of_mem (hsum_lt4 t₁ t₂ t₃)]
      have hinner : ⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ =
          ⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ + ⟪circlePoint t₃, ξ⟫_ℝ := by
        simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          inner_add_left]
      rw [hinner,
        show -((⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ +
            ⟪circlePoint t₃, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I =
          (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) +
          (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ)) +
          (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)) by push_cast; ring,
        Complex.exp_add, Complex.exp_add]
      dsimp only [U3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    dsimp only [U3] at hpt
    simp_rw [hpt]
    have h1 : ∀ t₁ t₂ : ℝ,
        (∫ t₃ in Ioo 0 (2 * Real.pi),
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
          ((u t₃ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) =
        ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
        ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
        circleExtension (fun θ ↦ (u θ : ℂ)) ξ := by
      intro t₁ t₂; rw [integral_const_mul, ← circleExtension_def]
    have h2 : ∀ t₁ : ℝ,
        (∫ t₂ in Ioo 0 (2 * Real.pi),
          ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          ((u t₂ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
          circleExtension (fun θ ↦ (u θ : ℂ)) ξ) =
        ((u t₁ : ℂ) * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
        (circleExtension (fun θ ↦ (u θ : ℂ)) ξ *
          circleExtension (fun θ ↦ (u θ : ℂ)) ξ) := by
      intro t₁; rw [integral_mul_const, integral_const_mul, ← circleExtension_def, mul_assoc]
    simp_rw [h1, h2]
    rw [integral_mul_const, ← circleExtension_def,
      circleExtension_ofReal_antipodal_eq hM hu_m hu_bdd hu_anti ξ]
    ring
  have hTU_neg_ae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ triplePushforward U3 (-x)) =ᵐ[volume]
      triplePushforward U3 := by
    have hbf_eq : ∀ ξ : EuclideanSpace ℝ (Fin 2),
        bochnerFourier (fun x : EuclideanSpace ℝ (Fin 2) ↦ triplePushforward U3 (-x)) ξ =
          bochnerFourier (triplePushforward U3) ξ := by
      intro ξ
      have h1 : bochnerFourier (fun x : EuclideanSpace ℝ (Fin 2) ↦ triplePushforward U3 (-x)) ξ =
          bochnerFourier (triplePushforward U3) (-ξ) := by
        rw [bochnerFourier_def, bochnerFourier_def]
        congr 1
        have hcomp := hneg_mp.integral_comp
          (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
          (fun x : EuclideanSpace ℝ (Fin 2) ↦
            Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * Complex.I) • triplePushforward U3 x)
        rw [← hcomp]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [inner_neg_left, inner_neg_right]
      have h2 : circleExtensionReal u (-ξ) = circleExtensionReal u ξ := by
        rw [circleExtensionReal_def, circleExtensionReal_def]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        rw [inner_neg_right, Real.cos_neg]
      rw [h1, hbf_U3 (-ξ), h2, ← hbf_U3 ξ]
    have hLp_eq : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
        (hTU_neg_L2.toLp (fun x ↦ triplePushforward U3 (-x))) =
        Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ
          (hTU_L2.toLp (triplePushforward U3)) := by
      refine Lp.ext ?_
      filter_upwards [hTU_neg_int.coeFn_bochnerPlancherelEquiv_toLp hTU_neg_L2,
        hTU_int.coeFn_bochnerPlancherelEquiv_toLp hTU_L2] with ξ h1 h2
      rw [h1, h2, hbf_eq ξ]
    have hLp_in := (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 2)) ℂ).injective hLp_eq
    filter_upwards [hTU_neg_L2.coeFn_toLp, hTU_L2.coeFn_toLp] with x h1 h2
    rw [← h1, ← h2]
    exact congr_fun
      (congr_arg (fun g : Lp ℂ 2 volume ↦ (g : EuclideanSpace ℝ (Fin 2) → ℂ)) hLp_in) x
  have ht2 : (∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward U3 x *
        starRingEnd ℂ (triplePushforward U3 (-x))).re =
      (4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by
    have hcongr : (∫ x : EuclideanSpace ℝ (Fin 2),
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward U3 x *
          starRingEnd ℂ (triplePushforward U3 (-x))) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.ofRealCLM ((‖x‖ ^ 2 - 1) * (triplePushforward U3 x).re ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [hTU_neg_ae] with x hx
      rw [hx]
      change _ = (((‖x‖ ^ 2 - 1) * (triplePushforward U3 x).re ^ 2 : ℝ) : ℂ)
      have him0 : (triplePushforward U3 x).im = 0 := by
        rw [hU3_ofReal]
        exact triplePushforward_ofReal_im_eq_zero (fun θ ↦ u (θ 0) * u (θ 1) * u (θ 2)) x
      have hconj : starRingEnd ℂ (triplePushforward U3 x) = triplePushforward U3 x := by
        apply Complex.ext <;> simp [him0]
      have hre : triplePushforward U3 x = ((triplePushforward U3 x).re : ℂ) := by
        apply Complex.ext <;> simp [him0]
      rw [hconj, hre]
      simp only [Complex.ofReal_re]
      push_cast; ring
    rw [hcongr]
    have hsq_int :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (triplePushforward U3 x).re ^ 2) volume := by
      have hL2 := (memLp_two_iff_integrable_sq_norm hTU_int.1).mp hTU_L2
      refine hL2.mono' (hTU_int.1.re.pow 2) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hre_le : |(triplePushforward U3 x).re| ≤ ‖triplePushforward U3 x‖ :=
        Complex.abs_re_le_norm _
      calc
        (triplePushforward U3 x).re ^ 2 = |(triplePushforward U3 x).re| ^ 2 := (sq_abs _).symm
        _ ≤ ‖triplePushforward U3 x‖ ^ 2 := by gcongr
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (‖x‖ ^ 2 - 1) * (triplePushforward U3 x).re ^ 2) volume := by
      refine (hsq_int.const_mul 10).mono'
        (((continuous_norm.pow 2).sub continuous_const).aestronglyMeasurable.mul
          (hTU_int.1.re.pow 2)) ?_
      filter_upwards [norm_triplePushforward_re_sq_ae_le (by positivity) hU3_bdd] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (triplePushforward U3 x).re)]
      have habs_le : |‖x‖ ^ 2 - 1| ≤ ‖x‖ ^ 2 + 1 := by
        calc
          |‖x‖ ^ 2 - 1| ≤ |‖x‖ ^ 2| + |(1 : ℝ)| := abs_sub _ _
          _ = ‖x‖ ^ 2 + 1 := by simp [abs_of_nonneg (sq_nonneg ‖x‖)]
      nlinarith [sq_nonneg (triplePushforward U3 x).re]
    rw [Complex.ofRealCLM.integral_comp_comm hint2]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_re]
    exact integral_sq_sub_one_mul_triplePushforward_sq_eq hM hu_m hu_per hu_anti hu_bdd
  rw [ht1, ht2]

end Papers.arxiv_2304_02345
