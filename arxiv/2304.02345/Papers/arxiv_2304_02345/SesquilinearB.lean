module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.SesquilinearForm

/-!
# Continuity and Sesquilinearity of `B(f, g)` and `Q(f)`

Continuity and boundedness of `sesquilinearBLp` on `CubeL2 × CubeL2`, global sesquilinear
extension `sesquilinearB` and quadratic form `quadraticQ` on `(Fin 3 → ℝ) → ℂ`, and Conjecture 1
(`BeckerConjecture`) for Lars Becker, *Sharp Fourier extension for functions with localized
support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Boundedness and continuity on `CubeL2`**: `norm_sesquilinearBLp_le`,
  `sesquilinearBLp_add_left`, `sesquilinearBLp_smul_left`, `sesquilinearBLp_add_right`,
  `sesquilinearBLp_smul_right`, `continuous_sesquilinearBLp`.
- **Global sesquilinear form `B(f, g)`, quadratic form `Q(f)`, and Conjecture 1**:
  `memLp2Submodule`, `projMemLp2`, `toCubeL2`, `sesquilinearB`, `quadraticQ`,
  `BeckerConjecture`, `sesquilinearB_eq_toLp`, `sesquilinearB_eq_sesquilinearBInt`,
  `sesquilinearB_add_left`, `sesquilinearB_smul_left`, `sesquilinearB_add_right`,
  `sesquilinearB_smul_right`.

## Source correspondence

- Section 1 (`\label{conjecture}`, lines 72–79): `quadraticQ`, `BeckerConjecture`.
- Section 3.1 (lines 163–166): `sesquilinearB`, `sesquilinearB_eq_sesquilinearBInt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real InnerProductSpace ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2304_02345

/-! ### 1. Boundedness and Continuity of `sesquilinearBLp` on `CubeL2 × CubeL2` -/

theorem norm_sesquilinearBLp_le (U V : CubeL2) :
    ‖sesquilinearBLp U V‖ ≤ 1000 * ‖U‖ * ‖V‖ := by
  rw [sesquilinearBLp_def, sesquilinearBInt_def]
  have hterm1 : ‖∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * extPeriod U θ *
        starRingEnd ℂ (extPeriod V θ)‖ ≤ 500 * ‖U‖ * ‖V‖ := by
    have hcs : ∫ θ in cube2Pi3, ‖extPeriod U θ‖ * ‖extPeriod V θ‖ ≤ ‖U‖ * ‖V‖ := by
      have hcongr : ∫ θ in cube2Pi3, ‖extPeriod U θ‖ * ‖extPeriod V θ‖ =
          ∫ θ in cube2Pi3, ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ * ‖(V : (Fin 3 → ℝ) → ℂ) θ‖ := by
        refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ hθ ↦ ?_
        rw [extPeriod_eq_on_cube2Pi3 U hθ, extPeriod_eq_on_cube2Pi3 V hθ]
      rw [hcongr]
      have hU2 : ∫ θ in cube2Pi3, ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2 = ‖U‖ ^ 2 := by
        have h := congr_arg RCLike.re (MeasureTheory.L2.inner_def (𝕜 := ℂ) U U)
        rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) U U)] at h
        simp only [← norm_sq_eq_re_inner] at h
        exact h.symm
      have hV2 : ∫ θ in cube2Pi3, ‖(V : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2 = ‖V‖ ^ 2 := by
        have h := congr_arg RCLike.re (MeasureTheory.L2.inner_def (𝕜 := ℂ) V V)
        rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) V V)] at h
        simp only [← norm_sq_eq_re_inner] at h
        exact h.symm
      have hiU : IntegrableOn (fun θ ↦ ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2) cube2Pi3 :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
      have hiV : IntegrableOn (fun θ ↦ ‖(V : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2) cube2Pi3 :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable V)).mp (Lp.memLp V)
      have hiUV : IntegrableOn (fun θ ↦ ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ *
          ‖(V : (Fin 3 → ℝ) → ℂ) θ‖) cube2Pi3 := by
        simpa [IntegrableOn, mul_comm] using (L2.integrable_inner (𝕜 := ℂ) U V).norm
      by_cases hU0 : ‖U‖ = 0
      · have hU_eq : U = 0 := norm_eq_zero.mp hU0
        have hUae : (U : (Fin 3 → ℝ) → ℂ) =ᵐ[volume.restrict cube2Pi3] 0 := by
          convert Lp.coeFn_zero ℂ 2 (volume.restrict cube2Pi3)
        have hzero : ∫ θ in cube2Pi3, ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ *
            ‖(V : (Fin 3 → ℝ) → ℂ) θ‖ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hUae] with θ h0
          simp [h0]
        rw [hzero, hU0]; simp
      · by_cases hV0 : ‖V‖ = 0
        · have hV_eq : V = 0 := norm_eq_zero.mp hV0
          have hVae : (V : (Fin 3 → ℝ) → ℂ) =ᵐ[volume.restrict cube2Pi3] 0 := by
            convert Lp.coeFn_zero ℂ 2 (volume.restrict cube2Pi3)
          have hzero : ∫ θ in cube2Pi3, ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ *
              ‖(V : (Fin 3 → ℝ) → ℂ) θ‖ = 0 := by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hVae] with θ h0
            simp [h0]
          rw [hzero, hV0]; simp
        · have hUpos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hU0)
          have hVpos : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg V) (Ne.symm hV0)
          set t : ℝ := ‖V‖ / ‖U‖
          have htpos : 0 < t := div_pos hVpos hUpos
          have hamgm : ∫ θ in cube2Pi3,
              ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ * ‖(V : (Fin 3 → ℝ) → ℂ) θ‖ ≤
              ∫ θ in cube2Pi3, ((t / 2) * ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2 +
                (t⁻¹ / 2) * ‖(V : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2) := by
            refine setIntegral_mono_on hiUV ((hiU.const_mul _).add (hiV.const_mul _))
              measurableSet_cube2Pi3 fun θ _ ↦ ?_
            have hsq : 0 ≤ (t * ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ - ‖(V : (Fin 3 → ℝ) → ℂ) θ‖) ^ 2 :=
              sq_nonneg _
            have h1 : 2 * t * (‖(U : (Fin 3 → ℝ) → ℂ) θ‖ * ‖(V : (Fin 3 → ℝ) → ℂ) θ‖) ≤
                t ^ 2 * ‖(U : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2 + ‖(V : (Fin 3 → ℝ) → ℂ) θ‖ ^ 2 := by
              nlinarith
            have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * t)
            convert h2 using 1 <;> field_simp
          rw [integral_add (hiU.const_mul _) (hiV.const_mul _),
            integral_const_mul, integral_const_mul, hU2, hV2] at hamgm
          have hsimp : (t / 2) * ‖U‖ ^ 2 + (t⁻¹ / 2) * ‖V‖ ^ 2 = ‖U‖ * ‖V‖ := by
            dsimp only [t]; field_simp; ring
          linarith
    have hdom : IntegrableOn (fun θ ↦ 500 * (‖extPeriod U θ‖ * ‖extPeriod V θ‖)) cube2Pi3 := by
      have hiUV_ext : IntegrableOn (fun θ ↦ ‖extPeriod U θ‖ * ‖extPeriod V θ‖) cube2Pi3 := by
        refine IntegrableOn.congr_fun
          (by simpa [IntegrableOn, mul_comm] using (L2.integrable_inner (𝕜 := ℂ) U V).norm)
          (fun θ hθ ↦ by simp [extPeriod_eq_on_cube2Pi3 U hθ, extPeriod_eq_on_cube2Pi3 V hθ])
          measurableSet_cube2Pi3
      exact hiUV_ext.const_mul 500
    calc
      ‖∫ θ in cube2Pi3,
          (radialKernelWeight ‖sumThree θ‖ : ℂ) * extPeriod U θ *
            starRingEnd ℂ (extPeriod V θ)‖
        ≤ ∫ θ in cube2Pi3,
            ‖(radialKernelWeight ‖sumThree θ‖ : ℂ) * extPeriod U θ *
              starRingEnd ℂ (extPeriod V θ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ θ in cube2Pi3, 500 * (‖extPeriod U θ‖ * ‖extPeriod V θ‖) := by
          refine setIntegral_mono_on
            (integrable_radialKernel_mul (memLp_extPeriod U) (memLp_extPeriod V)).norm
            hdom measurableSet_cube2Pi3 fun θ _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, mul_assoc]
          exact mul_le_mul_of_nonneg_right (abs_radialKernelWeight_le _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 500 * ∫ θ in cube2Pi3, ‖extPeriod U θ‖ * ‖extPeriod V θ‖ := integral_const_mul _ _
      _ ≤ 500 * (‖U‖ * ‖V‖) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ = 500 * ‖U‖ * ‖V‖ := by ring
  have hterm2 : ‖∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
        starRingEnd ℂ (triplePushforward (extPeriod V) (-x))‖ ≤ 500 * ‖U‖ * ‖V‖ := by
    have hk := integrable_triplePushforward_kernel_mul
      (measurable_extPeriod U) (isTwoPiPeriodic3_extPeriod U) (memLp_extPeriod U)
      (measurable_extPeriod V) (isTwoPiPeriodic3_extPeriod V) (memLp_extPeriod V)
    have hmu : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod U) x‖ₑ ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (continuous_abs.comp
        ((continuous_norm.pow 2).sub continuous_const)).measurable).aemeasurable.mul
        ((integrable_triplePushforward_of_memLp2 (measurable_extPeriod U)
          (isTwoPiPeriodic3_extPeriod U)
          (memLp_extPeriod U)).1.aemeasurable.eNorm.pow_const 2))
    have hmv_base : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod V) x‖ₑ ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (continuous_abs.comp
        ((continuous_norm.pow 2).sub continuous_const)).measurable).aemeasurable.mul
        ((integrable_triplePushforward_of_memLp2 (measurable_extPeriod V)
          (isTwoPiPeriodic3_extPeriod V)
          (memLp_extPeriod V)).1.aemeasurable.eNorm.pow_const 2))
    have hmv : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod V) (-x)‖ₑ ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (continuous_abs.comp
        ((continuous_norm.pow 2).sub continuous_const)).measurable).aemeasurable.mul
        (((integrable_triplePushforward_of_memLp2 (measurable_extPeriod V)
          (isTwoPiPeriodic3_extPeriod V)
          (memLp_extPeriod V)).1.comp_measurePreserving
          (Measure.measurePreserving_neg volume)).aemeasurable.eNorm.pow_const 2))
    have hsq_u : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod U) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (500 * ‖U‖ ^ 2) := by
      calc
        ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod U) x‖ₑ ^ 2
          ≤ 500 * ∫⁻ θ in cube2Pi3, ‖extPeriod U θ‖ₑ ^ 2 :=
            triplePushforward_enorm_sq_lintegral_le (measurable_extPeriod U)
              (isTwoPiPeriodic3_extPeriod U)
        _ = 500 * ENNReal.ofReal (‖U‖ ^ 2) := by rw [lintegral_enorm_sq_extPeriod U]
        _ = ENNReal.ofReal (500 * ‖U‖ ^ 2) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hsq_v : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod V) (-x)‖ₑ ^ 2 ≤
        ENNReal.ofReal (500 * ‖V‖ ^ 2) := by
      have hneg :
          (∫⁻ x : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod V) (-x)‖ₑ ^ 2) =
          ∫⁻ x : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod V) x‖ₑ ^ 2 := by
        have h1 :=
          (Measure.measurePreserving_neg
            (volume : Measure (EuclideanSpace ℝ (Fin 2)))).lintegral_comp' hmv_base
        simpa [norm_neg] using h1
      rw [hneg]
      calc
        ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod V) x‖ₑ ^ 2
          ≤ 500 * ∫⁻ θ in cube2Pi3, ‖extPeriod V θ‖ₑ ^ 2 :=
            triplePushforward_enorm_sq_lintegral_le (measurable_extPeriod V)
              (isTwoPiPeriodic3_extPeriod V)
        _ = 500 * ENNReal.ofReal (‖V‖ ^ 2) := by rw [lintegral_enorm_sq_extPeriod V]
        _ = ENNReal.ofReal (500 * ‖V‖ ^ 2) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    by_cases hU0 : ‖U‖ = 0
    · have hzero : ∫⁻ x,
          ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod U) x‖ₑ ^ 2 = 0 :=
        le_antisymm (hsq_u.trans_eq (by simp [hU0])) zero_le
      have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
          ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
            starRingEnd ℂ (triplePushforward (extPeriod V) (-x)) = 0 := by
        filter_upwards [(lintegral_eq_zero_iff' hmu).mp hzero] with x hx
        rcases mul_eq_zero.mp hx with h1 | h2
        · have hsq1 : ‖x‖ ^ 2 - 1 = 0 :=
            abs_eq_zero.mp (by simpa [ENNReal.ofReal_eq_zero] using h1)
          simp [hsq1]
        · have hu0 : triplePushforward (extPeriod U) x = 0 :=
            eNorm_eq_zero.mp (by simpa using h2)
          simp [hu0]
      rw [integral_congr_ae hae0, integral_zero, norm_zero, hU0]; simp
    · by_cases hV0 : ‖V‖ = 0
      · have hzero : ∫⁻ x,
            ENNReal.ofReal |‖x‖ ^ 2 - 1| * ‖triplePushforward (extPeriod V) (-x)‖ₑ ^ 2 = 0 :=
          le_antisymm (hsq_v.trans_eq (by simp [hV0])) zero_le
        have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
            ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
              starRingEnd ℂ (triplePushforward (extPeriod V) (-x)) = 0 := by
          filter_upwards [(lintegral_eq_zero_iff' hmv).mp hzero] with x hx
          rcases mul_eq_zero.mp hx with h1 | h2
          · have hsq1 : ‖x‖ ^ 2 - 1 = 0 :=
              abs_eq_zero.mp (by simpa [ENNReal.ofReal_eq_zero] using h1)
            simp [hsq1]
          · have hv0 : triplePushforward (extPeriod V) (-x) = 0 :=
              eNorm_eq_zero.mp (by simpa using h2)
            simp [hv0]
        rw [integral_congr_ae hae0, integral_zero, norm_zero, hV0]; simp
      · have hUpos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hU0)
        have hVpos : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg V) (Ne.symm hV0)
        set t : ℝ := ‖V‖ / ‖U‖
        have htpos : 0 < t := div_pos hVpos hUpos
        have hamgm_enn : ∀ u v : ℝ≥0∞,
            u * v ≤ ENNReal.ofReal (t / 2) * u ^ 2 + ENNReal.ofReal (t⁻¹ / 2) * v ^ 2 := by
          intro u v
          cases u with
          | top =>
            have ht0 : ENNReal.ofReal (t / 2) ≠ 0 :=
              ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
            simp [ht0]
          | coe a =>
            cases v with
            | top =>
              have ht0 : ENNReal.ofReal (t⁻¹ / 2) ≠ 0 :=
                ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
              simp [ht0]
            | coe b =>
              have hpt_r : (a : ℝ) * (b : ℝ) ≤
                  (t / 2) * (a : ℝ) ^ 2 + (t⁻¹ / 2) * (b : ℝ) ^ 2 := by
                have hsq : 0 ≤ (t * (a : ℝ) - (b : ℝ)) ^ 2 := sq_nonneg _
                have h1r : 2 * t * ((a : ℝ) * (b : ℝ)) ≤
                    t ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by nlinarith
                have h2r := div_le_div_of_nonneg_right h1r (by positivity : 0 ≤ 2 * t)
                convert h2r using 1 <;> field_simp
              have hpt_e := ENNReal.ofReal_le_ofReal hpt_r
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (show 0 ≤ t / 2 by positivity),
                ENNReal.ofReal_mul (show 0 ≤ t⁻¹ / 2 by positivity),
                ENNReal.ofReal_pow (NNReal.coe_nonneg a),
                ENNReal.ofReal_pow (NNReal.coe_nonneg b),
                ENNReal.ofReal_mul (NNReal.coe_nonneg a),
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at hpt_e
              exact hpt_e
        have hbound : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
            ‖((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
              starRingEnd ℂ (triplePushforward (extPeriod V) (-x))‖ₑ ≤
            ENNReal.ofReal (500 * ‖U‖ * ‖V‖) := by
          calc
            ∫⁻ x, ‖((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
                starRingEnd ℂ (triplePushforward (extPeriod V) (-x))‖ₑ
              ≤ ∫⁻ x, (ENNReal.ofReal (t / 2) *
                  (ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                    ‖triplePushforward (extPeriod U) x‖ₑ ^ 2) +
                  ENNReal.ofReal (t⁻¹ / 2) *
                  (ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                    ‖triplePushforward (extPeriod V) (-x)‖ₑ ^ 2)) := by
                  refine lintegral_mono fun x ↦ ?_
                  rw [eNorm_mul, eNorm_mul, ← ofReal_norm (starRingEnd ℂ _), RCLike.norm_conj,
                    ofReal_norm, ← ofReal_norm (((‖x‖ ^ 2 - 1 : ℝ) : ℂ)),
                    Complex.norm_real, Real.norm_eq_abs, mul_assoc]
                  calc
                    ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                        (‖triplePushforward (extPeriod U) x‖ₑ *
                          ‖triplePushforward (extPeriod V) (-x)‖ₑ)
                      ≤ ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                          (ENNReal.ofReal (t / 2) * ‖triplePushforward (extPeriod U) x‖ₑ ^ 2 +
                            ENNReal.ofReal (t⁻¹ / 2) *
                              ‖triplePushforward (extPeriod V) (-x)‖ₑ ^ 2) :=
                        mul_le_mul_of_nonneg_left (hamgm_enn _ _) zero_le
                    _ = ENNReal.ofReal (t / 2) *
                          (ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                            ‖triplePushforward (extPeriod U) x‖ₑ ^ 2) +
                        ENNReal.ofReal (t⁻¹ / 2) *
                          (ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                            ‖triplePushforward (extPeriod V) (-x)‖ₑ ^ 2) := by ring
            _ = ENNReal.ofReal (t / 2) * (∫⁻ x,
                  (ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                    ‖triplePushforward (extPeriod U) x‖ₑ ^ 2)) +
                ENNReal.ofReal (t⁻¹ / 2) * (∫⁻ x,
                  (ENNReal.ofReal |‖x‖ ^ 2 - 1| *
                    ‖triplePushforward (extPeriod V) (-x)‖ₑ ^ 2)) := by
                  rw [lintegral_add_left' (hmu.const_mul _),
                    lintegral_const_mul' (ENNReal.ofReal (t / 2)) _ ENNReal.ofReal_ne_top,
                    lintegral_const_mul' (ENNReal.ofReal (t⁻¹ / 2)) _ ENNReal.ofReal_ne_top]
            _ ≤ ENNReal.ofReal (t / 2) * ENNReal.ofReal (500 * ‖U‖ ^ 2) +
                ENNReal.ofReal (t⁻¹ / 2) * ENNReal.ofReal (500 * ‖V‖ ^ 2) :=
                add_le_add (mul_le_mul_of_nonneg_left hsq_u zero_le)
                  (mul_le_mul_of_nonneg_left hsq_v zero_le)
            _ = ENNReal.ofReal (500 * ‖U‖ * ‖V‖) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; dsimp only [t]; field_simp; ring
        have hnorm_le : ‖∫ x : EuclideanSpace ℝ (Fin 2),
            ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
              starRingEnd ℂ (triplePushforward (extPeriod V) (-x))‖ ≤
            (∫⁻ x, ‖((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
              starRingEnd ℂ (triplePushforward (extPeriod V) (-x))‖ₑ).toReal := by
          calc
            ‖∫ x, ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
                starRingEnd ℂ (triplePushforward (extPeriod V) (-x))‖
              ≤ ∫ x, ‖((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
                  starRingEnd ℂ (triplePushforward (extPeriod V) (-x))‖ :=
                norm_integral_le_integral_norm _
            _ = (∫⁻ x, ‖((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (extPeriod U) x *
                  starRingEnd ℂ (triplePushforward (extPeriod V) (-x))‖ₑ).toReal := by
                rw [integral_norm_eq_lintegral_eNorm hk.1]
        exact hnorm_le.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
          (ENNReal.toReal_ofReal (by positivity)))
  exact (norm_sub_le _ _).trans (by linarith)

theorem sesquilinearBLp_add_left (U₁ U₂ V : CubeL2) :
    sesquilinearBLp (U₁ + U₂) V = sesquilinearBLp U₁ V + sesquilinearBLp U₂ V := by
  rw [sesquilinearBLp_def, sesquilinearBLp_def, sesquilinearBLp_def,
    ← sesquilinearBInt_add_left (measurable_extPeriod U₁) (isTwoPiPeriodic3_extPeriod U₁)
      (memLp_extPeriod U₁) (measurable_extPeriod U₂) (isTwoPiPeriodic3_extPeriod U₂)
      (memLp_extPeriod U₂) (measurable_extPeriod V) (isTwoPiPeriodic3_extPeriod V)
      (memLp_extPeriod V)]
  refine sesquilinearBInt_congr_left (measurable_extPeriod (U₁ + U₂))
    (isTwoPiPeriodic3_extPeriod (U₁ + U₂)) (memLp_extPeriod (U₁ + U₂))
    ((measurable_extPeriod U₁).add (measurable_extPeriod U₂))
    (fun θ i ↦ by simp [isTwoPiPeriodic3_extPeriod U₁ θ i, isTwoPiPeriodic3_extPeriod U₂ θ i])
    ((memLp_extPeriod U₁).add (memLp_extPeriod U₂)) ?_
  filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, Lp.coeFn_add U₁ U₂] with θ hθ hadd
  simp only [Pi.add_apply, extPeriod_eq_on_cube2Pi3 _ hθ, hadd]

theorem sesquilinearBLp_smul_left (c : ℂ) (U V : CubeL2) :
    sesquilinearBLp (c • U) V = c * sesquilinearBLp U V := by
  rw [sesquilinearBLp_def, sesquilinearBLp_def,
    ← sesquilinearBInt_smul_left c (memLp_extPeriod U) (memLp_extPeriod V)]
  refine sesquilinearBInt_congr_left (measurable_extPeriod (c • U))
    (isTwoPiPeriodic3_extPeriod (c • U)) (memLp_extPeriod (c • U))
    ((measurable_extPeriod U).const_smul c)
    (fun θ i ↦ by simp [isTwoPiPeriodic3_extPeriod U θ i])
    ((memLp_extPeriod U).const_smul c) ?_
  filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, Lp.coeFn_smul c U] with θ hθ hsm
  simp only [Pi.smul_apply, smul_eq_mul, extPeriod_eq_on_cube2Pi3 _ hθ, hsm]

theorem sesquilinearBLp_add_right (U V₁ V₂ : CubeL2) :
    sesquilinearBLp U (V₁ + V₂) = sesquilinearBLp U V₁ + sesquilinearBLp U V₂ := by
  rw [sesquilinearBLp_def, sesquilinearBLp_def, sesquilinearBLp_def,
    ← sesquilinearBInt_add_right (measurable_extPeriod U) (isTwoPiPeriodic3_extPeriod U)
      (memLp_extPeriod U) (measurable_extPeriod V₁) (isTwoPiPeriodic3_extPeriod V₁)
      (memLp_extPeriod V₁) (measurable_extPeriod V₂) (isTwoPiPeriodic3_extPeriod V₂)
      (memLp_extPeriod V₂)]
  refine sesquilinearBInt_congr_right (measurable_extPeriod (V₁ + V₂))
    (isTwoPiPeriodic3_extPeriod (V₁ + V₂)) (memLp_extPeriod (V₁ + V₂))
    ((measurable_extPeriod V₁).add (measurable_extPeriod V₂))
    (fun θ i ↦ by simp [isTwoPiPeriodic3_extPeriod V₁ θ i, isTwoPiPeriodic3_extPeriod V₂ θ i])
    ((memLp_extPeriod V₁).add (memLp_extPeriod V₂)) ?_
  filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, Lp.coeFn_add V₁ V₂] with θ hθ hadd
  simp only [Pi.add_apply, extPeriod_eq_on_cube2Pi3 _ hθ, hadd]

theorem sesquilinearBLp_smul_right (c : ℂ) (U V : CubeL2) :
    sesquilinearBLp U (c • V) = star c * sesquilinearBLp U V := by
  rw [sesquilinearBLp_def, sesquilinearBLp_def,
    ← sesquilinearBInt_smul_right c (memLp_extPeriod U) (memLp_extPeriod V)]
  refine sesquilinearBInt_congr_right (measurable_extPeriod (c • V))
    (isTwoPiPeriodic3_extPeriod (c • V)) (memLp_extPeriod (c • V))
    ((measurable_extPeriod V).const_smul c)
    (fun θ i ↦ by simp [isTwoPiPeriodic3_extPeriod V θ i])
    ((memLp_extPeriod V).const_smul c) ?_
  filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, Lp.coeFn_smul c V] with θ hθ hsm
  simp only [Pi.smul_apply, smul_eq_mul, extPeriod_eq_on_cube2Pi3 _ hθ, hsm]

theorem continuous_sesquilinearBLp :
    Continuous fun p : CubeL2 × CubeL2 ↦ sesquilinearBLp p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro ⟨U₀, V₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := 1000 * (‖U₀‖ + ‖V₀‖ + 1)
  have hMpos : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  intro ⟨U, V⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hV_lt1 : ‖V - V₀‖ < 1 := (dist_eq_norm V V₀) ▸ hdist.2.trans_le (min_le_left _ _)
  have hU_lt : ‖U - U₀‖ < ε / (2 * M) :=
    (dist_eq_norm U U₀) ▸ hdist.1.trans_le (min_le_right _ _)
  have hV_lt : ‖V - V₀‖ < ε / (2 * M) :=
    (dist_eq_norm V V₀) ▸ hdist.2.trans_le (min_le_right _ _)
  have hV_bound : ‖V‖ ≤ ‖V₀‖ + 1 := by
    linarith [norm_sub_norm_le V V₀, hV_lt1]
  have hdiff : sesquilinearBLp U V - sesquilinearBLp U₀ V₀ =
      sesquilinearBLp (U - U₀) V + sesquilinearBLp U₀ (V - V₀) := by
    have h1 : sesquilinearBLp U V = sesquilinearBLp (U - U₀) V + sesquilinearBLp U₀ V := by
      rw [← sesquilinearBLp_add_left, sub_add_cancel]
    have h2 : sesquilinearBLp U₀ V = sesquilinearBLp U₀ (V - V₀) + sesquilinearBLp U₀ V₀ := by
      rw [← sesquilinearBLp_add_right, sub_add_cancel]
    rw [h1, h2]; ring
  rw [dist_eq_norm, hdiff]
  calc
    ‖sesquilinearBLp (U - U₀) V + sesquilinearBLp U₀ (V - V₀)‖
      ≤ ‖sesquilinearBLp (U - U₀) V‖ + ‖sesquilinearBLp U₀ (V - V₀)‖ := norm_add_le _ _
    _ ≤ 1000 * ‖U - U₀‖ * ‖V‖ + 1000 * ‖U₀‖ * ‖V - V₀‖ :=
        add_le_add (norm_sesquilinearBLp_le _ _) (norm_sesquilinearBLp_le _ _)
    _ ≤ M * ‖U - U₀‖ + M * ‖V - V₀‖ := by
        have hM1 : 1000 * ‖V‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg U₀, hV_bound]
        have hM2 : 1000 * ‖U₀‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg V₀]
        nlinarith [norm_nonneg (U - U₀), norm_nonneg (V - V₀)]
    _ < M * (ε / (2 * M)) + M * (ε / (2 * M)) :=
        add_lt_add (mul_lt_mul_of_pos_left hU_lt hMpos) (mul_lt_mul_of_pos_left hV_lt hMpos)
    _ = ε := by field_simp; ring

/-! ### 2. Global Sesquilinear Form `B(f, g)`, Quadratic Form `Q(f)`, and Conjecture 1 -/

/-- Complex linear subspace of `(Fin 3 → ℝ) → ℂ` consisting of functions belonging to
`L²((0, 2π)³; ℂ)`. -/
def memLp2Submodule : Submodule ℂ ((Fin 3 → ℝ) → ℂ) where
  carrier := {u | MemLp u 2 (volume.restrict cube2Pi3)}
  zero_mem' := MemLp.zero
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.const_smul c

/-- Complementarity witness for `memLp2Submodule` in `(Fin 3 → ℝ) → ℂ`. -/
theorem isComplMemLp2 :
    IsCompl memLp2Submodule (Classical.choose (Submodule.exists_isCompl memLp2Submodule)) :=
  Classical.choose_spec (Submodule.exists_isCompl memLp2Submodule)

/-- Complex-linear projection from `(Fin 3 → ℝ) → ℂ` onto `memLp2Submodule`. -/
noncomputable def projMemLp2 : ((Fin 3 → ℝ) → ℂ) →ₗ[ℂ] memLp2Submodule :=
  Submodule.projectionOnto memLp2Submodule _ isComplMemLp2

/-- Linear projection from `(Fin 3 → ℝ) → ℂ` onto `CubeL2 = L²((0, 2π)³; ℂ)` agreeing with
`hu.toLp u` on all `MemLp 2` functions. -/
noncomputable def toCubeL2 (u : (Fin 3 → ℝ) → ℂ) : CubeL2 :=
  ((projMemLp2 u).2).toLp (projMemLp2 u).1

theorem toCubeL2_eq_toLp {u : (Fin 3 → ℝ) → ℂ}
    (hu : MemLp u 2 (volume.restrict cube2Pi3)) : toCubeL2 u = hu.toLp u := by
  have hp : projMemLp2 u = ⟨u, hu⟩ :=
    Submodule.projectionOnto_apply_left isComplMemLp2 ⟨u, hu⟩
  ext1
  filter_upwards [MemLp.coeFn_toLp (projMemLp2 u).2, MemLp.coeFn_toLp hu] with θ h1 h2
  change (((projMemLp2 u).2).toLp (projMemLp2 u).1) θ = (hu.toLp u) θ
  rw [h1, h2, congr_arg Subtype.val hp]

theorem toCubeL2_add (u₁ u₂ : (Fin 3 → ℝ) → ℂ) :
    toCubeL2 (u₁ + u₂) = toCubeL2 u₁ + toCubeL2 u₂ := by
  have hp : projMemLp2 (u₁ + u₂) = projMemLp2 u₁ + projMemLp2 u₂ := map_add projMemLp2 u₁ u₂
  ext1
  filter_upwards [MemLp.coeFn_toLp (projMemLp2 (u₁ + u₂)).2,
    MemLp.coeFn_toLp (projMemLp2 u₁).2, MemLp.coeFn_toLp (projMemLp2 u₂).2,
    Lp.coeFn_add (toCubeL2 u₁) (toCubeL2 u₂)] with θ h12 h1 h2 hadd
  rw [hadd, Pi.add_apply]
  change (((projMemLp2 (u₁ + u₂)).2).toLp (projMemLp2 (u₁ + u₂)).1) θ =
    (((projMemLp2 u₁).2).toLp (projMemLp2 u₁).1) θ +
      (((projMemLp2 u₂).2).toLp (projMemLp2 u₂).1) θ
  rw [h12, h1, h2, congr_arg Subtype.val hp]; rfl

theorem toCubeL2_smul (c : ℂ) (u : (Fin 3 → ℝ) → ℂ) :
    toCubeL2 (c • u) = c • toCubeL2 u := by
  have hp : projMemLp2 (c • u) = c • projMemLp2 u := map_smul projMemLp2 c u
  ext1
  filter_upwards [MemLp.coeFn_toLp (projMemLp2 (c • u)).2,
    MemLp.coeFn_toLp (projMemLp2 u).2,
    Lp.coeFn_smul c (toCubeL2 u)] with θ hcu hu hsmul
  rw [hsmul, Pi.smul_apply]
  change (((projMemLp2 (c • u)).2).toLp (projMemLp2 (c • u)).1) θ =
    c • (((projMemLp2 u).2).toLp (projMemLp2 u).1) θ
  rw [hcu, hu, congr_arg Subtype.val hp]; rfl

/-- Sesquilinear form `B(f, g)` of Becker (`arXiv:2304.02345`, Section 3.1) on
`(Fin 3 → ℝ) → ℂ`. -/
noncomputable def sesquilinearB (f g : (Fin 3 → ℝ) → ℂ) : ℂ :=
  sesquilinearBLp (toCubeL2 f) (toCubeL2 g)

theorem sesquilinearB_def (f g : (Fin 3 → ℝ) → ℂ) :
    sesquilinearB f g = sesquilinearBLp (toCubeL2 f) (toCubeL2 g) := rfl

/-- Quadratic form `Q(f) = Re B(f, f)` of Becker (`arXiv:2304.02345`, Conjecture 1). -/
noncomputable def quadraticQ (f : (Fin 3 → ℝ) → ℂ) : ℝ :=
  (sesquilinearB f f).re

theorem quadraticQ_def (f : (Fin 3 → ℝ) → ℂ) :
    quadraticQ f = (sesquilinearB f f).re := rfl

/-- Conjecture 1 (`\label{conjecture}`, lines 72–79 of `arXiv:2304.02345`, restating
Conjecture 1.4 of Carneiro–Foschi–Oliveira e Silva–Thiele, *Rev. Mat. Iberoam.* 33 (2017),
1463–1486): `Q(f) ≥ 0` for all real-valued, `(2π)³`-periodic, antipodal functions
`f ∈ L²((S¹)³)`. -/
def BeckerConjecture : Prop :=
  ∀ f : (Fin 3 → ℝ) → ℂ,
    IsTwoPiPeriodic3 f → IsAntipodal3 f → MemLp f 2 (volume.restrict cube2Pi3) →
    (∀ θ, (f θ).im = 0) → 0 ≤ quadraticQ f

theorem BeckerConjecture_def :
    BeckerConjecture ↔
      ∀ f : (Fin 3 → ℝ) → ℂ,
        IsTwoPiPeriodic3 f → IsAntipodal3 f → MemLp f 2 (volume.restrict cube2Pi3) →
        (∀ θ, (f θ).im = 0) → 0 ≤ quadraticQ f := Iff.rfl

theorem sesquilinearB_eq_toLp {u v : (Fin 3 → ℝ) → ℂ}
    (hu : MemLp u 2 (volume.restrict cube2Pi3)) (hv : MemLp v 2 (volume.restrict cube2Pi3)) :
    sesquilinearB u v = sesquilinearBLp (hu.toLp u) (hv.toLp v) := by
  rw [sesquilinearB_def, toCubeL2_eq_toLp hu, toCubeL2_eq_toLp hv]

theorem sesquilinearB_eq_sesquilinearBInt {u v : (Fin 3 → ℝ) → ℂ}
    (hu_m : Measurable u) (hu_per : IsTwoPiPeriodic3 u)
    (hu_L2 : MemLp u 2 (volume.restrict cube2Pi3))
    (hv_m : Measurable v) (hv_per : IsTwoPiPeriodic3 v)
    (hv_L2 : MemLp v 2 (volume.restrict cube2Pi3)) :
    sesquilinearB u v = sesquilinearBInt u v := by
  rw [sesquilinearB_eq_toLp hu_L2 hv_L2, sesquilinearBLp_def]
  have hae_u : extPeriod (hu_L2.toLp u) =ᵐ[volume.restrict cube2Pi3] u := by
    filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, MemLp.coeFn_toLp hu_L2] with θ hθ h1
    rw [extPeriod_eq_on_cube2Pi3 _ hθ, h1]
  have hae_v : extPeriod (hv_L2.toLp v) =ᵐ[volume.restrict cube2Pi3] v := by
    filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, MemLp.coeFn_toLp hv_L2] with θ hθ h1
    rw [extPeriod_eq_on_cube2Pi3 _ hθ, h1]
  exact (sesquilinearBInt_congr_left (measurable_extPeriod _) (isTwoPiPeriodic3_extPeriod _)
    (memLp_extPeriod _) hu_m hu_per hu_L2 hae_u).trans
    (sesquilinearBInt_congr_right (measurable_extPeriod _) (isTwoPiPeriodic3_extPeriod _)
      (memLp_extPeriod _) hv_m hv_per hv_L2 hae_v)

theorem sesquilinearB_add_left (u₁ u₂ v : (Fin 3 → ℝ) → ℂ) :
    sesquilinearB (u₁ + u₂) v = sesquilinearB u₁ v + sesquilinearB u₂ v := by
  rw [sesquilinearB_def, sesquilinearB_def, sesquilinearB_def, toCubeL2_add,
    sesquilinearBLp_add_left]

theorem sesquilinearB_smul_left (c : ℂ) (u v : (Fin 3 → ℝ) → ℂ) :
    sesquilinearB (c • u) v = c * sesquilinearB u v := by
  rw [sesquilinearB_def, sesquilinearB_def, toCubeL2_smul, sesquilinearBLp_smul_left]

theorem sesquilinearB_add_right (u v₁ v₂ : (Fin 3 → ℝ) → ℂ) :
    sesquilinearB u (v₁ + v₂) = sesquilinearB u v₁ + sesquilinearB u v₂ := by
  rw [sesquilinearB_def, sesquilinearB_def, sesquilinearB_def, toCubeL2_add,
    sesquilinearBLp_add_right]

theorem sesquilinearB_smul_right (c : ℂ) (u v : (Fin 3 → ℝ) → ℂ) :
    sesquilinearB u (c • v) = star c * sesquilinearB u v := by
  rw [sesquilinearB_def, sesquilinearB_def, toCubeL2_smul, sesquilinearBLp_smul_right]

end Papers.arxiv_2304_02345
