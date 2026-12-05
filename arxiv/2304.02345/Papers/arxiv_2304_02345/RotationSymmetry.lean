module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.SesquilinearB

/-!
# Kernel of `B` and Simultaneous Diagonal Rotation Symmetry (`arxiv-2304.02345`)

Formalization of the pushforward radial-multiplier identity, the constant-function kernel property
(`B(1, v) = B(u, 1) = 0`, `Q(1) = 0`), planar rotations `rot2D`, and simultaneous diagonal rotation
invariance (`B(R_t u, R_t v) = B(u, v)`) for Lars Becker, *Sharp Fourier extension for functions
with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Pushforward radial-multiplier identity and constant kernel**:
  `triplePushforward_radial_mul`, `integral_radial_mul_triplePushforward`,
  `sesquilinearB_const_left`, `sesquilinearB_const_right`, `quadraticQ_const`.
- **Simultaneous diagonal rotation invariance**:
  `rot2D`, `triplePushforward_diagShift`, `sesquilinearB_diagShift`.

## Source correspondence

In `main.tex`:
- Section 1 (line 93): `sesquilinearB_const_left`, `sesquilinearB_const_right`, `quadraticQ_const`.
- Section 3.1 (line 167): `sesquilinearB_diagShift`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real InnerProductSpace ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2304_02345

/-! ### 1. Pushforward Radial-Multiplier Identity and Constant Kernel of `B` -/

private lemma measurable_sumThree3 : Measurable sumThree := by
  have heq : sumThree = fun θ ↦ circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) :=
    funext sumThree_def
  rw [heq]
  exact (((continuous_circlePoint.comp (continuous_apply 0)).add
    (continuous_circlePoint.comp (continuous_apply 1))).add
    (continuous_circlePoint.comp (continuous_apply 2))).measurable

private lemma sumThree_update_two_pi (θ : Fin 3 → ℝ) (i : Fin 3) :
    sumThree (Function.update θ i (θ i + 2 * Real.pi)) = sumThree θ := by
  fin_cases i <;> simp [sumThree_def]

private lemma measure_sub_circlePoint_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    volume {t : ℝ | x - circlePoint t = 0} = 0 := by
  have hsub : {t : ℝ | x - circlePoint t = 0} ⊆ {t : ℝ | circlePoint t = x} := by
    intro t ht; simp only [mem_ofPred_eq, sub_eq_zero] at ht ⊢; exact ht.symm
  refine measure_mono_null hsub ?_
  by_cases hx : ∃ t₀ : ℝ, circlePoint t₀ = x
  · rcases hx with ⟨t₀, rfl⟩
    have hset : {t : ℝ | circlePoint t = circlePoint t₀} =
        ⋃ k : ℤ, ({t₀ + (k : ℝ) * (2 * Real.pi)} : Set ℝ) := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
      constructor
      · intro ht
        have hcos : Real.cos t = Real.cos t₀ := by
          simpa [circlePoint_apply_zero] using
            congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
        have hsin : Real.sin t = Real.sin t₀ := by
          simpa [circlePoint_apply_one] using
            congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
        have hcos1 : Real.cos (t - t₀) = 1 := by
          rw [Real.cos_sub, hcos, hsin]
          linarith [Real.sin_sq_add_cos_sq t₀]
        rw [Real.cos_eq_one_iff] at hcos1
        rcases hcos1 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        linarith
      · rintro ⟨k, rfl⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, circlePoint_apply_zero]
          exact Function.Periodic.int_mul Real.cos_periodic k t₀
        · simp only [Fin.mk_one, Fin.isValue, circlePoint_apply_one]
          exact Function.Periodic.int_mul Real.sin_periodic k t₀
    rw [hset]
    exact measure_iUnion_null fun k ↦ measure_singleton _
  · push Not at hx
    have hemp : {t : ℝ | circlePoint t = x} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact hx t
    rw [hemp, measure_empty]

/-- Pointwise factoring of functions of `sumThree θ` out of `triplePushforward`: since every fiber
point `(θ₁, θ₂, θ₃)` over `x` satisfies `ω(θ₁) + ω(θ₂) + ω(θ₃) = x`, we have
`T(φ(sumThree ·) * w)(x) = φ(x) * (T w)(x)` for all `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem triplePushforward_radial_mul (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (w : (Fin 3 → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforward (fun θ ↦ φ (sumThree θ) * w θ) x =
      φ x * triplePushforward w x := by
  rw [triplePushforward_def, triplePushforward_def, ← integral_const_mul]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_sub_circlePoint_eq_zero x)] with t hne _
  simp only [mem_compl_iff, mem_ofPred_eq] at hne
  dsimp only
  split_ifs with hlt
  · set y := x - circlePoint t
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hne
    have hsum1 : sumThree ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] = x := by
      have h0 : ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 0 = twoCircleAngleMinus y := rfl
      have h1 : ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 1 = twoCircleAnglePlus y := rfl
      have h2 : ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 2 = t := rfl
      rw [sumThree_def, h0, h1, h2, circlePoint_twoCircleAngle_add hy0 hlt]
      dsimp only [y]; abel
    have hsum2 : sumThree ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] = x := by
      have h0 : ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 0 = twoCircleAnglePlus y := rfl
      have h1 : ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 1 = twoCircleAngleMinus y := rfl
      have h2 : ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 2 = t := rfl
      rw [sumThree_def, h0, h1, h2, add_comm (circlePoint (twoCircleAnglePlus y)),
        circlePoint_twoCircleAngle_add hy0 hlt]
      dsimp only [y]; abel
    rw [hsum1, hsum2]
    ring
  · simp

/-- Integral identity `∫_{ℝ²} φ(x) (T w)(x) dx = ∫_{(0, 2π)³} φ(sumThree θ) w(θ) dθ` for bounded
measurable `φ` and measurable `(2π)³`-periodic `L²` functions `w`. -/
theorem integral_radial_mul_triplePushforward {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bound : ∀ x, ‖φ x‖ ≤ C)
    {w : (Fin 3 → ℝ) → ℂ} (hw_meas : Measurable w) (hw_per : IsTwoPiPeriodic3 w)
    (hw_L2 : MemLp w 2 (volume.restrict cube2Pi3)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), φ x * triplePushforward w x =
      ∫ θ in cube2Pi3, φ (sumThree θ) * w θ := by
  let u : (Fin 3 → ℝ) → ℂ := fun θ ↦ φ (sumThree θ) * w θ
  have hu_meas : Measurable u := (hφ_meas.comp measurable_sumThree3).mul hw_meas
  have hu_per : IsTwoPiPeriodic3 u := fun θ i ↦ by
    dsimp only [u]
    rw [sumThree_update_two_pi θ i, hw_per θ i]
  have hu_L2 : MemLp u 2 (volume.restrict cube2Pi3) := by
    refine hw_L2.of_le_mul (c := max C 0) hu_meas.aestronglyMeasurable ?_
    filter_upwards with θ
    dsimp only [u]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hφ_bound _).trans (le_max_left C 0)) (norm_nonneg _)
  have hint := integrable_triplePushforward_of_memLp2 hu_meas hu_per hu_L2
  have hcongr : (fun x ↦ φ x * triplePushforward w x) = triplePushforward u := by
    ext x; exact (triplePushforward_radial_mul φ w x).symm
  rw [hcongr]
  exact hint.2.2

private lemma triplePushforward_const_ae (c : ℂ) :
    triplePushforward (fun _ ↦ c) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ c * (rhoFormula ‖x‖ : ℂ) := by
  have h1 := integrable_triplePushforward_of_nonneg (P := fun _ ↦ (1 : ℝ))
    measurable_const (fun _ ↦ zero_le_one) (fun _ _ ↦ rfl) (by
      simp only [ENNReal.ofReal_one, setLIntegral_const, Real.volume_Ioo, sub_zero]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.one_lt_top
        ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  filter_upwards [h1.1, triplePushforwardENNReal_one_ae_eq_rhoFormula] with x hx1 hx2
  have hsm : (fun _ : Fin 3 → ℝ ↦ c) = c • fun _ : Fin 3 → ℝ ↦ (1 : ℂ) := by ext; simp
  rw [hsm, triplePushforward_smul]
  have h1c : triplePushforward (fun _ ↦ (1 : ℂ)) x =
      ((triplePushforwardENNReal (fun _ ↦ (1 : ℝ≥0∞)) x).toReal : ℂ) := by
    simpa [ENNReal.ofReal_one] using hx1
  rw [h1c, hx2, ENNReal.toReal_ofReal (rhoFormula_nonneg ‖x‖)]

private lemma triplePushforward_star (v : (Fin 3 → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforward (fun θ ↦ starRingEnd ℂ (v θ)) x =
      starRingEnd ℂ (triplePushforward v x) := by
  rw [triplePushforward_def, triplePushforward_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  dsimp only
  split_ifs
  · simp only [map_mul, map_add, Complex.conj_ofReal]
  · simp

private lemma integral_neg_E2 (g : EuclideanSpace ℝ (Fin 2) → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), g (-x) = ∫ x : EuclideanSpace ℝ (Fin 2), g x := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  exact hmp.integral_comp e.measurableEmbedding g

private lemma sesquilinearBInt_const_left_of_regular (c : ℂ) {v : (Fin 3 → ℝ) → ℂ}
    (hv_m : Measurable v) (hv_per : IsTwoPiPeriodic3 v)
    (hv_L2 : MemLp v 2 (volume.restrict cube2Pi3)) :
    sesquilinearBInt (fun _ ↦ c) v = 0 := by
  rw [sesquilinearBInt_def, sub_eq_zero]
  have hpush : (∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (fun _ ↦ c) x *
        starRingEnd ℂ (triplePushforward v (-x))) =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        ((radialKernelWeight ‖x‖ : ℂ) * c) * starRingEnd ℂ (triplePushforward v x) := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (fun _ ↦ c) x *
          starRingEnd ℂ (triplePushforward v (-x))) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          ((radialKernelWeight ‖-x‖ : ℂ) * c) * starRingEnd ℂ (triplePushforward v (-x)) := by
      filter_upwards [triplePushforward_const_ae c] with x hx
      rw [hx, radialKernelWeight_def, norm_neg]
      push_cast; ring
    rw [integral_congr_ae hcongr]
    exact integral_neg_E2 fun x ↦
      ((radialKernelWeight ‖x‖ : ℂ) * c) * starRingEnd ℂ (triplePushforward v x)
  rw [hpush]
  have hrad := integral_radial_mul_triplePushforward
    (φ := fun x : EuclideanSpace ℝ (Fin 2) ↦ (radialKernelWeight ‖x‖ : ℂ) * c)
    ((Complex.measurable_ofReal.comp
      (measurable_radialKernelWeight.comp continuous_norm.measurable)).mul measurable_const)
    (C := 500 * ‖c‖)
    (fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_radialKernelWeight_le _) (norm_nonneg _))
    (w := fun θ ↦ starRingEnd ℂ (v θ))
    (continuous_star.measurable.comp hv_m)
    (fun θ i ↦ by simp [hv_per θ i])
    (by
      have hconj_eq : (fun θ ↦ starRingEnd ℂ (v θ)) = star v := rfl
      rw [hconj_eq]
      exact hv_L2.star)
  simp_rw [triplePushforward_star] at hrad
  rw [hrad]

private lemma sesquilinearBInt_const_right_of_regular {u : (Fin 3 → ℝ) → ℂ}
    (hu_m : Measurable u) (hu_per : IsTwoPiPeriodic3 u)
    (hu_L2 : MemLp u 2 (volume.restrict cube2Pi3)) (c : ℂ) :
    sesquilinearBInt u (fun _ ↦ c) = 0 := by
  rw [sesquilinearBInt_def, sub_eq_zero]
  have hpush : (∫ x : EuclideanSpace ℝ (Fin 2),
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
        starRingEnd ℂ (triplePushforward (fun _ ↦ c) (-x))) =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        ((radialKernelWeight ‖x‖ : ℂ) * starRingEnd ℂ c) * triplePushforward u x := by
    have hneg_ae : triplePushforward (fun _ ↦ c) ∘ Neg.neg =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin 2) ↦ c * (rhoFormula ‖x‖ : ℂ) := by
      have h1 := (Measure.measurePreserving_neg
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).quasiMeasurePreserving.ae
        (triplePushforward_const_ae c)
      filter_upwards [h1] with x hx
      simpa [norm_neg] using hx
    refine integral_congr_ae ?_
    filter_upwards [hneg_ae] with x hx
    change ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
        starRingEnd ℂ ((triplePushforward (fun _ ↦ c) ∘ Neg.neg) x) = _
    rw [hx, radialKernelWeight_def]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [hpush]
  have hrad := integral_radial_mul_triplePushforward
    (φ := fun x : EuclideanSpace ℝ (Fin 2) ↦ (radialKernelWeight ‖x‖ : ℂ) * starRingEnd ℂ c)
    ((Complex.measurable_ofReal.comp
      (measurable_radialKernelWeight.comp continuous_norm.measurable)).mul measurable_const)
    (C := 500 * ‖c‖)
    (fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (abs_radialKernelWeight_le _) (norm_nonneg _))
    hu_m hu_per hu_L2
  rw [hrad]
  refine setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ by ring

private lemma cube2Pi3_eq :
    cube2Pi3 = Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi) := rfl

private lemma memLp_const_cube2Pi3 (c : ℂ) :
    MemLp (fun _ : Fin 3 → ℝ ↦ c) 2 (volume.restrict cube2Pi3) := by
  have hfin : Fact (volume cube2Pi3 < ⊤) := ⟨by
    rw [cube2Pi3_eq, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by
      rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  exact memLp_const c

/-- Constant functions lie in the left kernel of `B`: `B(c, v) = 0`
(`arXiv:2304.02345`, line 93). -/
theorem sesquilinearB_const_left (c : ℂ) (v : (Fin 3 → ℝ) → ℂ) :
    sesquilinearB (fun _ ↦ c) v = 0 := by
  rw [sesquilinearB_def, sesquilinearBLp_def]
  have hc_L2 := memLp_const_cube2Pi3 c
  have hae : extPeriod (toCubeL2 fun _ ↦ c) =ᵐ[volume.restrict cube2Pi3] fun _ ↦ c := by
    rw [toCubeL2_eq_toLp hc_L2]
    filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, MemLp.coeFn_toLp hc_L2] with θ hθ h1
    rw [extPeriod_eq_on_cube2Pi3 _ hθ, h1]
  exact (sesquilinearBInt_congr_left (measurable_extPeriod _) (isTwoPiPeriodic3_extPeriod _)
    (memLp_extPeriod _) measurable_const (fun _ _ ↦ rfl) hc_L2 hae).trans
    (sesquilinearBInt_const_left_of_regular c (measurable_extPeriod _)
      (isTwoPiPeriodic3_extPeriod _) (memLp_extPeriod _))

/-- Constant functions lie in the right kernel of `B`: `B(u, c) = 0`
(`arXiv:2304.02345`, line 93). -/
theorem sesquilinearB_const_right (u : (Fin 3 → ℝ) → ℂ) (c : ℂ) :
    sesquilinearB u (fun _ ↦ c) = 0 := by
  rw [sesquilinearB_def, sesquilinearBLp_def]
  have hc_L2 := memLp_const_cube2Pi3 c
  have hae : extPeriod (toCubeL2 fun _ ↦ c) =ᵐ[volume.restrict cube2Pi3] fun _ ↦ c := by
    rw [toCubeL2_eq_toLp hc_L2]
    filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, MemLp.coeFn_toLp hc_L2] with θ hθ h1
    rw [extPeriod_eq_on_cube2Pi3 _ hθ, h1]
  exact (sesquilinearBInt_congr_right (measurable_extPeriod _) (isTwoPiPeriodic3_extPeriod _)
    (memLp_extPeriod _) measurable_const (fun _ _ ↦ rfl) hc_L2 hae).trans
    (sesquilinearBInt_const_right_of_regular (measurable_extPeriod _)
      (isTwoPiPeriodic3_extPeriod _) (memLp_extPeriod _) c)

/-- Constant functions vanish under the quadratic form `Q`: `Q(c) = 0` (`arXiv:2304.02345`,
line 93). -/
theorem quadraticQ_const (c : ℂ) : quadraticQ (fun _ ↦ c) = 0 := by
  rw [quadraticQ_def, sesquilinearB_const_left, Complex.zero_re]

/-! ### 2. Simultaneous Diagonal Rotation Invariance `B(R_t u, R_t v) = B(u, v)` -/

/-- Planar rotation by angle `t : ℝ` on `EuclideanSpace ℝ (Fin 2)` as a linear isometry
equivalence. -/
noncomputable def rot2D (t : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x :=
    WithLp.toLp 2 ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1]
  invFun x :=
    WithLp.toLp 2
      ![Real.cos (-t) * x 0 - Real.sin (-t) * x 1, Real.sin (-t) * x 0 + Real.cos (-t) * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg]
      calc
        Real.cos t * (Real.cos t * x 0 - Real.sin t * x 1) -
            -Real.sin t * (Real.sin t * x 0 + Real.cos t * x 1)
          = (Real.sin t ^ 2 + Real.cos t ^ 2) * x 0 := by ring
        _ = x 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg]
      calc
        -Real.sin t * (Real.cos t * x 0 - Real.sin t * x 1) +
            Real.cos t * (Real.sin t * x 0 + Real.cos t * x 1)
          = (Real.sin t ^ 2 + Real.cos t ^ 2) * x 1 := by ring
        _ = x 1 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  right_inv x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg]
      calc
        Real.cos t * (Real.cos t * x 0 - -Real.sin t * x 1) -
            Real.sin t * (-Real.sin t * x 0 + Real.cos t * x 1)
          = (Real.sin t ^ 2 + Real.cos t ^ 2) * x 0 := by ring
        _ = x 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg]
      calc
        Real.sin t * (Real.cos t * x 0 - -Real.sin t * x 1) +
            Real.cos t * (-Real.sin t * x 0 + Real.cos t * x 1)
          = (Real.sin t ^ 2 + Real.cos t ^ 2) * x 1 := by ring
        _ = x 1 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  norm_map' x := by
    let y : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1]
    change ‖y‖ = ‖x‖
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc
        (Real.cos t * x 0 - Real.sin t * x 1) ^ 2 + (Real.sin t * x 0 + Real.cos t * x 1) ^ 2
          = (Real.sin t ^ 2 + Real.cos t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    nlinarith [norm_nonneg y, norm_nonneg x]

theorem rot2D_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D t x 0 = Real.cos t * x 0 - Real.sin t * x 1 := rfl

theorem rot2D_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D t x 1 = Real.sin t * x 0 + Real.cos t * x 1 := rfl

@[simp]
theorem rot2D_circlePoint (t α : ℝ) : rot2D t (circlePoint α) = circlePoint (α + t) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rot2D_apply_zero, circlePoint_apply_zero,
      circlePoint_apply_one, Real.cos_add]
    ring
  · simp only [Fin.mk_one, Fin.isValue, rot2D_apply_one, circlePoint_apply_zero,
      circlePoint_apply_one, Real.sin_add]
    ring

@[simp]
theorem rot2D_zero_apply (x : EuclideanSpace ℝ (Fin 2)) : rot2D 0 x = x := by
  ext i; fin_cases i
  · simp [rot2D_apply_zero]
  · simp [rot2D_apply_one]

theorem rot2D_add_apply (s t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D (s + t) x = rot2D s (rot2D t x) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rot2D_apply_zero, rot2D_apply_one, Real.cos_add,
      Real.sin_add]
    ring
  · simp only [Fin.mk_one, Fin.isValue, rot2D_apply_zero, rot2D_apply_one, Real.cos_add,
      Real.sin_add]
    ring

theorem rot2D_neg_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D (-t) (rot2D t x) = x := by
  rw [← rot2D_add_apply, neg_add_cancel, rot2D_zero_apply]

theorem rot2D_pi_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D Real.pi x = -x := by
  ext i; fin_cases i
  · simp [rot2D_apply_zero, Real.cos_pi, Real.sin_pi]
  · simp [rot2D_apply_one, Real.cos_pi, Real.sin_pi]

theorem rot2D_sumThree (t : ℝ) (θ : Fin 3 → ℝ) :
    rot2D t (sumThree θ) = sumThree (fun i ↦ θ i + t) := by
  rw [sumThree_def, sumThree_def, map_add, map_add,
    rot2D_circlePoint, rot2D_circlePoint, rot2D_circlePoint]

private lemma periodic_add_int_two_pi {u : (Fin 3 → ℝ) → ℂ} (hu : IsTwoPiPeriodic3 u)
    (a b c : ℝ) (k₁ k₂ k₃ : ℤ) :
    u ![a + (k₁ : ℝ) * (2 * Real.pi), b + (k₂ : ℝ) * (2 * Real.pi),
      c + (k₃ : ℝ) * (2 * Real.pi)] = u ![a, b, c] := by
  have h1 : ∀ (ψ : Fin 3 → ℝ) (i : Fin 3) (k : ℤ),
      u (Function.update ψ i (ψ i + (k : ℝ) * (2 * Real.pi))) = u ψ := by
    intro ψ i k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show Function.update ψ i (ψ i + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          Function.update (Function.update ψ i (ψ i + ((n : ℤ) : ℝ) * (2 * Real.pi))) i
            (Function.update ψ i (ψ i + ((n : ℤ) : ℝ) * (2 * Real.pi)) i + 2 * Real.pi) by
        rw [Function.update_self, Function.update_idem]; congr 1; push_cast; ring, hu, ih]
    | pred n ih =>
      have hstep := hu (Function.update ψ i (ψ i + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi))) i
      rw [show Function.update
          (Function.update ψ i (ψ i + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi))) i
          (Function.update ψ i (ψ i + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi)) i + 2 * Real.pi) =
          Function.update ψ i (ψ i + (-(n : ℤ) : ℤ) * (2 * Real.pi)) by
        rw [Function.update_self, Function.update_idem]; congr 1; push_cast; ring] at hstep
      exact hstep.symm.trans ih
  let ψ₀ : Fin 3 → ℝ := ![a, b, c]
  let ψ₁ := Function.update ψ₀ 0 (ψ₀ 0 + (k₁ : ℝ) * (2 * Real.pi))
  let ψ₂ := Function.update ψ₁ 1 (ψ₁ 1 + (k₂ : ℝ) * (2 * Real.pi))
  let ψ₃ := Function.update ψ₂ 2 (ψ₂ 2 + (k₃ : ℝ) * (2 * Real.pi))
  have heq : ![a + (k₁ : ℝ) * (2 * Real.pi), b + (k₂ : ℝ) * (2 * Real.pi),
      c + (k₃ : ℝ) * (2 * Real.pi)] = ψ₃ := by
    ext i; fin_cases i <;> simp [ψ₃, ψ₂, ψ₁, ψ₀]
  rw [heq]
  exact (h1 ψ₂ 2 k₃).trans ((h1 ψ₁ 1 k₂).trans (h1 ψ₀ 0 k₁))

private lemma circlePoint_argE2_of_ne_zero {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    circlePoint (argE2 y) = ‖y‖⁻¹ • y := by
  have hznorm : ‖(⟨y 0, y 1⟩ : ℂ)‖ = ‖y‖ := by
    have hsq : ‖(⟨y 0, y 1⟩ : ℂ)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]; simp [sq]
    nlinarith [norm_nonneg (⟨y 0, y 1⟩ : ℂ), norm_nonneg y]
  have hne_z : (⟨y 0, y 1⟩ : ℂ) ≠ 0 := by
    intro hz; apply hy; ext i; fin_cases i
    · exact congr_arg Complex.re hz
    · exact congr_arg Complex.im hz
  have hcos : ‖y‖ * Real.cos (argE2 y) = y 0 := by
    have h := Complex.norm_mul_cos_arg ⟨y 0, y 1⟩; rwa [hznorm, ← argE2_def] at h
  have hsin : ‖y‖ * Real.sin (argE2 y) = y 1 := by
    have h := Complex.norm_mul_sin_arg ⟨y 0, y 1⟩; rwa [hznorm, ← argE2_def] at h
  have hynorm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, circlePoint_apply_zero, PiLp.smul_apply, smul_eq_mul]
    rw [← hcos, inv_mul_cancel_left₀ hynorm_ne]
  · simp only [Fin.mk_one, Fin.isValue, circlePoint_apply_one, PiLp.smul_apply, smul_eq_mul]
    rw [← hsin, inv_mul_cancel_left₀ hynorm_ne]

/-- Polar angle transformation under planar rotation `rot2D t`: for every nonzero
`y : EuclideanSpace ℝ (Fin 2)`, `argE2 (rot2D t y)` agrees with `argE2 y + t` modulo `2π ℤ`. -/
theorem argE2_rot2D_sub_eq_int_two_pi (t : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    ∃ k : ℤ, argE2 (rot2D t y) = argE2 y + t + (k : ℝ) * (2 * Real.pi) := by
  have hrot_ne : rot2D t y ≠ 0 := by
    intro h0; exact hy (by simpa using congr_arg (rot2D (-t)) h0)
  have hcp : circlePoint (argE2 (rot2D t y)) = circlePoint (argE2 y + t) := by
    rw [circlePoint_argE2_of_ne_zero hrot_ne, (rot2D t).norm_map y,
      ← rot2D_circlePoint, circlePoint_argE2_of_ne_zero hy, map_smul]
  have hcos : Real.cos (argE2 (rot2D t y)) = Real.cos (argE2 y + t) := by
    simpa [circlePoint_apply_zero] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcp
  have hsin : Real.sin (argE2 (rot2D t y)) = Real.sin (argE2 y + t) := by
    simpa [circlePoint_apply_one] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcp
  have hcos1 : Real.cos (argE2 (rot2D t y) - (argE2 y + t)) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    linarith [Real.sin_sq_add_cos_sq (argE2 y + t)]
  rw [Real.cos_eq_one_iff] at hcos1
  rcases hcos1 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  linarith

/-- Pushforward equivariance under simultaneous diagonal angle shift:
`T(R_t u)(x) = (T u)(rot2D t x)` for every coordinatewise `2π`-periodic `u`. -/
theorem triplePushforward_diagShift {u : (Fin 3 → ℝ) → ℂ} (hu_per : IsTwoPiPeriodic3 u)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforward (diagShift t u) x = triplePushforward u (rot2D t x) := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let G : ℝ → ℂ := fun s ↦
    if ‖rot2D t x - circlePoint s‖ < 2 then
      let y := rot2D t x - circlePoint s
      (u ![twoCircleAngleMinus y, twoCircleAnglePlus y, s] +
        u ![twoCircleAnglePlus y, twoCircleAngleMinus y, s]) *
        ((twoCircleJacobian y)⁻¹ : ℝ)
    else 0
  have hG_per : Function.Periodic G (2 * Real.pi) := by
    intro s
    dsimp only [G]
    rw [circlePoint_add_two_pi]
    split_ifs with hlt
    · set y := rot2D t x - circlePoint s
      congr 1
      have h1 :=
        periodic_add_int_two_pi hu_per (twoCircleAngleMinus y) (twoCircleAnglePlus y) s 0 0 1
      have h2 :=
        periodic_add_int_two_pi hu_per (twoCircleAnglePlus y) (twoCircleAngleMinus y) s 0 0 1
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul] at h1 h2
      rw [h1, h2]
    · rfl
  let G_ac : AddCircle (2 * Real.pi) → ℂ := hG_per.lift
  have hG_ac : ∀ s : ℝ, G_ac (s : AddCircle (2 * Real.pi)) = G s := hG_per.lift_coe
  have hrot_int : triplePushforward u (rot2D t x) = ∫ s in Ioo 0 (2 * Real.pi), G (s + t) := by
    rw [triplePushforward_def, restrict_Ioo_eq_restrict_Ioc]
    have hA := AddCircle.integral_preimage (2 * Real.pi) 0 G_ac
    have hB := AddCircle.integral_preimage (2 * Real.pi) 0
      (fun b : AddCircle (2 * Real.pi) ↦ G_ac (b + (t : AddCircle (2 * Real.pi))))
    have hshift : (∫ b : AddCircle (2 * Real.pi), G_ac (b + (t : AddCircle (2 * Real.pi)))) =
        ∫ b : AddCircle (2 * Real.pi), G_ac b :=
      integral_add_right_eq_self (G := AddCircle (2 * Real.pi)) G_ac (t : AddCircle (2 * Real.pi))
    simp only [zero_add, hG_ac, ← QuotientAddGroup.mk_add] at hA hB
    rw [hA, ← hshift, ← hB]
  rw [hrot_int, triplePushforward_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_sub_circlePoint_eq_zero x)] with s hne _
  simp only [mem_compl_iff, mem_ofPred_eq] at hne
  dsimp only [G]
  have hy_rot : rot2D t x - circlePoint (s + t) = rot2D t (x - circlePoint s) := by
    rw [← rot2D_circlePoint, map_sub]
  rw [hy_rot, (rot2D t).norm_map (x - circlePoint s)]
  split_ifs with hlt
  · set y := x - circlePoint s
    have hjac : twoCircleJacobian (rot2D t y) = twoCircleJacobian y := by
      simp [twoCircleJacobian_def, (rot2D t).norm_map y]
    rw [hjac]
    congr 1
    obtain ⟨k, hk⟩ := argE2_rot2D_sub_eq_int_two_pi t hne
    have hplus : twoCircleAnglePlus (rot2D t y) =
        (twoCircleAnglePlus y + t) + (k : ℝ) * (2 * Real.pi) := by
      simp only [twoCircleAnglePlus_def, (rot2D t).norm_map y, hk]; ring
    have hminus : twoCircleAngleMinus (rot2D t y) =
        (twoCircleAngleMinus y + t) + (k : ℝ) * (2 * Real.pi) := by
      simp only [twoCircleAngleMinus_def, (rot2D t).norm_map y, hk]; ring
    have hu1 : u ![twoCircleAngleMinus (rot2D t y), twoCircleAnglePlus (rot2D t y), s + t] =
        diagShift t u ![twoCircleAngleMinus y, twoCircleAnglePlus y, s] := by
      rw [hminus, hplus,
        show s + t = (s + t) + (0 : ℤ) * (2 * Real.pi) by simp,
        periodic_add_int_two_pi hu_per]
      simp only [diagShift_apply]
      congr 1; ext i; fin_cases i <;> rfl
    have hu2 : u ![twoCircleAnglePlus (rot2D t y), twoCircleAngleMinus (rot2D t y), s + t] =
        diagShift t u ![twoCircleAnglePlus y, twoCircleAngleMinus y, s] := by
      rw [hplus, hminus,
        show s + t = (s + t) + (0 : ℤ) * (2 * Real.pi) by simp,
        periodic_add_int_two_pi hu_per]
      simp only [diagShift_apply]
      congr 1; ext i; fin_cases i <;> rfl
    rw [hu1, hu2]
  · rfl

private abbrev Torus3 := Fin 3 → AddCircle (2 * Real.pi)

private noncomputable def μCircle2Pi : Measure (AddCircle (2 * Real.pi)) :=
  @volume (AddCircle (2 * Real.pi)) (@AddCircle.measureSpace (2 * Real.pi) ⟨Real.two_pi_pos⟩)

private noncomputable def μTorus : Measure Torus3 :=
  Measure.pi fun _ : Fin 3 ↦ μCircle2Pi

private noncomputable def mkTorus (θ : Fin 3 → ℝ) : Torus3 :=
  fun i ↦ (θ i : AddCircle (2 * Real.pi))

private noncomputable def invTorus (z : Torus3) : Fin 3 → ℝ :=
  fun i ↦ (AddCircle.equivIoc (2 * Real.pi) 0 (hp := ⟨Real.two_pi_pos⟩) (z i) : ℝ)

private theorem measurePreserving_mkTorus :
    MeasurePreserving mkTorus (volume.restrict cube2Pi3) μTorus := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmk_meas : Measurable ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  refine ⟨Measurable.of_eval fun i ↦ hmk_meas.comp (measurable_pi_apply i), ?_⟩
  rw [cube2Pi3_eq, volume_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) μCircle2Pi := by
    have h := AddCircle.measurePreserving_mk (hT := h2pi) (2 * Real.pi) 0
    rw [zero_add] at h; exact h
  change (Measure.pi fun _ : Fin 3 ↦ volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).map
    (fun θ : Fin 3 → ℝ ↦ fun i ↦ ((θ i : ℝ) : AddCircle (2 * Real.pi))) =
    Measure.pi fun _ : Fin 3 ↦ μCircle2Pi
  rw [Measure.pi_map_pi fun _ ↦ hmp.measurable.aemeasurable]
  congr 1; funext i; exact hmp.map_eq

private lemma liftTorus_mkTorus {α : Type*} {G : (Fin 3 → ℝ) → α}
    (hG_per : ∀ θ (i : Fin 3), G (Function.update θ i (θ i + 2 * Real.pi)) = G θ)
    (θ : Fin 3 → ℝ) : G (invTorus (mkTorus θ)) = G θ := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h1 : ∀ (ψ : Fin 3 → ℝ) (i : Fin 3) (n : ℤ),
      G (Function.update ψ i (ψ i + n • (2 * Real.pi))) = G ψ := by
    intro ψ i n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hupd : Function.update ψ i (ψ i + (k + 1 : ℤ) • (2 * Real.pi)) =
          Function.update (Function.update ψ i (ψ i + (k : ℤ) • (2 * Real.pi))) i
            (Function.update ψ i (ψ i + (k : ℤ) • (2 * Real.pi)) i + 2 * Real.pi) := by
        rw [Function.update_self, Function.update_idem]; congr 1
        simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]; ring
      rw [hupd, hG_per, ih]
    | pred k ih =>
      have hupd : Function.update ψ i (ψ i + (-k : ℤ) • (2 * Real.pi)) =
          Function.update (Function.update ψ i (ψ i + (-k - 1 : ℤ) • (2 * Real.pi))) i
            (Function.update ψ i (ψ i + (-k - 1 : ℤ) • (2 * Real.pi)) i + 2 * Real.pi) := by
        rw [Function.update_self, Function.update_idem]; congr 1
        simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
      rw [← ih, hupd, hG_per]
  have hk : ∀ i : Fin 3, ∃ n : ℤ, invTorus (mkTorus θ) i = θ i + n • (2 * Real.pi) := by
    intro i
    have hq : ((invTorus (mkTorus θ) i : ℝ) : AddCircle (2 * Real.pi)) =
        (θ i : AddCircle (2 * Real.pi)) := by
      dsimp only [invTorus, mkTorus]; exact AddCircle.coe_equivIoc (y := mkTorus θ i)
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hq
    rcases hq with ⟨n, hn⟩; exact ⟨n, by linarith⟩
  choose n hn using hk
  have hvec : invTorus (mkTorus θ) =
      let θ₀ := Function.update θ 0 (θ 0 + n 0 • (2 * Real.pi))
      let θ₁ := Function.update θ₀ 1 (θ₀ 1 + n 1 • (2 * Real.pi))
      Function.update θ₁ 2 (θ₁ 2 + n 2 • (2 * Real.pi)) := by
    ext i; fin_cases i <;> simp [hn]
  rw [hvec]; dsimp only
  rw [h1, h1, h1]

private lemma lintegral_cube2Pi3_shift_ennreal {G : (Fin 3 → ℝ) → ℝ≥0∞} (hG_meas : Measurable G)
    (hG_per : ∀ θ (i : Fin 3), G (Function.update θ i (θ i + 2 * Real.pi)) = G θ) (t : ℝ) :
    ∫⁻ θ in cube2Pi3, G (fun i ↦ θ i + t) = ∫⁻ θ in cube2Pi3, G θ := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcoord : Measurable (fun y : AddCircle (2 * Real.pi) ↦
      (AddCircle.equivIoc (2 * Real.pi) 0 y : ℝ)) :=
    measurable_subtype_coe.comp
      (AddCircle.measurableEquivIoc (hT := h2pi) (T := 2 * Real.pi) 0).measurable
  have hinv_m : Measurable invTorus :=
    Measurable.of_eval fun i ↦ by dsimp only [invTorus]; exact hcoord.comp (measurable_pi_apply i)
  let gT : Torus3 → ℝ≥0∞ := fun z ↦ G (invTorus z)
  have hgT_m : Measurable gT := hG_meas.comp hinv_m
  let c : Torus3 := fun _ : Fin 3 ↦ (t : AddCircle (2 * Real.pi))
  have hmp_add : MeasurePreserving (fun z : Torus3 ↦ z + c) μTorus μTorus := by
    have hmp1 : MeasurePreserving
        (fun y : AddCircle (2 * Real.pi) ↦ y + (t : AddCircle (2 * Real.pi)))
        volume volume := measurePreserving_add_right volume _
    refine ⟨measurable_add_const _, ?_⟩
    change (Measure.pi fun _ : Fin 3 ↦ volume).map
      (fun z : Torus3 ↦ fun i ↦ z i + (t : AddCircle (2 * Real.pi))) =
      Measure.pi fun _ : Fin 3 ↦ volume
    rw [Measure.pi_map_pi fun _ ↦ hmp1.measurable.aemeasurable]
    congr 1; funext i; exact hmp1.map_eq
  have h1 : ∫⁻ θ in cube2Pi3, G (fun i ↦ θ i + t) = ∫⁻ z : Torus3, gT (z + c) ∂μTorus := by
    have hcongr : (fun θ : Fin 3 → ℝ ↦ G (fun i ↦ θ i + t)) = fun θ ↦ gT (mkTorus θ + c) := by
      ext θ
      have hmk : mkTorus (fun i ↦ θ i + t) = mkTorus θ + c := by
        ext i; simp [mkTorus, c, QuotientAddGroup.mk_add]
      dsimp only [gT]; rw [← hmk, liftTorus_mkTorus hG_per]
    rw [hcongr]
    exact measurePreserving_mkTorus.lintegral_comp'
      (hgT_m.comp (measurable_add_const c)).aemeasurable
  have h2 : ∫⁻ θ in cube2Pi3, G θ = ∫⁻ z : Torus3, gT z ∂μTorus := by
    have hcongr : G = fun θ ↦ gT (mkTorus θ) := by
      ext θ; dsimp only [gT]; rw [liftTorus_mkTorus hG_per]
    rw [hcongr]
    exact measurePreserving_mkTorus.lintegral_comp' hgT_m.aemeasurable
  rw [h1, hmp_add.lintegral_comp' hgT_m.aemeasurable, ← h2]

private lemma integral_Ioc_add_eq_of_periodic {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi)) (t : ℝ) :
    ∫ s in Ioc 0 (2 * Real.pi), g (s + t) = ∫ s in Ioc 0 (2 * Real.pi), g s := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let G_ac : AddCircle (2 * Real.pi) → ℂ := hg_per.lift
  have hG_ac : ∀ s : ℝ, G_ac (s : AddCircle (2 * Real.pi)) = g s := hg_per.lift_coe
  have hA := AddCircle.integral_preimage (2 * Real.pi) 0 G_ac
  have hB := AddCircle.integral_preimage (2 * Real.pi) 0
    (fun b : AddCircle (2 * Real.pi) ↦ G_ac (b + (t : AddCircle (2 * Real.pi))))
  have hshift : (∫ b : AddCircle (2 * Real.pi), G_ac (b + (t : AddCircle (2 * Real.pi)))) =
      ∫ b : AddCircle (2 * Real.pi), G_ac b :=
    integral_add_right_eq_self (G := AddCircle (2 * Real.pi)) G_ac (t : AddCircle (2 * Real.pi))
  simp only [zero_add, hG_ac, ← QuotientAddGroup.mk_add] at hA hB
  rw [hA, ← hshift, ← hB]

private lemma integral_cube2Pi3_shift_complex {G : (Fin 3 → ℝ) → ℂ} (hG_m : Measurable G)
    (hG_per : IsTwoPiPeriodic3 G) (hG_int : IntegrableOn G cube2Pi3 volume) (t : ℝ) :
    ∫ θ in cube2Pi3, G (fun i ↦ θ i + t) = ∫ θ in cube2Pi3, G θ := by
  let I : Set ℝ := Ioc 0 (2 * Real.pi)
  have hI_meas : MeasurableSet I := measurableSet_Ioc
  have hG_shift_m : Measurable (fun θ : Fin 3 → ℝ ↦ G (fun i ↦ θ i + t)) :=
    hG_m.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const)
  have hG_shift_int : IntegrableOn (fun θ : Fin 3 → ℝ ↦ G (fun i ↦ θ i + t)) cube2Pi3 volume := by
    refine ⟨hG_shift_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hfin := hG_int.2
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    rwa [lintegral_cube2Pi3_shift_ennreal hG_m.eNorm (fun θ i ↦ by simp [hG_per θ i]) t]
  have hiter : ∀ {H : (Fin 3 → ℝ) → ℂ}, IntegrableOn H cube2Pi3 volume →
      (∫ θ in cube2Pi3, H θ) =
        ∫ t₁ in I, ∫ t₂ in I, ∫ t₃ in I, H ![t₁, t₂, t₃] := by
    intro H hH
    have hmp0 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
    let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
    let e1 := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
    have hpre0 : e0 ⁻¹' cube2Pi3 = I ×ˢ (Set.univ.pi fun _ : Fin 2 ↦ I) := by
      ext ⟨t₁, y⟩
      simp only [mem_preimage, cube2Pi3_eq, mem_univ_pi, mem_prod, e0, I]
      refine ⟨fun h ↦ ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩, fun ⟨h0, hj⟩ i ↦ ?_⟩
      refine Fin.cases ?_ ?_ i
      · simpa using h0
      · intro j; simpa using hj j
    have hH0 : IntegrableOn (H ∘ e0) (I ×ˢ (Set.univ.pi fun _ : Fin 2 ↦ I))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hpre0]
      exact (hmp0.integrableOn_comp_preimage e0.measurableEmbedding).mpr hH
    have hstep_prod0 : ∫ x in e0 ⁻¹' cube2Pi3, H (e0 x) =
        ∫ t₁ in I, ∫ y in Set.univ.pi fun _ : Fin 2 ↦ I, H (e0 (t₁, y)) := by
      rw [hpre0, Measure.volume_eq_prod]
      exact setIntegral_prod (H ∘ e0) hH0
    rw [← hmp0.setIntegral_preimage_emb e0.measurableEmbedding H cube2Pi3, hstep_prod0]
    let S2 : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ I
    have hS2_meas : MeasurableSet S2 := MeasurableSet.univ_pi fun _ ↦ hI_meas
    have hH0_ind : Integrable ((I ×ˢ S2).indicator (H ∘ e0)) (volume.prod volume) :=
      (integrable_indicator_iff (hI_meas.prod hS2_meas)).mpr hH0
    refine setIntegral_congr_ae hI_meas ?_
    filter_upwards [Integrable.prod_right_ae hH0_ind] with t₁ ht₁_ind ht₁_mem
    have ht₁ : IntegrableOn (fun y : Fin 2 → ℝ ↦ H (e0 (t₁, y))) S2 := by
      rw [← integrable_indicator_iff hS2_meas]
      refine ht₁_ind.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ S2
      · simp [ht₁_mem, hy]
      · have hnot : (t₁, y) ∉ I ×ˢ S2 := fun h ↦ hy h.2
        simp [hy, hnot]
    have hmp1 := (volume_preserving_finTwoArrow ℝ).symm
    have hpre1 : e1 ⁻¹' S2 = I ×ˢ I := by
      ext ⟨t₂, t₃⟩
      simp only [mem_preimage, S2, mem_univ_pi, mem_prod, e1, I]
      refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, fun ⟨h2, h3⟩ j ↦ ?_⟩
      fin_cases j <;> simp [h2, h3]
    have hH1 : IntegrableOn (fun p : ℝ × ℝ ↦ H (e0 (t₁, e1 p))) (I ×ˢ I)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hpre1]
      exact (hmp1.integrableOn_comp_preimage e1.measurableEmbedding).mpr ht₁
    have hstep_prod1 : ∫ y in e1 ⁻¹' S2, H (e0 (t₁, e1 y)) =
        ∫ t₂ in I, ∫ t₃ in I, H (e0 (t₁, e1 (t₂, t₃))) := by
      rw [hpre1, Measure.volume_eq_prod]
      exact setIntegral_prod (fun p : ℝ × ℝ ↦ H (e0 (t₁, e1 p))) hH1
    rw [← hmp1.setIntegral_preimage_emb e1.measurableEmbedding
        (fun y : Fin 2 → ℝ ↦ H (e0 (t₁, y))) S2, hstep_prod1]
    refine setIntegral_congr_fun hI_meas fun t₂ _ ↦ ?_
    refine setIntegral_congr_fun hI_meas fun t₃ _ ↦ ?_
    congr 1; ext i; fin_cases i <;> rfl
  rw [hiter hG_shift_int, hiter hG_int]
  have hstep3 : ∀ t₁ t₂ : ℝ,
      (∫ t₃ in I, G (fun i ↦ (![t₁, t₂, t₃] : Fin 3 → ℝ) i + t)) =
        ∫ t₃ in I, G ![t₁ + t, t₂ + t, t₃] := by
    intro t₁ t₂
    have hcongr : (fun t₃ : ℝ ↦ G (fun i ↦ (![t₁, t₂, t₃] : Fin 3 → ℝ) i + t)) =
        fun t₃ ↦ G ![t₁ + t, t₂ + t, t₃ + t] := by
      ext t₃; congr 1; ext i; fin_cases i <;> rfl
    rw [hcongr]
    exact integral_Ioc_add_eq_of_periodic (g := fun s ↦ G ![t₁ + t, t₂ + t, s]) (fun s ↦ by
      dsimp only
      have hs2 : (![t₁ + t, t₂ + t, s] : Fin 3 → ℝ) 2 = s := rfl
      have hupd : Function.update (![t₁ + t, t₂ + t, s] : Fin 3 → ℝ) 2
          ((![t₁ + t, t₂ + t, s] : Fin 3 → ℝ) 2 + 2 * Real.pi) =
          ![t₁ + t, t₂ + t, s + 2 * Real.pi] := by rw [hs2]; ext i; fin_cases i <;> rfl
      rw [← hupd, hG_per]) t
  simp_rw [hstep3]
  have hstep2 : ∀ t₁ : ℝ,
      (∫ t₂ in I, ∫ t₃ in I, G ![t₁ + t, t₂ + t, t₃]) =
        ∫ t₂ in I, ∫ t₃ in I, G ![t₁ + t, t₂, t₃] := by
    intro t₁
    exact integral_Ioc_add_eq_of_periodic (g := fun s ↦ ∫ t₃ in I, G ![t₁ + t, s, t₃]) (fun s ↦ by
      dsimp only
      refine setIntegral_congr_fun hI_meas fun t₃ _ ↦ ?_
      have hs1 : (![t₁ + t, s, t₃] : Fin 3 → ℝ) 1 = s := rfl
      have hupd : Function.update (![t₁ + t, s, t₃] : Fin 3 → ℝ) 1
          ((![t₁ + t, s, t₃] : Fin 3 → ℝ) 1 + 2 * Real.pi) =
          ![t₁ + t, s + 2 * Real.pi, t₃] := by rw [hs1]; ext i; fin_cases i <;> rfl
      rw [← hupd, hG_per]) t
  simp_rw [hstep2]
  exact integral_Ioc_add_eq_of_periodic (g := fun s ↦ ∫ t₂ in I, ∫ t₃ in I, G ![s, t₂, t₃])
    (fun s ↦ by
      dsimp only
      refine setIntegral_congr_fun hI_meas fun t₂ _ ↦ ?_
      refine setIntegral_congr_fun hI_meas fun t₃ _ ↦ ?_
      have hs0 : (![s, t₂, t₃] : Fin 3 → ℝ) 0 = s := rfl
      have hupd : Function.update (![s, t₂, t₃] : Fin 3 → ℝ) 0
          ((![s, t₂, t₃] : Fin 3 → ℝ) 0 + 2 * Real.pi) =
          ![s + 2 * Real.pi, t₂, t₃] := by rw [hs0]; ext i; fin_cases i <;> rfl
      rw [← hupd, hG_per]) t

/-- Simultaneous diagonal rotation invariance of `B`:
`B(R_t u, R_t v) = B(u, v)` (`arXiv:2304.02345`, Section 3.1, line 167). -/
theorem sesquilinearB_diagShift (t : ℝ) {u v : (Fin 3 → ℝ) → ℂ}
    (hu_m : Measurable u) (hu_per : IsTwoPiPeriodic3 u)
    (hu_L2 : MemLp u 2 (volume.restrict cube2Pi3))
    (hv_m : Measurable v) (hv_per : IsTwoPiPeriodic3 v)
    (hv_L2 : MemLp v 2 (volume.restrict cube2Pi3)) :
    sesquilinearB (diagShift t u) (diagShift t v) = sesquilinearB u v := by
  have hu_sm : Measurable (diagShift t u) :=
    hu_m.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const)
  have hv_sm : Measurable (diagShift t v) :=
    hv_m.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const)
  rw [sesquilinearB_eq_sesquilinearBInt hu_sm (diagShift_isTwoPiPeriodic3 hu_per t)
      (memLp_diagShift_cube2Pi3 hu_per hu_L2 t) hv_sm (diagShift_isTwoPiPeriodic3 hv_per t)
      (memLp_diagShift_cube2Pi3 hv_per hv_L2 t),
    sesquilinearB_eq_sesquilinearBInt hu_m hu_per hu_L2 hv_m hv_per hv_L2,
    sesquilinearBInt_def, sesquilinearBInt_def]
  congr 1
  · let G : (Fin 3 → ℝ) → ℂ := fun θ ↦
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * u θ * starRingEnd ℂ (v θ)
    have hG_m : Measurable G :=
      ((Complex.measurable_ofReal.comp
        (measurable_radialKernelWeight.comp measurable_sumThree3.norm)).mul hu_m).mul
        (continuous_star.measurable.comp hv_m)
    have hG_per : IsTwoPiPeriodic3 G := fun θ i ↦ by
      dsimp only [G]; rw [sumThree_update_two_pi θ i, hu_per θ i, hv_per θ i]
    have hG_int : IntegrableOn G cube2Pi3 volume :=
      integrable_radialKernel_mul hu_L2 hv_L2
    have hcongr : (fun θ : Fin 3 → ℝ ↦
        (radialKernelWeight ‖sumThree θ‖ : ℂ) * diagShift t u θ *
          starRingEnd ℂ (diagShift t v θ)) = fun θ ↦ diagShift t G θ := by
      ext θ; dsimp only [G, diagShift_apply]
      rw [← rot2D_sumThree t θ, (rot2D t).norm_map (sumThree θ)]
    rw [hcongr]
    exact integral_cube2Pi3_shift_complex hG_m hG_per hG_int t
  · let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward u x *
        starRingEnd ℂ (triplePushforward v (-x))
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward (diagShift t u) x *
          starRingEnd ℂ (triplePushforward (diagShift t v) (-x))) =
        fun x ↦ H (rot2D t x) := by
      ext x; dsimp only [H]
      rw [triplePushforward_diagShift hu_per t x, triplePushforward_diagShift hv_per t (-x),
        (rot2D t).norm_map x, map_neg]
    rw [hcongr]
    let e_rot : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (rot2D t).toHomeomorph.toMeasurableEquiv
    exact (rot2D t).measurePreserving.integral_comp e_rot.measurableEmbedding H

end Papers.arxiv_2304_02345
