module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.FiberDisintegration

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dimension Reduction (Lemma 5) and `12π (I(f) - II(f))` Bound (`arxiv-2304.02345`)

Formalization of Lemma 5, the radial `12π`-reduction of `B(f, f)` for
`f ∈ X_d`, and the `12π (I(f) - II(f))` lower bound (`\eqref{eq I def}`) for Lars Becker,
*Sharp Fourier extension for functions with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Reduced diagonal and off-diagonal terms**: `termI`, `termII`, `termI_eq_domainC2`,
  `termI_eq_hausdorff`.
- **Dimension reduction and `12π (I(f) - II(f))` bound**:
  `sesquilinearB_eq_twelve_pi_homogMode`, `dim_reduction`, `sesquilinearB_self_ge_twelve_pi_sub`.

## Source correspondence

In `main.tex`:
- Section 3.2, Lemma `\label{lem dimred}` (lines 233–267):
  `sesquilinearB_eq_twelve_pi_homogMode`, `dim_reduction`.
- Section 3.3, equation `\eqref{eq I def}` (lines 270–276):
  `termI`, `termII`, `sesquilinearB_self_ge_twelve_pi_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real InnerProductSpace ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2304_02345

/-! ### 1. Diagonal Term `I(f)`, Off-Diagonal Term `II(f)`, and Domain Transfer -/

/-- Diagonal term `I(f)` in `B(f, f) ≥ 12π (I(f) - II(f))` (`\eqref{eq I def}` of
`arXiv:2304.02345`). -/
noncomputable def termI (f : (Fin 3 → ℝ) → ℂ) : ℝ :=
  ∫ u in domainCShift2,
    (weightA (hyperplaneMap u) - 1) *
      (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
      ‖f (hyperplaneMap u)‖ ^ 2

theorem termI_def (f : (Fin 3 → ℝ) → ℂ) :
    termI f =
      ∫ u in domainCShift2,
        (weightA (hyperplaneMap u) - 1) *
          (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
          ‖f (hyperplaneMap u)‖ ^ 2 := rfl

/-- Off-diagonal term `II(f)` in `B(f, f) ≥ 12π (I(f) - II(f))` (`\eqref{eq I def}` of
`arXiv:2304.02345`). -/
noncomputable def termII (f : (Fin 3 → ℝ) → ℂ) : ℝ :=
  (1 / (12 * Real.pi)) *
    ∫ x : EuclideanSpace ℝ (Fin 2),
      |‖x‖ ^ 2 - 1| * (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x).toReal ^ 2

theorem termII_def (f : (Fin 3 → ℝ) → ℂ) :
    termII f =
      (1 / (12 * Real.pi)) *
        ∫ x : EuclideanSpace ℝ (Fin 2),
          |‖x‖ ^ 2 - 1| * (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x).toReal ^ 2 := rfl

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

private lemma measurable_vec3_fn {α : Type*} [MeasurableSpace α]
    {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x ↦ ![f x, g x, h x] := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private lemma measurable_weightA_fn : Measurable weightA := by
  have heq : weightA = fun θ ↦ ‖sumThree θ‖ ^ 2 := funext weightA_def
  rw [heq]
  exact measurable_sumThree3.norm.pow_const 2

private lemma measurable_rhoFormula_fn : Measurable rhoFormula := by
  have hrho_eq : rhoFormula = fun r : ℝ ↦
      if 0 < r ∧ r < 3 ∧ r ≠ 1 then
        (triplePushforwardENNReal (fun _ ↦ 1) (WithLp.toLp 2 ![r, 0])).toReal
      else 0 := by
    ext r; split_ifs with h
    · have hnorm : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ = r := by
        have hsq : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)), h.1]
      have h1 := triplePushforwardENNReal_one_eq_rhoFormula
        (x := (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)))
        (hnorm.symm ▸ h.1) (hnorm.symm ▸ h.2.1) (hnorm.symm ▸ h.2.2)
      rw [hnorm] at h1
      rw [h1, ENNReal.toReal_ofReal (rhoFormula_nonneg r)]
    · simp [rhoFormula_def, h]
  have hpt_meas : Measurable fun r : ℝ ↦
      (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_id
    · exact measurable_const
  rw [hrho_eq]
  refine Measurable.ite ?_ ((measurable_triplePushforwardENNReal measurable_const).comp
    hpt_meas).ennreal_toReal measurable_const
  exact (measurableSet_Ioi (a := (0 : ℝ))).inter
    ((measurableSet_Iio (a := (3 : ℝ))).inter (measurableSet_singleton (1 : ℝ)).compl)

private lemma exp_int_mul_pi_mul_I (d : ℤ) :
    Complex.exp ((d : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ d := by
  rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have harg : (((k + k : ℤ) : ℂ) * Real.pi * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hpow : (-1 : ℂ) ^ (k + k) = 1 := by
      rw [show k + k = 2 * k by ring, zpow_mul]; simp
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, hpow]
  · have harg : (((2 * k + 1 : ℤ) : ℂ) * Real.pi * Complex.I) =
        Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]; simp
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      hpow]

private lemma integrableOn_G_sq_prism {G : (Fin 3 → ℝ) → ℂ} (hG_m : Measurable G)
    {C : ℝ} (hC : 0 ≤ C) {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hbound : ∀ θ, ‖G θ‖ ≤ C * ‖f θ‖ ^ 2) :
    IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ G θ.ofLp) prismP volume ∧
      IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ G θ.ofLp) prismPShift volume := by
  have hm : AEStronglyMeasurable (fun θ : EuclideanSpace ℝ (Fin 3) ↦ G θ.ofLp) volume :=
    (hG_m.comp (PiLp.continuous_ofLp 2 _).measurable).aestronglyMeasurable
  let D : (Fin 3 → ℝ) → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal C * ‖f θ‖ₑ ^ 2
  have hdom : ∀ θ : Fin 3 → ℝ, ‖G θ‖ₑ ≤ D θ := fun θ ↦ by
    calc
      ‖G θ‖ₑ = ENNReal.ofReal ‖G θ‖ := by rw [ofReal_norm]
      _ ≤ ENNReal.ofReal (C * ‖f θ‖ ^ 2) := ENNReal.ofReal_le_ofReal (hbound θ)
      _ = ENNReal.ofReal C * ‖f θ‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hD_per : ∀ θ (i : Fin 3), D (Function.update θ i (θ i + 2 * Real.pi)) = D θ :=
    fun θ i ↦ by dsimp only [D]; rw [hf_per θ i]
  have hcube_ico : cube2Pi3 =ᵐ[volume] pi univ (fun _ : Fin 3 ↦ Ico (0 : ℝ) (2 * Real.pi)) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico
  have hlt := hf_L2.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top] at hlt
  · simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlt
    have hD_cube : ∫⁻ θ in cube2Pi3, D θ < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
    have hD_P : ∫⁻ θ : EuclideanSpace ℝ (Fin 3) in prismP, D θ.ofLp < ⊤ := by
      rw [← lintegral_cube_eq_lintegral_prismP hD_per, ← setLIntegral_congr hcube_ico]
      exact hD_cube
    have hD_P' : ∫⁻ θ : EuclideanSpace ℝ (Fin 3) in prismPShift, D θ.ofLp < ⊤ := by
      rw [← lintegral_prismP_eq_lintegral_prismPShift hD_per]
      exact hD_P
    refine ⟨⟨hm.restrict,
        (setLIntegral_mono' measurableSet_prismP fun θ _ ↦ hdom θ).trans_lt hD_P⟩,
      ⟨hm.restrict,
        (setLIntegral_mono' measurableSet_prismPShift fun θ _ ↦ hdom θ).trans_lt hD_P'⟩⟩
  · exact hf_m.aestronglyMeasurable

private lemma diag_integral_eq_twelve_pi_termI {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f) :
    (∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * f θ * starRingEnd ℂ (f θ)) =
      ((12 * Real.pi * termI f : ℝ) : ℂ) := by
  let H_r : (Fin 3 → ℝ) → ℝ := fun θ ↦
    (weightA θ - 1) * rhoFormula ‖sumThree θ‖ * ‖f θ‖ ^ 2
  let H_c : (Fin 3 → ℝ) → ℂ := fun θ ↦ (H_r θ : ℂ)
  have hpt : ∀ θ : Fin 3 → ℝ,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * f θ * starRingEnd ℂ (f θ) = H_c θ := by
    intro θ
    have hconj : f θ * starRingEnd ℂ (f θ) = ((‖f θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hw : radialKernelWeight ‖sumThree θ‖ = (weightA θ - 1) * rhoFormula ‖sumThree θ‖ := by
      rw [radialKernelWeight_def, weightA_def]
    dsimp only [H_c, H_r]
    rw [mul_assoc, hconj, ← Complex.ofReal_mul, hw]
  have hper_Hc : IsTwoPiPeriodic3 H_c := fun θ i ↦ by
    dsimp only [H_c, H_r]
    rw [weightA_def, weightA_def, sumThree_update_two_pi θ i, hf_per θ i]
  have hshift_H : ∀ (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      H_r (hyperplaneMap u + t • diagVec3).ofLp = H_r (hyperplaneMap u).ofLp := by
    intro u t; dsimp only [H_r]
    have hvec : (hyperplaneMap u + t • diagVec3).ofLp =
        fun i ↦ (hyperplaneMap u).ofLp i + t := by
      ext i; simp [diagVec3_apply]
    rw [weightA_def, weightA_def, hvec, ← rot2D_sumThree t (hyperplaneMap u),
      (rot2D t).norm_map (sumThree (hyperplaneMap u))]
    change (‖sumThree (hyperplaneMap u)‖ ^ 2 - 1) * rhoFormula ‖sumThree (hyperplaneMap u)‖ *
      ‖diagShift t f (hyperplaneMap u)‖ ^ 2 = _
    rw [hf_hom t (hyperplaneMap u), norm_mul,
      show (d : ℂ) * (t : ℂ) * Complex.I = (((d : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hmeas_H : Measurable H_r :=
    (((measurable_weightA_fn.sub measurable_const).mul
      (measurable_rhoFormula_fn.comp measurable_sumThree3.norm)).mul (hf_m.norm.pow_const 2))
  have hint_Hc_prism : IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ H_c θ.ofLp)
      prismPShift volume := by
    refine (integrableOn_G_sq_prism
      (show Measurable H_c from Complex.measurable_ofReal.comp hmeas_H)
      (C := 500) (by norm_num) hf_m hf_per hf_L2 fun θ ↦ ?_).2
    dsimp only [H_c, H_r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg ‖f θ‖), ← abs_mul, weightA_def, ← radialKernelWeight_def]
    exact mul_le_mul_of_nonneg_right (abs_radialKernelWeight_le _) (sq_nonneg _)
  have hcongr : (∫ θ in cube2Pi3,
      (radialKernelWeight ‖sumThree θ‖ : ℂ) * f θ * starRingEnd ℂ (f θ)) =
      ∫ θ in cube2Pi3, H_c θ :=
    setIntegral_congr_fun measurableSet_cube2Pi3 fun θ _ ↦ hpt θ
  have hcube_ico : cube2Pi3 =ᵐ[volume] pi univ (fun _ : Fin 3 ↦ Ico 0 (2 * Real.pi)) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico
  rw [hcongr, setIntegral_congr_set hcube_ico,
    integral_cube_eq_integral_prismP hper_Hc,
    integral_prismP_eq_integral_prismPShift hper_Hc,
    integral_prismPShift_eq hint_Hc_prism]
  have hinner : (∫ u in domainCShift2, ∫ t in Ico 0 (2 * Real.pi),
      H_c (hyperplaneMap u + t • diagVec3).ofLp) =
      ∫ u in domainCShift2, RCLike.ofReal (2 * Real.pi * H_r (hyperplaneMap u).ofLp) := by
    refine setIntegral_congr_fun measurableSet_domainCShift2 fun u _ ↦ ?_
    have hconst : ∀ t : ℝ, H_c (hyperplaneMap u + t • diagVec3).ofLp =
        H_c (hyperplaneMap u).ofLp :=
      fun t ↦ congr_arg Complex.ofReal (hshift_H u t)
    simp_rw [hconst]
    rw [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, Complex.real_smul,
      RCLike.ofReal_eq_complex_ofReal]
    dsimp only [H_c]; push_cast; ring
  have hsmul : (Real.sqrt 3 : ℝ) •
      ((∫ u in domainCShift2, 2 * Real.pi * H_r (hyperplaneMap u).ofLp : ℝ) : ℂ) =
      ((Real.sqrt 3 * ∫ u in domainCShift2, 2 * Real.pi * H_r (hyperplaneMap u).ofLp : ℝ) :
        ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_mul]
  rw [hinner, integral_ofReal, RCLike.ofReal_eq_complex_ofReal, hsmul]
  congr 1
  rw [integral_const_mul (r := (2 * Real.pi : ℝ)), termI_def, ← mul_assoc,
    ← integral_const_mul (r := (Real.sqrt 3 * (2 * Real.pi) : ℝ)),
    ← integral_const_mul (r := (12 * Real.pi : ℝ))]
  refine setIntegral_congr_fun measurableSet_domainCShift2 fun u _ ↦ ?_
  dsimp only [H_r]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Equality of `termI f` over `domainCShift2` and `domainC2` for every `f ∈ X_d`. -/
theorem termI_eq_domainC2 {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f) :
    termI f = ∫ u in domainC2,
      (weightA (hyperplaneMap u) - 1) *
        (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
        ‖f (hyperplaneMap u).ofLp‖ ^ 2 := by
  let H_r : (Fin 3 → ℝ) → ℝ := fun θ ↦
    (weightA θ - 1) * (rhoFormula ‖sumThree θ‖ / (2 * Real.sqrt 3)) * ‖f θ‖ ^ 2
  let H_c : (Fin 3 → ℝ) → ℂ := fun θ ↦ (H_r θ : ℂ)
  have hper_Hc : IsTwoPiPeriodic3 H_c := fun θ i ↦ by
    dsimp only [H_c, H_r]
    rw [weightA_def, weightA_def, sumThree_update_two_pi θ i, hf_per θ i]
  have hshift_H : ∀ (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      H_r (hyperplaneMap u + t • diagVec3).ofLp = H_r (hyperplaneMap u).ofLp := by
    intro u t; dsimp only [H_r]
    have hvec : (hyperplaneMap u + t • diagVec3).ofLp = fun i ↦ (hyperplaneMap u).ofLp i + t := by
      ext i; simp [diagVec3_apply]
    rw [weightA_def, weightA_def, hvec, ← rot2D_sumThree t (hyperplaneMap u),
      (rot2D t).norm_map (sumThree (hyperplaneMap u))]
    change (‖sumThree (hyperplaneMap u)‖ ^ 2 - 1) *
        (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
        ‖diagShift t f (hyperplaneMap u)‖ ^ 2 = _
    rw [hf_hom t (hyperplaneMap u), norm_mul,
      show (d : ℂ) * (t : ℂ) * Complex.I = (((d : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hmeas_H : Measurable H_r :=
    (((measurable_weightA_fn.sub measurable_const).mul
      ((measurable_rhoFormula_fn.comp measurable_sumThree3.norm).div_const _)).mul
      (hf_m.norm.pow_const 2))
  have hint_prism :
      IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ H_c θ.ofLp) prismP volume ∧
        IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ H_c θ.ofLp) prismPShift volume := by
    refine integrableOn_G_sq_prism
      (show Measurable H_c from Complex.measurable_ofReal.comp hmeas_H)
      (C := 500 / (2 * Real.sqrt 3)) (by positivity) hf_m hf_per hf_L2 fun θ ↦ ?_
    dsimp only [H_c, H_r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 3),
      abs_of_nonneg (sq_nonneg ‖f θ‖)]
    have hrad_eq :
        |weightA θ - 1| * |rhoFormula ‖sumThree θ‖| = |radialKernelWeight ‖sumThree θ‖| := by
      rw [← abs_mul, radialKernelWeight_def, weightA_def]
    rw [← mul_div_assoc, hrad_eq]
    have hb : |radialKernelWeight ‖sumThree θ‖| / (2 * Real.sqrt 3) ≤ 500 / (2 * Real.sqrt 3) :=
      div_le_div_of_nonneg_right (abs_radialKernelWeight_le ‖sumThree θ‖) (by positivity)
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hP_eq : ∫ θ in prismP, H_c θ.ofLp = ∫ θ in prismPShift, H_c θ.ofLp :=
    integral_prismP_eq_integral_prismPShift hper_Hc
  rw [integral_prismP_eq hint_prism.1, integral_prismPShift_eq hint_prism.2] at hP_eq
  have hP_re := congr_arg Complex.re hP_eq
  have h_re_smul : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet S →
      (Real.sqrt 3 • ∫ u in S, ∫ t in Ico (0 : ℝ) (2 * Real.pi),
        H_c (hyperplaneMap u + t • diagVec3).ofLp).re =
      Real.sqrt 3 * 2 * Real.pi * ∫ u in S, H_r (hyperplaneMap u).ofLp := by
    intro S hS
    have hinner : (∫ u in S, ∫ t in Ico (0 : ℝ) (2 * Real.pi),
        H_c (hyperplaneMap u + t • diagVec3).ofLp) =
        ∫ u in S, RCLike.ofReal (2 * Real.pi * H_r (hyperplaneMap u).ofLp) := by
      refine setIntegral_congr_fun hS fun u _ ↦ ?_
      have hconst : ∀ t : ℝ, H_c (hyperplaneMap u + t • diagVec3).ofLp =
          H_c (hyperplaneMap u).ofLp :=
        fun t ↦ congr_arg Complex.ofReal (hshift_H u t)
      simp_rw [hconst]
      rw [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, Complex.real_smul,
        RCLike.ofReal_eq_complex_ofReal]
      dsimp only [H_c]; push_cast; ring
    rw [hinner, integral_ofReal, RCLike.ofReal_eq_complex_ofReal, Complex.real_smul,
      ← Complex.ofReal_mul, Complex.ofReal_re, integral_const_mul (r := (2 * Real.pi : ℝ))]
    ring
  rw [h_re_smul measurableSet_domainC2, h_re_smul measurableSet_domainCShift2] at hP_re
  have h_eq := mul_left_cancel₀ (by positivity : Real.sqrt 3 * 2 * Real.pi ≠ 0) hP_re
  rw [termI_def]
  exact h_eq.symm

/-- Hausdorff-measure (`μHE[2]`) form of `termI f` on `domainCHalfOpen` for every `f ∈ X_d`. -/
theorem termI_eq_hausdorff {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f) :
    termI f = ∫ θ in domainCHalfOpen,
      (weightA θ - 1) * (rhoFormula ‖sumThree θ‖ / (2 * Real.sqrt 3)) *
        ‖f θ.ofLp‖ ^ 2 ∂μHE[2] := by
  rw [termI_eq_domainC2 hf_m hf_per hf_L2 hf_hom,
    setIntegral_hyperplaneMap_eq_hausdorff measurableSet_domainC2
      (fun θ ↦ (weightA θ - 1) * (rhoFormula ‖sumThree θ‖ / (2 * Real.sqrt 3)) * ‖f θ.ofLp‖ ^ 2),
    image_hyperplaneMap_domainC2]

/-! ### 2. Radial `12π` Reduction, Lemma 5 (`lem dimred`), and `12π (I(f) - II(f))` Bound -/

private lemma offdiag_integral_eq_twelve_pi {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f) :
    IntegrableOn
        (fun v : ℝ ↦ ((v - 1 : ℝ) : ℂ) *
          ((‖fiberPushforwardC (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ) v‖ ^ 2 : ℝ) :
            ℂ))
        (Ioi (0 : ℝ)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin 2),
          ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward f x *
            starRingEnd ℂ (triplePushforward f (-x))) =
        ((12 * Real.pi : ℝ) : ℂ) * (-1 : ℂ) ^ d *
          ∫ v in Ioi (0 : ℝ),
            ((v - 1 : ℝ) : ℂ) *
              ((‖fiberPushforwardC
                  (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ) v‖ ^ 2 : ℝ) : ℂ) := by
  let w : (Fin 3 → ℝ) → ℂ := fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ
  have hw_m : Measurable w := (measurable_phaseLambda_zero d).mul hf_m
  let K : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward f x *
      starRingEnd ℂ (triplePushforward f (-x))
  let h : ℝ → ℂ := fun v ↦
    ((-1 : ℂ) ^ d * ((12 : ℝ) : ℂ)) *
      (((v - 1 : ℝ) : ℂ) * ((‖fiberPushforwardC w v‖ ^ 2 : ℝ) : ℂ))
  have hK_int : Integrable K volume :=
    integrable_triplePushforward_kernel_mul hf_m hf_per hf_L2 hf_m hf_per hf_L2
  have hh_m : Measurable h :=
    measurable_const.mul
      ((Complex.measurable_ofReal.comp (measurable_id.sub measurable_const)).mul
        (Complex.measurable_ofReal.comp ((measurable_fiberPushforwardC hw_m).norm.pow_const 2)))
  have hK_rad : ∀ (r : ℝ), 0 < r → ∀ (φ : ℝ),
      K (WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]) = h (r ^ 2) := by
    intro r hr φ
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
    have hx_rot : WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ] = rot2D φ x₀ := by
      ext i; fin_cases i
      · simp [x₀, rot2D_apply_zero]; ring
      · simp [x₀, rot2D_apply_one]; ring
    have hx_norm : ‖rot2D φ x₀‖ ^ 2 = r ^ 2 := by
      rw [(rot2D φ).norm_map, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
    have hpair := triplePushforward_homogMode_rot2D_pair hf_per hf_hom φ φ x₀ x₀
    rw [sub_self, mul_zero, Complex.exp_zero, one_mul] at hpair
    have hneg : triplePushforward f (-x₀) = (-1 : ℂ) ^ d * triplePushforward f x₀ := by
      rw [← rot2D_pi_apply x₀, ← triplePushforward_diagShift hf_per Real.pi x₀]
      have hsm : diagShift Real.pi f = Complex.exp (d * Real.pi * Complex.I) • f := by
        ext θ; rw [hf_hom Real.pi θ]; rfl
      rw [hsm, triplePushforward_smul, exp_int_mul_pi_mul_I d]
    have hx₀_sqrt : x₀ = WithLp.toLp 2 ![Real.sqrt (r ^ 2), 0] := by
      simp [x₀, Real.sqrt_sq hr.le]
    have hTw : triplePushforward f x₀ =
        ((2 * Real.sqrt 3 : ℝ) : ℂ) * fiberPushforwardC w (r ^ 2) := by
      have hf_eq_w : triplePushforward f x₀ = triplePushforward w x₀ :=
        (triplePushforward_phaseLambda_axis d f hr.le).symm
      have hne : (2 * (Real.sqrt 3 : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      rw [hf_eq_w, fiberPushforwardC_def, ← hx₀_sqrt, Complex.ofReal_mul, Complex.ofReal_ofNat,
        mul_div_cancel₀ _ hne]
    have hnorm_sq : ‖triplePushforward f x₀‖ ^ 2 = 12 * ‖fiberPushforwardC w (r ^ 2)‖ ^ 2 := by
      rw [hTw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 3),
        mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hmc : triplePushforward f x₀ * starRingEnd ℂ (triplePushforward f x₀) =
        ((‖triplePushforward f x₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hconj_m1 : starRingEnd ℂ ((-1 : ℂ) ^ d) = (-1 : ℂ) ^ d := by
      rw [map_zpow₀, map_neg, map_one]
    dsimp only [K, h]
    rw [hx_rot, hx_norm, mul_assoc, hpair, hneg, map_mul, hconj_m1,
      mul_left_comm (triplePushforward f x₀), hmc, hnorm_sq]
    push_cast; ring
  have hpol := integral_E2_eq_pi_mul_radial hK_int hh_m hK_rad
  let c : ℂ := (-1 : ℂ) ^ d * ((12 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (Complex.ofReal_ne_zero.mpr (by norm_num))
  have hfun : (fun v : ℝ ↦ ((v - 1 : ℝ) : ℂ) * ((‖fiberPushforwardC w v‖ ^ 2 : ℝ) : ℂ)) =
      fun v ↦ c⁻¹ * h v := by
    ext v; dsimp only [h, c]
    rw [← mul_assoc (c⁻¹), inv_mul_cancel₀ hc_ne, one_mul]
  have hint_v : IntegrableOn
      (fun v : ℝ ↦ ((v - 1 : ℝ) : ℂ) * ((‖fiberPushforwardC w v‖ ^ 2 : ℝ) : ℂ))
      (Ioi (0 : ℝ)) volume := by
    rw [hfun]; exact hpol.1.const_mul c⁻¹
  refine ⟨hint_v, ?_⟩
  have heq_h : ∫ x : EuclideanSpace ℝ (Fin 2), K x =
      ((12 * Real.pi : ℝ) : ℂ) * (-1 : ℂ) ^ d *
        ∫ v in Ioi (0 : ℝ), ((v - 1 : ℝ) : ℂ) * ((‖fiberPushforwardC w v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hpol.2, Complex.real_smul]
    have hpull : ∫ v in Ioi (0 : ℝ), h v =
        c * ∫ v in Ioi (0 : ℝ),
          ((v - 1 : ℝ) : ℂ) * ((‖fiberPushforwardC w v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_const_mul]
    rw [hpull]; dsimp only [c]; push_cast; ring
  exact heq_h

/-- Reduced radial `12π` formula for `sesquilinearB f f` on every `f ∈ X_d` (`IsHomogMode d f`),
expressing the off-diagonal pushforward pairing in terms of the `C`-fiber pushforward
`fiberPushforwardC (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ)`. -/
theorem sesquilinearB_eq_twelve_pi_homogMode {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f) :
    sesquilinearB f f =
      ((12 * Real.pi : ℝ) : ℂ) *
        ((termI f : ℂ) -
          (-1 : ℂ) ^ d *
            ∫ v in Ioi (0 : ℝ),
              ((v - 1 : ℝ) : ℂ) *
                ((‖fiberPushforwardC
                    (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ) v‖ ^ 2 : ℝ) : ℂ)) := by
  rw [sesquilinearB_eq_sesquilinearBInt hf_m hf_per hf_L2 hf_m hf_per hf_L2,
    sesquilinearBInt_def, diag_integral_eq_twelve_pi_termI hf_m hf_per hf_L2 hf_hom,
    (offdiag_integral_eq_twelve_pi hf_m hf_per hf_L2 hf_hom).2]
  push_cast; ring

/-- Dimension reduction (Lemma 5, `\label{lem dimred}` of `arXiv:2304.02345`):
for every `d : ℤ`, there exists a separable unit-modulus phase `lam : ℝ³ × ℝ³ → S¹` (witnessed
by `phaseLambda d`, with `lam = 1` when `d = 0`) such that for every `f ∈ X_d` (`IsAntipodal3 f`
and `IsHomogMode d f`), `fiberPushforwardC (fun θ ↦ lam 0 (WithLp.toLp 2 θ) * f θ)` realizes
the Hausdorff `C`-fiber integral over `domainCHalfOpen` and `sesquilinearB f f` equals `12π`
times `termI f` minus the weighted `L²` norm of that `C`-fiber pushforward. -/
theorem dim_reduction (d : ℤ) :
    ∃ lam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ θ θ', ‖lam θ θ'‖ = 1) ∧
      (d = 0 → ∀ θ θ', lam θ θ' = 1) ∧
      (∀ θ θ', lam θ' θ = lam 0 θ * starRingEnd ℂ (lam 0 θ')) ∧
      ∀ {f : (Fin 3 → ℝ) → ℂ},
        Measurable f → MemLp f 2 (volume.restrict cube2Pi3) →
        IsAntipodal3 f → IsHomogMode d f →
        (∀ {φ : ℝ → ℂ}, Measurable φ → ∀ {Cφ : ℝ}, (∀ v, ‖φ v‖ ≤ Cφ) →
          ∫ v in Ioi (0 : ℝ),
            φ v * fiberPushforwardC (fun θ ↦ lam 0 (WithLp.toLp 2 θ) * f θ) v =
          ∫ θ in domainCHalfOpen,
            φ (weightA θ) * (lam 0 θ * f θ.ofLp) ∂μHE[2]) ∧
        sesquilinearB f f =
          ((12 * Real.pi : ℝ) : ℂ) *
            ((termI f : ℂ) -
              ∫ v in Ioi (0 : ℝ),
                ((v - 1 : ℝ) : ℂ) *
                  ((‖fiberPushforwardC
                      (fun θ ↦ lam 0 (WithLp.toLp 2 θ) * f θ) v‖ ^ 2 : ℝ) : ℂ)) := by
  refine ⟨phaseLambda d, norm_phaseLambda d, ?_, phaseLambda_eq_mul_conj d, ?_⟩
  · rintro rfl θ θ'; exact phaseLambda_zero θ θ'
  · intro f hf_m hf_L2 hf_anti hf_hom
    have hf_per := hf_anti.isTwoPiPeriodic3
    refine ⟨fun {φ} hφ_m {Cφ} hφ_bdd ↦
      integral_fiberPushforwardC_phaseLambda_hausdorff hf_m hf_per hf_L2 hf_hom hφ_m hφ_bdd, ?_⟩
    rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpow : (-1 : ℂ) ^ (k + k) = 1 := by
        rw [show k + k = 2 * k by ring, zpow_mul]; simp
      rw [sesquilinearB_eq_twelve_pi_homogMode hf_m hf_per hf_L2 hf_hom, hpow, one_mul]
    · have hf0 : ∀ θ : Fin 3 → ℝ, f θ = 0 := by
        intro θ
        let θ₀ := Function.update θ 0 (θ 0 + Real.pi)
        let θ₁ := Function.update θ₀ 1 (θ₀ 1 + Real.pi)
        let θ₂ := Function.update θ₁ 2 (θ₁ 2 + Real.pi)
        have hvec : θ₂ = fun i ↦ θ i + Real.pi := by
          ext i; fin_cases i <;> simp [θ₂, θ₁, θ₀]
        have hpi : diagShift Real.pi f θ = f θ := by
          rw [diagShift_apply, ← hvec, hf_anti θ₁ 2, hf_anti θ₀ 1, hf_anti θ 0]
        have hhom := hf_hom Real.pi θ
        rw [hpi, exp_int_mul_pi_mul_I (2 * k + 1)] at hhom
        have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
          rw [zpow_add₀ (by norm_num), zpow_mul]; simp
        rw [hpow] at hhom
        have h2 : (2 : ℂ) * f θ = 0 := by linear_combination hhom
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hfeq : f = fun _ ↦ 0 := funext hf0
      rw [hfeq, sesquilinearB_const_left]
      have hI0 : termI (fun _ ↦ (0 : ℂ)) = 0 := by simp [termI_def]
      simp [hI0, fiberPushforwardC_def, triplePushforward_def]

/-- Fundamental lower bound `12π (I(f) - II(f)) ≤ Re B(f, f)` for every `f ∈ X_d`
(`\eqref{eq I def}` of `arXiv:2304.02345`). -/
theorem sesquilinearB_self_ge_twelve_pi_sub {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f) :
    12 * Real.pi * (termI f - termII f) ≤ (sesquilinearB f f).re := by
  have hred_eq : sesquilinearB f f =
      ((12 * Real.pi * termI f : ℝ) : ℂ) -
        ∫ x : EuclideanSpace ℝ (Fin 2),
          ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward f x *
            starRingEnd ℂ (triplePushforward f (-x)) := by
    rw [sesquilinearB_eq_twelve_pi_homogMode hf_m hf_per hf_L2 hf_hom,
      mul_sub, ← mul_assoc, ← (offdiag_integral_eq_twelve_pi hf_m hf_per hf_L2 hf_hom).2]
    push_cast; ring
  rw [hred_eq, Complex.sub_re, Complex.ofReal_re]
  have hpi_ne : 12 * Real.pi ≠ 0 := by positivity
  have htwelve : 12 * Real.pi * (termI f - termII f) =
      12 * Real.pi * termI f -
        ∫ x : EuclideanSpace ℝ (Fin 2),
          |‖x‖ ^ 2 - 1| * (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x).toReal ^ 2 := by
    rw [termII_def]; field_simp
  rw [htwelve]
  refine sub_le_sub_left ?_ _
  let K : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    ((‖x‖ ^ 2 - 1 : ℝ) : ℂ) * triplePushforward f x * starRingEnd ℂ (triplePushforward f (-x))
  let K_dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    |‖x‖ ^ 2 - 1| * (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x).toReal ^ 2
  have hK_int : Integrable K volume :=
    integrable_triplePushforward_kernel_mul hf_m hf_per hf_L2 hf_m hf_per hf_L2
  have hae_fin : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x < ⊤ := by
    refine ae_lt_top (measurable_triplePushforwardENNReal hf_m.eNorm) ?_
    have htot := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞))
      measurable_const hf_m.eNorm (fun θ i ↦ by simp [hf_per θ i])
    simp only [one_mul] at htot
    rw [htot, ← lintegral_cube2Pi3_eq_iterated hf_m.eNorm]
    have hfin : Fact (volume cube2Pi3 < ⊤) := ⟨by
      rw [cube2Pi3_def, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
    have hL1 := (hf_L2.mono_exponent one_le_two).eLpNorm_lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm hf_m.aestronglyMeasurable] at hL1
    exact hL1.ne
  have hK_dom_int : Integrable K_dom volume := by
    have hm_dom : Measurable K_dom :=
      (continuous_abs.comp ((continuous_norm.pow 2).sub continuous_const)).measurable.mul
        ((measurable_triplePushforwardENNReal hf_m.eNorm).ennreal_toReal.pow_const 2)
    refine ⟨hm_dom.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hae_le : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
        ‖K_dom x‖ₑ ≤ ENNReal.ofReal |‖x‖ ^ 2 - 1| *
          (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
            triplePushforwardENNReal (fun _ ↦ 1) x) := by
      filter_upwards [hae_fin] with x hx
      have hsq_enn : (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x) ^ 2 ≤
          triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
            triplePushforwardENNReal (fun _ ↦ 1) x := by
        let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))
        have hsub : Measurable fun t : ℝ ↦ x - circlePoint t :=
          (continuous_const.sub continuous_circlePoint).measurable
        have hlt_meas : MeasurableSet {t : ℝ | ‖x - circlePoint t‖ < 2} :=
          measurableSet_lt hsub.norm measurable_const
        let w : ℝ → ℝ≥0∞ := fun t ↦
          if ‖x - circlePoint t‖ < 2 then
            ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹
          else 0
        let a : ℝ → ℝ≥0∞ := fun t ↦
          if ‖x - circlePoint t‖ < 2 then
            ‖f ![twoCircleAngleMinus (x - circlePoint t),
              twoCircleAnglePlus (x - circlePoint t), t]‖ₑ
          else 0
        let b : ℝ → ℝ≥0∞ := fun t ↦
          if ‖x - circlePoint t‖ < 2 then
            ‖f ![twoCircleAnglePlus (x - circlePoint t),
              twoCircleAngleMinus (x - circlePoint t), t]‖ₑ
          else 0
        have hw : Measurable w :=
          Measurable.ite hlt_meas
            (Measurable.ennreal_ofReal (measurable_twoCircleJacobian.comp hsub).inv)
            measurable_const
        have ha : Measurable a :=
          Measurable.ite hlt_meas
            (hf_m.eNorm.comp (measurable_vec3_fn (measurable_twoCircleAngleMinus.comp hsub)
              (measurable_twoCircleAnglePlus.comp hsub) measurable_id)) measurable_const
        have hb : Measurable b :=
          Measurable.ite hlt_meas
            (hf_m.eNorm.comp (measurable_vec3_fn (measurable_twoCircleAnglePlus.comp hsub)
              (measurable_twoCircleAngleMinus.comp hsub) measurable_id)) measurable_const
        have hcs : ∀ {u : ℝ → ℝ≥0∞}, Measurable u →
            (∫⁻ t, u t * w t ∂μ) ^ 2 ≤ (∫⁻ t, u t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ) := by
          intro u hu
          have hsplit : ∀ t : ℝ, u t * w t = (u t * w t ^ (1 / 2 : ℝ)) * w t ^ (1 / 2 : ℝ) := by
            intro t
            rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
              show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
          simp_rw [hsplit]
          have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (hu.mul (hw.pow_const (1 / 2 : ℝ))).aemeasurable
            (hw.pow_const (1 / 2 : ℝ)).aemeasurable
          have hsq := pow_le_pow_left' hholder 2
          rw [mul_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_natCast _ 2,
            ← ENNReal.rpow_natCast _ 2] at hsq
          simp only [Nat.cast_ofNat] at hsq
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
          have hl : ∀ t : ℝ, (u t * w t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = u t ^ 2 * w t := by
            intro t
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
              ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
          have hr : ∀ t : ℝ, (w t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w t := by
            intro t
            rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
          simp only [Pi.mul_apply, hl, hr, ENNReal.rpow_two] at hsq
          exact hsq
        have hsum_eq : triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x =
            (∫⁻ t, a t * w t ∂μ) + (∫⁻ t, b t * w t ∂μ) := by
          rw [triplePushforwardENNReal_def,
            ← lintegral_add_left (f := fun t ↦ a t * w t) (ha.mul hw)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          dsimp only [a, b, w]; split_ifs <;> simp [add_mul]
        have hsq_sum_eq : triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x =
            (∫⁻ t, a t ^ 2 * w t ∂μ) + (∫⁻ t, b t ^ 2 * w t ∂μ) := by
          rw [triplePushforwardENNReal_def,
            ← lintegral_add_left (f := fun t ↦ a t ^ 2 * w t) ((ha.pow_const 2).mul hw)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          dsimp only [a, b, w]; split_ifs <;> simp [add_mul]
        have hone_eq : triplePushforwardENNReal (fun _ ↦ 1) x = 2 * ∫⁻ t, w t ∂μ := by
          rw [triplePushforwardENNReal_def, ← lintegral_const_mul 2 hw]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          dsimp only [w]; split_ifs <;> simp [one_add_one_eq_two]
        have hadd_sq : ∀ p q : ℝ≥0∞, (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by
          intro p q
          cases p with
          | top => simp
          | coe p =>
            cases q with
            | top => simp
            | coe q =>
              exact_mod_cast (by nlinarith [sq_nonneg ((p : ℝ) - q)] :
                ((p : ℝ) + q) ^ 2 ≤ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
        calc
          (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x) ^ 2
            = ((∫⁻ t, a t * w t ∂μ) + (∫⁻ t, b t * w t ∂μ)) ^ 2 := by rw [hsum_eq]
          _ ≤ 2 * ((∫⁻ t, a t * w t ∂μ) ^ 2 + (∫⁻ t, b t * w t ∂μ) ^ 2) := hadd_sq _ _
          _ ≤ 2 * ((∫⁻ t, a t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ) +
                (∫⁻ t, b t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ)) :=
              mul_le_mul_of_nonneg_left (add_le_add (hcs ha) (hcs hb)) zero_le
          _ = ((∫⁻ t, a t ^ 2 * w t ∂μ) + (∫⁻ t, b t ^ 2 * w t ∂μ)) * (2 * ∫⁻ t, w t ∂μ) := by
              rw [← add_mul]; ring
          _ = triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
                triplePushforwardENNReal (fun _ ↦ 1) x := by rw [hsq_sum_eq, hone_eq]
      dsimp only [K_dom]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hx.ne]
      exact mul_le_mul_of_nonneg_left hsq_enn zero_le
    refine (lintegral_mono_ae hae_le).trans_lt ?_
    have hcongr_rhs :
        (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal |‖x‖ ^ 2 - 1| *
            (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
              triplePushforwardENNReal (fun _ ↦ 1) x)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal |radialKernelWeight ‖x‖| *
            triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x := by
      refine lintegral_congr_ae ?_
      filter_upwards [triplePushforwardENNReal_one_ae_eq_rhoFormula] with x hx
      rw [hx, radialKernelWeight_def, abs_mul, abs_of_nonneg (rhoFormula_nonneg ‖x‖),
        ENNReal.ofReal_mul (abs_nonneg _), mul_assoc, mul_comm (ENNReal.ofReal (rhoFormula ‖x‖))]
    rw [hcongr_rhs]
    have hbound_rad : ∀ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |radialKernelWeight ‖x‖| *
          triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x ≤
        ENNReal.ofReal 500 * triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x := fun x ↦
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (abs_radialKernelWeight_le _)) zero_le
    refine (lintegral_mono hbound_rad).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpush_sq := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞))
      measurable_const (hf_m.eNorm.pow_const 2) (fun θ i ↦ by simp [hf_per θ i])
    simp only [one_mul] at hpush_sq
    rw [hpush_sq, ← lintegral_cube2Pi3_eq_iterated (hf_m.eNorm.pow_const 2)]
    have hlt := hf_L2.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top] at hlt
    · simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlt
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
    · exact hf_m.aestronglyMeasurable
  rw [← RCLike.re_eq_complex_re, ← integral_re hK_int]
  refine integral_mono_ae hK_int.re hK_dom_int ?_
  filter_upwards [hae_fin] with x hx
  have hneg_norm : ‖triplePushforward f (-x)‖ = ‖triplePushforward f x‖ := by
    rw [← rot2D_pi_apply x, ← triplePushforward_diagShift hf_per Real.pi x]
    have hsm : diagShift Real.pi f = Complex.exp (d * Real.pi * Complex.I) • f := by
      ext θ; rw [hf_hom Real.pi θ]; rfl
    rw [hsm, triplePushforward_smul, norm_mul,
      show (d : ℂ) * (Real.pi : ℂ) * Complex.I = (((d : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hle_toReal : ‖triplePushforward f x‖ ≤
      (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x).toReal :=
    norm_triplePushforward_le hx.ne
  calc
    (K x).re ≤ ‖K x‖ := Complex.re_le_norm _
    _ = |‖x‖ ^ 2 - 1| * ‖triplePushforward f x‖ * ‖triplePushforward f (-x)‖ := by
        dsimp only [K]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    _ = |‖x‖ ^ 2 - 1| * ‖triplePushforward f x‖ ^ 2 := by rw [hneg_norm]; ring
    _ ≤ |‖x‖ ^ 2 - 1| * (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x).toReal ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) hle_toReal 2

end Papers.arxiv_2304_02345
