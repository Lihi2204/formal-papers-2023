module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.DisplaceOps

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Real and Complex Squeezing Operators and Channels

Real and complex single-mode squeezing unitaries `Ŝ(γ)` and `Ŝ(z)` and their CPTP conjugation
channels `𝒮(γ)`, `𝒮(z)` on `CVHilbert := L²(ℝ; ℂ)` and `TraceClassEnd CVHilbert` for
`arXiv:2307.02059v1`:

* `realSqueezeOp γ` (`(Ŝ(γ) ψ)(x) = e^{γ/2} ψ(e^γ x)`) via `Gabor.dilateLp (Real.exp (-γ))`,
  additivity `realSqueezeOp_add`, parity commutation `parityOp_realSqueezeOp_comm`, quarter-turn
  inversion `rotHalf_realSqueezeOp_conj` (`R_{π/2}† Ŝ(γ) R_{π/2} = Ŝ(-γ)`), displacement
  conjugation `realSqueezeOp_conj_displaceOp`, strong continuity `continuous_realSqueezeOp`,
  and CPTP channel `realSqueezeChannel γ`.
* Complex squeezing `complexSqueezeOp z` realized via polar rotation conjugation
  `R_{-arg(z)/2} Ŝ(‖z‖) R_{arg(z)/2}`, extending `realSqueezeOp` (`complexSqueezeOp_ofReal`),
  satisfying `(complexSqueezeOp z).symm = complexSqueezeOp (-z)`, universal quarter-turn
  inversion `rotHalf_complexSqueezeOp_conj` (`R_{π/2}† Ŝ(z) R_{π/2} = Ŝ(-z)` for all `z : ℂ`),
  strong continuity on all of `ℂ`, and CPTP channel `complexSqueezeChannel z`.

## Main declarations

* `Papers.arxiv_2307_02059.realSqueezeOp`, `realSqueezeChannel`
* `Papers.arxiv_2307_02059.complexSqueezeOp`, `complexSqueezeChannel`
* `Papers.arxiv_2307_02059.rotHalf_complexSqueezeOp_conj`
* `Papers.arxiv_2307_02059.continuous_realSqueezeOp`, `continuous_complexSqueezeOp`

## Source correspondence

* `sec:setup` (`\label{sec:setup}`, `main.tex:83`, Eq. `(4)`): `realSqueezeOp`,
  `realSqueezeChannel`, `complexSqueezeOp`, `complexSqueezeChannel`.
* `sec:squeezing-noise-real`: `rotHalf_realSqueezeOp_conj`,
  `rotHalf_complexSqueezeOp_conj`, `rotHalf_complexSqueezeChannel_conj`.

## Formalization Notes

None (note `eq:S_c` `main.tex:159–161`, Eq. `(17)` in Sec. 2.3 reparameterizes `Ŝ(z)` via
`ĉ(z)` with `t + r = 1`, which only preserves canonical commutation `[ĉ, ĉ†] = 1` if
`t - r = 1`; the polar conjugation `R_{-arg(z)/2} Ŝ(‖z‖) R_{arg(z)/2}` used here agrees with
`main.tex:83`, Eq. `(4)` for all `z : ℂ`).
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap TauCeti
open scoped ENNReal InnerProductSpace Real SchwartzMap

private lemma dilateLp_congr {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    Gabor.dilateLp a ha = Gabor.dilateLp b hb := by
  subst h; rfl

/-! ### Real squeezing operator `Ŝ(γ)` and channel `𝒮(γ)` -/

/-- Real squeezing unitary `(Ŝ(γ) ψ)(x) = e^{γ/2} ψ(e^γ x)` on `CVHilbert` (Sec. 2.2,
`main.tex:83`, Eq. `(4)`), realized via `Gabor.dilateLp (Real.exp (-γ))`. -/
def realSqueezeOp (γ : ℝ) : CVHilbert ≃ₗᵢ[ℂ] CVHilbert :=
  Gabor.dilateLp (Real.exp (-γ)) (Real.exp_pos (-γ))

theorem realSqueezeOp_def (γ : ℝ) :
    realSqueezeOp γ = Gabor.dilateLp (Real.exp (-γ)) (Real.exp_pos (-γ)) :=
  realSqueezeOp.eq_1 γ

theorem coeFn_realSqueezeOp (γ : ℝ) (ψ : CVHilbert) :
    (⇑(realSqueezeOp γ ψ) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (Real.exp (γ / 2) : ℂ) * ψ (Real.exp γ * x) := by
  filter_upwards [Gabor.coeFn_dilateLp (Real.exp_pos (-γ)) ψ] with x hx
  rw [realSqueezeOp_def, hx, Gabor.dilateFun_apply]
  have hexp : (Real.sqrt (Real.exp (-γ)))⁻¹ = Real.exp (γ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]
    congr 1
    ring
  have hdiv : x / Real.exp (-γ) = Real.exp γ * x := by
    rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
  rw [← Complex.ofReal_inv, hexp, hdiv]

@[simp]
theorem realSqueezeOp_zero : realSqueezeOp 0 = LinearIsometryEquiv.refl ℂ CVHilbert := by
  ext ψ
  simp [realSqueezeOp_def]

@[simp]
theorem realSqueezeOp_symm (γ : ℝ) : (realSqueezeOp γ).symm = realSqueezeOp (-γ) := by
  ext ψ
  simp [realSqueezeOp_def, Real.exp_neg]

/-- Additivity of real squeezing: `Ŝ(γ₁ + γ₂) = Ŝ(γ₁) Ŝ(γ₂)`. -/
theorem realSqueezeOp_add (γ₁ γ₂ : ℝ) (ψ : CVHilbert) :
    realSqueezeOp (γ₁ + γ₂) ψ = realSqueezeOp γ₁ (realSqueezeOp γ₂ ψ) := by
  simp only [realSqueezeOp_def]
  rw [Gabor.dilateLp_mul]
  congr 2
  rw [← Real.exp_add]
  ring_nf

/-- Parity commutes with real squeezing: `Π̂ Ŝ(γ) = Ŝ(γ) Π̂`. -/
theorem parityOp_realSqueezeOp_comm (γ : ℝ) (ψ : CVHilbert) :
    parityOp (realSqueezeOp γ ψ) = realSqueezeOp γ (parityOp ψ) := by
  apply Lp.ext
  have hqn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hqs := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (Real.exp_pos γ).ne'
  filter_upwards [coeFn_parityOp (realSqueezeOp γ ψ),
    hqn.ae_eq_comp (coeFn_realSqueezeOp γ ψ), coeFn_realSqueezeOp γ (parityOp ψ),
    hqs.ae_eq_comp (coeFn_parityOp ψ)] with x h1 h2 h3 h4
  simp only [Function.comp_apply, smul_eq_mul] at h2 h4
  rw [h1, h2, h3, h4, mul_neg]

/-- `phaseRotationOp π` commutes with `realSqueezeOp γ` (`R_π Ŝ(γ) R_π† = Ŝ(γ)`). -/
theorem phaseRotationOp_pi_realSqueezeOp_comm (γ : ℝ) (ψ : CVHilbert) :
    phaseRotationOp Real.pi (realSqueezeOp γ ((phaseRotationOp Real.pi).symm ψ)) =
      realSqueezeOp γ ψ := by
  have hpi : ∀ φ : CVHilbert, phaseRotationOp Real.pi φ = (-1 : ℂ) • parityOp φ := fun φ ↦ by
    rw [phaseRotationOp_def, numberRotationOp_pi]
    have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp]
  have hpisymm : ∀ φ : CVHilbert, (phaseRotationOp Real.pi).symm φ = (-1 : ℂ) • parityOp φ :=
    fun φ ↦ by
      rw [phaseRotationOp_symm, phaseRotationOp_def]
      have hnum : numberRotationOp (-Real.pi) φ = parityOp φ := by
        rw [← numberRotationOp_symm, numberRotationOp_pi, parityOp_symm]
      have hexp : Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
        rw [show -Complex.I * ((-Real.pi : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
          Complex.exp_pi_mul_I]
      rw [hnum, hexp]
  rw [hpi, hpisymm, map_smul, map_smul, parityOp_realSqueezeOp_comm, parityOp_parityOp,
    smul_smul]
  simp

/-- Phase-rotation inversion of real squeezing (Sec. 4.1, `main.tex:473`, Eq. `(64)`):
`R_{π/2}† Ŝ(γ) R_{π/2} = Ŝ(-γ)`. -/
theorem rotHalf_realSqueezeOp_conj (γ : ℝ) (ψ : CVHilbert) :
    (phaseRotationOp (Real.pi / 2)).symm (realSqueezeOp γ (phaseRotationOp (Real.pi / 2) ψ)) =
      realSqueezeOp (-γ) ψ := by
  have hscal : (phaseRotationOp (Real.pi / 2)).symm
      (realSqueezeOp γ (phaseRotationOp (Real.pi / 2) ψ)) =
      (numberRotationOp (Real.pi / 2)).symm
        (realSqueezeOp γ (numberRotationOp (Real.pi / 2) ψ)) := by
    simp only [phaseRotationOp_symm, phaseRotationOp_def, map_smul, smul_smul,
      Complex.ofReal_neg, mul_neg]
    rw [← Complex.exp_add]
    have hexp : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
        -(-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = 0 := by ring
    rw [hexp, Complex.exp_zero, one_smul, numberRotationOp_symm]
  rw [hscal, numberRotationOp_symm]
  simp only [numberRotationOp_def, LinearIsometryEquiv.trans_apply]
  have hfour : Gabor.fractionalFourier (Real.pi / 2) = Lp.fourierTransformₗᵢ ℝ ℂ :=
    Gabor.fractionalFourier_pi_div_two
  have hfour_neg : Gabor.fractionalFourier (-(Real.pi / 2)) = (Lp.fourierTransformₗᵢ ℝ ℂ).symm :=
    Gabor.fractionalFourier_neg_pi_div_two
  rw [hfour, hfour_neg]
  let s : ℝ := Real.sqrt (2 * Real.pi)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)
  have hdil_comm : ∀ f : CVHilbert,
      hermiteScaleEquiv.symm (realSqueezeOp γ (hermiteScaleEquiv f)) = realSqueezeOp γ f := by
    intro f
    rw [hermiteScaleEquiv_def, Gabor.dilateLp_symm, realSqueezeOp_def, Gabor.dilateLp_mul,
      Gabor.dilateLp_mul]
    rw [dilateLp_congr _ (Real.exp_pos (-γ)) (by field_simp [hs.ne'])]
  rw [hdil_comm, realSqueezeOp_def]
  have hf := congrArg (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (Gabor.fourierTransform_dilateLp (inv_pos.mpr (Real.exp_pos (-γ))) (hermiteScaleEquiv.symm ψ))
  rw [LinearIsometryEquiv.symm_apply_apply] at hf
  rw [dilateLp_congr _ (Real.exp_pos (-γ)) (inv_inv (Real.exp (-γ)))] at hf
  rw [← hf]
  have hinv_exp : (Real.exp (-γ))⁻¹ = Real.exp (-(-γ)) := by rw [Real.exp_neg, inv_inv, neg_neg]
  have hcomm2 : hermiteScaleEquiv (Gabor.dilateLp (Real.exp (-γ))⁻¹
      (inv_pos.mpr (Real.exp_pos (-γ))) (hermiteScaleEquiv.symm ψ)) =
      Gabor.dilateLp (Real.exp (-(-γ))) (Real.exp_pos (-(-γ))) ψ := by
    rw [hermiteScaleEquiv_def, Gabor.dilateLp_symm, Gabor.dilateLp_mul, Gabor.dilateLp_mul]
    rw [dilateLp_congr _ (Real.exp_pos (-(-γ))) (by
      rw [hinv_exp]; field_simp [hs.ne'])]
  rw [realSqueezeOp_def, hcomm2]

/-- Opposite-sign quarter-turn inversion: `R_{π/2} Ŝ(γ) R_{π/2}† = Ŝ(-γ)`. -/
theorem rotNegHalf_realSqueezeOp_conj (γ : ℝ) (ψ : CVHilbert) :
    phaseRotationOp (Real.pi / 2) (realSqueezeOp γ ((phaseRotationOp (Real.pi / 2)).symm ψ)) =
      realSqueezeOp (-γ) ψ := by
  have hpi1 : Real.pi / 2 = Real.pi + -(Real.pi / 2) := by ring
  have hpi2 : -(Real.pi / 2) = Real.pi / 2 + -Real.pi := by ring
  have h1 : ∀ φ : CVHilbert, phaseRotationOp (Real.pi / 2) φ =
      phaseRotationOp Real.pi ((phaseRotationOp (Real.pi / 2)).symm φ) := fun φ ↦ by
    rw [phaseRotationOp_symm, ← phaseRotationOp_add, ← hpi1]
  have h2 : (phaseRotationOp (Real.pi / 2)).symm ψ =
      phaseRotationOp (Real.pi / 2) ((phaseRotationOp Real.pi).symm ψ) := by
    rw [phaseRotationOp_symm, phaseRotationOp_symm, ← phaseRotationOp_add, ← hpi2]
  rw [h1, h2, rotHalf_realSqueezeOp_conj, phaseRotationOp_pi_realSqueezeOp_comm]

/-- Real squeezing conjugates displacement along axes:
`Ŝ(γ) D̂(α) Ŝ(-γ) = D̂(e^{-γ} Re α + i e^γ Im α)`. -/
theorem realSqueezeOp_conj_displaceOp (γ : ℝ) (α : ℂ) (ψ : CVHilbert) :
    realSqueezeOp γ (displaceOp α ((realSqueezeOp γ).symm ψ)) =
      displaceOp ((Real.exp (-γ) * α.re : ℝ) + Complex.I * (Real.exp γ * α.im : ℝ)) ψ := by
  rw [displaceOp_eq_smul_gaborTimeFreqShiftLp, displaceOp_eq_smul_gaborTimeFreqShiftLp,
    realSqueezeOp_symm, realSqueezeOp_def, Gabor.dilateLp_def, map_smul]
  have h := Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp (inv_ne_zero (Real.exp_pos (-γ)).ne')
    (Real.sqrt 2 * α.re) (Real.sqrt 2 / (2 * Real.pi) * α.im) (realSqueezeOp (-γ) ψ)
  have hback : Lp.dilateLinearIsometryEquiv ℝ ℂ (Real.exp (-γ))⁻¹
      (inv_ne_zero (Real.exp_pos (-γ)).ne') (realSqueezeOp (-γ) ψ) = ψ := by
    rw [← Gabor.dilateLp_def (Real.exp (-γ)) (Real.exp_pos (-γ)), ← realSqueezeOp_def,
      ← realSqueezeOp_add, add_neg_cancel, realSqueezeOp_zero]
    rfl
  rw [h, hback]
  have h1 : (Real.sqrt 2 * α.re) / (Real.exp (-γ))⁻¹ =
      Real.sqrt 2 * ((Real.exp (-γ) * α.re : ℝ) + Complex.I * (Real.exp γ * α.im : ℝ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, div_inv_eq_mul]
    ring
  have h2 : (Real.exp (-γ))⁻¹ * (Real.sqrt 2 / (2 * Real.pi) * α.im) =
      Real.sqrt 2 / (2 * Real.pi) *
        ((Real.exp (-γ) * α.re : ℝ) + Complex.I * (Real.exp γ * α.im : ℝ)).im := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, zero_add, one_mul, Real.exp_neg, inv_inv]
    ring
  have hph : ((Real.exp (-γ) * α.re : ℝ) + Complex.I * (Real.exp γ * α.im : ℝ)).re *
      ((Real.exp (-γ) * α.re : ℝ) + Complex.I * (Real.exp γ * α.im : ℝ)).im =
      α.re * α.im := by
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      zero_add, one_mul, zero_mul]
    rw [← mul_assoc (Real.exp (-γ) * α.re), mul_comm (Real.exp (-γ)) α.re,
      mul_assoc α.re (Real.exp (-γ)) (Real.exp γ), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]
  rw [h1, h2, hph]

private lemma realSqueezeOp_continuous_on_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Continuous (fun γ : ℝ ↦ realSqueezeOp γ (φ.toLp 2)) := by
  rw [continuous_iff_continuousAt]
  intro γ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := φ.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := φ.decay' 2 0
  have hC₀_nn : 0 ≤ C₀ := le_trans (by positivity) (hC₀ 0)
  have hC₂_nn : 0 ≤ C₂ := le_trans (by positivity) (hC₂ 0)
  let C : ℝ := C₀ + C₂
  have hφ_bound : ∀ t : ℝ, ‖φ t‖ ≤ C / (1 + t ^ 2) := fun t ↦ by
    have h0 : ‖φ t‖ ≤ C₀ := by
      have ht := hC₀ t
      simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at ht
      change ‖φ.toFun t‖ ≤ C₀
      exact ht
    have h2 : t ^ 2 * ‖φ t‖ ≤ C₂ := by
      have ht := hC₂ t
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at ht
      change t ^ 2 * ‖φ.toFun t‖ ≤ C₂
      exact ht
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [le_div_iff₀ hpos]
    linarith
  let g : ℝ → ℝ → ℂ := fun γ x ↦ (Real.exp (γ / 2) : ℂ) * φ (Real.exp γ * x)
  let a : ℝ := Real.exp (γ₀ - 1)
  have ha_pos : 0 < a := Real.exp_pos (γ₀ - 1)
  let M : ℝ := Real.exp ((γ₀ + 1) / 2) * C
  let F : ℝ → ℝ := fun x ↦ 4 * (M / (1 + (a * x) ^ 2)) ^ 2
  have hF_int : Integrable F volume := by
    have h1 : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have h2 : Integrable (fun x : ℝ ↦ (1 + (a * x) ^ 2)⁻¹) volume := by
      simpa [mul_comm a] using h1.comp_mul_left' ha_pos.ne'
    refine (h2.const_mul (4 * M ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all volume fun x ↦ ?_)
    have hpos : 0 < 1 + (a * x) ^ 2 := by positivity
    have hle1 : (1 + (a * x) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg (a * x)])
    have hsq_le : ((1 + (a * x) ^ 2)⁻¹) ^ 2 ≤ (1 + (a * x) ^ 2)⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) hle1
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      F x = 4 * M ^ 2 * ((1 + (a * x) ^ 2)⁻¹) ^ 2 := by
        simp [F, div_eq_mul_inv, mul_pow]
        ring
      _ ≤ 4 * M ^ 2 * (1 + (a * x) ^ 2)⁻¹ := by gcongr
  have hdom : ∀ᶠ γ in 𝓝 γ₀, ∀ᵐ x ∂volume, ‖‖g γ x - g γ₀ x‖ ^ 2‖ ≤ F x := by
    filter_upwards [Icc_mem_nhds (by linarith : γ₀ - 1 < γ₀) (by linarith : γ₀ < γ₀ + 1)]
      with γ ⟨hlo, _⟩
    refine ae_of_all volume fun x ↦ ?_
    have hbound_γ : ‖g γ x‖ ≤ M / (1 + (a * x) ^ 2) := by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (γ / 2) ≤ Real.exp ((γ₀ + 1) / 2) := Real.exp_le_exp.2 (by linarith)
      have h2 : 1 + (a * x) ^ 2 ≤ 1 + (Real.exp γ * x) ^ 2 := by
        rw [mul_pow, mul_pow]
        have hexp2 : a ^ 2 ≤ (Real.exp γ) ^ 2 := by gcongr; exact Real.exp_le_exp.2 hlo
        linarith [mul_le_mul_of_nonneg_right hexp2 (sq_nonneg x)]
      calc
        Real.exp (γ / 2) * ‖φ (Real.exp γ * x)‖
            ≤ Real.exp ((γ₀ + 1) / 2) * (C / (1 + (Real.exp γ * x) ^ 2)) :=
              mul_le_mul h1 (hφ_bound _) (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp ((γ₀ + 1) / 2) * (C / (1 + (a * x) ^ 2)) := by gcongr
        _ = M / (1 + (a * x) ^ 2) := by ring
    have hbound_γ₀ : ‖g γ₀ x‖ ≤ M / (1 + (a * x) ^ 2) := by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (γ₀ / 2) ≤ Real.exp ((γ₀ + 1) / 2) := Real.exp_le_exp.2 (by linarith)
      have h2 : 1 + (a * x) ^ 2 ≤ 1 + (Real.exp γ₀ * x) ^ 2 := by
        rw [mul_pow, mul_pow]
        have hexp2 : a ^ 2 ≤ (Real.exp γ₀) ^ 2 := by
          gcongr; exact Real.exp_le_exp.2 (by linarith)
        linarith [mul_le_mul_of_nonneg_right hexp2 (sq_nonneg x)]
      calc
        Real.exp (γ₀ / 2) * ‖φ (Real.exp γ₀ * x)‖
            ≤ Real.exp ((γ₀ + 1) / 2) * (C / (1 + (Real.exp γ₀ * x) ^ 2)) :=
              mul_le_mul h1 (hφ_bound _) (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp ((γ₀ + 1) / 2) * (C / (1 + (a * x) ^ 2)) := by gcongr
        _ = M / (1 + (a * x) ^ 2) := by ring
    have hsub : ‖g γ x - g γ₀ x‖ ≤ 2 * (M / (1 + (a * x) ^ 2)) := by
      calc
        ‖g γ x - g γ₀ x‖ ≤ ‖g γ x‖ + ‖g γ₀ x‖ := norm_sub_le _ _
        _ ≤ M / (1 + (a * x) ^ 2) + M / (1 + (a * x) ^ 2) := add_le_add hbound_γ hbound_γ₀
        _ = 2 * (M / (1 + (a * x) ^ 2)) := by ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖g γ x - g γ₀ x‖ ^ 2 ≤ (2 * (M / (1 + (a * x) ^ 2))) ^ 2 := by gcongr
      _ = F x := by simp [F]; ring
  have hmeas : ∀ᶠ γ in 𝓝 γ₀, AEStronglyMeasurable (fun x ↦ ‖g γ x - g γ₀ x‖ ^ 2) volume :=
    Filter.Eventually.of_forall fun γ ↦ Measurable.aestronglyMeasurable (by
      have hc : Continuous (fun x ↦ g γ x - g γ₀ x) :=
        ((continuous_const.mul (φ.continuous.comp (continuous_const.mul continuous_id))).sub
          (continuous_const.mul (φ.continuous.comp (continuous_const.mul continuous_id))))
      exact (hc.norm.pow 2).measurable)
  have hpt : ∀ᵐ x ∂volume, Tendsto (fun γ ↦ ‖g γ x - g γ₀ x‖ ^ 2) (𝓝 γ₀) (𝓝 0) :=
    ae_of_all volume fun x ↦ by
      have hc : Continuous (fun γ ↦ ‖g γ x - g γ₀ x‖ ^ 2) := by
        have hg : Continuous (fun γ ↦ g γ x) :=
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_id.div_const 2))).mul
            (φ.continuous.comp (Real.continuous_exp.mul continuous_const))
        exact ((hg.sub continuous_const).norm).pow 2
      simpa [sub_self] using (hc.continuousAt (x := γ₀)).tendsto
  have hlim_int := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    F hmeas hdom hF_int hpt
  rw [integral_zero] at hlim_int
  have heq_norm : ∀ γ : ℝ, ‖realSqueezeOp γ (φ.toLp 2) - realSqueezeOp γ₀ (φ.toLp 2)‖ ^ 2 =
      ∫ x : ℝ, ‖g γ x - g γ₀ x‖ ^ 2 := fun γ ↦ by
    let u : CVHilbert := realSqueezeOp γ (φ.toLp 2) - realSqueezeOp γ₀ (φ.toLp 2)
    have hsq : ‖u‖ ^ 2 = Complex.reCLM ⟪u, u⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    change ‖u‖ ^ 2 = _
    rw [hsq, L2.inner_def, ← Complex.reCLM.integral_comp_comm]
    · refine integral_congr_ae ?_
      have hq1 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (Real.exp_pos γ).ne'
      have hq2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (Real.exp_pos γ₀).ne'
      filter_upwards [Lp.coeFn_sub (realSqueezeOp γ (φ.toLp 2)) (realSqueezeOp γ₀ (φ.toLp 2)),
        coeFn_realSqueezeOp γ (φ.toLp 2), hq1.ae_eq_comp (φ.coeFn_toLp 2 volume),
        coeFn_realSqueezeOp γ₀ (φ.toLp 2), hq2.ae_eq_comp (φ.coeFn_toLp 2 volume)]
        with x hsub h1 h2 h3 h4
      simp only [Pi.sub_apply, Function.comp_apply, smul_eq_mul, RCLike.inner_apply,
        Complex.reCLM_apply] at hsub h1 h2 h3 h4 ⊢
      change ((⇑u x) * starRingEnd ℂ (⇑u x)).re = _
      rw [show (⇑u x : ℂ) = ⇑(realSqueezeOp γ (φ.toLp 2) - realSqueezeOp γ₀ (φ.toLp 2)) x from rfl,
        hsub, h1, h2, h3, h4, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · exact L2.integrable_inner u u
  have hlim_sq : Tendsto
      (fun γ ↦ ‖realSqueezeOp γ (φ.toLp 2) - realSqueezeOp γ₀ (φ.toLp 2)‖ ^ 2) (𝓝 γ₀) (𝓝 0) :=
    hlim_int.congr fun γ ↦ (heq_norm γ).symm
  have hlim_ev := (Metric.tendsto_nhds.mp hlim_sq) (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [hlim_ev] with γ hγ
  rw [dist_eq_norm] at hγ ⊢
  simp only [sub_zero, Real.norm_of_nonneg (sq_nonneg _)] at hγ
  nlinarith [norm_nonneg (realSqueezeOp γ (φ.toLp 2) - realSqueezeOp γ₀ (φ.toLp 2))]

/-- Strong continuity `γ ↦ Ŝ(γ) ψ` on `CVHilbert`. -/
theorem continuous_realSqueezeOp (ψ : CVHilbert) :
    Continuous (fun γ : ℝ ↦ realSqueezeOp γ ψ) := by
  rw [continuous_iff_continuousAt]
  intro γ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hψy⟩ := Metric.mem_closure_iff.mp
    ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).closure_eq ▸ Set.mem_univ ψ) (ε / 3) (by positivity)
  rcases hy with ⟨φ, rfl⟩
  change dist ψ (φ.toLp 2 volume) < ε / 3 at hψy
  rw [dist_eq_norm] at hψy
  have hcont := Metric.tendsto_nhds.mp
    ((realSqueezeOp_continuous_on_schwartz φ).continuousAt.tendsto (x := γ₀))
    (ε / 3) (by positivity)
  filter_upwards [hcont] with γ hγ
  rw [dist_eq_norm] at hγ ⊢
  have h1 : ‖realSqueezeOp γ ψ - realSqueezeOp γ (φ.toLp 2 volume)‖ =
      ‖ψ - φ.toLp 2 volume‖ := by
    rw [← map_sub, (realSqueezeOp γ).norm_map]
  have h2 : ‖realSqueezeOp γ₀ (φ.toLp 2 volume) - realSqueezeOp γ₀ ψ‖ =
      ‖ψ - φ.toLp 2 volume‖ := by
    rw [← map_sub, norm_sub_rev, (realSqueezeOp γ₀).norm_map]
  calc
    ‖realSqueezeOp γ ψ - realSqueezeOp γ₀ ψ‖
        = ‖(realSqueezeOp γ ψ - realSqueezeOp γ (φ.toLp 2 volume)) +
            ((realSqueezeOp γ (φ.toLp 2 volume) - realSqueezeOp γ₀ (φ.toLp 2 volume)) +
              (realSqueezeOp γ₀ (φ.toLp 2 volume) - realSqueezeOp γ₀ ψ))‖ := by
          congr 1; abel
    _ ≤ ‖realSqueezeOp γ ψ - realSqueezeOp γ (φ.toLp 2 volume)‖ +
          (‖realSqueezeOp γ (φ.toLp 2 volume) - realSqueezeOp γ₀ (φ.toLp 2 volume)‖ +
            ‖realSqueezeOp γ₀ (φ.toLp 2 volume) - realSqueezeOp γ₀ ψ‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- Real squeezing CPTP superoperator `𝒮(γ)[ρ] = Ŝ(γ) ρ Ŝ(γ)†` (Sec. 2.2, `main.tex:85`). -/
def realSqueezeChannel (γ : ℝ) : TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  unitaryConjOfEquiv (realSqueezeOp γ)

theorem realSqueezeChannel_def (γ : ℝ) :
    realSqueezeChannel γ = unitaryConjOfEquiv (realSqueezeOp γ) :=
  realSqueezeChannel.eq_1 γ

theorem isTraceClassCPTP_realSqueezeChannel (γ : ℝ) : IsTraceClassCPTP (realSqueezeChannel γ) := by
  rw [realSqueezeChannel_def]
  exact isTraceClassCPTP_unitaryConjOfEquiv (realSqueezeOp γ)

@[simp]
theorem realSqueezeChannel_zero :
    realSqueezeChannel 0 = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  rw [realSqueezeChannel_def, realSqueezeOp_zero, unitaryConjOfEquiv_refl]

theorem realSqueezeChannel_add (γ₁ γ₂ : ℝ) :
    (realSqueezeChannel γ₁).comp (realSqueezeChannel γ₂) = realSqueezeChannel (γ₁ + γ₂) := by
  rw [realSqueezeChannel_def, realSqueezeChannel_def, realSqueezeChannel_def,
    unitaryConjOfEquiv_comp]
  congr 1
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  exact (realSqueezeOp_add γ₁ γ₂ ψ).symm

/-- Quarter-turn inversion of real squeezing channels: `ℛ_{-π/2} ∘ 𝒮(γ) ∘ ℛ_{π/2} = 𝒮(-γ)`. -/
theorem rotHalf_realSqueezeChannel_conj (γ : ℝ) :
    ((rotChannel (-(Real.pi / 2))).comp (realSqueezeChannel γ)).comp (rotChannel (Real.pi / 2)) =
      realSqueezeChannel (-γ) := by
  rw [rotChannel_def, rotChannel_def, realSqueezeChannel_def, realSqueezeChannel_def,
    unitaryConjOfEquiv_comp, unitaryConjOfEquiv_comp]
  congr 1
  refine LinearIsometryEquiv.ext fun φ ↦ ?_
  simp only [LinearIsometryEquiv.trans_apply]
  rw [← phaseRotationOp_symm]
  exact rotHalf_realSqueezeOp_conj γ φ

theorem continuous_realSqueezeChannel_apply (ρ : TraceClassEnd CVHilbert) :
    Continuous (fun γ : ℝ ↦ realSqueezeChannel γ ρ) :=
  continuous_unitaryConjOfEquiv realSqueezeOp continuous_realSqueezeOp ρ

/-! ### Complex squeezing operator `Ŝ(z)` and channel `𝒮(z)` -/

/-- General complex squeezing unitary `Ŝ(z) = exp((z* â² - z (â†)²)/2)` realized via polar
conjugation `R_{-arg(z)/2} Ŝ(‖z‖) R_{arg(z)/2}` (Sec. 2.2, `main.tex:83`, Eq. `(4)`). -/
def complexSqueezeOp (z : ℂ) : CVHilbert ≃ₗᵢ[ℂ] CVHilbert :=
  (phaseRotationOp (Complex.arg z / 2)).trans
    ((realSqueezeOp ‖z‖).trans (phaseRotationOp (-Complex.arg z / 2)))

theorem complexSqueezeOp_apply (z : ℂ) (ψ : CVHilbert) :
    complexSqueezeOp z ψ =
      phaseRotationOp (-Complex.arg z / 2)
        (realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ)) := by
  rw [complexSqueezeOp]
  rfl

@[simp]
theorem complexSqueezeOp_zero : complexSqueezeOp 0 = LinearIsometryEquiv.refl ℂ CVHilbert := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  simp [complexSqueezeOp_apply, Complex.arg_zero]

private lemma phaseRotation_conj_realSqueeze_shift (θ γ : ℝ) (ψ : CVHilbert) :
    phaseRotationOp (-(θ + Real.pi) / 2)
        (realSqueezeOp γ (phaseRotationOp ((θ + Real.pi) / 2) ψ)) =
      phaseRotationOp (-θ / 2) (realSqueezeOp (-γ) (phaseRotationOp (θ / 2) ψ)) ∧
    phaseRotationOp (-(θ - Real.pi) / 2)
        (realSqueezeOp γ (phaseRotationOp ((θ - Real.pi) / 2) ψ)) =
      phaseRotationOp (-θ / 2) (realSqueezeOp (-γ) (phaseRotationOp (θ / 2) ψ)) := by
  constructor
  · rw [show -(θ + Real.pi) / 2 = -θ / 2 + -(Real.pi / 2) by ring,
      show (θ + Real.pi) / 2 = Real.pi / 2 + θ / 2 by ring,
      phaseRotationOp_add, phaseRotationOp_add, ← phaseRotationOp_symm (Real.pi / 2),
      rotHalf_realSqueezeOp_conj]
  · rw [show -(θ - Real.pi) / 2 = -θ / 2 + Real.pi / 2 by ring,
      show (θ - Real.pi) / 2 = -(Real.pi / 2) + θ / 2 by ring,
      phaseRotationOp_add, phaseRotationOp_add, ← phaseRotationOp_symm (Real.pi / 2),
      rotNegHalf_realSqueezeOp_conj]

/-- On real parameters `γ : ℝ`, `complexSqueezeOp (γ : ℂ)` agrees with `realSqueezeOp γ`. -/
@[simp]
theorem complexSqueezeOp_ofReal (γ : ℝ) :
    complexSqueezeOp (γ : ℂ) = realSqueezeOp γ := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  rw [complexSqueezeOp_apply]
  rcases le_or_gt 0 γ with hnn | hneg
  · rw [Complex.arg_ofReal_of_nonneg hnn, Complex.norm_real, Real.norm_of_nonneg hnn,
      neg_zero, zero_div, phaseRotationOp_zero]
    rfl
  · rw [Complex.arg_ofReal_of_neg hneg, Complex.norm_real, Real.norm_of_nonpos hneg.le,
      show -Real.pi / 2 = -(Real.pi / 2) by ring, ← phaseRotationOp_symm]
    exact rotHalf_realSqueezeOp_conj (-γ) ψ |>.trans (by rw [neg_neg])

/-- Negating the squeezing parameter gives the adjoint unitary:
`Ŝ(-z) = Ŝ(z)†` (Sec. 4.1, `main.tex:473`, Eq. `(64)`). -/
@[simp]
theorem complexSqueezeOp_symm (z : ℂ) : (complexSqueezeOp z).symm = complexSqueezeOp (-z) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  by_cases hz : z = 0
  · subst hz
    simp
    rfl
  have harg : Complex.arg (-z) = Complex.arg z + Real.pi ∨
      Complex.arg (-z) = Complex.arg z - Real.pi := by
    rcases lt_trichotomy z.im 0 with him | him | him
    · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_of_im_neg him)
    · have hzre : z.re ≠ 0 := fun hr ↦ hz (Complex.ext hr him)
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
      rcases hzre.lt_or_gt with hlt | hgt
      · refine Or.inr ?_
        rw [hz_eq, Complex.arg_ofReal_of_neg hlt, ← Complex.ofReal_neg,
          Complex.arg_ofReal_of_nonneg (neg_pos.mpr hlt).le, sub_self]
      · refine Or.inl ?_
        rw [hz_eq, Complex.arg_ofReal_of_nonneg hgt.le, ← Complex.ofReal_neg,
          Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hgt), zero_add]
    · exact Or.inr (Complex.arg_neg_eq_arg_sub_pi_of_im_pos him)
  have hsymm : (complexSqueezeOp z).symm ψ =
      phaseRotationOp (-Complex.arg z / 2)
        (realSqueezeOp (-‖z‖) (phaseRotationOp (Complex.arg z / 2) ψ)) := by
    apply (complexSqueezeOp z).injective
    rw [LinearIsometryEquiv.apply_symm_apply, complexSqueezeOp_apply,
      ← phaseRotationOp_add, show Complex.arg z / 2 + -Complex.arg z / 2 = 0 by ring,
      phaseRotationOp_zero]
    simp only [LinearIsometryEquiv.coe_refl, id_eq]
    rw [← realSqueezeOp_add, add_neg_cancel, realSqueezeOp_zero]
    simp only [LinearIsometryEquiv.coe_refl, id_eq]
    rw [← phaseRotationOp_add, show -Complex.arg z / 2 + Complex.arg z / 2 = 0 by ring,
      phaseRotationOp_zero]
    rfl
  rw [hsymm, complexSqueezeOp_apply, norm_neg]
  rcases harg with h | h
  · rw [h, (phaseRotation_conj_realSqueeze_shift (Complex.arg z) ‖z‖ ψ).1]
  · rw [h, (phaseRotation_conj_realSqueeze_shift (Complex.arg z) ‖z‖ ψ).2]

/-- General complex quarter-turn inversion (Sec. 4.1, `main.tex:473`, Eq. `(64)`):
`R_{π/2}† Ŝ(z) R_{π/2} = Ŝ(-z) = Ŝ(z)†` for every `z : ℂ`. -/
theorem rotHalf_complexSqueezeOp_conj (z : ℂ) (ψ : CVHilbert) :
    (phaseRotationOp (Real.pi / 2)).symm (complexSqueezeOp z (phaseRotationOp (Real.pi / 2) ψ)) =
      complexSqueezeOp (-z) ψ := by
  rw [complexSqueezeOp_apply, phaseRotationOp_symm]
  have hcomm1 : ∀ φ : CVHilbert,
      phaseRotationOp (-(Real.pi / 2)) (phaseRotationOp (-Complex.arg z / 2) φ) =
        phaseRotationOp (-Complex.arg z / 2) (phaseRotationOp (-(Real.pi / 2)) φ) := fun φ ↦ by
    rw [← phaseRotationOp_add, ← phaseRotationOp_add, add_comm]
  have hcomm2 : ∀ φ : CVHilbert,
      phaseRotationOp (Complex.arg z / 2) (phaseRotationOp (Real.pi / 2) φ) =
        phaseRotationOp (Real.pi / 2) (phaseRotationOp (Complex.arg z / 2) φ) := fun φ ↦ by
    rw [← phaseRotationOp_add, ← phaseRotationOp_add, add_comm]
  rw [hcomm1, hcomm2, ← phaseRotationOp_symm (Real.pi / 2), rotHalf_realSqueezeOp_conj,
    ← complexSqueezeOp_symm]
  apply (complexSqueezeOp z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, complexSqueezeOp_apply, ← phaseRotationOp_add,
    show Complex.arg z / 2 + -Complex.arg z / 2 = 0 by ring, phaseRotationOp_zero]
  simp only [LinearIsometryEquiv.coe_refl, id_eq]
  rw [← realSqueezeOp_add, add_neg_cancel, realSqueezeOp_zero]
  simp only [LinearIsometryEquiv.coe_refl, id_eq]
  rw [← phaseRotationOp_add, show -Complex.arg z / 2 + Complex.arg z / 2 = 0 by ring,
    phaseRotationOp_zero]
  rfl

/-- Strong continuity `z ↦ Ŝ(z) ψ` across all `z : ℂ`. -/
theorem continuous_complexSqueezeOp (ψ : CVHilbert) :
    Continuous (fun z : ℂ ↦ complexSqueezeOp z ψ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcomp : IsCompact (Set.Icc (-Real.pi) Real.pi) := isCompact_Icc
    have hf_cont : Continuous (fun p : ℝ × ℝ ↦ ‖realSqueezeOp p.1 (phaseRotationOp p.2 ψ) -
        phaseRotationOp p.2 ψ‖) := by
      have hp : Continuous (fun p : ℝ × ℝ ↦ realSqueezeOp p.1 (phaseRotationOp p.2 ψ)) :=
        (continuous_isometric_pair phaseRotationOp realSqueezeOp
          continuous_phaseRotationOp continuous_realSqueezeOp ψ).comp
          (continuous_snd.prodMk continuous_fst)
      exact (hp.sub ((continuous_phaseRotationOp ψ).comp continuous_snd)).norm
    have hex : ∃ δ > 0, ∀ r : ℝ, |r| < δ → ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        ‖realSqueezeOp r (phaseRotationOp θ ψ) - phaseRotationOp θ ψ‖ < ε := by
      have hfam : ∀ θ : ℝ, ∃ δ > 0,
          ∀ r : ℝ, |r| < δ → ∀ θ' : ℝ, |θ' - θ| < δ →
            ‖realSqueezeOp r (phaseRotationOp θ' ψ) - phaseRotationOp θ' ψ‖ < ε := by
        intro θ
        have hAt := Metric.tendsto_nhds.mp (hf_cont.continuousAt (x := (0, θ))) ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hAt
        refine ⟨δ, hδ, fun r hr θ' hθ' ↦ ?_⟩
        have hmem : ((r, θ') : ℝ × ℝ) ∈ Metric.ball (0, θ) δ := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [Real.dist_eq] using hr, by simpa [Real.dist_eq] using hθ'⟩
        simpa [Real.dist_eq, realSqueezeOp_zero] using hball hmem
      choose δ hδpos hδball using hfam
      obtain ⟨t, ht_cov⟩ := hcomp.elim_finite_subcover
        (fun θ ↦ Metric.ball θ (δ θ)) (fun θ ↦ Metric.isOpen_ball)
        (fun θ _ ↦ Set.mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (hδpos θ)⟩)
      by_cases hte : t.Nonempty
      · let δ₀ := t.inf' hte δ
        have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hte).mpr fun θ _ ↦ hδpos θ
        refine ⟨δ₀, hδ₀, fun r hr θ hθmem ↦ ?_⟩
        obtain ⟨θ₁, hθ₁t, hθ₁ball⟩ := Set.mem_iUnion₂.mp (ht_cov hθmem)
        have hδ_le : δ₀ ≤ δ θ₁ := Finset.inf'_le δ hθ₁t
        exact hδball θ₁ r (hr.trans_le hδ_le) θ
          (by simpa [Metric.mem_ball, Real.dist_eq] using hθ₁ball)
      · rw [Finset.not_nonempty_iff_eq_empty] at hte
        refine ⟨1, one_pos, fun r _ θ hθmem ↦ ?_⟩
        have hmem := ht_cov hθmem
        simp [hte] at hmem
    obtain ⟨δ, hδ, hbound⟩ := hex
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [complexSqueezeOp_zero, dist_eq_norm, complexSqueezeOp_apply]
    change ‖phaseRotationOp (-Complex.arg z / 2)
        (realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ)) - ψ‖ < ε
    have heq : ‖phaseRotationOp (-Complex.arg z / 2)
        (realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ)) - ψ‖ =
        ‖realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ) -
          phaseRotationOp (Complex.arg z / 2) ψ‖ := by
      have hinv : phaseRotationOp (-Complex.arg z / 2)
          (phaseRotationOp (Complex.arg z / 2) ψ) = ψ := by
        rw [← phaseRotationOp_add, show -Complex.arg z / 2 + Complex.arg z / 2 = 0 by ring,
          phaseRotationOp_zero]
        rfl
      calc
        ‖phaseRotationOp (-Complex.arg z / 2)
            (realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ)) - ψ‖
          = ‖phaseRotationOp (-Complex.arg z / 2)
              (realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ) -
                phaseRotationOp (Complex.arg z / 2) ψ)‖ := by
              rw [map_sub, hinv]
        _ = ‖realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ) -
              phaseRotationOp (Complex.arg z / 2) ψ‖ :=
              (phaseRotationOp (-Complex.arg z / 2)).norm_map _
    rw [heq]
    have hθ_mem : Complex.arg z / 2 ∈ Set.Icc (-Real.pi) Real.pi := by
      have h1 := Complex.neg_pi_lt_arg z
      have h2 := Complex.arg_le_pi z
      constructor <;> linarith [Real.pi_pos]
    exact hbound ‖z‖ (by simpa [abs_of_nonneg (norm_nonneg z)] using hz) _ hθ_mem
  · by_cases hslit : z₀ ∈ Complex.slitPlane
    · have h1 : ContinuousAt (fun z : ℂ ↦ Complex.arg z / 2) z₀ :=
        (Complex.continuousAt_arg hslit).div_const 2
      have h2 : ContinuousAt (fun z : ℂ ↦ -Complex.arg z / 2) z₀ :=
        (Complex.continuousAt_arg hslit).neg.div_const 2
      have h3 : ContinuousAt (fun z : ℂ ↦ ‖z‖) z₀ := continuous_norm.continuousAt
      let pairFn : ℝ × ℝ → CVHilbert := fun p ↦ realSqueezeOp p.2 (phaseRotationOp p.1 ψ)
      have hpair : ContinuousAt pairFn (Complex.arg z₀ / 2, ‖z₀‖) :=
        (continuous_isometric_pair phaseRotationOp realSqueezeOp
          continuous_phaseRotationOp continuous_realSqueezeOp ψ).continuousAt
      have hmid : ContinuousAt (fun z : ℂ ↦
          realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ)) z₀ := by
        simpa only [Function.comp_def, pairFn] using
          ContinuousAt.comp (x := z₀) hpair (h1.prodMk h3)
      let outerFn : ℝ × CVHilbert → CVHilbert := fun p ↦ phaseRotationOp p.1 p.2
      have houter : ContinuousAt outerFn
          (-Complex.arg z₀ / 2, realSqueezeOp ‖z₀‖ (phaseRotationOp (Complex.arg z₀ / 2) ψ)) := by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        let u₀ := realSqueezeOp ‖z₀‖ (phaseRotationOp (Complex.arg z₀ / 2) ψ)
        have ht := Metric.tendsto_nhds.mp
          ((continuous_phaseRotationOp u₀).continuousAt.tendsto (x := -Complex.arg z₀ / 2))
          (ε / 2) (by positivity)
        filter_upwards [(continuous_fst.tendsto _).eventually ht,
          (Metric.tendsto_nhds.mp (continuous_snd.continuousAt (x := (-Complex.arg z₀ / 2, u₀))))
            (ε / 2) (by positivity)] with p hp1 hp2
        rw [dist_eq_norm] at hp1 hp2 ⊢
        calc
          ‖outerFn p - outerFn (-Complex.arg z₀ / 2, u₀)‖
              ≤ ‖phaseRotationOp p.1 p.2 - phaseRotationOp p.1 u₀‖ +
                ‖phaseRotationOp p.1 u₀ - phaseRotationOp (-Complex.arg z₀ / 2) u₀‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖p.2 - u₀‖ + ‖phaseRotationOp p.1 u₀ - phaseRotationOp (-Complex.arg z₀ / 2) u₀‖ := by
              rw [← map_sub, (phaseRotationOp p.1).norm_map]
          _ < ε / 2 + ε / 2 := add_lt_add hp2 hp1
          _ = ε := add_halves ε
      have heq : (fun z : ℂ ↦ complexSqueezeOp z ψ) = fun z : ℂ ↦
          phaseRotationOp (-Complex.arg z / 2)
            (realSqueezeOp ‖z‖ (phaseRotationOp (Complex.arg z / 2) ψ)) :=
        funext fun z ↦ complexSqueezeOp_apply z ψ
      rw [heq]
      simpa only [Function.comp_def, outerFn] using
        ContinuousAt.comp (x := z₀) houter (h2.prodMk hmid)
    · have hnslit : -z₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hslit ⊢
        push Not at hslit
        refine Or.inl ?_
        simp only [Complex.neg_re, neg_pos]
        exact lt_of_le_of_ne hslit.1 fun h ↦ hz₀ (Complex.ext h hslit.2)
      have harg_neg : ContinuousAt (fun z : ℂ ↦ Complex.arg (-z)) z₀ :=
        (Complex.continuousAt_arg hnslit).comp continuous_neg.continuousAt
      have heq_ev : (fun z : ℂ ↦ complexSqueezeOp z ψ) =ᶠ[𝓝 z₀] fun z : ℂ ↦
          phaseRotationOp (-Complex.arg (-z) / 2)
            (realSqueezeOp (-‖z‖) (phaseRotationOp (Complex.arg (-z) / 2) ψ)) := by
        filter_upwards [(isOpen_ne.mem_nhds hz₀)] with z hz
        have hstep := congrArg (fun f : CVHilbert ≃ₗᵢ[ℂ] CVHilbert ↦ f ψ)
          (complexSqueezeOp_symm (-z))
        rw [neg_neg] at hstep
        rw [← hstep]
        apply (complexSqueezeOp (-z)).injective
        rw [LinearIsometryEquiv.apply_symm_apply, complexSqueezeOp_apply, norm_neg,
          ← phaseRotationOp_add,
          show Complex.arg (-z) / 2 + -Complex.arg (-z) / 2 = 0 by ring,
          phaseRotationOp_zero]
        simp only [LinearIsometryEquiv.coe_refl, id_eq]
        rw [← realSqueezeOp_add, add_neg_cancel, realSqueezeOp_zero]
        simp only [LinearIsometryEquiv.coe_refl, id_eq]
        rw [← phaseRotationOp_add, show -Complex.arg (-z) / 2 + Complex.arg (-z) / 2 = 0 by ring,
          phaseRotationOp_zero]
        rfl
      rw [ContinuousAt]
      refine Filter.Tendsto.congr' heq_ev.symm ?_
      have h1 : ContinuousAt (fun z : ℂ ↦ Complex.arg (-z) / 2) z₀ := harg_neg.div_const 2
      have h2 : ContinuousAt (fun z : ℂ ↦ -Complex.arg (-z) / 2) z₀ := harg_neg.neg.div_const 2
      have h3 : ContinuousAt (fun z : ℂ ↦ -‖z‖) z₀ := continuous_norm.continuousAt.neg
      let pairFn : ℝ × ℝ → CVHilbert := fun p ↦ realSqueezeOp p.2 (phaseRotationOp p.1 ψ)
      have hpair : ContinuousAt pairFn (Complex.arg (-z₀) / 2, -‖z₀‖) :=
        (continuous_isometric_pair phaseRotationOp realSqueezeOp
          continuous_phaseRotationOp continuous_realSqueezeOp ψ).continuousAt
      have hmid : ContinuousAt (fun z : ℂ ↦
          realSqueezeOp (-‖z‖) (phaseRotationOp (Complex.arg (-z) / 2) ψ)) z₀ := by
        simpa only [Function.comp_def, pairFn] using
          ContinuousAt.comp (x := z₀) hpair (h1.prodMk h3)
      let outerFn : ℝ × CVHilbert → CVHilbert := fun p ↦ phaseRotationOp p.1 p.2
      have houter : ContinuousAt outerFn
          (-Complex.arg (-z₀) / 2,
            realSqueezeOp (-‖z₀‖) (phaseRotationOp (Complex.arg (-z₀) / 2) ψ)) := by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        let u₀ := realSqueezeOp (-‖z₀‖) (phaseRotationOp (Complex.arg (-z₀) / 2) ψ)
        have ht := Metric.tendsto_nhds.mp
          ((continuous_phaseRotationOp u₀).continuousAt.tendsto (x := -Complex.arg (-z₀) / 2))
          (ε / 2) (by positivity)
        filter_upwards [(continuous_fst.tendsto _).eventually ht,
          (Metric.tendsto_nhds.mp (continuous_snd.continuousAt
            (x := (-Complex.arg (-z₀) / 2, u₀)))) (ε / 2) (by positivity)] with p hp1 hp2
        rw [dist_eq_norm] at hp1 hp2 ⊢
        calc
          ‖outerFn p - outerFn (-Complex.arg (-z₀) / 2, u₀)‖
              ≤ ‖phaseRotationOp p.1 p.2 - phaseRotationOp p.1 u₀‖ +
                ‖phaseRotationOp p.1 u₀ - phaseRotationOp (-Complex.arg (-z₀) / 2) u₀‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖p.2 - u₀‖ + ‖phaseRotationOp p.1 u₀ - phaseRotationOp (-Complex.arg (-z₀) / 2) u₀‖ :=
              by rw [← map_sub, (phaseRotationOp p.1).norm_map]
          _ < ε / 2 + ε / 2 := add_lt_add hp2 hp1
          _ = ε := add_halves ε
      have hgoal : ContinuousAt (fun z : ℂ ↦ phaseRotationOp (-Complex.arg (-z) / 2)
          (realSqueezeOp (-‖z‖) (phaseRotationOp (Complex.arg (-z) / 2) ψ))) z₀ := by
        simpa only [Function.comp_def, outerFn] using
          ContinuousAt.comp (x := z₀) houter (h2.prodMk hmid)
      have hlim := hgoal.tendsto
      have heqz₀ := congrArg (fun f : CVHilbert ≃ₗᵢ[ℂ] CVHilbert ↦ f ψ)
        (complexSqueezeOp_symm (-z₀))
      rw [neg_neg] at heqz₀
      have hval : phaseRotationOp (-Complex.arg (-z₀) / 2)
          (realSqueezeOp (-‖z₀‖) (phaseRotationOp (Complex.arg (-z₀) / 2) ψ)) =
          complexSqueezeOp z₀ ψ := by
        rw [← heqz₀]
        apply (complexSqueezeOp (-z₀)).injective
        rw [LinearIsometryEquiv.apply_symm_apply, complexSqueezeOp_apply, norm_neg,
          ← phaseRotationOp_add,
          show Complex.arg (-z₀) / 2 + -Complex.arg (-z₀) / 2 = 0 by ring,
          phaseRotationOp_zero]
        simp only [LinearIsometryEquiv.coe_refl, id_eq]
        rw [← realSqueezeOp_add, add_neg_cancel, realSqueezeOp_zero]
        simp only [LinearIsometryEquiv.coe_refl, id_eq]
        rw [← phaseRotationOp_add,
          show -Complex.arg (-z₀) / 2 + Complex.arg (-z₀) / 2 = 0 by ring,
          phaseRotationOp_zero]
        rfl
      rwa [hval] at hlim

/-- General complex squeezing CPTP superoperator `𝒮(z)[ρ] = Ŝ(z) ρ Ŝ(z)†`
(Sec. 2.2, `main.tex:85`). -/
def complexSqueezeChannel (z : ℂ) : TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  unitaryConjOfEquiv (complexSqueezeOp z)

theorem complexSqueezeChannel_def (z : ℂ) :
    complexSqueezeChannel z = unitaryConjOfEquiv (complexSqueezeOp z) :=
  complexSqueezeChannel.eq_1 z

theorem isTraceClassCPTP_complexSqueezeChannel (z : ℂ) :
    IsTraceClassCPTP (complexSqueezeChannel z) := by
  rw [complexSqueezeChannel_def]
  exact isTraceClassCPTP_unitaryConjOfEquiv (complexSqueezeOp z)

@[simp]
theorem complexSqueezeChannel_zero :
    complexSqueezeChannel 0 = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  rw [complexSqueezeChannel_def, complexSqueezeOp_zero, unitaryConjOfEquiv_refl]

@[simp]
theorem complexSqueezeChannel_ofReal (γ : ℝ) :
    complexSqueezeChannel (γ : ℂ) = realSqueezeChannel γ := by
  rw [complexSqueezeChannel_def, realSqueezeChannel_def, complexSqueezeOp_ofReal]

/-- General complex quarter-turn inversion (Sec. 4.1, `main.tex:473`, Eq. `(64)`):
`ℛ_{-π/2} ∘ 𝒮(z) ∘ ℛ_{π/2} = 𝒮(-z)` for every `z : ℂ`. -/
theorem rotHalf_complexSqueezeChannel_conj (z : ℂ) :
    ((rotChannel (-(Real.pi / 2))).comp (complexSqueezeChannel z)).comp
        (rotChannel (Real.pi / 2)) =
      complexSqueezeChannel (-z) := by
  rw [rotChannel_def, rotChannel_def, complexSqueezeChannel_def, complexSqueezeChannel_def,
    unitaryConjOfEquiv_comp, unitaryConjOfEquiv_comp]
  congr 1
  refine LinearIsometryEquiv.ext fun φ ↦ ?_
  simp only [LinearIsometryEquiv.trans_apply]
  rw [← phaseRotationOp_symm]
  exact rotHalf_complexSqueezeOp_conj z φ

theorem continuous_complexSqueezeChannel_apply (ρ : TraceClassEnd CVHilbert) :
    Continuous (fun z : ℂ ↦ complexSqueezeChannel z ρ) :=
  continuous_unitaryConjOfEquiv complexSqueezeOp continuous_complexSqueezeOp ρ

end Papers.arxiv_2307_02059
