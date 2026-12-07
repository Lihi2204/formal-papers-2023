module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Nagiyev, A. M. Jafarova, E. I.
   Jafarov, "The Wigner function of a semiconfined harmonic oscillator model with a
   position-dependent effective mass", arXiv:2302.12673, https://arxiv.org/abs/2302.12673v5, DOI:
   https://doi.org/10.1063/5.0160514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Configuration-Space Wigner Distribution and Weyl Characteristic Function

This module formalizes the one-dimensional configuration-space Wigner quasiprobability
distribution, its uniform phase-space bound, and the canonical Weyl operator-characteristic
representation from Section 2 of S. M. Nagiyev, A. M. Jafarova, and E. I. Jafarov, *The Wigner
function of a semiconfined harmonic oscillator model with a position-dependent effective mass*,
J. Math. Phys. **65** (2024), `arXiv:2302.12673v5`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12673.wignerFunction`, `wignerFunction_def`,
  `integrable_wignerIntegrand_of_memLp`, `starRingEnd_wignerFunction`,
  `im_wignerFunction_eq_zero`, `wignerFunction_neg_p_of_real`: configuration-space Wigner
  distribution, `L²` integrability of its integrand, reality, and momentum parity for real
  wavefunctions.
* `Papers.arxiv_2302_12673.norm_wignerFunction_le`,
  `norm_wignerFunction_le_of_norm_sq_eq_one`: uniform phase-space bound `‖W(p, x)‖ ≤ (πħ)⁻¹` for
  `L²`-normalized states.
* `Papers.arxiv_2302_12673.positionOp`, `momentumOp`, `momentumOp_comm_positionOp`,
  `weylDisp`, `weylDisp_comp`, `integral_norm_sq_weylDisp`, `hasDerivAt_weylDisp`,
  `weylCharacteristic`, `wignerFunction_eq_weylCharacteristic`: canonical position and momentum
  operators satisfying `[p̂, x̂] = -iħ` on `𝓢(ℝ, ℂ)`, Weyl displacement operators, Stone generator
  derivative, and equivalence between the Weyl characteristic Fourier integral and the
  configuration-space Wigner integral.

## Source correspondence

* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v5`,
  Section 2, lines 80–96):
  * `\label{wf-gen}` (line 91) — `wignerFunction`, `wignerFunction_def`,
    `integrable_wignerIntegrand_of_memLp`, `starRingEnd_wignerFunction`,
    `im_wignerFunction_eq_zero`, `wignerFunction_neg_p_of_real`.
  * `\label{wf-nc}` (line 84) & canonical commutation relation (line 88) — `positionOp`,
    `momentumOp`, `momentumOp_comm_positionOp`, `weylDisp`, `weylDisp_comp`,
    `integral_norm_sq_weylDisp`, `hasDerivAt_weylDisp`, `weylCharacteristic`,
    `wignerFunction_eq_weylCharacteristic`.
  * Section 2 boundedness prose (line 95) — `norm_wignerFunction_le`,
    `norm_wignerFunction_le_of_norm_sq_eq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12673

open MeasureTheory Complex Real FourierTransform
open scoped SchwartzMap ENNReal

/-! ### Configuration-Space Wigner Distribution -/

/-- The configuration-space Wigner quasiprobability distribution `W(p, x)` of a wavefunction
`ψ : ℝ → ℂ` with reduced Planck constant `ħ`. -/
def wignerFunction (ħ : ℝ) (ψ : ℝ → ℂ) (p x : ℝ) : ℂ :=
  ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
    ∫ x' : ℝ,
      starRingEnd ℂ (ψ (x - x' / 2)) * ψ (x + x' / 2) *
        Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))

/-- Unfolding formula for `wignerFunction`. -/
theorem wignerFunction_def (ħ : ℝ) (ψ : ℝ → ℂ) (p x : ℝ) :
    wignerFunction ħ ψ p x =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        ∫ x' : ℝ,
          starRingEnd ℂ (ψ (x - x' / 2)) * ψ (x + x' / 2) *
            Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))) := by
  rfl

private theorem norm_cexp_neg_I_mul_div (p x' ħ : ℝ) :
    ‖Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))).re = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
    simp
  rw [hre, Real.exp_zero]

/-- For any square-integrable wavefunction `ψ ∈ L²(ℝ)`, the configuration-space Wigner integrand
is Lebesgue integrable for every `ħ, p, x : ℝ`. -/
theorem integrable_wignerIntegrand_of_memLp (ħ : ℝ) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume)
    (p x : ℝ) :
    Integrable (fun x' : ℝ ↦
      starRingEnd ℂ (ψ (x - x' / 2)) * ψ (x + x' / 2) *
        Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))) volume := by
  rw [← integrable_comp_mul_left_iff _ two_ne_zero]
  have hsub : MemLp (fun y : ℝ ↦ starRingEnd ℂ (ψ (x - y))) 2 volume := by
    have hm := hψ.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' hm
  have hadd : MemLp (fun y : ℝ ↦ ψ (x + y)) 2 volume :=
    hψ.comp_measurePreserving (measurePreserving_add_left volume x)
  have hprod : Integrable (fun y : ℝ ↦ starRingEnd ℂ (ψ (x - y)) * ψ (x + y)) volume :=
    hsub.integrable_mul hadd
  have hphase_cont : Continuous fun y : ℝ ↦
      Complex.exp (-Complex.I * ((p : ℂ) * ((2 * y : ℝ) : ℂ) / (ħ : ℂ))) := by
    fun_prop
  have hmul := hprod.bdd_mul hphase_cont.aestronglyMeasurable
    (.of_forall fun y ↦ le_of_eq (norm_cexp_neg_I_mul_div p (2 * y) ħ))
  refine hmul.congr (.of_forall fun y ↦ ?_)
  dsimp only
  have hm : x - 2 * y / 2 = x - y := by ring
  have hp : x + 2 * y / 2 = x + y := by ring
  rw [hm, hp, mul_comm]

/-- Complex conjugation leaves `wignerFunction` invariant for all `ħ, ψ, p, x`. -/
theorem starRingEnd_wignerFunction (ħ : ℝ) (ψ : ℝ → ℂ) (p x : ℝ) :
    starRingEnd ℂ (wignerFunction ħ ψ p x) = wignerFunction ħ ψ p x := by
  rw [wignerFunction_def, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj,
    ← integral_neg_eq_self _ volume]
  congr 1
  refine integral_congr_ae (.of_forall fun x' ↦ ?_)
  dsimp only
  simp only [map_mul, starRingEnd_self_apply, ← Complex.exp_conj, map_neg, map_div₀,
    Complex.conj_I, Complex.conj_ofReal]
  have h1 : x - -x' / 2 = x + x' / 2 := by ring
  have h2 : x + -x' / 2 = x - x' / 2 := by ring
  have hexp : - -Complex.I * ((p : ℂ) * ((-x' : ℝ) : ℂ) / (ħ : ℂ)) =
      -Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)) := by
    push_cast
    ring
  rw [h1, h2, hexp]
  ring

/-- The Wigner distribution `wignerFunction ħ ψ p x` is real-valued (`im = 0`). -/
theorem im_wignerFunction_eq_zero (ħ : ℝ) (ψ : ℝ → ℂ) (p x : ℝ) :
    (wignerFunction ħ ψ p x).im = 0 :=
  Complex.conj_eq_iff_im.1 (starRingEnd_wignerFunction ħ ψ p x)

/-- For a real-valued wavefunction `ψ` (`(ψ y).im = 0` for all `y`), `wignerFunction` is even in
momentum `p`. -/
theorem wignerFunction_neg_p_of_real (ħ : ℝ) {ψ : ℝ → ℂ} (hψ : ∀ y : ℝ, (ψ y).im = 0)
    (p x : ℝ) :
    wignerFunction ħ ψ (-p) x = wignerFunction ħ ψ p x := by
  rw [wignerFunction_def, wignerFunction_def, ← integral_neg_eq_self _ volume]
  congr 1
  refine integral_congr_ae (.of_forall fun x' ↦ ?_)
  dsimp only
  have hreal (y : ℝ) : starRingEnd ℂ (ψ y) = ψ y := Complex.conj_eq_iff_im.2 (hψ y)
  have h1 : x - -x' / 2 = x + x' / 2 := by ring
  have h2 : x + -x' / 2 = x - x' / 2 := by ring
  have hexp : -Complex.I * (((-p : ℝ) : ℂ) * ((-x' : ℝ) : ℂ) / (ħ : ℂ)) =
      -Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)) := by
    push_cast
    ring
  rw [h1, h2, hexp, hreal (x + x' / 2), hreal (x - x' / 2)]
  ring

/-! ### Uniform Phase-Space Bound `‖W(p, x)‖ ≤ (πħ)⁻¹` -/

/-- For `0 < ħ` and `ψ ∈ L²(ℝ)`, the Wigner distribution obeys the uniform bound
`‖wignerFunction ħ ψ p x‖ ≤ (π * ħ)⁻¹ * ∫ y, ‖ψ y‖ ^ 2`. -/
theorem norm_wignerFunction_le {ħ : ℝ} (hħ : 0 < ħ) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume)
    (p x : ℝ) :
    ‖wignerFunction ħ ψ p x‖ ≤ (Real.pi * ħ)⁻¹ * ∫ y : ℝ, ‖ψ y‖ ^ 2 := by
  rw [wignerFunction_def]
  have hcov := Measure.integral_comp_mul_left
    (fun x' : ℝ ↦ starRingEnd ℂ (ψ (x - x' / 2)) * ψ (x + x' / 2) *
      Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))) (2 : ℝ)
  have hcov' : ∫ x' : ℝ, starRingEnd ℂ (ψ (x - x' / 2)) * ψ (x + x' / 2) *
      Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))) =
      (2 : ℂ) * ∫ y : ℝ, starRingEnd ℂ (ψ (x - y)) * ψ (x + y) *
        Complex.exp (-Complex.I * ((p : ℂ) * ((2 * y : ℝ) : ℂ) / (ħ : ℂ))) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Complex.real_smul] at hcov
    have hmul := congrArg (fun z : ℂ ↦ (2 : ℂ) * z) hcov
    rw [← mul_assoc, show (2 : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 by norm_num, one_mul] at hmul
    rw [← hmul]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hm : x - 2 * y / 2 = x - y := by ring
    have hp : x + 2 * y / 2 = x + y := by ring
    rw [hm, hp]
  rw [hcov', ← mul_assoc]
  have hpref : ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * (2 : ℂ) = ((Real.pi * ħ : ℝ) : ℂ)⁻¹ := by
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
    field_simp
  rw [hpref, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos Real.pi_pos hħ)]
  let a : ℝ → ℂ := fun y ↦ starRingEnd ℂ (ψ (x - y)) *
    Complex.exp (-Complex.I * ((p : ℂ) * ((2 * y : ℝ) : ℂ) / (ħ : ℂ)))
  have hint_eq : ∫ y : ℝ, starRingEnd ℂ (ψ (x - y)) * ψ (x + y) *
      Complex.exp (-Complex.I * ((p : ℂ) * ((2 * y : ℝ) : ℂ) / (ħ : ℂ))) =
      ∫ y : ℝ, a y • ψ (x + y) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [a]
    rw [smul_eq_mul]
    ring
  rw [hint_eq]
  have ha_meas : AEStronglyMeasurable a volume := by
    have hsub := hψ.aestronglyMeasurable.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
    exact (Complex.conjCLE.continuous.comp_aestronglyMeasurable hsub).mul
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (-Complex.I * ((p : ℂ) * ((2 * y : ℝ) : ℂ) / (ħ : ℂ)))).aestronglyMeasurable
  have ha_norm : ∀ y : ℝ, ‖a y‖ = ‖ψ (x - y)‖ := fun y ↦ by
    dsimp only [a]
    rw [norm_mul, Complex.norm_conj, norm_cexp_neg_I_mul_div, mul_one]
  have he_a : eLpNorm a 2 volume = eLpNorm ψ 2 volume := by
    rw [eLpNorm_congr_norm_ae ha_meas (hψ.aestronglyMeasurable.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)) (.of_forall ha_norm)]
    exact eLpNorm_comp_measurePreserving hψ.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  have he_f : eLpNorm (fun y : ℝ ↦ ψ (x + y)) 2 volume = eLpNorm ψ 2 volume :=
    eLpNorm_comp_measurePreserving hψ.aestronglyMeasurable
      (measurePreserving_add_left volume x)
  have hholder : ‖∫ y : ℝ, a y • ψ (x + y)‖ₑ ≤ eLpNorm ψ 2 volume * eLpNorm ψ 2 volume := by
    calc ‖∫ y : ℝ, a y • ψ (x + y)‖ₑ
        ≤ eLpNorm a 2 volume * eLpNorm (fun y : ℝ ↦ ψ (x + y)) 2 volume :=
          TauCeti.enorm_integral_smul_le
      _ = eLpNorm ψ 2 volume * eLpNorm ψ 2 volume := by rw [he_a, he_f]
  have hsq : eLpNorm ψ 2 volume * eLpNorm ψ 2 volume =
      ENNReal.ofReal (∫ y : ℝ, ‖ψ y‖ ^ 2) := by
    have hr := hψ.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.rpow_two,
      RCLike.ofReal_real_eq_id, id_eq] at hr
    have hnn : 0 ≤ ∫ y : ℝ, ‖ψ y‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn] at hr
    simpa only [sq] using hr
  have hnorm_le : ‖∫ y : ℝ, a y • ψ (x + y)‖ ≤ ∫ y : ℝ, ‖ψ y‖ ^ 2 := by
    rw [hsq] at hholder
    have hnn : 0 ≤ ∫ y : ℝ, ‖ψ y‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← ENNReal.ofReal_le_ofReal_iff hnn, ofReal_norm]
    exact hholder
  exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)

/-- For `0 < ħ` and an `L²`-normalized wavefunction (`∫ y, ‖ψ y‖ ^ 2 = 1`), the Wigner
distribution satisfies `‖wignerFunction ħ ψ p x‖ ≤ (π * ħ)⁻¹`. -/
theorem norm_wignerFunction_le_of_norm_sq_eq_one {ħ : ℝ} (hħ : 0 < ħ) {ψ : ℝ → ℂ}
    (hψ : MemLp ψ 2 volume) (hnorm : ∫ y : ℝ, ‖ψ y‖ ^ 2 = 1) (p x : ℝ) :
    ‖wignerFunction ħ ψ p x‖ ≤ (Real.pi * ħ)⁻¹ := by
  simpa [hnorm] using norm_wignerFunction_le hħ hψ p x

/-! ### Canonical Operators, Weyl Displacement, and Characteristic Representation -/

private theorem hasTemperateGrowth_ofReal_real :
    (fun q : ℝ ↦ (q : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth

private theorem hasTemperateGrowth_cexp_linear (a b : ℝ) :
    (fun q : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) * (q : ℂ) + (b : ℂ)))).HasTemperateGrowth := by
  have hfun : (fun q : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) * (q : ℂ) + (b : ℂ)))) =
      fun q : ℝ ↦ Complex.exp (Complex.I * (b : ℂ)) *
        Complex.exp (((a * q : ℝ) : ℂ) * Complex.I) := by
    ext q
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun]
  have hlin : (fun q : ℝ ↦ a * q).HasTemperateGrowth :=
    (a • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const _).mul (Complex.hasTemperateGrowth_exp_mul_I.comp hlin)

/-- The canonical position operator `(x̂ ψ)(q) = q * ψ(q)` on Schwartz space `𝓢(ℝ, ℂ)`. -/
def positionOp : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (fun q : ℝ ↦ (q : ℂ))).toLinearMap

@[simp]
theorem positionOp_apply (ψ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    positionOp ψ q = (q : ℂ) * ψ q := by
  change SchwartzMap.smulLeftCLM ℂ (fun q : ℝ ↦ (q : ℂ)) ψ q = (q : ℂ) * ψ q
  rw [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal_real, smul_eq_mul]

/-- The canonical momentum operator `(p̂ ψ)(q) = -i ħ ∂_q ψ(q)` on Schwartz space `𝓢(ℝ, ℂ)`. -/
def momentumOp (ħ : ℝ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  ((-Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ).toLinearMap

@[simp]
theorem momentumOp_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    momentumOp ħ ψ q = -Complex.I * (ħ : ℂ) * deriv ψ q := by
  change (((-Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ) ψ) q =
    -Complex.I * (ħ : ℂ) * deriv ψ q
  rw [smul_apply, smul_apply, SchwartzMap.derivCLM_apply, smul_eq_mul, mul_assoc]

/-- Canonical commutation relation `[p̂, x̂] = -i ħ` on `𝓢(ℝ, ℂ)`. -/
theorem momentumOp_comm_positionOp (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    (momentumOp ħ (positionOp ψ) - positionOp (momentumOp ħ ψ)) q =
      -Complex.I * (ħ : ℂ) * ψ q := by
  rw [sub_apply, momentumOp_apply, positionOp_apply, momentumOp_apply]
  have hfun : (⇑(positionOp ψ) : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * ψ y :=
    funext (positionOp_apply ψ)
  have hcoord : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) q := by
    simpa using (hasDerivAt_id q).ofReal_comp
  have hderiv : deriv (⇑(positionOp ψ)) q = 1 * ψ q + (q : ℂ) * deriv ψ q := by
    rw [hfun]
    exact (hcoord.mul (ψ.hasDerivAt q)).deriv
  rw [hderiv]
  ring

/-- The Weyl displacement operator `exp(i(λ p̂ + μ x̂))` on `𝓢(ℝ, ℂ)`, acting by
`(weylDisp ħ lam mu ψ) q = exp(i μ (q + λ ħ / 2)) ψ(q + λ ħ)`. -/
def weylDisp (ħ lam mu : ℝ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  ((SchwartzMap.smulLeftCLM ℂ
      (fun q : ℝ ↦
        Complex.exp (Complex.I * (mu : ℂ) * ((q : ℂ) + (lam : ℂ) * (ħ : ℂ) / 2)))).comp
    (SchwartzMap.compSubConstCLM ℂ (-(lam * ħ)))).toLinearMap

@[simp]
theorem weylDisp_apply (ħ lam mu : ℝ) (ψ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    weylDisp ħ lam mu ψ q =
      Complex.exp (Complex.I * (mu : ℂ) * ((q : ℂ) + (lam : ℂ) * (ħ : ℂ) / 2)) *
        ψ (q + lam * ħ) := by
  have hg : (fun q : ℝ ↦ Complex.exp
      (Complex.I * (mu : ℂ) * ((q : ℂ) + (lam : ℂ) * (ħ : ℂ) / 2))).HasTemperateGrowth := by
    have hre : (fun q : ℝ ↦
        Complex.exp (Complex.I * (mu : ℂ) * ((q : ℂ) + (lam : ℂ) * (ħ : ℂ) / 2))) =
        fun q : ℝ ↦ Complex.exp (Complex.I * ((mu : ℂ) * (q : ℂ) +
          ((mu * (lam * ħ / 2) : ℝ) : ℂ))) := by
      ext y
      congr 1
      push_cast
      ring
    rw [hre]
    exact hasTemperateGrowth_cexp_linear mu (mu * (lam * ħ / 2))
  change ((SchwartzMap.smulLeftCLM ℂ
      (fun q : ℝ ↦ Complex.exp (Complex.I * (mu : ℂ) * ((q : ℂ) + (lam : ℂ) * (ħ : ℂ) / 2))))
    (SchwartzMap.compSubConstCLM ℂ (-(lam * ħ)) ψ)) q = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.compSubConstCLM_apply,
    sub_neg_eq_add, smul_eq_mul]

/-- Weyl projective composition law:
`W(λ₁, μ₁) W(λ₂, μ₂) = exp(i(λ₁ μ₂ - λ₂ μ₁)ħ / 2) W(λ₁ + λ₂, μ₁ + μ₂)`. -/
theorem weylDisp_comp (ħ lam₁ mu₁ lam₂ mu₂ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    weylDisp ħ lam₁ mu₁ (weylDisp ħ lam₂ mu₂ ψ) =
      Complex.exp (Complex.I * (((lam₁ * mu₂ - lam₂ * mu₁) * ħ / 2 : ℝ) : ℂ)) •
        weylDisp ħ (lam₁ + lam₂) (mu₁ + mu₂) ψ := by
  ext q
  simp only [weylDisp_apply, smul_apply, smul_eq_mul]
  have harg : q + lam₁ * ħ + lam₂ * ħ = q + (lam₁ + lam₂) * ħ := by ring
  rw [harg]
  calc Complex.exp (Complex.I * (mu₁ : ℂ) * ((q : ℂ) + (lam₁ : ℂ) * (ħ : ℂ) / 2)) *
        (Complex.exp (Complex.I * (mu₂ : ℂ) *
            (((q + lam₁ * ħ : ℝ) : ℂ) + (lam₂ : ℂ) * (ħ : ℂ) / 2)) *
          ψ (q + (lam₁ + lam₂) * ħ))
      = (Complex.exp (Complex.I * (mu₁ : ℂ) * ((q : ℂ) + (lam₁ : ℂ) * (ħ : ℂ) / 2)) *
          Complex.exp (Complex.I * (mu₂ : ℂ) *
            (((q + lam₁ * ħ : ℝ) : ℂ) + (lam₂ : ℂ) * (ħ : ℂ) / 2))) *
          ψ (q + (lam₁ + lam₂) * ħ) := (mul_assoc _ _ _).symm
    _ = Complex.exp (Complex.I * (mu₁ : ℂ) * ((q : ℂ) + (lam₁ : ℂ) * (ħ : ℂ) / 2) +
          Complex.I * (mu₂ : ℂ) *
            (((q + lam₁ * ħ : ℝ) : ℂ) + (lam₂ : ℂ) * (ħ : ℂ) / 2)) *
          ψ (q + (lam₁ + lam₂) * ħ) := by rw [← Complex.exp_add]
    _ = Complex.exp (Complex.I * (((lam₁ * mu₂ - lam₂ * mu₁) * ħ / 2 : ℝ) : ℂ) +
          Complex.I * ((mu₁ + mu₂ : ℝ) : ℂ) *
            ((q : ℂ) + ((lam₁ + lam₂ : ℝ) : ℂ) * (ħ : ℂ) / 2)) *
          ψ (q + (lam₁ + lam₂) * ħ) := by
        congr 2
        push_cast
        ring
    _ = Complex.exp (Complex.I * (((lam₁ * mu₂ - lam₂ * mu₁) * ħ / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((mu₁ + mu₂ : ℝ) : ℂ) *
            ((q : ℂ) + ((lam₁ + lam₂ : ℝ) : ℂ) * (ħ : ℂ) / 2)) *
            ψ (q + (lam₁ + lam₂) * ħ)) := by rw [Complex.exp_add, mul_assoc]

/-- `weylDisp` preserves the `L²` norm of any Schwartz wavefunction. -/
theorem integral_norm_sq_weylDisp (ħ lam mu : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ q : ℝ, ‖weylDisp ħ lam mu ψ q‖ ^ 2 = ∫ q : ℝ, ‖ψ q‖ ^ 2 := by
  have hnorm : (fun q : ℝ ↦ ‖weylDisp ħ lam mu ψ q‖ ^ 2) =
      fun q : ℝ ↦ ‖ψ (q + lam * ħ)‖ ^ 2 := by
    ext q
    rw [weylDisp_apply, norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (mu : ℂ) * ((q : ℂ) + (lam : ℂ) * (ħ : ℂ) / 2)).re = 0 := by
      have harg : Complex.I * (mu : ℂ) * ((q : ℂ) + (lam : ℂ) * (ħ : ℂ) / 2) =
          Complex.I * ((mu * (q + lam * ħ / 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg]
      simp
    rw [hre, Real.exp_zero, one_mul]
  rw [hnorm]
  exact integral_add_right_eq_self (fun q : ℝ ↦ ‖ψ q‖ ^ 2) (lam * ħ)

/-- Stone generator derivative of the one-parameter Weyl group at `s = 0`:
`d/ds|_{s=0} weylDisp ħ (s λ) (s μ) ψ(q) = i (λ p̂ + μ x̂) ψ(q)`. -/
theorem hasDerivAt_weylDisp (ħ lam mu : ℝ) (ψ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    HasDerivAt (fun s : ℝ ↦ weylDisp ħ (s * lam) (s * mu) ψ q)
      (Complex.I * ((lam : ℂ) * momentumOp ħ ψ q + (mu : ℂ) * positionOp ψ q)) 0 := by
  have hexp_eq : (fun s : ℝ ↦
      Complex.I * ((s * mu : ℝ) : ℂ) * ((q : ℂ) + ((s * lam : ℝ) : ℂ) * (ħ : ℂ) / 2)) =
      fun s : ℝ ↦
        (Complex.I * (mu : ℂ) * (q : ℂ)) * (s : ℂ) +
          (Complex.I * (mu : ℂ) * (lam : ℂ) * (ħ : ℂ) / 2) * (s : ℂ) ^ 2 := by
    ext s
    push_cast
    ring
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h1 : HasDerivAt (fun s : ℝ ↦
      Complex.exp (Complex.I * ((s * mu : ℝ) : ℂ) *
        ((q : ℂ) + ((s * lam : ℝ) : ℂ) * (ħ : ℂ) / 2)))
      (Complex.I * (mu : ℂ) * (q : ℂ)) 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) ((2 : ℂ) * (0 : ℂ) ^ (2 - 1) * 1) 0 :=
      hid.pow 2
    have hquad : HasDerivAt (fun s : ℝ ↦
        (Complex.I * (mu : ℂ) * (q : ℂ)) * (s : ℂ) +
          (Complex.I * (mu : ℂ) * (lam : ℂ) * (ħ : ℂ) / 2) * (s : ℂ) ^ 2)
        ((Complex.I * (mu : ℂ) * (q : ℂ)) * 1 +
          (Complex.I * (mu : ℂ) * (lam : ℂ) * (ħ : ℂ) / 2) * ((2 : ℂ) * (0 : ℂ) ^ (2 - 1) * 1))
        0 :=
      (hid.const_mul _).add (hsq.const_mul _)
    refine (hquad.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (by simp)
    rw [congrFun hexp_eq s]
  have harg : HasDerivAt (fun s : ℝ ↦ q + s * lam * ħ) (lam * ħ) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ q + s * (lam * ħ)) (0 + 1 * (lam * ħ)) 0 :=
      (hasDerivAt_const (0 : ℝ) q).add ((hasDerivAt_id (0 : ℝ)).mul_const (lam * ħ))
    refine (hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by ring)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ ψ (q + s * lam * ħ))
      (((lam * ħ : ℝ) : ℂ) * deriv ψ q) 0 := by
    have hcomp := HasDerivAt.scomp_of_eq (0 : ℝ) (ψ.hasDerivAt q) harg (by ring)
    simpa [Function.comp_def, Complex.real_smul] using hcomp
  have hmul : HasDerivAt
      (fun s : ℝ ↦
        Complex.exp (Complex.I * ((s * mu : ℝ) : ℂ) *
          ((q : ℂ) + ((s * lam : ℝ) : ℂ) * (ħ : ℂ) / 2)) * ψ (q + s * lam * ħ))
      ((Complex.I * (mu : ℂ) * (q : ℂ)) * ψ (q + 0 * lam * ħ) +
        Complex.exp (Complex.I * ((0 * mu : ℝ) : ℂ) *
          ((q : ℂ) + ((0 * lam : ℝ) : ℂ) * (ħ : ℂ) / 2)) *
          (((lam * ħ : ℝ) : ℂ) * deriv ψ q)) 0 :=
    h1.mul h2
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [weylDisp_apply]
  · simp only [zero_mul, Complex.ofReal_zero, zero_div, add_zero, mul_zero, Complex.exp_zero,
      one_mul, momentumOp_apply, positionOp_apply]
    push_cast
    linear_combination ((lam : ℂ) * (ħ : ℂ) * deriv ψ q) * Complex.I_sq

/-- The Weyl characteristic function `χ(λ, μ) = ⟨ψ | exp(i(λ p̂ + μ x̂)) | ψ⟩`. -/
def weylCharacteristic (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (lam mu : ℝ) : ℂ :=
  ∫ q : ℝ, starRingEnd ℂ (ψ q) * weylDisp ħ lam mu ψ q

/-- Unfolding formula for `weylCharacteristic`. -/
theorem weylCharacteristic_def (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (lam mu : ℝ) :
    weylCharacteristic ħ ψ lam mu =
      ∫ q : ℝ, starRingEnd ℂ (ψ q) * weylDisp ħ lam mu ψ q := by
  rfl

private def shiftedOverlapSchwartz (ħ lam : ℝ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
    ((SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap ψ).compSubConstCLM ℂ
      (lam * ħ / 2))
    (ψ.compSubConstCLM ℂ (-(lam * ħ / 2)))

@[simp]
private theorem shiftedOverlapSchwartz_apply (ħ lam : ℝ) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    shiftedOverlapSchwartz ħ lam ψ y =
      starRingEnd ℂ (ψ (y - lam * ħ / 2)) * ψ (y + lam * ħ / 2) := by
  simp [shiftedOverlapSchwartz, sub_neg_eq_add]

private theorem weylCharacteristic_eq_fourier (ħ lam mu : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    weylCharacteristic ħ ψ lam mu =
      𝓕 (shiftedOverlapSchwartz ħ lam ψ) (-mu / (2 * Real.pi)) := by
  rw [weylCharacteristic_def, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun q : ℝ ↦ starRingEnd ℂ (ψ q) * weylDisp ħ lam mu ψ q) (-(lam * ħ / 2))
  rw [← hshift]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [weylDisp_apply, shiftedOverlapSchwartz_apply, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply]
  have h1 : y + -(lam * ħ / 2) = y - lam * ħ / 2 := by ring
  have h2 : y - lam * ħ / 2 + lam * ħ = y + lam * ħ / 2 := by ring
  have h3 : ((y - lam * ħ / 2 : ℝ) : ℂ) + (lam : ℂ) * (ħ : ℂ) / 2 = (y : ℂ) := by
    push_cast
    ring
  have hphase : ((2 * Real.pi * (-inner ℝ y (-mu / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I =
      Complex.I * (mu : ℂ) * (y : ℂ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr : 2 * Real.pi * (-inner ℝ y (-mu / (2 * Real.pi))) = mu * y := by
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp
    rw [hr]
    push_cast
    ring
  rw [h1, h2, h3, hphase]
  ring

/-- Equivalence between the configuration-space Wigner distribution and the two-dimensional
Fourier transform of the Weyl characteristic function `weylCharacteristic ħ ψ lam mu`. -/
theorem wignerFunction_eq_weylCharacteristic {ħ : ℝ} (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (p x : ℝ) :
    wignerFunction ħ (⇑ψ) p x =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ, ∫ mu : ℝ,
          weylCharacteristic ħ ψ lam mu *
            Complex.exp (-Complex.I * ((lam : ℂ) * (p : ℂ) + (mu : ℂ) * (x : ℂ))) := by
  have hinner (lam : ℝ) :
      ∫ mu : ℝ, weylCharacteristic ħ ψ lam mu *
          Complex.exp (-Complex.I * ((lam : ℂ) * (p : ℂ) + (mu : ℂ) * (x : ℂ))) =
        Complex.exp (-Complex.I * (lam : ℂ) * (p : ℂ)) *
          ((2 * Real.pi : ℂ) * shiftedOverlapSchwartz ħ lam ψ x) := by
    have hfac : (fun mu : ℝ ↦ weylCharacteristic ħ ψ lam mu *
        Complex.exp (-Complex.I * ((lam : ℂ) * (p : ℂ) + (mu : ℂ) * (x : ℂ)))) =
        fun mu : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * (p : ℂ)) *
          (𝓕 (shiftedOverlapSchwartz ħ lam ψ) (-mu / (2 * Real.pi)) *
            Complex.exp (-Complex.I * (mu : ℂ) * (x : ℂ))) := by
      ext mu
      rw [weylCharacteristic_eq_fourier, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
        ← Complex.exp_add]
      congr 2
      ring
    rw [hfac, integral_const_mul]
    congr 1
    have hcov := Measure.integral_comp_mul_left
      (fun mu : ℝ ↦ 𝓕 (shiftedOverlapSchwartz ħ lam ψ) (-mu / (2 * Real.pi)) *
        Complex.exp (-Complex.I * (mu : ℂ) * (x : ℂ))) (-(2 * Real.pi))
    have hmul : ∫ mu : ℝ, 𝓕 (shiftedOverlapSchwartz ħ lam ψ) (-mu / (2 * Real.pi)) *
        Complex.exp (-Complex.I * (mu : ℂ) * (x : ℂ)) =
        (2 * Real.pi : ℂ) * ∫ ξ : ℝ,
          𝓕 (shiftedOverlapSchwartz ħ lam ψ) (-(-(2 * Real.pi) * ξ) / (2 * Real.pi)) *
            Complex.exp (-Complex.I * ((-(2 * Real.pi) * ξ : ℝ) : ℂ) * (x : ℂ)) := by
      have habs : |(-(2 * Real.pi))⁻¹| = (2 * Real.pi)⁻¹ := by
        rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos]
      rw [habs, Complex.real_smul] at hcov
      have hcov2 := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℂ) * z) hcov
      rw [← mul_assoc, show (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 by
        push_cast; field_simp [Real.pi_ne_zero], one_mul] at hcov2
      exact hcov2.symm
    rw [hmul]
    congr 1
    have hinv := DFunLike.congr_fun
      (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ))
        (shiftedOverlapSchwartz ħ lam ψ)) x
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
    rw [← hinv]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have harg1 : -(-(2 * Real.pi) * ξ) / (2 * Real.pi) = ξ := by
      field_simp [Real.pi_ne_zero]
    have harg2 : Complex.exp (-Complex.I * ((-(2 * Real.pi) * ξ : ℝ) : ℂ) * (x : ℂ)) =
        (𝐞 (inner ℝ ξ x) : ℂ) := by
      rw [Real.fourierChar_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      congr 1
      push_cast
      ring
    rw [harg1, harg2, Circle.smul_def, smul_eq_mul, mul_comm]
  simp_rw [hinner]
  have hpull : ∫ lam : ℝ, Complex.exp (-Complex.I * (lam : ℂ) * (p : ℂ)) *
      ((2 * Real.pi : ℂ) * shiftedOverlapSchwartz ħ lam ψ x) =
      (2 * Real.pi : ℂ) * ∫ lam : ℝ,
        shiftedOverlapSchwartz ħ lam ψ x * Complex.exp (-Complex.I * (lam : ℂ) * (p : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun lam ↦ ?_)
    dsimp only
    ring
  rw [hpull, ← mul_assoc, show ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (2 * Real.pi : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ by
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    norm_num]
  rw [wignerFunction_def]
  have hcov_lam := Measure.integral_comp_mul_left
    (fun x' : ℝ ↦ starRingEnd ℂ (ψ (x - x' / 2)) * ψ (x + x' / 2) *
      Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))) ħ
  have hcov_eq : ∫ lam : ℝ,
      shiftedOverlapSchwartz ħ lam ψ x * Complex.exp (-Complex.I * (lam : ℂ) * (p : ℂ)) =
      ((ħ⁻¹ : ℝ) : ℂ) * ∫ x' : ℝ, starRingEnd ℂ (ψ (x - x' / 2)) * ψ (x + x' / 2) *
        Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))) := by
    have habs : |ħ⁻¹| = ħ⁻¹ := abs_of_pos (inv_pos.2 hħ)
    rw [habs, Complex.real_smul] at hcov_lam
    rw [← hcov_lam]
    refine integral_congr_ae (.of_forall fun lam ↦ ?_)
    dsimp only
    rw [shiftedOverlapSchwartz_apply]
    have hm : x - ħ * lam / 2 = x - lam * ħ / 2 := by ring
    have hp : x + ħ * lam / 2 = x + lam * ħ / 2 := by ring
    have hexp : -Complex.I * ((p : ℂ) * ((ħ * lam : ℝ) : ℂ) / (ħ : ℂ)) =
        -Complex.I * (lam : ℂ) * (p : ℂ) := by
      push_cast
      have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
      field_simp
    rw [hm, hp, hexp]
  rw [hcov_eq, ← mul_assoc]
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  field_simp

end Papers.arxiv_2302_12673

end
