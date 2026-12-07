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

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WignerQuantization
public import Papers.arxiv_2302_12673.WignerTransform

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Momentum-Space Wigner Representation, Marginals, and Gaussian Positivity

This module formalizes the momentum-space representation of the one-dimensional Wigner
quasiprobability distribution, its bridge to `TauCeti.Symbol.wignerTau (1 / 2)` with phase-space
marginals, and the exact closed-form Gaussian Wigner formula with strict phase-space positivity
from Section 2 of S. M. Nagiyev, A. M. Jafarova, and E. I. Jafarov, *The Wigner function of a
semiconfined harmonic oscillator model with a position-dependent effective mass*, J. Math. Phys.
**65** (2024), `arXiv:2302.12673v5`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12673.momentumWavefun`, `momentumWavefun_def`,
  `wignerFunction_eq_fourier`: normalized momentum-space wavefunction and momentum-space integral
  representation of `wignerFunction`.
* `Papers.arxiv_2302_12673.wignerFunction_eq_wignerTau`,
  `integrable_wignerFunction_schwartz_p`, `integral_wignerFunction_schwartz_p`,
  `integrable_uncurry_wignerFunction_schwartz`,
  `integral_integral_wignerFunction_eq_norm_sq`: bridge to `TauCeti.Symbol.wignerTau (1 / 2)`,
  configuration-space momentum marginal, joint phase-space integrability, and `L²` norm identity.
* `Papers.arxiv_2302_12673.wignerFunction_gaussian`, `wignerFunction_gaussian_re_pos`,
  `gaussianGroundState`, `gaussianGroundState_def`, `memLp_gaussianGroundState`,
  `integral_norm_sq_gaussianGroundState`, `wignerFunction_gaussianGroundState`,
  `wignerFunction_gaussianGroundState_pos_and_le`: closed-form Gaussian Wigner distribution,
  strict phase-space positivity, and normalized unit-scale ground-state witness.

## Source correspondence

* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v5`,
  Section 2, lines 90–96):
  * `\label{wf-gen}` (line 91) & momentum representation prose (line 95) — `momentumWavefun`,
    `momentumWavefun_def`, `wignerFunction_eq_fourier`, `wignerFunction_eq_wignerTau`,
    `integrable_wignerFunction_schwartz_p`, `integral_wignerFunction_schwartz_p`,
    `integrable_uncurry_wignerFunction_schwartz`,
    `integral_integral_wignerFunction_eq_norm_sq`.
  * Section 2 Gaussian strict positivity prose (lines 95–96) — `wignerFunction_gaussian`,
    `wignerFunction_gaussian_re_pos`, `gaussianGroundState`, `gaussianGroundState_def`,
    `memLp_gaussianGroundState`, `integral_norm_sq_gaussianGroundState`,
    `wignerFunction_gaussianGroundState`, `wignerFunction_gaussianGroundState_pos_and_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12673

open MeasureTheory Complex Real FourierTransform
open scoped RealInnerProductSpace SchwartzMap ENNReal

/-! ### 1. Momentum-Space Representation -/

/-- The normalized momentum-space wavefunction
`ψ̃(k) = (2πħ)^(-1/2) (𝓕 ψ)(k / (2πħ))` associated to `ψ : 𝓢(ℝ, ℂ)`. -/
def momentumWavefun (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (k : ℝ) : ℂ :=
  ((2 * Real.pi * ħ) ^ (-(1 / 2 : ℝ)) : ℝ) * 𝓕 (⇑ψ) (k / (2 * Real.pi * ħ))

/-- Unfolding formula for `momentumWavefun`. -/
theorem momentumWavefun_def (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (k : ℝ) :
    momentumWavefun ħ ψ k =
      ((2 * Real.pi * ħ) ^ (-(1 / 2 : ℝ)) : ℝ) * 𝓕 (⇑ψ) (k / (2 * Real.pi * ħ)) := by
  rfl

private theorem hasTemperateGrowth_cexp_linear (a b : ℝ) :
    (fun q : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) * (q : ℂ) + (b : ℂ)))).HasTemperateGrowth := by
  have hfun : (fun q : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) * (q : ℂ) + (b : ℂ)))) =
      fun q : ℝ ↦ Complex.exp (Complex.I * (b : ℂ)) *
        Complex.exp (((a * q : ℝ) : ℂ) * Complex.I) := by
    ext q; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfun]
  have hlin : (fun q : ℝ ↦ a * q).HasTemperateGrowth :=
    (a • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const _).mul (Complex.hasTemperateGrowth_exp_mul_I.comp hlin)

private def shiftLeftModSchwartz (ħ p x : ℝ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun y : ℝ ↦ Complex.exp (Complex.I * (((-p / ħ : ℝ) : ℂ) * (y : ℂ) + ((0 : ℝ) : ℂ))))
    (ψ.compSubConstCLM ℂ (-x))

@[simp]
private theorem shiftLeftModSchwartz_apply (ħ p x : ℝ) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    shiftLeftModSchwartz ħ p x ψ y =
      Complex.exp (-Complex.I * ((p : ℂ) * (y : ℂ) / (ħ : ℂ))) * ψ (x + y) := by
  have hg := hasTemperateGrowth_cexp_linear (-p / ħ) 0
  rw [shiftLeftModSchwartz, SchwartzMap.smulLeftCLM_apply_apply hg,
    SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_comm y x, smul_eq_mul]
  congr 2; push_cast; ring

private def shiftReflectModSchwartz (ħ p x : ℝ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun y : ℝ ↦ Complex.exp (Complex.I * (((p / ħ : ℝ) : ℂ) * (y : ℂ) + ((0 : ℝ) : ℂ))))
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ) : ℝ ≃L[ℝ] ℝ)) (ψ.compSubConstCLM ℂ (-x)))

@[simp]
private theorem shiftReflectModSchwartz_apply (ħ p x : ℝ) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    shiftReflectModSchwartz ħ p x ψ y =
      Complex.exp (Complex.I * ((p : ℂ) * (y : ℂ) / (ħ : ℂ))) * ψ (x - y) := by
  have hg := hasTemperateGrowth_cexp_linear (p / ħ) 0
  rw [shiftReflectModSchwartz, SchwartzMap.smulLeftCLM_apply_apply hg,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  change _ • ψ (-y - -x) = _
  rw [sub_neg_eq_add, add_comm (-y) x, ← sub_eq_add_neg, smul_eq_mul]
  congr 2; push_cast; ring

private theorem fourier_shiftLeftModSchwartz {ħ : ℝ} (hħ : 0 < ħ) (p x : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (⇑(shiftLeftModSchwartz ħ p x ψ)) ξ =
      Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) +
        Complex.I * (x : ℂ) * ((p : ℂ) / (ħ : ℂ))) *
        𝓕 (⇑ψ) (ξ + p / (2 * Real.pi * ħ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ 𝐞 (-inner ℝ y ξ) • shiftLeftModSchwartz ħ p x ψ y) (-x)
  rw [← hshift]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [shiftLeftModSchwartz_apply, show x + (u + -x) = u by ring, Circle.smul_def, smul_eq_mul,
    Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply,
    ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  field_simp; ring

private theorem fourier_shiftReflectModSchwartz {ħ : ℝ} (hħ : 0 < ħ) (p x : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (⇑(shiftReflectModSchwartz ħ p x ψ)) ξ =
      Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) +
        Complex.I * (x : ℂ) * ((p : ℂ) / (ħ : ℂ))) *
        𝓕 (⇑ψ) (p / (2 * Real.pi * ħ) - ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  have hshift := integral_sub_left_eq_self
    (fun y : ℝ ↦ 𝐞 (-inner ℝ y ξ) • shiftReflectModSchwartz ħ p x ψ y) volume x
  rw [← hshift]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [shiftReflectModSchwartz_apply, sub_sub_cancel, Circle.smul_def, smul_eq_mul,
    Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply,
    ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  field_simp; ring

/-- Momentum-space representation of the Wigner distribution for `0 < ħ` and `ψ : 𝓢(ℝ, ℂ)`. -/
theorem wignerFunction_eq_fourier {ħ : ℝ} (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (p x : ℝ) :
    wignerFunction ħ (⇑ψ) p x =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        ∫ p' : ℝ,
          starRingEnd ℂ (momentumWavefun ħ ψ (p - p' / 2)) *
            momentumWavefun ħ ψ (p + p' / 2) *
            Complex.exp (Complex.I * ((x : ℂ) * (p' : ℂ) / (ħ : ℂ))) := by
  let F := shiftLeftModSchwartz ħ p x ψ
  let G := shiftReflectModSchwartz ħ p x ψ
  have hw : wignerFunction ħ (⇑ψ) p x =
      ((Real.pi * ħ : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, F y * starRingEnd ℂ (G y) := by
    rw [wignerFunction_def]
    have hcov := Measure.integral_comp_mul_left
      (fun x' : ℝ ↦ starRingEnd ℂ (ψ (x - x' / 2)) * ψ (x + x' / 2) *
        Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))) (2 : ℝ)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Complex.real_smul] at hcov
    have hcov2 := congrArg (fun z : ℂ ↦ (2 : ℂ) * z) hcov
    rw [← mul_assoc, show (2 : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 by norm_num, one_mul] at hcov2
    rw [← hcov2, ← mul_assoc, show ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * (2 : ℂ) =
        ((Real.pi * ħ : ℝ) : ℂ)⁻¹ by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
      field_simp]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F, G]
    rw [shiftLeftModSchwartz_apply, shiftReflectModSchwartz_apply, map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (Complex.I * ((p : ℂ) * (y : ℂ) / (ħ : ℂ))) =
        -Complex.I * ((p : ℂ) * (y : ℂ) / (ħ : ℂ)) := by
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, show x - 2 * y / 2 = x - y by ring, show x + 2 * y / 2 = x + y by ring]
    have hmul_exp : Complex.exp (-Complex.I * ((p : ℂ) * (y : ℂ) / (ħ : ℂ))) *
        Complex.exp (-Complex.I * ((p : ℂ) * (y : ℂ) / (ħ : ℂ))) =
        Complex.exp (-Complex.I * ((p : ℂ) * ((2 * y : ℝ) : ℂ) / (ħ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hmul_exp]; ring
  have hplanch := SchwartzMap.integral_inner_fourier_fourier G F
  simp_rw [show ∀ a b : ℂ, inner ℂ a b = b * starRingEnd ℂ a from
    fun a b ↦ by rw [RCLike.inner_apply, mul_comm]] at hplanch
  rw [hw, ← hplanch]
  have hf_prod (ξ : ℝ) : 𝓕 F ξ * starRingEnd ℂ (𝓕 G ξ) =
      starRingEnd ℂ (𝓕 (⇑ψ) (p / (2 * Real.pi * ħ) - ξ)) *
        𝓕 (⇑ψ) (p / (2 * Real.pi * ħ) + ξ) *
        Complex.exp (Complex.I * ((x : ℂ) * ((4 * Real.pi * ξ : ℝ) : ℂ))) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      fourier_shiftLeftModSchwartz hħ, fourier_shiftReflectModSchwartz hħ, map_mul,
      ← Complex.exp_conj]
    have hconj_arg : starRingEnd ℂ (-Complex.I * (x : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) +
        Complex.I * (x : ℂ) * ((p : ℂ) / (ħ : ℂ))) =
        Complex.I * (x : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) -
          Complex.I * (x : ℂ) * ((p : ℂ) / (ħ : ℂ)) := by
      simp only [map_add, map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hconj_arg, show p / (2 * Real.pi * ħ) + ξ = ξ + p / (2 * Real.pi * ħ) by ring]
    have hexp : Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) +
          Complex.I * (x : ℂ) * ((p : ℂ) / (ħ : ℂ))) *
        Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) -
          Complex.I * (x : ℂ) * ((p : ℂ) / (ħ : ℂ))) =
        Complex.exp (Complex.I * ((x : ℂ) * ((4 * Real.pi * ξ : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  simp_rw [hf_prod]
  have hcov := Measure.integral_comp_mul_left
    (fun p' : ℝ ↦ starRingEnd ℂ (𝓕 (⇑ψ) ((p - p' / 2) / (2 * Real.pi * ħ))) *
      𝓕 (⇑ψ) ((p + p' / 2) / (2 * Real.pi * ħ)) *
      Complex.exp (Complex.I * ((x : ℂ) * (p' : ℂ) / (ħ : ℂ)))) (4 * Real.pi * ħ)
  have h4piħ_pos : 0 < 4 * Real.pi * ħ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hħ
  rw [abs_of_pos (inv_pos.2 h4piħ_pos), Complex.real_smul] at hcov
  have hξ : ∫ ξ : ℝ, starRingEnd ℂ (𝓕 (⇑ψ) (p / (2 * Real.pi * ħ) - ξ)) *
      𝓕 (⇑ψ) (p / (2 * Real.pi * ħ) + ξ) *
      Complex.exp (Complex.I * ((x : ℂ) * ((4 * Real.pi * ξ : ℝ) : ℂ))) =
      (((4 * Real.pi * ħ)⁻¹ : ℝ) : ℂ) * ∫ p' : ℝ,
        starRingEnd ℂ (𝓕 (⇑ψ) ((p - p' / 2) / (2 * Real.pi * ħ))) *
          𝓕 (⇑ψ) ((p + p' / 2) / (2 * Real.pi * ħ)) *
          Complex.exp (Complex.I * ((x : ℂ) * (p' : ℂ) / (ħ : ℂ))) := by
    rw [← hcov]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (p - 4 * Real.pi * ħ * ξ / 2) / (2 * Real.pi * ħ) =
        p / (2 * Real.pi * ħ) - ξ := by field_simp [hħ.ne']; ring
    have h2 : (p + 4 * Real.pi * ħ * ξ / 2) / (2 * Real.pi * ħ) =
        p / (2 * Real.pi * ħ) + ξ := by field_simp [hħ.ne']; ring
    have hexp : Complex.I * ((x : ℂ) * ((4 * Real.pi * ħ * ξ : ℝ) : ℂ) / (ħ : ℂ)) =
        Complex.I * ((x : ℂ) * ((4 * Real.pi * ξ : ℝ) : ℂ)) := by
      push_cast; have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'; field_simp
    rw [h1, h2, hexp]
  rw [hξ, ← mul_assoc]
  have hmom (p' : ℝ) :
      starRingEnd ℂ (momentumWavefun ħ ψ (p - p' / 2)) *
        momentumWavefun ħ ψ (p + p' / 2) *
        Complex.exp (Complex.I * ((x : ℂ) * (p' : ℂ) / (ħ : ℂ))) =
      ((2 * Real.pi * ħ)⁻¹ : ℂ) *
        (starRingEnd ℂ (𝓕 (⇑ψ) ((p - p' / 2) / (2 * Real.pi * ħ))) *
          𝓕 (⇑ψ) ((p + p' / 2) / (2 * Real.pi * ħ)) *
          Complex.exp (Complex.I * ((x : ℂ) * (p' : ℂ) / (ħ : ℂ)))) := by
    rw [momentumWavefun_def, momentumWavefun_def, map_mul, Complex.conj_ofReal]
    have h2piħ_pos : 0 < 2 * Real.pi * ħ := mul_pos Real.two_pi_pos hħ
    have hrpow_sq : (2 * Real.pi * ħ) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * ħ) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi * ħ)⁻¹ := by
      rw [← Real.rpow_add h2piħ_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    calc (((2 * Real.pi * ħ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            starRingEnd ℂ (𝓕 (⇑ψ) ((p - p' / 2) / (2 * Real.pi * ħ))) *
            ((((2 * Real.pi * ħ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              𝓕 (⇑ψ) ((p + p' / 2) / (2 * Real.pi * ħ))) *
            Complex.exp (Complex.I * ((x : ℂ) * (p' : ℂ) / (ħ : ℂ)))
        = (((2 * Real.pi * ħ) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * ħ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (starRingEnd ℂ (𝓕 (⇑ψ) ((p - p' / 2) / (2 * Real.pi * ħ))) *
              𝓕 (⇑ψ) ((p + p' / 2) / (2 * Real.pi * ħ)) *
              Complex.exp (Complex.I * ((x : ℂ) * (p' : ℂ) / (ħ : ℂ)))) := by push_cast; ring
      _ = _ := by rw [hrpow_sq, Complex.ofReal_inv]; push_cast; rfl
  simp_rw [hmom]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  field_simp; ring

/-! ### 2. Bridge to `TauCeti.Symbol.wignerTau` and Phase-Space Marginals -/

private def coordOneEquivReal : TauCeti.CoordinateSpace 1 ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ v 0
      invFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext i; rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl }

private theorem coordOneEquivReal_symm_apply (t : ℝ) :
    coordOneEquivReal.symm t = WithLp.toLp 2 (fun _ ↦ t) := rfl

private theorem integral_real_eq_coordOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t : ℝ, f t = ∫ v : TauCeti.CoordinateSpace 1, f (v 0) := by
  have hcov := ((TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).integral_comp
    (TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)) f).symm
  simpa only [PiLp.proj_apply] using hcov

private theorem integral_coordOne_eq_real_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : TauCeti.CoordinateSpace 1 → E) :
    ∫ v : TauCeti.CoordinateSpace 1, g v = ∫ t : ℝ, g (coordOneEquivReal.symm t) := by
  rw [integral_real_eq_coordOne (fun t ↦ g (coordOneEquivReal.symm t))]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  have hv : coordOneEquivReal.symm (v 0) = v := coordOneEquivReal.symm_apply_apply v
  dsimp only; rw [hv]

/-- Exact bridge between the one-dimensional physics Wigner distribution `wignerFunction` and
`TauCeti.Symbol.wignerTau (1 / 2)` for `ħ ≠ 0`. -/
theorem wignerFunction_eq_wignerTau {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(TauCeti.CoordinateSpace 1, ℂ))
    (p x : ℝ) :
    wignerFunction ħ (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        TauCeti.Symbol.wignerTau (1 / 2) ψ ψ
          (TauCeti.Symbol.phaseJoin 1
            (WithLp.toLp 2 fun _ ↦ x, WithLp.toLp 2 fun _ ↦ p / (2 * Real.pi * ħ))) := by
  rw [wignerFunction_def, TauCeti.Symbol.wignerTau_def, integral_real_eq_coordOne]
  congr 1; refine integral_congr_ae (.of_forall fun t : TauCeti.CoordinateSpace 1 ↦ ?_); dsimp only
  have hsub : (WithLp.toLp 2 fun _ : Fin 1 ↦ x) - (1 - 1 / 2 : ℝ) • t =
      WithLp.toLp 2 fun _ : Fin 1 ↦ x - t 0 / 2 := by
    ext i; rw [Subsingleton.elim i 0]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hadd : (WithLp.toLp 2 fun _ : Fin 1 ↦ x) + (1 / 2 : ℝ) • t =
      WithLp.toLp 2 fun _ : Fin 1 ↦ x + t 0 / 2 := by
    ext i; rw [Subsingleton.elim i 0]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hphase : (𝐞 (-⟪t, TauCeti.Symbol.phaseSnd (TauCeti.Symbol.phaseJoin 1
        (WithLp.toLp 2 fun _ ↦ x, WithLp.toLp 2 fun _ ↦ p / (2 * Real.pi * ħ)))⟫) : ℂ) =
      Complex.exp (-Complex.I * ((p : ℂ) * (t 0 : ℂ) / (ħ : ℂ))) := by
    rw [TauCeti.Symbol.phaseSnd_phaseJoin, Real.fourierChar_apply,
      show ⟪t, WithLp.toLp 2 fun _ : Fin 1 ↦ p / (2 * Real.pi * ħ)⟫ =
        t 0 * (p / (2 * Real.pi * ħ)) by simp [PiLp.inner_apply, mul_comm]]
    congr 1; push_cast
    field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero, Complex.ofReal_ne_zero.2 hħ]
  rw [TauCeti.Symbol.phaseFst_phaseJoin, hsub, hadd, hphase]; ring

private theorem wignerFunction_eq_wignerTau_coord {ħ : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(TauCeti.CoordinateSpace 1, ℂ)) (p x : ℝ) :
    wignerFunction ħ (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        TauCeti.Symbol.wignerTau (1 / 2) ψ ψ (TauCeti.Symbol.phaseJoin 1
          (coordOneEquivReal.symm x, coordOneEquivReal.symm ((2 * Real.pi * ħ)⁻¹ * p))) := by
  rw [wignerFunction_eq_wignerTau hħ]; simp only [div_eq_inv_mul, coordOneEquivReal_symm_apply]

private theorem integrable_wignerFunction_p {ħ : ℝ} (hħ : 0 < ħ)
    (ψ : 𝓢(TauCeti.CoordinateSpace 1, ℂ)) (x : ℝ) :
    Integrable fun p : ℝ ↦
      wignerFunction ħ (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x := by
  let slice := SchwartzMap.sliceRightCLM ℂ (WithLp.toLp 2 fun _ : Fin 1 ↦ x)
    (TauCeti.Symbol.wignerKernelSchwartz (1 / 2) ψ ψ)
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ coordOneEquivReal.symm (𝓕 slice)
  rw [show (fun p : ℝ ↦ wignerFunction ħ
      (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x) =
      fun p : ℝ ↦ ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * F ((2 * Real.pi * ħ)⁻¹ * p) by
    ext p; rw [wignerFunction_eq_wignerTau_coord hħ.ne', TauCeti.Symbol.wignerTau_eq_fourier_slice,
      TauCeti.Symbol.phaseFst_phaseJoin, TauCeti.Symbol.phaseSnd_phaseJoin]
    simp only [F, slice, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      coordOneEquivReal_symm_apply]]
  exact (F.integrable.comp_mul_left' (inv_ne_zero (mul_pos Real.two_pi_pos hħ).ne')).const_mul _

private theorem integral_wignerFunction_p {ħ : ℝ} (hħ : 0 < ħ)
    (ψ : 𝓢(TauCeti.CoordinateSpace 1, ℂ)) (x : ℝ) :
    ∫ p : ℝ, wignerFunction ħ (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x =
      ((‖ψ (WithLp.toLp 2 fun _ ↦ x)‖ ^ 2 : ℝ) : ℂ) := by
  let slice := SchwartzMap.sliceRightCLM ℂ (WithLp.toLp 2 fun _ : Fin 1 ↦ x)
    (TauCeti.Symbol.wignerKernelSchwartz (1 / 2) ψ ψ)
  have h2piħ : 0 < 2 * Real.pi * ħ := mul_pos Real.two_pi_pos hħ
  have hcov := Measure.integral_comp_mul_left
    (fun ζ : ℝ ↦ 𝓕 slice (coordOneEquivReal.symm ζ)) (2 * Real.pi * ħ)⁻¹
  simp only [inv_inv, abs_of_pos h2piħ, Complex.real_smul] at hcov
  rw [show (fun p : ℝ ↦ wignerFunction ħ
      (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x) =
      fun p : ℝ ↦ ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        𝓕 slice (coordOneEquivReal.symm ((2 * Real.pi * ħ)⁻¹ * p)) by
    ext p; rw [wignerFunction_eq_wignerTau_coord hħ.ne', TauCeti.Symbol.wignerTau_eq_fourier_slice,
      TauCeti.Symbol.phaseFst_phaseJoin, TauCeti.Symbol.phaseSnd_phaseJoin]
    simp only [slice, coordOneEquivReal_symm_apply],
    integral_const_mul, hcov, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h2piħ.ne'),
    one_mul, ← integral_coordOne_eq_real_symm (fun v ↦ 𝓕 slice v)]
  have hinv := congrArg (fun g : 𝓢(TauCeti.CoordinateSpace 1, ℂ) ↦ g 0)
    (FourierTransform.fourierInv_fourier_eq
      (E := 𝓢(TauCeti.CoordinateSpace 1, ℂ)) (F := 𝓢(TauCeti.CoordinateSpace 1, ℂ)) slice)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at hinv
  rw [hinv, SchwartzMap.sliceRightCLM_apply, TauCeti.Symbol.wignerKernelSchwartz_apply]
  simp only [smul_zero, add_zero, sub_zero, Complex.mul_conj', Complex.ofReal_pow]

private theorem integrable_uncurry_wignerFunction {ħ : ℝ} (hħ : 0 < ħ)
    (ψ : 𝓢(TauCeti.CoordinateSpace 1, ℂ)) :
    Integrable (Function.uncurry fun p x : ℝ ↦
      wignerFunction ħ (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x) := by
  let G : ℝ × ℝ → ℂ := Function.uncurry fun p x : ℝ ↦
    wignerFunction ħ (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x
  have h2piħ : 0 < 2 * Real.pi * ħ := mul_pos Real.two_pi_pos hħ
  have hG_eq : G = fun q : ℝ × ℝ ↦ ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
      TauCeti.Symbol.wignerTau (1 / 2) ψ ψ (TauCeti.Symbol.phaseJoin 1
        (coordOneEquivReal.symm q.2, coordOneEquivReal.symm ((2 * Real.pi * ħ)⁻¹ * q.1))) := by
    ext ⟨p, x⟩; exact wignerFunction_eq_wignerTau_coord hħ.ne' ψ p x
  have hG_cont : Continuous G := by
    rw [hG_eq]; have htau := TauCeti.Symbol.continuous_wignerTau (1 / 2) ψ ψ; fun_prop
  have hint_prod : Integrable (fun q : TauCeti.CoordinateSpace 1 × TauCeti.CoordinateSpace 1 ↦
      TauCeti.Symbol.wignerTau (1 / 2) ψ ψ (TauCeti.Symbol.phaseJoin 1 q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (TauCeti.Symbol.integrable_phaseSpace_iff _).1 (TauCeti.Symbol.integrable_wignerTau _ _ _)
  have hmp_symm : MeasurePreserving coordOneEquivReal.symm volume volume :=
    (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).symm
      coordOneEquivReal.toHomeomorph.toMeasurableEquiv
  have hint_norm_x : Integrable (fun x : ℝ ↦ ∫ p : ℝ, ‖G (p, x)‖) volume := by
    refine ((hmp_symm.integrable_comp_emb
      coordOneEquivReal.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2
      ((integrable_prod_iff hint_prod.aestronglyMeasurable).1 hint_prod).2).congr
      (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    have hcov_u := integral_coordOne_eq_real_symm (fun u ↦ ‖TauCeti.Symbol.wignerTau (1 / 2) ψ ψ
      (TauCeti.Symbol.phaseJoin 1 (coordOneEquivReal.symm x, u))‖)
    have hcov_p := Measure.integral_comp_mul_left (fun ζ : ℝ ↦
      ‖TauCeti.Symbol.wignerTau (1 / 2) ψ ψ
        (TauCeti.Symbol.phaseJoin 1 (coordOneEquivReal.symm x, coordOneEquivReal.symm ζ))‖)
      (2 * Real.pi * ħ)⁻¹
    rw [inv_inv, abs_of_pos h2piħ, smul_eq_mul] at hcov_p
    rw [show (fun p : ℝ ↦ ‖G (p, x)‖) = fun p : ℝ ↦ (2 * Real.pi * ħ)⁻¹ *
        ‖TauCeti.Symbol.wignerTau (1 / 2) ψ ψ (TauCeti.Symbol.phaseJoin 1
          (coordOneEquivReal.symm x, coordOneEquivReal.symm ((2 * Real.pi * ħ)⁻¹ * p)))‖ by
      ext p; rw [hG_eq]; dsimp only
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2piħ],
      integral_const_mul, hcov_p, ← mul_assoc, inv_mul_cancel₀ h2piħ.ne', one_mul, ← hcov_u]
  change Integrable G volume; rw [Measure.volume_eq_prod]
  exact (integrable_prod_iff' hG_cont.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun x ↦ integrable_wignerFunction_p hħ ψ x, hint_norm_x⟩

private theorem integral_integral_wignerFunction_eq_quadTau {ħ : ℝ} (hħ : 0 < ħ)
    (ψ : 𝓢(TauCeti.CoordinateSpace 1, ℂ)) :
    ∫ p : ℝ, ∫ x : ℝ,
        wignerFunction ħ (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x =
      TauCeti.Symbol.quadTau (1 / 2) (fun _ ↦ 1) ψ ψ := by
  rw [integral_integral_swap (integrable_uncurry_wignerFunction hħ ψ)]
  have h2piħ : 0 < 2 * Real.pi * ħ := mul_pos Real.two_pi_pos hħ
  have hinner (x : ℝ) :
      ∫ p : ℝ, wignerFunction ħ
          (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x =
        ∫ ζ : TauCeti.CoordinateSpace 1, TauCeti.Symbol.wignerTau (1 / 2) ψ ψ
          (TauCeti.Symbol.phaseJoin 1 (coordOneEquivReal.symm x, ζ)) := by
    have hcov_p := Measure.integral_comp_mul_left (fun ζ : ℝ ↦ TauCeti.Symbol.wignerTau (1 / 2) ψ ψ
      (TauCeti.Symbol.phaseJoin 1 (coordOneEquivReal.symm x, coordOneEquivReal.symm ζ)))
      (2 * Real.pi * ħ)⁻¹
    rw [inv_inv, abs_of_pos h2piħ, Complex.real_smul] at hcov_p
    have hcov_u := integral_coordOne_eq_real_symm (fun u ↦ TauCeti.Symbol.wignerTau (1 / 2) ψ ψ
      (TauCeti.Symbol.phaseJoin 1 (coordOneEquivReal.symm x, u)))
    simp_rw [wignerFunction_eq_wignerTau_coord hħ.ne']
    rw [integral_const_mul, hcov_p, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h2piħ.ne'), one_mul, ← hcov_u]
  simp_rw [hinner]
  rw [← integral_coordOne_eq_real_symm (fun v ↦ ∫ ζ : TauCeti.CoordinateSpace 1,
    TauCeti.Symbol.wignerTau (1 / 2) ψ ψ (TauCeti.Symbol.phaseJoin 1 (v, ζ))),
    ← TauCeti.Symbol.integral_phaseSpace_eq_double
      (TauCeti.Symbol.integrable_wignerTau (1 / 2) ψ ψ), TauCeti.Symbol.quadTau_def]
  simp

/-- Momentum integrability of `wignerFunction` for any one-dimensional Schwartz wavefunction
`ψ : 𝓢(ℝ, ℂ)` and `0 < ħ`. -/
theorem integrable_wignerFunction_schwartz_p {ħ : ℝ} (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun p : ℝ ↦ wignerFunction ħ (⇑ψ) p x) :=
  integrable_wignerFunction_p hħ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ coordOneEquivReal ψ) x

/-- Configuration-space marginal of `wignerFunction` for `ψ : 𝓢(ℝ, ℂ)` and `0 < ħ`:
integrating over momentum `p` recovers `‖ψ x‖ ^ 2`. -/
theorem integral_wignerFunction_schwartz_p {ħ : ℝ} (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫ p : ℝ, wignerFunction ħ (⇑ψ) p x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) :=
  integral_wignerFunction_p hħ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ coordOneEquivReal ψ) x

/-- Joint phase-space integrability of `wignerFunction` on `ℝ × ℝ` for `ψ : 𝓢(ℝ, ℂ)` and
`0 < ħ`. -/
theorem integrable_uncurry_wignerFunction_schwartz {ħ : ℝ} (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (Function.uncurry fun p x : ℝ ↦ wignerFunction ħ (⇑ψ) p x) :=
  integrable_uncurry_wignerFunction hħ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ coordOneEquivReal ψ)

/-- Total phase-space integral of `wignerFunction` equals the squared `L²` norm via
`TauCeti.Symbol.quadTau_half_one_self`. -/
theorem integral_integral_wignerFunction_eq_norm_sq {ħ : ℝ} (hħ : 0 < ħ)
    (ψ : 𝓢(TauCeti.CoordinateSpace 1, ℂ)) :
    ∫ p : ℝ, ∫ x : ℝ,
        wignerFunction ħ (fun y : ℝ ↦ ψ (WithLp.toLp 2 fun _ ↦ y)) p x =
      (‖ψ.toLp 2 volume‖ ^ 2 : ℂ) :=
  (integral_integral_wignerFunction_eq_quadTau hħ ψ).trans (TauCeti.Symbol.quadTau_half_one_self ψ)

/-! ### 3. Gaussian Strict Positivity and Ground-State Witness -/

/-- Closed-form Wigner distribution of a displaced and boosted complex Gaussian
`ψ(y) = c * exp(-α (y - μ)² + i β y)` for `0 < ħ` and `0 < α`. -/
theorem wignerFunction_gaussian {ħ α : ℝ} (hħ : 0 < ħ) (hα : 0 < α) (μ β p x : ℝ) (c : ℂ) :
    wignerFunction ħ
      (fun y ↦ c * Complex.exp (-((α : ℂ) * ((y - μ : ℝ) : ℂ) ^ 2) +
        Complex.I * (β : ℂ) * (y : ℂ))) p x =
      ((‖c‖ ^ 2 / (Real.sqrt (2 * Real.pi * α) * ħ) *
        Real.exp (-2 * α * (x - μ) ^ 2 - (p - ħ * β) ^ 2 / (2 * α * ħ ^ 2)) : ℝ) : ℂ) := by
  rw [wignerFunction_def]
  have hintegrand (x' : ℝ) :
      starRingEnd ℂ (c * Complex.exp (-((α : ℂ) * ((x - x' / 2 - μ : ℝ) : ℂ) ^ 2) +
          Complex.I * (β : ℂ) * ((x - x' / 2 : ℝ) : ℂ))) *
        (c * Complex.exp (-((α : ℂ) * ((x + x' / 2 - μ : ℝ) : ℂ) ^ 2) +
          Complex.I * (β : ℂ) * ((x + x' / 2 : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (((-(α / 2) : ℝ) : ℂ) * (x' : ℂ) ^ 2 +
          (Complex.I * ((β - p / ħ : ℝ) : ℂ)) * (x' : ℂ) +
          ((-2 * α * (x - μ) ^ 2 : ℝ) : ℂ)) := by
    rw [map_mul, ← Complex.exp_conj]
    have hc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hconj_exp : starRingEnd ℂ (-((α : ℂ) * ((x - x' / 2 - μ : ℝ) : ℂ) ^ 2) +
        Complex.I * (β : ℂ) * ((x - x' / 2 : ℝ) : ℂ)) =
        -((α : ℂ) * ((x - x' / 2 - μ : ℝ) : ℂ) ^ 2) -
          Complex.I * (β : ℂ) * ((x - x' / 2 : ℝ) : ℂ) := by
      simp only [map_add, map_neg, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj_exp]
    have hexp_sum : (-((α : ℂ) * ((x - x' / 2 - μ : ℝ) : ℂ) ^ 2) -
          Complex.I * (β : ℂ) * ((x - x' / 2 : ℝ) : ℂ)) +
        (-((α : ℂ) * ((x + x' / 2 - μ : ℝ) : ℂ) ^ 2) +
          Complex.I * (β : ℂ) * ((x + x' / 2 : ℝ) : ℂ)) +
        (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))) =
        ((-(α / 2) : ℝ) : ℂ) * (x' : ℂ) ^ 2 +
          (Complex.I * ((β - p / ħ : ℝ) : ℂ)) * (x' : ℂ) +
          ((-2 * α * (x - μ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    calc starRingEnd ℂ c *
            Complex.exp (-((α : ℂ) * ((x - x' / 2 - μ : ℝ) : ℂ) ^ 2) -
              Complex.I * (β : ℂ) * ((x - x' / 2 : ℝ) : ℂ)) *
          (c * Complex.exp (-((α : ℂ) * ((x + x' / 2 - μ : ℝ) : ℂ) ^ 2) +
            Complex.I * (β : ℂ) * ((x + x' / 2 : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))
        = (starRingEnd ℂ c * c) *
            (Complex.exp (-((α : ℂ) * ((x - x' / 2 - μ : ℝ) : ℂ) ^ 2) -
                Complex.I * (β : ℂ) * ((x - x' / 2 : ℝ) : ℂ)) *
              Complex.exp (-((α : ℂ) * ((x + x' / 2 - μ : ℝ) : ℂ) ^ 2) +
                Complex.I * (β : ℂ) * ((x + x' / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))) := by ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp ((-((α : ℂ) * ((x - x' / 2 - μ : ℝ) : ℂ) ^ 2) -
                Complex.I * (β : ℂ) * ((x - x' / 2 : ℝ) : ℂ)) +
              (-((α : ℂ) * ((x + x' / 2 - μ : ℝ) : ℂ) ^ 2) +
                Complex.I * (β : ℂ) * ((x + x' / 2 : ℝ) : ℂ)) +
              (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))) := by
          rw [hc, ← Complex.exp_add, ← Complex.exp_add]
      _ = _ := by rw [hexp_sum]
  simp_rw [hintegrand, integral_const_mul]
  have hb : (((-(α / 2) : ℝ) : ℂ)).re < 0 := by rw [Complex.ofReal_re]; linarith
  rw [integral_cexp_quadratic hb]
  have hsqrt_c : ((Real.pi : ℂ) / -(((-(α / 2) : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / (α / 2)) : ℂ) := by
    rw [← Complex.ofReal_neg, neg_neg, ← Complex.ofReal_div,
      ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hexp_c : Complex.exp (((-2 * α * (x - μ) ^ 2 : ℝ) : ℂ) -
        (Complex.I * ((β - p / ħ : ℝ) : ℂ)) ^ 2 / (4 * (((-(α / 2) : ℝ) : ℂ)))) =
      (Real.exp (-2 * α * (x - μ) ^ 2 - (p - ħ * β) ^ 2 / (2 * α * ħ ^ 2)) : ℂ) := by
    have hI2 : (Complex.I * ((β - p / ħ : ℝ) : ℂ)) ^ 2 =
        -((β - p / ħ : ℝ) : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq, neg_one_mul]
    have harg : ((-2 * α * (x - μ) ^ 2 : ℝ) : ℂ) -
        (Complex.I * ((β - p / ħ : ℝ) : ℂ)) ^ 2 / (4 * (((-(α / 2) : ℝ) : ℂ))) =
        ((-2 * α * (x - μ) ^ 2 - (p - ħ * β) ^ 2 / (2 * α * ħ ^ 2) : ℝ) : ℂ) := by
      rw [hI2]; push_cast
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
      have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
      field_simp; ring
    rw [harg, Complex.ofReal_exp]
  rw [hsqrt_c, hexp_c]
  have hpref_real : (2 * Real.pi * ħ)⁻¹ * Real.sqrt (Real.pi / (α / 2)) =
      (Real.sqrt (2 * Real.pi * α) * ħ)⁻¹ := by
    have hsqrt_id : Real.sqrt (Real.pi / (α / 2)) = Real.sqrt (2 * Real.pi) / Real.sqrt α := by
      rw [show Real.pi / (α / 2) = (2 * Real.pi) / α by ring, Real.sqrt_div (by positivity)]
    have hsqrt_prod : Real.sqrt (2 * Real.pi * α) = Real.sqrt (2 * Real.pi) * Real.sqrt α :=
      Real.sqrt_mul (by positivity) α
    have h2pi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    rw [hsqrt_id, hsqrt_prod]
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 Real.two_pi_pos).ne'
    have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
    calc (2 * Real.pi * ħ)⁻¹ * (Real.sqrt (2 * Real.pi) / Real.sqrt α)
        = ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * ħ)⁻¹ *
            (Real.sqrt (2 * Real.pi) / Real.sqrt α) := by rw [h2pi_sq]
      _ = (Real.sqrt (2 * Real.pi) * Real.sqrt α * ħ)⁻¹ := by field_simp [hs2pi, hsα, hħ.ne']
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  calc (2 * Real.pi * ħ)⁻¹ * (‖c‖ ^ 2 * (Real.sqrt (Real.pi / (α / 2)) *
        Real.exp (-2 * α * (x - μ) ^ 2 - (p - ħ * β) ^ 2 / (2 * α * ħ ^ 2))))
      = ‖c‖ ^ 2 * ((2 * Real.pi * ħ)⁻¹ * Real.sqrt (Real.pi / (α / 2))) *
          Real.exp (-2 * α * (x - μ) ^ 2 - (p - ħ * β) ^ 2 / (2 * α * ħ ^ 2)) := by ring
    _ = ‖c‖ ^ 2 / (Real.sqrt (2 * Real.pi * α) * ħ) *
          Real.exp (-2 * α * (x - μ) ^ 2 - (p - ħ * β) ^ 2 / (2 * α * ħ ^ 2)) := by
        rw [hpref_real, ← div_eq_mul_inv]

/-- Strict positivity of the real part of the Wigner distribution of any nonzero Gaussian state. -/
theorem wignerFunction_gaussian_re_pos {ħ α : ℝ} (hħ : 0 < ħ) (hα : 0 < α) (μ β p x : ℝ)
    {c : ℂ} (hc : c ≠ 0) :
    0 < (wignerFunction ħ
      (fun y ↦ c * Complex.exp (-((α : ℂ) * ((y - μ : ℝ) : ℂ) ^ 2) +
        Complex.I * (β : ℂ) * (y : ℂ))) p x).re := by
  rw [wignerFunction_gaussian hħ hα μ β p x c, Complex.ofReal_re]
  have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hc)
  positivity

/-- The `L²`-normalized unit-scale Gaussian ground-state wavefunction
`ψ₀(y) = π^(-1/4) exp(-y² / 2)`. -/
def gaussianGroundState (y : ℝ) : ℂ :=
  ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2)

/-- Unfolding formula for `gaussianGroundState`. -/
theorem gaussianGroundState_def (y : ℝ) :
    gaussianGroundState y =
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2) := by
  rfl

/-- `gaussianGroundState` belongs to `L²(ℝ)`. -/
theorem memLp_gaussianGroundState : MemLp gaussianGroundState 2 volume := by
  have h12 : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  let ψs : 𝓢(ℝ, ℂ) :=
    (Real.pi ^ (-(1 / 4 : ℝ))) • SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) h12
  have heq : (⇑ψs : ℝ → ℂ) = gaussianGroundState := by
    ext y
    simp only [ψs, smul_apply, SchwartzMap.gaussian_apply, Complex.real_smul, Real.norm_eq_abs,
      ← Complex.ofReal_pow, sq_abs, gaussianGroundState_def]
  rw [← heq]
  exact ψs.memLp 2 volume

/-- `gaussianGroundState` is `L²`-normalized: `∫ y, ‖gaussianGroundState y‖ ^ 2 = 1`. -/
theorem integral_norm_sq_gaussianGroundState :
    ∫ y : ℝ, ‖gaussianGroundState y‖ ^ 2 = 1 := by
  have hpt (y : ℝ) : ‖gaussianGroundState y‖ ^ 2 =
      Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 : ℝ) * ‖y‖ ^ 2) := by
    rw [gaussianGroundState_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Complex.norm_exp]
    have hre : (-(1 / 2 : ℂ) * (y : ℂ) ^ 2).re = -(1 / 2 : ℝ) * y ^ 2 := by
      have harg : -(1 / 2 : ℂ) * (y : ℂ) ^ 2 = ((-(1 / 2) * y ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.ofReal_re]
    rw [hre, ← Real.exp_nat_mul, ← Real.rpow_natCast (Real.pi ^ (-(1 / 4 : ℝ))) 2,
      ← Real.rpow_mul Real.pi_pos.le, Real.norm_eq_abs, sq_abs]
    congr 1 <;> ring_nf
  simp_rw [hpt, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) (b := 1) one_pos,
    Module.finrank_self, Nat.cast_one, div_one, ← Real.rpow_add Real.pi_pos]
  norm_num

/-- Exact Wigner distribution of `gaussianGroundState` at `ħ = 1`:
`W(p, x) = π⁻¹ exp(-(x² + p²))`. -/
theorem wignerFunction_gaussianGroundState (p x : ℝ) :
    wignerFunction 1 gaussianGroundState p x =
      ((Real.pi⁻¹ * Real.exp (-(x ^ 2 + p ^ 2)) : ℝ) : ℂ) := by
  have heq : gaussianGroundState =
      fun y : ℝ ↦ ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(((1 / 2 : ℝ) : ℂ) * ((y - 0 : ℝ) : ℂ) ^ 2) +
          Complex.I * ((0 : ℝ) : ℂ) * (y : ℂ)) := by
    ext y; rw [gaussianGroundState_def]; simp
  rw [heq, wignerFunction_gaussian one_pos (by norm_num : (0 : ℝ) < 1 / 2) 0 0 p x]
  congr 1
  have hc_norm : ‖((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)‖ ^ 2 = Real.pi ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hsqrt : Real.sqrt (2 * Real.pi * (1 / 2)) = Real.pi ^ (1 / 2 : ℝ) := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sqrt_eq_rpow]
  rw [hc_norm, hsqrt, mul_one, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le,
    ← Real.rpow_add Real.pi_pos]
  congr 1
  · norm_num; exact Real.rpow_neg_one Real.pi
  · ring_nf

/-- Non-vacuity witness: at `ħ = 1`, `gaussianGroundState` satisfies strict positivity
`0 < (W(p, x)).re` and the uniform bound `‖W(p, x)‖ ≤ (π * 1)⁻¹`. -/
theorem wignerFunction_gaussianGroundState_pos_and_le (p x : ℝ) :
    0 < (wignerFunction 1 gaussianGroundState p x).re ∧
      ‖wignerFunction 1 gaussianGroundState p x‖ ≤ (Real.pi * 1)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [wignerFunction_gaussianGroundState, Complex.ofReal_re]; positivity
  · exact norm_wignerFunction_le_of_norm_sq_eq_one one_pos memLp_gaussianGroundState
      integral_norm_sq_gaussianGroundState p x

end Papers.arxiv_2302_12673

end
