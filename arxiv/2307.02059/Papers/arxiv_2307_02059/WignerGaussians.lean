module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v4),
   https://arxiv.org/abs/2307.02059v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.Wigner

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Spread States, Vacuum State, and Non-Gaussian Mixtures

Exact Wigner representation and normalization of displaced Gaussian spread states, coherent-state
mixtures, and the harmonic-oscillator vacuum state for `arXiv:2307.02059v4`:

* Normalized Gaussian wavepacket `gaussianSpreadVec σ` (`main.tex:133–134`, Eq. `(11)`) and
  displaced Gaussian density state `gaussianSpreadState β σ` (`main.tex:131–135`).
* Exact Gaussian Wigner function `wignerOp_gaussianSpreadState` (`main.tex:137–140`,
  Eqs. `(12)–(13)`) computed directly from Eq. `(7)` (`main.tex:113`) via Fourier Gaussian
  integration, plus phase-space Wigner normalization `integral_wignerOp_gaussianSpreadState`
  (`main.tex:115`).
* Exact identification of `|0⟩` with `gaussianSpreadVec (1 / √2)` and exact vacuum Wigner
  formula `wignerOp_hermiteZeroState` (identifying `σ₀ = 1 / √2` in Eq. `(82)`, `main.tex:600`),
  together with `integral_wignerOp_hermiteZeroState`.
* Finite convex mixtures of displaced Gaussian states (`isDensityState_gaussianMixture`,
  `wignerOp_gaussianMixture`, and `integral_wignerOp_gaussianMixture`, `main.tex:127–140`,
  Eqs. `(10)–(13)`).

## Main declarations

* `Papers.arxiv_2307_02059.gaussianSpreadFun`, `gaussianSpreadVec`, `gaussianSpreadState`
* `Papers.arxiv_2307_02059.wignerOp_gaussianSpreadState`,
  `Papers.arxiv_2307_02059.integral_wignerOp_gaussianSpreadState`
* `Papers.arxiv_2307_02059.hermiteFunctionLp_zero_eq_gaussianSpreadVec`,
  `Papers.arxiv_2307_02059.wignerOp_hermiteZeroState`,
  `Papers.arxiv_2307_02059.integral_wignerOp_hermiteZeroState`
* `Papers.arxiv_2307_02059.isDensityState_gaussianMixture`, `wignerOp_gaussianMixture`,
  `Papers.arxiv_2307_02059.integral_wignerOp_gaussianMixture`

## Source correspondence

* `sec:frame` (Eqs. `(10)–(13)`, `main.tex:115, 127–140`): `gaussianSpreadFun`,
  `gaussianSpreadVec`, `gaussianSpreadState`, `wignerOp_gaussianSpreadState`,
  `integral_wignerOp_gaussianSpreadState`, `wignerOp_gaussianMixture`,
  `integral_wignerOp_gaussianMixture`.
* `sec:numerical` (Eq. `(82)`, `main.tex:600`): `hermiteFunctionLp_zero_eq_gaussianSpreadVec`,
  `wignerOp_hermiteZeroState` (fixing the ground-state parameter `σ₀ = 1 / √2`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap TauCeti
open Compat
open scoped ENNReal InnerProductSpace Real

/-! ### Gaussian spread wavepackets (`main.tex:131–135`, Eq. `(11)`) -/

/-- Real Gaussian wavepacket profile `ψ_σ(x) = (e^{-x² / σ²} / (2π σ²))^{1/4}`
(`main.tex:134`, Eq. `(11)`). -/
def gaussianSpreadFun (σ x : ℝ) : ℂ :=
  (((Real.exp (-(x ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2)) ^ (1 / 4 : ℝ) : ℝ) : ℂ)

private lemma gaussianSpreadFun_sq_norm {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ‖gaussianSpreadFun σ x‖ ^ 2 =
      Real.sqrt (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by
  rw [gaussianSpreadFun, Complex.norm_real]
  have hpos : 0 ≤ Real.exp (-(x ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2) := by positivity
  have hpow :
      ((Real.exp (-(x ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2)) ^ (1 / 4 : ℝ)) ^ 2 =
        Real.sqrt (Real.exp (-(x ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos _), hpow, Real.sqrt_div (Real.exp_pos _).le,
    div_eq_mul_inv, ← Real.sqrt_inv, mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

private lemma gaussianSpreadFun_memLp_two {σ : ℝ} (hσ : 0 < σ) :
    MemLp (gaussianSpreadFun σ) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (gaussianSpreadFun σ) volume := by
    refine Measurable.aestronglyMeasurable ?_
    unfold gaussianSpreadFun
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have heq : (fun x : ℝ ↦ ‖gaussianSpreadFun σ x‖ ^ 2) =
      fun x : ℝ ↦ Real.sqrt (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) :=
    funext (gaussianSpreadFun_sq_norm hσ)
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- Normalized Gaussian wavepacket `|ψ_σ⟩ ∈ CVHilbert` with spread parameter `σ > 0`
(`main.tex:133–134`, Eq. `(11)`). -/
def gaussianSpreadVec (σ : ℝ) (hσ : 0 < σ) : CVHilbert :=
  (gaussianSpreadFun_memLp_two hσ).toLp (gaussianSpreadFun σ)

theorem coeFn_gaussianSpreadVec {σ : ℝ} (hσ : 0 < σ) :
    (⇑(gaussianSpreadVec σ hσ) : ℝ → ℂ) =ᵐ[volume] gaussianSpreadFun σ :=
  (gaussianSpreadFun_memLp_two hσ).coeFn_toLp

theorem norm_gaussianSpreadVec {σ : ℝ} (hσ : 0 < σ) : ‖gaussianSpreadVec σ hσ‖ = 1 := by
  have hsq : ‖gaussianSpreadVec σ hσ‖ ^ 2 = 1 := by
    have hre : ‖gaussianSpreadVec σ hσ‖ ^ 2 =
        Complex.reCLM ⟪gaussianSpreadVec σ hσ, gaussianSpreadVec σ hσ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [hre, L2.inner_def,
      ← Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (gaussianSpreadVec σ hσ) (gaussianSpreadVec σ hσ))]
    have hint : (∫ x : ℝ, Complex.reCLM ⟪(gaussianSpreadVec σ hσ : ℝ → ℂ) x,
          (gaussianSpreadVec σ hσ : ℝ → ℂ) x⟫_ℂ) =
        ∫ x : ℝ, Real.sqrt (2 * Real.pi * σ ^ 2)⁻¹ *
          Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_gaussianSpreadVec hσ] with x hx
      rw [hx, RCLike.inner_apply, Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, gaussianSpreadFun_sq_norm hσ x]
    rw [hint, integral_const_mul, integral_gaussian (1 / (2 * σ ^ 2))]
    have hdiv : Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 := by field_simp
    rw [hdiv, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne']
  nlinarith [norm_nonneg (gaussianSpreadVec σ hσ)]

/-- Displaced Gaussian density state `ρ_{β, σ} = D̂(β) |ψ_σ⟩⟨ψ_σ| D̂(β)†` (Sec. 2.3,
`main.tex:131–135`, Eq. `(11)`). -/
def gaussianSpreadState (β : ℂ) {σ : ℝ} (hσ : 0 < σ) : TraceClassEnd CVHilbert :=
  displaceChannel β (traceClassRankOne (gaussianSpreadVec σ hσ) (gaussianSpreadVec σ hσ))

theorem gaussianSpreadState_def (β : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianSpreadState β hσ =
      displaceChannel β (traceClassRankOne (gaussianSpreadVec σ hσ) (gaussianSpreadVec σ hσ)) :=
  gaussianSpreadState.eq_1 β hσ

theorem isDensityState_gaussianSpreadState (β : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    IsDensityState (gaussianSpreadState β hσ) := by
  rw [gaussianSpreadState_def, displaceChannel_def, unitaryConjOfEquiv_traceClassRankOne]
  refine TauCeti.isDensityState_traceClassRankOne ?_
  rw [(displaceOp β).norm_map, norm_gaussianSpreadVec hσ]

/-! ### Exact Wigner function of displaced Gaussian states and vacuum
(`main.tex:115, 137–140, 600`, Eqs. `(12)–(13)`, Eq. `(82)`) -/

theorem wignerOp_gaussianSpreadState_zero {σ : ℝ} (hσ : 0 < σ) (x p : ℝ) :
    wignerOp (gaussianSpreadState 0 hσ) x p =
      ((Real.pi : ℂ)⁻¹) *
        Complex.exp (-(((x ^ 2 / (2 * σ ^ 2) + 2 * σ ^ 2 * p ^ 2 : ℝ) : ℂ))) := by
  rw [gaussianSpreadState_def, displaceChannel_zero, ContinuousLinearMap.id_apply,
    wignerOp_traceClassRankOne]
  have hqp2 : QuasiMeasurePreserving (fun y : ℝ ↦ x + y / 2) volume volume := by
    have hs :=
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (by norm_num : (2⁻¹ : ℝ) ≠ 0)
    have hcomp : (fun y : ℝ ↦ x + y / 2) = (fun u ↦ x + u) ∘ (fun y ↦ (2⁻¹ : ℝ) • y) := by
      funext y; simp [div_eq_mul_inv, mul_comm]
    rw [hcomp]
    exact (measurePreserving_add_left (volume : Measure ℝ) x).quasiMeasurePreserving.comp hs
  have hqp3 : QuasiMeasurePreserving (fun y : ℝ ↦ x - y / 2) volume volume := by
    have hs := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (by norm_num : (-(2⁻¹ : ℝ)) ≠ 0)
    have hcomp : (fun y : ℝ ↦ x - y / 2) = (fun u ↦ x + u) ∘ (fun y ↦ (-(2⁻¹ : ℝ)) • y) := by
      funext y; simp [sub_eq_add_neg, div_eq_mul_inv]; ring
    rw [hcomp]
    exact (measurePreserving_add_left (volume : Measure ℝ) x).quasiMeasurePreserving.comp hs
  have hC : (∫ y : ℝ, Complex.exp (-Complex.I * ((p * y : ℝ) : ℂ)) *
        (gaussianSpreadVec σ hσ : ℝ → ℂ) (x + y / 2) *
        star ((gaussianSpreadVec σ hσ : ℝ → ℂ) (x - y / 2))) =
      ∫ y : ℝ,
        ((Real.sqrt (2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-((x ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-p : ℂ)) * (y : ℂ)) *
            Complex.exp (-((((8 * σ ^ 2)⁻¹ : ℝ) : ℂ)) * (y : ℂ) ^ 2)) := by
    refine integral_congr_ae ?_
    filter_upwards [hqp2.ae_eq_comp (coeFn_gaussianSpreadVec hσ),
      hqp3.ae_eq_comp (coeFn_gaussianSpreadVec hσ)] with y hy1 hy2
    simp only [Function.comp_apply] at hy1 hy2
    rw [hy1, hy2, gaussianSpreadFun, gaussianSpreadFun]
    have hstar :
        star (((Real.exp (-((x - y / 2) ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2)) ^
            (1 / 4 : ℝ) : ℝ) : ℂ) =
          (((Real.exp (-((x - y / 2) ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2)) ^
            (1 / 4 : ℝ) : ℝ) : ℂ) := by
      simp
    rw [hstar, mul_assoc, ← Complex.ofReal_mul]
    have ha : 0 ≤ Real.exp (-((x + y / 2) ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2) := by positivity
    have hb : 0 ≤ Real.exp (-((x - y / 2) ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2) := by positivity
    have hpow :
        (Real.exp (-((x + y / 2) ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2)) ^ (1 / 4 : ℝ) *
          (Real.exp (-((x - y / 2) ^ 2 / σ ^ 2)) / (2 * Real.pi * σ ^ 2)) ^ (1 / 4 : ℝ) =
          Real.sqrt (2 * Real.pi * σ ^ 2)⁻¹ *
            Real.exp (-(x ^ 2 / (2 * σ ^ 2))) * Real.exp (-(y ^ 2 * (8 * σ ^ 2)⁻¹)) := by
      rw [← Real.mul_rpow ha hb, div_mul_div_comm, ← Real.exp_add, ← sq,
        Real.div_rpow (by positivity) (by positivity)]
      have hexp : (-((x + y / 2) ^ 2 / σ ^ 2) + -((x - y / 2) ^ 2 / σ ^ 2)) * (1 / 4 : ℝ) =
          -(x ^ 2 / (2 * σ ^ 2)) + -(y ^ 2 * (8 * σ ^ 2)⁻¹) := by
        field_simp [hσ.ne']
        ring
      rw [← Real.exp_mul, hexp, Real.exp_add]
      have hden : ((2 * Real.pi * σ ^ 2) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) =
          Real.sqrt (2 * Real.pi * σ ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
      rw [hden, div_eq_inv_mul, Real.sqrt_inv]
      ring
    have hex1 : Complex.exp (-Complex.I * ((p : ℂ) * (y : ℂ))) =
        Complex.exp (Complex.I * ((-p : ℂ)) * (y : ℂ)) := by
      congr 1; ring
    have hex2 : Complex.exp (-(((y ^ 2 : ℝ) : ℂ) * (((8 * σ ^ 2)⁻¹ : ℝ) : ℂ))) =
        Complex.exp (-((((8 * σ ^ 2)⁻¹ : ℝ) : ℂ)) * (y : ℂ) ^ 2) := by
      congr 1; push_cast; ring
    simp only [hpow, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hex1, hex2]
    ring
  rw [hC, integral_const_mul]
  have hb_re : 0 < ((((8 * σ ^ 2)⁻¹ : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]
    positivity
  rw [fourierIntegral_gaussian hb_re (-(p : ℂ))]
  have hpi_div : ((Real.pi : ℂ) / ((((8 * σ ^ 2)⁻¹ : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      (((2 * Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ)) := by
    have h1 : ((Real.pi : ℂ) / ((((8 * σ ^ 2)⁻¹ : ℝ) : ℂ))) =
        (((4 * (2 * Real.pi * σ ^ 2) : ℝ) : ℂ)) := by
      push_cast; field_simp [hσ.ne']; ring
    have hrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), hrt4]
  rw [hpi_div]
  have hsq_cancel :
      (Real.sqrt (2 * Real.pi * σ ^ 2)⁻¹ : ℂ) * (2 * Real.sqrt (2 * Real.pi * σ ^ 2) : ℂ) = 2 := by
    norm_cast
    rw [mul_left_comm, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne',
      mul_one]
  have hexp_comb :
      Complex.exp (-((x ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ)) *
        Complex.exp (-(-(p : ℂ)) ^ 2 / (4 * ((((8 * σ ^ 2)⁻¹ : ℝ) : ℂ)))) =
        Complex.exp (-(((x ^ 2 / (2 * σ ^ 2) + 2 * σ ^ 2 * p ^ 2 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hσ.ne']
    ring
  calc
    ((2 * Real.pi : ℂ)⁻¹) *
        (((Real.sqrt (2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-((x ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ)) *
          (((2 * Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) *
            Complex.exp (-(-(p : ℂ)) ^ 2 / (4 * ((((8 * σ ^ 2)⁻¹ : ℝ) : ℂ))))))
      = ((2 * Real.pi : ℂ)⁻¹) *
          (((Real.sqrt (2 * Real.pi * σ ^ 2)⁻¹ : ℂ) *
              (2 * Real.sqrt (2 * Real.pi * σ ^ 2) : ℂ)) *
            (Complex.exp (-((x ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ)) *
              Complex.exp (-(-(p : ℂ)) ^ 2 / (4 * ((((8 * σ ^ 2)⁻¹ : ℝ) : ℂ)))))) := by
        push_cast; ring
    _ = ((2 * Real.pi : ℂ)⁻¹) *
          (2 * Complex.exp (-(((x ^ 2 / (2 * σ ^ 2) + 2 * σ ^ 2 * p ^ 2 : ℝ) : ℂ)))) := by
        rw [hsq_cancel, hexp_comb]
    _ = ((Real.pi : ℂ)⁻¹) *
          Complex.exp (-(((x ^ 2 / (2 * σ ^ 2) + 2 * σ ^ 2 * p ^ 2 : ℝ) : ℂ))) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi]

/-- Exact Wigner function of any displaced Gaussian spread state `ρ_{phaseCoord x₀ p₀, σ}`
(Sec. 2.3, `main.tex:137–140`, Eqs. `(12)–(13)`). -/
theorem wignerOp_gaussianSpreadState (x₀ p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x p : ℝ) :
    wignerOp (gaussianSpreadState (phaseCoord x₀ p₀) hσ) x p =
      ((Real.pi : ℂ)⁻¹) *
        Complex.exp
          (-((((x - x₀) ^ 2 / (2 * σ ^ 2) + 2 * σ ^ 2 * (p - p₀) ^ 2 : ℝ) : ℂ))) := by
  have hst : gaussianSpreadState (phaseCoord x₀ p₀) hσ =
      displaceChannel (phaseCoord x₀ p₀) (gaussianSpreadState 0 hσ) := by
    simp only [gaussianSpreadState_def, displaceChannel_zero, ContinuousLinearMap.id_apply]
  rw [hst, wignerOp_displaceChannel, wignerOp_gaussianSpreadState_zero hσ]

/-- Integrability of the Wigner function of any displaced Gaussian spread state
`gaussianSpreadState β hσ` over phase space `ℝ × ℝ`. -/
theorem integrable_wignerOp_gaussianSpreadState (β : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun q : ℝ × ℝ ↦ wignerOp (gaussianSpreadState β hσ) q.1 q.2)
      (volume : Measure (ℝ × ℝ)) := by
  let x₀ : ℝ := Real.sqrt 2 * β.re
  let p₀ : ℝ := Real.sqrt 2 * β.im
  have hβ : β = phaseCoord x₀ p₀ := by
    apply Complex.ext <;> [rw [phaseCoord_re]; rw [phaseCoord_im]] <;>
      exact (mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne').symm
  have hsplit : (fun q : ℝ × ℝ ↦ wignerOp (gaussianSpreadState β hσ) q.1 q.2) =
      fun q : ℝ × ℝ ↦
        ((Real.pi : ℂ)⁻¹ *
          ((Real.exp (-(1 / (2 * σ ^ 2)) * (q.1 - x₀) ^ 2) : ℝ) : ℂ)) *
          ((Real.exp (-(2 * σ ^ 2) * (q.2 - p₀) ^ 2) : ℝ) : ℂ) := by
    funext q
    rw [hβ, wignerOp_gaussianSpreadState, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have hexp :
        -((q.1 - x₀) ^ 2 / (2 * σ ^ 2) + 2 * σ ^ 2 * (q.2 - p₀) ^ 2) =
          -(1 / (2 * σ ^ 2)) * (q.1 - x₀) ^ 2 + -(2 * σ ^ 2) * (q.2 - p₀) ^ 2 := by ring
    rw [hexp, Real.exp_add, Complex.ofReal_mul, mul_assoc]
  have hx : Integrable (fun x : ℝ ↦
      (Real.pi : ℂ)⁻¹ * ((Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2) : ℝ) : ℂ))
      (volume : Measure ℝ) :=
    (Complex.ofRealCLM.integrable_comp
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ ^ 2))).comp_sub_right
        x₀)).const_mul _
  have hp : Integrable (fun p : ℝ ↦ ((Real.exp (-(2 * σ ^ 2) * (p - p₀) ^ 2) : ℝ) : ℂ))
      (volume : Measure ℝ) :=
    Complex.ofRealCLM.integrable_comp
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * σ ^ 2)).comp_sub_right p₀)
  rw [hsplit, Measure.volume_eq_prod ℝ ℝ]
  exact hx.mul_prod hp

/-- Wigner normalization for any displaced Gaussian spread state (`main.tex:115`):
`∫_{ℝ²} W_{ρ_{β, σ}}(x, p) dx dp = 1`. -/
theorem integral_wignerOp_gaussianSpreadState (β : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ q : ℝ × ℝ, wignerOp (gaussianSpreadState β hσ) q.1 q.2 = 1 := by
  let x₀ : ℝ := Real.sqrt 2 * β.re
  let p₀ : ℝ := Real.sqrt 2 * β.im
  have hβ : β = phaseCoord x₀ p₀ := by
    apply Complex.ext <;> [rw [phaseCoord_re]; rw [phaseCoord_im]] <;>
      exact (mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne').symm
  let fx : ℝ → ℂ := fun x ↦
    (Real.pi : ℂ)⁻¹ * ((Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2) : ℝ) : ℂ)
  let gp : ℝ → ℂ := fun p ↦ ((Real.exp (-(2 * σ ^ 2) * (p - p₀) ^ 2) : ℝ) : ℂ)
  have hsplit : (fun q : ℝ × ℝ ↦ wignerOp (gaussianSpreadState β hσ) q.1 q.2) =
      fun q : ℝ × ℝ ↦ fx q.1 * gp q.2 := by
    funext q
    dsimp only [fx, gp]
    rw [hβ, wignerOp_gaussianSpreadState, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have hexp :
        -((q.1 - x₀) ^ 2 / (2 * σ ^ 2) + 2 * σ ^ 2 * (q.2 - p₀) ^ 2) =
          -(1 / (2 * σ ^ 2)) * (q.1 - x₀) ^ 2 + -(2 * σ ^ 2) * (q.2 - p₀) ^ 2 := by ring
    rw [hexp, Real.exp_add, Complex.ofReal_mul, mul_assoc]
  rw [hsplit, Measure.volume_eq_prod ℝ ℝ,
    integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) fx gp]
  have hx : ∫ x : ℝ, fx x =
      (Real.pi : ℂ)⁻¹ * ((Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) : ℝ) : ℂ) := by
    dsimp only [fx]
    have hof : (∫ x : ℝ, ((Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2) : ℝ) : ℂ)) =
        ((∫ x : ℝ, Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2) : ℝ) : ℂ) := integral_ofReal
    rw [integral_const_mul, hof,
      integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) x₀,
      integral_gaussian]
  have hp : ∫ p : ℝ, gp p = ((Real.sqrt (Real.pi / (2 * σ ^ 2)) : ℝ) : ℂ) := by
    dsimp only [gp]
    have hof : (∫ p : ℝ, ((Real.exp (-(2 * σ ^ 2) * (p - p₀) ^ 2) : ℝ) : ℂ)) =
        ((∫ p : ℝ, Real.exp (-(2 * σ ^ 2) * (p - p₀) ^ 2) : ℝ) : ℂ) := integral_ofReal
    rw [hof,
      integral_sub_right_eq_self (fun p : ℝ ↦ Real.exp (-(2 * σ ^ 2) * p ^ 2)) p₀,
      integral_gaussian]
  rw [hx, hp, mul_assoc, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (div_pos Real.pi_pos (by positivity)).le]
  have hpi2 : Real.pi / (1 / (2 * σ ^ 2)) * (Real.pi / (2 * σ ^ 2)) = Real.pi ^ 2 := by
    field_simp [hσ.ne']
  rw [hpi2, Real.sqrt_sq Real.pi_pos.le,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-- The harmonic oscillator ground state `|0⟩` equals `gaussianSpreadVec (1 / √2)`. -/
theorem hermiteFunctionLp_zero_eq_gaussianSpreadVec :
    TauCeti.hermiteFunctionLp ℂ 0 = gaussianSpreadVec (1 / Real.sqrt 2) (by positivity) := by
  apply Lp.ext
  filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) 0,
    coeFn_gaussianSpreadVec (by positivity : 0 < 1 / Real.sqrt 2)] with t h1 h2
  simp only [RCLike.algebraMap_eq_ofReal] at h1
  rw [h1, h2, TauCeti.hermiteFunction_zero, gaussianSpreadFun]
  congr 1
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  rw [hsq]
  have hdiv1 : -(t ^ 2 / (1 / 2 : ℝ)) = -(2 * t ^ 2) := by ring
  have hden1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [hdiv1, hden1]
  change Real.exp (-(t ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) =
    (Real.exp (-(2 * t ^ 2)) / Real.pi) ^ (1 / 4 : ℝ)
  rw [Real.div_rpow (Real.exp_pos _).le Real.pi_pos.le,
    ← Real.exp_mul, show -(2 * t ^ 2) * (1 / 4 : ℝ) = -(t ^ 2 / 2) by ring]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
  norm_num

/-- `|0⟩⟨0|` is `gaussianSpreadState 0` at `σ₀ = 1 / √2`. -/
theorem hermiteZeroState_eq_gaussianSpreadState :
    traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0) =
      gaussianSpreadState 0 (by positivity : 0 < 1 / Real.sqrt 2) := by
  rw [gaussianSpreadState_def, displaceChannel_zero, ContinuousLinearMap.id_apply,
    hermiteFunctionLp_zero_eq_gaussianSpreadVec]

/-- Exact vacuum Wigner function (Sec. 5, Eq. `(82)`, `main.tex:600` at `σ₀ = 1 / √2`):
`W_{|0⟩⟨0|}(x, p) = π⁻¹ exp(-(x² + p²))`. -/
theorem wignerOp_hermiteZeroState (x p : ℝ) :
    wignerOp (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0)
        (TauCeti.hermiteFunctionLp ℂ 0)) x p =
      ((Real.pi : ℂ)⁻¹) * Complex.exp (-((x ^ 2 + p ^ 2 : ℝ) : ℂ)) := by
  rw [hermiteZeroState_eq_gaussianSpreadState, wignerOp_gaussianSpreadState_zero]
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hexp :
      x ^ 2 / (2 * (1 / Real.sqrt 2) ^ 2) + 2 * (1 / Real.sqrt 2) ^ 2 * p ^ 2 =
        x ^ 2 + p ^ 2 := by
    rw [hsq]; ring
  rw [hexp]

/-- Vacuum Wigner normalization (`main.tex:115`): `∫_{ℝ²} W_{|0⟩⟨0|}(x, p) dx dp = 1`. -/
theorem integral_wignerOp_hermiteZeroState :
    ∫ q : ℝ × ℝ, wignerOp (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0)
        (TauCeti.hermiteFunctionLp ℂ 0)) q.1 q.2 = 1 := by
  simpa only [hermiteZeroState_eq_gaussianSpreadState] using
    integral_wignerOp_gaussianSpreadState 0 (by positivity : 0 < 1 / Real.sqrt 2)

/-- Convex mixtures of displaced Gaussian spread states are valid density operators
(Sec. 2.3, `main.tex:127–135`, Eq. `(10)`). -/
theorem isDensityState_gaussianMixture {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (β : ι → ℂ) (σ : ι → ℝ) (hσ : ∀ r, 0 < σ r)
    (hp_nonneg : ∀ r, 0 ≤ p r) (hp_sum : ∑ r : ι, p r = 1) :
    IsDensityState (∑ r : ι, (p r : ℂ) • gaussianSpreadState (β r) (hσ r)) := by
  classical
  rw [TauCeti.isDensityState_iff]
  refine ⟨?_, ?_⟩
  · induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp [TauCeti.isTraceClassPositive_iff, ContinuousLinearMap.isPositive_zero]
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr]
      have hterm : IsTraceClassPositive ((p r : ℂ) • gaussianSpreadState (β r) (hσ r)) := by
        have hpos := (TauCeti.isDensityState_iff.1
          (isDensityState_gaussianSpreadState (β r) (hσ r))).1
        rw [TauCeti.isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex] at hpos ⊢
        intro ψ
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
          inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
        obtain ⟨hre, hnn⟩ := hpos ψ
        simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hre hnn ⊢
        refine ⟨?_, mul_nonneg (hp_nonneg r) hnn⟩
        rw [Complex.ofReal_mul, hre]
      exact hterm.add ih
  · simp only [map_sum, map_smul, smul_eq_mul]
    have htr : ∀ r, traceClassTraceCLM ℂ CVHilbert (gaussianSpreadState (β r) (hσ r)) = 1 :=
      fun r ↦ (TauCeti.isDensityState_iff.1
        (isDensityState_gaussianSpreadState (β r) (hσ r))).2
    simp_rw [htr, mul_one, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]

/-- Exact Wigner function of a finite Gaussian-state mixture
(Sec. 2.3, `main.tex:137–140`, Eqs. `(12)–(13)`). -/
theorem wignerOp_gaussianMixture {ι : Type*} [Fintype ι]
    (prob : ι → ℝ) (θ η σ : ι → ℝ) (hσ : ∀ r, 0 < σ r) (x p : ℝ) :
    wignerOp (∑ r : ι, (prob r : ℂ) • gaussianSpreadState (phaseCoord (θ r) (η r)) (hσ r)) x p =
      ∑ r : ι, (prob r : ℂ) * ((Real.pi : ℂ)⁻¹ *
        Complex.exp (-(((x - θ r) ^ 2 / (2 * (σ r) ^ 2) +
          2 * (σ r) ^ 2 * (p - η r) ^ 2 : ℝ) : ℂ))) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, wignerOp_add, wignerOp_smul,
      wignerOp_gaussianSpreadState, ih]

/-- Integrability of the Wigner function of any finite mixture of Gaussian spread states. -/
theorem integrable_wignerOp_gaussianMixture {ι : Type*} [Fintype ι]
    (prob : ι → ℝ) (β : ι → ℂ) (σ : ι → ℝ) (hσ : ∀ r, 0 < σ r) :
    Integrable
      (fun q : ℝ × ℝ ↦
        wignerOp (∑ r : ι, (prob r : ℂ) • gaussianSpreadState (β r) (hσ r)) q.1 q.2)
      (volume : Measure (ℝ × ℝ)) := by
  classical
  have hsum : (fun q : ℝ × ℝ ↦
        wignerOp (∑ r : ι, (prob r : ℂ) • gaussianSpreadState (β r) (hσ r)) q.1 q.2) =
      fun q : ℝ × ℝ ↦
        ∑ r : ι, (prob r : ℂ) * wignerOp (gaussianSpreadState (β r) (hσ r)) q.1 q.2 := by
    funext q
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, wignerOp_add, wignerOp_smul, ih]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    (integrable_wignerOp_gaussianSpreadState (β r) (hσ r)).const_mul (prob r : ℂ)

/-- Wigner normalization for finite Gaussian-state mixtures (`main.tex:115, 127–140`):
`∫_{ℝ²} W_ρ(x, p) dx dp = 1` whenever `∑ r, prob r = 1`. -/
theorem integral_wignerOp_gaussianMixture {ι : Type*} [Fintype ι]
    (prob : ι → ℝ) (β : ι → ℂ) (σ : ι → ℝ) (hσ : ∀ r, 0 < σ r)
    (hprob_sum : ∑ r : ι, prob r = 1) :
    ∫ q : ℝ × ℝ,
        wignerOp (∑ r : ι, (prob r : ℂ) • gaussianSpreadState (β r) (hσ r)) q.1 q.2 =
      1 := by
  classical
  have hsum : (fun q : ℝ × ℝ ↦
        wignerOp (∑ r : ι, (prob r : ℂ) • gaussianSpreadState (β r) (hσ r)) q.1 q.2) =
      fun q : ℝ × ℝ ↦
        ∑ r : ι, (prob r : ℂ) * wignerOp (gaussianSpreadState (β r) (hσ r)) q.1 q.2 := by
    funext q
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, wignerOp_add, wignerOp_smul, ih]
  rw [hsum, integral_finsetSum Finset.univ fun r _ ↦
    (integrable_wignerOp_gaussianSpreadState (β r) (hσ r)).const_mul (prob r : ℂ)]
  simp_rw [integral_const_mul, integral_wignerOp_gaussianSpreadState, mul_one,
    ← Complex.ofReal_sum, hprob_sum, Complex.ofReal_one]

end Papers.arxiv_2307_02059
