module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2305_00497.AppendixR1

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Asymptotic Radiation `R₂(x, t)` via Weak Dirac-Delta Limit and Wave Packets (Appendix A.2)

This module formalizes Appendix A.2 Part 1 (`\label{AppendixA}`, Eqs. `(A.16)–(A.29)`) of
S. Navarro-Obregón, L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach
of the $\phi^4$ model* (`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- Half-sum and half-difference frequencies `omegaPlus` and `omegaMinus` `(A.18)` together with
  exact algebraic rearrangements `(A.16)`, `(A.17)`, and `(A.21)` of the `R₂(x, t)` integrand.
- Exact resonant derivatives `deriv omegaMinus (±2√2) = ±1 / √6` and a rigorous proof of the
  Dirichlet-kernel weak Dirac-delta limit `(A.20)` on `SchwartzMap ℝ ℂ`
  combining change of variables, the Riemann–Lebesgue lemma, and the Dirichlet sine integral.
- Wave packet `radPsi` `(A.22)`, `t = 0` reduction to `radR1`, exponential split `(A.24)` (with
  corrected `-` sign and denominator `128`), counterexamples refuting denominator `138` in
  `(A.24)` and `+i` sign in `(A.23)`–`(A.24)`, and Gaussian wave packet `(A.25)` `O(t^{-1/2})`
  decay.
- Dirac-delta evaluation of the resonant term yielding the standing wave `radR2Asymp` `(A.26)`,
  its large-`|x|` reduction `(A.27)` with phase shift `radPhaseShift = arctan(√2)` `(A.28)` at
  both `x → +∞` and `x → -∞`, and outgoing component `asymptoticOutgoingWave` `(A.29)` / `(3.11)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open scoped FourierTransform Topology

/-! ## Section 1: Frequency Variables and Algebraic Rearrangements `(A.16)–(A.18)`, `(A.21)` -/

/-- Half-sum frequency `Ω_q⁺ = (ω_q + 2 ω_s) / 2` from `(A.18)`. -/
noncomputable def omegaPlus (q : ℝ) : ℝ := (omegaRad q + 2 * omegaShape) / 2

theorem omegaPlus_def : omegaPlus = fun q ↦ (omegaRad q + 2 * omegaShape) / 2 := by rfl

@[simp] theorem omegaPlus_apply (q : ℝ) :
    omegaPlus q = (omegaRad q + 2 * omegaShape) / 2 := by rfl

theorem omegaPlus_pos (q : ℝ) : 0 < omegaPlus q := by
  rw [omegaPlus_apply]; linarith [omegaRad_pos q, omegaShape_pos]

theorem omegaPlus_neg (q : ℝ) : omegaPlus (-q) = omegaPlus q := by
  simp only [omegaPlus_apply, omegaRad_neg]

/-- Half-difference frequency `Ω_q⁻ = (ω_q - 2 ω_s) / 2` from `(A.18)`. -/
noncomputable def omegaMinus (q : ℝ) : ℝ := (omegaRad q - 2 * omegaShape) / 2

theorem omegaMinus_def : omegaMinus = fun q ↦ (omegaRad q - 2 * omegaShape) / 2 := by rfl

@[simp] theorem omegaMinus_apply (q : ℝ) :
    omegaMinus q = (omegaRad q - 2 * omegaShape) / 2 := by rfl

theorem omegaMinus_neg (q : ℝ) : omegaMinus (-q) = omegaMinus q := by
  simp only [omegaMinus_apply, omegaRad_neg]

private lemma sqrt2_mul_sqrt6 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private lemma sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private lemma omegaRad_res_pos : omegaRad (2 * Real.sqrt 2) = 2 * omegaShape := by
  rw [omegaRad_apply, omegaShape_def, show (2 * Real.sqrt 2) ^ 2 + 4 = (2 * Real.sqrt 3) ^ 2 by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)], Real.sqrt_sq (by positivity)]

private lemma omegaRad_res_neg : omegaRad (-(2 * Real.sqrt 2)) = 2 * omegaShape := by
  rw [omegaRad_neg, omegaRad_res_pos]

theorem omegaPlus_res_pos : omegaPlus (2 * Real.sqrt 2) = 2 * omegaShape := by
  rw [omegaPlus_apply, omegaRad_res_pos]; ring

theorem omegaPlus_res_neg : omegaPlus (-(2 * Real.sqrt 2)) = 2 * omegaShape := by
  rw [omegaPlus_neg, omegaPlus_res_pos]

theorem omegaMinus_res_pos : omegaMinus (2 * Real.sqrt 2) = 0 := by
  rw [omegaMinus_apply, omegaRad_res_pos]; ring

theorem omegaMinus_res_neg : omegaMinus (-(2 * Real.sqrt 2)) = 0 := by
  rw [omegaMinus_neg, omegaMinus_res_pos]

theorem omegaMinus_eq_zero_iff (q : ℝ) : omegaMinus q = 0 ↔ q ^ 2 = 8 := by
  rw [omegaMinus_apply, div_eq_zero_iff, sub_eq_zero]
  simp only [OfNat.ofNat_ne_zero, or_false]
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [omegaRad_sq, mul_pow, omegaShape_sq] at hsq
    linarith
  · intro h
    rw [omegaRad_apply, h, omegaShape_def,
      show (8 : ℝ) + 4 = (2 * Real.sqrt 3) ^ 2 by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)],
      Real.sqrt_sq (by positivity)]

theorem omegaPlus_mul_omegaMinus (q : ℝ) :
    omegaPlus q * omegaMinus q = (omegaRad q ^ 2 - 4 * omegaShape ^ 2) / 4 := by
  rw [omegaPlus_apply, omegaMinus_apply]; ring

theorem hasDerivAt_omegaMinus (q : ℝ) : HasDerivAt omegaMinus (q / (2 * omegaRad q)) q := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 4) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).add_const 4
  have hsq : HasDerivAt omegaRad (q / omegaRad q) q := by
    have hr := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (by positivity : q ^ 2 + 4 ≠ 0))
    have heq : (fun x : ℝ ↦ (x ^ 2 + 4) ^ (1 / 2 : ℝ)) = omegaRad := by
      ext x; rw [omegaRad_apply, Real.sqrt_eq_rpow]
    rw [heq] at hr
    refine hr.congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← omegaRad_apply]
    field_simp [(omegaRad_pos q).ne']
  rw [omegaMinus_def]
  exact ((hsq.sub_const (2 * omegaShape)).div_const 2).congr_deriv (by ring)

theorem deriv_omegaMinus_pos_res : deriv omegaMinus (2 * Real.sqrt 2) = 1 / Real.sqrt 6 := by
  rw [(hasDerivAt_omegaMinus (2 * Real.sqrt 2)).deriv, omegaRad_res_pos, omegaShape_def]
  field_simp [(by positivity : Real.sqrt 3 ≠ 0), (by positivity : Real.sqrt 6 ≠ 0)]
  linarith [sqrt2_mul_sqrt6]

theorem deriv_omegaMinus_neg_res :
    deriv omegaMinus (-(2 * Real.sqrt 2)) = -(1 / Real.sqrt 6) := by
  rw [(hasDerivAt_omegaMinus (-(2 * Real.sqrt 2))).deriv, omegaRad_res_neg, omegaShape_def]
  field_simp [(by positivity : Real.sqrt 3 ≠ 0), (by positivity : Real.sqrt 6 ≠ 0)]
  linarith [sqrt2_mul_sqrt6]

/-- Resonant derivatives `dΩ_q⁻/dq|_{q = ±2√2} = ±1 / √6` appearing in `(A.20)`. -/
theorem deriv_omegaMinus_res :
    deriv omegaMinus (2 * Real.sqrt 2) = 1 / Real.sqrt 6 ∧
      deriv omegaMinus (-(2 * Real.sqrt 2)) = -(1 / Real.sqrt 6) :=
  ⟨deriv_omegaMinus_pos_res, deriv_omegaMinus_neg_res⟩

/-- Algebraic identity `(A.16)`, valid for all `q, t : ℝ`. -/
theorem radR2_kernel_eq_eqA16 (q t : ℝ) :
    omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) =
      (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
        (Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) + Real.cos (omegaRad q * t) -
          4 * omegaShape ^ 2 * ((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
            (4 * omegaShape ^ 2 - omegaRad q ^ 2))) := by
  by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
  · have hw2 : omegaRad q ^ 2 = 4 * omegaShape ^ 2 := by linarith
    have hw : omegaRad q = 2 * omegaShape := by nlinarith [omegaRad_pos q, omegaShape_pos]
    rw [hres, hw]; ring
  · have hcancel : (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
        (4 * omegaShape ^ 2 * ((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
          (4 * omegaShape ^ 2 - omegaRad q ^ 2))) =
        4 * omegaShape ^ 2 * (Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) := by
      rw [mul_left_comm, mul_div_cancel₀ _ hres]
    rw [mul_sub, hcancel]; ring

private lemma cos_omegaRad_sub_cos_two_omegaShape (q t : ℝ) :
    Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) =
      -2 * Real.sin (omegaPlus q * t) * Real.sin (omegaMinus q * t) := by
  have hsum : omegaPlus q * t + omegaMinus q * t = omegaRad q * t := by
    rw [omegaPlus_apply, omegaMinus_apply]; ring
  have hdiff : omegaPlus q * t - omegaMinus q * t = 2 * omegaShape * t := by
    rw [omegaPlus_apply, omegaMinus_apply]; ring
  rw [← hsum, ← hdiff, Real.cos_add, Real.cos_sub]; ring

/-- Algebraic identity `(A.17)`, valid for all `q, t : ℝ`. -/
theorem radR2_eqA16_eq_eqA17 (q t : ℝ) :
    (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
        (Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) + Real.cos (omegaRad q * t) -
          4 * omegaShape ^ 2 * ((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
            (4 * omegaShape ^ 2 - omegaRad q ^ 2))) =
      (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
        (-2 * Real.sin (omegaPlus q * t) * Real.sin (omegaMinus q * t) +
          Real.cos (omegaRad q * t) -
          8 * omegaShape ^ 2 * Real.sin (omegaPlus q * t) * Real.sin (omegaMinus q * t) /
            (omegaRad q ^ 2 - 4 * omegaShape ^ 2)) := by
  rw [cos_omegaRad_sub_cos_two_omegaShape q t]
  by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
  · rw [hres]; simp
  · have hres' : omegaRad q ^ 2 - 4 * omegaShape ^ 2 ≠ 0 := fun h ↦ hres (by linarith)
    field_simp [hres, hres']; ring

theorem t_mul_sinc_omegaPlus (q t : ℝ) :
    t * Real.sinc (omegaPlus q * t) = Real.sin (omegaPlus q * t) / omegaPlus q := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero (omegaPlus_pos q).ne' ht)]
    field_simp [(omegaPlus_pos q).ne', ht]

/-- Algebraic identity `(A.21)`, valid for all `q, t : ℝ`. -/
theorem radR2_eqA17_eq_eqA21 (q t : ℝ) :
    (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
        (-2 * Real.sin (omegaPlus q * t) * Real.sin (omegaMinus q * t) +
          Real.cos (omegaRad q * t) -
          8 * omegaShape ^ 2 * Real.sin (omegaPlus q * t) * Real.sin (omegaMinus q * t) /
            (omegaRad q ^ 2 - 4 * omegaShape ^ 2)) =
      (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
        (-2 * Real.pi * omegaMinus q * Real.sin (omegaPlus q * t) *
            (Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q)) +
          Real.cos (omegaRad q * t) -
          2 * Real.pi * t * omegaShape ^ 2 * Real.sinc (omegaPlus q * t) *
            (Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q))) := by
  by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
  · rw [hres]; simp
  · have hwm : omegaMinus q ≠ 0 := fun h ↦ by
      rw [omegaMinus_apply, div_eq_zero_iff, sub_eq_zero] at h
      rcases h with hsub | htwo
      · exact hres (by rw [hsub]; ring)
      · norm_num at htwo
    have hres' : omegaRad q ^ 2 - 4 * omegaShape ^ 2 ≠ 0 := fun h ↦ hres (by linarith)
    have hprod : omegaRad q ^ 2 - 4 * omegaShape ^ 2 = 4 * omegaPlus q * omegaMinus q := by
      rw [omegaPlus_apply, omegaMinus_apply]; ring
    have hsinc : 2 * Real.pi * t * omegaShape ^ 2 * Real.sinc (omegaPlus q * t) =
        2 * Real.pi * omegaShape ^ 2 * (Real.sin (omegaPlus q * t) / omegaPlus q) := by
      rw [← t_mul_sinc_omegaPlus q t]; ring
    rw [hsinc, hprod]
    field_simp [Real.pi_ne_zero, hwm, (omegaPlus_pos q).ne']; ring

/-- Combined algebraic rearrangement `(A.16) = (A.21)` of the `R₂(x, t)` time kernel. -/
theorem radR2_kernel_eq_eqA21 (q t : ℝ) :
    omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) =
      (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
        (-2 * Real.pi * omegaMinus q * Real.sin (omegaPlus q * t) *
            (Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q)) +
          Real.cos (omegaRad q * t) -
          2 * Real.pi * t * omegaShape ^ 2 * Real.sinc (omegaPlus q * t) *
            (Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q))) :=
  (radR2_kernel_eq_eqA16 q t).trans
    ((radR2_eqA16_eq_eqA17 q t).trans (radR2_eqA17_eq_eqA21 q t))

/-! ## Section 2: Weak Dirac-Delta Limit `(A.20)` -/

private lemma tendsto_integral_sin_mul_atTop (φ : ℝ → ℂ) (hφ : Integrable φ) :
    Tendsto (fun t : ℝ ↦ ∫ u : ℝ, ((Real.sin (u * t) : ℝ) : ℂ) * φ u) atTop (𝓝 0) := by
  have hrl := Real.tendsto_integral_exp_smul_cocompact φ
  have htop : Tendsto (fun t : ℝ ↦ t / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity : 0 < 2 * Real.pi)).mono_right atTop_le_cocompact
  have hbot : Tendsto (fun t : ℝ ↦ -t / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const (by positivity : 0 < 2 * Real.pi)).mono_right
      (le_sup_left.trans atBot_atTop_le_cocompact)
  have hcomb : Tendsto (fun t : ℝ ↦ ((∫ u : ℝ, 𝐞 (-(u * (-t / (2 * Real.pi)))) • φ u) -
      ∫ u : ℝ, 𝐞 (-(u * (t / (2 * Real.pi)))) • φ u) / (2 * Complex.I)) atTop (𝓝 0) := by
    simpa using (((hrl.comp hbot).sub (hrl.comp htop)).div_const (2 * Complex.I))
  refine hcomb.congr fun t ↦ ?_
  have hi1 : Integrable (fun u : ℝ ↦ 𝐞 (-(u * (-t / (2 * Real.pi)))) • φ u) :=
    ((Real.fourierIntegral_convergent_iff (-t / (2 * Real.pi))).mpr hφ).congr
      (.of_forall fun u ↦ by
        change 𝐞 (-inner ℝ u (-t / (2 * Real.pi))) • φ u = _
        rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have hi2 : Integrable (fun u : ℝ ↦ 𝐞 (-(u * (t / (2 * Real.pi)))) • φ u) :=
    ((Real.fourierIntegral_convergent_iff (t / (2 * Real.pi))).mpr hφ).congr
      (.of_forall fun u ↦ by
        change 𝐞 (-inner ℝ u (t / (2 * Real.pi))) • φ u = _
        rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [← integral_sub hi1 hi2, ← integral_div]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply]
  have he1 : ((2 * Real.pi * -(u * (-t / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I =
      ((u * t : ℝ) : ℂ) * Complex.I := by
    congr 1; field_simp [Real.pi_ne_zero]
  have he2 : ((2 * Real.pi * -(u * (t / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I =
      (-((u * t : ℝ) : ℂ)) * Complex.I := by
    rw [← Complex.ofReal_neg]; congr 1; field_simp [Real.pi_ne_zero]
  rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I (-((u * t : ℝ) : ℂ)),
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  ring

private lemma intervalIntegrable_sin_div (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ Real.sin v / v) volume a b := by
  refine (Real.continuous_sinc.intervalIntegrable a b).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)))] with v hv
  exact Real.sinc_of_ne_zero hv

private lemma tendsto_integral_sin_mul_div_Icc_atTop {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ ∫ u in a..b, Real.sin (u * t) / (Real.pi * u)) atTop (𝓝 1) := by
  have hb_lim : Tendsto (fun t : ℝ ↦ ∫ v in (0 : ℝ)..(b * t), Real.sin v / v)
      atTop (𝓝 (Real.pi / 2)) :=
    TauCeti.Contour.tendsto_integral_sin_div_atTop.comp (tendsto_id.const_mul_atTop hb)
  have ha_lim : Tendsto (fun t : ℝ ↦ ∫ v in (0 : ℝ)..(-a * t), Real.sin v / v)
      atTop (𝓝 (Real.pi / 2)) :=
    TauCeti.Contour.tendsto_integral_sin_div_atTop.comp
      (tendsto_id.const_mul_atTop (neg_pos.mpr ha))
  have hsum : Tendsto (fun t : ℝ ↦ ((∫ v in (0 : ℝ)..(-a * t), Real.sin v / v) +
      ∫ v in (0 : ℝ)..(b * t), Real.sin v / v) / Real.pi) atTop (𝓝 1) := by
    have h1 := ((ha_lim.add hb_lim).div_const Real.pi)
    rwa [show (Real.pi / 2 + Real.pi / 2) / Real.pi = 1 by
      field_simp [Real.pi_ne_zero]; ring] at h1
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsub : ∫ u in a..b, Real.sin (u * t) / u =
      ∫ v in (a * t)..(b * t), Real.sin v / v := by
    have hc := intervalIntegral.integral_comp_mul_right (fun v : ℝ ↦ Real.sin v / v) ht.ne'
      (a := a) (b := b)
    simp only [smul_eq_mul] at hc
    have hc' : ∫ v in (a * t)..(b * t), Real.sin v / v =
        t * ∫ x in a..b, Real.sin (x * t) / (x * t) := by
      rw [hc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [hc', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    by_cases hu : u = 0
    · subst hu; simp
    · field_simp [ht.ne', hu]
  have hneg : ∫ v in (a * t)..0, Real.sin v / v = ∫ v in (0 : ℝ)..(-a * t), Real.sin v / v := by
    simpa [neg_mul] using intervalIntegral.integral_comp_neg (a := a * t) (b := (0 : ℝ))
      (fun v : ℝ ↦ Real.sin v / v)
  rw [← hneg, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_div (a * t) 0) (intervalIntegrable_sin_div 0 (b * t)),
    ← hsub, div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

private lemma abs_sin_mul_div_le (u t : ℝ) :
    |Real.sin (u * t) / (Real.pi * u)| ≤ |t| / Real.pi := by
  by_cases hu : u = 0
  · rw [hu]; simp only [zero_mul, Real.sin_zero, mul_zero, div_zero, abs_zero]; positivity
  · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, div_le_div_iff₀ (by positivity) Real.pi_pos]
    have hsin : |Real.sin (u * t)| ≤ |u| * |t| := Real.abs_sin_le_abs.trans_eq (abs_mul u t)
    nlinarith [Real.pi_pos]

/-- Integrability of `g(q) sin(Ω_q⁻ t) / (π Ω_q⁻)` for any Schwartz test function `g`. -/
theorem integrable_mul_dirichlet_omegaMinus (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    Integrable (fun q : ℝ ↦
      g q * ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) := by
  refine (g.integrable.norm.const_mul (|t| / Real.pi)).mono' ?_ (.of_forall fun q ↦ ?_)
  · have hm : Measurable (fun q : ℝ ↦
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) := by
      simp only [omegaMinus_apply, omegaRad_apply]; fun_prop
    exact g.continuous.aestronglyMeasurable.mul hm.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (|t| / Real.pi)]
    exact mul_le_mul_of_nonneg_left (abs_sin_mul_div_le (omegaMinus q) t) (norm_nonneg _)

private lemma strictMonoOn_omegaMinus : StrictMonoOn omegaMinus (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [omegaMinus_apply, omegaMinus_apply, omegaRad_apply, omegaRad_apply]
  have hsq : x ^ 2 + 4 < y ^ 2 + 4 := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
  linarith [Real.sqrt_lt_sqrt (by positivity) hsq]

private lemma continuous_omegaMinus : Continuous omegaMinus := by
  rw [omegaMinus_def, omegaRad_def]; fun_prop

private noncomputable def qInv (u : ℝ) : ℝ :=
  Real.sqrt ((2 * u + 2 * omegaShape) ^ 2 - 4)

private lemma qInv_omegaMinus {q : ℝ} (hq : 0 ≤ q) : qInv (omegaMinus q) = q := by
  rw [qInv, show 2 * omegaMinus q + 2 * omegaShape = omegaRad q by
    rw [omegaMinus_apply]; ring, omegaRad_sq, show q ^ 2 + 4 - 4 = q ^ 2 by ring, Real.sqrt_sq hq]

private lemma qInv_zero : qInv 0 = 2 * Real.sqrt 2 := by
  rw [qInv, show (2 * (0 : ℝ) + 2 * omegaShape) ^ 2 - 4 = (2 * Real.sqrt 2) ^ 2 by
    rw [omegaShape_def]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)], Real.sqrt_sq (by positivity)]

private lemma omegaMinus_one_lt_zero : omegaMinus 1 < 0 := by
  rw [omegaMinus_apply, omegaRad_apply, omegaShape_def]
  have h5 : Real.sqrt (1 ^ 2 + 4) < 2 * Real.sqrt 3 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact div_neg_of_neg_of_pos (by linarith) two_pos

private lemma zero_lt_omegaMinus_four : 0 < omegaMinus 4 := by
  rw [omegaMinus_apply, omegaRad_apply, omegaShape_def]
  have h20 : 2 * Real.sqrt 3 < Real.sqrt (4 ^ 2 + 4) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact div_pos (by linarith) two_pos

private lemma omegaMinus_half_lt_one : omegaMinus (1 / 2) < omegaMinus 1 :=
  strictMonoOn_omegaMinus (by norm_num) (by norm_num) (by norm_num)

private lemma qInv_sq_sub_pos {u : ℝ} (hu : omegaMinus (1 / 2) ≤ u) :
    0 < (2 * u + 2 * omegaShape) ^ 2 - 4 := by
  have hge : omegaRad (1 / 2) ≤ 2 * u + 2 * omegaShape := by
    rw [omegaMinus_apply] at hu; linarith
  have hrad : (2 : ℝ) < omegaRad (1 / 2) := by
    rw [omegaRad_apply, Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

private lemma hasDerivAt_qInv {u : ℝ} (hu : omegaMinus (1 / 2) < u) :
    HasDerivAt qInv (2 * (2 * u + 2 * omegaShape) / qInv u) u := by
  have hlin : HasDerivAt (fun v : ℝ ↦ 2 * v + 2 * omegaShape) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).add_const (2 * omegaShape)
  have hd : HasDerivAt (fun v : ℝ ↦ (2 * v + 2 * omegaShape) ^ 2 - 4)
      (4 * (2 * u + 2 * omegaShape)) u :=
    ((hlin.pow 2).sub_const 4).congr_deriv (by ring)
  have hpos := qInv_sq_sub_pos hu.le
  have hr := hd.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
  have heq : (fun v : ℝ ↦ ((2 * v + 2 * omegaShape) ^ 2 - 4) ^ (1 / 2 : ℝ)) = qInv := by
    ext v; rw [qInv, Real.sqrt_eq_rpow]
  rw [heq] at hr
  refine hr.congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow, ← qInv]
  have hq : qInv u ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hq]; ring

private lemma jacInv_H_lipschitz (g : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, ∀ u ∈ Icc (omegaMinus 1) (omegaMinus 4),
      ‖(g (qInv u) + g (-qInv u)) * ((2 * (2 * u + 2 * omegaShape) / qInv u : ℝ) : ℂ) -
        (g (qInv 0) + g (-qInv 0)) * ((2 * (2 * 0 + 2 * omegaShape) / qInv 0 : ℝ) : ℂ)‖ ≤
        C * |u| := by
  let a := omegaMinus 1
  let b := omegaMinus 4
  let jacInv : ℝ → ℝ := fun u ↦ 2 * (2 * u + 2 * omegaShape) / qInv u
  let H : ℝ → ℂ := fun u ↦ (g (qInv u) + g (-qInv u)) * (jacInv u : ℂ)
  have hIcc_gt : ∀ u ∈ Icc a b, omegaMinus (1 / 2) < u := fun u hu ↦
    omegaMinus_half_lt_one.trans_le hu.1
  let q' : ℝ → ℝ := fun u ↦ 2 * (2 * u + 2 * omegaShape) / qInv u
  let j' : ℝ → ℝ := fun u ↦ (4 * qInv u - 2 * (2 * u + 2 * omegaShape) * q' u) / qInv u ^ 2
  let H' : ℝ → ℂ := fun u ↦
    (deriv g (qInv u) * (q' u : ℂ) - deriv g (-qInv u) * (q' u : ℂ)) * (jacInv u : ℂ) +
      (g (qInv u) + g (-qInv u)) * (j' u : ℂ)
  have hH_deriv : ∀ u ∈ Icc a b, HasDerivWithinAt H (H' u) (Icc a b) u := fun u hu ↦ by
    have hqu := hasDerivAt_qInv (hIcc_gt u hu)
    have hqpos : 0 < qInv u := Real.sqrt_pos.mpr (qInv_sq_sub_pos (hIcc_gt u hu).le)
    have hg1 : HasDerivAt (fun v : ℝ ↦ g (qInv v)) (deriv g (qInv u) * (q' u : ℂ)) u := by
      have hc := ((g.differentiableAt (x := qInv u)).hasDerivAt).scomp u hqu
      simpa only [Function.comp_def, Complex.real_smul, mul_comm, q'] using hc
    have hg2 : HasDerivAt (fun v : ℝ ↦ g (-qInv v))
        (deriv g (-qInv u) * ((-q' u : ℝ) : ℂ)) u := by
      have hc := ((g.differentiableAt (x := -qInv u)).hasDerivAt).scomp u hqu.neg
      simpa only [Function.comp_def, Pi.neg_apply, Complex.real_smul, mul_comm, q'] using hc
    have hG_der : HasDerivAt (fun v : ℝ ↦ g (qInv v) + g (-qInv v))
        (deriv g (qInv u) * (q' u : ℂ) - deriv g (-qInv u) * (q' u : ℂ)) u := by
      convert hg1.add hg2 using 1; push_cast; ring
    have hnum : HasDerivAt (fun v : ℝ ↦ 2 * (2 * v + 2 * omegaShape)) 4 u :=
      ((((hasDerivAt_id u).const_mul 2).add_const (2 * omegaShape)).const_mul 2).congr_deriv
        (by norm_num)
    have hj_der : HasDerivAt jacInv (j' u) u := by
      have hd := hnum.div (show HasDerivAt (fun v ↦ qInv v) _ u from hqu) hqpos.ne'
      change HasDerivAt jacInv _ u at hd
      simpa only [j', q'] using hd
    exact ((hG_der.mul hj_der.ofReal_comp).congr_deriv rfl).hasDerivWithinAt
  have hqInv_cont : ContinuousOn qInv (Icc a b) := by
    rw [show qInv = fun u ↦ Real.sqrt ((2 * u + 2 * omegaShape) ^ 2 - 4) from rfl]; fun_prop
  have hj_cont : ContinuousOn jacInv (Icc a b) :=
    ContinuousOn.div (by fun_prop) hqInv_cont fun u hu ↦
      (Real.sqrt_pos.mpr (qInv_sq_sub_pos (hIcc_gt u hu).le)).ne'
  have hq'_cont : ContinuousOn q' (Icc a b) :=
    ContinuousOn.div (by fun_prop) hqInv_cont fun u hu ↦
      (Real.sqrt_pos.mpr (qInv_sq_sub_pos (hIcc_gt u hu).le)).ne'
  have hj'_cont : ContinuousOn j' (Icc a b) :=
    ContinuousOn.div ((continuousOn_const.mul hqInv_cont).sub
      ((continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).add
        continuousOn_const)).mul hq'_cont))
      (hqInv_cont.pow 2) fun u hu ↦
      pow_ne_zero 2 (Real.sqrt_pos.mpr (qInv_sq_sub_pos (hIcc_gt u hu).le)).ne'
  have hdg_cont : Continuous (deriv g) := by
    have : deriv g = SchwartzMap.derivCLM ℂ ℂ g := funext fun x ↦ by simp
    rw [this]; exact (SchwartzMap.derivCLM ℂ ℂ g).continuous
  have hH'_cont : ContinuousOn H' (Icc a b) :=
    (((((hdg_cont.comp_continuousOn hqInv_cont).mul
        (Complex.continuous_ofReal.comp_continuousOn hq'_cont)).sub
      ((hdg_cont.comp_continuousOn hqInv_cont.neg).mul
        (Complex.continuous_ofReal.comp_continuousOn hq'_cont))).mul
      (Complex.continuous_ofReal.comp_continuousOn hj_cont)).add
      (((g.continuous.comp_continuousOn hqInv_cont).add
        (g.continuous.comp_continuousOn hqInv_cont.neg)).mul
        (Complex.continuous_ofReal.comp_continuousOn hj'_cont)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH'_cont
  refine ⟨C, fun u hu ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨omegaMinus_one_lt_zero.le, zero_lt_omegaMinus_four.le⟩
  change ‖H u - H 0‖ ≤ C * |u|
  simpa only [Real.norm_eq_abs, sub_zero] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hH_deriv hC h0 hu

/-- Weak Dirac-delta limit `(A.20)` tested against `g : SchwartzMap ℝ ℂ`:
`∫ q, g(q) * sin(Ω_q⁻ t) / (π Ω_q⁻) → √6 * (g(2√2) + g(-2√2))` as `t → ∞`. -/
theorem tendsto_diracApprox_omegaMinus (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun t : ℝ ↦ ∫ q : ℝ, g q *
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ))
      atTop (𝓝 ((Real.sqrt 6 : ℂ) * (g (2 * Real.sqrt 2) + g (-(2 * Real.sqrt 2))))) := by
  let G : ℝ → ℂ := fun q ↦ g q + g (-q)
  have hG_int : Integrable G := g.integrable.add g.integrable.comp_neg
  have hsplit : ∀ t : ℝ, (∫ q : ℝ, g q *
      ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) =
      ∫ q in Ioi (0 : ℝ), G q *
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ) := fun t ↦ by
    have hi := integrable_mul_dirichlet_omegaMinus g t
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
    have hneg : ∫ q in Iic (0 : ℝ), g q *
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ) =
        ∫ q in Ioi (0 : ℝ), g (-q) *
          ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ) := by
      have h1 : ∫ q in Iic (0 : ℝ), g q *
          ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ) =
          ∫ q in Iic (0 : ℝ), g (-(-q)) *
            ((Real.sin (omegaMinus (-q) * t) / (Real.pi * omegaMinus (-q)) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Iic fun q _ ↦ by rw [neg_neg, omegaMinus_neg]
      rw [h1, integral_comp_neg_Iic (c := 0) (f := fun q ↦
        g (-q) * ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)), neg_zero]
    have hcomp_int : Integrable (fun q ↦ g (-q) *
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) := by
      simpa only [omegaMinus_neg] using hi.comp_neg
    rw [hneg, ← integral_add hcomp_int.integrableOn hi.integrableOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by dsimp only [G]; ring
  let sFar : Set ℝ := Ioc (0 : ℝ) 1 ∪ Ioi (4 : ℝ)
  let s2 : Set ℝ := Ioc (1 : ℝ) 4
  have hsFar_meas : MeasurableSet sFar := measurableSet_Ioc.union measurableSet_Ioi
  have hs2_meas : MeasurableSet s2 := measurableSet_Ioc
  have hsFar_sub : sFar ⊆ Ioi (0 : ℝ) := fun q hq ↦
    hq.elim (fun h1 ↦ h1.1) (fun h4 ↦ lt_trans (by norm_num : (0 : ℝ) < 4) h4)
  have hs2_sub : s2 ⊆ Ioi (0 : ℝ) := fun _ hq ↦ lt_trans zero_lt_one hq.1
  have hdisj : Disjoint sFar s2 := by
    rw [Set.disjoint_iff]; intro q ⟨hqF, hq2⟩
    rcases hqF with ⟨_, hle1⟩ | hgt4
    · linarith [hq2.1]
    · linarith [mem_Ioi.mp hgt4, hq2.2]
  have hunion : sFar ∪ s2 = Ioi (0 : ℝ) := by
    ext q; simp only [sFar, s2, mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro ((⟨h0, _⟩ | h4) | ⟨h1, _⟩) <;> linarith
    · intro h0
      rcases le_or_gt q 1 with h1 | h1
      · exact Or.inl (Or.inl ⟨h0, h1⟩)
      · rcases le_or_gt q 4 with h4 | h4
        · exact Or.inr ⟨h1, h4⟩
        · exact Or.inl (Or.inr h4)
  let jacInv : ℝ → ℝ := fun u ↦ 2 * (2 * u + 2 * omegaShape) / qInv u
  let H : ℝ → ℂ := fun u ↦ G (qInv u) * (jacInv u : ℂ)
  have hH_pull : ∀ q ∈ Ioi (0 : ℝ),
      |q / (2 * omegaRad q)| • (H (omegaMinus q) / ((Real.pi * omegaMinus q : ℝ) : ℂ)) =
        G q / ((Real.pi * omegaMinus q : ℝ) : ℂ) := fun q hq ↦ by
    have hq_pos : 0 < q := hq
    rw [abs_of_pos (div_pos hq_pos (mul_pos two_pos (omegaRad_pos q)))]
    simp only [H, jacInv, qInv_omegaMinus hq_pos.le,
      show 2 * omegaMinus q + 2 * omegaShape = omegaRad q by rw [omegaMinus_apply]; ring,
      Complex.real_smul]
    push_cast
    field_simp [(by exact_mod_cast hq_pos.ne' : (q : ℂ) ≠ 0),
      (by exact_mod_cast (omegaRad_pos q).ne' : (omegaRad q : ℂ) ≠ 0)]
    exact mul_div_mul_left (G q) (omegaMinus q : ℂ)
      (Complex.ofReal_ne_zero.mpr (omegaRad_pos q).ne')
  have hder_Ioi : ∀ q ∈ Ioi (0 : ℝ), HasDerivWithinAt omegaMinus (q / (2 * omegaRad q))
      (Ioi 0) q := fun q _ ↦ (hasDerivAt_omegaMinus q).hasDerivWithinAt
  have hinj_Ioi : InjOn omegaMinus (Ioi (0 : ℝ)) :=
    strictMonoOn_omegaMinus.injOn.mono Ioi_subset_Ici_self
  let a : ℝ := omegaMinus 1
  let b : ℝ := omegaMinus 4
  have ha_neg : a < 0 := omegaMinus_one_lt_zero
  have hb_pos : 0 < b := zero_lt_omegaMinus_four
  have hc_pos : 0 < min (-a) b := lt_min (neg_pos.mpr ha_neg) hb_pos
  have hfar_int_q : IntegrableOn (fun q : ℝ ↦ G q / ((Real.pi * omegaMinus q : ℝ) : ℂ)) sFar := by
    have hm : Measurable (fun q : ℝ ↦ G q / ((Real.pi * omegaMinus q : ℝ) : ℂ)) :=
      (g.continuous.measurable.add (g.continuous.measurable.comp measurable_neg)).div
        (Complex.measurable_ofReal.comp (measurable_const.mul continuous_omegaMinus.measurable))
    refine (hG_int.integrableOn.norm.const_mul (1 / (Real.pi * min (-a) b))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hsFar_meas] with q hq
    have hlow : min (-a) b ≤ |omegaMinus q| := by
      rcases hq with hq1 | hq4
      · have hle : omegaMinus q ≤ a :=
          strictMonoOn_omegaMinus.monotoneOn (mem_Ici.mpr hq1.1.le) (by norm_num) hq1.2
        rw [abs_of_neg (hle.trans_lt ha_neg)]; exact (min_le_left (-a) b).trans (by linarith)
      · have hq4' : 4 < q := hq4
        have hge : b ≤ omegaMinus q :=
          strictMonoOn_omegaMinus.monotoneOn (by norm_num) (mem_Ici.mpr (by linarith)) hq4'.le
        rw [abs_of_pos (hb_pos.trans_le hge)]; exact (min_le_right (-a) b).trans hge
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos,
      div_eq_mul_inv, mul_comm (1 / (Real.pi * min (-a) b)), mul_one_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos Real.pi_pos hc_pos)
      (mul_le_mul_of_nonneg_left hlow Real.pi_pos.le)
  have hsFar_img_meas : MeasurableSet (omegaMinus '' sFar) :=
    hsFar_meas.image_of_continuousOn_injOn continuous_omegaMinus.continuousOn
      (hinj_Ioi.mono hsFar_sub)
  let φFar : ℝ → ℂ := (omegaMinus '' sFar).indicator (fun u ↦ H u / ((Real.pi * u : ℝ) : ℂ))
  have hφFar_int : Integrable φFar := by
    rw [integrable_indicator_iff hsFar_img_meas,
      integrableOn_image_iff_integrableOn_abs_deriv_smul hsFar_meas
        (fun q hq ↦ (hder_Ioi q (hsFar_sub hq)).mono hsFar_sub) (hinj_Ioi.mono hsFar_sub)]
    exact hfar_int_q.congr_fun (fun q hq ↦ (hH_pull q (hsFar_sub hq)).symm) hsFar_meas
  have hFar_lim : Tendsto (fun t : ℝ ↦ ∫ q in sFar, G q *
      ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine (tendsto_integral_sin_mul_atTop φFar hφFar_int).congr fun t ↦ ?_
    have h1 : (∫ u : ℝ, ((Real.sin (u * t) : ℝ) : ℂ) * φFar u) =
        ∫ u in omegaMinus '' sFar, ((Real.sin (u * t) : ℝ) : ℂ) *
          (H u / ((Real.pi * u : ℝ) : ℂ)) := by
      rw [← integral_indicator hsFar_img_meas]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ omegaMinus '' sFar
      · simp only [φFar, indicator_of_mem hu]
      · simp only [φFar, indicator_of_notMem hu, mul_zero]
    rw [h1, integral_image_eq_integral_abs_deriv_smul hsFar_meas
      (fun q hq ↦ (hder_Ioi q (hsFar_sub hq)).mono hsFar_sub) (hinj_Ioi.mono hsFar_sub)]
    refine setIntegral_congr_fun hsFar_meas fun q hq ↦ ?_
    rw [← mul_smul_comm, hH_pull q (hsFar_sub hq)]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]; ring
  have hs2_img : omegaMinus '' s2 = Ioc a b := by
    ext u; constructor
    · rintro ⟨q, ⟨hq1, hq4⟩, rfl⟩
      exact ⟨strictMonoOn_omegaMinus (by norm_num) (mem_Ici.mpr (by linarith)) hq1,
        strictMonoOn_omegaMinus.monotoneOn (mem_Ici.mpr (by linarith)) (by norm_num) hq4⟩
    · intro ⟨hua, hub⟩
      have hu_ge : omegaMinus (1 / 2) ≤ u := omegaMinus_half_lt_one.le.trans hua.le
      have hq_sq := qInv_sq_sub_pos hu_ge
      have h2a : omegaRad 1 < 2 * u + 2 * omegaShape := by
        dsimp only [a] at hua; rw [omegaMinus_apply] at hua; linarith
      have h2b : 2 * u + 2 * omegaShape ≤ omegaRad 4 := by
        dsimp only [b] at hub; rw [omegaMinus_apply] at hub; linarith
      refine ⟨qInv u, ⟨?_, ?_⟩, ?_⟩
      · have h5 : omegaRad 1 ^ 2 = 5 := by rw [omegaRad_sq]; norm_num
        rw [qInv, Real.lt_sqrt (by norm_num)]; nlinarith [omegaRad_pos 1]
      · have h20 : omegaRad 4 ^ 2 = 20 := by rw [omegaRad_sq]; norm_num
        have hpos_lhs : 0 ≤ 2 * u + 2 * omegaShape := ((omegaRad_pos 1).trans h2a).le
        rw [qInv, Real.sqrt_le_iff]
        refine ⟨by norm_num, by nlinarith [omegaRad_pos 4]⟩
      · rw [omegaMinus_apply, omegaRad_apply, qInv, Real.sq_sqrt hq_sq.le,
          show (2 * u + 2 * omegaShape) ^ 2 - 4 + 4 = (2 * u + 2 * omegaShape) ^ 2 by ring,
          Real.sqrt_sq ((omegaRad_pos 1).trans h2a).le]; ring
  obtain ⟨C, hC_diff⟩ := jacInv_H_lipschitz g
  let φNear : ℝ → ℂ := (Ioc a b).indicator (fun u ↦ (H u - H 0) / ((Real.pi * u : ℝ) : ℂ))
  have hφNear_int : Integrable φNear := by
    have hqInv_m : Measurable qInv := by
      rw [show qInv = fun u ↦ Real.sqrt ((2 * u + 2 * omegaShape) ^ 2 - 4) from rfl]; fun_prop
    have hH_m : Measurable H :=
      ((g.continuous.measurable.comp hqInv_m).add
        (g.continuous.measurable.comp hqInv_m.neg)).mul
        (Complex.measurable_ofReal.comp (by dsimp only [jacInv]; fun_prop))
    have hmeas : Measurable (fun u : ℝ ↦ (H u - H 0) / ((Real.pi * u : ℝ) : ℂ)) :=
      (hH_m.sub measurable_const).div
        (Complex.measurable_ofReal.comp (measurable_const.mul measurable_id))
    rw [integrable_indicator_iff measurableSet_Ioc]
    refine (IntegrableOn.mono_set (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := max (C / Real.pi) 0)) Ioc_subset_Icc_self).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    by_cases hu0 : u = 0
    · subst hu0; simp only [sub_self, zero_div, norm_zero]; exact le_max_right _ _
    · refine le_trans ?_ (le_max_left _ _)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos,
        div_le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr hu0)) Real.pi_pos]
      have hbd : ‖H u - H 0‖ ≤ C * |u| := hC_diff u (Ioc_subset_Icc_self hu)
      nlinarith [Real.pi_pos]
  have hH0 : H 0 = (Real.sqrt 6 : ℂ) * (g (2 * Real.sqrt 2) + g (-(2 * Real.sqrt 2))) := by
    have hj0 : jacInv 0 = Real.sqrt 6 := by
      dsimp only [jacInv]
      rw [qInv_zero, mul_zero, zero_add, omegaShape_def]
      field_simp [(by positivity : Real.sqrt 2 ≠ 0)]; linarith [sqrt2_mul_sqrt6]
    simp only [H, G, qInv_zero, hj0]; ring
  have hNear_lim : Tendsto (fun t : ℝ ↦ ∫ q in s2, G q *
      ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ))
      atTop (𝓝 (H 0)) := by
    have hsplit_near : ∀ t : ℝ, (∫ q in s2, G q *
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) =
        (∫ u : ℝ, ((Real.sin (u * t) : ℝ) : ℂ) * φNear u) +
          H 0 * ((∫ u in a..b, Real.sin (u * t) / (Real.pi * u) : ℝ) : ℂ) := fun t ↦ by
      have hpull : ∫ q in s2, G q *
          ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ) =
          ∫ u in Ioc a b, H u * ((Real.sin (u * t) / (Real.pi * u) : ℝ) : ℂ) := by
        rw [← hs2_img, integral_image_eq_integral_abs_deriv_smul hs2_meas
          (fun q hq ↦ (hder_Ioi q (hs2_sub hq)).mono hs2_sub) (hinj_Ioi.mono hs2_sub)]
        refine setIntegral_congr_fun hs2_meas fun q hq ↦ ?_
        have hp := hH_pull q (hs2_sub hq)
        have hm : H (omegaMinus q) *
            ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ) =
            ((Real.sin (omegaMinus q * t) : ℝ) : ℂ) *
              (H (omegaMinus q) / ((Real.pi * omegaMinus q : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hm, ← mul_smul_comm, hp]; push_cast; ring
      have hint_sin : Integrable (fun u : ℝ ↦ ((Real.sin (u * t) : ℝ) : ℂ) * φNear u) := by
        refine (hφNear_int.norm).mono' ?_ (.of_forall fun u ↦ ?_)
        · exact (Complex.measurable_ofReal.comp (Real.continuous_sin.measurable.comp
            (measurable_id.mul measurable_const))).aestronglyMeasurable.mul
            hφNear_int.aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      have h1 : (∫ u : ℝ, ((Real.sin (u * t) : ℝ) : ℂ) * φNear u) =
          ∫ u in Ioc a b, (H u - H 0) * ((Real.sin (u * t) / (Real.pi * u) : ℝ) : ℂ) := by
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Ioc a b
        · simp only [φNear, indicator_of_mem hu, Complex.ofReal_div, Complex.ofReal_mul]; ring
        · simp [φNear, hu]
      have hint_dir : IntegrableOn (fun u : ℝ ↦ Real.sin (u * t) / (Real.pi * u)) (Ioc a b) := by
        refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := |t| / Real.pi)).mono_set
          Ioc_subset_Icc_self).mono' ?_ (.of_forall fun u ↦ ?_)
        · exact ((Real.continuous_sin.measurable.comp (measurable_id.mul measurable_const)).div
            (measurable_const.mul measurable_id)).aestronglyMeasurable
        · rw [Real.norm_eq_abs]; exact abs_sin_mul_div_le u t
      have h2 : H 0 * ((∫ u in a..b, Real.sin (u * t) / (Real.pi * u) : ℝ) : ℂ) =
          ∫ u in Ioc a b, H 0 * ((Real.sin (u * t) / (Real.pi * u) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le (ha_neg.trans hb_pos).le, ← Complex.ofRealCLM_apply,
          ← Complex.ofRealCLM.integral_comp_comm hint_dir, ← integral_const_mul]; rfl
      have hint1 : IntegrableOn
          (fun u ↦ (H u - H 0) * ((Real.sin (u * t) / (Real.pi * u) : ℝ) : ℂ)) (Ioc a b) := by
        rw [← integrable_indicator_iff measurableSet_Ioc]
        exact hint_sin.congr (.of_forall fun u ↦ by
          by_cases hu : u ∈ Ioc a b
          · simp only [φNear, indicator_of_mem hu, Complex.ofReal_div, Complex.ofReal_mul]; ring
          · simp [φNear, hu])
      have hint2 : IntegrableOn
          (fun u ↦ H 0 * ((Real.sin (u * t) / (Real.pi * u) : ℝ) : ℂ)) (Ioc a b) :=
        (Complex.ofRealCLM.integrable_comp hint_dir).const_mul (H 0)
      rw [hpull, h1, h2, ← integral_add hint1 hint2]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
    simp_rw [hsplit_near]
    have ht1 : Tendsto (fun t : ℝ ↦
        H 0 * ((∫ u in a..b, Real.sin (u * t) / (Real.pi * u) : ℝ) : ℂ)) atTop (𝓝 (H 0 * 1)) :=
      tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 1).comp
        (tendsto_integral_sin_mul_div_Icc_atTop ha_neg hb_pos))
    simpa only [zero_add, mul_one] using (tendsto_integral_sin_mul_atTop φNear hφNear_int).add ht1
  have htot : ∀ t : ℝ, (∫ q : ℝ, g q *
      ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) =
      (∫ q in sFar, G q *
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) +
      (∫ q in s2, G q *
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) := fun t ↦ by
    have hi := integrable_mul_dirichlet_omegaMinus g t
    have hi_G : IntegrableOn (fun q ↦ G q *
        ((Real.sin (omegaMinus q * t) / (Real.pi * omegaMinus q) : ℝ) : ℂ)) (Ioi 0) :=
      ((hi.add (by simpa only [omegaMinus_neg] using hi.comp_neg)).congr
        (.of_forall fun q ↦ by dsimp only [Pi.add_apply, G]; ring)).integrableOn
    rw [hsplit t, ← hunion] at *
    exact setIntegral_union hdisj hs2_meas
      (hi_G.mono_set subset_union_left) (hi_G.mono_set subset_union_right)
  simp_rw [htot, ← hH0]; simpa only [zero_add] using hFar_lim.add hNear_lim

/-! ## Section 3: Wave Packet `Ψ(x, t)` `(A.22)–(A.24)` & Gaussian Wave Packet `(A.25)` -/

/-- The wave-packet integral `Ψ(x, t)` from `(A.22)`. -/
noncomputable def radPsi (A₀ x t : ℝ) : ℂ :=
  Complex.I * ∫ q : ℝ, (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
    (Real.cos (omegaRad q * t) : ℂ) * etaRad q x

theorem radPsi_def : radPsi = fun A₀ x t ↦ Complex.I * ∫ q : ℝ,
    (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
      (Real.cos (omegaRad q * t) : ℂ) * etaRad q x := by rfl

@[simp] theorem radPsi_apply (A₀ x t : ℝ) : radPsi A₀ x t = Complex.I * ∫ q : ℝ,
    (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
      (Real.cos (omegaRad q * t) : ℂ) * etaRad q x := by rfl

theorem radPsi_zero_t (A₀ x : ℝ) : radPsi A₀ x 0 = radR1 A₀ x := by
  simp only [radPsi_apply, mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one, radR1_apply]

theorem radPsi_zero_t_eq_closed (A₀ x : ℝ) : radPsi A₀ x 0 = (radR1Closed A₀ x : ℂ) := by
  rw [radPsi_zero_t, radR1_eq_radR1Closed]

theorem integrable_radPsi_integrand (A₀ x t : ℝ) :
    Integrable (fun q : ℝ ↦ (radR0 A₀ q : ℂ) *
      ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
      (Real.cos (omegaRad q * t) : ℂ) * etaRad q x) := by
  refine (integrable_radR1_integrand A₀ x).norm.mono' ?_ (.of_forall fun q ↦ ?_)
  · have hm : Measurable (fun q : ℝ ↦ (radR0 A₀ q : ℂ) *
        ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
        (Real.cos (omegaRad q * t) : ℂ) * etaRad q x) := by
      simp only [radR0_apply, omegaRad_apply, etaRad_apply]; fun_prop
    exact hm.aestronglyMeasurable
  · rw [show (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
        (Real.cos (omegaRad q * t) : ℂ) * etaRad q x =
      ((radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x) *
        (Real.cos (omegaRad q * t) : ℂ) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

private lemma abs_pow_div_sinh_le' (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ,
      |q ^ n / Real.sinh (Real.pi * q / 2)| ≤ C * Real.exp (-(1 / 2 * |q|)) := by
  set a : ℝ := Real.pi / 2
  have ha32 : 3 / 2 < a := by simp only [a]; linarith [Real.pi_gt_three]
  have ha_pos : 0 < a := by linarith
  set C : ℝ := max (Real.exp 1 / a) (4 * (n.factorial : ℝ))
  refine ⟨C, lt_max_of_lt_left (div_pos (Real.exp_pos 1) ha_pos), fun q ↦ ?_⟩
  rw [show Real.pi * q / 2 = a * q by simp only [a]; ring]
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [zero_pow (by omega : n ≠ 0), zero_div, abs_zero]; positivity
  have hu : 0 < a * |q| := mul_pos ha_pos (abs_pos.mpr hq)
  have habs_sinh : |Real.sinh (a * q)| = Real.sinh (a * |q|) := by
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · rw [abs_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg ha_pos hlt)),
        abs_of_neg hlt, mul_neg, Real.sinh_neg]
    · rw [abs_of_pos hgt, abs_of_pos (Real.sinh_pos_iff.mpr (by nlinarith))]
  rw [abs_div, abs_pow, habs_sinh]
  rcases le_or_gt |q| 1 with hle1 | hgt1
  · have hpow : |q| ^ n ≤ |q| := by
      have h := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg q) hle1 : |q| ^ (n - 1) ≤ 1) (abs_nonneg q)
      rwa [← pow_succ, Nat.sub_add_cancel hn, one_mul] at h
    have hdiv : |q| ^ n / Real.sinh (a * |q|) ≤ 1 / a :=
      (div_le_div_of_nonneg_right hpow (Real.sinh_pos_iff.mpr hu).le).trans
        ((div_le_div_iff₀ (Real.sinh_pos_iff.mpr hu) ha_pos).mpr
          (by linarith [Real.self_le_sinh_iff.mpr hu.le]))
    have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-(1 / 2 * |q|)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    exact ((by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul hdiv hexp1 zero_le_one (by positivity) :
      |q| ^ n / Real.sinh (a * |q|) ≤ (Real.exp 1 / a) * Real.exp (-(1 / 2 * |q|)))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp_ge2 : 2 ≤ Real.exp (a * |q|) := (by linarith [Real.add_one_le_exp 1] :
        (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hsh_ge : Real.exp (a * |q|) / 4 ≤ Real.sinh (a * |q|) := by
      have hneg : Real.exp (-(a * |q|)) ≤ Real.exp (a * |q|) / 2 := by
        rw [Real.exp_neg]; exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
      rw [Real.sinh_eq]; linarith
    have hpow_le : |q| ^ n ≤ (n.factorial : ℝ) * Real.exp |q| := by
      have h := Real.pow_div_factorial_le_exp |q| (abs_nonneg q) n
      rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)), mul_comm] at h
    exact ((div_le_div₀ (by positivity) hpow_le (by positivity) hsh_ge).trans_eq
      (show (n.factorial : ℝ) * Real.exp |q| / (Real.exp (a * |q|) / 4) =
          (4 * (n.factorial : ℝ)) * Real.exp (|q| - a * |q|) by
        rw [Real.exp_sub]; field_simp [(Real.exp_pos _).ne'])).trans
      (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (by positivity))

private lemma integrable_exp_neg_half_abs' :
    Integrable (fun q : ℝ ↦ Real.exp (-(1 / 2 * |q|))) := by
  simpa using TauCeti.integrable_exp_neg_mul_abs (half_pos zero_lt_one)

/-- First wave-packet integral appearing in `(A.24)`. -/
noncomputable def radPsiTerm1 (x t : ℝ) : ℂ :=
  ∫ q : ℝ, ((q ^ 2 * (q ^ 2 - 2) / ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
    (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ)))

theorem radPsiTerm1_def : radPsiTerm1 = fun x t ↦ ∫ q : ℝ,
    ((q ^ 2 * (q ^ 2 - 2) / ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ))) := by rfl

@[simp] theorem radPsiTerm1_apply (x t : ℝ) : radPsiTerm1 x t = ∫ q : ℝ,
    ((q ^ 2 * (q ^ 2 - 2) / ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ))) := by rfl

/-- Second wave-packet integral appearing in `(A.24)`. -/
noncomputable def radPsiTerm2 (x t : ℝ) : ℂ :=
  ∫ q : ℝ, ((q ^ 3 * (q ^ 2 - 2) /
      ((q ^ 2 + 1) * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
    (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ)))

theorem radPsiTerm2_def : radPsiTerm2 = fun x t ↦ ∫ q : ℝ,
    ((q ^ 3 * (q ^ 2 - 2) /
        ((q ^ 2 + 1) * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ))) := by rfl

@[simp] theorem radPsiTerm2_apply (x t : ℝ) : radPsiTerm2 x t = ∫ q : ℝ,
    ((q ^ 3 * (q ^ 2 - 2) /
        ((q ^ 2 + 1) * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ))) := by rfl

/-- Third wave-packet integral appearing in `(A.24)`. -/
noncomputable def radPsiTerm3 (x t : ℝ) : ℂ :=
  ∫ q : ℝ, ((q ^ 2 * (q ^ 2 - 2) /
      ((q ^ 2 + 1) * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
    (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ)))

theorem radPsiTerm3_def : radPsiTerm3 = fun x t ↦ ∫ q : ℝ,
    ((q ^ 2 * (q ^ 2 - 2) /
        ((q ^ 2 + 1) * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ))) := by rfl

@[simp] theorem radPsiTerm3_apply (x t : ℝ) : radPsiTerm3 x t = ∫ q : ℝ,
    ((q ^ 2 * (q ^ 2 - 2) /
        ((q ^ 2 + 1) * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ))) := by rfl

private lemma integrable_radPsiTerm_aux (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (x t : ℝ) :
    Integrable (fun q : ℝ ↦ ((q ^ p * (q ^ 2 - 2) /
        ((q ^ 2 + 1) ^ k * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ)))) := by
  obtain ⟨Cp, _, hbp⟩ := abs_pow_div_sinh_le' p hp
  obtain ⟨Cp2, _, hbp2⟩ := abs_pow_div_sinh_le' (p + 2) (by omega)
  refine (integrable_exp_neg_half_abs'.const_mul (2 * (Cp2 + 2 * Cp))).mono'
    (by simp only [omegaRad_apply]; fun_prop) (.of_forall fun q ↦ ?_)
  have hden : 1 ≤ (q ^ 2 + 1) ^ k * (q ^ 2 + 4) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [sq_nonneg q]))
      (by linarith [sq_nonneg q])
  have hbd : |q ^ p * (q ^ 2 - 2) /
      ((q ^ 2 + 1) ^ k * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2))| ≤
      (Cp2 + 2 * Cp) * Real.exp (-(1 / 2 * |q|)) := by
    rw [show q ^ p * (q ^ 2 - 2) / ((q ^ 2 + 1) ^ k * (q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) =
        (q ^ (p + 2) / Real.sinh (Real.pi * q / 2) - 2 * (q ^ p / Real.sinh (Real.pi * q / 2))) /
          ((q ^ 2 + 1) ^ k * (q ^ 2 + 4)) by simp only [div_eq_mul_inv, mul_inv]; ring,
      abs_div, abs_of_pos (by positivity : 0 < (q ^ 2 + 1) ^ k * (q ^ 2 + 4))]
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    have hsub := abs_sub (q ^ (p + 2) / Real.sinh (Real.pi * q / 2))
      (2 * (q ^ p / Real.sinh (Real.pi * q / 2)))
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hsub
    linarith [hbp2 q, hbp q]
  have hphase : ‖Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ))‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul hbd hphase (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma two_cos_mul_cexp_eq (q x t : ℝ) :
    ((2 * Real.cos (omegaRad q * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * ((q * x + omegaRad q * t : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((q * x - omegaRad q * t : ℝ) : ℂ)) := by
  have hc : ((2 * Real.cos (omegaRad q * t) : ℝ) : ℂ) =
      Complex.exp (((omegaRad q * t : ℝ) : ℂ) * Complex.I) +
        Complex.exp ((-((omegaRad q * t : ℝ) : ℂ)) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I (-((omegaRad q * t : ℝ) : ℂ)),
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hc, add_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- Exact exponential-split identity `(A.24)` with corrected denominator `128`
(and `-` overall sign matching `(A.22)` with `+i`). -/
theorem radPsi_eq_split (A₀ x t : ℝ) :
    radPsi A₀ x t = -(3 * Complex.I * ((A₀ ^ 2 : ℝ) : ℂ) / 128) *
      (radPsiTerm1 x t + 3 * Complex.I * (Real.tanh x : ℂ) * radPsiTerm2 x t -
        3 * (Real.tanh x : ℂ) ^ 2 * radPsiTerm3 x t) := by
  have i1 := integrable_radPsiTerm_aux 2 (by decide) 0 x t
  have i2 := integrable_radPsiTerm_aux 3 (by decide) 1 x t
  have i3 := integrable_radPsiTerm_aux 2 (by decide) 1 x t
  simp only [pow_zero, one_mul] at i1
  simp only [pow_one] at i2 i3
  have hsub := (integral_sub (i1.add (i2.const_mul (3 * Complex.I * (Real.tanh x : ℂ))))
    (i3.const_mul (3 * (Real.tanh x : ℂ) ^ 2))).symm
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub
  rw [radPsi_apply, ← integral_const_mul, radPsiTerm1_apply, radPsiTerm2_apply, radPsiTerm3_apply,
    ← integral_const_mul (3 * Complex.I * (Real.tanh x : ℂ)),
    ← integral_const_mul (3 * (Real.tanh x : ℂ) ^ 2),
    ← integral_add i1 (i2.const_mul (3 * Complex.I * (Real.tanh x : ℂ))), hsub,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [radR0_mul_res_ae A₀, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))]
    with q hq hq0
  have hq0' : q ≠ 0 := by simpa using hq0
  have hsh : Real.sinh (Real.pi * q / 2) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hq0') two_ne_zero)
  have hs : Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) =
      (q ^ 2 + 1) * (q ^ 2 + 4) := by
    rw [omegaRad_apply, ← Real.sqrt_mul (by positivity), ← sq, Real.sq_sqrt (by positivity)]
  have hmul : (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) =
      ((3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
        (Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) := by
    exact_mod_cast hq
  rw [← mul_assoc Complex.I, ← mul_assoc Complex.I, hmul, etaRad_apply, ← mul_assoc,
    ← two_cos_mul_cexp_eq q x t]
  have hsC : (Real.sqrt (q ^ 2 + 1) : ℂ) * (omegaRad q : ℂ) *
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) =
      ((q ^ 2 + 1 : ℝ) : ℂ) * ((q ^ 2 + 4 : ℝ) : ℂ) := by exact_mod_cast hs
  have hq1C : ((q ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : q ^ 2 + 1 ≠ 0)
  have hq4C : ((q ^ 2 + 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : q ^ 2 + 4 ≠ 0)
  have hshC : (Real.sinh (Real.pi * q / 2) : ℂ) ≠ 0 := by exact_mod_cast hsh
  have hwC : (omegaRad q : ℂ) ≠ 0 := by exact_mod_cast (omegaRad_pos q).ne'
  have hs1C : (Real.sqrt (q ^ 2 + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < q ^ 2 + 1)).ne'
  have hs14C : (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < (q ^ 2 + 1) * (q ^ 2 + 4))).ne'
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one] at hq1C hq4C hsC ⊢
  field_simp [hq1C, hq4C, hshC, hwC, hs1C, hs14C]
  rw [← neg_div]
  congr 1
  linear_combination 128 * (A₀ : ℂ) ^ 2 * (q : ℂ) ^ 2 * ((q : ℂ) ^ 2 - 2) *
    (Real.cos (omegaRad q * t) : ℂ) * ((q : ℂ) ^ 2 + 1 + 3 * Complex.I * (q : ℂ) *
      (Real.tanh x : ℂ) - 3 * (Real.tanh x : ℂ) ^ 2) * hsC

/-- Sign-adjusted exponential split for `-Ψ(x, t)`, which equals the second term of `R₂(x, t)`
from `(A.3)` / `(A.21)`. -/
theorem neg_radPsi_eq_split (A₀ x t : ℝ) :
    -radPsi A₀ x t = (3 * Complex.I * ((A₀ ^ 2 : ℝ) : ℂ) / 128) *
      (radPsiTerm1 x t + 3 * Complex.I * (Real.tanh x : ℂ) * radPsiTerm2 x t -
        3 * (Real.tanh x : ℂ) ^ 2 * radPsiTerm3 x t) := by
  rw [radPsi_eq_split]; ring

/-- Rigorous lower bound showing `radR1Closed 1 2 > 0`. -/
theorem radR1Closed_one_two_pos : 0 < radR1Closed 1 2 := by
  have he2_lo : (7.38 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have he1_hi : Real.exp 1 < (2.72 : ℝ) := by
    have hup := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) le_rfl (n := 6) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hup; linarith
  have he2_hi : Real.exp 2 < (7.4 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hinv_lo : (1 / 7.4 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 2) he2_hi
  have hinv_hi : Real.exp (-2) < (1 / 7.38 : ℝ) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he2_lo
  have hsh_lo : (3.62 : ℝ) < Real.sinh 2 := by rw [Real.sinh_eq]; linarith
  have hch_hi : Real.cosh 2 < (3.77 : ℝ) := by rw [Real.cosh_eq]; linarith
  have hth_lo : (0.96 : ℝ) < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos 2)]; linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hnum : 0 < 3 * Real.pi * Real.sinh 2 + 16 * Real.tanh 2 - 24 * 2 := by nlinarith
  rw [radR1Closed_apply]
  exact mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos (Real.cosh_pos 2) 2))) hnum

/-- Counterexample at `(A₀, x, t) = (1, 2, 0)` refuting the printed denominator `138` in `(A.24)`
(both with the printed `+` sign and even after correcting the overall `-` sign). -/
theorem radPsi_literal_138_ne :
    (3 * Complex.I * ((1 : ℝ) ^ 2 : ℂ) / 138) *
        (radPsiTerm1 2 0 + 3 * Complex.I * (Real.tanh 2 : ℂ) * radPsiTerm2 2 0 -
          3 * (Real.tanh 2 : ℂ) ^ 2 * radPsiTerm3 2 0) ≠ radPsi 1 2 0 ∧
      -(3 * Complex.I * ((1 : ℝ) ^ 2 : ℂ) / 138) *
        (radPsiTerm1 2 0 + 3 * Complex.I * (Real.tanh 2 : ℂ) * radPsiTerm2 2 0 -
          3 * (Real.tanh 2 : ℂ) ^ 2 * radPsiTerm3 2 0) ≠ radPsi 1 2 0 := by
  have hnz : radPsi 1 2 0 ≠ 0 := by
    rw [radPsi_zero_t_eq_closed]; exact Complex.ofReal_ne_zero.mpr radR1Closed_one_two_pos.ne'
  set S : ℂ := radPsiTerm1 2 0 + 3 * Complex.I * (Real.tanh 2 : ℂ) * radPsiTerm2 2 0 -
    3 * (Real.tanh 2 : ℂ) ^ 2 * radPsiTerm3 2 0
  have h1 : (3 * Complex.I * ((1 : ℝ) ^ 2 : ℂ) / 138) * S = -(128 / 138 : ℂ) * radPsi 1 2 0 := by
    rw [radPsi_eq_split 1 2 0]; dsimp only [S]; push_cast; ring
  have h2 : -(3 * Complex.I * ((1 : ℝ) ^ 2 : ℂ) / 138) * S = (128 / 138 : ℂ) * radPsi 1 2 0 := by
    rw [radPsi_eq_split 1 2 0]; dsimp only [S]; push_cast; ring
  refine ⟨fun h ↦ hnz ?_, fun h ↦ hnz ?_⟩
  · exact (mul_eq_zero.mp (by linear_combination h1 - h :
      (1 + 128 / 138 : ℂ) * radPsi 1 2 0 = 0)).resolve_left (by norm_num)
  · exact (mul_eq_zero.mp (by linear_combination h2 - h :
      (1 - 128 / 138 : ℂ) * radPsi 1 2 0 = 0)).resolve_left (by norm_num)

/-- Counterexample at `(A₀, x, t) = (1, 2, 0)` refuting the literal `+` overall sign in `(A.24)`
(with corrected denominator `128`) and in `(A.23)` (with denominator `64`). -/
theorem radPsi_literal_pos_sign_ne :
    (3 * Complex.I * ((1 : ℝ) ^ 2 : ℂ) / 128) *
        (radPsiTerm1 2 0 + 3 * Complex.I * (Real.tanh 2 : ℂ) * radPsiTerm2 2 0 -
          3 * (Real.tanh 2 : ℂ) ^ 2 * radPsiTerm3 2 0) ≠ radPsi 1 2 0 ∧
      (3 * Complex.I * ((1 : ℝ) ^ 2 : ℂ) / 64) *
        ((∫ q : ℝ, ((q ^ 2 * (q ^ 2 - 2) * Real.cos (omegaRad q * 0) /
            ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (2 : ℂ))) +
          3 * Complex.I * (Real.tanh 2 : ℂ) * (∫ q : ℝ, ((q ^ 3 * (q ^ 2 - 2) *
            Real.cos (omegaRad q * 0) / ((q ^ 2 + 1) * (q ^ 2 + 4) *
              Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (2 : ℂ))) -
          3 * (Real.tanh 2 : ℂ) ^ 2 * (∫ q : ℝ, ((q ^ 2 * (q ^ 2 - 2) *
            Real.cos (omegaRad q * 0) / ((q ^ 2 + 1) * (q ^ 2 + 4) *
              Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (2 : ℂ)))) ≠ radPsi 1 2 0 := by
  have hnz : radPsi 1 2 0 ≠ 0 := by
    rw [radPsi_zero_t_eq_closed]; exact Complex.ofReal_ne_zero.mpr radR1Closed_one_two_pos.ne'
  set S : ℂ := radPsiTerm1 2 0 + 3 * Complex.I * (Real.tanh 2 : ℂ) * radPsiTerm2 2 0 -
    3 * (Real.tanh 2 : ℂ) ^ 2 * radPsiTerm3 2 0
  have hS : (3 * Complex.I * ((1 : ℝ) ^ 2 : ℂ) / 128) * S = -radPsi 1 2 0 := by
    rw [radPsi_eq_split 1 2 0]; dsimp only [S]; push_cast; ring
  have hhalf : ∀ n d : ℝ → ℝ,
      (∫ q : ℝ, ((n q * Real.cos (omegaRad q * 0) / d q : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (2 : ℂ))) =
        (1 / 2 : ℂ) * ∫ q : ℝ, ((n q / d q : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((q * 2 + omegaRad q * 0 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((q * 2 - omegaRad q * 0 : ℝ) : ℂ))) := fun n d ↦ by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have h2 := two_cos_mul_cexp_eq q 2 0
    push_cast at h2 ⊢; rw [← h2]; ring
  refine ⟨fun h ↦ hnz ?_, fun h ↦ hnz ?_⟩
  · exact (mul_eq_zero.mp (by linear_combination hS - h : (2 : ℂ) * radPsi 1 2 0 = 0)).resolve_left
      (by norm_num)
  · rw [hhalf, hhalf, hhalf] at h
    have h' : (3 * Complex.I * ((1 : ℝ) ^ 2 : ℂ) / 128) * S = radPsi 1 2 0 := by
      dsimp only [S]
      rw [radPsiTerm1_apply, radPsiTerm2_apply, radPsiTerm3_apply]
      linear_combination h
    exact (mul_eq_zero.mp (by linear_combination hS - h' :
      (2 : ℂ) * radPsi 1 2 0 = 0)).resolve_left (by norm_num)

/-- Gaussian wave packet `(A.25)` with quadratic dispersion expansion
`ω(q) ≈ q_c v_p + (q - q_c) v_g + (1 / 2) Γ (q - q_c)^2` and branch sign `s ∈ {1, -1}`. -/
noncomputable def gaussianWavePacket (α qc vp vg Γ x t s : ℝ) : ℂ :=
  ∫ q : ℝ, Complex.exp (-((α ^ 2 : ℝ) : ℂ) * ((q - qc : ℝ) : ℂ) ^ 2 +
    Complex.I * ((q * x - s * (qc * vp + (q - qc) * vg +
      1 / 2 * Γ * (q - qc) ^ 2) * t : ℝ) : ℂ))

theorem gaussianWavePacket_def : gaussianWavePacket = fun (α : ℝ) qc vp vg Γ x t s ↦
    ∫ q : ℝ, Complex.exp (-((α ^ 2 : ℝ) : ℂ) * ((q - qc : ℝ) : ℂ) ^ 2 +
      Complex.I * ((q * x - s * (qc * vp + (q - qc) * vg +
        1 / 2 * Γ * (q - qc) ^ 2) * t : ℝ) : ℂ)) := by rfl

@[simp] theorem gaussianWavePacket_apply (α qc vp vg Γ x t s : ℝ) :
    gaussianWavePacket α qc vp vg Γ x t s =
      ∫ q : ℝ, Complex.exp (-((α ^ 2 : ℝ) : ℂ) * ((q - qc : ℝ) : ℂ) ^ 2 +
        Complex.I * ((q * x - s * (qc * vp + (q - qc) * vg +
          1 / 2 * Γ * (q - qc) ^ 2) * t : ℝ) : ℂ)) := by rfl

private lemma gaussian_w_mk (α s Γ t : ℝ) :
    (2 * (α : ℂ) ^ 2 + ((s * Γ * t : ℝ) : ℂ) * Complex.I) = ⟨2 * α ^ 2, s * Γ * t⟩ :=
  Complex.ext (by simp [sq]) (by simp [sq])

/-- Exact closed-form evaluation `(A.25)` of `gaussianWavePacket`
for any `α ≠ 0`. -/
theorem gaussianWavePacket_eq {α : ℝ} (hα : α ≠ 0) (qc vp vg Γ x t s : ℝ) :
    gaussianWavePacket α qc vp vg Γ x t s =
      ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) /
          ((2 * α ^ 2 : ℂ) + (s * Γ * t : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) *
        Complex.exp (-1 / 2 * (((x - s * vg * t : ℝ) : ℂ) /
          ((2 * α ^ 2 : ℂ) + (s * Γ * t : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) ^ 2) *
        Complex.exp (Complex.I * ((qc * (x - s * vp * t) : ℝ) : ℂ)) := by
  let w : ℂ := (2 * α ^ 2 : ℂ) + (s * Γ * t : ℂ) * Complex.I
  let b : ℂ := -(w / 2)
  let c : ℂ := Complex.I * ((x - s * vg * t : ℝ) : ℂ)
  let d : ℂ := Complex.I * ((qc * (x - s * vp * t) : ℝ) : ℂ)
  have hw_mk : w = ⟨2 * α ^ 2, s * Γ * t⟩ := by simpa [w] using gaussian_w_mk α s Γ t
  have hw_re : 0 < w.re := by rw [hw_mk]; positivity
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hb_re : b.re < 0 := by simp only [b, Complex.neg_re, Complex.div_ofNat_re]; linarith
  have hshift : gaussianWavePacket α qc vp vg Γ x t s =
      ∫ u : ℝ, Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d) := by
    rw [gaussianWavePacket_apply, ← integral_add_right_eq_self _ qc]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    apply congrArg Complex.exp
    simp only [add_sub_cancel_right]
    dsimp only [b, c, d, w]; push_cast; ring
  rw [hshift, integral_cexp_quadratic hb_re c d]
  have hsq : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow w (by decide)
  have harg : w.arg ≠ Real.pi := fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).1]
  have hpow : (1 / w ^ (1 / 2 : ℂ)) * (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) := by
    have h := TauCeti.one_div_cpow_mul_ofReal_rpow harg (by positivity : 0 ≤ 2 * Real.pi) (1 / 2)
    rwa [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; rfl,
      show ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) by push_cast; rfl] at h
  have hcoe : (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have hratio : (Real.pi : ℂ) / -b = (2 * Real.pi : ℂ) / w := by
    dsimp only [b]; field_simp [hw_ne]
  have hexp_eq : d - c ^ 2 / (4 * b) =
      (-1 / 2 * (((x - s * vg * t : ℝ) : ℂ) / w ^ (1 / 2 : ℂ)) ^ 2) + d := by
    rw [div_pow, hsq]; dsimp only [b, c]
    have hb_ne : -(w / 2) ≠ 0 := fun h ↦ hw_ne (by linear_combination -2 * h)
    field_simp [hw_ne, hb_ne]; rw [Complex.I_sq]; ring
  rw [hratio, ← hpow, hcoe, hexp_eq, Complex.exp_add]
  dsimp only [w, d]; push_cast; ring

/-- Uniform `O(t^{-1/2})` modulus bound on `gaussianWavePacket` for `α > 0`, `t ≥ 0`, `s = ±1`. -/
theorem norm_gaussianWavePacket_le {α : ℝ} (hα : 0 < α) (qc vp vg Γ x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ^ 2 = 1) :
    ‖gaussianWavePacket α qc vp vg Γ x t s‖ ≤
      2 * Real.sqrt Real.pi / Real.sqrt (|Γ| * t + 2 * α ^ 2) := by
  let w : ℂ := (2 * α ^ 2 : ℂ) + (s * Γ * t : ℂ) * Complex.I
  have hw_mk : w = ⟨2 * α ^ 2, s * Γ * t⟩ := by simpa [w] using gaussian_w_mk α s Γ t
  have hw_re : 0 < w.re := by rw [hw_mk]; positivity
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hsq : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow w (by decide)
  have hre_exp : (-1 / 2 * (((x - s * vg * t : ℝ) : ℂ) / w ^ (1 / 2 : ℂ)) ^ 2).re ≤ 0 := by
    rw [div_pow, hsq, show -1 / 2 * (((x - s * vg * t : ℝ) : ℂ) ^ 2 / w) =
      (((x - s * vg * t) ^ 2 : ℝ) : ℂ) * (-1 / 2 * w⁻¹) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.mul_re, Complex.inv_re]
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_im,
      Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (by linarith [div_nonneg hw_re.le (Complex.normSq_nonneg w)])
  have hexp1 : ‖Complex.exp (-1 / 2 * (((x - s * vg * t : ℝ) : ℂ) /
      w ^ (1 / 2 : ℂ)) ^ 2)‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre_exp
  have hexp2 : ‖Complex.exp (Complex.I * ((qc * (x - s * vp * t) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hnum : ‖(2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (2 * Real.pi) := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_nonneg (by positivity) (by norm_num),
      show (1 / 2 : ℂ).re = 1 / 2 by simp, Real.sqrt_eq_rpow]
  have hden : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, hsq]
  have hwnorm : ‖w‖ = Real.sqrt ((2 * α ^ 2) ^ 2 + (Γ * t) ^ 2) := by
    rw [hw_mk, Complex.norm_def, Complex.normSq_mk]; congr 1
    linear_combination (Γ * t) ^ 2 * hs
  have hsum_le : |Γ| * t + 2 * α ^ 2 ≤ Real.sqrt 2 * ‖w‖ := by
    rw [hwnorm, ← Real.sqrt_sq (by positivity : 0 ≤ |Γ| * t + 2 * α ^ 2),
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_
    have habs : (|Γ| * t) ^ 2 = (Γ * t) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
    nlinarith [sq_nonneg (2 * α ^ 2 - |Γ| * t)]
  have hsqrt_le : Real.sqrt (|Γ| * t + 2 * α ^ 2) ≤
    Real.sqrt (Real.sqrt 2) * ‖w ^ (1 / 2 : ℂ)‖ := by
    rw [hden, ← Real.sqrt_mul (Real.sqrt_nonneg 2)]; exact Real.sqrt_le_sqrt hsum_le
  have hc_le : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.sqrt 2) ≤ 2 * Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 : ℝ) * Real.sqrt Real.pi = Real.sqrt (4 * Real.pi) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.pi_pos]
  rw [gaussianWavePacket_eq hα.ne', norm_mul, norm_mul, norm_div, hnum, hexp2, mul_one]
  refine (mul_le_of_le_one_right (by positivity) hexp1).trans ?_
  have hden_pos : 0 < ‖w ^ (1 / 2 : ℂ)‖ := by
    rw [hden]; exact Real.sqrt_pos.mpr (norm_pos_iff.mpr hw_ne)
  have hsqrt_pos : 0 < Real.sqrt (|Γ| * t + 2 * α ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [mul_nonneg (abs_nonneg Γ) ht, pow_pos hα 2])
  rw [div_le_div_iff₀ hden_pos hsqrt_pos]
  calc Real.sqrt (2 * Real.pi) * Real.sqrt (|Γ| * t + 2 * α ^ 2)
      ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt (Real.sqrt 2)) * ‖w ^ (1 / 2 : ℂ)‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    _ ≤ (2 * Real.sqrt Real.pi) * ‖w ^ (1 / 2 : ℂ)‖ :=
        mul_le_mul_of_nonneg_right hc_le hden_pos.le

/-- Dispersion-induced `t → ∞` decay `(A.25)` of the Gaussian wave packet when `Γ ≠ 0`. -/
theorem tendsto_gaussianWavePacket_atTop {α : ℝ} (hα : 0 < α) (qc vp vg : ℝ)
    {Γ : ℝ} (hΓ : Γ ≠ 0) (x : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    Tendsto (fun t : ℝ ↦ gaussianWavePacket α qc vp vg Γ x t s) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun t : ℝ ↦ 2 * Real.sqrt Real.pi / Real.sqrt (|Γ| * t + 2 * α ^ 2))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact norm_gaussianWavePacket_le hα qc vp vg Γ x ht hs
  · have hlin : Tendsto (fun t : ℝ ↦ |Γ| * t + 2 * α ^ 2) atTop atTop :=
      (tendsto_id.const_mul_atTop (abs_pos.mpr hΓ)).atTop_add tendsto_const_nhds
    have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (|Γ| * t + 2 * α ^ 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hlin
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hsq).const_mul (2 * Real.sqrt Real.pi)

/-! ## Section 4: Asymptotic Standing Wave and Outgoing Radiation `(A.26)–(A.29)` -/

/-- Smooth (pole-cancelled) spectral envelope `(4 ω_s^2 - ω_q^2) R₀(q)` without the resonant
denominator factor at `q = ±2√2`. -/
noncomputable def radR0Res (A₀ q : ℝ) : ℝ :=
  3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
    (Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sinh (Real.pi * q / 2))

theorem radR0Res_def : radR0Res = fun A₀ q ↦ 3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
    (Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sinh (Real.pi * q / 2)) := by rfl

@[simp] theorem radR0Res_apply (A₀ q : ℝ) : radR0Res A₀ q =
    3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
      (Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sinh (Real.pi * q / 2)) := by rfl

theorem radR0Res_neg (A₀ q : ℝ) : radR0Res A₀ (-q) = -radR0Res A₀ q := by
  simp only [radR0Res_apply, neg_sq, omegaRad_neg, mul_neg, neg_div, Real.sinh_neg, div_neg]

theorem radR0_mul_res_eq_radR0Res {A₀ q : ℝ} (hq : q ^ 2 ≠ 8) :
    radR0 A₀ q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) = radR0Res A₀ q := by
  have hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 ≠ 0 := by
    rw [omegaShape_sq, omegaRad_sq]; intro h; exact hq (by linarith)
  rw [radR0_apply, radR0Res_apply]; field_simp [hres]

/-- Resonant test envelope multiplying `sin(Ω_q⁻ t) / (π Ω_q⁻)` in the third term of `(A.21)`. -/
noncomputable def radR2ThirdTermEnv (A₀ x t q : ℝ) : ℂ :=
  -Complex.I * (radR0Res A₀ q : ℂ) *
    ((-2 * Real.pi * t * omegaShape ^ 2 * Real.sinc (omegaPlus q * t) : ℝ) : ℂ) * etaRad q x

theorem radR2ThirdTermEnv_def : radR2ThirdTermEnv = fun A₀ x t q ↦
    -Complex.I * (radR0Res A₀ q : ℂ) *
      ((-2 * Real.pi * t * omegaShape ^ 2 * Real.sinc (omegaPlus q * t) : ℝ) : ℂ) *
      etaRad q x := by rfl

@[simp] theorem radR2ThirdTermEnv_apply (A₀ x t q : ℝ) : radR2ThirdTermEnv A₀ x t q =
    -Complex.I * (radR0Res A₀ q : ℂ) *
      ((-2 * Real.pi * t * omegaShape ^ 2 * Real.sinc (omegaPlus q * t) : ℝ) : ℂ) *
      etaRad q x := by rfl

/-- Asymptotic standing-wave approximation `(A.26)` of `R₂(x, t)`. -/
noncomputable def radR2Asymp (A₀ x t : ℝ) : ℝ :=
  9 * Real.pi * A₀ ^ 2 / (2 * Real.sqrt 8 * Real.sinh (Real.sqrt 2 * Real.pi)) *
      Real.sin (2 * Real.sqrt 3 * t) * Real.sin (2 * Real.sqrt 2 * x) +
    3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) *
      Real.sin (2 * Real.sqrt 3 * t) * Real.cos (2 * Real.sqrt 2 * x) * Real.tanh x -
    3 * Real.pi * A₀ ^ 2 / (2 * Real.sqrt 8 * Real.sinh (Real.sqrt 2 * Real.pi)) *
      Real.sin (2 * Real.sqrt 3 * t) * Real.sin (2 * Real.sqrt 2 * x) * Real.tanh x ^ 2

theorem radR2Asymp_def : radR2Asymp = fun A₀ x t ↦
    9 * Real.pi * A₀ ^ 2 / (2 * Real.sqrt 8 * Real.sinh (Real.sqrt 2 * Real.pi)) *
        Real.sin (2 * Real.sqrt 3 * t) * Real.sin (2 * Real.sqrt 2 * x) +
      3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) *
        Real.sin (2 * Real.sqrt 3 * t) * Real.cos (2 * Real.sqrt 2 * x) * Real.tanh x -
      3 * Real.pi * A₀ ^ 2 / (2 * Real.sqrt 8 * Real.sinh (Real.sqrt 2 * Real.pi)) *
        Real.sin (2 * Real.sqrt 3 * t) * Real.sin (2 * Real.sqrt 2 * x) * Real.tanh x ^ 2 := by rfl

@[simp] theorem radR2Asymp_apply (A₀ x t : ℝ) : radR2Asymp A₀ x t =
    9 * Real.pi * A₀ ^ 2 / (2 * Real.sqrt 8 * Real.sinh (Real.sqrt 2 * Real.pi)) *
        Real.sin (2 * Real.sqrt 3 * t) * Real.sin (2 * Real.sqrt 2 * x) +
      3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) *
        Real.sin (2 * Real.sqrt 3 * t) * Real.cos (2 * Real.sqrt 2 * x) * Real.tanh x -
      3 * Real.pi * A₀ ^ 2 / (2 * Real.sqrt 8 * Real.sinh (Real.sqrt 2 * Real.pi)) *
        Real.sin (2 * Real.sqrt 3 * t) * Real.sin (2 * Real.sqrt 2 * x) * Real.tanh x ^ 2 := by rfl

theorem radR2Asymp_neg_x (A₀ x t : ℝ) : radR2Asymp A₀ (-x) t = -radR2Asymp A₀ x t := by
  simp only [radR2Asymp_apply, mul_neg, Real.sin_neg, Real.cos_neg, Real.tanh_neg, neg_sq]; ring

/-- Dirac-delta evaluation of the third term of `(A.21)` at the resonant momenta `q = ±2√2`,
producing `(radR2Asymp A₀ x t : ℂ)` `(A.26)`. -/
theorem diracEval_radR2ThirdTermEnv (A₀ x t : ℝ) :
    (Real.sqrt 6 : ℂ) * (radR2ThirdTermEnv A₀ x t (2 * Real.sqrt 2) +
      radR2ThirdTermEnv A₀ x t (-(2 * Real.sqrt 2))) = (radR2Asymp A₀ x t : ℂ) := by
  set qr : ℝ := 2 * Real.sqrt 2
  have hqr_sq : qr ^ 2 = 8 := by
    dsimp only [qr]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt9 : Real.sqrt (qr ^ 2 + 1) = 3 := by
    rw [hqr_sq, show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad : omegaRad qr = 2 * Real.sqrt 3 := by rw [omegaRad_res_pos, omegaShape_def]
  have hsh_pos : Real.pi * qr / 2 = Real.sqrt 2 * Real.pi := by dsimp only [qr]; ring
  have hsh_ne : Real.sinh (Real.sqrt 2 * Real.pi) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos).ne'
  have hR0_pos : radR0Res A₀ qr =
      3 * A₀ ^ 2 / (8 * Real.sqrt 3 * Real.sinh (Real.sqrt 2 * Real.pi)) := by
    rw [radR0Res_apply, hsqrt9, hqr_sq, hrad, hsh_pos]
    field_simp [hsh_ne, (by positivity : Real.sqrt 3 ≠ 0)]; ring
  have hsinc_pos : t * Real.sinc (omegaPlus qr * t) =
      Real.sin (2 * Real.sqrt 3 * t) / (2 * Real.sqrt 3) := by
    rw [t_mul_sinc_omegaPlus, omegaPlus_res_pos, omegaShape_def]
  have heta_diff : etaRad qr x - etaRad (-qr) x =
      Complex.I * ((2 * (etaRad qr x).im : ℝ) : ℂ) := by
    rw [etaRad_neg_eq_conj, Complex.sub_conj]; push_cast; ring
  have him : (etaRad qr x).im =
      (-9 * Real.sin (2 * Real.sqrt 2 * x) -
        6 * Real.sqrt 2 * Real.tanh x * Real.cos (2 * Real.sqrt 2 * x) +
        3 * Real.tanh x ^ 2 * Real.sin (2 * Real.sqrt 2 * x)) / (6 * Real.sqrt 3) := by
    rw [im_etaRad, hqr_sq, show ((8 + 1 : ℝ) * (8 + 4)) = 6 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    dsimp only [qr]; ring
  have hfactor : radR2ThirdTermEnv A₀ x t qr + radR2ThirdTermEnv A₀ x t (-qr) =
      -Complex.I * (radR0Res A₀ qr : ℂ) *
        ((-2 * Real.pi * omegaShape ^ 2 * (t * Real.sinc (omegaPlus qr * t)) : ℝ) : ℂ) *
        (etaRad qr x - etaRad (-qr) x) := by
    simp only [radR2ThirdTermEnv_apply, radR0Res_neg, omegaPlus_neg]; push_cast; ring
  rw [hfactor, heta_diff, hR0_pos, hsinc_pos, omegaShape_sq, him, radR2Asymp_apply,
    show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num, sqrt8_eq]
  have hs2C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs2C3 : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
    linear_combination (Real.sqrt 2 : ℂ) * hs2C
  have hs3C : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  push_cast
  field_simp [(by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0) : (Real.sqrt 3 : ℂ) ≠ 0),
    (by exact_mod_cast hsh_ne : (Real.sinh (Real.sqrt 2 * Real.pi) : ℂ) ≠ 0),
    (by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0) : (Real.sqrt 2 : ℂ) ≠ 0)]
  ring_nf
  rw [hs2C3, hs2C, hs3C, Complex.I_sq]; ring

/-- Asymptotic radiation phase shift `δ = arctan(√2)` from `(A.28)`. -/
noncomputable def radPhaseShift : ℝ := Real.arctan (Real.sqrt 2)

theorem radPhaseShift_def : radPhaseShift = Real.arctan (Real.sqrt 2) := by rfl

theorem cos_radPhaseShift : Real.cos radPhaseShift = 1 / Real.sqrt 3 := by
  rw [radPhaseShift_def, Real.cos_arctan, Real.sq_sqrt (by norm_num)]; norm_num

theorem sin_radPhaseShift : Real.sin radPhaseShift = Real.sqrt 2 / Real.sqrt 3 := by
  rw [radPhaseShift_def, Real.sin_arctan, Real.sq_sqrt (by norm_num)]; norm_num

/-- Top-sign asymptotic standing wave `(A.27)` matching `radR2Asymp` as `x → +∞`. -/
noncomputable def radR2StandingTop (A₀ x t : ℝ) : ℝ :=
  3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
    (Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * |x| - radPhaseShift) -
      Real.cos (2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * |x| + radPhaseShift))

theorem radR2StandingTop_def : radR2StandingTop = fun A₀ x t ↦
    3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
      (Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * |x| - radPhaseShift) -
        Real.cos (2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * |x| + radPhaseShift)) := by rfl

@[simp] theorem radR2StandingTop_apply (A₀ x t : ℝ) : radR2StandingTop A₀ x t =
    3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
      (Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * |x| - radPhaseShift) -
        Real.cos (2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * |x| + radPhaseShift)) := by rfl

/-- Bottom-sign asymptotic standing wave `(A.27)` matching `radR2Asymp` as `x → -∞`. -/
noncomputable def radR2StandingBot (A₀ x t : ℝ) : ℝ :=
  3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
    (Real.cos (2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * |x| + radPhaseShift) -
      Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * |x| - radPhaseShift))

theorem radR2StandingBot_def : radR2StandingBot = fun A₀ x t ↦
    3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
      (Real.cos (2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * |x| + radPhaseShift) -
        Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * |x| - radPhaseShift)) := by rfl

@[simp] theorem radR2StandingBot_apply (A₀ x t : ℝ) : radR2StandingBot A₀ x t =
    3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
      (Real.cos (2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * |x| + radPhaseShift) -
        Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * |x| - radPhaseShift)) := by rfl

theorem radR2StandingBot_eq_neg_top (A₀ x t : ℝ) :
    radR2StandingBot A₀ x t = -radR2StandingTop A₀ x t := by
  rw [radR2StandingBot_apply, radR2StandingTop_apply]; ring

private lemma radR2StandingTop_eq_trig {A₀ x t : ℝ} (hx : 0 ≤ x) :
    radR2StandingTop A₀ x t =
      3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) *
        Real.sin (2 * Real.sqrt 3 * t) *
        (2 / Real.sqrt 8 * Real.sin (2 * Real.sqrt 2 * x) + Real.cos (2 * Real.sqrt 2 * x)) := by
  rw [radR2StandingTop_apply, abs_of_nonneg hx]
  have hcos : Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x - radPhaseShift) -
      Real.cos (2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * x + radPhaseShift) =
      2 * Real.sin (2 * Real.sqrt 3 * t) * Real.sin (2 * Real.sqrt 2 * x + radPhaseShift) := by
    rw [show 2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x - radPhaseShift =
        2 * Real.sqrt 3 * t - (2 * Real.sqrt 2 * x + radPhaseShift) by ring,
      show 2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * x + radPhaseShift =
        2 * Real.sqrt 3 * t + (2 * Real.sqrt 2 * x + radPhaseShift) by ring]
    exact (Real.two_mul_sin_mul_sin (2 * Real.sqrt 3 * t)
      (2 * Real.sqrt 2 * x + radPhaseShift)).symm
  rw [hcos, Real.sin_add, cos_radPhaseShift, sin_radPhaseShift, Real.sqrt_div (by norm_num) 8]
  field_simp [(by positivity : Real.sqrt 3 ≠ 0), (by positivity : Real.sqrt 8 ≠ 0)]
  rw [sqrt8_eq]; ring

/-- Asymptotic convergence of `radR2Asymp` to the top-sign standing wave `(A.27)` as `x → +∞`. -/
theorem tendsto_radR2Asymp_sub_standingTop (A₀ t : ℝ) :
    Tendsto (fun x : ℝ ↦ radR2Asymp A₀ x t - radR2StandingTop A₀ x t) atTop (𝓝 0) := by
  have hev : (fun x : ℝ ↦ radR2Asymp A₀ x t - radR2StandingTop A₀ x t) =ᶠ[atTop]
      fun x : ℝ ↦ 3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) *
        Real.sin (2 * Real.sqrt 3 * t) *
        (Real.sin (2 * Real.sqrt 2 * x) / Real.sqrt 8 * (1 - Real.tanh x ^ 2) +
          Real.cos (2 * Real.sqrt 2 * x) * (Real.tanh x - 1)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [radR2StandingTop_eq_trig hx, radR2Asymp_apply]; ring
  rw [tendsto_congr' hev]
  set K : ℝ := |3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) *
    Real.sin (2 * Real.sqrt 3 * t)|
  refine squeeze_zero_norm
    (a := fun x : ℝ ↦ K * (1 / Real.sqrt 8 * |1 - Real.tanh x ^ 2| + |Real.tanh x - 1|))
    (fun x ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |Real.sin (2 * Real.sqrt 2 * x) / Real.sqrt 8 * (1 - Real.tanh x ^ 2)| ≤
        1 / Real.sqrt 8 * |1 - Real.tanh x ^ 2| := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 8)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) (abs_nonneg _)
    have h2 : |Real.cos (2 * Real.sqrt 2 * x) * (Real.tanh x - 1)| ≤ |Real.tanh x - 1| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have hlim1 : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt 8 * |1 - Real.tanh x ^ 2|) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_tanh_atTop.pow 2)).abs).const_mul (1 / Real.sqrt 8)
    have hlim2 : Tendsto (fun x : ℝ ↦ |Real.tanh x - 1|) atTop (𝓝 0) := by
      simpa using (Real.tendsto_tanh_atTop.sub_const 1).abs
    simpa only [add_zero, mul_zero] using (hlim1.add hlim2).const_mul K

/-- Asymptotic convergence of `radR2Asymp` to the bottom-sign standing wave `(A.27)` as `x → -∞`. -/
theorem tendsto_radR2Asymp_sub_standingBot (A₀ t : ℝ) :
    Tendsto (fun x : ℝ ↦ radR2Asymp A₀ x t - radR2StandingBot A₀ x t) atBot (𝓝 0) := by
  have heq : (fun x : ℝ ↦ radR2Asymp A₀ x t - radR2StandingBot A₀ x t) =
      fun x : ℝ ↦ -(radR2Asymp A₀ (-x) t - radR2StandingTop A₀ (-x) t) := by
    ext x
    rw [radR2Asymp_neg_x, radR2StandingBot_eq_neg_top, radR2StandingTop_apply,
      radR2StandingTop_apply, abs_neg]; ring
  rw [heq]
  simpa using ((tendsto_radR2Asymp_sub_standingTop A₀ t).comp tendsto_neg_atBot_atTop).neg

theorem asymptoticOutgoingWave_eq_cos_radPhaseShift (A₀ x t : ℝ) :
    asymptoticOutgoingWave A₀ x t =
      3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
        Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x - radPhaseShift) := by
  rw [asymptoticOutgoingWave_apply, radPhaseShift_def]

/-- Outgoing radiation wave `(A.29)` / `(3.11)` extracted as the positive-direction component of
the standing wave `(A.27)` for `x ≥ 0`. -/
theorem radR2StandingTop_eq_outgoing_sub {A₀ x t : ℝ} (hx : 0 ≤ x) :
    radR2StandingTop A₀ x t = asymptoticOutgoingWave A₀ x t -
      3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
        Real.cos (2 * Real.sqrt 3 * t + 2 * Real.sqrt 2 * x + radPhaseShift) := by
  rw [radR2StandingTop_apply, abs_of_nonneg hx, asymptoticOutgoingWave_eq_cos_radPhaseShift]; ring

end Papers.arxiv_2305_00497
