module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Normalized Gompertz
   wavelets and their application", arXiv:2307.01867, https://arxiv.org/abs/2307.01867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01867.GompertzDeriv
public import Papers.arxiv_2307_01867.WaveletGeneral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Probability.Distributions.Gumbel.PDF

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gumbel.Transforms

/-!
# Second-Order Gompertz Mother Wavelet (Section 3.2)

Formalization of Section 3.2 (`Gompertz_G_Rzadkowski.tex`, lines 178–253) and Dwight's Mellin–sinh
table integrals `860.502` and `860.509` (line 310) of Grzegorz Rządkowski, *"Normalized Gompertz
wavelets and their application"* (`arXiv:2307.01867`):

- The standardized Gompertz function `stdGompertz` (`x(t) = exp(-exp(-t))`), its first derivative
  `stdGompertzDeriv1` (`x'(t) = exp(-exp(-t)) exp(-t)`), and its second derivative
  `stdGompertzDeriv2` (`x''(t) = exp(-exp(-t)) exp(-t) (exp(-t) - 1)`, Eq. `(3c)`).
- Integral identities `(3d)`–`(3f)`: `∫ x'' = 0`, `∫ |x''| = 2 / e`, and `∫ (x'')² = 1 / 8`.
- The normalized second-order Gompertz mother wavelet `gompertzWavelet2`
  (`ψ₂(t) = 2√2 x''(t)`, Eq. `(3g)`), its `L¹(ℝ) ∩ L²(ℝ)` membership, zero mean, `L¹` norm
  `4√2 / e`, and unit `L²` norm.
- Unitary Fourier transforms `(3j)` and `(3m)`: `𝓕_u(x')(ξ) = (2π)⁻¹/² Γ(1 + iξ)`,
  `𝓕_u(x'')(ξ) = (iξ / √(2π)) Γ(1 + iξ)`, and `𝓕_u(ψ₂)(ξ) = (2iξ / √π) Γ(1 + iξ)`.
- Gamma reflection modulus `(3k)`: `‖Γ(1 + iξ)‖² = πξ / sinh(πξ)` for `ξ ≠ 0`.
- Dwight's Mellin–sinh integrals `860.509` (`integral_rpow_div_sinh_Ioi`) and `860.502`
  (`integral_sq_div_sinh_Ioi`), yielding admissibility `IsAdmissibleWavelet gompertzWavelet2` and
  closed-form admissibility constant `C_{ψ₂} = 56 ζ(3) / π²` (Eq. `(3n)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal FourierTransform ProbabilityTheory

namespace Papers.arxiv_2307_01867

/-! ### Standardized Gompertz Function and Derivatives `(3c)` -/

/-- The standardized Gompertz function `x(t) = exp(-exp(-t))` with parameters `xMax = 1`, `s = 1`,
and `t₀ = 0` (Section 3.2, line 179 of `arXiv:2307.01867`). -/
def stdGompertz (t : ℝ) : ℝ :=
  gompertzFun 1 1 0 t

/-- Explicit formula `stdGompertz t = exp(-exp(-t))`. -/
@[simp]
theorem stdGompertz_apply (t : ℝ) : stdGompertz t = Real.exp (-Real.exp (-t)) := by
  simp [stdGompertz, gompertzFun_apply]

/-- First derivative `x'(t) = exp(-exp(-t)) * exp(-t)` of the standardized Gompertz function
(Section 3.2, line 180 of `arXiv:2307.01867`). -/
def stdGompertzDeriv1 (t : ℝ) : ℝ :=
  Real.exp (-Real.exp (-t)) * Real.exp (-t)

/-- Definitional unfolding of `stdGompertzDeriv1`. -/
@[simp]
theorem stdGompertzDeriv1_apply (t : ℝ) :
    stdGompertzDeriv1 t = Real.exp (-Real.exp (-t)) * Real.exp (-t) :=
  rfl

/-- `stdGompertz` has derivative `stdGompertzDeriv1 t` at every `t : ℝ`. -/
theorem hasDerivAt_stdGompertz (t : ℝ) :
    HasDerivAt stdGompertz (stdGompertzDeriv1 t) t := by
  have heq : stdGompertz = gompertzFun 1 1 0 := rfl
  rw [heq]
  refine (hasDerivAt_gompertzFun 1 1 0 t).congr_deriv ?_
  simp [gompertzFun_apply, stdGompertzDeriv1_apply]

/-- `deriv stdGompertz t = stdGompertzDeriv1 t` (Section 3.2, line 180). -/
@[simp]
theorem deriv_stdGompertz (t : ℝ) : deriv stdGompertz t = stdGompertzDeriv1 t :=
  (hasDerivAt_stdGompertz t).deriv

/-- `stdGompertzDeriv1` coincides with the standard Gumbel probability density function
`gumbelPDFReal 0 1` (Section 3.2, line 185). -/
theorem stdGompertzDeriv1_eq_gumbelPDFReal (t : ℝ) :
    stdGompertzDeriv1 t = TauCeti.Probability.gumbelPDFReal 0 1 t := by
  rw [TauCeti.Probability.gumbelPDFReal_of_pos zero_lt_one 0 t]
  simp [stdGompertzDeriv1_apply, sub_zero, div_one, mul_comm]

/-- `stdGompertzDeriv1` is integrable on `ℝ`. -/
theorem integrable_stdGompertzDeriv1 : Integrable stdGompertzDeriv1 := by
  have heq : stdGompertzDeriv1 = TauCeti.Probability.gumbelPDFReal 0 1 :=
    funext stdGompertzDeriv1_eq_gumbelPDFReal
  rw [heq]
  exact TauCeti.Probability.integrable_gumbelPDFReal 0 1

/-- The standard Gompertz first derivative integrates to `1` over `ℝ`. -/
theorem integral_stdGompertzDeriv1 : ∫ t : ℝ, stdGompertzDeriv1 t = 1 := by
  have heq : stdGompertzDeriv1 = TauCeti.Probability.gumbelPDFReal 0 1 :=
    funext stdGompertzDeriv1_eq_gumbelPDFReal
  rw [heq]
  exact TauCeti.Probability.integral_gumbelPDFReal_eq_one zero_lt_one 0

/-- Second derivative `x''(t) = exp(-exp(-t)) * exp(-t) * (exp(-t) - 1)` of the standardized
Gompertz function (Section 3.2, Eq. `(3c)` of `arXiv:2307.01867`). -/
def stdGompertzDeriv2 (t : ℝ) : ℝ :=
  Real.exp (-Real.exp (-t)) * Real.exp (-t) * (Real.exp (-t) - 1)

/-- Definitional unfolding of `stdGompertzDeriv2`. -/
@[simp]
theorem stdGompertzDeriv2_apply (t : ℝ) :
    stdGompertzDeriv2 t = Real.exp (-Real.exp (-t)) * Real.exp (-t) * (Real.exp (-t) - 1) :=
  rfl

/-- `stdGompertzDeriv1` has derivative `stdGompertzDeriv2 t` at every `t : ℝ`. -/
theorem hasDerivAt_stdGompertzDeriv1 (t : ℝ) :
    HasDerivAt stdGompertzDeriv1 (stdGompertzDeriv2 t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-Real.exp (-u))) (stdGompertzDeriv1 t) t := by
    have h0 := hasDerivAt_stdGompertz t
    have heq0 : stdGompertz = fun u : ℝ ↦ Real.exp (-Real.exp (-u)) := by
      ext u; exact stdGompertz_apply u
    rwa [heq0] at h0
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg' t).exp
  have heq : stdGompertzDeriv1 = fun u : ℝ ↦ Real.exp (-Real.exp (-u)) * Real.exp (-u) := rfl
  rw [heq]
  refine (h1.mul h2).congr_deriv ?_
  simp only [stdGompertzDeriv1_apply, stdGompertzDeriv2_apply]
  ring

/-- `iteratedDeriv 2 stdGompertz t = stdGompertzDeriv2 t` (Section 3.2, Eq. `(3c)`). -/
@[simp]
theorem iteratedDeriv_two_stdGompertz (t : ℝ) :
    iteratedDeriv 2 stdGompertz t = stdGompertzDeriv2 t := by
  have heq : stdGompertz = gompertzFun 1 1 0 := rfl
  rw [heq, iteratedDeriv_two_gompertzFun zero_lt_one 1 0 t,
    log_div_gompertzFun zero_lt_one 1 0 t]
  simp only [gompertzFun_apply, stdGompertzDeriv2_apply, sub_zero, neg_mul, one_mul, one_pow]
  ring

/-! ### Asymptotic Helpers and Integral Identities `(3d)`–`(3f)` -/

private lemma integrableOn_Iic_deriv_of_nonneg' {g g' : ℝ → ℝ} {a l : ℝ}
    (hderiv : ∀ x ∈ Iic a, HasDerivAt g (g' x) x) (g'pos : ∀ x ∈ Iio a, 0 ≤ g' x)
    (hg : Tendsto g atBot (𝓝 l)) : IntegrableOn g' (Iic a) := by
  have hderiv_ref : ∀ x ∈ Ici (-a), HasDerivAt (fun u : ℝ ↦ -g (-u)) (g' (-x)) x := by
    intro x hx
    have hx' : -x ∈ Iic a := by
      rw [mem_Iic]
      linarith [mem_Ici.mp hx]
    have hcomp := ((hderiv (-x) hx').scomp x (hasDerivAt_neg' x)).neg
    refine hcomp.congr_deriv ?_
    simp
  have hg_ref : Tendsto (fun u : ℝ ↦ -g (-u)) atTop (𝓝 (-l)) :=
    (hg.comp tendsto_neg_atTop_atBot).neg
  have hIoi : IntegrableOn (fun u : ℝ ↦ g' (-u)) (Ioi (-a)) := by
    refine integrableOn_Ioi_deriv_of_nonneg' hderiv_ref (fun x hx ↦ ?_) hg_ref
    refine g'pos (-x) ?_
    rw [mem_Iio]
    linarith [mem_Ioi.mp hx]
  have hIio : IntegrableOn g' (Iio a) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Iio a) (f := g')
    have hpre : Neg.neg ⁻¹' (Iio a) = Ioi (-a) := by
      ext x
      simp
    rw [hpre] at hmp
    exact hmp.mp hIoi
  exact hIio.congr_set_ae Iio_ae_eq_Iic.symm

private lemma tendsto_exp_neg_exp_mul_exp_neg_pow_atTop (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-Real.exp (-t)) * (Real.exp (-t)) ^ k)
      atTop (𝓝 (if k = 0 then 1 else 0)) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-Real.exp (-t))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
      simpa using hexp0.neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  cases k with
  | zero =>
    simpa using hexp1
  | succ m =>
    have hpow : Tendsto (fun t : ℝ ↦ (Real.exp (-t)) ^ (m + 1)) atTop (𝓝 0) := by
      simpa [zero_pow (Nat.succ_ne_zero m)] using hexp0.pow (m + 1)
    simpa using hexp1.mul hpow

private lemma tendsto_exp_neg_exp_mul_exp_neg_pow_atBot (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-Real.exp (-t)) * (Real.exp (-t)) ^ k) atBot (𝓝 0) := by
  have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atBot atTop :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  have h0 : Tendsto (fun t : ℝ ↦ (Real.exp (-t)) ^ k * Real.exp (-Real.exp (-t))) atBot (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hexp_top
  refine h0.congr fun t ↦ ?_
  ring

private lemma tendsto_stdGompertzDeriv1_atTop :
    Tendsto stdGompertzDeriv1 atTop (𝓝 0) := by
  have h := tendsto_exp_neg_exp_mul_exp_neg_pow_atTop 1
  simp only [Nat.one_ne_zero, ↓reduceIte, pow_one] at h
  exact h

private lemma tendsto_stdGompertzDeriv1_atBot :
    Tendsto stdGompertzDeriv1 atBot (𝓝 0) := by
  have h := tendsto_exp_neg_exp_mul_exp_neg_pow_atBot 1
  simp only [pow_one] at h
  exact h

private lemma integrableOn_stdGompertzDeriv2_Iic :
    IntegrableOn stdGompertzDeriv2 (Iic (0 : ℝ)) := by
  refine integrableOn_Iic_deriv_of_nonneg'
    (fun t _ ↦ hasDerivAt_stdGompertzDeriv1 t) (fun t ht ↦ ?_) tendsto_stdGompertzDeriv1_atBot
  have hle : (0 : ℝ) ≤ -t := by linarith [mem_Iio.mp ht]
  have h1 : 1 ≤ Real.exp (-t) := Real.one_le_exp hle
  simp only [stdGompertzDeriv2_apply]
  positivity

private lemma integrableOn_stdGompertzDeriv2_Ioi :
    IntegrableOn stdGompertzDeriv2 (Ioi (0 : ℝ)) := by
  have hneg : IntegrableOn (fun t : ℝ ↦ -stdGompertzDeriv2 t) (Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_deriv_of_nonneg'
      (fun t _ ↦ (hasDerivAt_stdGompertzDeriv1 t).neg)
      (fun t ht ↦ ?_) tendsto_stdGompertzDeriv1_atTop.neg
    have hlt : -t ≤ 0 := by linarith [mem_Ioi.mp ht]
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr hlt
    have hsub : 0 ≤ 1 - Real.exp (-t) := by linarith
    have heq : -stdGompertzDeriv2 t =
        Real.exp (-Real.exp (-t)) * Real.exp (-t) * (1 - Real.exp (-t)) := by
      simp only [stdGompertzDeriv2_apply]; ring
    rw [heq]
    positivity
  have hneg2 := hneg.neg
  refine hneg2.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

/-- `stdGompertzDeriv2` is integrable on `ℝ`. -/
theorem integrable_stdGompertzDeriv2 : Integrable stdGompertzDeriv2 := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact integrableOn_stdGompertzDeriv2_Iic.union integrableOn_stdGompertzDeriv2_Ioi

/-- Integral identity `(3d)`: `∫ t, x''(t) dt = 0` (Section 3.2, Eq. `(3d)`). -/
theorem integral_stdGompertzDeriv2 : ∫ t : ℝ, stdGompertzDeriv2 t = 0 := by
  have h := integral_of_hasDerivAt_of_tendsto hasDerivAt_stdGompertzDeriv1
    integrable_stdGompertzDeriv2 tendsto_stdGompertzDeriv1_atBot tendsto_stdGompertzDeriv1_atTop
  simpa using h

/-- Integral identity `(3e)`: `∫ t, |x''(t)| dt = 2 / exp 1` (Section 3.2, Eq. `(3e)`). -/
theorem integral_abs_stdGompertzDeriv2 :
    ∫ t : ℝ, |stdGompertzDeriv2 t| = 2 / Real.exp 1 := by
  have hint_abs : Integrable (fun t : ℝ ↦ |stdGompertzDeriv2 t|) :=
    integrable_stdGompertzDeriv2.norm
  have hsplit : ∫ t : ℝ, |stdGompertzDeriv2 t| =
      (∫ t in Iic (0 : ℝ), |stdGompertzDeriv2 t|) +
        ∫ t in Ioi (0 : ℝ), |stdGompertzDeriv2 t| := by
    rw [← setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1 hx2)
      measurableSet_Ioi hint_abs.integrableOn hint_abs.integrableOn, Iic_union_Ioi,
      setIntegral_univ]
  have hIic_eq : ∫ t in Iic (0 : ℝ), |stdGompertzDeriv2 t| =
      ∫ t in Iic (0 : ℝ), stdGompertzDeriv2 t := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
    have hle : (0 : ℝ) ≤ -t := by linarith [mem_Iic.mp ht]
    have h1 : 1 ≤ Real.exp (-t) := Real.one_le_exp hle
    rw [abs_of_nonneg]
    simp only [stdGompertzDeriv2_apply]
    positivity
  have hIoi_eq : ∫ t in Ioi (0 : ℝ), |stdGompertzDeriv2 t| =
      ∫ t in Ioi (0 : ℝ), -stdGompertzDeriv2 t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hlt : -t ≤ 0 := by linarith [mem_Ioi.mp ht]
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr hlt
    have hnonpos : stdGompertzDeriv2 t ≤ 0 := by
      simp only [stdGompertzDeriv2_apply]
      have hsub : Real.exp (-t) - 1 ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
    exact abs_of_nonpos hnonpos
  have hIic_val : ∫ t in Iic (0 : ℝ), stdGompertzDeriv2 t = (Real.exp 1)⁻¹ := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hasDerivAt_stdGompertzDeriv1 t) integrableOn_stdGompertzDeriv2_Iic
      tendsto_stdGompertzDeriv1_atBot
    simpa [stdGompertzDeriv1_apply, Real.exp_neg] using h
  have hIoi_val : ∫ t in Ioi (0 : ℝ), -stdGompertzDeriv2 t = (Real.exp 1)⁻¹ := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ (hasDerivAt_stdGompertzDeriv1 t).neg) integrableOn_stdGompertzDeriv2_Ioi.neg
      tendsto_stdGompertzDeriv1_atTop.neg
    simpa [stdGompertzDeriv1_apply, Real.exp_neg] using h
  rw [hsplit, hIic_eq, hIoi_eq, hIic_val, hIoi_val, div_eq_mul_inv]
  ring

private def sqAntideriv (t : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (Real.exp (-t)) ^ 3 - (1 / 4 : ℝ) * (Real.exp (-t)) ^ 2 +
    (1 / 4 : ℝ) * Real.exp (-t) + (1 / 8 : ℝ)) * Real.exp (-2 * Real.exp (-t))

private lemma hasDerivAt_sqAntideriv (t : ℝ) :
    HasDerivAt sqAntideriv ((stdGompertzDeriv2 t) ^ 2) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg' t).exp
  have hu3 : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s)) ^ 3)
      ((3 * (Real.exp (-t)) ^ 2) * (-Real.exp (-t))) t :=
    hu.pow 3
  have hu2 : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s)) ^ 2)
      ((2 * (Real.exp (-t)) ^ 1) * (-Real.exp (-t))) t :=
    hu.pow 2
  have hp : HasDerivAt (fun s : ℝ ↦
      (1 / 2 : ℝ) * (Real.exp (-s)) ^ 3 - (1 / 4 : ℝ) * (Real.exp (-s)) ^ 2 +
        (1 / 4 : ℝ) * Real.exp (-s) + (1 / 8 : ℝ))
      (((3 / 2 : ℝ) * (Real.exp (-t)) ^ 2 - (1 / 2 : ℝ) * Real.exp (-t) + (1 / 4 : ℝ)) *
        (-Real.exp (-t))) t := by
    refine (((hu3.const_mul (1 / 2 : ℝ)).sub (hu2.const_mul (1 / 4 : ℝ))).add
      (hu.const_mul (1 / 4 : ℝ))).add_const (1 / 8 : ℝ) |>.congr_deriv ?_
    ring
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * Real.exp (-s)))
      (Real.exp (-2 * Real.exp (-t)) * (-2 * (-Real.exp (-t)))) t :=
    ((hu.const_mul (-2 : ℝ)).exp)
  have hdef : sqAntideriv = fun s : ℝ ↦
      ((1 / 2 : ℝ) * (Real.exp (-s)) ^ 3 - (1 / 4 : ℝ) * (Real.exp (-s)) ^ 2 +
        (1 / 4 : ℝ) * Real.exp (-s) + (1 / 8 : ℝ)) * Real.exp (-2 * Real.exp (-s)) := rfl
  rw [hdef]
  refine (hp.mul he).congr_deriv ?_
  have hexp2 : (Real.exp (-Real.exp (-t))) ^ 2 = Real.exp (-2 * Real.exp (-t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [stdGompertzDeriv2_apply, mul_pow, hexp2]
  ring

private lemma tendsto_exp_neg_two_exp_mul_pow_atTop (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-2 * Real.exp (-t)) * (Real.exp (-t)) ^ k)
      atTop (𝓝 (if k = 0 then 1 else 0)) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * Real.exp (-t))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ -2 * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using hexp0.const_mul (-2 : ℝ)
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  cases k with
  | zero => simpa using hexp1
  | succ m =>
    have hpow : Tendsto (fun t : ℝ ↦ (Real.exp (-t)) ^ (m + 1)) atTop (𝓝 0) := by
      simpa [zero_pow (Nat.succ_ne_zero m)] using hexp0.pow (m + 1)
    simpa using hexp1.mul hpow

private lemma tendsto_exp_neg_two_exp_mul_pow_atBot (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-2 * Real.exp (-t)) * (Real.exp (-t)) ^ k) atBot (𝓝 0) := by
  have hexp_top : Tendsto (fun t : ℝ ↦ 2 * Real.exp (-t)) atBot atTop :=
    Tendsto.const_mul_atTop two_pos (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  have h0 : Tendsto (fun t : ℝ ↦ (2 * Real.exp (-t)) ^ k * Real.exp (-(2 * Real.exp (-t))))
      atBot (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hexp_top
  have h1 : Tendsto (fun t : ℝ ↦ ((2 : ℝ)⁻¹) ^ k *
      ((2 * Real.exp (-t)) ^ k * Real.exp (-(2 * Real.exp (-t))))) atBot (𝓝 0) := by
    simpa using h0.const_mul (((2 : ℝ)⁻¹) ^ k)
  refine h1.congr fun t ↦ ?_
  calc ((2 : ℝ)⁻¹) ^ k * ((2 * Real.exp (-t)) ^ k * Real.exp (-(2 * Real.exp (-t))))
      = (((2 : ℝ)⁻¹ * (2 * Real.exp (-t))) ^ k) * Real.exp (-2 * Real.exp (-t)) := by
        rw [← mul_assoc, ← mul_pow, neg_mul]
    _ = Real.exp (-2 * Real.exp (-t)) * (Real.exp (-t)) ^ k := by
        rw [inv_mul_cancel_left₀ two_ne_zero, mul_comm]

private lemma tendsto_sqAntideriv_atTop : Tendsto sqAntideriv atTop (𝓝 (1 / 8)) := by
  have h3 := (tendsto_exp_neg_two_exp_mul_pow_atTop 3).const_mul (1 / 2 : ℝ)
  have h2 := (tendsto_exp_neg_two_exp_mul_pow_atTop 2).const_mul (1 / 4 : ℝ)
  have h1 := (tendsto_exp_neg_two_exp_mul_pow_atTop 1).const_mul (1 / 4 : ℝ)
  have h0 := (tendsto_exp_neg_two_exp_mul_pow_atTop 0).const_mul (1 / 8 : ℝ)
  have hcomb := ((h3.sub h2).add h1).add h0
  simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, sub_zero, add_zero, zero_add, mul_one] at hcomb
  refine hcomb.congr fun t ↦ ?_
  simp only [sqAntideriv]
  ring

private lemma tendsto_sqAntideriv_atBot : Tendsto sqAntideriv atBot (𝓝 0) := by
  have h3 := (tendsto_exp_neg_two_exp_mul_pow_atBot 3).const_mul (1 / 2 : ℝ)
  have h2 := (tendsto_exp_neg_two_exp_mul_pow_atBot 2).const_mul (1 / 4 : ℝ)
  have h1 := (tendsto_exp_neg_two_exp_mul_pow_atBot 1).const_mul (1 / 4 : ℝ)
  have h0 := (tendsto_exp_neg_two_exp_mul_pow_atBot 0).const_mul (1 / 8 : ℝ)
  have hcomb := ((h3.sub h2).add h1).add h0
  simp only [mul_zero, sub_zero, add_zero] at hcomb
  refine hcomb.congr fun t ↦ ?_
  simp only [sqAntideriv]
  ring

/-- `t ↦ (stdGompertzDeriv2 t) ^ 2` is integrable on `ℝ`. -/
theorem integrable_sq_stdGompertzDeriv2 : Integrable (fun t : ℝ ↦ (stdGompertzDeriv2 t) ^ 2) := by
  have hIic : IntegrableOn (fun t : ℝ ↦ (stdGompertzDeriv2 t) ^ 2) (Iic (0 : ℝ)) :=
    integrableOn_Iic_deriv_of_nonneg'
      (fun t _ ↦ hasDerivAt_sqAntideriv t) (fun t _ ↦ sq_nonneg _) tendsto_sqAntideriv_atBot
  have hIoi : IntegrableOn (fun t : ℝ ↦ (stdGompertzDeriv2 t) ^ 2) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun t _ ↦ hasDerivAt_sqAntideriv t) (fun t _ ↦ sq_nonneg _) tendsto_sqAntideriv_atTop
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Integral identity `(3f)`: `∫ t, (x''(t))² dt = 1 / 8` (Section 3.2, Eq. `(3f)`). -/
theorem integral_sq_stdGompertzDeriv2 : ∫ t : ℝ, (stdGompertzDeriv2 t) ^ 2 = 1 / 8 := by
  have h := integral_of_hasDerivAt_of_tendsto hasDerivAt_sqAntideriv
    integrable_sq_stdGompertzDeriv2 tendsto_sqAntideriv_atBot tendsto_sqAntideriv_atTop
  simpa using h

/-! ### Second-Order Gompertz Mother Wavelet `ψ₂` `(3g)` -/

/-- The normalized second-order Gompertz mother wavelet
`ψ₂(t) = 2√2 x''(t) = 2√2 exp(-exp(-t)) exp(-t) (exp(-t) - 1)`
(Section 3.2, Eq. `(3g)` of `arXiv:2307.01867`). -/
def gompertzWavelet2 (t : ℝ) : ℝ :=
  2 * Real.sqrt 2 * stdGompertzDeriv2 t

/-- Definitional unfolding of `gompertzWavelet2`. -/
@[simp]
theorem gompertzWavelet2_apply (t : ℝ) :
    gompertzWavelet2 t = 2 * Real.sqrt 2 * stdGompertzDeriv2 t :=
  rfl

/-- `gompertzWavelet2 ∈ L¹(ℝ)` (Section 3.2, line 208). -/
theorem integrable_gompertzWavelet2 : Integrable gompertzWavelet2 :=
  integrable_stdGompertzDeriv2.const_mul (2 * Real.sqrt 2)

/-- `gompertzWavelet2 ∈ L²(ℝ)` (Section 3.2, line 208). -/
theorem memLp_gompertzWavelet2 : MemLp gompertzWavelet2 2 volume := by
  have hcont : Continuous gompertzWavelet2 := by
    unfold gompertzWavelet2 stdGompertzDeriv2
    fun_prop
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have heq : (fun t : ℝ ↦ (gompertzWavelet2 t) ^ 2) =
      fun t : ℝ ↦ 8 * (stdGompertzDeriv2 t) ^ 2 := by
    ext t
    rw [gompertzWavelet2_apply, mul_pow]
    have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 4 * 2 := by rw [Real.sq_sqrt two_pos.le]
        _ = 8 := by norm_num
    rw [hsq2]
  rw [heq]
  exact integrable_sq_stdGompertzDeriv2.const_mul 8

/-- `gompertzWavelet2` has zero mean: `∫ t, ψ₂(t) dt = 0` (Section 3.2, line 208). -/
theorem integral_gompertzWavelet2 : ∫ t : ℝ, gompertzWavelet2 t = 0 := by
  have heq : gompertzWavelet2 = fun t : ℝ ↦ 2 * Real.sqrt 2 * stdGompertzDeriv2 t := rfl
  rw [heq, integral_const_mul, integral_stdGompertzDeriv2, mul_zero]

/-- `L¹` norm of `gompertzWavelet2`: `∫ t, |ψ₂(t)| dt = 4√2 / exp 1` (Section 3.2, Eq. `(3e)`). -/
theorem integral_abs_gompertzWavelet2 :
    ∫ t : ℝ, |gompertzWavelet2 t| = 4 * Real.sqrt 2 / Real.exp 1 := by
  have heq : (fun t : ℝ ↦ |gompertzWavelet2 t|) =
      fun t : ℝ ↦ 2 * Real.sqrt 2 * |stdGompertzDeriv2 t| := by
    ext t
    rw [gompertzWavelet2_apply, abs_mul, abs_of_pos (by positivity)]
  rw [heq, integral_const_mul, integral_abs_stdGompertzDeriv2]
  ring

/-- Unit `L²` normalization of `gompertzWavelet2`: `∫ t, (ψ₂(t))² dt = 1`
(Section 3.2, line 208). -/
theorem integral_sq_gompertzWavelet2 : ∫ t : ℝ, (gompertzWavelet2 t) ^ 2 = 1 := by
  have heq : (fun t : ℝ ↦ (gompertzWavelet2 t) ^ 2) =
      fun t : ℝ ↦ 8 * (stdGompertzDeriv2 t) ^ 2 := by
    ext t
    rw [gompertzWavelet2_apply, mul_pow]
    have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 4 * 2 := by rw [Real.sq_sqrt two_pos.le]
        _ = 8 := by norm_num
    rw [hsq2]
  rw [heq, integral_const_mul, integral_sq_stdGompertzDeriv2]
  norm_num

/-! ### Unitary Fourier Transforms `(3j)`–`(3m)` and Gamma Reflection `(3k)` -/

/-- Unitary Fourier transform of `x'(t) = exp(-exp(-t)) exp(-t)` (Section 3.2, Eq. `(3j)`):
`𝓕_u(x')(ξ) = (2π)⁻¹/² Γ(1 + iξ)`. -/
theorem unitaryFourierTransform_stdGompertzDeriv1 (ξ : ℝ) :
    unitaryFourierTransform stdGompertzDeriv1 ξ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Complex.Gamma (1 + Complex.I * ξ) := by
  rw [unitaryFourierTransform_def]
  congr 1
  have hcf := TauCeti.Probability.charFun_gumbelMeasure (m := 0) (s := 1) zero_lt_one (-ξ)
  rw [charFun_apply, TauCeti.Probability.integral_gumbelMeasure_eq 0 1] at hcf
  have hint :
      (∫ t : ℝ, (stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t)) =
        ∫ y : ℝ, TauCeti.Probability.gumbelPDFReal 0 1 y •
          Complex.exp ((inner ℝ y (-ξ) : ℂ) * Complex.I) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [stdGompertzDeriv1_eq_gumbelPDFReal, Complex.real_smul]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [hint, hcf]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
    Complex.ofReal_one, mul_one, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]

/-- Unitary Fourier transform of `x''(t)` (Section 3.2, line 226):
`𝓕_u(x'')(ξ) = (iξ / √(2π)) Γ(1 + iξ)`. -/
theorem unitaryFourierTransform_stdGompertzDeriv2 (ξ : ℝ) :
    unitaryFourierTransform stdGompertzDeriv2 ξ =
      Complex.I * ξ / Real.sqrt (2 * Real.pi) * Complex.Gamma (1 + Complex.I * ξ) := by
  let g : ℝ → ℂ := fun t ↦ (stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t)
  let g' : ℝ → ℂ := fun t ↦
    (stdGompertzDeriv2 t : ℂ) * Complex.exp (-Complex.I * ξ * t) +
      (stdGompertzDeriv1 t : ℂ) * (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t))
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (stdGompertzDeriv1 s : ℂ)) (stdGompertzDeriv2 t : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_stdGompertzDeriv1 t)
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ξ * s))
        (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (ξ : ℂ) * (s : ℂ))
          (-Complex.I * (ξ : ℂ) * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (ξ : ℂ))
      refine ((Complex.hasDerivAt_exp (-Complex.I * (ξ : ℂ) * (t : ℂ))).comp t hlin).congr_deriv ?_
      ring
    exact h1.mul h2
  have hphase_norm : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
    intro t
    have hexp : -Complex.I * (ξ : ℂ) * (t : ℂ) = (((-(ξ * t) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hint_term1 : Integrable (fun t : ℝ ↦
      (stdGompertzDeriv2 t : ℂ) * Complex.exp (-Complex.I * ξ * t)) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (stdGompertzDeriv2 t : ℂ) * Complex.exp (-Complex.I * ξ * t)) volume := by
      refine integrable_stdGompertzDeriv2.ofReal.aestronglyMeasurable.mul ?_
      exact (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))).aestronglyMeasurable
    refine integrable_stdGompertzDeriv2.norm.mono' hmeas (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, hphase_norm, mul_one]
  have hint_term2 : Integrable (fun t : ℝ ↦
      (stdGompertzDeriv1 t : ℂ) * (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t))) := by
    have hrew : (fun t : ℝ ↦
        (stdGompertzDeriv1 t : ℂ) * (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t))) =
        fun t : ℝ ↦ (-Complex.I * ξ) *
          ((stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t)) := by
      ext t; ring
    rw [hrew]
    refine Integrable.const_mul ?_ (-Complex.I * ξ)
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t)) volume := by
      refine integrable_stdGompertzDeriv1.ofReal.aestronglyMeasurable.mul ?_
      exact (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))).aestronglyMeasurable
    refine integrable_stdGompertzDeriv1.norm.mono' hmeas (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, hphase_norm, mul_one]
  have hbot : Tendsto g atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖g t‖) = stdGompertzDeriv1 := by
      ext t
      change ‖(stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t)‖ = stdGompertzDeriv1 t
      rw [norm_mul, Complex.norm_real, hphase_norm, mul_one,
        Real.norm_of_nonneg (by simp only [stdGompertzDeriv1_apply]; positivity)]
    rw [hnorm]
    exact tendsto_stdGompertzDeriv1_atBot
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖g t‖) = stdGompertzDeriv1 := by
      ext t
      change ‖(stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t)‖ = stdGompertzDeriv1 t
      rw [norm_mul, Complex.norm_real, hphase_norm, mul_one,
        Real.norm_of_nonneg (by simp only [stdGompertzDeriv1_apply]; positivity)]
    rw [hnorm]
    exact tendsto_stdGompertzDeriv1_atTop
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint_term1.add hint_term2) hbot htop
  rw [sub_self, integral_add hint_term1 hint_term2] at hftc
  have hibp : (∫ t : ℝ, (stdGompertzDeriv2 t : ℂ) * Complex.exp (-Complex.I * ξ * t)) =
      Complex.I * ξ * ∫ t : ℝ, (stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t) := by
    have hpull : (∫ t : ℝ,
        (stdGompertzDeriv1 t : ℂ) * (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t))) =
        (-Complex.I * ξ) *
          ∫ t : ℝ, (stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      ring
    rw [hpull] at hftc
    linear_combination hftc
  have h1 := unitaryFourierTransform_stdGompertzDeriv1 ξ
  rw [unitaryFourierTransform_def] at h1 ⊢
  rw [hibp, Complex.ofReal_inv]
  calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          (Complex.I * ξ * ∫ t : ℝ, (stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t))
      = Complex.I * ξ * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, (stdGompertzDeriv1 t : ℂ) * Complex.exp (-Complex.I * ξ * t)) := by ring
    _ = Complex.I * ξ *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.Gamma (1 + Complex.I * ξ)) := by
          rw [← Complex.ofReal_inv, h1]
    _ = Complex.I * ξ / Real.sqrt (2 * Real.pi) * Complex.Gamma (1 + Complex.I * ξ) := by
          rw [div_eq_mul_inv]
          ring

/-- Unitary Fourier transform of the second-order Gompertz mother wavelet `ψ₂`
(Section 3.2, Eq. `(3m)` of `arXiv:2307.01867`):
`𝓕_u(ψ₂)(ξ) = (2iξ / √π) Γ(1 + iξ)`. -/
theorem unitaryFourierTransform_gompertzWavelet2 (ξ : ℝ) :
    unitaryFourierTransform gompertzWavelet2 ξ =
      2 * Complex.I * ξ / Real.sqrt Real.pi * Complex.Gamma (1 + Complex.I * ξ) := by
  have hsmul : gompertzWavelet2 = (2 * Real.sqrt 2) • stdGompertzDeriv2 := rfl
  rw [hsmul, unitaryFourierTransform_const_smul, unitaryFourierTransform_stdGompertzDeriv2]
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul two_pos.le Real.pi
  have hsqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  rw [hsqrt, Complex.ofReal_mul, Complex.ofReal_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  calc ((2 : ℂ) * (Real.sqrt 2 : ℂ)) *
          (Complex.I * (ξ : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹) *
            Complex.Gamma (1 + Complex.I * (ξ : ℂ)))
      = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((2 : ℂ) * Complex.I * (ξ : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
            Complex.Gamma (1 + Complex.I * (ξ : ℂ))) := by ring
    _ = (2 : ℂ) * Complex.I * (ξ : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
          Complex.Gamma (1 + Complex.I * (ξ : ℂ)) := by
          rw [mul_inv_cancel₀ hsqrt2_ne, one_mul]

/-- Euler reflection modulus identity `(3k)` (Section 3.2, Eq. `(3k)` of `arXiv:2307.01867`):
`‖Γ(1 + iξ)‖² = πξ / sinh(πξ)` for every `ξ ≠ 0`. -/
theorem normSq_complexGamma_one_add_mul_I {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖Complex.Gamma (1 + Complex.I * ξ)‖ ^ 2 = Real.pi * ξ / Real.sinh (Real.pi * ξ) := by
  have hIξ : Complex.I * (ξ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  have hgamma1 : Complex.Gamma (1 + Complex.I * ξ) =
      (Complex.I * ξ) * Complex.Gamma (Complex.I * ξ) := by
    rw [add_comm]
    exact Complex.Gamma_add_one (Complex.I * ξ) hIξ
  have hconj : starRingEnd ℂ (Complex.Gamma (1 + Complex.I * ξ)) =
      Complex.Gamma (1 - Complex.I * ξ) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [sub_eq_add_neg]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (Complex.I * (ξ : ℂ))
  have hsin : Complex.sin ((Real.pi : ℂ) * (Complex.I * (ξ : ℂ))) =
      (Real.sinh (Real.pi * ξ) : ℂ) * Complex.I := by
    have harg : (Real.pi : ℂ) * (Complex.I * (ξ : ℂ)) =
        ((Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsinh_ne : (Real.sinh (Real.pi * ξ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sinh_ne_zero]
    exact mul_ne_zero Real.pi_ne_zero hξ
  have hprod : Complex.Gamma (1 + Complex.I * ξ) *
      starRingEnd ℂ (Complex.Gamma (1 + Complex.I * ξ)) =
      ((Real.pi * ξ / Real.sinh (Real.pi * ξ) : ℝ) : ℂ) := by
    calc Complex.Gamma (1 + Complex.I * ξ) *
            starRingEnd ℂ (Complex.Gamma (1 + Complex.I * ξ))
        = ((Complex.I * ξ) * Complex.Gamma (Complex.I * ξ)) *
            Complex.Gamma (1 - Complex.I * ξ) := by
          rw [hconj, hgamma1]
      _ = (Complex.I * ξ) *
            (Complex.Gamma (Complex.I * ξ) * Complex.Gamma (1 - Complex.I * ξ)) := by
          ring
      _ = (Complex.I * ξ) *
            ((Real.pi : ℂ) / ((Real.sinh (Real.pi * ξ) : ℂ) * Complex.I)) := by
          rw [hrefl, hsin]
      _ = ((Real.pi * ξ / Real.sinh (Real.pi * ξ) : ℝ) : ℂ) := by
          push_cast
          field_simp [hsinh_ne, Complex.I_ne_zero]
  have hnorm : ((‖Complex.Gamma (1 + Complex.I * ξ)‖ ^ 2 : ℝ) : ℂ) =
      Complex.Gamma (1 + Complex.I * ξ) * starRingEnd ℂ (Complex.Gamma (1 + Complex.I * ξ)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact Complex.ofReal_injective (hnorm.trans hprod)

/-! ### Dwight's Table Mellin–Sinh Integrals `860.509` & `860.502` and Admissibility `(3n)` -/

private lemma summable_exp_neg_odd_mul {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ ↦ 2 * Real.exp (-((2 * (k : ℝ) + 1) * y))) := by
  have hr_nonneg : 0 ≤ Real.exp (-2 * y) := Real.exp_nonneg _
  have hr_lt_one : Real.exp (-2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).summable
  refine (hgeom.mul_left (2 * Real.exp (-y))).congr fun k ↦ ?_
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 1
  ring

private lemma inv_sinh_eq_tsum_exp {y : ℝ} (hy : 0 < y) :
    (Real.sinh y)⁻¹ = ∑' k : ℕ, 2 * Real.exp (-((2 * (k : ℝ) + 1) * y)) := by
  have hr_nonneg : 0 ≤ Real.exp (-2 * y) := Real.exp_nonneg _
  have hr_lt_one : Real.exp (-2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).tsum_eq
  have h1sub_ne : 1 - Real.exp (-2 * y) ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne'
  have hsinh_fac : Real.sinh y = Real.exp y * (1 - Real.exp (-2 * y)) / 2 := by
    rw [Real.sinh_eq]
    have hexp_mul : Real.exp y * Real.exp (-2 * y) = Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hinv : (Real.sinh y)⁻¹ = 2 * Real.exp (-y) * (1 - Real.exp (-2 * y))⁻¹ := by
    rw [hsinh_fac, Real.exp_neg]
    field_simp [h1sub_ne, Real.exp_ne_zero y]
  rw [hinv, ← hgeom, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 1
  ring

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-(c * x))) (Ioi (0 : ℝ)) := by
  have hgam : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ (p - 1)) (Ioi (c * 0)) := by
    rw [mul_zero]
    exact Real.GammaIntegral_convergent hp
  have hscale : IntegrableOn (fun x : ℝ ↦ Real.exp (-(c * x)) * (c * x) ^ (p - 1)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ ↦ Real.exp (-y) * y ^ (p - 1)) (0 : ℝ) hc).mpr
      hgam
  have hcmul : IntegrableOn (fun x : ℝ ↦
      (c ^ (p - 1))⁻¹ * (Real.exp (-(c * x)) * (c * x) ^ (p - 1))) (Ioi (0 : ℝ)) :=
    hscale.const_mul (c ^ (p - 1))⁻¹
  have hc_pow_ne : c ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hc (p - 1)).ne'
  refine hcmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow hc.le (le_of_lt hx)]
  field_simp [hc_pow_ne]

private lemma odd_rpow_tsum_eq_zeta {p : ℝ} (hp : 1 < p) :
    (∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ p)⁻¹) = (1 - (2 : ℝ)⁻¹ ^ p) * (riemannZeta p).re := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ p)⁻¹) := by
    have h0 := Real.summable_nat_rpow_inv.mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  have hzeta_eq : (riemannZeta p).re = ∑' n : ℕ, ((n + 1 : ℝ) ^ p)⁻¹ := by
    have hre : 1 < (p : ℂ).re := by simpa using hp
    have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hre
    have hsum_c : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (p : ℂ)) := by
      refine Summable.of_norm ?_
      refine hsum_nat.congr fun n ↦ ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [one_div, norm_inv, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    rw [hz, Complex.re_tsum hsum_c]
    refine tsum_congr fun n ↦ ?_
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [one_div, hcast, ← Complex.ofReal_cpow hnonneg, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hsum_even : Summable (fun k : ℕ ↦ ((2 * (k : ℝ) + 1) ^ p)⁻¹) := by
    have hsub := hsum_nat.comp_injective (fun a b (hab : 2 * a = 2 * b) ↦ by omega)
    refine hsub.congr fun k ↦ ?_
    dsimp [Function.comp_def]
    push_cast
    ring_nf
  have hsum_odd : Summable (fun k : ℕ ↦ ((2 * ((k : ℝ) + 1)) ^ p)⁻¹) := by
    have hsub := hsum_nat.comp_injective (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)
    refine hsub.congr fun k ↦ ?_
    dsimp [Function.comp_def]
    push_cast
    ring_nf
  have hsplit : (∑' n : ℕ, ((n + 1 : ℝ) ^ p)⁻¹) =
      (∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ p)⁻¹) +
        ∑' k : ℕ, ((2 * ((k : ℝ) + 1)) ^ p)⁻¹ := by
    have hev : HasSum (fun k : ℕ ↦ (((2 * k : ℕ) + 1 : ℝ) ^ p)⁻¹)
        (∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ p)⁻¹) := by
      refine hsum_even.hasSum.congr_fun fun k ↦ ?_
      push_cast; ring_nf
    have hodd : HasSum (fun k : ℕ ↦ (((2 * k + 1 : ℕ) + 1 : ℝ) ^ p)⁻¹)
        (∑' k : ℕ, ((2 * ((k : ℝ) + 1)) ^ p)⁻¹) := by
      refine hsum_odd.hasSum.congr_fun fun k ↦ ?_
      push_cast; ring_nf
    exact (hev.even_add_odd hodd).tsum_eq
  have heven_part : (∑' k : ℕ, ((2 * ((k : ℝ) + 1)) ^ p)⁻¹) =
      (2 : ℝ)⁻¹ ^ p * ∑' k : ℕ, ((k + 1 : ℝ) ^ p)⁻¹ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    rw [Real.mul_rpow two_pos.le hk, mul_inv, Real.inv_rpow two_pos.le]
  rw [hzeta_eq]
  linarith [hsplit, heven_part]

private lemma odd_rpow_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ ((2 * (k : ℝ) + 1) ^ p)⁻¹) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h0 := Real.summable_nat_rpow_inv.mpr hp
  have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ p)⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h1
  have hle : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hle hp_pos.le)

private def mellinSinhTerm (a p : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  2 * (x ^ (p - 1) * Real.exp (-((2 * (k : ℝ) + 1) * a * x)))

private lemma mellinSinhTerm_integrableOn {a p : ℝ} (ha : 0 < a) (hp : 1 < p) (k : ℕ) :
    IntegrableOn (mellinSinhTerm a p k) (Ioi (0 : ℝ)) := by
  have hc : 0 < (2 * (k : ℝ) + 1) * a := by positivity
  exact (integrableOn_rpow_mul_exp_neg_mul_Ioi (zero_lt_one.trans hp) hc).const_mul 2

private lemma mellinSinhTerm_integral {a p : ℝ} (ha : 0 < a) (hp : 1 < p) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), mellinSinhTerm a p k x =
      2 * (a ^ p)⁻¹ * Real.Gamma p * ((2 * (k : ℝ) + 1) ^ p)⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hc : 0 < (2 * (k : ℝ) + 1) * a := by positivity
  dsimp [mellinSinhTerm]
  rw [integral_const_mul]
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi hp_pos hc
  have hgam' : ∫ t : ℝ in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-((2 * (k : ℝ) + 1) * a * t)) =
      (1 / ((2 * (k : ℝ) + 1) * a)) ^ p * Real.Gamma p := by
    simpa [mul_assoc] using hgam
  rw [hgam', one_div, Real.inv_rpow hc.le, Real.mul_rpow (by positivity) ha.le, mul_inv]
  ring

private lemma mellinSinhTerm_summable {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    Summable (fun k : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖mellinSinhTerm a p k x‖) := by
  refine ((odd_rpow_summable hp).mul_left (2 * (a ^ p)⁻¹ * Real.Gamma p)).congr fun k ↦ ?_
  have hnorm_eq : ∫ x in Ioi (0 : ℝ), ‖mellinSinhTerm a p k x‖ =
      ∫ x in Ioi (0 : ℝ), mellinSinhTerm a p k x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.norm_of_nonneg]
    dsimp [mellinSinhTerm]
    have hx0 : 0 ≤ x := le_of_lt hx
    positivity
  rw [hnorm_eq, mellinSinhTerm_integral ha hp k]

private lemma mellinSinhTerm_eqOn {a p : ℝ} (ha : 0 < a) :
    Set.EqOn (fun x : ℝ ↦ x ^ (p - 1) / Real.sinh (a * x))
      (fun x : ℝ ↦ ∑' k : ℕ, mellinSinhTerm a p k x) (Ioi (0 : ℝ)) := by
  intro x hx
  dsimp only
  rw [div_eq_mul_inv, inv_sinh_eq_tsum_exp (mul_pos ha hx), ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp [mellinSinhTerm]
  ring

private lemma integrableOn_rpow_div_sinh_Ioi {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) / Real.sinh (a * x)) (Ioi (0 : ℝ)) := by
  have hsum_meas : AEStronglyMeasurable (fun x : ℝ ↦ ∑' k : ℕ, mellinSinhTerm a p k x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Measurable.tsum fun k ↦ by unfold mellinSinhTerm; fun_prop).aemeasurable.aestronglyMeasurable
  have hsum_finite : HasFiniteIntegral (fun x : ℝ ↦ ∑' k : ℕ, mellinSinhTerm a p k x)
      (volume.restrict (Ioi (0 : ℝ))) := by
    rw [HasFiniteIntegral]
    have hae_eq :
        (fun x : ℝ ↦ ‖∑' k : ℕ, mellinSinhTerm a p k x‖ₑ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun x : ℝ ↦ ∑' k : ℕ, ‖mellinSinhTerm a p k x‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have hnn : ∀ k : ℕ, 0 ≤ mellinSinhTerm a p k x := fun k ↦ by
        dsimp [mellinSinhTerm]; positivity
      have hsum_pt : Summable (fun k : ℕ ↦ mellinSinhTerm a p k x) := by
        refine ((summable_exp_neg_odd_mul (mul_pos ha hx)).mul_left (x ^ (p - 1))).congr
          fun k ↦ ?_
        dsimp [mellinSinhTerm]; ring
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg hnn),
        ENNReal.ofReal_tsum_of_nonneg hnn hsum_pt]
      exact tsum_congr fun k ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn k)]
    rw [lintegral_congr_ae hae_eq,
      lintegral_tsum fun k ↦ (mellinSinhTerm_integrableOn ha hp k).aestronglyMeasurable.eNorm]
    simp_rw [fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm
      (mellinSinhTerm_integrableOn ha hp k)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (mellinSinhTerm_summable ha hp)]
    exact ENNReal.ofReal_lt_top
  exact IntegrableOn.congr_fun ⟨hsum_meas, hsum_finite⟩
    (mellinSinhTerm_eqOn ha).symm measurableSet_Ioi

/-- Dwight's table integral `860.509` (Section 3.3, line 310 of `arXiv:2307.01867`):
`∫_{0}^{∞} x^{p - 1} / sinh(a x) dx = (2 Γ(p) / a^p) (1 - 2^{-p}) ζ(p)` for `a > 0`, `p > 1`. -/
theorem integral_rpow_div_sinh_Ioi {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (p - 1) / Real.sinh (a * x) =
      2 * Real.Gamma p / a ^ p * (1 - (2 : ℝ)⁻¹ ^ p) * (riemannZeta p).re := by
  rw [setIntegral_congr_fun measurableSet_Ioi (mellinSinhTerm_eqOn ha),
    ← integral_tsum_of_summable_integral_norm
      (mellinSinhTerm_integrableOn ha hp) (mellinSinhTerm_summable ha hp)]
  simp_rw [mellinSinhTerm_integral ha hp]
  rw [tsum_mul_left, odd_rpow_tsum_eq_zeta hp, div_eq_mul_inv]
  ring

/-- Dwight's table integral `860.502` (`p = 3` case of `860.509`; Section 3.2, line 239 of
`arXiv:2307.01867`): `∫_{0}^{∞} x² / sinh(a x) dx = 7 / (2 a³) ζ(3)` for `a > 0`. -/
theorem integral_sq_div_sinh_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 2 / Real.sinh (a * x) =
      7 / (2 * a ^ 3) * (riemannZeta 3).re := by
  have h := integral_rpow_div_sinh_Ioi ha (by norm_num : (1 : ℝ) < 3)
  have heq : (fun x : ℝ ↦ x ^ ((3 : ℝ) - 1) / Real.sinh (a * x)) =
      fun x : ℝ ↦ x ^ 2 / Real.sinh (a * x) := by
    ext x
    norm_num [Real.rpow_two]
  rw [heq] at h
  have hgam3 : Real.Gamma (3 : ℝ) = 2 := by
    have h2 : (3 : ℝ) = (2 : ℕ) + 1 := by norm_num
    rw [h2, Real.Gamma_nat_eq_factorial]
    simp [Nat.factorial]
  have ha3 : a ^ (3 : ℝ) = a ^ (3 : ℕ) := Real.rpow_natCast a 3
  have hz3 : (riemannZeta (3 : ℝ)).re = (riemannZeta 3).re := by norm_num
  rw [h, hgam3, ha3, hz3]
  congr 1
  norm_num
  ring

private def radialKernel (ξ : ℝ) : ℝ :=
  |ξ| ^ 2 / Real.sinh (Real.pi * |ξ|)

private lemma radialKernel_neg (ξ : ℝ) : radialKernel (-ξ) = radialKernel ξ := by
  simp [radialKernel, abs_neg]

private lemma ae_eq_univ_Iio_union_Ioi_zero :
    (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
  have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = ({(0 : ℝ)}ᶜ : Set ℝ) := by
    ext ξ
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact lt_or_lt_iff_ne
  rw [hcompl, ae_eq_univ, compl_compl, measure_singleton]

private lemma integrableOn_radialKernel_Ioi :
    IntegrableOn radialKernel (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_div_sinh_Ioi Real.pi_pos (by norm_num : (1 : ℝ) < 3)
  refine h.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
  dsimp [radialKernel]
  rw [abs_of_pos hξ]
  norm_num [Real.rpow_two]

private lemma integrableOn_radialKernel_Iio :
    IntegrableOn radialKernel (Iio (0 : ℝ)) := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ)) (f := radialKernel)
  have hpre : Neg.neg ⁻¹' (Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext ξ; simp
  rw [hpre] at hmp
  exact (hmp.mpr integrableOn_radialKernel_Ioi).congr_fun
    (fun ξ _ ↦ radialKernel_neg ξ) measurableSet_Iio

private lemma integrable_radialKernel : Integrable radialKernel := by
  rw [← integrableOn_univ]
  exact (integrableOn_radialKernel_Iio.union integrableOn_radialKernel_Ioi).congr_set_ae
    ae_eq_univ_Iio_union_Ioi_zero.symm

private lemma integral_radialKernel :
    ∫ ξ : ℝ, radialKernel ξ = 7 / Real.pi ^ 3 * (riemannZeta 3).re := by
  have hval_Ioi : ∫ ξ in Ioi (0 : ℝ), radialKernel ξ =
      7 / (2 * Real.pi ^ 3) * (riemannZeta 3).re := by
    rw [← integral_sq_div_sinh_Ioi Real.pi_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    simp [radialKernel, abs_of_pos hξ]
  have hval_Iio : ∫ ξ in Iio (0 : ℝ), radialKernel ξ =
      7 / (2 * Real.pi ^ 3) * (riemannZeta 3).re := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding radialKernel (Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' (Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext ξ; simp
    rw [hpre] at hmp
    have heven : ∫ ξ in Iio (0 : ℝ), radialKernel (-ξ) = ∫ ξ in Iio (0 : ℝ), radialKernel ξ :=
      setIntegral_congr_fun measurableSet_Iio fun ξ _ ↦ radialKernel_neg ξ
    rw [← heven, hmp, hval_Ioi]
  rw [← setIntegral_univ, ← setIntegral_congr_set ae_eq_univ_Iio_union_Ioi_zero,
    setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr (le_of_lt hx1) hx2)
      measurableSet_Ioi integrableOn_radialKernel_Iio integrableOn_radialKernel_Ioi,
    hval_Iio, hval_Ioi]
  ring

private lemma admissibilityIntegrand_gompertzWavelet2_ae :
    (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourierTransform gompertzWavelet2 ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ 4 * radialKernel ξ := by
  have hne0 : ∀ᶠ ξ : ℝ in ae volume, ξ ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [hne0] with ξ hξ
  rw [unitaryFourierTransform_gompertzWavelet2, norm_mul, norm_div, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, mul_pow,
    mul_pow, Real.sq_sqrt Real.pi_pos.le, normSq_complexGamma_one_add_mul_I hξ]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have habs : |ξ| = -ξ := abs_of_neg hneg
    have hsinh : Real.sinh (Real.pi * (-ξ)) = -Real.sinh (Real.pi * ξ) := by
      rw [mul_neg, Real.sinh_neg]
    dsimp [radialKernel]
    rw [habs, hsinh]
    field_simp [hpi_ne, hneg.ne]
    ring
  · have habs : |ξ| = ξ := abs_of_pos hpos
    dsimp [radialKernel]
    rw [habs]
    field_simp [hpi_ne, hpos.ne']
    ring

/-- The second-order Gompertz mother wavelet `ψ₂` is an admissible mother wavelet
(Section 3.2, Eq. `(3n)` of `arXiv:2307.01867`). -/
theorem isAdmissibleWavelet_gompertzWavelet2 : IsAdmissibleWavelet gompertzWavelet2 := by
  refine ⟨integrable_gompertzWavelet2, ?_⟩
  exact (integrable_radialKernel.const_mul 4).congr admissibilityIntegrand_gompertzWavelet2_ae.symm

/-- Closed-form admissibility constant of `ψ₂` (Section 3.2, Eq. `(3n)` of `arXiv:2307.01867`):
`C_{ψ₂} = 56 ζ(3) / π²`. -/
theorem admissibilityConst_gompertzWavelet2 :
    admissibilityConst gompertzWavelet2 = 56 * (riemannZeta 3).re / Real.pi ^ 2 := by
  rw [admissibilityConst_def, integral_congr_ae admissibilityIntegrand_gompertzWavelet2_ae,
    integral_const_mul, integral_radialKernel]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]
  ring

end Papers.arxiv_2307_01867
