module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, Bruce Boghosian, Natasa
   Dragovic, Anna Haensch, "A blue sky bifurcation in the dynamics of political candidates",
   arXiv:2302.07993 (v2), https://arxiv.org/abs/2302.07993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07993.Model
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Representative Voter Densities and Exponential Loyalty Kernel

This module constructs and verifies the concrete voter probability densities and loyalty kernel
used throughout `arXiv:2302.07993v2` (*A blue sky bifurcation in the dynamics of political
candidates*, `BBDH.tex`):

- `unimodalPDF` and `unimodalVoterDensity`: the standard normal density
  $f(x) = e^{-x^2/2} / \sqrt{2\pi}$, packaged as a `VoterDensity` together with $C^\infty$
  regularity, derivative bounds, strict monotonicity away from $0$, and non-constancy on every
  nondegenerate open interval.
- `bimodalPDF` and `bimodalVoterDensity`: the symmetric two-Gaussian mixture
  $f(x) = (e^{-2(x-1)^2} + e^{-2(x+1)^2}) / \sqrt{2\pi}$, packaged as a `VoterDensity` together
  with $C^\infty$ regularity, derivative bounds, symmetry, and median $0$.
- `expKernel` and `expLoyaltyKernel`: the exponential loyalty kernel $g_0(z) = e^{-z}$, packaged
  as a `LoyaltyKernel` together with inverse-square tail decay, normalization $\int_0^\infty e^{-z}
  \,dz = 1$, and $1$-Lipschitz continuity on $[0, \infty)$.

## Main declarations

- `Papers.«arxiv-2302.07993».unimodalPDF`, `Papers.«arxiv-2302.07993».unimodalVoterDensity`
- `Papers.«arxiv-2302.07993».unimodalPDF_not_constOn_Ioo`
- `Papers.«arxiv-2302.07993».bimodalPDF`, `Papers.«arxiv-2302.07993».bimodalVoterDensity`
- `Papers.«arxiv-2302.07993».expKernel`, `Papers.«arxiv-2302.07993».expLoyaltyKernel`
- `Papers.«arxiv-2302.07993».expLoyaltyKernel_lipschitz`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 2.2 (`\label{unimodal}`): `unimodalPDF`, `unimodalVoterDensity`
  - Section 2.2 (`\label{bimodal}`): `bimodalPDF`, `bimodalVoterDensity`
  - Section 4.2 ($g_0(z) = e^{-z}$): `expKernel`, `expLoyaltyKernel`, `expLoyaltyKernel_lipschitz`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Asymptotics NNReal Topology

private lemma integral_Iic_zero_eq_half_of_even {f : ℝ → ℝ} (hint : Integrable f volume)
    (h1 : ∫ x, f x = 1) (heven : ∀ x, f (-x) = f x) :
    ∫ x in Iic (0 : ℝ), f x = 1 / 2 := by
  have hcomp : ∫ x in Ioi (0 : ℝ), f x = ∫ x in Iic (0 : ℝ), f x := by
    calc ∫ x in Ioi (0 : ℝ), f x
        = ∫ x in Ioi (0 : ℝ), f (-x) := by simp_rw [heven]
      _ = ∫ x in Iic (0 : ℝ), f x := by
          simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) f
  have hsum := intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn
    (b := (0 : ℝ))
  linarith

/-! ### 1. Unimodal Gaussian Density -/

/-- Standard normal probability density $f(x) = e^{-x^2/2} / \sqrt{2\pi}$. -/
noncomputable def unimodalPDF (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Definitional unfolding of `unimodalPDF`. -/
lemma unimodalPDF_def : unimodalPDF = fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x := by rfl

/-- Pointwise unfolding of `unimodalPDF`. -/
@[simp, grind =] lemma unimodalPDF_apply (x : ℝ) :
    unimodalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := by rfl

/-- Closed-form exponential formula $f(x) = e^{-x^2 / 2} / \sqrt{2\pi}$ for `unimodalPDF`. -/
lemma unimodalPDF_eq (x : ℝ) :
    unimodalPDF x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  rw [unimodalPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [inv_mul_eq_div]

/-- `unimodalPDF` is strictly positive everywhere on $\mathbb{R}$. -/
lemma unimodalPDF_pos (x : ℝ) : 0 < unimodalPDF x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

/-- `unimodalPDF` is nonnegative everywhere on $\mathbb{R}$. -/
lemma unimodalPDF_nonneg (x : ℝ) : 0 ≤ unimodalPDF x :=
  (unimodalPDF_pos x).le

/-- `unimodalPDF` is an even function on $\mathbb{R}$. -/
lemma unimodalPDF_neg (x : ℝ) : unimodalPDF (-x) = unimodalPDF x := by
  simp only [unimodalPDF_eq, neg_sq]

/-- Value of `unimodalPDF` at $0$. -/
lemma unimodalPDF_zero : unimodalPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [unimodalPDF_eq]
  simp [div_eq_mul_inv]

/-- Global pointwise upper bound on `unimodalPDF`. -/
lemma unimodalPDF_le (x : ℝ) : unimodalPDF x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [unimodalPDF_eq, div_eq_mul_inv]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by norm_num))
  calc Real.exp (-x ^ 2 / 2) * (Real.sqrt (2 * Real.pi))⁻¹
      ≤ 1 * (Real.sqrt (2 * Real.pi))⁻¹ :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := one_mul _

/-- Global absolute bound on `unimodalPDF`. -/
lemma abs_unimodalPDF_le (x : ℝ) : |unimodalPDF x| ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [abs_of_pos (unimodalPDF_pos x)]
  exact unimodalPDF_le x

/-- Equality of `unimodalPDF` values holds if and only if the arguments have equal squares. -/
lemma unimodalPDF_eq_iff (x y : ℝ) : unimodalPDF x = unimodalPDF y ↔ x ^ 2 = y ^ 2 := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  simp only [unimodalPDF_eq, div_left_inj₀ hsqrt, Real.exp_eq_exp]
  constructor
  · intro h; linarith
  · intro h; rw [h]

/-- `unimodalPDF` is not constant on any nondegenerate open interval $(a, b)$. -/
lemma unimodalPDF_not_constOn_Ioo {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, unimodalPDF x ≠ unimodalPDF y := by
  by_cases hsum : a + b = 0
  · refine ⟨0, ⟨by linarith, by linarith⟩, b / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [ne_eq, unimodalPDF_eq_iff]
    have hb : 0 < b := by linarith
    rw [zero_pow (by norm_num)]
    positivity
  · refine ⟨(2 * a + b) / 3, ⟨by linarith, by linarith⟩,
      (a + 2 * b) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    rw [ne_eq, unimodalPDF_eq_iff]
    intro hsq
    have hdiff : ((2 * a + b) / 3) ^ 2 - ((a + 2 * b) / 3) ^ 2 = (a - b) * (a + b) / 3 := by
      ring
    have hzero : (a - b) * (a + b) / 3 = 0 := by linarith
    rcases mul_eq_zero.mp (div_eq_zero_iff.mp hzero |>.resolve_right (by norm_num)) with h1 | h2
    · linarith
    · exact hsum h2

/-- `unimodalPDF` is smooth of class $C^\omega$ (and hence $C^\infty$) on $\mathbb{R}$. -/
lemma contDiff_unimodalPDF : ContDiff ℝ ⊤ unimodalPDF := by
  have hfun : unimodalPDF = fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) :=
    funext unimodalPDF_eq
  rw [hfun]
  have hexp_arg : ContDiff ℝ ⊤ (fun x : ℝ ↦ -x ^ 2 / 2) :=
    ((contDiff_id.pow 2).neg).div_const 2
  exact (Real.contDiff_exp.comp hexp_arg).div_const _

/-- `unimodalPDF` is continuously differentiable on $\mathbb{R}$. -/
lemma contDiff_one_unimodalPDF : ContDiff ℝ 1 unimodalPDF :=
  contDiff_unimodalPDF.of_le le_top

/-- `unimodalPDF` is continuous on $\mathbb{R}$. -/
lemma continuous_unimodalPDF : Continuous unimodalPDF :=
  contDiff_unimodalPDF.continuous

/-- `unimodalPDF` is differentiable on $\mathbb{R}$. -/
lemma differentiable_unimodalPDF : Differentiable ℝ unimodalPDF :=
  contDiff_unimodalPDF.differentiable (by simp)

/-- Pointwise derivative `HasDerivAt` for `unimodalPDF`. -/
lemma hasDerivAt_unimodalPDF (x : ℝ) : HasDerivAt unimodalPDF (-x * unimodalPDF x) x := by
  have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    ring
  convert (hq.exp.div_const (Real.sqrt (2 * Real.pi))) using 1
  · ext t; exact unimodalPDF_eq t
  · rw [unimodalPDF_eq]; ring

/-- Closed-form derivative of `unimodalPDF`. -/
lemma deriv_unimodalPDF_eq (x : ℝ) : deriv unimodalPDF x = -x * unimodalPDF x :=
  (hasDerivAt_unimodalPDF x).deriv

/-- The derivative of `unimodalPDF` is continuous on $\mathbb{R}$. -/
lemma continuous_deriv_unimodalPDF : Continuous (deriv unimodalPDF) := by
  have hfun : deriv unimodalPDF = fun x ↦ -x * unimodalPDF x := funext deriv_unimodalPDF_eq
  rw [hfun]
  exact continuous_id.neg.mul continuous_unimodalPDF

/-- Global upper bound on $|f'(x)|$ for `unimodalPDF`. -/
lemma abs_deriv_unimodalPDF_le (x : ℝ) :
    |deriv unimodalPDF x| ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [deriv_unimodalPDF_eq, unimodalPDF_eq,
    show -x * (Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
      -(x * Real.exp (-x ^ 2 / 2)) / Real.sqrt (2 * Real.pi) by ring,
    abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have h1 : |x| ≤ x ^ 2 / 2 + 1 := by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have h2 : x ^ 2 / 2 + 1 ≤ Real.exp (x ^ 2 / 2) := Real.add_one_le_exp _
  have hmul : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    calc |x| * Real.exp (-x ^ 2 / 2)
        ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [div_eq_mul_inv]
  calc |x| * Real.exp (-x ^ 2 / 2) * (Real.sqrt (2 * Real.pi))⁻¹
      ≤ 1 * (Real.sqrt (2 * Real.pi))⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := one_mul _

/-- `unimodalPDF` is strictly decreasing on $[0, \infty)$. -/
lemma strictAntiOn_unimodalPDF_Ici : StrictAntiOn unimodalPDF (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [unimodalPDF_eq, unimodalPDF_eq, div_lt_div_iff_of_pos_right hsqrt, Real.exp_lt_exp]
  nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]

/-- `unimodalPDF` is strictly increasing on $(-\infty, 0]$. -/
lemma strictMonoOn_unimodalPDF_Iic : StrictMonoOn unimodalPDF (Iic (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [← unimodalPDF_neg x, ← unimodalPDF_neg y]
  exact strictAntiOn_unimodalPDF_Ici (neg_nonneg.mpr (mem_Iic.mp hy))
    (neg_nonneg.mpr (mem_Iic.mp hx)) (neg_lt_neg hxy)

/-- `unimodalPDF` is Lebesgue integrable on $\mathbb{R}$. -/
lemma integrable_unimodalPDF : Integrable unimodalPDF volume :=
  ProbabilityTheory.integrable_gaussianPDFReal 0 1

/-- The total integral of `unimodalPDF` over $\mathbb{R}$ is $1$. -/
lemma integral_unimodalPDF : ∫ x, unimodalPDF x = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- `unimodalPDF` is a Lebesgue probability density on $\mathbb{R}$. -/
lemma isProbabilityDensity_unimodalPDF : InformationTheory.IsProbabilityDensity unimodalPDF :=
  ⟨unimodalPDF_nonneg, integrable_unimodalPDF, integral_unimodalPDF⟩

/-- The median of `unimodalPDF` is $0$. -/
lemma integral_Iic_zero_unimodalPDF : ∫ x in Iic (0 : ℝ), unimodalPDF x = 1 / 2 :=
  integral_Iic_zero_eq_half_of_even integrable_unimodalPDF integral_unimodalPDF unimodalPDF_neg

/-- The unimodal standard normal density packaged as a `VoterDensity`. -/
noncomputable def unimodalVoterDensity : VoterDensity where
  pdf := unimodalPDF
  contDiff := contDiff_one_unimodalPDF
  pos := unimodalPDF_pos
  bounded := ⟨(Real.sqrt (2 * Real.pi))⁻¹, abs_unimodalPDF_le⟩
  deriv_bounded := ⟨(Real.sqrt (2 * Real.pi))⁻¹, abs_deriv_unimodalPDF_le⟩
  isProbabilityDensity := isProbabilityDensity_unimodalPDF
  median_zero := integral_Iic_zero_unimodalPDF

/-- The underlying density function of `unimodalVoterDensity` is `unimodalPDF`. -/
@[simp] lemma unimodalVoterDensity_pdf : unimodalVoterDensity.pdf = unimodalPDF := by rfl

/-- Pointwise evaluation of `unimodalVoterDensity.pdf`. -/
lemma unimodalVoterDensity_pdf_apply (x : ℝ) : unimodalVoterDensity.pdf x = unimodalPDF x := by
  rfl

/-! ### 2. Bimodal Polarized Density -/

/-- Symmetric bimodal Gaussian mixture density $f(x) = (e^{-2(x-1)^2} + e^{-2(x+1)^2}) /
\sqrt{2\pi}$. -/
noncomputable def bimodalPDF (x : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianPDFReal 1 (1 / 4) x +
    ProbabilityTheory.gaussianPDFReal (-1) (1 / 4) x) / 2

/-- Definitional unfolding of `bimodalPDF`. -/
lemma bimodalPDF_def :
    bimodalPDF = fun x ↦ (ProbabilityTheory.gaussianPDFReal 1 (1 / 4) x +
      ProbabilityTheory.gaussianPDFReal (-1) (1 / 4) x) / 2 := by rfl

/-- Pointwise unfolding of `bimodalPDF`. -/
@[simp, grind =] lemma bimodalPDF_apply (x : ℝ) :
    bimodalPDF x = (ProbabilityTheory.gaussianPDFReal 1 (1 / 4) x +
      ProbabilityTheory.gaussianPDFReal (-1) (1 / 4) x) / 2 := by rfl

/-- Closed-form exponential formula for `bimodalPDF`. -/
lemma bimodalPDF_eq (x : ℝ) :
    bimodalPDF x =
      (Real.exp (-2 * (x - 1) ^ 2) + Real.exp (-2 * (x + 1) ^ 2)) / Real.sqrt (2 * Real.pi) := by
  rw [bimodalPDF_apply, ProbabilityTheory.gaussianPDFReal_def,
    ProbabilityTheory.gaussianPDFReal_def]
  have hv : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  have hsqrt : Real.sqrt (2 * Real.pi * ((1 / 4 : ℝ≥0) : ℝ)) = Real.sqrt (2 * Real.pi) / 2 := by
    rw [hv, show 2 * Real.pi * (1 / 4 : ℝ) = (2 * Real.pi) * (1 / 2) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), mul_one_div]
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [hsqrt, hv]
  dsimp only
  have hexp1 : -(x - 1) ^ 2 / (2 * (1 / 4 : ℝ)) = -2 * (x - 1) ^ 2 := by ring
  have hexp2 : -(x - -1) ^ 2 / (2 * (1 / 4 : ℝ)) = -2 * (x + 1) ^ 2 := by ring
  rw [hexp1, hexp2]
  field_simp [hsqrt_ne]

/-- `bimodalPDF` is strictly positive everywhere on $\mathbb{R}$. -/
lemma bimodalPDF_pos (x : ℝ) : 0 < bimodalPDF x := by
  rw [bimodalPDF_eq]
  positivity

/-- `bimodalPDF` is nonnegative everywhere on $\mathbb{R}$. -/
lemma bimodalPDF_nonneg (x : ℝ) : 0 ≤ bimodalPDF x :=
  (bimodalPDF_pos x).le

/-- `bimodalPDF` is an even function on $\mathbb{R}$. -/
lemma bimodalPDF_neg (x : ℝ) : bimodalPDF (-x) = bimodalPDF x := by
  simp only [bimodalPDF_eq]
  rw [show (-x - 1) ^ 2 = (x + 1) ^ 2 by ring, show (-x + 1) ^ 2 = (x - 1) ^ 2 by ring, add_comm]

/-- Value of `bimodalPDF` at $0$. -/
lemma bimodalPDF_zero : bimodalPDF 0 = 2 * Real.exp (-2) / Real.sqrt (2 * Real.pi) := by
  rw [bimodalPDF_eq]
  ring_nf

/-- Global pointwise upper bound on `bimodalPDF`. -/
lemma bimodalPDF_le (x : ℝ) : bimodalPDF x ≤ 2 / Real.sqrt (2 * Real.pi) := by
  rw [bimodalPDF_eq]
  have h1 : Real.exp (-2 * (x - 1) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 1)])
  have h2 : Real.exp (-2 * (x + 1) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x + 1)])
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Global absolute bound on `bimodalPDF`. -/
lemma abs_bimodalPDF_le (x : ℝ) : |bimodalPDF x| ≤ 2 / Real.sqrt (2 * Real.pi) := by
  rw [abs_of_pos (bimodalPDF_pos x)]
  exact bimodalPDF_le x

/-- `bimodalPDF` is smooth of class $C^\omega$ (and hence $C^\infty$) on $\mathbb{R}$. -/
lemma contDiff_bimodalPDF : ContDiff ℝ ⊤ bimodalPDF := by
  have hfun : bimodalPDF = fun x : ℝ ↦
      (Real.exp (-2 * (x - 1) ^ 2) + Real.exp (-2 * (x + 1) ^ 2)) / Real.sqrt (2 * Real.pi) :=
    funext bimodalPDF_eq
  rw [hfun]
  have h1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (-2 * (x - 1) ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (((contDiff_id.sub contDiff_const).pow 2)))
  have h2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (-2 * (x + 1) ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (((contDiff_id.add contDiff_const).pow 2)))
  exact (h1.add h2).div_const _

/-- `bimodalPDF` is continuously differentiable on $\mathbb{R}$. -/
lemma contDiff_one_bimodalPDF : ContDiff ℝ 1 bimodalPDF :=
  contDiff_bimodalPDF.of_le le_top

/-- `bimodalPDF` is continuous on $\mathbb{R}$. -/
lemma continuous_bimodalPDF : Continuous bimodalPDF :=
  contDiff_bimodalPDF.continuous

/-- `bimodalPDF` is differentiable on $\mathbb{R}$. -/
lemma differentiable_bimodalPDF : Differentiable ℝ bimodalPDF :=
  contDiff_bimodalPDF.differentiable (by simp)

/-- Pointwise derivative `HasDerivAt` for `bimodalPDF`. -/
lemma hasDerivAt_bimodalPDF (x : ℝ) :
    HasDerivAt bimodalPDF
      ((-4 * (x - 1) * Real.exp (-2 * (x - 1) ^ 2) -
        4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2)) / Real.sqrt (2 * Real.pi)) x := by
  have hq1 : HasDerivAt (fun t : ℝ ↦ -2 * (t - 1) ^ 2) (-4 * (x - 1)) x := by
    convert ((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul (-2)) using 1
    ring
  have hq2 : HasDerivAt (fun t : ℝ ↦ -2 * (t + 1) ^ 2) (-4 * (x + 1)) x := by
    convert ((((hasDerivAt_id' x).add_const 1).pow 2).const_mul (-2)) using 1
    ring
  convert ((hq1.exp.add hq2.exp).div_const (Real.sqrt (2 * Real.pi))) using 1
  · ext t; simp only [Pi.add_apply]; exact bimodalPDF_eq t
  · ring

/-- Closed-form derivative of `bimodalPDF`. -/
lemma deriv_bimodalPDF_eq (x : ℝ) :
    deriv bimodalPDF x =
      (-4 * (x - 1) * Real.exp (-2 * (x - 1) ^ 2) -
        4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2)) / Real.sqrt (2 * Real.pi) :=
  (hasDerivAt_bimodalPDF x).deriv

/-- The derivative of `bimodalPDF` is continuous on $\mathbb{R}$. -/
lemma continuous_deriv_bimodalPDF : Continuous (deriv bimodalPDF) :=
  contDiff_one_bimodalPDF.continuous_deriv le_rfl

private lemma four_mul_abs_mul_exp_neg_two_sq_le (u : ℝ) :
    4 * |u| * Real.exp (-2 * u ^ 2) ≤ 4 := by
  have h1 : |u| ≤ 2 * u ^ 2 + 1 := by
    nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have h2 : 2 * u ^ 2 + 1 ≤ Real.exp (2 * u ^ 2) := Real.add_one_le_exp _
  have hmul : |u| * Real.exp (-2 * u ^ 2) ≤ 1 := by
    calc |u| * Real.exp (-2 * u ^ 2)
        ≤ Real.exp (2 * u ^ 2) * Real.exp (-2 * u ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show 2 * u ^ 2 + -2 * u ^ 2 = 0 by ring, Real.exp_zero]
  linarith

/-- Global upper bound on $|f'(x)|$ for `bimodalPDF`. -/
lemma abs_deriv_bimodalPDF_le (x : ℝ) :
    |deriv bimodalPDF x| ≤ 8 / Real.sqrt (2 * Real.pi) := by
  rw [deriv_bimodalPDF_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have htri := abs_sub (-4 * (x - 1) * Real.exp (-2 * (x - 1) ^ 2))
    (4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2))
  have ha : |-4 * (x - 1) * Real.exp (-2 * (x - 1) ^ 2)| =
      4 * |x - 1| * Real.exp (-2 * (x - 1) ^ 2) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
  have hb : |4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2)| =
      4 * |x + 1| * Real.exp (-2 * (x + 1) ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
  calc |-4 * (x - 1) * Real.exp (-2 * (x - 1) ^ 2) -
          4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2)|
      ≤ |-4 * (x - 1) * Real.exp (-2 * (x - 1) ^ 2)| +
          |4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2)| := htri
    _ = 4 * |x - 1| * Real.exp (-2 * (x - 1) ^ 2) +
          4 * |x + 1| * Real.exp (-2 * (x + 1) ^ 2) := by rw [ha, hb]
    _ ≤ 4 + 4 := add_le_add (four_mul_abs_mul_exp_neg_two_sq_le (x - 1))
        (four_mul_abs_mul_exp_neg_two_sq_le (x + 1))
    _ = 8 := by norm_num

/-- `bimodalPDF` is Lebesgue integrable on $\mathbb{R}$. -/
lemma integrable_bimodalPDF : Integrable bimodalPDF volume := by
  have hfun : bimodalPDF = fun x ↦ (ProbabilityTheory.gaussianPDFReal 1 (1 / 4) x +
      ProbabilityTheory.gaussianPDFReal (-1) (1 / 4) x) / 2 := bimodalPDF_def
  rw [hfun]
  exact ((ProbabilityTheory.integrable_gaussianPDFReal 1 (1 / 4)).add
    (ProbabilityTheory.integrable_gaussianPDFReal (-1) (1 / 4))).div_const 2

/-- The total integral of `bimodalPDF` over $\mathbb{R}$ is $1$. -/
lemma integral_bimodalPDF : ∫ x, bimodalPDF x = 1 := by
  have hfun : bimodalPDF = fun x ↦ (ProbabilityTheory.gaussianPDFReal 1 (1 / 4) x +
      ProbabilityTheory.gaussianPDFReal (-1) (1 / 4) x) / 2 := bimodalPDF_def
  rw [hfun, integral_div, integral_add (ProbabilityTheory.integrable_gaussianPDFReal 1 (1 / 4))
      (ProbabilityTheory.integrable_gaussianPDFReal (-1) (1 / 4)),
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 (by norm_num),
    ProbabilityTheory.integral_gaussianPDFReal_eq_one (-1) (by norm_num)]
  norm_num

/-- `bimodalPDF` is a Lebesgue probability density on $\mathbb{R}$. -/
lemma isProbabilityDensity_bimodalPDF : InformationTheory.IsProbabilityDensity bimodalPDF :=
  ⟨bimodalPDF_nonneg, integrable_bimodalPDF, integral_bimodalPDF⟩

/-- The median of `bimodalPDF` is $0$. -/
lemma integral_Iic_zero_bimodalPDF : ∫ x in Iic (0 : ℝ), bimodalPDF x = 1 / 2 :=
  integral_Iic_zero_eq_half_of_even integrable_bimodalPDF integral_bimodalPDF bimodalPDF_neg

/-- The bimodal polarized density packaged as a `VoterDensity`. -/
noncomputable def bimodalVoterDensity : VoterDensity where
  pdf := bimodalPDF
  contDiff := contDiff_one_bimodalPDF
  pos := bimodalPDF_pos
  bounded := ⟨2 / Real.sqrt (2 * Real.pi), abs_bimodalPDF_le⟩
  deriv_bounded := ⟨8 / Real.sqrt (2 * Real.pi), abs_deriv_bimodalPDF_le⟩
  isProbabilityDensity := isProbabilityDensity_bimodalPDF
  median_zero := integral_Iic_zero_bimodalPDF

/-- The underlying density function of `bimodalVoterDensity` is `bimodalPDF`. -/
@[simp] lemma bimodalVoterDensity_pdf : bimodalVoterDensity.pdf = bimodalPDF := by rfl

/-- Pointwise evaluation of `bimodalVoterDensity.pdf`. -/
lemma bimodalVoterDensity_pdf_apply (x : ℝ) : bimodalVoterDensity.pdf x = bimodalPDF x := by rfl

/-! ### 3. Exponential Loyalty Kernel -/

/-- Exponential loyalty kernel $g_0(z) = e^{-z}$. -/
noncomputable def expKernel (z : ℝ) : ℝ := Real.exp (-z)

/-- Definitional unfolding of `expKernel`. -/
lemma expKernel_def : expKernel = fun z ↦ Real.exp (-z) := by rfl

/-- Pointwise unfolding of `expKernel`. -/
@[simp, grind =] lemma expKernel_apply (z : ℝ) : expKernel z = Real.exp (-z) := by rfl

/-- `expKernel` is strictly positive everywhere on $\mathbb{R}$. -/
lemma expKernel_pos (z : ℝ) : 0 < expKernel z :=
  Real.exp_pos (-z)

/-- `expKernel` is nonnegative everywhere on $\mathbb{R}$. -/
lemma expKernel_nonneg (z : ℝ) : 0 ≤ expKernel z :=
  (expKernel_pos z).le

/-- Value of `expKernel` at $0$. -/
lemma expKernel_zero : expKernel 0 = 1 := by
  simp

/-- Upper bound `expKernel z ≤ 1` for $z \ge 0$. -/
lemma expKernel_le_one {z : ℝ} (hz : 0 ≤ z) : expKernel z ≤ 1 := by
  rw [expKernel_apply]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)

/-- Multiplicative identity `expKernel (a + b) = expKernel a * expKernel b`. -/
lemma expKernel_add (a b : ℝ) : expKernel (a + b) = expKernel a * expKernel b := by
  rw [expKernel_apply, expKernel_apply, expKernel_apply, neg_add, Real.exp_add]

/-- `expKernel` is smooth of class $C^\omega$ on $\mathbb{R}$. -/
lemma contDiff_expKernel : ContDiff ℝ ⊤ expKernel := by
  rw [expKernel_def]
  exact Real.contDiff_exp.comp contDiff_id.neg

/-- `expKernel` is continuous on $\mathbb{R}$. -/
lemma continuous_expKernel : Continuous expKernel :=
  contDiff_expKernel.continuous

/-- `expKernel` is differentiable on $\mathbb{R}$. -/
lemma differentiable_expKernel : Differentiable ℝ expKernel :=
  contDiff_expKernel.differentiable (by simp)

/-- Pointwise derivative `HasDerivAt` for `expKernel`. -/
lemma hasDerivAt_expKernel (z : ℝ) : HasDerivAt expKernel (-expKernel z) z := by
  have h := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id' z).neg
  rw [mul_neg_one] at h
  simpa [expKernel_def, Function.comp_def] using h

/-- Derivative formula for `expKernel`. -/
lemma deriv_expKernel_eq (z : ℝ) : deriv expKernel z = -expKernel z :=
  (hasDerivAt_expKernel z).deriv

/-- `expKernel` is strictly decreasing on $\mathbb{R}$. -/
lemma strictAnti_expKernel : StrictAnti expKernel :=
  fun _ _ hab ↦ Real.exp_lt_exp.mpr (neg_lt_neg hab)

/-- `expKernel` is antitone on $\mathbb{R}$. -/
lemma antitone_expKernel : Antitone expKernel :=
  strictAnti_expKernel.antitone

/-- Inverse-square decay $e^{-z} = O(z^{-2})$ as $z \to \infty$. -/
lemma expKernel_isBigO_inv_sq : expKernel =O[atTop] fun z : ℝ ↦ z ^ (-2 : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  refine eventually_atTop.mpr ⟨1, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hpow : z ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp z :=
    Real.pow_div_factorial_le_exp z hz_pos.le 2
  have hz2_le : z ^ 2 / 2 ≤ Real.exp z := by
    simpa [Nat.factorial] using hpow
  have hexp_le : Real.exp (-z) ≤ 2 * z ^ (-2 : ℝ) := by
    rw [Real.exp_neg, Real.rpow_neg hz_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    have hinv : (Real.exp z)⁻¹ ≤ (z ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by positivity) hz2_le
    simpa [div_eq_mul_inv, mul_comm] using hinv
  rw [expKernel_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
  exact hexp_le

/-- Integral $\int_{[0, \infty)} e^{-z}\,dz = 1$. -/
lemma integral_Ici_zero_expKernel : ∫ z in Ici (0 : ℝ), expKernel z = 1 := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact integral_exp_neg_Ioi_zero

/-- The exponential loyalty kernel $g_0(z) = e^{-z}$ packaged as a `LoyaltyKernel`. -/
noncomputable def expLoyaltyKernel : LoyaltyKernel where
  kernel := expKernel
  continuousOn := continuous_expKernel.continuousOn
  antitoneOn := fun _ _ _ _ h ↦ antitone_expKernel h
  at_zero := expKernel_zero
  isBigO_inv_sq := expKernel_isBigO_inv_sq
  integral_eq_one := integral_Ici_zero_expKernel

/-- The underlying kernel function of `expLoyaltyKernel` is `expKernel`. -/
@[simp] lemma expLoyaltyKernel_kernel : expLoyaltyKernel.kernel = expKernel := by rfl

/-- Pointwise evaluation of `expLoyaltyKernel.kernel`. -/
lemma expLoyaltyKernel_kernel_apply (z : ℝ) : expLoyaltyKernel.kernel z = expKernel z := by rfl

/-- Scaled exponential loyalty function `expLoyaltyKernel.scaled γ z = Real.exp (-(z / γ))`. -/
lemma expLoyaltyKernel_scaled (γ z : ℝ) :
    expLoyaltyKernel.scaled γ z = Real.exp (-(z / γ)) := by
  simp

/-- `expKernel` is $1$-Lipschitz on $[0, \infty)$. -/
lemma expLoyaltyKernel_lipschitz : LipschitzOnWith 1 expKernel (Ici (0 : ℝ)) := by
  refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_deriv_le
    (fun z _ ↦ (hasDerivAt_expKernel z).differentiableAt) ?_
  intro z hz
  rw [deriv_expKernel_eq, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_neg,
    Real.norm_of_nonneg (expKernel_nonneg z)]
  exact expKernel_le_one (mem_Ici.mp hz)

/-- Pointwise Lipschitz bound $|e^{-a} - e^{-b}| \le |a - b|$ for $a, b \ge 0$. -/
lemma abs_expKernel_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |expKernel a - expKernel b| ≤ |a - b| := by
  have h := lipschitzOnWith_iff_dist_le_mul.mp expLoyaltyKernel_lipschitz a ha b hb
  simpa [Real.dist_eq] using h

end Papers.arxiv_2302_07993
