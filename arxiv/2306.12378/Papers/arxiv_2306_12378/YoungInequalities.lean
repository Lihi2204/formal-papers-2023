module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trinh Tuan, "Boundedness in $L_p$ spaces
   for the Hartley-Fourier convolutions operator and their applications", arXiv:2306.12378,
   https://arxiv.org/abs/2306.12378, DOI: https://doi.org/10.1007/s10958-023-06422-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12378.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young

/-!
# Young-Type Inequalities for Hartley–Fourier and Hartley Convolutions

This module formalizes Subsections 3.1 and 3.2 of Trinh Tuan, *"Boundedness in $L_p$ spaces for
the Hartley-Fourier convolutions operator and their applications"*, `arXiv:2306.12378v3`, under
standard Lean axioms:

- Four-term $L_q$ convexity bounds for shifted linear combinations of $f \in L_q(\mathbb{R})$.
- Young-type trilinear and $L_r$ norm inequalities ($1 < p, q, r < \infty$), $L_1$ Banach
  estimates, and $L_\infty$ pointwise and essential-supremum bounds for `hartleyFourierConv`
  and `hartleyConv`.
-/

public section

namespace Papers.arxiv_2306_12378

open MeasureTheory Filter Set
open scoped Topology Convolution ENNReal

/-! ### 1. Four-Term $L_q$ Convexity Estimates -/

private theorem rpow_add_two_le {q : ℝ} (hq : 1 ≤ q) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ q ≤ 2 ^ (q - 1) * (u ^ q + v ^ q) := by
  have hmid := (convexOn_rpow hq).2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hmul := mul_le_mul_of_nonneg_left hmid (by positivity : (0 : ℝ) ≤ 2 ^ q)
  have hL : 2 ^ q * (1 / 2 * u + 1 / 2 * v) ^ q = (u + v) ^ q := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have hR : 2 ^ q * (1 / 2 * u ^ q + 1 / 2 * v ^ q) = 2 ^ (q - 1) * (u ^ q + v ^ q) := by
    rw [show 2 ^ q = 2 ^ (q - 1) * (2 : ℝ) by
      rw [← Real.rpow_add_one (by positivity)]; congr 1; ring]; ring
  linarith

private theorem rpow_add4_le {q : ℝ} (hq : 1 ≤ q) {a₁ a₂ a₃ a₄ : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (h₃ : 0 ≤ a₃) (h₄ : 0 ≤ a₄) :
    (a₁ + a₂ + a₃ + a₄) ^ q ≤ 4 ^ (q - 1) * (a₁ ^ q + a₂ ^ q + a₃ ^ q + a₄ ^ q) := by
  calc (a₁ + a₂ + a₃ + a₄) ^ q
    _ = ((a₁ + a₂) + (a₃ + a₄)) ^ q := by ring_nf
    _ ≤ 2 ^ (q - 1) * ((a₁ + a₂) ^ q + (a₃ + a₄) ^ q) :=
        rpow_add_two_le hq (add_nonneg h₁ h₂) (add_nonneg h₃ h₄)
    _ ≤ 2 ^ (q - 1) * (2 ^ (q - 1) * (a₁ ^ q + a₂ ^ q) + 2 ^ (q - 1) * (a₃ ^ q + a₄ ^ q)) := by
        gcongr <;> exact rpow_add_two_le hq ‹_› ‹_›
    _ = (2 ^ (q - 1) * 2 ^ (q - 1)) * (a₁ ^ q + a₂ ^ q + a₃ ^ q + a₄ ^ q) := by ring
    _ = 4 ^ (q - 1) * (a₁ ^ q + a₂ ^ q + a₃ ^ q + a₄ ^ q) := by
        rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num

private theorem integrable_and_integral_fourShift_rpow_le (c₁ c₂ c₃ c₄ : ℂ) (hc₁ : ‖c₁‖ ≤ 1)
    (hc₂ : ‖c₂‖ ≤ 1) (hc₃ : ‖c₃‖ ≤ 1) (hc₄ : ‖c₄‖ ≤ 1) {q : ℝ} (hq : 1 ≤ q) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      ‖c₁ * f (x + y) + c₂ * f (x - y) + c₃ * f (-x + y) + c₄ * f (-x - y)‖ ^ q) volume ∧
    (∫ y : ℝ, ‖c₁ * f (x + y) + c₂ * f (x - y) + c₃ * f (-x + y) + c₄ * f (-x - y)‖ ^ q) ≤
      4 ^ q * ∫ t : ℝ, ‖f t‖ ^ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have h1 := hf.comp_measurePreserving (measurePreserving_add_left volume x)
  have h2 := hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have h3 := hf.comp_measurePreserving (measurePreserving_add_left volume (-x))
  have h4 := hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume (-x))
  have hsum : MemLp (fun y : ℝ ↦
      c₁ * f (x + y) + c₂ * f (x - y) + c₃ * f (-x + y) + c₄ * f (-x - y))
      (ENNReal.ofReal q) volume :=
    (((h1.const_mul c₁).add (h2.const_mul c₂)).add (h3.const_mul c₃)).add (h4.const_mul c₄)
  have hint_sum : Integrable (fun y : ℝ ↦
      ‖c₁ * f (x + y) + c₂ * f (x - y) + c₃ * f (-x + y) + c₄ * f (-x - y)‖ ^ q) volume := by
    simpa [ENNReal.toReal_ofReal hq_pos.le] using
      hsum.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have hi1 : Integrable (fun y : ℝ ↦ ‖f (x + y)‖ ^ q) volume := by
    simpa [ENNReal.toReal_ofReal hq_pos.le] using
      h1.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have hi2 : Integrable (fun y : ℝ ↦ ‖f (x - y)‖ ^ q) volume := by
    simpa [ENNReal.toReal_ofReal hq_pos.le] using
      h2.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have hi3 : Integrable (fun y : ℝ ↦ ‖f (-x + y)‖ ^ q) volume := by
    simpa [ENNReal.toReal_ofReal hq_pos.le] using
      h3.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have hi4 : Integrable (fun y : ℝ ↦ ‖f (-x - y)‖ ^ q) volume := by
    simpa [ENNReal.toReal_ofReal hq_pos.le] using
      h4.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  refine ⟨hint_sum, ?_⟩
  have hpt : ∀ y : ℝ,
      ‖c₁ * f (x + y) + c₂ * f (x - y) + c₃ * f (-x + y) + c₄ * f (-x - y)‖ ^ q ≤
        4 ^ (q - 1) * (‖f (x + y)‖ ^ q + ‖f (x - y)‖ ^ q + ‖f (-x + y)‖ ^ q +
          ‖f (-x - y)‖ ^ q) := fun y ↦ by
    have htri : ‖c₁ * f (x + y) + c₂ * f (x - y) + c₃ * f (-x + y) + c₄ * f (-x - y)‖ ≤
        ‖f (x + y)‖ + ‖f (x - y)‖ + ‖f (-x + y)‖ + ‖f (-x - y)‖ := by
      calc ‖c₁ * f (x + y) + c₂ * f (x - y) + c₃ * f (-x + y) + c₄ * f (-x - y)‖
        _ ≤ ‖c₁ * f (x + y) + c₂ * f (x - y) + c₃ * f (-x + y)‖ + ‖c₄ * f (-x - y)‖ :=
            norm_add_le _ _
        _ ≤ ‖c₁ * f (x + y) + c₂ * f (x - y)‖ + ‖c₃ * f (-x + y)‖ + ‖c₄ * f (-x - y)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖c₁ * f (x + y)‖ + ‖c₂ * f (x - y)‖ + ‖c₃ * f (-x + y)‖ + ‖c₄ * f (-x - y)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ 1 * ‖f (x + y)‖ + 1 * ‖f (x - y)‖ + 1 * ‖f (-x + y)‖ + 1 * ‖f (-x - y)‖ := by
            simp only [norm_mul]; gcongr
        _ = ‖f (x + y)‖ + ‖f (x - y)‖ + ‖f (-x + y)‖ + ‖f (-x - y)‖ := by ring
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hq_pos.le).trans
      (rpow_add4_le hq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
  have hi_sum : Integrable (fun y : ℝ ↦ ‖f (x + y)‖ ^ q + ‖f (x - y)‖ ^ q +
      ‖f (-x + y)‖ ^ q + ‖f (-x - y)‖ ^ q) volume := ((hi1.add hi2).add hi3).add hi4
  refine (integral_mono hint_sum (hi_sum.const_mul (4 ^ (q - 1))) hpt).trans ?_
  rw [integral_const_mul,
    integral_add (f := fun y ↦ ‖f (x + y)‖ ^ q + ‖f (x - y)‖ ^ q + ‖f (-x + y)‖ ^ q)
      ((hi1.add hi2).add hi3) hi4,
    integral_add (f := fun y ↦ ‖f (x + y)‖ ^ q + ‖f (x - y)‖ ^ q) (hi1.add hi2) hi3,
    integral_add hi1 hi2,
    integral_add_left_eq_self (fun t : ℝ ↦ ‖f t‖ ^ q) x,
    integral_sub_left_eq_self (fun t : ℝ ↦ ‖f t‖ ^ q) volume x,
    integral_add_left_eq_self (fun t : ℝ ↦ ‖f t‖ ^ q) (-x),
    integral_sub_left_eq_self (fun t : ℝ ↦ ‖f t‖ ^ q) volume (-x)]
  have hpow : 4 ^ (q - 1) * (4 : ℝ) = 4 ^ q := by
    rw [← Real.rpow_add_one (by norm_num : (4 : ℝ) ≠ 0)]; congr 1; ring
  exact le_of_eq (by linear_combination (∫ t : ℝ, ‖f t‖ ^ q) * hpow)

/-- Integrability of the $q$-th power of the four-term Hartley–Fourier shift combination for
$f \in L_q(\mathbb{R})$ with $q \ge 1$. -/
theorem integrable_norm_hartleyFourierShift_rpow {q : ℝ} (hq : 1 ≤ q) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      ‖f (x + y) + f (x - y) + Complex.I * f (-x - y) - Complex.I * f (-x + y)‖ ^ q) volume := by
  refine (integrable_and_integral_fourShift_rpow_le 1 1 (-Complex.I) Complex.I
    (by simp) (by simp) (by simp) (by simp) hq hf x).1.congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; congr 2; ring

/-- Four-term $L_q$ convexity bound for the Hartley–Fourier shift kernel:
$\int_{\mathbb{R}} \|f(x+y) + f(x-y) + i f(-x-y) - i f(-x+y)\|^q\,dy \le
4^q \int_{\mathbb{R}} \|f(t)\|^q\,dt$. -/
theorem integral_norm_hartleyFourierShift_rpow_le {q : ℝ} (hq : 1 ≤ q) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) volume) (x : ℝ) :
    (∫ y : ℝ, ‖f (x + y) + f (x - y) + Complex.I * f (-x - y) - Complex.I * f (-x + y)‖ ^ q) ≤
      4 ^ q * ∫ t : ℝ, ‖f t‖ ^ q := by
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)))
    (integrable_and_integral_fourShift_rpow_le 1 1 (-Complex.I) Complex.I
      (by simp) (by simp) (by simp) (by simp) hq hf x).2
  dsimp only; congr 2; ring

/-- Integrability of the $q$-th power of the four-term Hartley shift combination for
$g \in L_q(\mathbb{R})$ with $q \ge 1$. -/
theorem integrable_norm_hartleyShift_rpow {q : ℝ} (hq : 1 ≤ q) {g : ℝ → ℂ}
    (hg : MemLp g (ENNReal.ofReal q) volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ ‖g (x + y) + g (x - y) + g (-x + y) - g (-x - y)‖ ^ q) volume := by
  refine (integrable_and_integral_fourShift_rpow_le 1 1 1 (-1)
    (by simp) (by simp) (by simp) (by simp) hq hg x).1.congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; congr 2; ring

/-- Four-term $L_q$ convexity bound for the Hartley shift kernel:
$\int_{\mathbb{R}} \|g(x+y) + g(x-y) + g(-x+y) - g(-x-y)\|^q\,dy \le
4^q \int_{\mathbb{R}} \|g(t)\|^q\,dt$. -/
theorem integral_norm_hartleyShift_rpow_le {q : ℝ} (hq : 1 ≤ q) {g : ℝ → ℂ}
    (hg : MemLp g (ENNReal.ofReal q) volume) (x : ℝ) :
    (∫ y : ℝ, ‖g (x + y) + g (x - y) + g (-x + y) - g (-x - y)‖ ^ q) ≤
      4 ^ q * ∫ t : ℝ, ‖g t‖ ^ q := by
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)))
    (integrable_and_integral_fourShift_rpow_le 1 1 1 (-1)
      (by simp) (by simp) (by simp) (by simp) hq hg x).2
  dsimp only; congr 2; ring

/-! ### 2. Master Young Estimates for Four-Shift Convolution Operators -/

private theorem four_div_two_sqrt_two_pi : 4 / (2 * √(2 * Real.pi)) = √(2 / Real.pi) := by
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two,
    div_eq_div_iff (by positivity) (by positivity)]
  calc 4 * √Real.pi = 2 * (√2 * √2) * √Real.pi := by rw [Real.mul_self_sqrt zero_le_two]; ring
    _ = √2 * (2 * (√2 * √Real.pi)) := by ring

private noncomputable def shiftOp (c₁ c₂ c₃ c₄ : ℂ) (φ ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * √(2 * Real.pi))) *
    ∫ y : ℝ, φ y * (c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y))

private theorem hartleyFourierConv_eq_shiftOp (f g : ℝ → ℂ) :
    hartleyFourierConv f g = shiftOp 1 1 (-Complex.I) Complex.I g f := by
  ext x; rw [hartleyFourierConv_apply]; dsimp only [shiftOp]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring))

private theorem hartleyConv_eq_shiftOp (f g : ℝ → ℂ) :
    hartleyConv f g = shiftOp 1 1 1 (-1) f g := by
  ext x; rw [hartleyConv_apply]; dsimp only [shiftOp]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring))

private theorem aestronglyMeasurable_shiftOp (c₁ c₂ c₃ c₄ : ℂ) {φ ψ : ℝ → ℂ}
    (hφ : AEStronglyMeasurable φ volume) (hψ : AEStronglyMeasurable ψ volume) :
    AEStronglyMeasurable (shiftOp c₁ c₂ c₃ c₄ φ ψ) volume := by
  have hmp : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) (id : ℝ → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hsub : ∀ {w : ℝ → ℂ}, AEStronglyMeasurable w volume →
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2 * w (p.1 - p.2)) (volume.prod volume) :=
    fun hw ↦ by simpa [ContinuousLinearMap.mul_apply'] using
      hφ.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hw
  have hneg : AEStronglyMeasurable (fun z : ℝ ↦ ψ (-z)) volume :=
    hψ.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have h2 := hsub (hψ.const_mul c₂)
  have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2 * (c₃ * ψ (-p.1 + p.2)))
      (volume.prod volume) :=
    (hsub (hneg.const_mul c₃)).congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [show -(p.1 - p.2) = -p.1 + p.2 by ring])
  have h4 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2 * (c₄ * ψ (-p.1 - p.2)))
      (volume.prod volume) :=
    (hsub (hψ.const_mul c₄)).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2 * (c₁ * ψ (p.1 + p.2)))
      (volume.prod volume) :=
    ((hsub (hneg.const_mul c₁)).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).congr
      (Filter.Eventually.of_forall fun p ↦ by
        change φ p.2 * (c₁ * ψ (-(-p.1 - p.2))) = _; rw [show -(-p.1 - p.2) = p.1 + p.2 by ring])
  have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2 *
      (c₁ * ψ (p.1 + p.2) + c₂ * ψ (p.1 - p.2) + c₃ * ψ (-p.1 + p.2) + c₄ * ψ (-p.1 - p.2)))
      (volume.prod volume) :=
    (((h1.add h2).add h3).add h4).congr (Filter.Eventually.of_forall fun p ↦ by
      change φ p.2 * (c₁ * ψ (p.1 + p.2)) + φ p.2 * (c₂ * ψ (p.1 - p.2)) +
        φ p.2 * (c₃ * ψ (-p.1 + p.2)) + φ p.2 * (c₄ * ψ (-p.1 - p.2)) = _; ring)
  exact hprod.integral_prod_right'.const_mul _

private theorem enorm_shiftOp_le_lconvolution (c₁ c₂ c₃ c₄ : ℂ) (hc₁ : ‖c₁‖ ≤ 1)
    (hc₂ : ‖c₂‖ ≤ 1) (hc₃ : ‖c₃‖ ≤ 1) (hc₄ : ‖c₄‖ ≤ 1) {φ ψ : ℝ → ℂ}
    (hφ : AEStronglyMeasurable φ volume) (hψ : AEStronglyMeasurable ψ volume) (x : ℝ) :
    ‖shiftOp c₁ c₂ c₃ c₄ φ ψ x‖ₑ ≤ ENNReal.ofReal (1 / (2 * √(2 * Real.pi))) *
      ((((fun y ↦ ‖φ y‖ₑ) ⋆ₗ[volume] (fun z ↦ ‖ψ (-z)‖ₑ)) (-x)) +
       (((fun y ↦ ‖φ y‖ₑ) ⋆ₗ[volume] (fun z ↦ ‖ψ z‖ₑ)) x) +
       (((fun y ↦ ‖φ y‖ₑ) ⋆ₗ[volume] (fun z ↦ ‖ψ (-z)‖ₑ)) x) +
       (((fun y ↦ ‖φ y‖ₑ) ⋆ₗ[volume] (fun z ↦ ‖ψ z‖ₑ)) (-x))) := by
  dsimp only [shiftOp]
  have hc : ‖(1 / (2 * √(2 * Real.pi)) : ℂ)‖ₑ = ENNReal.ofReal (1 / (2 * √(2 * Real.pi))) := by
    rw [← ofReal_norm, one_div, norm_inv, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
  rw [eNorm_mul, hc]; gcongr
  have hu : AEMeasurable (fun y : ℝ ↦ ‖φ y‖ₑ) volume := hφ.eNorm
  have hv : AEMeasurable (fun z : ℝ ↦ ‖ψ z‖ₑ) volume := hψ.eNorm
  have hm1 : AEMeasurable (fun y : ℝ ↦ ‖φ y‖ₑ * ‖ψ (x + y)‖ₑ) volume :=
    hu.mul (hv.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume x).quasiMeasurePreserving)
  have hm2 : AEMeasurable (fun y : ℝ ↦ ‖φ y‖ₑ * ‖ψ (x - y)‖ₑ) volume :=
    hu.mul (hv.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
  have hm3 : AEMeasurable (fun y : ℝ ↦ ‖φ y‖ₑ * ‖ψ (-x + y)‖ₑ) volume :=
    hu.mul (hv.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume (-x)).quasiMeasurePreserving)
  have hpt : ∀ y : ℝ,
      ‖φ y * (c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y))‖ₑ ≤
        ‖φ y‖ₑ * ‖ψ (x + y)‖ₑ + ‖φ y‖ₑ * ‖ψ (x - y)‖ₑ +
          ‖φ y‖ₑ * ‖ψ (-x + y)‖ₑ + ‖φ y‖ₑ * ‖ψ (-x - y)‖ₑ := fun y ↦ by
    have hc_enorm : ∀ {c : ℂ}, ‖c‖ ≤ 1 → ‖c‖ₑ ≤ 1 := fun h ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr h
    have hc1' := hc_enorm hc₁; have hc2' := hc_enorm hc₂
    have hc3' := hc_enorm hc₃; have hc4' := hc_enorm hc₄
    have htri : ‖c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y)‖ₑ ≤
        ‖ψ (x + y)‖ₑ + ‖ψ (x - y)‖ₑ + ‖ψ (-x + y)‖ₑ + ‖ψ (-x - y)‖ₑ := by
      calc ‖c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y)‖ₑ
        _ ≤ ‖c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y)‖ₑ + ‖c₄ * ψ (-x - y)‖ₑ :=
            eNorm_add_le _ _
        _ ≤ ‖c₁ * ψ (x + y) + c₂ * ψ (x - y)‖ₑ + ‖c₃ * ψ (-x + y)‖ₑ + ‖c₄ * ψ (-x - y)‖ₑ := by
            gcongr; exact eNorm_add_le _ _
        _ ≤ ‖c₁ * ψ (x + y)‖ₑ + ‖c₂ * ψ (x - y)‖ₑ + ‖c₃ * ψ (-x + y)‖ₑ + ‖c₄ * ψ (-x - y)‖ₑ := by
            gcongr; exact eNorm_add_le _ _
        _ ≤ 1 * ‖ψ (x + y)‖ₑ + 1 * ‖ψ (x - y)‖ₑ + 1 * ‖ψ (-x + y)‖ₑ + 1 * ‖ψ (-x - y)‖ₑ := by
            simp only [eNorm_mul]; gcongr
        _ = ‖ψ (x + y)‖ₑ + ‖ψ (x - y)‖ₑ + ‖ψ (-x + y)‖ₑ + ‖ψ (-x - y)‖ₑ := by simp
    rw [eNorm_mul]
    exact (mul_le_mul_of_nonneg_left htri zero_le).trans_eq (by ring)
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hpt).trans ?_)
  have hm12 : AEMeasurable (fun y : ℝ ↦ ‖φ y‖ₑ * ‖ψ (x + y)‖ₑ + ‖φ y‖ₑ * ‖ψ (x - y)‖ₑ)
      volume := hm1.add hm2
  have hm123 : AEMeasurable (fun y : ℝ ↦ ‖φ y‖ₑ * ‖ψ (x + y)‖ₑ + ‖φ y‖ₑ * ‖ψ (x - y)‖ₑ +
      ‖φ y‖ₑ * ‖ψ (-x + y)‖ₑ) volume := hm12.add hm3
  rw [lintegral_add_left' hm123, lintegral_add_left' hm12, lintegral_add_left' hm1]
  simp only [lconvolution_def]
  have e1 : (∫⁻ y, ‖φ y‖ₑ * ‖ψ (x + y)‖ₑ) = ∫⁻ y, ‖φ y‖ₑ * ‖ψ (-(-y + -x))‖ₑ :=
    lintegral_congr fun y ↦ congrArg (‖φ y‖ₑ * ‖ψ ·‖ₑ) (by ring)
  have e2 : (∫⁻ y, ‖φ y‖ₑ * ‖ψ (x - y)‖ₑ) = ∫⁻ y, ‖φ y‖ₑ * ‖ψ (-y + x)‖ₑ :=
    lintegral_congr fun y ↦ congrArg (‖φ y‖ₑ * ‖ψ ·‖ₑ) (by ring)
  have e3 : (∫⁻ y, ‖φ y‖ₑ * ‖ψ (-x + y)‖ₑ) = ∫⁻ y, ‖φ y‖ₑ * ‖ψ (-(-y + x))‖ₑ :=
    lintegral_congr fun y ↦ congrArg (‖φ y‖ₑ * ‖ψ ·‖ₑ) (by ring)
  have e4 : (∫⁻ y, ‖φ y‖ₑ * ‖ψ (-x - y)‖ₑ) = ∫⁻ y, ‖φ y‖ₑ * ‖ψ (-y + -x)‖ₑ :=
    lintegral_congr fun y ↦ congrArg (‖φ y‖ₑ * ‖ψ ·‖ₑ) (by ring)
  rw [e1, e2, e3, e4]

private theorem eLpNorm_four_symm_le {r M : ℝ≥0∞} (hr : 1 ≤ r) {K₁ K₂ : ℝ → ℝ≥0∞}
    (hK₁_meas : AEStronglyMeasurable K₁ volume) (hK₂_meas : AEStronglyMeasurable K₂ volume)
    (hY1 : eLpNorm K₁ r volume ≤ M) (hY2 : eLpNorm K₂ r volume ≤ M) :
    eLpNorm ((K₂ ∘ Neg.neg) + K₁ + K₂ + (K₁ ∘ Neg.neg)) r volume ≤ 4 * M := by
  have t1 : eLpNorm ((K₂ ∘ Neg.neg) + K₁ + K₂ + (K₁ ∘ Neg.neg)) r volume ≤
      eLpNorm ((K₂ ∘ Neg.neg) + K₁ + K₂) r volume + eLpNorm (K₁ ∘ Neg.neg) r volume :=
    eLpNorm_add_le hr
  have t2 : eLpNorm ((K₂ ∘ Neg.neg) + K₁ + K₂) r volume ≤
      eLpNorm ((K₂ ∘ Neg.neg) + K₁) r volume + eLpNorm K₂ r volume := eLpNorm_add_le hr
  have t3 : eLpNorm ((K₂ ∘ Neg.neg) + K₁) r volume ≤
      eLpNorm (K₂ ∘ Neg.neg) r volume + eLpNorm K₁ r volume := eLpNorm_add_le hr
  rw [eLpNorm_comp_measurePreserving hK₁_meas (Measure.measurePreserving_neg volume)] at t1
  rw [eLpNorm_comp_measurePreserving hK₂_meas (Measure.measurePreserving_neg volume)] at t3
  calc eLpNorm ((K₂ ∘ Neg.neg) + K₁ + K₂ + (K₁ ∘ Neg.neg)) r volume
    _ ≤ eLpNorm ((K₂ ∘ Neg.neg) + K₁ + K₂) r volume + eLpNorm K₁ r volume := t1
    _ ≤ (eLpNorm ((K₂ ∘ Neg.neg) + K₁) r volume + eLpNorm K₂ r volume) + eLpNorm K₁ r volume := by
        gcongr
    _ ≤ (eLpNorm K₂ r volume + eLpNorm K₁ r volume + eLpNorm K₂ r volume) +
          eLpNorm K₁ r volume := by gcongr
    _ ≤ (M + M + M) + M := by gcongr
    _ = 4 * M := by ring

private theorem eLpNorm_shiftOp_le (c₁ c₂ c₃ c₄ : ℂ) (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1)
    (hc₃ : ‖c₃‖ ≤ 1) (hc₄ : ‖c₄‖ ≤ 1) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹) {φ ψ : ℝ → ℂ} (hφ : AEStronglyMeasurable φ volume)
    (hψ : AEStronglyMeasurable ψ volume) :
    eLpNorm (shiftOp c₁ c₂ c₃ c₄ φ ψ) r volume ≤
      ENNReal.ofReal √(2 / Real.pi) * eLpNorm φ p volume * eLpNorm ψ q volume := by
  have hu : AEMeasurable (fun y : ℝ ↦ ‖φ y‖ₑ) volume := hφ.eNorm
  have hv : AEMeasurable (fun z : ℝ ↦ ‖ψ z‖ₑ) volume := hψ.eNorm
  have hv_neg : AEMeasurable (fun z : ℝ ↦ ‖ψ (-z)‖ₑ) volume :=
    hv.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  let K₁ : ℝ → ℝ≥0∞ := (fun y ↦ ‖φ y‖ₑ) ⋆ₗ[volume] (fun z ↦ ‖ψ z‖ₑ)
  let K₂ : ℝ → ℝ≥0∞ := (fun y ↦ ‖φ y‖ₑ) ⋆ₗ[volume] (fun z ↦ ‖ψ (-z)‖ₑ)
  have hstep1 : eLpNorm (shiftOp c₁ c₂ c₃ c₄ φ ψ) r volume ≤
      ENNReal.ofReal (1 / (2 * √(2 * Real.pi))) *
        eLpNorm ((K₂ ∘ Neg.neg) + K₁ + K₂ + (K₁ ∘ Neg.neg)) r volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r (aestronglyMeasurable_shiftOp _ _ _ _ hφ hψ)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [eNorm_eq_self]
    exact enorm_shiftOp_le_lconvolution c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃ hc₄ hφ hψ x
  have hv_eq : eLpNorm (fun z : ℝ ↦ ‖ψ (-z)‖ₑ) q volume = eLpNorm (fun z : ℝ ↦ ‖ψ z‖ₑ) q volume :=
    eLpNorm_comp_measurePreserving hv.aestronglyMeasurable (Measure.measurePreserving_neg volume)
  have hY1 : eLpNorm K₁ r volume ≤ eLpNorm φ p volume * eLpNorm ψ q volume :=
    (eLpNorm_lconvolution_le hp hq hpqr hu hv).trans_eq
      (by rw [eLpNorm_eNorm _ hφ, eLpNorm_eNorm _ hψ])
  have hY2 : eLpNorm K₂ r volume ≤ eLpNorm φ p volume * eLpNorm ψ q volume :=
    (eLpNorm_lconvolution_le hp hq hpqr hu hv_neg).trans_eq
      (by rw [hv_eq, eLpNorm_eNorm _ hφ, eLpNorm_eNorm _ hψ])
  have hS := eLpNorm_four_symm_le hr (aemeasurable_lconvolution hu hv).aestronglyMeasurable
    (aemeasurable_lconvolution hu hv_neg).aestronglyMeasurable hY1 hY2
  have hc_four : ENNReal.ofReal (1 / (2 * √(2 * Real.pi))) * 4 =
      ENNReal.ofReal √(2 / Real.pi) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div, four_div_two_sqrt_two_pi]
  calc eLpNorm (shiftOp c₁ c₂ c₃ c₄ φ ψ) r volume
    _ ≤ ENNReal.ofReal (1 / (2 * √(2 * Real.pi))) *
          (4 * (eLpNorm φ p volume * eLpNorm ψ q volume)) := hstep1.trans (by gcongr)
    _ = ENNReal.ofReal √(2 / Real.pi) * eLpNorm φ p volume * eLpNorm ψ q volume := by
        rw [← mul_assoc, hc_four, mul_assoc]

private theorem memLp_and_lpNorm_shiftOp_le (c₁ c₂ c₃ c₄ : ℂ) (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1)
    (hc₃ : ‖c₃‖ ≤ 1) (hc₄ : ‖c₄‖ ≤ 1) {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {φ ψ : ℝ → ℂ} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hψ : MemLp ψ (ENNReal.ofReal q) volume) :
    MemLp (shiftOp c₁ c₂ c₃ c₄ φ ψ) (ENNReal.ofReal r) volume ∧
    lpNorm r (shiftOp c₁ c₂ c₃ c₄ φ ψ) ≤ √(2 / Real.pi) * lpNorm p φ * lpNorm q ψ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hexp : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = 1 + (ENNReal.ofReal r)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact congrArg ENNReal.ofReal (by simpa only [one_div] using hpqr)
  have hbound := eLpNorm_shiftOp_le c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃ hc₄ (ENNReal.one_le_ofReal.mpr hp.le)
    (ENNReal.one_le_ofReal.mpr hq.le) (ENNReal.one_le_ofReal.mpr hr.le) hexp
    hφ.aestronglyMeasurable hψ.aestronglyMeasurable
  have hrhs_lt : ENNReal.ofReal √(2 / Real.pi) * eLpNorm φ (ENNReal.ofReal p) volume *
      eLpNorm ψ (ENNReal.ofReal q) volume < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top)
      hψ.eLpNorm_lt_top
  refine ⟨hbound.trans_lt hrhs_lt, ?_⟩
  rw [lpNorm_apply, lpNorm_apply, lpNorm_apply]
  have htr := ENNReal.toReal_mono hrhs_lt.ne hbound
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htr

private theorem trilinear_shiftOp_le (c₁ c₂ c₃ c₄ : ℂ) (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1)
    (hc₃ : ‖c₃‖ ≤ 1) (hc₄ : ‖c₄‖ ≤ 1) {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q + 1 / r = 2) {φ ψ h : ℝ → ℂ} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hψ : MemLp ψ (ENNReal.ofReal q) volume) (hh : MemLp h (ENNReal.ofReal r) volume) :
    Integrable (fun x : ℝ ↦ shiftOp c₁ c₂ c₃ c₄ φ ψ x * h x) volume ∧
    ‖∫ x : ℝ, shiftOp c₁ c₂ c₃ c₄ φ ψ x * h x‖ ≤
      √(2 / Real.pi) * lpNorm p φ * lpNorm q ψ * lpNorm r h := by
  let r' : ℝ := r / (r - 1)
  have hr' : 1 < r' := by rw [one_lt_div (sub_pos.mpr hr)]; linarith
  have hconj : r'.HolderConjugate r := by
    rw [Real.holderConjugate_comm, Real.holderConjugate_iff_eq_conjExponent hr]
  have hinv_r' : 1 / r' + 1 / r = 1 := by
    simpa only [one_div] using (Real.holderConjugate_iff.mp hconj).2
  obtain ⟨hmem, hnorm⟩ := memLp_and_lpNorm_shiftOp_le c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃ hc₄
    hp hq hr' (by linarith) hφ hψ
  have hht : ENNReal.HolderTriple (ENNReal.ofReal r') (ENNReal.ofReal r) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hr'),
      ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hr),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
    exact congrArg ENNReal.ofReal (by simpa only [one_div] using hinv_r')⟩
  refine ⟨hmem.integrable_mul hh, ?_⟩
  have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hconj hmem hh
  rw [← lpNorm_rpow_eq_integral_norm_rpow hr'.le hmem,
    ← lpNorm_rpow_eq_integral_norm_rpow hr.le hh,
    ← Real.rpow_mul (lpNorm_nonneg _ _), ← Real.rpow_mul (lpNorm_nonneg _ _),
    mul_one_div_cancel (zero_lt_one.trans hr').ne',
    mul_one_div_cancel (zero_lt_one.trans hr).ne', Real.rpow_one, Real.rpow_one] at hhold
  calc ‖∫ x : ℝ, shiftOp c₁ c₂ c₃ c₄ φ ψ x * h x‖
    _ ≤ ∫ x : ℝ, ‖shiftOp c₁ c₂ c₃ c₄ φ ψ x * h x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖shiftOp c₁ c₂ c₃ c₄ φ ψ x‖ * ‖h x‖ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_mul _ _)
    _ ≤ lpNorm r' (shiftOp c₁ c₂ c₃ c₄ φ ψ) * lpNorm r h := hhold
    _ ≤ (√(2 / Real.pi) * lpNorm p φ * lpNorm q ψ) * lpNorm r h :=
        mul_le_mul_of_nonneg_right hnorm (lpNorm_nonneg r h)
    _ = √(2 / Real.pi) * lpNorm p φ * lpNorm q ψ * lpNorm r h := by ring

private theorem lpNorm_one_shiftOp_le (c₁ c₂ c₃ c₄ : ℂ) (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1)
    (hc₃ : ‖c₃‖ ≤ 1) (hc₄ : ‖c₄‖ ≤ 1) {φ ψ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hψ : Integrable ψ volume) :
    lpNorm 1 (shiftOp c₁ c₂ c₃ c₄ φ ψ) ≤ √(2 / Real.pi) * lpNorm 1 φ * lpNorm 1 ψ := by
  have hbound := eLpNorm_shiftOp_le c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃ hc₄ le_rfl le_rfl le_rfl (by simp)
    hφ.aestronglyMeasurable hψ.aestronglyMeasurable
  have hrhs_lt : ENNReal.ofReal √(2 / Real.pi) * eLpNorm φ 1 volume * eLpNorm ψ 1 volume < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (memLp_one_iff_integrable.mpr hφ).eLpNorm_lt_top)
      (memLp_one_iff_integrable.mpr hψ).eLpNorm_lt_top
  have htr := ENNReal.toReal_mono hrhs_lt.ne hbound
  rw [lpNorm_apply, lpNorm_apply, lpNorm_apply, ENNReal.ofReal_one]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htr

private theorem norm_shiftOp_le_of_conj (c₁ c₂ c₃ c₄ : ℂ) (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1)
    (hc₃ : ‖c₃‖ ≤ 1) (hc₄ : ‖c₄‖ ≤ 1) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {φ ψ : ℝ → ℂ} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hψ : MemLp ψ (ENNReal.ofReal q) volume) (x : ℝ) :
    ‖shiftOp c₁ c₂ c₃ c₄ φ ψ x‖ ≤ √(2 / Real.pi) * lpNorm p φ * lpNorm q ψ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hconj : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩
  let u : ℝ → ℝ≥0∞ := fun y ↦ ‖φ y‖ₑ
  let v : ℝ → ℝ≥0∞ := fun z ↦ ‖ψ z‖ₑ
  let v_neg : ℝ → ℝ≥0∞ := fun z ↦ ‖ψ (-z)‖ₑ
  have hu : AEMeasurable u volume := hφ.aestronglyMeasurable.eNorm
  have hv : AEMeasurable v volume := hψ.aestronglyMeasurable.eNorm
  have hv_neg : AEMeasurable v_neg volume :=
    hv.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hlconv_le : ∀ {w : ℝ → ℝ≥0∞}, AEMeasurable w volume →
      eLpNorm w (ENNReal.ofReal q) volume = eLpNorm ψ (ENNReal.ofReal q) volume →
      ∀ z : ℝ, ((u ⋆ₗ[volume] w) z) ≤
        eLpNorm φ (ENNReal.ofReal p) volume * eLpNorm ψ (ENNReal.ofReal q) volume :=
    fun {w} hw hweq z ↦ by
      have hwz : AEMeasurable (fun y : ℝ ↦ w (-y + z)) volume :=
        (hw.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving).congr
          (Filter.Eventually.of_forall fun y ↦ congrArg w (by ring))
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hu hwz
      have hshift : (∫⁻ y, w (-y + z) ^ q) = ∫⁻ y, w y ^ q :=
        (lintegral_congr fun y ↦ congrArg (w · ^ q) (by ring)).trans
          (lintegral_sub_left_eq_self (fun y ↦ w y ^ q) z)
      have hhold' : (∫⁻ y, u y * w (-y + z)) ≤
          (∫⁻ y, u y ^ p) ^ (1 / p) * (∫⁻ y, w (-y + z) ^ q) ^ (1 / q) := by
        simpa only [Pi.mul_apply] using hhold
      rw [lconvolution_def]
      refine hhold'.trans_eq ?_
      rw [hshift, ← hweq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hφ.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hw.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le]
      simp only [eNorm_eq_self, u]
  have hv_eq : eLpNorm v (ENNReal.ofReal q) volume = eLpNorm ψ (ENNReal.ofReal q) volume :=
    eLpNorm_eNorm _ hψ.aestronglyMeasurable
  have hv_neg_eq :
      eLpNorm v_neg (ENNReal.ofReal q) volume = eLpNorm ψ (ENNReal.ofReal q) volume := by
    rw [show v_neg = v ∘ Neg.neg from rfl, eLpNorm_comp_measurePreserving hv.aestronglyMeasurable
      (Measure.measurePreserving_neg volume), hv_eq]
  let M := eLpNorm φ (ENNReal.ofReal p) volume * eLpNorm ψ (ENNReal.ofReal q) volume
  have b1 := hlconv_le hv_neg hv_neg_eq (-x); have b2 := hlconv_le hv hv_eq x
  have b3 := hlconv_le hv_neg hv_neg_eq x; have b4 := hlconv_le hv hv_eq (-x)
  have hsum : ((u ⋆ₗ[volume] v_neg) (-x)) + ((u ⋆ₗ[volume] v) x) +
      ((u ⋆ₗ[volume] v_neg) x) + ((u ⋆ₗ[volume] v) (-x)) ≤ 4 * M :=
    (add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans_eq (by ring)
  have he : ‖shiftOp c₁ c₂ c₃ c₄ φ ψ x‖ₑ ≤ ENNReal.ofReal √(2 / Real.pi) * M := by
    calc ‖shiftOp c₁ c₂ c₃ c₄ φ ψ x‖ₑ
      _ ≤ ENNReal.ofReal (1 / (2 * √(2 * Real.pi))) *
            (((u ⋆ₗ[volume] v_neg) (-x)) + ((u ⋆ₗ[volume] v) x) +
              ((u ⋆ₗ[volume] v_neg) x) + ((u ⋆ₗ[volume] v) (-x))) :=
          enorm_shiftOp_le_lconvolution c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃ hc₄
            hφ.aestronglyMeasurable hψ.aestronglyMeasurable x
      _ ≤ ENNReal.ofReal (1 / (2 * √(2 * Real.pi))) * (4 * M) := by gcongr
      _ = ENNReal.ofReal √(2 / Real.pi) * M := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div, four_div_two_sqrt_two_pi]
  have hrhs_lt : ENNReal.ofReal √(2 / Real.pi) * M < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hφ.eLpNorm_lt_top hψ.eLpNorm_lt_top)
  have htr := ENNReal.toReal_mono hrhs_lt.ne he
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← lpNorm_apply, ← lpNorm_apply] at htr
  exact htr.trans_eq (mul_assoc _ _ _).symm

/-! ### 3. Subsection 3.1: Young's Inequalities for the Hartley–Fourier Convolution -/

/-- Integrability of $(f \underset{H_1, F}{*} g)(x)\,h(x)$ for $p, q, r \in (1, \infty)$
satisfying $\frac{1}{p} + \frac{1}{q} + \frac{1}{r} = 2$, with $g \in L_p(\mathbb{R})$,
$f \in L_q(\mathbb{R})$, and $h \in L_r(\mathbb{R})$. -/
theorem integrable_hartleyFourierConv_mul {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q + 1 / r = 2) {f g h : ℝ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal q) volume)
    (hh : MemLp h (ENNReal.ofReal r) volume) :
    Integrable (fun x : ℝ ↦ hartleyFourierConv f g x * h x) volume := by
  rw [hartleyFourierConv_eq_shiftOp]
  exact (trilinear_shiftOp_le 1 1 (-Complex.I) Complex.I (by simp) (by simp) (by simp) (by simp)
    hp hq hr hpqr hg hf hh).1

/-- Trilinear Young-type inequality for `hartleyFourierConv`: for $p, q, r \in (1, \infty)$ with
$\frac{1}{p} + \frac{1}{q} + \frac{1}{r} = 2$,
$\left\|\int_{\mathbb{R}} (f \underset{H_1, F}{*} g)(x)\,h(x)\,dx\right\| \le
\sqrt{\frac{2}{\pi}}\,\|g\|_{L_p}\,\|f\|_{L_q}\,\|h\|_{L_r}$. -/
theorem young_trilinear_hartleyFourierConv {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q + 1 / r = 2) {f g h : ℝ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal q) volume)
    (hh : MemLp h (ENNReal.ofReal r) volume) :
    ‖∫ x : ℝ, hartleyFourierConv f g x * h x‖ ≤
      √(2 / Real.pi) * lpNorm p g * lpNorm q f * lpNorm r h := by
  rw [hartleyFourierConv_eq_shiftOp]
  exact (trilinear_shiftOp_le 1 1 (-Complex.I) Complex.I (by simp) (by simp) (by simp) (by simp)
    hp hq hr hpqr hg hf hh).2

/-- Membership $f \underset{H_1, F}{*} g \in L_r(\mathbb{R})$ for $p, q, r > 1$ satisfying
$\frac{1}{p} + \frac{1}{q} = 1 + \frac{1}{r}$ with $g \in L_p(\mathbb{R})$ and
$f \in L_q(\mathbb{R})$. -/
theorem memLp_hartleyFourierConv {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {f g : ℝ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (hartleyFourierConv f g) (ENNReal.ofReal r) volume := by
  rw [hartleyFourierConv_eq_shiftOp]
  exact (memLp_and_lpNorm_shiftOp_le 1 1 (-Complex.I) Complex.I
    (by simp) (by simp) (by simp) (by simp) hp hq hr hpqr hg hf).1

/-- Young's $L_r$ norm inequality for `hartleyFourierConv`: for $p, q, r > 1$ with
$\frac{1}{p} + \frac{1}{q} = 1 + \frac{1}{r}$,
$\|f \underset{H_1, F}{*} g\|_{L_r} \le \sqrt{\frac{2}{\pi}}\,\|g\|_{L_p}\,\|f\|_{L_q}$. -/
theorem young_hartleyFourierConv_lp_le {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {f g : ℝ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal q) volume) :
    lpNorm r (hartleyFourierConv f g) ≤ √(2 / Real.pi) * lpNorm p g * lpNorm q f := by
  rw [hartleyFourierConv_eq_shiftOp]
  exact (memLp_and_lpNorm_shiftOp_le 1 1 (-Complex.I) Complex.I
    (by simp) (by simp) (by simp) (by simp) hp hq hr hpqr hg hf).2

/-- $L_1$ Banach norm inequality $\|f \underset{H_1, F}{*} g\|_{L_1} \le
\sqrt{\frac{2}{\pi}}\,\|f\|_{L_1}\,\|g\|_{L_1}$ for $f, g \in L_1(\mathbb{R})$. -/
theorem young_hartleyFourierConv_l1_le {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    lpNorm 1 (hartleyFourierConv f g) ≤ √(2 / Real.pi) * lpNorm 1 f * lpNorm 1 g := by
  rw [hartleyFourierConv_eq_shiftOp]
  have h := lpNorm_one_shiftOp_le 1 1 (-Complex.I) Complex.I
    (by simp) (by simp) (by simp) (by simp) hg hf
  linarith

/-- Integral-of-norm form of the $L_1$ inequality for `hartleyFourierConv`. -/
theorem integral_norm_hartleyFourierConv_le {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    (∫ x : ℝ, ‖hartleyFourierConv f g x‖) ≤
      √(2 / Real.pi) * (∫ x : ℝ, ‖f x‖) * ∫ x : ℝ, ‖g x‖ := by
  rw [← lpNorm_one_eq_integral_norm (integrable_hartleyFourierConv hf hg),
    ← lpNorm_one_eq_integral_norm hf, ← lpNorm_one_eq_integral_norm hg]
  exact young_hartleyFourierConv_l1_le hf hg

/-- Pointwise $L_\infty$ bound on `hartleyFourierConv` for conjugate exponents $p, q > 1$ with
$\frac{1}{p} + \frac{1}{q} = 1$, $g \in L_p(\mathbb{R})$, and $f \in L_q(\mathbb{R})$. -/
theorem norm_hartleyFourierConv_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : ℝ → ℂ} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal q) volume) (x : ℝ) :
    ‖hartleyFourierConv f g x‖ ≤ √(2 / Real.pi) * lpNorm p g * lpNorm q f := by
  rw [hartleyFourierConv_eq_shiftOp]
  exact norm_shiftOp_le_of_conj 1 1 (-Complex.I) Complex.I
    (by simp) (by simp) (by simp) (by simp) hp hq hpq hg hf x

/-- Essential boundedness $f \underset{H_1, F}{*} g \in L_\infty(\mathbb{R})$ for conjugate
exponents $p, q > 1$ with $\frac{1}{p} + \frac{1}{q} = 1$. -/
theorem memLp_top_hartleyFourierConv {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : ℝ → ℂ} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (hartleyFourierConv f g) ∞ volume := by
  have hm : AEStronglyMeasurable (hartleyFourierConv f g) volume := by
    rw [hartleyFourierConv_eq_shiftOp]
    exact aestronglyMeasurable_shiftOp 1 1 (-Complex.I) Complex.I
      hg.aestronglyMeasurable hf.aestronglyMeasurable
  exact memLp_top_of_bound hm (√(2 / Real.pi) * lpNorm p g * lpNorm q f)
    (Filter.Eventually.of_forall (norm_hartleyFourierConv_le hp hq hpq hg hf))

/-- Essential supremum norm bound $\|f \underset{H_1, F}{*} g\|_{L_\infty} \le
\sqrt{\frac{2}{\pi}}\,\|g\|_{L_p}\,\|f\|_{L_q}$ for conjugate exponents $p, q > 1$. -/
theorem eLpNorm_top_hartleyFourierConv_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {f g : ℝ → ℂ} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    (eLpNorm (hartleyFourierConv f g) ∞ volume).toReal ≤
      √(2 / Real.pi) * lpNorm p g * lpNorm q f := by
  let C : ℝ := √(2 / Real.pi) * lpNorm p g * lpNorm q f
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (lpNorm_nonneg p g))
    (lpNorm_nonneg q f)
  have he : eLpNorm (hartleyFourierConv f g) ∞ volume ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top (memLp_top_hartleyFourierConv hp hq hpq hg hf).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound
      (Filter.Eventually.of_forall (norm_hartleyFourierConv_le hp hq hpq hg hf))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hC)

/-! ### 4. Subsection 3.2: Young's Inequalities for the Hartley Convolution -/

/-- Integrability of $(f \underset{H_k}{*} g)(x)\,h(x)$ for $p, q, r \in (1, \infty)$ satisfying
$\frac{1}{p} + \frac{1}{q} + \frac{1}{r} = 2$, with $f \in L_p(\mathbb{R})$,
$g \in L_q(\mathbb{R})$, and $h \in L_r(\mathbb{R})$. -/
theorem integrable_hartleyConv_mul {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q + 1 / r = 2) {f g h : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (hh : MemLp h (ENNReal.ofReal r) volume) :
    Integrable (fun x : ℝ ↦ hartleyConv f g x * h x) volume := by
  rw [hartleyConv_eq_shiftOp]
  exact (trilinear_shiftOp_le 1 1 1 (-1) (by simp) (by simp) (by simp) (by simp)
    hp hq hr hpqr hf hg hh).1

/-- Trilinear Young-type inequality for `hartleyConv`: for $p, q, r \in (1, \infty)$ with
$\frac{1}{p} + \frac{1}{q} + \frac{1}{r} = 2$,
$\left\|\int_{\mathbb{R}} (f \underset{H_k}{*} g)(x)\,h(x)\,dx\right\| \le
\sqrt{\frac{2}{\pi}}\,\|f\|_{L_p}\,\|g\|_{L_q}\,\|h\|_{L_r}$. -/
theorem young_trilinear_hartleyConv {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q + 1 / r = 2) {f g h : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (hh : MemLp h (ENNReal.ofReal r) volume) :
    ‖∫ x : ℝ, hartleyConv f g x * h x‖ ≤
      √(2 / Real.pi) * lpNorm p f * lpNorm q g * lpNorm r h := by
  rw [hartleyConv_eq_shiftOp]
  exact (trilinear_shiftOp_le 1 1 1 (-1) (by simp) (by simp) (by simp) (by simp)
    hp hq hr hpqr hf hg hh).2

/-- Membership $f \underset{H_k}{*} g \in L_r(\mathbb{R})$ for $p, q, r > 1$ satisfying
$\frac{1}{p} + \frac{1}{q} = 1 + \frac{1}{r}$ with $f \in L_p(\mathbb{R})$ and
$g \in L_q(\mathbb{R})$. -/
theorem memLp_hartleyConv {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {f g : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume) :
    MemLp (hartleyConv f g) (ENNReal.ofReal r) volume := by
  rw [hartleyConv_eq_shiftOp]
  exact (memLp_and_lpNorm_shiftOp_le 1 1 1 (-1)
    (by simp) (by simp) (by simp) (by simp) hp hq hr hpqr hf hg).1

/-- Young's $L_r$ norm inequality for `hartleyConv`: for $p, q, r > 1$ with
$\frac{1}{p} + \frac{1}{q} = 1 + \frac{1}{r}$,
$\|f \underset{H_k}{*} g\|_{L_r} \le \sqrt{\frac{2}{\pi}}\,\|f\|_{L_p}\,\|g\|_{L_q}$. -/
theorem young_hartleyConv_lp_le {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {f g : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume) :
    lpNorm r (hartleyConv f g) ≤ √(2 / Real.pi) * lpNorm p f * lpNorm q g := by
  rw [hartleyConv_eq_shiftOp]
  exact (memLp_and_lpNorm_shiftOp_le 1 1 1 (-1)
    (by simp) (by simp) (by simp) (by simp) hp hq hr hpqr hf hg).2

/-- $L_1$ Banach norm inequality $\|f \underset{H_k}{*} g\|_{L_1} \le
\sqrt{\frac{2}{\pi}}\,\|f\|_{L_1}\,\|g\|_{L_1}$ for $f, g \in L_1(\mathbb{R})$. -/
theorem young_hartleyConv_l1_le {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    lpNorm 1 (hartleyConv f g) ≤ √(2 / Real.pi) * lpNorm 1 f * lpNorm 1 g := by
  rw [hartleyConv_eq_shiftOp]
  exact lpNorm_one_shiftOp_le 1 1 1 (-1) (by simp) (by simp) (by simp) (by simp) hf hg

/-- Integral-of-norm form of the $L_1$ inequality for `hartleyConv`. -/
theorem integral_norm_hartleyConv_le {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    (∫ x : ℝ, ‖hartleyConv f g x‖) ≤
      √(2 / Real.pi) * (∫ x : ℝ, ‖f x‖) * ∫ x : ℝ, ‖g x‖ := by
  rw [← lpNorm_one_eq_integral_norm (integrable_hartleyConv hf hg),
    ← lpNorm_one_eq_integral_norm hf, ← lpNorm_one_eq_integral_norm hg]
  exact young_hartleyConv_l1_le hf hg

/-- Pointwise $L_\infty$ bound on `hartleyConv` for conjugate exponents $p, q > 1$ with
$\frac{1}{p} + \frac{1}{q} = 1$, $f \in L_p(\mathbb{R})$, and $g \in L_q(\mathbb{R})$. -/
theorem norm_hartleyConv_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) (x : ℝ) :
    ‖hartleyConv f g x‖ ≤ √(2 / Real.pi) * lpNorm p f * lpNorm q g := by
  rw [hartleyConv_eq_shiftOp]
  exact norm_shiftOp_le_of_conj 1 1 1 (-1)
    (by simp) (by simp) (by simp) (by simp) hp hq hpq hf hg x

/-- Essential boundedness $f \underset{H_k}{*} g \in L_\infty(\mathbb{R})$ for conjugate
exponents $p, q > 1$ with $\frac{1}{p} + \frac{1}{q} = 1$. -/
theorem memLp_top_hartleyConv {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    MemLp (hartleyConv f g) ∞ volume := by
  have hm : AEStronglyMeasurable (hartleyConv f g) volume := by
    rw [hartleyConv_eq_shiftOp]
    exact aestronglyMeasurable_shiftOp 1 1 1 (-1)
      hf.aestronglyMeasurable hg.aestronglyMeasurable
  exact memLp_top_of_bound hm (√(2 / Real.pi) * lpNorm p f * lpNorm q g)
    (Filter.Eventually.of_forall (norm_hartleyConv_le hp hq hpq hf hg))

/-- Essential supremum norm bound $\|f \underset{H_k}{*} g\|_{L_\infty} \le
\sqrt{\frac{2}{\pi}}\,\|f\|_{L_p}\,\|g\|_{L_q}$ for conjugate exponents $p, q > 1$. -/
theorem eLpNorm_top_hartleyConv_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    (eLpNorm (hartleyConv f g) ∞ volume).toReal ≤
      √(2 / Real.pi) * lpNorm p f * lpNorm q g := by
  let C : ℝ := √(2 / Real.pi) * lpNorm p f * lpNorm q g
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (lpNorm_nonneg p f))
    (lpNorm_nonneg q g)
  have he : eLpNorm (hartleyConv f g) ∞ volume ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top (memLp_top_hartleyConv hp hq hpq hf hg).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound
      (Filter.Eventually.of_forall (norm_hartleyConv_le hp hq hpq hf hg))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hC)

end Papers.arxiv_2306_12378
