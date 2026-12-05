module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to Sobolev-type inequality with bounded potential in
   1D", arXiv:2311.00708, https://arxiv.org/abs/2311.00708. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00708.SecondMinimization

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Potential Representation Formulas, Second-Order Criteria, and Explicit Example

Formalizes Section 5 of Vina Apriliani, Masato Kimura, and Hiroshi
Ohtsuka, *Two-step minimization approach to Sobolev-type inequality with bounded potential in 1D*
(`arXiv:2311.00708`, L897–1135): the auxiliary functions `h_± = φ_±^2`, `ℓ_± = log φ_±`,
`H_±`, the Wronskian and potential representation identities (`\eqref{L1}`–`\eqref{L5}`,
`\eqref{VV}`), the three equivalent second-order minimality criteria of Theorem `\label{study4}`,
and the explicit inhomogeneous potential example (`\eqref{vp+}`–L1134).

## Main declarations

* **Auxiliary functions (`L908–913`)**:
  `Papers.arxiv_2311_00708.fundSqPlus`, `Papers.arxiv_2311_00708.fundSqMinus`,
  `Papers.arxiv_2311_00708.logFundPlus`, `Papers.arxiv_2311_00708.logFundMinus`,
  `Papers.arxiv_2311_00708.intInvFundSqPlus`, `Papers.arxiv_2311_00708.intInvFundSqMinus`.
* **Wronskian and representation identities (Proposition, `\eqref{L1}`–`\eqref{L5}`,
  `\eqref{VV}`)**:
  `Papers.arxiv_2311_00708.wronskian_fundSol_pos`,
  `Papers.arxiv_2311_00708.wronskian_fundSol_eq`,
  `Papers.arxiv_2311_00708.oneSidedDeriv_eq_logFundDeriv`,
  `Papers.arxiv_2311_00708.fundSolMinus_eq_mul_intInvFundSqPlus`,
  `Papers.arxiv_2311_00708.fundSolPlus_eq_mul_intInvFundSqMinus`,
  `Papers.arxiv_2311_00708.ae_potential_eq_deriv_deriv_logFundPlus`,
  `Papers.arxiv_2311_00708.ae_potential_eq_deriv_deriv_logFundMinus`,
  `Papers.arxiv_2311_00708.firstMinValue_eq_sub_deriv_logFund`,
  `Papers.arxiv_2311_00708.deriv_firstMinValue_eq_neg_mul_add_deriv_logFund`,
  `Papers.arxiv_2311_00708.deriv_firstMinValue_eq_intInvFundSqPlus`,
  `Papers.arxiv_2311_00708.deriv_firstMinValue_eq_intInvFundSqMinus`,
  `Papers.arxiv_2311_00708.ae_deriv_deriv_firstMinValue_eq_logFund`.
* **Second-order optimality criteria (Theorem `\label{study4}`)**:
  `Papers.arxiv_2311_00708.mem_criticalMinSet_iff_logFundDeriv`,
  `Papers.arxiv_2311_00708.mem_criticalMinSet_iff_fundSqPlus`,
  `Papers.arxiv_2311_00708.mem_criticalMinSet_iff_fundSqMinus`.
* **Explicit inhomogeneous potential example (`\eqref{vp+}`–L1134)**:
  `Papers.arxiv_2311_00708.examplePotential`,
  `Papers.arxiv_2311_00708.example_isBoundedPotential`,
  `Papers.arxiv_2311_00708.fundSolPlus_examplePotential`,
  `Papers.arxiv_2311_00708.fundSolMinus_examplePotential`,
  `Papers.arxiv_2311_00708.criticalMinSet_examplePotential`,
  `Papers.arxiv_2311_00708.sobolevMinConst_examplePotential`,
  `Papers.arxiv_2311_00708.sobolevMinimizers_examplePotential`.

## Source correspondence

* `arXiv:2311.00708`, Section 5, L897–1135:
  Proposition (`\eqref{L1}`–`\eqref{L5}`, `\eqref{VV}`), Theorem `\label{study4}`, and
  Example (`\eqref{vp+}`–L1134).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open TauCeti TauCeti.W1p
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2311_00708

local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Auxiliary functions `h_±`, `ℓ_±`, and `H_±` (`L908–913`) -/

section AuxiliaryFunctions

/-- Squared right decaying fundamental solution `h_+(x) := φ_+(x)^2` (`L909`). -/
def fundSqPlus (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (fundSolPlus V x) ^ 2

/-- Definitional formula for `fundSqPlus`. -/
theorem fundSqPlus_def (V : ℝ → ℝ) (x : ℝ) :
    fundSqPlus V x = (fundSolPlus V x) ^ 2 := by unfold fundSqPlus; rfl

/-- Squared left decaying fundamental solution `h_-(x) := φ_-(x)^2` (`L909`). -/
def fundSqMinus (V : ℝ → ℝ) (x : ℝ) : ℝ := (fundSolMinus V x) ^ 2

/-- Definitional formula for `fundSqMinus`. -/
theorem fundSqMinus_def (V : ℝ → ℝ) (x : ℝ) :
    fundSqMinus V x = (fundSolMinus V x) ^ 2 := by unfold fundSqMinus; rfl

/-- Logarithm `ℓ_+(x) := log φ_+(x)` (`L910`). -/
def logFundPlus (V : ℝ → ℝ) (x : ℝ) : ℝ := Real.log (fundSolPlus V x)

/-- Definitional formula for `logFundPlus`. -/
theorem logFundPlus_def (V : ℝ → ℝ) (x : ℝ) :
    logFundPlus V x = Real.log (fundSolPlus V x) := by unfold logFundPlus; rfl

/-- Logarithm `ℓ_-(x) := log φ_-(x)` (`L910`). -/
def logFundMinus (V : ℝ → ℝ) (x : ℝ) : ℝ := Real.log (fundSolMinus V x)

/-- Definitional formula for `logFundMinus`. -/
theorem logFundMinus_def (V : ℝ → ℝ) (x : ℝ) :
    logFundMinus V x = Real.log (fundSolMinus V x) := by unfold logFundMinus; rfl

/-- Reciprocal integral `H_+(x) := ∫_{-∞}^x h_+(ξ)⁻¹ dξ` (`L911`). -/
def intInvFundSqPlus (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, (fundSqPlus V t)⁻¹

/-- Definitional formula for `intInvFundSqPlus`. -/
theorem intInvFundSqPlus_def (V : ℝ → ℝ) (x : ℝ) :
    intInvFundSqPlus V x = ∫ t in Iic x, (fundSqPlus V t)⁻¹ := by unfold intInvFundSqPlus; rfl

/-- Reciprocal integral `H_-(x) := ∫_x^∞ h_-(ξ)⁻¹ dξ` (`L912`). -/
def intInvFundSqMinus (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ici x, (fundSqMinus V t)⁻¹

/-- Definitional formula for `intInvFundSqMinus`. -/
theorem intInvFundSqMinus_def (V : ℝ → ℝ) (x : ℝ) :
    intInvFundSqMinus V x = ∫ t in Ici x, (fundSqMinus V t)⁻¹ := by unfold intInvFundSqMinus; rfl

/-- Strict positivity `0 < h_+(x)` for all `x ∈ ℝ`. -/
theorem fundSqPlus_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    0 < fundSqPlus V x := sq_pos_of_pos (fundSolPlus_pos hV x)

/-- Strict positivity `0 < h_-(x)` for all `x ∈ ℝ`. -/
theorem fundSqMinus_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    0 < fundSqMinus V x := sq_pos_of_pos (fundSolMinus_pos hV x)

private lemma continuous_fundSqPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) :
    Continuous (fundSqPlus V) := (isSecondOrderMildSol_fundSolPlus hV).continuous.pow 2

private lemma continuous_fundSqMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) :
    Continuous (fundSqMinus V) := (isSecondOrderMildSol_fundSolMinus hV).continuous.pow 2

private lemma continuous_inv_fundSqPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) :
    Continuous (fun x : ℝ ↦ (fundSqPlus V x)⁻¹) :=
  (continuous_fundSqPlus hV).inv₀ fun x ↦ (fundSqPlus_pos hV x).ne'

private lemma continuous_inv_fundSqMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) :
    Continuous (fun x : ℝ ↦ (fundSqMinus V x)⁻¹) :=
  (continuous_fundSqMinus hV).inv₀ fun x ↦ (fundSqMinus_pos hV x).ne'

private lemma integrableOn_inv_fundSqPlus_Iic {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (fundSqPlus V t)⁻¹) (Iic x) volume := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hratio : 0 < v₀ / v₁ := div_pos hV.v₀_pos hV.v₁_pos
  have h0 : IntegrableOn (fun t : ℝ ↦ (fundSqPlus V t)⁻¹) (Iic (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (v₁ / v₀) * Real.exp (2 * Real.sqrt v₀ * t))
        (Iic (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Iic (by positivity : 0 < 2 * Real.sqrt v₀) 0).const_mul (v₁ / v₀)
    refine hdom.mono' (continuous_inv_fundSqPlus hV).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have ht0 : t ≤ 0 := mem_Iic.mp ht
    have hlow := (fundSolPlus_bounds hV t).1
    rw [max_eq_left (mul_le_mul_of_nonpos_right (Real.sqrt_le_sqrt hV.v₀_le_v₁) ht0),
      neg_mul_eq_neg_mul] at hlow
    have hsq_low : (v₀ / v₁) * Real.exp (-2 * Real.sqrt v₀ * t) ≤ fundSqPlus V t := by
      have hsq1 := pow_le_pow_left₀ (by positivity) hlow 2
      have hsq2 : (Real.sqrt (v₀ / v₁) * Real.exp (-Real.sqrt v₀ * t)) ^ 2 =
          (v₀ / v₁) * Real.exp (-2 * Real.sqrt v₀ * t) := by
        rw [mul_pow, Real.sq_sqrt hratio.le, sq, ← Real.exp_add]; ring_nf
      rw [fundSqPlus_def]; linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (fundSqPlus_pos hV t).le)]
    refine (inv_anti₀ (by positivity) hsq_low).trans_eq ?_
    rw [mul_inv, inv_div, ← Real.exp_neg]; ring_nf
  have hunion :
      IntegrableOn (fun t : ℝ ↦ (fundSqPlus V t)⁻¹) (Iic 0 ∪ Ioc 0 (max x 0)) volume :=
    h0.union (continuous_inv_fundSqPlus hV).integrableOn_Ioc
  rw [Iic_union_Ioc_eq_Iic (le_max_right x 0)] at hunion
  exact hunion.mono_set (Iic_subset_Iic.mpr (le_max_left x 0))

private lemma integrableOn_inv_fundSqMinus_Ici {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (fundSqMinus V t)⁻¹) (Ici x) volume := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hratio : 0 < v₀ / v₁ := div_pos hV.v₀_pos hV.v₁_pos
  have h0 : IntegrableOn (fun t : ℝ ↦ (fundSqMinus V t)⁻¹) (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (v₁ / v₀) * Real.exp (-2 * Real.sqrt v₀ * t))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -2 * Real.sqrt v₀ < 0) 0).const_mul (v₁ / v₀)
    refine hdom.mono' (continuous_inv_fundSqMinus hV).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have hlow := (fundSolMinus_bounds hV t).1
    rw [min_eq_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV.v₀_le_v₁) ht0)] at hlow
    have hsq_low : (v₀ / v₁) * Real.exp (2 * Real.sqrt v₀ * t) ≤ fundSqMinus V t := by
      have hsq1 := pow_le_pow_left₀ (by positivity) hlow 2
      have hsq2 : (Real.sqrt (v₀ / v₁) * Real.exp (Real.sqrt v₀ * t)) ^ 2 =
          (v₀ / v₁) * Real.exp (2 * Real.sqrt v₀ * t) := by
        rw [mul_pow, Real.sq_sqrt hratio.le, sq, ← Real.exp_add]; ring_nf
      rw [fundSqMinus_def]; linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (fundSqMinus_pos hV t).le)]
    refine (inv_anti₀ (by positivity) hsq_low).trans_eq ?_
    rw [mul_inv, inv_div, ← Real.exp_neg]; ring_nf
  have hunion :
      IntegrableOn (fun t : ℝ ↦ (fundSqMinus V t)⁻¹) (Ioc (min x 0) 0 ∪ Ioi 0) volume :=
    (continuous_inv_fundSqMinus hV).integrableOn_Ioc.union h0
  rw [Ioc_union_Ioi_eq_Ioi (min_le_right x 0)] at hunion
  have hici : IntegrableOn (fun t : ℝ ↦ (fundSqMinus V t)⁻¹) (Ici (min x 0)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hunion
  exact hici.mono_set (Ici_subset_Ici.mpr (min_le_left x 0))

private lemma hasDerivAt_fundSqPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    HasDerivAt (fundSqPlus V) (2 * fundSolPlus V x * deriv (fundSolPlus V) x) x :=
  (((isSecondOrderMildSol_fundSolPlus hV).hasDerivAt x).pow 2).congr_deriv (by ring)

private lemma hasDerivAt_fundSqMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    HasDerivAt (fundSqMinus V) (2 * fundSolMinus V x * deriv (fundSolMinus V) x) x :=
  (((isSecondOrderMildSol_fundSolMinus hV).hasDerivAt x).pow 2).congr_deriv (by ring)

private lemma hasDerivAt_logFundPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    HasDerivAt (logFundPlus V) (deriv (fundSolPlus V) x / fundSolPlus V x) x :=
  ((isSecondOrderMildSol_fundSolPlus hV).hasDerivAt x).log (fundSolPlus_pos hV x).ne'

private lemma hasDerivAt_logFundMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    HasDerivAt (logFundMinus V) (deriv (fundSolMinus V) x / fundSolMinus V x) x :=
  ((isSecondOrderMildSol_fundSolMinus hV).hasDerivAt x).log (fundSolMinus_pos hV x).ne'

private lemma hasDerivAt_intInvFundSqPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    HasDerivAt (intInvFundSqPlus V) ((fundSqPlus V x)⁻¹) x := by
  let a := x - 1
  have heq : intInvFundSqPlus V =ᶠ[𝓝 x]
      fun y ↦ intInvFundSqPlus V a + ∫ t in a..y, (fundSqPlus V t)⁻¹ := by
    refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by dsimp [a]; linarith : a < x)) fun y hy ↦ ?_
    have hay : a ≤ y := (mem_Ioi.mp hy).le
    rw [intInvFundSqPlus_def, intInvFundSqPlus_def, ← Iic_union_Ioc_eq_Iic hay,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrableOn_inv_fundSqPlus_Iic hV a) ((continuous_inv_fundSqPlus hV).integrableOn_Ioc),
      intervalIntegral.integral_of_le hay]
  exact (((continuous_inv_fundSqPlus hV).integral_hasStrictDerivAt a x).hasDerivAt.const_add
    (intInvFundSqPlus V a)).congr_of_eventuallyEq heq

private lemma hasDerivAt_intInvFundSqMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    HasDerivAt (intInvFundSqMinus V) (-((fundSqMinus V x)⁻¹)) x := by
  let b := x + 1
  have heq : intInvFundSqMinus V =ᶠ[𝓝 x]
      fun y ↦ intInvFundSqMinus V b + ∫ t in y..b, (fundSqMinus V t)⁻¹ := by
    refine Filter.eventuallyEq_of_mem (Iio_mem_nhds (by dsimp [b]; linarith : x < b)) fun y hy ↦ ?_
    have hyb : y ≤ b := (mem_Iio.mp hy).le
    have hon : IntegrableOn (fun t : ℝ ↦ (fundSqMinus V t)⁻¹) (Ioi b) volume := by
      rw [← integrableOn_Ici_iff_integrableOn_Ioi]; exact integrableOn_inv_fundSqMinus_Ici hV b
    rw [intInvFundSqMinus_def, intInvFundSqMinus_def, integral_Ici_eq_integral_Ioi,
      integral_Ici_eq_integral_Ioi, ← Ioc_union_Ioi_eq_Ioi hyb,
      setIntegral_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2)
        measurableSet_Ioi ((continuous_inv_fundSqMinus hV).integrableOn_Ioc) hon,
      intervalIntegral.integral_of_le hyb]
    ring
  have hd : HasDerivAt (fun y ↦ intInvFundSqMinus V b + ∫ t in y..b, (fundSqMinus V t)⁻¹)
      (-((fundSqMinus V x)⁻¹)) x := by
    have h1 := ((continuous_inv_fundSqMinus hV).integral_hasStrictDerivAt b x).hasDerivAt
    have h2 : (fun y ↦ intInvFundSqMinus V b + ∫ t in y..b, (fundSqMinus V t)⁻¹) =
        fun y ↦ intInvFundSqMinus V b - ∫ t in b..y, (fundSqMinus V t)⁻¹ := by
      ext y; rw [intervalIntegral.integral_symm]; ring
    rw [h2]
    convert (hasDerivAt_const x (intInvFundSqMinus V b)).sub h1 using 1
    ring
  exact hd.congr_of_eventuallyEq heq

end AuxiliaryFunctions

/-! ### Wronskian and potential representation identities (`\eqref{L1}`–`\eqref{L5}`,
`\eqref{VV}`) -/

section RepresentationIdentities

/-- Positivity of the Wronskian constant `W := φ_-'(0) - φ_+'(0) > 0` (`L917`). -/
theorem wronskian_fundSol_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    0 < deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0 := by
  rw [deriv_fundSolMinus_zero hV, deriv_fundSolPlus_zero hV]
  exact leftDerivAt_sub_rightDerivAt_pos hV 0

/-- Constancy of the Wronskian `φ_+(x) φ_-'(x) - φ_+'(x) φ_-(x) = φ_-'(0) - φ_+'(0)` on `ℝ`
(`L945–953`). -/
theorem wronskian_fundSol_eq {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    fundSolPlus V x * deriv (fundSolMinus V) x - deriv (fundSolPlus V) x * fundSolMinus V x =
      deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0 := by
  let w : ℝ → ℝ := fun t ↦
    fundSolPlus V t * deriv (fundSolMinus V) t - deriv (fundSolPlus V) t * fundSolMinus V t
  have hφp := isSecondOrderMildSol_fundSolPlus hV
  have hφm := isSecondOrderMildSol_fundSolMinus hV
  have hw0 : w 0 = deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0 := by
    dsimp [w]; rw [fundSolPlus_zero hV, fundSolMinus_zero hV, one_mul, mul_one]
  have hw_ac : AbsolutelyContinuousOnInterval w 0 x := by
    have hφp_ac : AbsolutelyContinuousOnInterval (fundSolPlus V) 0 x := by
      obtain ⟨_, hK⟩ := (hφp.contDiff.contDiffOn (n := 1)).exists_lipschitzOnWith
        one_ne_zero (convex_uIcc 0 x) isCompact_uIcc
      exact hK.absolutelyContinuousOnInterval
    have hφm_ac : AbsolutelyContinuousOnInterval (fundSolMinus V) 0 x := by
      obtain ⟨_, hK⟩ := (hφm.contDiff.contDiffOn (n := 1)).exists_lipschitzOnWith
        one_ne_zero (convex_uIcc 0 x) isCompact_uIcc
      exact hK.absolutelyContinuousOnInterval
    have hdφp_ac : AbsolutelyContinuousOnInterval (deriv (fundSolPlus V)) 0 x := by
      have hac0 : AbsolutelyContinuousOnInterval
          (fun t ↦ ∫ s in (0 : ℝ)..t, V s * fundSolPlus V s) 0 x :=
        (hφp.intervalIntegrable_mul 0 x).absolutelyContinuousOnInterval_intervalIntegral'
          left_mem_uIcc
      have hc0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ deriv (fundSolPlus V) 0) 0 x :=
        (LipschitzWith.const
          (deriv (fundSolPlus V) 0)).lipschitzOnWith.absolutelyContinuousOnInterval
      rw [show deriv (fundSolPlus V) =
          fun t ↦ deriv (fundSolPlus V) 0 + ∫ s in (0 : ℝ)..t, V s * fundSolPlus V s from
        funext hφp.deriv_eq_add_intervalIntegral]
      exact hc0.add hac0
    have hdφm_ac : AbsolutelyContinuousOnInterval (deriv (fundSolMinus V)) 0 x := by
      have hac0 : AbsolutelyContinuousOnInterval
          (fun t ↦ ∫ s in (0 : ℝ)..t, V s * fundSolMinus V s) 0 x :=
        (hφm.intervalIntegrable_mul 0 x).absolutelyContinuousOnInterval_intervalIntegral'
          left_mem_uIcc
      have hc0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ deriv (fundSolMinus V) 0) 0 x :=
        (LipschitzWith.const
          (deriv (fundSolMinus V) 0)).lipschitzOnWith.absolutelyContinuousOnInterval
      rw [show deriv (fundSolMinus V) =
          fun t ↦ deriv (fundSolMinus V) 0 + ∫ s in (0 : ℝ)..t, V s * fundSolMinus V s from
        funext hφm.deriv_eq_add_intervalIntegral]
      exact hc0.add hac0
    exact (hφp_ac.mul hdφm_ac).sub (hdφp_ac.mul hφm_ac)
  have hw_deriv : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt w 0 t := by
    filter_upwards [ae_deriv_deriv_fundSolPlus hV, ae_deriv_deriv_fundSolMinus hV] with t hp hm _
    exact (((hφp.hasDerivAt t).mul hm.1).sub (hp.1.mul (hφm.hasDerivAt t))).congr_deriv (by ring)
  have hftc := hw_ac.integral_eq_sub_of_ae_hasDerivAt hw_deriv
  rw [intervalIntegral.integral_zero] at hftc
  linarith

/-- **Logarithmic derivative formula `\eqref{L1}`**:
`u_x'(x_+) = φ_+'(x) / φ_+(x) = ℓ_+'(x)` and `u_x'(x_-) = φ_-'(x) / φ_-(x) = ℓ_-'(x)` (`x ∈ ℝ`). -/
theorem oneSidedDeriv_eq_logFundDeriv {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    (rightDerivAt V x = deriv (fundSolPlus V) x / fundSolPlus V x ∧
        deriv (fundSolPlus V) x / fundSolPlus V x = deriv (logFundPlus V) x) ∧
      (leftDerivAt V x = deriv (fundSolMinus V) x / fundSolMinus V x ∧
        deriv (fundSolMinus V) x / fundSolMinus V x = deriv (logFundMinus V) x) := by
  have hφp := isSecondOrderMildSol_fundSolPlus hV
  have hφm := isSecondOrderMildSol_fundSolMinus hV
  have hR : rightDerivAt V x = deriv (fundSolPlus V) x / fundSolPlus V x := by
    have hwithin : HasDerivWithinAt (realLineEval (firstMinSol V x))
        (deriv (fundSolPlus V) x / fundSolPlus V x) (Ici x) x := by
      have hd := ((hφp.hasDerivAt x).div_const (fundSolPlus V x)).hasDerivWithinAt (s := Ici x)
      refine hd.congr (fun t ht ↦ ?_) ?_
      · have hnot : ¬ t < x := not_lt.mpr (mem_Ici.mp ht)
        simp only [firstMinSol_eq_piecewise_fundSol hV x t, hnot, ↓reduceIte]
      · simp only [firstMinSol_eq_piecewise_fundSol hV x x, lt_irrefl, ↓reduceIte]
    rw [rightDerivAt_def]
    exact hwithin.derivWithin (uniqueDiffWithinAt_Ici x)
  have hL : leftDerivAt V x = deriv (fundSolMinus V) x / fundSolMinus V x := by
    have hwithin : HasDerivWithinAt (realLineEval (firstMinSol V x))
        (deriv (fundSolMinus V) x / fundSolMinus V x) (Iic x) x := by
      have hd := ((hφm.hasDerivAt x).div_const (fundSolMinus V x)).hasDerivWithinAt (s := Iic x)
      refine hd.congr (fun t ht ↦ ?_) ?_
      · rcases lt_or_eq_of_le (mem_Iic.mp ht) with hlt | heq
        · simp only [firstMinSol_eq_piecewise_fundSol hV x t, hlt, ↓reduceIte]
        · rw [heq, realLineEval_firstMinSol_self hV x, div_self (fundSolMinus_pos hV x).ne']
      · rw [realLineEval_firstMinSol_self hV x, div_self (fundSolMinus_pos hV x).ne']
    rw [leftDerivAt_def]
    exact hwithin.derivWithin (uniqueDiffWithinAt_Iic x)
  exact ⟨⟨hR, (hasDerivAt_logFundPlus hV x).deriv.symm⟩,
    ⟨hL, (hasDerivAt_logFundMinus hV x).deriv.symm⟩⟩

/-- **Representation `\eqref{L2}` for `φ_-`**:
`φ_-(x) = W φ_+(x) H_+(x)` for all `x ∈ ℝ`, where `W = φ_-'(0) - φ_+'(0)`. -/
theorem fundSolMinus_eq_mul_intInvFundSqPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    fundSolMinus V x =
      (deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0) *
        fundSolPlus V x * intInvFundSqPlus V x := by
  let W : ℝ := deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0
  let g : ℝ → ℝ := fun t ↦ fundSolMinus V t / fundSolPlus V t - W * intInvFundSqPlus V t
  have hφp := isSecondOrderMildSol_fundSolPlus hV
  have hφm := isSecondOrderMildSol_fundSolMinus hV
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hd1 := (hφm.hasDerivAt t).div (hφp.hasDerivAt t) (fundSolPlus_pos hV t).ne'
    have hd2 := (hasDerivAt_intInvFundSqPlus hV t).const_mul W
    refine (hd1.sub hd2).congr_deriv ?_
    have hW_eq := wronskian_fundSol_eq hV t
    rw [fundSqPlus_def]; field_simp [(fundSolPlus_pos hV t).ne']; linarith
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ hg_deriv s) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hg_lim : Tendsto g atBot (𝓝 0) := by
    have hratio_lim : Tendsto (fun t : ℝ ↦ fundSolMinus V t / fundSolPlus V t) atBot (𝓝 0) := by
      have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
      have hdom : Tendsto (fun t : ℝ ↦
          (Real.sqrt (v₁ / v₀) / Real.sqrt (v₀ / v₁)) * Real.exp (Real.sqrt v₀ * t))
          atBot (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hs₀)).const_mul
          (Real.sqrt (v₁ / v₀) / Real.sqrt (v₀ / v₁))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [Iic_mem_atBot (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (fundSolMinus_pos hV t).le (fundSolPlus_pos hV t).le)]
      have hm := (fundSolMinus_bounds hV t).2
      have hp := (fundSolPlus_bounds hV t).1
      rw [max_eq_left (mul_le_mul_of_nonpos_right (Real.sqrt_le_sqrt hV.v₀_le_v₁) ht)] at hm
      rw [max_eq_left (mul_le_mul_of_nonpos_right (Real.sqrt_le_sqrt hV.v₀_le_v₁) ht),
        neg_mul_eq_neg_mul] at hp
      have hdiv : fundSolMinus V t / fundSolPlus V t ≤
          (Real.sqrt (v₁ / v₀) * Real.exp (Real.sqrt v₀ * t)) /
            (Real.sqrt (v₀ / v₁) * Real.exp (-Real.sqrt v₀ * t)) :=
        div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) hm
          (mul_pos (Real.sqrt_pos.mpr (div_pos hV.v₀_pos hV.v₁_pos)) (Real.exp_pos _)) hp
      refine hdiv.trans ?_
      have hst_nonpos : Real.sqrt v₀ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs₀.le ht
      calc (Real.sqrt (v₁ / v₀) * Real.exp (Real.sqrt v₀ * t)) /
            (Real.sqrt (v₀ / v₁) * Real.exp (-Real.sqrt v₀ * t))
          = (Real.sqrt (v₁ / v₀) / Real.sqrt (v₀ / v₁)) *
              (Real.exp (Real.sqrt v₀ * t) / Real.exp (-Real.sqrt v₀ * t)) := by ring
        _ ≤ (Real.sqrt (v₁ / v₀) / Real.sqrt (v₀ / v₁)) * Real.exp (Real.sqrt v₀ * t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (Real.exp_pos _)]
            calc Real.exp (Real.sqrt v₀ * t)
                = Real.exp (Real.sqrt v₀ * t) * 1 := (mul_one _).symm
              _ ≤ Real.exp (Real.sqrt v₀ * t) * Real.exp (-Real.sqrt v₀ * t) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
                  rw [Real.one_le_exp_iff]; linarith
    have hint_lim : Tendsto (intInvFundSqPlus V) atBot (𝓝 0) := by
      have h1 := intervalIntegral_tendsto_integral_Iic (0 : ℝ)
        (integrableOn_inv_fundSqPlus_Iic hV 0) tendsto_id
      have heq : (fun t : ℝ ↦ (∫ s in Iic (0 : ℝ), (fundSqPlus V s)⁻¹) -
          ∫ s in t..(0 : ℝ), (fundSqPlus V s)⁻¹) =ᶠ[atBot] intInvFundSqPlus V := by
        filter_upwards [Iic_mem_atBot (0 : ℝ)] with t ht
        rw [intInvFundSqPlus_def, ← Iic_union_Ioc_eq_Iic ht,
          setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            (integrableOn_inv_fundSqPlus_Iic hV t)
            ((continuous_inv_fundSqPlus hV).integrableOn_Ioc),
          intervalIntegral.integral_of_le ht]
        ring
      have h2 : Tendsto (fun t : ℝ ↦ (∫ s in Iic (0 : ℝ), (fundSqPlus V s)⁻¹) -
          ∫ s in t..(0 : ℝ), (fundSqPlus V s)⁻¹) atBot (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ∫ s in Iic (0 : ℝ), (fundSqPlus V s)⁻¹)).sub h1
      exact h2.congr' heq
    simpa [g] using hratio_lim.sub (hint_lim.const_mul W)
  have hg0 : g 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hg_const t).symm) hg_lim
  have hgx : g x = 0 := (hg_const x).trans hg0
  dsimp only [g, W] at hgx
  rw [sub_eq_zero, div_eq_iff (fundSolPlus_pos hV x).ne'] at hgx
  linarith

/-- **Representation `\eqref{L2}` for `φ_+`**:
`φ_+(x) = W φ_-(x) H_-(x)` for all `x ∈ ℝ`, where `W = φ_-'(0) - φ_+'(0)`. -/
theorem fundSolPlus_eq_mul_intInvFundSqMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    fundSolPlus V x =
      (deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0) *
        fundSolMinus V x * intInvFundSqMinus V x := by
  let W : ℝ := deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0
  let g : ℝ → ℝ := fun t ↦ fundSolPlus V t / fundSolMinus V t - W * intInvFundSqMinus V t
  have hφp := isSecondOrderMildSol_fundSolPlus hV
  have hφm := isSecondOrderMildSol_fundSolMinus hV
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hd1 := (hφp.hasDerivAt t).div (hφm.hasDerivAt t) (fundSolMinus_pos hV t).ne'
    have hd2 := (hasDerivAt_intInvFundSqMinus hV t).const_mul W
    refine (hd1.sub hd2).congr_deriv ?_
    have hW_eq := wronskian_fundSol_eq hV t
    rw [fundSqMinus_def]; field_simp [(fundSolMinus_pos hV t).ne']; linarith
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ hg_deriv s) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hratio_lim : Tendsto (fun t : ℝ ↦ fundSolPlus V t / fundSolMinus V t) atTop (𝓝 0) := by
      have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
      have hdom : Tendsto (fun t : ℝ ↦
          (Real.sqrt (v₁ / v₀) / Real.sqrt (v₀ / v₁)) * Real.exp (-Real.sqrt v₀ * t))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ -Real.sqrt v₀ * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul
          (Real.sqrt (v₁ / v₀) / Real.sqrt (v₀ / v₁))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (fundSolPlus_pos hV t).le (fundSolMinus_pos hV t).le)]
      have hp := (fundSolPlus_bounds hV t).2
      have hm := (fundSolMinus_bounds hV t).1
      rw [min_eq_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV.v₀_le_v₁) ht),
        neg_mul_eq_neg_mul] at hp
      rw [min_eq_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV.v₀_le_v₁) ht)] at hm
      have hdiv : fundSolPlus V t / fundSolMinus V t ≤
          (Real.sqrt (v₁ / v₀) * Real.exp (-Real.sqrt v₀ * t)) /
            (Real.sqrt (v₀ / v₁) * Real.exp (Real.sqrt v₀ * t)) :=
        div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) hp
          (mul_pos (Real.sqrt_pos.mpr (div_pos hV.v₀_pos hV.v₁_pos)) (Real.exp_pos _)) hm
      refine hdiv.trans ?_
      have hst_nonneg : 0 ≤ Real.sqrt v₀ * t := mul_nonneg hs₀.le ht
      calc (Real.sqrt (v₁ / v₀) * Real.exp (-Real.sqrt v₀ * t)) /
            (Real.sqrt (v₀ / v₁) * Real.exp (Real.sqrt v₀ * t))
          = (Real.sqrt (v₁ / v₀) / Real.sqrt (v₀ / v₁)) *
              (Real.exp (-Real.sqrt v₀ * t) / Real.exp (Real.sqrt v₀ * t)) := by ring
        _ ≤ (Real.sqrt (v₁ / v₀) / Real.sqrt (v₀ / v₁)) * Real.exp (-Real.sqrt v₀ * t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (Real.exp_pos _)]
            calc Real.exp (-Real.sqrt v₀ * t)
                = Real.exp (-Real.sqrt v₀ * t) * 1 := (mul_one _).symm
              _ ≤ Real.exp (-Real.sqrt v₀ * t) * Real.exp (Real.sqrt v₀ * t) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
                  rw [Real.one_le_exp_iff]; linarith
    have hint_lim : Tendsto (intInvFundSqMinus V) atTop (𝓝 0) := by
      have hon0 : IntegrableOn (fun s : ℝ ↦ (fundSqMinus V s)⁻¹) (Ioi (0 : ℝ)) volume := by
        rw [← integrableOn_Ici_iff_integrableOn_Ioi]; exact integrableOn_inv_fundSqMinus_Ici hV 0
      have h1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hon0 tendsto_id
      have heq : (fun t : ℝ ↦ (∫ s in Ioi (0 : ℝ), (fundSqMinus V s)⁻¹) -
          ∫ s in (0 : ℝ)..t, (fundSqMinus V s)⁻¹) =ᶠ[atTop] intInvFundSqMinus V := by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        have hont : IntegrableOn (fun s : ℝ ↦ (fundSqMinus V s)⁻¹) (Ioi t) volume := by
          rw [← integrableOn_Ici_iff_integrableOn_Ioi]; exact integrableOn_inv_fundSqMinus_Ici hV t
        rw [intInvFundSqMinus_def, integral_Ici_eq_integral_Ioi, ← Ioc_union_Ioi_eq_Ioi ht,
          setIntegral_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2)
            measurableSet_Ioi ((continuous_inv_fundSqMinus hV).integrableOn_Ioc) hont,
          intervalIntegral.integral_of_le ht]
        ring
      have h2 : Tendsto (fun t : ℝ ↦ (∫ s in Ioi (0 : ℝ), (fundSqMinus V s)⁻¹) -
          ∫ s in (0 : ℝ)..t, (fundSqMinus V s)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), (fundSqMinus V s)⁻¹)).sub h1
      exact h2.congr' heq
    simpa [g] using hratio_lim.sub (hint_lim.const_mul W)
  have hg0 : g 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hg_const t).symm) hg_lim
  have hgx : g x = 0 := (hg_const x).trans hg0
  dsimp only [g, W] at hgx
  rw [sub_eq_zero, div_eq_iff (fundSolMinus_pos hV x).ne'] at hgx
  linarith

/-- Strict positivity `0 < H_+(x)` for all `x ∈ ℝ`. -/
theorem intInvFundSqPlus_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    0 < intInvFundSqPlus V x := by
  have hL2 := fundSolMinus_eq_mul_intInvFundSqPlus hV x
  have hW := wronskian_fundSol_pos hV
  have hφp := fundSolPlus_pos hV x
  have hφm := fundSolMinus_pos hV x
  by_contra hle; push Not at hle; nlinarith [mul_pos hW hφp]

/-- Strict positivity `0 < H_-(x)` for all `x ∈ ℝ`. -/
theorem intInvFundSqMinus_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    0 < intInvFundSqMinus V x := by
  have hL2 := fundSolPlus_eq_mul_intInvFundSqMinus hV x
  have hW := wronskian_fundSol_pos hV
  have hφp := fundSolPlus_pos hV x
  have hφm := fundSolMinus_pos hV x
  by_contra hle; push Not at hle; nlinarith [mul_pos hW hφm]

/-- **Potential representation `\eqref{VV}` via `ℓ_+` a.e. on `ℝ`**:
`V(x) = ℓ_+''(x) + (ℓ_+'(x))^2` for a.e. `x ∈ ℝ`. -/
theorem ae_potential_eq_deriv_deriv_logFundPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ x ∂volume,
      HasDerivAt (deriv (logFundPlus V)) (V x - (deriv (logFundPlus V) x) ^ 2) x ∧
        V x = deriv (deriv (logFundPlus V)) x + (deriv (logFundPlus V) x) ^ 2 := by
  have heq : deriv (logFundPlus V) = fun x ↦ deriv (fundSolPlus V) x / fundSolPlus V x :=
    funext fun x ↦ (hasDerivAt_logFundPlus hV x).deriv
  have hφp := isSecondOrderMildSol_fundSolPlus hV
  filter_upwards [ae_deriv_deriv_fundSolPlus hV] with x hx
  have hd : HasDerivAt (deriv (logFundPlus V)) (V x - (deriv (logFundPlus V) x) ^ 2) x := by
    convert hx.1.div (hφp.hasDerivAt x) (fundSolPlus_pos hV x).ne' using 1
    rw [heq]; field_simp [(fundSolPlus_pos hV x).ne']
  exact ⟨hd, by linarith [hd.deriv]⟩

/-- **Potential representation `\eqref{VV}` via `ℓ_-` a.e. on `ℝ`**:
`V(x) = ℓ_-''(x) + (ℓ_-'(x))^2` for a.e. `x ∈ ℝ`. -/
theorem ae_potential_eq_deriv_deriv_logFundMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ x ∂volume,
      HasDerivAt (deriv (logFundMinus V)) (V x - (deriv (logFundMinus V) x) ^ 2) x ∧
        V x = deriv (deriv (logFundMinus V)) x + (deriv (logFundMinus V) x) ^ 2 := by
  have heq : deriv (logFundMinus V) = fun x ↦ deriv (fundSolMinus V) x / fundSolMinus V x :=
    funext fun x ↦ (hasDerivAt_logFundMinus hV x).deriv
  have hφm := isSecondOrderMildSol_fundSolMinus hV
  filter_upwards [ae_deriv_deriv_fundSolMinus hV] with x hx
  have hd : HasDerivAt (deriv (logFundMinus V)) (V x - (deriv (logFundMinus V) x) ^ 2) x := by
    convert hx.1.div (hφm.hasDerivAt x) (fundSolMinus_pos hV x).ne' using 1
    rw [heq]; field_simp [(fundSolMinus_pos hV x).ne']
  exact ⟨hd, by linarith [hd.deriv]⟩

/-- Pointwise potential representation `\eqref{VV}` for continuous `V` (`x ∈ ℝ`). -/
theorem potential_eq_deriv_deriv_logFund_of_continuous {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) (x : ℝ) :
    (HasDerivAt (deriv (logFundPlus V)) (V x - (deriv (logFundPlus V) x) ^ 2) x ∧
        V x = deriv (deriv (logFundPlus V)) x + (deriv (logFundPlus V) x) ^ 2) ∧
      (HasDerivAt (deriv (logFundMinus V)) (V x - (deriv (logFundMinus V) x) ^ 2) x ∧
        V x = deriv (deriv (logFundMinus V)) x + (deriv (logFundMinus V) x) ^ 2) := by
  have h1 := oneSidedDeriv_eq_logFundDeriv hV
  have heqP : deriv (logFundPlus V) = rightDerivAt V :=
    funext fun t ↦ ((h1 t).1.1.trans (h1 t).1.2).symm
  have heqM : deriv (logFundMinus V) = leftDerivAt V :=
    funext fun t ↦ ((h1 t).2.1.trans (h1 t).2.2).symm
  have hR_cont : Continuous (rightDerivAt V) := by
    have heq2 : deriv (logFundPlus V) = fun t ↦ deriv (fundSolPlus V) t / fundSolPlus V t :=
      funext fun t ↦ (hasDerivAt_logFundPlus hV t).deriv
    rw [← heqP, heq2]
    exact (isSecondOrderMildSol_fundSolPlus hV).continuous_deriv.div
      (isSecondOrderMildSol_fundSolPlus hV).continuous fun t ↦ (fundSolPlus_pos hV t).ne'
  have hL_cont : Continuous (leftDerivAt V) := by
    have heq2 : deriv (logFundMinus V) = fun t ↦ deriv (fundSolMinus V) t / fundSolMinus V t :=
      funext fun t ↦ (hasDerivAt_logFundMinus hV t).deriv
    rw [← heqM, heq2]
    exact (isSecondOrderMildSol_fundSolMinus hV).continuous_deriv.div
      (isSecondOrderMildSol_fundSolMinus hV).continuous fun t ↦ (fundSolMinus_pos hV t).ne'
  have hdP : HasDerivAt (deriv (logFundPlus V)) (V x - (deriv (logFundPlus V) x) ^ 2) x := by
    rw [heqP]
    let gR : ℝ → ℝ := V - rightDerivAt V ^ 2
    have hftc : rightDerivAt V = fun y ↦ rightDerivAt V x + ∫ t in x..y, gR t := by
      ext y
      have h := (memWkpLocReal_top_one_rightDerivAt hV).integral_eq_sub_of_continuous
        hR_cont (hasWeakLineDerivOn_rightDerivAt hV) x y
      dsimp only [gR, Pi.sub_apply, Pi.pow_apply]; linarith
    have hprim := ((hV_cont.sub (hR_cont.pow 2)).integral_hasStrictDerivAt x x).hasDerivAt.const_add
      (rightDerivAt V x)
    rwa [← hftc] at hprim
  have hdM : HasDerivAt (deriv (logFundMinus V)) (V x - (deriv (logFundMinus V) x) ^ 2) x := by
    rw [heqM]
    let gL : ℝ → ℝ := V - leftDerivAt V ^ 2
    have hftc : leftDerivAt V = fun y ↦ leftDerivAt V x + ∫ t in x..y, gL t := by
      ext y
      have h := (memWkpLocReal_top_one_leftDerivAt hV).integral_eq_sub_of_continuous
        hL_cont (hasWeakLineDerivOn_leftDerivAt hV) x y
      dsimp only [gL, Pi.sub_apply, Pi.pow_apply]; linarith
    have hprim := ((hV_cont.sub (hL_cont.pow 2)).integral_hasStrictDerivAt x x).hasDerivAt.const_add
      (leftDerivAt V x)
    rwa [← hftc] at hprim
  exact ⟨⟨hdP, by linarith [hdP.deriv]⟩, ⟨hdM, by linarith [hdM.deriv]⟩⟩

/-- **Energy formula `\eqref{L3}`**: `F(x) = ℓ_-'(x) - ℓ_+'(x)` for all `x ∈ ℝ`. -/
theorem firstMinValue_eq_sub_deriv_logFund {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    firstMinValue V x = deriv (logFundMinus V) x - deriv (logFundPlus V) x := by
  have h1 := oneSidedDeriv_eq_logFundDeriv hV x
  rw [firstMinValue_eq_sub_oneSidedDeriv hV x, h1.1.1.trans h1.1.2, h1.2.1.trans h1.2.2]

/-- **First derivative formula `\eqref{L4}` (part 1)**:
`F'(x) = -F(x) (ℓ_+'(x) + ℓ_-'(x))` for all `x ∈ ℝ`. -/
theorem deriv_firstMinValue_eq_neg_mul_add_deriv_logFund {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    deriv (firstMinValue V) x =
      -firstMinValue V x * (deriv (logFundPlus V) x + deriv (logFundMinus V) x) := by
  have h1 := oneSidedDeriv_eq_logFundDeriv hV x
  rw [deriv_firstMinValue_eq hV x, firstMinValue_eq_sub_deriv_logFund hV x,
    h1.1.1.trans h1.1.2, h1.2.1.trans h1.2.2]
  ring

/-- **First derivative formula `\eqref{L4}` (part 2, `+`-branch)**:
`F'(x) = -(W F(x) / (φ_+(x) φ_-(x))) (h_+'(x) H_+(x) + 1)` for all `x ∈ ℝ`. -/
theorem deriv_firstMinValue_eq_intInvFundSqPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    deriv (firstMinValue V) x =
      -((deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0) * firstMinValue V x /
          (fundSolPlus V x * fundSolMinus V x)) *
        (deriv (fundSqPlus V) x * intInvFundSqPlus V x + 1) := by
  have hL2 := fundSolMinus_eq_mul_intInvFundSqPlus hV x
  have hW_eq := wronskian_fundSol_eq hV x
  rw [hL2] at hW_eq
  rw [deriv_firstMinValue_eq_neg_mul_add_deriv_logFund hV x,
    (hasDerivAt_fundSqPlus hV x).deriv, (hasDerivAt_logFundPlus hV x).deriv,
    (hasDerivAt_logFundMinus hV x).deriv, hL2]
  field_simp [(wronskian_fundSol_pos hV).ne', (fundSolPlus_pos hV x).ne',
    (intInvFundSqPlus_pos hV x).ne']
  linear_combination -firstMinValue V x * hW_eq

/-- **First derivative formula `\eqref{L4}` (part 3, `-`-branch)**:
`F'(x) = -(W F(x) / (φ_+(x) φ_-(x))) (h_-'(x) H_-(x) - 1)` for all `x ∈ ℝ`. -/
theorem deriv_firstMinValue_eq_intInvFundSqMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    deriv (firstMinValue V) x =
      -((deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0) * firstMinValue V x /
          (fundSolPlus V x * fundSolMinus V x)) *
        (deriv (fundSqMinus V) x * intInvFundSqMinus V x - 1) := by
  have hL2 := fundSolPlus_eq_mul_intInvFundSqMinus hV x
  have hW_eq := wronskian_fundSol_eq hV x
  rw [deriv_firstMinValue_eq_neg_mul_add_deriv_logFund hV x,
    (hasDerivAt_fundSqMinus hV x).deriv, (hasDerivAt_logFundPlus hV x).deriv,
    (hasDerivAt_logFundMinus hV x).deriv, hL2]
  field_simp [(wronskian_fundSol_pos hV).ne', (fundSolMinus_pos hV x).ne',
    (intInvFundSqMinus_pos hV x).ne']
  linear_combination firstMinValue V x * hW_eq -
    firstMinValue V x * deriv (fundSolMinus V) x * hL2

/-- **Second derivative representation `\eqref{L5}` a.e. on `ℝ`**:
`F''(x) = -2 F'(x) ℓ_-'(x) - 2 F(x) ℓ_+''(x) = -2 F'(x) ℓ_+'(x) - 2 F(x) ℓ_-''(x)` a.e. -/
theorem ae_deriv_deriv_firstMinValue_eq_logFund {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ x ∂volume,
      deriv (deriv (firstMinValue V)) x =
        -2 * deriv (firstMinValue V) x * deriv (logFundMinus V) x -
          2 * firstMinValue V x * deriv (deriv (logFundPlus V)) x ∧
      deriv (deriv (firstMinValue V)) x =
        -2 * deriv (firstMinValue V) x * deriv (logFundPlus V) x -
          2 * firstMinValue V x * deriv (deriv (logFundMinus V)) x := by
  filter_upwards [ae_deriv_deriv_firstMinValue_eq hV,
    ae_potential_eq_deriv_deriv_logFundPlus hV,
    ae_potential_eq_deriv_deriv_logFundMinus hV] with x hF2 hVP hVM
  have h1 := oneSidedDeriv_eq_logFundDeriv hV x
  have hF := firstMinValue_eq_sub_deriv_logFund hV x
  have hF' := deriv_firstMinValue_eq_neg_mul_add_deriv_logFund hV x
  refine ⟨?_, ?_⟩
  · rw [hF2.2, hVP.2, hF', hF, h1.1.1.trans h1.1.2, h1.2.1.trans h1.2.2]; ring
  · rw [hF2.2, hVM.2, hF', hF, h1.1.1.trans h1.1.2, h1.2.1.trans h1.2.2]; ring

/-- Pointwise second derivative representation `\eqref{L5}` for continuous `V` (`x ∈ ℝ`). -/
theorem deriv_deriv_firstMinValue_eq_logFund_of_continuous {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) (x : ℝ) :
    deriv (deriv (firstMinValue V)) x =
        -2 * deriv (firstMinValue V) x * deriv (logFundMinus V) x -
          2 * firstMinValue V x * deriv (deriv (logFundPlus V)) x ∧
      deriv (deriv (firstMinValue V)) x =
        -2 * deriv (firstMinValue V) x * deriv (logFundPlus V) x -
          2 * firstMinValue V x * deriv (deriv (logFundMinus V)) x := by
  have hF2 := (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont x).deriv
  obtain ⟨⟨_, hVP⟩, ⟨_, hVM⟩⟩ := potential_eq_deriv_deriv_logFund_of_continuous hV hV_cont x
  have h1 := oneSidedDeriv_eq_logFundDeriv hV x
  have hF := firstMinValue_eq_sub_deriv_logFund hV x
  have hF' := deriv_firstMinValue_eq_neg_mul_add_deriv_logFund hV x
  refine ⟨?_, ?_⟩
  · rw [hF2, hVP, hF', hF, h1.1.1.trans h1.1.2, h1.2.1.trans h1.2.2]; ring
  · rw [hF2, hVM, hF', hF, h1.1.1.trans h1.1.2, h1.2.1.trans h1.2.2]; ring

end RepresentationIdentities

/-! ### Second-order optimality criteria (Theorem `\label{study4}`) -/

section SecondOrderCriteria

private lemma firstMinValue_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    0 < firstMinValue V a := by
  rw [firstMinValue_eq_sub_oneSidedDeriv hV a]
  exact leftDerivAt_sub_rightDerivAt_pos hV a

private lemma V_pos_of_continuous {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) (a : ℝ) :
    0 < V a := by
  have hle : ∀ x : ℝ, v₀ ≤ V x := fun x ↦ by
    by_contra hlt
    push Not at hlt
    have hpos_meas : 0 < volume {y : ℝ | V y < v₀} :=
      (isOpen_lt hV_cont continuous_const).measure_pos volume ⟨x, hlt⟩
    have hsub : {y : ℝ | V y < v₀} ⊆ {y : ℝ | ¬ (v₀ ≤ V y ∧ V y ≤ v₁)} := fun y hy h ↦
      not_lt_of_ge h.1 hy
    exact absurd (measure_mono_null hsub hV.ae_le) hpos_meas.ne'
  exact hV.v₀_pos.trans_le (hle a)

/-- **Theorem `\label{study4}`, Condition 1**:
`a ∈ N(V) ↔ -ℓ_+'(a) = ℓ_-'(a) ≥ √V(a)`. -/
theorem mem_criticalMinSet_iff_logFundDeriv {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) (a : ℝ) :
    a ∈ criticalMinSet V ↔
      -deriv (logFundPlus V) a = deriv (logFundMinus V) a ∧
        Real.sqrt (V a) ≤ deriv (logFundMinus V) a := by
  have hF_pos := firstMinValue_pos hV a
  have hV_pos := V_pos_of_continuous hV hV_cont a
  have h1 := oneSidedDeriv_eq_logFundDeriv hV a
  have hF' := deriv_firstMinValue_eq_neg_mul_add_deriv_logFund hV a
  have hF2 : deriv (deriv (firstMinValue V)) a =
      2 * firstMinValue V a * deriv (logFundPlus V) a *
          (deriv (logFundPlus V) a + deriv (logFundMinus V) a) +
        2 * firstMinValue V a * ((deriv (logFundMinus V) a) ^ 2 - V a) := by
    rw [(hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont a).deriv,
      h1.1.1.trans h1.1.2, h1.2.1.trans h1.2.2]
    ring
  rw [mem_criticalMinSet_iff]
  constructor
  · rintro ⟨hd1, hd2⟩
    rw [hF', neg_mul, neg_eq_zero, mul_eq_zero] at hd1
    have hsum0 : deriv (logFundPlus V) a + deriv (logFundMinus V) a = 0 :=
      hd1.resolve_left hF_pos.ne'
    rw [hF2, hsum0, mul_zero, zero_add] at hd2
    have hsq : V a ≤ (deriv (logFundMinus V) a) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ deriv (logFundMinus V) a := by
      rw [← h1.2.1.trans h1.2.2]; exact (leftDerivAt_pos hV a).le
    have hsqrt : Real.sqrt (V a) ≤ deriv (logFundMinus V) a := by
      rw [← Real.sqrt_sq hnonneg]; exact Real.sqrt_le_sqrt hsq
    exact ⟨by linarith, hsqrt⟩
  · rintro ⟨heq, hsqrt⟩
    have hsum0 : deriv (logFundPlus V) a + deriv (logFundMinus V) a = 0 := by linarith
    have hsq : V a ≤ (deriv (logFundMinus V) a) ^ 2 := by
      have h1' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt hV_pos.le] at h1'
    refine ⟨by rw [hF', hsum0, mul_zero], ?_⟩
    rw [hF2, hsum0, mul_zero, zero_add]; nlinarith

/-- **Theorem `\label{study4}`, Condition 2**:
`a ∈ N(V) ↔ h_+'(a) H_+(a) = -1 ∧ ℓ_+''(a) ≤ 0`. -/
theorem mem_criticalMinSet_iff_fundSqPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) (a : ℝ) :
    a ∈ criticalMinSet V ↔
      deriv (fundSqPlus V) a * intInvFundSqPlus V a = -1 ∧
        deriv (deriv (logFundPlus V)) a ≤ 0 := by
  have hF_pos := firstMinValue_pos hV a
  have hF' := deriv_firstMinValue_eq_intInvFundSqPlus hV a
  have hF2 := (deriv_deriv_firstMinValue_eq_logFund_of_continuous hV hV_cont a).1
  have hcoeff_ne :
      -((deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0) * firstMinValue V a /
          (fundSolPlus V a * fundSolMinus V a)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_pos (wronskian_fundSol_pos hV) hF_pos).ne'
      (mul_pos (fundSolPlus_pos hV a) (fundSolMinus_pos hV a)).ne')
  rw [mem_criticalMinSet_iff]
  constructor
  · rintro ⟨hd1, hd2⟩
    rw [hF', mul_eq_zero] at hd1
    have hprod : deriv (fundSqPlus V) a * intInvFundSqPlus V a = -1 := by
      linarith [hd1.resolve_left hcoeff_ne]
    have hd1_0 : deriv (firstMinValue V) a = 0 := by rw [hF', hprod]; ring
    rw [hF2, hd1_0, mul_zero, zero_mul, zero_sub] at hd2
    exact ⟨hprod, by nlinarith⟩
  · rintro ⟨hprod, hle⟩
    have hd1 : deriv (firstMinValue V) a = 0 := by rw [hF', hprod]; ring
    refine ⟨hd1, ?_⟩
    rw [hF2, hd1, mul_zero, zero_mul, zero_sub]; nlinarith

/-- **Theorem `\label{study4}`, Condition 3**:
`a ∈ N(V) ↔ h_-'(a) H_-(a) = 1 ∧ ℓ_-''(a) ≤ 0`. -/
theorem mem_criticalMinSet_iff_fundSqMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) (a : ℝ) :
    a ∈ criticalMinSet V ↔
      deriv (fundSqMinus V) a * intInvFundSqMinus V a = 1 ∧
        deriv (deriv (logFundMinus V)) a ≤ 0 := by
  have hF_pos := firstMinValue_pos hV a
  have hF' := deriv_firstMinValue_eq_intInvFundSqMinus hV a
  have hF2 := (deriv_deriv_firstMinValue_eq_logFund_of_continuous hV hV_cont a).2
  have hcoeff_ne :
      -((deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0) * firstMinValue V a /
          (fundSolPlus V a * fundSolMinus V a)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_pos (wronskian_fundSol_pos hV) hF_pos).ne'
      (mul_pos (fundSolPlus_pos hV a) (fundSolMinus_pos hV a)).ne')
  rw [mem_criticalMinSet_iff]
  constructor
  · rintro ⟨hd1, hd2⟩
    rw [hF', mul_eq_zero] at hd1
    have hprod : deriv (fundSqMinus V) a * intInvFundSqMinus V a = 1 := by
      linarith [hd1.resolve_left hcoeff_ne]
    have hd1_0 : deriv (firstMinValue V) a = 0 := by rw [hF', hprod]; ring
    rw [hF2, hd1_0, mul_zero, zero_mul, zero_sub] at hd2
    exact ⟨hprod, by nlinarith⟩
  · rintro ⟨hprod, hle⟩
    have hd1 : deriv (firstMinValue V) a = 0 := by rw [hF', hprod]; ring
    refine ⟨hd1, ?_⟩
    rw [hF2, hd1, mul_zero, zero_mul, zero_sub]; nlinarith

end SecondOrderCriteria

/-! ### Explicit inhomogeneous potential example (`\eqref{vp+}`–L1134) -/

section ExplicitExample

/-- Explicit bounded inhomogeneous potential (`L1057`):
`V(x) := ((B(x^2 + A^2) + x)^2 + x^2 - A^2) / (x^2 + A^2)^2`. -/
def examplePotential (A B x : ℝ) : ℝ :=
  ((B * (x ^ 2 + A ^ 2) + x) ^ 2 + x ^ 2 - A ^ 2) / (x ^ 2 + A ^ 2) ^ 2

/-- Definitional formula for `examplePotential`. -/
theorem examplePotential_def (A B x : ℝ) :
    examplePotential A B x =
      ((B * (x ^ 2 + A ^ 2) + x) ^ 2 + x ^ 2 - A ^ 2) / (x ^ 2 + A ^ 2) ^ 2 := by
  unfold examplePotential; rfl

/-- Continuity of `examplePotential A B` when `A ≠ 0`. -/
theorem continuous_examplePotential {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    Continuous (examplePotential A B) := by
  have hden : ∀ x : ℝ, (x ^ 2 + A ^ 2) ^ 2 ≠ 0 := fun x ↦ by positivity
  unfold examplePotential
  fun_prop (disch := assumption)

/-- Boundedness and uniform positivity of `examplePotential A B` for `A > 0`, `B > 0`,
`AB > (1 + √5) / 2` (`L1060–1068`). -/
theorem example_isBoundedPotential {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : (1 + Real.sqrt 5) / 2 < A * B) :
    IsBoundedPotential (examplePotential A B)
      ((A ^ 2 * B ^ 2 - A * B - 1) / A ^ 2) (B ^ 2 + B / A + 2 / A ^ 2) := by
  have hv₀_pos : 0 < (A ^ 2 * B ^ 2 - A * B - 1) / A ^ 2 := by
    have h1 : Real.sqrt 5 < 2 * A * B - 1 := by linarith
    have h2 : 5 < (2 * A * B - 1) ^ 2 := by
      have hsq := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg 5) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
    have hnum : 0 < A ^ 2 * B ^ 2 - A * B - 1 := by nlinarith
    exact div_pos hnum (sq_pos_of_pos hA)
  have hbounds : ∀ x : ℝ,
      (A ^ 2 * B ^ 2 - A * B - 1) / A ^ 2 ≤ examplePotential A B x ∧
        examplePotential A B x ≤ B ^ 2 + B / A + 2 / A ^ 2 := by
    intro x
    have hden1 : 0 < x ^ 2 + A ^ 2 := by positivity
    have hden2 : 0 < (x ^ 2 + A ^ 2) ^ 2 := by positivity
    have hdecomp : examplePotential A B x =
        B ^ 2 + 2 * B * x / (x ^ 2 + A ^ 2) + (2 * x ^ 2 - A ^ 2) / (x ^ 2 + A ^ 2) ^ 2 := by
      rw [examplePotential_def]
      field_simp [hden1.ne']
      ring
    have ht1_low : -B / A ≤ 2 * B * x / (x ^ 2 + A ^ 2) := by
      rw [div_le_div_iff₀ hA hden1]
      nlinarith [sq_nonneg (x + A)]
    have ht1_high : 2 * B * x / (x ^ 2 + A ^ 2) ≤ B / A := by
      rw [div_le_div_iff₀ hden1 hA]
      nlinarith [sq_nonneg (x - A)]
    have ht2_low : -1 / A ^ 2 ≤ (2 * x ^ 2 - A ^ 2) / (x ^ 2 + A ^ 2) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hA) hden2]
      nlinarith [sq_nonneg (x ^ 2), sq_nonneg (A * x)]
    have ht2_high : (2 * x ^ 2 - A ^ 2) / (x ^ 2 + A ^ 2) ^ 2 ≤ 2 / A ^ 2 := by
      rw [div_le_div_iff₀ hden2 (sq_pos_of_pos hA)]
      nlinarith [sq_nonneg (x ^ 2), sq_nonneg (A * x), sq_nonneg (A ^ 2)]
    rw [hdecomp]
    refine ⟨?_, ?_⟩
    · have heq : (A ^ 2 * B ^ 2 - A * B - 1) / A ^ 2 = B ^ 2 + (-B / A) + (-1 / A ^ 2) := by
        field_simp [hA.ne']
        ring
      linarith
    · linarith
  have hmem : MemLp (examplePotential A B) ⊤ (volume : Measure ℝ) := by
    refine memLp_top_of_bound (continuous_examplePotential hA.ne' B).aestronglyMeasurable
      (B ^ 2 + B / A + 2 / A ^ 2) (Eventually.of_forall fun x ↦ ?_)
    have hb := hbounds x
    rw [Real.norm_of_nonneg (hv₀_pos.le.trans hb.1)]
    exact hb.2
  rw [isBoundedPotential_iff]
  exact ⟨hmem, hv₀_pos, Eventually.of_forall hbounds⟩

private def examplePhiPlus (A B x : ℝ) : ℝ :=
  A * Real.exp (-B * x) / Real.sqrt (x ^ 2 + A ^ 2)

private def exampleQuad (A B x : ℝ) : ℝ :=
  2 * B ^ 2 * x ^ 2 - 2 * B * x + 2 * A ^ 2 * B ^ 2 + 1

private def examplePhiMinus (A B x : ℝ) : ℝ :=
  A * exampleQuad A B x * Real.exp (B * x) /
    ((2 * A ^ 2 * B ^ 2 + 1) * Real.sqrt (x ^ 2 + A ^ 2))

private lemma exampleQuad_pos (A B x : ℝ) : 0 < exampleQuad A B x := by
  unfold exampleQuad
  nlinarith [sq_nonneg (B * x - 1), sq_nonneg (B * x), sq_nonneg (A * B)]

private lemma examplePhiPlus_zero {A : ℝ} (hA : 0 < A) (B : ℝ) :
    examplePhiPlus A B 0 = 1 := by
  unfold examplePhiPlus
  simp [Real.sqrt_sq hA.le, div_self hA.ne']

private lemma examplePhiMinus_zero {A : ℝ} (hA : 0 < A) (B : ℝ) :
    examplePhiMinus A B 0 = 1 := by
  unfold examplePhiMinus exampleQuad
  simp [Real.sqrt_sq hA.le]
  field_simp [hA.ne', (by positivity : (2 * A ^ 2 * B ^ 2 + 1) ≠ 0)]

private lemma hasDerivAt_exampleQuad (A B x : ℝ) :
    HasDerivAt (exampleQuad A B) (4 * B ^ 2 * x - 2 * B) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * B ^ 2 * t ^ 2 - 2 * B * t + (2 * A ^ 2 * B ^ 2 + 1))
      (4 * B ^ 2 * x - 2 * B) x :=
    ((((hasDerivAt_pow 2 x).const_mul (2 * B ^ 2)).sub
      ((hasDerivAt_id' x).const_mul (2 * B))).add_const (2 * A ^ 2 * B ^ 2 + 1)).congr_deriv
      (by ring)
  have heq : (fun t : ℝ ↦ 2 * B ^ 2 * t ^ 2 - 2 * B * t + (2 * A ^ 2 * B ^ 2 + 1)) =
      exampleQuad A B := by ext t; unfold exampleQuad; ring
  rwa [heq] at hd

private lemma hasDerivAt_inv_sqrt_sq_add {A : ℝ} (hA : 0 < A) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + A ^ 2))⁻¹)
      (-x / ((x ^ 2 + A ^ 2) * Real.sqrt (x ^ 2 + A ^ 2))) x := by
  have hpos : 0 < x ^ 2 + A ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (x ^ 2 + A ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + A ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).add_const (A ^ 2)).congr_deriv (by ring)
  refine ((h1.sqrt hpos.ne').inv hs_pos.ne').congr_deriv ?_
  have hsq : Real.sqrt (x ^ 2 + A ^ 2) ^ 2 = x ^ 2 + A ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hs_pos.ne', hpos.ne']
  linear_combination x * hsq

private lemma hasDerivAt_examplePhiPlus {A : ℝ} (hA : 0 < A) (B x : ℝ) :
    HasDerivAt (examplePhiPlus A B)
      (-((B * (x ^ 2 + A ^ 2) + x) / (x ^ 2 + A ^ 2)) * examplePhiPlus A B x) x := by
  have hpos : 0 < x ^ 2 + A ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (x ^ 2 + A ^ 2) := Real.sqrt_pos.mpr hpos
  have heq : examplePhiPlus A B =
      fun t : ℝ ↦ (A * Real.exp (-B * t)) * (Real.sqrt (t ^ 2 + A ^ 2))⁻¹ := by
    ext t; simp [examplePhiPlus, div_eq_mul_inv]
  rw [heq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ A * Real.exp (-B * t)) (A * (-B * Real.exp (-B * x))) x :=
    (((hasDerivAt_id' x).const_mul (-B)).exp.const_mul A).congr_deriv (by ring)
  refine (hd1.mul (hasDerivAt_inv_sqrt_sq_add hA x)).congr_deriv ?_
  dsimp only [examplePhiPlus]
  field_simp [hs_pos.ne', hpos.ne']
  ring

private lemma isSecondOrderMildSol_examplePhiPlus {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ODE.IsSecondOrderMildSol (examplePotential A B) (examplePhiPlus A B) := by
  have hcontV := continuous_examplePotential hA.ne' B
  have hd1 : ∀ x : ℝ,
      deriv (examplePhiPlus A B) x =
        -((B * (x ^ 2 + A ^ 2) + x) / (x ^ 2 + A ^ 2)) * examplePhiPlus A B x :=
    fun x ↦ (hasDerivAt_examplePhiPlus hA B x).deriv
  have hd2 : ∀ x : ℝ,
      HasDerivAt (deriv (examplePhiPlus A B))
        (examplePotential A B x * examplePhiPlus A B x) x := by
    intro x
    have hpos : 0 < x ^ 2 + A ^ 2 := by positivity
    let r : ℝ → ℝ := fun t ↦ -((B * (t ^ 2 + A ^ 2) + t) / (t ^ 2 + A ^ 2))
    have hr_deriv : HasDerivAt r ((x ^ 2 - A ^ 2) / (x ^ 2 + A ^ 2) ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ ↦ B * (t ^ 2 + A ^ 2) + t) (2 * B * x + 1) x :=
        ((((hasDerivAt_pow 2 x).add_const (A ^ 2)).const_mul B).add
          (hasDerivAt_id' x)).congr_deriv (by ring)
      have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + A ^ 2) (2 * x) x :=
        ((hasDerivAt_pow 2 x).add_const (A ^ 2)).congr_deriv (by ring)
      refine ((hnum.div hden hpos.ne').neg).congr_deriv ?_
      field_simp [hpos.ne']; ring
    rw [funext hd1]
    refine (hr_deriv.mul (hasDerivAt_examplePhiPlus hA B x)).congr_deriv ?_
    dsimp only [r]; rw [examplePotential_def]; field_simp [hpos.ne']; ring
  have hcont_d1 : Continuous (deriv (examplePhiPlus A B)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hd2 x).continuousAt
  have hcont_f : Continuous (examplePhiPlus A B) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_examplePhiPlus hA B x).continuousAt
  refine ⟨?_, (hcontV.mul hcont_f).locallyIntegrable, fun x ↦ ?_⟩
  · rw [contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hasDerivAt_examplePhiPlus hA B x).differentiableAt, hcont_d1⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd2 s)
      ((hcontV.mul hcont_f).intervalIntegrable 0 x)
    linarith

/-- **Explicit right fundamental solution `φ_+` (`\eqref{vp+}`)**:
`φ_+(x) = A e^{-Bx} / √(x^2 + A^2)`. -/
theorem fundSolPlus_examplePotential {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : (1 + Real.sqrt 5) / 2 < A * B) (x : ℝ) :
    fundSolPlus (examplePotential A B) x =
      A * Real.exp (-B * x) / Real.sqrt (x ^ 2 + A ^ 2) := by
  have hV := example_isBoundedPotential hA hB hAB
  have hlim : Tendsto (examplePhiPlus A B) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun t : ℝ ↦ Real.exp (-B * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards with t
    have hpos : 0 ≤ examplePhiPlus A B t := by dsimp [examplePhiPlus]; positivity
    rw [Real.norm_of_nonneg hpos]
    dsimp [examplePhiPlus]
    have hle : A ≤ Real.sqrt (t ^ 2 + A ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    nlinarith [Real.exp_pos (-B * t)]
  exact (unique_fundSolPlus hV (isSecondOrderMildSol_examplePhiPlus hA B)
    (examplePhiPlus_zero hA B) hlim x).symm

private lemma hasDerivAt_examplePhiMinus {A : ℝ} (hA : 0 < A) (B x : ℝ) :
    HasDerivAt (examplePhiMinus A B)
      (((4 * B ^ 2 * x - 2 * B) / exampleQuad A B x - x / (x ^ 2 + A ^ 2) + B) *
        examplePhiMinus A B x) x := by
  have hpos : 0 < x ^ 2 + A ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (x ^ 2 + A ^ 2) := Real.sqrt_pos.mpr hpos
  have hQ_pos : 0 < exampleQuad A B x := exampleQuad_pos A B x
  let c : ℝ := A / (2 * A ^ 2 * B ^ 2 + 1)
  have heq : examplePhiMinus A B =
      fun t : ℝ ↦ (c * exampleQuad A B t * Real.exp (B * t)) * (Real.sqrt (t ^ 2 + A ^ 2))⁻¹ := by
    ext t; dsimp [examplePhiMinus, c]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + A ^ 2)).ne',
      (by positivity : (2 * A ^ 2 * B ^ 2 + 1) ≠ 0)]
  rw [heq]
  have hdexp : HasDerivAt (fun t : ℝ ↦ Real.exp (B * t)) (B * Real.exp (B * x)) x :=
    (((hasDerivAt_id' x).const_mul B).exp).congr_deriv (by ring)
  have hd1 := (((hasDerivAt_exampleQuad A B x).const_mul c).mul hdexp).mul
    (hasDerivAt_inv_sqrt_sq_add hA x)
  refine hd1.congr_deriv ?_
  dsimp only [Pi.mul_apply, examplePhiMinus, c]
  field_simp [hs_pos.ne', hpos.ne', hQ_pos.ne', (by positivity : (2 * A ^ 2 * B ^ 2 + 1) ≠ 0)]
  ring

private lemma isSecondOrderMildSol_examplePhiMinus {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ODE.IsSecondOrderMildSol (examplePotential A B) (examplePhiMinus A B) := by
  have hcontV := continuous_examplePotential hA.ne' B
  let r : ℝ → ℝ := fun t ↦
    (4 * B ^ 2 * t - 2 * B) / exampleQuad A B t - t / (t ^ 2 + A ^ 2) + B
  have hd1 : ∀ x : ℝ, deriv (examplePhiMinus A B) x = r x * examplePhiMinus A B x :=
    fun x ↦ (hasDerivAt_examplePhiMinus hA B x).deriv
  have hd2 : ∀ x : ℝ,
      HasDerivAt (deriv (examplePhiMinus A B))
        (examplePotential A B x * examplePhiMinus A B x) x := by
    intro x
    have hpos : 0 < x ^ 2 + A ^ 2 := by positivity
    have hQ_pos : 0 < exampleQuad A B x := exampleQuad_pos A B x
    have hr_deriv : HasDerivAt r
        ((4 * B ^ 2 * exampleQuad A B x - (4 * B ^ 2 * x - 2 * B) ^ 2) / (exampleQuad A B x) ^ 2 -
          (A ^ 2 - x ^ 2) / (x ^ 2 + A ^ 2) ^ 2) x := by
      have hq1 := ((((hasDerivAt_id' x).const_mul (4 * B ^ 2)).sub_const (2 * B)).div
        (hasDerivAt_exampleQuad A B x) hQ_pos.ne')
      have hden2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + A ^ 2) (2 * x) x :=
        ((hasDerivAt_pow 2 x).add_const (A ^ 2)).congr_deriv (by ring)
      have hsum := (hq1.sub ((hasDerivAt_id' x).div hden2 hpos.ne')).add_const B
      refine hsum.congr_deriv ?_
      field_simp [hQ_pos.ne', hpos.ne']; ring
    rw [funext hd1]
    refine (hr_deriv.mul (hasDerivAt_examplePhiMinus hA B x)).congr_deriv ?_
    rw [examplePotential_def]; dsimp only [r]
    field_simp [hQ_pos.ne', hpos.ne']; unfold exampleQuad; ring
  have hcont_d1 : Continuous (deriv (examplePhiMinus A B)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hd2 x).continuousAt
  have hcont_f : Continuous (examplePhiMinus A B) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_examplePhiMinus hA B x).continuousAt
  refine ⟨?_, (hcontV.mul hcont_f).locallyIntegrable, fun x ↦ ?_⟩
  · rw [contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hasDerivAt_examplePhiMinus hA B x).differentiableAt, hcont_d1⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd2 s)
      ((hcontV.mul hcont_f).intervalIntegrable 0 x)
    linarith

/-- **Explicit left fundamental solution `φ_-` (`L1086`)**:
`φ_-(x) = A(2B^2 x^2 - 2Bx + 2A^2 B^2 + 1) e^{Bx} / ((2A^2 B^2 + 1) √(x^2 + A^2))`. -/
theorem fundSolMinus_examplePotential {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : (1 + Real.sqrt 5) / 2 < A * B) (x : ℝ) :
    fundSolMinus (examplePotential A B) x =
      A * (2 * B ^ 2 * x ^ 2 - 2 * B * x + 2 * A ^ 2 * B ^ 2 + 1) * Real.exp (B * x) /
        ((2 * A ^ 2 * B ^ 2 + 1) * Real.sqrt (x ^ 2 + A ^ 2)) := by
  have hV := example_isBoundedPotential hA hB hAB
  have hlim : Tendsto (examplePhiMinus A B) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := (2 * B ^ 2 + 2 * B + 2 * A ^ 2 * B ^ 2 + 1) / (2 * A ^ 2 * B ^ 2 + 1)
    have hdom : Tendsto (fun t : ℝ ↦ C * (t ^ 2 * Real.exp (B * t))) atBot (𝓝 0) := by
      have hpow : Tendsto (fun s : ℝ ↦ s ^ 2 * Real.exp (-B * s)) atTop (𝓝 0) := by
        have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (tendsto_id.const_mul_atTop hB)).const_mul (B ^ 2)⁻¹
        rw [mul_zero] at h0
        convert h0 using 1
        ext s; dsimp; rw [neg_mul]; field_simp [hB.ne']
      have hcomp : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (B * t)) atBot (𝓝 0) := by
        convert hpow.comp tendsto_neg_atBot_atTop using 1
        ext t; simp
      simpa using hcomp.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [Iic_mem_atBot (-1 : ℝ)] with t ht
    have ht1 : t ≤ -1 := mem_Iic.mp ht
    have hpos : 0 ≤ examplePhiMinus A B t := by
      have hQ := exampleQuad_pos A B t; dsimp [examplePhiMinus]; positivity
    rw [Real.norm_of_nonneg hpos]
    dsimp [examplePhiMinus, C]
    have hleA : A ≤ Real.sqrt (t ^ 2 + A ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
    have hQ_le : exampleQuad A B t ≤ (2 * B ^ 2 + 2 * B + 2 * A ^ 2 * B ^ 2 + 1) * t ^ 2 := by
      unfold exampleQuad
      have h1 : 1 ≤ t ^ 2 := by nlinarith
      have h2 : -t ≤ t ^ 2 := by nlinarith [sq_nonneg (t + 1)]
      nlinarith [sq_pos_of_pos hB, sq_nonneg (A * B)]
    rw [div_le_iff₀ (by positivity)]
    have h1 : A * exampleQuad A B t * Real.exp (B * t) ≤
        Real.sqrt (t ^ 2 + A ^ 2) *
          ((2 * B ^ 2 + 2 * B + 2 * A ^ 2 * B ^ 2 + 1) * t ^ 2) * Real.exp (B * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hleA hQ_le (exampleQuad_pos A B t).le (Real.sqrt_nonneg _))
        (Real.exp_nonneg _)
    refine h1.trans_eq ?_
    field_simp [(by positivity : (2 * A ^ 2 * B ^ 2 + 1) ≠ 0)]
  exact (unique_fundSolMinus hV (isSecondOrderMildSol_examplePhiMinus hA B)
    (examplePhiMinus_zero hA B) hlim x).symm

private lemma deriv_logFundPlus_examplePotential {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : (1 + Real.sqrt 5) / 2 < A * B) (a : ℝ) :
    deriv (logFundPlus (examplePotential A B)) a =
      -(B * (a ^ 2 + A ^ 2) + a) / (a ^ 2 + A ^ 2) := by
  have hV := example_isBoundedPotential hA hB hAB
  have hφp : fundSolPlus (examplePotential A B) = examplePhiPlus A B :=
    funext (fundSolPlus_examplePotential hA hB hAB)
  rw [(hasDerivAt_logFundPlus hV a).deriv, hφp, (hasDerivAt_examplePhiPlus hA B a).deriv]
  have hpos : 0 < examplePhiPlus A B a := by dsimp [examplePhiPlus]; positivity
  field_simp [hpos.ne', (by positivity : (a ^ 2 + A ^ 2) ≠ 0)]

/-- **Critical set `N(V)` for the explicit example (`L1121`)**:
`N(V) = {(1 - √(1 + 4 A^2 B^2)) / (2B)}`. -/
theorem criticalMinSet_examplePotential {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : (1 + Real.sqrt 5) / 2 < A * B) :
    criticalMinSet (examplePotential A B) =
      {(1 - Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)) / (2 * B)} := by
  let V := examplePotential A B
  have hV := example_isBoundedPotential hA hB hAB
  have hV_cont := continuous_examplePotential hA.ne' B
  have hφp_eq : fundSolPlus V = examplePhiPlus A B :=
    funext (fundSolPlus_examplePotential hA hB hAB)
  have hφm_eq : fundSolMinus V = examplePhiMinus A B :=
    funext (fundSolMinus_examplePotential hA hB hAB)
  have hd_φp0 : deriv (fundSolPlus V) 0 = -B := by
    rw [hφp_eq, (hasDerivAt_examplePhiPlus hA B 0).deriv, examplePhiPlus_zero hA B]
    field_simp [hA.ne']; ring
  have hd_φm0 : deriv (fundSolMinus V) 0 =
      B * (2 * A ^ 2 * B ^ 2 - 1) / (2 * A ^ 2 * B ^ 2 + 1) := by
    rw [hφm_eq, (hasDerivAt_examplePhiMinus hA B 0).deriv, examplePhiMinus_zero hA B]
    unfold exampleQuad
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      zero_add]
    field_simp [(by positivity : (2 * A ^ 2 * B ^ 2 + 1) ≠ 0)]; ring
  have hW : deriv (fundSolMinus V) 0 - deriv (fundSolPlus V) 0 =
      4 * A ^ 2 * B ^ 3 / (2 * A ^ 2 * B ^ 2 + 1) := by
    rw [hd_φm0, hd_φp0]; field_simp [(by positivity : (2 * A ^ 2 * B ^ 2 + 1) ≠ 0)]; ring
  have hd2_lP : ∀ a : ℝ,
      deriv (deriv (logFundPlus V)) a = (a ^ 2 - A ^ 2) / (a ^ 2 + A ^ 2) ^ 2 := by
    intro a
    have hpos : 0 < a ^ 2 + A ^ 2 := by positivity
    have hnum : HasDerivAt (fun t : ℝ ↦ B * (t ^ 2 + A ^ 2) + t) (2 * B * a + 1) a :=
      ((((hasDerivAt_pow 2 a).add_const (A ^ 2)).const_mul B).add (hasDerivAt_id' a)).congr_deriv
        (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + A ^ 2) (2 * a) a :=
      ((hasDerivAt_pow 2 a).add_const (A ^ 2)).congr_deriv (by ring)
    have hq := (hnum.div hden hpos.ne').neg
    rw [funext (deriv_logFundPlus_examplePotential hA hB hAB),
      show (fun t : ℝ ↦ -(B * (t ^ 2 + A ^ 2) + t) / (t ^ 2 + A ^ 2)) =
        fun t ↦ -((B * (t ^ 2 + A ^ 2) + t) / (t ^ 2 + A ^ 2)) by ext t; ring]
    exact (hq.congr_deriv (by field_simp [hpos.ne']; ring)).deriv
  have hH_plus : ∀ a : ℝ, intInvFundSqPlus V a =
      exampleQuad A B a * Real.exp (2 * B * a) / (4 * A ^ 2 * B ^ 3) := by
    intro a
    have hL2 := fundSolMinus_eq_mul_intInvFundSqPlus hV a
    rw [hW, hφm_eq, hφp_eq] at hL2
    have hpos_den : 0 < (4 * A ^ 2 * B ^ 3 / (2 * A ^ 2 * B ^ 2 + 1)) * examplePhiPlus A B a := by
      have : 0 < examplePhiPlus A B a := by dsimp [examplePhiPlus]; positivity
      positivity
    rw [show intInvFundSqPlus V a = examplePhiMinus A B a /
        ((4 * A ^ 2 * B ^ 3 / (2 * A ^ 2 * B ^ 2 + 1)) * examplePhiPlus A B a) by
      rw [eq_div_iff hpos_den.ne']; linarith]
    dsimp [examplePhiMinus, examplePhiPlus]
    have hs_pos : 0 < Real.sqrt (a ^ 2 + A ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hexp : Real.exp (B * a) / Real.exp (-B * a) = Real.exp (2 * B * a) := by
      rw [← Real.exp_sub]; ring_nf
    calc A * exampleQuad A B a * Real.exp (B * a) /
            ((2 * A ^ 2 * B ^ 2 + 1) * Real.sqrt (a ^ 2 + A ^ 2)) /
            (4 * A ^ 2 * B ^ 3 / (2 * A ^ 2 * B ^ 2 + 1) *
              (A * Real.exp (-B * a) / Real.sqrt (a ^ 2 + A ^ 2)))
        = (exampleQuad A B a / (4 * A ^ 2 * B ^ 3)) *
            (Real.exp (B * a) / Real.exp (-B * a)) := by
            field_simp [hA.ne', hB.ne', hs_pos.ne', (by positivity : (2 * A ^ 2 * B ^ 2 + 1) ≠ 0)]
      _ = exampleQuad A B a * Real.exp (2 * B * a) / (4 * A ^ 2 * B ^ 3) := by rw [hexp]; ring
  have hprod_id : ∀ a : ℝ,
      deriv (fundSqPlus V) a * intInvFundSqPlus V a =
        (B * a ^ 2 - a - A ^ 2 * B) / (2 * B ^ 3 * (a ^ 2 + A ^ 2) ^ 2) - 1 := by
    intro a
    rw [(hasDerivAt_fundSqPlus hV a).deriv, hH_plus a, hφp_eq,
      (hasDerivAt_examplePhiPlus hA B a).deriv]
    dsimp [examplePhiPlus, exampleQuad]
    have hpos : 0 < a ^ 2 + A ^ 2 := by positivity
    have hexp : Real.exp (-B * a) ^ 2 * Real.exp (2 * B * a) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add,
        show -B * a + -B * a + 2 * B * a = 0 by ring, Real.exp_zero]
    field_simp [hA.ne', hB.ne', hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    rw [Real.sq_sqrt hpos.le, show -(B * a) = -B * a by ring]
    linear_combination -4 * (a ^ 2 + A ^ 2) * (B * (a ^ 2 + A ^ 2) + a) *
      (2 * B * (a * (B * a - 1) + A ^ 2 * B) + 1) * hexp
  let D : ℝ := Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hD_sq : D ^ 2 = 1 + 4 * A ^ 2 * B ^ 2 := Real.sq_sqrt (by positivity)
  have hD_gt1 : 1 < D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_pos hA, sq_pos_of_pos hB])
  have hD_gt_2AB : 2 * A * B < D := by
    have : (2 * A * B) ^ 2 < D ^ 2 := by linarith
    nlinarith
  ext a
  simp only [mem_singleton_iff]
  rw [mem_criticalMinSet_iff_fundSqPlus hV hV_cont a, hprod_id a, hd2_lP a]
  constructor
  · rintro ⟨heq1, hle2⟩
    have h0 : (B * a ^ 2 - a - A ^ 2 * B) / (2 * B ^ 3 * (a ^ 2 + A ^ 2) ^ 2) = 0 := by linarith
    have hquad0 : B * a ^ 2 - a - A ^ 2 * B = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (by positivity)
    have hle_A2 : a ^ 2 ≤ A ^ 2 := by
      rw [div_nonpos_iff] at hle2
      rcases hle2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exfalso; linarith [show 0 < (a ^ 2 + A ^ 2) ^ 2 by positivity]
      · linarith
    have hfact : (2 * B * a - (1 - D)) * (2 * B * a - (1 + D)) = 0 := by
      linear_combination 4 * B * hquad0 - hD_sq
    rcases mul_eq_zero.mp hfact with h1 | h2
    · exact eq_div_of_mul_eq (by positivity) (by linarith)
    · exfalso
      have ha2 : a = (1 + D) / (2 * B) := eq_div_of_mul_eq (by positivity) (by linarith)
      have hA_lt : A < a := by rw [ha2, lt_div_iff₀ (by positivity)]; nlinarith
      nlinarith
  · rintro rfl
    refine ⟨?_, ?_⟩
    · have hquad0 : B * ((1 - D) / (2 * B)) ^ 2 - (1 - D) / (2 * B) - A ^ 2 * B = 0 := by
        field_simp [hB.ne']; linear_combination hD_sq
      rw [hquad0, zero_div, zero_sub]
    · have ha_neg : (1 - D) / (2 * B) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      have hD_lt : D < 1 + 2 * A * B := by
        have : D ^ 2 < (1 + 2 * A * B) ^ 2 := by nlinarith [mul_pos hA hB]
        nlinarith
      have ha_gt : -A < (1 - D) / (2 * B) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

private lemma tendsto_zero_of_abs_le_inv_abs {f : ℝ → ℝ} (C : ℝ)
    (hf : ∀ a : ℝ, 1 ≤ |a| → ‖f a‖ ≤ C * (|a|)⁻¹) :
    Tendsto f (comap abs atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun a : ℝ ↦ C * (|a|)⁻¹) (comap abs atTop) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_comap (f := abs))).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  rw [eventually_comap, Filter.eventually_atTop]
  exact ⟨1, fun r hr a ha ↦ hf a (ha ▸ hr)⟩

private lemma firstMinValue_examplePotential_crit {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : (1 + Real.sqrt 5) / 2 < A * B) :
    firstMinValue (examplePotential A B) ((1 - Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)) / (2 * B)) =
      2 * B * (1 - 1 / Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)) := by
  let V := examplePotential A B
  have hV := example_isBoundedPotential hA hB hAB
  have hV_cont := continuous_examplePotential hA.ne' B
  let D : ℝ := Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hD_sq : D ^ 2 = 1 + 4 * A ^ 2 * B ^ 2 := Real.sq_sqrt (by positivity)
  have hD_gt1 : 1 < D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_pos hA, sq_pos_of_pos hB])
  let a₁ : ℝ := (1 - D) / (2 * B)
  have ha₁_crit : a₁ ∈ criticalMinSet V := by
    rw [criticalMinSet_examplePotential hA hB hAB, mem_singleton_iff]
  have hc1 := (mem_criticalMinSet_iff_logFundDeriv hV hV_cont a₁).mp ha₁_crit
  rw [firstMinValue_eq_sub_deriv_logFund hV a₁, ← hc1.1,
    show -deriv (logFundPlus V) a₁ - deriv (logFundPlus V) a₁ =
      -2 * deriv (logFundPlus V) a₁ by ring,
    deriv_logFundPlus_examplePotential hA hB hAB a₁]
  dsimp only [a₁]
  have hnum0 : (1 - D) ^ 2 + A ^ 2 * (2 * B) ^ 2 = 2 * D * (D - 1) := by ring_nf; rw [hD_sq]; ring
  have hden1 : ((1 - D) / (2 * B)) ^ 2 + A ^ 2 = D * (D - 1) / (2 * B ^ 2) := by
    rw [div_pow, div_add' _ _ _ (by positivity : (2 * B) ^ 2 ≠ 0), hnum0]
    field_simp [hB.ne']
  have hnum1 : B * (((1 - D) / (2 * B)) ^ 2 + A ^ 2) + (1 - D) / (2 * B) =
      (D - 1) ^ 2 / (2 * B) := by
    rw [hden1]; field_simp [hB.ne']; ring
  rw [hnum1, hden1]
  dsimp only [D]
  field_simp [hB.ne', hD_pos.ne', (sub_pos.mpr hD_gt1).ne']

/-- **Explicit best Sobolev constant `m(V)` (`L1129`)**:
`m(V) = 2 B (1 - 1 / √(1 + 4 A^2 B^2))`. -/
theorem sobolevMinConst_examplePotential {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : (1 + Real.sqrt 5) / 2 < A * B) :
    sobolevMinConst (examplePotential A B) =
      2 * B * (1 - 1 / Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)) := by
  let V := examplePotential A B
  have hV := example_isBoundedPotential hA hB hAB
  have hV_cont := continuous_examplePotential hA.ne' B
  have hφm_eq : fundSolMinus V = examplePhiMinus A B :=
    funext (fundSolMinus_examplePotential hA hB hAB)
  have hd_lM : ∀ a : ℝ, deriv (logFundMinus V) a =
      (4 * B ^ 2 * a - 2 * B) / exampleQuad A B a - a / (a ^ 2 + A ^ 2) + B := by
    intro a
    rw [(hasDerivAt_logFundMinus hV a).deriv, hφm_eq, (hasDerivAt_examplePhiMinus hA B a).deriv]
    have hpos : 0 < examplePhiMinus A B a := by
      have hQ := exampleQuad_pos A B a; dsimp [examplePhiMinus]; positivity
    field_simp [hpos.ne']
  have hrem_quad : Tendsto (fun a : ℝ ↦ a / (a ^ 2 + A ^ 2)) (comap abs atTop) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_inv_abs 1 fun a ha ↦ ?_
    have ha_pos : 0 < |a| := by linarith
    rw [one_mul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a ^ 2 + A ^ 2),
      div_le_iff₀ (by positivity)]
    have hinv : (|a|)⁻¹ * |a| = 1 := inv_mul_cancel₀ ha_pos.ne'
    have hle : |a| ≤ (|a|)⁻¹ * a ^ 2 := by
      rw [← sq_abs, sq, ← mul_assoc, hinv, one_mul]
    nlinarith [inv_nonneg.mpr ha_pos.le, sq_pos_of_pos hA]
  have hF_lim : Tendsto (firstMinValue V) (comap abs atTop) (𝓝 (2 * B)) := by
    have hlim_lP : Tendsto (deriv (logFundPlus V)) (comap abs atTop) (𝓝 (-B)) := by
      have heq : deriv (logFundPlus V) = fun a : ℝ ↦ -B - a / (a ^ 2 + A ^ 2) := by
        ext a; rw [deriv_logFundPlus_examplePotential hA hB hAB a]
        field_simp [(by positivity : (a ^ 2 + A ^ 2) ≠ 0)]; ring
      rw [heq]; simpa using tendsto_const_nhds.sub hrem_quad
    have hlim_lM : Tendsto (deriv (logFundMinus V)) (comap abs atTop) (𝓝 B) := by
      rw [funext hd_lM]
      have hrem1 : Tendsto (fun a : ℝ ↦ (4 * B ^ 2 * a - 2 * B) / exampleQuad A B a)
          (comap abs atTop) (𝓝 0) := by
        refine tendsto_zero_of_abs_le_inv_abs ((4 * B ^ 2 + 2 * B) / B ^ 2) fun a ha ↦ ?_
        have ha_pos : 0 < |a| := by linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (exampleQuad_pos A B a),
          div_le_iff₀ (exampleQuad_pos A B a)]
        have hnum_le : |4 * B ^ 2 * a - 2 * B| ≤ (4 * B ^ 2 + 2 * B) * |a| := by
          have h1 : |4 * B ^ 2 * a - 2 * B| ≤ |4 * B ^ 2 * a| + |2 * B| := abs_sub _ _
          rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * B ^ 2),
            abs_of_pos (by positivity : 0 < 2 * B)] at h1
          nlinarith
        have hQ_ge : B ^ 2 * |a| ^ 2 ≤ exampleQuad A B a := by
          rw [sq_abs]; unfold exampleQuad
          nlinarith [sq_nonneg (B * a - 1), sq_pos_of_pos hA, sq_pos_of_pos hB]
        have hinv_cancel : (|a|)⁻¹ * (B ^ 2 * |a| ^ 2) = B ^ 2 * |a| := by field_simp [ha_pos.ne']
        have hlin : (4 * B ^ 2 + 2 * B) * |a| =
            ((4 * B ^ 2 + 2 * B) / B ^ 2) * (|a|)⁻¹ * (B ^ 2 * |a| ^ 2) := by
          rw [mul_assoc, hinv_cancel]; field_simp [hB.ne']
        calc |4 * B ^ 2 * a - 2 * B|
            ≤ ((4 * B ^ 2 + 2 * B) / B ^ 2) * (|a|)⁻¹ * (B ^ 2 * |a| ^ 2) := by linarith
          _ ≤ ((4 * B ^ 2 + 2 * B) / B ^ 2) * (|a|)⁻¹ * exampleQuad A B a :=
              mul_le_mul_of_nonneg_left hQ_ge (by positivity)
      simpa using (hrem1.sub hrem_quad).add tendsto_const_nhds
    rw [funext (firstMinValue_eq_sub_deriv_logFund hV)]
    simpa [sub_neg_eq_add, two_mul] using hlim_lM.sub hlim_lP
  have : NeBot (comap abs (atTop : Filter ℝ)) :=
    Filter.comap_neBot fun {s} hs ↦ by
      obtain ⟨M, hM⟩ := eventually_atTop.mp hs
      exact ⟨max M 0, hM _ ((le_max_left M 0).trans (le_abs_self _))⟩
  have hliminf : liminf (fun a : ℝ ↦ (firstMinValue V a : EReal)) (comap abs atTop) =
      ((2 * B : ℝ) : EReal) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hF_lim).liminf_eq
  let a₁ : ℝ := (1 - Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)) / (2 * B)
  have hFa₁ := firstMinValue_examplePotential_crit hA hB hAB
  have hm_eq := sobolevMinConst_eq_min_liminf_sInf_criticalMinSet hV hV_cont
  rw [hliminf, criticalMinSet_examplePotential hA hB hAB, image_singleton, sInf_singleton] at hm_eq
  change (sobolevMinConst V : EReal) = min ((2 * B : ℝ) : EReal) ((firstMinValue V a₁ : ℝ) : EReal)
    at hm_eq
  have hlt : firstMinValue V a₁ < 2 * B := by
    rw [hFa₁]
    have : 0 < 1 / Real.sqrt (1 + 4 * A ^ 2 * B ^ 2) :=
      one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    nlinarith
  rw [min_eq_right (EReal.coe_le_coe_iff.mpr hlt.le), EReal.coe_eq_coe_iff] at hm_eq
  exact hm_eq.trans hFa₁

/-- **Explicit Sobolev minimizer family `M(V)` (`L1131`)**:
`M(V) = {c u_{a_1} | c ≠ 0}` with `a_1 = (1 - √(1 + 4 A^2 B^2)) / (2B)`. -/
theorem sobolevMinimizers_examplePotential {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : (1 + Real.sqrt 5) / 2 < A * B) :
    sobolevMinimizers (examplePotential A B) =
      {u : W1p volume (⊤ : Opens ℝ) 2 |
        ∃ c : ℝ, c ≠ 0 ∧
          u = c • firstMinSol (examplePotential A B)
            ((1 - Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)) / (2 * B))} := by
  let V := examplePotential A B
  have hV := example_isBoundedPotential hA hB hAB
  have hV_cont := continuous_examplePotential hA.ne' B
  let a₁ : ℝ := (1 - Real.sqrt (1 + 4 * A ^ 2 * B ^ 2)) / (2 * B)
  have ha₁_eq : firstMinValue V a₁ = sobolevMinConst V :=
    (firstMinValue_examplePotential_crit hA hB hAB).trans
      (sobolevMinConst_examplePotential hA hB hAB).symm
  rw [sobolevMinimizers_eq hV]
  ext u
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨c, hc, hu⟩ ↦ ⟨c, a₁, hc, ha₁_eq, hu⟩⟩
  rintro ⟨c, a, hc, ha_eq, rfl⟩
  have hmin : IsMinOn (firstMinValue V) univ a :=
    fun x _ ↦ ha_eq ▸ sobolevMinConst_le_firstMinValue hV x
  have hd1 : deriv (firstMinValue V) a = 0 := (hmin.isLocalMin univ_mem).deriv_eq_zero
  have hd2 : 0 ≤ deriv (deriv (firstMinValue V)) a := by
    by_contra hneg
    push Not at hneg
    have hcd2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (firstMinValue V) := by
      norm_num; exact contDiff_two_firstMinValue_of_continuous hV hV_cont
    have hcd1 : ContDiff ℝ 1 (deriv (firstMinValue V)) := (contDiff_succ_iff_deriv.mp hcd2).2.2
    obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hcd1.continuous_deriv le_rfl).continuousAt.eventually (gt_mem_nhds hneg))
    let b := a + δ / 2
    have hab : a < b := by dsimp [b]; linarith
    obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope (firstMinValue V)
      (deriv (firstMinValue V)) hab
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_firstMinValue hV x).continuousAt).continuousOn
      (fun x _ ↦ (hasDerivAt_firstMinValue hV x).congr_deriv (deriv_firstMinValue_eq hV x).symm)
    obtain ⟨c', hc'_mem, hc'_eq⟩ := exists_hasDerivAt_eq_slope (deriv (firstMinValue V))
      (deriv (deriv (firstMinValue V))) hd_mem.1 hcd1.continuous.continuousOn
      (fun x _ ↦ (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont x).congr_deriv
        (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont x).deriv.symm)
    have hc'_neg : deriv (deriv (firstMinValue V)) c' < 0 := hδ (by
      rw [Real.dist_eq, abs_of_pos (by linarith [hc'_mem.1])]
      dsimp [b] at hd_mem; linarith [hc'_mem.2, hd_mem.2])
    rw [hd1, sub_zero, eq_div_iff (sub_ne_zero.mpr hd_mem.1.ne')] at hc'_eq
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hd_eq
    have hd_neg : deriv (firstMinValue V) d < 0 := by
      linarith [mul_neg_of_neg_of_pos hc'_neg (sub_pos.mpr hd_mem.1)]
    have hFb : firstMinValue V b < firstMinValue V a := by
      linarith [mul_neg_of_neg_of_pos hd_neg (sub_pos.mpr hab)]
    have hb_ge : firstMinValue V a ≤ firstMinValue V b := hmin (mem_univ b)
    linarith
  have ha_crit : a ∈ criticalMinSet V := (mem_criticalMinSet_iff).mpr ⟨hd1, hd2⟩
  rw [criticalMinSet_examplePotential hA hB hAB, mem_singleton_iff] at ha_crit
  exact ⟨c, hc, by rw [ha_crit]⟩

end ExplicitExample

end Papers.arxiv_2311_00708

