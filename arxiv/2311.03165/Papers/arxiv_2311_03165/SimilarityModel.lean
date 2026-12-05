module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
/-!
# Similarity and PDE Formulation of the Nonlinear Joule-Heated Electrical Contact Stefan Problem
Formalization of Sections 1 and 2 of Julieta Bollati, Adriana C. Briozzo, Stanislav N. Kharin,
and Targyn A. Nauryz, *Mathematical model of thermal phenomena of closure electrical contact with
Joule heat source and nonlinear thermal coefficients* (`arXiv:2311.03165`,
`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`, lines 160–363).
## Main declarations
* **Vapor zone**: `StefanJoule.vaporA`, `StefanJoule.vaporB`, `StefanJoule.criticalPower`,
  `StefanJoule.alpha0`, `StefanJoule.alpha0SmallRoot`, `StefanJoule.boilingBoundary`,
  `StefanJoule.vaporTemp` (`_def` lemmas), `StefanJoule.vaporA_sq_sub_four_mul_vaporB_nonneg`,
  `StefanJoule.alpha0_eq_vaporAB`, `StefanJoule.alpha0SmallRoot_eq_vaporAB`,
  `StefanJoule.alpha0_pos`, `StefanJoule.alpha0_sq_eq`, `StefanJoule.strictMonoOn_alpha0`,
  `StefanJoule.strictAntiOn_alpha0SmallRoot`, `StefanJoule.vaporTemp_solves_flux`.
* **Dimensionless quantities**: `StefanJoule.pStarOf`, `StefanJoule.pStar`, `StefanJoule.stefanM`,
  `StefanJoule.dimlessN`, `StefanJoule.dimlessL`, `StefanJoule.dimlessK`,
  `StefanJoule.currentDensity` (`_def` and positivity lemmas).
* **Integral kernels**: `StefanJoule.integE1`, `StefanJoule.chi1`, `StefanJoule.phi1`,
  `StefanJoule.integE2`, `StefanJoule.chi2`, `StefanJoule.phi2`, `StefanJoule.chi2Inf`,
  `StefanJoule.phi2Inf`, `StefanJoule.auxI`, `StefanJoule.fluxQ` (`_def`, self-evaluation,
  congruence, positivity, monotonicity, `tendsto_chi2_atTop`, `tendsto_phi2_atTop`,
  `chi2Inf_pos`, `phi2Inf_nonneg`, derivative and difference lemmas).
* **ODE, integral, and PDE systems**: `StefanJoule.IsSimilarityODESolution`,
  `StefanJoule.IsIntegralSystemSolution`,
  `StefanJoule.isIntegralSystemSolution_iff_isSimilarityODESolution`,
  `StefanJoule.IsStefanPDESolution`,
  `StefanJoule.isStefanPDESolution_of_isSimilarityODESolution`.

## Source correspondence

* Section 1 (`lines 189–223`): `\eqref{2}`–`\eqref{3}` (`vaporTemp`, `vaporTemp_solves_flux`)
  and `\eqref{6}`–`\eqref{13}` (`IsStefanPDESolution`).
* Section 2 (`lines 229–359`): `\eqref{alpha}`–`\eqref{alfacero}`, `\eqref{14}`–`\eqref{31}`,
  `\eqref{33}`–`\eqref{Q}`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Vapor zone and boiling boundary -/

/-- Dimensionless parameter $A = P / (2 a^2 \sqrt{\pi} L_b \gamma_b)$. -/
noncomputable def vaporA (a Lb γb P : ℝ) : ℝ := P / (2 * a ^ 2 * √Real.pi * Lb * γb)
theorem vaporA_def (a Lb γb P : ℝ) :
    vaporA a Lb γb P = P / (2 * a ^ 2 * √Real.pi * Lb * γb) := rfl

/-- Dimensionless parameter $B = \lambda_b (\theta_{\mathrm{ion}} - \theta_b) /
(2 a^2 L_b \gamma_b)$. -/
noncomputable def vaporB (a θb θion lamB Lb γb : ℝ) : ℝ :=
  lamB * (θion - θb) / (2 * a ^ 2 * Lb * γb)
theorem vaporB_def (a θb θion lamB Lb γb : ℝ) :
    vaporB a θb θion lamB Lb γb = lamB * (θion - θb) / (2 * a ^ 2 * Lb * γb) := rfl

/-- Threshold arc power required for real roots of the boiling-front quadratic equation. -/
noncomputable def criticalPower (a θb θion lamB Lb γb : ℝ) : ℝ :=
  2 * a * √(2 * Real.pi) * √(lamB * Lb * γb * (θion - θb))
theorem criticalPower_def (a θb θion lamB Lb γb : ℝ) :
    criticalPower a θb θion lamB Lb γb =
      2 * a * √(2 * Real.pi) * √(lamB * Lb * γb * (θion - θb)) := rfl

/-- Physical boiling-front similarity coefficient $\alpha_0$ (larger root). -/
noncomputable def alpha0 (a θb θion lamB Lb γb P : ℝ) : ℝ :=
  2 * √Real.pi * lamB * (θion - θb) /
    (P - √(P ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb)))
theorem alpha0_def (a θb θion lamB Lb γb P : ℝ) :
    alpha0 a θb θion lamB Lb γb P = 2 * √Real.pi * lamB * (θion - θb) /
      (P - √(P ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb))) := rfl

/-- Smaller root $\alpha_{01}$ of the boiling-front quadratic equation. -/
noncomputable def alpha0SmallRoot (a θb θion lamB Lb γb P : ℝ) : ℝ :=
  2 * √Real.pi * lamB * (θion - θb) /
    (P + √(P ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb)))
theorem alpha0SmallRoot_def (a θb θion lamB Lb γb P : ℝ) :
    alpha0SmallRoot a θb θion lamB Lb γb P = 2 * √Real.pi * lamB * (θion - θb) /
      (P + √(P ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb))) := rfl

/-- Similarity moving boundary $r = 2 a \alpha_0 \sqrt{t}$. -/
noncomputable def boilingBoundary (a α₀ t : ℝ) : ℝ := 2 * a * α₀ * √t
theorem boilingBoundary_def (a α₀ t : ℝ) : boilingBoundary a α₀ t = 2 * a * α₀ * √t := rfl
@[simp, grind =] theorem boilingBoundary_zero (a α₀ : ℝ) :
    boilingBoundary a α₀ 0 = 0 := by simp [boilingBoundary]

/-- Linear vapor-zone temperature field $\theta_0(r, t)$. -/
noncomputable def vaporTemp (θb θion α₀ a r t : ℝ) : ℝ :=
  θion - (θion - θb) * (r / boilingBoundary a α₀ t)
theorem vaporTemp_def (θb θion α₀ a r t : ℝ) :
    vaporTemp θb θion α₀ a r t = θion - (θion - θb) * (r / boilingBoundary a α₀ t) := rfl

private lemma criticalPower_sq {a θb θion lamB Lb γb : ℝ}
    (hLb : 0 < Lb) (hγb : 0 < γb) (hlam : 0 ≤ lamB) (hθ : θb ≤ θion) :
    criticalPower a θb θion lamB Lb γb ^ 2 =
      8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb) := by
  rw [criticalPower_def]
  have h1 : 0 ≤ 2 * Real.pi := by positivity
  have h2 : 0 ≤ lamB * Lb * γb * (θion - θb) := mul_nonneg (by positivity) (sub_nonneg.mpr hθ)
  calc (2 * a * √(2 * Real.pi) * √(lamB * Lb * γb * (θion - θb))) ^ 2
      = 4 * a ^ 2 * √(2 * Real.pi) ^ 2 * √(lamB * Lb * γb * (θion - θb)) ^ 2 := by ring
    _ = 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb) := by
        rw [Real.sq_sqrt h1, Real.sq_sqrt h2]; ring

private lemma vaporA_sq_sub_four_mul_vaporB_eq {a θb θion lamB Lb γb P : ℝ}
    (ha : a ≠ 0) (hLb : Lb ≠ 0) (hγb : γb ≠ 0) :
    vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb =
      (P ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb)) /
        (2 * a ^ 2 * √Real.pi * Lb * γb) ^ 2 := by
  rw [vaporA_def, vaporB_def]
  have hpi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [ha, hLb, hγb, hpi0]; rw [Real.sq_sqrt Real.pi_nonneg]; ring

private lemma sqrt_discriminant_eq {a θb θion lamB Lb γb P : ℝ}
    (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb) :
    √(P ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb)) =
      (2 * a ^ 2 * √Real.pi * Lb * γb) *
        √(vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb) := by
  have hc : 0 ≤ 2 * a ^ 2 * √Real.pi * Lb * γb := by positivity
  rw [vaporA_sq_sub_four_mul_vaporB_eq ha.ne' hLb.ne' hγb.ne',
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hc]
  have hc0 : 2 * a ^ 2 * √Real.pi * Lb * γb ≠ 0 := by positivity
  field_simp [hc0]

/-- Above the critical arc power, the discriminant `A ^ 2 - 4 * B` is nonnegative. -/
theorem vaporA_sq_sub_four_mul_vaporB_nonneg {a θb θion lamB Lb γb P : ℝ}
    (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb) (hlam : 0 ≤ lamB) (hθ : θb ≤ θion)
    (hP : criticalPower a θb θion lamB Lb γb ≤ P) :
    0 ≤ vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb := by
  rw [vaporA_sq_sub_four_mul_vaporB_eq ha.ne' hLb.ne' hγb.ne']
  refine div_nonneg ?_ (sq_nonneg _)
  have hc : 0 ≤ criticalPower a θb θion lamB Lb γb := by rw [criticalPower_def]; positivity
  have hcsq := sq_le_sq' (by linarith only [hc, hP]) hP
  rw [criticalPower_sq hLb hγb hlam hθ] at hcsq; linarith only [hcsq]

/-- Expresses `alpha0` in terms of `vaporA` and `vaporB`. -/
theorem alpha0_eq_vaporAB {a θb θion lamB Lb γb P : ℝ} (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb) :
    alpha0 a θb θion lamB Lb γb P = 2 * vaporB a θb θion lamB Lb γb /
      (vaporA a Lb γb P - √(vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb)) := by
  rw [alpha0_def, sqrt_discriminant_eq ha hLb hγb, vaporA_def, vaporB_def]
  have hc0 : 2 * a ^ 2 * √Real.pi * Lb * γb ≠ 0 := by positivity
  have hpi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [ha.ne', hLb.ne', hγb.ne', hpi0, hc0]

/-- Expresses `alpha0SmallRoot` in terms of `vaporA` and `vaporB`. -/
theorem alpha0SmallRoot_eq_vaporAB {a θb θion lamB Lb γb P : ℝ}
    (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb) :
    alpha0SmallRoot a θb θion lamB Lb γb P = 2 * vaporB a θb θion lamB Lb γb /
      (vaporA a Lb γb P + √(vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb)) := by
  rw [alpha0SmallRoot_def, sqrt_discriminant_eq ha hLb hγb, vaporA_def, vaporB_def]
  have hc0 : 2 * a ^ 2 * √Real.pi * Lb * γb ≠ 0 := by positivity
  have hpi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [ha.ne', hLb.ne', hγb.ne', hpi0, hc0]

private lemma disc_bounds_of_condP {a θb θion lamB Lb γb P : ℝ}
    (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb) (hlam : 0 < lamB) (hθ : θb < θion)
    (hP : criticalPower a θb θion lamB Lb γb ≤ P) :
    0 < P ∧ 0 ≤ P ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb) ∧
      √(P ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb)) < P := by
  have hθ0 : 0 < θion - θb := sub_pos.mpr hθ
  have hcrit : 0 < criticalPower a θb θion lamB Lb γb := by rw [criticalPower_def]; positivity
  have hPpos : 0 < P := hcrit.trans_le hP
  have hcsq := sq_le_sq' (by linarith only [hcrit, hP]) hP
  rw [criticalPower_sq hLb hγb hlam.le hθ.le] at hcsq
  have hpos : 0 < 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb) := by
    have := Real.pi_pos; positivity
  exact ⟨hPpos, by linarith only [hcsq], (Real.sqrt_lt' hPpos).mpr (by linarith only [hpos])⟩

private lemma alpha0_eq_half_add {a θb θion lamB Lb γb P : ℝ}
    (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb) (hlam : 0 < lamB) (hθ : θb < θion)
    (hP : criticalPower a θb θion lamB Lb γb ≤ P) :
    alpha0 a θb θion lamB Lb γb P =
      (vaporA a Lb γb P + √(vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb)) / 2 := by
  rw [alpha0_eq_vaporAB ha hLb hγb]
  have hdisc := vaporA_sq_sub_four_mul_vaporB_nonneg ha hLb hγb hlam.le hθ.le hP
  have hθ0 : 0 < θion - θb := sub_pos.mpr hθ
  have hB : 0 < vaporB a θb θion lamB Lb γb := by rw [vaporB_def]; positivity
  have hPpos := (disc_bounds_of_condP ha hLb hγb hlam hθ hP).1
  have hA : 0 < vaporA a Lb γb P := by rw [vaporA_def]; positivity
  have hden : vaporA a Lb γb P -
      √(vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb) ≠ 0 :=
    sub_ne_zero.mpr ((Real.sqrt_lt' hA).mpr (by linarith only [hB])).ne'
  have hsq := Real.sq_sqrt hdisc
  rw [div_eq_div_iff hden two_ne_zero]
  have hprod : (vaporA a Lb γb P + √(vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb)) *
      (vaporA a Lb γb P - √(vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb)) =
      vaporA a Lb γb P ^ 2 - √(vaporA a Lb γb P ^ 2 - 4 * vaporB a θb θion lamB Lb γb) ^ 2 := by
    ring
  rw [hprod, hsq]; ring

/-- Positivity of `alpha0` above critical power. -/
theorem alpha0_pos {a θb θion lamB Lb γb P : ℝ} (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb)
    (hlam : 0 < lamB) (hθ : θb < θion) (hP : criticalPower a θb θion lamB Lb γb ≤ P) :
    0 < alpha0 a θb θion lamB Lb γb P := by
  rw [alpha0_def]; have hlt := (disc_bounds_of_condP ha hLb hγb hlam hθ hP).2.2
  have hθ0 : 0 < θion - θb := sub_pos.mpr hθ; have hpi := Real.pi_pos
  exact div_pos (by positivity) (sub_pos.mpr hlt)

/-- `alpha0` solves `α₀ ^ 2 - A * α₀ + B = 0` above critical power. -/
theorem alpha0_sq_eq {a θb θion lamB Lb γb P : ℝ} (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb)
    (hlam : 0 < lamB) (hθ : θb < θion) (hP : criticalPower a θb θion lamB Lb γb ≤ P) :
    alpha0 a θb θion lamB Lb γb P ^ 2 - vaporA a Lb γb P * alpha0 a θb θion lamB Lb γb P +
      vaporB a θb θion lamB Lb γb = 0 := by
  rw [alpha0_eq_half_add ha hLb hγb hlam hθ hP]
  have hsq := Real.sq_sqrt (vaporA_sq_sub_four_mul_vaporB_nonneg ha hLb hγb hlam.le hθ.le hP)
  linarith only [hsq]

/-- `alpha0` is strictly increasing in `P ≥ criticalPower`. -/
theorem strictMonoOn_alpha0 {a θb θion lamB Lb γb : ℝ} (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb)
    (hlam : 0 < lamB) (hθ : θb < θion) :
    StrictMonoOn (alpha0 a θb θion lamB Lb γb) (Set.Ici (criticalPower a θb θion lamB Lb γb)) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  rw [alpha0_eq_half_add ha hLb hγb hlam hθ hP₁, alpha0_eq_half_add ha hLb hγb hlam hθ hP₂]
  have hP1pos := (disc_bounds_of_condP ha hLb hγb hlam hθ hP₁).1
  have hA1 : 0 < vaporA a Lb γb P₁ := by rw [vaporA_def]; positivity
  have hAlt : vaporA a Lb γb P₁ < vaporA a Lb γb P₂ := by
    rw [vaporA_def, vaporA_def]; exact div_lt_div_of_pos_right hlt (by positivity)
  have hsqrt_lt : √(vaporA a Lb γb P₁ ^ 2 - 4 * vaporB a θb θion lamB Lb γb) <
      √(vaporA a Lb γb P₂ ^ 2 - 4 * vaporB a θb θion lamB Lb γb) :=
    Real.sqrt_lt_sqrt (vaporA_sq_sub_four_mul_vaporB_nonneg ha hLb hγb hlam.le hθ.le hP₁)
      (by nlinarith only [hA1, hAlt])
  linarith only [hAlt, hsqrt_lt]

/-- `alpha0SmallRoot` is strictly decreasing in `P ≥ criticalPower`. -/
theorem strictAntiOn_alpha0SmallRoot {a θb θion lamB Lb γb : ℝ}
    (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb) (hlam : 0 < lamB) (hθ : θb < θion) :
    StrictAntiOn (alpha0SmallRoot a θb θion lamB Lb γb)
      (Set.Ici (criticalPower a θb θion lamB Lb γb)) := by
  intro P₁ hP₁ P₂ hP₂ hlt; rw [alpha0SmallRoot_def, alpha0SmallRoot_def]
  have h1 := disc_bounds_of_condP ha hLb hγb hlam hθ hP₁
  have hden : 0 < P₁ + √(P₁ ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb)) :=
    add_pos_of_pos_of_nonneg h1.1 (Real.sqrt_nonneg _)
  have hsqrt_lt : √(P₁ ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb)) <
      √(P₂ ^ 2 - 8 * a ^ 2 * Real.pi * Lb * γb * lamB * (θion - θb)) :=
    Real.sqrt_lt_sqrt h1.2.1 (by nlinarith only [h1.1, hlt])
  have hθ0 : 0 < θion - θb := sub_pos.mpr hθ; have hpi := Real.pi_pos
  exact div_lt_div_of_pos_left (by positivity) hden (by linarith only [hlt, hsqrt_lt])

/-- For `t > 0`, `vaporTemp` and `boilingBoundary` satisfy the vapor-zone heat flux balance. -/
theorem vaporTemp_solves_flux {a θb θion lamB Lb γb P t : ℝ}
    (ha : 0 < a) (hLb : 0 < Lb) (hγb : 0 < γb) (hlam : 0 < lamB) (hθ : θb < θion)
    (hP : criticalPower a θb θion lamB Lb γb ≤ P) (ht : 0 < t) :
    let α₀ := alpha0 a θb θion lamB Lb γb P;
    -lamB * deriv (fun r ↦ vaporTemp θb θion α₀ a r t) (boilingBoundary a α₀ t) +
        Lb * γb * deriv (boilingBoundary a α₀) t = P / (2 * a * √(Real.pi * t)) := by
  intro α₀; have hα₀ : 0 < α₀ := alpha0_pos ha hLb hγb hlam hθ hP
  have hsq := alpha0_sq_eq ha hLb hγb hlam hθ hP
  have hd_r : HasDerivAt (fun r ↦ vaporTemp θb θion α₀ a r t)
      (-(θion - θb) / boilingBoundary a α₀ t) (boilingBoundary a α₀ t) := by
    convert (hasDerivAt_const (boilingBoundary a α₀ t) θion).sub
      (((hasDerivAt_id _).div_const (boilingBoundary a α₀ t)).const_mul (θion - θb)) using 1
    · ext r; rw [vaporTemp_def]; rfl
    · ring
  have hd_t : HasDerivAt (boilingBoundary a α₀) (2 * a * α₀ * (1 / (2 * √t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul (2 * a * α₀)
  rw [hd_r.deriv, hd_t.deriv, boilingBoundary_def, Real.sqrt_mul Real.pi_nonneg t]
  have hsqrt_t : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hpi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hAB : vaporA a Lb γb P * α₀ = α₀ ^ 2 + vaporB a θb θion lamB Lb γb := by linarith only [hsq]
  rw [vaporA_def, vaporB_def] at hAB
  have hc1 : 2 * a ^ 2 * √Real.pi * Lb * γb ≠ 0 := by positivity
  have hc2 : 2 * a ^ 2 * Lb * γb ≠ 0 := by positivity
  field_simp [hc1, hc2] at hAB
  have hcross : P * α₀ = (α₀ ^ 2 * (2 * a ^ 2 * Lb * γb) + lamB * (θion - θb)) * √Real.pi := by
    linarith only [hAB]
  field_simp [ha.ne', hLb.ne', hγb.ne', hα₀.ne', hsqrt_t, hpi0]; nlinarith only [hcross]

/-! ### Dimensionless variables and physical parameter mappings -/

/-- Dimensionless arc power parameter $P^* = P e^{-\alpha_0^2} / (\sqrt{\pi} \theta_m)$. -/
noncomputable def pStarOf (α₀ θm P : ℝ) : ℝ := P * Real.exp (-α₀ ^ 2) / (√Real.pi * θm)
theorem pStarOf_def (α₀ θm P : ℝ) :
    pStarOf α₀ θm P = P * Real.exp (-α₀ ^ 2) / (√Real.pi * θm) := rfl
theorem pStarOf_pos {α₀ θm P : ℝ} (hP : 0 < P) (hθm : 0 < θm) : 0 < pStarOf α₀ θm P := by
  rw [pStarOf_def]; have := Real.pi_pos; positivity

/-- Dimensionless arc power parameter $P^*$ evaluated at `alpha0`. -/
noncomputable def pStar (a θm θb θion lamB Lb γb P : ℝ) : ℝ :=
  pStarOf (alpha0 a θb θion lamB Lb γb P) θm P
theorem pStar_def (a θm θb θion lamB Lb γb P : ℝ) :
    pStar a θm θb θion lamB Lb γb P = pStarOf (alpha0 a θb θion lamB Lb γb P) θm P := rfl
theorem pStar_pos {a θm θb θion lamB Lb γb P : ℝ} (hP : 0 < P) (hθm : 0 < θm) :
    0 < pStar a θm θb θion lamB Lb γb P := pStarOf_pos hP hθm

/-- Dimensionless Stefan coefficient $M = 2 a^2 l_m \gamma_m / \theta_m$. -/
noncomputable def stefanM (a θm lm γm : ℝ) : ℝ := 2 * a ^ 2 * lm * γm / θm
theorem stefanM_def (a θm lm γm : ℝ) : stefanM a θm lm γm = 2 * a ^ 2 * lm * γm / θm := rfl
theorem stefanM_pos {a θm lm γm : ℝ} (ha : 0 < a) (hθm : 0 < θm) (hlm : 0 < lm)
    (hγm : 0 < γm) : 0 < stefanM a θm lm γm := by rw [stefanM_def]; positivity
/-- Dimensionless heat-capacity product $N_i^*(u)$. -/
def dimlessN (c γ : ℝ → ℝ) (θm u : ℝ) : ℝ := c (θm * (u + 1)) * γ (θm * (u + 1))
theorem dimlessN_def (c γ : ℝ → ℝ) (θm u : ℝ) :
    dimlessN c γ θm u = c (θm * (u + 1)) * γ (θm * (u + 1)) := rfl
theorem dimlessN_pos {c γ : ℝ → ℝ} {θm u : ℝ} (hc : 0 < c (θm * (u + 1)))
    (hγ : 0 < γ (θm * (u + 1))) : 0 < dimlessN c γ θm u := mul_pos hc hγ
/-- Dimensionless thermal conductivity $L_i^*(u) = \lambda_i(\theta_m (u + 1))$. -/
def dimlessL (lamF : ℝ → ℝ) (θm u : ℝ) : ℝ := lamF (θm * (u + 1))
theorem dimlessL_def (lamF : ℝ → ℝ) (θm u : ℝ) : dimlessL lamF θm u = lamF (θm * (u + 1)) := rfl
theorem dimlessL_pos {lamF : ℝ → ℝ} {θm u : ℝ} (hlam : 0 < lamF (θm * (u + 1))) :
    0 < dimlessL lamF θm u := hlam
/-- Dimensionless electrical resistivity $K_i^*(u) = \rho_i(\theta_m (u + 1)) / \theta_m$. -/
noncomputable def dimlessK (ρ : ℝ → ℝ) (θm u : ℝ) : ℝ := ρ (θm * (u + 1)) / θm
theorem dimlessK_def (ρ : ℝ → ℝ) (θm u : ℝ) : dimlessK ρ θm u = ρ (θm * (u + 1)) / θm := rfl
theorem dimlessK_nonneg {ρ : ℝ → ℝ} {θm u : ℝ} (hρ : 0 ≤ ρ (θm * (u + 1))) (hθm : 0 ≤ θm) :
    0 ≤ dimlessK ρ θm u := div_nonneg hρ hθm
theorem dimlessK_pos {ρ : ℝ → ℝ} {θm u : ℝ} (hρ : 0 < ρ (θm * (u + 1))) (hθm : 0 < θm) :
    0 < dimlessK ρ θm u := div_pos hρ hθm
/-- Spherical electric current density $j(r, t) = k \sqrt{t} / (2 \pi r^2)$. -/
noncomputable def currentDensity (k r t : ℝ) : ℝ := k * √t / (2 * Real.pi * r ^ 2)
theorem currentDensity_def (k r t : ℝ) :
    currentDensity k r t = k * √t / (2 * Real.pi * r ^ 2) := rfl
theorem currentDensity_nonneg {k r t : ℝ} (hk : 0 ≤ k) : 0 ≤ currentDensity k r t := by
  rw [currentDensity_def]; have := Real.pi_pos; positivity
theorem currentDensity_pos {k r t : ℝ} (hk : 0 < k) (hr : r ≠ 0) (ht : 0 < t) :
    0 < currentDensity k r t := by rw [currentDensity_def]; have := Real.pi_pos; positivity

/-! ### Integral kernels and operators -/

/-- Liquid-zone integrating factor $E_1(\eta, u_1, \alpha_0)$. -/
noncomputable def integE1 (a : ℝ) (N₁ L₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) (η : ℝ) : ℝ :=
  Real.exp (-2 * a ^ 2 * ∫ v in α₀..η, v * (N₁ (u₁ v) / L₁ (u₁ v)))
theorem integE1_def (a : ℝ) (N₁ L₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) (η : ℝ) :
    integE1 a N₁ L₁ α₀ u₁ η =
      Real.exp (-2 * a ^ 2 * ∫ v in α₀..η, v * (N₁ (u₁ v) / L₁ (u₁ v))) := rfl
@[simp, grind =] theorem integE1_self (a : ℝ) (N₁ L₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) :
    integE1 a N₁ L₁ α₀ u₁ α₀ = 1 := by simp [integE1]
theorem integE1_pos (a : ℝ) (N₁ L₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) (η : ℝ) :
    0 < integE1 a N₁ L₁ α₀ u₁ η := Real.exp_pos _
/-- Liquid-zone auxiliary integral $\chi_1(\eta, u_1, \alpha_0)$. -/
noncomputable def chi1 (a : ℝ) (N₁ L₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ v in α₀..η, integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v))
theorem chi1_def (a : ℝ) (N₁ L₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) (η : ℝ) :
    chi1 a N₁ L₁ α₀ u₁ η = ∫ v in α₀..η, integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v)) := rfl
@[simp, grind =] theorem chi1_self (a : ℝ) (N₁ L₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) :
    chi1 a N₁ L₁ α₀ u₁ α₀ = 0 := by simp [chi1]
/-- Liquid-zone Joule-source double integral $\Phi_1(\eta, u_1, \alpha_0)$. -/
noncomputable def phi1 (a k : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) (η : ℝ) : ℝ :=
  k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
    ∫ v in α₀..η, integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v)) *
      ∫ s in α₀..v, K₁ (u₁ s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u₁ s)
theorem phi1_def (a k : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) (η : ℝ) :
    phi1 a k N₁ L₁ K₁ α₀ u₁ η = k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      ∫ v in α₀..η, integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v)) *
        ∫ s in α₀..v, K₁ (u₁ s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u₁ s) := rfl
@[simp, grind =] theorem phi1_self (a k : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) :
    phi1 a k N₁ L₁ K₁ α₀ u₁ α₀ = 0 := by simp [phi1]
/-- Solid-zone integrating factor $E_2(\eta, u_2, \xi)$. -/
noncomputable def integE2 (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) (η : ℝ) : ℝ :=
  Real.exp (-2 * a ^ 2 * ∫ v in ξ..η, v * (N₂ (u₂ v) / L₂ (u₂ v)))
theorem integE2_def (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) (η : ℝ) :
    integE2 a N₂ L₂ ξ u₂ η =
      Real.exp (-2 * a ^ 2 * ∫ v in ξ..η, v * (N₂ (u₂ v) / L₂ (u₂ v))) := rfl
@[simp, grind =] theorem integE2_self (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) :
    integE2 a N₂ L₂ ξ u₂ ξ = 1 := by simp [integE2]
theorem integE2_pos (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) (η : ℝ) :
    0 < integE2 a N₂ L₂ ξ u₂ η := Real.exp_pos _
/-- Solid-zone auxiliary integral $\chi_2(\eta, u_2, \xi)$. -/
noncomputable def chi2 (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ v in ξ..η, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v))
theorem chi2_def (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) (η : ℝ) :
    chi2 a N₂ L₂ ξ u₂ η = ∫ v in ξ..η, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) := rfl
@[simp, grind =] theorem chi2_self (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) :
    chi2 a N₂ L₂ ξ u₂ ξ = 0 := by simp [chi2]
/-- Solid-zone Joule-source double integral $\Phi_2(\eta, u_2, \xi)$. -/
noncomputable def phi2 (a k : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) (η : ℝ) : ℝ :=
  k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
    ∫ v in ξ..η, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) *
      ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s)
theorem phi2_def (a k : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) (η : ℝ) :
    phi2 a k N₂ L₂ K₂ ξ u₂ η = k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      ∫ v in ξ..η, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) *
        ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s) := rfl
@[simp, grind =] theorem phi2_self (a k : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) :
    phi2 a k N₂ L₂ K₂ ξ u₂ ξ = 0 := by simp [phi2]
/-- Improper solid-zone auxiliary integral $\chi_2(\infty, u_2, \xi)$ over $(\xi, \infty)$. -/
noncomputable def chi2Inf (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) : ℝ :=
  ∫ v in Set.Ioi ξ, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v))
theorem chi2Inf_def (a : ℝ) (N₂ L₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) :
    chi2Inf a N₂ L₂ ξ u₂ = ∫ v in Set.Ioi ξ, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) := rfl
/-- Improper solid-zone Joule-source double integral $\Phi_2(\infty, u_2, \xi)$. -/
noncomputable def phi2Inf (a k : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) : ℝ :=
  k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
    ∫ v in Set.Ioi ξ, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) *
      ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s)
theorem phi2Inf_def (a k : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (ξ : ℝ) (u₂ : ℝ → ℝ) :
    phi2Inf a k N₂ L₂ K₂ ξ u₂ = k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      ∫ v in Set.Ioi ξ, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) *
        ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s) := rfl
/-- Auxiliary integral $\mathcal{I}(\xi, u_1, \alpha_0)$ with $E_1$ in the denominator. -/
noncomputable def auxI (a : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) (u₁ : ℝ → ℝ) : ℝ :=
  ∫ s in α₀..ξ, K₁ (u₁ s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u₁ s)
theorem auxI_def (a : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) (u₁ : ℝ → ℝ) :
    auxI a N₁ L₁ K₁ α₀ ξ u₁ = ∫ s in α₀..ξ, K₁ (u₁ s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u₁ s) := rfl
@[simp, grind =] theorem auxI_self (a : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) :
    auxI a N₁ L₁ K₁ α₀ α₀ u₁ = 0 := by simp [auxI]
/-- Integrated liquid-zone flux factor $Q(\xi, u_1, \alpha_0)$. -/
noncomputable def fluxQ (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) (u₁ : ℝ → ℝ) : ℝ :=
  α₀ ^ 2 * Pstar + k ^ 2 * auxI a N₁ L₁ K₁ α₀ ξ u₁ / (16 * a ^ 2 * Real.pi ^ 2)
theorem fluxQ_def (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) (u₁ : ℝ → ℝ) :
    fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ =
      α₀ ^ 2 * Pstar + k ^ 2 * auxI a N₁ L₁ K₁ α₀ ξ u₁ / (16 * a ^ 2 * Real.pi ^ 2) := rfl
@[simp, grind =] theorem fluxQ_self (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ : ℝ) (u₁ : ℝ → ℝ) :
    fluxQ a k Pstar N₁ L₁ K₁ α₀ α₀ u₁ = α₀ ^ 2 * Pstar := by simp [fluxQ]

/-! ### Private extensions and kernel calculus machinery -/

private noncomputable def extIcc {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (u : ℝ → ℝ) : ℝ → ℝ :=
  Set.IccExtend hab ((Set.Icc a₀ b₀).domRestrict u)
private lemma continuous_extIcc {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a₀ b₀)) : Continuous (extIcc hab u) :=
  (continuousOn_iff_continuous_domRestrict.mp hu).Icc_extend'
private lemma extIcc_of_mem {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {u : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc a₀ b₀) : extIcc hab u x = u x :=
  Set.IccExtend_of_mem hab ((Set.Icc a₀ b₀).domRestrict u) hx

private noncomputable def extIci (ξ : ℝ) (u : ℝ → ℝ) : ℝ → ℝ :=
  Set.IciExtend ((Set.Ici ξ).domRestrict u)
private lemma continuous_extIci {ξ : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici ξ)) :
    Continuous (extIci ξ u) :=
  (continuousOn_iff_continuous_domRestrict.mp hu).comp
    (Continuous.subtype_mk (continuous_const.max continuous_id) _)
private lemma extIci_of_mem {ξ : ℝ} {u : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ici ξ) :
    extIci ξ u x = u x := Set.IciExtend_of_mem ((Set.Ici ξ).domRestrict u) hx

private lemma intervalIntegrable_uIcc_Ioi {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 < η)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) : IntervalIntegrable f volume x₀ η := by
  refine (hf.mono fun v hv ↦ ?_).intervalIntegrable
  rcases Set.mem_uIcc.mp hv with ⟨hv1, _⟩ | ⟨hv1, _⟩
  · exact lt_of_lt_of_le hx₀ hv1
  · exact lt_of_lt_of_le hη hv1

private lemma hasDerivAt_integral_Ioi {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) : HasDerivAt (fun τ ↦ ∫ v in x₀..τ, f v) (f η) η :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_uIcc_Ioi hx₀ hη hf)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi η hη) (hf.continuousAt (Ioi_mem_nhds hη))

private lemma hasDerivAt_integE1_cont (a : ℝ) {N L : ℝ → ℝ} {x₀ η : ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hη : 0 < η) (hu : Continuous u) (hcN : Continuous N) (hcL : Continuous L)
    (hLpos : ∀ y, 0 < L y) :
    HasDerivAt (integE1 a N L x₀ u)
      (-2 * a ^ 2 * η * (N (u η) / L (u η)) * integE1 a N L x₀ u η) η := by
  have hf : ContinuousOn (fun v ↦ v * (N (u v) / L (u v))) (Set.Ioi 0) :=
    continuousOn_id.mul ((hcN.comp hu).continuousOn.div (hcL.comp hu).continuousOn
      fun _ _ ↦ (hLpos _).ne')
  have hmul := ((hasDerivAt_integral_Ioi hx₀ hη hf).const_mul (-2 * a ^ 2)).exp
  change HasDerivAt (fun τ ↦ Real.exp (-2 * a ^ 2 * ∫ v in x₀..τ, v * (N (u v) / L (u v)))) _ η
  convert hmul using 1; rw [integE1_def]; ring

private lemma continuousOn_integE1_cont (a : ℝ) {N L : ℝ → ℝ} {x₀ : ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hu : Continuous u) (hcN : Continuous N) (hcL : Continuous L)
    (hLpos : ∀ y, 0 < L y) : ContinuousOn (integE1 a N L x₀ u) (Set.Ioi 0) :=
  fun _ hη ↦ (hasDerivAt_integE1_cont a hx₀ hη hu hcN hcL hLpos).continuousAt.continuousWithinAt

private lemma continuousOn_auxI_int (a : ℝ) {N L K : ℝ → ℝ} {x₀ : ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hu : Continuous u) (hcN : Continuous N) (hcL : Continuous L)
    (hcK : Continuous K) (hLpos : ∀ y, 0 < L y) :
    ContinuousOn (fun s ↦ K (u s) / (s ^ 2 * integE1 a N L x₀ u s)) (Set.Ioi 0) :=
  (hcK.comp hu).continuousOn.div
    ((continuousOn_pow 2).mul (continuousOn_integE1_cont a hx₀ hu hcN hcL hLpos)) fun _ hs ↦
    mul_ne_zero (pow_ne_zero 2 (ne_of_gt hs)) (integE1_pos _ _ _ _ _ _).ne'

private lemma hasDerivAt_auxI_cont (a : ℝ) {N L K : ℝ → ℝ} {x₀ η : ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hη : 0 < η) (hu : Continuous u) (hcN : Continuous N) (hcL : Continuous L)
    (hcK : Continuous K) (hLpos : ∀ y, 0 < L y) :
    HasDerivAt (fun τ ↦ auxI a N L K x₀ τ u) (K (u η) / (η ^ 2 * integE1 a N L x₀ u η)) η :=
  hasDerivAt_integral_Ioi hx₀ hη (continuousOn_auxI_int a hx₀ hu hcN hcL hcK hLpos)

private lemma continuousOn_chi1_int (a : ℝ) {N L : ℝ → ℝ} {x₀ : ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hu : Continuous u) (hcN : Continuous N) (hcL : Continuous L)
    (hLpos : ∀ y, 0 < L y) :
    ContinuousOn (fun v ↦ integE1 a N L x₀ u v / (v ^ 2 * L (u v))) (Set.Ioi 0) :=
  (continuousOn_integE1_cont a hx₀ hu hcN hcL hLpos).div
    ((continuousOn_pow 2).mul (hcL.comp hu).continuousOn) fun _ hv ↦
    mul_ne_zero (pow_ne_zero 2 (ne_of_gt hv)) (hLpos _).ne'

private lemma hasDerivAt_chi1_cont (a : ℝ) {N L : ℝ → ℝ} {x₀ η : ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hη : 0 < η) (hu : Continuous u) (hcN : Continuous N) (hcL : Continuous L)
    (hLpos : ∀ y, 0 < L y) :
    HasDerivAt (chi1 a N L x₀ u) (integE1 a N L x₀ u η / (η ^ 2 * L (u η))) η :=
  hasDerivAt_integral_Ioi hx₀ hη (continuousOn_chi1_int a hx₀ hu hcN hcL hLpos)

private lemma continuousOn_phi1_int (a : ℝ) {N L K : ℝ → ℝ} {x₀ : ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hu : Continuous u) (hcN : Continuous N) (hcL : Continuous L)
    (hcK : Continuous K) (hLpos : ∀ y, 0 < L y) :
    ContinuousOn (fun v ↦ integE1 a N L x₀ u v / (v ^ 2 * L (u v)) *
      auxI a N L K x₀ v u) (Set.Ioi 0) :=
  (continuousOn_chi1_int a hx₀ hu hcN hcL hLpos).mul fun _ hv ↦
    (hasDerivAt_auxI_cont a hx₀ hv hu hcN hcL hcK hLpos).continuousAt.continuousWithinAt

private lemma hasDerivAt_phi1_cont (a k : ℝ) {N L K : ℝ → ℝ} {x₀ η : ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hη : 0 < η) (hu : Continuous u) (hcN : Continuous N) (hcL : Continuous L)
    (hcK : Continuous K) (hLpos : ∀ y, 0 < L y) :
    HasDerivAt (phi1 a k N L K x₀ u)
      (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
        (integE1 a N L x₀ u η / (η ^ 2 * L (u η)) * auxI a N L K x₀ η u)) η :=
  (hasDerivAt_integral_Ioi hx₀ hη (continuousOn_phi1_int a hx₀ hu hcN hcL hcK hLpos)).const_mul _

private lemma integE1_congr_on {a : ℝ} {N L : ℝ → ℝ} {x₀ : ℝ} {u v : ℝ → ℝ} (s : Set ℝ)
    (huv : ∀ x ∈ s, u x = v x) (hs_sub : ∀ {η}, η ∈ s → Set.uIcc x₀ η ⊆ s) :
    ∀ η ∈ s, integE1 a N L x₀ u η = integE1 a N L x₀ v η := by
  intro η hη; rw [integE1_def, integE1_def]; congr 2
  exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [huv τ (hs_sub hη hτ)]
private lemma auxI_congr_on {a : ℝ} {N L K : ℝ → ℝ} {x₀ : ℝ} {u v : ℝ → ℝ} (s : Set ℝ)
    (huv : ∀ x ∈ s, u x = v x) (hs_sub : ∀ {η}, η ∈ s → Set.uIcc x₀ η ⊆ s) :
    ∀ η ∈ s, auxI a N L K x₀ η u = auxI a N L K x₀ η v := by
  intro η hη; rw [auxI_def, auxI_def]; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτs := hs_sub hη hτ; rw [huv τ hτs, integE1_congr_on s huv hs_sub τ hτs]
private lemma chi1_congr_on {a : ℝ} {N L : ℝ → ℝ} {x₀ : ℝ} {u v : ℝ → ℝ} (s : Set ℝ)
    (huv : ∀ x ∈ s, u x = v x) (hs_sub : ∀ {η}, η ∈ s → Set.uIcc x₀ η ⊆ s) :
    ∀ η ∈ s, chi1 a N L x₀ u η = chi1 a N L x₀ v η := by
  intro η hη; rw [chi1_def, chi1_def]; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτs := hs_sub hη hτ; rw [huv τ hτs, integE1_congr_on s huv hs_sub τ hτs]
private lemma phi1_congr_on {a k : ℝ} {N L K : ℝ → ℝ} {x₀ : ℝ} {u v : ℝ → ℝ} (s : Set ℝ)
    (huv : ∀ x ∈ s, u x = v x) (hs_sub : ∀ {η}, η ∈ s → Set.uIcc x₀ η ⊆ s) :
    ∀ η ∈ s, phi1 a k N L K x₀ u η = phi1 a k N L K x₀ v η := by
  intro η hη; rw [phi1_def, phi1_def]; congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτs := hs_sub hη hτ; rw [huv τ hτs, integE1_congr_on s huv hs_sub τ hτs]
  congr 1; exact auxI_congr_on s huv hs_sub τ hτs
private lemma uIcc_sub_Icc {α₀ ξ η : ℝ} (hη : η ∈ Set.Icc α₀ ξ) :
    Set.uIcc α₀ η ⊆ Set.Icc α₀ ξ := by rw [Set.uIcc_of_le hη.1]; exact Set.Icc_subset_Icc_right hη.2
private lemma uIcc_sub_Ici {ξ η : ℝ} (hη : η ∈ Set.Ici ξ) :
    Set.uIcc ξ η ⊆ Set.Ici ξ := by rw [Set.uIcc_of_le hη]; exact Set.Icc_subset_Ici_self

/-! ### Public kernel congruence, positivity, monotonicity, convergence, and derivative API -/

theorem integE1_congr {a : ℝ} {N₁ L₁ : ℝ → ℝ} {α₀ ξ : ℝ} {u₁ v₁ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Icc α₀ ξ, u₁ x = v₁ x) {η : ℝ} (hη : η ∈ Set.Icc α₀ ξ) :
    integE1 a N₁ L₁ α₀ u₁ η = integE1 a N₁ L₁ α₀ v₁ η :=
  integE1_congr_on (Set.Icc α₀ ξ) huv (fun h ↦ uIcc_sub_Icc h) η hη
theorem auxI_congr {a : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ ξ : ℝ} {u₁ v₁ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Icc α₀ ξ, u₁ x = v₁ x) {η : ℝ} (hη : η ∈ Set.Icc α₀ ξ) :
    auxI a N₁ L₁ K₁ α₀ η u₁ = auxI a N₁ L₁ K₁ α₀ η v₁ :=
  auxI_congr_on (Set.Icc α₀ ξ) huv (fun h ↦ uIcc_sub_Icc h) η hη
theorem chi1_congr {a : ℝ} {N₁ L₁ : ℝ → ℝ} {α₀ ξ : ℝ} {u₁ v₁ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Icc α₀ ξ, u₁ x = v₁ x) {η : ℝ} (hη : η ∈ Set.Icc α₀ ξ) :
    chi1 a N₁ L₁ α₀ u₁ η = chi1 a N₁ L₁ α₀ v₁ η :=
  chi1_congr_on (Set.Icc α₀ ξ) huv (fun h ↦ uIcc_sub_Icc h) η hη
theorem phi1_congr {a k : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ ξ : ℝ} {u₁ v₁ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Icc α₀ ξ, u₁ x = v₁ x) {η : ℝ} (hη : η ∈ Set.Icc α₀ ξ) :
    phi1 a k N₁ L₁ K₁ α₀ u₁ η = phi1 a k N₁ L₁ K₁ α₀ v₁ η :=
  phi1_congr_on (Set.Icc α₀ ξ) huv (fun h ↦ uIcc_sub_Icc h) η hη
theorem integE2_congr {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ v₂ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Ici ξ, u₂ x = v₂ x) {η : ℝ} (hη : η ∈ Set.Ici ξ) :
    integE2 a N₂ L₂ ξ u₂ η = integE2 a N₂ L₂ ξ v₂ η :=
  integE1_congr_on (Set.Ici ξ) huv (fun h ↦ uIcc_sub_Ici h) η hη
theorem chi2_congr {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ v₂ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Ici ξ, u₂ x = v₂ x) {η : ℝ} (hη : η ∈ Set.Ici ξ) :
    chi2 a N₂ L₂ ξ u₂ η = chi2 a N₂ L₂ ξ v₂ η :=
  chi1_congr_on (Set.Ici ξ) huv (fun h ↦ uIcc_sub_Ici h) η hη
theorem phi2_congr {a k : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ : ℝ} {u₂ v₂ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Ici ξ, u₂ x = v₂ x) {η : ℝ} (hη : η ∈ Set.Ici ξ) :
    phi2 a k N₂ L₂ K₂ ξ u₂ η = phi2 a k N₂ L₂ K₂ ξ v₂ η :=
  phi1_congr_on (Set.Ici ξ) huv (fun h ↦ uIcc_sub_Ici h) η hη
theorem chi1_nonneg {a : ℝ} {N₁ L₁ : ℝ → ℝ} {α₀ η : ℝ} {u₁ : ℝ → ℝ}
    (hαη : α₀ ≤ η) (hL₁ : ∀ v ∈ Set.Icc α₀ η, 0 ≤ L₁ (u₁ v)) : 0 ≤ chi1 a N₁ L₁ α₀ u₁ η :=
  intervalIntegral.integral_nonneg hαη fun v hv ↦
    div_nonneg (integE1_pos a N₁ L₁ α₀ u₁ v).le (mul_nonneg (sq_nonneg v) (hL₁ v hv))
theorem chi2_nonneg {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ η : ℝ} {u₂ : ℝ → ℝ}
    (hξη : ξ ≤ η) (hL₂ : ∀ v ∈ Set.Icc ξ η, 0 ≤ L₂ (u₂ v)) : 0 ≤ chi2 a N₂ L₂ ξ u₂ η :=
  chi1_nonneg hξη hL₂

theorem phi1_nonneg {a k : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ η : ℝ} {u₁ : ℝ → ℝ}
    (hαη : α₀ ≤ η) (hL₁ : ∀ v ∈ Set.Icc α₀ η, 0 ≤ L₁ (u₁ v))
    (hK₁ : ∀ s ∈ Set.Icc α₀ η, 0 ≤ K₁ (u₁ s)) : 0 ≤ phi1 a k N₁ L₁ K₁ α₀ u₁ η := by
  rw [phi1_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hαη fun v hv ↦ ?_)
  exact mul_nonneg (div_nonneg (integE1_pos _ _ _ _ _ _).le (mul_nonneg (sq_nonneg v) (hL₁ v hv)))
    (intervalIntegral.integral_nonneg hv.1 fun s hs ↦ div_nonneg (hK₁ s ⟨hs.1, hs.2.trans hv.2⟩)
      (mul_nonneg (sq_nonneg s) (integE1_pos _ _ _ _ _ _).le))

theorem phi2_nonneg {a k : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ η : ℝ} {u₂ : ℝ → ℝ}
    (hξη : ξ ≤ η) (hL₂ : ∀ v ∈ Set.Icc ξ η, 0 ≤ L₂ (u₂ v))
    (hK₂ : ∀ s ∈ Set.Icc ξ η, 0 ≤ K₂ (u₂ s)) : 0 ≤ phi2 a k N₂ L₂ K₂ ξ u₂ η :=
  phi1_nonneg hξη hL₂ hK₂

/-- Monotonicity of `chi1` on `[α₀, η₂]`. -/
theorem chi1_mono {a : ℝ} {N₁ L₁ : ℝ → ℝ} {α₀ η₁ η₂ : ℝ} {u₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (h₁ : α₀ ≤ η₁) (h₂ : η₁ ≤ η₂) (hu₁ : ContinuousOn u₁ (Set.Icc α₀ η₂))
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hL₁ : ∀ x, 0 < L₁ x) :
    chi1 a N₁ L₁ α₀ u₁ η₁ ≤ chi1 a N₁ L₁ α₀ u₁ η₂ := by
  let uExt := extIcc (h₁.trans h₂) u₁
  have hf := continuousOn_chi1_int a hα₀ (continuous_extIcc (h₁.trans h₂) hu₁) hcN₁ hcL₁ hL₁
  have hi1 := intervalIntegrable_uIcc_Ioi hα₀ (hα₀.trans_le h₁) hf
  have hi2 := intervalIntegrable_uIcc_Ioi (hα₀.trans_le h₁) (hα₀.trans_le (h₁.trans h₂)) hf
  rw [chi1_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem (h₁.trans h₂) hx).symm)
      ⟨h₁, h₂⟩,
    chi1_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem (h₁.trans h₂) hx).symm)
      ⟨h₁.trans h₂, le_rfl⟩,
    chi1_def, chi1_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h₂ fun v _ ↦
    div_nonneg (integE1_pos _ _ _ _ _ _).le (mul_nonneg (sq_nonneg v) (hL₁ _).le))

/-- Monotonicity of `phi1` on `[α₀, η₂]`. -/
theorem phi1_mono {a k : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ η₁ η₂ : ℝ} {u₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (h₁ : α₀ ≤ η₁) (h₂ : η₁ ≤ η₂) (hu₁ : ContinuousOn u₁ (Set.Icc α₀ η₂))
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hL₁ : ∀ x, 0 < L₁ x) (hK₁ : ∀ x, 0 ≤ K₁ x) :
    phi1 a k N₁ L₁ K₁ α₀ u₁ η₁ ≤ phi1 a k N₁ L₁ K₁ α₀ u₁ η₂ := by
  let uExt := extIcc (h₁.trans h₂) u₁
  have hf := continuousOn_phi1_int a hα₀ (continuous_extIcc (h₁.trans h₂) hu₁) hcN₁ hcL₁ hcK₁ hL₁
  have hi1 := intervalIntegrable_uIcc_Ioi hα₀ (hα₀.trans_le h₁) hf
  have hi2 := intervalIntegrable_uIcc_Ioi (hα₀.trans_le h₁) (hα₀.trans_le (h₁.trans h₂)) hf
  simp only [auxI_def] at hi1 hi2
  rw [phi1_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem (h₁.trans h₂) hx).symm)
      ⟨h₁, h₂⟩,
    phi1_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem (h₁.trans h₂) hx).symm)
      ⟨h₁.trans h₂, le_rfl⟩,
    phi1_def, phi1_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, mul_add]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg h₂
    fun v hv ↦ mul_nonneg (div_nonneg (integE1_pos _ _ _ _ _ _).le
      (mul_nonneg (sq_nonneg v) (hL₁ _).le)) (intervalIntegral.integral_nonneg (h₁.trans hv.1)
      fun s _ ↦ div_nonneg (hK₁ _) (mul_nonneg (sq_nonneg s) (integE1_pos _ _ _ _ _ _).le))))

/-- Monotonicity of `chi2` on `[ξ, ∞)`. -/
theorem chi2_mono {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ η₁ η₂ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (h₁ : ξ ≤ η₁) (h₂ : η₁ ≤ η₂) (hu₂ : ContinuousOn u₂ (Set.Ici ξ))
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hL₂ : ∀ x, 0 < L₂ x) :
    chi2 a N₂ L₂ ξ u₂ η₁ ≤ chi2 a N₂ L₂ ξ u₂ η₂ :=
  chi1_mono hξ h₁ h₂ (hu₂.mono Set.Icc_subset_Ici_self) hcN₂ hcL₂ hL₂

/-- Monotonicity of `phi2` on `[ξ, ∞)`. -/
theorem phi2_mono {a k : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ η₁ η₂ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (h₁ : ξ ≤ η₁) (h₂ : η₁ ≤ η₂) (hu₂ : ContinuousOn u₂ (Set.Ici ξ))
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂)
    (hL₂ : ∀ x, 0 < L₂ x) (hK₂ : ∀ x, 0 ≤ K₂ x) :
    phi2 a k N₂ L₂ K₂ ξ u₂ η₁ ≤ phi2 a k N₂ L₂ K₂ ξ u₂ η₂ :=
  phi1_mono hξ h₁ h₂ (hu₂.mono Set.Icc_subset_Ici_self) hcN₂ hcL₂ hcK₂ hL₂ hK₂

private lemma inv_sq_integral_eq {ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ ≤ η) :
    ∫ v in ξ..η, (v ^ 2)⁻¹ = 1 / ξ - 1 / η := by
  have hd : ∀ x ∈ Set.uIcc ξ η, HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) (x ^ 2)⁻¹ x := by
    intro x hx; rw [Set.uIcc_of_le hξη] at hx
    convert (hasDerivAt_inv (lt_of_lt_of_le hξ hx.1).ne').neg using 1; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume ξ η := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hξη]
    exact (continuousOn_pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (lt_of_lt_of_le hξ hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

private lemma integrableOn_Ioi_of_inv_sq_bound {ξ C : ℝ} {f : ℝ → ℝ}
    (hξ : 0 < ξ) (hC : 0 ≤ C) (hf : ContinuousOn f (Set.Ioi 0))
    (hbound : ∀ v ∈ Set.Ici ξ, 0 ≤ f v ∧ f v ≤ C * (v ^ 2)⁻¹) : IntegrableOn f (Set.Ioi ξ) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C / ξ) ξ ?_ tendsto_id ?_
  · intro η; by_cases hξη : ξ ≤ η
    · exact (intervalIntegrable_uIcc_Ioi hξ (hξ.trans_le hξη) hf).1
    · simp only [id_eq]; rw [Set.Ioc_eq_empty_of_le (not_le.mp hξη).le]; exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop ξ] with η hξη
    have hi := intervalIntegrable_uIcc_Ioi hξ (hξ.trans_le hξη) hf
    have hib : IntervalIntegrable (fun v : ℝ ↦ C * (v ^ 2)⁻¹) volume ξ η := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul _; rw [Set.uIcc_of_le hξη]
      exact (continuousOn_pow 2).inv₀ fun v hv ↦ pow_ne_zero 2 (lt_of_lt_of_le hξ hv.1).ne'
    have hle := intervalIntegral.integral_mono_on hξη hi.norm hib fun v hv ↦ by
      rw [Real.norm_of_nonneg (hbound v hv.1).1]; exact (hbound v hv.1).2
    calc ∫ v in ξ..η, ‖f v‖ ≤ ∫ v in ξ..η, C * (v ^ 2)⁻¹ := hle
      _ = C * (1 / ξ - 1 / η) := by
          rw [intervalIntegral.integral_const_mul, inv_sq_integral_eq hξ hξη]
      _ ≤ C * (1 / ξ) := mul_le_mul_of_nonneg_left
          (sub_le_self _ (div_nonneg zero_le_one (hξ.trans_le hξη).le)) hC
      _ = C / ξ := by ring

private lemma integE2_le_one {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ η : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hξη : ξ ≤ η) (hN₂ : ∀ x, 0 ≤ N₂ x) (hL₂ : ∀ x, 0 < L₂ x) :
    integE2 a N₂ L₂ ξ u₂ η ≤ 1 := by
  rw [integE2_def, Real.exp_le_one_iff]
  have hint : 0 ≤ ∫ v in ξ..η, v * (N₂ (u₂ v) / L₂ (u₂ v)) :=
    intervalIntegral.integral_nonneg hξη fun v hv ↦
      mul_nonneg (hξ.le.trans hv.1) (div_nonneg (hN₂ _) (hL₂ _).le)
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [sq_nonneg a]) hint

private lemma integE2_div_le_one {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ s v : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hξs : ξ ≤ s) (hsv : s ≤ v) (hu₂ : ContinuousOn u₂ (Set.Ici ξ))
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hN₂ : ∀ x, 0 ≤ N₂ x) (hL₂ : ∀ x, 0 < L₂ x) :
    integE2 a N₂ L₂ ξ u₂ v / integE2 a N₂ L₂ ξ u₂ s ≤ 1 := by
  let uExt := extIci ξ u₂; have hc_uExt := continuous_extIci hu₂
  have hf : ContinuousOn (fun τ ↦ τ * (N₂ (uExt τ) / L₂ (uExt τ))) (Set.Ioi 0) :=
    continuousOn_id.mul ((hcN₂.comp hc_uExt).continuousOn.div (hcL₂.comp hc_uExt).continuousOn
      fun _ _ ↦ (hL₂ _).ne')
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_uIcc_Ioi hξ (hξ.trans_le hξs) hf)
    (intervalIntegrable_uIcc_Ioi (hξ.trans_le hξs) (hξ.trans_le (hξs.trans hsv)) hf)
  rw [integE2_congr (u₂ := u₂) (v₂ := uExt) (fun x hx ↦ (extIci_of_mem hx).symm) (hξs.trans hsv),
    integE2_congr (u₂ := u₂) (v₂ := uExt) (fun x hx ↦ (extIci_of_mem hx).symm) hξs,
    integE2_def, integE2_def, ← Real.exp_sub, Real.exp_le_one_iff]
  rw [show -2 * a ^ 2 * (∫ τ in ξ..v, τ * (N₂ (uExt τ) / L₂ (uExt τ))) -
      -2 * a ^ 2 * (∫ τ in ξ..s, τ * (N₂ (uExt τ) / L₂ (uExt τ))) =
      -2 * a ^ 2 * (∫ τ in s..v, τ * (N₂ (uExt τ) / L₂ (uExt τ))) by rw [← hsplit]; ring]
  have hint : 0 ≤ ∫ τ in s..v, τ * (N₂ (uExt τ) / L₂ (uExt τ)) :=
    intervalIntegral.integral_nonneg hsv fun τ hτ ↦
      mul_nonneg ((hξ.le.trans hξs).trans hτ.1) (div_nonneg (hN₂ _) (hL₂ _).le)
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [sq_nonneg a]) hint

private lemma integrableOn_chi2_of_bounds {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    IntegrableOn (fun v ↦ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v))) (Set.Ioi ξ) := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  let uExt := extIci ξ u₂
  have hf := continuousOn_chi1_int a hξ (continuous_extIci hu₂) hcN₂ hcL₂ hLpos
  refine (integrableOn_Ioi_of_inv_sq_bound (C := 1 / L_m) hξ (by positivity) hf
    fun v hv ↦ ?_).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  · have hv0 : 0 < v ^ 2 := sq_pos_of_pos (hξ.trans_le hv)
    refine ⟨div_nonneg (integE2_pos _ _ _ _ _ _).le (mul_nonneg hv0.le (hLpos _).le), ?_⟩
    calc integE1 a N₂ L₂ ξ uExt v / (v ^ 2 * L₂ (uExt v))
        ≤ 1 / (v ^ 2 * L_m) := div_le_div₀ zero_le_one (integE2_le_one hξ hv hN₂ hLpos)
          (mul_pos hv0 hLm) (mul_le_mul_of_nonneg_left (hL₂ _) hv0.le)
      _ = 1 / L_m * (v ^ 2)⁻¹ := by ring
  · have hv' : v ∈ Set.Ici ξ := hv.le
    have hE := integE2_congr (u₂ := uExt) (v₂ := u₂) (fun x hx ↦ extIci_of_mem hx) hv'
      (a := a) (N₂ := N₂) (L₂ := L₂)
    change integE2 a N₂ L₂ ξ uExt v / (v ^ 2 * L₂ (uExt v)) = _
    rw [hE, show uExt v = u₂ v from extIci_of_mem hv']

/-- Convergence of `chi2` to `chi2Inf` as `η → ∞`. -/
theorem tendsto_chi2_atTop {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    Filter.Tendsto (chi2 a N₂ L₂ ξ u₂) Filter.atTop (𝓝 (chi2Inf a N₂ L₂ ξ u₂)) :=
  intervalIntegral_tendsto_integral_Ioi ξ
    (integrableOn_chi2_of_bounds hξ hLm hL₂ hN₂ hu₂ hcN₂ hcL₂ (a := a)) tendsto_id

/-- Strict positivity of `chi2Inf`. -/
theorem chi2Inf_pos {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    0 < chi2Inf a N₂ L₂ ξ u₂ := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  let uExt := extIci ξ u₂
  have hf_cont := (continuousOn_chi1_int a hξ (continuous_extIci hu₂) hcN₂ hcL₂ hLpos).mono
    (fun v (hv : v ∈ Set.Icc ξ (ξ + 1)) ↦ hξ.trans_le hv.1)
  have hpos_int : 0 < chi2 a N₂ L₂ ξ u₂ (ξ + 1) := by
    rw [chi2_congr (u₂ := u₂) (v₂ := uExt) (fun x hx ↦ (extIci_of_mem hx).symm)
      (by simp : ξ + 1 ∈ Set.Ici ξ), chi2_def]
    refine intervalIntegral.integral_pos (by linarith only) hf_cont (fun v _ ↦
      div_nonneg (integE2_pos _ _ _ _ _ _).le (mul_nonneg (sq_nonneg v) (hLpos _).le))
      ⟨ξ, ⟨le_rfl, by linarith only⟩,
        div_pos (integE2_pos _ _ _ _ _ _) (mul_pos (sq_pos_of_pos hξ) (hLpos _))⟩
  refine lt_of_lt_of_le hpos_int (ge_of_tendsto
    (tendsto_chi2_atTop hξ hLm hL₂ hN₂ hu₂ hcN₂ hcL₂ (a := a)) ?_)
  filter_upwards [eventually_ge_atTop (ξ + 1)] with η hη
  exact chi2_mono hξ (by linarith only) hη hu₂ hcN₂ hcL₂ hLpos

private lemma integrableOn_phi2_of_bounds {a K_M L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ : ℝ}
    {u₂ : ℝ → ℝ} (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hu₂ : ContinuousOn u₂ (Set.Ici ξ))
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) :
    IntegrableOn (fun v ↦ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) *
      ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s)) (Set.Ioi ξ) := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
  let uExt := extIci ξ u₂; have hc_uExt := continuous_extIci hu₂
  have hcE := continuousOn_integE1_cont a hξ hc_uExt hcN₂ hcL₂ hLpos
  have hf := continuousOn_phi1_int a hξ hc_uExt hcN₂ hcL₂ hcK₂ hLpos
  refine (integrableOn_Ioi_of_inv_sq_bound (C := K_M / (L_m * ξ)) hξ (by positivity) hf
    fun v hv ↦ ?_).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  · have hv_in : 0 ≤ auxI a N₂ L₂ K₂ ξ v uExt := intervalIntegral.integral_nonneg hv fun s _ ↦
      div_nonneg (hK₂ _).1 (mul_nonneg (sq_nonneg s) (integE2_pos _ _ _ _ _ _).le)
    refine ⟨mul_nonneg (div_nonneg (integE2_pos _ _ _ _ _ _).le
      (mul_nonneg (sq_nonneg v) (hLpos _).le)) hv_in, ?_⟩
    have hinner_eq : integE1 a N₂ L₂ ξ uExt v * auxI a N₂ L₂ K₂ ξ v uExt =
        ∫ s in ξ..v, (K₂ (uExt s) * (integE2 a N₂ L₂ ξ uExt v / integE2 a N₂ L₂ ξ uExt s)) *
          (s ^ 2)⁻¹ := by
      rw [auxI_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hEs0 : integE2 a N₂ L₂ ξ uExt s ≠ 0 := (integE2_pos _ _ _ _ _ _).ne'
      change integE2 a N₂ L₂ ξ uExt v * (K₂ (uExt s) / (s ^ 2 * integE2 a N₂ L₂ ξ uExt s)) = _
      field_simp [hEs0]
    have hint_s : IntervalIntegrable
        (fun s ↦ (K₂ (uExt s) * (integE2 a N₂ L₂ ξ uExt v / integE2 a N₂ L₂ ξ uExt s)) *
          (s ^ 2)⁻¹) volume ξ v := by
      have hcE' : ContinuousOn (integE1 a N₂ L₂ ξ uExt) (Set.Icc ξ v) :=
        hcE.mono fun s hs ↦ hξ.trans_le hs.1
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hv]
      exact ((hcK₂.comp hc_uExt).continuousOn.mul (continuousOn_const.div hcE'
        fun _ _ ↦ (integE2_pos _ _ _ _ _ _).ne')).mul
        ((continuousOn_pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hξ.trans_le hs.1).ne')
    have hint_sb : IntervalIntegrable (fun s : ℝ ↦ K_M * (s ^ 2)⁻¹) volume ξ v := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul _; rw [Set.uIcc_of_le hv]
      exact (continuousOn_pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hξ.trans_le hs.1).ne'
    have h1 : ∫ s in ξ..v, (K₂ (uExt s) * (integE2 a N₂ L₂ ξ uExt v / integE2 a N₂ L₂ ξ uExt s)) *
          (s ^ 2)⁻¹ ≤ ∫ s in ξ..v, K_M * (s ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hv hint_s hint_sb fun s hs ↦ ?_
      have hEs := integE2_div_le_one hξ hs.1 hs.2 hu₂ hcN₂ hcL₂ hN₂ hLpos (a := a)
      rw [integE2_congr (u₂ := u₂) (v₂ := uExt) (fun x hx ↦ (extIci_of_mem hx).symm) hv,
        integE2_congr (u₂ := u₂) (v₂ := uExt) (fun x hx ↦ (extIci_of_mem hx).symm) hs.1] at hEs
      exact mul_le_mul_of_nonneg_right
        (le_trans (mul_le_of_le_one_right (hK₂ _).1 hEs) (hK₂ _).2) (inv_nonneg.mpr (sq_nonneg s))
    have h2 : ∫ s in ξ..v, K_M * (s ^ 2)⁻¹ ≤ K_M / ξ := by
      rw [intervalIntegral.integral_const_mul, inv_sq_integral_eq hξ hv]
      calc K_M * (1 / ξ - 1 / v) ≤ K_M * (1 / ξ) := mul_le_mul_of_nonneg_left
            (sub_le_self _ (div_nonneg zero_le_one (hξ.trans_le hv).le)) hKM
        _ = K_M / ξ := by ring
    have hinner_le : integE1 a N₂ L₂ ξ uExt v * auxI a N₂ L₂ K₂ ξ v uExt ≤ K_M / ξ := by
      rw [hinner_eq]; exact h1.trans h2
    have hv0 : 0 < v ^ 2 := sq_pos_of_pos (hξ.trans_le hv)
    calc integE1 a N₂ L₂ ξ uExt v / (v ^ 2 * L₂ (uExt v)) * auxI a N₂ L₂ K₂ ξ v uExt
        = (integE1 a N₂ L₂ ξ uExt v * auxI a N₂ L₂ K₂ ξ v uExt) / (v ^ 2 * L₂ (uExt v)) := by ring
      _ ≤ (K_M / ξ) / (v ^ 2 * L_m) := div_le_div₀ (by positivity) hinner_le
          (mul_pos hv0 hLm) (mul_le_mul_of_nonneg_left (hL₂ _) hv0.le)
      _ = K_M / (L_m * ξ) * (v ^ 2)⁻¹ := by ring
  · have hv' : v ∈ Set.Ici ξ := hv.le
    have hE := integE2_congr (u₂ := uExt) (v₂ := u₂) (fun x hx ↦ extIci_of_mem (u := u₂) hx) hv'
      (a := a) (N₂ := N₂) (L₂ := L₂)
    have hI := auxI_congr_on (Set.Ici ξ) (fun x hx ↦ extIci_of_mem (u := u₂) hx)
      (fun h ↦ uIcc_sub_Ici h) v hv' (a := a) (N := N₂) (L := L₂) (K := K₂)
    change integE2 a N₂ L₂ ξ uExt v / (v ^ 2 * L₂ (uExt v)) * auxI a N₂ L₂ K₂ ξ v uExt = _
    rw [hE, show uExt v = u₂ v from extIci_of_mem hv', hI, auxI_def]; rfl

/-- Convergence of `phi2` to `phi2Inf` as `η → ∞`. -/
theorem tendsto_phi2_atTop {a k K_M L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hu₂ : ContinuousOn u₂ (Set.Ici ξ))
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) :
    Filter.Tendsto (phi2 a k N₂ L₂ K₂ ξ u₂) Filter.atTop (𝓝 (phi2Inf a k N₂ L₂ K₂ ξ u₂)) := by
  have hint := integrableOn_phi2_of_bounds hξ hLm hL₂ hN₂ hK₂ hu₂ hcN₂ hcL₂ hcK₂ (a := a)
  have ht := (intervalIntegral_tendsto_integral_Ioi ξ hint tendsto_id).const_mul
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2))
  change Filter.Tendsto (fun η ↦ phi2 a k N₂ L₂ K₂ ξ u₂ η) Filter.atTop
    (𝓝 (phi2Inf a k N₂ L₂ K₂ ξ u₂))
  simpa only [phi2_def, phi2Inf_def, id_eq] using ht

/-- Nonnegativity of `phi2Inf`. -/
theorem phi2Inf_nonneg {a k K_M L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hu₂ : ContinuousOn u₂ (Set.Ici ξ))
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) :
    0 ≤ phi2Inf a k N₂ L₂ K₂ ξ u₂ := by
  refine ge_of_tendsto (tendsto_phi2_atTop hξ hLm hL₂ hN₂ hK₂ hu₂ hcN₂ hcL₂ hcK₂ (a := a)
    (k := k)) ?_
  filter_upwards [eventually_ge_atTop ξ] with η hξη
  exact phi2_nonneg hξη (fun v _ ↦ (hLm.trans_le (hL₂ _)).le) (fun s _ ↦ (hK₂ _).1)

/-- Derivative of `auxI a N₁ L₁ K₁ α₀ · u₁` on `Set.Icc α₀ ξ`. -/
theorem hasDerivWithinAt_auxI {a : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ ξ η : ℝ} {u₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hαξ : α₀ < ξ) (hη : η ∈ Set.Icc α₀ ξ)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁ : ∀ x, 0 < L₁ x) :
    HasDerivWithinAt (fun τ ↦ auxI a N₁ L₁ K₁ α₀ τ u₁)
      (K₁ (u₁ η) / (η ^ 2 * integE1 a N₁ L₁ α₀ u₁ η)) (Set.Icc α₀ ξ) η := by
  let uExt := extIcc hαξ.le u₁
  have hd := hasDerivAt_auxI_cont a hα₀ (hα₀.trans_le hη.1) (continuous_extIcc hαξ.le hu₁)
    hcN₁ hcL₁ hcK₁ hL₁
  have hd' := hd.hasDerivWithinAt.congr
    (fun τ hτ ↦ auxI_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem hαξ.le hx).symm) hτ)
    (auxI_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem hαξ.le hx).symm) hη)
  rwa [extIcc_of_mem hαξ.le hη,
    integE1_congr (u₁ := uExt) (v₁ := u₁) (fun x hx ↦ extIcc_of_mem hαξ.le hx) hη] at hd'

/-- Interior derivative of `auxI a N₁ L₁ K₁ α₀ · u₁` on `Set.Ioo α₀ ξ`. -/
theorem hasDerivAt_auxI {a : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ ξ η : ℝ} {u₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hαξ : α₀ < ξ) (hη : η ∈ Set.Ioo α₀ ξ)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁ : ∀ x, 0 < L₁ x) :
    HasDerivAt (fun τ ↦ auxI a N₁ L₁ K₁ α₀ τ u₁)
      (K₁ (u₁ η) / (η ^ 2 * integE1 a N₁ L₁ α₀ u₁ η)) η :=
  (hasDerivWithinAt_auxI hα₀ hαξ (Set.Ioo_subset_Icc_self hη) hu₁ hcN₁ hcL₁ hcK₁
    hL₁).hasDerivAt (Icc_mem_nhds hη.1 hη.2)

/-- Derivative of `phi1 a k N₁ L₁ K₁ α₀ u₁` on `Set.Icc α₀ ξ`. -/
theorem hasDerivWithinAt_phi1 {a k : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ ξ η : ℝ} {u₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hαξ : α₀ < ξ) (hη : η ∈ Set.Icc α₀ ξ)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁ : ∀ x, 0 < L₁ x) :
    HasDerivWithinAt (phi1 a k N₁ L₁ K₁ α₀ u₁)
      (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
        (integE1 a N₁ L₁ α₀ u₁ η / (η ^ 2 * L₁ (u₁ η)) * auxI a N₁ L₁ K₁ α₀ η u₁))
      (Set.Icc α₀ ξ) η := by
  let uExt := extIcc hαξ.le u₁
  have hd := hasDerivAt_phi1_cont a k hα₀ (hα₀.trans_le hη.1) (continuous_extIcc hαξ.le hu₁)
    hcN₁ hcL₁ hcK₁ hL₁
  have hd' := hd.hasDerivWithinAt.congr
    (fun τ hτ ↦ phi1_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem hαξ.le hx).symm) hτ)
    (phi1_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem hαξ.le hx).symm) hη)
  rwa [extIcc_of_mem hαξ.le hη,
    integE1_congr (u₁ := uExt) (v₁ := u₁) (fun x hx ↦ extIcc_of_mem hαξ.le hx) hη,
    auxI_congr (u₁ := uExt) (v₁ := u₁) (fun x hx ↦ extIcc_of_mem hαξ.le hx) hη] at hd'

/-- Interior derivative of `phi1 a k N₁ L₁ K₁ α₀ u₁` on `Set.Ioo α₀ ξ`. -/
theorem hasDerivAt_phi1 {a k : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ ξ η : ℝ} {u₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hαξ : α₀ < ξ) (hη : η ∈ Set.Ioo α₀ ξ)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁ : ∀ x, 0 < L₁ x) :
    HasDerivAt (phi1 a k N₁ L₁ K₁ α₀ u₁)
      (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
        (integE1 a N₁ L₁ α₀ u₁ η / (η ^ 2 * L₁ (u₁ η)) * auxI a N₁ L₁ K₁ α₀ η u₁)) η :=
  (hasDerivWithinAt_phi1 hα₀ hαξ (Set.Ioo_subset_Icc_self hη) hu₁ hcN₁ hcL₁ hcK₁
    hL₁).hasDerivAt (Icc_mem_nhds hη.1 hη.2)

/-- Expresses `phi1 ... η₂ - phi1 ... η₁` as a single integral over `η₁..η₂`. -/
theorem phi1_sub_eq_integral {a k : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} {α₀ η₁ η₂ : ℝ} {u₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (h₁ : α₀ ≤ η₁) (h₂ : η₁ ≤ η₂)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ η₂)) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁ : ∀ x, 0 < L₁ x) :
    phi1 a k N₁ L₁ K₁ α₀ u₁ η₂ - phi1 a k N₁ L₁ K₁ α₀ u₁ η₁ =
      k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
        ∫ v in η₁..η₂, integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v)) *
          auxI a N₁ L₁ K₁ α₀ v u₁ := by
  let uExt := extIcc (h₁.trans h₂) u₁
  have hf := continuousOn_phi1_int a hα₀ (continuous_extIcc (h₁.trans h₂) hu₁) hcN₁ hcL₁ hcK₁ hL₁
  have hi1 := intervalIntegrable_uIcc_Ioi hα₀ (hα₀.trans_le h₁) hf
  have hi2 := intervalIntegrable_uIcc_Ioi (hα₀.trans_le h₁) (hα₀.trans_le (h₁.trans h₂)) hf
  simp only [auxI_def] at hi1 hi2
  rw [phi1_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem (h₁.trans h₂) hx).symm)
      ⟨h₁.trans h₂, le_rfl⟩,
    phi1_congr (u₁ := u₁) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem (h₁.trans h₂) hx).symm) ⟨h₁, h₂⟩,
    phi1_def, phi1_def, ← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    add_sub_cancel_left]
  congr 1; refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le h₂] at hv; have hv' : v ∈ Set.Icc α₀ η₂ := ⟨h₁.trans hv.1, hv.2⟩
  rw [extIcc_of_mem (h₁.trans h₂) hv',
    integE1_congr (u₁ := uExt) (v₁ := u₁) (fun x hx ↦ extIcc_of_mem (h₁.trans h₂) hx) hv']
  congr 1; simpa [auxI_def] using
    auxI_congr (u₁ := uExt) (v₁ := u₁) (fun x hx ↦ extIcc_of_mem (h₁.trans h₂) hx) hv'
      (a := a) (N₁ := N₁) (L₁ := L₁) (K₁ := K₁)

/-! ### Differential and integral systems -/

/-- Predicate asserting that `(u₁, u₂)` solves the two-phase similarity ODE boundary value problem
on `[α₀, ξ]` and `[ξ, ∞)` with moving-interface Stefan condition at `ξ`. -/
def IsSimilarityODESolution (a k Pstar M : ℝ) (N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ)
    (α₀ ξ : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  α₀ < ξ ∧ ContinuousOn u₁ (Set.Icc α₀ ξ) ∧
  (∀ η ∈ Set.Icc α₀ ξ, HasDerivWithinAt u₁ (derivWithin u₁ (Set.Icc α₀ ξ) η) (Set.Icc α₀ ξ) η) ∧
  ContinuousOn (fun η ↦ L₁ (u₁ η) * η ^ 2 * derivWithin u₁ (Set.Icc α₀ ξ) η) (Set.Icc α₀ ξ) ∧
  (∀ η ∈ Set.Ioo α₀ ξ, DifferentiableAt ℝ (fun τ ↦ L₁ (u₁ τ) * τ ^ 2 * deriv u₁ τ) η ∧
    deriv (fun τ ↦ L₁ (u₁ τ) * τ ^ 2 * deriv u₁ τ) η +
      2 * a ^ 2 * η ^ 3 * N₁ (u₁ η) * deriv u₁ η +
      k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * η ^ 2) * K₁ (u₁ η) = 0) ∧
  L₁ (u₁ α₀) * derivWithin u₁ (Set.Icc α₀ ξ) α₀ = -Pstar ∧ u₁ ξ = 0 ∧
  ContinuousOn u₂ (Set.Ici ξ) ∧
  (∀ η ∈ Set.Ici ξ, HasDerivWithinAt u₂ (derivWithin u₂ (Set.Ici ξ) η) (Set.Ici ξ) η) ∧
  ContinuousOn (fun η ↦ L₂ (u₂ η) * η ^ 2 * derivWithin u₂ (Set.Ici ξ) η) (Set.Ici ξ) ∧
  (∀ η ∈ Set.Ioi ξ, DifferentiableAt ℝ (fun τ ↦ L₂ (u₂ τ) * τ ^ 2 * deriv u₂ τ) η ∧
    deriv (fun τ ↦ L₂ (u₂ τ) * τ ^ 2 * deriv u₂ τ) η +
      2 * a ^ 2 * η ^ 3 * N₂ (u₂ η) * deriv u₂ η +
      k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * η ^ 2) * K₂ (u₂ η) = 0) ∧
  u₂ ξ = 0 ∧ Filter.Tendsto u₂ Filter.atTop (𝓝 (-1)) ∧
  L₁ (u₁ ξ) * derivWithin u₁ (Set.Icc α₀ ξ) ξ = L₂ (u₂ ξ) * derivWithin u₂ (Set.Ici ξ) ξ - M * ξ

/-- Predicate asserting that `(u₁, u₂)` solves the coupled two-phase integral system on `[α₀, ξ]`
and `[ξ, ∞)` together with the algebraic free-boundary equation for `ξ`. -/
noncomputable def IsIntegralSystemSolution (a k Pstar M : ℝ) (N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ)
    (α₀ ξ : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  α₀ < ξ ∧ ContinuousOn u₁ (Set.Icc α₀ ξ) ∧ ContinuousOn u₂ (Set.Ici ξ) ∧
  Filter.Tendsto u₂ Filter.atTop (𝓝 (-1)) ∧
  (∀ η ∈ Set.Icc α₀ ξ,
    u₁ η = α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ u₁ ξ - chi1 a N₁ L₁ α₀ u₁ η) +
      (phi1 a k N₁ L₁ K₁ α₀ u₁ ξ - phi1 a k N₁ L₁ K₁ α₀ u₁ η)) ∧
  (∀ η ∈ Set.Ici ξ,
    u₂ η = (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) *
        (chi2 a N₂ L₂ ξ u₂ η / chi2Inf a N₂ L₂ ξ u₂) - phi2 a k N₂ L₂ K₂ ξ u₂ η) ∧
  (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ +
    fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ = M * ξ ^ 3

private lemma ode_phase_to_integral {a k : ℝ} {N L K : ℝ → ℝ} {x₀ b₀ : ℝ}
    {s : Set ℝ} {u : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hxb : x₀ ≤ b₀) (hs_nhds : ∀ τ ∈ Set.Ioo x₀ b₀, s ∈ 𝓝 τ)
    (hcN : Continuous N) (hcL : Continuous L) (hcK : Continuous K) (hLpos : ∀ y, 0 < L y)
    (hcu : ContinuousOn u (Set.Icc x₀ b₀))
    (hdu : ∀ τ ∈ Set.Icc x₀ b₀, HasDerivWithinAt u (derivWithin u s τ) s τ)
    (hcν : ContinuousOn (fun τ ↦ L (u τ) * τ ^ 2 * derivWithin u s τ) (Set.Icc x₀ b₀))
    (hODE : ∀ τ ∈ Set.Ioo x₀ b₀, DifferentiableAt ℝ (fun z ↦ L (u z) * z ^ 2 * deriv u z) τ ∧
      deriv (fun z ↦ L (u z) * z ^ 2 * deriv u z) τ + 2 * a ^ 2 * τ ^ 3 * N (u τ) * deriv u τ +
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * τ ^ 2) * K (u τ) = 0) :
    let ν₀ := L (u x₀) * x₀ ^ 2 * derivWithin u s x₀
    L (u b₀) * b₀ ^ 2 * derivWithin u s b₀ =
      integE1 a N L x₀ u b₀ * (ν₀ - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N L K x₀ b₀ u) ∧
    u b₀ - u x₀ = ν₀ * chi1 a N L x₀ u b₀ - phi1 a k N L K x₀ u b₀ := by
  intro ν₀; let uExt := extIcc hxb u; have hc_uExt := continuous_extIcc hxb hcu
  have hE_eq : ∀ τ ∈ Set.Icc x₀ b₀, integE1 a N L x₀ u τ = integE1 a N L x₀ uExt τ :=
    fun τ hτ ↦ integE1_congr (u₁ := u) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem hxb hx).symm) hτ
  have hcE_ext : ContinuousOn (integE1 a N L x₀ uExt) (Set.Icc x₀ b₀) :=
    (continuousOn_integE1_cont a hx₀ hc_uExt hcN hcL hLpos).mono fun _ hτ ↦ hx₀.trans_le hτ.1
  have hcE : ContinuousOn (integE1 a N L x₀ u) (Set.Icc x₀ b₀) :=
    hcE_ext.congr fun τ hτ ↦ hE_eq τ hτ
  let ν : ℝ → ℝ := fun τ ↦ L (u τ) * τ ^ 2 * derivWithin u s τ
  let g : ℝ → ℝ := fun τ ↦ ν τ / integE1 a N L x₀ u τ
  have hcg : ContinuousOn g (Set.Icc x₀ b₀) := hcν.div hcE fun _ _ ↦ (integE1_pos _ _ _ _ _ _).ne'
  have hdg : ∀ τ ∈ Set.Ioo x₀ b₀, HasDerivAt g (-(k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) *
      (K (u τ) / (τ ^ 2 * integE1 a N L x₀ u τ))) τ := by
    intro τ hτ; have hτ_cc : τ ∈ Set.Icc x₀ b₀ := Set.Ioo_subset_Icc_self hτ
    have hs_mem : s ∈ 𝓝 τ := hs_nhds τ hτ
    have hdu_eq : derivWithin u s τ = deriv u τ := ((hdu τ hτ_cc).hasDerivAt hs_mem).deriv.symm
    have hν_eq : ν =ᶠ[𝓝 τ] fun z ↦ L (u z) * z ^ 2 * deriv u z := by
      rcases mem_nhds_iff.mp hs_mem with ⟨t, hts, ht_open, hτt⟩
      filter_upwards [ht_open.mem_nhds hτt] with z hz
      simp only [ν]; rw [derivWithin_of_mem_nhds (mem_of_superset (ht_open.mem_nhds hz) hts)]
    have hdν := (hODE τ hτ).1.hasDerivAt.congr_of_eventuallyEq hν_eq
    have hdE : HasDerivAt (integE1 a N L x₀ u)
        (-2 * a ^ 2 * τ * (N (u τ) / L (u τ)) * integE1 a N L x₀ u τ) τ := by
      have hdE' := (hasDerivAt_integE1_cont a hx₀ (hx₀.trans hτ.1) hc_uExt hcN hcL
        hLpos).congr_of_eventuallyEq (eventually_of_mem (Icc_mem_nhds hτ.1 hτ.2) hE_eq)
      rwa [extIcc_of_mem hxb hτ_cc, ← hE_eq τ hτ_cc] at hdE'
    convert hdν.div hdE (integE1_pos a N L x₀ u τ).ne' using 1
    have hE0 := (integE1_pos a N L x₀ u τ).ne'; have hL0 := (hLpos (u τ)).ne'
    have hτ0 := (hx₀.trans hτ.1).ne'; have hpi0 := Real.pi_ne_zero
    simp only [ν]; rw [hdu_eq]
    have hν_d : deriv (fun z ↦ L (u z) * z ^ 2 * deriv u z) τ =
        -(2 * a ^ 2 * τ ^ 3 * N (u τ) * deriv u τ) -
          k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * τ ^ 2) * K (u τ) := by linarith only [(hODE τ hτ).2]
    rw [hν_d]; field_simp [hE0, hL0, hτ0, hpi0]; ring
  have hint_g : IntervalIntegrable (fun τ ↦ -(k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) *
      (K (u τ) / (τ ^ 2 * integE1 a N L x₀ u τ))) volume x₀ b₀ := by
    have hc_sub : ContinuousOn (fun τ ↦ K (uExt τ) / (τ ^ 2 * integE1 a N L x₀ uExt τ))
        (Set.Icc x₀ b₀) :=
      (continuousOn_auxI_int a hx₀ hc_uExt hcN hcL hcK hLpos).mono fun _ hτ ↦ hx₀.trans_le hτ.1
    refine ((hc_sub.const_mul (-(k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)))).congr
      fun τ hτ ↦ ?_).intervalIntegrable_of_Icc hxb
    rw [show uExt τ = u τ from extIcc_of_mem hxb hτ, ← hE_eq τ hτ]
  have hftc_g : ∀ η ∈ Set.Icc x₀ b₀, L (u η) * η ^ 2 * derivWithin u s η = integE1 a N L x₀ u η *
      (ν₀ - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N L K x₀ η u) := by
    intro η hη
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη.1
      (hcg.mono (Set.Icc_subset_Icc_right hη.2)) (fun τ hτ ↦ hdg τ ⟨hτ.1, hτ.2.trans_le hη.2⟩)
      (hint_g.mono_set (by
        rw [Set.uIcc_of_le hη.1, Set.uIcc_of_le hxb]; exact Set.Icc_subset_Icc_right hη.2))
    rw [intervalIntegral.integral_const_mul, neg_mul] at h_eq
    have hg0 : g x₀ = ν₀ := by simp [g, ν, ν₀, integE1_self]
    have hgη : ν η / integE1 a N L x₀ u η =
        ν₀ - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N L K x₀ η u := by
      rw [auxI_def]; change g η = _; linarith only [h_eq, hg0]
    rw [div_eq_iff (integE1_pos a N L x₀ u η).ne'] at hgη; simpa [ν, mul_comm] using hgη
  refine ⟨hftc_g b₀ ⟨hxb, le_rfl⟩, ?_⟩
  have hdu_int : ∀ τ ∈ Set.Ioo x₀ b₀, HasDerivAt u
      (ν₀ * (integE1 a N L x₀ u τ / (τ ^ 2 * L (u τ))) - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
        (integE1 a N L x₀ u τ / (τ ^ 2 * L (u τ)) * auxI a N L K x₀ τ u)) τ := by
    intro τ hτ; have hτ_cc : τ ∈ Set.Icc x₀ b₀ := Set.Ioo_subset_Icc_self hτ
    convert (hdu τ hτ_cc).hasDerivAt (hs_nhds τ hτ) using 1
    have hL0 := (hLpos (u τ)).ne'; have hτ0' := (hx₀.trans hτ.1).ne'
    have h1 := hftc_g τ hτ_cc
    have h2 : derivWithin u s τ = (L (u τ) * τ ^ 2 * derivWithin u s τ) / (L (u τ) * τ ^ 2) := by
      field_simp [hL0, hτ0']
    rw [h2, h1]; field_simp [hL0, hτ0']
  have hc_div_ext : ContinuousOn (fun τ ↦ integE1 a N L x₀ uExt τ / (τ ^ 2 * L (uExt τ)))
      (Set.Icc x₀ b₀) :=
    (continuousOn_chi1_int a hx₀ hc_uExt hcN hcL hLpos).mono fun _ hτ ↦ hx₀.trans_le hτ.1
  have hc_div : ContinuousOn (fun τ ↦ integE1 a N L x₀ u τ / (τ ^ 2 * L (u τ)))
      (Set.Icc x₀ b₀) :=
    hc_div_ext.congr fun τ hτ ↦ by
      dsimp only; rw [show uExt τ = u τ from extIcc_of_mem hxb hτ, ← hE_eq τ hτ]
  have hcI_ext : ContinuousOn (fun τ ↦ auxI a N L K x₀ τ uExt) (Set.Icc x₀ b₀) := fun _ hτ ↦
    (hasDerivAt_auxI_cont a hx₀ (hx₀.trans_le hτ.1) hc_uExt hcN hcL
      hcK hLpos).continuousAt.continuousWithinAt
  have hcI : ContinuousOn (fun τ ↦ auxI a N L K x₀ τ u) (Set.Icc x₀ b₀) :=
    hcI_ext.congr fun τ hτ ↦
      auxI_congr (u₁ := u) (v₁ := uExt) (fun x hx ↦ (extIcc_of_mem hxb hx).symm) hτ
  have hi1 := (hc_div.const_mul ν₀).intervalIntegrable_of_Icc (μ := volume) hxb
  have hi2 : IntervalIntegrable (fun τ ↦ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      (integE1 a N L x₀ u τ / (τ ^ 2 * L (u τ)) * auxI a N L K x₀ τ u)) volume x₀ b₀ :=
    ((hc_div.mul hcI).const_mul _).intervalIntegrable_of_Icc (μ := volume) hxb
  have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxb hcu hdu_int (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← chi1_def] at hftc_u
  have hphi : k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      ∫ τ in x₀..b₀, integE1 a N L x₀ u τ / (τ ^ 2 * L (u τ)) * auxI a N L K x₀ τ u =
      phi1 a k N L K x₀ u b₀ := by simp [phi1_def, auxI_def]
  linarith only [hftc_u, hphi]

private lemma integral_phase_to_ode {a k : ℝ} {N L K : ℝ → ℝ} {x₀ u₀ c₀ : ℝ}
    {s : Set ℝ} {u uExt : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hs_ge : ∀ η ∈ s, x₀ ≤ η)
    (hs_sub : ∀ {η}, η ∈ s → Set.uIcc x₀ η ⊆ s) (hs_uniq : UniqueDiffOn ℝ s)
    (hc_uExt : Continuous uExt) (huExt : ∀ x ∈ s, uExt x = u x)
    (hcN : Continuous N) (hcL : Continuous L) (hcK : Continuous K) (hLpos : ∀ y, 0 < L y)
    (hu_eq : ∀ η ∈ s, u η = u₀ + c₀ * chi1 a N L x₀ u η - phi1 a k N L K x₀ u η) :
    (∀ η ∈ s, HasDerivWithinAt u (derivWithin u s η) s η) ∧
    (∀ η ∈ s, L (u η) * η ^ 2 * derivWithin u s η =
      (c₀ - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N L K x₀ η u) *
        integE1 a N L x₀ u η) ∧
    ContinuousOn (fun η ↦ L (u η) * η ^ 2 * derivWithin u s η) s ∧
    (∀ η ∈ interior s, DifferentiableAt ℝ (fun τ ↦ L (u τ) * τ ^ 2 * deriv u τ) η ∧
      deriv (fun τ ↦ L (u τ) * τ ^ 2 * deriv u τ) η + 2 * a ^ 2 * η ^ 3 * N (u η) * deriv u η +
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * η ^ 2) * K (u η) = 0) := by
  let d : ℝ → ℝ := fun η ↦ (c₀ - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N L K x₀ η u) *
    integE1 a N L x₀ u η / (η ^ 2 * L (u η))
  have hd_uExt : ∀ η ∈ s, HasDerivWithinAt u (d η) s η := by
    intro η hη; have hη0 : 0 < η := hx₀.trans_le (hs_ge η hη)
    have h2 := (((hasDerivAt_chi1_cont a hx₀ hη0 hc_uExt hcN hcL hLpos).const_mul c₀).const_add
      u₀).sub (hasDerivAt_phi1_cont a k hx₀ hη0 hc_uExt hcN hcL hcK hLpos)
    have hcongr : (fun τ ↦ u₀ + c₀ * chi1 a N L x₀ uExt τ - phi1 a k N L K x₀ uExt τ) =ᶠ[𝓝[s] η]
        u := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [chi1_congr_on s huExt hs_sub τ hτ, phi1_congr_on s huExt hs_sub τ hτ, ← hu_eq τ hτ]
    have h3 := h2.hasDerivWithinAt.congr_of_eventuallyEq hcongr.symm (by
      change u η = u₀ + c₀ * chi1 a N L x₀ uExt η - phi1 a k N L K x₀ uExt η
      rw [chi1_congr_on s huExt hs_sub η hη, phi1_congr_on s huExt hs_sub η hη, ← hu_eq η hη])
    convert h3 using 1
    rw [huExt η hη, integE1_congr_on s huExt hs_sub η hη, auxI_congr_on s huExt hs_sub η hη]
    simp only [d]; ring
  have hdw : ∀ η ∈ s, derivWithin u s η = d η :=
    fun η hη ↦ (hd_uExt η hη).derivWithin (hs_uniq η hη)
  have hflux : ∀ η ∈ s, L (u η) * η ^ 2 * derivWithin u s η =
      (c₀ - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N L K x₀ η u) *
        integE1 a N L x₀ u η := by
    intro η hη; rw [hdw η hη]
    have hL0 := (hLpos (u η)).ne'; have hη0' := (hx₀.trans_le (hs_ge η hη)).ne'
    simp only [d]; field_simp [hL0, hη0']
  have hcont_flux : ContinuousOn (fun η ↦ L (u η) * η ^ 2 * derivWithin u s η) s := by
    have hI : ContinuousOn (fun η ↦ auxI a N L K x₀ η uExt) (Set.Ioi 0) := fun _ hη ↦
      (hasDerivAt_auxI_cont a hx₀ hη hc_uExt hcN hcL hcK hLpos).continuousAt.continuousWithinAt
    have hRHS := ((continuousOn_const (c := c₀)).sub
      ((continuousOn_const (c := k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2))).mul hI)).mul
      (continuousOn_integE1_cont a hx₀ hc_uExt hcN hcL hLpos)
    refine (hRHS.mono fun η hη ↦ hx₀.trans_le (hs_ge η hη)).congr fun η hη ↦ ?_
    change L (u η) * η ^ 2 * derivWithin u s η =
      (c₀ - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N L K x₀ η uExt) *
        integE1 a N L x₀ uExt η
    rw [hflux η hη, auxI_congr_on s huExt hs_sub η hη, integE1_congr_on s huExt hs_sub η hη]
  refine ⟨fun η hη ↦ (hdw η hη).symm ▸ hd_uExt η hη, hflux, hcont_flux, fun η hη ↦ ?_⟩
  have hηs : η ∈ s := interior_subset hη; have hs_mem : s ∈ 𝓝 η := mem_interior_iff_mem_nhds.mp hη
  have hη0 : 0 < η := hx₀.trans_le (hs_ge η hηs)
  let νExt : ℝ → ℝ := fun τ ↦
    (c₀ - k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * auxI a N L K x₀ τ uExt) * integE1 a N L x₀ uExt τ
  have hdνExt := (((hasDerivAt_auxI_cont a hx₀ hη0 hc_uExt hcN hcL hcK hLpos).const_mul
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2))).const_sub c₀).mul
    (hasDerivAt_integE1_cont a hx₀ hη0 hc_uExt hcN hcL hLpos)
  have heq : (fun τ ↦ L (u τ) * τ ^ 2 * deriv u τ) =ᶠ[𝓝 η] νExt := by
    filter_upwards [isOpen_interior.mem_nhds hη] with τ hτ
    have hτs : τ ∈ s := interior_subset hτ; dsimp only [νExt]
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hτ), hflux τ hτs,
      auxI_congr_on s huExt hs_sub τ hτs, integE1_congr_on s huExt hs_sub τ hτs]
  have hdν := hdνExt.congr_of_eventuallyEq heq
  refine ⟨hdν.differentiableAt, ?_⟩
  have hdu_eq : deriv u η = d η := by rw [← derivWithin_of_mem_nhds hs_mem, hdw η hηs]
  rw [hdν.deriv, hdu_eq, huExt η hηs,
    auxI_congr_on s huExt hs_sub η hηs, integE1_congr_on s huExt hs_sub η hηs]
  have hE0 := (integE1_pos a N L x₀ u η).ne'; have hL0 := (hLpos (u η)).ne'
  have hη0' := hη0.ne'; have hpi0 := Real.pi_ne_zero; simp only [d]
  field_simp [hE0, hL0, hη0', hpi0]; ring

/-- Equivalence between `IsIntegralSystemSolution` and `IsSimilarityODESolution`. -/
theorem isIntegralSystemSolution_iff_isSimilarityODESolution
    {a k Pstar M L_m K_M : ℝ} {N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ} {α₀ ξ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hL₁ : ∀ x, L_m ≤ L₁ x) (hL₂ : ∀ x, L_m ≤ L₂ x)
    (hN₂ : ∀ x, 0 ≤ N₂ x) (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hcN₁ : Continuous N₁) (hcN₂ : Continuous N₂) (hcL₁ : Continuous L₁) (hcL₂ : Continuous L₂)
    (hcK₁ : Continuous K₁) (hcK₂ : Continuous K₂) :
    IsIntegralSystemSolution a k Pstar M N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ ↔
      IsSimilarityODESolution a k Pstar M N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ := by
  have hL₁pos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hL₂pos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  constructor
  · rintro ⟨hαξ, hcu₁, hcu₂, hu₂_top, hu₁_eq, hu₂_eq, halg⟩; have hξ : 0 < ξ := hα₀.trans hαξ
    have hp1 := integral_phase_to_ode (a := a) (k := k) (N := N₁) (L := L₁) (K := K₁)
      (x₀ := α₀) (u₀ := α₀ ^ 2 * Pstar * chi1 a N₁ L₁ α₀ u₁ ξ + phi1 a k N₁ L₁ K₁ α₀ u₁ ξ)
      (c₀ := -(α₀ ^ 2 * Pstar)) (s := Set.Icc α₀ ξ) (u := u₁) (uExt := extIcc hαξ.le u₁)
      hα₀ (fun _ hη ↦ hη.1) (fun h ↦ uIcc_sub_Icc h) (uniqueDiffOn_Icc hαξ)
      (continuous_extIcc hαξ.le hcu₁) (fun _ hx ↦ extIcc_of_mem hαξ.le hx)
      hcN₁ hcL₁ hcK₁ hL₁pos fun η hη ↦ by rw [hu₁_eq η hη]; ring
    let c₂ : ℝ := (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂
    have hp2 := integral_phase_to_ode (a := a) (k := k) (N := N₂) (L := L₂) (K := K₂)
      (x₀ := ξ) (u₀ := 0) (c₀ := c₂) (s := Set.Ici ξ) (u := u₂) (uExt := extIci ξ u₂)
      hξ (fun _ hη ↦ hη) (fun h ↦ uIcc_sub_Ici h) (uniqueDiffOn_Ici ξ)
      (continuous_extIci hcu₂) (fun _ hx ↦ extIci_of_mem hx)
      hcN₂ hcL₂ hcK₂ hL₂pos fun η hη ↦ by
        have hchi : chi1 a N₂ L₂ ξ u₂ η = chi2 a N₂ L₂ ξ u₂ η := rfl
        have hphi : phi1 a k N₂ L₂ K₂ ξ u₂ η = phi2 a k N₂ L₂ K₂ ξ u₂ η := rfl
        rw [hchi, hphi, hu₂_eq η hη]; dsimp only [c₂]; ring
    refine ⟨hαξ, hcu₁, hp1.1, hp1.2.2.1, ?_, ?_, ?_, hcu₂, hp2.1, hp2.2.2.1, ?_, ?_, hu₂_top, ?_⟩
    · simpa [interior_Icc] using hp1.2.2.2
    · have h0 := hp1.2.1 α₀ ⟨le_rfl, hαξ.le⟩
      simp only [auxI_self, mul_zero, sub_zero, integE1_self, mul_one] at h0
      exact mul_right_cancel₀ (pow_ne_zero 2 hα₀.ne')
        (by linarith only [h0] : L₁ (u₁ α₀) * derivWithin u₁ (Set.Icc α₀ ξ) α₀ * α₀ ^ 2 =
          -Pstar * α₀ ^ 2)
    · rw [hu₁_eq ξ ⟨hαξ.le, le_rfl⟩]; ring
    · simpa [interior_Ici] using hp2.2.2.2
    · rw [hu₂_eq ξ Set.self_mem_Ici, chi2_self, phi2_self]; ring
    · have h1 := hp1.2.1 ξ ⟨hαξ.le, le_rfl⟩; have h2 := hp2.2.1 ξ Set.self_mem_Ici
      simp only [auxI_self, mul_zero, sub_zero, integE1_self, mul_one] at h2
      have h1' : L₁ (u₁ ξ) * ξ ^ 2 * derivWithin u₁ (Set.Icc α₀ ξ) ξ =
          -(fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ) := by
        rw [h1, fluxQ_def]; ring
      have hmul : L₁ (u₁ ξ) * derivWithin u₁ (Set.Icc α₀ ξ) ξ * ξ ^ 2 =
          (L₂ (u₂ ξ) * derivWithin u₂ (Set.Ici ξ) ξ - M * ξ) * ξ ^ 2 := by
        have hlhs : L₁ (u₁ ξ) * derivWithin u₁ (Set.Icc α₀ ξ) ξ * ξ ^ 2 =
            -(fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ) := by
          linarith only [h1']
        have hrhs : (L₂ (u₂ ξ) * derivWithin u₂ (Set.Ici ξ) ξ - M * ξ) * ξ ^ 2 =
            c₂ - M * ξ ^ 3 := by
          have : L₂ (u₂ ξ) * derivWithin u₂ (Set.Ici ξ) ξ * ξ ^ 2 = c₂ := by linarith only [h2]
          linarith only [this]
        rw [hlhs, hrhs]; linarith only [halg]
      exact mul_right_cancel₀ (pow_ne_zero 2 hξ.ne') hmul
  · rintro ⟨hαξ, hcu₁, hdu₁, hcν₁, hODE₁, hbc_alpha, hbc_u1, hcu₂, hdu₂, hcν₂, hODE₂, hbc_u2,
        hu₂_top, hbc_couple⟩
    have hξ : 0 < ξ := hα₀.trans hαξ
    have hphase1 : ∀ η ∈ Set.Icc α₀ ξ,
        (L₁ (u₁ η) * η ^ 2 * derivWithin u₁ (Set.Icc α₀ ξ) η =
          -fluxQ a k Pstar N₁ L₁ K₁ α₀ η u₁ * integE1 a N₁ L₁ α₀ u₁ η) ∧
        (u₁ η - u₁ α₀ = -(α₀ ^ 2 * Pstar) * chi1 a N₁ L₁ α₀ u₁ η -
          phi1 a k N₁ L₁ K₁ α₀ u₁ η) := by
      intro η hη
      have hp := ode_phase_to_integral (s := Set.Icc α₀ ξ) hα₀ hη.1
        (fun _ (hτ : _ ∈ Set.Ioo α₀ η) ↦ Icc_mem_nhds hτ.1 (hτ.2.trans_le hη.2))
        hcN₁ hcL₁ hcK₁ hL₁pos (hcu₁.mono (Set.Icc_subset_Icc_right hη.2))
        (fun τ (hτ : τ ∈ Set.Icc α₀ η) ↦ hdu₁ τ ⟨hτ.1, hτ.2.trans hη.2⟩)
        (hcν₁.mono (Set.Icc_subset_Icc_right hη.2))
        (fun τ (hτ : τ ∈ Set.Ioo α₀ η) ↦ hODE₁ τ ⟨hτ.1, hτ.2.trans_le hη.2⟩)
      have hν₀ : L₁ (u₁ α₀) * α₀ ^ 2 * derivWithin u₁ (Set.Icc α₀ ξ) α₀ = -(α₀ ^ 2 * Pstar) := by
        linarith only [congr_arg (· * α₀ ^ 2) hbc_alpha]
      rw [hν₀] at hp; refine ⟨?_, hp.2⟩; rw [hp.1, fluxQ_def]; ring
    have hu₁_eq : ∀ η ∈ Set.Icc α₀ ξ,
        u₁ η = α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ u₁ ξ - chi1 a N₁ L₁ α₀ u₁ η) +
          (phi1 a k N₁ L₁ K₁ α₀ u₁ ξ - phi1 a k N₁ L₁ K₁ α₀ u₁ η) := by
      intro η hη; have h1 := (hphase1 η hη).2; have h2 := (hphase1 ξ ⟨hαξ.le, le_rfl⟩).2
      rw [hbc_u1] at h2; linarith only [h1, h2]
    have hphase2 : ∀ η ∈ Set.Ici ξ,
        u₂ η = (L₂ (u₂ ξ) * ξ ^ 2 * derivWithin u₂ (Set.Ici ξ) ξ) * chi2 a N₂ L₂ ξ u₂ η -
          phi2 a k N₂ L₂ K₂ ξ u₂ η := by
      intro η hη
      have hp := ode_phase_to_integral (s := Set.Ici ξ) hξ hη
        (fun _ (hτ : _ ∈ Set.Ioo ξ η) ↦ Ici_mem_nhds hτ.1)
        hcN₂ hcL₂ hcK₂ hL₂pos (hcu₂.mono Set.Icc_subset_Ici_self)
        (fun τ (hτ : τ ∈ Set.Icc ξ η) ↦ hdu₂ τ hτ.1) (hcν₂.mono Set.Icc_subset_Ici_self)
        (fun τ (hτ : τ ∈ Set.Ioo ξ η) ↦ hODE₂ τ hτ.1)
      have hchi : chi1 a N₂ L₂ ξ u₂ η = chi2 a N₂ L₂ ξ u₂ η := rfl
      have hphi : phi1 a k N₂ L₂ K₂ ξ u₂ η = phi2 a k N₂ L₂ K₂ ξ u₂ η := rfl
      have h2 := hp.2; rw [hchi, hphi] at h2; linarith only [h2, hbc_u2]
    have hchi_pos := chi2Inf_pos hξ hLm hL₂ hN₂ hcu₂ hcN₂ hcL₂ (a := a)
    let ν₂ξ : ℝ := L₂ (u₂ ξ) * ξ ^ 2 * derivWithin u₂ (Set.Ici ξ) ξ
    have hlim := ((tendsto_chi2_atTop hξ hLm hL₂ hN₂ hcu₂ hcN₂ hcL₂ (a := a)).const_mul ν₂ξ).sub
      (tendsto_phi2_atTop hξ hLm hL₂ hN₂ hK₂ hcu₂ hcN₂ hcL₂ hcK₂ (a := a) (k := k))
    have hlim_eq : Filter.Tendsto (fun η ↦ ν₂ξ * chi2 a N₂ L₂ ξ u₂ η - phi2 a k N₂ L₂ K₂ ξ u₂ η)
        Filter.atTop (𝓝 (-1)) :=
      hu₂_top.congr' (eventually_ge_atTop ξ |>.mono fun η hη ↦ hphase2 η hη)
    have huniq := tendsto_nhds_unique hlim_eq hlim
    have hν₂ξ_eq : ν₂ξ = (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ := by
      rw [eq_div_iff hchi_pos.ne']; linarith only [huniq]
    refine ⟨hαξ, hcu₁, hcu₂, hu₂_top, hu₁_eq, fun η hη ↦ ?_, ?_⟩
    · rw [hphase2 η hη]; change ν₂ξ * _ - _ = _; rw [hν₂ξ_eq]; ring
    · have h1 := (hphase1 ξ ⟨hαξ.le, le_rfl⟩).1
      have hcouple := congr_arg (· * ξ ^ 2) hbc_couple
      have h3 : ν₂ξ = L₂ (u₂ ξ) * derivWithin u₂ (Set.Ici ξ) ξ * ξ ^ 2 := by
        dsimp only [ν₂ξ]; ring
      have h4 : L₁ (u₁ ξ) * derivWithin u₁ (Set.Icc α₀ ξ) ξ * ξ ^ 2 =
          -(fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ) := by linarith only [h1]
      rw [← hν₂ξ_eq]; linarith only [hcouple, h3, h4]

/-- Predicate asserting that `(θ₁, θ₂, α, β)` solves the full three-phase moving-boundary
Joule-heated Stefan PDE problem for `t > 0`. -/
noncomputable def IsStefanPDESolution (a θm θb θion lamB Lb γb P k lm γm : ℝ)
    (c₁ c₂ γ₁ γ₂ lam₁ lam₂ ρ₁ ρ₂ : ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < α t ∧ α t < β t) ∧
  (∀ t > 0, DifferentiableAt ℝ α t ∧
    -lamB * deriv (fun r ↦ θion - (θion - θb) * (r / α t)) (α t) + Lb * γb * deriv α t =
      P / (2 * a * √(Real.pi * t))) ∧
  (∀ t > 0, ∀ r ∈ Set.Ioo (α t) (β t),
    DifferentiableAt ℝ (fun s ↦ θ₁ r s) t ∧ DifferentiableAt ℝ (fun x ↦ θ₁ x t) r ∧
    DifferentiableAt ℝ (fun x ↦ lam₁ (θ₁ x t) * x ^ 2 * deriv (fun y ↦ θ₁ y t) x) r ∧
    c₁ (θ₁ r t) * γ₁ (θ₁ r t) * deriv (fun s ↦ θ₁ r s) t =
      (1 / r ^ 2) * deriv (fun x ↦ lam₁ (θ₁ x t) * x ^ 2 * deriv (fun y ↦ θ₁ y t) x) r +
        ρ₁ (θ₁ r t) * currentDensity k r t ^ 2) ∧
  (∀ t > 0, ∀ r ∈ Set.Ioi (β t),
    DifferentiableAt ℝ (fun s ↦ θ₂ r s) t ∧ DifferentiableAt ℝ (fun x ↦ θ₂ x t) r ∧
    DifferentiableAt ℝ (fun x ↦ lam₂ (θ₂ x t) * x ^ 2 * deriv (fun y ↦ θ₂ y t) x) r ∧
    c₂ (θ₂ r t) * γ₂ (θ₂ r t) * deriv (fun s ↦ θ₂ r s) t =
      (1 / r ^ 2) * deriv (fun x ↦ lam₂ (θ₂ x t) * x ^ 2 * deriv (fun y ↦ θ₂ y t) x) r +
        ρ₂ (θ₂ r t) * currentDensity k r t ^ 2) ∧
  (∀ t > 0,
    HasDerivWithinAt (fun x ↦ θ₁ x t)
      (derivWithin (fun x ↦ θ₁ x t) (Set.Icc (α t) (β t)) (α t)) (Set.Icc (α t) (β t)) (α t) ∧
    lam₁ (θ₁ (α t) t) * derivWithin (fun x ↦ θ₁ x t) (Set.Icc (α t) (β t)) (α t) =
      -(P * Real.exp (-((α t) ^ 2 / (4 * a ^ 2 * t))) / (2 * a * √(Real.pi * t)))) ∧
  (∀ t > 0, θ₁ (β t) t = θm ∧ θ₂ (β t) t = θm) ∧
  (∀ t > 0, DifferentiableAt ℝ β t ∧
    HasDerivWithinAt (fun x ↦ θ₁ x t)
      (derivWithin (fun x ↦ θ₁ x t) (Set.Icc (α t) (β t)) (β t)) (Set.Icc (α t) (β t)) (β t) ∧
    HasDerivWithinAt (fun x ↦ θ₂ x t)
      (derivWithin (fun x ↦ θ₂ x t) (Set.Ici (β t)) (β t)) (Set.Ici (β t)) (β t) ∧
    -lam₁ (θ₁ (β t) t) * derivWithin (fun x ↦ θ₁ x t) (Set.Icc (α t) (β t)) (β t) =
      -lam₂ (θ₂ (β t) t) * derivWithin (fun x ↦ θ₂ x t) (Set.Ici (β t)) (β t) +
        lm * γm * deriv β t) ∧
  (∀ t > 0, Filter.Tendsto (fun r ↦ θ₂ r t) Filter.atTop (𝓝 0)) ∧
  (∀ r > 0, Filter.Tendsto (fun t ↦ θ₂ r t) (𝓝[>] 0) (𝓝 0)) ∧ α 0 = 0 ∧ β 0 = 0

private lemma similarity_pde_transfer {a θm k t : ℝ} {c γ lam ρ u : ℝ → ℝ}
    {U R : Set ℝ} (ha : 0 < a) (ht : 0 < t) (hθm : θm ≠ 0) (hR_open : IsOpen R)
    (hR_pos : ∀ x ∈ R, 0 < x) (hmap : ∀ x ∈ R, x / (2 * a * √t) ∈ U)
    (hdu : ∀ η ∈ U, HasDerivAt u (deriv u η) η)
    (hODE : ∀ η ∈ U, DifferentiableAt ℝ (fun τ ↦ dimlessL lam θm (u τ) * τ ^ 2 * deriv u τ) η ∧
      deriv (fun τ ↦ dimlessL lam θm (u τ) * τ ^ 2 * deriv u τ) η +
        2 * a ^ 2 * η ^ 3 * dimlessN c γ θm (u η) * deriv u η +
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * η ^ 2) * dimlessK ρ θm (u η) = 0) :
    ∀ r ∈ R, let θ : ℝ → ℝ → ℝ := fun r s ↦ θm * u (r / (2 * a * √s)) + θm
      DifferentiableAt ℝ (fun s ↦ θ r s) t ∧ DifferentiableAt ℝ (fun x ↦ θ x t) r ∧
      DifferentiableAt ℝ (fun x ↦ lam (θ x t) * x ^ 2 * deriv (fun y ↦ θ y t) x) r ∧
      c (θ r t) * γ (θ r t) * deriv (fun s ↦ θ r s) t =
        (1 / r ^ 2) * deriv (fun x ↦ lam (θ x t) * x ^ 2 * deriv (fun y ↦ θ y t) x) r +
          ρ (θ r t) * currentDensity k r t ^ 2 := by
  intro r hr θ
  have hc0 : 0 < 2 * a * √t := by positivity
  have hη : r / (2 * a * √t) ∈ U := hmap r hr; have hr0 : 0 < r := hR_pos r hr
  have hd_denom : HasDerivAt (fun s : ℝ ↦ 2 * a * √s) (2 * a * (1 / (2 * √t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul (2 * a)
  have hd_eta_t : HasDerivAt (fun s : ℝ ↦ r / (2 * a * √s))
      (-(r * (2 * a * (1 / (2 * √t)))) / (2 * a * √t) ^ 2) t := by
    convert (hasDerivAt_const t r).fun_div hd_denom hc0.ne' using 1; ring
  have hd_t : HasDerivAt (fun s ↦ θ r s)
      (θm * (deriv u (r / (2 * a * √t)) * (-(r * (2 * a * (1 / (2 * √t)))) / (2 * a * √t) ^ 2)))
      t := by simpa [θ] using (((hdu _ hη).comp t hd_eta_t).const_mul θm).add_const θm
  have hd_x_all : ∀ x ∈ R, HasDerivAt (fun y ↦ θ y t)
      (θm * (deriv u (x / (2 * a * √t)) * (1 / (2 * a * √t)))) x := by
    intro x hx
    have hd_eta_x : HasDerivAt (fun y : ℝ ↦ y / (2 * a * √t)) (1 / (2 * a * √t)) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const (2 * a * √t)
    simpa [θ] using (((hdu _ (hmap x hx)).comp x hd_eta_x).const_mul θm).add_const θm
  have hflux_eq : (fun x ↦ lam (θ x t) * x ^ 2 * deriv (fun y ↦ θ y t) x) =ᶠ[𝓝 r]
      fun x ↦ (2 * a * θm * √t) *
        ((fun τ ↦ dimlessL lam θm (u τ) * τ ^ 2 * deriv u τ) (x / (2 * a * √t))) := by
    filter_upwards [hR_open.mem_nhds hr] with x hx
    rw [(hd_x_all x hx).deriv]; simp only [θ, dimlessL_def]
    rw [show θm * (u (x / (2 * a * √t)) + 1) = θm * u (x / (2 * a * √t)) + θm by ring]
    field_simp [hc0.ne']
  have hd_eta_r : HasDerivAt (fun x : ℝ ↦ x / (2 * a * √t)) (1 / (2 * a * √t)) r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const (2 * a * √t)
  have hd_flux := (((hODE _ hη).1.hasDerivAt.comp r hd_eta_r).const_mul
    (2 * a * θm * √t)).congr_of_eventuallyEq hflux_eq
  refine ⟨hd_t.differentiableAt, (hd_x_all r hr).differentiableAt, hd_flux.differentiableAt, ?_⟩
  rw [hd_t.deriv, hd_flux.deriv]
  have hode' : deriv (fun τ ↦ dimlessL lam θm (u τ) * τ ^ 2 * deriv u τ) (r / (2 * a * √t)) =
      -(2 * a ^ 2 * (r / (2 * a * √t)) ^ 3 * dimlessN c γ θm (u (r / (2 * a * √t))) *
          deriv u (r / (2 * a * √t))) -
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2 * (r / (2 * a * √t)) ^ 2) *
          dimlessK ρ θm (u (r / (2 * a * √t))) := by linarith only [(hODE _ hη).2]
  rw [hode']; simp only [θ, dimlessN_def, dimlessK_def, currentDensity_def]
  rw [show θm * (u (r / (2 * a * √t)) + 1) = θm * u (r / (2 * a * √t)) + θm by ring]
  have hsqrt_t : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'; have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hη_ne : r / (2 * a * √t) ≠ 0 := (div_pos hr0 hc0).ne'
  have hsqt : √t ^ 2 = t := Real.sq_sqrt ht.le
  rw [show (r / (2 * a * √t)) ^ 3 = r ^ 3 / (8 * a ^ 3 * √t * t) by
      rw [div_pow, mul_pow, mul_pow, show √t ^ 3 = √t ^ 2 * √t by ring, hsqt]; ring,
    show (r / (2 * a * √t)) ^ 2 = r ^ 2 / (4 * a ^ 2 * t) by
      rw [div_pow, mul_pow, mul_pow, hsqt]; ring]
  field_simp [ha.ne', hθm, hr0.ne', hsqrt_t, hpi0, hη_ne]
  rw [show √t ^ 3 = √t ^ 2 * √t by ring, hsqt]; ring

private lemma boundary_hasDerivWithinAt {a θm t η₀ : ℝ} {u : ℝ → ℝ} {S U : Set ℝ}
    (ha : 0 < a) (ht : 0 < t) (huniq : UniqueDiffWithinAt ℝ S (boilingBoundary a η₀ t))
    (hmap : Set.MapsTo (fun x ↦ x / (2 * a * √t)) S U)
    (hdu : HasDerivWithinAt u (derivWithin u U η₀) U η₀) :
    HasDerivWithinAt (fun x ↦ θm * u (x / (2 * a * √t)) + θm)
      (θm * (derivWithin u U η₀ * (1 / (2 * a * √t)))) S (boilingBoundary a η₀ t) ∧
    derivWithin (fun x ↦ θm * u (x / (2 * a * √t)) + θm) S (boilingBoundary a η₀ t) =
      θm * (derivWithin u U η₀ * (1 / (2 * a * √t))) := by
  have hc0 : 0 < 2 * a * √t := by positivity
  have hdiv : boilingBoundary a η₀ t / (2 * a * √t) = η₀ := by
    rw [boilingBoundary_def]; field_simp [hc0.ne']
  have hd_x0 : HasDerivAt (fun x : ℝ ↦ x / (2 * a * √t)) (1 / (2 * a * √t))
      (boilingBoundary a η₀ t) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id _).div_const (2 * a * √t)
  have hdu' : HasDerivWithinAt u (derivWithin u U η₀) U
      (boilingBoundary a η₀ t / (2 * a * √t)) := by rwa [hdiv]
  have hd := ((HasDerivWithinAt.comp (boilingBoundary a η₀ t) hdu'
    hd_x0.hasDerivWithinAt hmap).const_mul θm).add_const θm
  exact ⟨hd, hd.derivWithin huniq⟩

/-- Every similarity ODE solution lifts via the similarity variables to a solution of the
moving-boundary Stefan PDE problem (`IsStefanPDESolution`). -/
theorem isStefanPDESolution_of_isSimilarityODESolution
    {a θm θb θion lamB Lb γb P k lm γm ξ : ℝ}
    {c₁ c₂ γ₁ γ₂ lam₁ lam₂ ρ₁ ρ₂ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (ha : 0 < a) (hθm : θm ≠ 0) (hLb : 0 < Lb) (hγb : 0 < γb) (hlamB : 0 < lamB)
    (hθb : θb < θion) (hP : criticalPower a θb θion lamB Lb γb ≤ P)
    (hODE : IsSimilarityODESolution a k (pStar a θm θb θion lamB Lb γb P)
      (stefanM a θm lm γm) (dimlessN c₁ γ₁ θm) (dimlessN c₂ γ₂ θm)
      (dimlessL lam₁ θm) (dimlessL lam₂ θm) (dimlessK ρ₁ θm) (dimlessK ρ₂ θm)
      (alpha0 a θb θion lamB Lb γb P) ξ u₁ u₂) :
    IsStefanPDESolution a θm θb θion lamB Lb γb P k lm γm c₁ c₂ γ₁ γ₂ lam₁ lam₂ ρ₁ ρ₂
      (fun r t ↦ θm * u₁ (r / (2 * a * √t)) + θm)
      (fun r t ↦ θm * u₂ (r / (2 * a * √t)) + θm)
      (boilingBoundary a (alpha0 a θb θion lamB Lb γb P)) (boilingBoundary a ξ) := by
  rcases hODE with ⟨hαξ, _, hdu₁, _, hODE₁, hbc_alpha, hbc_u1, _, hdu₂, _, hODE₂, hbc_u2,
    hu₂_top, hbc_couple⟩
  let α₀ := alpha0 a θb θion lamB Lb γb P
  have hα₀ : 0 < α₀ := alpha0_pos ha hLb hγb hlamB hθb hP
  have hαβ : ∀ t > 0,
      0 < boilingBoundary a α₀ t ∧ boilingBoundary a α₀ t < boilingBoundary a ξ t :=
    fun t ht ↦ by
      have hsqt : 0 < √t := Real.sqrt_pos.mpr ht; rw [boilingBoundary_def, boilingBoundary_def]
      exact ⟨by positivity,
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hαξ (by positivity)) hsqt⟩
  have hd_u1_Ioo : ∀ η ∈ Set.Ioo α₀ ξ, HasDerivAt u₁ (deriv u₁ η) η := fun η hη ↦ by
    have hd := (hdu₁ η (Set.Ioo_subset_Icc_self hη)).hasDerivAt (Icc_mem_nhds hη.1 hη.2)
    exact hd.deriv ▸ hd
  have hd_u2_Ioi : ∀ η ∈ Set.Ioi ξ, HasDerivAt u₂ (deriv u₂ η) η := fun η hη ↦ by
    have hd := (hdu₂ η hη.le).hasDerivAt (Ici_mem_nhds hη); exact hd.deriv ▸ hd
  have hmul_b : ∀ s y : ℝ, 2 * a * y * √s = y * (2 * a * √s) := fun _ _ ↦ by ring
  have hmap_Icc : ∀ {t : ℝ}, 0 < t → Set.MapsTo (fun x ↦ x / (2 * a * √t))
      (Set.Icc (boilingBoundary a α₀ t) (boilingBoundary a ξ t)) (Set.Icc α₀ ξ) := by
    intro t ht x hx; have hc0 : 0 < 2 * a * √t := by positivity
    rw [boilingBoundary_def, boilingBoundary_def] at hx
    exact ⟨(le_div_iff₀ hc0).mpr (by linarith only [hx.1, hmul_b t α₀]),
      (div_le_iff₀ hc0).mpr (by linarith only [hx.2, hmul_b t ξ])⟩
  refine ⟨hαβ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, boilingBoundary_zero a α₀, boilingBoundary_zero a ξ⟩
  · intro t ht; refine ⟨((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * a * α₀)).differentiableAt, ?_⟩
    simpa [vaporTemp_def] using vaporTemp_solves_flux ha hLb hγb hlamB hθb hP ht
  · intro t ht r hr; have hc0 : 0 < 2 * a * √t := by positivity
    refine similarity_pde_transfer ha ht hθm isOpen_Ioo (fun _ hx ↦ (hαβ t ht).1.trans hx.1)
      (fun x hx ↦ ?_) hd_u1_Ioo hODE₁ r hr
    rw [boilingBoundary_def, boilingBoundary_def] at hx
    exact ⟨(lt_div_iff₀ hc0).mpr (by linarith only [hx.1, hmul_b t α₀]),
      (div_lt_iff₀ hc0).mpr (by linarith only [hx.2, hmul_b t ξ])⟩
  · intro t ht r hr; have hc0 : 0 < 2 * a * √t := by positivity
    refine similarity_pde_transfer ha ht hθm isOpen_Ioi
      (fun _ hx ↦ (hαβ t ht).1.trans ((hαβ t ht).2.trans hx)) (fun x hx ↦ ?_) hd_u2_Ioi hODE₂ r hr
    rw [boilingBoundary_def] at hx
    exact (lt_div_iff₀ hc0).mpr (by linarith only [Set.mem_Ioi.mp hx, hmul_b t ξ])
  · intro t ht; have hc0 : 0 < 2 * a * √t := by positivity
    have hb := boundary_hasDerivWithinAt (θm := θm) ha ht
      ((uniqueDiffOn_Icc (hαβ t ht).2) _ ⟨le_rfl, (hαβ t ht).2.le⟩) (hmap_Icc ht)
      (hdu₁ α₀ ⟨le_rfl, hαξ.le⟩)
    refine ⟨hb.2.symm ▸ hb.1, ?_⟩
    have hα_div : boilingBoundary a α₀ t / (2 * a * √t) = α₀ := by
      rw [boilingBoundary_def]; field_simp [hc0.ne']
    dsimp only; rw [hb.2, hα_div]
    have hlam_eq : lam₁ (θm * u₁ α₀ + θm) = dimlessL lam₁ θm (u₁ α₀) := by
      rw [dimlessL_def]; congr 1; ring
    rw [hlam_eq, show dimlessL lam₁ θm (u₁ α₀) * (θm * (derivWithin u₁ (Set.Icc α₀ ξ) α₀ *
        (1 / (2 * a * √t)))) = (dimlessL lam₁ θm (u₁ α₀) * derivWithin u₁ (Set.Icc α₀ ξ) α₀) *
        (θm / (2 * a * √t)) by ring, hbc_alpha, pStar_def, pStarOf_def, boilingBoundary_def,
      Real.sqrt_mul Real.pi_nonneg t]
    have hsqrt_t := (Real.sqrt_pos.mpr ht).ne'; have hpi0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqt : √t ^ 2 = t := Real.sq_sqrt ht.le
    rw [show (2 * a * α₀ * √t) ^ 2 / (4 * a ^ 2 * t) = α₀ ^ 2 by
      field_simp [ha.ne', ht.ne']; rw [hsqt]; ring]
    field_simp [ha.ne', hθm, hsqrt_t, hpi0]; ring
  · intro t ht; have hc0 : 0 < 2 * a * √t := by positivity
    have hβ_div : boilingBoundary a ξ t / (2 * a * √t) = ξ := by
      rw [boilingBoundary_def]; field_simp [hc0.ne']
    simp [hβ_div, hbc_u1, hbc_u2]
  · intro t ht; have hc0 : 0 < 2 * a * √t := by positivity
    have hd_β : HasDerivAt (boilingBoundary a ξ) (2 * a * ξ * (1 / (2 * √t))) t :=
      (Real.hasDerivAt_sqrt ht.ne').const_mul (2 * a * ξ)
    have hmap₂ : Set.MapsTo (fun x ↦ x / (2 * a * √t))
        (Set.Ici (boilingBoundary a ξ t)) (Set.Ici ξ) := by
      intro x hx; rw [boilingBoundary_def] at hx
      exact (le_div_iff₀ hc0).mpr (by linarith only [Set.mem_Ici.mp hx, hmul_b t ξ])
    have hb₁ := boundary_hasDerivWithinAt (θm := θm) ha ht
      ((uniqueDiffOn_Icc (hαβ t ht).2) _ ⟨(hαβ t ht).2.le, le_rfl⟩) (hmap_Icc ht)
      (hdu₁ ξ ⟨hαξ.le, le_rfl⟩)
    have hb₂ := boundary_hasDerivWithinAt (θm := θm) ha ht
      ((uniqueDiffOn_Ici _) _ Set.self_mem_Ici) hmap₂ (hdu₂ ξ Set.self_mem_Ici)
    refine ⟨hd_β.differentiableAt, hb₁.2.symm ▸ hb₁.1, hb₂.2.symm ▸ hb₂.1, ?_⟩
    have hβ_div : boilingBoundary a ξ t / (2 * a * √t) = ξ := by
      rw [boilingBoundary_def]; field_simp [hc0.ne']
    dsimp only; rw [hb₁.2, hb₂.2, hd_β.deriv, hβ_div]
    have hl1 : lam₁ (θm * u₁ ξ + θm) = dimlessL lam₁ θm (u₁ ξ) := by
      rw [dimlessL_def]; congr 1; ring
    have hl2 : lam₂ (θm * u₂ ξ + θm) = dimlessL lam₂ θm (u₂ ξ) := by
      rw [dimlessL_def]; congr 1; ring
    rw [hl1, hl2, show -dimlessL lam₁ θm (u₁ ξ) * (θm * (derivWithin u₁ (Set.Icc α₀ ξ) ξ *
        (1 / (2 * a * √t)))) = -(dimlessL lam₁ θm (u₁ ξ) * derivWithin u₁ (Set.Icc α₀ ξ) ξ) *
        (θm / (2 * a * √t)) by ring, hbc_couple, stefanM_def]
    have hsqrt_t := (Real.sqrt_pos.mpr ht).ne'
    field_simp [ha.ne', hθm, hsqrt_t]; ring
  · intro t ht; have hc0 : 0 < 2 * a * √t := by positivity
    have hlim_eta : Filter.Tendsto (fun r : ℝ ↦ r / (2 * a * √t)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b * (2 * a * √t), fun _ hr ↦ (le_div_iff₀ hc0).mpr hr⟩
    simpa [mul_neg, add_neg_cancel] using (hu₂_top.comp hlim_eta).const_mul θm |>.add_const θm
  · intro r hr
    have hlim0 : Filter.Tendsto (fun t : ℝ ↦ 2 * a * √t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (2 * a)
    have hlim_sqrt : Filter.Tendsto (fun t : ℝ ↦ 2 * a * √t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0
        (eventually_of_mem self_mem_nhdsWithin fun _ ht ↦
          mul_pos (mul_pos two_pos ha) (Real.sqrt_pos.mpr ht))
    have hlim_inv : Filter.Tendsto (fun t : ℝ ↦ r / (2 * a * √t)) (𝓝[>] 0) Filter.atTop :=
      (tendsto_const_nhds.pos_mul_atTop hr (tendsto_inv_nhdsGT_zero.comp hlim_sqrt)).congr
        fun t ↦ by simp; ring
    simpa [mul_neg, add_neg_cancel] using (hu₂_top.comp hlim_inv).const_mul θm |>.add_const θm

end StefanJoule
end Papers.arxiv_2311_03165
