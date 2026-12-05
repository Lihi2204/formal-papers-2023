module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Coccolo, Miguel A. F. Sanjuán,
   "Nonlinear delayed forcing drives a non-delayed Duffing oscillator", arXiv:2309.07512,
   https://arxiv.org/abs/2309.07512, DOI: https://doi.org/10.1016/j.cnsns.2023.107635. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07512.StabilityBifurcation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discrepancy Witnesses and Repaired Counterexamples

Formal disproofs and repaired counterparts on the intended Duffing parameters `(μ, α, γ) =
(0.01, -1, -0.5)` and driver equilibria `x₀ = ±√(3/2)` for three printed equation and
numerical discrepancies in the compiled TeX source (`Coccolo_Sanjuan_review_1.tex`, strictly
before `\end{document}`) of Mattia Coccolo and Miguel A. F. Sanjuán, *Nonlinear delayed forcing
drives a non-delayed Duffing oscillator* (`arXiv:2309.07512`, DOI `10.1016/j.cnsns.2023.107635`).
See `README.md` (`## Formalization Notes`) for the full mathematical discussion.

## Main declarations

* Printed potentials & disproofs: `Papers.arxiv_2309_07512.printedDriverPotential`,
  `Papers.arxiv_2309_07512.printedResponsePotential`,
  `Papers.arxiv_2309_07512.tendsto_printedDriverPotential_atBot`,
  `Papers.arxiv_2309_07512.tendsto_printedResponsePotential_atBot`,
  `Papers.arxiv_2309_07512.printedDriverPotential_paper_deriv_zero_iff`,
  `Papers.arxiv_2309_07512.printedResponsePotential_paper_deriv_zero_iff`.
* Printed characteristic equation & disproofs: `printedDriverLinearStiffness`,
  `Papers.arxiv_2309_07512.printedExpPosCharPoly`, `Papers.arxiv_2309_07512.printedDriverCharPoly`,
  `Papers.arxiv_2309_07512.printedDriverCrossBiquad`,
  `Papers.arxiv_2309_07512.printedDriverLinearStiffness_paper_eq`,
  `Papers.arxiv_2309_07512.printedDriverCrossBiquad_paper_ge`,
  `Papers.arxiv_2309_07512.printedExpPosCharPoly_purelyImag_iff`,
  `Papers.arxiv_2309_07512.printed_exp_pos_unstable_every_delay`,
  `Papers.arxiv_2309_07512.paperOmegaApprox_ne_zero_repairedCrossBiquad`.
* Critical delay formula & numerical disproofs:
  `Papers.arxiv_2309_07512.paperOmegaApprox_arccos_arg_lt_neg_one`,
  `Papers.arxiv_2309_07512.paperDriverArccosFormula_discrepancy`,
  `Papers.arxiv_2309_07512.paperTauApprox_strictly_subcritical`,
  `Papers.arxiv_2309_07512.exists_sourceErrata_witnesses`.

## Source correspondence

- Compiled TeX source (`Coccolo_Sanjuan_review_1.tex`, strictly before `\end{document}`):
  - `\label{eq:Pot}` (lines 71–74): `Papers.arxiv_2309_07512.printedDriverPotential`,
    `Papers.arxiv_2309_07512.printedResponsePotential`,
    `Papers.arxiv_2309_07512.printedDriverPotential_paper_deriv_zero_iff`,
    `Papers.arxiv_2309_07512.printedResponsePotential_paper_deriv_zero_iff`.
  - `\label{eq:char}`–`\label{eq:sqare}` and `ω = 2.0004` (lines 87–99):
    `printedDriverLinearStiffness`, `printedExpPosCharPoly`,
    `printedDriverCharPoly`, `printedDriverCrossBiquad`,
    `Papers.arxiv_2309_07512.printedDriverCrossBiquad_paper_ge`,
    `Papers.arxiv_2309_07512.printed_exp_pos_unstable_every_delay`,
    `Papers.arxiv_2309_07512.paperOmegaApprox_ne_zero_repairedCrossBiquad`.
  - `\label{eq:tau}` and `τ = 1.5505` (lines 99–103):
    `Papers.arxiv_2309_07512.paperOmegaApprox_arccos_arg_lt_neg_one`,
    `Papers.arxiv_2309_07512.paperDriverArccosFormula_discrepancy`,
    `Papers.arxiv_2309_07512.paperTauApprox_strictly_subcritical`.
-/

@[expose] public section

open Complex Filter ODE Real Set

namespace Papers.arxiv_2309_07512

/-! ### 1. Discrepancies in Printed Potentials (`\label{eq:Pot}`) -/

section PrintedPotentials

/-- Printed driver potential from `\label{eq:Pot}` (line 72):
`α x^2 / 2 + α x^4 / 4 - γ x^2 / 2`. -/
noncomputable def printedDriverPotential (α γ x : ℝ) : ℝ :=
  α * x ^ 2 / 2 + α * x ^ 4 / 4 - γ * x ^ 2 / 2

/-- Printed response potential from `\label{eq:Pot}` (line 73):
`α x^2 / 2 + α x^4 / 4`. -/
noncomputable def printedResponsePotential (α x : ℝ) : ℝ :=
  α * x ^ 2 / 2 + α * x ^ 4 / 4

theorem printedDriverPotential_def (α γ x : ℝ) :
    printedDriverPotential α γ x = α * x ^ 2 / 2 + α * x ^ 4 / 4 - γ * x ^ 2 / 2 := rfl

theorem printedResponsePotential_def (α x : ℝ) :
    printedResponsePotential α x = α * x ^ 2 / 2 + α * x ^ 4 / 4 := rfl

@[grind =]
theorem printedDriverPotential_zero_gamma (α x : ℝ) :
    printedDriverPotential α 0 x = printedResponsePotential α x := by
  rw [printedDriverPotential_def, printedResponsePotential_def]
  ring

/-- Derivative of the printed driver potential: `α x (1 + x^2) - γ x`. -/
theorem hasDerivAt_printedDriverPotential (α γ x : ℝ) :
    HasDerivAt (printedDriverPotential α γ) (α * x * (1 + x ^ 2) - γ * x) x := by
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hx4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have hcomb := (((hx2.const_mul α).div_const 2).add ((hx4.const_mul α).div_const 4)).sub
    ((hx2.const_mul γ).div_const 2)
  refine hcomb.congr_deriv ?_
  ring

/-- Derivative of the printed response potential: `α x (1 + x^2)`. -/
theorem hasDerivAt_printedResponsePotential (α x : ℝ) :
    HasDerivAt (printedResponsePotential α) (α * x * (1 + x ^ 2)) x := by
  have h := (hasDerivAt_printedDriverPotential α 0 x).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (printedDriverPotential_zero_gamma α t).symm)
  exact h.congr_deriv (by ring)

/-- For every `α < 0` and every `γ`, the printed driver potential `α x^2/2 + α x^4/4 - γ x^2/2`
is unbounded below (`→ -∞`) as `|x| → ∞`, contradicting a confining double well. -/
theorem tendsto_printedDriverPotential_atBot {α : ℝ} (hα : α < 0) (γ : ℝ) :
    Tendsto (printedDriverPotential α γ) atTop atBot ∧
      Tendsto (printedDriverPotential α γ) atBot atBot := by
  have hα_pos : 0 < -α := neg_pos.mpr hα
  have hup : ∀ x : ℝ, printedDriverPotential α γ x ≤
      (-((-α) / 8) * x ^ 4 + (α - γ) ^ 2 / (2 * (-α))) := fun x ↦ by
    rw [printedDriverPotential_def]
    have hsq : 0 ≤ (-α) / 8 * (x ^ 2 - 2 * (α - γ) / (-α)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hne : -α ≠ 0 := hα_pos.ne'
    have hα_ne : α ≠ 0 := hα.ne
    have hcalc : (-α) / 8 * (x ^ 2 - 2 * (α - γ) / (-α)) ^ 2 =
        (-((-α) / 8) * x ^ 4 + (α - γ) ^ 2 / (2 * (-α))) -
          (α * x ^ 2 / 2 + α * x ^ 4 / 4 - γ * x ^ 2 / 2) := by
      field_simp [hne, hα_ne]
      ring
    linarith
  have ht_top : Tendsto (fun x : ℝ ↦ -((-α) / 8) * x ^ 4 + (α - γ) ^ 2 / (2 * (-α)))
      atTop atBot := by
    have hneg : Tendsto (fun x : ℝ ↦ -(((-α) / 8) * x ^ 4)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by decide : 4 ≠ 0)).const_mul_atTop (by positivity))
    exact tendsto_atBot_add_const_right atTop _ (hneg.congr fun x ↦ by ring)
  have ht_bot : Tendsto (fun x : ℝ ↦ -((-α) / 8) * x ^ 4 + (α - γ) ^ 2 / (2 * (-α)))
      atBot atBot := by
    have h4 : Tendsto (fun x : ℝ ↦ x ^ 4) atBot atTop := by
      refine (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_neg_atBot_atTop |>.congr ?_
      intro x
      dsimp
      ring
    have hneg : Tendsto (fun x : ℝ ↦ -(((-α) / 8) * x ^ 4)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (h4.const_mul_atTop (by positivity))
    exact tendsto_atBot_add_const_right atBot _ (hneg.congr fun x ↦ by ring)
  exact ⟨tendsto_atBot_mono hup ht_top, tendsto_atBot_mono hup ht_bot⟩

/-- For every `α < 0`, the printed response potential `α x^2/2 + α x^4/4` tends to `-∞` as
`|x| → ∞`. -/
theorem tendsto_printedResponsePotential_atBot {α : ℝ} (hα : α < 0) :
    Tendsto (printedResponsePotential α) atTop atBot ∧
      Tendsto (printedResponsePotential α) atBot atBot := by
  have h := tendsto_printedDriverPotential_atBot hα 0
  refine ⟨h.1.congr fun x ↦ printedDriverPotential_zero_gamma α x,
    h.2.congr fun x ↦ printedDriverPotential_zero_gamma α x⟩

/-- **Counterexample for the printed driver potential** at `(α, γ) = (-1, -0.5)`: the formula in
`\label{eq:Pot}` evaluates to `-(x^2/4 + x^4/4)`, its derivative (and that of its negative)
vanishes exclusively at `x = 0`, and in particular it fails to vanish at `x_*^{DS} = ±√(3/2)`. -/
theorem printedDriverPotential_paper_deriv_zero_iff (x : ℝ) :
    printedDriverPotential paperAlpha paperGamma x = -(x ^ 2 / 4 + x ^ 4 / 4) ∧
      (deriv (printedDriverPotential paperAlpha paperGamma) x = 0 ↔ x = 0) ∧
      (deriv (fun t ↦ -printedDriverPotential paperAlpha paperGamma t) x = 0 ↔ x = 0) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 →
        deriv (printedDriverPotential paperAlpha paperGamma)
          (s * driverEqPlus paperAlpha paperGamma) ≠ 0) := by
  have hd : ∀ y : ℝ, deriv (printedDriverPotential paperAlpha paperGamma) y =
      -y * (1 / 2 + y ^ 2) := fun y ↦ by
    rw [(hasDerivAt_printedDriverPotential paperAlpha paperGamma y).deriv, paperAlpha_def,
      paperGamma_def]
    ring
  have hd_neg : deriv (fun t ↦ -printedDriverPotential paperAlpha paperGamma t) x =
      x * (1 / 2 + x ^ 2) := by
    rw [(hasDerivAt_printedDriverPotential paperAlpha paperGamma x).fun_neg.deriv,
      paperAlpha_def, paperGamma_def]
    ring
  refine ⟨by rw [printedDriverPotential_def, paperAlpha_def, paperGamma_def]; ring, ?_, ?_, ?_⟩
  · rw [hd x]
    have hpos : 0 < 1 / 2 + x ^ 2 := by positivity
    constructor
    · intro h
      rcases mul_eq_zero.mp h with hnx | h0
      · linarith
      · linarith
    · rintro rfl
      ring
  · rw [hd_neg]
    have hpos : 0 < 1 / 2 + x ^ 2 := by positivity
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_right hpos.ne'
    · rintro rfl
      ring
  · intro s hs hzero
    rw [hd] at hzero
    have hpos : 0 < 1 / 2 + (s * driverEqPlus paperAlpha paperGamma) ^ 2 := by positivity
    have hx0 : s * driverEqPlus paperAlpha paperGamma = 0 := by
      rcases mul_eq_zero.mp hzero with hns | h0
      · linarith
      · linarith
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hdp_pos : 0 < driverEqPlus paperAlpha paperGamma :=
      lt_trans (by norm_num) abs_driverEqPlus_sub_paperDecimal_lt.2.1
    exact (mul_eq_zero.mp hx0).elim hs_ne hdp_pos.ne'

/-- **Counterexample for the printed response potential** at `α = -1`: the formula in
`\label{eq:Pot}` evaluates to `-(x^2/2 + x^4/4)`, its derivative (and that of its negative)
vanishes exclusively at `x = 0`, and it does not vanish at `x_*^{RS} = ±1`. -/
theorem printedResponsePotential_paper_deriv_zero_iff (x : ℝ) :
    printedResponsePotential paperAlpha x = -(x ^ 2 / 2 + x ^ 4 / 4) ∧
      (deriv (printedResponsePotential paperAlpha) x = 0 ↔ x = 0) ∧
      (deriv (fun t ↦ -printedResponsePotential paperAlpha t) x = 0 ↔ x = 0) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → deriv (printedResponsePotential paperAlpha) s ≠ 0) := by
  have hd : ∀ y : ℝ, deriv (printedResponsePotential paperAlpha) y = -y * (1 + y ^ 2) := fun y ↦ by
    rw [(hasDerivAt_printedResponsePotential paperAlpha y).deriv, paperAlpha_def]
    ring
  have hd_neg : deriv (fun t ↦ -printedResponsePotential paperAlpha t) x = x * (1 + x ^ 2) := by
    rw [(hasDerivAt_printedResponsePotential paperAlpha x).fun_neg.deriv, paperAlpha_def]
    ring
  refine ⟨by rw [printedResponsePotential_def, paperAlpha_def]; ring, ?_, ?_, ?_⟩
  · rw [hd x]
    have hpos : 0 < 1 + x ^ 2 := by positivity
    constructor
    · intro h
      rcases mul_eq_zero.mp h with hnx | h0
      · linarith
      · linarith
    · rintro rfl
      ring
  · rw [hd_neg]
    have hpos : 0 < 1 + x ^ 2 := by positivity
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_right hpos.ne'
    · rintro rfl
      ring
  · intro s hs
    rw [hd s]
    rcases hs with rfl | rfl <;> norm_num

end PrintedPotentials

/-! ### 2. Discrepancies in `\label{eq:char}`, `\label{eq:sqare}`, and `ω = 2.0004` -/

section PrintedCharacteristicAndFrequency

/-- Printed linear stiffness `α(1 + 3 x₀^2)` from `\label{eq:char}`, line 91, `\label{eq:sqare}`,
and `\label{eq:tau}` (lines 87–101). -/
def printedDriverLinearStiffness (α x₀ : ℝ) : ℝ :=
  α * (1 + 3 * x₀ ^ 2)

theorem printedDriverLinearStiffness_def (α x₀ : ℝ) :
    printedDriverLinearStiffness α x₀ = α * (1 + 3 * x₀ ^ 2) := rfl

@[simp, grind =]
theorem printedDriverLinearStiffness_apply (α x₀ : ℝ) :
    printedDriverLinearStiffness α x₀ = α * (1 + 3 * x₀ ^ 2) := rfl

/-- Variant of the characteristic quasipolynomial using repaired stiffness `k = α(1 - 3 x₀^2)`
but the printed positive exponent `exp(+z τ)` from `\label{eq:char}` (line 87). -/
noncomputable def printedExpPosCharPoly (μ α x₀ γ τ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + (μ : ℂ) * z + (driverLinearStiffness α x₀ : ℂ) + (γ : ℂ) * Complex.exp (z * (τ : ℂ))

theorem printedExpPosCharPoly_def (μ α x₀ γ τ : ℝ) (z : ℂ) :
    printedExpPosCharPoly μ α x₀ γ τ z =
      z ^ 2 + (μ : ℂ) * z + (driverLinearStiffness α x₀ : ℂ) +
        (γ : ℂ) * Complex.exp (z * (τ : ℂ)) := rfl

@[simp, grind =]
theorem printedExpPosCharPoly_apply (μ α x₀ γ τ : ℝ) (z : ℂ) :
    printedExpPosCharPoly μ α x₀ γ τ z =
      z ^ 2 + (μ : ℂ) * z + (driverLinearStiffness α x₀ : ℂ) +
        (γ : ℂ) * Complex.exp (z * (τ : ℂ)) := rfl

/-- Verbatim printed characteristic quasipolynomial
`z^2 + μ z + α(1 + 3 x₀^2) + γ exp(+z τ)` from `\label{eq:char}` (line 87). -/
noncomputable def printedDriverCharPoly (μ α x₀ γ τ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + (μ : ℂ) * z + (printedDriverLinearStiffness α x₀ : ℂ) +
    (γ : ℂ) * Complex.exp (z * (τ : ℂ))

theorem printedDriverCharPoly_def (μ α x₀ γ τ : ℝ) (z : ℂ) :
    printedDriverCharPoly μ α x₀ γ τ z =
      z ^ 2 + (μ : ℂ) * z + (printedDriverLinearStiffness α x₀ : ℂ) +
        (γ : ℂ) * Complex.exp (z * (τ : ℂ)) := rfl

@[simp, grind =]
theorem printedDriverCharPoly_apply (μ α x₀ γ τ : ℝ) (z : ℂ) :
    printedDriverCharPoly μ α x₀ γ τ z =
      z ^ 2 + (μ : ℂ) * z + (printedDriverLinearStiffness α x₀ : ℂ) +
        (γ : ℂ) * Complex.exp (z * (τ : ℂ)) := rfl

/-- Printed crossing biquadratic `(ω^2 - α(1 + 3 x₀^2))^2 + (μ ω)^2 - γ^2` from
`\label{eq:sqare}` (line 96). -/
def printedDriverCrossBiquad (μ α x₀ γ ω : ℝ) : ℝ :=
  delayedCrossBiquad μ (printedDriverLinearStiffness α x₀) γ ω

theorem printedDriverCrossBiquad_def (μ α x₀ γ ω : ℝ) :
    printedDriverCrossBiquad μ α x₀ γ ω =
      delayedCrossBiquad μ (printedDriverLinearStiffness α x₀) γ ω := rfl

@[simp, grind =]
theorem printedDriverCrossBiquad_apply (μ α x₀ γ ω : ℝ) :
    printedDriverCrossBiquad μ α x₀ γ ω =
      delayedCrossBiquad μ (printedDriverLinearStiffness α x₀) γ ω := rfl

/-- At `(α, γ) = (-1, -0.5)` and `x₀ = ±√(3/2)`, the printed stiffness `α(1 + 3 x₀^2)` evaluates
to `-11 / 2` (rather than the repaired stiffness `7 / 2`). -/
theorem printedDriverLinearStiffness_paper_eq {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    printedDriverLinearStiffness paperAlpha x₀ = -11 / 2 := by
  have hx2 : x₀ ^ 2 = 3 / 2 := by
    have hdp : driverEqPlus paperAlpha paperGamma = Real.sqrt (3 / 2) :=
      abs_driverEqPlus_sub_paperDecimal_lt.1
    rcases hx with rfl | rfl
    · rw [hdp, Real.sq_sqrt (by norm_num)]
    · rw [driverEqMinus_def, driverEqPlus_def] at *
      have hsub : (paperAlpha + paperGamma) / paperAlpha = 3 / 2 := by
        rw [paperAlpha_def, paperGamma_def]; norm_num
      rw [neg_sq, hsub, Real.sq_sqrt (by norm_num)]
  rw [printedDriverLinearStiffness_apply, paperAlpha_def, hx2]
  norm_num

/-- **No real crossing solutions for the printed biquadratic**: at `(0.01, -1, -0.5)` and
`x₀ = ±√(3/2)`, `printedDriverCrossBiquad` is bounded below by `30` for every real `ω`, so the
printed equation `\label{eq:sqare}` has zero real solutions (rather than four). -/
theorem printedDriverCrossBiquad_paper_ge {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) (ω : ℝ) :
    30 ≤ printedDriverCrossBiquad paperMu paperAlpha x₀ paperGamma ω ∧
      printedDriverCrossBiquad paperMu paperAlpha x₀ paperGamma ω ≠ 0 := by
  have hk := printedDriverLinearStiffness_paper_eq hx
  rw [printedDriverCrossBiquad_apply, hk, delayedCrossBiquad_apply, paperMu_def, paperGamma_def]
  have hid : (ω ^ 2 - (-11 / 2 : ℝ)) ^ 2 + (1 / 100 * ω) ^ 2 - (-1 / 2) ^ 2 =
      30 + ω ^ 4 + (11 + 1 / 10000) * ω ^ 2 := by ring
  have hge : 30 ≤ (ω ^ 2 - (-11 / 2 : ℝ)) ^ 2 + (1 / 100 * ω) ^ 2 - (-1 / 2) ^ 2 := by
    rw [hid]
    have hnn : 0 ≤ ω ^ 4 + (11 + 1 / 10000) * ω ^ 2 := by positivity
    linarith
  exact ⟨hge, by linarith⟩

/-- Separating `printedExpPosCharPoly` at `z = i ω` reverses the sign of `γ sin(ω τ)` (`μ ω =
-(γ sin(ω τ))`), directly contradicting line 92 (`μ ω = γ sin(ω τ)`). -/
theorem printedExpPosCharPoly_purelyImag_iff (μ α x₀ γ τ ω : ℝ) :
    printedExpPosCharPoly μ α x₀ γ τ ((ω : ℂ) * Complex.I) = 0 ↔
      ω ^ 2 - driverLinearStiffness α x₀ = γ * Real.cos (ω * τ) ∧
        μ * ω = -(γ * Real.sin (ω * τ)) := by
  rw [printedExpPosCharPoly_apply, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  have hexp_re : (((ω : ℂ) * Complex.I) * (τ : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hexp_im : (((ω : ℂ) * Complex.I) * (τ : ℂ)).im = ω * τ := by simp [Complex.mul_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.exp_re, Complex.exp_im, hexp_re,
    hexp_im, Real.exp_zero, sq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Sign error `exp(+λ τ)` destroys stability for all positive delays**: even with the repaired
linearized stiffness `k = 7/2`, replacing `exp(-λ τ)` by `exp(+λ τ)` in `\label{eq:char}` creates a
strictly positive real characteristic root `r > 0` for *every* delay `τ > 0`, whereas the repaired
equation keeps all characteristic roots in `{Re(z) < 0}` on `[0, τ_crit)`. -/
theorem printed_exp_pos_unstable_every_delay {x₀ τ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) (hτ : 0 < τ) :
    ∃ r : ℝ, 0 < r ∧ printedExpPosCharPoly paperMu paperAlpha x₀ paperGamma τ (r : ℂ) = 0 := by
  have hk := paperDriverLinearStiffness_eq hx
  let g : ℝ → ℝ := fun r ↦
    r ^ 2 + paperMu * r + driverLinearStiffness paperAlpha x₀ + paperGamma * Real.exp (r * τ)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : 0 < g 0 := by
    dsimp only [g]
    rw [hk, paperGamma_def]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, Real.exp_zero, mul_one, zero_add]
    norm_num
  let R : ℝ := max 1 (72 / τ ^ 3 + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hR_gt : 72 / τ ^ 3 < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hexp_lb : (R * τ) ^ 3 / 6 ≤ Real.exp (R * τ) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hR_pos.le hτ.le) 4
    have hterm : (R * τ) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        ∑ i ∈ Finset.range 4, (R * τ) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (R * τ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ by positivity) (by decide : 3 ∈ Finset.range 4)
    have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfact] at hterm
    exact hterm.trans hsum
  have hgR : g R < 0 := by
    dsimp only [g]
    rw [hk, paperMu_def, paperGamma_def]
    have hτ3 : 0 < τ ^ 3 := pow_pos hτ 3
    have hRτ : 72 < R * τ ^ 3 := (div_lt_iff₀ hτ3).mp hR_gt
    have hcube_gt : 6 * R ^ 2 < (R * τ) ^ 3 / 12 := by
      have hid : (R * τ) ^ 3 / 12 = (R ^ 2 / 12) * (R * τ ^ 3) := by ring
      have hmul : (R ^ 2 / 12) * 72 < (R ^ 2 / 12) * (R * τ ^ 3) :=
        mul_lt_mul_of_pos_left hRτ (by positivity)
      linarith
    have hR_le : R ≤ R ^ 2 := by nlinarith
    have h1_le : 1 ≤ R ^ 2 := by nlinarith
    have hexp_term : (-1 / 2 : ℝ) * Real.exp (R * τ) ≤ -(R * τ) ^ 3 / 12 := by
      linarith
    linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hR_pos.le (hg_cont.neg).continuousOn
    (⟨by change -g 0 ≤ (0 : ℝ); linarith, by change (0 : ℝ) ≤ -g R; linarith⟩ :
      (0 : ℝ) ∈ Icc ((-g) 0) ((-g) R))
  have hr_eq0 : g r = 0 := by
    change -g r = 0 at hr_eq
    linarith
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h0 ↦ by
    rw [← h0] at hr_eq0
    linarith
  refine ⟨r, hr_pos, ?_⟩
  rw [printedExpPosCharPoly_apply]
  have hcoe : ((r : ℂ) ^ 2 + (paperMu : ℂ) * (r : ℂ) +
      (driverLinearStiffness paperAlpha x₀ : ℂ) +
      (paperGamma : ℂ) * Complex.exp ((r : ℂ) * (τ : ℂ))) = ((g r : ℝ) : ℂ) := by
    simp only [g]
    push_cast
    rfl
  rw [hcoe, hr_eq0, Complex.ofReal_zero]

/-- **Counterexample for `ω = 2.0004`** (line 99): at `(0.01, -1, -0.5)` and `x₀ = ±√(3/2)`,
`ω = 2.0004` exceeds `2` and `driverCrossFreqPlus < 1.99990`, yields a strictly positive residual on
the repaired biquadratic `Papers.arxiv_2309_07512.driverCrossBiquad`, and is not a root. -/
theorem paperOmegaApprox_ne_zero_repairedCrossBiquad {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma < (20004 / 10000 : ℝ) ∧
      0 < driverCrossBiquad paperMu paperAlpha x₀ paperGamma (20004 / 10000) ∧
      driverCrossBiquad paperMu paperAlpha x₀ paperGamma (20004 / 10000) ≠ 0 := by
  have hk := paperDriverLinearStiffness_eq hx
  have hω_hi := (paperDriverFreqBounds hx).2.1
  have hpos : 0 < driverCrossBiquad paperMu paperAlpha x₀ paperGamma (20004 / 10000) := by
    rw [driverCrossBiquad_apply, hk, delayedCrossBiquad_apply, paperMu_def, paperGamma_def]
    norm_num
  exact ⟨lt_trans hω_hi (by norm_num), hpos, hpos.ne'⟩

end PrintedCharacteristicAndFrequency

/-! ### 3. Discrepancies in `\label{eq:tau}` and `(ω, τ) = (2.0004, 1.5505)` -/

section PrintedCriticalDelay

/-- At `ω = 2.0004`, the ratio `(ω^2 - k)/γ` passed to `arccos` in `\label{eq:tau}` is strictly
less than `-1`, lying outside the real domain `[-1, 1]` of `arccos` (on both repaired `k = 7/2`
and printed `k = -11/2`). -/
theorem paperOmegaApprox_arccos_arg_lt_neg_one {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    ((20004 / 10000 : ℝ) ^ 2 - driverLinearStiffness paperAlpha x₀) / paperGamma < -1 ∧
      ((20004 / 10000 : ℝ) ^ 2 - printedDriverLinearStiffness paperAlpha x₀) / paperGamma < -1 := by
  rw [paperDriverLinearStiffness_eq hx, printedDriverLinearStiffness_paper_eq hx, paperGamma_def]
  constructor <;> norm_num

/-- At `(0.01, -1, -0.5)` and `x₀ = ±√(3/2)`, evaluating the printed formula
`\label{eq:tau}` (`arccos((ω₊^2 - k)/γ) / ω₊`) on the repaired crossing frequency `ω₊` stays
strictly below `π / ω₊ < 1.571 < 1.59 < driverCritTau` and fails `driverCharPoly = 0` at
`i ω₊`. -/
theorem paperDriverArccosFormula_discrepancy {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    let k := driverLinearStiffness paperAlpha x₀
    let ω := driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma
    let τ₀ := Real.arccos ((ω ^ 2 - k) / paperGamma) / ω
    0 < τ₀ ∧ τ₀ < Real.pi / ω ∧ Real.pi / ω < (1571 / 1000 : ℝ) ∧
      (159 / 100 : ℝ) < driverCritTau paperMu paperAlpha x₀ paperGamma ∧
      τ₀ < driverCritTau paperMu paperAlpha x₀ paperGamma ∧
      driverCharPoly paperMu paperAlpha x₀ paperGamma τ₀ ((ω : ℂ) * Complex.I) ≠ 0 := by
  intro k ω τ₀
  have h1 := paperDriverArccosFormula_lt_and_ne_zero hx
  have hω_lo := (paperDriverFreqBounds hx).1
  have hτ_lo := (paperDriverCritTau_bounds hx).1
  have hpi_ub : Real.pi / ω < (1571 / 1000 : ℝ) := by
    rw [div_lt_iff₀ (lt_trans (by norm_num) hω_lo)]
    nlinarith [Real.pi_lt_d6]
  exact ⟨h1.1, h1.2.1, hpi_ub, hτ_lo, h1.2.2.1, h1.2.2.2⟩

/-- **Counterexample for `τ = 1.5505`** (line 99): at `(0.01, -1, -0.5)` and `x₀ = ±√(3/2)`,
`1.5505` lies strictly below `1.59 < driverCritTau`, so every characteristic root of
`Papers.arxiv_2309_07512.driverCharPoly` at `τ = 1.5505` still has strictly negative real part. -/
theorem paperTauApprox_strictly_subcritical {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    (15505 / 10000 : ℝ) < driverCritTau paperMu paperAlpha x₀ paperGamma ∧
      ∀ z : ℂ, driverCharPoly paperMu paperAlpha x₀ paperGamma (15505 / 10000) z = 0 →
        z.re < 0 := by
  have hlo := (paperDriverCritTau_bounds hx).1
  refine ⟨lt_trans (by norm_num) hlo, fun z hz ↦ ?_⟩
  exact forall_re_neg_paperDriverCharPoly_sample_delays hx (Or.inr (Or.inr (Or.inr rfl))) hz

/-- **Summary intended-domain witness bundling all three compiled-source discrepancies** at the
standing parameter choice `(0.01, -1, -0.5)` and `x_* = √(3/2)`. -/
theorem exists_sourceErrata_witnesses :
    (deriv (printedDriverPotential paperAlpha paperGamma)
        (driverEqPlus paperAlpha paperGamma) ≠ 0 ∧
      deriv (printedResponsePotential paperAlpha) 1 ≠ 0) ∧
    (printedDriverLinearStiffness paperAlpha (driverEqPlus paperAlpha paperGamma) = -11 / 2 ∧
      (∀ ω : ℝ, printedDriverCrossBiquad paperMu paperAlpha
        (driverEqPlus paperAlpha paperGamma) paperGamma ω ≠ 0) ∧
      (∀ τ > (0 : ℝ), ∃ r : ℝ, 0 < r ∧ printedExpPosCharPoly paperMu paperAlpha
        (driverEqPlus paperAlpha paperGamma) paperGamma τ (r : ℂ) = 0) ∧
      driverCrossBiquad paperMu paperAlpha
        (driverEqPlus paperAlpha paperGamma) paperGamma (20004 / 10000) ≠ 0) ∧
    ((15505 / 10000 : ℝ) < driverCritTau paperMu paperAlpha
        (driverEqPlus paperAlpha paperGamma) paperGamma ∧
      ∀ z : ℂ, driverCharPoly paperMu paperAlpha
        (driverEqPlus paperAlpha paperGamma) paperGamma (15505 / 10000) z = 0 → z.re < 0) :=
  ⟨⟨by simpa only [one_mul] using
        (printedDriverPotential_paper_deriv_zero_iff 0).2.2.2 1 (Or.inl rfl),
    (printedResponsePotential_paper_deriv_zero_iff 0).2.2.2 1 (Or.inl rfl)⟩,
    ⟨printedDriverLinearStiffness_paper_eq (Or.inl rfl),
    fun ω ↦ (printedDriverCrossBiquad_paper_ge (Or.inl rfl) ω).2,
    fun _ hτ ↦ printed_exp_pos_unstable_every_delay (Or.inl rfl) hτ,
    (paperOmegaApprox_ne_zero_repairedCrossBiquad (Or.inl rfl)).2.2⟩,
    paperTauApprox_strictly_subcritical (Or.inl rfl)⟩

end PrintedCriticalDelay

end Papers.arxiv_2309_07512

end
