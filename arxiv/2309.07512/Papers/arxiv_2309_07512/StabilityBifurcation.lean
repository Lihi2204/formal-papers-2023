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

public import PaperLib.Analysis.ODE.DelayedCharacteristic
public import Papers.arxiv_2309_07512.CoupledDuffing

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Linearized Stability and Delay-Induced Hopf Bifurcation of the Driver Duffing System

Formalization of the equilibrium linearization, characteristic quasipolynomial, crossing
frequencies, Hopf critical delay, transversality, sub-critical open-left-half-plane stability,
smaller-frequency delay separation, and zero-equilibrium saddle instability for the delayed Duffing
driver in Section 2 of Mattia Coccolo and Miguel A. F. Sanjuán, *Nonlinear delayed forcing drives a
non-delayed Duffing oscillator* (`arXiv:2309.07512`, DOI `10.1016/j.cnsns.2023.107635`).

## Main declarations

* Linearization & quasipolynomial: `Papers.arxiv_2309_07512.driverLinearStiffness`,
  `Papers.arxiv_2309_07512.driverLinearStiffness_def`,
  `Papers.arxiv_2309_07512.driverLinearStiffness_apply`,
  `Papers.arxiv_2309_07512.driverLinearStiffness_zero`,
  `Papers.arxiv_2309_07512.driverLinearStiffness_driverEq`,
  `Papers.arxiv_2309_07512.paperDriverLinearStiffness_eq`,
  `Papers.arxiv_2309_07512.driverCharPoly`, `Papers.arxiv_2309_07512.driverCharPoly_def`,
  `driverCharPoly_apply`, `driverCharPoly_zero_delay`,
  `Papers.arxiv_2309_07512.driverCharPoly_purelyImag_iff`,
  `Papers.arxiv_2309_07512.driverCrossBiquad`, `Papers.arxiv_2309_07512.driverCrossBiquad_def`,
  `Papers.arxiv_2309_07512.driverCrossBiquad_apply`,
  `Papers.arxiv_2309_07512.driverCrossBiquad_eq_zero_of_purelyImag`.
* Crossing frequencies & Hopf critical delay:
  `Papers.arxiv_2309_07512.driverCrossFreqPlus`, `Papers.arxiv_2309_07512.driverCrossFreqPlus_def`,
  `driverCrossFreqMinus`, `driverCrossFreqMinus_def`,
  `Papers.arxiv_2309_07512.driverCritTau`, `Papers.arxiv_2309_07512.driverCritTau_def`,
  `Papers.arxiv_2309_07512.paperDriverBiquadDisc_eq`,
  `Papers.arxiv_2309_07512.driverCrossBiquad_eq_zero_iff_paper`,
  `paperDriverFreqBounds`, `paperDriverCritTau_bounds`.
* Stability, Hopf crossing & saddle instability:
  `Papers.arxiv_2309_07512.forall_re_neg_driverCharPoly_of_lt_critTau`,
  `Papers.arxiv_2309_07512.forall_re_neg_paperDriverCharPoly_of_lt_critTau`,
  `Papers.arxiv_2309_07512.forall_re_neg_paperDriverCharPoly_sample_delays`,
  `Papers.arxiv_2309_07512.driverCharPoly_hopfCrossing_and_transversality`,
  `Papers.arxiv_2309_07512.paperDriverArccosFormula_lt_and_ne_zero`,
  `Papers.arxiv_2309_07512.paperDriverSmallerFreq_firstDelay_gt_critTau`,
  `Papers.arxiv_2309_07512.exists_pos_driverCharPoly_zero_eq`,
  `Papers.arxiv_2309_07512.exists_pos_paperDriverCharPoly_zero_eq`.

## Source correspondence

- Compiled TeX source (`Coccolo_Sanjuan_review_1.tex`, strictly before `\end{document}`):
  - Linearized delayed characteristic equation (repaired `\label{eq:char}` and crossing system):
    `Papers.arxiv_2309_07512.driverLinearStiffness`, `Papers.arxiv_2309_07512.driverCharPoly`,
    `Papers.arxiv_2309_07512.driverCharPoly_purelyImag_iff`.
  - Biquadratic crossing equation (`\label{eq:sqare}`) & four roots `±ω₊, ±ω₋`:
    `Papers.arxiv_2309_07512.driverCrossBiquad`, `Papers.arxiv_2309_07512.driverCrossFreqPlus`,
    `Papers.arxiv_2309_07512.driverCrossFreqMinus`,
    `Papers.arxiv_2309_07512.driverCrossBiquad_eq_zero_iff_paper`,
    `Papers.arxiv_2309_07512.paperDriverFreqBounds`.
  - Critical Hopf delay (repaired `\label{eq:tau}`), Region I stability (`τ < 1.53`),
    transversality, and saddle instability at `x₀ = 0`:
    `Papers.arxiv_2309_07512.driverCritTau`, `Papers.arxiv_2309_07512.paperDriverCritTau_bounds`,
    `Papers.arxiv_2309_07512.forall_re_neg_driverCharPoly_of_lt_critTau`,
    `Papers.arxiv_2309_07512.forall_re_neg_paperDriverCharPoly_sample_delays`,
    `Papers.arxiv_2309_07512.driverCharPoly_hopfCrossing_and_transversality`,
    `Papers.arxiv_2309_07512.paperDriverArccosFormula_lt_and_ne_zero`,
    `Papers.arxiv_2309_07512.paperDriverSmallerFreq_firstDelay_gt_critTau`,
    `Papers.arxiv_2309_07512.exists_pos_driverCharPoly_zero_eq`.
-/

@[expose] public section

open Complex Filter ODE Real Set

namespace Papers.arxiv_2309_07512

/-! ### 1. Linearized Driver Stiffness and Characteristic Quasipolynomial -/

section Linearization

/-- Instantaneous stiffness `α * (1 - 3 * x₀ ^ 2)` obtained by differentiating `α x (1 - x ^ 2)`
at an equilibrium `x₀`. -/
def driverLinearStiffness (α x₀ : ℝ) : ℝ :=
  α * (1 - 3 * x₀ ^ 2)

theorem driverLinearStiffness_def (α x₀ : ℝ) :
    driverLinearStiffness α x₀ = α * (1 - 3 * x₀ ^ 2) := rfl

@[simp, grind =]
theorem driverLinearStiffness_apply (α x₀ : ℝ) :
    driverLinearStiffness α x₀ = α * (1 - 3 * x₀ ^ 2) := rfl

@[grind =]
theorem driverLinearStiffness_zero (α : ℝ) : driverLinearStiffness α 0 = α := by
  simp [driverLinearStiffness_apply]

/-- At either nonzero driver equilibrium `x₀ = ± driverEqPlus α γ`, the linearized stiffness
equals `-2 * α - 3 * γ`. -/
theorem driverLinearStiffness_driverEq {α γ x₀ : ℝ} (hα : α ≠ 0) (hpos : 0 ≤ (α + γ) / α)
    (hx : x₀ = driverEqPlus α γ ∨ x₀ = driverEqMinus α γ) :
    driverLinearStiffness α x₀ = -2 * α - 3 * γ := by
  have hx2 : x₀ ^ 2 = (α + γ) / α := by
    rcases hx with rfl | rfl
    · rw [driverEqPlus_def, Real.sq_sqrt hpos]
    · rw [driverEqMinus_def, neg_sq, Real.sq_sqrt hpos]
  rw [driverLinearStiffness_apply, hx2]
  field_simp [hα]
  ring

/-- At the standing parameters `(α, γ) = (-1, -0.5)` around `x_* = ±√(3/2)`, the linearized
driver stiffness equals `7 / 2`. -/
theorem paperDriverLinearStiffness_eq {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    driverLinearStiffness paperAlpha x₀ = 7 / 2 := by
  have hst := driverLinearStiffness_driverEq (α := paperAlpha) (γ := paperGamma)
    (by rw [paperAlpha_def]; norm_num)
    (by rw [paperAlpha_def, paperGamma_def]; norm_num) hx
  rw [hst, paperAlpha_def, paperGamma_def]
  norm_num

/-- Repaired characteristic quasipolynomial
`F(λ) = λ^2 + μ λ + α (1 - 3 x₀^2) + γ exp(-λ τ)` of the delayed Duffing driver linearized at
`x₀`. -/
noncomputable def driverCharPoly (μ α x₀ γ τ : ℝ) (z : ℂ) : ℂ :=
  delayedCharPoly μ (driverLinearStiffness α x₀) γ τ z

theorem driverCharPoly_def (μ α x₀ γ τ : ℝ) (z : ℂ) :
    driverCharPoly μ α x₀ γ τ z =
      delayedCharPoly μ (driverLinearStiffness α x₀) γ τ z := rfl

@[simp, grind =]
theorem driverCharPoly_apply (μ α x₀ γ τ : ℝ) (z : ℂ) :
    driverCharPoly μ α x₀ γ τ z =
      delayedCharPoly μ (driverLinearStiffness α x₀) γ τ z := rfl

/-- At zero delay `τ = 0`, `driverCharPoly` reduces to the quadratic polynomial
`z^2 + μ z + (driverLinearStiffness α x₀ + γ)`. -/
theorem driverCharPoly_zero_delay (μ α x₀ γ : ℝ) (z : ℂ) :
    driverCharPoly μ α x₀ γ 0 z =
      z ^ 2 + (μ : ℂ) * z + ((driverLinearStiffness α x₀ + γ : ℝ) : ℂ) := by
  rw [driverCharPoly_apply, delayedCharPoly_zero_delay]

/-- Purely imaginary roots `z = i ω` of `driverCharPoly` are characterized by
`ω^2 - α (1 - 3 x₀^2) = γ cos(ω τ)` and `μ ω = γ sin(ω τ)`. -/
theorem driverCharPoly_purelyImag_iff (μ α x₀ γ τ ω : ℝ) :
    driverCharPoly μ α x₀ γ τ ((ω : ℂ) * Complex.I) = 0 ↔
      ω ^ 2 - driverLinearStiffness α x₀ = γ * Real.cos (ω * τ) ∧
        μ * ω = γ * Real.sin (ω * τ) := by
  rw [driverCharPoly_apply, delayedCharPoly_purelyImag_iff]

/-- Biquadratic crossing residual
`(ω^2 - driverLinearStiffness α x₀)^2 + (μ ω)^2 - γ^2` for purely imaginary roots `i ω`. -/
def driverCrossBiquad (μ α x₀ γ ω : ℝ) : ℝ :=
  delayedCrossBiquad μ (driverLinearStiffness α x₀) γ ω

theorem driverCrossBiquad_def (μ α x₀ γ ω : ℝ) :
    driverCrossBiquad μ α x₀ γ ω =
      delayedCrossBiquad μ (driverLinearStiffness α x₀) γ ω := rfl

@[simp, grind =]
theorem driverCrossBiquad_apply (μ α x₀ γ ω : ℝ) :
    driverCrossBiquad μ α x₀ γ ω =
      delayedCrossBiquad μ (driverLinearStiffness α x₀) γ ω := rfl

/-- Any purely imaginary characteristic root `i ω` solves `driverCrossBiquad`. -/
theorem driverCrossBiquad_eq_zero_of_purelyImag {μ α x₀ γ τ ω : ℝ}
    (h : driverCharPoly μ α x₀ γ τ ((ω : ℂ) * Complex.I) = 0) :
    driverCrossBiquad μ α x₀ γ ω = 0 := by
  rw [driverCharPoly_apply] at h
  exact delayedCrossBiquad_eq_zero_of_purelyImag h

end Linearization

/-! ### 2. Crossing Frequencies, Hopf Critical Delay, and Paper Parameter Bounds -/

section CrossingFrequencies

/-- Larger positive crossing frequency `ω₊` solving `driverCrossBiquad = 0`. -/
noncomputable def driverCrossFreqPlus (μ α x₀ γ : ℝ) : ℝ :=
  delayedCrossFreqPlus μ (driverLinearStiffness α x₀) γ

/-- Smaller positive crossing frequency `ω₋` solving `driverCrossBiquad = 0`. -/
noncomputable def driverCrossFreqMinus (μ α x₀ γ : ℝ) : ℝ :=
  delayedCrossFreqMinus μ (driverLinearStiffness α x₀) γ

/-- Smallest positive Hopf critical delay `τ_crit = (2π - arccos((ω₊^2 - k)/γ)) / ω₊`
associated to `Papers.arxiv_2309_07512.driverCrossFreqPlus`. -/
noncomputable def driverCritTau (μ α x₀ γ : ℝ) : ℝ :=
  delayedCritTau μ (driverLinearStiffness α x₀) γ

theorem driverCrossFreqPlus_def (μ α x₀ γ : ℝ) :
    driverCrossFreqPlus μ α x₀ γ =
      delayedCrossFreqPlus μ (driverLinearStiffness α x₀) γ := rfl

theorem driverCrossFreqMinus_def (μ α x₀ γ : ℝ) :
    driverCrossFreqMinus μ α x₀ γ =
      delayedCrossFreqMinus μ (driverLinearStiffness α x₀) γ := rfl

theorem driverCritTau_def (μ α x₀ γ : ℝ) :
    driverCritTau μ α x₀ γ =
      delayedCritTau μ (driverLinearStiffness α x₀) γ := rfl

/-- Exact biquadratic discriminant at the standing parameters `μ = 0.01`, `k = 7 / 2`,
`γ = -0.5`: `Δ = 99860001 / 100000000 = 0.99860001`. -/
theorem paperDriverBiquadDisc_eq :
    delayedBiquadDisc paperMu (7 / 2) paperGamma = 99860001 / 100000000 := by
  rw [delayedBiquadDisc_apply, paperMu_def, paperGamma_def]
  norm_num

private lemma paper_param_hypotheses :
    0 < paperMu ∧ paperGamma < 0 ∧ -paperGamma < (7 / 2 : ℝ) ∧
      paperMu ^ 2 < 2 * (7 / 2 : ℝ) ∧ (7 / 2 : ℝ) * paperMu ^ 2 < paperGamma ^ 2 ∧
      0 < delayedBiquadDisc paperMu (7 / 2) paperGamma ∧
      paperMu ^ 2 * ((7 / 2 : ℝ) - paperGamma) ≤ paperGamma ^ 2 / 4 := by
  rw [paperMu_def, paperGamma_def, delayedBiquadDisc_apply]
  norm_num

/-- At the standing parameters `(0.01, -1, -0.5)` and `x₀ = ±√(3/2)`, the crossing equation
has four distinct real roots `±ω₊, ±ω₋` with `0 < ω₋ < ω₊`. -/
theorem driverCrossBiquad_eq_zero_iff_paper {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    0 < driverCrossFreqMinus paperMu paperAlpha x₀ paperGamma ∧
      driverCrossFreqMinus paperMu paperAlpha x₀ paperGamma <
        driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma ∧
      ∀ ω : ℝ, driverCrossBiquad paperMu paperAlpha x₀ paperGamma ω = 0 ↔
        ω = driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma ∨
        ω = -driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma ∨
        ω = driverCrossFreqMinus paperMu paperAlpha x₀ paperGamma ∨
        ω = -driverCrossFreqMinus paperMu paperAlpha x₀ paperGamma := by
  have hk := paperDriverLinearStiffness_eq hx
  have ⟨_, hγ, hγk, hm, _, hdisc, _⟩ := paper_param_hypotheses
  have habs : |paperGamma| < 7 / 2 := by rwa [abs_of_neg hγ]
  have hord := delayedCrossFreqMinus_pos_and_lt_plus habs hm hdisc
  have hroots := delayedCrossBiquad_eq_zero_iff habs hm hdisc
  simp only [driverCrossFreqMinus_def, driverCrossFreqPlus_def, driverCrossBiquad_apply, hk]
  exact ⟨hord.1, hord.2, hroots⟩

/-- Tight rational bounds on the standing crossing frequencies around `x₀ = ±√(3/2)`:
`1.99989 < ω₊ < 1.99990` and `1.7321 < ω₋ < 1.7322`. -/
theorem paperDriverFreqBounds {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    (199989 / 100000 : ℝ) < driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma ∧
      driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma < (199990 / 100000 : ℝ) ∧
      (17321 / 10000 : ℝ) < driverCrossFreqMinus paperMu paperAlpha x₀ paperGamma ∧
      driverCrossFreqMinus paperMu paperAlpha x₀ paperGamma < (17322 / 10000 : ℝ) := by
  have hk := paperDriverLinearStiffness_eq hx
  have ⟨_, hγ, hγk, hm, _, hdisc, _⟩ := paper_param_hypotheses
  have hsqrt_lo : (99929 / 100000 : ℝ) <
      Real.sqrt (delayedBiquadDisc paperMu (7 / 2) paperGamma) := by
    rw [paperDriverBiquadDisc_eq, Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_hi : Real.sqrt (delayedBiquadDisc paperMu (7 / 2) paperGamma) <
      (99930 / 100000 : ℝ) := by
    rw [paperDriverBiquadDisc_eq, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hωp_sq : delayedCrossFreqPlus paperMu (7 / 2) paperGamma ^ 2 =
      ((2 * (7 / 2) - paperMu ^ 2) +
        Real.sqrt (delayedBiquadDisc paperMu (7 / 2) paperGamma)) / 2 :=
    delayedCrossFreqPlus_sq hm.le
  have hωm_sq : delayedCrossFreqMinus paperMu (7 / 2) paperGamma ^ 2 =
      ((2 * (7 / 2) - paperMu ^ 2) -
        Real.sqrt (delayedBiquadDisc paperMu (7 / 2) paperGamma)) / 2 :=
    delayedCrossFreqMinus_sq (by rwa [abs_of_neg hγ]) hm hdisc.le
  have hp_num_lo : (199989 / 100000 : ℝ) ^ 2 <
      ((2 * (7 / 2) - paperMu ^ 2) + (99929 / 100000 : ℝ)) / 2 := by
    rw [paperMu_def]; norm_num
  have hp_num_hi : ((2 * (7 / 2) - paperMu ^ 2) + (99930 / 100000 : ℝ)) / 2 <
      (199990 / 100000 : ℝ) ^ 2 := by
    rw [paperMu_def]; norm_num
  have hm_num_lo : (17321 / 10000 : ℝ) ^ 2 <
      ((2 * (7 / 2) - paperMu ^ 2) - (99930 / 100000 : ℝ)) / 2 := by
    rw [paperMu_def]; norm_num
  have hm_num_hi : ((2 * (7 / 2) - paperMu ^ 2) - (99929 / 100000 : ℝ)) / 2 <
      (17322 / 10000 : ℝ) ^ 2 := by
    rw [paperMu_def]; norm_num
  have hp_sq_lo : (199989 / 100000 : ℝ) ^ 2 <
      delayedCrossFreqPlus paperMu (7 / 2) paperGamma ^ 2 := by
    rw [hωp_sq]
    linarith
  have hp_sq_hi : delayedCrossFreqPlus paperMu (7 / 2) paperGamma ^ 2 <
      (199990 / 100000 : ℝ) ^ 2 := by
    rw [hωp_sq]
    linarith
  have hm_sq_lo : (17321 / 10000 : ℝ) ^ 2 <
      delayedCrossFreqMinus paperMu (7 / 2) paperGamma ^ 2 := by
    rw [hωm_sq]
    linarith
  have hm_sq_hi : delayedCrossFreqMinus paperMu (7 / 2) paperGamma ^ 2 <
      (17322 / 10000 : ℝ) ^ 2 := by
    rw [hωm_sq]
    linarith
  have hord := delayedCrossFreqMinus_pos_and_lt_plus (by rwa [abs_of_neg hγ]) hm hdisc
  have hωm_pos := hord.1
  have hωp_pos := hωm_pos.trans hord.2
  rw [driverCrossFreqPlus_def, driverCrossFreqMinus_def, hk]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hωp_pos.le hp_sq_lo,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hp_sq_hi,
    lt_of_pow_lt_pow_left₀ 2 hωm_pos.le hm_sq_lo,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hm_sq_hi⟩

/-- Tight rational bounds on the standing critical Hopf delay around `x₀ = ±√(3/2)`:
`1.59 < τ_crit < 1.592`. -/
theorem paperDriverCritTau_bounds {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    (159 / 100 : ℝ) < driverCritTau paperMu paperAlpha x₀ paperGamma ∧
      driverCritTau paperMu paperAlpha x₀ paperGamma < (1592 / 1000 : ℝ) := by
  have hk := paperDriverLinearStiffness_eq hx
  have ⟨hμ, hγ, hγk, hm, _, hdisc, _⟩ := paper_param_hypotheses
  have hfb := paperDriverFreqBounds hx
  have hωp_lo : (199989 / 100000 : ℝ) < delayedCrossFreqPlus paperMu (7 / 2) paperGamma := by
    simpa only [driverCrossFreqPlus_def, hk] using hfb.1
  have hωp_hi : delayedCrossFreqPlus paperMu (7 / 2) paperGamma < (199990 / 100000 : ℝ) := by
    simpa only [driverCrossFreqPlus_def, hk] using hfb.2.1
  have hωp_pos : 0 < delayedCrossFreqPlus paperMu (7 / 2) paperGamma := by linarith
  set ω := delayedCrossFreqPlus paperMu (7 / 2) paperGamma
  set c := (ω ^ 2 - (7 / 2 : ℝ)) / paperGamma
  set δ := Real.arccos (-c)
  have hω2_lo : (199989 / 100000 : ℝ) ^ 2 < ω ^ 2 := by nlinarith
  have hω2_hi : ω ^ 2 < (199990 / 100000 : ℝ) ^ 2 := by nlinarith
  have hnegc_pos : 0 < -c := by
    dsimp [c]
    rw [paperGamma_def]
    linarith
  have hnegc_lt_one : -c < 1 := by
    dsimp [c]
    rw [paperGamma_def]
    linarith
  have harc : Real.arccos c = Real.pi - δ := by
    nth_rw 1 [← neg_neg c]
    exact Real.arccos_neg (-c)
  have hcrit_eq : delayedCritTau paperMu (7 / 2) paperGamma = (Real.pi + δ) / ω := by
    rw [delayedCritTau_def]
    change (2 * Real.pi - Real.arccos c) / ω = (Real.pi + δ) / ω
    rw [harc]
    ring
  have hroot : delayedCharPoly paperMu (7 / 2) paperGamma
      (delayedCritTau paperMu (7 / 2) paperGamma) ((ω : ℂ) * Complex.I) = 0 :=
    delayedCharPoly_purelyImag_critTau_eq_zero hμ hγ hγk hm hdisc
  have him : paperMu * ω = paperGamma * Real.sin (ω * delayedCritTau paperMu (7 / 2) paperGamma) :=
    ((delayedCharPoly_purelyImag_iff paperMu (7 / 2) paperGamma _ ω).mp hroot).2
  have harg : ω * delayedCritTau paperMu (7 / 2) paperGamma = Real.pi + δ := by
    rw [hcrit_eq]
    exact mul_div_cancel₀ _ hωp_pos.ne'
  have hsin_eq : Real.sin δ = paperMu * ω / (-paperGamma) := by
    rw [harg, add_comm Real.pi δ, Real.sin_add_pi] at him
    rw [paperGamma_def] at him ⊢
    linarith
  have hδ_pos : 0 < δ := Real.arccos_pos.mpr hnegc_lt_one
  have hδ_lt_pi2 : δ < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hnegc_pos
  have hsin_lo : (3999 / 100000 : ℝ) < Real.sin δ := by
    rw [hsin_eq, paperMu_def, paperGamma_def]
    linarith
  have hsin_hi : Real.sin δ < (4000 / 100000 : ℝ) := by
    rw [hsin_eq, paperMu_def, paperGamma_def]
    linarith
  have hδ_lo : (3999 / 100000 : ℝ) < δ := hsin_lo.trans (Real.sin_lt hδ_pos)
  have hδ_hi : δ < (41 / 1000 : ℝ) := by
    have h41_sin : (4000 / 100000 : ℝ) < Real.sin (41 / 1000 : ℝ) := by
      have hcube := Real.sin_gt_sub_cube (x := (41 / 1000 : ℝ)) (by norm_num)
      linarith
    have hsin_lt : Real.sin δ < Real.sin (41 / 1000 : ℝ) := hsin_hi.trans h41_sin
    have hmem1 : δ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hδ_pos], hδ_lt_pi2.le⟩
    have hmem2 : (41 / 1000 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    exact (Real.strictMonoOn_sin.lt_iff_lt hmem1 hmem2).mp hsin_lt
  have hnum_lo : (3181582 / 1000000 : ℝ) < Real.pi + δ := by
    linarith [Real.pi_gt_d6]
  have hnum_hi : Real.pi + δ < (3182593 / 1000000 : ℝ) := by
    linarith [Real.pi_lt_d6]
  rw [driverCritTau_def, hk, hcrit_eq]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hωp_pos]
    nlinarith
  · rw [div_lt_iff₀ hωp_pos]
    nlinarith

end CrossingFrequencies

/-! ### 3. Spectral Stability, Hopf Crossing, and Unstable Saddle Modes -/

section SpectralStabilityAndBifurcation

/-- **Sub-critical spectral stability around nonzero driver equilibria**: whenever `0 < μ`,
`α < 0`, `γ < 0`, `x₀ = ±√((α+γ)/α)`, and `μ^2 * (-2 * (α + 2 * γ)) ≤ γ^2 / 4`, every root
`z` of the linearized characteristic quasipolynomial at delay `τ ∈ [0, τ_crit)` satisfies
`z.re < 0`. -/
theorem forall_re_neg_driverCharPoly_of_lt_critTau {μ α γ x₀ τ : ℝ}
    (hμ : 0 < μ) (hα : α < 0) (hγ : γ < 0)
    (hx : x₀ = driverEqPlus α γ ∨ x₀ = driverEqMinus α γ)
    (hsmall : μ ^ 2 * (-2 * (α + 2 * γ)) ≤ γ ^ 2 / 4)
    (hτ0 : 0 ≤ τ) (hτ_lt : τ < driverCritTau μ α x₀ γ)
    {z : ℂ} (hz : driverCharPoly μ α x₀ γ τ z = 0) : z.re < 0 := by
  have hpos : 0 ≤ (α + γ) / α := (div_pos_of_neg_of_neg (by linarith) hα).le
  have hk := driverLinearStiffness_driverEq hα.ne hpos hx
  rw [driverCharPoly_apply, hk] at hz
  rw [driverCritTau_def, hk] at hτ_lt
  refine forall_re_neg_of_delayedCharPoly_eq_zero_of_lt_critTau_of_sq_mul_le hμ hγ ?_ ?_ hτ0
    hτ_lt hz <;> linarith

/-- **Sub-critical spectral stability at the standing paper parameters**: for every delay
`τ ∈ [0, driverCritTau paperMu paperAlpha x₀ paperGamma)` (`x₀ = ±√(3/2)`), every root `z` of
`Papers.arxiv_2309_07512.driverCharPoly` has strictly negative real part `z.re < 0`. -/
theorem forall_re_neg_paperDriverCharPoly_of_lt_critTau {x₀ τ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma)
    (hτ0 : 0 ≤ τ) (hτ_lt : τ < driverCritTau paperMu paperAlpha x₀ paperGamma)
    {z : ℂ} (hz : driverCharPoly paperMu paperAlpha x₀ paperGamma τ z = 0) : z.re < 0 := by
  have hμ : 0 < paperMu := by rw [paperMu_def]; norm_num
  have hα : paperAlpha < 0 := by rw [paperAlpha_def]; norm_num
  have hγ : paperGamma < 0 := by rw [paperGamma_def]; norm_num
  have hsmall : paperMu ^ 2 * (-2 * (paperAlpha + 2 * paperGamma)) ≤ paperGamma ^ 2 / 4 := by
    rw [paperMu_def, paperAlpha_def, paperGamma_def]
    norm_num
  exact forall_re_neg_driverCharPoly_of_lt_critTau hμ hα hγ hx hsmall hτ0 hτ_lt hz

/-- Concrete sub-critical stability at the delays `τ = 0`, `τ = 1` (Sec. 3), `τ = 1.53`
(Region I boundary), and `τ = 1.5505` (confirming that `1.5505 < τ_crit` remains strictly
stable). -/
theorem forall_re_neg_paperDriverCharPoly_sample_delays {x₀ τ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma)
    (hτ : τ = 0 ∨ τ = 1 ∨ τ = 153 / 100 ∨ τ = 15505 / 10000)
    {z : ℂ} (hz : driverCharPoly paperMu paperAlpha x₀ paperGamma τ z = 0) : z.re < 0 := by
  have hbd := (paperDriverCritTau_bounds hx).1
  have hτ0 : 0 ≤ τ := by rcases hτ with rfl | rfl | rfl | rfl <;> norm_num
  have hτ_lt : τ < driverCritTau paperMu paperAlpha x₀ paperGamma := by
    rcases hτ with rfl | rfl | rfl | rfl <;> linarith
  exact forall_re_neg_paperDriverCharPoly_of_lt_critTau hx hτ0 hτ_lt hz

/-- **Hopf crossing and transversality at `τ_crit`**: at the standing parameters around
`x₀ = ±√(3/2)`, `λ = i ω₊` is an exact root of `Papers.arxiv_2309_07512.driverCharPoly` at
`τ = driverCritTau`, with nonvanishing `∂_λ F` and strictly positive crossing speed real part
`Re(-∂_τ F / ∂_λ F) > 0`. -/
theorem driverCharPoly_hopfCrossing_and_transversality {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    let ω := driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma
    let τ := driverCritTau paperMu paperAlpha x₀ paperGamma
    let dlam : ℂ := 2 * ((ω : ℂ) * Complex.I) + (paperMu : ℂ) -
      (paperGamma : ℂ) * (τ : ℂ) * Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ))
    let dtau : ℂ := -(paperGamma : ℂ) * ((ω : ℂ) * Complex.I) *
      Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ))
    0 < τ ∧ driverCharPoly paperMu paperAlpha x₀ paperGamma τ ((ω : ℂ) * Complex.I) = 0 ∧
      dlam ≠ 0 ∧ 0 < (-dtau / dlam).re := by
  intro ω τ dlam dtau
  have hk := paperDriverLinearStiffness_eq hx
  have ⟨hμ, hγ, hγk, hm, _, hdisc, _⟩ := paper_param_hypotheses
  have hfb := paperDriverFreqBounds hx
  have hτ_pos : 0 < τ := by
    have hlo := (paperDriverCritTau_bounds hx).1
    exact lt_trans (by norm_num) hlo
  have hω_eq : ω = delayedCrossFreqPlus paperMu (7 / 2) paperGamma := by
    rw [show ω = driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma from rfl,
      driverCrossFreqPlus_def, hk]
  have hτ_eq : τ = delayedCritTau paperMu (7 / 2) paperGamma := by
    rw [show τ = driverCritTau paperMu paperAlpha x₀ paperGamma from rfl,
      driverCritTau_def, hk]
  have hroot : driverCharPoly paperMu paperAlpha x₀ paperGamma τ ((ω : ℂ) * Complex.I) = 0 := by
    rw [driverCharPoly_apply, hk, hω_eq, hτ_eq]
    exact delayedCharPoly_purelyImag_critTau_eq_zero hμ hγ hγk hm hdisc
  have hdlam : dlam ≠ 0 := by
    dsimp only [dlam]
    rw [hω_eq, hτ_eq]
    exact partialLambda_delayedCharPoly_purelyImag_ne_zero hμ hγ hγk hm hdisc
  have htrans : 0 < (-dtau / dlam).re := by
    dsimp only [dtau, dlam]
    rw [hω_eq, hτ_eq]
    exact re_hopfRatio_critTau_pos hμ hγ hγk hm hdisc
  exact ⟨hτ_pos, hroot, hdlam, htrans⟩

/-- The principal-branch arccos delay `τ_arccos = arccos((ω₊^2 - k)/γ) / ω₊` lies strictly
below `π / ω₊ < driverCritTau` and fails to solve the characteristic equation at `i ω₊`. -/
theorem paperDriverArccosFormula_lt_and_ne_zero {x₀ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma) :
    let k := driverLinearStiffness paperAlpha x₀
    let ω := driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma
    let τ₀ := Real.arccos ((ω ^ 2 - k) / paperGamma) / ω
    0 < τ₀ ∧ τ₀ < Real.pi / ω ∧ τ₀ < driverCritTau paperMu paperAlpha x₀ paperGamma ∧
      driverCharPoly paperMu paperAlpha x₀ paperGamma τ₀ ((ω : ℂ) * Complex.I) ≠ 0 := by
  intro k ω τ₀
  have hk := paperDriverLinearStiffness_eq hx
  have ⟨hμ, hγ, hγk, hm, _, hdisc, _⟩ := paper_param_hypotheses
  have h1 := arccos_div_lt_delayedCritTau hμ hγ hγk hm hdisc
  have h2 := delayedCharPoly_purelyImag_arccos_div_ne_zero hμ hγ hγk hm hdisc
  have hk_eq : k = (7 / 2 : ℝ) := hk
  have hω_eq : ω = delayedCrossFreqPlus paperMu (7 / 2) paperGamma := by
    rw [show ω = driverCrossFreqPlus paperMu paperAlpha x₀ paperGamma from rfl,
      driverCrossFreqPlus_def, hk]
  have hτ_eq : τ₀ = Real.arccos ((delayedCrossFreqPlus paperMu (7 / 2) paperGamma ^ 2 -
      (7 / 2 : ℝ)) / paperGamma) / delayedCrossFreqPlus paperMu (7 / 2) paperGamma := by
    rw [show τ₀ = Real.arccos ((ω ^ 2 - k) / paperGamma) / ω from rfl, hk_eq, hω_eq]
  have hcrit_eq : driverCritTau paperMu paperAlpha x₀ paperGamma =
      delayedCritTau paperMu (7 / 2) paperGamma := by
    rw [driverCritTau_def, hk]
  have hneq : driverCharPoly paperMu paperAlpha x₀ paperGamma
      (Real.arccos ((delayedCrossFreqPlus paperMu (7 / 2) paperGamma ^ 2 -
        (7 / 2 : ℝ)) / paperGamma) / delayedCrossFreqPlus paperMu (7 / 2) paperGamma)
      ((delayedCrossFreqPlus paperMu (7 / 2) paperGamma : ℂ) * Complex.I) ≠ 0 := by
    rw [driverCharPoly_apply, hk]
    exact h2
  rw [hτ_eq, hω_eq, hcrit_eq]
  exact ⟨h1.1, h1.2.1, h1.2.2, hneq⟩

/-- **First-delay minimality of `τ_crit`**: at the standing parameters around `x₀ = ±√(3/2)`, any
nonnegative delay `τ ≥ 0` producing a purely imaginary characteristic root at the smaller crossing
frequency `ω₋` must satisfy `2.7 < τ`, strictly beyond `driverCritTau < 1.592`. -/
theorem paperDriverSmallerFreq_firstDelay_gt_critTau {x₀ τ : ℝ}
    (hx : x₀ = driverEqPlus paperAlpha paperGamma ∨
      x₀ = driverEqMinus paperAlpha paperGamma)
    (hτ0 : 0 ≤ τ)
    (hz : driverCharPoly paperMu paperAlpha x₀ paperGamma τ
      ((driverCrossFreqMinus paperMu paperAlpha x₀ paperGamma : ℂ) * Complex.I) = 0) :
    (27 / 10 : ℝ) < τ ∧ driverCritTau paperMu paperAlpha x₀ paperGamma < τ := by
  have hk := paperDriverLinearStiffness_eq hx
  have hfb := paperDriverFreqBounds hx
  set ω := driverCrossFreqMinus paperMu paperAlpha x₀ paperGamma
  have hω_pos : 0 < ω := by linarith [hfb.2.2.1]
  have hω_hi : ω < (17322 / 10000 : ℝ) := hfb.2.2.2
  have hω2_hi : ω ^ 2 < (17322 / 10000 : ℝ) ^ 2 := by nlinarith
  obtain ⟨hcos_eq, hsin_eq⟩ := (driverCharPoly_purelyImag_iff paperMu paperAlpha x₀
    paperGamma τ ω).mp hz
  rw [hk, paperGamma_def] at hcos_eq
  rw [paperMu_def, paperGamma_def] at hsin_eq
  have hcos_pos : 0 < Real.cos (ω * τ) := by linarith
  have hsin_neg : Real.sin (ω * τ) < 0 := by linarith
  have hgt_pi : Real.pi < ω * τ := by
    by_contra! hle
    have hnn := Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg hω_pos.le hτ0, hle⟩
    linarith
  have hgt_3pi2 : 3 * Real.pi / 2 < ω * τ := by
    by_contra! hle
    have hmem : ω * τ - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcos_nn : 0 ≤ Real.cos (ω * τ - Real.pi) := Real.cos_nonneg_of_mem_Icc hmem
    have hid : Real.cos (ω * τ - Real.pi) = -Real.cos (ω * τ) := by
      rw [Real.cos_sub_pi]
    linarith
  have hτ_gt : (27 / 10 : ℝ) < τ := by
    have hpi := Real.pi_gt_d6
    rw [← sub_pos] at hgt_3pi2 ⊢
    nlinarith
  have hcrit_hi := (paperDriverCritTau_bounds hx).2
  exact ⟨hτ_gt, by linarith⟩

/-- **Unconditional positive saddle characteristic root at `x₀ = 0`**: for all `α < 0`, `γ ≤ 0`
(`α + γ < 0`), every damping `μ`, and every delay `τ ≥ 0`, the linearized characteristic
equation at the origin `(0, 0)` has a strictly positive real root `r > 0`. -/
theorem exists_pos_driverCharPoly_zero_eq (μ : ℝ) {α γ τ : ℝ} (hkg : α + γ < 0) (hτ : 0 ≤ τ) :
    ∃ r : ℝ, 0 < r ∧ driverCharPoly μ α 0 γ τ (r : ℂ) = 0 := by
  have h := exists_pos_of_delayedCharPoly_eq_zero_of_add_neg μ hkg hτ
  simpa only [driverCharPoly_apply, driverLinearStiffness_zero] using h

/-- At the standing paper parameters `(paperMu, paperAlpha, paperGamma)`, every delay `τ ≥ 0`
admits a strictly positive real characteristic root at the origin `x₀ = 0`. -/
theorem exists_pos_paperDriverCharPoly_zero_eq {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ r : ℝ, 0 < r ∧ driverCharPoly paperMu paperAlpha 0 paperGamma τ (r : ℂ) = 0 := by
  refine exists_pos_driverCharPoly_zero_eq paperMu ?_ hτ
  rw [paperAlpha_def, paperGamma_def]
  norm_num

end SpectralStabilityAndBifurcation

end Papers.arxiv_2309_07512

end
