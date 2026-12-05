/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Kaslik, Emanuel-Attila Kokovics, Anca
   Radulescu, "Stability of coupled Wilson-Cowan systems with distributed delays",
   arXiv:2307.06628, https://arxiv.org/abs/2307.06628. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2307_06628.NoDelayAndGeneral

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hopf Bifurcation Analysis for Coupled Wilson–Cowan Systems

Formalization of the Section 3.2 Hopf bifurcation analysis in Kaslik–Kökövics–Rădulescu
(`arXiv:2307.06628`, `main2.tex` lines 277–385) under standard Lean axioms:

1. **Polar representation and Case 1 (`β ≥ α² / 4`)**:
   `wcQ_pureImag_polar`, `hopf_case1_iff` (`\eqref{Q_polar}`, `\eqref{ttau_case1}`,
   `\eqref{omega_case1}`).
2. **Case 2 (`β < α² / 4`) and Subcases (i)–(iii)**:
   `quadRootMinus`, `quadRootPlus`, `wcQ_pureImag_of_tan`, `hopf_case2_roots`,
   `hopf_case2_polar_of_eq_minus`, `hopf_case2_subcases`, and
   `thm_case2_i_delayIndep_stability` (`\eqref{ttau_case2}`, `\eqref{omega_case2}`).
3. **Transversality formulas and implicit-function crossing bridge**:
   `hopfTransversalityG`, `hasDerivAt_polar_imag`, `hopf_transversality_G_eq`,
   `hopf_transversality_formula` (`\eqref{transvers}`), `hopf_transversality_case1`
   (`\eqref{transers_case1}`), `hopf_transversality_case2` (`\eqref{transvers_case2}`),
   `thm_hopf_transverse_crossing_pos`, `thm_hopf_transverse_crossing_neg`, and
   `hopfBifurcation_witnesses`.

## Source correspondence

- `main2.tex` lines 277–385 (`\label{eq.quadratic.Q}` through `\label{transvers_case2}`).

## Formalization Notes

None in lines 277–385.
-/

public section

namespace Papers.arxiv_2307_06628

open Complex Filter MeasureTheory Set Topology

/-! ### 1. Polar Representation and Case 1 (`β ≥ α² / 4`) -/

private lemma exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma one_add_I_mul_polar (u : ℝ) :
    (1 : ℂ) + Complex.I * (u : ℂ) =
      ((Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.arctan u : ℂ)) := by
  have hpos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hne : (Real.sqrt (1 + u ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [exp_I_mul_ofReal, Real.cos_arctan, Real.sin_arctan]; push_cast; field_simp [hne]

private lemma polar_r_gt_one {ω ttau ρ : ℝ} (hω : 0 < ω) (httau : 0 < ttau)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : 1 < (1 + (ω / ttau) ^ 2) / ρ ^ 2 :=
  (one_lt_div (sq_pos_of_pos hρ0)).mpr <|
    lt_of_le_of_lt (by nlinarith : ρ ^ 2 ≤ 1) (by linarith [sq_pos_of_pos (div_pos hω httau)])

private lemma polar_norm_re_im {r ψ : ℝ} (hr : 0 < r) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ = r ∧
    ((r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))).re = r * Real.cos ψ ∧
    ((r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))).im = r * Real.sin ψ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_ofReal, mul_one,
      abs_of_pos hr]
  · rw [exp_I_mul_ofReal]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  · rw [exp_I_mul_ofReal]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, add_zero, zero_mul, one_mul, Complex.add_re, Complex.mul_re,
      sub_zero, zero_add]

/-- Polar representation of `wcQ Hhat ttau (I * ω)` when
`Hhat (I * ω) = ρ * exp (-I * θ)` (`\eqref{Q_polar}`). -/
theorem wcQ_pureImag_polar {Hhat : ℂ → ℂ} {ω ttau ρ θ : ℝ} (hρ : 0 < ρ) (httau : 0 < ttau)
    (hH : Hhat (Complex.I * (ω : ℂ)) = (ρ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) :
    wcQ Hhat ttau (Complex.I * (ω : ℂ)) =
      (((1 + (ω / ttau) ^ 2) / ρ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * (Real.arctan (ω / ttau) + θ) : ℝ) : ℂ)) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have httau_c : (ttau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr httau.ne'
  have hbase :
      (Complex.I * (ω : ℂ) + (ttau : ℂ)) / ((ttau : ℂ) * Hhat (Complex.I * (ω : ℂ))) =
        ((Real.sqrt (1 + (ω / ttau) ^ 2) / ρ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.arctan (ω / ttau) + θ : ℝ) : ℂ)) := by
    rw [hH]
    have hsplit : (Complex.I * (ω : ℂ) + (ttau : ℂ)) / ((ttau : ℂ) * ((ρ : ℂ) *
        Complex.exp (-(Complex.I * (θ : ℂ))))) =
        (((1 : ℂ) + Complex.I * ((ω / ttau : ℝ) : ℂ)) / (ρ : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [Complex.exp_neg]; push_cast; field_simp [httau_c, hρc]; ring
    rw [hsplit, one_add_I_mul_polar (ω / ttau), div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add,
      show Complex.I * (Real.arctan (ω / ttau) : ℂ) + Complex.I * (θ : ℂ) =
        Complex.I * ((Real.arctan (ω / ttau) + θ : ℝ) : ℂ) by push_cast; ring]
    push_cast; ring
  rw [wcQ_apply, hbase, mul_pow, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by positivity)]
  congr 1; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma quad_eq_zero_iff_re_norm_sq {Q : ℂ} {α β : ℝ} (hdisc : α ^ 2 / 4 ≤ β) :
    Q ^ 2 - (α : ℂ) * Q + (β : ℂ) = 0 ↔ 2 * Q.re = α ∧ ‖Q‖ ^ 2 = β := by
  constructor
  · intro hQ
    have hre := congrArg Complex.re hQ; have him := congrArg Complex.im hQ
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
    by_cases hQim : Q.im = 0
    · have hsq : (Q.re - α / 2) ^ 2 + (β - α ^ 2 / 4) = 0 := by nlinarith [hre]
      have h1 : Q.re - α / 2 = 0 := by nlinarith [sq_nonneg (Q.re - α / 2)]
      refine ⟨by linarith, ?_⟩
      rw [Complex.sq_norm, Complex.normSq_apply, hQim, mul_zero, add_zero]
      nlinarith [sq_nonneg (Q.re - α / 2)]
    · have h2re : 2 * Q.re = α := by
        linarith [(mul_eq_zero_iff_right hQim).mp (by linarith : (2 * Q.re - α) * Q.im = 0)]
      refine ⟨h2re, ?_⟩
      rw [Complex.sq_norm, Complex.normSq_apply]; linear_combination -hre + Q.re * h2re
  · rintro ⟨h2re, hnorm⟩
    rw [Complex.sq_norm, Complex.normSq_apply] at hnorm
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
      rw [← h2re, ← hnorm]; ring
    · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
      rw [← h2re]; ring

/-- **Case 1 (`β ≥ α² / 4`) Hopf root equivalence** (`\eqref{ttau_case1}`, `\eqref{omega_case1}`):
characterizes pure imaginary roots `I * ω` (`ω > 0`) of `wcNormCharF Hhat ttau α β` in terms of
`β > 1`, `√β * ρ² - 1 > 0`, the critical delay formula, and the cosine frequency equation. -/
theorem hopf_case1_iff {Hhat : ℂ → ℂ} {α β ω ttau ρ θ : ℝ} (hdisc : α ^ 2 / 4 ≤ β)
    (hω : 0 < ω) (httau : 0 < ttau) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH : Hhat (Complex.I * (ω : ℂ)) = (ρ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) :
    wcNormCharF Hhat ttau α β (Complex.I * (ω : ℂ)) = 0 ↔
      1 < β ∧ 0 < Real.sqrt β * ρ ^ 2 - 1 ∧
      ttau = ω / Real.sqrt (Real.sqrt β * ρ ^ 2 - 1) ∧
      Real.cos (2 * (Real.arctan (Real.sqrt (Real.sqrt β * ρ ^ 2 - 1)) + θ)) =
        α / (2 * Real.sqrt β) := by
  set Q := wcQ Hhat ttau (Complex.I * (ω : ℂ))
  set r : ℝ := (1 + (ω / ttau) ^ 2) / ρ ^ 2
  set ψ : ℝ := 2 * (Real.arctan (ω / ttau) + θ)
  have hr_gt1 : 1 < r := polar_r_gt_one hω httau hρ0 hρ1
  obtain ⟨hQ_norm, hQ_re, _⟩ := polar_norm_re_im (ψ := ψ) (by linarith : 0 < r)
  rw [← wcQ_pureImag_polar hρ0 httau hH] at hQ_norm hQ_re
  rw [wcNormCharF_apply, quad_eq_zero_iff_re_norm_sq hdisc, hQ_norm, hQ_re]
  constructor
  · rintro ⟨h2re, hr2⟩
    have hβ_gt1 : 1 < β := by nlinarith
    have hr_eq : r = Real.sqrt β := by rw [← hr2, Real.sqrt_sq (by linarith)]
    have hdiv_eq : (ω / ttau) ^ 2 = Real.sqrt β * ρ ^ 2 - 1 := by
      dsimp only [r] at hr_eq
      field_simp [(sq_pos_of_pos hρ0).ne'] at hr_eq; field_simp [httau.ne']; linarith [hr_eq]
    have hrad_pos : 0 < Real.sqrt β * ρ ^ 2 - 1 := hdiv_eq ▸ sq_pos_of_pos (div_pos hω httau)
    have hrad_sqrt : ω / ttau = Real.sqrt (Real.sqrt β * ρ ^ 2 - 1) := by
      rw [← hdiv_eq, Real.sqrt_sq (div_pos hω httau).le]
    have httau_eq : ttau = ω / Real.sqrt (Real.sqrt β * ρ ^ 2 - 1) := by
      rw [← hrad_sqrt]; field_simp [httau.ne', hω.ne']
    have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
    have hcos_eq : Real.cos ψ = α / (2 * Real.sqrt β) := by
      rw [hr_eq] at h2re; field_simp [hsqrtβ_pos.ne']; linarith
    exact ⟨hβ_gt1, hrad_pos, httau_eq, by simpa only [ψ, hrad_sqrt] using hcos_eq⟩
  · rintro ⟨hβ_gt1, hrad_pos, httau_eq, hcos⟩
    have hrad_sqrt : ω / ttau = Real.sqrt (Real.sqrt β * ρ ^ 2 - 1) := by
      rw [httau_eq]; field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']
    have hr_eq : r = Real.sqrt β := by
      dsimp only [r]; rw [hrad_sqrt, Real.sq_sqrt hrad_pos.le]
      field_simp [(sq_pos_of_pos hρ0).ne']; ring
    have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
    have hcos' : Real.cos ψ = α / (2 * Real.sqrt β) := by simpa only [ψ, hrad_sqrt] using hcos
    exact ⟨by rw [hr_eq, hcos']; field_simp [hsqrtβ_pos.ne'],
      by rw [hr_eq, Real.sq_sqrt (by linarith)]⟩

/-! ### 2. Case 2 (`β < α² / 4`), Subcases (i)–(iii), and Delay-Independent Stability -/

/-- Smaller real root `(α - √(α² - 4β)) / 2` of `Q² - α Q + β = 0` for `β < α² / 4`. -/
@[expose] noncomputable def quadRootMinus (α β : ℝ) : ℝ :=
  (α - Real.sqrt (α ^ 2 - 4 * β)) / 2

/-- Definitional unfolding of `quadRootMinus`. -/
lemma quadRootMinus_def (α β : ℝ) :
    quadRootMinus α β = (α - Real.sqrt (α ^ 2 - 4 * β)) / 2 := rfl

/-- Larger real root `(α + √(α² - 4β)) / 2` of `Q² - α Q + β = 0` for `β < α² / 4`. -/
@[expose] noncomputable def quadRootPlus (α β : ℝ) : ℝ :=
  (α + Real.sqrt (α ^ 2 - 4 * β)) / 2

/-- Definitional unfolding of `quadRootPlus`. -/
lemma quadRootPlus_def (α β : ℝ) :
    quadRootPlus α β = (α + Real.sqrt (α ^ 2 - 4 * β)) / 2 := rfl

private lemma quadRoot_factor {α β : ℝ} (hdisc : β < α ^ 2 / 4) (Q : ℂ) :
    Q ^ 2 - (α : ℂ) * Q + (β : ℂ) =
      (Q - (quadRootMinus α β : ℂ)) * (Q - (quadRootPlus α β : ℂ)) := by
  have hsum : (quadRootMinus α β : ℂ) + (quadRootPlus α β : ℂ) = (α : ℂ) := by
    exact_mod_cast (by rw [quadRootMinus_def, quadRootPlus_def]; ring :
      quadRootMinus α β + quadRootPlus α β = α)
  have hprod : (quadRootMinus α β : ℂ) * (quadRootPlus α β : ℂ) = (β : ℂ) := by
    exact_mod_cast (by
      rw [quadRootMinus_def, quadRootPlus_def]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ α ^ 2 - 4 * β)] :
      quadRootMinus α β * quadRootPlus α β = β)
  linear_combination (Q * hsum) - hprod

private lemma quadRootMinus_lt_quadRootPlus {α β : ℝ} (hdisc : β < α ^ 2 / 4) :
    quadRootMinus α β < quadRootPlus α β := by
  have hD : 0 < Real.sqrt (α ^ 2 - 4 * β) := Real.sqrt_pos.mpr (by linarith)
  rw [quadRootMinus_def, quadRootPlus_def]; linarith

private lemma quadRootPlus_lt_one {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : β < α ^ 2 / 4) : quadRootPlus α β < 1 := by
  rw [inNoDelayStabilityRegion_iff] at hS
  have hs_lt : Real.sqrt (α ^ 2 - 4 * β) < 2 - α := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ α ^ 2 - 4 * β),
      Real.sqrt_nonneg (α ^ 2 - 4 * β), hS.1, hS.2.1]
  rw [quadRootPlus_def]; linarith

/-- Relates `ttau = ω * tan θ` (`0 < tan θ`) to real negative `wcQ` (`\eqref{ttau_case2}`). -/
theorem wcQ_pureImag_of_tan {Hhat : ℂ → ℂ} {ω ttau ρ θ : ℝ} (hρ : 0 < ρ) (hω : 0 < ω)
    (htan : 0 < Real.tan θ) (httau : ttau = ω * Real.tan θ)
    (hH : Hhat (Complex.I * (ω : ℂ)) = (ρ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) :
    0 < ttau ∧ Real.sin θ ≠ 0 ∧ Real.cos θ ≠ 0 ∧
      wcQ Hhat ttau (Complex.I * (ω : ℂ)) = ((-1 / (ρ ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ) := by
  have httau_pos : 0 < ttau := httau ▸ mul_pos hω htan
  have hcos : Real.cos θ ≠ 0 := fun hc ↦ by
    rw [Real.tan_eq_sin_div_cos, hc, div_zero] at htan; exact lt_irrefl 0 htan
  have hsin : Real.sin θ ≠ 0 := fun hs ↦ by
    rw [Real.tan_eq_sin_div_cos, hs, zero_div] at htan; exact lt_irrefl 0 htan
  have hcot : ω / ttau = Real.cos θ / Real.sin θ := by
    rw [httau, Real.tan_eq_sin_div_cos]; field_simp [hω.ne', hcos, hsin]
  have hcos_sum : Real.cos (Real.arctan (ω / ttau) + θ) = 0 := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, hcot]
    have hsq : Real.sqrt (1 + (Real.cos θ / Real.sin θ) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq, hsin]; ring
  have hexp_neg : Complex.exp (Complex.I * ((2 * (Real.arctan (ω / ttau) + θ) : ℝ) : ℂ)) =
      -1 := by
    rw [exp_I_mul_ofReal, Real.cos_two_mul, Real.sin_two_mul, hcos_sum]; push_cast; norm_num
  have hnorm_eq : (1 + (ω / ttau) ^ 2) / ρ ^ 2 = 1 / (ρ ^ 2 * Real.sin θ ^ 2) := by
    rw [hcot]; have := Real.sin_sq_add_cos_sq θ; field_simp [hρ.ne', hsin]; linarith
  refine ⟨httau_pos, hsin, hcos, ?_⟩
  rw [wcQ_pureImag_polar hρ httau_pos hH, hexp_neg, hnorm_eq]; push_cast; ring

/-- **Case 2 (`β < α² / 4`) Hopf root characterization**: inside `inNoDelayStabilityRegion α β`,
any pure imaginary root `I * ω` (`ω > 0`) forces `wcQ` to equal `quadRootMinus α β` or
`quadRootPlus α β` with `re < -1`, `0 < tan θ`, `ttau = ω * tan θ`, and
`-1 / (ρ² sin² θ) = (wcQ Hhat ttau (I * ω)).re`. -/
theorem hopf_case2_roots {Hhat : ℂ → ℂ} {α β ω ttau ρ θ : ℝ}
    (hS : inNoDelayStabilityRegion α β) (hdisc : β < α ^ 2 / 4)
    (hω : 0 < ω) (httau : 0 < ttau) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH : Hhat (Complex.I * (ω : ℂ)) = (ρ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))))
    (hF : wcNormCharF Hhat ttau α β (Complex.I * (ω : ℂ)) = 0) :
    (quadRootMinus α β < quadRootPlus α β ∧ quadRootPlus α β < 1) ∧
    (wcQ Hhat ttau (Complex.I * (ω : ℂ)) = ((quadRootMinus α β : ℝ) : ℂ) ∨
      wcQ Hhat ttau (Complex.I * (ω : ℂ)) = ((quadRootPlus α β : ℝ) : ℂ)) ∧
    (wcQ Hhat ttau (Complex.I * (ω : ℂ))).re < -1 ∧
    Real.cos θ ≠ 0 ∧ 0 < Real.tan θ ∧ ttau = ω * Real.tan θ ∧
    -1 / (ρ ^ 2 * Real.sin θ ^ 2) = (wcQ Hhat ttau (Complex.I * (ω : ℂ))).re := by
  set Q := wcQ Hhat ttau (Complex.I * (ω : ℂ))
  have hroots_lt : quadRootMinus α β < quadRootPlus α β ∧ quadRootPlus α β < 1 :=
    ⟨quadRootMinus_lt_quadRootPlus hdisc, quadRootPlus_lt_one hS hdisc⟩
  have hQ_disj : Q = (quadRootMinus α β : ℂ) ∨ Q = (quadRootPlus α β : ℂ) := by
    rw [wcNormCharF_apply, quadRoot_factor hdisc Q, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hF
    exact hF
  set r : ℝ := (1 + (ω / ttau) ^ 2) / ρ ^ 2
  set φ : ℝ := Real.arctan (ω / ttau); set ψ : ℝ := 2 * (φ + θ)
  have hr_gt1 : 1 < r := polar_r_gt_one hω httau hρ0 hρ1
  obtain ⟨hQ_norm, hQ_re_eq, hQ_im_eq⟩ := polar_norm_re_im (ψ := ψ) (by linarith : 0 < r)
  rw [← wcQ_pureImag_polar hρ0 httau hH] at hQ_norm hQ_re_eq hQ_im_eq
  have hQ_im : Q.im = 0 := by rcases hQ_disj with h | h <;> simp [h]
  have hQ_re_lt1 : Q.re < 1 := by
    rcases hQ_disj with h | h <;> rw [h, Complex.ofReal_re] <;>
      linarith [hroots_lt.1, hroots_lt.2]
  have hQ_abs : |Q.re| = r := by
    rw [← hQ_norm, Complex.norm_eq_sqrt_sq_add_sq, hQ_im, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs]
  have hQ_re_lt_neg1 : Q.re < -1 := by
    rcases abs_cases Q.re with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hsin_zero : Real.sin ψ = 0 :=
    (mul_eq_zero.mp (by linarith : r * Real.sin ψ = 0)).resolve_left (by linarith)
  have hcos_neg1 : Real.cos ψ = -1 := by
    have hcos_neg : Real.cos ψ < 0 := by nlinarith
    have hsq := Real.sin_sq_add_cos_sq ψ
    rw [hsin_zero, zero_pow two_ne_zero, zero_add] at hsq; nlinarith
  have hcos_sum : Real.cos (φ + θ) = 0 := by nlinarith [Real.cos_two_mul (φ + θ)]
  have hcos_add := Real.cos_add φ θ; rw [hcos_sum] at hcos_add
  have hsqrt_pos : 0 < Real.sqrt (1 + (ω / ttau) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsin_φ_pos : 0 < Real.sin φ := by
    rw [Real.sin_arctan]; exact div_pos (div_pos hω httau) hsqrt_pos
  have hcosθ : Real.cos θ ≠ 0 := fun hc ↦ by
    rw [hc, mul_zero, zero_sub] at hcos_add
    have hsinθ : Real.sin θ = 0 :=
      (mul_eq_zero.mp (by linarith : Real.sin φ * Real.sin θ = 0)).resolve_left hsin_φ_pos.ne'
    have := Real.sin_sq_add_cos_sq θ; rw [hc, hsinθ] at this; norm_num at this
  have htan_eq : Real.tan θ = ttau / ω := by
    rw [Real.tan_eq_sin_div_cos]
    have hcs : Real.cos φ * Real.cos θ = Real.sin φ * Real.sin θ := by linarith
    rw [Real.cos_arctan, Real.sin_arctan] at hcs
    field_simp [hsqrt_pos.ne', hcosθ, hω.ne', httau.ne'] at hcs ⊢; linarith
  have htan_pos : 0 < Real.tan θ := htan_eq ▸ div_pos httau hω
  have httau_eq : ttau = ω * Real.tan θ := by rw [htan_eq]; field_simp [hω.ne']
  obtain ⟨_, _, _, hQ_tan⟩ := wcQ_pureImag_of_tan hρ0 hω htan_pos httau_eq hH
  exact ⟨hroots_lt, hQ_disj, hQ_re_lt_neg1, hcosθ, htan_pos, httau_eq,
    by dsimp only [Q]; rw [hQ_tan, Complex.ofReal_re]⟩

/-- Polar equation `\eqref{omega_case2}` when `wcQ` equals `quadRootMinus α β`
(Cases 2(ii)–(iii)). -/
theorem hopf_case2_polar_of_eq_minus {Hhat : ℂ → ℂ} {α β ω ttau ρ θ : ℝ}
    (hS : inNoDelayStabilityRegion α β) (hdisc : β < α ^ 2 / 4)
    (hω : 0 < ω) (httau : 0 < ttau) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH : Hhat (Complex.I * (ω : ℂ)) = (ρ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))))
    (hF : wcNormCharF Hhat ttau α β (Complex.I * (ω : ℂ)) = 0)
    (hQm : wcQ Hhat ttau (Complex.I * (ω : ℂ)) = ((quadRootMinus α β : ℝ) : ℂ)) :
    |ρ * Real.sin θ| = Real.sqrt (2 / |α - Real.sqrt (α ^ 2 - 4 * β)|) ∧ 0 < Real.tan θ := by
  obtain ⟨_, _, hre_lt, _, htan, _, hdiv⟩ := hopf_case2_roots hS hdisc hω httau hρ0 hρ1 hH hF
  rw [hQm, Complex.ofReal_re] at hdiv hre_lt
  have hdiff_neg : α - Real.sqrt (α ^ 2 - 4 * β) < 0 := by
    rw [quadRootMinus_def] at hre_lt; linarith
  have hsin : Real.sin θ ≠ 0 := fun hs ↦ by
    rw [Real.tan_eq_sin_div_cos, hs, zero_div] at htan; exact lt_irrefl 0 htan
  have hsq_eq : (ρ * Real.sin θ) ^ 2 = 2 / |α - Real.sqrt (α ^ 2 - 4 * β)| := by
    rw [quadRootMinus_def] at hdiv; rw [abs_of_neg hdiff_neg]
    have h2 : ρ ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hρ0.ne') (pow_ne_zero 2 hsin)
    field_simp [h2, hdiff_neg.ne] at hdiv ⊢; linarith
  exact ⟨by rw [← Real.sqrt_sq_eq_abs (ρ * Real.sin θ), hsq_eq], htan⟩

/-- **Case 2 subcases (i)–(iii)** for `β < α² / 4` inside `inNoDelayStabilityRegion α β`:
(i) `1 + α + β > 0, -2 < α` forces `-1 < r₁ < r₂ < 1` and no Hopf root exists;
(ii) `1 + α + β > 0, α < -2` forces `r₁ < r₂ < -1`;
(iii) `1 + α + β < 0` forces `r₁ < -1 < r₂ < 1` and selects `r₁` for any Hopf root
(`\eqref{omega_case2}`). -/
theorem hopf_case2_subcases {Hhat : ℂ → ℂ} {α β ω ttau ρ θ : ℝ}
    (hS : inNoDelayStabilityRegion α β) (hdisc : β < α ^ 2 / 4)
    (hω : 0 < ω) (httau : 0 < ttau) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH : Hhat (Complex.I * (ω : ℂ)) = (ρ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) :
    (0 < 1 + α + β → -2 < α →
      (-1 < quadRootMinus α β ∧ quadRootMinus α β < quadRootPlus α β ∧
        quadRootPlus α β < 1) ∧
      wcNormCharF Hhat ttau α β (Complex.I * (ω : ℂ)) ≠ 0) ∧
    (0 < 1 + α + β → α < -2 →
      quadRootMinus α β < quadRootPlus α β ∧ quadRootPlus α β < -1) ∧
    (1 + α + β < 0 →
      (quadRootMinus α β < -1 ∧ -1 < quadRootPlus α β ∧ quadRootPlus α β < 1) ∧
      (wcNormCharF Hhat ttau α β (Complex.I * (ω : ℂ)) = 0 →
        wcQ Hhat ttau (Complex.I * (ω : ℂ)) = ((quadRootMinus α β : ℝ) : ℂ) ∧
        |ρ * Real.sin θ| = Real.sqrt (2 / |α - Real.sqrt (α ^ 2 - 4 * β)|))) := by
  have hD : 0 ≤ α ^ 2 - 4 * β := by linarith
  have hs_nn : 0 ≤ Real.sqrt (α ^ 2 - 4 * β) := Real.sqrt_nonneg _
  have hlt : quadRootMinus α β < quadRootPlus α β := quadRootMinus_lt_quadRootPlus hdisc
  have hlt1 : quadRootPlus α β < 1 := quadRootPlus_lt_one hS hdisc
  refine ⟨?_, ?_, ?_⟩
  · intro hP hα
    have hs_lt : Real.sqrt (α ^ 2 - 4 * β) < α + 2 := by nlinarith [Real.sq_sqrt hD]
    have hm_gt : -1 < quadRootMinus α β := by rw [quadRootMinus_def]; linarith
    refine ⟨⟨hm_gt, hlt, hlt1⟩, fun hF ↦ ?_⟩
    obtain ⟨_, hdisj, hre_lt, _⟩ := hopf_case2_roots hS hdisc hω httau hρ0 hρ1 hH hF
    rcases hdisj with h | h <;> rw [h, Complex.ofReal_re] at hre_lt <;> linarith
  · intro hP hα
    have hs_lt : Real.sqrt (α ^ 2 - 4 * β) < -2 - α := by nlinarith [Real.sq_sqrt hD]
    exact ⟨hlt, by rw [quadRootPlus_def]; linarith⟩
  · intro hP
    have hprod : (quadRootMinus α β + 1) * (quadRootPlus α β + 1) = 1 + α + β := by
      rw [quadRootMinus_def, quadRootPlus_def]; nlinarith [Real.sq_sqrt hD]
    have hm_lt : quadRootMinus α β < -1 := by nlinarith
    have hp_gt : -1 < quadRootPlus α β := by nlinarith
    refine ⟨⟨hm_lt, hp_gt, hlt1⟩, fun hF ↦ ?_⟩
    obtain ⟨_, hdisj, hre_lt, _⟩ := hopf_case2_roots hS hdisc hω httau hρ0 hρ1 hH hF
    have hQm : wcQ Hhat ttau (Complex.I * (ω : ℂ)) = ((quadRootMinus α β : ℝ) : ℂ) :=
      hdisj.resolve_right fun h ↦ by rw [h, Complex.ofReal_re] at hre_lt; linarith
    exact ⟨hQm, (hopf_case2_polar_of_eq_minus hS hdisc hω httau hρ0 hρ1 hH hF hQm).1⟩

/-- **Case 2(i) delay-independent stability**: for every delay kernel `μ`, `0 < τbar`,
`inNoDelayStabilityRegion α β`, `β < α² / 4`, `-2 < α`, and `1 + α + β > 0`, every root `z` of
`wcReducedCharExpr τbar α β (laplaceTransform μ z) z = 0` satisfies `z.re < 0`. -/
theorem thm_case2_i_delayIndep_stability {μ : Measure ℝ} (hμ : IsDelayKernel μ) {τbar α β : ℝ}
    (hτbar : 0 < τbar) (hS : inNoDelayStabilityRegion α β) (hdisc : β < α ^ 2 / 4)
    (hα : -2 < α) (hP : 0 < 1 + α + β) :
    ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform μ z) z = 0 → z.re < 0 := by
  rw [inNoDelayStabilityRegion_iff] at hS
  have hreg : inDelayIndepRegion α β := by
    rw [inDelayIndepRegion_iff]
    exact ⟨by linarith [(abs_lt.mpr ⟨by linarith, by linarith⟩ : |α| < β + 1)], by nlinarith⟩
  exact thm_delayIndep_stability_region hμ hτbar hreg

/-! ### 3. Hopf Transversality Formulas and IFT Crossing Bridge -/

/-- Auxiliary denominator factor
`G(ω) = 1 + (i ω + \tilde{τ}) (θ'(ω) + i ρ'(ω) / ρ(ω))` (`main2.tex` line 360). -/
@[expose] noncomputable def hopfTransversalityG (ω ttau ρ ρ' θ' : ℝ) : ℂ :=
  1 + (Complex.I * (ω : ℂ) + (ttau : ℂ)) * ((θ' : ℂ) + Complex.I * ((ρ' / ρ : ℝ) : ℂ))

/-- Definitional unfolding of `hopfTransversalityG`. -/
lemma hopfTransversalityG_def (ω ttau ρ ρ' θ' : ℝ) :
    hopfTransversalityG ω ttau ρ ρ' θ' =
      1 + (Complex.I * (ω : ℂ) + (ttau : ℂ)) * ((θ' : ℂ) + Complex.I * ((ρ' / ρ : ℝ) : ℂ)) :=
  rfl

/-- Derivative formula along the imaginary axis for polar representation
`Hhat (I * ω) = ρ ω * exp (-I * θ ω)` (`main2.tex` line 357). -/
theorem hasDerivAt_polar_imag {Hhat : ℂ → ℂ} {ρ θ : ℝ → ℝ} {ω₀ ρ' θ' : ℝ} {dH : ℂ}
    (hH_deriv : HasDerivAt Hhat dH (Complex.I * (ω₀ : ℂ)))
    (hρ_deriv : HasDerivAt ρ ρ' ω₀) (hθ_deriv : HasDerivAt θ θ' ω₀)
    (hpolar : ∀ᶠ (ω : ℝ) in 𝓝 ω₀,
      Hhat (Complex.I * (ω : ℂ)) = (ρ ω : ℂ) * Complex.exp (-(Complex.I * (θ ω : ℂ)))) :
    dH = -(((ρ ω₀ : ℂ) * (θ' : ℂ) + Complex.I * (ρ' : ℂ)) *
      Complex.exp (-(Complex.I * (θ ω₀ : ℂ)))) := by
  have hline : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I (ω₀ : ℂ) := by
    simpa only [mul_one] using! (hasDerivAt_id (ω₀ : ℂ)).const_mul Complex.I
  have hL := (hH_deriv.comp (ω₀ : ℂ) hline).comp_ofReal
  have hR := hρ_deriv.ofReal_comp.mul (hθ_deriv.ofReal_comp.const_mul Complex.I).neg.cexp
  have heq := (hL.congr_of_eventuallyEq (hpolar.mono fun _ h ↦ h.symm)).unique hR
  have hmul := congrArg (· * (-Complex.I)) heq
  calc dH = (dH * Complex.I) * (-Complex.I) := by
        rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    _ = -(((ρ ω₀ : ℂ) * (θ' : ℂ) + Complex.I * (ρ' : ℂ)) *
        Complex.exp (-(Complex.I * (θ ω₀ : ℂ)))) := by
        simp only [Pi.neg_apply] at hmul; rw [hmul]; ring_nf; rw [Complex.I_sq]; ring

/-- Algebraic equivalence between `1 - (I * ω₀ + ttau₀) * (dH / Hhat_val)` and
`hopfTransversalityG ω₀ ttau₀ ρ₀ ρ' θ'` (`main2.tex` line 358). -/
theorem hopf_transversality_G_eq {ω₀ ttau₀ ρ₀ θ₀ ρ' θ' : ℝ} (hρ₀ : ρ₀ ≠ 0) {Hhat_val dH : ℂ}
    (hH : Hhat_val = (ρ₀ : ℂ) * Complex.exp (-(Complex.I * (θ₀ : ℂ))))
    (hdH : dH = -(((ρ₀ : ℂ) * (θ' : ℂ) + Complex.I * (ρ' : ℂ)) *
      Complex.exp (-(Complex.I * (θ₀ : ℂ))))) :
    1 - (Complex.I * (ω₀ : ℂ) + (ttau₀ : ℂ)) * (dH / Hhat_val) =
      hopfTransversalityG ω₀ ttau₀ ρ₀ ρ' θ' := by
  have hρc : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀
  have hexp : Complex.exp (-(Complex.I * (θ₀ : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  rw [hopfTransversalityG_def, hH, hdH]; push_cast; field_simp [hρc, hexp]; ring

/-- **General Hopf transversality real-part formula** (`\eqref{transvers}`):
`Re ((I * ω₀) / (ttau₀ * G)) = (ω₀ / ttau₀) * ((ttau₀ * (ρ' / ρ₀) + ω₀ * θ') / ‖G‖²)`. -/
theorem hopf_transversality_formula {ω₀ ttau₀ ρ₀ ρ' θ' : ℝ}
    (httau₀ : 0 < ttau₀)
    {G : ℂ} (hG_def : G = hopfTransversalityG ω₀ ttau₀ ρ₀ ρ' θ') (hG : G ≠ 0) :
    ((Complex.I * (ω₀ : ℂ)) / ((ttau₀ : ℂ) * G)).re =
      (ω₀ / ttau₀) * ((ttau₀ * (ρ' / ρ₀) + ω₀ * θ') / ‖G‖ ^ 2) := by
  have httau_c : (ttau₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr httau₀.ne'
  have hGim : G.im = ttau₀ * (ρ' / ρ₀) + ω₀ * θ' := by
    rw [hG_def, hopfTransversalityG_def]
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.add_re,
      Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_zero, one_mul, add_zero, Complex.mul_re]
  have hdiv_eq : (Complex.I * (ω₀ : ℂ)) / ((ttau₀ : ℂ) * G) =
      ((ω₀ / ttau₀ : ℝ) : ℂ) * (Complex.I / G) := by
    push_cast; field_simp [httau_c, hG]
  rw [hdiv_eq, Complex.re_ofReal_mul, Complex.div_re, Complex.normSq_eq_norm_sq, hGim]
  simp only [Complex.I_re, Complex.I_im, zero_mul, zero_div, zero_add, one_mul]

/-- **Case 1 Hopf transversality formula** (`\eqref{transers_case1}`): rewrites the sign factor
in terms of the derivative of `ω ↦ arctan √(√β * ρ(ω)² - 1) + θ(ω)`. -/
theorem hopf_transversality_case1 {β ω₀ ttau₀ ρ₀ ρ' θ' : ℝ} {ρ θ : ℝ → ℝ} {G : ℂ}
    (hrad : 0 < Real.sqrt β * ρ₀ ^ 2 - 1)
    (httau₀ : ttau₀ = ω₀ / Real.sqrt (Real.sqrt β * ρ₀ ^ 2 - 1))
    (hρ_deriv : HasDerivAt ρ ρ' ω₀) (hθ_deriv : HasDerivAt θ θ' ω₀) (hρ₀ : ρ ω₀ = ρ₀) :
    (ω₀ / ttau₀) * ((ttau₀ * (ρ' / ρ₀) + ω₀ * θ') / ‖G‖ ^ 2) =
      (ω₀ ^ 2 / (ttau₀ * ‖G‖ ^ 2)) *
        deriv (fun ω ↦ Real.arctan (Real.sqrt (Real.sqrt β * (ρ ω) ^ 2 - 1)) + θ ω) ω₀ := by
  have hg : HasDerivAt (fun ω ↦ Real.sqrt β * (ρ ω) ^ 2 - 1)
      (Real.sqrt β * (2 * ρ₀ * ρ')) ω₀ := by
    simpa [hρ₀] using ((hρ_deriv.pow 2).const_mul (Real.sqrt β)).sub_const 1
  have hsqrt : HasDerivAt (fun ω ↦ Real.sqrt (Real.sqrt β * (ρ ω) ^ 2 - 1))
      ((Real.sqrt β * (2 * ρ₀ * ρ')) / (2 * Real.sqrt (Real.sqrt β * ρ₀ ^ 2 - 1))) ω₀ := by
    simpa [hρ₀] using hg.sqrt (by rw [hρ₀]; exact hrad.ne')
  have harctan : HasDerivAt (fun ω ↦ Real.arctan (Real.sqrt (Real.sqrt β * (ρ ω) ^ 2 - 1)))
      ((1 / (1 + (Real.sqrt (Real.sqrt β * ρ₀ ^ 2 - 1)) ^ 2)) *
        ((Real.sqrt β * (2 * ρ₀ * ρ')) / (2 * Real.sqrt (Real.sqrt β * ρ₀ ^ 2 - 1)))) ω₀ := by
    simpa [hρ₀] using hsqrt.arctan
  have hsum : deriv (fun ω ↦ Real.arctan (Real.sqrt (Real.sqrt β * (ρ ω) ^ 2 - 1)) + θ ω) ω₀ =
      (1 / (1 + (Real.sqrt (Real.sqrt β * ρ₀ ^ 2 - 1)) ^ 2)) *
        ((Real.sqrt β * (2 * ρ₀ * ρ')) / (2 * Real.sqrt (Real.sqrt β * ρ₀ ^ 2 - 1))) + θ' :=
    (harctan.add hθ_deriv).deriv
  have hρ₀_ne : ρ₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero, mul_zero] at hrad; linarith
  have hsqrtβ_ne : Real.sqrt β ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrad; linarith
  have hsqrt_rad_pos : 0 < Real.sqrt (Real.sqrt β * ρ₀ ^ 2 - 1) := Real.sqrt_pos.mpr hrad
  have hden_eq : 1 + (Real.sqrt (Real.sqrt β * ρ₀ ^ 2 - 1)) ^ 2 = Real.sqrt β * ρ₀ ^ 2 := by
    rw [Real.sq_sqrt hrad.le]; ring
  rw [hsum, hden_eq]
  by_cases hω₀ : ω₀ = 0
  · simp [hω₀, httau₀]
  · have httau_ne : ttau₀ ≠ 0 := httau₀ ▸ div_ne_zero hω₀ hsqrt_rad_pos.ne'
    rw [httau₀]; field_simp [hω₀, hρ₀_ne, hsqrtβ_ne, hsqrt_rad_pos.ne', httau_ne]

/-- **Case 2 Hopf transversality formula** (`\eqref{transvers_case2}`): rewrites the sign factor
in terms of the logarithmic derivative `(log |ρ(ω) sin θ(ω)|)'`. -/
theorem hopf_transversality_case2 {ω₀ ttau₀ ρ₀ ρ' θ₀ θ' : ℝ} {ρ θ : ℝ → ℝ} {G : ℂ}
    (hρ₀_pos : 0 < ρ₀) (htan : 0 < Real.tan θ₀) (hsin : Real.sin θ₀ ≠ 0)
    (hcos : Real.cos θ₀ ≠ 0) (httau₀ : ttau₀ = ω₀ * Real.tan θ₀)
    (hρ_deriv : HasDerivAt ρ ρ' ω₀) (hθ_deriv : HasDerivAt θ θ' ω₀)
    (hρ₀ : ρ ω₀ = ρ₀) (hθ₀ : θ ω₀ = θ₀) :
    (ω₀ / ttau₀) * ((ttau₀ * (ρ' / ρ₀) + ω₀ * θ') / ‖G‖ ^ 2) =
      (ω₀ / ‖G‖ ^ 2) * deriv (fun ω ↦ Real.log |ρ ω * Real.sin (θ ω)|) ω₀ := by
  have hprod_deriv : HasDerivAt (fun ω ↦ ρ ω * Real.sin (θ ω))
      (ρ' * Real.sin θ₀ + ρ₀ * (Real.cos θ₀ * θ')) ω₀ := by
    convert hρ_deriv.mul hθ_deriv.sin <;> simp only [hρ₀, hθ₀]
  have hlog_deriv : HasDerivAt (fun ω ↦ Real.log |ρ ω * Real.sin (θ ω)|)
      ((ρ' * Real.sin θ₀ + ρ₀ * (Real.cos θ₀ * θ')) / (ρ₀ * Real.sin θ₀)) ω₀ := by
    simpa only [Real.log_abs, hρ₀, hθ₀] using
      hprod_deriv.log (by rw [hρ₀, hθ₀]; exact mul_ne_zero hρ₀_pos.ne' hsin)
  rw [hlog_deriv.deriv]
  by_cases hω₀ : ω₀ = 0
  · simp [hω₀]
  · have httau_ne : ttau₀ ≠ 0 := httau₀ ▸ mul_ne_zero hω₀ htan.ne'
    rw [httau₀, Real.tan_eq_sin_div_cos]; field_simp [hω₀, hρ₀_pos.ne', hsin, hcos, httau_ne]

private lemma contDiffAt_wcNormCharF {Hhat : ℂ → ℂ} {s : Set ℂ} (hs_open : IsOpen s)
    {z₀ : ℂ} (hz₀s : z₀ ∈ s) (hH_diff : DifferentiableOn ℂ Hhat s) (hH_ne : Hhat z₀ ≠ 0)
    {ttau₀ : ℝ} (httau₀ : ttau₀ ≠ 0) (α β : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (fun ttau z ↦ wcNormCharF Hhat ttau α β z)) (ttau₀, z₀) := by
  have hH_cdR : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ Hhat p.2) (ttau₀, z₀) :=
    (((hH_diff.contDiffOn hs_open).contDiffAt
      (hs_open.mem_nhds hz₀s)).restrict_scalars ℝ).comp (ttau₀, z₀) contDiffAt_snd
  have hfst : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) (ttau₀, z₀) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (ttau₀, z₀) contDiffAt_fst
  have hden_ne : (ttau₀ : ℂ) * Hhat z₀ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr httau₀) hH_ne
  have hdiv : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ ((p.2 + (p.1 : ℂ)) * ((p.1 : ℂ) * Hhat p.2)⁻¹) ^ 2)
      (ttau₀, z₀) := by
    convert ((contDiffAt_snd.add hfst).mul ((hfst.mul hH_cdR).inv hden_ne)).pow 2
  have hQ : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ wcQ Hhat p.1 p.2) (ttau₀, z₀) := by
    simpa only [wcQ_apply, div_eq_mul_inv] using hdiv
  simpa only [Function.uncurry_def, wcNormCharF_apply] using
    ((hQ.pow 2).sub (contDiffAt_const.mul hQ)).add contDiffAt_const

private lemma hasDerivAt_wcNormCharF_z {Hhat : ℂ → ℂ} {ttau₀ α β : ℝ} {z₀ dH : ℂ}
    (httau₀ : ttau₀ ≠ 0) (hH_ne : Hhat z₀ ≠ 0) (hz_add : z₀ + (ttau₀ : ℂ) ≠ 0)
    (hHd : HasDerivAt Hhat dH z₀) :
    HasDerivAt (wcNormCharF Hhat ttau₀ α β)
      ((2 * wcQ Hhat ttau₀ z₀ - (α : ℂ)) * (2 * wcQ Hhat ttau₀ z₀ *
        ((1 - (z₀ + (ttau₀ : ℂ)) * (dH / Hhat z₀)) / (z₀ + (ttau₀ : ℂ))))) z₀ := by
  have httau_c : (ttau₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr httau₀
  have hden_ne : (ttau₀ : ℂ) * Hhat z₀ ≠ 0 := mul_ne_zero httau_c hH_ne
  have hquot : HasDerivAt (fun z : ℂ ↦ (z + (ttau₀ : ℂ)) / ((ttau₀ : ℂ) * Hhat z))
      (((z₀ + (ttau₀ : ℂ)) / ((ttau₀ : ℂ) * Hhat z₀)) *
        ((1 - (z₀ + (ttau₀ : ℂ)) * (dH / Hhat z₀)) / (z₀ + (ttau₀ : ℂ)))) z₀ := by
    refine (((hasDerivAt_id z₀).add_const _).div (hHd.const_mul _) hden_ne).congr_deriv ?_
    field_simp [httau_c, hH_ne, hz_add]; simp only [id_eq]; ring
  have hQ : HasDerivAt (wcQ Hhat ttau₀) (2 * wcQ Hhat ttau₀ z₀ *
      ((1 - (z₀ + (ttau₀ : ℂ)) * (dH / Hhat z₀)) / (z₀ + (ttau₀ : ℂ)))) z₀ := by
    refine ((hquot.pow 2).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (wcQ_apply Hhat ttau₀ z).symm)
    rw [wcQ_apply]; simp only [Nat.cast_ofNat]; ring
  refine (((hQ.pow 2).sub (hQ.const_mul (α : ℂ))).add_const (β : ℂ)).congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

private lemma hasDerivAt_wcNormCharF_ttau {Hhat : ℂ → ℂ} {ttau₀ α β : ℝ} {z₀ : ℂ}
    (httau₀ : ttau₀ ≠ 0) (hH_ne : Hhat z₀ ≠ 0) (hz_add : z₀ + (ttau₀ : ℂ) ≠ 0) :
    HasDerivAt (fun ttau : ℝ ↦ wcNormCharF Hhat ttau α β z₀)
      ((2 * wcQ Hhat ttau₀ z₀ - (α : ℂ)) *
        (-2 * wcQ Hhat ttau₀ z₀ * (z₀ / ((ttau₀ : ℂ) * (z₀ + (ttau₀ : ℂ)))))) ttau₀ := by
  have httau_c : (ttau₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr httau₀
  have hden_ne : (ttau₀ : ℂ) * Hhat z₀ ≠ 0 := mul_ne_zero httau_c hH_ne
  have hτ : HasDerivAt (fun ttau : ℝ ↦ (ttau : ℂ)) 1 ttau₀ := (hasDerivAt_id ttau₀).ofReal_comp
  have hquot : HasDerivAt (fun ttau : ℝ ↦ (z₀ + (ttau : ℂ)) / ((ttau : ℂ) * Hhat z₀))
      (((z₀ + (ttau₀ : ℂ)) / ((ttau₀ : ℂ) * Hhat z₀)) *
        (-z₀ / ((ttau₀ : ℂ) * (z₀ + (ttau₀ : ℂ))))) ttau₀ := by
    refine ((hτ.const_add z₀).div (hτ.mul_const _) hden_ne).congr_deriv ?_
    field_simp [httau_c, hH_ne, hz_add]; ring
  have hQ : HasDerivAt (fun ttau : ℝ ↦ wcQ Hhat ttau z₀)
      (-2 * wcQ Hhat ttau₀ z₀ * (z₀ / ((ttau₀ : ℂ) * (z₀ + (ttau₀ : ℂ))))) ttau₀ := by
    refine ((hquot.pow 2).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun ttau ↦ (wcQ_apply Hhat ttau z₀).symm)
    rw [wcQ_apply]; simp only [Nat.cast_ofNat]; ring
  refine (((hQ.pow 2).sub (hQ.const_mul (α : ℂ))).add_const (β : ℂ)).congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

private lemma wcNormCharF_crossing_aux {Hhat : ℂ → ℂ} {ω₀ ttau₀ : ℝ} (α : ℝ) {dH : ℂ}
    (httau₀ : 0 < ttau₀) (hH_ne : Hhat (Complex.I * (ω₀ : ℂ)) ≠ 0)
    (hQ_ne : 2 * wcQ Hhat ttau₀ (Complex.I * (ω₀ : ℂ)) - (α : ℂ) ≠ 0)
    (hG_ne : 1 - (Complex.I * (ω₀ : ℂ) + (ttau₀ : ℂ)) *
      (dH / Hhat (Complex.I * (ω₀ : ℂ))) ≠ 0) :
    let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
    let G : ℂ := 1 - (z₀ + (ttau₀ : ℂ)) * (dH / Hhat z₀)
    let dz : ℂ := (2 * wcQ Hhat ttau₀ z₀ - (α : ℂ)) * (2 * wcQ Hhat ttau₀ z₀ * (G / (z₀ + ttau₀)))
    let dτ : ℂ :=
      (2 * wcQ Hhat ttau₀ z₀ - (α : ℂ)) * (-2 * wcQ Hhat ttau₀ z₀ * (z₀ / (ttau₀ * (z₀ + ttau₀))))
    z₀ + (ttau₀ : ℂ) ≠ 0 ∧ dz ≠ 0 ∧ -(dτ / dz) = z₀ / ((ttau₀ : ℂ) * G) := by
  intro z₀ G dz dτ
  have hz_add : z₀ + (ttau₀ : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [z₀, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_add,
      Complex.zero_re] at hre
    linarith
  have hQ0_ne : wcQ Hhat ttau₀ z₀ ≠ 0 := by
    rw [wcQ_apply]; exact pow_ne_zero 2 (div_ne_zero hz_add
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr httau₀.ne') hH_ne))
  have hdz_ne : dz ≠ 0 :=
    mul_ne_zero hQ_ne (mul_ne_zero (mul_ne_zero two_ne_zero hQ0_ne) (div_ne_zero hG_ne hz_add))
  have httau_c : (ttau₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr httau₀.ne'
  have hratio : -(dτ / dz) = z₀ / ((ttau₀ : ℂ) * G) := by
    rw [← neg_div, div_eq_div_iff hdz_ne (mul_ne_zero httau_c hG_ne)]
    dsimp only [dτ, dz, G, z₀]; field_simp [hH_ne, hz_add, httau_c]
  exact ⟨hz_add, hdz_ne, hratio⟩

/-- **Positive-crossing Hopf implicit-function theorem**: if
`wcNormCharF Hhat ttau₀ α β (I * ω₀) = 0`, `2 * Q - α ≠ 0`,
`G = 1 - (I * ω₀ + ttau₀) * (dH / Hhat (I * ω₀)) ≠ 0`, and
`0 < Re ((I * ω₀) / (ttau₀ * G))`, then roots enter `{z | 0 < z.re}` for `ttau` arbitrarily close
above `ttau₀`. -/
theorem thm_hopf_transverse_crossing_pos {Hhat : ℂ → ℂ} {s : Set ℂ} (hs_open : IsOpen s)
    {ω₀ ttau₀ α β : ℝ} {dH : ℂ} (hz₀s : Complex.I * (ω₀ : ℂ) ∈ s)
    (hH_diff : DifferentiableOn ℂ Hhat s) (hH_ne : Hhat (Complex.I * (ω₀ : ℂ)) ≠ 0)
    (httau₀ : 0 < ttau₀)
    (hF0 : wcNormCharF Hhat ttau₀ α β (Complex.I * (ω₀ : ℂ)) = 0)
    (hQ_ne : 2 * wcQ Hhat ttau₀ (Complex.I * (ω₀ : ℂ)) - (α : ℂ) ≠ 0)
    (hHd : HasDerivAt Hhat dH (Complex.I * (ω₀ : ℂ)))
    (hG_ne : 1 - (Complex.I * (ω₀ : ℂ) + (ttau₀ : ℂ)) *
      (dH / Hhat (Complex.I * (ω₀ : ℂ))) ≠ 0)
    (hcross : 0 < ((Complex.I * (ω₀ : ℂ)) / ((ttau₀ : ℂ) *
      (1 - (Complex.I * (ω₀ : ℂ) + (ttau₀ : ℂ)) * (dH / Hhat (Complex.I * (ω₀ : ℂ)))))).re) :
    ∀ δ > 0, ∃ ttau ∈ Set.Ioo ttau₀ (ttau₀ + δ), ∃ z : ℂ,
      0 < z.re ∧ wcNormCharF Hhat ttau α β z = 0 := by
  obtain ⟨hz_add, hdz_ne, hratio⟩ := wcNormCharF_crossing_aux α httau₀ hH_ne hQ_ne hG_ne
  exact ODE.exists_root_re_pos_of_transverse_crossing
    (contDiffAt_wcNormCharF hs_open hz₀s hH_diff hH_ne httau₀.ne' α β)
    (hasDerivAt_wcNormCharF_z httau₀.ne' hH_ne hz_add hHd)
    (hasDerivAt_wcNormCharF_ttau httau₀.ne' hH_ne hz_add)
    hF0 hdz_ne (hratio.symm ▸ hcross)

/-- **Negative-crossing Hopf implicit-function theorem**: if
`Re ((I * ω₀) / (ttau₀ * G)) < 0`, then roots enter `{z | 0 < z.re}` for `ttau` arbitrarily close
below `ttau₀`. -/
theorem thm_hopf_transverse_crossing_neg {Hhat : ℂ → ℂ} {s : Set ℂ} (hs_open : IsOpen s)
    {ω₀ ttau₀ α β : ℝ} {dH : ℂ} (hz₀s : Complex.I * (ω₀ : ℂ) ∈ s)
    (hH_diff : DifferentiableOn ℂ Hhat s) (hH_ne : Hhat (Complex.I * (ω₀ : ℂ)) ≠ 0)
    (httau₀ : 0 < ttau₀)
    (hF0 : wcNormCharF Hhat ttau₀ α β (Complex.I * (ω₀ : ℂ)) = 0)
    (hQ_ne : 2 * wcQ Hhat ttau₀ (Complex.I * (ω₀ : ℂ)) - (α : ℂ) ≠ 0)
    (hHd : HasDerivAt Hhat dH (Complex.I * (ω₀ : ℂ)))
    (hG_ne : 1 - (Complex.I * (ω₀ : ℂ) + (ttau₀ : ℂ)) *
      (dH / Hhat (Complex.I * (ω₀ : ℂ))) ≠ 0)
    (hcross : ((Complex.I * (ω₀ : ℂ)) / ((ttau₀ : ℂ) *
      (1 - (Complex.I * (ω₀ : ℂ) + (ttau₀ : ℂ)) * (dH / Hhat (Complex.I * (ω₀ : ℂ)))))).re < 0) :
    ∀ δ > 0, ∃ ttau ∈ Set.Ioo (ttau₀ - δ) ttau₀, ∃ z : ℂ,
      0 < z.re ∧ wcNormCharF Hhat ttau α β z = 0 := by
  set z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  obtain ⟨hz_add, hdz_ne, hratio⟩ := wcNormCharF_crossing_aux α httau₀ hH_ne hQ_ne hG_ne
  set G : ℂ := 1 - (z₀ + (ttau₀ : ℂ)) * (dH / Hhat z₀)
  set dz : ℂ := (2 * wcQ Hhat ttau₀ z₀ - (α : ℂ)) * (2 * wcQ Hhat ttau₀ z₀ * (G / (z₀ + ttau₀)))
  set dτ : ℂ :=
    (2 * wcQ Hhat ttau₀ z₀ - (α : ℂ)) * (-2 * wcQ Hhat ttau₀ z₀ * (z₀ / (ttau₀ * (z₀ + ttau₀))))
  let qneg : ℝ → ℂ → ℂ := fun u z ↦ wcNormCharF Hhat (-u) α β z
  have hcd_neg : ContDiffAt ℝ 1 (Function.uncurry qneg) (-ttau₀, z₀) := by
    rw [show Function.uncurry qneg = (Function.uncurry (fun t z ↦ wcNormCharF Hhat t α β z)) ∘
      (fun p : ℝ × ℂ ↦ (-p.1, p.2)) from rfl, ContDiffAt]
    exact (contDiffAt_wcNormCharF hs_open hz₀s hH_diff hH_ne httau₀.ne' α β).comp_of_eq
      (-ttau₀, z₀) (contDiffAt_fst.neg.prodMk contDiffAt_snd) (Set.mapsTo_univ _ _) (by simp)
  have hqz : HasDerivAt (qneg (-ttau₀)) dz z₀ := by
    simpa only [qneg, neg_neg] using hasDerivAt_wcNormCharF_z httau₀.ne' hH_ne hz_add hHd
  have hqu : HasDerivAt (fun u : ℝ ↦ qneg u z₀) (-dτ) (-ttau₀) := by
    have hdτ0 := hasDerivAt_wcNormCharF_ttau (Hhat := Hhat) (α := α) (β := β)
      httau₀.ne' hH_ne hz_add
    simpa [qneg, Function.comp_def, dτ] using
      hdτ0.scomp_of_eq (-ttau₀) (hasDerivAt_id (-ttau₀)).neg (neg_neg ttau₀).symm
  have hq0 : qneg (-ttau₀) z₀ = 0 := by simpa [qneg] using hF0
  have hcross_neg : 0 < (-((-dτ) / dz)).re := by
    rw [show -((-dτ) / dz) = -(-(dτ / dz)) by ring, hratio, Complex.neg_re]
    exact neg_pos.mpr hcross
  intro δ hδ
  obtain ⟨u, hu, z, hz_re, hz_eq⟩ :=
    ODE.exists_root_re_pos_of_transverse_crossing hcd_neg hqz hqu hq0 hdz_ne hcross_neg δ hδ
  exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, z, hz_re, hz_eq⟩

/-- Non-vacuity witnesses for Section 3.2 Hopf bifurcation:
1. Case 1 Dirac transverse crossing at `(α, β) = (0, 4)`, `ω₀ = π / 2`, `ttau₀ = π / 2`.
2. Case 2(i) delay-independent stability at `(α, β) = (0, -1 / 2)` for every delay kernel `μ`. -/
theorem hopfBifurcation_witnesses :
    (∀ δ > 0, ∃ ttau ∈ Set.Ioo (Real.pi / 2) (Real.pi / 2 + δ), ∃ z : ℂ,
      0 < z.re ∧ wcNormCharF (fun w : ℂ ↦ Complex.exp (-w)) ttau 0 4 z = 0) ∧
    (∀ μ : Measure ℝ, IsDelayKernel μ → ∀ τbar > (0 : ℝ),
      ∀ z : ℂ, wcReducedCharExpr τbar 0 (-1 / 2) (laplaceTransform μ z) z = 0 → z.re < 0) := by
  refine ⟨?_, fun μ hμ τbar hτbar z hz ↦ thm_case2_i_delayIndep_stability hμ hτbar
    (by rw [inNoDelayStabilityRegion_iff]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) z hz⟩
  let Hhat : ℂ → ℂ := fun w ↦ Complex.exp (-w); let ω₀ : ℝ := Real.pi / 2
  have hω₀ : 0 < ω₀ := half_pos Real.pi_pos
  have hH_val : Hhat (Complex.I * (ω₀ : ℂ)) = -Complex.I := by
    dsimp only [Hhat, ω₀]
    rw [Complex.exp_neg, exp_I_mul_ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [inv_I]
  have hHd : HasDerivAt Hhat Complex.I (Complex.I * (ω₀ : ℂ)) := by
    simpa [Hhat, hH_val] using ((hasDerivAt_id (Complex.I * (ω₀ : ℂ))).neg).cexp
  have hQ : wcQ Hhat ω₀ (Complex.I * (ω₀ : ℂ)) = -2 * Complex.I := by
    rw [wcQ_apply, hH_val]
    have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
    have hdiv : (Complex.I * (ω₀ : ℂ) + (ω₀ : ℂ)) / ((ω₀ : ℂ) * (-Complex.I)) =
        -1 + Complex.I := by field_simp [hωc]; linear_combination -Complex.I_sq
    rw [hdiv]; ring_nf; rw [Complex.I_sq]; ring
  have hF0 : wcNormCharF Hhat ω₀ 0 4 (Complex.I * (ω₀ : ℂ)) = 0 := by
    rw [wcNormCharF_apply, hQ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hG_eq : 1 - (Complex.I * (ω₀ : ℂ) + (ω₀ : ℂ)) *
      (Complex.I / Hhat (Complex.I * (ω₀ : ℂ))) =
      ((1 + ω₀ : ℝ) : ℂ) + Complex.I * (ω₀ : ℂ) := by
    rw [hH_val, show Complex.I / (-Complex.I) = -1 by field_simp [Complex.I_ne_zero]]
    push_cast; ring
  have hG_ne' : (((1 + ω₀ : ℝ) : ℂ) + Complex.I * (ω₀ : ℂ)) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hcross : 0 < ((Complex.I * (ω₀ : ℂ)) / ((ω₀ : ℂ) *
      (1 - (Complex.I * (ω₀ : ℂ) + (ω₀ : ℂ)) *
        (Complex.I / Hhat (Complex.I * (ω₀ : ℂ)))))).re := by
    rw [hG_eq, show (Complex.I * (ω₀ : ℂ)) /
        ((ω₀ : ℂ) * (((1 + ω₀ : ℝ) : ℂ) + Complex.I * (ω₀ : ℂ))) =
        Complex.I / (((1 + ω₀ : ℝ) : ℂ) + Complex.I * (ω₀ : ℂ)) by
      field_simp [Complex.ofReal_ne_zero.mpr hω₀.ne', hG_ne'], Complex.div_re]
    simp only [Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul, zero_div,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
    exact div_pos hω₀ (Complex.normSq_pos.mpr hG_ne')
  exact thm_hopf_transverse_crossing_pos isOpen_univ (mem_univ _)
    ((differentiable_id.neg.cexp).differentiableOn) (Complex.exp_ne_zero _)
    hω₀ hF0 (by rw [hQ]; simp) hHd (hG_eq.symm ▸ hG_ne') hcross

end Papers.arxiv_2307_06628
