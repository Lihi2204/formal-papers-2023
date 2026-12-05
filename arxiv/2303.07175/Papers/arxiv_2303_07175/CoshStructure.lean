/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Boltzmann Function, Cosh Dissipation Potential, and Binary-to-Ternary Reduction

Concrete analytic and algebraic building blocks for entropic cosh-gradient systems:

1. The relative Boltzmann entropy function `lambdaB` (`z * Real.log z - z + 1`),
   its nonnegativity, derivative, strict convexity, and exponential Legendre duality.
2. The cosh-type dual dissipation potential `coshDissip` (`4 * Real.cosh (ζ / 2) - 4`),
   its symmetry, derivative, strict convexity, and exact logarithmic square-root / fourth-root
   identities.
3. The binary-to-ternary mass-action reduction: effective rate `kappaEff`, algebraic steady-state
   elimination, exact two-cosh inner infimum `Wcosh`, fast-slow B-function `reactFastB`, exact
   `sSup`/`sInf` evaluation, BER structure identity, and exact recovery of the ternary reaction ODE
   gradient flow.

## Main declarations

* `lambdaB`, `lambdaB_nonneg`, `lambdaB_eq_zero_iff`, `hasDerivAt_lambdaB`,
  `strictConvexOn_lambdaB`, `convexOn_lambdaB`, `lambdaB_mul_le_add_exp_sub_one`,
  `lambdaB_mul_eq_add_exp_sub_one_iff`.
* `coshDissip`, `coshDissip_nonneg`, `coshDissip_eq_zero_iff`, `coshDissip_neg`,
  `hasDerivAt_coshDissip`, `strictConvexOn_coshDissip`, `coshDissip_log_eq`.
* `kappaEff`, `kappaEff_pos`, `kappaEff_lt`, `binaryReactionAlgebraicElim_iff`,
  `binaryReactionElim_eq`, `Wcosh`, `isLeast_coshDissip_add`, `sInf_coshDissip_add_eq`,
  `reactSlowE`, `reactFastRStar`, `reactFastB`, `reactEffRStar`, `sInf_reactFastB_eq`,
  `isGreatest_sInf_reactFastB`, `sSup_sInf_reactFastB_eq`, `reactBRed_eq_ber`,
  `hasGradientAt_reactSlowE`, `hasGradientAt_reactEffRStar`,
  `hasGradientAt_reactEffRStar_neg_grad_eq`.

## Source correspondence

Anchored to `NESS_saddle20231005.ltx`:
* Lines 530–532, `\eqref{eq:EBz.R*cosh}` (lines 1869–1870), `\eqref{eq:calI.MembRDS}`
  (lines 2544–2552): `lambdaB`, `coshDissip`, and `coshDissip_log_eq`.
* Subsection `\label{suBinaryTernaryReact}` (lines 1761–1944, `\eqref{eq:RRE.bin2.eps0}`,
  `\eqref{eq:RRE.ter}`, `\eqref{eq:EBz.R*cosh}`): binary-to-ternary algebraic elimination,
  `kappaEff`, `Wcosh`, `reactFastB`, `reactEffRStar`, and BER reduction.

## Formalization Notes

* Line 2550–2551 of `NESS_saddle20231005.ltx` prints
  $\mathsf{C}^*(\log\alpha) = (\alpha^{1/4} - \alpha^{-1/4})^2$, omitting a factor of `2`; the
  true identity $\mathsf{C}^*(\log\alpha) = 2(\alpha^{1/4} - \alpha^{-1/4})^2$ (which is the one
  actually used in `\eqref{eq:calI.MembRDS}` and the membrane reduction theorem) is proved in
  `coshDissip_log_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2303_07175

noncomputable section

/-! ### Boltzmann Function and Cosh Dissipation Potential -/

section BoltzmannAndCosh

/-- The relative Boltzmann entropy density `λ_B(z) = z * log z - z + 1`. -/
def lambdaB (z : ℝ) : ℝ := z * Real.log z - z + 1

theorem lambdaB_def (z : ℝ) : lambdaB z = z * Real.log z - z + 1 := rfl

private lemma lambdaB_eq_klFun (z : ℝ) : lambdaB z = InformationTheory.klFun z := by
  simp only [lambdaB, InformationTheory.klFun]; ring

@[simp, grind =]
theorem lambdaB_one : lambdaB 1 = 0 := by simp [lambdaB_def]

@[simp, grind =]
theorem lambdaB_zero : lambdaB 0 = 1 := by simp [lambdaB_def]

@[continuity, fun_prop]
theorem continuous_lambdaB : Continuous lambdaB := by
  simpa only [funext lambdaB_eq_klFun] using InformationTheory.continuous_klFun

/-- Nonnegativity of `lambdaB` on `[0, ∞)`. -/
theorem lambdaB_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ lambdaB z := by
  rw [lambdaB_eq_klFun]; exact InformationTheory.klFun_nonneg hz

/-- On `[0, ∞)`, `lambdaB z = 0` holds if and only if `z = 1`. -/
theorem lambdaB_eq_zero_iff {z : ℝ} (hz : 0 ≤ z) : lambdaB z = 0 ↔ z = 1 := by
  rw [lambdaB_eq_klFun]; exact InformationTheory.klFun_eq_zero_iff hz

/-- For `0 < z`, the derivative of `lambdaB` at `z` is `Real.log z`. -/
theorem hasDerivAt_lambdaB {z : ℝ} (hz : 0 < z) : HasDerivAt lambdaB (Real.log z) z := by
  simpa only [funext lambdaB_eq_klFun] using InformationTheory.hasDerivAt_klFun hz.ne'

/-- Strict convexity of `lambdaB` on `(0, ∞)`. -/
theorem strictConvexOn_lambdaB : StrictConvexOn ℝ (Set.Ioi 0) lambdaB := by
  have h : StrictConvexOn ℝ (Set.Ici 0) lambdaB := by
    simpa only [funext lambdaB_eq_klFun] using InformationTheory.strictConvexOn_klFun
  exact h.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- Convexity of `lambdaB` on `[0, ∞)`. -/
theorem convexOn_lambdaB : ConvexOn ℝ (Set.Ici 0) lambdaB := by
  simpa only [funext lambdaB_eq_klFun] using InformationTheory.convexOn_klFun

private lemma lambdaB_legendre_gap {z : ℝ} (hz : 0 ≤ z) (ζ : ℝ) :
    lambdaB z + (Real.exp ζ - 1) - z * ζ = Real.exp ζ * lambdaB (z / Real.exp ζ) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp [lambdaB_def]
  · have hexp := (Real.exp_pos ζ).ne'
    rw [lambdaB_def, lambdaB_def, Real.log_div hz_pos.ne' hexp, Real.log_exp]
    field_simp; ring

/-- Exponential Legendre–Fenchel inequality for `lambdaB` on `[0, ∞)`:
`z * ζ ≤ lambdaB z + (Real.exp ζ - 1)`. -/
theorem lambdaB_mul_le_add_exp_sub_one {z : ℝ} (hz : 0 ≤ z) (ζ : ℝ) :
    z * ζ ≤ lambdaB z + (Real.exp ζ - 1) := by
  have hgap : 0 ≤ Real.exp ζ * lambdaB (z / Real.exp ζ) :=
    mul_nonneg (Real.exp_pos ζ).le (lambdaB_nonneg (div_nonneg hz (Real.exp_pos ζ).le))
  linarith [lambdaB_legendre_gap hz ζ]

/-- Equality holds in the Legendre–Fenchel inequality for `lambdaB` on `[0, ∞)` if and only if
`z = Real.exp ζ`. -/
theorem lambdaB_mul_eq_add_exp_sub_one_iff {z : ℝ} (hz : 0 ≤ z) (ζ : ℝ) :
    z * ζ = lambdaB z + (Real.exp ζ - 1) ↔ z = Real.exp ζ := by
  have hdiv : 0 ≤ z / Real.exp ζ := div_nonneg hz (Real.exp_pos ζ).le
  have hexp : Real.exp ζ ≠ 0 := (Real.exp_pos ζ).ne'
  have hgap := lambdaB_legendre_gap hz ζ
  constructor
  · intro h
    have hmul : Real.exp ζ * lambdaB (z / Real.exp ζ) = 0 := by linarith
    have h1 : z / Real.exp ζ = 1 :=
      (lambdaB_eq_zero_iff hdiv).mp ((mul_eq_zero.mp hmul).resolve_left hexp)
    exact (div_eq_one_iff_eq hexp).mp h1
  · intro h; subst h; rw [div_self hexp, lambdaB_one, mul_zero] at hgap; linarith

/-- The cosh-type dual dissipation potential `C^*(ζ) = 4 * cosh (ζ / 2) - 4`. -/
def coshDissip (ζ : ℝ) : ℝ := 4 * Real.cosh (ζ / 2) - 4

theorem coshDissip_def (ζ : ℝ) : coshDissip ζ = 4 * Real.cosh (ζ / 2) - 4 := rfl

@[simp, grind =]
theorem coshDissip_zero : coshDissip 0 = 0 := by simp [coshDissip_def]

/-- Nonnegativity of `coshDissip` everywhere on `ℝ`. -/
theorem coshDissip_nonneg (ζ : ℝ) : 0 ≤ coshDissip ζ := by
  rw [coshDissip_def]; linarith [Real.one_le_cosh (ζ / 2)]

@[simp, grind =]
theorem coshDissip_eq_zero_iff (ζ : ℝ) : coshDissip ζ = 0 ↔ ζ = 0 := by
  rw [coshDissip_def, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hlt : ¬ 1 < Real.cosh (ζ / 2) := not_lt.mpr (by linarith)
  rw [Real.one_lt_cosh] at hlt
  push Not at hlt
  linarith

@[simp, grind =]
theorem coshDissip_neg (ζ : ℝ) : coshDissip (-ζ) = coshDissip ζ := by
  simp [coshDissip_def, neg_div, Real.cosh_neg]

@[continuity, fun_prop]
theorem continuous_coshDissip : Continuous coshDissip := by
  rw [funext coshDissip_def]
  fun_prop

/-- The derivative of `coshDissip` at `ζ` is `2 * Real.sinh (ζ / 2)`. -/
theorem hasDerivAt_coshDissip (ζ : ℝ) : HasDerivAt coshDissip (2 * Real.sinh (ζ / 2)) ζ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) ζ := (hasDerivAt_id ζ).div_const 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * Real.cosh (x / 2) - 4) (2 * Real.sinh (ζ / 2)) ζ := by
    have h := ((Real.hasDerivAt_cosh (ζ / 2)).comp ζ h1).const_mul 4 |>.sub_const 4
    rwa [show 4 * (Real.sinh (ζ / 2) * (1 / 2)) = 2 * Real.sinh (ζ / 2) by ring] at h
  exact h2

/-- Global strict convexity of `coshDissip`. -/
theorem strictConvexOn_coshDissip : StrictConvexOn ℝ Set.univ coshDissip := by
  refine StrictMono.strictConvexOn_univ_of_deriv continuous_coshDissip ?_
  have hderiv : deriv coshDissip = fun ζ ↦ 2 * Real.sinh (ζ / 2) :=
    funext fun ζ ↦ (hasDerivAt_coshDissip ζ).deriv
  rw [hderiv]
  exact fun a b hab ↦ mul_lt_mul_of_pos_left (Real.sinh_strictMono (by linarith)) two_pos

/-- Global convexity of `coshDissip`. -/
theorem convexOn_coshDissip : ConvexOn ℝ Set.univ coshDissip :=
  strictConvexOn_coshDissip.convexOn

/-- Square-root identity `coshDissip (log α) = 2 * (√α + (√α)⁻¹ - 2)` for `0 < α`. -/
theorem coshDissip_log_eq_sqrt {α : ℝ} (hα : 0 < α) :
    coshDissip (Real.log α) = 2 * (Real.sqrt α + (Real.sqrt α)⁻¹ - 2) := by
  rw [coshDissip_def, Real.cosh_eq]
  have h1 : Real.exp (Real.log α / 2) = Real.sqrt α := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hα]; ring_nf
  have h2 : Real.exp (-(Real.log α / 2)) = (Real.sqrt α)⁻¹ := by rw [Real.exp_neg, h1]
  rw [h1, h2]; ring

/-- Fourth-root square identity `coshDissip (log α) = 2 * (α ^ (1 / 4) - α ^ (-(1 / 4))) ^ 2`
for `0 < α`. -/
theorem coshDissip_log_eq_rpow {α : ℝ} (hα : 0 < α) :
    coshDissip (Real.log α) = 2 * (α ^ (1 / 4 : ℝ) - α ^ (-(1 / 4 : ℝ))) ^ 2 := by
  rw [coshDissip_log_eq_sqrt hα]
  have hsqrt : Real.sqrt α = (α ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hα.le]; norm_num
  have hinv : (Real.sqrt α)⁻¹ = (α ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα.le, ← Real.rpow_natCast, ← Real.rpow_mul hα.le]
    norm_num
  have hprod : α ^ (1 / 4 : ℝ) * α ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hα]; norm_num
  rw [hinv, hsqrt, sub_sq, mul_assoc 2, hprod]
  ring

/-- Combined logarithmic identities for `coshDissip (Real.log α)` when `0 < α`. -/
theorem coshDissip_log_eq {α : ℝ} (hα : 0 < α) :
    coshDissip (Real.log α) = 2 * (α ^ (1 / 4 : ℝ) - α ^ (-(1 / 4 : ℝ))) ^ 2 ∧
      coshDissip (Real.log α) = 2 * (Real.sqrt α + (Real.sqrt α)⁻¹ - 2) :=
  ⟨coshDissip_log_eq_rpow hα, coshDissip_log_eq_sqrt hα⟩

/-- Symmetrized flux-potential identity `√(x * y) * coshDissip (log (x / y)) = 2 * (√x - √y) ^ 2`
for `0 < x` and `0 < y`. -/
theorem sqrt_mul_coshDissip_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) * coshDissip (Real.log (x / y)) = 2 * (Real.sqrt x - Real.sqrt y) ^ 2 := by
  rw [coshDissip_log_eq_sqrt (div_pos hx hy), Real.sqrt_div hx.le, inv_div, Real.sqrt_mul hx.le,
    sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have hsx := (Real.sqrt_pos.mpr hx).ne'
  have hsy := (Real.sqrt_pos.mpr hy).ne'
  field_simp
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]; ring

private lemma sqrt_mul_two_sinh_half_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) * (2 * Real.sinh (Real.log (x / y) / 2)) = x - y := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (Real.log (x / y) / 2) = Real.sqrt x / Real.sqrt y := by
    rw [← Real.sqrt_div hx.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hx hy)]; ring_nf
  have h2 : Real.exp (-(Real.log (x / y) / 2)) = Real.sqrt y / Real.sqrt x := by
    rw [Real.exp_neg, h1, inv_div]
  rw [h1, h2, Real.sqrt_mul hx.le]
  have hsx := (Real.sqrt_pos.mpr hx).ne'
  have hsy := (Real.sqrt_pos.mpr hy).ne'
  field_simp
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

end BoltzmannAndCosh

/-! ### Binary Reactions Generate One Ternary Reaction -/

section BinaryTernaryReact

/-- Effective ternary reaction rate coefficient
`κ_eff(a) = κ₁ * κ₂ * a_* / (κ₁ * a_* + κ₂ * a)`. -/
def kappaEff (κ₁ κ₂ aStar a : ℝ) : ℝ := κ₁ * κ₂ * aStar / (κ₁ * aStar + κ₂ * a)

theorem kappaEff_def (κ₁ κ₂ aStar a : ℝ) :
    kappaEff κ₁ κ₂ aStar a = κ₁ * κ₂ * aStar / (κ₁ * aStar + κ₂ * a) := rfl

/-- Positivity of `kappaEff` for positive rates `κ₁, κ₂`, positive equilibrium `aStar`, and
nonnegative concentration `a`. -/
theorem kappaEff_pos {κ₁ κ₂ aStar a : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar)
    (ha : 0 ≤ a) : 0 < kappaEff κ₁ κ₂ aStar a :=
  div_pos (mul_pos (mul_pos hκ₁ hκ₂) haStar)
    (add_pos_of_pos_of_nonneg (mul_pos hκ₁ haStar) (mul_nonneg hκ₂.le ha))

/-- Strict upper bound `kappaEff κ₁ κ₂ aStar a < κ₂` when `κ₁, κ₂, aStar, a > 0`. -/
theorem kappaEff_lt {κ₁ κ₂ aStar a : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar)
    (ha : 0 < a) : kappaEff κ₁ κ₂ aStar a < κ₂ := by
  rw [kappaEff_def, div_lt_iff₀ (add_pos (mul_pos hκ₁ haStar) (mul_pos hκ₂ ha))]
  nlinarith [mul_pos (mul_pos hκ₂ hκ₂) ha]

/-- Characterization of the algebraic elimination equation for the fast intermediate species `w`
in the slow-fast binary-reaction DAE. -/
theorem binaryReactionAlgebraicElim_iff {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 ≤ a) :
    0 = -κ₁ * (w / wStar - a * b / (aStar * bStar)) +
        κ₂ * (c / cStar - a * w / (aStar * wStar)) ↔
      w = wStar * (κ₁ * (a * b / (aStar * bStar)) + κ₂ * (c / cStar)) /
        (κ₁ + κ₂ * (a / aStar)) := by
  have hden : 0 < κ₁ + κ₂ * (a / aStar) :=
    add_pos_of_pos_of_nonneg hκ₁ (mul_nonneg hκ₂.le (div_nonneg ha haStar.le))
  constructor
  · intro h
    rw [eq_div_iff hden.ne']
    have heq : κ₁ * (w / wStar) + κ₂ * (a * w / (aStar * wStar)) =
        κ₁ * (a * b / (aStar * bStar)) + κ₂ * (c / cStar) := by linarith
    have hw : w * (κ₁ + κ₂ * (a / aStar)) =
        wStar * (κ₁ * (w / wStar) + κ₂ * (a * w / (aStar * wStar))) := by
      field_simp [hwStar.ne', haStar.ne']
    rw [hw, heq]
  · intro h
    rw [h]
    field_simp [hwStar.ne', haStar.ne', hbStar.ne', hcStar.ne', hden.ne']
    ring

/-- Eliminating the fast intermediate species `w` reduces the slow-fast binary reaction vector field
to the ternary reaction `2A + B ⇌ C` with effective rate `kappaEff κ₁ κ₂ aStar a`. -/
theorem binaryReactionElim_eq {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 ≤ a)
    (halg : 0 = -κ₁ * (w / wStar - a * b / (aStar * bStar)) +
      κ₂ * (c / cStar - a * w / (aStar * wStar))) :
    (κ₁ * (w / wStar - a * b / (aStar * bStar))) • !₂[(1 : ℝ), 1, 0] +
        (κ₂ * (c / cStar - a * w / (aStar * wStar))) • !₂[(1 : ℝ), 0, -1] =
      (kappaEff κ₁ κ₂ aStar a * (c / cStar - a ^ 2 * b / (aStar ^ 2 * bStar))) •
        !₂[(2 : ℝ), 1, -1] := by
  have hw := (binaryReactionAlgebraicElim_iff hκ₁ hκ₂ haStar hbStar hcStar hwStar ha).mp halg
  have hden1 : 0 < κ₁ + κ₂ * (a / aStar) :=
    add_pos_of_pos_of_nonneg hκ₁ (mul_nonneg hκ₂.le (div_nonneg ha haStar.le))
  have hden2 : 0 < κ₁ * aStar + κ₂ * a :=
    add_pos_of_pos_of_nonneg (mul_pos hκ₁ haStar) (mul_nonneg hκ₂.le ha)
  have hflux1 : κ₁ * (w / wStar - a * b / (aStar * bStar)) =
      kappaEff κ₁ κ₂ aStar a * (c / cStar - a ^ 2 * b / (aStar ^ 2 * bStar)) := by
    rw [hw, kappaEff_def]
    field_simp [hwStar.ne', haStar.ne', hbStar.ne', hcStar.ne', hden1.ne', hden2.ne']
    ring
  have hflux2 : κ₂ * (c / cStar - a * w / (aStar * wStar)) =
      kappaEff κ₁ κ₂ aStar a * (c / cStar - a ^ 2 * b / (aStar ^ 2 * bStar)) := by linarith
  rw [hflux1, hflux2]
  ext i
  fin_cases i <;> simp
  ring

/-- Auxiliary square-root factor
`W(g, h, ρ) = √((g + h)^2 + (g * h / 2) * coshDissip ρ)` appearing in the two-cosh infimum. -/
def Wcosh (g h ρ : ℝ) : ℝ := Real.sqrt ((g + h) ^ 2 + (g * h / 2) * coshDissip ρ)

theorem Wcosh_def (g h ρ : ℝ) :
    Wcosh g h ρ = Real.sqrt ((g + h) ^ 2 + (g * h / 2) * coshDissip ρ) := rfl

theorem Wcosh_nonneg (g h ρ : ℝ) : 0 ≤ Wcosh g h ρ := Real.sqrt_nonneg _

theorem Wcosh_pos {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (ρ : ℝ) : 0 < Wcosh g h ρ := by
  rw [Wcosh_def, Real.sqrt_pos]
  have h1 : 0 < (g + h) ^ 2 := sq_pos_of_pos (add_pos hg hh)
  have h2 : 0 ≤ (g * h / 2) * coshDissip ρ :=
    mul_nonneg (div_nonneg (mul_nonneg hg.le hh.le) two_pos.le) (coshDissip_nonneg ρ)
  linarith

theorem Wcosh_sq {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (ρ : ℝ) :
    (Wcosh g h ρ) ^ 2 = (g + h) ^ 2 + (g * h / 2) * coshDissip ρ := by
  rw [Wcosh_def]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _)
    (mul_nonneg (div_nonneg (mul_nonneg hg hh) two_pos.le) (coshDissip_nonneg ρ)))

private lemma wcosh_sq_eq_mul (g h ρ : ℝ) :
    (g + h) ^ 2 + (g * h / 2) * coshDissip ρ =
      (g + h * Real.exp (-(ρ / 2))) * (g + h * Real.exp (ρ / 2)) := by
  rw [coshDissip_def, Real.cosh_eq]
  have hexp : Real.exp (-(ρ / 2)) * Real.exp (ρ / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show (g + h * Real.exp (-(ρ / 2))) * (g + h * Real.exp (ρ / 2)) =
      g ^ 2 + g * h * (Real.exp (ρ / 2) + Real.exp (-(ρ / 2))) +
        h ^ 2 * (Real.exp (-(ρ / 2)) * Real.exp (ρ / 2)) by ring, hexp]
  ring

private lemma coshDissip_add_identity {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (ρ ζ : ℝ) :
    g * coshDissip ζ + h * coshDissip (ρ - ζ) - (4 * Wcosh g h ρ - 4 * (g + h)) =
      2 * (Real.sqrt ((g + h * Real.exp (-(ρ / 2))) * Real.exp (ζ / 2)) -
        Real.sqrt ((g + h * Real.exp (ρ / 2)) * Real.exp (-(ζ / 2)))) ^ 2 := by
  set A := g + h * Real.exp (-(ρ / 2))
  set B := g + h * Real.exp (ρ / 2)
  have hA : 0 ≤ A := add_nonneg hg (mul_nonneg hh (Real.exp_pos _).le)
  have hB : 0 ≤ B := add_nonneg hg (mul_nonneg hh (Real.exp_pos _).le)
  have hAe : 0 ≤ A * Real.exp (ζ / 2) := mul_nonneg hA (Real.exp_pos _).le
  have hBe : 0 ≤ B * Real.exp (-(ζ / 2)) := mul_nonneg hB (Real.exp_pos _).le
  have hW : Wcosh g h ρ = Real.sqrt (A * B) := by rw [Wcosh_def, wcosh_sq_eq_mul]
  have hprod : Real.sqrt (A * Real.exp (ζ / 2)) * Real.sqrt (B * Real.exp (-(ζ / 2))) =
      Real.sqrt (A * B) := by
    rw [← Real.sqrt_mul hAe]
    congr 1
    calc
      A * Real.exp (ζ / 2) * (B * Real.exp (-(ζ / 2)))
          = A * B * (Real.exp (ζ / 2) * Real.exp (-(ζ / 2))) := by ring
      _ = A * B := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hcos : g * coshDissip ζ + h * coshDissip (ρ - ζ) + 4 * (g + h) =
      2 * (A * Real.exp (ζ / 2) + B * Real.exp (-(ζ / 2))) := by
    rw [coshDissip_def, coshDissip_def, Real.cosh_eq, Real.cosh_eq]
    have hsplit1 : Real.exp ((ρ - ζ) / 2) = Real.exp (ρ / 2) * Real.exp (-(ζ / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hsplit2 : Real.exp (-((ρ - ζ) / 2)) = Real.exp (-(ρ / 2)) * Real.exp (ζ / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit1, hsplit2]; dsimp [A, B]; ring
  rw [hW, show g * coshDissip ζ + h * coshDissip (ρ - ζ) - (4 * Real.sqrt (A * B) - 4 * (g + h)) =
      (g * coshDissip ζ + h * coshDissip (ρ - ζ) + 4 * (g + h)) - 4 * Real.sqrt (A * B) by ring,
    hcos, sub_sq, Real.sq_sqrt hAe, Real.sq_sqrt hBe, mul_assoc 2, hprod]
  ring

/-- Global lower bound for the two-cosh combination `g * coshDissip ζ + h * coshDissip (ρ - ζ)`. -/
theorem coshDissip_add_le {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (ρ ζ : ℝ) :
    4 * Wcosh g h ρ - 4 * (g + h) ≤ g * coshDissip ζ + h * coshDissip (ρ - ζ) := by
  have hsq : 0 ≤ 2 * (Real.sqrt ((g + h * Real.exp (-(ρ / 2))) * Real.exp (ζ / 2)) -
      Real.sqrt ((g + h * Real.exp (ρ / 2)) * Real.exp (-(ζ / 2)))) ^ 2 := by positivity
  linarith [coshDissip_add_identity hg hh ρ ζ]

/-- Explicit minimizer witness for the two-cosh infimum when `0 < g` and `0 < h`. -/
theorem coshDissip_add_minimizer_eq {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (ρ : ℝ) :
    let ζStar := Real.log ((g + h * Real.exp (ρ / 2)) / (g + h * Real.exp (-(ρ / 2))))
    g * coshDissip ζStar + h * coshDissip (ρ - ζStar) = 4 * Wcosh g h ρ - 4 * (g + h) := by
  intro ζStar
  set A := g + h * Real.exp (-(ρ / 2))
  set B := g + h * Real.exp (ρ / 2)
  have hA : 0 < A := add_pos hg (mul_pos hh (Real.exp_pos _))
  have hB : 0 < B := add_pos hg (mul_pos hh (Real.exp_pos _))
  have he_sq : Real.exp (ζStar / 2) ^ 2 = B / A := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (ζStar / 2) = ζStar by ring]
    exact Real.exp_log (div_pos hB hA)
  have he_neg_sq : Real.exp (-(ζStar / 2)) ^ 2 = A / B := by
    rw [Real.exp_neg, inv_pow, he_sq, inv_div]
  have hEq_base : A * Real.exp (ζStar / 2) = B * Real.exp (-(ζStar / 2)) := by
    refine (sq_eq_sq₀ (mul_pos hA (Real.exp_pos _)).le
      (mul_pos hB (Real.exp_pos _)).le).mp ?_
    rw [mul_pow, mul_pow, he_sq, he_neg_sq]
    field_simp [hA.ne', hB.ne']
  have hid := coshDissip_add_identity hg.le hh.le ρ ζStar
  rw [hEq_base, sub_self, sq, mul_zero, mul_zero, sub_eq_zero] at hid
  exact hid

/-- `IsLeast` characterization of the two-cosh infimum over `ℝ`. -/
theorem isLeast_coshDissip_add {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (ρ : ℝ) :
    IsLeast ((fun ζ : ℝ ↦ g * coshDissip ζ + h * coshDissip (ρ - ζ)) '' Set.univ)
      (4 * Wcosh g h ρ - 4 * (g + h)) := by
  refine ⟨⟨_, Set.mem_univ _, coshDissip_add_minimizer_eq hg hh ρ⟩, ?_⟩
  rintro _ ⟨ζ, -, rfl⟩
  exact coshDissip_add_le hg.le hh.le ρ ζ

/-- Exact formula for the two-cosh infimum over `ℝ`:
`sInf ((fun ζ ↦ g * coshDissip ζ + h * coshDissip (ρ - ζ)) '' Set.univ) =`
`4 * Wcosh g h ρ - 4 * (g + h)`. -/
theorem sInf_coshDissip_add_eq {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (ρ : ℝ) :
    sInf ((fun ζ : ℝ ↦ g * coshDissip ζ + h * coshDissip (ρ - ζ)) '' Set.univ) =
      4 * Wcosh g h ρ - 4 * (g + h) :=
  (isLeast_coshDissip_add hg hh ρ).csInf_eq

/-- Slow Boltzmann free energy `E(a, b, c) = a_* λ_B(a/a_*) + b_* λ_B(b/b_*) + c_* λ_B(c/c_*)`. -/
def reactSlowE (aStar bStar cStar a b c : ℝ) : ℝ :=
  lambdaB (a / aStar) * aStar + lambdaB (b / bStar) * bStar + lambdaB (c / cStar) * cStar

theorem reactSlowE_def (aStar bStar cStar a b c : ℝ) :
    reactSlowE aStar bStar cStar a b c =
      lambdaB (a / aStar) * aStar + lambdaB (b / bStar) * bStar +
        lambdaB (c / cStar) * cStar := rfl

/-- Rescaled dual dissipation potential `\ol\calR^*(U, w; Ξ, ζ)` for the two binary reactions. -/
def reactFastRStar (κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ : ℝ) : ℝ :=
  κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)) * coshDissip (ξ₁ + ξ₂ - ζ) +
    κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar)) * coshDissip (ξ₁ - ξ₃ + ζ)

theorem reactFastRStar_def (κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ : ℝ) :
    reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ =
      κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)) * coshDissip (ξ₁ + ξ₂ - ζ) +
        κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar)) * coshDissip (ξ₁ - ξ₃ + ζ) := rfl

/-- Fast-slow B-function `B(U, w; Ξ, ζ) = \ol\calR^*(U, w; Ξ, ζ) - \ol\calR^*(U, w; -DE(U), -De(w))`
for the two binary reactions. -/
def reactFastB (κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ : ℝ) : ℝ :=
  reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ -
    reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w
      (-Real.log (a / aStar)) (-Real.log (b / bStar)) (-Real.log (c / cStar))
      (-Real.log (w / wStar))

theorem reactFastB_def (κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ : ℝ) :
    reactFastB κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ =
      reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ -
        reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w
          (-Real.log (a / aStar)) (-Real.log (b / bStar)) (-Real.log (c / cStar))
          (-Real.log (w / wStar)) := rfl

/-- Effective ternary dual dissipation potential
`\calR_\eff^*(U, Ξ) = κ_eff(a) √(a^2 b c / (a_*^2 b_* c_*)) C^*(2ξ₁ + ξ₂ - ξ₃)`. -/
def reactEffRStar (κ₁ κ₂ aStar bStar cStar a b c ξ₁ ξ₂ ξ₃ : ℝ) : ℝ :=
  kappaEff κ₁ κ₂ aStar a * Real.sqrt (a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar)) *
    coshDissip (2 * ξ₁ + ξ₂ - ξ₃)

theorem reactEffRStar_def (κ₁ κ₂ aStar bStar cStar a b c ξ₁ ξ₂ ξ₃ : ℝ) :
    reactEffRStar κ₁ κ₂ aStar bStar cStar a b c ξ₁ ξ₂ ξ₃ =
      kappaEff κ₁ κ₂ aStar a * Real.sqrt (a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar)) *
        coshDissip (2 * ξ₁ + ξ₂ - ξ₃) := rfl

private lemma log_ternary_ratio {aStar bStar cStar a b c : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * (-Real.log (a / aStar)) + -Real.log (b / bStar) - -Real.log (c / cStar) =
      Real.log ((c / cStar) / (a ^ 2 * b / (aStar ^ 2 * bStar))) := by
  have hp : 0 < a ^ 2 * b / (aStar ^ 2 * bStar) :=
    div_pos (mul_pos (sq_pos_of_pos ha) hb) (mul_pos (sq_pos_of_pos haStar) hbStar)
  have hq : 0 < c / cStar := div_pos hc hcStar
  rw [Real.log_div hq.ne' hp.ne',
    Real.log_div (mul_pos (sq_pos_of_pos ha) hb).ne'
      (mul_pos (sq_pos_of_pos haStar) hbStar).ne',
    Real.log_mul (sq_pos_of_pos ha).ne' hb.ne',
    Real.log_mul (sq_pos_of_pos haStar).ne' hbStar.ne',
    Real.log_pow, Real.log_pow, Real.log_div ha.ne' haStar.ne',
    Real.log_div hb.ne' hbStar.ne', Real.log_div hc.ne' hcStar.ne']
  push_cast; ring

private lemma reactFastRStar_neg_grad {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar) (hwStar : 0 < wStar)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : 0 < w) :
    reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w
        (-Real.log (a / aStar)) (-Real.log (b / bStar)) (-Real.log (c / cStar))
        (-Real.log (w / wStar)) =
      2 * κ₁ * (a * b / (aStar * bStar) + w / wStar) -
        4 * (κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar))) +
        2 * κ₂ * (c / cStar + a * w / (aStar * wStar)) -
        4 * (κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))) := by
  have hab : 0 < a * b / (aStar * bStar) := div_pos (mul_pos ha hb) (mul_pos haStar hbStar)
  have hww : 0 < w / wStar := div_pos hw hwStar
  have hcc : 0 < c / cStar := div_pos hc hcStar
  have haw : 0 < a * w / (aStar * wStar) := div_pos (mul_pos ha hw) (mul_pos haStar hwStar)
  have hlog1 : -Real.log (a / aStar) + -Real.log (b / bStar) - -Real.log (w / wStar) =
      Real.log ((w / wStar) / (a * b / (aStar * bStar))) := by
    rw [Real.log_div hww.ne' hab.ne', Real.log_div (mul_pos ha hb).ne' (mul_pos haStar hbStar).ne',
      Real.log_mul ha.ne' hb.ne', Real.log_mul haStar.ne' hbStar.ne',
      Real.log_div ha.ne' haStar.ne', Real.log_div hb.ne' hbStar.ne',
      Real.log_div hw.ne' hwStar.ne']
    ring
  have hlog2 : -Real.log (a / aStar) - -Real.log (c / cStar) + -Real.log (w / wStar) =
      Real.log ((c / cStar) / (a * w / (aStar * wStar))) := by
    rw [Real.log_div hcc.ne' haw.ne', Real.log_div (mul_pos ha hw).ne' (mul_pos haStar hwStar).ne',
      Real.log_mul ha.ne' hw.ne', Real.log_mul haStar.ne' hwStar.ne',
      Real.log_div ha.ne' haStar.ne', Real.log_div hc.ne' hcStar.ne',
      Real.log_div hw.ne' hwStar.ne']
    ring
  have hprod1 : (w / wStar) * (a * b / (aStar * bStar)) = a * b * w / (aStar * bStar * wStar) := by
    ring
  have hprod2 : (c / cStar) * (a * w / (aStar * wStar)) = a * c * w / (aStar * cStar * wStar) := by
    ring
  have hs1 := sqrt_mul_coshDissip_log_div hww hab
  have hs2 := sqrt_mul_coshDissip_log_div hcc haw
  rw [hprod1] at hs1
  rw [hprod2] at hs2
  have hsq1 : (Real.sqrt (w / wStar) - Real.sqrt (a * b / (aStar * bStar))) ^ 2 =
      w / wStar + a * b / (aStar * bStar) -
        2 * Real.sqrt (a * b * w / (aStar * bStar * wStar)) := by
    rw [sub_sq, Real.sq_sqrt hww.le, Real.sq_sqrt hab.le, mul_assoc 2, ← Real.sqrt_mul hww.le,
      hprod1]
    ring
  have hsq2 : (Real.sqrt (c / cStar) - Real.sqrt (a * w / (aStar * wStar))) ^ 2 =
      c / cStar + a * w / (aStar * wStar) -
        2 * Real.sqrt (a * c * w / (aStar * cStar * wStar)) := by
    rw [sub_sq, Real.sq_sqrt hcc.le, Real.sq_sqrt haw.le, mul_assoc 2, ← Real.sqrt_mul hcc.le,
      hprod2]
    ring
  rw [reactFastRStar_def, hlog1, hlog2, mul_assoc κ₁, hs1, hsq1, mul_assoc κ₂, hs2, hsq2]
  ring

private lemma reactFastB_reparam {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar) (hwStar : 0 < wStar)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : 0 < w) (ξ₁ ξ₂ ξ₃ ζ : ℝ) :
    let g := κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar))
    let h := κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))
    let ρ := 2 * ξ₁ + ξ₂ - ξ₃
    reactFastB κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ =
      g * coshDissip (ξ₁ + ξ₂ - ζ) + h * coshDissip (ρ - (ξ₁ + ξ₂ - ζ)) + 4 * (g + h) -
        2 * κ₁ * (a * b / (aStar * bStar) + w / wStar) -
        2 * κ₂ * (c / cStar + a * w / (aStar * wStar)) := by
  intro g h ρ
  rw [reactFastB_def, reactFastRStar_def,
    reactFastRStar_neg_grad haStar hbStar hcStar hwStar ha hb hc hw,
    show ξ₁ - ξ₃ + ζ = ρ - (ξ₁ + ξ₂ - ζ) by dsimp [ρ]; ring]
  dsimp [g, h]; ring

/-- `IsLeast` characterization for the inner infimum over `ζ ∈ ℝ` of `reactFastB` at fixed
`w > 0`. -/
theorem isLeast_reactFastB {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : 0 < w) (ξ₁ ξ₂ ξ₃ : ℝ) :
    let g := κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar))
    let h := κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))
    let ρ := 2 * ξ₁ + ξ₂ - ξ₃
    IsLeast
      ((fun ζ : ℝ ↦ reactFastB κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ) '' Set.univ)
      (4 * Wcosh g h ρ - 2 * κ₁ * (a * b / (aStar * bStar) + w / wStar) -
        2 * κ₂ * (c / cStar + a * w / (aStar * wStar))) := by
  intro g h ρ
  have hg : 0 < g := mul_pos hκ₁ (Real.sqrt_pos.mpr
    (div_pos (mul_pos (mul_pos ha hb) hw) (mul_pos (mul_pos haStar hbStar) hwStar)))
  have hh : 0 < h := mul_pos hκ₂ (Real.sqrt_pos.mpr
    (div_pos (mul_pos (mul_pos ha hc) hw) (mul_pos (mul_pos haStar hcStar) hwStar)))
  obtain ⟨⟨ζ₀, -, hζ₀⟩, hmin⟩ := isLeast_coshDissip_add hg hh ρ
  refine ⟨⟨ξ₁ + ξ₂ - ζ₀, Set.mem_univ _, ?_⟩, ?_⟩
  · dsimp only
    rw [reactFastB_reparam haStar hbStar hcStar hwStar ha hb hc hw]
    dsimp [g, h, ρ] at hζ₀ ⊢
    rw [show ξ₁ + ξ₂ - (ξ₁ + ξ₂ - ζ₀) = ζ₀ by ring, hζ₀]
    ring
  · rintro _ ⟨ζ, -, rfl⟩
    dsimp only
    rw [reactFastB_reparam haStar hbStar hcStar hwStar ha hb hc hw]
    linarith [hmin ⟨ξ₁ + ξ₂ - ζ, Set.mem_univ _, rfl⟩]

/-- Exact inner infimum formula for `reactFastB` over `ζ ∈ ℝ` at fixed `w > 0`. -/
theorem sInf_reactFastB_eq {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : 0 < w) (ξ₁ ξ₂ ξ₃ : ℝ) :
    let g := κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar))
    let h := κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))
    let ρ := 2 * ξ₁ + ξ₂ - ξ₃
    sInf ((fun ζ : ℝ ↦ reactFastB κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ) '' Set.univ) =
      4 * Wcosh g h ρ - 2 * κ₁ * (a * b / (aStar * bStar) + w / wStar) -
        2 * κ₂ * (c / cStar + a * w / (aStar * wStar)) :=
  (isLeast_reactFastB hκ₁ hκ₂ haStar hbStar hcStar hwStar ha hb hc hw ξ₁ ξ₂ ξ₃).csInf_eq

private lemma wcosh_react_scale {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hwStar : 0 < wStar)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (ρ : ℝ) :
    let p₁ := a * b / (aStar * bStar)
    let p₂ := c / cStar
    let α := a / aStar
    let Cw := Real.sqrt ((κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 +
      (κ₁ * κ₂ * Real.sqrt (α * p₁ * p₂) / 2) * coshDissip ρ)
    Wcosh (κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)))
      (κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))) ρ =
      Real.sqrt (w / wStar) * Cw := by
  intro p₁ p₂ α Cw
  have hu : 0 ≤ w / wStar := div_nonneg hw hwStar.le
  have hp₁ : 0 ≤ p₁ := div_nonneg (mul_nonneg ha hb) (mul_pos haStar hbStar).le
  have h1 : Real.sqrt (a * b * w / (aStar * bStar * wStar)) =
      Real.sqrt (w / wStar) * Real.sqrt p₁ := by
    rw [← Real.sqrt_mul hu]; congr 1; dsimp [p₁]; ring
  have h2 : Real.sqrt (a * c * w / (aStar * cStar * wStar)) =
      Real.sqrt (w / wStar) * Real.sqrt (α * p₂) := by
    rw [← Real.sqrt_mul hu]; congr 1; dsimp [α, p₂]; ring
  have h12 : Real.sqrt p₁ * Real.sqrt (α * p₂) = Real.sqrt (α * p₁ * p₂) := by
    rw [← Real.sqrt_mul hp₁]; congr 1; ring
  have hsqw : Real.sqrt (w / wStar) ^ 2 = w / wStar := Real.sq_sqrt hu
  rw [Wcosh_def, h1, h2, show (κ₁ * (Real.sqrt (w / wStar) * Real.sqrt p₁) +
      κ₂ * (Real.sqrt (w / wStar) * Real.sqrt (α * p₂))) ^ 2 +
      κ₁ * (Real.sqrt (w / wStar) * Real.sqrt p₁) *
        (κ₂ * (Real.sqrt (w / wStar) * Real.sqrt (α * p₂))) / 2 * coshDissip ρ =
      (w / wStar) * ((κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 +
        (κ₁ * κ₂ * Real.sqrt (α * p₁ * p₂) / 2) * coshDissip ρ) by
    rw [← h12]
    linear_combination ((κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 +
      (κ₁ * κ₂ * (Real.sqrt p₁ * Real.sqrt (α * p₂)) / 2) * coshDissip ρ) * hsqw,
    Real.sqrt_mul hu]

private lemma outer_quad_identity {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : 0 < w) (ρ : ℝ) :
    let p₁ := a * b / (aStar * bStar)
    let p₂ := c / cStar
    let α := a / aStar
    let Cw := Real.sqrt ((κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 +
      (κ₁ * κ₂ * Real.sqrt (α * p₁ * p₂) / 2) * coshDissip ρ)
    let u₀ := Cw / (κ₁ + κ₂ * α)
    4 * Wcosh (κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)))
        (κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))) ρ -
        2 * κ₁ * (p₁ + w / wStar) - 2 * κ₂ * (p₂ + α * (w / wStar)) =
      kappaEff κ₁ κ₂ aStar a * Real.sqrt (a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar)) *
          coshDissip ρ -
        kappaEff κ₁ κ₂ aStar a * 2 *
          (Real.sqrt (a ^ 2 * b / (aStar ^ 2 * bStar)) - Real.sqrt p₂) ^ 2 -
        2 * (κ₁ + κ₂ * α) * (Real.sqrt (w / wStar) - u₀) ^ 2 := by
  intro p₁ p₂ α Cw u₀
  have hp₁ : 0 < p₁ := div_pos (mul_pos ha hb) (mul_pos haStar hbStar)
  have hp₂ : 0 < p₂ := div_pos hc hcStar
  have hα : 0 < α := div_pos ha haStar
  have hden : 0 < κ₁ + κ₂ * α := add_pos hκ₁ (mul_pos hκ₂ hα)
  have hden2 : 0 < κ₁ * aStar + κ₂ * a := add_pos (mul_pos hκ₁ haStar) (mul_pos hκ₂ ha)
  have hCw_nonneg : 0 ≤ (κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 +
      (κ₁ * κ₂ * Real.sqrt (α * p₁ * p₂) / 2) * coshDissip ρ :=
    add_nonneg (sq_nonneg _) (mul_nonneg
      (div_nonneg (mul_nonneg (mul_pos hκ₁ hκ₂).le (Real.sqrt_nonneg _)) two_pos.le)
      (coshDissip_nonneg ρ))
  have hCw_sq : Cw ^ 2 = (κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 +
      (κ₁ * κ₂ * Real.sqrt (α * p₁ * p₂) / 2) * coshDissip ρ := Real.sq_sqrt hCw_nonneg
  have hW : Wcosh (κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)))
      (κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))) ρ =
      Real.sqrt (w / wStar) * Cw :=
    wcosh_react_scale haStar hbStar hwStar ha.le hb.le hw.le ρ
  have hαp₁ : α * p₁ = a ^ 2 * b / (aStar ^ 2 * bStar) := by dsimp [α, p₁]; ring
  have hαp₁p₂ : α * p₁ * p₂ = a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar) := by
    dsimp [α, p₁, p₂]; ring
  have hk_eff : κ₁ * κ₂ / (κ₁ + κ₂ * α) = kappaEff κ₁ κ₂ aStar a := by
    rw [kappaEff_def]; dsimp [α]; field_simp [haStar.ne', hden.ne', hden2.ne']
  have hsqrt_prod1 : Real.sqrt p₁ * Real.sqrt (α * p₂) = Real.sqrt (α * p₁ * p₂) := by
    rw [← Real.sqrt_mul hp₁.le]; congr 1; ring
  have hsqrt_prod2 : Real.sqrt (α * p₁) * Real.sqrt p₂ = Real.sqrt (α * p₁ * p₂) :=
    (Real.sqrt_mul (mul_pos hα hp₁).le _).symm
  have hsqw : Real.sqrt (w / wStar) ^ 2 = w / wStar := Real.sq_sqrt (div_pos hw hwStar).le
  have hsq1 : Real.sqrt p₁ ^ 2 = p₁ := Real.sq_sqrt hp₁.le
  have hsq2 : Real.sqrt (α * p₂) ^ 2 = α * p₂ := Real.sq_sqrt (mul_pos hα hp₂).le
  have hsq3 : Real.sqrt (α * p₁) ^ 2 = α * p₁ := Real.sq_sqrt (mul_pos hα hp₁).le
  have hsq4 : Real.sqrt p₂ ^ 2 = p₂ := Real.sq_sqrt hp₂.le
  have hCw_exp : (κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 =
      κ₁ ^ 2 * p₁ + 2 * κ₁ * κ₂ * Real.sqrt (α * p₁ * p₂) + κ₂ ^ 2 * (α * p₂) := by
    rw [add_sq, mul_pow, mul_pow, hsq1, hsq2]; linear_combination 2 * κ₁ * κ₂ * hsqrt_prod1
  rw [hW, ← hαp₁, ← hαp₁p₂, ← hk_eff]
  dsimp [u₀]
  rw [sub_sq, sub_sq, div_pow, hCw_sq, hsqw, hsq3, hsq4,
    show 2 * Real.sqrt (α * p₁) * Real.sqrt p₂ = 2 * Real.sqrt (α * p₁ * p₂) by
      rw [mul_assoc, hsqrt_prod2],
    hCw_exp]
  field_simp [hden.ne']
  ring

/-- `IsGreatest` characterization and explicit optimal intermediate witness `w > 0` for the
outer supremum `sup_{w > 0} inf_{ζ} reactFastB`. -/
theorem isGreatest_sInf_reactFastB {κ₁ κ₂ aStar bStar cStar wStar a b c : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ξ₁ ξ₂ ξ₃ : ℝ) :
    IsGreatest
      ((fun w : ℝ ↦ sInf ((fun ζ : ℝ ↦
        reactFastB κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ) '' Set.univ)) ''
          Set.Ioi 0)
      (kappaEff κ₁ κ₂ aStar a * Real.sqrt (a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar)) *
          coshDissip (2 * ξ₁ + ξ₂ - ξ₃) -
        kappaEff κ₁ κ₂ aStar a * 2 *
          (Real.sqrt (a ^ 2 * b / (aStar ^ 2 * bStar)) - Real.sqrt (c / cStar)) ^ 2) := by
  set p₁ := a * b / (aStar * bStar)
  set p₂ := c / cStar
  set α := a / aStar
  set ρ := 2 * ξ₁ + ξ₂ - ξ₃
  set Cw := Real.sqrt ((κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 +
    (κ₁ * κ₂ * Real.sqrt (α * p₁ * p₂) / 2) * coshDissip ρ)
  set u₀ := Cw / (κ₁ + κ₂ * α)
  set w₀ := wStar * u₀ ^ 2
  have hp₁ : 0 < p₁ := div_pos (mul_pos ha hb) (mul_pos haStar hbStar)
  have hp₂ : 0 < p₂ := div_pos hc hcStar
  have hα : 0 < α := div_pos ha haStar
  have hden : 0 < κ₁ + κ₂ * α := add_pos hκ₁ (mul_pos hκ₂ hα)
  have hCw_pos : 0 < Cw := by
    rw [Real.sqrt_pos]
    have h1 : 0 < (κ₁ * Real.sqrt p₁ + κ₂ * Real.sqrt (α * p₂)) ^ 2 :=
      sq_pos_of_pos (add_pos (mul_pos hκ₁ (Real.sqrt_pos.mpr hp₁))
        (mul_pos hκ₂ (Real.sqrt_pos.mpr (mul_pos hα hp₂))))
    have h2 : 0 ≤ (κ₁ * κ₂ * Real.sqrt (α * p₁ * p₂) / 2) * coshDissip ρ :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_pos hκ₁ hκ₂).le (Real.sqrt_nonneg _)) two_pos.le)
        (coshDissip_nonneg ρ)
    linarith
  have hu₀ : 0 < u₀ := div_pos hCw_pos hden
  have hw₀ : 0 < w₀ := mul_pos hwStar (sq_pos_of_pos hu₀)
  refine ⟨⟨w₀, hw₀, ?_⟩, ?_⟩
  · dsimp only
    rw [sInf_reactFastB_eq hκ₁ hκ₂ haStar hbStar hcStar hwStar ha hb hc hw₀ ξ₁ ξ₂ ξ₃]
    have hquad := outer_quad_identity hκ₁ hκ₂ haStar hbStar hcStar hwStar ha hb hc hw₀ ρ
    have hrew : Real.sqrt (w₀ / wStar) = u₀ := by
      dsimp [w₀]; rw [mul_div_cancel_left₀ _ hwStar.ne', Real.sqrt_sq hu₀.le]
    have hstep : 4 * Wcosh (κ₁ * Real.sqrt (a * b * w₀ / (aStar * bStar * wStar)))
          (κ₂ * Real.sqrt (a * c * w₀ / (aStar * cStar * wStar))) ρ -
        2 * κ₁ * (a * b / (aStar * bStar) + w₀ / wStar) -
        2 * κ₂ * (c / cStar + a * w₀ / (aStar * wStar)) =
      4 * Wcosh (κ₁ * Real.sqrt (a * b * w₀ / (aStar * bStar * wStar)))
          (κ₂ * Real.sqrt (a * c * w₀ / (aStar * cStar * wStar))) ρ -
        2 * κ₁ * (p₁ + w₀ / wStar) - 2 * κ₂ * (p₂ + α * (w₀ / wStar)) := by
      dsimp [p₁, p₂, α]; ring
    rw [hstep, hquad, hrew]
    ring
  · rintro _ ⟨w, hw : 0 < w, rfl⟩
    dsimp only
    rw [sInf_reactFastB_eq hκ₁ hκ₂ haStar hbStar hcStar hwStar ha hb hc hw ξ₁ ξ₂ ξ₃]
    have hquad := outer_quad_identity hκ₁ hκ₂ haStar hbStar hcStar hwStar ha hb hc hw ρ
    have hstep : 4 * Wcosh (κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)))
          (κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))) ρ -
        2 * κ₁ * (a * b / (aStar * bStar) + w / wStar) -
        2 * κ₂ * (c / cStar + a * w / (aStar * wStar)) =
      4 * Wcosh (κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)))
          (κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))) ρ -
        2 * κ₁ * (p₁ + w / wStar) - 2 * κ₂ * (p₂ + α * (w / wStar)) := by
      dsimp [p₁, p₂, α]; ring
    rw [hstep, hquad]
    have hpen : 0 ≤ 2 * (κ₁ + κ₂ * α) * (Real.sqrt (w / wStar) - u₀) ^ 2 := by positivity
    linarith

/-- Exact formula for `sup_{w > 0} inf_{ζ ∈ ℝ} reactFastB ... w ... ζ`. -/
theorem sSup_sInf_reactFastB_eq {κ₁ κ₂ aStar bStar cStar wStar a b c : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ξ₁ ξ₂ ξ₃ : ℝ) :
    sSup ((fun w : ℝ ↦ sInf ((fun ζ : ℝ ↦
        reactFastB κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ) '' Set.univ)) ''
          Set.Ioi 0) =
      kappaEff κ₁ κ₂ aStar a * Real.sqrt (a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar)) *
          coshDissip (2 * ξ₁ + ξ₂ - ξ₃) -
        kappaEff κ₁ κ₂ aStar a * 2 *
          (Real.sqrt (a ^ 2 * b / (aStar ^ 2 * bStar)) - Real.sqrt (c / cStar)) ^ 2 :=
  (isGreatest_sInf_reactFastB hκ₁ hκ₂ haStar hbStar hcStar hwStar ha hb hc ξ₁ ξ₂ ξ₃).csSup_eq

/-- Exact BER structure identity for the reduced fast-slow B-function:
`B_red(U, Ξ) = R_eff^*(U, Ξ) - R_eff^*(U, -DE(U))`. -/
theorem reactBRed_eq_ber {κ₁ κ₂ aStar bStar cStar wStar a b c : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ξ₁ ξ₂ ξ₃ : ℝ) :
    sSup ((fun w : ℝ ↦ sInf ((fun ζ : ℝ ↦
        reactFastB κ₁ κ₂ aStar bStar cStar wStar a b c w ξ₁ ξ₂ ξ₃ ζ) '' Set.univ)) ''
          Set.Ioi 0) =
      reactEffRStar κ₁ κ₂ aStar bStar cStar a b c ξ₁ ξ₂ ξ₃ -
        reactEffRStar κ₁ κ₂ aStar bStar cStar a b c
          (-Real.log (a / aStar)) (-Real.log (b / bStar)) (-Real.log (c / cStar)) := by
  rw [sSup_sInf_reactFastB_eq hκ₁ hκ₂ haStar hbStar hcStar hwStar ha hb hc ξ₁ ξ₂ ξ₃,
    reactEffRStar_def, reactEffRStar_def,
    log_ternary_ratio haStar hbStar hcStar ha hb hc]
  have hp : 0 < a ^ 2 * b / (aStar ^ 2 * bStar) :=
    div_pos (mul_pos (sq_pos_of_pos ha) hb) (mul_pos (sq_pos_of_pos haStar) hbStar)
  have hq : 0 < c / cStar := div_pos hc hcStar
  have hprod : (c / cStar) * (a ^ 2 * b / (aStar ^ 2 * bStar)) =
      a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar) := by ring
  have hs := sqrt_mul_coshDissip_log_div hq hp
  rw [hprod] at hs
  rw [mul_assoc (kappaEff κ₁ κ₂ aStar a) _ (coshDissip (Real.log _)), hs,
    show (Real.sqrt (c / cStar) - Real.sqrt (a ^ 2 * b / (aStar ^ 2 * bStar))) ^ 2 =
      (Real.sqrt (a ^ 2 * b / (aStar ^ 2 * bStar)) - Real.sqrt (c / cStar)) ^ 2 by ring]
  ring

/-- Null-saddle identity: at `Ξ = -DE(U)`, the reduced B-function vanishes. -/
theorem reactBRed_eq_zero_at_neg_grad {κ₁ κ₂ aStar bStar cStar wStar a b c : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    sSup ((fun w : ℝ ↦ sInf ((fun ζ : ℝ ↦
        reactFastB κ₁ κ₂ aStar bStar cStar wStar a b c w
          (-Real.log (a / aStar)) (-Real.log (b / bStar)) (-Real.log (c / cStar)) ζ) ''
          Set.univ)) '' Set.Ioi 0) = 0 := by
  rw [reactBRed_eq_ber hκ₁ hκ₂ haStar hbStar hcStar hwStar ha hb hc, sub_self]

/-- Gradient of the slow Boltzmann energy `reactSlowE` at positive concentrations. -/
theorem hasGradientAt_reactSlowE {aStar bStar cStar a b c : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasGradientAt
      (fun U : EuclideanSpace ℝ (Fin 3) ↦ reactSlowE aStar bStar cStar (U 0) (U 1) (U 2))
      !₂[Real.log (a / aStar), Real.log (b / bStar), Real.log (c / cStar)]
      !₂[a, b, c] := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp (i : Fin 3) : HasFDerivAt (fun U : EuclideanSpace ℝ (Fin 3) ↦ U i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) !₂[a, b, c] :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd0 : HasDerivAt (fun x : ℝ ↦ lambdaB (x / aStar) * aStar) (Real.log (a / aStar)) a := by
    have h1 := ((hasDerivAt_lambdaB (div_pos ha haStar)).comp a
      ((hasDerivAt_id a).div_const aStar)).mul_const aStar
    simpa [Function.comp_def, id_eq, mul_assoc, inv_mul_cancel₀ haStar.ne'] using h1
  have hd1 : HasDerivAt (fun x : ℝ ↦ lambdaB (x / bStar) * bStar) (Real.log (b / bStar)) b := by
    have h1 := ((hasDerivAt_lambdaB (div_pos hb hbStar)).comp b
      ((hasDerivAt_id b).div_const bStar)).mul_const bStar
    simpa [Function.comp_def, id_eq, mul_assoc, inv_mul_cancel₀ hbStar.ne'] using h1
  have hd2 : HasDerivAt (fun x : ℝ ↦ lambdaB (x / cStar) * cStar) (Real.log (c / cStar)) c := by
    have h1 := ((hasDerivAt_lambdaB (div_pos hc hcStar)).comp c
      ((hasDerivAt_id c).div_const cStar)).mul_const cStar
    simpa [Function.comp_def, id_eq, mul_assoc, inv_mul_cancel₀ hcStar.ne'] using h1
  have hf0 : HasFDerivAt (fun U : EuclideanSpace ℝ (Fin 3) ↦ lambdaB (U 0 / aStar) * aStar)
      ((Real.log (a / aStar)) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      !₂[a, b, c] := by
    simpa only [Function.comp_def] using hd0.comp_hasFDerivAt !₂[a, b, c] (hcomp 0)
  have hf1 : HasFDerivAt (fun U : EuclideanSpace ℝ (Fin 3) ↦ lambdaB (U 1 / bStar) * bStar)
      ((Real.log (b / bStar)) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      !₂[a, b, c] := by
    simpa only [Function.comp_def] using hd1.comp_hasFDerivAt !₂[a, b, c] (hcomp 1)
  have hf2 : HasFDerivAt (fun U : EuclideanSpace ℝ (Fin 3) ↦ lambdaB (U 2 / cStar) * cStar)
      ((Real.log (c / cStar)) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      !₂[a, b, c] := by
    simpa only [Function.comp_def] using hd2.comp_hasFDerivAt !₂[a, b, c] (hcomp 2)
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
        !₂[Real.log (a / aStar), Real.log (b / bStar), Real.log (c / cStar)] =
      (Real.log (a / aStar)) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (Real.log (b / bStar)) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (Real.log (c / cStar)) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, add_apply, smul_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  rw [hdual]
  exact (hf0.add hf1).add hf2

/-- Gradient of the effective ternary dual dissipation potential `reactEffRStar` with respect to
`Ξ = (ξ₁, ξ₂, ξ₃)`. -/
theorem hasGradientAt_reactEffRStar (κ₁ κ₂ aStar bStar cStar a b c ξ₁ ξ₂ ξ₃ : ℝ) :
    HasGradientAt
      (fun Ξ : EuclideanSpace ℝ (Fin 3) ↦
        reactEffRStar κ₁ κ₂ aStar bStar cStar a b c (Ξ 0) (Ξ 1) (Ξ 2))
      ((kappaEff κ₁ κ₂ aStar a * Real.sqrt (a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar)) *
        (2 * Real.sinh ((2 * ξ₁ + ξ₂ - ξ₃) / 2))) • !₂[(2 : ℝ), 1, -1])
      !₂[ξ₁, ξ₂, ξ₃] := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set coeff := kappaEff κ₁ κ₂ aStar a * Real.sqrt (a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar))
  have hcomp (i : Fin 3) : HasFDerivAt (fun Ξ : EuclideanSpace ℝ (Fin 3) ↦ Ξ i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) !₂[ξ₁, ξ₂, ξ₃] :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hlin : HasFDerivAt (fun Ξ : EuclideanSpace ℝ (Fin 3) ↦ 2 * Ξ 0 + Ξ 1 - Ξ 2)
      ((2 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      !₂[ξ₁, ξ₂, ξ₃] :=
    ((hcomp 0).const_mul 2).add (hcomp 1) |>.sub (hcomp 2)
  have hcd : HasFDerivAt (fun Ξ : EuclideanSpace ℝ (Fin 3) ↦ coshDissip (2 * Ξ 0 + Ξ 1 - Ξ 2))
      ((2 * Real.sinh ((2 * ξ₁ + ξ₂ - ξ₃) / 2)) •
        ((2 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
      !₂[ξ₁, ξ₂, ξ₃] := by
    simpa only [Function.comp_def] using
      (hasDerivAt_coshDissip (2 * ξ₁ + ξ₂ - ξ₃)).comp_hasFDerivAt !₂[ξ₁, ξ₂, ξ₃]
        (by simpa using hlin)
  have hcosh : HasFDerivAt (fun Ξ : EuclideanSpace ℝ (Fin 3) ↦
        coeff * coshDissip (2 * Ξ 0 + Ξ 1 - Ξ 2))
      ((coeff * (2 * Real.sinh ((2 * ξ₁ + ξ₂ - ξ₃) / 2))) •
        ((2 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
      !₂[ξ₁, ξ₂, ξ₃] := by
    simpa [smul_smul] using hcd.const_mul coeff
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
        ((coeff * (2 * Real.sinh ((2 * ξ₁ + ξ₂ - ξ₃) / 2))) • !₂[(2 : ℝ), 1, -1]) =
      (coeff * (2 * Real.sinh ((2 * ξ₁ + ξ₂ - ξ₃) / 2))) •
        ((2 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.smul_apply, smul_apply, sub_apply, add_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  rw [hdual]
  exact hcosh

/-- Exact recovery of the ternary reaction ODE `\dot U = D_Ξ R_eff^*(U, -DE(U))` for
`2A + B ⇌ C` at `Ξ = -(log(a/a_*), log(b/b_*), log(c/c_*))`. -/
theorem hasGradientAt_reactEffRStar_neg_grad_eq {κ₁ κ₂ aStar bStar cStar a b c : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasGradientAt
      (fun Ξ : EuclideanSpace ℝ (Fin 3) ↦
        reactEffRStar κ₁ κ₂ aStar bStar cStar a b c (Ξ 0) (Ξ 1) (Ξ 2))
      ((kappaEff κ₁ κ₂ aStar a * (c / cStar - a ^ 2 * b / (aStar ^ 2 * bStar))) •
        !₂[(2 : ℝ), 1, -1])
      !₂[-Real.log (a / aStar), -Real.log (b / bStar), -Real.log (c / cStar)] := by
  have hp : 0 < a ^ 2 * b / (aStar ^ 2 * bStar) :=
    div_pos (mul_pos (sq_pos_of_pos ha) hb) (mul_pos (sq_pos_of_pos haStar) hbStar)
  have hq : 0 < c / cStar := div_pos hc hcStar
  have hprod : (c / cStar) * (a ^ 2 * b / (aStar ^ 2 * bStar)) =
      a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar) := by ring
  have hs := sqrt_mul_two_sinh_half_log_div hq hp
  rw [hprod] at hs
  have hgrad := hasGradientAt_reactEffRStar κ₁ κ₂ aStar bStar cStar a b c
    (-Real.log (a / aStar)) (-Real.log (b / bStar)) (-Real.log (c / cStar))
  rw [log_ternary_ratio haStar hbStar hcStar ha hb hc,
    mul_assoc (kappaEff κ₁ κ₂ aStar a), hs] at hgrad
  exact hgrad

end BinaryTernaryReact

end

end Papers.arxiv_2303_07175
