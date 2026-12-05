module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder.Basic
public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder.Asymptotics
public import Papers.arxiv_2307_10508.Formulation

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Exact Parabolic Cylinder Solution and Stokes Expansions (`arXiv:2307.10508`)

Formalizes the exact parabolic cylinder inner solution (`\eqref{eq:exactsoln}`, Section 2.3) of
Lustri, Aniceto, VandenHeuvel, and McCue (`arXiv:2307.10508`) under standard Lean axioms:
exact Cole-Hopf/parabolic-cylinder ratio `exactInnerSol`, simple zeros/poles, satisfaction of
`IsInnerRiccatiSolOn`, `IsInnerODESolOn`, and `IsClassicalBurgersℂOn`, three-term far-field
matching (`\eqref{eq.farfield}`, `\eqref{eq:3termfarfield}`), exact Stokes multiplier
`exactLambda`/`exactSigma`/`exactTau`, phase relations `exactTau_upper_phase_eq` and
`exactTau_lower_phase_eq`, and factored order-`N` upper/lower Stokes expansions
`exists_exactInner_stokes_upper`, `exists_exactInner_stokes_lower`, and
`exists_exactInner_stokes_lower_Q2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Asymptotics Filter Finset Set Topology
open scoped Real

/-! ### 1. Parameters and exact parabolic cylinder solution (`\eqref{eq:exactsoln}`) -/

section ParametersAndDef

/-- Parabolic cylinder order $a(\mu) = -\frac{1}{2} - \frac{\mathrm{i}}{4\mu}$. -/
def innerOrder (μ : ℂ) : ℂ := -1 / 2 - Complex.I / (4 * μ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.innerOrder`. -/
theorem innerOrder_def : innerOrder = fun μ : ℂ ↦ -1 / 2 - Complex.I / (4 * μ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.innerOrder`. -/
@[simp, grind =] theorem innerOrder_apply (μ : ℂ) :
    innerOrder μ = -1 / 2 - Complex.I / (4 * μ) := by rfl

/-- Shifted order $a(\mu) + 1 = \frac{1}{2} - \frac{\mathrm{i}}{4\mu}$. -/
theorem innerOrder_add_one (μ : ℂ) : innerOrder μ + 1 = 1 / 2 - Complex.I / (4 * μ) := by
  rw [innerOrder_apply]; ring

/-- Transseries algebraic exponent $\alpha(\mu) = 1 + \frac{\mathrm{i}}{2\mu}$. -/
def alphaExp (μ : ℂ) : ℂ := 1 + Complex.I / (2 * μ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.alphaExp`. -/
theorem alphaExp_def : alphaExp = fun μ : ℂ ↦ 1 + Complex.I / (2 * μ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.alphaExp`. -/
@[simp, grind =] theorem alphaExp_apply (μ : ℂ) : alphaExp μ = 1 + Complex.I / (2 * μ) := by rfl

/-- Relation $\alpha(\mu) = -2 a(\mu)$. -/
theorem alphaExp_eq (μ : ℂ) : alphaExp μ = -(2 * innerOrder μ) := by
  rw [alphaExp_apply, innerOrder_apply]; ring

/-- Rescaled parabolic cylinder argument $z = \mathrm{i}\xi / \sqrt{2\mu}$. -/
def exactInnerArg (μ : ℝ) (ξ : ℂ) : ℂ := Complex.I * ξ / (Real.sqrt (2 * μ) : ℂ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactInnerArg`. -/
theorem exactInnerArg_def (μ : ℝ) :
    exactInnerArg μ = fun ξ : ℂ ↦ Complex.I * ξ / (Real.sqrt (2 * μ) : ℂ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactInnerArg`. -/
@[simp, grind =] theorem exactInnerArg_apply (μ : ℝ) (ξ : ℂ) :
    exactInnerArg μ ξ = Complex.I * ξ / (Real.sqrt (2 * μ) : ℂ) := by rfl

private lemma sqrt_two_mul_ne_zero {μ : ℝ} (hμ : 0 < μ) : (Real.sqrt (2 * μ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'

private lemma sqrt_two_mul_sq {μ : ℝ} (hμ : 0 < μ) :
    (Real.sqrt (2 * μ) : ℂ) ^ 2 = 2 * (μ : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; rfl

/-- Square identity $z^2 = -\xi^2 / (2\mu)$ for $\mu > 0$. -/
theorem exactInnerArg_sq {μ : ℝ} (hμ : 0 < μ) (ξ : ℂ) :
    exactInnerArg μ ξ ^ 2 = -ξ ^ 2 / (2 * (μ : ℂ)) := by
  rw [exactInnerArg_apply, div_pow, mul_pow, Complex.I_sq, sqrt_two_mul_sq hμ]; ring

/-- Numerator $U_{\mathrm{p}}(a(\mu)+1, \mathrm{i}\xi/\sqrt{2\mu})$ of `exactInnerSol`. -/
def exactInnerNum (μ : ℝ) (ξ : ℂ) : ℂ :=
  Complex.parabolicCylinderU (innerOrder (μ : ℂ) + 1) (exactInnerArg μ ξ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactInnerNum`. -/
theorem exactInnerNum_def (μ : ℝ) : exactInnerNum μ =
    fun ξ : ℂ ↦ Complex.parabolicCylinderU (innerOrder (μ : ℂ) + 1) (exactInnerArg μ ξ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactInnerNum`. -/
@[simp, grind =] theorem exactInnerNum_apply (μ : ℝ) (ξ : ℂ) : exactInnerNum μ ξ =
    Complex.parabolicCylinderU (innerOrder (μ : ℂ) + 1) (exactInnerArg μ ξ) := by rfl

/-- Denominator $U_{\mathrm{p}}(a(\mu), \mathrm{i}\xi/\sqrt{2\mu})$ of `exactInnerSol`. -/
def exactInnerDenom (μ : ℝ) (ξ : ℂ) : ℂ :=
  Complex.parabolicCylinderU (innerOrder (μ : ℂ)) (exactInnerArg μ ξ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactInnerDenom`. -/
theorem exactInnerDenom_def (μ : ℝ) : exactInnerDenom μ =
    fun ξ : ℂ ↦ Complex.parabolicCylinderU (innerOrder (μ : ℂ)) (exactInnerArg μ ξ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactInnerDenom`. -/
@[simp, grind =] theorem exactInnerDenom_apply (μ : ℝ) (ξ : ℂ) : exactInnerDenom μ ξ =
    Complex.parabolicCylinderU (innerOrder (μ : ℂ)) (exactInnerArg μ ξ) := by rfl

/-- Exact parabolic cylinder Cole–Hopf ratio $U(\xi)$ solving the inner similarity ODE. -/
def exactInnerSol (μ : ℝ) (ξ : ℂ) : ℂ :=
  (1 / (2 * (Real.sqrt (2 * μ) : ℂ))) * exactInnerNum μ ξ / exactInnerDenom μ ξ

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactInnerSol`. -/
theorem exactInnerSol_def (μ : ℝ) : exactInnerSol μ = fun ξ : ℂ ↦
    (1 / (2 * (Real.sqrt (2 * μ) : ℂ))) * exactInnerNum μ ξ / exactInnerDenom μ ξ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactInnerSol`. -/
@[simp, grind =] theorem exactInnerSol_apply (μ : ℝ) (ξ : ℂ) : exactInnerSol μ ξ =
    (1 / (2 * (Real.sqrt (2 * μ) : ℂ))) * exactInnerNum μ ξ / exactInnerDenom μ ξ := by rfl

end ParametersAndDef

/-! ### 2. Entirety, simple zeros and poles, Riccati, ODE, and PDE satisfaction -/

section AnalyticAndEquations

private lemma analyticOnNhd_comp_exactInnerArg (a : ℂ) (μ : ℝ) :
    AnalyticOnNhd ℂ (fun ξ : ℂ ↦ Complex.parabolicCylinderU a (exactInnerArg μ ξ)) Set.univ :=
  (Complex.analyticOnNhd_parabolicCylinderU a).comp
    (by rw [show exactInnerArg μ = fun ξ : ℂ ↦ (Complex.I / (Real.sqrt (2 * μ) : ℂ)) * ξ from
          funext fun ξ ↦ by rw [exactInnerArg_apply]; ring]
        exact analyticOnNhd_const.mul analyticOnNhd_id) fun _ _ ↦ Set.mem_univ _

/-- Entireness of `Papers.arxiv_2307_10508.exactInnerNum` on $\mathbb{C}$. -/
theorem analyticOnNhd_exactInnerNum (μ : ℝ) : AnalyticOnNhd ℂ (exactInnerNum μ) Set.univ := by
  rw [exactInnerNum_def]; exact analyticOnNhd_comp_exactInnerArg (innerOrder (μ : ℂ) + 1) μ

/-- Entireness of `Papers.arxiv_2307_10508.exactInnerDenom` on $\mathbb{C}$. -/
theorem analyticOnNhd_exactInnerDenom (μ : ℝ) : AnalyticOnNhd ℂ (exactInnerDenom μ) Set.univ := by
  rw [exactInnerDenom_def]; exact analyticOnNhd_comp_exactInnerArg (innerOrder (μ : ℂ)) μ

/-- Numerator `exactInnerNum` and denominator `exactInnerDenom` cannot vanish simultaneously. -/
theorem exactInnerNum_ne_zero_of_denom_eq_zero {μ : ℝ} (_hμ : 0 < μ) {ξ : ℂ}
    (hξ : exactInnerDenom μ ξ = 0) : exactInnerNum μ ξ ≠ 0 := by
  rw [exactInnerNum_apply]; rw [exactInnerDenom_apply] at hξ
  exact Complex.parabolicCylinderU_add_one_ne_zero_of_eq_zero hξ

private lemma hasDerivAt_exactInnerArg (μ : ℝ) (ξ : ℂ) :
    HasDerivAt (exactInnerArg μ) (Complex.I / (Real.sqrt (2 * μ) : ℂ)) ξ := by
  rw [show exactInnerArg μ = fun w : ℂ ↦ (Complex.I / (Real.sqrt (2 * μ) : ℂ)) * w from
    funext fun w ↦ by rw [exactInnerArg_apply]; ring]
  simpa using (hasDerivAt_id ξ).const_mul (Complex.I / (Real.sqrt (2 * μ) : ℂ))

private lemma analyticOrderAt_comp_exactInnerArg_eq_one {a : ℂ} {μ : ℝ} (hμ : 0 < μ) {ξ : ℂ}
    (hξ : Complex.parabolicCylinderU a (exactInnerArg μ ξ) = 0) :
    analyticOrderAt (fun w : ℂ ↦ Complex.parabolicCylinderU a (exactInnerArg μ w)) ξ = 1 := by
  have hder_U := (Complex.parabolicCylinderU_ne_zero_or_deriv_ne_zero a
    (exactInnerArg μ ξ)).resolve_left (not_not.mpr hξ)
  have hcomp := (Complex.differentiable_parabolicCylinderU a
    (exactInnerArg μ ξ)).hasDerivAt.comp ξ (hasDerivAt_exactInnerArg μ ξ)
  have hder_ne : deriv (fun w : ℂ ↦ Complex.parabolicCylinderU a (exactInnerArg μ w)) ξ ≠ 0 := by
    change deriv (Complex.parabolicCylinderU a ∘ exactInnerArg μ) ξ ≠ 0; rw [hcomp.deriv]
    exact mul_ne_zero hder_U (div_ne_zero Complex.I_ne_zero (sqrt_two_mul_ne_zero hμ))
  rw [← Nat.cast_one, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (analyticOnNhd_comp_exactInnerArg a μ ξ (Set.mem_univ ξ))]
  exact ⟨fun k hk ↦ by obtain rfl := Nat.lt_one_iff.mp hk; simpa using hξ, by simpa using hder_ne⟩

/-- Every zero of `exactInnerDenom μ` ($\mu > 0$) has analytic order `1`. -/
theorem analyticOrderAt_exactInnerDenom_eq_one_of_eq_zero {μ : ℝ} (hμ : 0 < μ) {ξ : ℂ}
    (hξ : exactInnerDenom μ ξ = 0) : analyticOrderAt (exactInnerDenom μ) ξ = 1 := by
  rw [exactInnerDenom_def]
  exact analyticOrderAt_comp_exactInnerArg_eq_one hμ (by simpa [exactInnerDenom_apply] using hξ)

/-- Every zero of `exactInnerNum μ` ($\mu > 0$) has analytic order `1`. -/
theorem analyticOrderAt_exactInnerNum_eq_one_of_eq_zero {μ : ℝ} (hμ : 0 < μ) {ξ : ℂ}
    (hξ : exactInnerNum μ ξ = 0) : analyticOrderAt (exactInnerNum μ) ξ = 1 := by
  rw [exactInnerNum_def]
  exact analyticOrderAt_comp_exactInnerArg_eq_one hμ (by simpa [exactInnerNum_apply] using hξ)

/-- For $\mu > 0$, `exactInnerSol μ` solves `IsInnerRiccatiSolOn` away from zeros of
`exactInnerDenom μ`. -/
theorem isInnerRiccatiSolOn_exactInnerSol {μ : ℝ} (hμ : 0 < μ) {S : Set ℂ}
    (hS : ∀ ξ ∈ S, exactInnerDenom μ ξ ≠ 0) :
    IsInnerRiccatiSolOn (μ : ℂ) (exactInnerSol μ) S := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [isInnerRiccatiSolOn_iff, ODE.isRiccatiSolOn_iff]; refine ⟨hμc, fun ξ hξ ↦ ?_⟩
  set a := innerOrder (μ : ℂ); set c := Complex.I / (Real.sqrt (2 * μ) : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero Complex.I_ne_zero (sqrt_two_mul_ne_zero hμ)
  have hc_sq : c ^ 2 = -(1 / (2 * (μ : ℂ))) := by
    dsimp only [c]; rw [div_pow, Complex.I_sq, sqrt_two_mul_sq hμ]; ring
  have hc_inv : c⁻¹ * -(a + 1 / 2) = 1 / (2 * (Real.sqrt (2 * μ) : ℂ)) := by
    rw [show -(a + 1 / 2) = Complex.I / (4 * (μ : ℂ)) by
      dsimp only [a]; rw [innerOrder_apply]; ring]; dsimp only [c]
    rw [inv_div, div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) hμc))
      (mul_ne_zero two_ne_zero (sqrt_two_mul_ne_zero hμ))]
    linear_combination (2 * Complex.I) * (sqrt_two_mul_sq hμ)
  set T : Set ℂ := {z : ℂ | Complex.parabolicCylinderU a z ≠ 0}
  have hz_mem : exactInnerArg μ ξ ∈ T := by simpa [T, exactInnerDenom_apply, a] using hS ξ hξ
  have hat := (ODE.isRiccatiSolOn_iff.mp (Complex.isRiccatiSolOn_parabolicCylinderU_ratio a
    (S := T) fun _ hz ↦ hz) (exactInnerArg μ ξ) hz_mem).hasDerivAt
    ((isOpen_ne.preimage (Complex.continuous_parabolicCylinderU a)).mem_nhds hz_mem)
  have heq : (fun w : ℂ ↦ c⁻¹ * ((fun z : ℂ ↦ -(a + 1 / 2) *
      Complex.parabolicCylinderU (a + 1) z / Complex.parabolicCylinderU a z) ∘
        exactInnerArg μ) w) = exactInnerSol μ := funext fun w ↦ by
    dsimp only [Function.comp_apply]
    rw [exactInnerSol_apply, exactInnerNum_apply, exactInnerDenom_apply, ← hc_inv]; ring
  have hcomp := (hat.comp ξ (hasDerivAt_exactInnerArg μ ξ)).const_mul c⁻¹
  rw [heq] at hcomp; refine hcomp.hasDerivWithinAt.congr_deriv ?_
  have hrel : -(a + 1 / 2) * Complex.parabolicCylinderU (a + 1) (exactInnerArg μ ξ) /
      Complex.parabolicCylinderU a (exactInnerArg μ ξ) = c * exactInnerSol μ ξ := by
    rw [← congrFun heq ξ, Function.comp_apply, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  rw [hrel, show exactInnerArg μ ξ = c * ξ by rw [exactInnerArg_apply]; dsimp only [c]; ring,
    show a + 1 / 2 = -Complex.I / (4 * (μ : ℂ)) by dsimp only [a]; rw [innerOrder_apply]; ring]
  calc _ = (c⁻¹ * c) * (-Complex.I / (4 * (μ : ℂ)) + c ^ 2 * ξ * exactInnerSol μ ξ -
          c ^ 2 * exactInnerSol μ ξ ^ 2) := by dsimp only [c]; ring
    _ = _ := by rw [inv_mul_cancel₀ hc_ne, one_mul, hc_sq]; ring

/-- For $\mu > 0$, `exactInnerSol μ` solves `IsInnerODESolOn` on any open zero-free set $S$. -/
theorem isInnerODESolOn_exactInnerSol {μ : ℝ} (hμ : 0 < μ) {S : Set ℂ} (hS : IsOpen S)
    (hden : ∀ ξ ∈ S, exactInnerDenom μ ξ ≠ 0) : IsInnerODESolOn (μ : ℂ) (exactInnerSol μ) S :=
  isInnerODESolOn_of_isInnerRiccatiSolOn hS (isInnerRiccatiSolOn_exactInnerSol hμ hden)

/-- Lift of `exactInnerSol μ` via `outerFromInner` to `IsClassicalBurgersℂOn (μ : ℂ)`. -/
theorem isClassicalBurgersℂOn_exactInnerSol {μ : ℝ} (hμ : 0 < μ) {S Ω : Set ℂ} {J : Set ℝ}
    (hS : IsOpen S) (hJ : ∀ t ∈ J, 0 < t) (hden : ∀ ξ ∈ S, exactInnerDenom μ ξ ≠ 0)
    (hmap : ∀ x ∈ Ω, ∀ t ∈ J, innerXi x t ∈ S) :
    IsClassicalBurgersℂOn (μ : ℂ) (outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)) Ω J :=
  isClassicalBurgersℂOn_outerFromInner_of_isInnerODESolOn hS hJ hmap
    (isInnerODESolOn_exactInnerSol hμ hS hden)

end AnalyticAndEquations

/-! ### 3. Asymptotic coefficients, sectorial zero-freeness, and far-field asymptotics -/

section SectorialFarField

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
private lemma I_pow_five : Complex.I ^ 5 = Complex.I := by rw [pow_succ, I_pow_four]; ring

private lemma asympCoeff_one (a : ℂ) :
    Complex.parabolicCylinderUAsympCoeff a 1 = (a + 1 / 2) * (a + 3 / 2) / (-2) := by
  rw [Complex.parabolicCylinderUAsympCoeff_succ, Complex.parabolicCylinderUAsympCoeff_zero]; ring

private lemma asympCoeff_two (a : ℂ) : Complex.parabolicCylinderUAsympCoeff a 2 =
    (a + 1 / 2) * (a + 3 / 2) * (a + 5 / 2) * (a + 7 / 2) / 8 := by
  rw [Complex.parabolicCylinderUAsympCoeff_succ, asympCoeff_one]; ring

/-- `s`-th algebraic asymptotic coefficient of `exactInnerDenom` in $\xi$. -/
def denomAlgCoeff (μ : ℂ) (s : ℕ) : ℂ :=
  Complex.parabolicCylinderUAsympCoeff (innerOrder μ) s * (-2 * μ) ^ s

/-- Explicit defining formula for `Papers.arxiv_2307_10508.denomAlgCoeff`. -/
theorem denomAlgCoeff_def (μ : ℂ) (s : ℕ) : denomAlgCoeff μ s =
    Complex.parabolicCylinderUAsympCoeff (innerOrder μ) s * (-2 * μ) ^ s := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.denomAlgCoeff`. -/
@[simp, grind =] theorem denomAlgCoeff_apply (μ : ℂ) (s : ℕ) : denomAlgCoeff μ s =
    Complex.parabolicCylinderUAsympCoeff (innerOrder μ) s * (-2 * μ) ^ s := by rfl

/-- Zeroth algebraic denominator coefficient: `denomAlgCoeff μ 0 = 1`. -/
@[grind =] theorem denomAlgCoeff_zero (μ : ℂ) : denomAlgCoeff μ 0 = 1 := by simp

/-- First algebraic denominator coefficient: `denomAlgCoeff μ 1 = -I / 4 - 1 / (16 * μ)`. -/
theorem denomAlgCoeff_one {μ : ℂ} (hμ : μ ≠ 0) :
    denomAlgCoeff μ 1 = -Complex.I / 4 - 1 / (16 * μ) := by
  rw [denomAlgCoeff_apply, asympCoeff_one, innerOrder_apply]; field_simp [hμ]
  linear_combination 64 * Complex.I_sq

/-- `s`-th exponential Stokes-switched coefficient of `exactInnerDenom` in $\xi$. -/
def denomExpCoeff (μ : ℂ) (s : ℕ) : ℂ :=
  Complex.parabolicCylinderUAsympCoeff (-innerOrder μ) s * (2 * μ) ^ s

/-- Explicit defining formula for `Papers.arxiv_2307_10508.denomExpCoeff`. -/
theorem denomExpCoeff_def (μ : ℂ) (s : ℕ) : denomExpCoeff μ s =
    Complex.parabolicCylinderUAsympCoeff (-innerOrder μ) s * (2 * μ) ^ s := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.denomExpCoeff`. -/
@[simp, grind =] theorem denomExpCoeff_apply (μ : ℂ) (s : ℕ) : denomExpCoeff μ s =
    Complex.parabolicCylinderUAsympCoeff (-innerOrder μ) s * (2 * μ) ^ s := by rfl

/-- Zeroth exponential denominator coefficient: `denomExpCoeff μ 0 = 1`. -/
@[grind =] theorem denomExpCoeff_zero (μ : ℂ) : denomExpCoeff μ 0 = 1 := by simp

/-- First exponential denominator coefficient: `-2 * μ - 3 * I / 4 + 1 / (16 * μ)`. -/
theorem denomExpCoeff_one {μ : ℂ} (hμ : μ ≠ 0) :
    denomExpCoeff μ 1 = -2 * μ - 3 * Complex.I / 4 + 1 / (16 * μ) := by
  rw [denomExpCoeff_apply, asympCoeff_one, innerOrder_apply]; field_simp [hμ]
  linear_combination -64 * Complex.I_sq

/-- `s`-th algebraic asymptotic coefficient of `exactInnerNum` in $\xi$. -/
def numAlgCoeff (μ : ℂ) (s : ℕ) : ℂ :=
  Complex.parabolicCylinderUAsympCoeff (innerOrder μ + 1) s * (-2 * μ) ^ s

/-- Explicit defining formula for `Papers.arxiv_2307_10508.numAlgCoeff`. -/
theorem numAlgCoeff_def (μ : ℂ) (s : ℕ) : numAlgCoeff μ s =
    Complex.parabolicCylinderUAsympCoeff (innerOrder μ + 1) s * (-2 * μ) ^ s := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.numAlgCoeff`. -/
@[simp, grind =] theorem numAlgCoeff_apply (μ : ℂ) (s : ℕ) : numAlgCoeff μ s =
    Complex.parabolicCylinderUAsympCoeff (innerOrder μ + 1) s * (-2 * μ) ^ s := by rfl

/-- Zeroth algebraic numerator coefficient: `numAlgCoeff μ 0 = 1`. -/
@[grind =] theorem numAlgCoeff_zero (μ : ℂ) : numAlgCoeff μ 0 = 1 := by simp

/-- First algebraic numerator coefficient: `2 * μ - 3 * I / 4 - 1 / (16 * μ)`. -/
theorem numAlgCoeff_one {μ : ℂ} (hμ : μ ≠ 0) :
    numAlgCoeff μ 1 = 2 * μ - 3 * Complex.I / 4 - 1 / (16 * μ) := by
  rw [numAlgCoeff_apply, asympCoeff_one, innerOrder_add_one]; field_simp [hμ]
  linear_combination 64 * Complex.I_sq

/-- `s`-th exponential Stokes-switched coefficient of `exactInnerNum` in $\xi$. -/
def numExpCoeff (μ : ℂ) (s : ℕ) : ℂ :=
  Complex.parabolicCylinderUAsympCoeff (-(innerOrder μ + 1)) s * (2 * μ) ^ s

/-- Explicit defining formula for `Papers.arxiv_2307_10508.numExpCoeff`. -/
theorem numExpCoeff_def (μ : ℂ) (s : ℕ) : numExpCoeff μ s =
    Complex.parabolicCylinderUAsympCoeff (-(innerOrder μ + 1)) s * (2 * μ) ^ s := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.numExpCoeff`. -/
@[simp, grind =] theorem numExpCoeff_apply (μ : ℂ) (s : ℕ) : numExpCoeff μ s =
    Complex.parabolicCylinderUAsympCoeff (-(innerOrder μ + 1)) s * (2 * μ) ^ s := by rfl

/-- Zeroth exponential numerator coefficient: `numExpCoeff μ 0 = 1`. -/
@[grind =] theorem numExpCoeff_zero (μ : ℂ) : numExpCoeff μ 0 = 1 := by simp

/-- First exponential numerator coefficient: `numExpCoeff μ 1 = -I / 4 + 1 / (16 * μ)`. -/
theorem numExpCoeff_one {μ : ℂ} (hμ : μ ≠ 0) :
    numExpCoeff μ 1 = -Complex.I / 4 + 1 / (16 * μ) := by
  rw [numExpCoeff_apply, asympCoeff_one, innerOrder_add_one]; field_simp [hμ]
  linear_combination -64 * Complex.I_sq

/-- Exact pole-correction coefficient $\tau_1(\mu) = -\mathrm{i}/2 + 1/(8\mu) - 2\mu$. -/
theorem denomExpCoeff_sub_algCoeff_one {μ : ℂ} (hμ : μ ≠ 0) :
    denomExpCoeff μ 1 - denomAlgCoeff μ 1 = -Complex.I / 2 + 1 / (8 * μ) - 2 * μ := by
  rw [denomExpCoeff_one hμ, denomAlgCoeff_one hμ]; ring

/-- Difference `numExpCoeff μ 1 - denomExpCoeff μ 1 = 2 * μ + I / 2`. -/
theorem numExpCoeff_sub_denomExpCoeff_one {μ : ℂ} (hμ : μ ≠ 0) :
    numExpCoeff μ 1 - denomExpCoeff μ 1 = 2 * μ + Complex.I / 2 := by
  rw [numExpCoeff_one hμ, denomExpCoeff_one hμ]; ring

/-- Difference `numAlgCoeff μ 1 - denomAlgCoeff μ 1 = 2 * μ - I / 2`. -/
theorem numAlgCoeff_sub_denomAlgCoeff_one {μ : ℂ} (hμ : μ ≠ 0) :
    numAlgCoeff μ 1 - denomAlgCoeff μ 1 = 2 * μ - Complex.I / 2 := by
  rw [numAlgCoeff_one hμ, denomAlgCoeff_one hμ]; ring

private lemma exactInnerArg_ne_zero {μ : ℝ} (hμ : 0 < μ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    exactInnerArg μ ξ ≠ 0 := by
  rw [exactInnerArg_apply]
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hξ) (sqrt_two_mul_ne_zero hμ)

private lemma norm_exactInnerArg (μ : ℝ) (ξ : ℂ) :
    ‖exactInnerArg μ ξ‖ = ‖ξ‖ / Real.sqrt (2 * μ) := by
  rw [exactInnerArg_apply, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Along the negative imaginary axis $\xi = -\mathrm{i} y$ ($y > 0$), `exactInnerArg μ (-I * y)`
is positive real with argument `0`. -/
theorem exactInnerArg_neg_I_mul {μ y : ℝ} (_hμ : 0 < μ) (hy : 0 < y) :
    exactInnerArg μ (-Complex.I * (y : ℂ)) = ((y / Real.sqrt (2 * μ) : ℝ) : ℂ) ∧
      (exactInnerArg μ (-Complex.I * (y : ℂ))).arg = 0 := by
  have h : exactInnerArg μ (-Complex.I * (y : ℂ)) = ((y / Real.sqrt (2 * μ) : ℝ) : ℂ) := by
    rw [exactInnerArg_apply]; push_cast
    linear_combination -(y : ℂ) / (Real.sqrt (2 * μ) : ℂ) * Complex.I_sq
  exact ⟨h, h ▸ Complex.arg_ofReal_of_nonneg (div_nonneg hy.le (Real.sqrt_nonneg _))⟩

private lemma exactInnerArg_pow_two_mul {μ : ℝ} (hμ : 0 < μ) (ξ : ℂ) (s : ℕ) :
    exactInnerArg μ ξ ^ (2 * s) = ξ ^ (2 * s) / (-2 * (μ : ℂ)) ^ s := by
  rw [pow_mul, exactInnerArg_sq hμ ξ, pow_mul, ← div_pow]; congr 1; ring

private lemma sum_algCoeff_eq {μ : ℝ} (hμ : 0 < μ) (a : ℂ) {ξ : ℂ} (hξ : ξ ≠ 0) (N : ℕ) :
    ∑ s ∈ Finset.range N, Complex.parabolicCylinderUAsympCoeff a s / exactInnerArg μ ξ ^ (2 * s) =
      ∑ s ∈ Finset.range N,
        Complex.parabolicCylinderUAsympCoeff a s * (-2 * (μ : ℂ)) ^ s / ξ ^ (2 * s) :=
  Finset.sum_congr rfl fun s _ ↦ by
    rw [exactInnerArg_pow_two_mul hμ ξ s]
    field_simp [pow_ne_zero s (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      (Complex.ofReal_ne_zero.mpr hμ.ne')), pow_ne_zero (2 * s) hξ]

private lemma sum_expCoeff_eq {μ : ℝ} (hμ : 0 < μ) (a : ℂ) {ξ : ℂ} (hξ : ξ ≠ 0) (N : ℕ) :
    ∑ s ∈ Finset.range N, (-1 : ℂ) ^ s * Complex.parabolicCylinderUAsympCoeff (-a) s /
        exactInnerArg μ ξ ^ (2 * s) =
      ∑ s ∈ Finset.range N,
        Complex.parabolicCylinderUAsympCoeff (-a) s * (2 * (μ : ℂ)) ^ s / ξ ^ (2 * s) :=
  Finset.sum_congr rfl fun s _ ↦ by
    rw [exactInnerArg_pow_two_mul hμ ξ s,
      show (2 * (μ : ℂ)) ^ s = (-1 : ℂ) ^ s * (-2 * (μ : ℂ)) ^ s by rw [← mul_pow]; congr 1; ring]
    field_simp [pow_ne_zero s (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      (Complex.ofReal_ne_zero.mpr hμ.ne')), pow_ne_zero (2 * s) hξ]

private lemma inv_two_sqrt_mul_inv_arg {μ : ℝ} (hμ : 0 < μ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (1 / (2 * (Real.sqrt (2 * μ) : ℂ))) * (exactInnerArg μ ξ)⁻¹ = -Complex.I / (2 * ξ) := by
  set s := (Real.sqrt (2 * μ) : ℂ); have hs : s ≠ 0 := sqrt_two_mul_ne_zero hμ
  rw [exactInnerArg_apply, inv_div]; change (1 / (2 * s)) * (s / (Complex.I * ξ)) = _
  field_simp [hs, Complex.I_ne_zero, hξ]; rw [Complex.I_sq]; ring

private lemma rpow_neg_div_sqrt {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (k : ℕ) :
    (x / s) ^ (-(k : ℝ)) = s ^ k * x ^ (-(k : ℝ)) := by
  rw [Real.div_rpow hx.le hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le, neg_neg,
    Real.rpow_natCast, mul_comm]

private lemma pcU_ne_zero_of_asymp {b z : ℂ} {C : ℝ} (hz : z ≠ 0)
    (hCz : Real.sqrt (2 * C + 1) ≤ ‖z‖)
    (hb : ‖Complex.parabolicCylinderU b z - Complex.parabolicCylinderUAsympSum b z 1‖ ≤
      C * ‖Complex.exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ *
        ‖z‖ ^ (-(2 * ((1 : ℕ) : ℝ)))) : Complex.parabolicCylinderU b z ≠ 0 := by
  have hP : 0 < ‖Complex.exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ := norm_pos_iff.mpr
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr (Or.inl hz)))
  have hCz2 : C * ‖z‖ ^ (-(2 * ((1 : ℕ) : ℝ))) ≤ 1 / 2 := by
    rw [Nat.cast_one, mul_one, Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    by_cases hC : 0 ≤ 2 * C + 1
    · nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg (2 * C + 1)]
    · nlinarith [sq_nonneg ‖z‖]
  intro h0; rw [Complex.parabolicCylinderUAsympSum_def, h0, zero_sub, norm_neg] at hb
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
    Complex.parabolicCylinderUAsympCoeff_zero, div_one, mul_one] at hb
  linarith [(hb.trans_eq (mul_right_comm _ _ _)).trans
    (mul_le_mul_of_nonneg_right hCz2 (norm_nonneg _))]

/-- For $\mu > 0$ and $\delta \in (0, 3\pi/4)$, `exactInnerDenom μ ξ` and `exactInnerNum μ ξ`
are nonvanishing for sufficiently large $|\xi|$ in $|\arg(\mathrm{i}\xi/\sqrt{2\mu})| \le
3\pi/4 - \delta$. -/
theorem exists_exactInnerDenom_ne_zero_and_num_ne_zero {μ : ℝ} (hμ : 0 < μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 3 * Real.pi / 4) :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ : ℂ, R ≤ ‖ξ‖ → |(exactInnerArg μ ξ).arg| ≤ 3 * Real.pi / 4 - δ →
      exactInnerDenom μ ξ ≠ 0 ∧ exactInnerNum μ ξ ≠ 0 := by
  set a := innerOrder (μ : ℂ); set s2μ := Real.sqrt (2 * μ)
  obtain ⟨C₁, _, hC₁⟩ := Complex.exists_norm_parabolicCylinderU_sub_asympSum_le a 1 hδ₀ hδ₁
  obtain ⟨C₂, _, hC₂⟩ := Complex.exists_norm_parabolicCylinderU_sub_asympSum_le (a + 1) 1 hδ₀ hδ₁
  have hs2μ_pos : 0 < s2μ := Real.sqrt_pos.mpr (by linarith)
  set M := max 1 (max (Real.sqrt (2 * C₁ + 1)) (Real.sqrt (2 * C₂ + 1)))
  refine ⟨M * s2μ, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hs2μ_pos,
    fun ξ hξ hz_arg ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hξ)
  set z := exactInnerArg μ ξ; have hz_ne := exactInnerArg_ne_zero hμ hξ_ne
  have hz_norm : M ≤ ‖z‖ := by rw [norm_exactInnerArg μ ξ, le_div_iff₀ hs2μ_pos]; exact hξ
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz_norm
  rw [exactInnerDenom_apply, exactInnerNum_apply]
  exact ⟨pcU_ne_zero_of_asymp hz_ne ((le_max_left _ _ |>.trans (le_max_right _ _)).trans hz_norm)
      (hC₁ z hz_ne hz_arg hz1),
    pcU_ne_zero_of_asymp hz_ne ((le_max_right _ _ |>.trans (le_max_right _ _)).trans hz_norm)
      (hC₂ z hz_ne hz_arg hz1)⟩

private lemma sum_range3_div_sq {f : ℕ → ℂ} (hf0 : f 0 = 1) (ξ : ℂ) :
    ∑ s ∈ Finset.range 3, f s / ξ ^ (2 * s) = 1 + f 1 / ξ ^ 2 + f 2 / ξ ^ 4 := by
  simp [Finset.sum_range_succ, hf0, show 2 * 2 = 4 by norm_num]

private lemma poly_matching3_diff {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    let S_n := ∑ s ∈ Finset.range 3, numAlgCoeff μ s / ξ ^ (2 * s)
    let S_d := ∑ s ∈ Finset.range 3, denomAlgCoeff μ s / ξ ^ (2 * s)
    let m₃ : ℂ := -(1 / 4) - Complex.I * μ
    let m₅ : ℂ := Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2
    (-Complex.I / (2 * ξ)) * S_n - innerMatching3 μ ξ * S_d =
      -(m₃ * denomAlgCoeff μ 2 + m₅ * denomAlgCoeff μ 1) / ξ ^ 7 -
        (m₅ * denomAlgCoeff μ 2) / ξ ^ 9 := by
  intro S_n S_d m₃ m₅
  rw [show S_n = 1 + numAlgCoeff μ 1 / ξ ^ 2 + numAlgCoeff μ 2 / ξ ^ 4 from
      sum_range3_div_sq (numAlgCoeff_zero μ) ξ,
    show S_d = 1 + denomAlgCoeff μ 1 / ξ ^ 2 + denomAlgCoeff μ 2 / ξ ^ 4 from
      sum_range3_div_sq (denomAlgCoeff_zero μ) ξ,
    innerMatching3_apply, denomAlgCoeff_one hμ, numAlgCoeff_one hμ,
    denomAlgCoeff_apply μ 2, numAlgCoeff_apply μ 2, asympCoeff_two, asympCoeff_two,
    innerOrder_add_one, innerOrder_apply]; dsimp only [m₃, m₅]
  field_simp [hμ, hξ, pow_ne_zero 9 hξ]; ring_nf
  simp only [Complex.I_sq, I_pow_three, I_pow_four, I_pow_five]; ring

private lemma norm_div_pow_le {c ξ : ℂ} {k m : ℕ} (hkm : m ≤ k) (hξ : 1 ≤ ‖ξ‖) :
    ‖c / ξ ^ k‖ ≤ ‖c‖ * ‖ξ‖ ^ (-(m : ℝ)) := by
  rw [norm_div, norm_pow, div_eq_mul_inv, ← Real.rpow_natCast ‖ξ‖ k,
    ← Real.rpow_neg (lt_of_lt_of_le zero_lt_one hξ).le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hξ (neg_le_neg (Nat.cast_le.mpr hkm))) (norm_nonneg _)

private lemma inv_mul_le_quarter {x y : ℝ} (hx : 0 ≤ x) (hy : 4 * x + 1 ≤ y) :
    x * y⁻¹ ≤ 1 / 4 := by
  have hy_pos : 0 < y := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hy_pos]; linarith

/-- **Three-term far-field asymptotic expansion**:
`exactInnerSol μ ξ - innerMatching3 μ ξ = O(‖ξ‖⁻⁷)` as $|\xi| \to \infty$ in
$|\arg(\mathrm{i}\xi/\sqrt{2\mu})| \le 3\pi/4 - \delta$. -/
theorem isBigO_exactInnerSol_sub_innerMatching3 {μ : ℝ} (hμ : 0 < μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 3 * Real.pi / 4) :
    (fun ξ : ℂ ↦ exactInnerSol μ ξ - innerMatching3 (μ : ℂ) ξ) =O[
      Bornology.cobounded ℂ ⊓
        𝓟 {ξ : ℂ | ξ ≠ 0 ∧ |(exactInnerArg μ ξ).arg| ≤ 3 * Real.pi / 4 - δ}]
      (fun ξ : ℂ ↦ ‖ξ‖ ^ (-7 : ℝ)) := by
  set a := innerOrder (μ : ℂ); set μc := (μ : ℂ); set s2μ := Real.sqrt (2 * μ)
  have hμc : μc ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  obtain ⟨C₁, _, hC₁⟩ := Complex.exists_norm_parabolicCylinderU_sub_asympSum_le a 3 hδ₀ hδ₁
  obtain ⟨C₂, _, hC₂⟩ := Complex.exists_norm_parabolicCylinderU_sub_asympSum_le (a + 1) 3 hδ₀ hδ₁
  have hs2μ : 0 < s2μ := Real.sqrt_pos.mpr (by linarith)
  set Cd := C₁ * s2μ ^ 6; set Cn := C₂ / (2 * s2μ) * s2μ ^ 7
  set d₁ := denomAlgCoeff μc 1; set d₂ := denomAlgCoeff μc 2
  set m₃ := -(1 / 4) - Complex.I * μc
  set m₅ := Complex.I / 4 - 5 * μc / 2 - 6 * Complex.I * μc ^ 2
  set M_match := 1 / 2 + ‖m₃‖ + ‖m₅‖
  set C₀ := ‖-(m₃ * d₂ + m₅ * d₁)‖ + ‖m₅ * d₂‖ + Cn + M_match * Cd
  refine IsBigO.of_bound (2 * C₀) ?_; rw [eventually_inf_principal]
  set R := max (max 1 s2μ) (max (4 * (‖d₁‖ + ‖d₂‖) + 1) (4 * Cd + 1))
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with ξ hξ_R ⟨hξ_ne, hz_arg⟩
  rcases And.imp max_le_iff.mp max_le_iff.mp (max_le_iff.mp hξ_R) with ⟨⟨hξ1, hξs⟩, hξ_d, hξ_Cd⟩
  set z := exactInnerArg μ ξ; have hz_ne := exactInnerArg_ne_zero hμ hξ_ne
  have hz_norm : ‖z‖ = ‖ξ‖ / s2μ := norm_exactInnerArg μ ξ
  have hz1 : 1 ≤ ‖z‖ := by rw [hz_norm, le_div_iff₀ hs2μ, one_mul]; exact hξs
  have hξ_pos := norm_pos_iff.mpr hξ_ne; have hz_pos := norm_pos_iff.mpr hz_ne
  set P := Complex.exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2)
  have hP_ne : P ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr (Or.inl hz_ne))
  set S_d := ∑ s ∈ Finset.range 3, denomAlgCoeff μc s / ξ ^ (2 * s)
  set S_n := ∑ s ∈ Finset.range 3, numAlgCoeff μc s / ξ ^ (2 * s)
  have hpow_z : z ^ (-(a + 1) - 1 / 2) = z ^ (-a - 1 / 2) * z⁻¹ := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hz_ne]; congr 1; ring
  have hsum_d : Complex.parabolicCylinderUAsympSum a z 3 = P * S_d := by
    rw [Complex.parabolicCylinderUAsympSum_def]; dsimp only [P, S_d, μc, denomAlgCoeff]
    rw [sum_algCoeff_eq hμ a hξ_ne 3]
  have hsum_n : (1 / (2 * (s2μ : ℂ))) * Complex.parabolicCylinderUAsympSum (a + 1) z 3 =
      P * (-Complex.I / (2 * ξ)) * S_n := by
    rw [Complex.parabolicCylinderUAsympSum_def, hpow_z, sum_algCoeff_eq hμ (a + 1) hξ_ne 3,
      ← inv_two_sqrt_mul_inv_arg hμ hξ_ne]; dsimp only [P, S_n, numAlgCoeff, μc, s2μ, z]; ring
  set E_d := (exactInnerDenom μ ξ - P * S_d) / P
  set E_n := (exactInnerNum μ ξ / (2 * (s2μ : ℂ)) - P * (-Complex.I / (2 * ξ)) * S_n) / P
  have hEd_bound : ‖E_d‖ ≤ Cd * ‖ξ‖ ^ (-6 : ℝ) := by
    have hb1 := hC₁ z hz_ne hz_arg hz1; rw [hsum_d, ← exactInnerDenom_apply] at hb1
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hP_ne)]; refine hb1.trans_eq ?_
    rw [hz_norm, show -(2 * ((3 : ℕ) : ℝ)) = -((6 : ℕ) : ℝ) by norm_num,
      rpow_neg_div_sqrt hξ_pos hs2μ 6, Nat.cast_ofNat]; dsimp only [Cd, P]; ring
  have hEn_bound : ‖E_n‖ ≤ Cn * ‖ξ‖ ^ (-7 : ℝ) := by
    have hb2 : ‖Complex.parabolicCylinderU (a + 1) z -
        Complex.parabolicCylinderUAsympSum (a + 1) z 3‖ ≤
        C₂ * (‖P‖ * ‖z‖⁻¹) * ‖z‖ ^ (-(2 * (3 : ℝ))) := by
      simpa only [P, hpow_z, ← mul_assoc, norm_mul, norm_inv, Nat.cast_ofNat] using
        hC₂ z hz_ne hz_arg hz1
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hP_ne),
      show exactInnerNum μ ξ / (2 * (s2μ : ℂ)) - P * (-Complex.I / (2 * ξ)) * S_n =
        (1 / (2 * (s2μ : ℂ))) * (Complex.parabolicCylinderU (a + 1) z -
          Complex.parabolicCylinderUAsympSum (a + 1) z 3) by
        rw [← hsum_n, exactInnerNum_apply]; ring, norm_mul]
    refine (mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)).trans_eq ?_
    rw [show ‖(1 : ℂ) / (2 * (s2μ : ℂ))‖ = 1 / (2 * s2μ) by simp [Real.norm_of_nonneg hs2μ.le],
      ← Real.rpow_neg_one ‖z‖, show (1 / (2 * s2μ)) * (C₂ * (‖P‖ * ‖z‖ ^ (-1 : ℝ)) *
        ‖z‖ ^ (-(2 * (3 : ℝ)))) = (C₂ / (2 * s2μ)) * (‖z‖ ^ (-1 : ℝ) *
        ‖z‖ ^ (-(2 * (3 : ℝ)))) * ‖P‖ by ring, ← Real.rpow_add hz_pos,
      show (-1 : ℝ) + -(2 * (3 : ℝ)) = -((7 : ℕ) : ℝ) by norm_num, hz_norm,
      rpow_neg_div_sqrt hξ_pos hs2μ 7, Nat.cast_ofNat]; dsimp only [Cn]; ring
  have hden_ge : 1 / 2 ≤ ‖S_d + E_d‖ := by
    have h1 := norm_div_pow_le (c := d₁) (k := 2) (m := 1) (by norm_num) hξ1
    have h2 := norm_div_pow_le (c := d₂) (k := 4) (m := 1) (by norm_num) hξ1
    have hr6 : ‖ξ‖ ^ (-6 : ℝ) ≤ ‖ξ‖⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le hξ1 (by norm_num)).trans_eq (Real.rpow_neg_one ‖ξ‖)
    rw [Nat.cast_one, Real.rpow_neg_one] at h1 h2
    have hSd1 : ‖S_d - 1‖ ≤ 1 / 4 := by
      rw [show S_d - 1 = d₁ / ξ ^ 2 + d₂ / ξ ^ 4 by
        dsimp only [S_d, d₁, d₂]; rw [sum_range3_div_sq (denomAlgCoeff_zero _) ξ]; ring]
      linarith [norm_add_le (d₁ / ξ ^ 2) (d₂ / ξ ^ 4),
        inv_mul_le_quarter (by positivity : 0 ≤ ‖d₁‖ + ‖d₂‖) hξ_d]
    have hEd4 : ‖E_d‖ ≤ 1 / 4 := hEd_bound.trans ((mul_le_mul_of_nonneg_left hr6
      (by positivity)).trans (inv_mul_le_quarter (by positivity : 0 ≤ Cd) hξ_Cd))
    have htri := norm_add_le (S_d + E_d) (-(S_d - 1) - E_d)
    rw [show S_d + E_d + (-(S_d - 1) - E_d) = 1 by ring, norm_one] at htri
    linarith [(norm_sub_le (-(S_d - 1)) E_d).trans_eq (by rw [norm_neg])]
  have hmatch_bound : ‖innerMatching3 μc ξ‖ ≤ M_match * ‖ξ‖ ^ (-1 : ℝ) := by
    have h1 : ‖-Complex.I / (2 * ξ)‖ = (1 / 2) * ‖ξ‖ ^ (-1 : ℝ) := by
      simp [Real.rpow_neg_one]; ring
    have hm3 := norm_div_pow_le (c := m₃) (k := 3) (m := 1) (by norm_num) hξ1
    have hm5 := norm_div_pow_le (c := m₅) (k := 5) (m := 1) (by norm_num) hξ1
    rw [innerMatching3_apply]; rw [Nat.cast_one] at hm3 hm5
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add h1.le hm3) hm5).trans_eq (by dsimp only [M_match]; ring))
  have hsol_eq : exactInnerSol μ ξ - innerMatching3 μc ξ =
      (((-Complex.I / (2 * ξ)) * S_n - innerMatching3 μc ξ * S_d) + E_n -
        innerMatching3 μc ξ * E_d) / (S_d + E_d) := by
    have hden_ne : S_d + E_d ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_ge)
    have hnum_eq : exactInnerNum μ ξ / (2 * (s2μ : ℂ)) =
        P * ((-Complex.I / (2 * ξ)) * S_n + E_n) := by dsimp only [E_n]; field_simp [hP_ne]; ring
    have hden_eq : exactInnerDenom μ ξ = P * (S_d + E_d) := by
      dsimp only [E_d]; field_simp [hP_ne]; ring
    rw [exactInnerSol_apply, div_mul_eq_mul_div, one_mul, hnum_eq, hden_eq]
    field_simp [hP_ne, hden_ne]; ring
  have hnum_le : ‖((-Complex.I / (2 * ξ)) * S_n - innerMatching3 μc ξ * S_d) + E_n -
      innerMatching3 μc ξ * E_d‖ ≤ C₀ * ‖ξ‖ ^ (-7 : ℝ) := by
    have hp7 := norm_div_pow_le (c := -(m₃ * d₂ + m₅ * d₁)) (k := 7) (m := 7) le_rfl hξ1
    have hp9 := norm_div_pow_le (c := m₅ * d₂) (k := 9) (m := 7) (by norm_num) hξ1
    rw [Nat.cast_ofNat] at hp7 hp9
    have hmed : ‖innerMatching3 μc ξ * E_d‖ ≤ (M_match * Cd) * ‖ξ‖ ^ (-7 : ℝ) := by
      rw [norm_mul]; exact (mul_le_mul hmatch_bound hEd_bound (norm_nonneg _)
        (by positivity)).trans_eq (by rw [mul_mul_mul_comm, ← Real.rpow_add hξ_pos]; norm_num)
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [show (-Complex.I / (2 * ξ)) * S_n - innerMatching3 μc ξ * S_d =
      -(m₃ * d₂ + m₅ * d₁) / ξ ^ 7 - (m₅ * d₂) / ξ ^ 9 from poly_matching3_diff hμc hξ_ne]
    exact (add_le_add (add_le_add ((norm_sub_le _ _).trans (add_le_add hp7 hp9)) hEn_bound)
      hmed).trans_eq (by dsimp only [C₀]; ring)
  rw [hsol_eq, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge).trans_eq (by ring)

/-- **Leading far-field asymptotic** on any closed sector
$|\arg(\mathrm{i}\xi/\sqrt{2\mu})| \le 3\pi/4 - \delta$: $\xi U(\xi) \to -\mathrm{i}/2$. -/
theorem tendsto_mul_exactInnerSol_sector {μ : ℝ} (hμ : 0 < μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 3 * Real.pi / 4) :
    Tendsto (fun ξ : ℂ ↦ ξ * exactInnerSol μ ξ)
      (Bornology.cobounded ℂ ⊓
        𝓟 {ξ : ℂ | ξ ≠ 0 ∧ |(exactInnerArg μ ξ).arg| ≤ 3 * Real.pi / 4 - δ})
      (𝓝 (-Complex.I / 2)) := by
  set F := Bornology.cobounded ℂ ⊓
    𝓟 {ξ : ℂ | ξ ≠ 0 ∧ |(exactInnerArg μ ξ).arg| ≤ 3 * Real.pi / 4 - δ}
  have hnorm_top : Tendsto norm F atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hinv_zero : Tendsto (fun ξ : ℂ ↦ ξ⁻¹) F (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simp only [norm_inv]; exact tendsto_inv_atTop_zero.comp hnorm_top)
  have hmatch_lim : Tendsto (fun ξ : ℂ ↦ ξ * innerMatching3 (μ : ℂ) ξ) F
      (𝓝 (-Complex.I / 2)) := by
    set c₂ : ℂ := -(1 / 4) - Complex.I * (μ : ℂ)
    set c₄ : ℂ := Complex.I / 4 - 5 * (μ : ℂ) / 2 - 6 * Complex.I * (μ : ℂ) ^ 2
    have hp : Tendsto (fun ξ : ℂ ↦ -Complex.I / 2 + c₂ * (ξ⁻¹) ^ 2 + c₄ * (ξ⁻¹) ^ 4) F
        (𝓝 (-Complex.I / 2)) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv_zero.pow 2))).add
        (tendsto_const_nhds.mul (hinv_zero.pow 4))
    refine hp.congr' (eventually_inf_principal.mpr (Eventually.of_forall fun ξ hξ ↦ ?_))
    dsimp only; rw [innerMatching3_apply]; dsimp only [c₂, c₄]; field_simp [hξ.1]
  have hrem_zero : Tendsto (fun ξ : ℂ ↦ ξ * (exactInnerSol μ ξ - innerMatching3 (μ : ℂ) ξ))
      F (𝓝 0) := by
    refine ((IsBigO.of_bound 1 (Eventually.of_forall fun ξ ↦ by simp) :
      (fun ξ : ℂ ↦ ξ) =O[F] norm).mul
        (isBigO_exactInnerSol_sub_innerMatching3 hμ hδ₀ hδ₁)).trans_tendsto ?_
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6)).comp hnorm_top).congr' ?_
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)).filter_mono
      inf_le_left] with ξ hξ1
    have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ1
    change ‖ξ‖ ^ (-6 : ℝ) = ‖ξ‖ * ‖ξ‖ ^ (-7 : ℝ)
    rw [show (-6 : ℝ) = 1 + (-7 : ℝ) by norm_num, Real.rpow_add hξ_pos, Real.rpow_one]
  simpa only [add_zero] using (hmatch_lim.add hrem_zero).congr fun ξ ↦ by ring

/-- **Leading far-field asymptotic** along the negative imaginary axis
$\xi = -\mathrm{i} y$ ($y \to +\infty$): $(-\mathrm{i} y) U(-\mathrm{i} y) \to -\mathrm{i}/2$. -/
theorem tendsto_mul_exactInnerSol_atTop_neg_I {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun y : ℝ ↦ (-Complex.I * (y : ℂ)) * exactInnerSol μ (-Complex.I * (y : ℂ)))
      atTop (𝓝 (-Complex.I / 2)) := by
  refine (tendsto_mul_exactInnerSol_sector hμ (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos])).comp (tendsto_inf.mpr ⟨?_, ?_⟩)
  · refine tendsto_norm_atTop_iff_cobounded.mp (tendsto_id.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy; simp [id, abs_of_nonneg hy]
  · rw [tendsto_principal]; filter_upwards [eventually_gt_atTop (0 : ℝ)] with y (hy : 0 < y)
    rw [(exactInnerArg_neg_I_mul hμ hy).2, abs_zero]
    exact ⟨mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hy.ne'), by linarith [Real.pi_pos]⟩

end SectorialFarField

/-! ### 4. Exact Stokes constant and upper / lower sector Stokes expansions -/

section StokesExpansions

/-- Exact Stokes prefactor $\Lambda(\mu) =
\frac{\sqrt{\mu}\,(2\mu)^{\mathrm{i}/(4\mu)}}{\sqrt{\pi}\,\Gamma(-\mathrm{i}/(4\mu))}$. -/
def exactLambda (μ : ℝ) : ℂ :=
  ((Real.sqrt μ : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ)))) /
    ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (-Complex.I / (4 * (μ : ℂ))))

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactLambda`. -/
theorem exactLambda_def (μ : ℝ) : exactLambda μ =
    ((Real.sqrt μ : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ)))) /
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (-Complex.I / (4 * (μ : ℂ)))) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactLambda`. -/
@[simp, grind =] theorem exactLambda_apply (μ : ℝ) : exactLambda μ =
    ((Real.sqrt μ : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ)))) /
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (-Complex.I / (4 * (μ : ℂ)))) := by rfl

/-- Exact transseries multiplier $\sigma(\mu) = 2\pi\mathrm{i}\Lambda(\mu)$. -/
def exactSigma (μ : ℝ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * exactLambda μ

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactSigma`. -/
theorem exactSigma_def (μ : ℝ) :
    exactSigma μ = 2 * (Real.pi : ℂ) * Complex.I * exactLambda μ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactSigma`. -/
@[simp, grind =] theorem exactSigma_apply (μ : ℝ) :
    exactSigma μ = 2 * (Real.pi : ℂ) * Complex.I * exactLambda μ := by rfl

/-- Exact transseries exponential variable $\tau(\xi) = \sigma(\mu)\,\xi^{-\alpha(\mu)}\,
\mathrm{e}^{-\xi^2/(4\mu)}$. -/
def exactTau (μ : ℝ) (ξ : ℂ) : ℂ :=
  exactSigma μ * ξ ^ (-alphaExp (μ : ℂ)) * Complex.exp (-ξ ^ 2 / (4 * (μ : ℂ)))

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactTau`. -/
theorem exactTau_def (μ : ℝ) : exactTau μ = fun ξ : ℂ ↦
    exactSigma μ * ξ ^ (-alphaExp (μ : ℂ)) * Complex.exp (-ξ ^ 2 / (4 * (μ : ℂ))) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactTau`. -/
@[simp, grind =] theorem exactTau_apply (μ : ℝ) (ξ : ℂ) : exactTau μ ξ =
    exactSigma μ * ξ ^ (-alphaExp (μ : ℂ)) * Complex.exp (-ξ ^ 2 / (4 * (μ : ℂ))) := by rfl

/-- Analytic continuation of `exactTau` in polar coordinates $(r, \theta)$. -/
def exactTauCont (μ : ℝ) (r θ : ℝ) : ℂ :=
  exactSigma μ * Complex.parabolicCylinderUContPow (-alphaExp (μ : ℂ)) r θ *
    Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 / (4 * (μ : ℂ)))

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactTauCont`. -/
theorem exactTauCont_def (μ : ℝ) (r θ : ℝ) : exactTauCont μ r θ =
    exactSigma μ * Complex.parabolicCylinderUContPow (-alphaExp (μ : ℂ)) r θ *
      Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 / (4 * (μ : ℂ))) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactTauCont`. -/
@[simp, grind =] theorem exactTauCont_apply (μ : ℝ) (r θ : ℝ) : exactTauCont μ r θ =
    exactSigma μ * Complex.parabolicCylinderUContPow (-alphaExp (μ : ℂ)) r θ *
      Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 / (4 * (μ : ℂ))) := by rfl

/-- Agreement of `exactTauCont` and `exactTau` on $r > 0$, $\theta \in (-\pi, \pi]$. -/
theorem exactTauCont_eq_exactTau {μ r θ : ℝ} (hr : 0 < r) (hθ₁ : -Real.pi < θ)
    (hθ₂ : θ ≤ Real.pi) :
    exactTauCont μ r θ = exactTau μ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [exactTauCont_apply, exactTau_apply, Complex.parabolicCylinderUContPow_eq_cpow hr hθ₁ hθ₂]

/-- Nonvanishing of `Papers.arxiv_2307_10508.exactLambda` for $\mu > 0$. -/
theorem exactLambda_ne_zero {μ : ℝ} (hμ : 0 < μ) : exactLambda μ ≠ 0 := by
  have hGam : Complex.Gamma (-Complex.I / (4 * (μ : ℂ))) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have him := congrArg Complex.im hm
      rw [show -Complex.I / (4 * (μ : ℂ)) = ((-(1 / (4 * μ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring] at him; exact hμ.ne' (by simpa [Complex.mul_im] using him)
  rw [exactLambda_apply]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') hGam)

/-- Nonvanishing of `Papers.arxiv_2307_10508.exactSigma` for $\mu > 0$. -/
theorem exactSigma_ne_zero {μ : ℝ} (hμ : 0 < μ) : exactSigma μ ≠ 0 := by
  rw [exactSigma_apply]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) (exactLambda_ne_zero hμ)

/-- Nonvanishing of `Papers.arxiv_2307_10508.exactTau` for $\mu > 0$ and $\xi \neq 0$. -/
theorem exactTau_ne_zero {μ : ℝ} (hμ : 0 < μ) {ξ : ℂ} (hξ : ξ ≠ 0) : exactTau μ ξ ≠ 0 := by
  rw [exactTau_apply]; exact mul_ne_zero (mul_ne_zero (exactSigma_ne_zero hμ)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hξ))) (Complex.exp_ne_zero _)

/-- Nonvanishing polar base factor `exp (ξ^2 / (8μ)) * U_contPow (-a - 1/2) (r/√(2μ)) (θ + ψ)`. -/
def exactInnerBaseFactor (μ ψ r θ : ℝ) : ℂ :=
  Complex.exp (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 / (8 * (μ : ℂ))) *
    Complex.parabolicCylinderUContPow (-innerOrder (μ : ℂ) - 1 / 2)
      (r / Real.sqrt (2 * μ)) (θ + ψ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactInnerBaseFactor`. -/
theorem exactInnerBaseFactor_def (μ ψ r θ : ℝ) : exactInnerBaseFactor μ ψ r θ =
    Complex.exp (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 / (8 * (μ : ℂ))) *
      Complex.parabolicCylinderUContPow (-innerOrder (μ : ℂ) - 1 / 2)
        (r / Real.sqrt (2 * μ)) (θ + ψ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactInnerBaseFactor`. -/
@[simp, grind =] theorem exactInnerBaseFactor_apply (μ ψ r θ : ℝ) : exactInnerBaseFactor μ ψ r θ =
    Complex.exp (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 / (8 * (μ : ℂ))) *
      Complex.parabolicCylinderUContPow (-innerOrder (μ : ℂ) - 1 / 2)
        (r / Real.sqrt (2 * μ)) (θ + ψ) := by rfl

/-- Nonvanishing of `exactInnerBaseFactor` for $\mu > 0$ and $r > 0$. -/
theorem exactInnerBaseFactor_ne_zero {μ : ℝ} (hμ : 0 < μ) (ψ : ℝ) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) : exactInnerBaseFactor μ ψ r θ ≠ 0 := by
  have hrz : ((r / Real.sqrt (2 * μ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos hr (Real.sqrt_pos.mpr (by linarith))).ne'
  rw [exactInnerBaseFactor_apply, Complex.parabolicCylinderUContPow_def]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hrz)) (Complex.exp_ne_zero _))

/-- Holomorphic counterpart of `exactInnerBaseFactor` on `Complex.slitPlane`. -/
def exactInnerBaseHol (μ ψ : ℝ) (ξ : ℂ) : ℂ :=
  ((Real.sqrt (2 * μ) : ℂ) ^ (innerOrder (μ : ℂ) + 1 / 2) *
      Complex.exp (Complex.I * (-innerOrder (μ : ℂ) - 1 / 2) * (ψ : ℂ))) *
    Complex.exp (ξ ^ 2 / (8 * (μ : ℂ))) * ξ ^ (-innerOrder (μ : ℂ) - 1 / 2)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactInnerBaseHol`. -/
theorem exactInnerBaseHol_def (μ ψ : ℝ) : exactInnerBaseHol μ ψ = fun ξ : ℂ ↦
    ((Real.sqrt (2 * μ) : ℂ) ^ (innerOrder (μ : ℂ) + 1 / 2) *
        Complex.exp (Complex.I * (-innerOrder (μ : ℂ) - 1 / 2) * (ψ : ℂ))) *
      Complex.exp (ξ ^ 2 / (8 * (μ : ℂ))) * ξ ^ (-innerOrder (μ : ℂ) - 1 / 2) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactInnerBaseHol`. -/
@[simp, grind =] theorem exactInnerBaseHol_apply (μ ψ : ℝ) (ξ : ℂ) : exactInnerBaseHol μ ψ ξ =
    ((Real.sqrt (2 * μ) : ℂ) ^ (innerOrder (μ : ℂ) + 1 / 2) *
        Complex.exp (Complex.I * (-innerOrder (μ : ℂ) - 1 / 2) * (ψ : ℂ))) *
      Complex.exp (ξ ^ 2 / (8 * (μ : ℂ))) * ξ ^ (-innerOrder (μ : ℂ) - 1 / 2) := by rfl

/-- Nonvanishing of `exactInnerBaseHol` for $\mu > 0$ and $\xi \neq 0$. -/
theorem exactInnerBaseHol_ne_zero {μ : ℝ} (hμ : 0 < μ) (ψ : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    exactInnerBaseHol μ ψ ξ ≠ 0 := by
  rw [exactInnerBaseHol_apply]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (sqrt_two_mul_ne_zero hμ)))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hξ))

/-- Analyticity of `exactInnerBaseHol μ ψ` on `Complex.slitPlane`. -/
theorem analyticOnNhd_exactInnerBaseHol (μ ψ : ℝ) :
    AnalyticOnNhd ℂ (exactInnerBaseHol μ ψ) Complex.slitPlane := by
  rw [exactInnerBaseHol_def]; exact fun _ hξ ↦ (analyticAt_const.mul (by fun_prop)).mul
    (AnalyticAt.cpow analyticAt_id analyticAt_const hξ)

private lemma ofReal_div_cpow {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (γ : ℂ) :
    ((r / s : ℝ) : ℂ) ^ γ = (r : ℂ) ^ γ * (s : ℂ) ^ (-γ) := by
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hr hs).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
    ← Complex.ofReal_log (div_pos hr hs).le, Real.log_div hr.ne' hs.ne', Complex.ofReal_sub,
    ← Complex.ofReal_log hr.le, ← Complex.ofReal_log hs.le, ← Complex.exp_add]
  congr 1; ring

/-- Agreement of `exactInnerBaseFactor` and `exactInnerBaseHol` on $r > 0$,
$\theta \in (-\pi, \pi]$. -/
theorem exactInnerBaseFactor_eq_exactInnerBaseHol {μ : ℝ} (hμ : 0 < μ) (ψ : ℝ)
    {r θ : ℝ} (hr : 0 < r) (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    exactInnerBaseFactor μ ψ r θ =
      exactInnerBaseHol μ ψ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [exactInnerBaseFactor_apply, exactInnerBaseHol_apply,
    Complex.parabolicCylinderUContPow_add_theta, Complex.parabolicCylinderUContPow_def,
    ofReal_div_cpow hr (Real.sqrt_pos.mpr (by linarith)) (-innerOrder (μ : ℂ) - 1 / 2),
    show -(-innerOrder (μ : ℂ) - 1 / 2) = innerOrder (μ : ℂ) + 1 / 2 by ring]
  have hpow := @Complex.parabolicCylinderUContPow_eq_cpow (-innerOrder (μ : ℂ) - 1 / 2)
    r θ hr hθ₁ hθ₂
  rw [Complex.parabolicCylinderUContPow_def] at hpow
  rw [mul_right_comm ((r : ℂ) ^ _), hpow]; ring

private lemma log_ofReal_mul_exp_I {r θ : ℝ} (hr : 0 < r)
    (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    Complex.log ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (Real.log r : ℂ) + Complex.I * (θ : ℂ) := by
  rw [show (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, mul_comm (θ : ℂ)]]
  refine (Complex.log_exp ?_ ?_).trans (by ring) <;>
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]

/-- **Upper/Q1 phase relation for $\tau(\xi)$**: for $\mu > 0$, $r > 0$, and
$\theta \in (-\pi/2, \pi/2]$, $\tau(\xi) =
\sigma(\mu)\,\mathrm{e}^{-(\alpha(\mu)/2)\log(\xi^2) - \xi^2/(4\mu)}$. -/
theorem exactTau_upper_phase_eq {μ r θ : ℝ} (_hμ : 0 < μ) (hr : 0 < r)
    (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ ≤ Real.pi / 2) :
    let ξ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    exactTau μ ξ = exactSigma μ * Complex.exp (-alphaExp (μ : ℂ) / 2 * Complex.log (ξ ^ 2) -
      ξ ^ 2 / (4 * (μ : ℂ))) := by
  intro ξ
  have hξ_ne : ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hξ2 : ξ ^ 2 = ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    dsimp only [ξ]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  rw [exactTau_apply, Complex.cpow_def_of_ne_zero hξ_ne,
    show Complex.log (ξ ^ 2) = 2 * Complex.log ξ by
      rw [hξ2, log_ofReal_mul_exp_I (sq_pos_of_pos hr) (by linarith) (by linarith),
        Real.log_pow, Nat.cast_ofNat, log_ofReal_mul_exp_I hr (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])]; push_cast; ring,
    sub_eq_add_neg, Complex.exp_add, ← neg_div, mul_assoc]; congr 3; ring

/-- **Lower/Q2 phase relation for $\tau(\xi)$**: for $\mu > 0$, $r > 0$, and
$\theta \in (\pi/2, \pi]$, $\mathrm{e}^{-\pi/(2\mu)}\tau(\xi) =
-\sigma(\mu)\,\mathrm{e}^{-(\alpha(\mu)/2)\log(\xi^2) - \xi^2/(4\mu)}$. -/
theorem exactTau_lower_phase_eq {μ r θ : ℝ} (_hμ : 0 < μ) (hr : 0 < r)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ ≤ Real.pi) :
    let ξ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    (Real.exp (-Real.pi / (2 * μ)) : ℂ) * exactTau μ ξ =
      -exactSigma μ * Complex.exp (-alphaExp (μ : ℂ) / 2 * Complex.log (ξ ^ 2) -
        ξ ^ 2 / (4 * (μ : ℂ))) := by
  intro ξ
  have hξ_ne : ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hξ2 : ξ ^ 2 =
      ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ - 2 * Real.pi : ℝ) : ℂ)) := by
    dsimp only [ξ]; rw [mul_pow, ← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * (θ : ℂ)) =
        Complex.I * ((2 * θ - 2 * Real.pi : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; push_cast; rfl
  rw [exactTau_apply,
    show Complex.log (ξ ^ 2) = 2 * Complex.log ξ - 2 * (Real.pi : ℂ) * Complex.I by
      rw [hξ2, log_ofReal_mul_exp_I (sq_pos_of_pos hr) (by linarith) (by linarith),
        Real.log_pow, Nat.cast_ofNat, log_ofReal_mul_exp_I hr (by linarith [Real.pi_pos]) hθ₂]
      push_cast; ring, sub_eq_add_neg, Complex.exp_add,
    show -alphaExp (μ : ℂ) / 2 * (2 * Complex.log ξ - 2 * (Real.pi : ℂ) * Complex.I) =
      Complex.log ξ * (-alphaExp (μ : ℂ)) +
        ((Real.pi : ℂ) * Complex.I + ((-Real.pi / (2 * μ) : ℝ) : ℂ)) by
      rw [alphaExp_apply]; push_cast; ring_nf; rw [Complex.I_sq]; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    ← Complex.cpow_def_of_ne_zero hξ_ne, ← neg_div]; ring

/-- Factored order-`N` Stokes-switched expansion predicate for `exactInnerDenom` and
`exactInnerNum` at radius `r`, point `ξ`, base factor `P`, and exponential variable `τ`. -/
def ExactInnerStokesAt (μ : ℝ) (N : ℕ) (C r : ℝ) (ξ P τ : ℂ) : Prop :=
  ∃ E_d1 E_d2 E_n1 E_n2 : ℂ,
    ‖E_d1‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E_d2‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
    ‖E_n1‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E_n2‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
    exactInnerDenom μ ξ = P * (∑ s ∈ Finset.range N, denomAlgCoeff (μ : ℂ) s / ξ ^ (2 * s) +
      E_d1 + τ * (∑ s ∈ Finset.range N, denomExpCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_d2)) ∧
    exactInnerNum μ ξ / (2 * (Real.sqrt (2 * μ) : ℂ)) = P * ((-Complex.I / (2 * ξ)) *
      (∑ s ∈ Finset.range N, numAlgCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_n1) +
      ξ * τ * (∑ s ∈ Finset.range N, numExpCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_n2))

/-- Explicit defining formula for `Papers.arxiv_2307_10508.ExactInnerStokesAt`. -/
theorem exactInnerStokesAt_def (μ : ℝ) (N : ℕ) (C r : ℝ) (ξ P τ : ℂ) :
    ExactInnerStokesAt μ N C r ξ P τ = (∃ E_d1 E_d2 E_n1 E_n2 : ℂ,
      ‖E_d1‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E_d2‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
      ‖E_n1‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E_n2‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
      exactInnerDenom μ ξ = P * (∑ s ∈ Finset.range N, denomAlgCoeff (μ : ℂ) s / ξ ^ (2 * s) +
        E_d1 + τ * (∑ s ∈ Finset.range N, denomExpCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_d2)) ∧
      exactInnerNum μ ξ / (2 * (Real.sqrt (2 * μ) : ℂ)) = P * ((-Complex.I / (2 * ξ)) *
        (∑ s ∈ Finset.range N, numAlgCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_n1) +
        ξ * τ * (∑ s ∈ Finset.range N, numExpCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_n2))) := by rfl

/-- Characterization of `Papers.arxiv_2307_10508.ExactInnerStokesAt`. -/
@[simp, grind =] theorem exactInnerStokesAt_iff (μ : ℝ) (N : ℕ) (C r : ℝ) (ξ P τ : ℂ) :
    ExactInnerStokesAt μ N C r ξ P τ ↔ ∃ E_d1 E_d2 E_n1 E_n2 : ℂ,
      ‖E_d1‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E_d2‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
      ‖E_n1‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E_n2‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
      exactInnerDenom μ ξ = P * (∑ s ∈ Finset.range N, denomAlgCoeff (μ : ℂ) s / ξ ^ (2 * s) +
        E_d1 + τ * (∑ s ∈ Finset.range N, denomExpCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_d2)) ∧
      exactInnerNum μ ξ / (2 * (Real.sqrt (2 * μ) : ℂ)) = P * ((-Complex.I / (2 * ξ)) *
        (∑ s ∈ Finset.range N, numAlgCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_n1) +
        ξ * τ * (∑ s ∈ Finset.range N, numExpCoeff (μ : ℂ) s / ξ ^ (2 * s) + E_n2)) := by rfl

private def stokesCoeff (sgn : ℝ) (b : ℂ) : ℂ :=
  (sgn : ℂ) * (Complex.I * Complex.sqrt (2 * Real.pi) / Complex.Gamma (b + 1 / 2)) *
    Complex.exp (-((sgn : ℂ)) * Complex.I * Real.pi * b)

private lemma parabolicCylinderUContPow_add_exp (α β : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Complex.parabolicCylinderUContPow (α + β) r θ =
      Complex.parabolicCylinderUContPow α r θ * Complex.parabolicCylinderUContPow β r θ := by
  simp only [Complex.parabolicCylinderUContPow_def,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), mul_add, add_mul, Complex.exp_add]
  ring

private lemma stokes_scalar_eq_exactSigma {μ : ℝ} (hμ : 0 < μ) :
    (Complex.I * Complex.sqrt (2 * Real.pi) / Complex.Gamma (innerOrder (μ : ℂ) + 1 / 2)) *
      (Real.sqrt (2 * μ) : ℂ) ^ (alphaExp (μ : ℂ)) = exactSigma μ := by
  have hs2μ : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by linarith)
  have hs2μ_ne := sqrt_two_mul_ne_zero hμ; have h2μ : 0 < 2 * μ := by linarith
  have hpow : (Real.sqrt (2 * μ) : ℂ) ^ (alphaExp (μ : ℂ)) =
      (Real.sqrt (2 * μ) : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ))) := by
    rw [alphaExp_apply, Complex.cpow_add _ _ hs2μ_ne, Complex.cpow_one,
      Complex.cpow_def_of_ne_zero hs2μ_ne,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2μ.ne'),
      show Complex.log (Real.sqrt (2 * μ) : ℂ) = (1 / 2 : ℂ) * Complex.log ((2 * μ : ℝ) : ℂ) by
        rw [← Complex.ofReal_log hs2μ.le, ← Complex.ofReal_log h2μ.le, Real.sqrt_eq_rpow,
          Real.log_rpow h2μ]; push_cast; ring]; congr 2; ring
  have hsqrt : Complex.sqrt (2 * Real.pi) * (Real.sqrt (2 * μ) : ℂ) =
      2 * (Real.sqrt μ : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.sqrt, show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
      show 2 * Real.pi * (2 * μ) = 2 ^ 2 * μ * Real.pi by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; push_cast; ring
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpow, show innerOrder (μ : ℂ) + 1 / 2 = -Complex.I / (4 * (μ : ℂ)) by
      rw [innerOrder_apply]; ring, exactSigma_apply, exactLambda_apply]
  set g := Complex.Gamma (-Complex.I / (4 * (μ : ℂ)))
  rw [show Complex.I * Complex.sqrt (2 * Real.pi) / g *
        ((Real.sqrt (2 * μ) : ℂ) * ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ)))) =
      (Complex.sqrt (2 * Real.pi) * (Real.sqrt (2 * μ) : ℂ)) * Complex.I *
        ((2 * μ : ℝ) : ℂ) ^ (Complex.I / (4 * (μ : ℂ))) / g by ring, hsqrt]
  field_simp [hpi_ne]; rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]

private lemma stokes_coeffs_rel {μ : ℝ} (hμ : 0 < μ) {sgn ψ : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {τeff : ℂ} (hphase : (sgn : ℂ) *
      Complex.exp (-((sgn : ℂ)) * Complex.I * Real.pi * innerOrder (μ : ℂ)) *
      Complex.exp (Complex.I * (-alphaExp (μ : ℂ)) * (ψ : ℂ)) = τeff) :
    stokesCoeff sgn (innerOrder (μ : ℂ)) * (Real.sqrt (2 * μ) : ℂ) ^ (alphaExp (μ : ℂ)) *
        Complex.exp (Complex.I * (-alphaExp (μ : ℂ)) * (ψ : ℂ)) = τeff * exactSigma μ ∧
      stokesCoeff sgn (innerOrder (μ : ℂ) + 1) =
        -(1 / (innerOrder (μ : ℂ) + 1 / 2)) * stokesCoeff sgn (innerOrder (μ : ℂ)) := by
  set a := innerOrder (μ : ℂ); refine ⟨by
    rw [← hphase, ← stokes_scalar_eq_exactSigma hμ]; dsimp only [stokesCoeff]; ring, ?_⟩
  have ha_ne : a + 1 / 2 ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    rw [show a + 1 / 2 = ((-(1 / (4 * μ)) : ℝ) : ℂ) * Complex.I by
      dsimp only [a]; rw [innerOrder_apply]; push_cast; ring] at him
    exact hμ.ne' (by simpa using him)
  have hexp1 : Complex.exp (-((sgn : ℂ)) * Complex.I * Real.pi * (a + 1)) =
      -Complex.exp (-((sgn : ℂ)) * Complex.I * Real.pi * a) := by
    rw [mul_add, mul_one, Complex.exp_add]
    rcases hsgn with rfl | rfl <;> simp [Complex.exp_neg, mul_comm Complex.I]
  dsimp only [stokesCoeff]
  rw [show a + 1 + 1 / 2 = (a + 1 / 2) + 1 by ring, Complex.Gamma_add_one _ ha_ne, hexp1]
  field_simp [ha_ne]

private lemma stokes_err_rescale {μ : ℝ} (_hμ : 0 < μ) (N : ℕ) {C₁ C₂ r : ℝ}
    (hr : Real.sqrt (2 * μ) ≤ r) (E : ℂ)
    (h1 : ‖E‖ ≤ C₁ * (r / Real.sqrt (2 * μ)) ^ (-(2 * (N : ℝ))) ∨
      ‖E‖ ≤ C₂ * (r / Real.sqrt (2 * μ)) ^ (-(2 * (N : ℝ)))) :
    ‖E‖ ≤ max C₁ C₂ * Real.sqrt (2 * μ) ^ (2 * N) * r ^ (-(2 * (N : ℝ))) := by
  have hs2μ : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by linarith)
  have hr_pos := lt_of_lt_of_le hs2μ hr
  have hsc : (r / Real.sqrt (2 * μ)) ^ (-(2 * (N : ℝ))) =
      Real.sqrt (2 * μ) ^ (2 * N) * r ^ (-(2 * (N : ℝ))) := by
    rw [show -(2 * (N : ℝ)) = -(((2 * N : ℕ) : ℝ)) by push_cast; ring,
      rpow_neg_div_sqrt hr_pos hs2μ (2 * N)]
  rcases h1 with h | h <;> exact h.trans (by
    rw [hsc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by simp) (by positivity))

private def pcUStokesEq (a : ℂ) (N : ℕ) (sgn rz θz : ℝ) (E₁ E₂ : ℂ) : Prop :=
  let z : ℂ := (rz : ℂ) * Complex.exp (Complex.I * (θz : ℂ))
  Complex.parabolicCylinderU a z = Complex.exp (-z ^ 2 / 4) *
    Complex.parabolicCylinderUContPow (-a - 1 / 2) rz θz *
    (∑ s ∈ Finset.range N, Complex.parabolicCylinderUAsympCoeff a s / z ^ (2 * s) + E₁) +
    stokesCoeff sgn a * Complex.exp (z ^ 2 / 4) *
      Complex.parabolicCylinderUContPow (a - 1 / 2) rz θz *
      (∑ s ∈ Finset.range N, (-1 : ℂ) ^ s *
        Complex.parabolicCylinderUAsympCoeff (-a) s / z ^ (2 * s) + E₂)

private lemma stokes_exact_of_pcU {μ : ℝ} (hμ : 0 < μ) (N : ℕ) {sgn ψ r θ Cd Cn : ℝ}
    {τeff : ℂ} (hsgn : sgn = 1 ∨ sgn = -1) (hr : Real.sqrt (2 * μ) ≤ r)
    (hψ : Complex.exp (Complex.I * (ψ : ℂ)) = Complex.I)
    (hphase : (sgn : ℂ) * Complex.exp (-((sgn : ℂ)) * Complex.I * Real.pi * innerOrder (μ : ℂ)) *
      Complex.exp (Complex.I * (-alphaExp (μ : ℂ)) * (ψ : ℂ)) = τeff)
    (hUd : ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ Cd * (r / Real.sqrt (2 * μ)) ^ (-(2 * (N : ℝ))) ∧
      ‖E₂‖ ≤ Cd * (r / Real.sqrt (2 * μ)) ^ (-(2 * (N : ℝ))) ∧
      pcUStokesEq (innerOrder (μ : ℂ)) N sgn (r / Real.sqrt (2 * μ)) (θ + ψ) E₁ E₂)
    (hUn : ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ Cn * (r / Real.sqrt (2 * μ)) ^ (-(2 * (N : ℝ))) ∧
      ‖E₂‖ ≤ Cn * (r / Real.sqrt (2 * μ)) ^ (-(2 * (N : ℝ))) ∧
      pcUStokesEq (innerOrder (μ : ℂ) + 1) N sgn (r / Real.sqrt (2 * μ)) (θ + ψ) E₁ E₂) :
    let ξ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    ExactInnerStokesAt μ N (max Cd Cn * Real.sqrt (2 * μ) ^ (2 * N)) r ξ
      (exactInnerBaseFactor μ ψ r θ) (τeff * exactTauCont μ r θ) := by
  intro ξ; obtain ⟨E_d1, E_d2, hEd1, hEd2, hUd⟩ := hUd
  obtain ⟨E_n1, E_n2, hEn1, hEn2, hUn⟩ := hUn
  obtain ⟨hc_d, hc_n⟩ := stokes_coeffs_rel hμ hsgn hphase
  set a := innerOrder (μ : ℂ); set rz := r / Real.sqrt (2 * μ); set θz := θ + ψ
  set P := exactInnerBaseFactor μ ψ r θ
  have hs2μ : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by linarith)
  have hr_pos := lt_of_lt_of_le hs2μ hr; have hrz_pos := div_pos hr_pos hs2μ
  have hξ_ne : ξ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
  have hz_polar : exactInnerArg μ ξ = (rz : ℂ) * Complex.exp (Complex.I * (θz : ℂ)) := by
    rw [exactInnerArg_apply]; dsimp only [rz, θz, ξ]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hψ, Complex.ofReal_div]; ring
  have hbase_d : Complex.exp (-(exactInnerArg μ ξ) ^ 2 / 4) *
      Complex.parabolicCylinderUContPow (-a - 1 / 2) rz θz = P := by
    dsimp only [P]; rw [exactInnerBaseFactor_apply, exactInnerArg_sq hμ ξ]; congr 2; ring
  have hbase_n : Complex.exp (-(exactInnerArg μ ξ) ^ 2 / 4) *
      Complex.parabolicCylinderUContPow (-(a + 1) - 1 / 2) rz θz = P * (exactInnerArg μ ξ)⁻¹ := by
    rw [show -(a + 1) - 1 / 2 = (-a - 1 / 2) + (-1) by ring,
      parabolicCylinderUContPow_add_exp _ _ hrz_pos, ← mul_assoc, hbase_d,
      Complex.parabolicCylinderUContPow_def, Complex.cpow_neg_one, mul_neg_one, neg_mul,
      Complex.exp_neg, hz_polar, mul_inv]
  have hpref2 : stokesCoeff sgn a * Complex.exp ((exactInnerArg μ ξ) ^ 2 / 4) *
      Complex.parabolicCylinderUContPow (a - 1 / 2) rz θz = P * (τeff * exactTauCont μ r θ) := by
    rw [show a - 1 / 2 = (-a - 1 / 2) + (-alphaExp (μ : ℂ)) by
        rw [alphaExp_eq]; dsimp only [a]; ring, parabolicCylinderUContPow_add_exp _ _ hrz_pos,
      show Complex.parabolicCylinderUContPow (-alphaExp (μ : ℂ)) rz θz =
        (Real.sqrt (2 * μ) : ℂ) ^ (alphaExp (μ : ℂ)) *
          Complex.parabolicCylinderUContPow (-alphaExp (μ : ℂ)) r θ *
          Complex.exp (Complex.I * (-alphaExp (μ : ℂ)) * (ψ : ℂ)) by
        dsimp only [θz, rz]
        rw [Complex.parabolicCylinderUContPow_add_theta, Complex.parabolicCylinderUContPow_def,
          ofReal_div_cpow hr_pos hs2μ (-alphaExp (μ : ℂ)),
          Complex.parabolicCylinderUContPow_def, neg_neg]; ring,
      show Complex.exp ((exactInnerArg μ ξ) ^ 2 / 4) =
        Complex.exp (-(exactInnerArg μ ξ) ^ 2 / 4) * Complex.exp (-ξ ^ 2 / (4 * (μ : ℂ))) by
        rw [← Complex.exp_add, exactInnerArg_sq hμ ξ]; congr 1; ring,
      exactTauCont_apply, ← mul_assoc τeff, ← mul_assoc τeff, ← hc_d, ← hbase_d]
    dsimp only [ξ]; ring
  dsimp only [pcUStokesEq] at hUd hUn; rw [← hz_polar] at hUd hUn
  refine ⟨E_d1, E_d2, E_n1, E_n2, stokes_err_rescale hμ N hr E_d1 (Or.inl hEd1),
    stokes_err_rescale hμ N hr E_d2 (Or.inl hEd2), stokes_err_rescale hμ N hr E_n1 (Or.inr hEn1),
    stokes_err_rescale hμ N hr E_n2 (Or.inr hEn2), ?_, ?_⟩
  · rw [exactInnerDenom_apply, hUd, hbase_d, sum_algCoeff_eq hμ a hξ_ne N,
      sum_expCoeff_eq hμ a hξ_ne N, hpref2]; dsimp only [denomAlgCoeff, denomExpCoeff, a]; ring
  · set s2 := 1 / (2 * (Real.sqrt (2 * μ) : ℂ))
    have hpow_z : Complex.parabolicCylinderUContPow (a + 1 - 1 / 2) rz θz =
        Complex.parabolicCylinderUContPow (a - 1 / 2) rz θz * exactInnerArg μ ξ := by
      rw [show a + 1 - 1 / 2 = (a - 1 / 2) + 1 by ring,
        parabolicCylinderUContPow_add_exp _ _ hrz_pos,
        show Complex.parabolicCylinderUContPow 1 rz θz = exactInnerArg μ ξ by
          rw [Complex.parabolicCylinderUContPow_def, Complex.cpow_one, mul_one, ← hz_polar]]
    have hnum_z : s2 * (-1 / (a + 1 / 2)) * exactInnerArg μ ξ = ξ := by
      set s := (Real.sqrt (2 * μ) : ℂ); have hs := sqrt_two_mul_ne_zero hμ
      have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
      rw [show a + 1 / 2 = -Complex.I / (4 * (μ : ℂ)) by
        dsimp only [a]; rw [innerOrder_apply]; ring, exactInnerArg_apply]
      change (1 / (2 * s)) * (-1 / (-Complex.I / (4 * (μ : ℂ)))) * (Complex.I * ξ / s) = ξ
      field_simp [hs, hμc, Complex.I_ne_zero]; rw [sqrt_two_mul_sq hμ]; field_simp [hμc]; norm_num
    have h1 : s2 * (P * (exactInnerArg μ ξ)⁻¹) = P * (-Complex.I / (2 * ξ)) := by
      dsimp only [s2]; rw [mul_left_comm, mul_comm P _, inv_two_sqrt_mul_inv_arg hμ hξ_ne]; ring
    have h2 : s2 * (stokesCoeff sgn (a + 1) * Complex.exp ((exactInnerArg μ ξ) ^ 2 / 4) *
          Complex.parabolicCylinderUContPow (a + 1 - 1 / 2) rz θz) =
        P * (ξ * (τeff * exactTauCont μ r θ)) := by
      symm; rw [mul_left_comm P ξ, ← hpref2, ← hnum_z]; symm; rw [hpow_z, hc_n]; ring
    rw [exactInnerNum_apply, hUn, hbase_n, sum_algCoeff_eq hμ (a + 1) hξ_ne N,
      sum_expCoeff_eq hμ (a + 1) hξ_ne N, show ∀ x y : ℂ,
        (x + y) / (2 * (Real.sqrt (2 * μ) : ℂ)) = s2 * x + s2 * y from
        fun _ _ ↦ by dsimp only [s2]; ring, ← mul_assoc s2, h1, ← mul_assoc s2, h2]
    dsimp only [numAlgCoeff, numExpCoeff, a]; ring

/-- **Upper-sector Stokes-switched asymptotic expansions** ($\theta \in [-\pi/4 + \delta,
3\pi/4 - \delta]$, covering Sector ②, $\theta = \pi/4$, and Sector ③). -/
theorem exists_exactInner_stokes_upper {μ : ℝ} (hμ : 0 < μ) (N : ℕ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi / 2) :
    ∃ C ≥ 0, ∀ r : ℝ, Real.sqrt (2 * μ) ≤ r →
      ∀ θ ∈ Icc (-(Real.pi / 4) + δ) (3 * Real.pi / 4 - δ),
        let ξ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        ExactInnerStokesAt μ N C r ξ (exactInnerBaseHol μ (Real.pi / 2) ξ) (exactTau μ ξ) := by
  obtain ⟨Cd, _, hCd⟩ :=
    Complex.exists_parabolicCylinderU_stokes_upper (innerOrder (μ : ℂ)) N hδ₀ hδ₁
  obtain ⟨Cn, _, hCn⟩ :=
    Complex.exists_parabolicCylinderU_stokes_upper (innerOrder (μ : ℂ) + 1) N hδ₀ hδ₁
  refine ⟨max Cd Cn * Real.sqrt (2 * μ) ^ (2 * N), by positivity, fun r hr θ hθ ↦ ?_⟩
  have hs2μ : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by linarith)
  have hr_pos := lt_of_lt_of_le hs2μ hr
  have hψ : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm, Complex.exp_pi_div_two_mul_I]
  have hphase : (1 : ℂ) * Complex.exp (-((1 : ℂ)) * Complex.I * Real.pi * innerOrder (μ : ℂ)) *
      Complex.exp (Complex.I * (-alphaExp (μ : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ)) = 1 := by
    rw [one_mul, ← Complex.exp_add, show -1 * Complex.I * Real.pi * innerOrder (μ : ℂ) +
      Complex.I * (-alphaExp (μ : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ) = 0 by
        rw [innerOrder_apply, alphaExp_apply]; push_cast; ring, Complex.exp_zero]
  have hθ' : θ + Real.pi / 2 ∈ Icc (Real.pi / 4 + δ) (5 * Real.pi / 4 - δ) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨E_d1, E_d2, hEd1, hEd2, hd⟩ := hCd _ ((one_le_div hs2μ).mpr hr) _ hθ'
  obtain ⟨E_n1, E_n2, hEn1, hEn2, hn⟩ := hCn _ ((one_le_div hs2μ).mpr hr) _ hθ'
  have hst := stokes_exact_of_pcU hμ N (Or.inl rfl) hr hψ hphase
    ⟨E_d1, E_d2, hEd1, hEd2, by simpa [pcUStokesEq, stokesCoeff] using hd⟩
    ⟨E_n1, E_n2, hEn1, hEn2, by simpa [pcUStokesEq, stokesCoeff] using hn⟩
  have hb1 : -Real.pi < θ := by linarith [hθ.1, Real.pi_pos]
  have hb2 : θ ≤ Real.pi := by linarith [hθ.2, Real.pi_pos]
  rwa [exactInnerBaseFactor_eq_exactInnerBaseHol hμ _ hr_pos hb1 hb2,
    exactTauCont_eq_exactTau hr_pos hb1 hb2, one_mul] at hst

/-- **Lower-sector Stokes-switched asymptotic expansions** ($\theta \in [\pi/4 + \delta,
5\pi/4 - \delta]$, covering $\theta = 3\pi/4$ and Sector ④). -/
theorem exists_exactInner_stokes_lower {μ : ℝ} (hμ : 0 < μ) (N : ℕ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi / 2) :
    ∃ C ≥ 0, ∀ r : ℝ, Real.sqrt (2 * μ) ≤ r →
      ∀ θ ∈ Icc (Real.pi / 4 + δ) (5 * Real.pi / 4 - δ),
        let ξ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        ExactInnerStokesAt μ N C r ξ (exactInnerBaseFactor μ (-(3 * Real.pi / 2)) r θ)
          ((Real.exp (-Real.pi / (2 * μ)) : ℂ) * exactTauCont μ r θ) := by
  obtain ⟨Cd, _, hCd⟩ :=
    Complex.exists_parabolicCylinderU_stokes_lower (innerOrder (μ : ℂ)) N hδ₀ hδ₁
  obtain ⟨Cn, _, hCn⟩ :=
    Complex.exists_parabolicCylinderU_stokes_lower (innerOrder (μ : ℂ) + 1) N hδ₀ hδ₁
  refine ⟨max Cd Cn * Real.sqrt (2 * μ) ^ (2 * N), by positivity, fun r hr θ hθ ↦ ?_⟩
  have hs2μ : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by linarith)
  set ψ := -(3 * Real.pi / 2)
  have hψ : Complex.exp (Complex.I * (ψ : ℂ)) = Complex.I := by
    rw [show Complex.I * (ψ : ℂ) = (Real.pi / 2 : ℂ) * Complex.I - 2 * Real.pi * Complex.I by
      dsimp only [ψ]; push_cast; ring, Complex.exp_sub, Complex.exp_pi_div_two_mul_I,
      Complex.exp_two_pi_mul_I, div_one]
  have hphase : ((-1 : ℝ) : ℂ) *
      Complex.exp (-(((-1 : ℝ) : ℂ)) * Complex.I * Real.pi * innerOrder (μ : ℂ)) *
      Complex.exp (Complex.I * (-alphaExp (μ : ℂ)) * (ψ : ℂ)) =
      (Real.exp (-Real.pi / (2 * μ)) : ℂ) := by
    push_cast; simp only [neg_neg, one_mul, neg_mul]
    rw [← Complex.exp_add, show Complex.I * Real.pi * innerOrder (μ : ℂ) +
        Complex.I * (-alphaExp (μ : ℂ)) * (ψ : ℂ) =
        (Real.pi : ℂ) * Complex.I + ((-Real.pi / (2 * μ) : ℝ) : ℂ) by
        dsimp only [ψ]; rw [innerOrder_apply, alphaExp_apply]; push_cast; ring_nf
        rw [Complex.I_sq]; ring, Complex.exp_add, Complex.exp_pi_mul_I]; push_cast; ring
  have hθ' : θ + ψ ∈ Icc (-(5 * Real.pi / 4) + δ) (-(Real.pi / 4) - δ) :=
    ⟨by dsimp only [ψ]; linarith [hθ.1], by dsimp only [ψ]; linarith [hθ.2]⟩
  obtain ⟨E_d1, E_d2, hEd1, hEd2, hd⟩ := hCd _ ((one_le_div hs2μ).mpr hr) _ hθ'
  obtain ⟨E_n1, E_n2, hEn1, hEn2, hn⟩ := hCn _ ((one_le_div hs2μ).mpr hr) _ hθ'
  exact stokes_exact_of_pcU hμ N (Or.inr rfl) hr hψ hphase
    ⟨E_d1, E_d2, hEd1, hEd2, hd.trans (by dsimp only [pcUStokesEq, stokesCoeff]; simp only [
      Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul, neg_mul]; ring)⟩
    ⟨E_n1, E_n2, hEn1, hEn2, hn.trans (by dsimp only [pcUStokesEq, stokesCoeff]; simp only [
      Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul, neg_mul]; ring)⟩

/-- **Quadrant-2 principal-branch specialization** of `exists_exactInner_stokes_lower` for
$0 < \delta \le \pi/4$, $r \ge \sqrt{2\mu}$, and $\theta \in [\pi/4 + \delta, \pi]$. -/
theorem exists_exactInner_stokes_lower_Q2 {μ : ℝ} (hμ : 0 < μ) (N : ℕ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.pi / 4) :
    ∃ C ≥ 0, ∀ r : ℝ, Real.sqrt (2 * μ) ≤ r →
      ∀ θ ∈ Icc (Real.pi / 4 + δ) Real.pi,
        let ξ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        ExactInnerStokesAt μ N C r ξ (exactInnerBaseHol μ (-(3 * Real.pi / 2)) ξ)
          ((Real.exp (-Real.pi / (2 * μ)) : ℂ) * exactTau μ ξ) := by
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_exactInner_stokes_lower hμ N hδ₀ (lt_of_le_of_lt hδ₁ (by linarith [Real.pi_pos]))
  refine ⟨C, hC_nn, fun r hr θ hθ ↦ ?_⟩
  have hr_pos := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hr
  have hb1 : -Real.pi < θ := by linarith [hθ.1, Real.pi_pos]
  simpa only [exactInnerBaseFactor_eq_exactInnerBaseHol hμ _ hr_pos hb1 hθ.2,
    exactTauCont_eq_exactTau hr_pos hb1 hθ.2] using hC r hr θ ⟨hθ.1, by linarith [hθ.2]⟩

end StokesExpansions

end Papers.arxiv_2307_10508

end
