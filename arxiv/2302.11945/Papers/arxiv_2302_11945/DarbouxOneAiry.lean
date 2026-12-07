module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2302_11945.DarbouxOne
public import Papers.arxiv_2302_11945.DiffOps

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Airy Separation and Laurenzi Polynomials for 2D Darboux Space $D_{\mathrm{I}}$

Formalizes the Airy separation-of-variables solution, differential-operator evaluations, and
Laurenzi derivative-reduction polynomials for the 2D Darboux space $D_{\mathrm{I}}$ from
Section 3.1 (lines 262–291) of Marquette–Zhang–Zhang (`arXiv:2302.11945v2`).

## Main declarations

* `darbouxOne_airy_ode`, `darbouxOne_airy_separation_pde`: repaired Airy ODE and 2D Schrödinger
  PDE separation solution on `{x | α * x + β ≠ 0}` with scaling `κ ^ 3 * α ^ 2 = E` and shifted
  argument `κ * (α * x + β - (r + c₁) / E)`.
* `darbouxOne_airy_X₁_apply`, `darbouxOne_airy_F_apply`, `darbouxOne_airy_X₂_apply`: exact
  differential-operator evaluations on `Ψ_r(x, y) = X(x) * a₃ exp(sr * y)`.
* `erratum_eq30_scaling`, `erratum_eq30_alpha_scaling`, `erratum_eq30_shift`,
  `erratum_line271_F_sign`, `erratum_line272_X₂_coeffs`: counterexamples to `\eqref{eq:30}` and
  lines 271–272 of `arXiv:2302.11945v2`.
* `laurenziP`, `laurenziQ`, `iteratedDeriv_eq_laurenzi`, `darbouxOne_airy_iteratedDeriv`,
  `laurenziP_eq_sum`, `laurenziQ_eq_sum`: recurrence, Airy derivative reduction, and verified
  Abramochkin–Razueva (`MR3798007`) binomial-Pochhammer closed forms for the Laurenzi polynomials.
* `erratum_laurenziQ_exponent`, `erratum_line276_laurenzi`: counterexamples to the misprinted
  exponent `x^{3m-n}` on line 291 and unscaled formula on line 276.

## Source correspondence

* Section 3.1, lines 262–291 (`\label{eq:30}`, Abramochkin–Razueva `MR3798007`) of
  Marquette–Zhang–Zhang, `arXiv:2302.11945v2`.

## Formalization Notes

* Eq. `\eqref{eq:30}` (lines 264–265): the Airy scaling is written `E^{-2/3}` instead of
  `(E / α^2)^{1/3}`, and the shift `z(x) = α x + β - r^2 / E` uses `r^2` instead of `r + c₁`.
* Lines 271–272: `\hat{F} \Psi_r` has a spurious `- α √E` factor (`+ √r X'(x) Y(y)`);
  `\hat{X}_2 \Psi_r` has a spurious `α √E`, wrong `+ x r^2` instead of `- x r`, and wrong
  `- α y^2 E / 2` instead of `- α y^2 E / 4`.
* Line 276: `X^{(n)} Y = P_n(z(x)) X Y + α √E Q_n(z(x)) X^{(1)} Y` omits the chain-rule scaling
  `(κ α)^n` and inserts `α √E`.
* Line 291: `Q_n(x)` prints `x^{3m - n}` instead of `x^{3m + 1 - n}`.
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxOne

open scoped ContDiff

section AirySeparation

private lemma airyLinComb_contDiff (a₁ a₂ : ℝ) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ a₁ * Real.airyAi u + a₂ * Real.airyBi u) :=
  (contDiff_const.mul Real.contDiff_airyAi).add (contDiff_const.mul Real.contDiff_airyBi)

private lemma airyLinComb_deriv_deriv (a₁ a₂ u : ℝ) :
    let w : ℝ → ℝ := fun s ↦ a₁ * Real.airyAi s + a₂ * Real.airyBi s
    deriv (deriv w) u = u * w u := by
  intro w
  have hd1 : ∀ s, HasDerivAt w
      (a₁ * deriv Real.airyAi s + a₂ * deriv Real.airyBi s) s := fun s ↦
    (Real.differentiable_airyAi.differentiableAt.hasDerivAt.const_mul a₁).add
      (Real.differentiable_airyBi.differentiableAt.hasDerivAt.const_mul a₂)
  have hev : deriv w = fun s ↦ a₁ * deriv Real.airyAi s + a₂ * deriv Real.airyBi s :=
    funext fun s ↦ (hd1 s).deriv
  have hdAi' : DifferentiableAt ℝ (deriv Real.airyAi) u :=
    ((Real.contDiff_airyAi.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).deriv' (n := 1)).differentiable
      (by simp) u
  have hdBi' : DifferentiableAt ℝ (deriv Real.airyBi) u :=
    ((Real.contDiff_airyBi.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).deriv' (n := 1)).differentiable
      (by simp) u
  have hd2 : HasDerivAt (fun s ↦ a₁ * deriv Real.airyAi s + a₂ * deriv Real.airyBi s)
      (a₁ * deriv (deriv Real.airyAi) u + a₂ * deriv (deriv Real.airyBi) u) u :=
    (hdAi'.hasDerivAt.const_mul a₁).add (hdBi'.hasDerivAt.const_mul a₂)
  rw [hev, hd2.deriv, Real.deriv_deriv_airyAi, Real.deriv_deriv_airyBi]
  dsimp only [w]
  ring

private lemma deriv_comp_affine {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (m b x : ℝ) :
    deriv (fun t ↦ w (m * t + b)) x = m * deriv w (m * x + b) := by
  have haff : HasDerivAt (fun t : ℝ ↦ m * t + b) m x := by
    simpa using ((hasDerivAt_id x).const_mul m).add_const b
  have hdw : HasDerivAt w (deriv w (m * x + b)) (m * x + b) :=
    (hw.differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ w (m * t + b)) (deriv w (m * x + b) * m) x :=
    hdw.comp x haff
  exact hcomp.deriv.trans (mul_comm _ _)

private lemma deriv_deriv_comp_affine {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (m b x : ℝ) :
    deriv (deriv (fun t ↦ w (m * t + b))) x = m ^ 2 * deriv (deriv w) (m * x + b) := by
  have hev : deriv (fun t ↦ w (m * t + b)) = fun t ↦ m * deriv w (m * t + b) :=
    funext fun t ↦ deriv_comp_affine hw m b t
  have hw' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  rw [hev]
  have haff : HasDerivAt (fun t : ℝ ↦ m * t + b) m x := by
    simpa using ((hasDerivAt_id x).const_mul m).add_const b
  have hdw' : HasDerivAt (deriv w) (deriv (deriv w) (m * x + b)) (m * x + b) :=
    (hw'.differentiable (by simp) _).hasDerivAt
  have hcomp := (hdw'.comp x haff).const_mul m
  have hd : deriv (fun t ↦ m * deriv w (m * t + b)) x =
      m * (deriv (deriv w) (m * x + b) * m) := hcomp.deriv
  rw [hd]
  ring

private lemma airyAffine_contDiff (a₁ a₂ α β E r c₁ κ : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ a₁ * Real.airyAi (κ * (α * t + β - (r + c₁) / E)) +
      a₂ * Real.airyBi (κ * (α * t + β - (r + c₁) / E))) := by
  have heq : (fun t ↦ a₁ * Real.airyAi (κ * (α * t + β - (r + c₁) / E)) +
        a₂ * Real.airyBi (κ * (α * t + β - (r + c₁) / E))) =
      fun t ↦ (fun s ↦ a₁ * Real.airyAi s + a₂ * Real.airyBi s)
        ((κ * α) * t + κ * (β - (r + c₁) / E)) := by
    ext t; simp only [show κ * (α * t + β - (r + c₁) / E) =
      (κ * α) * t + κ * (β - (r + c₁) / E) by ring]
  rw [heq]
  exact (airyLinComb_contDiff a₁ a₂).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private lemma iteratedDeriv_comp_affine {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (m b : ℝ) (n : ℕ)
    (x : ℝ) :
    iteratedDeriv n (fun t ↦ w (m * t + b)) x = m ^ n * iteratedDeriv n w (m * x + b) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t ↦ w (m * t + b)) =
        fun t ↦ m ^ n * iteratedDeriv n w (m * t + b) := funext ih
    rw [hfun]
    have hw_n : ContDiff ℝ ∞ (iteratedDeriv n w) := by
      rw [show iteratedDeriv n w = deriv^[n] w from iteratedDeriv_eq_iterate]
      exact hw.iterate_deriv n
    have haff : HasDerivAt (fun t : ℝ ↦ m * t + b) m x := by
      simpa using ((hasDerivAt_id x).const_mul m).add_const b
    have hdw_n : HasDerivAt (iteratedDeriv n w)
        (deriv (iteratedDeriv n w) (m * x + b)) (m * x + b) :=
      (hw_n.differentiable (by simp) _).hasDerivAt
    have hcomp : HasDerivAt (fun t ↦ m ^ n * iteratedDeriv n w (m * t + b))
        (m ^ n * (deriv (iteratedDeriv n w) (m * x + b) * m)) x :=
      (hdw_n.comp x haff).const_mul (m ^ n)
    rw [hcomp.deriv, pow_succ]
    ring

private lemma exp_lincomb_deriv_deriv (a₃ a₄ sr y : ℝ) :
    let Y : ℝ → ℝ := fun v ↦ a₃ * Real.exp (sr * v) + a₄ * Real.exp (-sr * v)
    (∀ v, HasDerivAt Y
      (a₃ * (sr * Real.exp (sr * v)) + a₄ * (-sr * Real.exp (-sr * v))) v) ∧
      deriv (deriv Y) y = sr ^ 2 * Y y := by
  intro Y
  have hlin (c v : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c v := by
    simpa using (hasDerivAt_id v).const_mul c
  have hd1 : ∀ v, HasDerivAt Y
      (a₃ * (sr * Real.exp (sr * v)) + a₄ * (-sr * Real.exp (-sr * v))) v := fun v ↦ by
    have ha := ((Real.hasDerivAt_exp (sr * v)).comp v (hlin sr v)).const_mul a₃
    have hb := ((Real.hasDerivAt_exp (-sr * v)).comp v (hlin (-sr) v)).const_mul a₄
    exact (ha.add hb).congr_deriv (by ring)
  refine ⟨hd1, ?_⟩
  have hY' : deriv Y = fun v ↦
      a₃ * (sr * Real.exp (sr * v)) + a₄ * (-sr * Real.exp (-sr * v)) :=
    funext fun v ↦ (hd1 v).deriv
  have hd2 : HasDerivAt (deriv Y)
      (a₃ * (sr * (sr * Real.exp (sr * y))) + a₄ * (-sr * (-sr * Real.exp (-sr * y)))) y := by
    rw [hY']
    have ha := (((Real.hasDerivAt_exp (sr * y)).comp y (hlin sr y)).const_mul sr).const_mul a₃
    have hb :=
      (((Real.hasDerivAt_exp (-sr * y)).comp y (hlin (-sr) y)).const_mul (-sr)).const_mul a₄
    exact (ha.add hb).congr_deriv (by ring)
  rw [hd2.deriv]
  dsimp only [Y]
  ring

/-- Separated Airy ordinary differential equation: for `E ≠ 0` and `κ ^ 3 * α ^ 2 = E`, any linear
combination `X(x) = a₁ Ai(κ (α x + β - (r + c₁) / E)) + a₂ Bi(κ (α x + β - (r + c₁) / E))`
satisfies `X''(x) + (r + c₁ - E (α x + β)) X(x) = 0`. -/
theorem darbouxOne_airy_ode {α β E r c₁ κ a₁ a₂ x : ℝ} (hE : E ≠ 0)
    (hκ : κ ^ 3 * α ^ 2 = E) :
    let u : ℝ → ℝ := fun t ↦ κ * (α * t + β - (r + c₁) / E)
    let X : ℝ → ℝ := fun t ↦ a₁ * Real.airyAi (u t) + a₂ * Real.airyBi (u t)
    deriv (deriv X) x + (r + c₁ - E * (α * x + β)) * X x = 0 := by
  intro u X
  let w : ℝ → ℝ := fun s ↦ a₁ * Real.airyAi s + a₂ * Real.airyBi s
  have hw := airyLinComb_contDiff a₁ a₂
  have hX : X = fun t ↦ w ((κ * α) * t + κ * (β - (r + c₁) / E)) := by
    ext t
    simp only [X, w, u,
      show κ * (α * t + β - (r + c₁) / E) = κ * α * t + κ * (β - (r + c₁) / E) by ring]
  have hu : (κ * α) * x + κ * (β - (r + c₁) / E) = u x := by dsimp [u]; ring
  have hX2 : deriv (deriv X) x = (κ * α) ^ 2 * (u x * w (u x)) := by
    rw [hX, deriv_deriv_comp_affine hw, airyLinComb_deriv_deriv, hu]
  have hXval : X x = w (u x) := rfl
  have hmul : (κ * α) ^ 2 * u x = E * (α * x + β) - (r + c₁) := by
    dsimp [u]
    calc (κ * α) ^ 2 * (κ * (α * x + β - (r + c₁) / E))
        = (κ ^ 3 * α ^ 2) * (α * x + β - (r + c₁) / E) := by ring
      _ = E * (α * x + β - (r + c₁) / E) := by rw [hκ]
      _ = E * (α * x + β) - (r + c₁) := by field_simp [hE]
  rw [hX2, hXval]
  linear_combination w (u x) * hmul

/-- Full 2D Airy separation-of-variables solution of the Schrödinger PDE
`(α x + β)⁻¹ (∂_x² Ψ + ∂_y² Ψ + c₁ Ψ) = E Ψ` on `{x | α * x + β ≠ 0}` for `E ≠ 0`,
`κ ^ 3 * α ^ 2 = E`, and `sr ^ 2 = r`. -/
theorem darbouxOne_airy_separation_pde {α β E r c₁ κ sr a₁ a₂ a₃ a₄ x y : ℝ}
    (hdom : α * x + β ≠ 0) (hE : E ≠ 0) (hκ : κ ^ 3 * α ^ 2 = E) (hsr : sr ^ 2 = r) :
    let u : ℝ → ℝ := fun t ↦ κ * (α * t + β - (r + c₁) / E)
    let X : ℝ → ℝ := fun t ↦ a₁ * Real.airyAi (u t) + a₂ * Real.airyBi (u t)
    let Y : ℝ → ℝ := fun v ↦ a₃ * Real.exp (sr * v) + a₄ * Real.exp (-sr * v)
    let Ψ : ℝ → ℝ → ℝ := fun s t ↦ X s * Y t
    (α * x + β)⁻¹ *
        (deriv (deriv (fun s ↦ Ψ s y)) x + deriv (deriv (fun t ↦ Ψ x t)) y + c₁ * Ψ x y) =
      E * Ψ x y := by
  intro u X Y Ψ
  have hX_cd : ContDiff ℝ ∞ X := airyAffine_contDiff a₁ a₂ α β E r c₁ κ
  have hevX : deriv (fun s ↦ X s * Y y) = fun s ↦ deriv X s * Y y := funext fun s ↦
    ((hX_cd.differentiable (by simp) s).hasDerivAt.mul_const (Y y)).deriv
  have hX2 : deriv (deriv (fun s ↦ Ψ s y)) x = deriv (deriv X) x * Y y := by
    change deriv (deriv (fun s ↦ X s * Y y)) x = _
    rw [hevX]
    have hX1_cd : ContDiff ℝ ∞ (deriv X) := (contDiff_infty_iff_deriv.mp hX_cd).2
    exact ((hX1_cd.differentiable (by simp) x).hasDerivAt.mul_const (Y y)).deriv
  have hYprop := exp_lincomb_deriv_deriv a₃ a₄ sr y
  have hevY : deriv (fun t ↦ X x * Y t) = fun t ↦ X x * deriv Y t := funext fun t ↦ by
    have h1 := hYprop.1 t
    rw [(h1.const_mul (X x)).deriv, h1.deriv]
  have hY2 : deriv (deriv (fun t ↦ Ψ x t)) y = X x * (r * Y y) := by
    change deriv (deriv (fun t ↦ X x * Y t)) y = _
    rw [hevY]
    have hYcd : ContDiff ℝ ∞ Y :=
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    have hY1_cd : ContDiff ℝ ∞ (deriv Y) := (contDiff_infty_iff_deriv.mp hYcd).2
    rw [((hY1_cd.differentiable (by simp) y).hasDerivAt.const_mul (X x)).deriv, hYprop.2, hsr]
  have hode := darbouxOne_airy_ode (α := α) (β := β) (E := E) (r := r) (c₁ := c₁) (κ := κ)
    (a₁ := a₁) (a₂ := a₂) (x := x) hE hκ
  dsimp only [Ψ]
  rw [hX2, hY2, inv_mul_eq_iff_eq_mul₀ hdom]
  linear_combination Y y * hode

private lemma single_exp_derivs (a₃ sr y : ℝ) :
    let Y_r : ℝ → ℝ := fun v ↦ a₃ * Real.exp (sr * v)
    (∀ v, HasDerivAt Y_r (sr * Y_r v) v) ∧ deriv (deriv Y_r) y = sr ^ 2 * Y_r y := by
  intro Y_r
  have h := exp_lincomb_deriv_deriv a₃ 0 sr y
  refine ⟨fun v ↦ ?_, ?_⟩
  · simpa [Y_r] using (h.1 v).congr_deriv (by ring)
  · simpa [Y_r] using h.2

/-- Action of `∂_y` on `Ψ_r(x, y) = X(x) (a₃ exp(sr * y))`: `∂_y Ψ_r = sr * Ψ_r`. -/
theorem darbouxOne_airy_X₁_apply {α β E r c₁ κ sr a₁ a₂ a₃ x y : ℝ} :
    let u : ℝ → ℝ := fun t ↦ κ * (α * t + β - (r + c₁) / E)
    let X : ℝ → ℝ := fun t ↦ a₁ * Real.airyAi (u t) + a₂ * Real.airyBi (u t)
    let Y_r : ℝ → ℝ := fun v ↦ a₃ * Real.exp (sr * v)
    let Ψ_r : ℝ → ℝ → ℝ := fun s t ↦ X s * Y_r t
    deriv (fun t ↦ Ψ_r x t) y = sr * Ψ_r x y := by
  intro u X Y_r Ψ_r
  have hY : HasDerivAt (fun t ↦ Ψ_r x t) (X x * (sr * Y_r y)) y :=
    (single_exp_derivs a₃ sr y).1 y |>.const_mul (X x)
  rw [hY.deriv]
  dsimp only [Ψ_r]
  ring

/-- Action of `F̂ = ∂_x ∂_y - (α / 2) y H₁` on `Ψ_r(x, y) = X(x) (a₃ exp(sr * y))`:
`F̂ Ψ_r = sr * X'(x) * Y_r(y) - (α * E * y / 2) * X(x) * Y_r(y)`. -/
theorem darbouxOne_airy_F_apply {α β E r c₁ κ sr a₁ a₂ a₃ x y : ℝ}
    (hdom : α * x + β ≠ 0) (hE : E ≠ 0) (hκ : κ ^ 3 * α ^ 2 = E) (hsr : sr ^ 2 = r) :
    let u : ℝ → ℝ := fun t ↦ κ * (α * t + β - (r + c₁) / E)
    let X : ℝ → ℝ := fun t ↦ a₁ * Real.airyAi (u t) + a₂ * Real.airyBi (u t)
    let Y_r : ℝ → ℝ := fun v ↦ a₃ * Real.exp (sr * v)
    let Ψ_r : ℝ → ℝ → ℝ := fun s t ↦ X s * Y_r t
    let HΨ : ℝ := (α * x + β)⁻¹ *
      (deriv (deriv (fun s ↦ Ψ_r s y)) x + deriv (deriv (fun t ↦ Ψ_r x t)) y + c₁ * Ψ_r x y)
    deriv (fun s ↦ deriv (fun t ↦ Ψ_r s t) y) x - (α / 2) * y * HΨ =
      sr * deriv X x * Y_r y - (α * E * y / 2) * (X x * Y_r y) := by
  intro u X Y_r Ψ_r HΨ
  have hpde : HΨ = E * Ψ_r x y := by
    simpa [Ψ_r, Y_r, HΨ] using darbouxOne_airy_separation_pde (α := α) (β := β) (E := E)
      (r := r) (c₁ := c₁) (κ := κ) (sr := sr) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := 0)
      (x := x) (y := y) hdom hE hκ hsr
  have hev_dy : (fun s ↦ deriv (fun t ↦ Ψ_r s t) y) = fun s ↦ X s * (sr * Y_r y) := by
    ext s
    have hs := darbouxOne_airy_X₁_apply (α := α) (β := β) (E := E) (r := r) (c₁ := c₁)
      (κ := κ) (sr := sr) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (x := s) (y := y)
    dsimp only at hs
    rw [hs]; ring
  have hX_cd : ContDiff ℝ ∞ X := airyAffine_contDiff a₁ a₂ α β E r c₁ κ
  have hdxdy : deriv (fun s ↦ deriv (fun t ↦ Ψ_r s t) y) x = deriv X x * (sr * Y_r y) := by
    rw [hev_dy]
    exact ((hX_cd.differentiable (by simp) x).hasDerivAt.mul_const (sr * Y_r y)).deriv
  rw [hpde, hdxdy]
  dsimp only [Ψ_r]
  ring

/-- Action of `X̂₂ = y ∂_x ∂_y - x ∂_y² + (1/2) ∂_x - (α/4) y² H₁` on `Ψ_r(x, y)`:
`X̂₂ Ψ_r = (sr * y + 1 / 2) * (X'(x) * Y_r(y)) + (-x * r - α * y² * E / 4) * (X(x) * Y_r(y))`. -/
theorem darbouxOne_airy_X₂_apply {α β E r c₁ κ sr a₁ a₂ a₃ x y : ℝ}
    (hdom : α * x + β ≠ 0) (hE : E ≠ 0) (hκ : κ ^ 3 * α ^ 2 = E) (hsr : sr ^ 2 = r) :
    let u : ℝ → ℝ := fun t ↦ κ * (α * t + β - (r + c₁) / E)
    let X : ℝ → ℝ := fun t ↦ a₁ * Real.airyAi (u t) + a₂ * Real.airyBi (u t)
    let Y_r : ℝ → ℝ := fun v ↦ a₃ * Real.exp (sr * v)
    let Ψ_r : ℝ → ℝ → ℝ := fun s t ↦ X s * Y_r t
    let HΨ : ℝ := (α * x + β)⁻¹ *
      (deriv (deriv (fun s ↦ Ψ_r s y)) x + deriv (deriv (fun t ↦ Ψ_r x t)) y + c₁ * Ψ_r x y)
    y * deriv (fun s ↦ deriv (fun t ↦ Ψ_r s t) y) x - x * deriv (deriv (fun t ↦ Ψ_r x t)) y +
        (1 / 2) * deriv (fun s ↦ Ψ_r s y) x - (α / 4) * y ^ 2 * HΨ =
      (sr * y + 1 / 2) * (deriv X x * Y_r y) + (-x * r - α * y ^ 2 * E / 4) * (X x * Y_r y) := by
  intro u X Y_r Ψ_r HΨ
  have hpde : HΨ = E * Ψ_r x y := by
    simpa [Ψ_r, Y_r, HΨ] using darbouxOne_airy_separation_pde (α := α) (β := β) (E := E)
      (r := r) (c₁ := c₁) (κ := κ) (sr := sr) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := 0)
      (x := x) (y := y) hdom hE hκ hsr
  have hX_cd : ContDiff ℝ ∞ X := airyAffine_contDiff a₁ a₂ α β E r c₁ κ
  have hdx : deriv (fun s ↦ Ψ_r s y) x = deriv X x * Y_r y :=
    ((hX_cd.differentiable (by simp) x).hasDerivAt.mul_const (Y_r y)).deriv
  have hev_dy : (fun s ↦ deriv (fun t ↦ Ψ_r s t) y) = fun s ↦ X s * (sr * Y_r y) := by
    ext s
    have hs := darbouxOne_airy_X₁_apply (α := α) (β := β) (E := E) (r := r) (c₁ := c₁)
      (κ := κ) (sr := sr) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (x := s) (y := y)
    dsimp only at hs
    rw [hs]; ring
  have hdxdy : deriv (fun s ↦ deriv (fun t ↦ Ψ_r s t) y) x = deriv X x * (sr * Y_r y) := by
    rw [hev_dy]
    exact ((hX_cd.differentiable (by simp) x).hasDerivAt.mul_const (sr * Y_r y)).deriv
  have hdy2 : deriv (deriv (fun t ↦ Ψ_r x t)) y = X x * (r * Y_r y) := by
    have hev : deriv (fun t ↦ Ψ_r x t) = fun t ↦ X x * deriv Y_r t := funext fun t ↦ by
      have h1 := (single_exp_derivs a₃ sr t).1 t
      dsimp only [Ψ_r]
      rw [(h1.const_mul (X x)).deriv, h1.deriv]
    change deriv (deriv (fun t ↦ X x * Y_r t)) y = _
    rw [hev]
    have hYcd : ContDiff ℝ ∞ Y_r :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hY1_cd : ContDiff ℝ ∞ (deriv Y_r) := (contDiff_infty_iff_deriv.mp hYcd).2
    rw [((hY1_cd.differentiable (by simp) y).hasDerivAt.const_mul (X x)).deriv,
      (single_exp_derivs a₃ sr y).2, hsr]
  rw [hpde, hdx, hdxdy, hdy2]
  dsimp only [Ψ_r]
  ring

end AirySeparation

section SeparationErrata

/-- Counterexample showing the `E ^ (-2 / 3)` Airy scaling fails the PDE at `α = 1, β = 0,
E = 8, r = 0, c₁ = 0` and `(x, y) = (1, 0)`. -/
theorem erratum_eq30_scaling :
    let Ψpaper : ℝ → ℝ → ℝ :=
      fun s _ ↦ Real.airyBi ((8 : ℝ) ^ (-2 / 3 : ℝ) * (1 * s + 0 - 0 ^ 2 / 8))
    (1 * (1 : ℝ) + 0)⁻¹ *
        (deriv (deriv (fun s ↦ Ψpaper s 0)) 1 + deriv (deriv (fun t ↦ Ψpaper 1 t)) 0 +
          0 * Ψpaper 1 0) ≠
      8 * Ψpaper 1 0 := by
  intro Ψpaper
  have hrpow : (8 : ℝ) ^ (-2 / 3 : ℝ) = 1 / 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (3 : ℝ) * (-2 / 3 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hfun : (fun s ↦ Ψpaper s 0) = fun s ↦ Real.airyBi ((1 / 4 : ℝ) * s + 0) := by
    ext s; dsimp [Ψpaper]; rw [hrpow]; ring_nf
  have hconst : deriv (deriv (fun t ↦ Ψpaper 1 t)) 0 = 0 := by simp [Ψpaper]
  have hX2 : deriv (deriv (fun s ↦ Ψpaper s 0)) 1 = (1 / 64 : ℝ) * Real.airyBi (1 / 4) := by
    rw [hfun, deriv_deriv_comp_affine Real.contDiff_airyBi, Real.deriv_deriv_airyBi]
    ring_nf
  rw [hX2, hconst]
  have hval : Ψpaper 1 0 = Real.airyBi (1 / 4) := by dsimp [Ψpaper]; rw [hrpow]; ring_nf
  rw [hval]
  have hpos : 0 < Real.airyBi (1 / 4) := Real.airyBi_pos (by positivity)
  intro h; linarith

/-- Counterexample showing omitting `α ^ (-2 / 3)` in Airy scaling fails even when `E = 1`
(`α = 2, β = 0, E = 1, r = 0, c₁ = 0`, `(x, y) = (1, 0)`). -/
theorem erratum_eq30_alpha_scaling :
    let Ψpaper : ℝ → ℝ → ℝ :=
      fun s _ ↦ Real.airyBi ((1 : ℝ) ^ (-2 / 3 : ℝ) * (2 * s + 0 - 0 ^ 2 / 1))
    (2 * (1 : ℝ) + 0)⁻¹ *
        (deriv (deriv (fun s ↦ Ψpaper s 0)) 1 + deriv (deriv (fun t ↦ Ψpaper 1 t)) 0 +
          0 * Ψpaper 1 0) ≠
      1 * Ψpaper 1 0 := by
  intro Ψpaper
  have hfun : (fun s ↦ Ψpaper s 0) = fun s ↦ Real.airyBi (2 * s + 0) := by
    ext s; dsimp [Ψpaper]; norm_num
  have hconst : deriv (deriv (fun t ↦ Ψpaper 1 t)) 0 = 0 := by simp [Ψpaper]
  have hX2 : deriv (deriv (fun s ↦ Ψpaper s 0)) 1 = 8 * Real.airyBi 2 := by
    rw [hfun, deriv_deriv_comp_affine Real.contDiff_airyBi, Real.deriv_deriv_airyBi]
    ring_nf
  rw [hX2, hconst]
  have hval : Ψpaper 1 0 = Real.airyBi 2 := by dsimp [Ψpaper]; norm_num
  rw [hval]
  have hpos : 0 < Real.airyBi 2 := Real.airyBi_pos (by positivity)
  intro h; linarith

/-- Counterexample showing `z(x) = α x + β - r^2 / E` (omitting `c₁` and squaring `r`) fails the
PDE at `α = 1, β = 0, E = 1, r = 4, c₁ = 1` and `(x, y) = (20, 0)`. -/
theorem erratum_eq30_shift :
    let Ψpaper : ℝ → ℝ → ℝ := fun s t ↦
      Real.airyBi ((1 : ℝ) ^ (-2 / 3 : ℝ) * (1 * s + 0 - 4 ^ 2 / 1)) * Real.exp (2 * t)
    (1 * (20 : ℝ) + 0)⁻¹ *
        (deriv (deriv (fun s ↦ Ψpaper s 0)) 20 + deriv (deriv (fun t ↦ Ψpaper 20 t)) 0 +
          1 * Ψpaper 20 0) ≠
      1 * Ψpaper 20 0 := by
  intro Ψpaper
  have hfunX : (fun s ↦ Ψpaper s 0) = fun s ↦ Real.airyBi (1 * s + (-16)) := by
    ext s; dsimp [Ψpaper]; norm_num; ring_nf
  have hX2 : deriv (deriv (fun s ↦ Ψpaper s 0)) 20 = 4 * Real.airyBi 4 := by
    rw [hfunX, deriv_deriv_comp_affine Real.contDiff_airyBi, Real.deriv_deriv_airyBi]
    ring_nf
  have hfunY : (fun t ↦ Ψpaper 20 t) = fun t ↦ Real.airyBi 4 * Real.exp (2 * t) := by
    ext t; dsimp [Ψpaper]; norm_num
  have hY2 : deriv (deriv (fun t ↦ Ψpaper 20 t)) 0 = 4 * Real.airyBi 4 := by
    rw [hfunY]
    have h := (single_exp_derivs (Real.airyBi 4) 2 0).2
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  have hval : Ψpaper 20 0 = Real.airyBi 4 := by dsimp [Ψpaper]; norm_num
  rw [hX2, hY2, hval]
  have hpos : 0 < Real.airyBi 4 := Real.airyBi_pos (by positivity)
  intro h; linarith

/-- Counterexample showing the misprinted minus sign on `F̂ Ψ_r` (`- √r α √E X' Y` vs `+ √r X' Y`)
fails at `α = 1, β = 0, E = 1, r = 1, c₁ = 0` and `(x, y) = (2, 0)`. -/
theorem erratum_line271_F_sign :
    let u : ℝ → ℝ := fun t ↦ 1 * (1 * t + 0 - (1 + 0) / 1)
    let X : ℝ → ℝ := fun t ↦ Real.airyBi (u t)
    let Y_r : ℝ → ℝ := fun v ↦ Real.exp (1 * v)
    let Ψ_r : ℝ → ℝ → ℝ := fun s t ↦ X s * Y_r t
    let HΨ : ℝ := (1 * (2 : ℝ) + 0)⁻¹ *
      (deriv (deriv (fun s ↦ Ψ_r s 0)) 2 + deriv (deriv (fun t ↦ Ψ_r 2 t)) 0 + 0 * Ψ_r 2 0)
    deriv (fun s ↦ deriv (fun t ↦ Ψ_r s t) 0) 2 - (1 / 2) * 0 * HΨ ≠
      -(1 * 1 * Real.sqrt 1) * deriv X 2 * Y_r 0 - (1 * 1 * 0 / 2) * (X 2 * Y_r 0) := by
  intro u X Y_r Ψ_r HΨ h
  have htrue := darbouxOne_airy_F_apply (α := 1) (β := 0) (E := 1) (r := 1) (c₁ := 0) (κ := 1)
    (sr := 1) (a₁ := 0) (a₂ := 1) (a₃ := 1) (x := 2) (y := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hXpt : ∀ t, 0 * Real.airyAi (1 * (1 * t + 0 - (1 + 0) / 1)) +
      1 * Real.airyBi (1 * (1 * t + 0 - (1 + 0) / 1)) = X t := fun t ↦ by
    dsimp [X, u]; ring
  have hYpt : ∀ v, 1 * Real.exp (1 * v) = Y_r v := fun v ↦ by dsimp [Y_r]; ring
  dsimp only at htrue
  simp only [hXpt, hYpt] at htrue
  have hXeq : X = fun t ↦ Real.airyBi (1 * t + (-1)) := by
    ext t; simp only [X, u, show 1 * (1 * t + 0 - (1 + 0) / 1) = 1 * t + (-1) by ring]
  have hdX : deriv X 2 = deriv Real.airyBi 1 := by
    rw [hXeq, deriv_comp_affine Real.contDiff_airyBi]; ring_nf
  have hY : Y_r 0 = 1 := by dsimp [Y_r]; simp
  have hpos : 0 < deriv Real.airyBi 1 := Real.deriv_airyBi_pos (by norm_num)
  dsimp only [Ψ_r, HΨ] at h
  rw [htrue, hdX, hY, Real.sqrt_one] at h
  have hzero : 2 * deriv Real.airyBi 1 = 0 := by linear_combination h
  linarith

/-- Counterexample showing the misprinted `+ x r²` and `- α y² E / 2` terms in `X̂₂ Ψ_r` fail. -/
theorem erratum_line272_X₂_coeffs :
    (let u : ℝ → ℝ := fun t ↦ 1 * (1 * t + 0 - (2 + 0) / 1)
    let X : ℝ → ℝ := fun t ↦ Real.airyBi (u t)
    let Y_r : ℝ → ℝ := fun v ↦ Real.exp (Real.sqrt 2 * v)
    let Ψ_r : ℝ → ℝ → ℝ := fun s t ↦ X s * Y_r t
    let HΨ : ℝ := (1 * (3 : ℝ) + 0)⁻¹ *
      (deriv (deriv (fun s ↦ Ψ_r s 0)) 3 + deriv (deriv (fun t ↦ Ψ_r 3 t)) 0 + 0 * Ψ_r 3 0)
    0 * deriv (fun s ↦ deriv (fun t ↦ Ψ_r s t) 0) 3 - 3 * deriv (deriv (fun t ↦ Ψ_r 3 t)) 0 +
        (1 / 2) * deriv (fun s ↦ Ψ_r s 0) 3 - (1 / 4) * 0 ^ 2 * HΨ ≠
      1 * Real.sqrt 1 * (Real.sqrt 2 * 0 + 1 / 2) * (deriv X 3 * Y_r 0) +
        (3 * 2 ^ 2 - 1 * 0 ^ 2 * 1 / 2) * (X 3 * Y_r 0)) ∧
    (let u : ℝ → ℝ := fun t ↦ 1 * (1 * t + 0 - (0 + 0) / 1)
    let X : ℝ → ℝ := fun t ↦ Real.airyBi (u t)
    let Y_r : ℝ → ℝ := fun v ↦ Real.exp (0 * v)
    let Ψ_r : ℝ → ℝ → ℝ := fun s t ↦ X s * Y_r t
    let HΨ : ℝ := (1 * (1 : ℝ) + 0)⁻¹ *
      (deriv (deriv (fun s ↦ Ψ_r s 2)) 1 + deriv (deriv (fun t ↦ Ψ_r 1 t)) 2 + 0 * Ψ_r 1 2)
    2 * deriv (fun s ↦ deriv (fun t ↦ Ψ_r s t) 2) 1 - 1 * deriv (deriv (fun t ↦ Ψ_r 1 t)) 2 +
        (1 / 2) * deriv (fun s ↦ Ψ_r s 2) 1 - (1 / 4) * 2 ^ 2 * HΨ ≠
      1 * Real.sqrt 1 * (0 * 2 + 1 / 2) * (deriv X 1 * Y_r 2) +
        (1 * 0 ^ 2 - 1 * 2 ^ 2 * 1 / 2) * (X 1 * Y_r 2)) := by
  constructor
  · intro u X Y_r Ψ_r HΨ h
    have htrue := darbouxOne_airy_X₂_apply (α := 1) (β := 0) (E := 1) (r := 2) (c₁ := 0) (κ := 1)
      (sr := Real.sqrt 2) (a₁ := 0) (a₂ := 1) (a₃ := 1) (x := 3) (y := 0) (by norm_num)
      (by norm_num) (by norm_num) (Real.sq_sqrt (by norm_num))
    have hXpt : ∀ t, 0 * Real.airyAi (1 * (1 * t + 0 - (2 + 0) / 1)) +
        1 * Real.airyBi (1 * (1 * t + 0 - (2 + 0) / 1)) = X t := fun t ↦ by
      dsimp [X, u]; ring
    have hYpt : ∀ v, 1 * Real.exp (Real.sqrt 2 * v) = Y_r v := fun v ↦ by dsimp [Y_r]; ring
    dsimp only at htrue
    simp only [hXpt, hYpt] at htrue
    have hY : Y_r 0 = 1 := by dsimp [Y_r]; simp
    have hXval : X 3 = Real.airyBi 1 := by dsimp [X, u]; norm_num
    have hpos : 0 < Real.airyBi 1 := Real.airyBi_pos (by norm_num)
    dsimp only [Ψ_r, HΨ] at h
    rw [htrue, hXval, hY, Real.sqrt_one] at h
    have hzero : 18 * Real.airyBi 1 = 0 := by linear_combination -h
    linarith
  · intro u X Y_r Ψ_r HΨ h
    have htrue := darbouxOne_airy_X₂_apply (α := 1) (β := 0) (E := 1) (r := 0) (c₁ := 0) (κ := 1)
      (sr := 0) (a₁ := 0) (a₂ := 1) (a₃ := 1) (x := 1) (y := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hXpt : ∀ t, 0 * Real.airyAi (1 * (1 * t + 0 - (0 + 0) / 1)) +
        1 * Real.airyBi (1 * (1 * t + 0 - (0 + 0) / 1)) = X t := fun t ↦ by
      dsimp [X, u]; ring
    have hYpt : ∀ v, 1 * Real.exp (0 * v) = Y_r v := fun v ↦ by dsimp [Y_r]; ring
    dsimp only at htrue
    simp only [hXpt, hYpt] at htrue
    have hY : Y_r 2 = 1 := by dsimp [Y_r]; simp
    have hXval : X 1 = Real.airyBi 1 := by dsimp [X, u]; norm_num
    have hpos : 0 < Real.airyBi 1 := Real.airyBi_pos (by norm_num)
    dsimp only [Ψ_r, HΨ] at h
    rw [htrue, hXval, hY, Real.sqrt_one] at h
    have hzero : Real.airyBi 1 = 0 := by linear_combination h
    linarith

end SeparationErrata

section LaurenziPolynomials

mutual
  /-- First Laurenzi polynomial `P_n(x)` in `w^(n)(x) = P_n(x) w(x) + Q_n(x) w'(x)` for
  `w''(x) = x w(x)`. -/
  noncomputable def laurenziP : ℕ → Polynomial ℝ
    | 0 => 1
    | n + 1 => Polynomial.derivative (laurenziP n) + Polynomial.X * laurenziQ n

  /-- Second Laurenzi polynomial `Q_n(x)` in `w^(n)(x) = P_n(x) w(x) + Q_n(x) w'(x)` for
  `w''(x) = x w(x)`. -/
  noncomputable def laurenziQ : ℕ → Polynomial ℝ
    | 0 => 0
    | n + 1 => laurenziP n + Polynomial.derivative (laurenziQ n)
end

@[simp] theorem laurenziP_zero : laurenziP 0 = 1 := by rfl
@[simp] theorem laurenziQ_zero : laurenziQ 0 = 0 := by rfl
@[simp] theorem laurenziP_succ (n : ℕ) :
    laurenziP (n + 1) = Polynomial.derivative (laurenziP n) + Polynomial.X * laurenziQ n := by rfl
@[simp] theorem laurenziQ_succ (n : ℕ) :
    laurenziQ (n + 1) = laurenziP n + Polynomial.derivative (laurenziQ n) := by rfl

private lemma laurenziPQ_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ (laurenziP n).eval u) ∧
      ContDiff ℝ ∞ (fun u : ℝ ↦ (laurenziQ n).eval u) := by
  have hpoly : ∀ p : Polynomial ℝ, ContDiff ℝ ∞ (fun u : ℝ ↦ p.eval u) := fun p ↦ by
    simpa using (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) p ∞ :
      ContDiff ℝ ∞ (fun y : ℝ ↦ Polynomial.aeval y p))
  exact ⟨hpoly (laurenziP n), hpoly (laurenziQ n)⟩

/-- Derivative reduction for any smooth solution `w''(u) = u * w(u)` using the Laurenzi
polynomials: `w^(n)(u) = P_n(u) w(u) + Q_n(u) w'(u)`. -/
theorem iteratedDeriv_eq_laurenzi {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hode : ∀ u : ℝ, deriv (deriv w) u = u * w u) (n : ℕ) (u : ℝ) :
    iteratedDeriv n w u = (laurenziP n).eval u * w u + (laurenziQ n).eval u * deriv w u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n w =
        fun v ↦ (laurenziP n).eval v * w v + (laurenziQ n).eval v * deriv w v := funext ih
    rw [hfun]
    have hpDiff : DifferentiableAt ℝ (fun v ↦ (laurenziP n).eval v) u :=
      (laurenziPQ_contDiff n).1.differentiable (by simp) u
    have hqDiff : DifferentiableAt ℝ (fun v ↦ (laurenziQ n).eval v) u :=
      (laurenziPQ_contDiff n).2.differentiable (by simp) u
    have hwDiff : DifferentiableAt ℝ w u := hw.differentiable (by simp) u
    have hw'Diff : DifferentiableAt ℝ (deriv w) u :=
      (contDiff_infty_iff_deriv.mp hw).2.differentiable (by simp) u
    have hpD : deriv (fun v ↦ (laurenziP n).eval v) u =
        (Polynomial.derivative (laurenziP n)).eval u :=
      (Polynomial.hasDerivAt (laurenziP n) u).deriv
    have hqD : deriv (fun v ↦ (laurenziQ n).eval v) u =
        (Polynomial.derivative (laurenziQ n)).eval u :=
      (Polynomial.hasDerivAt (laurenziQ n) u).deriv
    have hadd := (hpDiff.hasDerivAt.mul hwDiff.hasDerivAt).add
      (hqDiff.hasDerivAt.mul hw'Diff.hasDerivAt)
    rw [show (fun v ↦ (laurenziP n).eval v * w v + (laurenziQ n).eval v * deriv w v) =
        (fun v ↦ (laurenziP n).eval v) * w + (fun v ↦ (laurenziQ n).eval v) * deriv w from rfl,
      hadd.deriv, hpD, hqD, hode u, laurenziP_succ, laurenziQ_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    ring

/-- Higher-order Airy derivative reduction for `X(x) = a₁ Ai(u(x)) + a₂ Bi(u(x))` with
`u(x) = κ (α x + β - (r + c₁) / E)` and `Y(y)`:
`X^(n)(x) * Y(y) = (κ α)^n * (P_n(u(x)) X(x) Y(y) + Q_n(u(x)) w'(u(x)) Y(y))`. -/
theorem darbouxOne_airy_iteratedDeriv (α β E r c₁ κ a₁ a₂ : ℝ) (n : ℕ) (x y : ℝ)
    (Y : ℝ → ℝ) :
    let w : ℝ → ℝ := fun s ↦ a₁ * Real.airyAi s + a₂ * Real.airyBi s
    let u : ℝ → ℝ := fun t ↦ κ * (α * t + β - (r + c₁) / E)
    let X : ℝ → ℝ := fun t ↦ w (u t)
    iteratedDeriv n X x * Y y =
      (κ * α) ^ n * ((laurenziP n).eval (u x) * (X x * Y y) +
        (laurenziQ n).eval (u x) * (deriv w (u x) * Y y)) := by
  intro w u X
  have hX : X = fun t ↦ w ((κ * α) * t + κ * (β - (r + c₁) / E)) := by
    ext t
    simp only [X, w, u,
      show κ * (α * t + β - (r + c₁) / E) = κ * α * t + κ * (β - (r + c₁) / E) by ring]
  have hu : (κ * α) * x + κ * (β - (r + c₁) / E) = u x := by dsimp [u]; ring
  have hwval : a₁ * Real.airyAi (u x) + a₂ * Real.airyBi (u x) = X x := rfl
  have hdw : deriv (fun s ↦ a₁ * Real.airyAi s + a₂ * Real.airyBi s) (u x) = deriv w (u x) := rfl
  calc iteratedDeriv n X x * Y y
      = iteratedDeriv n (fun t ↦ w ((κ * α) * t + κ * (β - (r + c₁) / E))) x * Y y := by
          rw [hX]
    _ = (κ * α) ^ n * ((laurenziP n).eval (u x) * (X x * Y y) +
          (laurenziQ n).eval (u x) * (deriv w (u x) * Y y)) := by
          rw [iteratedDeriv_comp_affine (airyLinComb_contDiff a₁ a₂), hu,
            iteratedDeriv_eq_laurenzi (airyLinComb_contDiff a₁ a₂)
              (fun s ↦ airyLinComb_deriv_deriv a₁ a₂ s) n (u x), hwval, hdw]
          ring

/-- Rising Pochhammer symbol `(a)_k = ∏_{j=0}^{k-1} (a + j)`. -/
def risingPoch (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => risingPoch a k * (a + k)

@[simp] theorem risingPoch_zero (a : ℝ) : risingPoch a 0 = 1 := by rfl
@[simp] theorem risingPoch_succ (a : ℝ) (k : ℕ) :
    risingPoch a (k + 1) = risingPoch a k * (a + k) := by rfl

/-- Integer-indexed binomial coefficient returning `0` when `j < 0` or `j > N`. -/
def zchoose (N : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j then (N.choose j.toNat : ℝ) else 0

theorem zchoose_def (N : ℕ) (j : ℤ) :
    zchoose N j = if 0 ≤ j then (N.choose j.toNat : ℝ) else 0 := by rfl

@[simp] theorem zchoose_of_nonneg {N : ℕ} {j : ℤ} (hj : 0 ≤ j) :
    zchoose N j = (N.choose j.toNat : ℝ) := by simp [zchoose_def, hj]

@[simp] theorem zchoose_of_neg {N : ℕ} {j : ℤ} (hj : j < 0) :
    zchoose N j = 0 := by simp [zchoose_def, not_le.mpr hj]

/-- Closed-form Abramochkin–Razueva (`MR3798007`) coefficient of `x^{3m - n}` in `P_n(x)`. -/
noncomputable def laurenziPCoeff (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (zchoose (3 * m - n) (3 * (k : ℤ) - n) - zchoose (3 * m - n) (3 * (k : ℤ) - 1)) *
      risingPoch (1 / 3) k * risingPoch (2 / 3) (m - k) * (3 : ℝ) ^ m /
      ((Nat.factorial (3 * m - n)) : ℝ)

theorem laurenziPCoeff_def (n m : ℕ) :
    laurenziPCoeff n m =
      ∑ k ∈ Finset.range (m + 1),
        (zchoose (3 * m - n) (3 * (k : ℤ) - n) - zchoose (3 * m - n) (3 * (k : ℤ) - 1)) *
          risingPoch (1 / 3) k * risingPoch (2 / 3) (m - k) * (3 : ℝ) ^ m /
          ((Nat.factorial (3 * m - n)) : ℝ) := by
  rfl

/-- Closed-form Abramochkin–Razueva (`MR3798007`) coefficient of `x^{3m + 1 - n}` in `Q_n(x)`. -/
noncomputable def laurenziQCoeff (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (zchoose (3 * m + 1 - n) (3 * (k : ℤ)) - zchoose (3 * m + 1 - n) (3 * (k : ℤ) - n)) *
      risingPoch (1 / 3) k * risingPoch (2 / 3) (m - k) * (3 : ℝ) ^ m /
      ((Nat.factorial (3 * m + 1 - n)) : ℝ)

theorem laurenziQCoeff_def (n m : ℕ) :
    laurenziQCoeff n m =
      ∑ k ∈ Finset.range (m + 1),
        (zchoose (3 * m + 1 - n) (3 * (k : ℤ)) - zchoose (3 * m + 1 - n) (3 * (k : ℤ) - n)) *
          risingPoch (1 / 3) k * risingPoch (2 / 3) (m - k) * (3 : ℝ) ^ m /
          ((Nat.factorial (3 * m + 1 - n)) : ℝ) := by
  rfl

private noncomputable def airySeriesF : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    if n % 3 = 0 then
      (3 : ℝ) ^ (n / 3) * risingPoch (1 / 3) (n / 3) / ((Nat.factorial n) : ℝ)
    else 0

private noncomputable def airySeriesG : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    if n % 3 = 1 then
      (3 : ℝ) ^ (n / 3) * risingPoch (2 / 3) (n / 3) / ((Nat.factorial n) : ℝ)
    else 0

private lemma coeff_airySeriesF (n : ℕ) :
    PowerSeries.coeff n airySeriesF =
      if n % 3 = 0 then
        (3 : ℝ) ^ (n / 3) * risingPoch (1 / 3) (n / 3) / ((Nat.factorial n) : ℝ)
      else 0 :=
  PowerSeries.coeff_mk n _

private lemma coeff_airySeriesG (n : ℕ) :
    PowerSeries.coeff n airySeriesG =
      if n % 3 = 1 then
        (3 : ℝ) ^ (n / 3) * risingPoch (2 / 3) (n / 3) / ((Nat.factorial n) : ℝ)
      else 0 :=
  PowerSeries.coeff_mk n _

private lemma deriv_deriv_airySeriesF :
    PowerSeries.derivative (PowerSeries.derivative airySeriesF) = PowerSeries.X * airySeriesF := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  rcases m with _ | m
  · have hz : PowerSeries.coeff 0 (PowerSeries.X * airySeriesF) = 0 := by
      simp [PowerSeries.coeff_mul, PowerSeries.coeff_zero_X]
    rw [hz, coeff_airySeriesF]
    simp
  · rw [PowerSeries.coeff_succ_X_mul, coeff_airySeriesF, coeff_airySeriesF]
    have hmod : (m + 1 + 1 + 1) % 3 = m % 3 := by omega
    rw [hmod]
    split_ifs with hm
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
      have hdiv1 : (3 * k) / 3 = k := by omega
      have hdiv2 : (3 * k + 1 + 1 + 1) / 3 = k + 1 := by omega
      rw [hdiv1, hdiv2, risingPoch_succ, pow_succ]
      have hfac : ((Nat.factorial (3 * k + 1 + 1 + 1)) : ℝ) =
          ((3 * k : ℝ) + 3) * ((3 * k : ℝ) + 2) * ((3 * k : ℝ) + 1) *
            ((Nat.factorial (3 * k)) : ℝ) := by
        have hnat : Nat.factorial (3 * k + 1 + 1 + 1) =
            (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.factorial (3 * k) := by
          rw [show 3 * k + 1 + 1 + 1 = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
            show 3 * k + 2 = (3 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        rw [hnat]; push_cast; ring
      have hne : ((Nat.factorial (3 * k)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]
      push_cast
      field_simp [hne]
      ring
    · ring

private lemma deriv_deriv_airySeriesG :
    PowerSeries.derivative (PowerSeries.derivative airySeriesG) = PowerSeries.X * airySeriesG := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  rcases m with _ | m
  · have hz : PowerSeries.coeff 0 (PowerSeries.X * airySeriesG) = 0 := by
      simp [PowerSeries.coeff_mul, PowerSeries.coeff_zero_X]
    rw [hz, coeff_airySeriesG]
    simp
  · rw [PowerSeries.coeff_succ_X_mul, coeff_airySeriesG, coeff_airySeriesG]
    have hmod : (m + 1 + 1 + 1) % 3 = m % 3 := by omega
    rw [hmod]
    split_ifs with hm
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      have hdiv1 : (3 * k + 1) / 3 = k := by omega
      have hdiv2 : (3 * k + 1 + 1 + 1 + 1) / 3 = k + 1 := by omega
      rw [hdiv1, hdiv2, risingPoch_succ, pow_succ]
      have hfac : ((Nat.factorial (3 * k + 1 + 1 + 1 + 1)) : ℝ) =
          ((3 * k : ℝ) + 4) * ((3 * k : ℝ) + 3) * ((3 * k : ℝ) + 2) *
            ((Nat.factorial (3 * k + 1)) : ℝ) := by
        have hnat : Nat.factorial (3 * k + 1 + 1 + 1 + 1) =
            (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * Nat.factorial (3 * k + 1) := by
          rw [show 3 * k + 1 + 1 + 1 + 1 = (3 * k + 3) + 1 by omega, Nat.factorial_succ,
            show 3 * k + 3 = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
            show 3 * k + 2 = (3 * k + 1) + 1 by omega, Nat.factorial_succ]
          ring
        rw [hnat]; push_cast; ring
      have hne : ((Nat.factorial (3 * k + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]
      push_cast
      field_simp [hne]
      ring
    · ring

private lemma airySeries_wronskian :
    airySeriesF * PowerSeries.derivative airySeriesG -
      airySeriesG * PowerSeries.derivative airySeriesF = 1 := by
  let D := PowerSeries.derivative (R := ℝ)
  have hD : D (airySeriesF * D airySeriesG - airySeriesG * D airySeriesF) = D 1 := by
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul, D, deriv_deriv_airySeriesF, deriv_deriv_airySeriesG]
    ring
  have hc : PowerSeries.constantCoeff
      (airySeriesF * D airySeriesG - airySeriesG * D airySeriesF) =
      PowerSeries.constantCoeff 1 := by
    simp only [map_sub, map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative, coeff_airySeriesF, coeff_airySeriesG, D]
    norm_num
  exact PowerSeries.derivative.ext hD hc

private lemma iterate_deriv_airySeries (n : ℕ) :
    (PowerSeries.derivative^[n] airySeriesF =
      (laurenziP n : PowerSeries ℝ) * airySeriesF +
        (laurenziQ n : PowerSeries ℝ) * PowerSeries.derivative airySeriesF) ∧
    (PowerSeries.derivative^[n] airySeriesG =
      (laurenziP n : PowerSeries ℝ) * airySeriesG +
        (laurenziQ n : PowerSeries ℝ) * PowerSeries.derivative airySeriesG) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ (S : PowerSeries ℝ),
        PowerSeries.derivative (PowerSeries.derivative S) = PowerSeries.X * S →
        PowerSeries.derivative^[n] S =
          (laurenziP n : PowerSeries ℝ) * S +
            (laurenziQ n : PowerSeries ℝ) * PowerSeries.derivative S →
        PowerSeries.derivative^[n + 1] S =
          (laurenziP (n + 1) : PowerSeries ℝ) * S +
            (laurenziQ (n + 1) : PowerSeries ℝ) * PowerSeries.derivative S := fun S hS2 hSn ↦ by
      rw [Function.iterate_succ_apply', hSn, map_add, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, PowerSeries.derivative_coe, hS2, laurenziP_succ, laurenziQ_succ,
        Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X]
      ring
    exact ⟨hstep airySeriesF deriv_deriv_airySeriesF ih.1,
      hstep airySeriesG deriv_deriv_airySeriesG ih.2⟩

private lemma coe_laurenziP_eq (n : ℕ) :
    (laurenziP n : PowerSeries ℝ) =
      PowerSeries.derivative^[n] airySeriesF * PowerSeries.derivative airySeriesG -
        PowerSeries.derivative^[n] airySeriesG * PowerSeries.derivative airySeriesF := by
  have h := iterate_deriv_airySeries n
  calc (laurenziP n : PowerSeries ℝ)
      = (laurenziP n : PowerSeries ℝ) *
          (airySeriesF * PowerSeries.derivative airySeriesG -
            airySeriesG * PowerSeries.derivative airySeriesF) := by
          rw [airySeries_wronskian, mul_one]
    _ = PowerSeries.derivative^[n] airySeriesF * PowerSeries.derivative airySeriesG -
          PowerSeries.derivative^[n] airySeriesG * PowerSeries.derivative airySeriesF := by
          rw [h.1, h.2]; ring

private lemma coe_laurenziQ_eq (n : ℕ) :
    (laurenziQ n : PowerSeries ℝ) =
      PowerSeries.derivative^[n] airySeriesG * airySeriesF -
        PowerSeries.derivative^[n] airySeriesF * airySeriesG := by
  have h := iterate_deriv_airySeries n
  calc (laurenziQ n : PowerSeries ℝ)
      = (laurenziQ n : PowerSeries ℝ) *
          (airySeriesF * PowerSeries.derivative airySeriesG -
            airySeriesG * PowerSeries.derivative airySeriesF) := by
          rw [airySeries_wronskian, mul_one]
    _ = PowerSeries.derivative^[n] airySeriesG * airySeriesF -
          PowerSeries.derivative^[n] airySeriesF * airySeriesG := by
          rw [h.1, h.2]; ring

private lemma coeff_iter_deriv_airySeriesF (n i : ℕ) :
    PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesF) =
      if (i + n) % 3 = 0 then
        (3 : ℝ) ^ ((i + n) / 3) * risingPoch (1 / 3) ((i + n) / 3) / ((Nat.factorial i) : ℝ)
      else 0 := by
  rw [PowerSeries.coeff_iterate_derivative, coeff_airySeriesF]
  split_ifs with h
  · have hfac : ((Nat.factorial i) : ℝ) * ((i + 1).ascFactorial n : ℝ) =
        ((Nat.factorial (i + n)) : ℝ) := by
      exact_mod_cast Nat.factorial_mul_ascFactorial i n
    have h1 : ((Nat.factorial i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((Nat.factorial (i + n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]
    rw [mul_comm ((i + 1).ascFactorial n : ℝ) _, ← hfac]
    ring
  · simp

private lemma coeff_iter_deriv_airySeriesG (n i : ℕ) :
    PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesG) =
      if (i + n) % 3 = 1 then
        (3 : ℝ) ^ ((i + n) / 3) * risingPoch (2 / 3) ((i + n) / 3) / ((Nat.factorial i) : ℝ)
      else 0 := by
  rw [PowerSeries.coeff_iterate_derivative, coeff_airySeriesG]
  split_ifs with h
  · have hfac : ((Nat.factorial i) : ℝ) * ((i + 1).ascFactorial n : ℝ) =
        ((Nat.factorial (i + n)) : ℝ) := by
      exact_mod_cast Nat.factorial_mul_ascFactorial i n
    have h1 : ((Nat.factorial i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((Nat.factorial (i + n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]
    rw [mul_comm ((i + 1).ascFactorial n : ℝ) _, ← hfac]
    ring
  · simp

private lemma coeff_deriv_airySeriesG (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.derivative airySeriesG) =
      if j % 3 = 0 then
        (3 : ℝ) ^ (j / 3) * risingPoch (2 / 3) (j / 3) / ((Nat.factorial j) : ℝ)
      else 0 := by
  have h := coeff_iter_deriv_airySeriesG 1 j
  simp only [Function.iterate_one] at h
  rw [h]
  have hmod : (j + 1) % 3 = 1 ↔ j % 3 = 0 := by omega
  have hdiv : j % 3 = 0 → (j + 1) / 3 = j / 3 := fun hj ↦ by omega
  by_cases hj : j % 3 = 0
  · rw [ite_eq_left (hmod.mpr hj), ite_eq_left hj, hdiv hj]
  · rw [ite_eq_right (mt hmod.mp hj), ite_eq_right hj]

private lemma coeff_deriv_airySeriesF (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.derivative airySeriesF) =
      if (j + 1) % 3 = 0 then
        (3 : ℝ) ^ ((j + 1) / 3) * risingPoch (1 / 3) ((j + 1) / 3) / ((Nat.factorial j) : ℝ)
      else 0 := by
  simpa only [Function.iterate_one] using coeff_iter_deriv_airySeriesF 1 j

private lemma choose_eq_factorial_div_mul (i j N : ℕ) (hij : i + j = N) :
    (N.choose i : ℝ) * (((Nat.factorial i) : ℝ) * ((Nat.factorial j) : ℝ)) =
      ((Nat.factorial N) : ℝ) := by
  have hi : i ≤ N := by omega
  have hj : N - i = j := by omega
  have hnat := Nat.choose_mul_factorial_mul_factorial hi
  rw [hj] at hnat
  have hcast : (N.choose i : ℝ) * (((Nat.factorial i) : ℝ) * ((Nat.factorial j) : ℝ)) =
      ((N.choose i * Nat.factorial i * Nat.factorial j : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast, hnat]

private lemma sum_antidiagonal_mod_zero {d : ℕ} {f g : ℕ → ℝ} (c₁ c₂ r₁ r₂ : ℕ)
    (hf : ∀ i, (i + c₁) % 3 ≠ r₁ → f i = 0)
    (hg : ∀ j, (j + c₂) % 3 ≠ r₂ → g j = 0)
    (hcon : ∀ p ∈ Finset.antidiagonal d, (p.1 + c₁) % 3 = r₁ → (p.2 + c₂) % 3 ≠ r₂) :
    ∑ p ∈ Finset.antidiagonal d, f p.1 * g p.2 = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by
    by_cases h1 : (p.1 + c₁) % 3 = r₁
    · rw [hg p.2 (hcon p hp h1), mul_zero]
    · rw [hf p.1 h1, zero_mul]

/-- If `(d + n) % 3 ≠ 0`, the `d`-th coefficient of `laurenziP n` vanishes. -/
theorem laurenziP_coeff_eq_zero_of_mod_ne {n d : ℕ} (hd : (d + n) % 3 ≠ 0) :
    (laurenziP n).coeff d = 0 := by
  rw [← Polynomial.coeff_coe, coe_laurenziP_eq, map_sub, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, sub_eq_zero]
  have hf1 : ∀ i, (i + n) % 3 ≠ 0 →
      PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesF) = 0 := fun i hi ↦ by
    rw [coeff_iter_deriv_airySeriesF, ite_eq_right hi]
  have hg1 : ∀ j, (j + 0) % 3 ≠ 0 →
      PowerSeries.coeff j (PowerSeries.derivative airySeriesG) = 0 := fun j hj ↦ by
    rw [coeff_deriv_airySeriesG, ite_eq_right (by omega)]
  have hf2 : ∀ i, (i + n) % 3 ≠ 1 →
      PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesG) = 0 := fun i hi ↦ by
    rw [coeff_iter_deriv_airySeriesG, ite_eq_right hi]
  have hg2 : ∀ j, (j + 1) % 3 ≠ 0 →
      PowerSeries.coeff j (PowerSeries.derivative airySeriesF) = 0 := fun j hj ↦ by
    rw [coeff_deriv_airySeriesF, ite_eq_right hj]
  rw [sum_antidiagonal_mod_zero n 0 0 0 hf1 hg1 (fun p hp h1 ↦ by
        have := Finset.mem_antidiagonal.mp hp; omega),
      sum_antidiagonal_mod_zero n 1 1 0 hf2 hg2 (fun p hp h1 ↦ by
        have := Finset.mem_antidiagonal.mp hp; omega)]

/-- If `(d + n) % 3 ≠ 1`, the `d`-th coefficient of `laurenziQ n` vanishes. -/
theorem laurenziQ_coeff_eq_zero_of_mod_ne {n d : ℕ} (hd : (d + n) % 3 ≠ 1) :
    (laurenziQ n).coeff d = 0 := by
  rw [← Polynomial.coeff_coe, coe_laurenziQ_eq, map_sub, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, sub_eq_zero]
  have hf1 : ∀ i, (i + n) % 3 ≠ 1 →
      PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesG) = 0 := fun i hi ↦ by
    rw [coeff_iter_deriv_airySeriesG, ite_eq_right hi]
  have hg1 : ∀ j, (j + 0) % 3 ≠ 0 → PowerSeries.coeff j airySeriesF = 0 := fun j hj ↦ by
    rw [coeff_airySeriesF, ite_eq_right (by omega)]
  have hf2 : ∀ i, (i + n) % 3 ≠ 0 →
      PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesF) = 0 := fun i hi ↦ by
    rw [coeff_iter_deriv_airySeriesF, ite_eq_right hi]
  have hg2 : ∀ j, (j + 0) % 3 ≠ 1 → PowerSeries.coeff j airySeriesG = 0 := fun j hj ↦ by
    rw [coeff_airySeriesG, ite_eq_right (by omega)]
  rw [sum_antidiagonal_mod_zero n 0 1 0 hf1 hg1 (fun p hp h1 ↦ by
        have := Finset.mem_antidiagonal.mp hp; omega),
      sum_antidiagonal_mod_zero n 0 0 1 hf2 hg2 (fun p hp h1 ↦ by
        have := Finset.mem_antidiagonal.mp hp; omega)]

private lemma sum_antidiagonal_choose_poch {d m c₁ c₂ r₂ : ℕ} (hr₂ : r₂ < 3)
    (hc : d + c₁ + c₂ = 3 * m + r₂) (f g : ℕ → ℝ) (a b : ℝ)
    (hf : ∀ i, f i = if (i + c₁) % 3 = 0 then
      (3 : ℝ) ^ ((i + c₁) / 3) * risingPoch a ((i + c₁) / 3) / ((Nat.factorial i) : ℝ) else 0)
    (hg : ∀ j, g j = if (j + c₂) % 3 = r₂ then
      (3 : ℝ) ^ ((j + c₂) / 3) * risingPoch b ((j + c₂) / 3) / ((Nat.factorial j) : ℝ) else 0) :
    ∑ p ∈ Finset.antidiagonal d, f p.1 * g p.2 =
      ∑ k ∈ Finset.range (m + 1),
        zchoose d (3 * (k : ℤ) - c₁) * risingPoch a k * risingPoch b (m - k) * (3 : ℝ) ^ m /
          ((Nat.factorial d) : ℝ) := by
  let S := (Finset.antidiagonal d).filter fun p ↦ (p.1 + c₁) % 3 = 0 ∧ (p.2 + c₂) % 3 = r₂
  let T := (Finset.range (m + 1)).filter fun k ↦ c₁ ≤ 3 * k ∧ 3 * k - c₁ ≤ d
  have h1 : ∑ p ∈ Finset.antidiagonal d, f p.1 * g p.2 = ∑ p ∈ S, f p.1 * g p.2 := by
    refine (Finset.sum_filter_of_ne (s := Finset.antidiagonal d)
      (p := fun p ↦ (p.1 + c₁) % 3 = 0 ∧ (p.2 + c₂) % 3 = r₂)
      (f := fun p ↦ f p.1 * g p.2) fun p _ hne ↦ ?_).symm
    rw [hf, hg] at hne
    split_ifs at hne with ha hb <;> simp_all
  have h2 : ∑ k ∈ Finset.range (m + 1),
        zchoose d (3 * (k : ℤ) - c₁) * risingPoch a k * risingPoch b (m - k) * (3 : ℝ) ^ m /
          ((Nat.factorial d) : ℝ) =
      ∑ k ∈ T, zchoose d (3 * (k : ℤ) - c₁) * risingPoch a k * risingPoch b (m - k) *
        (3 : ℝ) ^ m / ((Nat.factorial d) : ℝ) := by
    refine (Finset.sum_filter_of_ne (s := Finset.range (m + 1))
      (p := fun k ↦ c₁ ≤ 3 * k ∧ 3 * k - c₁ ≤ d)
      (f := fun k ↦ zchoose d (3 * (k : ℤ) - c₁) * risingPoch a k * risingPoch b (m - k) *
        (3 : ℝ) ^ m / ((Nat.factorial d) : ℝ)) fun k _ hne ↦ ?_).symm
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hneg : 3 * (k : ℤ) - c₁ < 0 := by omega
      simp [zchoose_of_neg hneg] at hne
    · by_contra hgt
      have hlt : d < 3 * k - c₁ := by omega
      have hch : zchoose d (3 * (k : ℤ) - c₁) = 0 := by
        rw [zchoose_of_nonneg (by omega), show (3 * (k : ℤ) - c₁).toNat = 3 * k - c₁ by omega,
          Nat.choose_eq_zero_of_lt hlt]
        simp
      simp [hch] at hne
  rw [h1, h2]
  refine Finset.sum_nbij' (fun p ↦ (p.1 + c₁) / 3) (fun k ↦ (3 * k - c₁, d - (3 * k - c₁)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range, S, T] at hp ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range, S, T] at hk ⊢
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, S] at hp
    ext <;> omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, T] at hk
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, S] at hp
    rcases hp with ⟨hp1, ha, hb⟩
    rw [hf, hg, ite_eq_left ha, ite_eq_left hb]
    obtain ⟨k, hk⟩ : ∃ k, p.1 + c₁ = 3 * k := ⟨(p.1 + c₁) / 3, by omega⟩
    have hk_le : k ≤ m := by omega
    have hc1_le : c₁ ≤ 3 * k := by omega
    have hdiv1 : (p.1 + c₁) / 3 = k := by omega
    have hdiv2 : (p.2 + c₂) / 3 = m - k := by omega
    rw [hdiv1, hdiv2]
    have hch : zchoose d (3 * (k : ℤ) - c₁) = (d.choose p.1 : ℝ) := by
      rw [zchoose_of_nonneg (by omega), show (3 * (k : ℤ) - c₁).toNat = p.1 by omega]
    rw [hch]
    have hfa := choose_eq_factorial_div_mul p.1 p.2 d hp1
    have hpow : (3 : ℝ) ^ k * (3 : ℝ) ^ (m - k) = (3 : ℝ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hfac_ne : ((Nat.factorial d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp1_ne : ((Nat.factorial p.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp2_ne : ((Nat.factorial p.2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnum : (3 : ℝ) ^ k * risingPoch a k * (3 : ℝ) ^ (m - k) * risingPoch b (m - k) *
        ((Nat.factorial d) : ℝ) =
        risingPoch a k * ((Nat.factorial p.1) : ℝ) * risingPoch b (m - k) *
          ((Nat.factorial p.2) : ℝ) * (d.choose p.1 : ℝ) * (3 : ℝ) ^ m := by
      calc (3 : ℝ) ^ k * risingPoch a k * (3 : ℝ) ^ (m - k) * risingPoch b (m - k) *
            ((Nat.factorial d) : ℝ)
          = ((3 : ℝ) ^ k * (3 : ℝ) ^ (m - k)) * risingPoch a k * risingPoch b (m - k) *
              ((Nat.factorial d) : ℝ) := by ring
        _ = (3 : ℝ) ^ m * risingPoch a k * risingPoch b (m - k) *
              ((d.choose p.1 : ℝ) * (((Nat.factorial p.1) : ℝ) * ((Nat.factorial p.2) : ℝ))) := by
              rw [hpow, hfa]
        _ = risingPoch a k * ((Nat.factorial p.1) : ℝ) * risingPoch b (m - k) *
              ((Nat.factorial p.2) : ℝ) * (d.choose p.1 : ℝ) * (3 : ℝ) ^ m := by ring
    field_simp [hfac_ne, hp1_ne, hp2_ne]
    linear_combination hnum

private lemma sum_antidiagonal_swap (d : ℕ) (h : ℕ → ℕ → ℝ) :
    ∑ p ∈ Finset.antidiagonal d, h p.1 p.2 = ∑ p ∈ Finset.antidiagonal d, h p.2 p.1 :=
  Finset.sum_nbij' Prod.swap Prod.swap
    (fun p hp ↦ by simpa [Finset.mem_antidiagonal, add_comm] using hp)
    (fun p hp ↦ by simpa [Finset.mem_antidiagonal, add_comm] using hp)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Closed-form Abramochkin–Razueva formula for `(laurenziP n).coeff (3 * m - n)` when
`n ≤ 3 * m`. -/
theorem laurenziP_coeff_eq {n m : ℕ} (hm : n ≤ 3 * m) :
    (laurenziP n).coeff (3 * m - n) = laurenziPCoeff n m := by
  let d := 3 * m - n
  rw [← Polynomial.coeff_coe, coe_laurenziP_eq, map_sub, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, laurenziPCoeff_def]
  have hs1 := sum_antidiagonal_choose_poch (d := d) (m := m) (c₁ := n) (c₂ := 0) (r₂ := 0)
    (by norm_num) (by omega)
    (fun i ↦ PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesF))
    (fun j ↦ PowerSeries.coeff j (PowerSeries.derivative airySeriesG))
    (1 / 3) (2 / 3) (coeff_iter_deriv_airySeriesF n)
    (fun j ↦ by simp only [add_zero]; exact coeff_deriv_airySeriesG j)
  have hs2 : ∑ p ∈ Finset.antidiagonal d,
        PowerSeries.coeff p.1 (PowerSeries.derivative^[n] airySeriesG) *
          PowerSeries.coeff p.2 (PowerSeries.derivative airySeriesF) =
      ∑ k ∈ Finset.range (m + 1),
        zchoose d (3 * (k : ℤ) - 1) * risingPoch (1 / 3) k * risingPoch (2 / 3) (m - k) *
          (3 : ℝ) ^ m / ((Nat.factorial d) : ℝ) := by
    rw [sum_antidiagonal_swap d (fun i j ↦
      PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesG) *
        PowerSeries.coeff j (PowerSeries.derivative airySeriesF))]
    have hs := sum_antidiagonal_choose_poch (d := d) (m := m) (c₁ := 1) (c₂ := n) (r₂ := 1)
      (by norm_num) (by omega)
      (fun j ↦ PowerSeries.coeff j (PowerSeries.derivative airySeriesF))
      (fun i ↦ PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesG))
      (1 / 3) (2 / 3) coeff_deriv_airySeriesF (coeff_iter_deriv_airySeriesG n)
    simpa only [Nat.cast_one, mul_comm] using hs
  rw [hs1, hs2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Closed-form Abramochkin–Razueva formula for `(laurenziQ n).coeff (3 * m + 1 - n)` when
`n ≤ 3 * m + 1`. -/
theorem laurenziQ_coeff_eq {n m : ℕ} (hm : n ≤ 3 * m + 1) :
    (laurenziQ n).coeff (3 * m + 1 - n) = laurenziQCoeff n m := by
  let d := 3 * m + 1 - n
  rw [← Polynomial.coeff_coe, coe_laurenziQ_eq, map_sub, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, laurenziQCoeff_def]
  have hs1 : ∑ p ∈ Finset.antidiagonal d,
        PowerSeries.coeff p.1 (PowerSeries.derivative^[n] airySeriesG) *
          PowerSeries.coeff p.2 airySeriesF =
      ∑ k ∈ Finset.range (m + 1),
        zchoose d (3 * (k : ℤ)) * risingPoch (1 / 3) k * risingPoch (2 / 3) (m - k) *
          (3 : ℝ) ^ m / ((Nat.factorial d) : ℝ) := by
    rw [sum_antidiagonal_swap d (fun i j ↦
      PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesG) *
        PowerSeries.coeff j airySeriesF)]
    have hs := sum_antidiagonal_choose_poch (d := d) (m := m) (c₁ := 0) (c₂ := n) (r₂ := 1)
      (by norm_num) (by omega)
      (fun j ↦ PowerSeries.coeff j airySeriesF)
      (fun i ↦ PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesG))
      (1 / 3) (2 / 3) (fun j ↦ by simp only [add_zero]; exact coeff_airySeriesF j)
      (coeff_iter_deriv_airySeriesG n)
    simpa only [Nat.cast_zero, sub_zero, mul_comm] using hs
  have hs2 := sum_antidiagonal_choose_poch (d := d) (m := m) (c₁ := n) (c₂ := 0) (r₂ := 1)
    (by norm_num) (by omega)
    (fun i ↦ PowerSeries.coeff i (PowerSeries.derivative^[n] airySeriesF))
    (fun j ↦ PowerSeries.coeff j airySeriesG)
    (1 / 3) (2 / 3) (coeff_iter_deriv_airySeriesF n)
    (fun j ↦ by simp only [add_zero]; exact coeff_airySeriesG j)
  rw [hs1, hs2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma natDegree_laurenzi_le (n : ℕ) :
    (laurenziP n).natDegree ≤ n / 2 ∧
      (n = 0 ∧ laurenziQ 0 = 0 ∨ 1 ≤ n ∧ (laurenziQ n).natDegree ≤ (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hP : (laurenziP (n + 1)).natDegree ≤ (n + 1) / 2 := by
      rw [laurenziP_succ]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_derivative_le (laurenziP n)).trans (by omega)
      · rcases ih.2 with ⟨rfl, hQ0⟩ | ⟨hn1, hQdeg⟩
        · simp [hQ0]
        · refine (Polynomial.natDegree_mul_le).trans ?_
          simp only [Polynomial.natDegree_X]; omega
    have hQ : (laurenziQ (n + 1)).natDegree ≤ ((n + 1) - 1) / 2 := by
      rw [laurenziQ_succ]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ih.1 ?_)
      rcases ih.2 with ⟨rfl, hQ0⟩ | ⟨hn1, hQdeg⟩
      · simp [hQ0]
      · exact (Polynomial.natDegree_derivative_le (laurenziQ n)).trans (by omega)
    exact ⟨hP, Or.inr ⟨by omega, hQ⟩⟩

/-- Degree bound `(laurenziP n).natDegree ≤ n / 2`, so `laurenziPCoeff n m = 0` for `n / 2 < m`. -/
theorem laurenziPCoeff_eq_zero_of_lt {n m : ℕ} (hm : n / 2 < m) :
    laurenziPCoeff n m = 0 := by
  rw [← laurenziP_coeff_eq (by omega)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_laurenzi_le n).1.trans_lt (by omega))

/-- Degree bound on `laurenziQ n`, so `laurenziQCoeff n m = 0` for `(n - 1) / 2 < m`. -/
theorem laurenziQCoeff_eq_zero_of_lt {n m : ℕ} (hm : (n - 1) / 2 < m) :
    laurenziQCoeff n m = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [laurenziQCoeff_def, Nat.sub_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  · rw [← laurenziQ_coeff_eq (by omega)]
    have hdeg := (natDegree_laurenzi_le n).2.resolve_left (by omega) |>.2
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

/-- Full closed-form polynomial representation for `laurenziP n`. -/
theorem laurenziP_eq_sum (n : ℕ) :
    laurenziP n =
      ∑ m ∈ Finset.Icc ((n + 2) / 3) (n / 2),
        Polynomial.C (laurenziPCoeff n m) * Polynomial.X ^ (3 * m - n) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hmod : (d + n) % 3 = 0
  · obtain ⟨m, hm⟩ : ∃ m, d + n = 3 * m := ⟨(d + n) / 3, by omega⟩
    have hmn : n ≤ 3 * m := by omega
    have hdm : d = 3 * m - n := by omega
    by_cases hbound : m ≤ n / 2
    · have hmem : m ∈ Finset.Icc ((n + 2) / 3) (n / 2) := Finset.mem_Icc.mpr ⟨by omega, hbound⟩
      rw [Finset.sum_eq_single m ?_ (fun h ↦ absurd hmem h), ite_eq_left hdm, hdm,
        laurenziP_coeff_eq hmn]
      intro m' hm' hne
      rw [ite_eq_right]; have := (Finset.mem_Icc.mp hm').1; omega
    · have hzero : (laurenziP n).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_laurenzi_le n).1.trans_lt (by omega))
      rw [hzero, Finset.sum_eq_zero]
      intro m' hm'; rw [ite_eq_right]; have := (Finset.mem_Icc.mp hm').2; omega
  · rw [laurenziP_coeff_eq_zero_of_mod_ne hmod, Finset.sum_eq_zero]
    intro m' hm'; rw [ite_eq_right]; have := (Finset.mem_Icc.mp hm').1; omega

/-- Full closed-form polynomial representation for `laurenziQ n` (repairing line 291's exponent
from `x^{3m - n}` to `x^{3m + 1 - n}`). -/
theorem laurenziQ_eq_sum (n : ℕ) :
    laurenziQ n =
      ∑ m ∈ Finset.Icc ((n + 1) / 3) ((n - 1) / 2),
        Polynomial.C (laurenziQCoeff n m) * Polynomial.X ^ (3 * m + 1 - n) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [laurenziQCoeff_def]
  · by_cases hmod : (d + n) % 3 = 1
    · obtain ⟨m, hm⟩ : ∃ m, d + n = 3 * m + 1 := ⟨(d + n) / 3, by omega⟩
      have hmn : n ≤ 3 * m + 1 := by omega
      have hdm : d = 3 * m + 1 - n := by omega
      by_cases hbound : m ≤ (n - 1) / 2
      · have hmem : m ∈ Finset.Icc ((n + 1) / 3) ((n - 1) / 2) :=
          Finset.mem_Icc.mpr ⟨by omega, hbound⟩
        rw [Finset.sum_eq_single m ?_ (fun h ↦ absurd hmem h), ite_eq_left hdm, hdm,
          laurenziQ_coeff_eq hmn]
        intro m' hm' hne
        rw [ite_eq_right]; have := (Finset.mem_Icc.mp hm').1; omega
      · have hdeg := (natDegree_laurenzi_le n).2.resolve_left (by omega) |>.2
        have hzero : (laurenziQ n).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
        rw [hzero, Finset.sum_eq_zero]
        intro m' hm'; rw [ite_eq_right]; have := (Finset.mem_Icc.mp hm').2; omega
    · rw [laurenziQ_coeff_eq_zero_of_mod_ne hmod, Finset.sum_eq_zero]
      intro m' hm'; rw [ite_eq_right]; have := (Finset.mem_Icc.mp hm').1; omega

/-- Counterexample showing line 291's misprinted `x^{3m - n}` exponent in `Q_n` disagrees with
`laurenziQ 3` (which equals `X`) at `n = 3, x = 2`: line 291 evaluates to `1` while
`(laurenziQ 3).eval 2 = 2`. -/
theorem erratum_laurenziQ_exponent :
    (laurenziQ 3).eval (2 : ℝ) ≠
      ∑ m ∈ Finset.Icc ((3 + 1) / 3) ((3 - 1) / 2),
        laurenziQCoeff 3 m * (2 : ℝ) ^ (3 * m - 3) := by
  have hQ3 : laurenziQ 3 = Polynomial.X := by
    simp [laurenziQ_succ, laurenziP_succ]
  have hmem : Finset.Icc ((3 + 1) / 3) ((3 - 1) / 2) = {1} := by decide
  have hc31 : laurenziQCoeff 3 1 = 1 := by
    have h := (laurenziQ_coeff_eq (n := 3) (m := 1) (by norm_num)).symm
    simpa [hQ3] using h
  rw [hQ3, Polynomial.eval_X, hmem, Finset.sum_singleton, hc31]
  norm_num

/-- Counterexample showing line 276's unscaled relation
`X^(n)(x) Y(y) = P_n(z(x)) X(x) Y(y) + α √E Q_n(z(x)) X'(x) Y(y)` fails at `n = 2`,
`α = 1, β = 0, E = 8, r = 0, c₁ = 0, κ = 2`, `(x, y) = (1, 0)`. -/
theorem erratum_line276_laurenzi :
    let u : ℝ → ℝ := fun t ↦ 2 * (1 * t + 0 - (0 + 0) / 8)
    let X : ℝ → ℝ := fun t ↦ Real.airyBi (u t)
    let Y : ℝ → ℝ := fun v ↦ Real.exp (0 * v)
    let z : ℝ → ℝ := fun t ↦ 1 * t + 0 - 0 ^ 2 / 8
    iteratedDeriv 2 X 1 * Y 0 ≠
      (laurenziP 2).eval (z 1) * (X 1 * Y 0) +
        1 * Real.sqrt 8 * (laurenziQ 2).eval (z 1) * (deriv X 1 * Y 0) := by
  intro u X Y z
  have htrue := darbouxOne_airy_iteratedDeriv 1 0 8 0 0 2 0 1 2 1 0 Y
  have hP2 : laurenziP 2 = Polynomial.X := by simp [laurenziP_succ, laurenziQ_succ]
  have hQ2 : laurenziQ 2 = 0 := by simp [laurenziQ_succ, laurenziP_succ]
  have hu1 : 2 * (1 * (1 : ℝ) + 0 - (0 + 0) / 8) = 2 := by norm_num
  have hP2_1 : (laurenziP 2).eval (z 1) = 1 := by rw [hP2, Polynomial.eval_X]; dsimp [z]; norm_num
  have hXpt : ∀ t, 0 * Real.airyAi (2 * (1 * t + 0 - (0 + 0) / 8)) +
      1 * Real.airyBi (2 * (1 * t + 0 - (0 + 0) / 8)) = X t := fun t ↦ by
    dsimp [X, u]; ring
  dsimp only at htrue
  simp only [hXpt, hu1] at htrue
  simp only [hP2, hQ2, Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero] at htrue
  have hval : X 1 = Real.airyBi 2 := by dsimp [X, u]; norm_num
  have hY : Y 0 = 1 := by dsimp [Y]; simp
  rw [htrue, hP2_1, hQ2, hval, hY]
  simp only [Polynomial.eval_zero, mul_zero, zero_mul, add_zero]
  have hpos : 0 < Real.airyBi 2 := Real.airyBi_pos (by positivity)
  intro h
  have hzero : 7 * Real.airyBi 2 = 0 := by linear_combination h
  linarith

end LaurenziPolynomials

end Papers.arxiv_2302_11945.DarbouxOne
