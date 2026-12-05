module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v1), https://arxiv.org/abs/2305.13900v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13900.Orbit
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# True Anomaly Trigonometric Polynomials, Factorization, and Angular Shifts

Formalizes Section 5, Appendix B
(, Proposition 2 and Remark), and Appendix C of
Gronchi, Baù, and Grassi (`arXiv:2305.13900v1`):

* True anomaly derivatives (`hasDerivAt_trueDistSq_left`/`right`) and equivalence with system
  (15) (`trueCritPts`, `deriv_trueDistSq_eq_zero_iff_trueCritPts`).
* Cosine quadratics (`cosVeqs`) and `4 × 4` Sylvester matrix (`sylvesterCurlyT`, matched to
  `Polynomial.sylvester` and `Polynomial.resultant`).
* Proposition 2 and Appendix B: `det sylvesterCurlyT = D₁ + D₂ + D₃ + D₄ + D₅`, factorization
  `(1 + e₂ cos f₂)² * β² * h(f₂)`, bivariate `h₀..h₆` degree bounds `(8, 7, 6, 5, 4, 3, 2)`,
  degree-10 bound on `det / β²`, degree-16 resultant `trueUnivPolyV`, and critical-point roots.
* Section 5.1 (`trueShiftedCritPts`) and Appendix C (`trigShiftCoeff`, `trigShift_eq`).

## Source correspondence

* `kepdist_new.tex`, Section 5 (lines 1118–1366),
  Appendix B (lines 1919–2265), and Appendix C (lines 2269–2322).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13900

open Real Polynomial

/-! ### True Anomaly Partial Derivatives and System (15) -/

private lemma hasDerivAt_distSq_aux {F x y : ℝ → ℝ} {dx dy a b k₁ k₂ l₁ l₂ t : ℝ}
    (hF : ∀ s, F s = x s ^ 2 + y s ^ 2 + a ^ 2 + b ^ 2 -
      2 * ((k₁ * x s * a + k₂ * x s * b) + (l₁ * y s * a + l₂ * y s * b)))
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt F (2 * (dx * (x t - k₁ * a - k₂ * b) + dy * (y t - l₁ * a - l₂ * b))) t := by
  rw [show F = fun s ↦ x s ^ 2 + y s ^ 2 + a ^ 2 + b ^ 2 -
    2 * ((k₁ * x s * a + k₂ * x s * b) + (l₁ * y s * a + l₂ * y s * b)) from funext hF]
  have h1 := (((hx.pow 2).add (hy.pow 2)).add_const (a ^ 2)).add_const (b ^ 2)
  have h2 := ((((hx.const_mul k₁).mul_const a).add ((hx.const_mul k₂).mul_const b)).add
    (((hy.const_mul l₁).mul_const a).add ((hy.const_mul l₂).mul_const b))).const_mul 2
  exact (h1.sub h2).congr_deriv (by ring)

/-- Partial derivative of `trueDistSq o₁ o₂ · f₂` w.r.t. `f₁` (`1 + o₁.e * cos f₁ ≠ 0`). -/
theorem hasDerivAt_trueDistSq_left {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hf₁ : 1 + o₁.e * Real.cos f₁ ≠ 0) :
    HasDerivAt (fun x ↦ trueDistSq o₁ o₂ x f₂)
      (2 * ((-o₁.param * Real.sin f₁ / (1 + o₁.e * Real.cos f₁) ^ 2) *
          (trueX o₁ f₁ - o₁.coeffK o₂ * trueX o₂ f₂ - o₁.coeffM o₂ * trueY o₂ f₂) +
        (o₁.param * (Real.cos f₁ + o₁.e) / (1 + o₁.e * Real.cos f₁) ^ 2) *
          (trueY o₁ f₁ - o₁.coeffL o₂ * trueX o₂ f₂ - o₁.coeffN o₂ * trueY o₂ f₂))) f₁ :=
  hasDerivAt_distSq_aux (fun x ↦ by rw [trueDistSq_expand]; ring)
    (hasDerivAt_trueX hf₁) (hasDerivAt_trueY hf₁)

/-- Partial derivative of `trueDistSq o₁ o₂ f₁ ·` w.r.t. `f₂` (`1 + o₂.e * cos f₂ ≠ 0`). -/
theorem hasDerivAt_trueDistSq_right {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hf₂ : 1 + o₂.e * Real.cos f₂ ≠ 0) :
    HasDerivAt (fun x ↦ trueDistSq o₁ o₂ f₁ x)
      (2 * ((-o₂.param * Real.sin f₂ / (1 + o₂.e * Real.cos f₂) ^ 2) *
          (trueX o₂ f₂ - o₁.coeffK o₂ * trueX o₁ f₁ - o₁.coeffL o₂ * trueY o₁ f₁) +
        (o₂.param * (Real.cos f₂ + o₂.e) / (1 + o₂.e * Real.cos f₂) ^ 2) *
          (trueY o₂ f₂ - o₁.coeffM o₂ * trueX o₁ f₁ - o₁.coeffN o₂ * trueY o₁ f₁))) f₂ :=
  hasDerivAt_distSq_aux (fun x ↦ by rw [trueDistSq_expand]; ring)
    (hasDerivAt_trueX hf₂) (hasDerivAt_trueY hf₂)

/-- Eccentricity ratio `η = e₁ / (1 + e₁²)`. -/
def trueEta (o₁ : ConicOrbit) : ℝ := o₁.e / (1 + o₁.e ^ 2)
theorem trueEta_def (o₁ : ConicOrbit) : trueEta o₁ = o₁.e / (1 + o₁.e ^ 2) := by rfl
/-- Orbit-2 conic denominator factor `ξ = 1 + e₂ cos f₂`. -/
def trueXi (o₂ : ConicOrbit) (f₂ : ℝ) : ℝ := 1 + o₂.e * Real.cos f₂
theorem trueXi_def (o₂ : ConicOrbit) (f₂ : ℝ) : trueXi o₂ f₂ = 1 + o₂.e * Real.cos f₂ := by rfl
/-- Auxiliary coefficient `α̃ = p₁ (K sin f₂ - M (e₂ + cos f₂))`. -/
def trueTildeAlpha (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  o₁.param * (o₁.coeffK o₂ * Real.sin f₂ - o₁.coeffM o₂ * (o₂.e + Real.cos f₂))
theorem trueTildeAlpha_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueTildeAlpha o₁ o₂ f₂ =
    o₁.param * (o₁.coeffK o₂ * Real.sin f₂ - o₁.coeffM o₂ * (o₂.e + Real.cos f₂)) := by rfl
/-- Auxiliary coefficient `β̃ = p₁ (L sin f₂ - N (e₂ + cos f₂))`. -/
def trueTildeBeta (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  o₁.param * (o₁.coeffL o₂ * Real.sin f₂ - o₁.coeffN o₂ * (o₂.e + Real.cos f₂))
theorem trueTildeBeta_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueTildeBeta o₁ o₂ f₂ =
    o₁.param * (o₁.coeffL o₂ * Real.sin f₂ - o₁.coeffN o₂ * (o₂.e + Real.cos f₂)) := by rfl
/-- Coefficient `γ = p₂ e₂ sin f₂`. -/
def trueGamma (o₂ : ConicOrbit) (f₂ : ℝ) : ℝ := o₂.param * o₂.e * Real.sin f₂
theorem trueGamma_def (o₂ : ConicOrbit) (f₂ : ℝ) :
    trueGamma o₂ f₂ = o₂.param * o₂.e * Real.sin f₂ := by rfl
/-- Coefficient `α = p₁ (1 + e₂ cos f₂) (K sin f₂ - M (e₂ + cos f₂)) + p₂ e₁ e₂ sin f₂`. -/
def trueAlpha (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  o₁.param * (1 + o₂.e * Real.cos f₂) * (o₁.coeffK o₂ * Real.sin f₂ -
    o₁.coeffM o₂ * (o₂.e + Real.cos f₂)) + o₂.param * o₁.e * o₂.e * Real.sin f₂
theorem trueAlpha_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueAlpha o₁ o₂ f₂ =
    o₁.param * (1 + o₂.e * Real.cos f₂) * (o₁.coeffK o₂ * Real.sin f₂ -
      o₁.coeffM o₂ * (o₂.e + Real.cos f₂)) + o₂.param * o₁.e * o₂.e * Real.sin f₂ := by rfl
/-- Coefficient `β = p₁ (1 + e₂ cos f₂) (L sin f₂ - N (e₂ + cos f₂))`. -/
def trueBeta (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  o₁.param * (1 + o₂.e * Real.cos f₂) *
    (o₁.coeffL o₂ * Real.sin f₂ - o₁.coeffN o₂ * (o₂.e + Real.cos f₂))
theorem trueBeta_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueBeta o₁ o₂ f₂ =
    o₁.param * (1 + o₂.e * Real.cos f₂) *
      (o₁.coeffL o₂ * Real.sin f₂ - o₁.coeffN o₂ * (o₂.e + Real.cos f₂)) := by rfl
/-- Auxiliary coefficient `κ̃ = p₂ (L cos f₂ + N sin f₂)`. -/
def trueTildeKappa (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  o₂.param * (o₁.coeffL o₂ * Real.cos f₂ + o₁.coeffN o₂ * Real.sin f₂)
theorem trueTildeKappa_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueTildeKappa o₁ o₂ f₂ =
    o₂.param * (o₁.coeffL o₂ * Real.cos f₂ + o₁.coeffN o₂ * Real.sin f₂) := by rfl
/-- Auxiliary coefficient `λ̃ = p₂ (K cos f₂ + M sin f₂)`. -/
def trueTildeLambda (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  o₂.param * (o₁.coeffK o₂ * Real.cos f₂ + o₁.coeffM o₂ * Real.sin f₂)
theorem trueTildeLambda_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueTildeLambda o₁ o₂ f₂ =
    o₂.param * (o₁.coeffK o₂ * Real.cos f₂ + o₁.coeffM o₂ * Real.sin f₂) := by rfl
/-- Coefficient `κ = -p₂ e₁ (L cos f₂ + N sin f₂)`. -/
def trueKappa (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  -o₂.param * o₁.e * (o₁.coeffL o₂ * Real.cos f₂ + o₁.coeffN o₂ * Real.sin f₂)
theorem trueKappa_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueKappa o₁ o₂ f₂ =
    -o₂.param * o₁.e * (o₁.coeffL o₂ * Real.cos f₂ + o₁.coeffN o₂ * Real.sin f₂) := by rfl
/-- Coefficient `λ = p₂ e₁ (K cos f₂ + M sin f₂)`. -/
def trueLambda (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  o₂.param * o₁.e * (o₁.coeffK o₂ * Real.cos f₂ + o₁.coeffM o₂ * Real.sin f₂)
theorem trueLambda_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueLambda o₁ o₂ f₂ =
    o₂.param * o₁.e * (o₁.coeffK o₂ * Real.cos f₂ + o₁.coeffM o₂ * Real.sin f₂) := by rfl
/-- Coefficient `μ = -p₂ (1 + e₁²) (L cos f₂ + N sin f₂)`. -/
def trueMu (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  -o₂.param * (1 + o₁.e ^ 2) * (o₁.coeffL o₂ * Real.cos f₂ + o₁.coeffN o₂ * Real.sin f₂)
theorem trueMu_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueMu o₁ o₂ f₂ = -o₂.param *
    (1 + o₁.e ^ 2) * (o₁.coeffL o₂ * Real.cos f₂ + o₁.coeffN o₂ * Real.sin f₂) := by rfl
/-- Coefficient `ν = p₁ e₁ (1 + e₂ cos f₂) + p₂ (K cos f₂ + M sin f₂)`. -/
def trueNu (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  o₁.param * o₁.e * (1 + o₂.e * Real.cos f₂) +
    o₂.param * (o₁.coeffK o₂ * Real.cos f₂ + o₁.coeffM o₂ * Real.sin f₂)
theorem trueNu_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueNu o₁ o₂ f₂ =
    o₁.param * o₁.e * (1 + o₂.e * Real.cos f₂) +
      o₂.param * (o₁.coeffK o₂ * Real.cos f₂ + o₁.coeffM o₂ * Real.sin f₂) := by rfl

private lemma one_add_sq_ne_zero (x : ℝ) : 1 + x ^ 2 ≠ 0 := by positivity

theorem trueAlpha_eq (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueAlpha o₁ o₂ f₂ =
    trueXi o₂ f₂ * trueTildeAlpha o₁ o₂ f₂ + o₁.e * trueGamma o₂ f₂ := by
  rw [trueAlpha_def, trueXi_def, trueTildeAlpha_def, trueGamma_def]; ring
theorem trueBeta_eq (o₁ o₂ : ConicOrbit) (f₂ : ℝ) :
    trueBeta o₁ o₂ f₂ = trueXi o₂ f₂ * trueTildeBeta o₁ o₂ f₂ := by
  rw [trueBeta_def, trueXi_def, trueTildeBeta_def]; ring
theorem trueKappa_eq (o₁ o₂ : ConicOrbit) (f₂ : ℝ) :
    trueKappa o₁ o₂ f₂ = -o₁.e * trueTildeKappa o₁ o₂ f₂ := by
  rw [trueKappa_def, trueTildeKappa_def]; ring
theorem trueKappa_eq_mu_eta (o₁ o₂ : ConicOrbit) (f₂ : ℝ) :
    trueKappa o₁ o₂ f₂ = trueMu o₁ o₂ f₂ * trueEta o₁ := by
  have hden := one_add_sq_ne_zero o₁.e; rw [trueKappa_def, trueMu_def, trueEta_def]
  field_simp [hden]
theorem trueLambda_eq (o₁ o₂ : ConicOrbit) (f₂ : ℝ) :
    trueLambda o₁ o₂ f₂ = o₁.e * trueTildeLambda o₁ o₂ f₂ := by
  rw [trueLambda_def, trueTildeLambda_def]; ring
theorem trueNu_eq (o₁ o₂ : ConicOrbit) (f₂ : ℝ) :
    trueNu o₁ o₂ f₂ = o₁.param * o₁.e * trueXi o₂ f₂ + trueTildeLambda o₁ o₂ f₂ := by
  rw [trueNu_def, trueXi_def, trueTildeLambda_def]

/-- Trigonometric critical-point system (15) in true anomalies `(f₁, f₂)`. -/
def trueCritPts (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) : Prop :=
  trueAlpha o₁ o₂ f₂ * Real.cos f₁ + trueBeta o₁ o₂ f₂ * Real.sin f₁ + trueGamma o₂ f₂ = 0 ∧
    trueKappa o₁ o₂ f₂ * Real.cos f₁ ^ 2 + trueLambda o₁ o₂ f₂ * Real.sin f₁ * Real.cos f₁ +
      trueMu o₁ o₂ f₂ * Real.cos f₁ + trueNu o₁ o₂ f₂ * Real.sin f₁ + trueKappa o₁ o₂ f₂ = 0

@[simp]
theorem trueCritPts_iff (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) : trueCritPts o₁ o₂ f₁ f₂ ↔
    trueAlpha o₁ o₂ f₂ * Real.cos f₁ + trueBeta o₁ o₂ f₂ * Real.sin f₁ + trueGamma o₂ f₂ = 0 ∧
      trueKappa o₁ o₂ f₂ * Real.cos f₁ ^ 2 + trueLambda o₁ o₂ f₂ * Real.sin f₁ * Real.cos f₁ +
        trueMu o₁ o₂ f₂ * Real.cos f₁ + trueNu o₁ o₂ f₂ * Real.sin f₁ +
        trueKappa o₁ o₂ f₂ = 0 := by rfl

/-- Explicit factorization of `∂(trueDistSq)/∂f₁` via the second equation of (15). -/
theorem trueDistSq_deriv_left_eq {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hf₁ : 1 + o₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + o₂.e * Real.cos f₂ ≠ 0) :
    deriv (fun x ↦ trueDistSq o₁ o₂ x f₂) f₁ =
      2 * o₁.param / ((1 + o₁.e * Real.cos f₁) ^ 3 * (1 + o₂.e * Real.cos f₂)) *
        (trueKappa o₁ o₂ f₂ * Real.cos f₁ ^ 2 + trueLambda o₁ o₂ f₂ * Real.sin f₁ * Real.cos f₁ +
          trueMu o₁ o₂ f₂ * Real.cos f₁ + trueNu o₁ o₂ f₂ * Real.sin f₁ +
          trueKappa o₁ o₂ f₂) := by
  rw [(hasDerivAt_trueDistSq_left hf₁).deriv, trueX_def, trueY_def, trueX_def, trueY_def,
    trueRadius_def, trueRadius_def, trueKappa_def, trueLambda_def, trueMu_def, trueNu_def]
  field_simp [hf₁, hf₂]; ring

/-- Explicit factorization of `∂(trueDistSq)/∂f₂` via the first equation of (15). -/
theorem trueDistSq_deriv_right_eq {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hf₁ : 1 + o₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + o₂.e * Real.cos f₂ ≠ 0) :
    deriv (fun x ↦ trueDistSq o₁ o₂ f₁ x) f₂ =
      2 * o₂.param / ((1 + o₁.e * Real.cos f₁) * (1 + o₂.e * Real.cos f₂) ^ 3) *
        (trueAlpha o₁ o₂ f₂ * Real.cos f₁ + trueBeta o₁ o₂ f₂ * Real.sin f₁ +
          trueGamma o₂ f₂) := by
  rw [(hasDerivAt_trueDistSq_right hf₂).deriv, trueX_def, trueY_def, trueX_def, trueY_def,
    trueRadius_def, trueRadius_def, trueAlpha_def, trueBeta_def, trueGamma_def]
  field_simp [hf₁, hf₂]; ring

/-- Exact equivalence between `∇(trueDistSq)(f₁, f₂) = 0` and system (15)
for arbitrary `ConicOrbit`s with `p₁, p₂ ≠ 0` and `1 + eᵢ cos fᵢ ≠ 0`. -/
theorem deriv_trueDistSq_eq_zero_iff_trueCritPts {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hp₁ : o₁.param ≠ 0) (hp₂ : o₂.param ≠ 0)
    (hf₁ : 1 + o₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + o₂.e * Real.cos f₂ ≠ 0) :
    deriv (fun x ↦ trueDistSq o₁ o₂ x f₂) f₁ = 0 ∧
        deriv (fun x ↦ trueDistSq o₁ o₂ f₁ x) f₂ = 0 ↔ trueCritPts o₁ o₂ f₁ f₂ := by
  rw [trueDistSq_deriv_left_eq hf₁ hf₂, trueDistSq_deriv_right_eq hf₁ hf₂, trueCritPts_iff]
  have hc₁ : 2 * o₁.param / ((1 + o₁.e * Real.cos f₁) ^ 3 * (1 + o₂.e * Real.cos f₂)) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hp₁) (mul_ne_zero (pow_ne_zero 3 hf₁) hf₂)
  have hc₂ : 2 * o₂.param / ((1 + o₁.e * Real.cos f₁) * (1 + o₂.e * Real.cos f₂) ^ 3) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hp₂) (mul_ne_zero hf₁ (pow_ne_zero 3 hf₂))
  simp only [mul_eq_zero, hc₁, hc₂, false_or, and_comm]

/-! ### Quadratics in `cos f₁` (`cosVeqs`) and 4 × 4 Sylvester Matrix `sylvesterCurlyT` -/

/-- First quadratic polynomial `(α² + β²) X² + 2 α γ X + (γ² - β²)`. -/
def trueCosPoly1 {R : Type*} [CommRing R] (α β γ : R) : R[X] :=
  C (α ^ 2 + β ^ 2) * X ^ 2 + C (2 * α * γ) * X + C (γ ^ 2 - β ^ 2)
theorem trueCosPoly1_def {R : Type*} [CommRing R] (α β γ : R) : trueCosPoly1 α β γ =
    C (α ^ 2 + β ^ 2) * X ^ 2 + C (2 * α * γ) * X + C (γ ^ 2 - β ^ 2) := by rfl

/-- Second quadratic polynomial `(β κ - α λ) X² + (β μ - λ γ - α ν) X + (β κ - γ ν)`. -/
def trueCosPoly2 {R : Type*} [CommRing R] (α β γ κ la μ ν : R) : R[X] :=
  C (β * κ - α * la) * X ^ 2 + C (β * μ - la * γ - α * ν) * X + C (β * κ - γ * ν)
theorem trueCosPoly2_def {R : Type*} [CommRing R] (α β γ κ la μ ν : R) :
    trueCosPoly2 α β γ κ la μ ν =
      C (β * κ - α * la) * X ^ 2 + C (β * μ - la * γ - α * ν) * X + C (β * κ - γ * ν) := by rfl

private lemma natDegree_quad_le {R : Type*} [CommRing R] (a b c : R) :
    (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_X_pow_le a 2).trans le_rfl) ((natDegree_mul_le.trans
      (add_le_add (natDegree_C b).le natDegree_X_le)).trans (by norm_num))))
    ((natDegree_C c).le.trans (Nat.zero_le 2)))

/-- Quadratic system (16) (`\eqref{cosVeqs}`) in `cos f₁`. -/
def cosVeqs (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) : Prop :=
  (trueCosPoly1 (trueAlpha o₁ o₂ f₂) (trueBeta o₁ o₂ f₂) (trueGamma o₂ f₂)).IsRoot (Real.cos f₁) ∧
    (trueCosPoly2 (trueAlpha o₁ o₂ f₂) (trueBeta o₁ o₂ f₂) (trueGamma o₂ f₂) (trueKappa o₁ o₂ f₂)
      (trueLambda o₁ o₂ f₂) (trueMu o₁ o₂ f₂) (trueNu o₁ o₂ f₂)).IsRoot (Real.cos f₁)

@[simp]
theorem cosVeqs_iff (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) : cosVeqs o₁ o₂ f₁ f₂ ↔
    ((trueAlpha o₁ o₂ f₂ ^ 2 + trueBeta o₁ o₂ f₂ ^ 2) * Real.cos f₁ ^ 2 +
        2 * trueAlpha o₁ o₂ f₂ * trueGamma o₂ f₂ * Real.cos f₁ +
        (trueGamma o₂ f₂ ^ 2 - trueBeta o₁ o₂ f₂ ^ 2) = 0 ∧
      (trueBeta o₁ o₂ f₂ * trueKappa o₁ o₂ f₂ - trueAlpha o₁ o₂ f₂ * trueLambda o₁ o₂ f₂) *
          Real.cos f₁ ^ 2 + (trueBeta o₁ o₂ f₂ * trueMu o₁ o₂ f₂ -
          trueLambda o₁ o₂ f₂ * trueGamma o₂ f₂ - trueAlpha o₁ o₂ f₂ * trueNu o₁ o₂ f₂) *
          Real.cos f₁ +
        (trueBeta o₁ o₂ f₂ * trueKappa o₁ o₂ f₂ - trueGamma o₂ f₂ * trueNu o₁ o₂ f₂) = 0) := by
  simp [cosVeqs, trueCosPoly1_def, trueCosPoly2_def, Polynomial.IsRoot]

/-- System (15) implies the cosine-quadratic system (16). -/
theorem trueCritPts_imp_cosVeqs {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hcrit : trueCritPts o₁ o₂ f₁ f₂) : cosVeqs o₁ o₂ f₁ f₂ := by
  rw [trueCritPts_iff] at hcrit; rw [cosVeqs_iff]
  have hsq : Real.cos f₁ ^ 2 + Real.sin f₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq f₁
  refine ⟨?_, ?_⟩
  · linear_combination (trueAlpha o₁ o₂ f₂ * Real.cos f₁ -
      trueBeta o₁ o₂ f₂ * Real.sin f₁ + trueGamma o₂ f₂) * hcrit.1 + trueBeta o₁ o₂ f₂ ^ 2 * hsq
  · linear_combination -(trueLambda o₁ o₂ f₂ * Real.cos f₁ + trueNu o₁ o₂ f₂) * hcrit.1 +
      trueBeta o₁ o₂ f₂ * hcrit.2

/-- Exact equivalence between (16) and (15) when `β ≠ 0` and `sin f₁ = -(α cos f₁ + γ) / β`. -/
theorem cosVeqs_iff_trueCritPts_of_sin {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hβ : trueBeta o₁ o₂ f₂ ≠ 0) (hsin : Real.sin f₁ =
      -(trueAlpha o₁ o₂ f₂ * Real.cos f₁ + trueGamma o₂ f₂) / trueBeta o₁ o₂ f₂) :
    cosVeqs o₁ o₂ f₁ f₂ ↔ trueCritPts o₁ o₂ f₁ f₂ := by
  refine ⟨fun hcos ↦ ?_, trueCritPts_imp_cosVeqs⟩
  rw [cosVeqs_iff] at hcos; rw [trueCritPts_iff]
  have h1 : trueAlpha o₁ o₂ f₂ * Real.cos f₁ + trueBeta o₁ o₂ f₂ * Real.sin f₁ +
      trueGamma o₂ f₂ = 0 := by rw [hsin]; field_simp [hβ]; ring
  refine ⟨h1, mul_left_cancel₀ hβ ?_⟩
  linear_combination hcos.2 + (trueLambda o₁ o₂ f₂ * Real.cos f₁ + trueNu o₁ o₂ f₂) * h1

/-- The `4 × 4` Sylvester matrix `\mathscr{T}` associated with system (16). -/
def sylvesterCurlyT {R : Type*} [CommRing R] (α β γ κ la μ ν : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![α ^ 2 + β ^ 2, 0, β * κ - α * la, 0],
    ![2 * α * γ, α ^ 2 + β ^ 2, β * μ - la * γ - α * ν, β * κ - α * la],
    ![γ ^ 2 - β ^ 2, 2 * α * γ, β * κ - γ * ν, β * μ - la * γ - α * ν],
    ![0, γ ^ 2 - β ^ 2, 0, β * κ - γ * ν]]
theorem sylvesterCurlyT_def {R : Type*} [CommRing R] (α β γ κ la μ ν : R) :
    sylvesterCurlyT α β γ κ la μ ν = Matrix.of ![![α ^ 2 + β ^ 2, 0, β * κ - α * la, 0],
      ![2 * α * γ, α ^ 2 + β ^ 2, β * μ - la * γ - α * ν, β * κ - α * la],
      ![γ ^ 2 - β ^ 2, 2 * α * γ, β * κ - γ * ν, β * μ - la * γ - α * ν],
      ![0, γ ^ 2 - β ^ 2, 0, β * κ - γ * ν]] := by rfl

/-- Exact match between `sylvesterCurlyT` and `Polynomial.sylvester` up to simultaneous row and
column reversal `Fin.revPerm`. -/
theorem sylvesterCurlyT_eq_reindex_sylvester {R : Type*} [CommRing R] (α β γ κ la μ ν : R) :
    sylvesterCurlyT α β γ κ la μ ν = ((trueCosPoly1 α β γ).sylvester
      (trueCosPoly2 α β γ κ la μ ν) 2 2).reindex Fin.revPerm Fin.revPerm := by
  ext i j
  rw [sylvesterCurlyT_def, Matrix.reindex_apply, Matrix.submatrix_apply, Fin.revPerm_symm]
  simp only [Polynomial.sylvester, Matrix.of_apply]
  have hc : ∀ a b c : R, (C a * X ^ 2 + C b * X + C c).coeff 0 = c ∧
      (C a * X ^ 2 + C b * X + C c).coeff 1 = b ∧ (C a * X ^ 2 + C b * X + C c).coeff 2 = a :=
    fun a b c ↦ ⟨by simp, by simp, by simp⟩
  have h1 := hc (α ^ 2 + β ^ 2) (2 * α * γ) (γ ^ 2 - β ^ 2)
  have h2 := hc (β * κ - α * la) (β * μ - la * γ - α * ν) (β * κ - γ * ν)
  rw [← trueCosPoly1_def] at h1; rw [← trueCosPoly2_def] at h2
  fin_cases i <;> fin_cases j <;>
    simp [Fin.revPerm, Fin.rev, Fin.addCases, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

/-- Equality between `det sylvesterCurlyT` and `Polynomial.resultant` at degree bound `(2, 2)`. -/
theorem det_sylvesterCurlyT_eq_resultant {R : Type*} [CommRing R] (α β γ κ la μ ν : R) :
    (sylvesterCurlyT α β γ κ la μ ν).det =
      (trueCosPoly1 α β γ).resultant (trueCosPoly2 α β γ κ la μ ν) 2 2 := by
  rw [sylvesterCurlyT_eq_reindex_sylvester, Matrix.det_reindex_self, Polynomial.resultant]

/-- Common root of both quadratics in (16) forces `det sylvesterCurlyT = 0`. -/
theorem det_sylvesterCurlyT_eq_zero_of_isRoot {R : Type*} [CommRing R] {α β γ κ la μ ν c : R}
    (h1 : (trueCosPoly1 α β γ).IsRoot c) (h2 : (trueCosPoly2 α β γ κ la μ ν).IsRoot c) :
    (sylvesterCurlyT α β γ κ la μ ν).det = 0 := by
  rw [det_sylvesterCurlyT_eq_resultant]
  obtain ⟨p, q, _, _, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (trueCosPoly1 α β γ) (trueCosPoly2 α β γ κ la μ ν)
    (natDegree_quad_le _ _ _) (natDegree_quad_le _ _ _) (Or.inl (by norm_num))
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    h1.eq_zero, h2.eq_zero] using (congrArg (Polynomial.eval c) hpq).symm

/-! ### Proposition 2 & Appendix B: Determinant Decomposition and Factorization -/

private lemma det_fin_four_sparse {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)
    (h01 : A 0 1 = 0) (h03 : A 0 3 = 0) (h30 : A 3 0 = 0) (h32 : A 3 2 = 0) :
    A.det = A 0 0 * (A 3 1 * (A 1 2 * A 2 3 - A 1 3 * A 2 2) +
        A 3 3 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)) +
      A 0 2 * (A 3 3 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) -
        A 3 1 * (A 1 0 * A 2 3 - A 1 3 * A 2 0)) := by
  have hd0 : (A.submatrix Fin.succ (0 : Fin 4).succAbove).det =
      A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1 := by
    rw [Matrix.det_fin_three]; rfl
  have hd2 : (A.submatrix Fin.succ (2 : Fin 4).succAbove).det =
      A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0 := by
    rw [Matrix.det_fin_three]; rfl
  have hm2 : (-1 : R) ^ ((2 : Fin 4) : ℕ) = 1 := by norm_num
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, h01, h03, mul_zero, zero_mul, add_zero, hm2, hd0,
    hd2]; rw [h30, h32]; ring

private lemma det_sp4 {R : Type*} [CommRing R]
    (a00 a02 a10 a11 a12 a13 a20 a21 a22 a23 a31 a33 : R) :
    (Matrix.of ![![a00, 0, a02, 0], ![a10, a11, a12, a13],
      ![a20, a21, a22, a23], ![0, a31, 0, a33]]).det =
      a00 * (a31 * (a12 * a23 - a13 * a22) + a33 * (a11 * a22 - a12 * a21)) +
        a02 * (a33 * (a10 * a21 - a11 * a20) - a31 * (a10 * a23 - a13 * a20)) := by
  rw [det_fin_four_sparse _ rfl rfl rfl rfl]; rfl

/-- The `β⁰` matrix of `det sylvesterCurlyT` in Appendix B. -/
def sylvesterBetaZero {R : Type*} [CommRing R] (α γ la ν : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![α ^ 2, 0, -α * la, 0], ![2 * α * γ, α ^ 2, -la * γ - α * ν, -α * la],
    ![γ ^ 2, 2 * α * γ, -γ * ν, -la * γ - α * ν], ![0, γ ^ 2, 0, -γ * ν]]
/-- First `β¹` matrix of `det sylvesterCurlyT` in Appendix B. -/
def sylvesterBetaOneLeft {R : Type*} [CommRing R] (α β γ η la μ ν : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![α ^ 2, 0, -α * la, 0], ![2 * α * γ, α ^ 2, -la * γ - α * ν, β * μ * η],
    ![γ ^ 2, 2 * α * γ, -γ * ν, β * μ], ![0, γ ^ 2, 0, β * μ * η]]
/-- Second `β¹` matrix of `det sylvesterCurlyT` in Appendix B. -/
def sylvesterBetaOneRight {R : Type*} [CommRing R] (α β γ η la μ ν : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![α ^ 2, 0, β * μ * η, 0], ![2 * α * γ, α ^ 2, β * μ, -α * la],
    ![γ ^ 2, 2 * α * γ, β * μ * η, -la * γ - α * ν], ![0, γ ^ 2, 0, -γ * ν]]

/-- Vanishing of the `β⁰` determinant in Appendix B. -/
theorem det_sylvesterBetaZero_eq_zero {R : Type*} [CommRing R] (α γ la ν : R) :
    (sylvesterBetaZero α γ la ν).det = 0 := by rw [sylvesterBetaZero, det_sp4]; ring
/-- Cancellation of the two `β¹` determinants in Appendix B. -/
theorem det_sylvesterBetaOne_add_eq_zero {R : Type*} [CommRing R] (α β γ η la μ ν : R) :
    (sylvesterBetaOneLeft α β γ η la μ ν).det +
      (sylvesterBetaOneRight α β γ η la μ ν).det = 0 := by
  rw [sylvesterBetaOneLeft, sylvesterBetaOneRight, det_sp4, det_sp4]; ring

/-- Appendix B summand `𝔇₁ = β⁶ μ² (4 η² - 1)`. -/
def curlyTD1 {R : Type*} [CommRing R] (β μ η : R) : R := β ^ 6 * μ ^ 2 * (4 * η ^ 2 - 1)
/-- Appendix B summand `𝔇₂ = 2 β⁵ μ [λ γ + α ν - 2 η (α λ + γ ν)]`. -/
def curlyTD2 {R : Type*} [CommRing R] (α β γ η la μ ν : R) : R :=
  2 * β ^ 5 * μ * (la * γ + α * ν - 2 * η * (α * la + γ * ν))
/-- Appendix B summand `𝔇₃ = β⁴ (α² - γ²) [λ² - ν² + μ² (4 η² - 1)]`. -/
def curlyTD3 {R : Type*} [CommRing R] (α β γ η la μ ν : R) : R :=
  β ^ 4 * (α ^ 2 - γ ^ 2) * (la ^ 2 - ν ^ 2 + μ ^ 2 * (4 * η ^ 2 - 1))
/-- Appendix B summand `𝔇₄`. -/
def curlyTD4 {R : Type*} [CommRing R] (α β γ η la μ ν : R) : R :=
  -2 * β ^ 3 * μ * (γ ^ 3 * la - α ^ 3 * ν +
    η * (α ^ 3 * la - 3 * α * γ ^ 2 * la + 3 * α ^ 2 * γ * ν - γ ^ 3 * ν))
/-- Appendix B summand `𝔇₅`. -/
def curlyTD5 {R : Type*} [CommRing R] (α β γ η la μ ν : R) : R :=
  β ^ 2 * μ ^ 2 * (α * γ - η * (α ^ 2 + γ ^ 2)) ^ 2 -
    β ^ 2 * (α ^ 2 - γ ^ 2) * (la * γ - α * ν) ^ 2

/-- Closed-form evaluation of `𝔇₁` as a `4 × 4` determinant. -/
theorem curlyTD1_eq_det {R : Type*} [CommRing R] (β μ η : R) :
    (Matrix.of ![![β ^ 2, 0, β * μ * η, 0], ![0, β ^ 2, β * μ, β * μ * η],
      ![-β ^ 2, 0, β * μ * η, β * μ], ![0, -β ^ 2, 0, β * μ * η]]).det = curlyTD1 β μ η := by
  rw [det_sp4, curlyTD1]; ring

/-- Closed-form evaluation of `𝔇₂` as a sum of two `4 × 4` determinants. -/
theorem curlyTD2_eq_det {R : Type*} [CommRing R] (α β γ η la μ ν : R) :
    (Matrix.of ![![β ^ 2, 0, β * μ * η, 0], ![0, β ^ 2, β * μ, -α * la],
      ![-β ^ 2, 0, β * μ * η, -la * γ - α * ν], ![0, -β ^ 2, 0, -γ * ν]]).det +
    (Matrix.of ![![β ^ 2, 0, -α * la, 0], ![0, β ^ 2, -la * γ - α * ν, β * μ * η],
      ![-β ^ 2, 0, -γ * ν, β * μ], ![0, -β ^ 2, 0, β * μ * η]]).det =
      curlyTD2 α β γ η la μ ν := by rw [det_sp4, det_sp4, curlyTD2]; ring

/-- Closed-form evaluation of `𝔇₃` as a sum of three `4 × 4` determinants. -/
theorem curlyTD3_eq_det {R : Type*} [CommRing R] (α β γ η la μ ν : R) :
    (Matrix.of ![![β ^ 2, 0, -α * la, 0], ![0, β ^ 2, -la * γ - α * ν, -α * la],
      ![-β ^ 2, 0, -γ * ν, -la * γ - α * ν], ![0, -β ^ 2, 0, -γ * ν]]).det +
    (Matrix.of ![![α ^ 2, 0, β * μ * η, 0], ![2 * α * γ, β ^ 2, β * μ, β * μ * η],
      ![γ ^ 2, 0, β * μ * η, β * μ], ![0, -β ^ 2, 0, β * μ * η]]).det +
    (Matrix.of ![![β ^ 2, 0, β * μ * η, 0], ![0, α ^ 2, β * μ, β * μ * η],
      ![-β ^ 2, 2 * α * γ, β * μ * η, β * μ], ![0, γ ^ 2, 0, β * μ * η]]).det =
      curlyTD3 α β γ η la μ ν := by rw [det_sp4, det_sp4, det_sp4, curlyTD3]; ring

/-- Closed-form evaluation of `𝔇₄` as a sum of four `4 × 4` determinants. -/
theorem curlyTD4_eq_det {R : Type*} [CommRing R] (α β γ η la μ ν : R) :
    (Matrix.of ![![α ^ 2, 0, β * μ * η, 0], ![2 * α * γ, β ^ 2, β * μ, -α * la],
      ![γ ^ 2, 0, β * μ * η, -la * γ - α * ν], ![0, -β ^ 2, 0, -γ * ν]]).det +
    (Matrix.of ![![α ^ 2, 0, -α * la, 0], ![2 * α * γ, β ^ 2, -la * γ - α * ν, β * μ * η],
      ![γ ^ 2, 0, -γ * ν, β * μ], ![0, -β ^ 2, 0, β * μ * η]]).det +
    (Matrix.of ![![β ^ 2, 0, β * μ * η, 0], ![0, α ^ 2, β * μ, -α * la],
      ![-β ^ 2, 2 * α * γ, β * μ * η, -la * γ - α * ν], ![0, γ ^ 2, 0, -γ * ν]]).det +
    (Matrix.of ![![β ^ 2, 0, -α * la, 0], ![0, α ^ 2, -la * γ - α * ν, β * μ * η],
      ![-β ^ 2, 2 * α * γ, -γ * ν, β * μ], ![0, γ ^ 2, 0, β * μ * η]]).det =
      curlyTD4 α β γ η la μ ν := by rw [det_sp4, det_sp4, det_sp4, det_sp4, curlyTD4]; ring

/-- Closed-form evaluation of `𝔇₅` as a sum of three `4 × 4` determinants. -/
theorem curlyTD5_eq_det {R : Type*} [CommRing R] (α β γ η la μ ν : R) :
    (Matrix.of ![![α ^ 2, 0, -α * la, 0], ![2 * α * γ, β ^ 2, -la * γ - α * ν, -α * la],
      ![γ ^ 2, 0, -γ * ν, -la * γ - α * ν], ![0, -β ^ 2, 0, -γ * ν]]).det +
    (Matrix.of ![![β ^ 2, 0, -α * la, 0], ![0, α ^ 2, -la * γ - α * ν, -α * la],
      ![-β ^ 2, 2 * α * γ, -γ * ν, -la * γ - α * ν], ![0, γ ^ 2, 0, -γ * ν]]).det +
    (Matrix.of ![![α ^ 2, 0, β * μ * η - α * la, 0],
      ![2 * α * γ, α ^ 2, β * μ - la * γ - α * ν, β * μ * η - α * la],
      ![γ ^ 2, 2 * α * γ, β * μ * η - γ * ν, β * μ - la * γ - α * ν],
      ![0, γ ^ 2, 0, β * μ * η - γ * ν]]).det = curlyTD5 α β γ η la μ ν := by
  rw [det_sp4, det_sp4, det_sp4, curlyTD5]; ring

/-- Generic ring decomposition of `det sylvesterCurlyT` when `κ = μ * η` (Appendix B). -/
theorem det_sylvesterCurlyT_eq_sum_D {R : Type*} [CommRing R] (α β γ η la μ ν : R) :
    (sylvesterCurlyT α β γ (μ * η) la μ ν).det =
      curlyTD1 β μ η + curlyTD2 α β γ η la μ ν + curlyTD3 α β γ η la μ ν +
        curlyTD4 α β γ η la μ ν + curlyTD5 α β γ η la μ ν := by
  rw [sylvesterCurlyT_def, det_sp4, curlyTD1, curlyTD2, curlyTD3, curlyTD4, curlyTD5]; ring

/-- Factored trigonometric polynomial `h(f₂)` satisfying
`det sylvesterCurlyT = (1 + e₂ cos f₂)² * β² * h(f₂)`. -/
def trueTrigPolyH (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : ℝ :=
  let α := trueAlpha o₁ o₂ f₂; let αt := trueTildeAlpha o₁ o₂ f₂
  let βt := trueTildeBeta o₁ o₂ f₂; let γ := trueGamma o₂ f₂
  let la := trueLambda o₁ o₂ f₂; let μ := trueMu o₁ o₂ f₂; let ν := trueNu o₁ o₂ f₂
  let η := trueEta o₁; let ξ := trueXi o₂ f₂; let e₁ := o₁.e; let p₁ := o₁.param
  βt ^ 4 * ξ ^ 2 * μ ^ 2 * (4 * η ^ 2 - 1) +
    2 * βt ^ 3 * ξ * μ * (la * γ + α * ν - 2 * η * (α * la + γ * ν)) +
    βt ^ 2 * (α ^ 2 - γ ^ 2) * (la ^ 2 - ν ^ 2 + μ ^ 2 * (4 * η ^ 2 - 1)) -
    2 * μ * βt * αt ^ 2 * ξ ^ 2 * (αt * (la * η - ν) - 3 * η * e₁ ^ 3 * p₁ * γ) +
    μ ^ 2 * αt ^ 2 * (γ * (1 - 2 * η * e₁) - η * αt * ξ) ^ 2 -
    2 * μ * βt * p₁ * e₁ * (1 - e₁ ^ 2) * η * γ ^ 2 * (3 * e₁ * αt * ξ - γ * (1 - e₁ ^ 2)) -
    (α ^ 2 - γ ^ 2) * (ν * αt + p₁ * e₁ ^ 2 * γ) ^ 2

theorem trueTrigPolyH_def (o₁ o₂ : ConicOrbit) (f₂ : ℝ) : trueTrigPolyH o₁ o₂ f₂ =
    trueTildeBeta o₁ o₂ f₂ ^ 4 * trueXi o₂ f₂ ^ 2 * trueMu o₁ o₂ f₂ ^ 2 *
        (4 * trueEta o₁ ^ 2 - 1) +
      2 * trueTildeBeta o₁ o₂ f₂ ^ 3 * trueXi o₂ f₂ * trueMu o₁ o₂ f₂ *
        (trueLambda o₁ o₂ f₂ * trueGamma o₂ f₂ + trueAlpha o₁ o₂ f₂ * trueNu o₁ o₂ f₂ -
          2 * trueEta o₁ * (trueAlpha o₁ o₂ f₂ * trueLambda o₁ o₂ f₂ +
            trueGamma o₂ f₂ * trueNu o₁ o₂ f₂)) +
      trueTildeBeta o₁ o₂ f₂ ^ 2 * (trueAlpha o₁ o₂ f₂ ^ 2 - trueGamma o₂ f₂ ^ 2) *
        (trueLambda o₁ o₂ f₂ ^ 2 - trueNu o₁ o₂ f₂ ^ 2 +
          trueMu o₁ o₂ f₂ ^ 2 * (4 * trueEta o₁ ^ 2 - 1)) -
      2 * trueMu o₁ o₂ f₂ * trueTildeBeta o₁ o₂ f₂ * trueTildeAlpha o₁ o₂ f₂ ^ 2 *
        trueXi o₂ f₂ ^ 2 * (trueTildeAlpha o₁ o₂ f₂ * (trueLambda o₁ o₂ f₂ * trueEta o₁ -
          trueNu o₁ o₂ f₂) - 3 * trueEta o₁ * o₁.e ^ 3 * o₁.param * trueGamma o₂ f₂) +
      trueMu o₁ o₂ f₂ ^ 2 * trueTildeAlpha o₁ o₂ f₂ ^ 2 *
        (trueGamma o₂ f₂ * (1 - 2 * trueEta o₁ * o₁.e) -
          trueEta o₁ * trueTildeAlpha o₁ o₂ f₂ * trueXi o₂ f₂) ^ 2 -
      2 * trueMu o₁ o₂ f₂ * trueTildeBeta o₁ o₂ f₂ * o₁.param * o₁.e * (1 - o₁.e ^ 2) *
        trueEta o₁ * trueGamma o₂ f₂ ^ 2 * (3 * o₁.e * trueTildeAlpha o₁ o₂ f₂ *
          trueXi o₂ f₂ - trueGamma o₂ f₂ * (1 - o₁.e ^ 2)) -
      (trueAlpha o₁ o₂ f₂ ^ 2 - trueGamma o₂ f₂ ^ 2) * (trueNu o₁ o₂ f₂ *
        trueTildeAlpha o₁ o₂ f₂ + o₁.param * o₁.e ^ 2 * trueGamma o₂ f₂) ^ 2 := by rfl

/-- Exact factorization `det sylvesterCurlyT = (1 + e₂ cos f₂)² * β² * h(f₂)`. -/
theorem det_sylvesterCurlyT_eq_factorized (o₁ o₂ : ConicOrbit) (f₂ : ℝ) :
    (sylvesterCurlyT (trueAlpha o₁ o₂ f₂) (trueBeta o₁ o₂ f₂) (trueGamma o₂ f₂)
        (trueKappa o₁ o₂ f₂) (trueLambda o₁ o₂ f₂) (trueMu o₁ o₂ f₂)
        (trueNu o₁ o₂ f₂)).det =
      (1 + o₂.e * Real.cos f₂) ^ 2 * trueBeta o₁ o₂ f₂ ^ 2 * trueTrigPolyH o₁ o₂ f₂ := by
  have hden := one_add_sq_ne_zero o₁.e
  have haux1 : trueLambda o₁ o₂ f₂ * trueGamma o₂ f₂ - trueAlpha o₁ o₂ f₂ * trueNu o₁ o₂ f₂ =
      -trueXi o₂ f₂ * (trueNu o₁ o₂ f₂ * trueTildeAlpha o₁ o₂ f₂ +
        o₁.param * o₁.e ^ 2 * trueGamma o₂ f₂) := by
    rw [trueAlpha_eq, trueLambda_eq, trueNu_eq]; ring
  have haux2 : trueAlpha o₁ o₂ f₂ * trueGamma o₂ f₂ -
      trueEta o₁ * (trueAlpha o₁ o₂ f₂ ^ 2 + trueGamma o₂ f₂ ^ 2) =
      trueXi o₂ f₂ * trueTildeAlpha o₁ o₂ f₂ * (trueGamma o₂ f₂ * (1 - 2 * trueEta o₁ * o₁.e) -
        trueXi o₂ f₂ * trueEta o₁ * trueTildeAlpha o₁ o₂ f₂) := by
    rw [trueAlpha_eq, trueEta_def]; field_simp [hden]; ring
  have hd4 : curlyTD4 (trueAlpha o₁ o₂ f₂) (trueBeta o₁ o₂ f₂) (trueGamma o₂ f₂) (trueEta o₁)
        (trueLambda o₁ o₂ f₂) (trueMu o₁ o₂ f₂) (trueNu o₁ o₂ f₂) =
      trueXi o₂ f₂ ^ 2 * trueBeta o₁ o₂ f₂ ^ 2 *
        (-2 * trueMu o₁ o₂ f₂ * trueTildeBeta o₁ o₂ f₂ * trueTildeAlpha o₁ o₂ f₂ ^ 2 *
            trueXi o₂ f₂ ^ 2 * (trueTildeAlpha o₁ o₂ f₂ * (trueLambda o₁ o₂ f₂ * trueEta o₁ -
              trueNu o₁ o₂ f₂) - 3 * trueEta o₁ * o₁.e ^ 3 * o₁.param * trueGamma o₂ f₂) -
          2 * trueMu o₁ o₂ f₂ * trueTildeBeta o₁ o₂ f₂ * o₁.param * o₁.e * (1 - o₁.e ^ 2) *
            trueEta o₁ * trueGamma o₂ f₂ ^ 2 * (3 * o₁.e * trueTildeAlpha o₁ o₂ f₂ *
              trueXi o₂ f₂ - trueGamma o₂ f₂ * (1 - o₁.e ^ 2))) := by
    rw [curlyTD4, trueBeta_eq, trueAlpha_eq, trueLambda_eq, trueNu_eq, trueEta_def]
    field_simp [hden]; ring
  rw [trueKappa_eq_mu_eta, det_sylvesterCurlyT_eq_sum_D, hd4, trueTrigPolyH_def,
    ← trueXi_def o₂ f₂, curlyTD1, curlyTD2, curlyTD3, curlyTD5, haux1, haux2, trueBeta_eq]; ring

/-- At any critical point `(f₁, f₂)` of system (15) with `1 + e₂ cos f₂ ≠ 0`, `h(f₂) = 0`,
covering both `β ≠ 0` and `β = 0`. -/
theorem trueTrigPolyH_eq_zero_of_trueCritPts {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hcrit : trueCritPts o₁ o₂ f₁ f₂) (hξ : 1 + o₂.e * Real.cos f₂ ≠ 0) :
    trueTrigPolyH o₁ o₂ f₂ = 0 := by
  by_cases hβ : trueBeta o₁ o₂ f₂ ≠ 0
  · have hcos := trueCritPts_imp_cosVeqs hcrit
    have hdet := det_sylvesterCurlyT_eq_zero_of_isRoot hcos.1 hcos.2
    rw [det_sylvesterCurlyT_eq_factorized] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero (pow_ne_zero 2 hξ) (pow_ne_zero 2 hβ))
  · push Not at hβ
    have hβt : trueTildeBeta o₁ o₂ f₂ = 0 := by
      have hp := trueBeta_eq o₁ o₂ f₂; rw [hβ, trueXi_def] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left hξ
    rw [trueCritPts_iff] at hcrit
    have h1 : trueAlpha o₁ o₂ f₂ * Real.cos f₁ + trueGamma o₂ f₂ = 0 := by
      linear_combination hcrit.1 - Real.sin f₁ * hβ
    let α := trueAlpha o₁ o₂ f₂; let αt := trueTildeAlpha o₁ o₂ f₂
    let γ := trueGamma o₂ f₂; let κ := trueKappa o₁ o₂ f₂; let la := trueLambda o₁ o₂ f₂
    let μ := trueMu o₁ o₂ f₂; let ν := trueNu o₁ o₂ f₂
    let η := trueEta o₁; let ξ := trueXi o₂ f₂
    let A := μ * αt * (γ * (1 - 2 * η * o₁.e) - η * αt * ξ)
    let B := α * (ν * αt + o₁.param * o₁.e ^ 2 * γ) * Real.sin f₁
    have hden := one_add_sq_ne_zero o₁.e
    have hid : α ^ 2 * (κ * Real.cos f₁ ^ 2 + la * Real.sin f₁ * Real.cos f₁ + μ * Real.cos f₁ +
          ν * Real.sin f₁ + κ) - (κ * (α * Real.cos f₁ - γ) + α * μ + α * la * Real.sin f₁) *
          (α * Real.cos f₁ + γ) = ξ * (-A + B) := by
      dsimp only [α, αt, γ, κ, la, μ, ν, η, ξ, A, B]
      rw [trueKappa_eq_mu_eta, trueAlpha_eq, trueLambda_eq, trueNu_eq, trueEta_def]
      field_simp [hden]; ring
    have hcomb : ξ * (-A + B) = 0 := by rw [← hid, h1, hcrit.2]; ring
    have hlin : A = B := by
      have hz := (mul_eq_zero.mp hcomb).resolve_left (by simpa [ξ, trueXi_def] using hξ)
      linarith
    have hsq : Real.cos f₁ ^ 2 + Real.sin f₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq f₁
    rw [trueTrigPolyH_def, hβt]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      add_zero, sub_zero, zero_add]
    linear_combination (A + B) * hlin +
      (ν * αt + o₁.param * o₁.e ^ 2 * γ) ^ 2 * (α ^ 2 * hsq - (α * Real.cos f₁ - γ) * h1)

/-! ### Bivariate Polynomial Form `h_j(x)`, Degree Bounds, and Univariate Resultant `v(x)` -/

private def bivarC (r : ℝ) : (ℝ[X])[X] := Polynomial.C (Polynomial.C r)
private def bivarX : (ℝ[X])[X] := Polynomial.C Polynomial.X
private def bivarY : (ℝ[X])[X] := Polynomial.X
private def evalXY (x y : ℝ) : (ℝ[X])[X] →+* ℝ :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))
private def HasBivarDeg (P : (ℝ[X])[X]) (dt dy : ℕ) : Prop :=
  (∀ j, P.coeff j ≠ 0 → (P.coeff j).natDegree + j ≤ dt) ∧ P.natDegree ≤ dy

private lemma bC (r : ℝ) : HasBivarDeg (bivarC r) 0 0 :=
  ⟨fun j hj ↦ by by_cases h : j = 0 <;> simp_all [bivarC, Polynomial.coeff_C], by simp [bivarC]⟩
private lemma bX : HasBivarDeg bivarX 1 0 :=
  ⟨fun j hj ↦ by by_cases h : j = 0 <;> simp_all [bivarX, Polynomial.coeff_C], by simp [bivarX]⟩
private lemma bY : HasBivarDeg bivarY 1 1 :=
  ⟨fun j hj ↦ by by_cases h : j = 1 <;> simp_all [bivarY, Polynomial.coeff_X], by simp [bivarY]⟩
private lemma bLe {P : (ℝ[X])[X]} {dt₁ dt₂ dy₁ dy₂ : ℕ}
    (hP : HasBivarDeg P dt₁ dy₁) (ht : dt₁ ≤ dt₂) (hy : dy₁ ≤ dy₂) : HasBivarDeg P dt₂ dy₂ :=
  ⟨fun j hj ↦ (hP.1 j hj).trans ht, hP.2.trans hy⟩
private lemma bAdd {P Q : (ℝ[X])[X]} {dt₁ dt₂ dy₁ dy₂ : ℕ}
    (hP : HasBivarDeg P dt₁ dy₁) (hQ : HasBivarDeg Q dt₂ dy₂) :
    HasBivarDeg (P + Q) (max dt₁ dt₂) (max dy₁ dy₂) := by
  refine ⟨fun j hj ↦ ?_, (Polynomial.natDegree_add_le _ _).trans
    (max_le (hP.2.trans (le_max_left _ _)) (hQ.2.trans (le_max_right _ _)))⟩
  rw [Polynomial.coeff_add] at hj ⊢
  by_cases hp0 : P.coeff j = 0
  · rw [hp0, zero_add] at hj ⊢; exact (hQ.1 j hj).trans (le_max_right _ _)
  by_cases hq0 : Q.coeff j = 0
  · rw [hq0, add_zero] at hj ⊢; exact (hP.1 j hj).trans (le_max_left _ _)
  have := Polynomial.natDegree_add_le (P.coeff j) (Q.coeff j)
  have := hP.1 j hp0; have := hQ.1 j hq0; omega
private lemma bSub {P Q : (ℝ[X])[X]} {dt₁ dt₂ dy₁ dy₂ : ℕ}
    (hP : HasBivarDeg P dt₁ dy₁) (hQ : HasBivarDeg Q dt₂ dy₂) :
    HasBivarDeg (P - Q) (max dt₁ dt₂) (max dy₁ dy₂) := by
  rw [sub_eq_add_neg]; exact bAdd hP ⟨fun j hj ↦ by
    rw [Polynomial.coeff_neg, neg_ne_zero] at hj; simpa using hQ.1 j hj, by simpa using hQ.2⟩
private lemma bMul {P Q : (ℝ[X])[X]} {dt₁ dt₂ dy₁ dy₂ : ℕ}
    (hP : HasBivarDeg P dt₁ dy₁) (hQ : HasBivarDeg Q dt₂ dy₂) :
    HasBivarDeg (P * Q) (dt₁ + dt₂) (dy₁ + dy₂) := by
  refine ⟨fun j hj ↦ ?_, Polynomial.natDegree_mul_le.trans (add_le_add hP.2 hQ.2)⟩
  rw [Polynomial.coeff_mul] at hj ⊢
  obtain ⟨a, ha, ha0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have ha' := Finset.mem_antidiagonal.mp ha
  have hp0 : P.coeff a.1 ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hq0 : Q.coeff a.2 ≠ 0 := fun h ↦ ha0 (by simp [h])
  have h1 := hP.1 a.1 hp0; have h2 := hQ.1 a.2 hq0
  have hs : (∑ a ∈ Finset.antidiagonal j, P.coeff a.1 * Q.coeff a.2).natDegree ≤
      dt₁ + dt₂ - j := Polynomial.natDegree_sum_le_of_forall_le _ _ fun b hb ↦ by
    have hb' := Finset.mem_antidiagonal.mp hb
    by_cases hp : P.coeff b.1 = 0; · simp [hp]
    by_cases hq : Q.coeff b.2 = 0; · simp [hq]
    have := hP.1 b.1 hp; have := hQ.1 b.2 hq; exact Polynomial.natDegree_mul_le.trans (by omega)
  omega
private lemma bPow {P : (ℝ[X])[X]} {dt dy : ℕ} (hP : HasBivarDeg P dt dy) :
    ∀ k : ℕ, HasBivarDeg (P ^ k) (k * dt) (k * dy)
  | 0 => ⟨fun j hj ↦ by
      rcases eq_or_ne j 0 with rfl | h; · simp
      · exfalso; exact hj (by simp [Polynomial.coeff_one, h]), by simp⟩
  | k + 1 => by rw [pow_succ, Nat.add_one_mul, Nat.add_one_mul]; exact bMul (bPow hP k) hP
private lemma bCM (r : ℝ) {P : (ℝ[X])[X]} {dt dy : ℕ} (h : HasBivarDeg P dt dy) :
    HasBivarDeg (bivarC r * P) dt dy := by simpa using bMul (bC r) h
private lemma bMC (r : ℝ) {P : (ℝ[X])[X]} {dt dy : ℕ} (h : HasBivarDeg P dt dy) :
    HasBivarDeg (P * bivarC r) dt dy := by simpa using bMul h (bC r)

private def bXi (o₂ : ConicOrbit) : (ℝ[X])[X] := bivarC 1 + bivarC o₂.e * bivarX
private def bTAlpha (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] := bivarC o₁.param *
  (bivarC (o₁.coeffK o₂) * bivarY - bivarC (o₁.coeffM o₂) * (bivarC o₂.e + bivarX))
private def bTBeta (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] := bivarC o₁.param *
  (bivarC (o₁.coeffL o₂) * bivarY - bivarC (o₁.coeffN o₂) * (bivarC o₂.e + bivarX))
private def bGamma (o₂ : ConicOrbit) : (ℝ[X])[X] := bivarC (o₂.param * o₂.e) * bivarY
private def bAlpha (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] :=
  bXi o₂ * bTAlpha o₁ o₂ + bivarC o₁.e * bGamma o₂
private def bTLambda (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] :=
  bivarC o₂.param * (bivarC (o₁.coeffK o₂) * bivarX + bivarC (o₁.coeffM o₂) * bivarY)
private def bLambda (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] := bivarC o₁.e * bTLambda o₁ o₂
private def bMu (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] := bivarC (-o₂.param * (1 + o₁.e ^ 2)) *
  (bivarC (o₁.coeffL o₂) * bivarX + bivarC (o₁.coeffN o₂) * bivarY)
private def bNu (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] :=
  bivarC (o₁.param * o₁.e) * bXi o₂ + bTLambda o₁ o₂

/-- Bivariate polynomial `\mathfrak{h}(x, y) ∈ (ℝ[x])[y]` representing `h(f₂)` with
`x = cos f₂` and `y = sin f₂`. -/
def trueBivarHPoly (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] :=
  let α := bAlpha o₁ o₂; let αt := bTAlpha o₁ o₂; let βt := bTBeta o₁ o₂; let γ := bGamma o₂
  let la := bLambda o₁ o₂; let μ := bMu o₁ o₂; let ν := bNu o₁ o₂
  let η := bivarC (trueEta o₁); let ξ := bXi o₂; let e₁ := bivarC o₁.e; let p₁ := bivarC o₁.param
  βt ^ 4 * ξ ^ 2 * μ ^ 2 * (bivarC 4 * η ^ 2 - bivarC 1) +
    bivarC 2 * βt ^ 3 * ξ * μ * (la * γ + α * ν - bivarC 2 * η * (α * la + γ * ν)) +
    βt ^ 2 * (α ^ 2 - γ ^ 2) * (la ^ 2 - ν ^ 2 + μ ^ 2 * (bivarC 4 * η ^ 2 - bivarC 1)) -
    bivarC 2 * μ * βt * αt ^ 2 * ξ ^ 2 * (αt * (la * η - ν) - bivarC 3 * η * e₁ ^ 3 * p₁ * γ) +
    μ ^ 2 * αt ^ 2 * (γ * (bivarC 1 - bivarC 2 * η * e₁) - η * αt * ξ) ^ 2 -
    bivarC 2 * μ * βt * p₁ * e₁ * (bivarC 1 - e₁ ^ 2) * η * γ ^ 2 *
      (bivarC 3 * e₁ * αt * ξ - γ * (bivarC 1 - e₁ ^ 2)) -
    (α ^ 2 - γ ^ 2) * (ν * αt + p₁ * e₁ ^ 2 * γ) ^ 2

/-- Bivariate polynomial representing `det sylvesterCurlyT / β² = ξ² * \mathfrak{h}(x, y)`. -/
def trueDOverBetaSqPoly (o₁ o₂ : ConicOrbit) : (ℝ[X])[X] := bXi o₂ ^ 2 * trueBivarHPoly o₁ o₂

/-- Coefficient `h₀(x)` of `y⁰` in `\mathfrak{h}(x, y)`. -/
def trueBivarHCoeff0 (o₁ o₂ : ConicOrbit) : ℝ[X] := (trueBivarHPoly o₁ o₂).coeff 0
/-- Coefficient `h₁(x)` of `y¹` in `\mathfrak{h}(x, y)`. -/
def trueBivarHCoeff1 (o₁ o₂ : ConicOrbit) : ℝ[X] := (trueBivarHPoly o₁ o₂).coeff 1
/-- Coefficient `h₂(x)` of `y²` in `\mathfrak{h}(x, y)`. -/
def trueBivarHCoeff2 (o₁ o₂ : ConicOrbit) : ℝ[X] := (trueBivarHPoly o₁ o₂).coeff 2
/-- Coefficient `h₃(x)` of `y³` in `\mathfrak{h}(x, y)`. -/
def trueBivarHCoeff3 (o₁ o₂ : ConicOrbit) : ℝ[X] := (trueBivarHPoly o₁ o₂).coeff 3
/-- Coefficient `h₄(x)` of `y⁴` in `\mathfrak{h}(x, y)`. -/
def trueBivarHCoeff4 (o₁ o₂ : ConicOrbit) : ℝ[X] := (trueBivarHPoly o₁ o₂).coeff 4
/-- Coefficient `h₅(x)` of `y⁵` in `\mathfrak{h}(x, y)`. -/
def trueBivarHCoeff5 (o₁ o₂ : ConicOrbit) : ℝ[X] := (trueBivarHPoly o₁ o₂).coeff 5
/-- Coefficient `h₆(x)` of `y⁶` in `\mathfrak{h}(x, y)`. -/
def trueBivarHCoeff6 (o₁ o₂ : ConicOrbit) : ℝ[X] := (trueBivarHPoly o₁ o₂).coeff 6

private lemma deg_bXi (o₂ : ConicOrbit) : HasBivarDeg (bXi o₂) 1 0 :=
  bLe (bAdd (bC 1) (bCM _ bX)) (by norm_num) (by norm_num)
private lemma deg_bSubLin (p a b e : ℝ) :
    HasBivarDeg (bivarC p * (bivarC a * bivarY - bivarC b * (bivarC e + bivarX))) 1 1 :=
  bCM p (bLe (bSub (bCM a bY) (bCM b (bAdd (bC e) bX))) (by norm_num) (by norm_num))
private lemma deg_bAddLin (p a b : ℝ) :
    HasBivarDeg (bivarC p * (bivarC a * bivarX + bivarC b * bivarY)) 1 1 :=
  bCM p (bLe (bAdd (bCM a bX) (bCM b bY)) (by norm_num) (by norm_num))

private lemma deg_trueBivarHPoly (o₁ o₂ : ConicOrbit) :
    HasBivarDeg (trueBivarHPoly o₁ o₂) 8 6 := by
  have hxi := deg_bXi o₂; have hga : HasBivarDeg (bGamma o₂) 1 1 := bCM _ bY
  have hat : HasBivarDeg (bTAlpha o₁ o₂) 1 1 := deg_bSubLin _ _ _ _
  have hbt : HasBivarDeg (bTBeta o₁ o₂) 1 1 := deg_bSubLin _ _ _ _
  have hal : HasBivarDeg (bAlpha o₁ o₂) 2 1 :=
    bLe (bAdd (bMul hxi hat) (bCM _ hga)) (by norm_num) (by norm_num)
  have htl : HasBivarDeg (bTLambda o₁ o₂) 1 1 := deg_bAddLin _ _ _
  have hla : HasBivarDeg (bLambda o₁ o₂) 1 1 := bCM _ htl
  have hmu : HasBivarDeg (bMu o₁ o₂) 1 1 := deg_bAddLin _ _ _
  have hnu : HasBivarDeg (bNu o₁ o₂) 1 1 := bLe (bAdd (bCM _ hxi) htl) (by norm_num) (by norm_num)
  let η := trueEta o₁; let e₁ := o₁.e; let p₁ := o₁.param
  have hη := bSub (bCM 4 (bPow (bC η) 2)) (bC 1)
  have h1e := bSub (bC 1) (bPow (bC e₁) 2)
  have ht1 := bMul (bMul (bMul (bPow hbt 4) (bPow hxi 2)) (bPow hmu 2)) hη
  have ht2 := bMul (bMul (bMul (bCM 2 (bPow hbt 3)) hxi) hmu)
    (bSub (bAdd (bMul hla hga) (bMul hal hnu))
      (bMul (bCM 2 (bC η)) (bAdd (bMul hal hla) (bMul hga hnu))))
  have ht3 := bMul (bMul (bPow hbt 2) (bSub (bPow hal 2) (bPow hga 2)))
    (bAdd (bSub (bPow hla 2) (bPow hnu 2)) (bMul (bPow hmu 2) hη))
  have ht4 := bMul (bMul (bMul (bMul (bCM 2 hmu) hbt) (bPow hat 2)) (bPow hxi 2))
    (bSub (bMul hat (bSub (bMC η hla) hnu))
      (bMul (bMC p₁ (bMul (bCM 3 (bC η)) (bPow (bC e₁) 3))) hga))
  have ht5 := bMul (bMul (bPow hmu 2) (bPow hat 2)) (bPow (bSub
    (bMul hga (bSub (bC 1) (bMC e₁ (bCM 2 (bC η))))) (bMul (bCM η hat) hxi)) 2)
  have ht6 := bMul (bMul (bMC η (bMul (bMC e₁ (bMC p₁ (bMul (bCM 2 hmu) hbt))) h1e)) (bPow hga 2))
    (bSub (bMul (bMul (bCM 3 (bC e₁)) hat) hxi) (bMul hga h1e))
  have ht7 := bMul (bSub (bPow hal 2) (bPow hga 2))
    (bPow (bAdd (bMul hnu hat) (bMul (bMul (bC p₁) (bPow (bC e₁) 2)) hga)) 2)
  exact bLe (bSub (bSub (bAdd (bSub (bAdd (bAdd ht1 ht2) ht3) ht4) ht5) ht6) ht7)
    (by norm_num) (by norm_num)

/-- Remark (Appendix B): `\mathfrak{h}` has total degree at most 8 in `(cos f₂, sin f₂)`. -/
theorem trueBivarHPoly_totDeg (o₁ o₂ : ConicOrbit) : ∀ j,
    (trueBivarHPoly o₁ o₂).coeff j ≠ 0 → ((trueBivarHPoly o₁ o₂).coeff j).natDegree + j ≤ 8 :=
  (deg_trueBivarHPoly o₁ o₂).1

/-- Remark (Appendix B): `(D / β²)` has total degree at most 10 in `(cos f₂, sin f₂)`. -/
theorem trueDOverBetaSqPoly_totDeg (o₁ o₂ : ConicOrbit) :
    ∀ j, (trueDOverBetaSqPoly o₁ o₂).coeff j ≠ 0 →
      ((trueDOverBetaSqPoly o₁ o₂).coeff j).natDegree + j ≤ 10 :=
  (bMul (bPow (deg_bXi o₂) 2) (deg_trueBivarHPoly o₁ o₂)).1

private lemma natDegree_coeff_trueBivarHPoly_le (o₁ o₂ : ConicOrbit) (j : ℕ) :
    ((trueBivarHPoly o₁ o₂).coeff j).natDegree ≤ 8 - j := by
  by_cases hj : (trueBivarHPoly o₁ o₂).coeff j = 0; · simp [hj]
  · have := trueBivarHPoly_totDeg o₁ o₂ j hj; omega

theorem natDegree_trueBivarHCoeff0_le (o₁ o₂ : ConicOrbit) :
    (trueBivarHCoeff0 o₁ o₂).natDegree ≤ 8 := natDegree_coeff_trueBivarHPoly_le o₁ o₂ 0
theorem natDegree_trueBivarHCoeff1_le (o₁ o₂ : ConicOrbit) :
    (trueBivarHCoeff1 o₁ o₂).natDegree ≤ 7 := natDegree_coeff_trueBivarHPoly_le o₁ o₂ 1
theorem natDegree_trueBivarHCoeff2_le (o₁ o₂ : ConicOrbit) :
    (trueBivarHCoeff2 o₁ o₂).natDegree ≤ 6 := natDegree_coeff_trueBivarHPoly_le o₁ o₂ 2
theorem natDegree_trueBivarHCoeff3_le (o₁ o₂ : ConicOrbit) :
    (trueBivarHCoeff3 o₁ o₂).natDegree ≤ 5 := natDegree_coeff_trueBivarHPoly_le o₁ o₂ 3
theorem natDegree_trueBivarHCoeff4_le (o₁ o₂ : ConicOrbit) :
    (trueBivarHCoeff4 o₁ o₂).natDegree ≤ 4 := natDegree_coeff_trueBivarHPoly_le o₁ o₂ 4
theorem natDegree_trueBivarHCoeff5_le (o₁ o₂ : ConicOrbit) :
    (trueBivarHCoeff5 o₁ o₂).natDegree ≤ 3 := natDegree_coeff_trueBivarHPoly_le o₁ o₂ 5
theorem natDegree_trueBivarHCoeff6_le (o₁ o₂ : ConicOrbit) :
    (trueBivarHCoeff6 o₁ o₂).natDegree ≤ 2 := natDegree_coeff_trueBivarHPoly_le o₁ o₂ 6

/-- Bivariate expansion `∑_{j=0}^6 h_j(\cos f₂) \sin^j f₂ = h(f₂)`. -/
theorem sum_trueBivarHCoeff_eval (o₁ o₂ : ConicOrbit) (f₂ : ℝ) :
    (trueBivarHCoeff0 o₁ o₂).eval (Real.cos f₂) +
      (trueBivarHCoeff1 o₁ o₂).eval (Real.cos f₂) * Real.sin f₂ +
      (trueBivarHCoeff2 o₁ o₂).eval (Real.cos f₂) * Real.sin f₂ ^ 2 +
      (trueBivarHCoeff3 o₁ o₂).eval (Real.cos f₂) * Real.sin f₂ ^ 3 +
      (trueBivarHCoeff4 o₁ o₂).eval (Real.cos f₂) * Real.sin f₂ ^ 4 +
      (trueBivarHCoeff5 o₁ o₂).eval (Real.cos f₂) * Real.sin f₂ ^ 5 +
      (trueBivarHCoeff6 o₁ o₂).eval (Real.cos f₂) * Real.sin f₂ ^ 6 =
      trueTrigPolyH o₁ o₂ f₂ := by
  let x := Real.cos f₂; let y := Real.sin f₂
  have hsum : trueBivarHPoly o₁ o₂ = ∑ j ∈ Finset.range 7,
      Polynomial.C ((trueBivarHPoly o₁ o₂).coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (deg_trueBivarHPoly o₁ o₂).2)
  have hev1 : evalXY x y (trueBivarHPoly o₁ o₂) =
      ∑ j ∈ Finset.range 7, ((trueBivarHPoly o₁ o₂).coeff j).eval x * y ^ j := by
    conv_lhs => rw [hsum]
    simp only [map_sum, map_mul, map_pow, evalXY, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.coe_evalRingHom, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_C,
      Polynomial.eval_X]
  have hevC : ∀ r : ℝ, evalXY x y (bivarC r) = r := fun r ↦ by simp [evalXY, bivarC]
  have hevX : evalXY x y bivarX = x := by simp [evalXY, bivarX]
  have hevY : evalXY x y bivarY = y := by simp [evalXY, bivarY]
  have hxi : evalXY x y (bXi o₂) = trueXi o₂ f₂ := by simp [bXi, hevC, hevX, trueXi_def, x]
  have hat : evalXY x y (bTAlpha o₁ o₂) = trueTildeAlpha o₁ o₂ f₂ := by
    simp [bTAlpha, hevC, hevX, hevY, trueTildeAlpha_def, x, y]
  have hbt : evalXY x y (bTBeta o₁ o₂) = trueTildeBeta o₁ o₂ f₂ := by
    simp [bTBeta, hevC, hevX, hevY, trueTildeBeta_def, x, y]
  have hga : evalXY x y (bGamma o₂) = trueGamma o₂ f₂ := by
    simp [bGamma, hevC, hevY, trueGamma_def, y]
  have hal : evalXY x y (bAlpha o₁ o₂) = trueAlpha o₁ o₂ f₂ := by
    simp [bAlpha, hevC, hxi, hat, hga, ← trueAlpha_eq]
  have htl : evalXY x y (bTLambda o₁ o₂) = trueTildeLambda o₁ o₂ f₂ := by
    simp [bTLambda, hevC, hevX, hevY, trueTildeLambda_def, x, y]
  have hla : evalXY x y (bLambda o₁ o₂) = trueLambda o₁ o₂ f₂ := by
    simp [bLambda, hevC, htl, ← trueLambda_eq]
  have hmu : evalXY x y (bMu o₁ o₂) = trueMu o₁ o₂ f₂ := by
    simp [bMu, hevC, hevX, hevY, trueMu_def, x, y]
  have hnu : evalXY x y (bNu o₁ o₂) = trueNu o₁ o₂ f₂ := by
    simp [bNu, hevC, hxi, htl, ← trueNu_eq]
  have hev2 : evalXY x y (trueBivarHPoly o₁ o₂) = trueTrigPolyH o₁ o₂ f₂ := by
    simp only [trueBivarHPoly, map_add, map_sub, map_mul, map_pow,
      hevC, hxi, hat, hbt, hga, hal, hla, hmu, hnu]; rw [trueTrigPolyH_def]
  rw [← hev2, hev1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one]; rfl

/-- Polynomial `\mathfrak{a}(x)` (`\eqref{htilde}`) of degree at most 7. -/
def trueRedA (o₁ o₂ : ConicOrbit) : ℝ[X] :=
  let h₁ := trueBivarHCoeff1 o₁ o₂; let h₃ := trueBivarHCoeff3 o₁ o₂
  let h₅ := trueBivarHCoeff5 o₁ o₂
  (h₁ + h₃ + h₅) + X ^ 2 * (-h₃ - 2 * h₅) + X ^ 4 * h₅
/-- Polynomial `\mathfrak{b}(x)` (`\eqref{htilde}`) of degree at most 8. -/
def trueRedB (o₁ o₂ : ConicOrbit) : ℝ[X] :=
  let h₀ := trueBivarHCoeff0 o₁ o₂; let h₂ := trueBivarHCoeff2 o₁ o₂
  let h₄ := trueBivarHCoeff4 o₁ o₂; let h₆ := trueBivarHCoeff6 o₁ o₂
  (h₀ + h₂ + h₄ + h₆) + X ^ 2 * (-h₂ - 2 * h₄ - 3 * h₆) + X ^ 4 * (h₄ + 3 * h₆) + X ^ 6 * (-h₆)

theorem trueRedA_eq (o₁ o₂ : ConicOrbit) : trueRedA o₁ o₂ = trueBivarHCoeff1 o₁ o₂ +
    (1 - X ^ 2) * trueBivarHCoeff3 o₁ o₂ + (1 - X ^ 2) ^ 2 * trueBivarHCoeff5 o₁ o₂ := by
  rw [trueRedA]; ring
theorem trueRedB_eq (o₁ o₂ : ConicOrbit) : trueRedB o₁ o₂ = trueBivarHCoeff0 o₁ o₂ +
    (1 - X ^ 2) * trueBivarHCoeff2 o₁ o₂ + (1 - X ^ 2) ^ 2 * trueBivarHCoeff4 o₁ o₂ +
    (1 - X ^ 2) ^ 3 * trueBivarHCoeff6 o₁ o₂ := by rw [trueRedB]; ring

private lemma natDegree_one_sub_X_sq_pow_mul_le (k : ℕ) {p : ℝ[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : (((1 : ℝ[X]) - X ^ 2) ^ k * p).natDegree ≤ 2 * k + d := by
  have hx : ((1 : ℝ[X]) - X ^ 2).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact natDegree_mul_le.trans (add_le_add (natDegree_pow_le.trans
    ((Nat.mul_le_mul_left k hx).trans (by omega))) hp)

theorem natDegree_trueRedA_le (o₁ o₂ : ConicOrbit) : (trueRedA o₁ o₂).natDegree ≤ 7 := by
  rw [trueRedA_eq]
  have := natDegree_trueBivarHCoeff1_le o₁ o₂
  have h3 := natDegree_one_sub_X_sq_pow_mul_le 1 (natDegree_trueBivarHCoeff3_le o₁ o₂)
  have := natDegree_one_sub_X_sq_pow_mul_le 2 (natDegree_trueBivarHCoeff5_le o₁ o₂)
  simp only [pow_one] at h3
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by omega) (by omega))) (by omega))
theorem natDegree_trueRedB_le (o₁ o₂ : ConicOrbit) : (trueRedB o₁ o₂).natDegree ≤ 8 := by
  rw [trueRedB_eq]
  have := natDegree_trueBivarHCoeff0_le o₁ o₂
  have h2 := natDegree_one_sub_X_sq_pow_mul_le 1 (natDegree_trueBivarHCoeff2_le o₁ o₂)
  have := natDegree_one_sub_X_sq_pow_mul_le 2 (natDegree_trueBivarHCoeff4_le o₁ o₂)
  have := natDegree_one_sub_X_sq_pow_mul_le 3 (natDegree_trueBivarHCoeff6_le o₁ o₂)
  simp only [pow_one] at h2
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))) (by omega))

/-- Univariate resultant `\mathfrak{v}(x) = \mathfrak{a}(x)² (x² - 1) + \mathfrak{b}(x)²` of
degree at most 16. -/
def trueUnivPolyV (o₁ o₂ : ConicOrbit) : ℝ[X] :=
  trueRedA o₁ o₂ ^ 2 * (X ^ 2 - 1) + trueRedB o₁ o₂ ^ 2
theorem trueUnivPolyV_def (o₁ o₂ : ConicOrbit) :
    trueUnivPolyV o₁ o₂ = trueRedA o₁ o₂ ^ 2 * (X ^ 2 - 1) + trueRedB o₁ o₂ ^ 2 := by rfl

theorem natDegree_trueUnivPolyV_le (o₁ o₂ : ConicOrbit) :
    (trueUnivPolyV o₁ o₂).natDegree ≤ 16 := by
  rw [trueUnivPolyV_def]
  have ha := natDegree_trueRedA_le o₁ o₂; have hb := natDegree_trueRedB_le o₁ o₂
  have hx2 : (X ^ 2 - (1 : ℝ[X])).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add (natDegree_pow_le.trans (by omega)) hx2))
    (natDegree_pow_le.trans (by omega)))

/-- At any critical point `(f₁, f₂)` of system (15) with `1 + e₂ cos f₂ ≠ 0`,
`(trueUnivPolyV o₁ o₂).IsRoot (cos f₂)`. -/
theorem isRoot_trueUnivPolyV_of_trueCritPts {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hcrit : trueCritPts o₁ o₂ f₁ f₂) (hξ : 1 + o₂.e * Real.cos f₂ ≠ 0) :
    (trueUnivPolyV o₁ o₂).IsRoot (Real.cos f₂) := by
  have hh := trueTrigPolyH_eq_zero_of_trueCritPts hcrit hξ
  rw [← sum_trueBivarHCoeff_eval] at hh
  have hsq : Real.cos f₂ ^ 2 + Real.sin f₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq f₂
  let x := Real.cos f₂; let y := Real.sin f₂
  let e0 := (trueBivarHCoeff0 o₁ o₂).eval x; let e1 := (trueBivarHCoeff1 o₁ o₂).eval x
  let e2 := (trueBivarHCoeff2 o₁ o₂).eval x; let e3 := (trueBivarHCoeff3 o₁ o₂).eval x
  let e4 := (trueBivarHCoeff4 o₁ o₂).eval x; let e5 := (trueBivarHCoeff5 o₁ o₂).eval x
  let e6 := (trueBivarHCoeff6 o₁ o₂).eval x
  have hlin : (trueRedA o₁ o₂).eval x * y + (trueRedB o₁ o₂).eval x = 0 := by
    rw [trueRedA_eq, trueRedB_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    change (e1 + (1 - x ^ 2) * e3 + (1 - x ^ 2) ^ 2 * e5) * y +
      (e0 + (1 - x ^ 2) * e2 + (1 - x ^ 2) ^ 2 * e4 + (1 - x ^ 2) ^ 3 * e6) = 0
    linear_combination hh - (e2 + e3 * y + e4 * (1 - x ^ 2 + y ^ 2) +
      e5 * y * (1 - x ^ 2 + y ^ 2) + e6 * ((1 - x ^ 2) ^ 2 + (1 - x ^ 2) * y ^ 2 + y ^ 4)) * hsq
  rw [Polynomial.IsRoot, trueUnivPolyV_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination (-(trueRedA o₁ o₂).eval x * y + (trueRedB o₁ o₂).eval x) * hlin +
    (trueRedA o₁ o₂).eval x ^ 2 * hsq

/-- Corollary for `trueDistSq`: at any critical point with nonzero parameters and
nonvanishing radial denominators, `(trueUnivPolyV o₁ o₂).IsRoot (cos f₂)`. -/
theorem isRoot_trueUnivPolyV_of_deriv_eq_zero {o₁ o₂ : ConicOrbit} {f₁ f₂ : ℝ}
    (hp₁ : o₁.param ≠ 0) (hp₂ : o₂.param ≠ 0)
    (hf₁ : 1 + o₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + o₂.e * Real.cos f₂ ≠ 0)
    (hd₁ : deriv (fun x ↦ trueDistSq o₁ o₂ x f₂) f₁ = 0)
    (hd₂ : deriv (fun x ↦ trueDistSq o₁ o₂ f₁ x) f₂ = 0) :
    (trueUnivPolyV o₁ o₂).IsRoot (Real.cos f₂) :=
  isRoot_trueUnivPolyV_of_trueCritPts
    ((deriv_trueDistSq_eq_zero_iff_trueCritPts hp₁ hp₂ hf₁ hf₂).mp ⟨hd₁, hd₂⟩) hf₂

/-! ### Section 5.1: Angular Shifts for True Anomalies (eq. 21) -/

/-- Shifted coefficient `A = α cos s₁ + β sin s₁` in eq. (21). -/
def trueShiftA (o₁ o₂ : ConicOrbit) (f₂ s₁ : ℝ) : ℝ :=
  trueAlpha o₁ o₂ f₂ * Real.cos s₁ + trueBeta o₁ o₂ f₂ * Real.sin s₁
/-- Shifted coefficient `B = β cos s₁ - α sin s₁` in eq. (21). -/
def trueShiftB (o₁ o₂ : ConicOrbit) (f₂ s₁ : ℝ) : ℝ :=
  trueBeta o₁ o₂ f₂ * Real.cos s₁ - trueAlpha o₁ o₂ f₂ * Real.sin s₁
/-- Shifted coefficient `C = γ` in eq. (21). -/
def trueShiftC (o₂ : ConicOrbit) (f₂ : ℝ) : ℝ := trueGamma o₂ f₂
/-- Shifted coefficient `D = κ cos² s₁ - κ sin² s₁ + 2 λ sin s₁ cos s₁` in eq. (21). -/
def trueShiftD (o₁ o₂ : ConicOrbit) (f₂ s₁ : ℝ) : ℝ :=
  trueKappa o₁ o₂ f₂ * Real.cos s₁ ^ 2 - trueKappa o₁ o₂ f₂ * Real.sin s₁ ^ 2 +
    2 * trueLambda o₁ o₂ f₂ * Real.sin s₁ * Real.cos s₁
/-- Shifted coefficient `E = λ cos² s₁ - λ sin² s₁ - 2 κ sin s₁ cos s₁` in eq. (21). -/
def trueShiftE (o₁ o₂ : ConicOrbit) (f₂ s₁ : ℝ) : ℝ :=
  trueLambda o₁ o₂ f₂ * Real.cos s₁ ^ 2 - trueLambda o₁ o₂ f₂ * Real.sin s₁ ^ 2 -
    2 * trueKappa o₁ o₂ f₂ * Real.sin s₁ * Real.cos s₁
/-- Shifted coefficient `F = μ cos s₁ + ν sin s₁` in eq. (21). -/
def trueShiftF (o₁ o₂ : ConicOrbit) (f₂ s₁ : ℝ) : ℝ :=
  trueMu o₁ o₂ f₂ * Real.cos s₁ + trueNu o₁ o₂ f₂ * Real.sin s₁
/-- Shifted coefficient `G = ν cos s₁ - μ sin s₁` in eq. (21). -/
def trueShiftG (o₁ o₂ : ConicOrbit) (f₂ s₁ : ℝ) : ℝ :=
  trueNu o₁ o₂ f₂ * Real.cos s₁ - trueMu o₁ o₂ f₂ * Real.sin s₁
/-- Shifted coefficient `H = κ sin² s₁ - λ sin s₁ cos s₁ + κ` in eq. (21). -/
def trueShiftH (o₁ o₂ : ConicOrbit) (f₂ s₁ : ℝ) : ℝ :=
  trueKappa o₁ o₂ f₂ * Real.sin s₁ ^ 2 -
    trueLambda o₁ o₂ f₂ * Real.sin s₁ * Real.cos s₁ + trueKappa o₁ o₂ f₂

/-- Angularly shifted critical-point system (21) in `v₁ = f₁ - s₁`. -/
def trueShiftedCritPts (o₁ o₂ : ConicOrbit) (f₁ f₂ s₁ : ℝ) : Prop :=
  trueShiftA o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) +
      trueShiftB o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) + trueShiftC o₂ f₂ = 0 ∧
    trueShiftD o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) ^ 2 +
      trueShiftE o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) * Real.cos (f₁ - s₁) +
      trueShiftF o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) +
      trueShiftG o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) + trueShiftH o₁ o₂ f₂ s₁ = 0

@[simp]
theorem trueShiftedCritPts_iff (o₁ o₂ : ConicOrbit) (f₁ f₂ s₁ : ℝ) :
    trueShiftedCritPts o₁ o₂ f₁ f₂ s₁ ↔
      (trueShiftA o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) +
          trueShiftB o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) + trueShiftC o₂ f₂ = 0 ∧
        trueShiftD o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) ^ 2 +
          trueShiftE o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) * Real.cos (f₁ - s₁) +
          trueShiftF o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) +
          trueShiftG o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) + trueShiftH o₁ o₂ f₂ s₁ = 0) := by rfl

theorem trueShift_eq1 (o₁ o₂ : ConicOrbit) (f₁ f₂ s₁ : ℝ) :
    trueShiftA o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) +
        trueShiftB o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) + trueShiftC o₂ f₂ =
      trueAlpha o₁ o₂ f₂ * Real.cos f₁ + trueBeta o₁ o₂ f₂ * Real.sin f₁ + trueGamma o₂ f₂ := by
  have hf : f₁ = (f₁ - s₁) + s₁ := by ring
  conv_rhs => rw [hf, Real.cos_add, Real.sin_add]
  rw [trueShiftA, trueShiftB, trueShiftC]; ring

theorem trueShift_eq2 (o₁ o₂ : ConicOrbit) (f₁ f₂ s₁ : ℝ) :
    trueShiftD o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) ^ 2 +
        trueShiftE o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) * Real.cos (f₁ - s₁) +
        trueShiftF o₁ o₂ f₂ s₁ * Real.cos (f₁ - s₁) +
        trueShiftG o₁ o₂ f₂ s₁ * Real.sin (f₁ - s₁) + trueShiftH o₁ o₂ f₂ s₁ =
      trueKappa o₁ o₂ f₂ * Real.cos f₁ ^ 2 + trueLambda o₁ o₂ f₂ * Real.sin f₁ * Real.cos f₁ +
        trueMu o₁ o₂ f₂ * Real.cos f₁ + trueNu o₁ o₂ f₂ * Real.sin f₁ + trueKappa o₁ o₂ f₂ := by
  have hf : f₁ = (f₁ - s₁) + s₁ := by ring
  have hsq : Real.cos (f₁ - s₁) ^ 2 + Real.sin (f₁ - s₁) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (f₁ - s₁)
  conv_rhs => rw [hf, Real.cos_add, Real.sin_add]
  rw [trueShiftD, trueShiftE, trueShiftF, trueShiftG, trueShiftH]
  linear_combination (trueLambda o₁ o₂ f₂ * Real.sin s₁ * Real.cos s₁ -
    trueKappa o₁ o₂ f₂ * Real.sin s₁ ^ 2) * hsq

/-- Exact equivalence between shifted system (21) and critical-point system (15) under
`v₁ = f₁ - s₁`. -/
theorem trueShiftedCritPts_iff_trueCritPts (o₁ o₂ : ConicOrbit) (f₁ f₂ s₁ : ℝ) :
    trueShiftedCritPts o₁ o₂ f₁ f₂ s₁ ↔ trueCritPts o₁ o₂ f₁ f₂ := by
  rw [trueShiftedCritPts_iff, trueCritPts_iff, trueShift_eq1, trueShift_eq2]

/-- Shifted critical-point system (21) implies the cosine-quadratic system (16). -/
theorem trueShiftedCritPts_imp_cosVeqs {o₁ o₂ : ConicOrbit} {f₁ f₂ s₁ : ℝ}
    (hs : trueShiftedCritPts o₁ o₂ f₁ f₂ s₁) : cosVeqs o₁ o₂ f₁ f₂ :=
  trueCritPts_imp_cosVeqs ((trueShiftedCritPts_iff_trueCritPts o₁ o₂ f₁ f₂ s₁).mp hs)

/-- Equivalence between (21) and (16) when `β ≠ 0` and `sin f₁ = -(α cos f₁ + γ) / β`. -/
theorem trueShiftedCritPts_iff_cosVeqs_of_sin {o₁ o₂ : ConicOrbit} {f₁ f₂ s₁ : ℝ}
    (hβ : trueBeta o₁ o₂ f₂ ≠ 0) (hsin : Real.sin f₁ = -(trueAlpha o₁ o₂ f₂ * Real.cos f₁ +
      trueGamma o₂ f₂) / trueBeta o₁ o₂ f₂) :
    trueShiftedCritPts o₁ o₂ f₁ f₂ s₁ ↔ cosVeqs o₁ o₂ f₁ f₂ :=
  (trueShiftedCritPts_iff_trueCritPts o₁ o₂ f₁ f₂ s₁).trans
    (cosVeqs_iff_trueCritPts_of_sin hβ hsin).symm

/-! ### Appendix C: Angular Shift for General Bivariate Trigonometric Polynomials -/

/-- Binomial shift coefficient `C_{i, j, ℓ}` from Appendix C. -/
def trigShiftCoeff (alpha : ℝ) (i j ell : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc (ell - j) (min ell i),
    (i.choose h : ℝ) * (j.choose (ell - h) : ℝ) * (-1 : ℝ) ^ (i - h) *
      Real.cos alpha ^ (2 * h + j - ell) * Real.sin alpha ^ (i + ell - 2 * h)
theorem trigShiftCoeff_def (alpha : ℝ) (i j ell : ℕ) : trigShiftCoeff alpha i j ell =
    ∑ h ∈ Finset.Icc (ell - j) (min ell i),
      (i.choose h : ℝ) * (j.choose (ell - h) : ℝ) * (-1 : ℝ) ^ (i - h) *
        Real.cos alpha ^ (2 * h + j - ell) * Real.sin alpha ^ (i + ell - 2 * h) := by rfl

/-- Shifted diagonal coefficient `q_{ℓ, r - ℓ}` from Appendix C. -/
def trigShiftDiagCoeff (alpha : ℝ) (m n : ℕ) (p : ℕ → ℕ → ℝ) (ell r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (r - n) (min r m), p i (r - i) * trigShiftCoeff alpha i (r - i) ell
theorem trigShiftDiagCoeff_def (alpha : ℝ) (m n : ℕ) (p : ℕ → ℕ → ℝ) (ell r : ℕ) :
    trigShiftDiagCoeff alpha m n p ell r =
      ∑ i ∈ Finset.Icc (r - n) (min r m), p i (r - i) * trigShiftCoeff alpha i (r - i) ell := by
  rfl

private lemma sum_product_range_eq_sum_sigma {R : Type*} [AddCommMonoid R]
    (a b : ℕ) (f : ℕ → ℕ → R) :
    ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1), f x y =
      ∑ s ∈ Finset.range (a + b + 1), ∑ x ∈ Finset.Icc (s - b) (min s a), f x (s - x) := by
  rw [← Finset.sum_product']; symm
  rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ ↦ f p.2 (p.1 - p.2))]
  refine Finset.sum_nbij' (fun q ↦ (q.2, q.1 - q.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc, le_min_iff] at hq
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc, le_min_iff]; omega
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc, le_min_iff] at hq
    have hfst : q.2 + (q.1 - q.2) = q.1 := by omega
    exact Sigma.ext hfst (by simp)
  · intro p _; ext <;> simp

private lemma trigShift_monomial (alpha u : ℝ) (i j : ℕ) : Real.cos u ^ i * Real.sin u ^ j =
    ∑ ell ∈ Finset.range (i + j + 1), trigShiftCoeff alpha i j ell *
      Real.cos (u - alpha) ^ ell * Real.sin (u - alpha) ^ (i + j - ell) := by
  have hu : u = (u - alpha) + alpha := by ring
  have hcos : Real.cos u =
      Real.cos alpha * Real.cos (u - alpha) - Real.sin alpha * Real.sin (u - alpha) := by
    (conv_lhs => rw [hu, Real.cos_add]); ring
  have hsin : Real.sin u =
      Real.sin alpha * Real.cos (u - alpha) + Real.cos alpha * Real.sin (u - alpha) := by
    (conv_lhs => rw [hu, Real.sin_add]); ring
  rw [hcos, hsin, sub_eq_add_neg, add_pow, add_pow]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [sum_product_range_eq_sum_sigma i j]
  refine Finset.sum_congr rfl fun ell _ ↦ ?_
  rw [trigShiftCoeff_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  simp only [Finset.mem_Icc, le_min_iff] at hh
  have hexp1 : h + (j - (ell - h)) = 2 * h + j - ell := by omega
  have hexp2 : i - h + (ell - h) = i + ell - 2 * h := by omega
  have hexp3 : i - h + (j - (ell - h)) = i + j - ell := by omega
  have hexp4 : h + (ell - h) = ell := by omega
  calc (Real.cos alpha * Real.cos (u - alpha)) ^ h *
          (-(Real.sin alpha * Real.sin (u - alpha))) ^ (i - h) * ↑(i.choose h) *
        ((Real.sin alpha * Real.cos (u - alpha)) ^ (ell - h) *
          (Real.cos alpha * Real.sin (u - alpha)) ^ (j - (ell - h)) * ↑(j.choose (ell - h)))
      = ↑(i.choose h) * ↑(j.choose (ell - h)) * (-1 : ℝ) ^ (i - h) *
          (Real.cos alpha ^ h * Real.cos alpha ^ (j - (ell - h))) *
          (Real.sin alpha ^ (i - h) * Real.sin alpha ^ (ell - h)) *
          (Real.cos (u - alpha) ^ h * Real.cos (u - alpha) ^ (ell - h)) *
          (Real.sin (u - alpha) ^ (i - h) * Real.sin (u - alpha) ^ (j - (ell - h))) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ = ↑(i.choose h) * ↑(j.choose (ell - h)) * (-1 : ℝ) ^ (i - h) *
          Real.cos alpha ^ (2 * h + j - ell) * Real.sin alpha ^ (i + ell - 2 * h) *
          Real.cos (u - alpha) ^ ell * Real.sin (u - alpha) ^ (i + j - ell) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp1, hexp2, hexp4, hexp3]

/-- General 2D trigonometric shift theorem (Appendix C): for any `m, n : ℕ`, coefficient table
`p : ℕ → ℕ → ℝ`, and `u, alpha : ℝ`, shifting to `v = u - alpha` yields
`∑_{r=0}^{m+n} ∑_{ℓ=0}^r q_{ℓ, r - ℓ} cos^ℓ(u - α) sin^{r - ℓ}(u - α)`. -/
theorem trigShift_eq (m n : ℕ) (p : ℕ → ℕ → ℝ) (u alpha : ℝ) :
    ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        p i j * Real.cos u ^ i * Real.sin u ^ j =
      ∑ r ∈ Finset.range (m + n + 1), ∑ ell ∈ Finset.range (r + 1),
        trigShiftDiagCoeff alpha m n p ell r *
          Real.cos (u - alpha) ^ ell * Real.sin (u - alpha) ^ (r - ell) := by
  simp_rw [mul_assoc (p _ _), trigShift_monomial alpha u]
  rw [sum_product_range_eq_sum_sigma m n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc ∑ i ∈ Finset.Icc (r - n) (min r m), p i (r - i) *
          ∑ ell ∈ Finset.range (i + (r - i) + 1), trigShiftCoeff alpha i (r - i) ell *
            Real.cos (u - alpha) ^ ell * Real.sin (u - alpha) ^ (i + (r - i) - ell)
      = ∑ i ∈ Finset.Icc (r - n) (min r m), ∑ ell ∈ Finset.range (r + 1),
          p i (r - i) * trigShiftCoeff alpha i (r - i) ell *
            Real.cos (u - alpha) ^ ell * Real.sin (u - alpha) ^ (r - ell) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_Icc, le_min_iff] at hi
        have hir : i + (r - i) = r := by omega
        rw [Finset.mul_sum, hir]; exact Finset.sum_congr rfl fun ell _ ↦ by ring
    _ = ∑ ell ∈ Finset.range (r + 1), ∑ i ∈ Finset.Icc (r - n) (min r m),
          p i (r - i) * trigShiftCoeff alpha i (r - i) ell *
            Real.cos (u - alpha) ^ ell * Real.sin (u - alpha) ^ (r - ell) := Finset.sum_comm
    _ = ∑ ell ∈ Finset.range (r + 1), trigShiftDiagCoeff alpha m n p ell r *
          Real.cos (u - alpha) ^ ell * Real.sin (u - alpha) ^ (r - ell) := by
        refine Finset.sum_congr rfl fun ell _ ↦ ?_
        rw [trigShiftDiagCoeff_def, Finset.sum_mul, Finset.sum_mul]

end Papers.arxiv_2305_13900
