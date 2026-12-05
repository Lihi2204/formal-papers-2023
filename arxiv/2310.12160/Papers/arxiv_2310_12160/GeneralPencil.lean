module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan L. Cieśliński, Maciej Jurgielewicz, "On
   geometric interpretation of Euler's substitutions", arXiv:2310.12160 (v1),
   https://arxiv.org/abs/2310.12160. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12160.ConicGeometry
public import Papers.arxiv_2310_12160.RationalReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General rational parameterization via secant lines through a base point

This module formalizes Section 3.4 ("Rational parameterization -- standard approach") and its
corollary from Jan L. Cieśliński and Maciej Jurgielewicz, *On geometric interpretation of Euler's
substitutions*, `arXiv:2310.12160v1`. Fixing a base point `P₀ = (x₀, y₀) ∈ Q_{abc}`, lines
`y - y₀ = t (x - x₀)` of slope `t` parameterize `Q_{abc}` rationally whenever `t² ≠ a`, yielding
infinitely many Euler-like substitutions and recovering the first Euler substitution in the limit
`x₀ → ∞`.

## Main declarations

* `Papers.arxiv_2310_12160.generalPencilX`, `generalPencilY`, `generalPencilDerivX`: the
  rational parameterization `(x(t), y(t))` through `P₀ = (x₀, y₀)` with slope `t` and derivative
  `dx/dt`.
* `Papers.arxiv_2310_12160.generalPencil_system_unique`: unique solution of the linear system
  `t (y + y₀) = a (x + x₀) + b`, `y - y₀ = t (x - x₀)`.
* `Papers.arxiv_2310_12160.generalPencil_mem_conicCurve_and_line`: curve membership and secant
  incidence.
* `Papers.arxiv_2310_12160.generalPencil_of_mem_conicCurve_ne`: recovery of any curve point
  `x ≠ x₀` on a non-degenerate conic (`Δ ≠ 0`).
* `Papers.arxiv_2310_12160.cor_infinite_euler_like_substitutions`: integral reduction to
  `RatFunc ℝ` for any choice of `(x₀, ±√(a x₀² + b x₀ + c))` and infinitude of the family on
  non-degenerate conics.
* `Papers.arxiv_2310_12160.generalPencil_tendsto_firstEuler`: limit `x₀ → ∞` recovering the
  first Euler substitution.
* `Papers.arxiv_2310_12160.paper_xy_gen_y_formula_counterexample`: counterexample to the missing
  factor `a` in the paper's Eq. `(xy gen)` for `y`.

## Source correspondence

* `CJ-Euler-substitutions-arxiv.tex` (`arXiv:2310.12160v1`), Sec. 3.4, Eq. `\label{xy gen}`
  (where the source prints `(2 x_0 + b) t` in the numerator of `y` on line 304, repaired here to
  `(2 a x₀ + b) t` as derived from lines 296–300; see `paper_xy_gen_y_formula_counterexample`),
  Corollary, and asymptote limit remark.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_12160

open Filter Topology
open scoped Polynomial

/-! ### Rational parameterization through `P₀ = (x₀, y₀)` -/

/-- The `x`-coordinate `(x₀ t² - 2 y₀ t + a x₀ + b) / (t² - a)` of the general secant-pencil
parameterization through `(x₀, y₀)`. -/
def generalPencilX (a b x₀ y₀ t : ℝ) : ℝ :=
  (x₀ * t ^ 2 - 2 * y₀ * t + a * x₀ + b) / (t ^ 2 - a)

lemma generalPencilX_def (a b x₀ y₀ t : ℝ) :
    generalPencilX a b x₀ y₀ t = (x₀ * t ^ 2 - 2 * y₀ * t + a * x₀ + b) / (t ^ 2 - a) :=
  rfl

/-- The `y`-coordinate `(-y₀ t² + (2 a x₀ + b) t - a y₀) / (t² - a)` of the general secant-pencil
parameterization through `(x₀, y₀)`. -/
def generalPencilY (a b x₀ y₀ t : ℝ) : ℝ :=
  (-y₀ * t ^ 2 + (2 * a * x₀ + b) * t - a * y₀) / (t ^ 2 - a)

lemma generalPencilY_def (a b x₀ y₀ t : ℝ) :
    generalPencilY a b x₀ y₀ t = (-y₀ * t ^ 2 + (2 * a * x₀ + b) * t - a * y₀) / (t ^ 2 - a) :=
  rfl

/-- The derivative `dx/dt = 2 * (y₀ * (t² + a) - (2 a x₀ + b) * t) / (t² - a)²` of
`generalPencilX a b x₀ y₀`. -/
def generalPencilDerivX (a b x₀ y₀ t : ℝ) : ℝ :=
  2 * (y₀ * (t ^ 2 + a) - (2 * a * x₀ + b) * t) / (t ^ 2 - a) ^ 2

lemma generalPencilDerivX_def (a b x₀ y₀ t : ℝ) :
    generalPencilDerivX a b x₀ y₀ t =
      2 * (y₀ * (t ^ 2 + a) - (2 * a * x₀ + b) * t) / (t ^ 2 - a) ^ 2 :=
  rfl

/-- Numerator polynomial for `generalPencilX` as an element of `ℝ[X]`. -/
def generalPencilXNum (a b x₀ y₀ : ℝ) : ℝ[X] :=
  Polynomial.C x₀ * Polynomial.X ^ 2 - Polynomial.C (2 * y₀) * Polynomial.X +
    Polynomial.C (a * x₀ + b)

/-- Numerator polynomial for `generalPencilY` as an element of `ℝ[X]`. -/
def generalPencilYNum (a b x₀ y₀ : ℝ) : ℝ[X] :=
  Polynomial.C (-y₀) * Polynomial.X ^ 2 + Polynomial.C (2 * a * x₀ + b) * Polynomial.X -
    Polynomial.C (a * y₀)

/-- Numerator polynomial for `generalPencilDerivX` as an element of `ℝ[X]`. -/
def generalPencilDerivXNum (a b x₀ y₀ : ℝ) : ℝ[X] :=
  Polynomial.C (2 * y₀) * (Polynomial.X ^ 2 + Polynomial.C a) -
    Polynomial.C (2 * (2 * a * x₀ + b)) * Polynomial.X

/-- Common denominator polynomial `t² - a` in `ℝ[X]`. -/
def conicSlopeDenom (a : ℝ) : ℝ[X] :=
  Polynomial.X ^ 2 - Polynomial.C a

/-- Rational function `generalPencilXRat` in `RatFunc ℝ`. -/
def generalPencilXRat (a b x₀ y₀ : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (generalPencilXNum a b x₀ y₀) /
    algebraMap ℝ[X] (RatFunc ℝ) (conicSlopeDenom a)

/-- Rational function `generalPencilYRat` in `RatFunc ℝ`. -/
def generalPencilYRat (a b x₀ y₀ : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (generalPencilYNum a b x₀ y₀) /
    algebraMap ℝ[X] (RatFunc ℝ) (conicSlopeDenom a)

/-- Rational function `generalPencilDerivXRat` in `RatFunc ℝ`. -/
def generalPencilDerivXRat (a b x₀ y₀ : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (generalPencilDerivXNum a b x₀ y₀) /
    algebraMap ℝ[X] (RatFunc ℝ) (conicSlopeDenom a ^ 2)

@[simp]
lemma conicSlopeDenom_eval (a t : ℝ) : (conicSlopeDenom a).eval t = t ^ 2 - a := by
  simp [conicSlopeDenom]

lemma generalPencilXRat_definedAt {a : ℝ} (b x₀ y₀ : ℝ) {t : ℝ} (ht : t ^ 2 - a ≠ 0) :
    ratFuncDefinedAt (generalPencilXRat a b x₀ y₀) t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa [conicSlopeDenom] using ht)

@[simp]
lemma generalPencilXRat_eval {a : ℝ} (b x₀ y₀ : ℝ) {t : ℝ} (ht : t ^ 2 - a ≠ 0) :
    ratFuncEval (generalPencilXRat a b x₀ y₀) t = generalPencilX a b x₀ y₀ t := by
  rw [generalPencilXRat, ratFuncEval_algebraMap_div _ (by simpa [conicSlopeDenom] using ht)]
  simp only [generalPencilXNum, conicSlopeDenom, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    generalPencilX_def]
  ring

lemma generalPencilYRat_definedAt {a : ℝ} (b x₀ y₀ : ℝ) {t : ℝ} (ht : t ^ 2 - a ≠ 0) :
    ratFuncDefinedAt (generalPencilYRat a b x₀ y₀) t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa [conicSlopeDenom] using ht)

@[simp]
lemma generalPencilYRat_eval {a : ℝ} (b x₀ y₀ : ℝ) {t : ℝ} (ht : t ^ 2 - a ≠ 0) :
    ratFuncEval (generalPencilYRat a b x₀ y₀) t = generalPencilY a b x₀ y₀ t := by
  rw [generalPencilYRat, ratFuncEval_algebraMap_div _ (by simpa [conicSlopeDenom] using ht)]
  simp only [generalPencilYNum, conicSlopeDenom, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    generalPencilY_def]

lemma generalPencilDerivXRat_definedAt {a : ℝ} (b x₀ y₀ : ℝ) {t : ℝ} (ht : t ^ 2 - a ≠ 0) :
    ratFuncDefinedAt (generalPencilDerivXRat a b x₀ y₀) t :=
  ratFuncDefinedAt_algebraMap_div _ (by simp [conicSlopeDenom, pow_ne_zero 2 ht])

@[simp]
lemma generalPencilDerivXRat_eval {a : ℝ} (b x₀ y₀ : ℝ) {t : ℝ} (ht : t ^ 2 - a ≠ 0) :
    ratFuncEval (generalPencilDerivXRat a b x₀ y₀) t = generalPencilDerivX a b x₀ y₀ t := by
  rw [generalPencilDerivXRat,
    ratFuncEval_algebraMap_div _ (by simp [conicSlopeDenom, pow_ne_zero 2 ht])]
  simp only [generalPencilDerivXNum, conicSlopeDenom, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    generalPencilDerivX_def]
  ring

/-! ### Secant-line elimination and uniqueness (Section 3.4) -/

/-- Subtracting `y₀² = a x₀² + b x₀ + c` from `y² = a x² + b x + c` along the line
`y - y₀ = t (x - x₀)` yields `(t (y + y₀) - a (x + x₀) - b) (x - x₀) = 0`. -/
theorem generalPencil_difference_identity {a b c x₀ y₀ x y t : ℝ}
    (h₀ : (x₀, y₀) ∈ conicCurve a b c) (h : (x, y) ∈ conicCurve a b c)
    (hline : y - y₀ = t * (x - x₀)) :
    (t * (y + y₀) - a * (x + x₀) - b) * (x - x₀) = 0 := by
  rw [mem_conicCurve_iff, quadraticPoly_def] at h₀ h
  have hsub : y ^ 2 - y₀ ^ 2 = a * (x ^ 2 - x₀ ^ 2) + b * (x - x₀) := by linarith
  have hfact : (y - y₀) * (y + y₀) = t * (x - x₀) * (y + y₀) := by rw [hline]
  linear_combination hsub - hfact

/-- For `t² ≠ a`, the linear system `t (y + y₀) = a (x + x₀) + b` and `y - y₀ = t (x - x₀)` has
the unique solution `(generalPencilX a b x₀ y₀ t, generalPencilY a b x₀ y₀ t)`. -/
theorem generalPencil_system_unique {a b x₀ y₀ x y t : ℝ} (ht : t ^ 2 - a ≠ 0) :
    (t * (y + y₀) = a * (x + x₀) + b ∧ y - y₀ = t * (x - x₀)) ↔
      x = generalPencilX a b x₀ y₀ t ∧ y = generalPencilY a b x₀ y₀ t := by
  rw [generalPencilX_def, generalPencilY_def]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = (x₀ * t ^ 2 - 2 * y₀ * t + a * x₀ + b) / (t ^ 2 - a) := by
      rw [eq_div_iff ht]
      linear_combination h1 - t * h2
    have hy : y = (-y₀ * t ^ 2 + (2 * a * x₀ + b) * t - a * y₀) / (t ^ 2 - a) := by
      rw [eq_div_iff ht]
      linear_combination t * h1 - a * h2
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> · field_simp; ring

/-- For any `(x₀, y₀) ∈ Q_{abc}` and `t² ≠ a`, `(generalPencilX, generalPencilY)` lies on
`Q_{abc}`, satisfies the secant equation `y - y₀ = t (x - x₀)`, and satisfies the polar equation
`t (y + y₀) = a (x + x₀) + b`. -/
theorem generalPencil_mem_conicCurve_and_line {a b c x₀ y₀ t : ℝ}
    (h₀ : (x₀, y₀) ∈ conicCurve a b c) (ht : t ^ 2 - a ≠ 0) :
    (generalPencilX a b x₀ y₀ t, generalPencilY a b x₀ y₀ t) ∈ conicCurve a b c ∧
      generalPencilY a b x₀ y₀ t - y₀ = t * (generalPencilX a b x₀ y₀ t - x₀) ∧
      t * (generalPencilY a b x₀ y₀ t + y₀) = a * (generalPencilX a b x₀ y₀ t + x₀) + b := by
  have hsys := (generalPencil_system_unique (a := a) (b := b) (x₀ := x₀) (y₀ := y₀) ht).mpr
    ⟨rfl, rfl⟩
  refine ⟨?_, hsys.2, hsys.1⟩
  rw [mem_conicCurve_iff, quadraticPoly_def] at h₀ ⊢
  set x := generalPencilX a b x₀ y₀ t
  set y := generalPencilY a b x₀ y₀ t
  have hdiff : y ^ 2 - y₀ ^ 2 = (a * x ^ 2 + b * x + c) - (a * x₀ ^ 2 + b * x₀ + c) := by
    calc y ^ 2 - y₀ ^ 2 = (y - y₀) * (y + y₀) := by ring
      _ = t * (x - x₀) * (y + y₀) := by rw [hsys.2]
      _ = (t * (y + y₀)) * (x - x₀) := by ring
      _ = (a * (x + x₀) + b) * (x - x₀) := by rw [hsys.1]
      _ = (a * x ^ 2 + b * x + c) - (a * x₀ ^ 2 + b * x₀ + c) := by ring
  linarith

/-- On a non-degenerate conic (`Δ ≠ 0`), any secant line joining two distinct-`x` points
`(x₀, y₀), (x, y) ∈ Q_{abc}` cannot have slope `±√a` (`t² - a ≠ 0`), and therefore recovers
`(x, y)` via `(generalPencilX, generalPencilY)`. -/
theorem generalPencil_of_mem_conicCurve_ne {a b c x₀ y₀ x y : ℝ}
    (h₀ : (x₀, y₀) ∈ conicCurve a b c) (h : (x, y) ∈ conicCurve a b c) (hx : x ≠ x₀)
    (hd : discrim a b c ≠ 0) :
    let t := (y - y₀) / (x - x₀)
    t ^ 2 - a ≠ 0 ∧
      x = generalPencilX a b x₀ y₀ t ∧ y = generalPencilY a b x₀ y₀ t := by
  intro t
  have hxd : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hline : y - y₀ = t * (x - x₀) := by
    dsimp [t]
    rw [div_mul_cancel₀ _ hxd]
  have hid := generalPencil_difference_identity h₀ h hline
  have h1 : t * (y + y₀) = a * (x + x₀) + b := by
    have hz : t * (y + y₀) - a * (x + x₀) - b = 0 := (mul_eq_zero.mp hid).resolve_right hxd
    linarith
  have ht : t ^ 2 - a ≠ 0 := by
    intro hta
    have hta' : t ^ 2 = a := sub_eq_zero.mp hta
    have hlin : 2 * t * y₀ = 2 * a * x₀ + b := by
      linear_combination h1 - t * hline - (x - x₀) * hta'
    have hsq : (2 * t * y₀) ^ 2 = (2 * a * x₀ + b) ^ 2 := congrArg (· ^ 2) hlin
    rw [mem_conicCurve_iff, quadraticPoly_def] at h₀
    apply hd
    rw [discrim]
    linear_combination -hsq + 4 * y₀ ^ 2 * hta' + 4 * a * h₀
  exact ⟨ht, (generalPencil_system_unique ht).mp ⟨h1, hline⟩⟩

/-- Derivative `dx/dt` of the general pencil parameterization, and the identity
`dx/dt = -2 * y(t) / (t² - a)`. -/
theorem hasDerivAt_generalPencilX {a b x₀ y₀ t : ℝ} (ht : t ^ 2 - a ≠ 0) :
    HasDerivAt (generalPencilX a b x₀ y₀) (generalPencilDerivX a b x₀ y₀ t) t ∧
      generalPencilDerivX a b x₀ y₀ t = -2 * generalPencilY a b x₀ y₀ t / (t ^ 2 - a) := by
  have hnum : HasDerivAt (fun s => x₀ * s ^ 2 - 2 * y₀ * s + a * x₀ + b)
      (2 * x₀ * t - 2 * y₀) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_mul x₀).sub ((hasDerivAt_id t).const_mul (2 * y₀))
    have h2 := (h1.add_const (a * x₀)).add_const b
    refine h2.congr_deriv ?_
    simp
    ring
  have hden : HasDerivAt (fun s => s ^ 2 - a) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).sub_const a using 1
    ring
  have hdiv : HasDerivAt (generalPencilX a b x₀ y₀)
      (((2 * x₀ * t - 2 * y₀) * (t ^ 2 - a) - (x₀ * t ^ 2 - 2 * y₀ * t + a * x₀ + b) * (2 * t)) /
        (t ^ 2 - a) ^ 2) t := by
    change HasDerivAt (fun s => (x₀ * s ^ 2 - 2 * y₀ * s + a * x₀ + b) / (s ^ 2 - a)) _ t
    exact hnum.div hden ht
  constructor
  · refine hdiv.congr_deriv ?_
    rw [generalPencilDerivX_def]
    field_simp
    ring
  · rw [generalPencilDerivX_def, generalPencilY_def]
    field_simp
    ring

/-! ### Corollary: infinitely many Euler-like substitutions (Section 3.4) -/

/-- Corollary of Section 3.4: any `x₀` with `0 ≤ a x₀² + b x₀ + c` and sign `ε ∈ {1, -1}`
yields a point `P₀ = (x₀, ε √(a x₀² + b x₀ + c)) ∈ Q_{abc}` and an Euler-like rational
reduction of `∫ R(x, √(a x² + b x + c)) dx` to `RatFunc ℝ`; moreover, whenever `Q_{abc}` is
non-degenerate, there are infinitely many such base coordinates `x₀`. -/
theorem cor_infinite_euler_like_substitutions {a b c : ℝ}
    (hnondeg : 0 < a ∨ (a < 0 ∧ 0 < discrim a b c) ∨ (a = 0 ∧ b ≠ 0)) :
    Set.Infinite {x₀ : ℝ | 0 ≤ quadraticPoly a b c x₀} ∧
      ∀ {x₀ ε t₀ t₁ : ℝ}, 0 ≤ quadraticPoly a b c x₀ → (ε = 1 ∨ ε = -1) →
        let y₀ := ε * √(quadraticPoly a b c x₀)
        (x₀, y₀) ∈ conicCurve a b c ∧
          ∀ (P Q : MvPolynomial (Fin 2) ℝ),
            (∀ t ∈ Set.uIcc t₀ t₁, t ^ 2 - a ≠ 0) →
            (∀ t ∈ Set.uIcc t₀ t₁, 0 ≤ generalPencilY a b x₀ y₀ t) →
            (∀ t ∈ Set.uIcc t₀ t₁,
              MvPolynomial.eval ![generalPencilX a b x₀ y₀ t, generalPencilY a b x₀ y₀ t] Q ≠ 0) →
            ∫ u in generalPencilX a b x₀ y₀ t₀..generalPencilX a b x₀ y₀ t₁,
                bivariateRatEval P Q u √(quadraticPoly a b c u) =
              ∫ t in t₀..t₁,
                ratFuncEval (bivariateRatCompose P Q (generalPencilXRat a b x₀ y₀)
                  (generalPencilYRat a b x₀ y₀) (generalPencilDerivXRat a b x₀ y₀)) t := by
  constructor
  · rcases hnondeg with ha | ⟨ha, hd⟩ | ⟨rfl, hb⟩
    · set M := (|b| + |c| + 1) / a + 1
      have hIci : Set.Ici M ⊆ {x₀ : ℝ | 0 ≤ quadraticPoly a b c x₀} := by
        intro x hx
        rw [Set.mem_Ici] at hx
        rw [Set.mem_ofPred_eq, quadraticPoly_def]
        have hM1 : 1 ≤ M := by
          have : 0 ≤ (|b| + |c| + 1) / a := by positivity
          linarith
        have hx1 : 1 ≤ x := hM1.trans hx
        have hbx : -|b| * x ≤ b * x := by
          nlinarith [neg_abs_le b, hx1]
        have hcx : -|c| * x ≤ c := by
          nlinarith [neg_abs_le c, hx1, abs_nonneg c]
        have hax : (|b| + |c| + 1) * x ≤ a * x ^ 2 := by
          have hmul : (|b| + |c| + 1) / a ≤ x := by linarith
          have hax' : |b| + |c| + 1 ≤ a * x := (div_le_iff₀' ha).mp hmul
          nlinarith [hx1]
        nlinarith [hx1]
      exact (Set.Ici_infinite M).mono hIci
    · set p := conicCenterX a b
      set r := √(discrim a b c) / (2 * |a|)
      have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hd) (mul_pos two_pos (abs_pos.mpr ha.ne))
      have hIcc : Set.Icc (p - r) (p + r) ⊆ {x₀ : ℝ | 0 ≤ quadraticPoly a b c x₀} := by
        intro x hx
        rw [Set.mem_ofPred_eq, quadraticPoly_eq_vertex_form ha.ne, conicVertexSqY_def]
        have hxp : |x - p| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hsq : (x - p) ^ 2 ≤ discrim a b c / (4 * a ^ 2) := by
          have hr2 : r ^ 2 = discrim a b c / (4 * a ^ 2) := by
            dsimp [r]
            rw [div_pow, Real.sq_sqrt hd.le, mul_pow, sq_abs]
            ring
          rw [← hr2, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x - p), hxp]) hxp
        have hneg : 0 < -a := neg_pos.mpr ha
        have hmul : (-a) * (x - p) ^ 2 ≤ -discrim a b c / (4 * a) := by
          have := mul_le_mul_of_nonneg_left hsq hneg.le
          refine this.trans_eq ?_
          field_simp [ha.ne]
        linarith
      exact (Set.Icc_infinite (by linarith)).mono hIcc
    · rcases lt_or_gt_of_ne hb with hbneg | hbpos
      · have hIic : Set.Iic (-c / b) ⊆ {x₀ : ℝ | 0 ≤ quadraticPoly 0 b c x₀} := by
          intro x hx
          rw [Set.mem_ofPred_eq, quadraticPoly_def, zero_mul, zero_add]
          have : (-b) * x ≤ c := by
            have := mul_le_mul_of_nonneg_left hx (neg_pos.mpr hbneg).le
            refine this.trans_eq ?_
            field_simp [hb]
          linarith
        exact (Set.Iic_infinite (-c / b)).mono hIic
      · have hIci : Set.Ici (-c / b) ⊆ {x₀ : ℝ | 0 ≤ quadraticPoly 0 b c x₀} := by
          intro x hx
          rw [Set.mem_ofPred_eq, quadraticPoly_def, zero_mul, zero_add]
          have : -c ≤ b * x := by
            have := mul_le_mul_of_nonneg_left hx hbpos.le
            refine le_trans ?_ this
            field_simp [hb]
            exact le_rfl
          linarith
        exact (Set.Ici_infinite (-c / b)).mono hIci
  · intro x₀ ε t₀ t₁ hx₀ hε y₀
    have hεsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hmem : (x₀, y₀) ∈ conicCurve a b c := by
      rw [mem_conicCurve_iff]
      dsimp [y₀]
      rw [mul_pow, hεsq, one_mul, Real.sq_sqrt hx₀]
    refine ⟨hmem, fun P Q hts hy_nonneg hQ => ?_⟩
    have hx_def : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncDefinedAt (generalPencilXRat a b x₀ y₀) t :=
      fun t ht => generalPencilXRat_definedAt b x₀ y₀ (hts t ht)
    have hy_def : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncDefinedAt (generalPencilYRat a b x₀ y₀) t :=
      fun t ht => generalPencilYRat_definedAt b x₀ y₀ (hts t ht)
    have hdx_def : ∀ t ∈ Set.uIcc t₀ t₁,
        ratFuncDefinedAt (generalPencilDerivXRat a b x₀ y₀) t :=
      fun t ht => generalPencilDerivXRat_definedAt b x₀ y₀ (hts t ht)
    have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
        HasDerivAt (ratFuncEval (generalPencilXRat a b x₀ y₀))
          (ratFuncEval (generalPencilDerivXRat a b x₀ y₀) t) t := by
      intro t ht
      rw [generalPencilDerivXRat_eval b x₀ y₀ (hts t ht)]
      have hnhds : ∀ᶠ s in 𝓝 t,
          ratFuncEval (generalPencilXRat a b x₀ y₀) s = generalPencilX a b x₀ y₀ s := by
        have hopen : IsOpen {s : ℝ | s ^ 2 - a ≠ 0} :=
          isOpen_ne.preimage ((continuous_pow 2).sub continuous_const)
        filter_upwards [hopen.mem_nhds (hts t ht)] with s hs
        exact generalPencilXRat_eval b x₀ y₀ hs
      exact ((hasDerivAt_generalPencilX (hts t ht)).1).congr_of_eventuallyEq hnhds
    have hsub := intervalIntegral_sqrt_quadratic_eq_ratFunc (a := a) (b := b) (c := c) P Q
      hx_def hy_def hdx_def hderiv
      (fun t ht => by rw [generalPencilYRat_eval b x₀ y₀ (hts t ht)]; exact hy_nonneg t ht)
      (fun t ht => by
        rw [generalPencilYRat_eval b x₀ y₀ (hts t ht), generalPencilXRat_eval b x₀ y₀ (hts t ht)]
        exact (generalPencil_mem_conicCurve_and_line hmem (hts t ht)).1)
      (fun t ht => by
        rw [generalPencilXRat_eval b x₀ y₀ (hts t ht), generalPencilYRat_eval b x₀ y₀ (hts t ht)]
        exact hQ t ht)
    simpa only [generalPencilXRat_eval b x₀ y₀ (hts t₀ Set.left_mem_uIcc),
      generalPencilXRat_eval b x₀ y₀ (hts t₁ Set.right_mem_uIcc)] using hsub

/-! ### Limit `x₀ → ∞` to the First Euler Substitution (Section 3.4) -/

/-- As `x₀ → +∞` along the branch `y₀ = ε √(a x₀² + b x₀ + c)` (`a > 0`, `ε ∈ {1, -1}`),
fixing the `y`-intercept `s` of the line through `(x₀, y₀)` (slope `t₀ = (y₀ - s) / x₀`) sends
`(generalPencilX, generalPencilY)` to the First Euler substitution formulas in parameter `s`. -/
theorem generalPencil_tendsto_firstEuler {a b c ε s : ℝ} (ha : 0 < a)
    (hε : ε = 1 ∨ ε = -1) (hden : b - ε * 2 * s * √a ≠ 0) :
    let y₀ : ℝ → ℝ := fun x₀ => ε * √(quadraticPoly a b c x₀)
    let t₀ : ℝ → ℝ := fun x₀ => (y₀ x₀ - s) / x₀
    Tendsto (fun x₀ => generalPencilX a b x₀ (y₀ x₀) (t₀ x₀)) atTop
      (𝓝 ((s ^ 2 - c) / (b - ε * 2 * s * √a))) ∧
      Tendsto (fun x₀ => generalPencilY a b x₀ (y₀ x₀) (t₀ x₀)) atTop
        (𝓝 ((-ε * s ^ 2 * √a + s * b - ε * c * √a) / (b - ε * 2 * s * √a))) := by
  intro y₀ t₀
  have hεsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq_atTop : Tendsto (fun x₀ : ℝ => x₀ ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hlim_a : Tendsto (fun x₀ : ℝ => a + b / x₀ + c / x₀ ^ 2) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := a)).add
      (tendsto_const_nhds.div_atTop tendsto_id)).add
      (tendsto_const_nhds.div_atTop hsq_atTop)
  have hq_pos : ∀ᶠ x₀ in atTop, 0 < quadraticPoly a b c x₀ := by
    have hpoly : Tendsto (fun x₀ => quadraticPoly a b c x₀) atTop atTop := by
      have h2 : Tendsto (fun x₀ : ℝ => (a + b / x₀ + c / x₀ ^ 2) * x₀ ^ 2) atTop atTop :=
        hlim_a.pos_mul_atTop ha hsq_atTop
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x₀ hx₀
      rw [quadraticPoly_def]
      field_simp [hx₀.ne']
    exact hpoly.eventually (eventually_gt_atTop 0)
  have hy_ratio : Tendsto (fun x₀ => y₀ x₀ / x₀) atTop (𝓝 (ε * √a)) := by
    have hrad : Tendsto (fun x₀ => √(a + b / x₀ + c / x₀ ^ 2)) atTop (𝓝 √a) :=
      (Real.continuous_sqrt.continuousAt).tendsto.comp hlim_a
    refine (hrad.const_mul ε).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hq_pos] with x₀ hx₀ hqp
    dsimp [y₀]
    rw [mul_div_assoc]
    congr 1
    calc √(a + b / x₀ + c / x₀ ^ 2)
        = √(quadraticPoly a b c x₀ / x₀ ^ 2) := by
            congr 1; rw [quadraticPoly_def]; field_simp [hx₀.ne']
      _ = √(quadraticPoly a b c x₀) / √(x₀ ^ 2) := Real.sqrt_div hqp.le _
      _ = √(quadraticPoly a b c x₀) / x₀ := by rw [Real.sqrt_sq hx₀.le]
  have hden_lim : Tendsto (fun x₀ => b - 2 * s * (y₀ x₀ / x₀) + (c + s ^ 2) / x₀) atTop
      (𝓝 (b - ε * 2 * s * √a)) := by
    have hlim := ((tendsto_const_nhds (x := b)).sub (hy_ratio.const_mul (2 * s))).add
      ((tendsto_const_nhds (x := c + s ^ 2)).div_atTop tendsto_id)
    convert hlim using 2
    · rfl
    · ring
  have hx_lim : Tendsto (fun x₀ => generalPencilX a b x₀ (y₀ x₀) (t₀ x₀)) atTop
      (𝓝 ((s ^ 2 - c) / (b - ε * 2 * s * √a))) := by
    have hdiv := (tendsto_const_nhds (x := s ^ 2 - c)).div hden_lim hden
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hq_pos,
      hden_lim.eventually_ne hden] with x₀ hx₀ hqp hdn
    set yv := y₀ x₀
    have hy0_sq : yv ^ 2 = a * x₀ ^ 2 + b * x₀ + c := by
      dsimp [yv, y₀]
      rw [mul_pow, hεsq, one_mul, Real.sq_sqrt hqp.le, quadraticPoly_def]
    have hx0_ne : x₀ ≠ 0 := hx₀.ne'
    have h_alg : (b - 2 * s * (yv / x₀) + (c + s ^ 2) / x₀) / x₀ = t₀ x₀ ^ 2 - a := by
      dsimp [t₀]
      change (b - 2 * s * (yv / x₀) + (c + s ^ 2) / x₀) / x₀ = ((yv - s) / x₀) ^ 2 - a
      field_simp
      linear_combination -hy0_sq
    have hta : t₀ x₀ ^ 2 - a ≠ 0 := by
      rw [← h_alg]
      exact div_ne_zero hdn hx0_ne
    simp only [Pi.div_apply, generalPencilX_def, ← h_alg]
    have hnum_id : x₀ * ((yv - s) / x₀) ^ 2 - 2 * yv * ((yv - s) / x₀) + a * x₀ + b =
        (s ^ 2 - c) / x₀ := by
      have hy0_sq' : (ε * √(quadraticPoly a b c x₀)) ^ 2 = a * x₀ ^ 2 + b * x₀ + c := hy0_sq
      field_simp
      linear_combination -hy0_sq'
    dsimp [yv, t₀] at hnum_id ⊢
    rw [hnum_id, div_div_div_cancel_right₀ hx0_ne]
  refine ⟨hx_lim, ?_⟩
  have hy_lim : Tendsto (fun x₀ => generalPencilY a b x₀ (y₀ x₀) (t₀ x₀)) atTop
      (𝓝 (s + ε * √a * ((s ^ 2 - c) / (b - ε * 2 * s * √a)))) := by
    have h1 := ((tendsto_const_nhds (x := s)).add (hy_ratio.mul hx_lim)).sub
      ((hx_lim.const_mul s).div_atTop tendsto_id)
    have h1' : Tendsto (fun x₀ => s + y₀ x₀ / x₀ * generalPencilX a b x₀ (y₀ x₀) (t₀ x₀) -
        s * generalPencilX a b x₀ (y₀ x₀) (t₀ x₀) / x₀) atTop
        (𝓝 (s + ε * √a * ((s ^ 2 - c) / (b - ε * 2 * s * √a)))) := by
      simpa using h1
    refine h1'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hq_pos,
      hden_lim.eventually_ne hden] with x₀ hx₀ hqp hdn
    set yv := y₀ x₀
    have hy0_sq : yv ^ 2 = a * x₀ ^ 2 + b * x₀ + c := by
      dsimp [yv, y₀]
      rw [mul_pow, hεsq, one_mul, Real.sq_sqrt hqp.le, quadraticPoly_def]
    have hx0_ne : x₀ ≠ 0 := hx₀.ne'
    have hta : t₀ x₀ ^ 2 - a ≠ 0 := by
      have h_alg : (b - 2 * s * (yv / x₀) + (c + s ^ 2) / x₀) / x₀ = t₀ x₀ ^ 2 - a := by
        dsimp [t₀]
        change (b - 2 * s * (yv / x₀) + (c + s ^ 2) / x₀) / x₀ = ((yv - s) / x₀) ^ 2 - a
        field_simp
        linear_combination -hy0_sq
      rw [← h_alg]
      exact div_ne_zero hdn hx0_ne
    have hmem : (x₀, yv) ∈ conicCurve a b c := by
      rw [mem_conicCurve_iff, quadraticPoly_def]
      exact hy0_sq
    have hline := (generalPencil_mem_conicCurve_and_line hmem hta).2.1
    have hline' : x₀ * (generalPencilY a b x₀ yv ((yv - s) / x₀) - yv) =
        (yv - s) * (generalPencilX a b x₀ yv ((yv - s) / x₀) - x₀) := by
      change generalPencilY a b x₀ yv ((yv - s) / x₀) - yv =
        (yv - s) / x₀ * (generalPencilX a b x₀ yv ((yv - s) / x₀) - x₀) at hline
      rw [hline]
      field_simp
    dsimp [yv, t₀] at hline' ⊢
    field_simp
    linarith
  convert hy_lim using 2
  have hden' : b - ε * s * √a * 2 ≠ 0 := by
    intro h0; apply hden; linarith
  field_simp
  ring

/-! ### Erratum 1: Counterexample to Eq. `(xy gen)` for `y` (line 304) -/

/-- The formula printed in `CJ-Euler-substitutions-arxiv.tex` line 304 for `y` in Eq. `(xy gen)`,
which omits the coefficient `a` in `(2 a x₀ + b) t`. -/
def paperEqXyGenY (a b x₀ y₀ t : ℝ) : ℝ :=
  (-y₀ * t ^ 2 + (2 * x₀ + b) * t - a * y₀) / (t ^ 2 - a)

/-- Counterexample on the genuine non-degenerate hyperbola `y² = 2 x² - 1` with `P₀ = (1, 1)` and
slope `t = 3`: the paper's Eq. `(xy gen)` yields `y = -5/7`, failing both the conic equation
and the secant-line equation `y - y₀ = t (x - x₀)`, whereas the corrected `generalPencilY`
yields `y = 1/7` and satisfies both. -/
theorem paper_xy_gen_y_formula_counterexample :
    let a : ℝ := 2
    let b : ℝ := 0
    let c : ℝ := -1
    let x₀ : ℝ := 1
    let y₀ : ℝ := 1
    let t : ℝ := 3
    (x₀, y₀) ∈ conicCurve a b c ∧ t ^ 2 - a ≠ 0 ∧
      (generalPencilX a b x₀ y₀ t, paperEqXyGenY a b x₀ y₀ t) ∉ conicCurve a b c ∧
      paperEqXyGenY a b x₀ y₀ t - y₀ ≠ t * (generalPencilX a b x₀ y₀ t - x₀) ∧
      (generalPencilX a b x₀ y₀ t, generalPencilY a b x₀ y₀ t) ∈ conicCurve a b c ∧
      generalPencilY a b x₀ y₀ t - y₀ = t * (generalPencilX a b x₀ y₀ t - x₀) := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [mem_conicCurve_iff, quadraticPoly_def]
    norm_num
  · simp [mem_conicCurve_iff, quadraticPoly_def, generalPencilX_def, paperEqXyGenY]
    norm_num
  · simp [generalPencilX_def, paperEqXyGenY]
    norm_num
  · simp [mem_conicCurve_iff, quadraticPoly_def, generalPencilX_def, generalPencilY_def]
    norm_num
  · simp [generalPencilX_def, generalPencilY_def]
    norm_num

end Papers.arxiv_2310_12160
