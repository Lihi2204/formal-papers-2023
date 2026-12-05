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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_12160.ConicGeometry

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rational-function composition and integral reduction bridge

This module formalizes the rational-function framework from Section 1 (`\label{Rxy}`, `\label{y}`)
and the degenerate discriminant-zero observation from Section 2.4 of Jan L. Cieśliński and
Maciej Jurgielewicz, *On geometric interpretation of Euler's substitutions*, `arXiv:2310.12160v1`.

## Main declarations

* `Papers.arxiv_2310_12160.bivariateRatEval`: evaluation `P(x, y) / Q(x, y)` of a quotient of
  two bivariate polynomials `P, Q : MvPolynomial (Fin 2) ℝ`.
* `Papers.arxiv_2310_12160.ratFuncEval`, `ratFuncDefinedAt`: real evaluation of a univariate
  rational function `r : RatFunc ℝ` and non-vanishing of its reduced denominator.
* `Papers.arxiv_2310_12160.bivariateRatCompose`: algebraic composition
  `(P(rx, ry) / Q(rx, ry)) * dx` in `RatFunc ℝ`.
* `Papers.arxiv_2310_12160.intervalIntegral_sqrt_quadratic_eq_ratFunc`: reduction of
  `∫ x in x(t₀)..x(t₁), R(x, √(a x² + b x + c))` to `∫ t in t₀..t₁, R̃(t)` for a rational
  function `R̃ : RatFunc ℝ` along any rational parameterization of `Q_{abc}`.
* `Papers.arxiv_2310_12160.bivariateRatEval_sqrt_eq_ratFunc_of_discrim_zero`: Section 2.4
  rationality when `Δ = 0`.

## Source correspondence

* `CJ-Euler-substitutions-arxiv.tex` (`arXiv:2310.12160v1`), Sec. 1 Eq. `\label{Rxy}`,
  `\label{y}`, and Sec. 2.4 (`Δ = 0` remark).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_12160

open scoped nonZeroDivisors Polynomial

/-! ### Bivariate rational evaluation and `RatFunc ℝ` evaluation API -/

/-- Evaluation of a bivariate rational function `P(x, y) / Q(x, y)` specified as a quotient of
two polynomials `P, Q : MvPolynomial (Fin 2) ℝ`. -/
def bivariateRatEval (P Q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  MvPolynomial.eval ![x, y] P / MvPolynomial.eval ![x, y] Q

lemma bivariateRatEval_def (P Q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    bivariateRatEval P Q x y = MvPolynomial.eval ![x, y] P / MvPolynomial.eval ![x, y] Q :=
  rfl

/-- Evaluation of a univariate rational function `r : RatFunc ℝ` at `t : ℝ`, using its reduced
coprime numerator and denominator. -/
def ratFuncEval (r : RatFunc ℝ) (t : ℝ) : ℝ :=
  RatFunc.eval (RingHom.id ℝ) t r

lemma ratFuncEval_def (r : RatFunc ℝ) (t : ℝ) :
    ratFuncEval r t = RatFunc.eval (RingHom.id ℝ) t r :=
  rfl

/-- Predicate expressing that `r : RatFunc ℝ` has a non-vanishing reduced denominator at `t : ℝ`. -/
def ratFuncDefinedAt (r : RatFunc ℝ) (t : ℝ) : Prop :=
  (RatFunc.denom r).eval t ≠ 0

lemma ratFuncDefinedAt_def (r : RatFunc ℝ) (t : ℝ) :
    ratFuncDefinedAt r t ↔ (RatFunc.denom r).eval t ≠ 0 :=
  Iff.rfl

private lemma eval_ne_zero_of_dvd {p q : ℝ[X]} (hdvd : p ∣ q) {t : ℝ} (hq : q.eval t ≠ 0) :
    p.eval t ≠ 0 := by
  intro hp
  rcases hdvd with ⟨k, rfl⟩
  exact hq (by simp [hp])

@[simp]
lemma ratFuncDefinedAt_zero (t : ℝ) : ratFuncDefinedAt 0 t := by
  simp [ratFuncDefinedAt_def]

@[simp]
lemma ratFuncEval_zero (t : ℝ) : ratFuncEval 0 t = 0 := by
  simp [ratFuncEval_def]

@[simp]
lemma ratFuncDefinedAt_one (t : ℝ) : ratFuncDefinedAt 1 t := by
  simp [ratFuncDefinedAt_def]

@[simp]
lemma ratFuncEval_one (t : ℝ) : ratFuncEval 1 t = 1 := by
  simp [ratFuncEval_def]

@[simp]
lemma ratFuncDefinedAt_C (c t : ℝ) : ratFuncDefinedAt (RatFunc.C c) t := by
  simp [ratFuncDefinedAt_def]

@[simp]
lemma ratFuncEval_C (c t : ℝ) : ratFuncEval (RatFunc.C c) t = c := by
  simp [ratFuncEval_def]

@[simp]
lemma ratFuncDefinedAt_X (t : ℝ) : ratFuncDefinedAt (RatFunc.X : RatFunc ℝ) t := by
  simp [ratFuncDefinedAt_def]

@[simp]
lemma ratFuncEval_X (t : ℝ) : ratFuncEval (RatFunc.X : RatFunc ℝ) t = t := by
  simp [ratFuncEval_def]

lemma ratFuncDefinedAt_algebraMap (p : ℝ[X]) (t : ℝ) :
    ratFuncDefinedAt (algebraMap ℝ[X] (RatFunc ℝ) p) t := by
  simp [ratFuncDefinedAt_def]

@[simp]
lemma ratFuncEval_algebraMap (p : ℝ[X]) (t : ℝ) :
    ratFuncEval (algebraMap ℝ[X] (RatFunc ℝ) p) t = p.eval t := by
  rw [ratFuncEval_def, RatFunc.eval_algebraMap]
  simp

lemma ratFuncDefinedAt_algebraMap_div (p : ℝ[X]) {q : ℝ[X]} {t : ℝ} (hq : q.eval t ≠ 0) :
    ratFuncDefinedAt (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) t := by
  rw [ratFuncDefinedAt_def]
  exact eval_ne_zero_of_dvd (RatFunc.denom_div_dvd p q) hq

theorem ratFuncEval_algebraMap_div (p : ℝ[X]) {q : ℝ[X]} {t : ℝ} (hq : q.eval t ≠ 0) :
    ratFuncEval (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) t =
      p.eval t / q.eval t := by
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  set r : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
  have hmul : r.num * q = p * r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have hev := congrArg (Polynomial.eval t) hmul
  simp only [Polynomial.eval_mul] at hev
  have hrd : r.denom.eval t ≠ 0 := ratFuncDefinedAt_algebraMap_div p hq
  rw [ratFuncEval_def, RatFunc.eval]
  change r.num.eval t / r.denom.eval t = p.eval t / q.eval t
  rw [div_eq_div_iff hrd hq]
  exact hev

lemma ratFuncDefinedAt_add {r₁ r₂ : RatFunc ℝ} {t : ℝ}
    (h₁ : ratFuncDefinedAt r₁ t) (h₂ : ratFuncDefinedAt r₂ t) :
    ratFuncDefinedAt (r₁ + r₂) t := by
  rw [ratFuncDefinedAt_def] at h₁ h₂ ⊢
  exact eval_ne_zero_of_dvd (RatFunc.denom_add_dvd r₁ r₂)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero h₁ h₂)

lemma ratFuncEval_add {r₁ r₂ : RatFunc ℝ} {t : ℝ}
    (h₁ : ratFuncDefinedAt r₁ t) (h₂ : ratFuncDefinedAt r₂ t) :
    ratFuncEval (r₁ + r₂) t = ratFuncEval r₁ t + ratFuncEval r₂ t := by
  rw [ratFuncEval_def, ratFuncEval_def, ratFuncEval_def]
  exact RatFunc.eval_add (RingHom.id ℝ) t (by simpa [ratFuncDefinedAt_def] using h₁)
    (by simpa [ratFuncDefinedAt_def] using h₂)

lemma ratFuncDefinedAt_neg {r : RatFunc ℝ} {t : ℝ} (h : ratFuncDefinedAt r t) :
    ratFuncDefinedAt (-r) t := by
  have hr : -r = algebraMap ℝ[X] (RatFunc ℝ) (-r.num) / algebraMap ℝ[X] (RatFunc ℝ) r.denom := by
    rw [map_neg, neg_div, RatFunc.num_div_denom]
  rw [hr]
  exact ratFuncDefinedAt_algebraMap_div (-r.num) (by simpa [ratFuncDefinedAt_def] using h)

lemma ratFuncEval_neg {r : RatFunc ℝ} {t : ℝ} (h : ratFuncDefinedAt r t) :
    ratFuncEval (-r) t = -ratFuncEval r t := by
  have hr : -r = algebraMap ℝ[X] (RatFunc ℝ) (-r.num) / algebraMap ℝ[X] (RatFunc ℝ) r.denom := by
    rw [map_neg, neg_div, RatFunc.num_div_denom]
  rw [hr, ratFuncEval_algebraMap_div (-r.num) (by simpa [ratFuncDefinedAt_def] using h),
    Polynomial.eval_neg, neg_div, ratFuncEval_def, RatFunc.eval]
  rfl

lemma ratFuncDefinedAt_sub {r₁ r₂ : RatFunc ℝ} {t : ℝ}
    (h₁ : ratFuncDefinedAt r₁ t) (h₂ : ratFuncDefinedAt r₂ t) :
    ratFuncDefinedAt (r₁ - r₂) t := by
  rw [sub_eq_add_neg]
  exact ratFuncDefinedAt_add h₁ (ratFuncDefinedAt_neg h₂)

lemma ratFuncEval_sub {r₁ r₂ : RatFunc ℝ} {t : ℝ}
    (h₁ : ratFuncDefinedAt r₁ t) (h₂ : ratFuncDefinedAt r₂ t) :
    ratFuncEval (r₁ - r₂) t = ratFuncEval r₁ t - ratFuncEval r₂ t := by
  rw [sub_eq_add_neg, ratFuncEval_add h₁ (ratFuncDefinedAt_neg h₂), ratFuncEval_neg h₂,
    sub_eq_add_neg]

lemma ratFuncDefinedAt_mul {r₁ r₂ : RatFunc ℝ} {t : ℝ}
    (h₁ : ratFuncDefinedAt r₁ t) (h₂ : ratFuncDefinedAt r₂ t) :
    ratFuncDefinedAt (r₁ * r₂) t := by
  rw [ratFuncDefinedAt_def] at h₁ h₂ ⊢
  exact eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd r₁ r₂)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero h₁ h₂)

lemma ratFuncEval_mul {r₁ r₂ : RatFunc ℝ} {t : ℝ}
    (h₁ : ratFuncDefinedAt r₁ t) (h₂ : ratFuncDefinedAt r₂ t) :
    ratFuncEval (r₁ * r₂) t = ratFuncEval r₁ t * ratFuncEval r₂ t := by
  rw [ratFuncEval_def, ratFuncEval_def, ratFuncEval_def]
  exact RatFunc.eval_mul (RingHom.id ℝ) t (by simpa [ratFuncDefinedAt_def] using h₁)
    (by simpa [ratFuncDefinedAt_def] using h₂)

lemma ratFuncDefinedAt_inv {r : RatFunc ℝ} {t : ℝ}
    (hr : ratFuncDefinedAt r t) (hne : ratFuncEval r t ≠ 0) :
    ratFuncDefinedAt r⁻¹ t := by
  have _ := hr
  have hnum : r.num.eval t ≠ 0 := by
    intro h0
    apply hne
    rw [ratFuncEval_def, RatFunc.eval]
    change r.num.eval t / r.denom.eval t = 0
    rw [h0, zero_div]
  have hinv : r⁻¹ = algebraMap ℝ[X] (RatFunc ℝ) r.denom / algebraMap ℝ[X] (RatFunc ℝ) r.num := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [inv_div]
  rw [hinv]
  exact ratFuncDefinedAt_algebraMap_div r.denom hnum

lemma ratFuncEval_inv {r : RatFunc ℝ} {t : ℝ}
    (hr : ratFuncDefinedAt r t) (hne : ratFuncEval r t ≠ 0) :
    ratFuncEval r⁻¹ t = (ratFuncEval r t)⁻¹ := by
  have hr0 : r ≠ 0 := by
    intro h0
    subst h0
    exact hne (ratFuncEval_zero t)
  have hinv := ratFuncDefinedAt_inv hr hne
  have hprod : ratFuncEval r t * ratFuncEval r⁻¹ t = 1 := by
    rw [← ratFuncEval_mul hr hinv, mul_inv_cancel₀ hr0, ratFuncEval_one]
  exact eq_inv_of_mul_eq_one_right hprod

lemma ratFuncDefinedAt_div {r₁ r₂ : RatFunc ℝ} {t : ℝ}
    (h₁ : ratFuncDefinedAt r₁ t) (h₂ : ratFuncDefinedAt r₂ t) (hne : ratFuncEval r₂ t ≠ 0) :
    ratFuncDefinedAt (r₁ / r₂) t := by
  rw [div_eq_mul_inv]
  exact ratFuncDefinedAt_mul h₁ (ratFuncDefinedAt_inv h₂ hne)

lemma ratFuncEval_div {r₁ r₂ : RatFunc ℝ} {t : ℝ}
    (h₁ : ratFuncDefinedAt r₁ t) (h₂ : ratFuncDefinedAt r₂ t) (hne : ratFuncEval r₂ t ≠ 0) :
    ratFuncEval (r₁ / r₂) t = ratFuncEval r₁ t / ratFuncEval r₂ t := by
  rw [div_eq_mul_inv, ratFuncEval_mul h₁ (ratFuncDefinedAt_inv h₂ hne), ratFuncEval_inv h₂ hne,
    div_eq_mul_inv]

/-- Continuity of `ratFuncEval r` on any set where `ratFuncDefinedAt r` holds. -/
theorem continuousOn_ratFuncEval {s : Set ℝ} {r : RatFunc ℝ}
    (hr : ∀ t ∈ s, ratFuncDefinedAt r t) :
    ContinuousOn (ratFuncEval r) s := by
  have heq : ratFuncEval r = fun t => r.num.eval t / r.denom.eval t := by
    ext t
    rfl
  rw [heq]
  exact (Polynomial.continuousOn (p := r.num)).div (Polynomial.continuousOn (p := r.denom))
    fun t ht => hr t ht

/-! ### Composition of bivariate rational functions with rational parameterizations -/

/-- Substitution of univariate rational functions `(rx, ry)` and derivative `dx` into a bivariate
rational function `P(x, y) / Q(x, y)`, yielding a univariate rational function in `RatFunc ℝ`. -/
def bivariateRatCompose (P Q : MvPolynomial (Fin 2) ℝ)
    (rx ry dx : RatFunc ℝ) : RatFunc ℝ :=
  (MvPolynomial.aeval ![rx, ry] P / MvPolynomial.aeval ![rx, ry] Q) * dx

lemma bivariateRatCompose_def (P Q : MvPolynomial (Fin 2) ℝ) (rx ry dx : RatFunc ℝ) :
    bivariateRatCompose P Q rx ry dx =
      (MvPolynomial.aeval ![rx, ry] P / MvPolynomial.aeval ![rx, ry] Q) * dx :=
  rfl

/-- Evaluating a bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` on `(rx, ry)` preserves
well-definedness at `t` and commutes with `ratFuncEval`. -/
theorem mvPolynomial_eval_ratFunc {rx ry : RatFunc ℝ} {t : ℝ}
    (hx : ratFuncDefinedAt rx t) (hy : ratFuncDefinedAt ry t) (P : MvPolynomial (Fin 2) ℝ) :
    ratFuncDefinedAt (MvPolynomial.aeval ![rx, ry] P) t ∧
      ratFuncEval (MvPolynomial.aeval ![rx, ry] P) t =
        MvPolynomial.eval ![ratFuncEval rx t, ratFuncEval ry t] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, RatFunc.algebraMap_eq_C, MvPolynomial.eval_C]
    exact ⟨ratFuncDefinedAt_C a t, ratFuncEval_C a t⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨ratFuncDefinedAt_add hp.1 hq.1,
      by rw [ratFuncEval_add hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact ⟨ratFuncDefinedAt_mul hp.1 hx, by rw [ratFuncEval_mul hp.1 hx, hp.2]⟩
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨ratFuncDefinedAt_mul hp.1 hy, by rw [ratFuncEval_mul hp.1 hy, hp.2]⟩

/-- `bivariateRatCompose P Q rx ry dx` is defined at `t` and evaluates to
`bivariateRatEval P Q (ratFuncEval rx t) (ratFuncEval ry t) * ratFuncEval dx t` whenever `rx, ry,
dx` are defined at `t` and the denominator `Q` does not vanish at `(ratFuncEval rx t,
ratFuncEval ry t)`. -/
theorem bivariateRatCompose_definedAt_and_eval (P Q : MvPolynomial (Fin 2) ℝ)
    {rx ry dx : RatFunc ℝ} {t : ℝ} (hx : ratFuncDefinedAt rx t) (hy : ratFuncDefinedAt ry t)
    (hdx : ratFuncDefinedAt dx t)
    (hQ : MvPolynomial.eval ![ratFuncEval rx t, ratFuncEval ry t] Q ≠ 0) :
    ratFuncDefinedAt (bivariateRatCompose P Q rx ry dx) t ∧
      ratFuncEval (bivariateRatCompose P Q rx ry dx) t =
        bivariateRatEval P Q (ratFuncEval rx t) (ratFuncEval ry t) * ratFuncEval dx t := by
  have hP := mvPolynomial_eval_ratFunc hx hy P
  have hQev := mvPolynomial_eval_ratFunc hx hy Q
  have hQne : ratFuncEval (MvPolynomial.aeval ![rx, ry] Q) t ≠ 0 := by
    rw [hQev.2]
    exact hQ
  have hdiv_def := ratFuncDefinedAt_div hP.1 hQev.1 hQne
  have hdiv_eval :
      ratFuncEval (MvPolynomial.aeval ![rx, ry] P / MvPolynomial.aeval ![rx, ry] Q) t =
        bivariateRatEval P Q (ratFuncEval rx t) (ratFuncEval ry t) := by
    rw [ratFuncEval_div hP.1 hQev.1 hQne, hP.2, hQev.2, bivariateRatEval_def]
  rw [bivariateRatCompose_def]
  exact ⟨ratFuncDefinedAt_mul hdiv_def hdx,
    by rw [ratFuncEval_mul hdiv_def hdx, hdiv_eval]⟩

/-- Continuity of `bivariateRatEval P Q (x u) (y u)` on a set where `x, y` are continuous and
the denominator `Q(x u, y u)` never vanishes. -/
theorem continuousOn_bivariateRatEval (P Q : MvPolynomial (Fin 2) ℝ)
    {s : Set ℝ} {x y : ℝ → ℝ} (hx : ContinuousOn x s) (hy : ContinuousOn y s)
    (hQ : ∀ u ∈ s, MvPolynomial.eval ![x u, y u] Q ≠ 0) :
    ContinuousOn (fun u => bivariateRatEval P Q (x u) (y u)) s := by
  have hpair : ContinuousOn (fun u => ![x u, y u]) s := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hnum : ContinuousOn (fun u => MvPolynomial.eval ![x u, y u] P) s :=
    (MvPolynomial.continuous_eval P).comp_continuousOn hpair
  have hden : ContinuousOn (fun u => MvPolynomial.eval ![x u, y u] Q) s :=
    (MvPolynomial.continuous_eval Q).comp_continuousOn hpair
  exact hnum.div hden hQ

/-! ### General change-of-variables reduction to `RatFunc ℝ` integrals -/

/-- Rational integral reduction along a rational parameterization `(rx, ry)` of the conic
`y ^ 2 = a x ^ 2 + b x + c` on the upper branch `y ≥ 0`: transforms
`∫ u in x(t₀)..x(t₁), (P/Q)(u, √(a u² + b u + c))` into the rational integral
`∫ t in t₀..t₁, ratFuncEval (bivariateRatCompose P Q rx ry dx) t`. -/
theorem intervalIntegral_sqrt_quadratic_eq_ratFunc {a b c t₀ t₁ : ℝ}
    (P Q : MvPolynomial (Fin 2) ℝ) {rx ry dx : RatFunc ℝ}
    (hx_def : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncDefinedAt rx t)
    (hy_def : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncDefinedAt ry t)
    (hdx_def : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncDefinedAt dx t)
    (hderiv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (ratFuncEval rx) (ratFuncEval dx t) t)
    (hy_nonneg : ∀ t ∈ Set.uIcc t₀ t₁, 0 ≤ ratFuncEval ry t)
    (hy_sq : ∀ t ∈ Set.uIcc t₀ t₁,
      ratFuncEval ry t ^ 2 = quadraticPoly a b c (ratFuncEval rx t))
    (hQ : ∀ t ∈ Set.uIcc t₀ t₁,
      MvPolynomial.eval ![ratFuncEval rx t, ratFuncEval ry t] Q ≠ 0) :
    ∫ u in ratFuncEval rx t₀..ratFuncEval rx t₁,
        bivariateRatEval P Q u √(quadraticPoly a b c u) =
      ∫ t in t₀..t₁, ratFuncEval (bivariateRatCompose P Q rx ry dx) t := by
  have hdx_cont : ContinuousOn (ratFuncEval dx) (Set.uIcc t₀ t₁) :=
    continuousOn_ratFuncEval hdx_def
  have hsqrt_eq : ∀ t ∈ Set.uIcc t₀ t₁,
      √(quadraticPoly a b c (ratFuncEval rx t)) = ratFuncEval ry t := fun t ht => by
    rw [← hy_sq t ht, Real.sqrt_sq (hy_nonneg t ht)]
  have hQ_img : ∀ u ∈ (ratFuncEval rx) '' Set.uIcc t₀ t₁,
      MvPolynomial.eval ![u, √(quadraticPoly a b c u)] Q ≠ 0 := by
    rintro u ⟨t, ht, rfl⟩
    rw [hsqrt_eq t ht]
    exact hQ t ht
  have hpoly_cont : Continuous fun u => √(quadraticPoly a b c u) := by
    rw [show (fun u => √(quadraticPoly a b c u)) = fun u => √(a * u ^ 2 + b * u + c) by
      ext u; rw [quadraticPoly_def]]
    exact Real.continuous_sqrt.comp (by fun_prop)
  have hg_cont : ContinuousOn (fun u => bivariateRatEval P Q u √(quadraticPoly a b c u))
      ((ratFuncEval rx) '' Set.uIcc t₀ t₁) :=
    continuousOn_bivariateRatEval P Q continuous_id.continuousOn hpoly_cont.continuousOn hQ_img
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hdx_cont hg_cont
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht => ?_
  dsimp only [Function.comp_apply]
  have hcomp := (bivariateRatCompose_definedAt_and_eval P Q (hx_def t ht)
    (hy_def t ht) (hdx_def t ht) (hQ t ht)).2
  rw [hsqrt_eq t ht, hcomp]

/-- Rational integral reduction on the lower branch `y ≤ 0` of `y ^ 2 = a x ^ 2 + b x + c`:
since `√(a x² + b x + c) = -y(t)`, substituting `-ry` gives a rational integrand in `RatFunc ℝ`.
-/
theorem intervalIntegral_sqrt_quadratic_eq_ratFunc_of_nonpos {a b c t₀ t₁ : ℝ}
    (P Q : MvPolynomial (Fin 2) ℝ) {rx ry dx : RatFunc ℝ}
    (hx_def : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncDefinedAt rx t)
    (hy_def : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncDefinedAt ry t)
    (hdx_def : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncDefinedAt dx t)
    (hderiv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (ratFuncEval rx) (ratFuncEval dx t) t)
    (hy_nonpos : ∀ t ∈ Set.uIcc t₀ t₁, ratFuncEval ry t ≤ 0)
    (hy_sq : ∀ t ∈ Set.uIcc t₀ t₁,
      ratFuncEval ry t ^ 2 = quadraticPoly a b c (ratFuncEval rx t))
    (hQ : ∀ t ∈ Set.uIcc t₀ t₁,
      MvPolynomial.eval ![ratFuncEval rx t, -ratFuncEval ry t] Q ≠ 0) :
    ∫ u in ratFuncEval rx t₀..ratFuncEval rx t₁,
        bivariateRatEval P Q u √(quadraticPoly a b c u) =
      ∫ t in t₀..t₁, ratFuncEval (bivariateRatCompose P Q rx (-ry) dx) t := by
  refine intervalIntegral_sqrt_quadratic_eq_ratFunc P Q hx_def
    (fun t ht => ratFuncDefinedAt_neg (hy_def t ht)) hdx_def hderiv ?_ ?_ ?_
  · intro t ht
    rw [ratFuncEval_neg (hy_def t ht)]
    linarith [hy_nonpos t ht]
  · intro t ht
    rw [ratFuncEval_neg (hy_def t ht), neg_sq]
    exact hy_sq t ht
  · intro t ht
    rw [ratFuncEval_neg (hy_def t ht)]
    exact hQ t ht

/-- Degenerate discriminant `Δ = 0` (`a > 0`) case from Section 2.4: on `x ≥ p` (resp. `x ≤ p`),
`√(a x² + b x + c)` is linear in `x`, so `bivariateRatEval P Q x √(a x² + b x + c)` is already a
univariate rational function of `x` in `RatFunc ℝ`. -/
theorem bivariateRatEval_sqrt_eq_ratFunc_of_discrim_zero {a b c : ℝ}
    (ha : 0 < a) (hd : discrim a b c = 0) (P Q : MvPolynomial (Fin 2) ℝ) :
    let p := conicCenterX a b
    let Rpos := bivariateRatCompose P Q RatFunc.X
      (RatFunc.C (√a) * (RatFunc.X - RatFunc.C p)) 1
    let Rneg := bivariateRatCompose P Q RatFunc.X
      (RatFunc.C (-√a) * (RatFunc.X - RatFunc.C p)) 1
    (∀ x : ℝ, p ≤ x → MvPolynomial.eval ![x, √(quadraticPoly a b c x)] Q ≠ 0 →
      bivariateRatEval P Q x √(quadraticPoly a b c x) = ratFuncEval Rpos x) ∧
      (∀ x : ℝ, x ≤ p → MvPolynomial.eval ![x, √(quadraticPoly a b c x)] Q ≠ 0 →
        bivariateRatEval P Q x √(quadraticPoly a b c x) = ratFuncEval Rneg x) := by
  intro p Rpos Rneg
  have hsq : ∀ x : ℝ, quadraticPoly a b c x = (√a * (x - p)) ^ 2 := fun x => by
    rw [quadraticPoly_eq_vertex_form ha.ne', conicVertexSqY_def, hd, neg_zero, zero_div, add_zero,
      mul_pow, Real.sq_sqrt ha.le]
  constructor
  · intro x hpx hQ
    have hlin : √(quadraticPoly a b c x) = √a * (x - p) := by
      rw [hsq x, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr hpx))]
    have hy_def : ratFuncDefinedAt (RatFunc.C (√a) * (RatFunc.X - RatFunc.C p)) x :=
      ratFuncDefinedAt_mul (ratFuncDefinedAt_C _ _)
        (ratFuncDefinedAt_sub (ratFuncDefinedAt_X x) (ratFuncDefinedAt_C _ _))
    have hy_ev : ratFuncEval (RatFunc.C (√a) * (RatFunc.X - RatFunc.C p)) x = √a * (x - p) := by
      rw [ratFuncEval_mul (ratFuncDefinedAt_C _ _)
        (ratFuncDefinedAt_sub (ratFuncDefinedAt_X x) (ratFuncDefinedAt_C _ _)),
        ratFuncEval_C, ratFuncEval_sub (ratFuncDefinedAt_X x) (ratFuncDefinedAt_C _ _),
        ratFuncEval_X, ratFuncEval_C]
    have hcomp := (bivariateRatCompose_definedAt_and_eval P Q (ratFuncDefinedAt_X x)
      hy_def (ratFuncDefinedAt_one x) (by
        rw [ratFuncEval_X, hy_ev, ← hlin]
        exact hQ)).2
    rw [ratFuncEval_X, hy_ev, ratFuncEval_one, mul_one, ← hlin] at hcomp
    exact hcomp.symm
  · intro x hxp hQ
    have hlin : √(quadraticPoly a b c x) = -√a * (x - p) := by
      have hnonneg : 0 ≤ -√a * (x - p) := by
        have h1 : 0 ≤ √a := Real.sqrt_nonneg a
        have h2 : x - p ≤ 0 := sub_nonpos.mpr hxp
        nlinarith
      rw [hsq x, show (√a * (x - p)) ^ 2 = (-√a * (x - p)) ^ 2 by ring, Real.sqrt_sq hnonneg]
    have hy_def : ratFuncDefinedAt (RatFunc.C (-√a) * (RatFunc.X - RatFunc.C p)) x :=
      ratFuncDefinedAt_mul (ratFuncDefinedAt_C _ _)
        (ratFuncDefinedAt_sub (ratFuncDefinedAt_X x) (ratFuncDefinedAt_C _ _))
    have hy_ev : ratFuncEval (RatFunc.C (-√a) * (RatFunc.X - RatFunc.C p)) x =
        -√a * (x - p) := by
      rw [ratFuncEval_mul (ratFuncDefinedAt_C _ _)
        (ratFuncDefinedAt_sub (ratFuncDefinedAt_X x) (ratFuncDefinedAt_C _ _)),
        ratFuncEval_C, ratFuncEval_sub (ratFuncDefinedAt_X x) (ratFuncDefinedAt_C _ _),
        ratFuncEval_X, ratFuncEval_C]
    have hcomp := (bivariateRatCompose_definedAt_and_eval P Q (ratFuncDefinedAt_X x)
      hy_def (ratFuncDefinedAt_one x) (by
        rw [ratFuncEval_X, hy_ev, ← hlin]
        exact hQ)).2
    rw [ratFuncEval_X, hy_ev, ratFuncEval_one, mul_one, ← hlin] at hcomp
    exact hcomp.symm

end Papers.arxiv_2310_12160
