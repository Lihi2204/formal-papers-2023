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
public import Papers.arxiv_2310_12160.GeneralPencil

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three classical Euler substitutions, Euler's original approach, and the τ-parameterization

This module formalizes Sections 2.1–2.4, the specializations in Sections 3.4 and 4 (`P₀ = V₁, V₂`
and `P₀ = R₁, R₂`), and Section 4.2 (the `τ`-simplification of the first Euler substitution) from
Jan L. Cieśliński and Maciej Jurgielewicz, *On geometric interpretation of Euler's substitutions*,
`arXiv:2310.12160v1`.

## Main declarations

* `Papers.arxiv_2310_12160.firstEulerX`, `firstEulerY`, `firstEulerDerivX`: the first Euler
  substitution (`a > 0`), curve membership, asymptote parallelism, inverse, and rational
  integral reduction (`integral_firstEuler_eq_ratFunc`).
* `Papers.arxiv_2310_12160.tauEulerX`, `tauEulerY`, `tauEulerDerivX`: the `τ = 2 t √a - b`
  reparameterization (Sec. 4.2), equivalence with the first Euler substitution, asymptote gap
  `y - √a (x - p) = τ / (2 √a)` (`tauEuler_mem_conicCurve_and_asymptote`), `RatFunc ℝ`
  representations (`tauEulerXRat`, `tauEulerYRat`, `tauEulerDerivXRat`), and
  `paper_tau_euler_x_counterexample`.
* `Papers.arxiv_2310_12160.secondEulerX`, `secondEulerY`: the second Euler substitution
  (`c > 0`), equivalence with `generalPencil` at `P₀ = (0, ±√c)`, inverse, and rational
  integral reduction (`integral_secondEuler_eq_ratFunc`).
* `Papers.arxiv_2310_12160.thirdEulerX`, `thirdEulerY`: the third Euler substitution
  (`a ≠ 0, Δ > 0`), equivalence with `generalPencil` at `P₀ = (x_{1,2}, 0)`, inverse, and
  rational integral reduction (`integral_thirdEuler_eq_ratFunc`).
* `Papers.arxiv_2310_12160.eulerOriginalModifiedX`, `eulerOriginalModifiedY`: Euler's original
  modified substitution `√(a x² + b x + c) = x √a - t √c` (Sec. 2.4).

## Source correspondence

* `CJ-Euler-substitutions-arxiv.tex` (`arXiv:2310.12160v1`), Sec. 2.1–2.4 (Eqs. `\label{first}`,
  `\label{second}`, `\label{third}`, `\label{Delta}`), Sec. 3.4 / Sec. 4 (`P₀ = V₁,₂`, `R₁,₂`),
  Sec. 4.2 (where line 476 writes `x = -1/(4a) (τ + Δ/τ + 2)`, repaired here to `+ 2 b`; see
  `paper_tau_euler_x_counterexample`), and Figs. `\ref{2sub-e}`, `\ref{2sub-h}`, `\ref{3sub-e}`,
  `\ref{3sub-h}`, `\ref{1sub-h}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_12160

open Filter Topology
open scoped Polynomial

/-! ### Section 2.1: First Euler substitution (`a > 0`) -/

/-- `x`-coordinate `(t² - c) / (b - ε 2 t √a)` of the first Euler substitution (`ε ∈ {1, -1}`).
-/
def firstEulerX (a b c ε t : ℝ) : ℝ :=
  (t ^ 2 - c) / (b - ε * 2 * t * √a)

lemma firstEulerX_def (a b c ε t : ℝ) :
    firstEulerX a b c ε t = (t ^ 2 - c) / (b - ε * 2 * t * √a) :=
  rfl

/-- `y`-coordinate `(-ε t² √a + t b - ε c √a) / (b - ε 2 t √a)` of the first Euler substitution.
-/
def firstEulerY (a b c ε t : ℝ) : ℝ :=
  (-ε * t ^ 2 * √a + t * b - ε * c * √a) / (b - ε * 2 * t * √a)

lemma firstEulerY_def (a b c ε t : ℝ) :
    firstEulerY a b c ε t = (-ε * t ^ 2 * √a + t * b - ε * c * √a) / (b - ε * 2 * t * √a) :=
  rfl

/-- Derivative `dx/dt = 2 y(t) / (b - ε 2 t √a)` of the first Euler substitution. -/
def firstEulerDerivX (a b c ε t : ℝ) : ℝ :=
  2 * (-ε * t ^ 2 * √a + t * b - ε * c * √a) / (b - ε * 2 * t * √a) ^ 2

lemma firstEulerDerivX_def (a b c ε t : ℝ) :
    firstEulerDerivX a b c ε t =
      2 * (-ε * t ^ 2 * √a + t * b - ε * c * √a) / (b - ε * 2 * t * √a) ^ 2 :=
  rfl

/-- Denominator polynomial `b - ε 2 √a t` for the first Euler substitution. -/
def firstEulerDenom (a b ε : ℝ) : ℝ[X] :=
  Polynomial.C b - Polynomial.C (ε * 2 * √a) * Polynomial.X

/-- Rational-function representations in `RatFunc ℝ` for the first Euler substitution. -/
def firstEulerXRat (a b c ε : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 2 - Polynomial.C c) /
    algebraMap ℝ[X] (RatFunc ℝ) (firstEulerDenom a b ε)

/-- Rational-function representation of `firstEulerY` in `RatFunc ℝ`. -/
def firstEulerYRat (a b c ε : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ)
      (Polynomial.C (-ε * √a) * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X -
        Polynomial.C (ε * c * √a)) /
    algebraMap ℝ[X] (RatFunc ℝ) (firstEulerDenom a b ε)

/-- Rational-function representation of `firstEulerDerivX` in `RatFunc ℝ`. -/
def firstEulerDerivXRat (a b c ε : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ)
      (Polynomial.C 2 * (Polynomial.C (-ε * √a) * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X - Polynomial.C (ε * c * √a))) /
    algebraMap ℝ[X] (RatFunc ℝ) (firstEulerDenom a b ε ^ 2)

@[simp]
lemma firstEulerDenom_eval (a b ε t : ℝ) :
    (firstEulerDenom a b ε).eval t = b - ε * 2 * t * √a := by
  simp only [firstEulerDenom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

lemma firstEulerXRat_definedAt (a b c ε : ℝ) {t : ℝ} (ht : b - ε * 2 * t * √a ≠ 0) :
    ratFuncDefinedAt (firstEulerXRat a b c ε) t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa using ht)

@[simp]
lemma firstEulerXRat_eval (a b c ε : ℝ) {t : ℝ} (ht : b - ε * 2 * t * √a ≠ 0) :
    ratFuncEval (firstEulerXRat a b c ε) t = firstEulerX a b c ε t := by
  rw [firstEulerXRat, ratFuncEval_algebraMap_div _ (by simpa using ht), firstEulerX_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    firstEulerDenom_eval]

lemma firstEulerYRat_definedAt (a b c ε : ℝ) {t : ℝ} (ht : b - ε * 2 * t * √a ≠ 0) :
    ratFuncDefinedAt (firstEulerYRat a b c ε) t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa using ht)

@[simp]
lemma firstEulerYRat_eval (a b c ε : ℝ) {t : ℝ} (ht : b - ε * 2 * t * √a ≠ 0) :
    ratFuncEval (firstEulerYRat a b c ε) t = firstEulerY a b c ε t := by
  rw [firstEulerYRat, ratFuncEval_algebraMap_div _ (by simpa using ht), firstEulerY_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, firstEulerDenom_eval]
  ring

lemma firstEulerDerivXRat_definedAt (a b c ε : ℝ) {t : ℝ} (ht : b - ε * 2 * t * √a ≠ 0) :
    ratFuncDefinedAt (firstEulerDerivXRat a b c ε) t :=
  ratFuncDefinedAt_algebraMap_div _ (by simp [pow_ne_zero 2 ht])

@[simp]
lemma firstEulerDerivXRat_eval (a b c ε : ℝ) {t : ℝ} (ht : b - ε * 2 * t * √a ≠ 0) :
    ratFuncEval (firstEulerDerivXRat a b c ε) t = firstEulerDerivX a b c ε t := by
  rw [firstEulerDerivXRat, ratFuncEval_algebraMap_div _ (by simp [pow_ne_zero 2 ht]),
    firstEulerDerivX_def]
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, firstEulerDenom_eval]
  ring

/-- The first Euler substitution `(firstEulerX, firstEulerY)` satisfies `y = ε x √a + t`,
lies on `Q_{abc}`, and has `firstEulerDerivX = 2 * y / (b - ε 2 t √a)`. -/
theorem firstEuler_mem_conicCurve_and_line {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) {ε t : ℝ}
    (hε : ε = 1 ∨ ε = -1) (ht : b - ε * 2 * t * √a ≠ 0) :
    (firstEulerX a b c ε t, firstEulerY a b c ε t) ∈ conicCurve a b c ∧
      firstEulerY a b c ε t = ε * firstEulerX a b c ε t * √a + t ∧
      firstEulerDerivX a b c ε t = 2 * firstEulerY a b c ε t / (b - ε * 2 * t * √a) := by
  have hεsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hasq : √a ^ 2 = a := Real.sq_sqrt ha
  have hline : firstEulerY a b c ε t = ε * firstEulerX a b c ε t * √a + t := by
    rw [firstEulerY_def, firstEulerX_def, ← sub_eq_iff_eq_add, div_sub' ht]
    calc
      _ = (ε * (t ^ 2 - c) * √a) / (b - ε * 2 * t * √a) := by congr 1; ring
      _ = ε * ((t ^ 2 - c) / (b - ε * 2 * t * √a)) * √a := by ring
  refine ⟨?_, hline, ?_⟩
  · rw [mem_conicCurve_iff, quadraticPoly_def, hline]
    have hx := firstEulerX_def a b c ε t
    set x := firstEulerX a b c ε t
    have hlin2 : x * (b - ε * 2 * t * √a) = t ^ 2 - c := by
      rw [hx, div_mul_cancel₀ _ ht]
    have hexp : (ε * x * √a + t) ^ 2 - (a * x ^ 2 + b * x + c) =
        x ^ 2 * (ε ^ 2 * √a ^ 2 - a) - x * (b - ε * 2 * t * √a) + (t ^ 2 - c) := by
      ring
    have hzero : (ε * x * √a + t) ^ 2 - (a * x ^ 2 + b * x + c) = 0 := by
      rw [hexp, hεsq, hasq, hlin2]
      ring
    exact sub_eq_zero.mp hzero
  · rw [firstEulerDerivX_def, firstEulerY_def]
    field_simp

/-- Inverse of the first Euler substitution: any `(x, y) ∈ Q_{abc}` with `0 ≤ a` and
`t = y - ε x √a` has `b - ε 2 t √a ≠ 0` whenever `Δ ≠ 0`, and recovers `(x, y)`. -/
theorem firstEuler_of_mem_conicCurve {a b c x y ε : ℝ} (ha : 0 ≤ a) (hε : ε = 1 ∨ ε = -1)
    (hmem : (x, y) ∈ conicCurve a b c) (hd : discrim a b c ≠ 0) :
    let t := y - ε * x * √a
    b - ε * 2 * t * √a ≠ 0 ∧ x = firstEulerX a b c ε t ∧ y = firstEulerY a b c ε t := by
  intro t
  have hεsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hasq : √a ^ 2 = a := Real.sq_sqrt ha
  have hsqa : ε ^ 2 * √a ^ 2 = a := by rw [hεsq, hasq, one_mul]
  rw [mem_conicCurve_iff, quadraticPoly_def] at hmem
  have ht_ne : b - ε * 2 * t * √a ≠ 0 := by
    intro h0
    have hlin : 2 * ε * y * √a = 2 * a * x + b := by
      dsimp [t] at h0
      linear_combination -h0 + 2 * x * hsqa
    have hsq : (2 * ε * y * √a) ^ 2 = (2 * a * x + b) ^ 2 := congrArg (· ^ 2) hlin
    apply hd
    rw [discrim]
    linear_combination -hsq + 4 * a * hmem + 4 * y ^ 2 * hsqa
  have hx : x = firstEulerX a b c ε t := by
    rw [firstEulerX_def, eq_div_iff ht_ne]
    dsimp [t]
    have heq : x * (b - ε * 2 * (y - ε * x * √a) * √a) - ((y - ε * x * √a) ^ 2 - c) =
        -(y ^ 2 - (a * x ^ 2 + b * x + c)) + x ^ 2 * (ε ^ 2 * √a ^ 2 - a) := by ring
    rw [hsqa, sub_self, mul_zero, add_zero, hmem, sub_self, neg_zero] at heq
    exact sub_eq_zero.mp heq
  have hy : y = firstEulerY a b c ε t := by
    have hline := (firstEuler_mem_conicCurve_and_line ha b c hε ht_ne).2.1
    rw [← hx] at hline
    dsimp [t] at hline ⊢
    linarith
  exact ⟨ht_ne, hx, hy⟩

/-- Derivative of `firstEulerX` and rational reduction of `∫ R(x, √(a x² + b x + c)) dx` to
`RatFunc ℝ` via the first Euler substitution (`0 ≤ a`). -/
theorem hasDerivAt_firstEulerX {a b c ε t : ℝ} (ht : b - ε * 2 * t * √a ≠ 0) :
    HasDerivAt (firstEulerX a b c ε) (firstEulerDerivX a b c ε t) t := by
  have hnum : HasDerivAt (fun s => s ^ 2 - c) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).sub_const c using 1
    ring
  have hden : HasDerivAt (fun s => b - ε * 2 * s * √a) (-(ε * 2 * √a)) t := by
    have h1 := ((hasDerivAt_id t).const_mul (ε * 2 * √a)).const_sub b
    refine (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp; ring)).congr_deriv ?_
    ring
  have hdiv : HasDerivAt (firstEulerX a b c ε)
      (((2 * t * (b - ε * 2 * t * √a) - (t ^ 2 - c) * (-(ε * 2 * √a))) /
        (b - ε * 2 * t * √a) ^ 2)) t := by
    change HasDerivAt (fun s => (s ^ 2 - c) / (b - ε * 2 * s * √a)) _ t
    exact hnum.div hden ht
  refine hdiv.congr_deriv ?_
  rw [firstEulerDerivX_def]
  field_simp
  ring

/-- Integral reduction for the first Euler substitution into `RatFunc ℝ`. -/
theorem integral_firstEuler_eq_ratFunc {a b c ε t₀ t₁ : ℝ} (ha : 0 ≤ a)
    (hε : ε = 1 ∨ ε = -1) (P Q : MvPolynomial (Fin 2) ℝ)
    (ht : ∀ t ∈ Set.uIcc t₀ t₁, b - ε * 2 * t * √a ≠ 0)
    (hy_nonneg : ∀ t ∈ Set.uIcc t₀ t₁, 0 ≤ firstEulerY a b c ε t)
    (hQ : ∀ t ∈ Set.uIcc t₀ t₁,
      MvPolynomial.eval ![firstEulerX a b c ε t, firstEulerY a b c ε t] Q ≠ 0) :
    ∫ u in firstEulerX a b c ε t₀..firstEulerX a b c ε t₁,
        bivariateRatEval P Q u √(quadraticPoly a b c u) =
      ∫ t in t₀..t₁,
        ratFuncEval (bivariateRatCompose P Q (firstEulerXRat a b c ε)
          (firstEulerYRat a b c ε) (firstEulerDerivXRat a b c ε)) t := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (ratFuncEval (firstEulerXRat a b c ε))
        (ratFuncEval (firstEulerDerivXRat a b c ε) t) t := by
    intro t ht_mem
    rw [firstEulerDerivXRat_eval a b c ε (ht t ht_mem)]
    have hnhds : ∀ᶠ s in 𝓝 t,
        ratFuncEval (firstEulerXRat a b c ε) s = firstEulerX a b c ε s := by
      have hopen : IsOpen {s : ℝ | b - ε * 2 * s * √a ≠ 0} :=
        isOpen_ne.preimage (by fun_prop)
      filter_upwards [hopen.mem_nhds (ht t ht_mem)] with s hs
      exact firstEulerXRat_eval a b c ε hs
    exact (hasDerivAt_firstEulerX (ht t ht_mem)).congr_of_eventuallyEq hnhds
  have hsub := intervalIntegral_sqrt_quadratic_eq_ratFunc (a := a) (b := b) (c := c) P Q
    (fun t h => firstEulerXRat_definedAt a b c ε (ht t h))
    (fun t h => firstEulerYRat_definedAt a b c ε (ht t h))
    (fun t h => firstEulerDerivXRat_definedAt a b c ε (ht t h))
    hderiv
    (fun t h => by rw [firstEulerYRat_eval a b c ε (ht t h)]; exact hy_nonneg t h)
    (fun t h => by
      rw [firstEulerYRat_eval a b c ε (ht t h), firstEulerXRat_eval a b c ε (ht t h)]
      exact (firstEuler_mem_conicCurve_and_line ha b c hε (ht t h)).1)
    (fun t h => by
      rw [firstEulerXRat_eval a b c ε (ht t h), firstEulerYRat_eval a b c ε (ht t h)]
      exact hQ t h)
  simpa only [firstEulerXRat_eval a b c ε (ht t₀ Set.left_mem_uIcc),
    firstEulerXRat_eval a b c ε (ht t₁ Set.right_mem_uIcc)] using hsub

/-! ### Section 4.2: τ-reparameterization of the first Euler substitution and Erratum 2 -/

/-- Corrected `x`-coordinate `-(τ + Δ / τ + 2 b) / (4 a)` under `τ = 2 t √a - b`
(Sec. 4.2, Eq. at line 476 with missing factor `b` restored). -/
def tauEulerX (a b c τ : ℝ) : ℝ :=
  -(τ + discrim a b c / τ + 2 * b) / (4 * a)

lemma tauEulerX_def (a b c τ : ℝ) :
    tauEulerX a b c τ = -(τ + discrim a b c / τ + 2 * b) / (4 * a) :=
  rfl

/-- `y`-coordinate `(τ - Δ / τ) / (4 √a)` under `τ = 2 t √a - b` (Sec. 4.2). -/
def tauEulerY (a b c τ : ℝ) : ℝ :=
  (τ - discrim a b c / τ) / (4 * √a)

lemma tauEulerY_def (a b c τ : ℝ) :
    tauEulerY a b c τ = (τ - discrim a b c / τ) / (4 * √a) :=
  rfl

/-- Derivative `dx/dτ = (Δ - τ²) / (4 a τ²)` of `tauEulerX`. -/
def tauEulerDerivX (a b c τ : ℝ) : ℝ :=
  (discrim a b c - τ ^ 2) / (4 * a * τ ^ 2)

lemma tauEulerDerivX_def (a b c τ : ℝ) :
    tauEulerDerivX a b c τ = (discrim a b c - τ ^ 2) / (4 * a * τ ^ 2) :=
  rfl

/-- Rational-function representations in `RatFunc ℝ` for the `τ`-parameterization. -/
def tauEulerXRat (a b c : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ)
      (-(Polynomial.X ^ 2 + Polynomial.C (2 * b) * Polynomial.X +
        Polynomial.C (discrim a b c))) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (4 * a) * Polynomial.X)

/-- Rational-function representation of `tauEulerY` in `RatFunc ℝ`. -/
def tauEulerYRat (a b c : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 2 - Polynomial.C (discrim a b c)) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (4 * √a) * Polynomial.X)

/-- Rational-function representation of `tauEulerDerivX` in `RatFunc ℝ`. -/
def tauEulerDerivXRat (a b c : ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (discrim a b c) - Polynomial.X ^ 2) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (4 * a) * Polynomial.X ^ 2)

lemma tauEulerXRat_definedAt {a : ℝ} (ha : a ≠ 0) (b c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ratFuncDefinedAt (tauEulerXRat a b c) τ :=
  ratFuncDefinedAt_algebraMap_div _ (by simp [mul_ne_zero (mul_ne_zero four_ne_zero ha) hτ])

@[simp]
lemma tauEulerXRat_eval {a : ℝ} (ha : a ≠ 0) (b c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ratFuncEval (tauEulerXRat a b c) τ = tauEulerX a b c τ := by
  have hden : (Polynomial.C (4 * a) * Polynomial.X).eval τ ≠ 0 := by
    simp [mul_ne_zero (mul_ne_zero four_ne_zero ha) hτ]
  rw [tauEulerXRat, ratFuncEval_algebraMap_div _ hden, tauEulerX_def]
  simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  field_simp
  ring

lemma tauEulerYRat_definedAt {a : ℝ} (ha : 0 < a) (b c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ratFuncDefinedAt (tauEulerYRat a b c) τ :=
  ratFuncDefinedAt_algebraMap_div _
    (by simp [mul_ne_zero (mul_ne_zero four_ne_zero (Real.sqrt_pos.mpr ha).ne') hτ])

@[simp]
lemma tauEulerYRat_eval {a : ℝ} (ha : 0 < a) (b c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ratFuncEval (tauEulerYRat a b c) τ = tauEulerY a b c τ := by
  have hden : (Polynomial.C (4 * √a) * Polynomial.X).eval τ ≠ 0 := by
    simp [mul_ne_zero (mul_ne_zero four_ne_zero (Real.sqrt_pos.mpr ha).ne') hτ]
  rw [tauEulerYRat, ratFuncEval_algebraMap_div _ hden, tauEulerY_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_mul]
  field_simp

lemma tauEulerDerivXRat_definedAt {a : ℝ} (ha : a ≠ 0) (b c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ratFuncDefinedAt (tauEulerDerivXRat a b c) τ :=
  ratFuncDefinedAt_algebraMap_div _
    (by simp [mul_ne_zero (mul_ne_zero four_ne_zero ha) (pow_ne_zero 2 hτ)])

@[simp]
lemma tauEulerDerivXRat_eval {a : ℝ} (ha : a ≠ 0) (b c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ratFuncEval (tauEulerDerivXRat a b c) τ = tauEulerDerivX a b c τ := by
  have hden : (Polynomial.C (4 * a) * Polynomial.X ^ 2).eval τ ≠ 0 := by
    simp [mul_ne_zero (mul_ne_zero four_ne_zero ha) (pow_ne_zero 2 hτ)]
  rw [tauEulerDerivXRat, ratFuncEval_algebraMap_div _ hden, tauEulerDerivX_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul]

/-- Equivalence between `(tauEulerX, tauEulerY)` and the `+` branch of the first Euler
substitution under `τ = 2 t √a - b` (`0 < a`, `τ ≠ 0`). -/
theorem tauEuler_eq_firstEuler {a : ℝ} (ha : 0 < a) (b c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    let t := (τ + b) / (2 * √a)
    b - 1 * 2 * t * √a = -τ ∧
      tauEulerX a b c τ = firstEulerX a b c 1 t ∧
      tauEulerY a b c τ = firstEulerY a b c 1 t := by
  intro t
  have hsa : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hasq : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hden : b - 1 * 2 * t * √a = -τ := by
    dsimp [t]
    field_simp
    ring
  refine ⟨hden, ?_, ?_⟩
  · rw [tauEulerX_def, firstEulerX_def, hden]
    dsimp [t]
    rw [discrim]
    field_simp [ha.ne']
    rw [show √a ^ 2 = a by exact hasq]
    ring
  · rw [tauEulerY_def, firstEulerY_def, hden]
    dsimp [t]
    rw [discrim]
    field_simp [ha.ne']
    rw [show √a ^ 2 = a by exact hasq]
    ring

/-- Curve membership, asymptote gap `y - √a (x - p) = τ / (2 √a)`, and derivative `dx/dτ`
for the `τ`-parameterization. -/
theorem tauEuler_mem_conicCurve_and_asymptote {a : ℝ} (ha : 0 < a) (b c : ℝ) {τ : ℝ}
    (hτ : τ ≠ 0) :
    (tauEulerX a b c τ, tauEulerY a b c τ) ∈ conicCurve a b c ∧
      tauEulerY a b c τ - √a * (tauEulerX a b c τ - conicCenterX a b) = τ / (2 * √a) ∧
      HasDerivAt (tauEulerX a b c) (tauEulerDerivX a b c τ) τ := by
  have hfe := tauEuler_eq_firstEuler ha b c hτ
  have hden : b - 1 * 2 * ((τ + b) / (2 * √a)) * √a ≠ 0 := by
    rw [hfe.1]
    exact neg_ne_zero.mpr hτ
  have hmem := (firstEuler_mem_conicCurve_and_line ha.le b c (Or.inl rfl) hden).1
  rw [← hfe.2.1, ← hfe.2.2] at hmem
  have hsa : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hasq : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hgap : tauEulerY a b c τ - √a * (tauEulerX a b c τ - conicCenterX a b) = τ / (2 * √a) := by
    rw [tauEulerY_def, tauEulerX_def, conicCenterX_def]
    field_simp [ha.ne']
    rw [show √a ^ 2 = a by exact hasq]
    ring
  have hderiv : HasDerivAt (tauEulerX a b c) (tauEulerDerivX a b c τ) τ := by
    have hnum : HasDerivAt (fun s => -(s + discrim a b c / s + 2 * b))
        (-(1 + -discrim a b c / τ ^ 2)) τ := by
      have hdiv : HasDerivAt (fun s => discrim a b c / s) (-discrim a b c / τ ^ 2) τ := by
        convert (hasDerivAt_inv hτ).const_mul (discrim a b c) using 1
        · ext s; ring
        · ring
      exact (((hasDerivAt_id τ).add hdiv).add_const (2 * b)).neg
    have hfull := hnum.div_const (4 * a)
    change HasDerivAt (fun s => -(s + discrim a b c / s + 2 * b) / (4 * a)) _ τ at hfull
    refine hfull.congr_deriv ?_
    rw [tauEulerDerivX_def]
    field_simp [ha.ne']
    ring
  exact ⟨hmem, hgap, hderiv⟩

/-- Erratum 2 (Sec. 4.2, line 476): the paper prints `-(τ + Δ/τ + 2) / (4 a)` omitting the
factor `b` on `2`. On the genuine hyperbola `y² = x² + 4 x + 3` (`Δ = 4`, `τ = 2`, `t = 3`),
the printed formula yields `-3/2` (outside the real domain of `√(x² + 4x + 3)`), whereas the
corrected `tauEulerX` yields `-3` and matches `firstEulerX 1 4 3 1 3`. -/
def paperTauEulerX (a b c τ : ℝ) : ℝ :=
  -(τ + discrim a b c / τ + 2) / (4 * a)

theorem paper_tau_euler_x_counterexample :
    let a : ℝ := 1
    let b : ℝ := 4
    let c : ℝ := 3
    let τ : ℝ := 2
    let t : ℝ := (τ + b) / (2 * √a)
    (paperTauEulerX a b c τ, tauEulerY a b c τ) ∉ conicCurve a b c ∧
      paperTauEulerX a b c τ ≠ firstEulerX a b c 1 t ∧
      (tauEulerX a b c τ, tauEulerY a b c τ) ∈ conicCurve a b c ∧
      tauEulerX a b c τ = firstEulerX a b c 1 t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mem_conicCurve_iff, quadraticPoly_def, paperTauEulerX, tauEulerY_def, discrim]
    norm_num
  · simp [paperTauEulerX, firstEulerX_def, discrim]
    norm_num
  · simp [mem_conicCurve_iff, quadraticPoly_def, tauEulerX_def, tauEulerY_def, discrim]
    norm_num
  · simp [tauEulerX_def, firstEulerX_def, discrim]
    norm_num

/-! ### Section 2.2: Second Euler substitution (`c > 0`, `P₀ = V₁,₂ = (0, ±√c)`) -/

/-- `x`-coordinate `(b - ε 2 t √c) / (t² - a)` of the second Euler substitution (`ε ∈ {1, -1}`).
-/
def secondEulerX (a b c ε t : ℝ) : ℝ :=
  (b - ε * 2 * t * √c) / (t ^ 2 - a)

lemma secondEulerX_def (a b c ε t : ℝ) :
    secondEulerX a b c ε t = (b - ε * 2 * t * √c) / (t ^ 2 - a) :=
  rfl

/-- `y`-coordinate `(b t - ε (t² + a) √c) / (t² - a)` of the second Euler substitution. -/
def secondEulerY (a b c ε t : ℝ) : ℝ :=
  (b * t - ε * (t ^ 2 + a) * √c) / (t ^ 2 - a)

lemma secondEulerY_def (a b c ε t : ℝ) :
    secondEulerY a b c ε t = (b * t - ε * (t ^ 2 + a) * √c) / (t ^ 2 - a) :=
  rfl

/-- Derivative `dx/dt = 2 (ε (t² + a) √c - b t) / (t² - a)²` of `secondEulerX`. -/
def secondEulerDerivX (a b c ε t : ℝ) : ℝ :=
  2 * (ε * (t ^ 2 + a) * √c - b * t) / (t ^ 2 - a) ^ 2

lemma secondEulerDerivX_def (a b c ε t : ℝ) :
    secondEulerDerivX a b c ε t = 2 * (ε * (t ^ 2 + a) * √c - b * t) / (t ^ 2 - a) ^ 2 :=
  rfl

/-- Rational-function representations in `RatFunc ℝ` for the second Euler substitution. -/
def secondEulerXRat (a b c ε : ℝ) : RatFunc ℝ :=
  generalPencilXRat a b 0 (ε * √c)

/-- Rational-function representation of `secondEulerY` in `RatFunc ℝ`. -/
def secondEulerYRat (a b c ε : ℝ) : RatFunc ℝ :=
  generalPencilYRat a b 0 (ε * √c)

/-- Rational-function representation of `secondEulerDerivX` in `RatFunc ℝ`. -/
def secondEulerDerivXRat (a b c ε : ℝ) : RatFunc ℝ :=
  generalPencilDerivXRat a b 0 (ε * √c)

/-- Specialization theorem (Sec. 3.4 & Sec. 4, Figs. `2sub-e`, `2sub-h`): the second Euler
substitution is identically `generalPencil` anchored at `P₀ = (0, ε √c)`. -/
theorem secondEuler_eq_generalPencil (a b c ε t : ℝ) :
    secondEulerX a b c ε t = generalPencilX a b 0 (ε * √c) t ∧
      secondEulerY a b c ε t = generalPencilY a b 0 (ε * √c) t ∧
      secondEulerDerivX a b c ε t = generalPencilDerivX a b 0 (ε * √c) t := by
  rw [secondEulerX_def, secondEulerY_def, secondEulerDerivX_def, generalPencilX_def,
    generalPencilY_def, generalPencilDerivX_def]
  refine ⟨?_, ?_, ?_⟩ <;> · congr 1; ring

/-- Curve membership, line relation `y = x t + ε √c`, and inverse for the second Euler
substitution (`0 ≤ c`). -/
theorem secondEuler_mem_conicCurve_and_inverse (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    (∀ t : ℝ, t ^ 2 - a ≠ 0 →
      (secondEulerX a b c ε t, secondEulerY a b c ε t) ∈ conicCurve a b c ∧
        secondEulerY a b c ε t = secondEulerX a b c ε t * t + ε * √c) ∧
      (∀ x y : ℝ, (x, y) ∈ conicCurve a b c → x ≠ 0 → discrim a b c ≠ 0 →
        let t := (y - ε * √c) / x
        t ^ 2 - a ≠ 0 ∧ x = secondEulerX a b c ε t ∧ y = secondEulerY a b c ε t) := by
  have hy₀ : (0, ε * √c) ∈ conicCurve a b c := by
    have h := yIntercepts_mem_conicCurve a b hc
    rcases hε with rfl | rfl
    · simpa using h.1
    · simpa using h.2
  constructor
  · intro t ht
    have gp := generalPencil_mem_conicCurve_and_line hy₀ ht
    rw [← (secondEuler_eq_generalPencil a b c ε t).1,
      ← (secondEuler_eq_generalPencil a b c ε t).2.1] at gp
    exact ⟨gp.1, by linarith [gp.2.1]⟩
  · intro x y hmem hx hd
    have gp := generalPencil_of_mem_conicCurve_ne hy₀ hmem hx hd
    dsimp only at gp ⊢
    rw [sub_zero] at gp
    rw [← (secondEuler_eq_generalPencil a b c ε ((y - ε * √c) / x)).1,
      ← (secondEuler_eq_generalPencil a b c ε ((y - ε * √c) / x)).2.1] at gp
    exact gp

/-- Rational integral reduction for the second Euler substitution (`0 ≤ c`) into `RatFunc ℝ`. -/
theorem integral_secondEuler_eq_ratFunc {a b c ε t₀ t₁ : ℝ} (hc : 0 ≤ c) (hε : ε = 1 ∨ ε = -1)
    (P Q : MvPolynomial (Fin 2) ℝ) (ht : ∀ t ∈ Set.uIcc t₀ t₁, t ^ 2 - a ≠ 0)
    (hy_nonneg : ∀ t ∈ Set.uIcc t₀ t₁, 0 ≤ secondEulerY a b c ε t)
    (hQ : ∀ t ∈ Set.uIcc t₀ t₁,
      MvPolynomial.eval ![secondEulerX a b c ε t, secondEulerY a b c ε t] Q ≠ 0) :
    ∫ u in secondEulerX a b c ε t₀..secondEulerX a b c ε t₁,
        bivariateRatEval P Q u √(quadraticPoly a b c u) =
      ∫ t in t₀..t₁,
        ratFuncEval (bivariateRatCompose P Q (secondEulerXRat a b c ε)
          (secondEulerYRat a b c ε) (secondEulerDerivXRat a b c ε)) t := by
  dsimp only [secondEulerXRat, secondEulerYRat, secondEulerDerivXRat]
  have hy₀ : (0, ε * √c) ∈ conicCurve a b c := by
    have h := yIntercepts_mem_conicCurve a b hc
    rcases hε with rfl | rfl
    · simpa using h.1
    · simpa using h.2
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (ratFuncEval (generalPencilXRat a b 0 (ε * √c)))
        (ratFuncEval (generalPencilDerivXRat a b 0 (ε * √c)) t) t := by
    intro t ht_mem
    rw [generalPencilDerivXRat_eval b 0 (ε * √c) (ht t ht_mem)]
    have hnhds : ∀ᶠ s in 𝓝 t,
        ratFuncEval (generalPencilXRat a b 0 (ε * √c)) s = generalPencilX a b 0 (ε * √c) s := by
      have hopen : IsOpen {s : ℝ | s ^ 2 - a ≠ 0} :=
        isOpen_ne.preimage ((continuous_pow 2).sub continuous_const)
      filter_upwards [hopen.mem_nhds (ht t ht_mem)] with s hs
      exact generalPencilXRat_eval b 0 (ε * √c) hs
    exact (hasDerivAt_generalPencilX (ht t ht_mem)).1.congr_of_eventuallyEq hnhds
  have hsub := intervalIntegral_sqrt_quadratic_eq_ratFunc (a := a) (b := b) (c := c) P Q
    (fun t h => generalPencilXRat_definedAt b 0 (ε * √c) (ht t h))
    (fun t h => generalPencilYRat_definedAt b 0 (ε * √c) (ht t h))
    (fun t h => generalPencilDerivXRat_definedAt b 0 (ε * √c) (ht t h))
    hderiv
    (fun t h => by
      rw [generalPencilYRat_eval b 0 (ε * √c) (ht t h),
        ← (secondEuler_eq_generalPencil a b c ε t).2.1]
      exact hy_nonneg t h)
    (fun t h => by
      rw [generalPencilYRat_eval b 0 (ε * √c) (ht t h),
        generalPencilXRat_eval b 0 (ε * √c) (ht t h)]
      exact (generalPencil_mem_conicCurve_and_line hy₀ (ht t h)).1)
    (fun t h => by
      rw [generalPencilXRat_eval b 0 (ε * √c) (ht t h),
        generalPencilYRat_eval b 0 (ε * √c) (ht t h),
        ← (secondEuler_eq_generalPencil a b c ε t).1,
        ← (secondEuler_eq_generalPencil a b c ε t).2.1]
      exact hQ t h)
  simpa only [generalPencilXRat_eval b 0 (ε * √c) (ht t₀ Set.left_mem_uIcc),
    generalPencilXRat_eval b 0 (ε * √c) (ht t₁ Set.right_mem_uIcc),
    ← (secondEuler_eq_generalPencil a b c ε t₀).1,
    ← (secondEuler_eq_generalPencil a b c ε t₁).1] using hsub

/-! ### Section 2.3: Third Euler substitution (`a ≠ 0, Δ > 0`, `P₀ = R₁,₂ = (x_{1,2}, 0)`) -/

/-- `x`-coordinate `(t² x₁ - a x₂) / (t² - a)` of the third Euler substitution. -/
def thirdEulerX (a x₁ x₂ t : ℝ) : ℝ :=
  (t ^ 2 * x₁ - a * x₂) / (t ^ 2 - a)

lemma thirdEulerX_def (a x₁ x₂ t : ℝ) :
    thirdEulerX a x₁ x₂ t = (t ^ 2 * x₁ - a * x₂) / (t ^ 2 - a) :=
  rfl

/-- `y`-coordinate `(x₁ - x₂) a t / (t² - a)` of the third Euler substitution. -/
def thirdEulerY (a x₁ x₂ t : ℝ) : ℝ :=
  (x₁ - x₂) * a * t / (t ^ 2 - a)

lemma thirdEulerY_def (a x₁ x₂ t : ℝ) :
    thirdEulerY a x₁ x₂ t = (x₁ - x₂) * a * t / (t ^ 2 - a) :=
  rfl

/-- Derivative `dx/dt = -2 (x₁ - x₂) a t / (t² - a)²` of `thirdEulerX`. -/
def thirdEulerDerivX (a x₁ x₂ t : ℝ) : ℝ :=
  -2 * (x₁ - x₂) * a * t / (t ^ 2 - a) ^ 2

lemma thirdEulerDerivX_def (a x₁ x₂ t : ℝ) :
    thirdEulerDerivX a x₁ x₂ t = -2 * (x₁ - x₂) * a * t / (t ^ 2 - a) ^ 2 :=
  rfl

/-- Rational-function representation of `thirdEulerX` in `RatFunc ℝ`. -/
def thirdEulerXRat (a b x₁ : ℝ) : RatFunc ℝ :=
  generalPencilXRat a b x₁ 0

/-- Rational-function representation of `thirdEulerY` in `RatFunc ℝ`. -/
def thirdEulerYRat (a b x₁ : ℝ) : RatFunc ℝ :=
  generalPencilYRat a b x₁ 0

/-- Rational-function representation of `thirdEulerDerivX` in `RatFunc ℝ`. -/
def thirdEulerDerivXRat (a b x₁ : ℝ) : RatFunc ℝ :=
  generalPencilDerivXRat a b x₁ 0

/-- Vieta sum relation `x₁ + x₂ = -b / a` and specialization `generalPencil` at `P₀ = (x₁, 0)`
equals `thirdEuler` for both root orderings `(conicRoot₁, conicRoot₂)` and
`(conicRoot₂, conicRoot₁)`. -/
theorem thirdEuler_eq_generalPencil (a b c : ℝ) (ha : a ≠ 0) (t : ℝ) :
    (thirdEulerX a (conicRoot₁ a b c) (conicRoot₂ a b c) t =
        generalPencilX a b (conicRoot₁ a b c) 0 t ∧
      thirdEulerY a (conicRoot₁ a b c) (conicRoot₂ a b c) t =
        generalPencilY a b (conicRoot₁ a b c) 0 t ∧
      thirdEulerDerivX a (conicRoot₁ a b c) (conicRoot₂ a b c) t =
        generalPencilDerivX a b (conicRoot₁ a b c) 0 t) ∧
    (thirdEulerX a (conicRoot₂ a b c) (conicRoot₁ a b c) t =
        generalPencilX a b (conicRoot₂ a b c) 0 t ∧
      thirdEulerY a (conicRoot₂ a b c) (conicRoot₁ a b c) t =
        generalPencilY a b (conicRoot₂ a b c) 0 t ∧
      thirdEulerDerivX a (conicRoot₂ a b c) (conicRoot₁ a b c) t =
        generalPencilDerivX a b (conicRoot₂ a b c) 0 t) := by
  have h1 : a * conicRoot₁ a b c + b = -a * conicRoot₂ a b c := by
    rw [conicRoot₁_def, conicRoot₂_def]
    field_simp
    ring
  have h2 : a * conicRoot₂ a b c + b = -a * conicRoot₁ a b c := by
    rw [conicRoot₁_def, conicRoot₂_def]
    field_simp
    ring
  have h3 : 2 * a * conicRoot₁ a b c + b = (conicRoot₁ a b c - conicRoot₂ a b c) * a := by
    rw [conicRoot₁_def, conicRoot₂_def]
    field_simp
    ring
  have h4 : 2 * a * conicRoot₂ a b c + b = (conicRoot₂ a b c - conicRoot₁ a b c) * a := by
    rw [conicRoot₁_def, conicRoot₂_def]
    field_simp
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [thirdEulerX_def, generalPencilX_def]; congr 1; linear_combination -h1
  · rw [thirdEulerY_def, generalPencilY_def, h3]; congr 1; ring
  · rw [thirdEulerDerivX_def, generalPencilDerivX_def, h3]; congr 1; ring
  · rw [thirdEulerX_def, generalPencilX_def]; congr 1; linear_combination -h2
  · rw [thirdEulerY_def, generalPencilY_def, h4]; congr 1; ring
  · rw [thirdEulerDerivX_def, generalPencilDerivX_def, h4]; congr 1; ring

/-- Curve membership, line relation `y = (x - x₁) t`, and inverse for the third Euler
substitution anchored at `x₁ = conicRoot₁ a b c`, `x₂ = conicRoot₂ a b c` (`a ≠ 0`, `Δ > 0`). -/
theorem thirdEuler_mem_conicCurve_and_inverse {a b c : ℝ} (ha : a ≠ 0) (hd : 0 < discrim a b c) :
    let x₁ := conicRoot₁ a b c
    let x₂ := conicRoot₂ a b c
    (∀ t : ℝ, t ^ 2 - a ≠ 0 →
      (thirdEulerX a x₁ x₂ t, thirdEulerY a x₁ x₂ t) ∈ conicCurve a b c ∧
        thirdEulerY a x₁ x₂ t = (thirdEulerX a x₁ x₂ t - x₁) * t) ∧
      (∀ x y : ℝ, (x, y) ∈ conicCurve a b c → x ≠ x₁ →
        let t := y / (x - x₁)
        t ^ 2 - a ≠ 0 ∧ x = thirdEulerX a x₁ x₂ t ∧ y = thirdEulerY a x₁ x₂ t) := by
  intro x₁ x₂
  have hx₀ : (x₁, 0) ∈ conicCurve a b c := (xIntercepts_mem_conicCurve ha hd.le).1
  constructor
  · intro t ht
    have hsp := (thirdEuler_eq_generalPencil a b c ha t).1
    have gp := generalPencil_mem_conicCurve_and_line hx₀ ht
    rw [← hsp.1, ← hsp.2.1] at gp
    exact ⟨gp.1, by linarith [gp.2.1]⟩
  · intro x y hmem hx
    have gp := generalPencil_of_mem_conicCurve_ne hx₀ hmem hx hd.ne'
    dsimp only at gp ⊢
    rw [sub_zero] at gp
    have hsp := (thirdEuler_eq_generalPencil a b c ha (y / (x - x₁))).1
    rw [← hsp.1, ← hsp.2.1] at gp
    exact gp

/-- Rational integral reduction for the third Euler substitution (`a ≠ 0`, `Δ > 0`) into
`RatFunc ℝ`. -/
theorem integral_thirdEuler_eq_ratFunc {a b c t₀ t₁ : ℝ} (ha : a ≠ 0)
    (hd : 0 < discrim a b c) (P Q : MvPolynomial (Fin 2) ℝ)
    (ht : ∀ t ∈ Set.uIcc t₀ t₁, t ^ 2 - a ≠ 0)
    (hy_nonneg : ∀ t ∈ Set.uIcc t₀ t₁,
      0 ≤ thirdEulerY a (conicRoot₁ a b c) (conicRoot₂ a b c) t)
    (hQ : ∀ t ∈ Set.uIcc t₀ t₁,
      MvPolynomial.eval
        ![thirdEulerX a (conicRoot₁ a b c) (conicRoot₂ a b c) t,
          thirdEulerY a (conicRoot₁ a b c) (conicRoot₂ a b c) t] Q ≠ 0) :
    ∫ u in thirdEulerX a (conicRoot₁ a b c) (conicRoot₂ a b c) t₀..
        thirdEulerX a (conicRoot₁ a b c) (conicRoot₂ a b c) t₁,
        bivariateRatEval P Q u √(quadraticPoly a b c u) =
      ∫ t in t₀..t₁,
        ratFuncEval (bivariateRatCompose P Q (thirdEulerXRat a b (conicRoot₁ a b c))
          (thirdEulerYRat a b (conicRoot₁ a b c))
          (thirdEulerDerivXRat a b (conicRoot₁ a b c))) t := by
  dsimp only [thirdEulerXRat, thirdEulerYRat, thirdEulerDerivXRat]
  set x₁ := conicRoot₁ a b c
  set x₂ := conicRoot₂ a b c
  have hx₀ : (x₁, 0) ∈ conicCurve a b c := (xIntercepts_mem_conicCurve ha hd.le).1
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (ratFuncEval (generalPencilXRat a b x₁ 0))
        (ratFuncEval (generalPencilDerivXRat a b x₁ 0) t) t := by
    intro t ht_mem
    rw [generalPencilDerivXRat_eval b x₁ 0 (ht t ht_mem)]
    have hnhds : ∀ᶠ s in 𝓝 t,
        ratFuncEval (generalPencilXRat a b x₁ 0) s = generalPencilX a b x₁ 0 s := by
      have hopen : IsOpen {s : ℝ | s ^ 2 - a ≠ 0} :=
        isOpen_ne.preimage ((continuous_pow 2).sub continuous_const)
      filter_upwards [hopen.mem_nhds (ht t ht_mem)] with s hs
      exact generalPencilXRat_eval b x₁ 0 hs
    exact (hasDerivAt_generalPencilX (ht t ht_mem)).1.congr_of_eventuallyEq hnhds
  have hsub := intervalIntegral_sqrt_quadratic_eq_ratFunc (a := a) (b := b) (c := c) P Q
    (fun t h => generalPencilXRat_definedAt b x₁ 0 (ht t h))
    (fun t h => generalPencilYRat_definedAt b x₁ 0 (ht t h))
    (fun t h => generalPencilDerivXRat_definedAt b x₁ 0 (ht t h))
    hderiv
    (fun t h => by
      rw [generalPencilYRat_eval b x₁ 0 (ht t h),
        ← (thirdEuler_eq_generalPencil a b c ha t).1.2.1]
      exact hy_nonneg t h)
    (fun t h => by
      rw [generalPencilYRat_eval b x₁ 0 (ht t h),
        generalPencilXRat_eval b x₁ 0 (ht t h)]
      exact (generalPencil_mem_conicCurve_and_line hx₀ (ht t h)).1)
    (fun t h => by
      rw [generalPencilXRat_eval b x₁ 0 (ht t h),
        generalPencilYRat_eval b x₁ 0 (ht t h),
        ← (thirdEuler_eq_generalPencil a b c ha t).1.1,
        ← (thirdEuler_eq_generalPencil a b c ha t).1.2.1]
      exact hQ t h)
  have hx₁_t₀ : generalPencilX a b x₁ 0 t₀ = thirdEulerX a x₁ x₂ t₀ :=
    (thirdEuler_eq_generalPencil a b c ha t₀).1.1.symm
  have hx₁_t₁ : generalPencilX a b x₁ 0 t₁ = thirdEulerX a x₁ x₂ t₁ :=
    (thirdEuler_eq_generalPencil a b c ha t₁).1.1.symm
  simpa only [generalPencilXRat_eval b x₁ 0 (ht t₀ Set.left_mem_uIcc),
    generalPencilXRat_eval b x₁ 0 (ht t₁ Set.right_mem_uIcc), hx₁_t₀, hx₁_t₁] using hsub

/-! ### Section 2.4: Original Euler's modified first substitution -/

/-- When `a > 0` and `Δ < 0`, automatically `c > 0`, ensuring Euler's original modified
substitution `√(a x² + b x + c) = x √a - t √c` is real-valued. -/
theorem pos_c_of_pos_of_discrim_neg {a b c : ℝ} (ha : 0 < a) (hd : discrim a b c < 0) :
    0 < c := by
  rw [discrim] at hd
  nlinarith [sq_nonneg b]

/-- `x`-coordinate `(t² c - c) / (b + 2 t √(a c))` of Euler's original modified substitution
`√(a x² + b x + c) = x √a - t √c` (Sec. 2.4). -/
def eulerOriginalModifiedX (a b c t : ℝ) : ℝ :=
  (t ^ 2 * c - c) / (b + 2 * t * √(a * c))

lemma eulerOriginalModifiedX_def (a b c t : ℝ) :
    eulerOriginalModifiedX a b c t = (t ^ 2 * c - c) / (b + 2 * t * √(a * c)) :=
  rfl

/-- `y`-coordinate `(-t² c √a - t b √c - c √a) / (b + 2 t √(a c))` of Euler's original
modified substitution (Sec. 2.4). -/
def eulerOriginalModifiedY (a b c t : ℝ) : ℝ :=
  (-t ^ 2 * c * √a - t * b * √c - c * √a) / (b + 2 * t * √(a * c))

lemma eulerOriginalModifiedY_def (a b c t : ℝ) :
    eulerOriginalModifiedY a b c t =
      (-t ^ 2 * c * √a - t * b * √c - c * √a) / (b + 2 * t * √(a * c)) :=
  rfl

/-- Euler's original modified substitution coincides with the `+` branch of the first Euler
substitution under `s = -t √c`, and hence lies on `Q_{abc}` and satisfies
`y = x √a - t √c`. -/
theorem eulerOriginalModified_eq_firstEuler {a b c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hden : b + 2 * t * √(a * c) ≠ 0) :
    let s := -t * √c
    b - 1 * 2 * s * √a = b + 2 * t * √(a * c) ∧
      eulerOriginalModifiedX a b c t = firstEulerX a b c 1 s ∧
      eulerOriginalModifiedY a b c t = firstEulerY a b c 1 s ∧
      (eulerOriginalModifiedX a b c t, eulerOriginalModifiedY a b c t) ∈ conicCurve a b c ∧
      eulerOriginalModifiedY a b c t = eulerOriginalModifiedX a b c t * √a - t * √c := by
  intro s
  have hsqrt_mul : √c * √a = √(a * c) := by
    rw [mul_comm a c, ← Real.sqrt_mul hc]
  have hcsq : √c ^ 2 = c := Real.sq_sqrt hc
  have hden_eq : b - 1 * 2 * s * √a = b + 2 * t * √(a * c) := by
    dsimp [s]
    calc b - 1 * 2 * (-t * √c) * √a = b + 2 * t * (√c * √a) := by ring
      _ = b + 2 * t * √(a * c) := by rw [hsqrt_mul]
  have hden' : b - 1 * 2 * s * √a ≠ 0 := by rw [hden_eq]; exact hden
  have hx : eulerOriginalModifiedX a b c t = firstEulerX a b c 1 s := by
    rw [eulerOriginalModifiedX_def, firstEulerX_def, hden_eq]
    dsimp [s]
    rw [mul_pow, neg_sq, hcsq]
  have hy : eulerOriginalModifiedY a b c t = firstEulerY a b c 1 s := by
    rw [eulerOriginalModifiedY_def, firstEulerY_def, hden_eq]
    dsimp [s]
    rw [mul_pow, neg_sq, hcsq]
    ring
  have hfe := firstEuler_mem_conicCurve_and_line ha b c (Or.inl rfl) hden'
  rw [← hx, ← hy] at hfe
  refine ⟨hden_eq, hx, hy, hfe.1, ?_⟩
  rw [hfe.2.1]
  dsimp [s]
  ring

end Papers.arxiv_2310_12160
