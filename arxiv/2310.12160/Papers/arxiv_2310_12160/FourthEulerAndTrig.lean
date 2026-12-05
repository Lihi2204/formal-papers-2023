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

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2310_12160.ConicGeometry
public import Papers.arxiv_2310_12160.RationalReduction
public import Papers.arxiv_2310_12160.GeneralPencil

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fourth Euler substitution and trigonometric/hyperbolic substitutions

This module formalizes Section 4.1 ("Fourth Euler's substitution") and Section 5 ("Euler's
substitutions *versus* trigonometric substitutions") from Jan L. Cieśliński and Maciej
Jurgielewicz, *On geometric interpretation of Euler's substitutions*, `arXiv:2310.12160v1`.

## Main declarations

* `Papers.arxiv_2310_12160.fourthEulerX`, `fourthEulerY`, `fourthEulerDerivX`: the fourth Euler
  substitution anchored at the vertical vertices `M₁, M₂ = (p, ±√q)` (`p = -b / (2a)`,
  `q = -Δ / (4a)`), equivalence with `generalPencil`, curve membership, inverse, and rational
  integral reduction (`integral_fourthEuler_eq_ratFunc`).
* `Papers.arxiv_2310_12160.fourthEuler_complementarity`: complementarity with the classical
  substitutions on ellipses (`a < 0, Δ > 0`) and vertical hyperbolas (`a > 0, Δ < 0`).
* `Papers.arxiv_2310_12160.normConicCoordX`, `normConicCoordY`: normalized coordinates `(ξ, η)`
  reducing `y² = a x² + b x + c` to `η² = (sgn a) ξ² + sgn q` (`mem_conicCurve_iff_norm_sign_eq`).
* `Papers.arxiv_2310_12160.norm_conic_empty_of_neg_neg`,
  `norm_conic_hyperbola_horizontal_cosh_sinh`, `norm_conic_ellipse_cos_sin`,
  `norm_conic_hyperbola_vertical_sinh_cosh`: the four sign regimes of Section 5.
* `Papers.arxiv_2310_12160.integral_bivariateRatEval_cos_sin_eq_ratFunc`,
  `integral_bivariateRatEval_sinh_cosh_eq_ratFunc`, `weierstrassHyp_eq_fourthEuler`: Weierstrass
  half-angle rational reductions (`t = tan(θ/2)` and `t = tanh(θ/2)`) and bridge to the fourth
  Euler substitution.

## Source correspondence

* `CJ-Euler-substitutions-arxiv.tex` (`arXiv:2310.12160v1`), Sec. 4.1 (Eqs. `\label{ypq}`,
  `\label{yq}`), Figs. `\ref{4sub-h}`, `\ref{4sub-e}`, `\ref{elipsa}`, `\ref{hip}`, and Sec. 5
  (Eq. `\label{y2pq}` and trigonometric/hyperbolic/Weierstrass substitutions).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_12160

open Filter Topology
open scoped Polynomial

/-! ### Section 4.1: Fourth Euler's substitution (`P₀ = M₁,₂ = (p, ±√q)`) -/

/-- `x`-coordinate `p + 2 ε t √q / (a - t²)` of the fourth Euler substitution anchored at
`M₂ = (p, √q)` (`ε = 1`) or `M₁ = (p, -√q)` (`ε = -1`), where `p = -b / (2a)` and
`q = -Δ / (4a)`. -/
def fourthEulerX (a b c ε t : ℝ) : ℝ :=
  conicCenterX a b + 2 * ε * t * √(conicVertexSqY a b c) / (a - t ^ 2)

lemma fourthEulerX_def (a b c ε t : ℝ) :
    fourthEulerX a b c ε t =
      conicCenterX a b + 2 * ε * t * √(conicVertexSqY a b c) / (a - t ^ 2) :=
  rfl

/-- `y`-coordinate `ε (a + t²) / (a - t²) * √q` of the fourth Euler substitution. -/
def fourthEulerY (a b c ε t : ℝ) : ℝ :=
  ε * (a + t ^ 2) / (a - t ^ 2) * √(conicVertexSqY a b c)

lemma fourthEulerY_def (a b c ε t : ℝ) :
    fourthEulerY a b c ε t = ε * (a + t ^ 2) / (a - t ^ 2) * √(conicVertexSqY a b c) :=
  rfl

/-- Derivative `dx/dt = 2 ε (a + t²) √q / (a - t²)²` of `fourthEulerX`. -/
def fourthEulerDerivX (a b c ε t : ℝ) : ℝ :=
  2 * ε * (a + t ^ 2) * √(conicVertexSqY a b c) / (a - t ^ 2) ^ 2

lemma fourthEulerDerivX_def (a b c ε t : ℝ) :
    fourthEulerDerivX a b c ε t =
      2 * ε * (a + t ^ 2) * √(conicVertexSqY a b c) / (a - t ^ 2) ^ 2 :=
  rfl

/-- Common denominator polynomial `a - t²` in `ℝ[X]` for the fourth Euler substitution. -/
def fourthEulerDenom (a : ℝ) : ℝ[X] :=
  Polynomial.C a - Polynomial.X ^ 2

/-- Rational-function representation of `fourthEulerX` in `RatFunc ℝ`. -/
def fourthEulerXRat (a b c ε : ℝ) : RatFunc ℝ :=
  generalPencilXRat a b (conicCenterX a b) (ε * √(conicVertexSqY a b c))

/-- Rational-function representation of `fourthEulerY` in `RatFunc ℝ`. -/
def fourthEulerYRat (a b c ε : ℝ) : RatFunc ℝ :=
  generalPencilYRat a b (conicCenterX a b) (ε * √(conicVertexSqY a b c))

/-- Rational-function representation of `fourthEulerDerivX` in `RatFunc ℝ`. -/
def fourthEulerDerivXRat (a b c ε : ℝ) : RatFunc ℝ :=
  generalPencilDerivXRat a b (conicCenterX a b) (ε * √(conicVertexSqY a b c))

@[simp]
lemma fourthEulerDenom_eval (a t : ℝ) :
    (fourthEulerDenom a).eval t = a - t ^ 2 := by
  simp [fourthEulerDenom]

/-- Specialization theorem (Sec. 4.1, Figs. `4sub-h`, `4sub-e`): for `a ≠ 0` and `a - t² ≠ 0`,
the fourth Euler substitution coincides identically with `generalPencil` anchored at the vertical
vertex `P₀ = (p, ε √q)` (`M₂` for `ε = 1`, `M₁` for `ε = -1`). -/
theorem fourthEuler_eq_generalPencil {a : ℝ} (ha : a ≠ 0) (b c ε : ℝ) {t : ℝ}
    (ht : a - t ^ 2 ≠ 0) :
    fourthEulerX a b c ε t =
        generalPencilX a b (conicCenterX a b) (ε * √(conicVertexSqY a b c)) t ∧
      fourthEulerY a b c ε t =
        generalPencilY a b (conicCenterX a b) (ε * √(conicVertexSqY a b c)) t ∧
      fourthEulerDerivX a b c ε t =
        generalPencilDerivX a b (conicCenterX a b) (ε * √(conicVertexSqY a b c)) t := by
  have ht' : t ^ 2 - a ≠ 0 := by intro h0; apply ht; linarith
  rw [fourthEulerX_def, fourthEulerY_def, fourthEulerDerivX_def, generalPencilX_def,
    generalPencilY_def, generalPencilDerivX_def, conicCenterX_def]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- Curve membership, defining line relation `y = ε √q + (x - p) t` (`\label{yq}`), and inverse
for the fourth Euler substitution (`a ≠ 0`, `q = conicVertexSqY a b c ≥ 0`). -/
theorem fourthEuler_mem_conicCurve_and_inverse {a b c : ℝ} (ha : a ≠ 0)
    (hq : 0 ≤ conicVertexSqY a b c) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let p := conicCenterX a b
    let q := conicVertexSqY a b c
    (∀ t : ℝ, a - t ^ 2 ≠ 0 →
      (fourthEulerX a b c ε t, fourthEulerY a b c ε t) ∈ conicCurve a b c ∧
        fourthEulerY a b c ε t = ε * √q + (fourthEulerX a b c ε t - p) * t) ∧
      (∀ x y : ℝ, (x, y) ∈ conicCurve a b c → x ≠ p → discrim a b c ≠ 0 →
        let t := (y - ε * √q) / (x - p)
        a - t ^ 2 ≠ 0 ∧ x = fourthEulerX a b c ε t ∧ y = fourthEulerY a b c ε t) := by
  intro p q
  have hy₀ : (p, ε * √q) ∈ conicCurve a b c := by
    have h := verticalExtrema_mem_conicCurve (b := b) (c := c) ha hq
    rcases hε with rfl | rfl
    · simpa [p, q] using h.2
    · simpa [p, q] using h.1
  constructor
  · intro t ht
    have ht' : t ^ 2 - a ≠ 0 := by intro h0; apply ht; linarith
    have hsp := fourthEuler_eq_generalPencil ha b c ε ht
    have gp := generalPencil_mem_conicCurve_and_line hy₀ ht'
    rw [← hsp.1, ← hsp.2.1] at gp
    exact ⟨gp.1, by linarith [gp.2.1]⟩
  · intro x y hmem hx hd
    have gp := generalPencil_of_mem_conicCurve_ne hy₀ hmem hx hd
    dsimp only at gp ⊢
    have hta : a - ((y - ε * √q) / (x - p)) ^ 2 ≠ 0 := by
      intro h0; apply gp.1; linarith
    have hsp := fourthEuler_eq_generalPencil ha b c ε hta
    rw [← hsp.1, ← hsp.2.1] at gp
    exact ⟨hta, gp.2.1, gp.2.2⟩

/-- Derivative `dx/dt = 2 ε (a + t²) √q / (a - t²)²` of `fourthEulerX`. -/
theorem hasDerivAt_fourthEulerX {a : ℝ} (ha : a ≠ 0) (b c ε t : ℝ) (ht : a - t ^ 2 ≠ 0) :
    HasDerivAt (fourthEulerX a b c ε) (fourthEulerDerivX a b c ε t) t := by
  have ht' : t ^ 2 - a ≠ 0 := by intro h0; apply ht; linarith
  have hnhds : ∀ᶠ s in 𝓝 t,
      fourthEulerX a b c ε s =
        generalPencilX a b (conicCenterX a b) (ε * √(conicVertexSqY a b c)) s := by
    have hopen : IsOpen {s : ℝ | a - s ^ 2 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_pow 2))
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact (fourthEuler_eq_generalPencil ha b c ε hs).1
  rw [(fourthEuler_eq_generalPencil ha b c ε ht).2.2]
  exact (hasDerivAt_generalPencilX ht').1.congr_of_eventuallyEq hnhds

/-- Rational integral reduction for the fourth Euler substitution (`a ≠ 0`, `q ≥ 0`) into
`RatFunc ℝ`. -/
theorem integral_fourthEuler_eq_ratFunc {a b c ε t₀ t₁ : ℝ} (ha : a ≠ 0)
    (hq : 0 ≤ conicVertexSqY a b c) (hε : ε = 1 ∨ ε = -1)
    (P Q : MvPolynomial (Fin 2) ℝ) (ht : ∀ t ∈ Set.uIcc t₀ t₁, a - t ^ 2 ≠ 0)
    (hy_nonneg : ∀ t ∈ Set.uIcc t₀ t₁, 0 ≤ fourthEulerY a b c ε t)
    (hQ : ∀ t ∈ Set.uIcc t₀ t₁,
      MvPolynomial.eval ![fourthEulerX a b c ε t, fourthEulerY a b c ε t] Q ≠ 0) :
    ∫ u in fourthEulerX a b c ε t₀..fourthEulerX a b c ε t₁,
        bivariateRatEval P Q u √(quadraticPoly a b c u) =
      ∫ t in t₀..t₁,
        ratFuncEval (bivariateRatCompose P Q (fourthEulerXRat a b c ε)
          (fourthEulerYRat a b c ε) (fourthEulerDerivXRat a b c ε)) t := by
  set p := conicCenterX a b
  set y₀ := ε * √(conicVertexSqY a b c)
  have hy₀ : (p, y₀) ∈ conicCurve a b c := by
    have h := verticalExtrema_mem_conicCurve (b := b) (c := c) ha hq
    rcases hε with rfl | rfl
    · simpa [p, y₀] using h.2
    · simpa [p, y₀] using h.1
  have hts : ∀ t ∈ Set.uIcc t₀ t₁, t ^ 2 - a ≠ 0 := fun t h h0 => ht t h (by linarith)
  dsimp only [fourthEulerXRat, fourthEulerYRat, fourthEulerDerivXRat]
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (ratFuncEval (generalPencilXRat a b p y₀))
        (ratFuncEval (generalPencilDerivXRat a b p y₀) t) t := by
    intro t ht_mem
    rw [generalPencilDerivXRat_eval b p y₀ (hts t ht_mem)]
    have hnhds : ∀ᶠ s in 𝓝 t,
        ratFuncEval (generalPencilXRat a b p y₀) s = generalPencilX a b p y₀ s := by
      have hopen : IsOpen {s : ℝ | s ^ 2 - a ≠ 0} :=
        isOpen_ne.preimage ((continuous_pow 2).sub continuous_const)
      filter_upwards [hopen.mem_nhds (hts t ht_mem)] with s hs
      exact generalPencilXRat_eval b p y₀ hs
    exact (hasDerivAt_generalPencilX (hts t ht_mem)).1.congr_of_eventuallyEq hnhds
  have hsub := intervalIntegral_sqrt_quadratic_eq_ratFunc (a := a) (b := b) (c := c) P Q
    (fun t h => generalPencilXRat_definedAt b p y₀ (hts t h))
    (fun t h => generalPencilYRat_definedAt b p y₀ (hts t h))
    (fun t h => generalPencilDerivXRat_definedAt b p y₀ (hts t h))
    hderiv
    (fun t h => by
      rw [generalPencilYRat_eval b p y₀ (hts t h),
        ← (fourthEuler_eq_generalPencil ha b c ε (ht t h)).2.1]
      exact hy_nonneg t h)
    (fun t h => by
      rw [generalPencilYRat_eval b p y₀ (hts t h), generalPencilXRat_eval b p y₀ (hts t h)]
      exact (generalPencil_mem_conicCurve_and_line hy₀ (hts t h)).1)
    (fun t h => by
      rw [generalPencilXRat_eval b p y₀ (hts t h), generalPencilYRat_eval b p y₀ (hts t h),
        ← (fourthEuler_eq_generalPencil ha b c ε (ht t h)).1,
        ← (fourthEuler_eq_generalPencil ha b c ε (ht t h)).2.1]
      exact hQ t h)
  have hp_t₀ : generalPencilX a b p y₀ t₀ = fourthEulerX a b c ε t₀ :=
    (fourthEuler_eq_generalPencil ha b c ε (ht t₀ Set.left_mem_uIcc)).1.symm
  have hp_t₁ : generalPencilX a b p y₀ t₁ = fourthEulerX a b c ε t₁ :=
    (fourthEuler_eq_generalPencil ha b c ε (ht t₁ Set.right_mem_uIcc)).1.symm
  simpa only [generalPencilXRat_eval b p y₀ (hts t₀ Set.left_mem_uIcc),
    generalPencilXRat_eval b p y₀ (hts t₁ Set.right_mem_uIcc), hp_t₀, hp_t₁] using hsub

/-- Complementarity of the fourth Euler substitution (Sec. 4.1):
1. On any ellipse (`a < 0`, `Δ > 0`), `q > 0` and the denominator `a - t²` never vanishes for any
   `t : ℝ` (so the parameterization has no real poles, even when `c ≤ 0` disables the second
   Euler substitution and `a < 0` disables the first).
2. On any vertical hyperbola (`a > 0`, `Δ < 0`), `q > 0` so the fourth Euler substitution applies
   globally even though `Δ < 0` disables the third Euler substitution. -/
theorem fourthEuler_complementarity {a b c : ℝ} :
    (a < 0 → 0 < discrim a b c →
      0 < conicVertexSqY a b c ∧ ∀ t : ℝ, a - t ^ 2 ≠ 0) ∧
    (0 < a → discrim a b c < 0 →
      0 < conicVertexSqY a b c) := by
  refine ⟨fun ha hd => ⟨?_, fun t h0 => ?_⟩, fun ha hd => ?_⟩
  · rw [conicVertexSqY_def, neg_div, neg_pos]
    exact div_neg_of_pos_of_neg hd (by linarith)
  · nlinarith [sq_nonneg t]
  · rw [conicVertexSqY_def, neg_div, neg_pos]
    exact div_neg_of_neg_of_pos hd (by positivity)

/-! ### Section 5: Euler's substitutions *versus* trigonometric substitutions -/

/-- Normalized horizontal coordinate `ξ = (x - p) √|a| / √|q|` (Sec. 5, Eq. 490). -/
def normConicCoordX (a b c x : ℝ) : ℝ :=
  (x - conicCenterX a b) * √|a| / √|conicVertexSqY a b c|

lemma normConicCoordX_def (a b c x : ℝ) :
    normConicCoordX a b c x = (x - conicCenterX a b) * √|a| / √|conicVertexSqY a b c| :=
  rfl

/-- Normalized vertical coordinate `η = y / √|q|` (Sec. 5, Eq. 490). -/
def normConicCoordY (a b c y : ℝ) : ℝ :=
  y / √|conicVertexSqY a b c|

lemma normConicCoordY_def (a b c y : ℝ) :
    normConicCoordY a b c y = y / √|conicVertexSqY a b c| :=
  rfl

private lemma real_eq_sign_mul_abs (r : ℝ) : r = Real.sign r * |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [Real.sign_of_neg hr, abs_of_neg hr]
  · simp
  · simp [Real.sign_of_pos hr, abs_of_pos hr]

/-- Normalized conic equation (Sec. 5, Eq. `\label{y2pq}` and Eq. 494): when `a ≠ 0` and
`q = conicVertexSqY a b c ≠ 0`, `(x, y) ∈ Q_{abc}` if and only if
`η² = (sgn a) ξ² + sgn q`. -/
theorem mem_conicCurve_iff_norm_sign_eq {a b c x y : ℝ} (ha : a ≠ 0)
    (hq : conicVertexSqY a b c ≠ 0) :
    (x, y) ∈ conicCurve a b c ↔
      normConicCoordY a b c y ^ 2 =
        Real.sign a * normConicCoordX a b c x ^ 2 + Real.sign (conicVertexSqY a b c) := by
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  have hq_abs : 0 < |conicVertexSqY a b c| := abs_pos.mpr hq
  have hasq : √|a| ^ 2 = |a| := Real.sq_sqrt ha_abs.le
  have hqsq : √|conicVertexSqY a b c| ^ 2 = |conicVertexSqY a b c| := Real.sq_sqrt hq_abs.le
  have hsign_a : a = Real.sign a * |a| := real_eq_sign_mul_abs a
  have hsign_q : conicVertexSqY a b c =
      Real.sign (conicVertexSqY a b c) * |conicVertexSqY a b c| :=
    real_eq_sign_mul_abs (conicVertexSqY a b c)
  rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha, normConicCoordX_def,
    normConicCoordY_def]
  set p := conicCenterX a b
  set q := conicVertexSqY a b c
  have halg : (y / √|q|) ^ 2 - (Real.sign a * ((x - p) * √|a| / √|q|) ^ 2 + Real.sign q) =
      (y ^ 2 - (a * (x - p) ^ 2 + q)) / |q| := by
    rw [div_pow, div_pow, mul_pow, hasq, hqsq]
    have hq_ne : |q| ≠ 0 := hq_abs.ne'
    field_simp
    conv_rhs => rw [hsign_a, hsign_q]
    ring
  dsimp only
  conv_rhs => rw [← sub_eq_zero, halg, div_eq_zero_iff, or_iff_left hq_abs.ne', sub_eq_zero]

/-- Fourth sign case of Section 5: when `sgn a = -1` and `sgn q = -1`, the normalized conic
equation `η² = (sgn a) ξ² + sgn q` has no real solutions. -/
theorem norm_conic_empty_of_neg_neg {a b c : ℝ} (hsa : Real.sign a = -1)
    (hsq : Real.sign (conicVertexSqY a b c) = -1) (ξ η : ℝ) :
    η ^ 2 ≠ Real.sign a * ξ ^ 2 + Real.sign (conicVertexSqY a b c) := by
  rw [hsa, hsq]
  intro h
  nlinarith [sq_nonneg ξ, sq_nonneg η]

/-- First trigonometric/hyperbolic case of Section 5 (`sgn a = 1`, `sgn q = -1`):
`(ξ, η) = (cosh θ, sinh θ)` satisfies `η² = (sgn a) ξ² + sgn q`, and `sinh θ = √(cosh² θ - 1)`
for `0 ≤ θ`. -/
theorem norm_conic_hyperbola_horizontal_cosh_sinh {a b c : ℝ} (hsa : Real.sign a = 1)
    (hsq : Real.sign (conicVertexSqY a b c) = -1) (θ : ℝ) :
    Real.sinh θ ^ 2 =
        Real.sign a * Real.cosh θ ^ 2 + Real.sign (conicVertexSqY a b c) ∧
      (0 ≤ θ → Real.sinh θ = √(Real.cosh θ ^ 2 - 1)) := by
  rw [hsa, hsq]
  have hid : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  refine ⟨by linarith, fun hθ => ?_⟩
  have hsinh_nonneg : 0 ≤ Real.sinh θ := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-θ) ≤ Real.exp θ := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [show Real.cosh θ ^ 2 - 1 = Real.sinh θ ^ 2 by linarith, Real.sqrt_sq hsinh_nonneg]

/-- Second trigonometric/hyperbolic case of Section 5 (`sgn a = -1`, `sgn q = 1`):
`(ξ, η) = (cos θ, sin θ)` satisfies `η² = (sgn a) ξ² + sgn q`, and `sin θ = √(1 - cos² θ)`
whenever `0 ≤ sin θ`. -/
theorem norm_conic_ellipse_cos_sin {a b c : ℝ} (hsa : Real.sign a = -1)
    (hsq : Real.sign (conicVertexSqY a b c) = 1) (θ : ℝ) :
    Real.sin θ ^ 2 =
        Real.sign a * Real.cos θ ^ 2 + Real.sign (conicVertexSqY a b c) ∧
      (0 ≤ Real.sin θ → Real.sin θ = √(1 - Real.cos θ ^ 2)) := by
  rw [hsa, hsq]
  have hid : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨by linarith, fun hsin => ?_⟩
  rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith, Real.sqrt_sq hsin]

/-- Third trigonometric/hyperbolic case of Section 5 (`sgn a = 1`, `sgn q = 1`):
`(ξ, η) = (sinh θ, cosh θ)` satisfies `η² = (sgn a) ξ² + sgn q` and `cosh θ = √(sinh² θ + 1)`
for every `θ : ℝ`. -/
theorem norm_conic_hyperbola_vertical_sinh_cosh {a b c : ℝ} (hsa : Real.sign a = 1)
    (hsq : Real.sign (conicVertexSqY a b c) = 1) (θ : ℝ) :
    Real.cosh θ ^ 2 =
        Real.sign a * Real.sinh θ ^ 2 + Real.sign (conicVertexSqY a b c) ∧
      Real.cosh θ = √(Real.sinh θ ^ 2 + 1) := by
  rw [hsa, hsq]
  have hid : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  refine ⟨by linarith, ?_⟩
  rw [show Real.sinh θ ^ 2 + 1 = Real.cosh θ ^ 2 by linarith,
    Real.sqrt_sq (Real.cosh_pos θ).le]

/-! ### Weierstrass half-angle rational reductions `t = tan(θ/2)` and `t = tanh(θ/2)` -/

/-- Rational function `2 t / (1 + t²)` representing `sin θ` under `t = tan(θ / 2)`. -/
def weierstrassTrigSinRat : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 2 * Polynomial.X) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 1 + Polynomial.X ^ 2)

/-- Rational function `(1 - t²) / (1 + t²)` representing `cos θ` under `t = tan(θ / 2)`. -/
def weierstrassTrigCosRat : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 1 - Polynomial.X ^ 2) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 1 + Polynomial.X ^ 2)

/-- Rational function `2 / (1 + t²)` representing `dθ/dt` under `θ = 2 arctan t`. -/
def weierstrassTrigDerivRat : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 2) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 1 + Polynomial.X ^ 2)

private lemma one_add_sq_ne_zero (t : ℝ) : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity

lemma weierstrassTrigSinRat_definedAt (t : ℝ) : ratFuncDefinedAt weierstrassTrigSinRat t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa using one_add_sq_ne_zero t)

@[simp]
lemma weierstrassTrigSinRat_eval (t : ℝ) :
    ratFuncEval weierstrassTrigSinRat t = 2 * t / (1 + t ^ 2) := by
  rw [weierstrassTrigSinRat,
    ratFuncEval_algebraMap_div _ (by simpa using one_add_sq_ne_zero t)]
  simp

lemma weierstrassTrigCosRat_definedAt (t : ℝ) : ratFuncDefinedAt weierstrassTrigCosRat t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa using one_add_sq_ne_zero t)

@[simp]
lemma weierstrassTrigCosRat_eval (t : ℝ) :
    ratFuncEval weierstrassTrigCosRat t = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [weierstrassTrigCosRat,
    ratFuncEval_algebraMap_div _ (by simpa using one_add_sq_ne_zero t)]
  simp

lemma weierstrassTrigDerivRat_definedAt (t : ℝ) : ratFuncDefinedAt weierstrassTrigDerivRat t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa using one_add_sq_ne_zero t)

@[simp]
lemma weierstrassTrigDerivRat_eval (t : ℝ) :
    ratFuncEval weierstrassTrigDerivRat t = 2 / (1 + t ^ 2) := by
  rw [weierstrassTrigDerivRat,
    ratFuncEval_algebraMap_div _ (by simpa using one_add_sq_ne_zero t)]
  simp

/-- Trigonometric half-angle identities for `t = tan(θ / 2)` (`cos(θ / 2) ≠ 0`). -/
theorem sin_cos_half_angle_tan {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    let t := Real.tan (θ / 2)
    Real.sin θ = 2 * t / (1 + t ^ 2) ∧ Real.cos θ = (1 - t ^ 2) / (1 + t ^ 2) := by
  intro t
  have hsin_dbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [two_mul, add_halves] at h
  have hcos_dbl : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [two_mul, add_halves] at h
    have hid : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (θ / 2)
    linarith
  have hpyth : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ / 2)
  dsimp [t]
  rw [Real.tan_eq_sin_div_cos]
  constructor
  · rw [hsin_dbl]
    field_simp
    rw [hpyth]
    ring
  · rw [hcos_dbl]
    field_simp
    rw [hpyth]
    ring

/-- Rational reduction of trigonometric integrals `∫ R(cos θ, sin θ) dθ` to `RatFunc ℝ` via
`θ = 2 arctan t` (`t = tan(θ / 2)`). -/
theorem integral_bivariateRatEval_cos_sin_eq_ratFunc {t₀ t₁ : ℝ}
    (P Q : MvPolynomial (Fin 2) ℝ)
    (hQ : ∀ t ∈ Set.uIcc t₀ t₁,
      MvPolynomial.eval ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)] Q ≠ 0) :
    ∫ θ in (2 * Real.arctan t₀)..(2 * Real.arctan t₁),
        bivariateRatEval P Q (Real.cos θ) (Real.sin θ) =
      ∫ t in t₀..t₁,
        ratFuncEval (bivariateRatCompose P Q weierstrassTrigCosRat
          weierstrassTrigSinRat weierstrassTrigDerivRat) t := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun s => 2 * Real.arctan s) (ratFuncEval weierstrassTrigDerivRat t) t := by
    intro t _
    rw [weierstrassTrigDerivRat_eval]
    convert (Real.hasDerivAt_arctan t).const_mul 2 using 1
    ring
  have hcont_d : ContinuousOn (ratFuncEval weierstrassTrigDerivRat) (Set.uIcc t₀ t₁) :=
    continuousOn_ratFuncEval (fun t _ => weierstrassTrigDerivRat_definedAt t)
  have hQ_img : ∀ θ ∈ (fun s => 2 * Real.arctan s) '' Set.uIcc t₀ t₁,
      MvPolynomial.eval ![Real.cos θ, Real.sin θ] Q ≠ 0 := by
    rintro θ ⟨t, ht, rfl⟩
    have hcos_ne : Real.cos ((2 * Real.arctan t) / 2) ≠ 0 := by
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact (Real.cos_arctan_pos t).ne'
    have htan : Real.tan ((2 * Real.arctan t) / 2) = t := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
    have hsc := sin_cos_half_angle_tan hcos_ne
    dsimp only at hsc
    rw [htan] at hsc
    rw [hsc.1, hsc.2]
    exact hQ t ht
  have hg_cont : ContinuousOn (fun θ => bivariateRatEval P Q (Real.cos θ) (Real.sin θ))
      ((fun s => 2 * Real.arctan s) '' Set.uIcc t₀ t₁) :=
    continuousOn_bivariateRatEval P Q Real.continuous_cos.continuousOn
      Real.continuous_sin.continuousOn hQ_img
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hg_cont
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht => ?_
  dsimp only [Function.comp_apply]
  have hcos_ne : Real.cos ((2 * Real.arctan t) / 2) ≠ 0 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact (Real.cos_arctan_pos t).ne'
  have htan : Real.tan ((2 * Real.arctan t) / 2) = t := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  have hsc := sin_cos_half_angle_tan hcos_ne
  dsimp only at hsc
  rw [htan] at hsc
  have hcomp := (bivariateRatCompose_definedAt_and_eval P Q
    (weierstrassTrigCosRat_definedAt t) (weierstrassTrigSinRat_definedAt t)
    (weierstrassTrigDerivRat_definedAt t) (by
      rw [weierstrassTrigCosRat_eval, weierstrassTrigSinRat_eval]
      exact hQ t ht)).2
  rw [weierstrassTrigCosRat_eval, weierstrassTrigSinRat_eval] at hcomp
  rw [hsc.1, hsc.2, hcomp]

/-- Rational function `2 t / (1 - t²)` representing `sinh θ` under `t = tanh(θ / 2)`. -/
def weierstrassHypSinhRat : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 2 * Polynomial.X) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 1 - Polynomial.X ^ 2)

/-- Rational function `(1 + t²) / (1 - t²)` representing `cosh θ` under `t = tanh(θ / 2)`. -/
def weierstrassHypCoshRat : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 1 + Polynomial.X ^ 2) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 1 - Polynomial.X ^ 2)

/-- Rational function `2 / (1 - t²)` representing `dθ/dt` under `θ = 2 artanh t`. -/
def weierstrassHypDerivRat : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 2) /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 1 - Polynomial.X ^ 2)

lemma weierstrassHypSinhRat_definedAt {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    ratFuncDefinedAt weierstrassHypSinhRat t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa using ht)

@[simp]
lemma weierstrassHypSinhRat_eval {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    ratFuncEval weierstrassHypSinhRat t = 2 * t / (1 - t ^ 2) := by
  rw [weierstrassHypSinhRat, ratFuncEval_algebraMap_div _ (by simpa using ht)]
  simp

lemma weierstrassHypCoshRat_definedAt {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    ratFuncDefinedAt weierstrassHypCoshRat t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa using ht)

@[simp]
lemma weierstrassHypCoshRat_eval {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    ratFuncEval weierstrassHypCoshRat t = (1 + t ^ 2) / (1 - t ^ 2) := by
  rw [weierstrassHypCoshRat, ratFuncEval_algebraMap_div _ (by simpa using ht)]
  simp

lemma weierstrassHypDerivRat_definedAt {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    ratFuncDefinedAt weierstrassHypDerivRat t :=
  ratFuncDefinedAt_algebraMap_div _ (by simpa using ht)

@[simp]
lemma weierstrassHypDerivRat_eval {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    ratFuncEval weierstrassHypDerivRat t = 2 / (1 - t ^ 2) := by
  rw [weierstrassHypDerivRat, ratFuncEval_algebraMap_div _ (by simpa using ht)]
  simp

private lemma hasDerivAt_artanh_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - t ^ 2)) t := by
  have h1 : 0 < 1 + t := by linarith [ht.1]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have hpos : (1 + t) / (1 - t) ≠ 0 := (div_pos h1 h2).ne'
  have hnum : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    hnum.div hden h2.ne'
  have hlog : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)))
      (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) t :=
    hdiv.log hpos
  have hmul : HasDerivAt (fun s : ℝ => 1 / 2 * Real.log ((1 + s) / (1 - s)))
      (1 / 2 * (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t)))) t :=
    hlog.const_mul (1 / 2)
  have hnhds : ∀ᶠ s in 𝓝 t, Real.artanh s = 1 / 2 * Real.log ((1 + s) / (1 - s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    have hs2 : 0 < 1 - s := by linarith [hs.2]
    have hs_pos : 0 < (1 + s) / (1 - s) := div_pos hs1 hs2
    have hsq_pos : 0 < √((1 + s) / (1 - s)) := Real.sqrt_pos.mpr hs_pos
    have hlog_sq : 2 * Real.log √((1 + s) / (1 - s)) = Real.log ((1 + s) / (1 - s)) := by
      rw [two_mul, ← Real.log_mul hsq_pos.ne' hsq_pos.ne', Real.mul_self_sqrt hs_pos.le]
    unfold Real.artanh
    linarith
  refine (hmul.congr_of_eventuallyEq hnhds).congr_deriv ?_
  have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  field_simp [h1.ne', h2.ne', h1t]
  ring

private lemma tanh_artanh_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.tanh (Real.artanh t) = t := by
  have h1 : 0 < 1 + t := by linarith [ht.1]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have hpos : 0 < (1 + t) / (1 - t) := div_pos h1 h2
  have hart : Real.artanh t = 1 / 2 * Real.log ((1 + t) / (1 - t)) := by
    have hsq_pos : 0 < √((1 + t) / (1 - t)) := Real.sqrt_pos.mpr hpos
    have hlog_sq : 2 * Real.log √((1 + t) / (1 - t)) = Real.log ((1 + t) / (1 - t)) := by
      rw [two_mul, ← Real.log_mul hsq_pos.ne' hsq_pos.ne', Real.mul_self_sqrt hpos.le]
    unfold Real.artanh
    linarith
  set E := Real.exp (Real.artanh t)
  have hE_ne : E ≠ 0 := Real.exp_ne_zero _
  have hE_sq : E ^ 2 = (1 + t) / (1 - t) := by
    dsimp [E]
    rw [← Real.exp_nat_mul, hart]
    have h2l : (2 : ℝ) * (1 / 2 * Real.log ((1 + t) / (1 - t))) =
        Real.log ((1 + t) / (1 - t)) := by ring
    push_cast
    rw [h2l, Real.exp_log hpos]
  rw [Real.tanh_eq, Real.exp_neg]
  change (E - E⁻¹) / (E + E⁻¹) = t
  have hnum : E - E⁻¹ = (E ^ 2 - 1) / E := by field_simp
  have hden : E + E⁻¹ = (E ^ 2 + 1) / E := by field_simp
  rw [hnum, hden, div_div_div_cancel_right₀ hE_ne, hE_sq]
  field_simp [h2.ne']
  ring

/-- Hyperbolic half-angle identities for `t = tanh(θ / 2)`. -/
theorem sinh_cosh_half_angle_tanh (θ : ℝ) :
    let t := Real.tanh (θ / 2)
    1 - t ^ 2 ≠ 0 ∧ Real.sinh θ = 2 * t / (1 - t ^ 2) ∧
      Real.cosh θ = (1 + t ^ 2) / (1 - t ^ 2) := by
  intro t
  have hcosh_ne : Real.cosh (θ / 2) ≠ 0 := (Real.cosh_pos (θ / 2)).ne'
  have hid : Real.cosh (θ / 2) ^ 2 - Real.sinh (θ / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (θ / 2)
  have hden : 1 - t ^ 2 ≠ 0 := by
    dsimp [t]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [hid]
  refine ⟨hden, ?_, ?_⟩
  · have hsinh_dbl : Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) := by
      have h := Real.sinh_two_mul (θ / 2)
      rwa [two_mul, add_halves] at h
    dsimp [t]
    rw [hsinh_dbl, Real.tanh_eq_sinh_div_cosh]
    field_simp
    rw [hid]
    ring
  · have hcosh_dbl : Real.cosh θ = Real.cosh (θ / 2) ^ 2 + Real.sinh (θ / 2) ^ 2 := by
      have h := Real.cosh_two_mul (θ / 2)
      rw [two_mul, add_halves] at h
      linarith
    dsimp [t]
    rw [hcosh_dbl, Real.tanh_eq_sinh_div_cosh]
    field_simp
    exact hid

/-- Rational reduction of hyperbolic integrals `∫ R(sinh θ, cosh θ) dθ` to `RatFunc ℝ` via
`θ = 2 artanh t` (`t = tanh(θ / 2)`) on `t ∈ (-1, 1)`. -/
theorem integral_bivariateRatEval_sinh_cosh_eq_ratFunc {t₀ t₁ : ℝ}
    (P Q : MvPolynomial (Fin 2) ℝ)
    (ht_mem : ∀ t ∈ Set.uIcc t₀ t₁, t ∈ Set.Ioo (-1 : ℝ) 1)
    (hQ : ∀ t ∈ Set.uIcc t₀ t₁,
      MvPolynomial.eval ![2 * t / (1 - t ^ 2), (1 + t ^ 2) / (1 - t ^ 2)] Q ≠ 0) :
    ∫ θ in (2 * Real.artanh t₀)..(2 * Real.artanh t₁),
        bivariateRatEval P Q (Real.sinh θ) (Real.cosh θ) =
      ∫ t in t₀..t₁,
        ratFuncEval (bivariateRatCompose P Q weierstrassHypSinhRat
          weierstrassHypCoshRat weierstrassHypDerivRat) t := by
  have ht_den : ∀ t ∈ Set.uIcc t₀ t₁, 1 - t ^ 2 ≠ 0 := by
    intro t ht
    have h := ht_mem t ht
    nlinarith [h.1, h.2]
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun s => 2 * Real.artanh s) (ratFuncEval weierstrassHypDerivRat t) t := by
    intro t ht
    rw [weierstrassHypDerivRat_eval (ht_den t ht)]
    have h1 := (hasDerivAt_artanh_of_mem_Ioo (ht_mem t ht)).const_mul 2
    refine h1.congr_deriv ?_
    ring
  have hcont_d : ContinuousOn (ratFuncEval weierstrassHypDerivRat) (Set.uIcc t₀ t₁) :=
    continuousOn_ratFuncEval (fun t ht => weierstrassHypDerivRat_definedAt (ht_den t ht))
  have hQ_img : ∀ θ ∈ (fun s => 2 * Real.artanh s) '' Set.uIcc t₀ t₁,
      MvPolynomial.eval ![Real.sinh θ, Real.cosh θ] Q ≠ 0 := by
    rintro θ ⟨t, ht, rfl⟩
    have htanh : Real.tanh ((2 * Real.artanh t) / 2) = t := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, tanh_artanh_of_mem_Ioo (ht_mem t ht)]
    have hsc := sinh_cosh_half_angle_tanh (2 * Real.artanh t)
    dsimp only at hsc
    rw [htanh] at hsc
    rw [hsc.2.1, hsc.2.2]
    exact hQ t ht
  have hg_cont : ContinuousOn (fun θ => bivariateRatEval P Q (Real.sinh θ) (Real.cosh θ))
      ((fun s => 2 * Real.artanh s) '' Set.uIcc t₀ t₁) :=
    continuousOn_bivariateRatEval P Q Real.continuous_sinh.continuousOn
      Real.continuous_cosh.continuousOn hQ_img
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hg_cont
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht => ?_
  dsimp only [Function.comp_apply]
  have htanh : Real.tanh ((2 * Real.artanh t) / 2) = t := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, tanh_artanh_of_mem_Ioo (ht_mem t ht)]
  have hsc := sinh_cosh_half_angle_tanh (2 * Real.artanh t)
  dsimp only at hsc
  rw [htanh] at hsc
  have hcomp := (bivariateRatCompose_definedAt_and_eval P Q
    (weierstrassHypSinhRat_definedAt (ht_den t ht))
    (weierstrassHypCoshRat_definedAt (ht_den t ht))
    (weierstrassHypDerivRat_definedAt (ht_den t ht)) (by
      rw [weierstrassHypSinhRat_eval (ht_den t ht), weierstrassHypCoshRat_eval (ht_den t ht)]
      exact hQ t ht)).2
  rw [weierstrassHypSinhRat_eval (ht_den t ht), weierstrassHypCoshRat_eval (ht_den t ht)] at hcomp
  rw [hsc.2.1, hsc.2.2, hcomp]

/-- Direct coincidence between the hyperbolic Weierstrass substitution `t = tanh(θ / 2)` on
`η² = ξ² + 1` and the fourth Euler substitution for `a = 1, b = 0, c = 1` (`p = 0, q = 1`). -/
theorem weierstrassHyp_eq_fourthEuler {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    ratFuncEval weierstrassHypSinhRat t = fourthEulerX 1 0 1 1 t ∧
      ratFuncEval weierstrassHypCoshRat t = fourthEulerY 1 0 1 1 t := by
  rw [weierstrassHypSinhRat_eval ht, weierstrassHypCoshRat_eval ht,
    fourthEulerX_def, fourthEulerY_def, conicCenterX_def, conicVertexSqY_def, discrim]
  norm_num

end Papers.arxiv_2310_12160
