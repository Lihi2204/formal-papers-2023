module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Subproblems for 2-by-2 Block Updates

This module formalizes the one-dimensional trigonometric minimization theory for the `k = 2`
block coordinate descent subproblems in Ganzhao Yuan's paper on nonsmooth composite optimization
under orthogonality constraints (`arXiv:2304.03641v4`,
`iclr2026_conference.tex`).

## Main declarations

- `oneDimCircleObj`, `tanPosObj`, `tanNegObj`, `circlePos`, `circleNeg`: tangent-substitution
  reformulation of the one-dimensional unit-circle subproblem, including
  `oneDimCircleObj_circlePos`, `oneDimCircleObj_circleNeg`, `cos_sin_eq_circlePos_of_cos_pos`,
  `cos_sin_eq_circleNeg_of_cos_neg`, and `oneDimCircleObj_separable_concat`.
- `counterexample_lemma_one_dim_tan_cos_zero`, `min_tan_le_oneDimCircleObj_of_cos_ne_zero`,
  `isMinOn_oneDimCircleObj_of_tan_and_vertical`: sharpness witness showing that the `cos θ = 0`
  vertical candidates `(0, ±1)` included in Lemma 8.1 are strictly necessary in the tangent
  substitution, together with the full four-candidate global characterization of Lemma 8.1.
- `oneDimCircleERealObj`, `tanPosERealObj`, `tanNegERealObj`, `oneDimCircleERealObj_circlePos`,
  `oneDimCircleERealObj_circleNeg`, `min_tan_le_oneDimCircleERealObj_of_cos_ne_zero`,
  `isMinOn_oneDimCircleERealObj_of_tan_and_vertical`, `oneDimCircleERealObj_separable_concat`,
  `nonvacuity_oneDimCircleERealObj_fin2`: extended-real generalizations of the unit-circle
  tangent reduction supporting `⊤`-valued indicator penalties, plus a `Fin 2` non-vacuity witness.
- `smoothTanObj`, `hasDerivAt_smoothTanObj`, `quartic_eq_zero_of_deriv_smoothTanObj_eq_zero`,
  `breakpoint_linear_eq_zero_iff`, `nonneg_add_mul_iff_bounds`: smooth derivative, quartic
  criticality equation, and linear / nonnegativity breakpoint characterizations for the breakpoint
  searching method.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`):

- Lemma 7.8 (`\label{eq:lemma:cos:sin:cos:sin}`, `iclr2026_conference.tex:1711–1732`):
  `circlePos`, `circleNeg`, `cos_sin_eq_circlePos_of_cos_pos`, `cos_sin_eq_circleNeg_of_cos_neg`.
- Lemma 8.1 (`\label{lemma:one:dim:tan}`, `iclr2026_conference.tex:2061–2132`, Appendix B
  `\label{app:sect:bps}`): `oneDimCircleObj`, `tanPosObj`, `tanNegObj`, `circlePos`, `circleNeg`,
  `oneDimCircleObj_circlePos`, `oneDimCircleObj_circleNeg`,
  `counterexample_lemma_one_dim_tan_cos_zero`, `min_tan_le_oneDimCircleObj_of_cos_ne_zero`,
  `isMinOn_oneDimCircleObj_of_tan_and_vertical`, `oneDimCircleObj_separable_concat`, together with
  their `EReal` counterparts `oneDimCircleERealObj`, `tanPosERealObj`, `tanNegERealObj`,
  `isMinOn_oneDimCircleERealObj_of_tan_and_vertical`, and `oneDimCircleERealObj_separable_concat`.
- Appendix B (`\label{app:sect:bps}`, Breakpoint Searching Method,
  `iclr2026_conference.tex:2134–2179`): `smoothTanObj`, `hasDerivAt_smoothTanObj`,
  `quartic_eq_zero_of_deriv_smoothTanObj_eq_zero`, `breakpoint_linear_eq_zero_iff`,
  `nonneg_add_mul_iff_bounds`.

## Source notes

- Active Lemma 8.1 (`iclr2026_conference.tex:2061–2122`, `\label{lemma:one:dim:tan}`) already
  explicitly includes the two vertical points `[0, 1]` and `[0, -1]` alongside `[c₁, s₁]` and
  `[c₂, s₂]` in its candidate set `{[c₁, s₁], [c₂, s₂], [0, 1], [0, -1]}`.
  `isMinOn_oneDimCircleObj_of_tan_and_vertical` formalizes this full Lemma 8.1 statement (and
  `isMinOn_oneDimCircleERealObj_of_tan_and_vertical` generalizes it to `EReal`), while
  `counterexample_lemma_one_dim_tan_cos_zero` witnesses why the vertical points `[0, 1]` and
  `[0, -1]` are strictly necessary when the global minimum is attained at `cos θ = 0`.
- In the Breakpoint Searching Method (`iclr2026_conference.tex:2153, 2169`), solving
  `(x + t • y) i = 0` for `y i ≠ 0` yields `t = -(x i / y i)` (`breakpoint_linear_eq_zero_iff`),
  whereas the `ℓ₀` and `ℓ₁` breakpoint formulas in the text write `+x_i / y_i` without the minus
  sign (the `I_{≥ 0}` case at `iclr2026_conference.tex:2178` uses the correct `-x_i / y_i`).
-/

public section

namespace Papers.arxiv_2304_03641

private lemma exists_angle_of_sq_add_sq_eq_one {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = u ∧ Real.sin θ = v := by
  let z : ℂ := ⟨u, v⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (u * u + v * v) = 1
    rw [← sq, ← sq, h, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨z.arg, ?_, ?_⟩
  · have := Complex.cos_arg hz_ne
    rw [hnorm, div_one] at this
    exact this
  · have := Complex.sin_arg z
    rw [hnorm, div_one] at this
    exact this

/-! ### Tangent substitution for the 1D unit-circle subproblem -/

/-- One-dimensional objective evaluated at a point `cs = (c, s) ∈ ℝ × ℝ` on the unit circle. -/
def oneDimCircleObj {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (cs : ℝ × ℝ) : ℝ :=
  a * cs.1 + b * cs.2 + c * cs.1 ^ 2 + d * cs.1 * cs.2 + e * cs.2 ^ 2 +
    h' (cs.1 • x + cs.2 • y)

/-- Defining equation for `oneDimCircleObj`. -/
theorem oneDimCircleObj_def {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (cs : ℝ × ℝ) :
    oneDimCircleObj a b c d e h' x y cs =
      a * cs.1 + b * cs.2 + c * cs.1 ^ 2 + d * cs.1 * cs.2 + e * cs.2 ^ 2 +
        h' (cs.1 • x + cs.2 • y) := by
  unfold oneDimCircleObj; rfl

/-- Positive-cosine tangent-substituted objective `p(t)` with `w = c - e`. -/
noncomputable def tanPosObj {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (t : ℝ) : ℝ :=
  (a + b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) +
    h' ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y))

/-- Defining equation for `tanPosObj`. -/
theorem tanPosObj_def {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (t : ℝ) :
    tanPosObj a b w d h' x y t =
      (a + b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) +
        h' ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) := by
  unfold tanPosObj; rfl

/-- Negative-cosine tangent-substituted objective `p̃(t)` with `w = c - e`. -/
noncomputable def tanNegObj {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (t : ℝ) : ℝ :=
  (-a - b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) +
    h' ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y))

/-- Defining equation for `tanNegObj`. -/
theorem tanNegObj_def {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (t : ℝ) :
    tanNegObj a b w d h' x y t =
      (-a - b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) +
        h' ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y)) := by
  unfold tanNegObj; rfl

/-- Unit-circle point `(1 / √(1 + t²), t / √(1 + t²))` corresponding to `cos θ > 0`, `tan θ = t`. -/
noncomputable def circlePos (t : ℝ) : ℝ × ℝ :=
  (1 / Real.sqrt (1 + t ^ 2), t / Real.sqrt (1 + t ^ 2))

/-- Defining equation for `circlePos`. -/
theorem circlePos_def (t : ℝ) :
    circlePos t = (1 / Real.sqrt (1 + t ^ 2), t / Real.sqrt (1 + t ^ 2)) := by
  unfold circlePos; rfl

/-- Unit-circle point `(-1 / √(1 + t²), -t / √(1 + t²))` corresponding to `cos θ < 0`,
`tan θ = t`. -/
noncomputable def circleNeg (t : ℝ) : ℝ × ℝ :=
  (-1 / Real.sqrt (1 + t ^ 2), -t / Real.sqrt (1 + t ^ 2))

/-- Defining equation for `circleNeg`. -/
theorem circleNeg_def (t : ℝ) :
    circleNeg t = (-1 / Real.sqrt (1 + t ^ 2), -t / Real.sqrt (1 + t ^ 2)) := by
  unfold circleNeg; rfl

/-- `circlePos t` lies on the unit circle for every `t : ℝ`. -/
theorem circlePos_sq_add_sq (t : ℝ) :
    (circlePos t).1 ^ 2 + (circlePos t).2 ^ 2 = 1 := by
  rw [circlePos_def]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  dsimp only
  field_simp
  linarith

/-- `circleNeg t` lies on the unit circle for every `t : ℝ`. -/
theorem circleNeg_sq_add_sq (t : ℝ) :
    (circleNeg t).1 ^ 2 + (circleNeg t).2 ^ 2 = 1 := by
  rw [circleNeg_def]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  dsimp only
  field_simp
  linarith

/-- Evaluating `oneDimCircleObj` at `circlePos t` equals `tanPosObj` with `w = c - e` plus `e`. -/
theorem oneDimCircleObj_circlePos {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (t : ℝ) :
    oneDimCircleObj a b c d e h' x y (circlePos t) =
      tanPosObj a b (c - e) d h' x y t + e := by
  rw [oneDimCircleObj_def, tanPosObj_def, circlePos_def]
  dsimp only
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hvec :
      (1 / Real.sqrt (1 + t ^ 2)) • x + (t / Real.sqrt (1 + t ^ 2)) • y =
        (1 / Real.sqrt (1 + t ^ 2)) • (x + t • y) := by
    ext i
    simp [Pi.add_apply, Pi.smul_apply]
    ring
  rw [hvec]
  set s := Real.sqrt (1 + t ^ 2)
  have hpoly :
      a * (1 / s) + b * (t / s) + c * (1 / s) ^ 2 + d * (1 / s) * (t / s) + e * (t / s) ^ 2 =
        (a + b * t) / s + (c - e + d * t) / (1 + t ^ 2) + e := by
    rw [← hsq]
    field_simp [hne]
    rw [hsq]
    ring
  linarith

/-- Evaluating `oneDimCircleObj` at `circleNeg t` equals `tanNegObj` with `w = c - e` plus `e`. -/
theorem oneDimCircleObj_circleNeg {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (t : ℝ) :
    oneDimCircleObj a b c d e h' x y (circleNeg t) =
      tanNegObj a b (c - e) d h' x y t + e := by
  rw [oneDimCircleObj_def, tanNegObj_def, circleNeg_def]
  dsimp only
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hvec :
      (-1 / Real.sqrt (1 + t ^ 2)) • x + (-t / Real.sqrt (1 + t ^ 2)) • y =
        (1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y) := by
    ext i
    simp [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
    ring
  rw [hvec]
  set s := Real.sqrt (1 + t ^ 2)
  have hpoly :
      a * (-1 / s) + b * (-t / s) + c * (-1 / s) ^ 2 + d * (-1 / s) * (-t / s) +
          e * (-t / s) ^ 2 =
        (-a - b * t) / s + (c - e + d * t) / (1 + t ^ 2) + e := by
    rw [← hsq]
    field_simp [hne]
    rw [hsq]
    ring
  linarith

/-- Whenever `cos θ > 0`, the unit-circle point `(cos θ, sin θ)` equals `circlePos (tan θ)`. -/
theorem cos_sin_eq_circlePos_of_cos_pos {θ : ℝ} (hcos : 0 < Real.cos θ) :
    (Real.cos θ, Real.sin θ) = circlePos (Real.tan θ) := by
  have hne : Real.cos θ ≠ 0 := ne_of_gt hcos
  have h1 : 1 + Real.tan θ ^ 2 = (1 / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have htrig := Real.cos_sq_add_sin_sq θ
    field_simp
    linarith
  have hsqrt : Real.sqrt (1 + Real.tan θ ^ 2) = 1 / Real.cos θ := by
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [circlePos_def, hsqrt, Real.tan_eq_sin_div_cos]
  ext
  · simp
  · field_simp

/-- Whenever `cos θ < 0`, the unit-circle point `(cos θ, sin θ)` equals `circleNeg (tan θ)`. -/
theorem cos_sin_eq_circleNeg_of_cos_neg {θ : ℝ} (hcos : Real.cos θ < 0) :
    (Real.cos θ, Real.sin θ) = circleNeg (Real.tan θ) := by
  have hne : Real.cos θ ≠ 0 := ne_of_lt hcos
  have h1 : 1 + Real.tan θ ^ 2 = (-1 / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have htrig := Real.cos_sq_add_sin_sq θ
    field_simp
    linarith
  have hneg_pos : 0 ≤ -1 / Real.cos θ := by
    have : 0 < -Real.cos θ := neg_pos.mpr hcos
    rw [show -1 / Real.cos θ = 1 / (-Real.cos θ) by ring]
    positivity
  have hsqrt : Real.sqrt (1 + Real.tan θ ^ 2) = -1 / Real.cos θ := by
    rw [h1, Real.sqrt_sq hneg_pos]
  rw [circleNeg_def, hsqrt, Real.tan_eq_sin_div_cos]
  ext
  · field_simp
  · field_simp

/-- Sharpness witness for the vertical candidates `[0, 1]` and `[0, -1]` in Lemma 8.1
(`\label{lemma:one:dim:tan}`, `iclr2026_conference.tex:2061–2132`): tangent substitution alone
(`circlePos` / `circleNeg`) omits global minimizers with `cos θ = 0`, so the two vertical points
explicitly included in Lemma 8.1 are strictly necessary. For `a = 0, b = 1, c = d = e = 0, h' = 0`
(`m = 1`), the minimum `-1` on the unit circle is attained at `θ = -π / 2` where
`(cos θ, sin θ) = (0, -1)`, while both `circlePos t` and `circleNeg t` strictly exceed `-1` for all
`t : ℝ`, and neither `tanPosObj` nor `tanNegObj` admits a minimizer on `ℝ`. -/
theorem counterexample_lemma_one_dim_tan_cos_zero :
    let F : ℝ × ℝ → ℝ := oneDimCircleObj (m := 1) 0 1 0 0 0 (fun _ ↦ 0) 0 0
    (Real.cos (-Real.pi / 2), Real.sin (-Real.pi / 2)) = (0, -1) ∧
    F (Real.cos (-Real.pi / 2), Real.sin (-Real.pi / 2)) = -1 ∧
    IsMinOn (fun θ ↦ F (Real.cos θ, Real.sin θ)) Set.univ (-Real.pi / 2) ∧
    (∀ t : ℝ, -1 < F (circlePos t)) ∧
    (∀ t : ℝ, -1 < F (circleNeg t)) ∧
    (¬ ∃ t : ℝ, IsMinOn (tanPosObj (m := 1) 0 1 0 0 (fun _ ↦ 0) 0 0) Set.univ t) ∧
    (¬ ∃ t : ℝ, IsMinOn (tanNegObj (m := 1) 0 1 0 0 (fun _ ↦ 0) 0 0) Set.univ t) := by
  intro F
  have hcs : (Real.cos (-Real.pi / 2), Real.sin (-Real.pi / 2)) = (0, -1) := by
    rw [neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hF_eval : ∀ cs : ℝ × ℝ, F cs = cs.2 := by
    intro cs
    simp [F, oneDimCircleObj_def]
  have hval : F (Real.cos (-Real.pi / 2), Real.sin (-Real.pi / 2)) = -1 := by
    rw [hF_eval, hcs]
  have hmin : IsMinOn (fun θ ↦ F (Real.cos θ, Real.sin θ)) Set.univ (-Real.pi / 2) := by
    intro θ _
    change F (Real.cos (-Real.pi / 2), Real.sin (-Real.pi / 2)) ≤ F (Real.cos θ, Real.sin θ)
    rw [hval, hF_eval]
    exact Real.neg_one_le_sin θ
  have hlt_aux : ∀ t : ℝ, -1 < t / Real.sqrt (1 + t ^ 2) := by
    intro t
    have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [lt_div_iff₀ hpos]
    have hsq : t ^ 2 < (Real.sqrt (1 + t ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have habs : |t| < Real.sqrt (1 + t ^ 2) := by
      rw [← abs_of_nonneg (le_of_lt hpos)]
      exact sq_lt_sq.mp hsq
    linarith [(abs_lt.mp habs).1]
  have hpos_gt : ∀ t : ℝ, -1 < F (circlePos t) := by
    intro t
    rw [hF_eval, circlePos_def]
    exact hlt_aux t
  have hneg_gt : ∀ t : ℝ, -1 < F (circleNeg t) := by
    intro t
    rw [hF_eval, circleNeg_def]
    simpa [neg_div] using hlt_aux (-t)
  have hstrict_inc : ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      t₁ / Real.sqrt (1 + t₁ ^ 2) < t₂ / Real.sqrt (1 + t₂ ^ 2) := by
    intro t₁ t₂ hlt
    have h1 : 0 < Real.sqrt (1 + t₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt (1 + t₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_div_iff₀ h1 h2]
    by_cases ht1 : 0 ≤ t₁
    · have ht2 : 0 ≤ t₂ := le_of_lt (lt_of_le_of_lt ht1 hlt)
      have hsq : (t₁ * Real.sqrt (1 + t₂ ^ 2)) ^ 2 < (t₂ * Real.sqrt (1 + t₁ ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [mul_nonneg ht1 (le_of_lt h2), mul_nonneg ht2 (le_of_lt h1)]
    · push Not at ht1
      by_cases ht2 : 0 ≤ t₂
      · have hL : t₁ * Real.sqrt (1 + t₂ ^ 2) < 0 := mul_neg_of_neg_of_pos ht1 h2
        have hR : 0 ≤ t₂ * Real.sqrt (1 + t₁ ^ 2) := mul_nonneg ht2 (le_of_lt h1)
        linarith
      · push Not at ht2
        have hsq : (t₂ * Real.sqrt (1 + t₁ ^ 2)) ^ 2 < (t₁ * Real.sqrt (1 + t₂ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith
        have hL : t₁ * Real.sqrt (1 + t₂ ^ 2) < 0 := mul_neg_of_neg_of_pos ht1 h2
        have hR : t₂ * Real.sqrt (1 + t₁ ^ 2) < 0 := mul_neg_of_neg_of_pos ht2 h1
        nlinarith
  have hno_pos :
      ¬ ∃ t : ℝ, IsMinOn (tanPosObj (m := 1) 0 1 0 0 (fun _ ↦ 0) 0 0) Set.univ t := by
    rintro ⟨t, ht⟩
    have hle := isMinOn_iff.mp ht (t - 1) (Set.mem_univ (t - 1))
    simp only [tanPosObj_def, zero_add, one_mul, zero_mul, zero_div, add_zero] at hle
    have := hstrict_inc (t - 1) t (by linarith)
    linarith
  have hno_neg :
      ¬ ∃ t : ℝ, IsMinOn (tanNegObj (m := 1) 0 1 0 0 (fun _ ↦ 0) 0 0) Set.univ t := by
    rintro ⟨t, ht⟩
    have hle := isMinOn_iff.mp ht (t + 1) (Set.mem_univ (t + 1))
    simp only [tanNegObj_def, neg_zero, zero_sub, one_mul, zero_mul, zero_div, add_zero,
      neg_div] at hle
    have := hstrict_inc t (t + 1) (by linarith)
    linarith
  exact ⟨hcs, hval, hmin, hpos_gt, hneg_gt, hno_pos, hno_neg⟩

/-- Tangent-substitution optimality on the open locus `cos θ ≠ 0`: if `t_pos` and `t_neg` minimize
`tanPosObj` and `tanNegObj` respectively, then `min (F (circlePos t_pos)) (F (circleNeg t_neg))`
bounds `F (cos θ, sin θ)` from below for every `θ` with `cos θ ≠ 0`. -/
theorem min_tan_le_oneDimCircleObj_of_cos_ne_zero {m : ℕ} (a b c d e : ℝ)
    (h' : (Fin m → ℝ) → ℝ) (x y : Fin m → ℝ) {t_pos t_neg θ : ℝ}
    (hpos : IsMinOn (tanPosObj a b (c - e) d h' x y) Set.univ t_pos)
    (hneg : IsMinOn (tanNegObj a b (c - e) d h' x y) Set.univ t_neg)
    (hcos : Real.cos θ ≠ 0) :
    min (oneDimCircleObj a b c d e h' x y (circlePos t_pos))
        (oneDimCircleObj a b c d e h' x y (circleNeg t_neg)) ≤
      oneDimCircleObj a b c d e h' x y (Real.cos θ, Real.sin θ) := by
  rcases lt_or_gt_of_ne hcos with hlt | hgt
  · rw [cos_sin_eq_circleNeg_of_cos_neg hlt, oneDimCircleObj_circleNeg]
    refine le_trans (min_le_right _ _) ?_
    rw [oneDimCircleObj_circleNeg]
    linarith [isMinOn_iff.mp hneg (Real.tan θ) (Set.mem_univ (Real.tan θ))]
  · rw [cos_sin_eq_circlePos_of_cos_pos hgt, oneDimCircleObj_circlePos]
    refine le_trans (min_le_left _ _) ?_
    rw [oneDimCircleObj_circlePos]
    linarith [isMinOn_iff.mp hpos (Real.tan θ) (Set.mem_univ (Real.tan θ))]

/-- Full four-candidate global characterization of the 1D unit-circle subproblem (Lemma 8.1,
`\label{lemma:one:dim:tan}`, `iclr2026_conference.tex:2061–2132`): combining the two tangent
candidates `circlePos t_pos` and `circleNeg t_neg` with the two vertical candidates `(0, 1)` and
`(0, -1)` yields a global lower bound for all `θ : ℝ` and an angle `θ₀ : ℝ` attaining that
minimum. -/
theorem isMinOn_oneDimCircleObj_of_tan_and_vertical {m : ℕ} (a b c d e : ℝ)
    (h' : (Fin m → ℝ) → ℝ) (x y : Fin m → ℝ) {t_pos t_neg : ℝ}
    (hpos : IsMinOn (tanPosObj a b (c - e) d h' x y) Set.univ t_pos)
    (hneg : IsMinOn (tanNegObj a b (c - e) d h' x y) Set.univ t_neg) :
    let F := oneDimCircleObj a b c d e h' x y
    let M := min (min (F (circlePos t_pos)) (F (circleNeg t_neg)))
                 (min (F (0, 1)) (F (0, -1)))
    (∀ θ : ℝ, M ≤ F (Real.cos θ, Real.sin θ)) ∧
    ∃ θ₀ : ℝ, F (Real.cos θ₀, Real.sin θ₀) = M ∧
      IsMinOn (fun θ ↦ F (Real.cos θ, Real.sin θ)) Set.univ θ₀ := by
  intro F M
  have hbound : ∀ θ : ℝ, M ≤ F (Real.cos θ, Real.sin θ) := by
    intro θ
    by_cases hcos : Real.cos θ = 0
    · have hsin2 : Real.sin θ ^ 2 = 1 := by
        have := Real.cos_sq_add_sin_sq θ
        rw [hcos, zero_pow two_ne_zero, zero_add] at this
        exact this
      have hsin : Real.sin θ = 1 ∨ Real.sin θ = -1 := sq_eq_one_iff.mp hsin2
      rcases hsin with h1 | hm1
      · rw [hcos, h1]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      · rw [hcos, hm1]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
    · exact le_trans (min_le_left _ _)
        (min_tan_le_oneDimCircleObj_of_cos_ne_zero a b c d e h' x y hpos hneg hcos)
  have hex : ∃ θ₀ : ℝ, F (Real.cos θ₀, Real.sin θ₀) = M := by
    have hcases :
        M = F (circlePos t_pos) ∨ M = F (circleNeg t_neg) ∨
          M = F (0, 1) ∨ M = F (0, -1) := by
      rcases min_choice (min (F (circlePos t_pos)) (F (circleNeg t_neg)))
          (min (F (0, 1)) (F (0, -1))) with hL | hR
      · rcases min_choice (F (circlePos t_pos)) (F (circleNeg t_neg)) with h1 | h2
        · left; exact hL.trans h1
        · right; left; exact hL.trans h2
      · rcases min_choice (F (0, 1)) (F (0, -1)) with h1 | h2
        · right; right; left; exact hR.trans h1
        · right; right; right; exact hR.trans h2
    rcases hcases with h1 | h2 | h3 | h4
    · obtain ⟨θ₀, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one (circlePos_sq_add_sq t_pos)
      refine ⟨θ₀, ?_⟩
      rw [hcos, hsin, Prod.mk.eta, h1]
    · obtain ⟨θ₀, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one (circleNeg_sq_add_sq t_neg)
      refine ⟨θ₀, ?_⟩
      rw [hcos, hsin, Prod.mk.eta, h2]
    · refine ⟨Real.pi / 2, ?_⟩
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, h3]
    · refine ⟨-Real.pi / 2, ?_⟩
      rw [neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, h4]
  obtain ⟨θ₀, hθ₀⟩ := hex
  refine ⟨hbound, θ₀, hθ₀, ?_⟩
  intro θ _
  change F (Real.cos θ₀, Real.sin θ₀) ≤ F (Real.cos θ, Real.sin θ)
  rw [hθ₀]
  exact hbound θ

/-- Coordinate-wise separability combines the two `r`-dimensional nonsmooth penalty terms into a
single `(r + r)`-dimensional term on the concatenated vectors `Fin.append r₁ p₁` and
`Fin.append s₁ u₁`. -/
theorem oneDimCircleObj_separable_concat {r : ℕ} (φ : ℝ → ℝ)
    (h' : (Fin r → ℝ) → ℝ) (h'₂ : (Fin (r + r) → ℝ) → ℝ)
    (hh' : ∀ z : Fin r → ℝ, h' z = ∑ i, φ (z i))
    (hh'₂ : ∀ z : Fin (r + r) → ℝ, h'₂ z = ∑ i, φ (z i))
    (c s : ℝ) (r₁ s₁ p₁ u₁ : Fin r → ℝ) :
    h' (c • r₁ + s • s₁) + h' (c • p₁ + s • u₁) =
      h'₂ (c • Fin.append r₁ p₁ + s • Fin.append s₁ u₁) := by
  rw [hh', hh', hh'₂, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : Fin.append r₁ p₁ (Fin.natAdd r i) = p₁ i := Fin.append_right r₁ p₁ i
    have h2 : Fin.append s₁ u₁ (Fin.natAdd r i) = u₁ i := Fin.append_right s₁ u₁ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2]

/-! ### Breakpoint searching equations and fifth-order local model -/

/-- Smooth rational-plus-radical part of the tangent-substituted objective:
`t ↦ (a + b t) / √(1 + t²) + (w + d t) / (1 + t²)`. -/
noncomputable def smoothTanObj (a b w d t : ℝ) : ℝ :=
  (a + b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2)

/-- Defining equation for `smoothTanObj`. -/
theorem smoothTanObj_def (a b w d t : ℝ) :
    smoothTanObj a b w d t = (a + b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) := by
  unfold smoothTanObj; rfl

/-- Exact first derivative of `smoothTanObj a b w d` at any `t : ℝ`. -/
theorem hasDerivAt_smoothTanObj (a b w d t : ℝ) :
    HasDerivAt (smoothTanObj a b w d)
      (((b - a * t) * Real.sqrt (1 + t ^ 2) + (d * (1 - t ^ 2) - 2 * w * t)) /
        (1 + t ^ 2) ^ 2) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hne : 1 + t ^ 2 ≠ 0 := ne_of_gt hpos
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
    refine h.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (2 * t / (2 * Real.sqrt (1 + t ^ 2))) t :=
    h1.sqrt hne
  have hnum1 : HasDerivAt (fun x : ℝ ↦ a + b * x) b t := by
    have h := (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)
    refine h.congr_deriv ?_
    ring
  have hnum2 : HasDerivAt (fun x : ℝ ↦ w + d * x) d t := by
    have h := (hasDerivAt_const t w).add ((hasDerivAt_id t).const_mul d)
    refine h.congr_deriv ?_
    ring
  have hterm1 := hnum1.div hsqrt hsqrt_ne
  have hterm2 := hnum2.div h1 hne
  have hsum := hterm1.add hterm2
  refine hsum.congr_deriv ?_
  set s := Real.sqrt (1 + t ^ 2)
  have hs2 : s ^ 2 = 1 + t ^ 2 := hsq
  rw [← hs2]
  field_simp [hsqrt_ne]
  rw [hs2]
  ring

/-- Any critical point of `smoothTanObj a b w d` satisfies the quartic polynomial equation
`(d (1 - t²) - 2 w t)² - (b - a t)² (1 + t²) = 0`. -/
theorem quartic_eq_zero_of_deriv_smoothTanObj_eq_zero {a b w d t : ℝ}
    (h : deriv (smoothTanObj a b w d) t = 0) :
    (d * (1 - t ^ 2) - 2 * w * t) ^ 2 - (b - a * t) ^ 2 * (1 + t ^ 2) = 0 := by
  have hd := (hasDerivAt_smoothTanObj a b w d t).deriv
  rw [hd] at h
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hden : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hpos)
  have hnum : (b - a * t) * Real.sqrt (1 + t ^ 2) + (d * (1 - t ^ 2) - 2 * w * t) = 0 :=
    (div_eq_zero_iff.mp h).resolve_right hden
  have heq : d * (1 - t ^ 2) - 2 * w * t = -((b - a * t) * Real.sqrt (1 + t ^ 2)) := by
    linarith
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  calc
    (d * (1 - t ^ 2) - 2 * w * t) ^ 2 - (b - a * t) ^ 2 * (1 + t ^ 2)
        = (-((b - a * t) * Real.sqrt (1 + t ^ 2))) ^ 2 - (b - a * t) ^ 2 * (1 + t ^ 2) := by
          rw [heq]
    _ = (b - a * t) ^ 2 * (Real.sqrt (1 + t ^ 2)) ^ 2 - (b - a * t) ^ 2 * (1 + t ^ 2) := by
          ring
    _ = 0 := by rw [hsq]; ring

/-- Exact linear breakpoint characterization: for `y ≠ 0`, `x + t * y = 0` iff `t = -(x / y)`. -/
theorem breakpoint_linear_eq_zero_iff {x y t : ℝ} (hy : y ≠ 0) :
    x + t * y = 0 ↔ t = -(x / y) := by
  constructor
  · intro h
    have : t * y = -x := by linarith
    rw [← neg_div, eq_div_iff hy]
    exact this
  · intro h
    rw [h, neg_mul, div_mul_cancel₀ _ hy]
    ring

/-- Equivalent bound characterization of the componentwise nonnegativity constraint
`∀ i, 0 ≤ x i + t * y i`. -/
theorem nonneg_add_mul_iff_bounds {m : ℕ} (x y : Fin m → ℝ) (t : ℝ) :
    (∀ i : Fin m, 0 ≤ x i + t * y i) ↔
      (∀ i : Fin m, y i = 0 → 0 ≤ x i) ∧
      (∀ i : Fin m, 0 < y i → -(x i / y i) ≤ t) ∧
      (∀ i : Fin m, y i < 0 → t ≤ -(x i / y i)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hy
      simpa [hy] using h i
    · intro i hy
      have hi := h i
      rw [← neg_div, div_le_iff₀ hy]
      linarith
    · intro i hy
      have hi := h i
      have hpos : 0 < -y i := neg_pos.mpr hy
      rw [show -(x i / y i) = x i / (-y i) by ring, le_div_iff₀ hpos]
      linarith
  · rintro ⟨hz, hp, hn⟩ i
    rcases lt_trichotomy (y i) 0 with hneg | hzero | hpos
    · have hle := hn i hneg
      have hpos' : 0 < -y i := neg_pos.mpr hneg
      rw [show -(x i / y i) = x i / (-y i) by ring, le_div_iff₀ hpos'] at hle
      linarith
    · rw [hzero, mul_zero, add_zero]
      exact hz i hzero
    · have hge := hp i hpos
      rw [← neg_div, div_le_iff₀ hpos] at hge
      linarith

/-! ### Extended-real tangent substitution for the 1D unit-circle subproblem -/

/-- Extended-real one-dimensional objective evaluated at a point `cs = (c, s) ∈ ℝ × ℝ` on the
unit circle. -/
noncomputable def oneDimCircleERealObj {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (cs : ℝ × ℝ) : EReal :=
  ((a * cs.1 + b * cs.2 + c * cs.1 ^ 2 + d * cs.1 * cs.2 + e * cs.2 ^ 2 : ℝ) : EReal) +
    h' (cs.1 • x + cs.2 • y)

/-- Defining equation for `oneDimCircleERealObj`. -/
theorem oneDimCircleERealObj_def {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (cs : ℝ × ℝ) :
    oneDimCircleERealObj a b c d e h' x y cs =
      ((a * cs.1 + b * cs.2 + c * cs.1 ^ 2 + d * cs.1 * cs.2 + e * cs.2 ^ 2 : ℝ) : EReal) +
        h' (cs.1 • x + cs.2 • y) := by
  unfold oneDimCircleERealObj; rfl

/-- On finite real penalties, `oneDimCircleERealObj` coincides with `(oneDimCircleObj ... : EReal)`.
-/
@[simp]
theorem oneDimCircleERealObj_coe {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (cs : ℝ × ℝ) :
    oneDimCircleERealObj a b c d e (fun z ↦ (h' z : EReal)) x y cs =
      (oneDimCircleObj a b c d e h' x y cs : EReal) := by
  rw [oneDimCircleERealObj_def, oneDimCircleObj_def, ← EReal.coe_add]

/-- Extended-real positive-cosine tangent-substituted objective `p(t)` with `w = c - e`. -/
noncomputable def tanPosERealObj {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (t : ℝ) : EReal :=
  (((a + b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) : ℝ) : EReal) +
    h' ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y))

/-- Defining equation for `tanPosERealObj`. -/
theorem tanPosERealObj_def {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (t : ℝ) :
    tanPosERealObj a b w d h' x y t =
      (((a + b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) : ℝ) : EReal) +
        h' ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) := by
  unfold tanPosERealObj; rfl

/-- On finite real penalties, `tanPosERealObj` coincides with `(tanPosObj ... : EReal)`. -/
@[simp]
theorem tanPosERealObj_coe {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (t : ℝ) :
    tanPosERealObj a b w d (fun z ↦ (h' z : EReal)) x y t =
      (tanPosObj a b w d h' x y t : EReal) := by
  rw [tanPosERealObj_def, tanPosObj_def, ← EReal.coe_add]

/-- Extended-real negative-cosine tangent-substituted objective `p̃(t)` with `w = c - e`. -/
noncomputable def tanNegERealObj {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (t : ℝ) : EReal :=
  (((-a - b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) : ℝ) : EReal) +
    h' ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y))

/-- Defining equation for `tanNegERealObj`. -/
theorem tanNegERealObj_def {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (t : ℝ) :
    tanNegERealObj a b w d h' x y t =
      (((-a - b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) : ℝ) : EReal) +
        h' ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y)) := by
  unfold tanNegERealObj; rfl

/-- On finite real penalties, `tanNegERealObj` coincides with `(tanNegObj ... : EReal)`. -/
@[simp]
theorem tanNegERealObj_coe {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → ℝ)
    (x y : Fin m → ℝ) (t : ℝ) :
    tanNegERealObj a b w d (fun z ↦ (h' z : EReal)) x y t =
      (tanNegObj a b w d h' x y t : EReal) := by
  rw [tanNegERealObj_def, tanNegObj_def, ← EReal.coe_add]

/-- `tanNegERealObj` coincides with `tanPosERealObj` under simultaneous negation of `(a, b, x, y)`.
-/
theorem tanNegERealObj_eq_tanPosERealObj {m : ℕ} (a b w d : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (t : ℝ) :
    tanNegERealObj a b w d h' x y t = tanPosERealObj (-a) (-b) w d h' (-x) (-y) t := by
  rw [tanNegERealObj_def, tanPosERealObj_def]
  have h1 : (-a - b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) =
      (-a + -b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) := by ring
  have h2 : -x - t • y = -x + t • (-y) := by
    ext i
    simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
    ring
  rw [h1, h2]

private lemma ereal_coe_add_split (r₁ r₂ : ℝ) (u : EReal) :
    ((r₁ + r₂ : ℝ) : EReal) + u = ((r₁ : EReal) + u) + (r₂ : EReal) := by
  cases u with
  | bot => simp
  | top => simp
  | coe z => simp only [← EReal.coe_add]; congr 1; ring

/-- Evaluating `oneDimCircleERealObj` at `circlePos t` equals `tanPosERealObj` with `w = c - e`
plus `(e : EReal)`. -/
theorem oneDimCircleERealObj_circlePos {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (t : ℝ) :
    oneDimCircleERealObj a b c d e h' x y (circlePos t) =
      tanPosERealObj a b (c - e) d h' x y t + (e : EReal) := by
  rw [oneDimCircleERealObj_def, tanPosERealObj_def, circlePos_def]
  dsimp only
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hvec :
      (1 / Real.sqrt (1 + t ^ 2)) • x + (t / Real.sqrt (1 + t ^ 2)) • y =
        (1 / Real.sqrt (1 + t ^ 2)) • (x + t • y) := by
    ext i
    simp [Pi.add_apply, Pi.smul_apply]
    ring
  rw [hvec]
  set s := Real.sqrt (1 + t ^ 2)
  have hpoly :
      a * (1 / s) + b * (t / s) + c * (1 / s) ^ 2 + d * (1 / s) * (t / s) + e * (t / s) ^ 2 =
        ((a + b * t) / s + (c - e + d * t) / (1 + t ^ 2)) + e := by
    rw [← hsq]
    field_simp [hne]
    rw [hsq]
    ring
  rw [hpoly]
  exact ereal_coe_add_split _ e _

/-- Evaluating `oneDimCircleERealObj` at `circleNeg t` equals `tanNegERealObj` with `w = c - e`
plus `(e : EReal)`. -/
theorem oneDimCircleERealObj_circleNeg {m : ℕ} (a b c d e : ℝ) (h' : (Fin m → ℝ) → EReal)
    (x y : Fin m → ℝ) (t : ℝ) :
    oneDimCircleERealObj a b c d e h' x y (circleNeg t) =
      tanNegERealObj a b (c - e) d h' x y t + (e : EReal) := by
  rw [oneDimCircleERealObj_def, tanNegERealObj_def, circleNeg_def]
  dsimp only
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hvec :
      (-1 / Real.sqrt (1 + t ^ 2)) • x + (-t / Real.sqrt (1 + t ^ 2)) • y =
        (1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y) := by
    ext i
    simp [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
    ring
  rw [hvec]
  set s := Real.sqrt (1 + t ^ 2)
  have hpoly :
      a * (-1 / s) + b * (-t / s) + c * (-1 / s) ^ 2 + d * (-1 / s) * (-t / s) +
          e * (-t / s) ^ 2 =
        ((-a - b * t) / s + (c - e + d * t) / (1 + t ^ 2)) + e := by
    rw [← hsq]
    field_simp [hne]
    rw [hsq]
    ring
  rw [hpoly]
  exact ereal_coe_add_split _ e _

private lemma ereal_add_coe_le_add_coe {u v : EReal} (h : u ≤ v) (e : ℝ) :
    u + (e : EReal) ≤ v + (e : EReal) := by
  cases u with
  | bot => simp
  | top =>
    rw [top_le_iff] at h
    simp [h]
  | coe x =>
    cases v with
    | bot => exact (not_lt_of_ge h (EReal.bot_lt_coe x)).elim
    | top => simp
    | coe y =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [EReal.coe_le_coe_iff] at h
      linarith

/-- Extended-real tangent-substitution optimality on the open locus `cos θ ≠ 0`: if `t_pos` and
`t_neg` minimize `tanPosERealObj` and `tanNegERealObj` respectively, then
`min (F (circlePos t_pos)) (F (circleNeg t_neg))` bounds `F (cos θ, sin θ)` from below for every
`θ` with `cos θ ≠ 0`. -/
theorem min_tan_le_oneDimCircleERealObj_of_cos_ne_zero {m : ℕ} (a b c d e : ℝ)
    (h' : (Fin m → ℝ) → EReal) (x y : Fin m → ℝ) {t_pos t_neg θ : ℝ}
    (hpos : IsMinOn (tanPosERealObj a b (c - e) d h' x y) Set.univ t_pos)
    (hneg : IsMinOn (tanNegERealObj a b (c - e) d h' x y) Set.univ t_neg)
    (hcos : Real.cos θ ≠ 0) :
    min (oneDimCircleERealObj a b c d e h' x y (circlePos t_pos))
        (oneDimCircleERealObj a b c d e h' x y (circleNeg t_neg)) ≤
      oneDimCircleERealObj a b c d e h' x y (Real.cos θ, Real.sin θ) := by
  rcases lt_or_gt_of_ne hcos with hlt | hgt
  · rw [cos_sin_eq_circleNeg_of_cos_neg hlt, oneDimCircleERealObj_circleNeg]
    refine le_trans (min_le_right _ _) ?_
    rw [oneDimCircleERealObj_circleNeg]
    exact ereal_add_coe_le_add_coe
      (isMinOn_iff.mp hneg (Real.tan θ) (Set.mem_univ (Real.tan θ))) e
  · rw [cos_sin_eq_circlePos_of_cos_pos hgt, oneDimCircleERealObj_circlePos]
    refine le_trans (min_le_left _ _) ?_
    rw [oneDimCircleERealObj_circlePos]
    exact ereal_add_coe_le_add_coe
      (isMinOn_iff.mp hpos (Real.tan θ) (Set.mem_univ (Real.tan θ))) e

/-- Extended-real four-candidate global characterization of the 1D unit-circle subproblem
(extending Lemma 8.1, `\label{lemma:one:dim:tan}`, `iclr2026_conference.tex:2061–2132`): combining
the two tangent candidates `circlePos t_pos` and `circleNeg t_neg` with the two vertical candidates
`(0, 1)` and `(0, -1)` yields a global lower bound for all `θ : ℝ` and an angle `θ₀ : ℝ`
attaining that minimum. -/
theorem isMinOn_oneDimCircleERealObj_of_tan_and_vertical {m : ℕ} (a b c d e : ℝ)
    (h' : (Fin m → ℝ) → EReal) (x y : Fin m → ℝ) {t_pos t_neg : ℝ}
    (hpos : IsMinOn (tanPosERealObj a b (c - e) d h' x y) Set.univ t_pos)
    (hneg : IsMinOn (tanNegERealObj a b (c - e) d h' x y) Set.univ t_neg) :
    let F := oneDimCircleERealObj a b c d e h' x y
    let M := min (min (F (circlePos t_pos)) (F (circleNeg t_neg)))
                 (min (F (0, 1)) (F (0, -1)))
    (∀ θ : ℝ, M ≤ F (Real.cos θ, Real.sin θ)) ∧
    ∃ θ₀ : ℝ, F (Real.cos θ₀, Real.sin θ₀) = M ∧
      IsMinOn (fun θ ↦ F (Real.cos θ, Real.sin θ)) Set.univ θ₀ := by
  intro F M
  have hbound : ∀ θ : ℝ, M ≤ F (Real.cos θ, Real.sin θ) := by
    intro θ
    by_cases hcos : Real.cos θ = 0
    · have hsin2 : Real.sin θ ^ 2 = 1 := by
        have := Real.cos_sq_add_sin_sq θ
        rw [hcos, zero_pow two_ne_zero, zero_add] at this
        exact this
      have hsin : Real.sin θ = 1 ∨ Real.sin θ = -1 := sq_eq_one_iff.mp hsin2
      rcases hsin with h1 | hm1
      · rw [hcos, h1]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      · rw [hcos, hm1]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
    · exact le_trans (min_le_left _ _)
        (min_tan_le_oneDimCircleERealObj_of_cos_ne_zero a b c d e h' x y hpos hneg hcos)
  have hex : ∃ θ₀ : ℝ, F (Real.cos θ₀, Real.sin θ₀) = M := by
    have hcases :
        M = F (circlePos t_pos) ∨ M = F (circleNeg t_neg) ∨
          M = F (0, 1) ∨ M = F (0, -1) := by
      rcases min_choice (min (F (circlePos t_pos)) (F (circleNeg t_neg)))
          (min (F (0, 1)) (F (0, -1))) with hL | hR
      · rcases min_choice (F (circlePos t_pos)) (F (circleNeg t_neg)) with h1 | h2
        · left; exact hL.trans h1
        · right; left; exact hL.trans h2
      · rcases min_choice (F (0, 1)) (F (0, -1)) with h1 | h2
        · right; right; left; exact hR.trans h1
        · right; right; right; exact hR.trans h2
    rcases hcases with h1 | h2 | h3 | h4
    · obtain ⟨θ₀, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one (circlePos_sq_add_sq t_pos)
      refine ⟨θ₀, ?_⟩
      rw [hcos, hsin, Prod.mk.eta, h1]
    · obtain ⟨θ₀, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one (circleNeg_sq_add_sq t_neg)
      refine ⟨θ₀, ?_⟩
      rw [hcos, hsin, Prod.mk.eta, h2]
    · refine ⟨Real.pi / 2, ?_⟩
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, h3]
    · refine ⟨-Real.pi / 2, ?_⟩
      rw [neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, h4]
  obtain ⟨θ₀, hθ₀⟩ := hex
  refine ⟨hbound, θ₀, hθ₀, ?_⟩
  intro θ _
  change F (Real.cos θ₀, Real.sin θ₀) ≤ F (Real.cos θ, Real.sin θ)
  rw [hθ₀]
  exact hbound θ

/-- Extended-real coordinate-wise separability combines the two `r`-dimensional nonsmooth penalty
terms into a single `(r + r)`-dimensional term on the concatenated vectors `Fin.append r₁ p₁` and
`Fin.append s₁ u₁`. -/
theorem oneDimCircleERealObj_separable_concat {r : ℕ} (φ : ℝ → EReal)
    (h' : (Fin r → ℝ) → EReal) (h'₂ : (Fin (r + r) → ℝ) → EReal)
    (hh' : ∀ z : Fin r → ℝ, h' z = ∑ i, φ (z i))
    (hh'₂ : ∀ z : Fin (r + r) → ℝ, h'₂ z = ∑ i, φ (z i))
    (c s : ℝ) (r₁ s₁ p₁ u₁ : Fin r → ℝ) :
    h' (c • r₁ + s • s₁) + h' (c • p₁ + s • u₁) =
      h'₂ (c • Fin.append r₁ p₁ + s • Fin.append s₁ u₁) := by
  rw [hh', hh', hh'₂, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : Fin.append r₁ p₁ (Fin.natAdd r i) = p₁ i := Fin.append_right r₁ p₁ i
    have h2 : Fin.append s₁ u₁ (Fin.natAdd r i) = u₁ i := Fin.append_right s₁ u₁ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2]

private lemma inv_sqrt_two_le_div_sqrt_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    1 / Real.sqrt 2 ≤ u / Real.sqrt (1 + u ^ 2) := by
  have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ h1 h2]
  have hsq : (Real.sqrt (1 + u ^ 2)) ^ 2 ≤ (u * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith
  have hle : Real.sqrt (1 + u ^ 2) ≤ u * Real.sqrt 2 := by
    have hprod : 0 ≤ u * Real.sqrt 2 := mul_nonneg (by linarith) h1.le
    nlinarith [sq_nonneg (u * Real.sqrt 2 - Real.sqrt (1 + u ^ 2)), h2.le]
  linarith

private lemma neg_half_le_neg_inv_add_sq_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    -(1 / 2 : ℝ) ≤ -1 / (1 + u ^ 2) := by
  have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [neg_div, neg_le_neg_iff, div_le_iff₀ hpos]
  nlinarith

/-- Concrete `Fin 2` non-vacuity witness for `isMinOn_oneDimCircleERealObj_of_tan_and_vertical`
with the pure extended-real nonnegativity-plus-$\ell_1$ penalty
`fun z ↦ if ∀ i, 0 ≤ z i then ((|z 0| + |z 1| : ℝ) : EReal) else ⊤`: both tangent subproblems
exhibit finite and `⊤` values, attain global minima at `t_pos = 1` and `t_neg = -1`, and yield a
finite unit-circle global minimum strictly below the vertical candidate `(0, 1)`. -/
theorem nonvacuity_oneDimCircleERealObj_fin2 :
    let h' : (Fin 2 → ℝ) → EReal :=
      fun z ↦ if ∀ i, 0 ≤ z i then ((|z 0| + |z 1| : ℝ) : EReal) else ⊤
    let x : Fin 2 → ℝ := ![1, -1]
    let y : Fin 2 → ℝ := ![1, 1]
    let F := oneDimCircleERealObj 0 (-1) 1 0 2 h' x y
    tanPosERealObj 0 (-1) (1 - 2) 0 h' x y 0 = ⊤ ∧
    tanNegERealObj 0 (-1) (1 - 2) 0 h' x y 0 = ⊤ ∧
    IsMinOn (tanPosERealObj 0 (-1) (1 - 2) 0 h' x y) Set.univ 1 ∧
    IsMinOn (tanNegERealObj 0 (-1) (1 - 2) 0 h' x y) Set.univ (-1) ∧
    ∃ θ₀ : ℝ,
      F (Real.cos θ₀, Real.sin θ₀) = ((3 / 2 + 1 / Real.sqrt 2 : ℝ) : EReal) ∧
      IsMinOn (fun θ ↦ F (Real.cos θ, Real.sin θ)) Set.univ θ₀ := by
  intro h' x y F
  have hpos0 : tanPosERealObj 0 (-1) (1 - 2) 0 h' x y 0 = ⊤ := by
    rw [tanPosERealObj_def]
    have hnot : ¬ ∀ i : Fin 2, 0 ≤ ((1 / Real.sqrt (1 + 0 ^ 2)) • (x + (0 : ℝ) • y)) i := by
      intro hall
      have h1 := hall 1
      simp [x, y] at h1
      linarith
    dsimp only [h']
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, EReal.coe_add_top]
  have hneg0 : tanNegERealObj 0 (-1) (1 - 2) 0 h' x y 0 = ⊤ := by
    rw [tanNegERealObj_def]
    have hnot : ¬ ∀ i : Fin 2, 0 ≤ ((1 / Real.sqrt (1 + 0 ^ 2)) • (-x - (0 : ℝ) • y)) i := by
      intro hall
      have h0 := hall 0
      simp [x, y] at h0
      linarith
    dsimp only [h']
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, EReal.coe_add_top]
  have hmin_pos_val :
      tanPosERealObj 0 (-1) (1 - 2) 0 h' x y 1 =
        ((1 / Real.sqrt 2 - 1 / 2 : ℝ) : EReal) := by
    rw [tanPosERealObj_def]
    have hfeas : ∀ i : Fin 2, 0 ≤ ((1 / Real.sqrt (1 + (1 : ℝ) ^ 2)) • (x + (1 : ℝ) • y)) i := by
      intro i
      fin_cases i <;> simp [x, y]
    dsimp only [h']
    rw [ite_eq_left_iff.mpr fun h ↦ (h hfeas).elim, ← EReal.coe_add]
    congr 1
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    have h1 : |((1 / Real.sqrt (1 + (1 : ℝ) ^ 2)) • (x + (1 : ℝ) • y)) 0| =
        2 / Real.sqrt 2 := by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, x, y, Matrix.cons_val_zero]
      rw [abs_of_nonneg (by positivity)]
      norm_num
      field_simp [hne2]
      nlinarith
    have h2 : |((1 / Real.sqrt (1 + (1 : ℝ) ^ 2)) • (x + (1 : ℝ) • y)) 1| = 0 := by
      simp [x, y]
    rw [h1, h2]
    norm_num
    field_simp [hne2]
    nlinarith
  have hmin_pos : IsMinOn (tanPosERealObj 0 (-1) (1 - 2) 0 h' x y) Set.univ 1 := by
    intro t _
    change tanPosERealObj 0 (-1) (1 - 2) 0 h' x y 1 ≤
      tanPosERealObj 0 (-1) (1 - 2) 0 h' x y t
    rw [hmin_pos_val]
    by_cases ht : 1 ≤ t
    · rw [tanPosERealObj_def]
      have h0 : 0 ≤ ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) 0 := by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, x, y, Matrix.cons_val_zero]
        exact mul_nonneg (by positivity) (by linarith)
      have h1 : 0 ≤ ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) 1 := by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, x, y, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact mul_nonneg (by positivity) (by linarith)
      have hfeas : ∀ i : Fin 2, 0 ≤ ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) i := fun i ↦ by
        fin_cases i <;> assumption
      dsimp only [h']
      rw [ite_eq_left_iff.mpr fun h ↦ (h hfeas).elim, ← EReal.coe_add, EReal.coe_le_coe_iff,
        abs_of_nonneg h0, abs_of_nonneg h1]
      have hsum :
          ((0 + -1 * t) / Real.sqrt (1 + t ^ 2) + (1 - 2 + 0 * t) / (1 + t ^ 2)) +
              (((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) 0 +
                ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) 1) =
            t / Real.sqrt (1 + t ^ 2) + (-1 / (1 + t ^ 2)) := by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, x, y, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [hsum]
      linarith [inv_sqrt_two_le_div_sqrt_of_one_le ht, neg_half_le_neg_inv_add_sq_of_one_le ht]
    · push Not at ht
      rw [tanPosERealObj_def]
      have hnot : ¬ ∀ i : Fin 2, 0 ≤ ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) i := by
        intro hall
        have h1 := hall 1
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, x, y, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h1
        have hinv_pos : 0 < 1 / Real.sqrt (1 + t ^ 2) := by positivity
        have hneg_prod : (1 / Real.sqrt (1 + t ^ 2)) * (-1 + t * 1) < 0 :=
          mul_neg_of_pos_of_neg hinv_pos (by linarith)
        linarith
      dsimp only [h']
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, EReal.coe_add_top]
      exact le_top
  have hmin_neg_val :
      tanNegERealObj 0 (-1) (1 - 2) 0 h' x y (-1) =
        ((1 / Real.sqrt 2 - 1 / 2 : ℝ) : EReal) := by
    rw [tanNegERealObj_def]
    have hfeas :
        ∀ i : Fin 2, 0 ≤ ((1 / Real.sqrt (1 + (-1 : ℝ) ^ 2)) • (-x - (-1 : ℝ) • y)) i := by
      intro i
      fin_cases i <;> simp [x, y]
    dsimp only [h']
    rw [ite_eq_left_iff.mpr fun h ↦ (h hfeas).elim, ← EReal.coe_add]
    congr 1
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    have h0 : |((1 / Real.sqrt (1 + (-1 : ℝ) ^ 2)) • (-x - (-1 : ℝ) • y)) 0| = 0 := by
      simp [x, y]
    have h1 : |((1 / Real.sqrt (1 + (-1 : ℝ) ^ 2)) • (-x - (-1 : ℝ) • y)) 1| =
        2 / Real.sqrt 2 := by
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, x, y,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [abs_of_nonneg (by positivity)]
      norm_num
      field_simp [hne2]
      nlinarith
    rw [h0, h1]
    norm_num
    field_simp [hne2]
    nlinarith
  have hmin_neg : IsMinOn (tanNegERealObj 0 (-1) (1 - 2) 0 h' x y) Set.univ (-1) := by
    intro t _
    change tanNegERealObj 0 (-1) (1 - 2) 0 h' x y (-1) ≤
      tanNegERealObj 0 (-1) (1 - 2) 0 h' x y t
    rw [hmin_neg_val]
    by_cases ht : t ≤ -1
    · rw [tanNegERealObj_def]
      have h0 : 0 ≤ ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y)) 0 := by
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, x, y,
          Matrix.cons_val_zero]
        exact mul_nonneg (by positivity) (by linarith)
      have h1 : 0 ≤ ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y)) 1 := by
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, x, y,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact mul_nonneg (by positivity) (by linarith)
      have hfeas : ∀ i : Fin 2, 0 ≤ ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y)) i := fun i ↦ by
        fin_cases i <;> assumption
      dsimp only [h']
      rw [ite_eq_left_iff.mpr fun h ↦ (h hfeas).elim, ← EReal.coe_add, EReal.coe_le_coe_iff,
        abs_of_nonneg h0, abs_of_nonneg h1]
      have hsum :
          ((-0 - -1 * t) / Real.sqrt (1 + t ^ 2) + (1 - 2 + 0 * t) / (1 + t ^ 2)) +
              (((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y)) 0 +
                ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y)) 1) =
            (-t) / Real.sqrt (1 + (-t) ^ 2) + (-1 / (1 + (-t) ^ 2)) := by
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, x, y,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq]
        ring
      rw [hsum]
      have hnt : 1 ≤ -t := by linarith
      linarith [inv_sqrt_two_le_div_sqrt_of_one_le hnt, neg_half_le_neg_inv_add_sq_of_one_le hnt]
    · push Not at ht
      rw [tanNegERealObj_def]
      have hnot : ¬ ∀ i : Fin 2, 0 ≤ ((1 / Real.sqrt (1 + t ^ 2)) • (-x - t • y)) i := by
        intro hall
        have h0 := hall 0
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, x, y,
          Matrix.cons_val_zero] at h0
        have hinv_pos : 0 < 1 / Real.sqrt (1 + t ^ 2) := by positivity
        have hneg_prod : (1 / Real.sqrt (1 + t ^ 2)) * (-1 - t * 1) < 0 :=
          mul_neg_of_pos_of_neg hinv_pos (by linarith)
        linarith
      dsimp only [h']
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, EReal.coe_add_top]
      exact le_top
  obtain ⟨_, θ₀, hval₀, hmin₀⟩ :=
    isMinOn_oneDimCircleERealObj_of_tan_and_vertical 0 (-1) 1 0 2 h' x y hmin_pos hmin_neg
  have hF_pos : F (circlePos 1) = ((3 / 2 + 1 / Real.sqrt 2 : ℝ) : EReal) := by
    change oneDimCircleERealObj 0 (-1) 1 0 2 h' x y (circlePos 1) = _
    rw [oneDimCircleERealObj_circlePos, hmin_pos_val, ← EReal.coe_add]
    congr 1; ring
  have hF_neg : F (circleNeg (-1)) = ((3 / 2 + 1 / Real.sqrt 2 : ℝ) : EReal) := by
    change oneDimCircleERealObj 0 (-1) 1 0 2 h' x y (circleNeg (-1)) = _
    rw [oneDimCircleERealObj_circleNeg, hmin_neg_val, ← EReal.coe_add]
    congr 1; ring
  have hF_v1 : F (0, 1) = ((3 : ℝ) : EReal) := by
    change oneDimCircleERealObj 0 (-1) 1 0 2 h' x y (0, 1) = _
    rw [oneDimCircleERealObj_def]
    have hfeas : ∀ i : Fin 2, 0 ≤ ((0 : ℝ) • x + (1 : ℝ) • y) i := fun i ↦ by
      fin_cases i <;> simp [x, y]
    dsimp only [h']
    rw [ite_eq_left_iff.mpr fun h ↦ (h hfeas).elim, ← EReal.coe_add]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hF_vm1 : F (0, -1) = ⊤ := by
    change oneDimCircleERealObj 0 (-1) 1 0 2 h' x y (0, -1) = ⊤
    rw [oneDimCircleERealObj_def]
    have hnot : ¬ ∀ i : Fin 2, 0 ≤ ((0 : ℝ) • x + (-1 : ℝ) • y) i := by
      intro hall
      have h0 := hall 0
      simp [x, y] at h0
      norm_num at h0
    dsimp only [h']
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, EReal.coe_add_top]
  have hlt3 : 3 / 2 + 1 / Real.sqrt 2 ≤ (3 : ℝ) := by
    have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hdiv : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr h1lt2
    linarith
  have hM :
      min (min (F (circlePos 1)) (F (circleNeg (-1)))) (min (F (0, 1)) (F (0, -1))) =
        ((3 / 2 + 1 / Real.sqrt 2 : ℝ) : EReal) := by
    rw [hF_pos, hF_neg, hF_v1, hF_vm1, min_self, min_eq_left (le_top : ((3 : ℝ) : EReal) ≤ ⊤),
      min_eq_left (EReal.coe_le_coe_iff.mpr hlt3)]
  rw [hM] at hval₀
  exact ⟨hpos0, hneg0, hmin_pos, hmin_neg, θ₀, hval₀, hmin₀⟩

end Papers.arxiv_2304_03641
