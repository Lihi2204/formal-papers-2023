module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Goloveshkin, A. G. Kudryavtsev, N. N.
   Myagkov, "Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean, Part
   I: case of ``separation'' of variables", arXiv:2305.11893 (v1),
   https://arxiv.org/abs/2305.11893v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11893.Defs
public import Papers.arxiv_2305_11893.PlanarHelmholtz
public import Papers.arxiv_2305_11893.SeparationOfVariables

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mixed Sinh–Trigonometric and Sinh–Hyperbolic Exact Solutions (Solutions 4 and 5)

Formalization of Solutions 4 and 5 from V. A. Goloveshkin, A. G. Kudryavtsev, and N. N. Myagkov,
*Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean, Part I: case of
``separation'' of variables* (`arXiv:2305.11893v1`), `\eqref{eq13}`–`\eqref{eq18}`.

Both families combine a hyperbolic sine vertical wave structure `sinh(kz * z)` with a
trigonometric (Solution 4, `K^2 = -kz^2 + Kr^2`) or hyperbolic (Solution 5, `K^2 = kz^2 - Kr^2`)
zonal background flow. For Solution 5, we also prove `sol5Denom_ne_zero` whenever `H ≠ 0`,
`Kr ≠ 0`, `K ≠ 0`, and `K^2 = kz^2 - Kr^2`.

## Source correspondence

From `main.tex` (`arXiv:2305.11893v1`):
- Solution 4, `\label{eq13}`–`\label{eq15}` (lines 181–217): `sol4Denom`, `sol4M`,
  `sol4StreamFun`, `sol4BCFormula`, `sol4_isCharneyObukhovSolOn`, `sol4_charneyObukhovBCOp_eq`,
  `sol4_satisfiesCharneyObukhovBCOn`, `sol4_solution`, `sol4_solution_oceanSlab`.
- Solution 5, `\label{eq16}`–`\label{eq18}` (lines 219–255): `sol5Denom`, `sol5M`,
  `sol5StreamFun`, `sol5BCFormula`, `sol5Denom_ne_zero`, `sol5_isCharneyObukhovSolOn`,
  `sol5_charneyObukhovBCOp_eq`, `sol5_satisfiesCharneyObukhovBCOn`, `sol5_solution`,
  `sol5_solution_oceanSlab`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open Set
open scoped ContDiff

/-! ### 1. Definitions for Solutions 4 and 5 -/

section Definitions

/-- Boundary-condition denominator in Solution 4 for the amplitude constant `M` (`\eqref{eq14}`). -/
@[expose] def sol4Denom (kz K H : ℝ) : ℝ :=
  -Real.cosh (kz * H) * kz * Real.sin (K * H) + K * Real.sinh (kz * H) * Real.cos (K * H)

/-- Definitional unfolding of `sol4Denom`. -/
theorem sol4Denom_def (kz K H : ℝ) : sol4Denom kz K H =
    -Real.cosh (kz * H) * kz * Real.sin (K * H) + K * Real.sinh (kz * H) * Real.cos (K * H) := rfl

/-- Evaluation formula for `sol4Denom`. -/
@[simp, grind =] theorem sol4Denom_apply (kz K H : ℝ) : sol4Denom kz K H =
    -Real.cosh (kz * H) * kz * Real.sin (K * H) + K * Real.sinh (kz * H) * Real.cos (K * H) := rfl

/-- Background-flow amplitude constant `M` in Solution 4 (`\eqref{eq14}`). -/
@[expose] def sol4M (kz K H : ℝ) : ℝ :=
  (Real.cosh (kz * H) * kz * Real.cos (K * H) - Real.cosh (kz * H) * kz +
    Real.sinh (kz * H) * K * Real.sin (K * H)) / sol4Denom kz K H

/-- Definitional unfolding of `sol4M`. -/
theorem sol4M_def (kz K H : ℝ) : sol4M kz K H = (Real.cosh (kz * H) * kz * Real.cos (K * H) -
    Real.cosh (kz * H) * kz + Real.sinh (kz * H) * K * Real.sin (K * H)) /
    sol4Denom kz K H := rfl

/-- Evaluation formula for `sol4M`. -/
@[simp, grind =] theorem sol4M_apply (kz K H : ℝ) : sol4M kz K H =
    (Real.cosh (kz * H) * kz * Real.cos (K * H) - Real.cosh (kz * H) * kz +
      Real.sinh (kz * H) * K * Real.sin (K * H)) / sol4Denom kz K H := rfl

/-- Geostrophic streamfunction for Solution 4 (`\eqref{eq13}`). -/
@[expose] def sol4StreamFun (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (β * (Real.sin (K * q.2 2) * sol4M kz K H + Real.cos (K * q.2 2) - 1) / K ^ 2 - V) * q.2 1

/-- Definitional unfolding of `sol4StreamFun`. -/
theorem sol4StreamFun_def (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol4StreamFun β V kz K H F = fun q ↦
      Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (β * (Real.sin (K * q.2 2) * sol4M kz K H + Real.cos (K * q.2 2) - 1) / K ^ 2 - V) *
          q.2 1 := rfl

/-- Evaluation formula for `sol4StreamFun`. -/
@[simp, grind =] theorem sol4StreamFun_apply (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : sol4StreamFun β V kz K H F q =
    Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
      (β * (Real.sin (K * q.2 2) * sol4M kz K H + Real.cos (K * q.2 2) - 1) / K ^ 2 - V) *
        q.2 1 := rfl

/-- Separated-variable form of `sol4StreamFun`. -/
theorem sol4StreamFun_eq_separated (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol4StreamFun β V kz K H F = separatedStreamFun (fun z ↦ Real.sinh (kz * z))
      (fun z ↦ β * (Real.sin (K * z) * sol4M kz K H + Real.cos (K * z) - 1) / K ^ 2 - V)
      V F := by
  ext q; simp [separatedStreamFun_apply]

/-- Closed-form boundary-condition operator expression for Solution 4 (`\eqref{eq15}`). -/
@[expose] def sol4BCFormula (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
    (-Real.cosh (kz * w 2) * kz * Real.sin (K * w 2) * sol4M kz K H +
      Real.cosh (kz * w 2) * kz - Real.cosh (kz * w 2) * kz * Real.cos (K * w 2) +
      Real.sinh (kz * w 2) * K * Real.cos (K * w 2) * sol4M kz K H -
      Real.sinh (kz * w 2) * K * Real.sin (K * w 2))

/-- Definitional unfolding of `sol4BCFormula`. -/
theorem sol4BCFormula_def (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    sol4BCFormula β V kz K H F t = fun w ↦
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
        (-Real.cosh (kz * w 2) * kz * Real.sin (K * w 2) * sol4M kz K H +
          Real.cosh (kz * w 2) * kz - Real.cosh (kz * w 2) * kz * Real.cos (K * w 2) +
          Real.sinh (kz * w 2) * K * Real.cos (K * w 2) * sol4M kz K H -
          Real.sinh (kz * w 2) * K * Real.sin (K * w 2)) := rfl

/-- Evaluation formula for `sol4BCFormula`. -/
@[simp, grind =] theorem sol4BCFormula_apply (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : sol4BCFormula β V kz K H F t w =
    TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
      (-Real.cosh (kz * w 2) * kz * Real.sin (K * w 2) * sol4M kz K H +
        Real.cosh (kz * w 2) * kz - Real.cosh (kz * w 2) * kz * Real.cos (K * w 2) +
        Real.sinh (kz * w 2) * K * Real.cos (K * w 2) * sol4M kz K H -
        Real.sinh (kz * w 2) * K * Real.sin (K * w 2)) := rfl

/-- Boundary-condition denominator in Solution 5 for the amplitude constant `M` (`\eqref{eq17}`). -/
@[expose] def sol5Denom (kz K H : ℝ) : ℝ :=
  -Real.cosh (kz * H) * kz * Real.sinh (K * H) + K * Real.sinh (kz * H) * Real.cosh (K * H)

/-- Definitional unfolding of `sol5Denom`. -/
theorem sol5Denom_def (kz K H : ℝ) : sol5Denom kz K H =
    -Real.cosh (kz * H) * kz * Real.sinh (K * H) +
      K * Real.sinh (kz * H) * Real.cosh (K * H) := rfl

/-- Evaluation formula for `sol5Denom`. -/
@[simp, grind =] theorem sol5Denom_apply (kz K H : ℝ) : sol5Denom kz K H =
    -Real.cosh (kz * H) * kz * Real.sinh (K * H) +
      K * Real.sinh (kz * H) * Real.cosh (K * H) := rfl

/-- Background-flow amplitude constant `M` in Solution 5 (`\eqref{eq17}`). -/
@[expose] def sol5M (kz K H : ℝ) : ℝ :=
  (-Real.cosh (kz * H) * kz * Real.cosh (K * H) + Real.cosh (kz * H) * kz +
    Real.sinh (kz * H) * K * Real.sinh (K * H)) / sol5Denom kz K H

/-- Definitional unfolding of `sol5M`. -/
theorem sol5M_def (kz K H : ℝ) : sol5M kz K H = (-Real.cosh (kz * H) * kz * Real.cosh (K * H) +
    Real.cosh (kz * H) * kz + Real.sinh (kz * H) * K * Real.sinh (K * H)) /
    sol5Denom kz K H := rfl

/-- Evaluation formula for `sol5M`. -/
@[simp, grind =] theorem sol5M_apply (kz K H : ℝ) : sol5M kz K H =
    (-Real.cosh (kz * H) * kz * Real.cosh (K * H) + Real.cosh (kz * H) * kz +
      Real.sinh (kz * H) * K * Real.sinh (K * H)) / sol5Denom kz K H := rfl

/-- Geostrophic streamfunction for Solution 5 (`\eqref{eq16}`). -/
@[expose] def sol5StreamFun (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (β * (Real.sinh (K * q.2 2) * sol5M kz K H - Real.cosh (K * q.2 2) + 1) / K ^ 2 - V) * q.2 1

/-- Definitional unfolding of `sol5StreamFun`. -/
theorem sol5StreamFun_def (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol5StreamFun β V kz K H F = fun q ↦
      Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (β * (Real.sinh (K * q.2 2) * sol5M kz K H - Real.cosh (K * q.2 2) + 1) / K ^ 2 - V) *
          q.2 1 := rfl

/-- Evaluation formula for `sol5StreamFun`. -/
@[simp, grind =] theorem sol5StreamFun_apply (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : sol5StreamFun β V kz K H F q =
    Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
      (β * (Real.sinh (K * q.2 2) * sol5M kz K H - Real.cosh (K * q.2 2) + 1) / K ^ 2 - V) *
        q.2 1 := rfl

/-- Separated-variable form of `sol5StreamFun`. -/
theorem sol5StreamFun_eq_separated (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol5StreamFun β V kz K H F = separatedStreamFun (fun z ↦ Real.sinh (kz * z))
      (fun z ↦ β * (Real.sinh (K * z) * sol5M kz K H - Real.cosh (K * z) + 1) / K ^ 2 - V)
      V F := by
  ext q; simp [separatedStreamFun_apply]

/-- Closed-form boundary-condition operator expression for Solution 5 (`\eqref{eq18}`). -/
@[expose] def sol5BCFormula (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
    (-Real.cosh (kz * w 2) * kz * Real.sinh (K * w 2) * sol5M kz K H -
      Real.cosh (kz * w 2) * kz + Real.cosh (kz * w 2) * kz * Real.cosh (K * w 2) +
      Real.sinh (kz * w 2) * K * Real.cosh (K * w 2) * sol5M kz K H -
      Real.sinh (kz * w 2) * K * Real.sinh (K * w 2))

/-- Definitional unfolding of `sol5BCFormula`. -/
theorem sol5BCFormula_def (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    sol5BCFormula β V kz K H F t = fun w ↦
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
        (-Real.cosh (kz * w 2) * kz * Real.sinh (K * w 2) * sol5M kz K H -
          Real.cosh (kz * w 2) * kz + Real.cosh (kz * w 2) * kz * Real.cosh (K * w 2) +
          Real.sinh (kz * w 2) * K * Real.cosh (K * w 2) * sol5M kz K H -
          Real.sinh (kz * w 2) * K * Real.sinh (K * w 2)) := rfl

/-- Evaluation formula for `sol5BCFormula`. -/
@[simp, grind =] theorem sol5BCFormula_apply (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : sol5BCFormula β V kz K H F t w =
    TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
      (-Real.cosh (kz * w 2) * kz * Real.sinh (K * w 2) * sol5M kz K H -
        Real.cosh (kz * w 2) * kz + Real.cosh (kz * w 2) * kz * Real.cosh (K * w 2) +
        Real.sinh (kz * w 2) * K * Real.cosh (K * w 2) * sol5M kz K H -
        Real.sinh (kz * w 2) * K * Real.sinh (K * w 2)) := rfl

end Definitions

/-! ### 2. Private Differentiation Helpers -/

section Helpers

private lemma contDiff_sinh_mul (c : ℝ) : ContDiff ℝ 3 (fun z ↦ Real.sinh (c * z)) :=
  Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_cosh_mul (c : ℝ) : ContDiff ℝ 3 (fun z ↦ Real.cosh (c * z)) :=
  Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_sin_mul (c : ℝ) : ContDiff ℝ 3 (fun z ↦ Real.sin (c * z)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_cos_mul (c : ℝ) : ContDiff ℝ 3 (fun z ↦ Real.cos (c * z)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_sinh_mul (c z : ℝ) :
    HasDerivAt (fun s ↦ Real.sinh (c * s)) (c * Real.cosh (c * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).sinh

private lemma hasDerivAt_cosh_mul (c z : ℝ) :
    HasDerivAt (fun s ↦ Real.cosh (c * s)) (c * Real.sinh (c * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).cosh

private lemma hasDerivAt_sin_mul (c z : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).sin

private lemma hasDerivAt_cos_mul (c z : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-c * Real.sin (c * z)) z := by
  simpa [mul_comm, neg_mul] using ((hasDerivAt_id z).const_mul c).cos

private lemma deriv_deriv_sinh_mul (c z : ℝ) :
    deriv (deriv (fun s ↦ Real.sinh (c * s))) z = c ^ 2 * Real.sinh (c * z) := by
  have h1 : deriv (fun s ↦ Real.sinh (c * s)) = fun s ↦ c * Real.cosh (c * s) :=
    funext fun s ↦ (hasDerivAt_sinh_mul c s).deriv
  rw [h1, ((hasDerivAt_cosh_mul c z).const_mul c).deriv]; ring

end Helpers

/-! ### 3. Nonvanishing of Denominator for Solution 5 -/

section DenominatorNonvanishing

private lemma sol5Denom_neg_kz (kz K H : ℝ) : sol5Denom (-kz) K H = -sol5Denom kz K H := by
  simp only [sol5Denom_apply, neg_mul, Real.cosh_neg, Real.sinh_neg]; ring

private lemma sol5Denom_neg_K (kz K H : ℝ) : sol5Denom kz (-K) H = -sol5Denom kz K H := by
  simp only [sol5Denom_apply, neg_mul, Real.cosh_neg, Real.sinh_neg]; ring

private lemma sol5Denom_neg_H (kz K H : ℝ) : sol5Denom kz K (-H) = -sol5Denom kz K H := by
  simp only [sol5Denom_apply, mul_neg, Real.cosh_neg, Real.sinh_neg]; ring

private lemma abs_sol5Denom (kz K H : ℝ) :
    |sol5Denom kz K H| = |sol5Denom (|kz|) (|K|) (|H|)| := by
  rcases abs_cases kz with ⟨hkz, _⟩ | ⟨hkz, _⟩ <;>
  rcases abs_cases K with ⟨hK, _⟩ | ⟨hK, _⟩ <;>
  rcases abs_cases H with ⟨hH, _⟩ | ⟨hH, _⟩ <;>
  simp only [hkz, hK, hH, sol5Denom_neg_kz, sol5Denom_neg_K, sol5Denom_neg_H, abs_neg]

private lemma strictAntiOn_sinh_div_mul_cosh :
    StrictAntiOn (fun t : ℝ ↦ Real.sinh t / (t * Real.cosh t)) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun t ht ↦ ?_
  · exact Real.continuous_sinh.continuousOn.div
      (continuous_id.continuousOn.mul Real.continuous_cosh.continuousOn) fun t ht ↦
        mul_ne_zero (ne_of_gt ht) (Real.cosh_pos t).ne'
  · rw [interior_Ioi, mem_Ioi] at ht
    have hv : HasDerivAt (fun s : ℝ ↦ s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have hden_pos : 0 < t * Real.cosh t := mul_pos ht (Real.cosh_pos t)
    rw [((Real.hasDerivAt_sinh t).fun_div hv hden_pos.ne').deriv]
    have hnum : Real.cosh t * (t * Real.cosh t) -
        Real.sinh t * (1 * Real.cosh t + t * Real.sinh t) = t - Real.sinh t * Real.cosh t := by
      linear_combination t * Real.cosh_sq_sub_sinh_sq t
    rw [hnum]
    have hlt : t < Real.sinh t * Real.cosh t :=
      lt_of_lt_of_le (Real.self_lt_sinh_iff.mpr ht)
        (le_mul_of_one_le_right (Real.sinh_nonneg_iff.mpr ht.le) (Real.one_le_cosh t))
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (pow_pos hden_pos 2)

/-- The denominator `sol5Denom kz K H` in Solution 5 is nonzero whenever `H ≠ 0`, `Kr ≠ 0`,
`K ≠ 0`, and `K ^ 2 = kz ^ 2 - Kr ^ 2`. -/
theorem sol5Denom_ne_zero {kz Kr K H : ℝ} (hH : H ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2)
    (hK_ne : K ≠ 0) (hKr : Kr ≠ 0) : sol5Denom kz K H ≠ 0 := by
  have hKr2 : 0 < Kr ^ 2 := sq_pos_of_ne_zero hKr
  have hK_lt : |K| < |kz| := sq_lt_sq.mp (by linarith)
  set x := |K| * |H|
  set y := |kz| * |H|
  have hx : 0 < x := mul_pos (abs_pos.mpr hK_ne) (abs_pos.mpr hH)
  have hxy : x < y := mul_lt_mul_of_pos_right hK_lt (abs_pos.mpr hH)
  have hy : 0 < y := hx.trans hxy
  have hanti := strictAntiOn_sinh_div_mul_cosh hx hy hxy
  have hmul : Real.sinh y * (x * Real.cosh x) < Real.sinh x * (y * Real.cosh y) :=
    (div_lt_div_iff₀ (mul_pos hy (Real.cosh_pos y)) (mul_pos hx (Real.cosh_pos x))).mp hanti
  have hneg : |H| * sol5Denom |kz| |K| |H| < 0 := by
    have heq : |H| * sol5Denom |kz| |K| |H| =
        Real.sinh y * (x * Real.cosh x) - Real.sinh x * (y * Real.cosh y) := by
      simp only [sol5Denom_apply, x, y]; ring
    linarith
  have hne : sol5Denom |kz| |K| |H| ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hneg; exact lt_irrefl 0 hneg
  intro h0
  have habs := abs_sol5Denom kz K H
  rw [h0, abs_zero] at habs
  exact hne (abs_eq_zero.mp habs.symm)

end DenominatorNonvanishing

/-! ### 4. Solution 4 Verification -/

section Solution4

private lemma sol4_U_contDiff (β V K M : ℝ) :
    ContDiff ℝ 3 (fun z ↦ β * (Real.sin (K * z) * M + Real.cos (K * z) - 1) / K ^ 2 - V) :=
  ((contDiff_const.mul ((((contDiff_sin_mul K).mul contDiff_const).add
    (contDiff_cos_mul K)).sub contDiff_const)).div_const _).sub contDiff_const

private lemma sol4_U_hasDerivAt (β V K M z : ℝ) :
    HasDerivAt (fun s ↦ β * (Real.sin (K * s) * M + Real.cos (K * s) - 1) / K ^ 2 - V)
      (β * (K * Real.cos (K * z) * M + -K * Real.sin (K * z)) / K ^ 2) z :=
  (((((hasDerivAt_sin_mul K z).mul_const M).add (hasDerivAt_cos_mul K z)).sub_const 1).const_mul
    β |>.div_const _).sub_const V

private lemma sol4_U_deriv_deriv (β V K M z : ℝ) :
    deriv (deriv (fun s ↦ β * (Real.sin (K * s) * M + Real.cos (K * s) - 1) / K ^ 2 - V)) z =
      β * (-(K ^ 2) * Real.sin (K * z) * M - K ^ 2 * Real.cos (K * z)) / K ^ 2 := by
  have h1 : deriv (fun s ↦ β * (Real.sin (K * s) * M + Real.cos (K * s) - 1) / K ^ 2 - V) =
      fun s ↦ β * (K * Real.cos (K * s) * M + -K * Real.sin (K * s)) / K ^ 2 :=
    funext fun s ↦ (sol4_U_hasDerivAt β V K M s).deriv
  have h2 := (((((hasDerivAt_cos_mul K z).const_mul K).mul_const M).fun_add
    ((hasDerivAt_sin_mul K z).const_mul (-K))).const_mul β).div_const (K ^ 2)
  rw [h1, h2.deriv]; ring

private lemma sol4_vertical_ode {β V kz Kr K H : ℝ}
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (z : ℝ) :
    -(V + (β * (Real.sin (K * z) * sol4M kz K H + Real.cos (K * z) - 1) / K ^ 2 - V)) *
        (deriv (deriv (fun s ↦ Real.sinh (kz * s))) z - Kr ^ 2 * Real.sinh (kz * z)) +
      Real.sinh (kz * z) *
        (deriv (deriv (fun s ↦
          β * (Real.sin (K * s) * sol4M kz K H + Real.cos (K * s) - 1) / K ^ 2 - V)) z + β) =
      0 := by
  rw [deriv_deriv_sinh_mul, sol4_U_deriv_deriv]
  have hKr2 : Kr ^ 2 = K ^ 2 + kz ^ 2 := by linarith
  rw [hKr2]
  field_simp [hK_ne]; ring

/-- Solution 4 solves the Charney–Obukhov equation on `travelingWaveDomain V Ω` whenever `F`
solves `∂₀² F + ∂₁² F + Kr^2 F = 0` on `Ω`, `K^2 = -kz^2 + Kr^2`, and `K ≠ 0`. -/
theorem sol4_isCharneyObukhovSolOn {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (sol4StreamFun β V kz K H F) := by
  rw [sol4StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_separatedStreamFun hF (contDiff_sinh_mul kz)
    (sol4_U_contDiff β V K (sol4M kz K H)) (sol4_vertical_ode hK hK_ne)

/-- Specialization of `sol4_isCharneyObukhovSolOn` to `oceanSlabDomain V H Ω`. -/
theorem sol4_isCharneyObukhovSolOn_oceanSlab {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (sol4StreamFun β V kz K H F) := by
  rw [sol4StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF (contDiff_sinh_mul kz)
    (sol4_U_contDiff β V K (sol4M kz K H)) (sol4_vertical_ode hK hK_ne)

/-- Global specialization (`Ω = ⊤`) of `sol4_isCharneyObukhovSolOn`. -/
theorem sol4_isCharneyObukhovSolOn_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol4StreamFun β V kz K H F) := by
  simpa using sol4_isCharneyObukhovSolOn hF hK hK_ne

/-- Pointwise evaluation of `charneyObukhovBCOp` on Solution 4 matches `sol4BCFormula`. -/
theorem sol4_charneyObukhovBCOp_eq (β V kz K H : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1]))
    (hK_ne : K ≠ 0) (hden : sol4Denom kz K H ≠ 0) :
    charneyObukhovBCOp (sol4StreamFun β V kz K H F) t w = sol4BCFormula β V kz K H F t w := by
  rw [sol4StreamFun_eq_separated, charneyObukhovBCOp_separatedStreamFun hF
    ((contDiff_sinh_mul kz).of_le (by norm_num)).contDiffAt
    ((sol4_U_contDiff β V K (sol4M kz K H)).of_le (by norm_num)).contDiffAt,
    (sol4_U_hasDerivAt β V K (sol4M kz K H) (w 2)).deriv, (hasDerivAt_sinh_mul kz (w 2)).deriv,
    sol4BCFormula_apply, sol4M_apply, show K ^ (-2 : ℤ) = (K ^ (2 : ℕ))⁻¹ by norm_num]
  field_simp [hK_ne, hden]; ring

/-- Solution 4 satisfies the flat-bottom (`z = 0`) and rigid-lid (`z = H`) boundary conditions on
`I × Ωₕ` whenever `K ≠ 0`, `sol4Denom kz K H ≠ 0`, and the traveling-wave image of `I × Ωₕ` lies
in `Ω`. -/
theorem sol4_satisfiesCharneyObukhovBCOn {β V kz K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK_ne : K ≠ 0) (hden : sol4Denom kz K H ≠ 0) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol4StreamFun β V kz K H F) := by
  rw [sol4StreamFun_eq_separated]
  refine satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom
    ((contDiff_sinh_mul kz).of_le (by norm_num))
    ((sol4_U_contDiff β V K (sol4M kz K H)).of_le (by norm_num)) ?_ ?_
  · rw [(sol4_U_hasDerivAt β V K (sol4M kz K H) 0).deriv, (hasDerivAt_sinh_mul kz 0).deriv]
    field_simp [hK_ne]; simp
  · rw [(sol4_U_hasDerivAt β V K (sol4M kz K H) H).deriv, (hasDerivAt_sinh_mul kz H).deriv,
      sol4M_apply]
    field_simp [hK_ne, hden]
    simp only [sol4Denom_apply]; ring

/-- Global specialization (`Ω = ⊤`, `I = Set.univ`, `Ωₕ = Set.univ`) of
`sol4_satisfiesCharneyObukhovBCOn`. -/
theorem sol4_satisfiesCharneyObukhovBCOn_univ {β V kz K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F)
    (hK_ne : K ≠ 0) (hden : sol4Denom kz K H ≠ 0) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol4StreamFun β V kz K H F) :=
  sol4_satisfiesCharneyObukhovBCOn (Ω := ⊤) (contDiffOn_univ.mpr hF) (fun _ _ _ _ ↦ trivial)
    hK_ne hden

/-- Combined PDE and boundary-condition theorem for Solution 4 on `travelingWaveDomain V Ω`. -/
theorem sol4_solution {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol4Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (sol4StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol4StreamFun β V kz K H F) :=
  ⟨sol4_isCharneyObukhovSolOn hF hK hK_ne, sol4_satisfiesCharneyObukhovBCOn hF.1 hdom hK_ne hden⟩

/-- Combined PDE and boundary-condition theorem for Solution 4 on `oceanSlabDomain V H Ω`. -/
theorem sol4_solution_oceanSlab {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol4Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (sol4StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol4StreamFun β V kz K H F) :=
  ⟨sol4_isCharneyObukhovSolOn_oceanSlab hF hK hK_ne,
    sol4_satisfiesCharneyObukhovBCOn hF.1 hdom hK_ne hden⟩

/-- Global combined PDE and boundary-condition theorem for Solution 4. -/
theorem sol4_solution_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol4Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol4StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol4StreamFun β V kz K H F) :=
  ⟨sol4_isCharneyObukhovSolOn_univ hF hK hK_ne,
    sol4_satisfiesCharneyObukhovBCOn_univ (hF.contDiff_top.of_le le_top) hK_ne hden⟩

end Solution4

/-! ### 5. Solution 5 Verification -/

section Solution5

private lemma sol5_U_contDiff (β V K M : ℝ) :
    ContDiff ℝ 3 (fun z ↦ β * (Real.sinh (K * z) * M - Real.cosh (K * z) + 1) / K ^ 2 - V) :=
  ((contDiff_const.mul ((((contDiff_sinh_mul K).mul contDiff_const).sub
    (contDiff_cosh_mul K)).add contDiff_const)).div_const _).sub contDiff_const

private lemma sol5_U_hasDerivAt (β V K M z : ℝ) :
    HasDerivAt (fun s ↦ β * (Real.sinh (K * s) * M - Real.cosh (K * s) + 1) / K ^ 2 - V)
      (β * (K * Real.cosh (K * z) * M - K * Real.sinh (K * z)) / K ^ 2) z :=
  (((((hasDerivAt_sinh_mul K z).mul_const M).sub (hasDerivAt_cosh_mul K z)).add_const 1).const_mul
    β |>.div_const _).sub_const V

private lemma sol5_U_deriv_deriv (β V K M z : ℝ) :
    deriv (deriv (fun s ↦ β * (Real.sinh (K * s) * M - Real.cosh (K * s) + 1) / K ^ 2 - V)) z =
      β * (K ^ 2 * Real.sinh (K * z) * M - K ^ 2 * Real.cosh (K * z)) / K ^ 2 := by
  have h1 : deriv (fun s ↦ β * (Real.sinh (K * s) * M - Real.cosh (K * s) + 1) / K ^ 2 - V) =
      fun s ↦ β * (K * Real.cosh (K * s) * M - K * Real.sinh (K * s)) / K ^ 2 :=
    funext fun s ↦ (sol5_U_hasDerivAt β V K M s).deriv
  have h2 := (((((hasDerivAt_cosh_mul K z).const_mul K).mul_const M).fun_sub
    ((hasDerivAt_sinh_mul K z).const_mul K)).const_mul β).div_const (K ^ 2)
  rw [h1, h2.deriv]; ring

private lemma sol5_vertical_ode {β V kz Kr K H : ℝ}
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) (z : ℝ) :
    -(V + (β * (Real.sinh (K * z) * sol5M kz K H - Real.cosh (K * z) + 1) / K ^ 2 - V)) *
        (deriv (deriv (fun s ↦ Real.sinh (kz * s))) z - Kr ^ 2 * Real.sinh (kz * z)) +
      Real.sinh (kz * z) *
        (deriv (deriv (fun s ↦
          β * (Real.sinh (K * s) * sol5M kz K H - Real.cosh (K * s) + 1) / K ^ 2 - V)) z + β) =
      0 := by
  rw [deriv_deriv_sinh_mul, sol5_U_deriv_deriv]
  have hKr2 : Kr ^ 2 = kz ^ 2 - K ^ 2 := by linarith
  rw [hKr2]
  field_simp [hK_ne]; ring

/-- Solution 5 solves the Charney–Obukhov equation on `travelingWaveDomain V Ω` whenever `F`
solves `∂₀² F + ∂₁² F + Kr^2 F = 0` on `Ω`, `K^2 = kz^2 - Kr^2`, and `K ≠ 0`. -/
theorem sol5_isCharneyObukhovSolOn {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (sol5StreamFun β V kz K H F) := by
  rw [sol5StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_separatedStreamFun hF (contDiff_sinh_mul kz)
    (sol5_U_contDiff β V K (sol5M kz K H)) (sol5_vertical_ode hK hK_ne)

/-- Specialization of `sol5_isCharneyObukhovSolOn` to `oceanSlabDomain V H Ω`. -/
theorem sol5_isCharneyObukhovSolOn_oceanSlab {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (sol5StreamFun β V kz K H F) := by
  rw [sol5StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF (contDiff_sinh_mul kz)
    (sol5_U_contDiff β V K (sol5M kz K H)) (sol5_vertical_ode hK hK_ne)

/-- Global specialization (`Ω = ⊤`) of `sol5_isCharneyObukhovSolOn`. -/
theorem sol5_isCharneyObukhovSolOn_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol5StreamFun β V kz K H F) := by
  simpa using sol5_isCharneyObukhovSolOn hF hK hK_ne

/-- Pointwise evaluation of `charneyObukhovBCOp` on Solution 5 matches `sol5BCFormula`. -/
theorem sol5_charneyObukhovBCOp_eq (β V kz K H : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1]))
    (hK_ne : K ≠ 0) (hden : sol5Denom kz K H ≠ 0) :
    charneyObukhovBCOp (sol5StreamFun β V kz K H F) t w = sol5BCFormula β V kz K H F t w := by
  rw [sol5StreamFun_eq_separated, charneyObukhovBCOp_separatedStreamFun hF
    ((contDiff_sinh_mul kz).of_le (by norm_num)).contDiffAt
    ((sol5_U_contDiff β V K (sol5M kz K H)).of_le (by norm_num)).contDiffAt,
    (sol5_U_hasDerivAt β V K (sol5M kz K H) (w 2)).deriv, (hasDerivAt_sinh_mul kz (w 2)).deriv,
    sol5BCFormula_apply, sol5M_apply, show K ^ (-2 : ℤ) = (K ^ (2 : ℕ))⁻¹ by norm_num]
  field_simp [hK_ne, hden]; ring

/-- Solution 5 satisfies the flat-bottom (`z = 0`) and rigid-lid (`z = H`) boundary conditions on
`I × Ωₕ` whenever `K ≠ 0`, `sol5Denom kz K H ≠ 0`, and the traveling-wave image of `I × Ωₕ` lies
in `Ω`. -/
theorem sol5_satisfiesCharneyObukhovBCOn_of_denom_ne_zero {β V kz K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK_ne : K ≠ 0) (hden : sol5Denom kz K H ≠ 0) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol5StreamFun β V kz K H F) := by
  rw [sol5StreamFun_eq_separated]
  refine satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom
    ((contDiff_sinh_mul kz).of_le (by norm_num))
    ((sol5_U_contDiff β V K (sol5M kz K H)).of_le (by norm_num)) ?_ ?_
  · rw [(sol5_U_hasDerivAt β V K (sol5M kz K H) 0).deriv, (hasDerivAt_sinh_mul kz 0).deriv]
    field_simp [hK_ne]; simp
  · rw [(sol5_U_hasDerivAt β V K (sol5M kz K H) H).deriv, (hasDerivAt_sinh_mul kz H).deriv,
      sol5M_apply]
    field_simp [hK_ne, hden]
    simp only [sol5Denom_apply]; ring

/-- Solution 5 satisfies the flat-bottom (`z = 0`) and rigid-lid (`z = H`) boundary conditions on
`I × Ωₕ` unconditionally under `H ≠ 0`, `Kr ≠ 0`, `K ≠ 0`, and `K^2 = kz^2 - Kr^2`. -/
theorem sol5_satisfiesCharneyObukhovBCOn {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol5StreamFun β V kz K H F) :=
  sol5_satisfiesCharneyObukhovBCOn_of_denom_ne_zero hF hdom hK_ne
    (sol5Denom_ne_zero hH hK hK_ne hKr)

/-- Global specialization (`Ω = ⊤`, `I = Set.univ`, `Ωₕ = Set.univ`) of
`sol5_satisfiesCharneyObukhovBCOn_of_denom_ne_zero`. -/
theorem sol5_satisfiesCharneyObukhovBCOn_univ_of_denom_ne_zero {β V kz K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F)
    (hK_ne : K ≠ 0) (hden : sol5Denom kz K H ≠ 0) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol5StreamFun β V kz K H F) :=
  sol5_satisfiesCharneyObukhovBCOn_of_denom_ne_zero (Ω := ⊤) (contDiffOn_univ.mpr hF)
    (fun _ _ _ _ ↦ trivial) hK_ne hden

/-- Global specialization (`Ω = ⊤`, `I = Set.univ`, `Ωₕ = Set.univ`) of
`sol5_satisfiesCharneyObukhovBCOn`. -/
theorem sol5_satisfiesCharneyObukhovBCOn_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F)
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol5StreamFun β V kz K H F) :=
  sol5_satisfiesCharneyObukhovBCOn_univ_of_denom_ne_zero hF hK_ne
    (sol5Denom_ne_zero hH hK hK_ne hKr)

/-- Combined PDE and boundary-condition theorem for Solution 5 on `travelingWaveDomain V Ω`
assuming `sol5Denom kz K H ≠ 0`. -/
theorem sol5_solution_of_denom_ne_zero {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol5Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (sol5StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol5StreamFun β V kz K H F) :=
  ⟨sol5_isCharneyObukhovSolOn hF hK hK_ne,
    sol5_satisfiesCharneyObukhovBCOn_of_denom_ne_zero hF.1 hdom hK_ne hden⟩

/-- Combined PDE and boundary-condition theorem for Solution 5 on `travelingWaveDomain V Ω`. -/
theorem sol5_solution {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (sol5StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol5StreamFun β V kz K H F) :=
  sol5_solution_of_denom_ne_zero hF hdom hK hK_ne (sol5Denom_ne_zero hH hK hK_ne hKr)

/-- Combined PDE and boundary-condition theorem for Solution 5 on `oceanSlabDomain V H Ω`
assuming `sol5Denom kz K H ≠ 0`. -/
theorem sol5_solution_oceanSlab_of_denom_ne_zero {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol5Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (sol5StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol5StreamFun β V kz K H F) :=
  ⟨sol5_isCharneyObukhovSolOn_oceanSlab hF hK hK_ne,
    sol5_satisfiesCharneyObukhovBCOn_of_denom_ne_zero hF.1 hdom hK_ne hden⟩

/-- Combined PDE and boundary-condition theorem for Solution 5 on `oceanSlabDomain V H Ω`. -/
theorem sol5_solution_oceanSlab {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (sol5StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol5StreamFun β V kz K H F) :=
  sol5_solution_oceanSlab_of_denom_ne_zero hF hdom hK hK_ne (sol5Denom_ne_zero hH hK hK_ne hKr)

/-- Global combined PDE and boundary-condition theorem for Solution 5 assuming
`sol5Denom kz K H ≠ 0`. -/
theorem sol5_solution_univ_of_denom_ne_zero {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol5Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol5StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol5StreamFun β V kz K H F) :=
  ⟨sol5_isCharneyObukhovSolOn_univ hF hK hK_ne,
    sol5_satisfiesCharneyObukhovBCOn_univ_of_denom_ne_zero (hF.contDiff_top.of_le le_top) hK_ne
      hden⟩

/-- Global combined PDE and boundary-condition theorem for Solution 5. -/
theorem sol5_solution_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol5StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol5StreamFun β V kz K H F) :=
  sol5_solution_univ_of_denom_ne_zero hF hK hK_ne (sol5Denom_ne_zero hH hK hK_ne hKr)

end Solution5

end Papers.arxiv_2305_11893
