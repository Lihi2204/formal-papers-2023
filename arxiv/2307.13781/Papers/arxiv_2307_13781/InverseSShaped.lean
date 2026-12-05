module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Inverse S-Shaped Functions, Tangent Extensions, and the Base Optimization Model

Formalizes the foundational objects of Sections 1–2 of Arka Das, Ankur Sinha, and Sachin Jayaswal,
*An Exact Algorithm for Optimization Problems with Inverse S-shaped Function* (`arXiv:2307.13781`):

1. **Inverse S-shaped functions**: `IsInverseSShaped φ e z₀ K dMinus dPlus` captures a continuous,
   nondecreasing, nonnegative real function `φ` on `[e, K]` (`0 ≤ e ≤ z₀ ≤ K`, with `φ 0 = 0` when
   `e = 0`) that is strictly concave on `[e, z₀]` with left derivative `dMinus` at `z₀` and
   strictly convex on `[z₀, K]` with right derivative `dPlus` at `z₀`.
2. **Concave and convex tangent extensions (`eq:fundef1`, `eq:fundef2`)**: `concaveExt` (`φ^∩`) and
   `convexExt` (`φ^∪`) extend the concave and convex halves linearly across the deflection point
   `z₀`, preserving global concavity/convexity, monotonicity, continuity, and upper attainment at
   the right endpoint `K`.
3. **Original mixed-integer non-convex optimization problem (`eq:origObj`–`eq:origConst5`)**:
   `InverseSProblem`, `origFeasible`, `origObj`, and `IsOrigOptimal` on canonical `Matrix` and
   function-space carriers.

## Main declarations

- **Inverse S-shaped functions & extensions**: `IsInverseSShaped`, `concaveExt`, `convexExt`,
  `concaveExt_le_tangent`, `tangent_le_convexExt`, `concaveOn_concaveExt`, `convexOn_convexExt`,
  `monotoneOn_concaveExt`, `monotoneOn_convexExt`, `continuousOn_concaveExt`,
  `continuousOn_convexExt`, `concaveExt_le_right`, `convexExt_le_right`, `concaveExt_nonneg`,
  `convexExt_nonneg_of_ge`.
- **Original optimization problem**: `InverseSProblem`, `intVecCast`, `origFeasible`, `origObj`,
  `IsOrigOptimal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.13781`):
- `\label{eq:origObj}`–`\label{eq:origConst5}` (Section 1): `InverseSProblem`, `origFeasible`,
  `origObj`, `IsOrigOptimal`.
- `\label{eq:fundef1}`, `\label{eq:fundef2}` (Section 2): `concaveExt`, `convexExt`, and their
  global concavity, convexity, monotonicity, continuity, and endpoint bounds.

## Formalization Notes

None for the definitions and extension properties in this module. See
`Papers/arxiv_2307_13781/README.md` (`## Formalization Notes`) for paper-wide notes.
-/

public section

namespace Papers.arxiv_2307_13781

/-! ### 1. Inverse S-shaped functions and tangent extensions -/

section InverseSShaped

/-- A real function `φ` on `[e, K]` is inverse S-shaped with deflection (economic) point `z₀` and
one-sided derivatives `dMinus` (left) and `dPlus` (right) at `z₀` if `0 ≤ e ≤ z₀ ≤ K`, `φ` is
continuous, nondecreasing, and nonnegative on `[e, K]` (vanishing at `0` if `e = 0`), strictly
concave on `[e, z₀]` with left derivative `dMinus` at `z₀`, and strictly convex on `[z₀, K]` with
right derivative `dPlus` at `z₀`. -/
structure IsInverseSShaped (φ : ℝ → ℝ) (e z₀ K dMinus dPlus : ℝ) : Prop where
  /-- Nonnegativity of the lower bound `e`. -/
  e_nonneg : 0 ≤ e
  /-- The deflection point lies at or above `e`. -/
  e_le_z₀ : e ≤ z₀
  /-- The deflection point lies at or below `K`. -/
  z₀_le_K : z₀ ≤ K
  /-- Strict concavity on `[e, z₀]`. -/
  strictConcaveOn_left : StrictConcaveOn ℝ (Set.Icc e z₀) φ
  /-- Strict convexity on `[z₀, K]`. -/
  strictConvexOn_right : StrictConvexOn ℝ (Set.Icc z₀ K) φ
  /-- Continuity on `[e, K]`, in particular across the deflection point `z₀`. -/
  continuousOn : ContinuousOn φ (Set.Icc e K)
  /-- Monotonicity (nondecreasing cost) on `[e, K]`. -/
  monotoneOn : MonotoneOn φ (Set.Icc e K)
  /-- Nonnegativity of `φ` on `[e, K]`. -/
  nonnegOn : ∀ z ∈ Set.Icc e K, 0 ≤ φ z
  /-- Zero value at zero when the domain starts at `0`. -/
  zero_of_e_eq_zero : e = 0 → φ 0 = 0
  /-- Left-hand derivative `dMinus` at `z₀`. -/
  hasDerivWithinAt_left : HasDerivWithinAt φ dMinus (Set.Iio z₀) z₀
  /-- Right-hand derivative `dPlus` at `z₀`. -/
  hasDerivWithinAt_right : HasDerivWithinAt φ dPlus (Set.Ioi z₀) z₀
  /-- Nonnegativity of the left-hand derivative `dMinus`. -/
  dMinus_nonneg : 0 ≤ dMinus
  /-- Nonnegativity of the right-hand derivative `dPlus`. -/
  dPlus_nonneg : 0 ≤ dPlus

/-- Concave tangent extension `φ^∩` (`eq:fundef1`): agrees with `φ` on `(-∞, z₀]` and extends
linearly with slope `dMinus` on `[z₀, +∞)`. -/
noncomputable def concaveExt (φ : ℝ → ℝ) (z₀ dMinus : ℝ) (z : ℝ) : ℝ :=
  if z ≤ z₀ then φ z else φ z₀ + (z - z₀) * dMinus

/-- Convex tangent extension `φ^∪` (`eq:fundef2`): extends linearly with slope `dPlus` on
`(-∞, z₀]` and agrees with `φ` on `[z₀, +∞)`. -/
noncomputable def convexExt (φ : ℝ → ℝ) (z₀ dPlus : ℝ) (z : ℝ) : ℝ :=
  if z ≤ z₀ then φ z₀ + (z - z₀) * dPlus else φ z

/-- Definitional expansion of `concaveExt`. -/
lemma concaveExt_def (φ : ℝ → ℝ) (z₀ dMinus z : ℝ) :
    concaveExt φ z₀ dMinus z = if z ≤ z₀ then φ z else φ z₀ + (z - z₀) * dMinus := by rfl

/-- Definitional expansion of `convexExt`. -/
lemma convexExt_def (φ : ℝ → ℝ) (z₀ dPlus z : ℝ) :
    convexExt φ z₀ dPlus z = if z ≤ z₀ then φ z₀ + (z - z₀) * dPlus else φ z := by rfl

/-- Evaluation of `concaveExt` on the concave half `z ≤ z₀`. -/
@[simp]
lemma concaveExt_of_le (φ : ℝ → ℝ) (z₀ dMinus : ℝ) {z : ℝ} (hz : z ≤ z₀) :
    concaveExt φ z₀ dMinus z = φ z := by
  rw [concaveExt_def]
  simp [hz]

/-- Evaluation of `concaveExt` on the tangent half `z₀ ≤ z`. -/
lemma concaveExt_of_ge (φ : ℝ → ℝ) (z₀ dMinus : ℝ) {z : ℝ} (hz : z₀ ≤ z) :
    concaveExt φ z₀ dMinus z = φ z₀ + (z - z₀) * dMinus := by
  rw [concaveExt_def]
  split_ifs with h
  · have heq : z = z₀ := le_antisymm h hz
    subst heq
    ring
  · rfl

/-- Evaluation of `concaveExt` at the deflection point `z₀`. -/
lemma concaveExt_self (φ : ℝ → ℝ) (z₀ dMinus : ℝ) :
    concaveExt φ z₀ dMinus z₀ = φ z₀ :=
  concaveExt_of_le φ z₀ dMinus le_rfl

/-- Evaluation of `convexExt` on the tangent half `z ≤ z₀`. -/
@[simp]
lemma convexExt_of_le (φ : ℝ → ℝ) (z₀ dPlus : ℝ) {z : ℝ} (hz : z ≤ z₀) :
    convexExt φ z₀ dPlus z = φ z₀ + (z - z₀) * dPlus := by
  rw [convexExt_def]
  simp [hz]

/-- Evaluation of `convexExt` on the convex half `z₀ ≤ z`. -/
lemma convexExt_of_ge (φ : ℝ → ℝ) (z₀ dPlus : ℝ) {z : ℝ} (hz : z₀ ≤ z) :
    convexExt φ z₀ dPlus z = φ z := by
  rw [convexExt_def]
  split_ifs with h
  · have heq : z = z₀ := le_antisymm h hz
    subst heq
    ring
  · rfl

/-- Evaluation of `convexExt` at the deflection point `z₀`. -/
lemma convexExt_self (φ : ℝ → ℝ) (z₀ dPlus : ℝ) :
    convexExt φ z₀ dPlus z₀ = φ z₀ :=
  convexExt_of_ge φ z₀ dPlus le_rfl

/-- Supporting tangent upper bound for a concave function on `[e, z₀]` with left derivative
`dMinus` at `z₀`: `φ x ≤ φ z₀ + (x - z₀) * dMinus` for every `x ∈ [e, z₀]`. -/
theorem concaveOn_le_left_tangent {φ : ℝ → ℝ} {e z₀ dMinus : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e z₀) φ)
    (hderiv : HasDerivWithinAt φ dMinus (Set.Iio z₀) z₀)
    {x : ℝ} (hx : x ∈ Set.Icc e z₀) :
    φ x ≤ φ z₀ + (x - z₀) * dMinus := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp
  · have hz₀ : z₀ ∈ Set.Icc e z₀ := ⟨hx.1.trans hx.2, le_rfl⟩
    have hsl := hconc.le_slope_of_hasDerivWithinAt_Iio hx hz₀ hlt hderiv
    rw [slope_def_field] at hsl
    have hpos : 0 < z₀ - x := sub_pos.mpr hlt
    have hmul := (le_div_iff₀ hpos).mp hsl
    linarith

/-- Supporting tangent lower bound for a convex function on `[z₀, K]` with right derivative
`dPlus` at `z₀`: `φ z₀ + (y - z₀) * dPlus ≤ φ y` for every `y ∈ [z₀, K]`. -/
theorem right_tangent_le_convexOn {φ : ℝ → ℝ} {z₀ K dPlus : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc z₀ K) φ)
    (hderiv : HasDerivWithinAt φ dPlus (Set.Ioi z₀) z₀)
    {y : ℝ} (hy : y ∈ Set.Icc z₀ K) :
    φ z₀ + (y - z₀) * dPlus ≤ φ y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hlt
  · simp
  · have hz₀ : z₀ ∈ Set.Icc z₀ K := ⟨le_rfl, hy.1.trans hy.2⟩
    have hsl := hconv.le_slope_of_hasDerivWithinAt_Ioi hz₀ hy hlt hderiv
    rw [slope_def_field] at hsl
    have hpos : 0 < y - z₀ := sub_pos.mpr hlt
    have hmul := (le_div_iff₀ hpos).mp hsl
    linarith

/-- `concaveExt` is bounded above by the left tangent line at `z₀` on all of `[e, K]`. -/
theorem concaveExt_le_tangent {φ : ℝ → ℝ} {e z₀ K dMinus : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e z₀) φ)
    (hderiv : HasDerivWithinAt φ dMinus (Set.Iio z₀) z₀)
    {z : ℝ} (hz : z ∈ Set.Icc e K) :
    concaveExt φ z₀ dMinus z ≤ φ z₀ + (z - z₀) * dMinus := by
  by_cases hle : z ≤ z₀
  · rw [concaveExt_of_le φ z₀ dMinus hle]
    exact concaveOn_le_left_tangent hconc hderiv ⟨hz.1, hle⟩
  · rw [concaveExt_of_ge φ z₀ dMinus (le_of_not_ge hle)]

/-- `convexExt` is bounded below by the right tangent line at `z₀` on all of `[e, K]`. -/
theorem tangent_le_convexExt {φ : ℝ → ℝ} {e z₀ K dPlus : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc z₀ K) φ)
    (hderiv : HasDerivWithinAt φ dPlus (Set.Ioi z₀) z₀)
    {z : ℝ} (hz : z ∈ Set.Icc e K) :
    φ z₀ + (z - z₀) * dPlus ≤ convexExt φ z₀ dPlus z := by
  by_cases hle : z ≤ z₀
  · rw [convexExt_of_le φ z₀ dPlus hle]
  · rw [convexExt_of_ge φ z₀ dPlus (le_of_not_ge hle)]
    exact right_tangent_le_convexOn hconv hderiv ⟨le_of_not_ge hle, hz.2⟩

private lemma concaveExt_comb_ordered {φ : ℝ → ℝ} {e z₀ K dMinus : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e z₀) φ)
    (hderiv : HasDerivWithinAt φ dMinus (Set.Iio z₀) z₀)
    {u v a b : ℝ} (hu : u ∈ Set.Icc e K) (hv : v ∈ Set.Icc e K) (huv : u ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * concaveExt φ z₀ dMinus u + b * concaveExt φ z₀ dMinus v ≤
      concaveExt φ z₀ dMinus (a * u + b * v) := by
  set w := a * u + b * v with hw_def
  have hwu : u ≤ w := by
    rw [hw_def]
    have h1 : b * u ≤ b * v := mul_le_mul_of_nonneg_left huv hb
    linarith [show a * u + b * u = u by rw [← add_mul, hab, one_mul]]
  have hwv : w ≤ v := by
    rw [hw_def]
    have h1 : a * u ≤ a * v := mul_le_mul_of_nonneg_left huv ha
    linarith [show a * v + b * v = v by rw [← add_mul, hab, one_mul]]
  by_cases hvle : v ≤ z₀
  · have hule : u ≤ z₀ := huv.trans hvle
    have hwle : w ≤ z₀ := hwv.trans hvle
    rw [concaveExt_of_le φ z₀ dMinus hule, concaveExt_of_le φ z₀ dMinus hvle,
      concaveExt_of_le φ z₀ dMinus hwle]
    simpa [smul_eq_mul] using hconc.2 ⟨hu.1, hule⟩ ⟨hv.1, hvle⟩ ha hb hab
  · by_cases huge : z₀ ≤ u
    · have hvge : z₀ ≤ v := huge.trans huv
      have hwge : z₀ ≤ w := huge.trans hwu
      rw [concaveExt_of_ge φ z₀ dMinus huge, concaveExt_of_ge φ z₀ dMinus hvge,
        concaveExt_of_ge φ z₀ dMinus hwge]
      have hlin : a * (φ z₀ + (u - z₀) * dMinus) + b * (φ z₀ + (v - z₀) * dMinus) =
          (a + b) * φ z₀ + (w - (a + b) * z₀) * dMinus := by rw [hw_def]; ring
      rw [hlin, hab]
      linarith
    · have hult : u < z₀ := lt_of_not_ge huge
      have hvgt : z₀ < v := lt_of_not_ge hvle
      by_cases hwge : z₀ ≤ w
      · rw [concaveExt_of_ge φ z₀ dMinus hwge]
        have hu_le := concaveExt_le_tangent hconc hderiv hu
        have hv_eq := concaveExt_of_ge φ z₀ dMinus (le_of_lt hvgt)
        have hlin : a * (φ z₀ + (u - z₀) * dMinus) + b * (φ z₀ + (v - z₀) * dMinus) =
            (a + b) * φ z₀ + (w - (a + b) * z₀) * dMinus := by rw [hw_def]; ring
        have hsum : a * concaveExt φ z₀ dMinus u + b * concaveExt φ z₀ dMinus v ≤
            a * (φ z₀ + (u - z₀) * dMinus) + b * (φ z₀ + (v - z₀) * dMinus) := by
          rw [hv_eq]
          nlinarith
        rw [hlin, hab] at hsum
        linarith
      · have hwlt : w < z₀ := lt_of_not_ge hwge
        rcases eq_or_lt_of_le hwu with huw | huw
        · have hb0 : b = 0 := by
            have huv_lt : u < v := hult.trans hvgt
            rw [hw_def] at huw
            have hmul0 : b * (v - u) = 0 := by
              have h1 : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
              linarith
            exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt (sub_pos.mpr huv_lt))
          have ha1 : a = 1 := by linarith
          subst hb0; subst ha1
          simp [w]
        · rw [concaveExt_of_le φ z₀ dMinus (le_of_lt hult),
            concaveExt_of_ge φ z₀ dMinus (le_of_lt hvgt),
            concaveExt_of_le φ z₀ dMinus (le_of_lt hwlt)]
          have huI : u ∈ Set.Icc e z₀ := ⟨hu.1, le_of_lt hult⟩
          have hwI : w ∈ Set.Icc e z₀ := ⟨hu.1.trans hwu, le_of_lt hwlt⟩
          have hzI : z₀ ∈ Set.Icc e z₀ := ⟨hu.1.trans (le_of_lt hult), le_rfl⟩
          set s := (φ z₀ - φ w) / (z₀ - w)
          have hpos_zw : 0 < z₀ - w := sub_pos.mpr hwlt
          have hd_le_s : dMinus ≤ s := by
            simpa [s, slope_def_field] using
              hconc.le_slope_of_hasDerivWithinAt_Iio hwI hzI hwlt hderiv
          have hv_bound : φ z₀ + (v - z₀) * dMinus ≤ φ w + (v - w) * s := by
            have h1 : (v - z₀) * dMinus ≤ (v - z₀) * s :=
              mul_le_mul_of_nonneg_left hd_le_s (sub_nonneg.mpr (le_of_lt hvgt))
            have h2 : φ z₀ = φ w + (z₀ - w) * s := by
              have hne : z₀ - w ≠ 0 := ne_of_gt hpos_zw
              simp only [s]
              field_simp [hne]
              ring
            linarith
          have hu_bound : φ u ≤ φ w + (u - w) * s := by
            have hneg := hconc.neg.secant_mono_aux1 huI hzI huw hwlt
            simp only [Pi.neg_apply] at hneg
            have hs_eq : (z₀ - w) * s = φ z₀ - φ w := mul_div_cancel₀ _ (ne_of_gt hpos_zw)
            have hmul : (z₀ - w) * (φ u - φ w) ≤ (z₀ - w) * ((u - w) * s) := by
              have htmp : (z₀ - w) * ((u - w) * s) = (u - w) * ((z₀ - w) * s) := by ring
              rw [htmp, hs_eq]
              nlinarith
            have hsub : φ u - φ w ≤ (u - w) * s := le_of_mul_le_mul_left hmul hpos_zw
            linarith
          have hcomb : a * φ u + b * (φ z₀ + (v - z₀) * dMinus) ≤
              a * (φ w + (u - w) * s) + b * (φ w + (v - w) * s) := by
            nlinarith
          have hlin : a * (φ w + (u - w) * s) + b * (φ w + (v - w) * s) =
              (a + b) * φ w + (a * u + b * v - (a + b) * w) * s := by ring
          rw [hlin, hab] at hcomb
          have hzero : a * u + b * v - 1 * w = 0 := by simp [w]
          rw [hzero] at hcomb
          linarith

/-- Global concavity of the concave tangent extension `φ^∩` (`eq:fundef1`) on `[e, K]`. -/
theorem concaveOn_concaveExt {φ : ℝ → ℝ} {e z₀ K dMinus : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e z₀) φ)
    (hderiv : HasDerivWithinAt φ dMinus (Set.Iio z₀) z₀) :
    ConcaveOn ℝ (Set.Icc e K) (concaveExt φ z₀ dMinus) := by
  refine ⟨convex_Icc e K, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total u v with huv | hvu
  · exact concaveExt_comb_ordered hconc hderiv hu hv huv ha hb hab
  · have h := concaveExt_comb_ordered hconc hderiv hv hu hvu hb ha (by linarith)
    rw [show b * v + a * u = a * u + b * v by ring] at h
    linarith

/-- Negation duality relating `convexExt` and `concaveExt`:
`- convexExt φ z₀ dPlus z = concaveExt (fun t ↦ -φ (-t)) (-z₀) dPlus (-z)`. -/
lemma neg_convexExt (φ : ℝ → ℝ) (z₀ dPlus z : ℝ) :
    -convexExt φ z₀ dPlus z = concaveExt (fun t ↦ -φ (-t)) (-z₀) dPlus (-z) := by
  rw [convexExt_def, concaveExt_def]
  by_cases hlt : z < z₀
  · have h1 : z ≤ z₀ := le_of_lt hlt
    have h2 : ¬ (-z ≤ -z₀) := by linarith
    simp [h1, h2]
    ring
  · by_cases heq : z = z₀
    · subst heq
      simp
    · have hgt : z₀ < z := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have h1 : ¬ (z ≤ z₀) := by linarith
      have h2 : -z ≤ -z₀ := by linarith
      simp [h1, h2]

/-- Global convexity of the convex tangent extension `φ^∪` (`eq:fundef2`) on `[e, K]`. -/
theorem convexOn_convexExt {φ : ℝ → ℝ} {e z₀ K dPlus : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc z₀ K) φ)
    (hderiv : HasDerivWithinAt φ dPlus (Set.Ioi z₀) z₀) :
    ConvexOn ℝ (Set.Icc e K) (convexExt φ z₀ dPlus) := by
  set ψ : ℝ → ℝ := fun t ↦ -φ (-t)
  have hconc_ψ : ConcaveOn ℝ (Set.Icc (-K) (-z₀)) ψ := by
    refine ⟨convex_Icc (-K) (-z₀), fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hu' : -u ∈ Set.Icc z₀ K := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hv' : -v ∈ Set.Icc z₀ K := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have h := hconv.2 hu' hv' ha hb hab
    simp only [ψ, smul_eq_mul] at h ⊢
    have heq : -(a * u + b * v) = a * -u + b * -v := by ring
    rw [heq]
    linarith
  have hderiv_ψ : HasDerivWithinAt ψ dPlus (Set.Iio (-z₀)) (-z₀) := by
    have hneg_map : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Set.Iio (-z₀)) (-z₀) :=
      (hasDerivAt_neg (-z₀)).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun t : ℝ ↦ -t) (Set.Iio (-z₀)) (Set.Ioi z₀) := by
      intro t ht
      simp only [Set.mem_Iio, Set.mem_Ioi] at ht ⊢
      linarith
    have hderiv' : HasDerivWithinAt φ dPlus (Set.Ioi z₀) (-(-z₀)) := by
      simpa using hderiv
    have hcomp : HasDerivWithinAt (fun t ↦ φ (-t)) (dPlus * (-1)) (Set.Iio (-z₀)) (-z₀) :=
      HasDerivWithinAt.comp (-z₀) hderiv' hneg_map hmaps
    have hneg : HasDerivWithinAt ψ (-(dPlus * (-1))) (Set.Iio (-z₀)) (-z₀) := hcomp.fun_neg
    have hd : -(dPlus * (-1)) = dPlus := by ring
    rw [hd] at hneg
    exact hneg
  have hconc_ext := concaveOn_concaveExt (K := -e) hconc_ψ hderiv_ψ
  refine ⟨convex_Icc e K, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hu' : -u ∈ Set.Icc (-K) (-e) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hv' : -v ∈ Set.Icc (-K) (-e) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h := hconc_ext.2 hu' hv' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hwu : concaveExt ψ (-z₀) dPlus (-u) = -convexExt φ z₀ dPlus u :=
    (neg_convexExt φ z₀ dPlus u).symm
  have hwv : concaveExt ψ (-z₀) dPlus (-v) = -convexExt φ z₀ dPlus v :=
    (neg_convexExt φ z₀ dPlus v).symm
  have hww : concaveExt ψ (-z₀) dPlus (a * -u + b * -v) =
      -convexExt φ z₀ dPlus (a * u + b * v) := by
    have heq : a * -u + b * -v = -(a * u + b * v) := by ring
    rw [heq]
    exact (neg_convexExt φ z₀ dPlus (a * u + b * v)).symm
  rw [hwu, hwv, hww] at h
  linarith

/-- Monotonicity of `concaveExt` on `[e, K]` when `φ` is nondecreasing on `[e, z₀]` and
`0 ≤ dMinus`. -/
theorem monotoneOn_concaveExt {φ : ℝ → ℝ} {e z₀ K dMinus : ℝ}
    (hmono : MonotoneOn φ (Set.Icc e z₀)) (hd : 0 ≤ dMinus) :
    MonotoneOn (concaveExt φ z₀ dMinus) (Set.Icc e K) := by
  intro u hu v hv huv
  by_cases hvle : v ≤ z₀
  · have hule : u ≤ z₀ := huv.trans hvle
    rw [concaveExt_of_le φ z₀ dMinus hule, concaveExt_of_le φ z₀ dMinus hvle]
    exact hmono ⟨hu.1, hule⟩ ⟨hv.1, hvle⟩ huv
  · by_cases huge : z₀ ≤ u
    · have hvge : z₀ ≤ v := huge.trans huv
      rw [concaveExt_of_ge φ z₀ dMinus huge, concaveExt_of_ge φ z₀ dMinus hvge]
      nlinarith
    · have hule : u ≤ z₀ := le_of_not_ge huge
      have hvge : z₀ ≤ v := le_of_not_ge hvle
      rw [concaveExt_of_le φ z₀ dMinus hule, concaveExt_of_ge φ z₀ dMinus hvge]
      have h1 : φ u ≤ φ z₀ := hmono ⟨hu.1, hule⟩ ⟨hu.1.trans hule, le_rfl⟩ hule
      nlinarith

/-- Monotonicity of `convexExt` on `[e, K]` when `φ` is nondecreasing on `[z₀, K]` and
`0 ≤ dPlus`. -/
theorem monotoneOn_convexExt {φ : ℝ → ℝ} {e z₀ K dPlus : ℝ}
    (hmono : MonotoneOn φ (Set.Icc z₀ K)) (hd : 0 ≤ dPlus) :
    MonotoneOn (convexExt φ z₀ dPlus) (Set.Icc e K) := by
  intro u hu v hv huv
  by_cases hvle : v ≤ z₀
  · have hule : u ≤ z₀ := huv.trans hvle
    rw [convexExt_of_le φ z₀ dPlus hule, convexExt_of_le φ z₀ dPlus hvle]
    nlinarith
  · by_cases huge : z₀ ≤ u
    · have hvge : z₀ ≤ v := huge.trans huv
      rw [convexExt_of_ge φ z₀ dPlus huge, convexExt_of_ge φ z₀ dPlus hvge]
      exact hmono ⟨huge, hu.2⟩ ⟨hvge, hv.2⟩ huv
    · have hule : u ≤ z₀ := le_of_not_ge huge
      have hvge : z₀ ≤ v := le_of_not_ge hvle
      rw [convexExt_of_le φ z₀ dPlus hule, convexExt_of_ge φ z₀ dPlus hvge]
      have h2 : φ z₀ ≤ φ v := hmono ⟨le_rfl, hvge.trans hv.2⟩ ⟨hvge, hv.2⟩ hvge
      nlinarith

/-- Continuity of `concaveExt` on `[e, K]` when `φ` is continuous on `[e, z₀]`. -/
theorem continuousOn_concaveExt {φ : ℝ → ℝ} {e z₀ K dMinus : ℝ}
    (hcont : ContinuousOn φ (Set.Icc e z₀)) :
    ContinuousOn (concaveExt φ z₀ dMinus) (Set.Icc e K) := by
  have hsub : Set.Icc e K ∩ Set.Iic z₀ ⊆ Set.Icc e z₀ := fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  have h1 : ContinuousOn (concaveExt φ z₀ dMinus) (Set.Icc e K ∩ Set.Iic z₀) := by
    refine (hcont.mono hsub).congr ?_
    intro z hz
    exact concaveExt_of_le φ z₀ dMinus hz.2
  have h2 : ContinuousOn (concaveExt φ z₀ dMinus) (Set.Icc e K ∩ Set.Ici z₀) := by
    have hlin : Continuous (fun z : ℝ ↦ φ z₀ + (z - z₀) * dMinus) := by fun_prop
    refine hlin.continuousOn.congr ?_
    intro z hz
    exact concaveExt_of_ge φ z₀ dMinus hz.2
  have hunion : Set.Icc e K = (Set.Icc e K ∩ Set.Iic z₀) ∪ (Set.Icc e K ∩ Set.Ici z₀) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun hz ↦ (le_total z z₀).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  rw [hunion]
  exact h1.union_of_isClosed h2 (isClosed_Icc.inter isClosed_Iic) (isClosed_Icc.inter isClosed_Ici)

/-- Continuity of `convexExt` on `[e, K]` when `φ` is continuous on `[z₀, K]`. -/
theorem continuousOn_convexExt {φ : ℝ → ℝ} {e z₀ K dPlus : ℝ}
    (hcont : ContinuousOn φ (Set.Icc z₀ K)) :
    ContinuousOn (convexExt φ z₀ dPlus) (Set.Icc e K) := by
  have hsub : Set.Icc e K ∩ Set.Ici z₀ ⊆ Set.Icc z₀ K := fun _ hz ↦ ⟨hz.2, hz.1.2⟩
  have h1 : ContinuousOn (convexExt φ z₀ dPlus) (Set.Icc e K ∩ Set.Iic z₀) := by
    have hlin : Continuous (fun z : ℝ ↦ φ z₀ + (z - z₀) * dPlus) := by fun_prop
    refine hlin.continuousOn.congr ?_
    intro z hz
    exact convexExt_of_le φ z₀ dPlus hz.2
  have h2 : ContinuousOn (convexExt φ z₀ dPlus) (Set.Icc e K ∩ Set.Ici z₀) := by
    refine (hcont.mono hsub).congr ?_
    intro z hz
    exact convexExt_of_ge φ z₀ dPlus hz.2
  have hunion : Set.Icc e K = (Set.Icc e K ∩ Set.Iic z₀) ∪ (Set.Icc e K ∩ Set.Ici z₀) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun hz ↦ (le_total z z₀).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  rw [hunion]
  exact h1.union_of_isClosed h2 (isClosed_Icc.inter isClosed_Iic) (isClosed_Icc.inter isClosed_Ici)

/-! #### Dot-notation API on `IsInverseSShaped` -/

lemma IsInverseSShaped.e_le_K {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) : e ≤ K :=
  h.e_le_z₀.trans h.z₀_le_K

lemma IsInverseSShaped.concaveOn_concaveExt {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) :
    ConcaveOn ℝ (Set.Icc e K) (concaveExt φ z₀ dMinus) :=
  Papers.arxiv_2307_13781.concaveOn_concaveExt
    h.strictConcaveOn_left.concaveOn h.hasDerivWithinAt_left

lemma IsInverseSShaped.convexOn_convexExt {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) :
    ConvexOn ℝ (Set.Icc e K) (convexExt φ z₀ dPlus) :=
  Papers.arxiv_2307_13781.convexOn_convexExt
    h.strictConvexOn_right.convexOn h.hasDerivWithinAt_right

lemma IsInverseSShaped.monotoneOn_concaveExt {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) :
    MonotoneOn (concaveExt φ z₀ dMinus) (Set.Icc e K) :=
  Papers.arxiv_2307_13781.monotoneOn_concaveExt
    (h.monotoneOn.mono (Set.Icc_subset_Icc_right h.z₀_le_K)) h.dMinus_nonneg

lemma IsInverseSShaped.monotoneOn_convexExt {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) :
    MonotoneOn (convexExt φ z₀ dPlus) (Set.Icc e K) :=
  Papers.arxiv_2307_13781.monotoneOn_convexExt
    (h.monotoneOn.mono (Set.Icc_subset_Icc_left h.e_le_z₀)) h.dPlus_nonneg

lemma IsInverseSShaped.continuousOn_concaveExt {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) :
    ContinuousOn (concaveExt φ z₀ dMinus) (Set.Icc e K) :=
  Papers.arxiv_2307_13781.continuousOn_concaveExt
    (h.continuousOn.mono (Set.Icc_subset_Icc_right h.z₀_le_K))

lemma IsInverseSShaped.continuousOn_convexExt {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) :
    ContinuousOn (convexExt φ z₀ dPlus) (Set.Icc e K) :=
  Papers.arxiv_2307_13781.continuousOn_convexExt
    (h.continuousOn.mono (Set.Icc_subset_Icc_left h.e_le_z₀))

/-- Maximum attainment of `φ^∩` at the upper bound `K` on `[e, K]`. -/
theorem IsInverseSShaped.concaveExt_le_right {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) {z : ℝ} (hz : z ∈ Set.Icc e K) :
    concaveExt φ z₀ dMinus z ≤ concaveExt φ z₀ dMinus K :=
  h.monotoneOn_concaveExt hz ⟨h.e_le_K, le_rfl⟩ hz.2

/-- Maximum attainment of `φ^∪` at the upper bound `K` on `[e, K]`. -/
theorem IsInverseSShaped.convexExt_le_right {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) {z : ℝ} (hz : z ∈ Set.Icc e K) :
    convexExt φ z₀ dPlus z ≤ convexExt φ z₀ dPlus K :=
  h.monotoneOn_convexExt hz ⟨h.e_le_K, le_rfl⟩ hz.2

/-- Nonnegativity of `φ^∩` on `[e, K]`. -/
theorem IsInverseSShaped.concaveExt_nonneg {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) {z : ℝ} (hz : z ∈ Set.Icc e K) :
    0 ≤ concaveExt φ z₀ dMinus z := by
  have he : 0 ≤ concaveExt φ z₀ dMinus e := by
    rw [concaveExt_of_le φ z₀ dMinus h.e_le_z₀]
    exact h.nonnegOn e ⟨le_rfl, h.e_le_K⟩
  exact he.trans (h.monotoneOn_concaveExt ⟨le_rfl, h.e_le_K⟩ hz hz.1)

/-- Nonnegativity of `φ^∪` on the convex half `[z₀, K]`. -/
theorem IsInverseSShaped.convexExt_nonneg_of_ge {φ : ℝ → ℝ} {e z₀ K dMinus dPlus : ℝ}
    (h : IsInverseSShaped φ e z₀ K dMinus dPlus) {z : ℝ} (hz : z ∈ Set.Icc z₀ K) :
    0 ≤ convexExt φ z₀ dPlus z := by
  rw [convexExt_of_ge φ z₀ dPlus hz.1]
  exact h.nonnegOn z ⟨h.e_le_z₀.trans hz.1, hz.2⟩

end InverseSShaped

/-! ### 2. Original non-convex mixed-integer problem (`eq:origObj`–`eq:origConst5`) -/

section OriginalProblem

/-- Cast an integer decision vector `y : ιN → ℤ` into `ιN → ℝ`. -/
def intVecCast {ιN : Type*} (y : ιN → ℤ) : ιN → ℝ :=
  fun i ↦ (y i : ℝ)

lemma intVecCast_def {ιN : Type*} (y : ιN → ℤ) :
    intVecCast y = fun i ↦ (y i : ℝ) := by rfl

@[simp]
lemma intVecCast_apply {ιN : Type*} (y : ιN → ℤ) (i : ιN) :
    intVecCast y i = (y i : ℝ) := by rfl

/-- An optimization problem with inverse S-shaped objective terms (`eq:origObj`–`eq:origConst5`)
and their tangent-extension parameters (`eq:fundef1`–`eq:fundef2`). -/
structure InverseSProblem (ιI ιJ ιM ιN : Type*) where
  /-- Convex continuous-integer objective component `f(x, y)`. -/
  f : Matrix ιI ιJ ℝ × (ιN → ℝ) → ℝ
  /-- Convex inequality constraints `g_m(x, y, z) ≤ 0`. -/
  g : ιM → Matrix ιI ιJ ℝ × (ιN → ℝ) × (ιJ → ℝ) → ℝ
  /-- Inverse S-shaped separable objective terms `φ_j(z_j)`. -/
  φ : ιJ → ℝ → ℝ
  /-- Lower bounds `e_j` on `z_j`. -/
  e : ιJ → ℝ
  /-- Deflection (economic) points `z_j^0`. -/
  z₀ : ιJ → ℝ
  /-- Upper bounds `K_j` on `z_j`. -/
  K : ιJ → ℝ
  /-- Left-hand derivatives `φ'_{j-}(z_j^0)`. -/
  dMinus : ιJ → ℝ
  /-- Right-hand derivatives `φ'_{j+}(z_j^0)`. -/
  dPlus : ιJ → ℝ

variable {ιI ιJ ιM ιN : Type*}

/-- Componentwise concave tangent extension `φ_j^∩` (`eq:fundef1`) of an `InverseSProblem`. -/
noncomputable def InverseSProblem.phiCap (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ) (z : ℝ) : ℝ :=
  concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) z

/-- Componentwise convex tangent extension `φ_j^∪` (`eq:fundef2`) of an `InverseSProblem`. -/
noncomputable def InverseSProblem.phiCup (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ) (z : ℝ) : ℝ :=
  convexExt (P.φ j) (P.z₀ j) (P.dPlus j) z

lemma InverseSProblem.phiCap_def (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ) (z : ℝ) :
    P.phiCap j z = concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) z := by rfl

lemma InverseSProblem.phiCup_def (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ) (z : ℝ) :
    P.phiCup j z = convexExt (P.φ j) (P.z₀ j) (P.dPlus j) z := by rfl

/-- Tight Big-$M$ constant `M_j^0 = φ_j^∩(K_j)` evaluated at the upper bound `K_j`. -/
noncomputable def InverseSProblem.bigM0 (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ) : ℝ :=
  P.phiCap j (P.K j)

/-- Tight Big-$M$ constant `M_j^1 = φ_j^∪(K_j)` evaluated at the upper bound `K_j`. -/
noncomputable def InverseSProblem.bigM1 (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ) : ℝ :=
  P.phiCup j (P.K j)

lemma InverseSProblem.bigM0_def (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ) :
    P.bigM0 j = P.phiCap j (P.K j) := by rfl

lemma InverseSProblem.bigM1_def (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ) :
    P.bigM1 j = P.phiCup j (P.K j) := by rfl

/-- Feasible set of the original non-convex problem (`eq:origConst`–`eq:origConst5`). -/
def InverseSProblem.origFeasible (P : InverseSProblem ιI ιJ ιM ιN) :
    Set (Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) :=
  {p | (∀ m, P.g m (p.1, intVecCast p.2.1, p.2.2) ≤ 0) ∧
    (∀ j, p.2.2 j ∈ Set.Icc (P.e j) (P.K j))}

lemma InverseSProblem.origFeasible_def (P : InverseSProblem ιI ιJ ιM ιN) :
    P.origFeasible = {p | (∀ m, P.g m (p.1, intVecCast p.2.1, p.2.2) ≤ 0) ∧
      (∀ j, p.2.2 j ∈ Set.Icc (P.e j) (P.K j))} := by rfl

@[simp]
lemma InverseSProblem.mem_origFeasible_iff (P : InverseSProblem ιI ιJ ιM ιN)
    {p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)} :
    p ∈ P.origFeasible ↔
      (∀ m, P.g m (p.1, intVecCast p.2.1, p.2.2) ≤ 0) ∧
      (∀ j, p.2.2 j ∈ Set.Icc (P.e j) (P.K j)) := by rfl

/-- Objective function `f(x, y) + ∑_j φ_j(z_j)` (`eq:origObj`). -/
def InverseSProblem.origObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) : ℝ :=
  P.f (p.1, intVecCast p.2.1) + ∑ j : ιJ, P.φ j (p.2.2 j)

lemma InverseSProblem.origObj_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) :
    P.origObj p = P.f (p.1, intVecCast p.2.1) + ∑ j : ιJ, P.φ j (p.2.2 j) := by rfl

/-- Global optimality for the original problem (`eq:origObj`–`eq:origConst5`): `p` is feasible and
minimizes `P.origObj` over `P.origFeasible`. -/
def InverseSProblem.IsOrigOptimal [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) : Prop :=
  p ∈ P.origFeasible ∧ IsMinOn P.origObj P.origFeasible p

lemma InverseSProblem.isOrigOptimal_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) :
    P.IsOrigOptimal p = (p ∈ P.origFeasible ∧ IsMinOn P.origObj P.origFeasible p) := by rfl

@[simp]
lemma InverseSProblem.isOrigOptimal_iff [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) :
    P.IsOrigOptimal p ↔
      p ∈ P.origFeasible ∧ ∀ q ∈ P.origFeasible, P.origObj p ≤ P.origObj q := by rfl

end OriginalProblem

end Papers.arxiv_2307_13781

end
