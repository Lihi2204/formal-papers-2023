module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Serry, Sean D. Peterson, Jun
   Liu, "Euler-Bernoulli beams with contact forces: existence, uniqueness, and numerical
   solutions", arXiv:2307.02597, https://arxiv.org/abs/2307.02597v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2307_02597.ContinuousBVP
public import Papers.arxiv_2307_02597.DiscreteSpectrum

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth-Order Finite-Difference Truncation Stencils and Remainder Bounds

This module formalizes the fourth-order finite-difference local truncation error stencils for the
Euler-Bernoulli beam boundary value problem on `[a, b]`, their fourth-order Taylor expansions with
integral remainders, their exact fifth-derivative integral representations under absolute continuity
or Lipschitz regularity of `w^{(4)}`, and their uniform `O(h^5)` coordinatewise and `O(h^{4.5})`
Euclidean-norm bounds on the uniform spatial mesh under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_02597.leftBoundaryStencilErr`,
  `Papers.arxiv_2307_02597.interiorStencilErr`,
  `Papers.arxiv_2307_02597.rightBoundaryStencilErr`,
  `Papers.arxiv_2307_02597.stencilTruncationVec`,
  `Papers.arxiv_2307_02597.mulVec_beamMatrix_nodalVec_eq`: left-boundary, interior, and
  right-boundary fourth-order finite-difference truncation error stencils, the nodal truncation
  vector in `EuclideanSpace ℝ (Fin N)`, and its algebraic connection to `beamMatrix N`.
* `Papers.arxiv_2307_02597.eq_taylor_four_add_integral_sub`,
  `Papers.arxiv_2307_02597.abs_integral_taylor_four_sub_le`,
  `Papers.arxiv_2307_02597.abs_leftBoundaryStencilErr_le`,
  `Papers.arxiv_2307_02597.abs_interiorStencilErr_le`,
  `Papers.arxiv_2307_02597.abs_rightBoundaryStencilErr_le`,
  `Papers.arxiv_2307_02597.abs_stencilTruncationVec_apply_le`,
  `Papers.arxiv_2307_02597.norm_stencilTruncationVec_le`: fourth-order Taylor expansion with
  `(w^{(4)}(s) - w^{(4)}(c))` integral remainder, sharp `(L / 120) |t - c|^5` Lipschitz remainder
  estimate, uniform `(62 / 15) L h^5` stencil bounds (and sharp `(3 / 5) L h^5` interior bound),
  uniform grid specializations for `2 ≤ N`, and the `O(h^{4.5})` Euclidean norm bound.
* `Papers.arxiv_2307_02597.leftBoundaryStencilErr_eq_integral`,
  `Papers.arxiv_2307_02597.interiorStencilErr_eq_integral`,
  `Papers.arxiv_2307_02597.rightBoundaryStencilErr_eq_integral`: exact fifth-derivative integral
  representations of the boundary and interior finite-difference truncation stencils when `w^{(4)}`
  is Lipschitz (or absolutely continuous) on `[a, b]`.

## Source correspondence

`Main.tex` (`arXiv:2307.02597v1`):
* Section 5: finite-difference
  boundary and interior discretization equations (`leftBoundaryStencilErr`, `interiorStencilErr`,
  `rightBoundaryStencilErr`, `mulVec_beamMatrix_nodalVec_eq`).
* Section 6.1:
  truncation error vector `\mathcal{E}_N` (`stencilTruncationVec`), exact fifth-derivative integral
  formulas (`leftBoundaryStencilErr_eq_integral`, `interiorStencilErr_eq_integral`,
  `rightBoundaryStencilErr_eq_integral`), uniform supremum bound `‖\mathcal{E}_N‖_∞ ≤ C h^5`
  (`abs_stencilTruncationVec_apply_le`), and Euclidean bound `‖\mathcal{E}_N‖_2 ≤ \bar{C} h^{4.5}`
  (`norm_stencilTruncationVec_le`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix NNReal Topology

namespace Papers.arxiv_2307_02597

/-! ### 1. Finite-Difference Stencil Truncation Expressions and Uniform Grid Specialization -/

/-- Left-boundary fourth-order finite-difference truncation error expression at `x_1 = a + h` on
`[a, b]`:
`(5 w(a + h) - 4 w(a + 2h) + w(a + 3h) - 2 w(a)) + w''(a) h^2 - h^4 w^{(4)}(a + h) +`
`(1 / 12) h^4 w^{(4)}(a)`. -/
noncomputable def leftBoundaryStencilErr (a b h : ℝ) (w : ℝ → ℝ) : ℝ :=
  (5 * w (a + h) - 4 * w (a + 2 * h) + w (a + 3 * h) - 2 * w a) +
    iteratedDerivWithin 2 w (Icc a b) a * h ^ 2 -
    h ^ 4 * iteratedDerivWithin 4 w (Icc a b) (a + h) +
    (1 / 12 : ℝ) * h ^ 4 * iteratedDerivWithin 4 w (Icc a b) a

/-- Definitional formula for `leftBoundaryStencilErr`. -/
theorem leftBoundaryStencilErr_def (a b h : ℝ) :
    leftBoundaryStencilErr a b h = fun w ↦
      (5 * w (a + h) - 4 * w (a + 2 * h) + w (a + 3 * h) - 2 * w a) +
        iteratedDerivWithin 2 w (Icc a b) a * h ^ 2 -
        h ^ 4 * iteratedDerivWithin 4 w (Icc a b) (a + h) +
        (1 / 12 : ℝ) * h ^ 4 * iteratedDerivWithin 4 w (Icc a b) a := rfl

/-- Pointwise evaluation formula for `leftBoundaryStencilErr`. -/
@[simp, grind =]
theorem leftBoundaryStencilErr_apply (a b h : ℝ) (w : ℝ → ℝ) :
    leftBoundaryStencilErr a b h w =
      (5 * w (a + h) - 4 * w (a + 2 * h) + w (a + 3 * h) - 2 * w a) +
        iteratedDerivWithin 2 w (Icc a b) a * h ^ 2 -
        h ^ 4 * iteratedDerivWithin 4 w (Icc a b) (a + h) +
        (1 / 12 : ℝ) * h ^ 4 * iteratedDerivWithin 4 w (Icc a b) a := rfl

/-- At zero step size `h = 0`, `leftBoundaryStencilErr` vanishes identically. -/
theorem leftBoundaryStencilErr_zero (a b : ℝ) (w : ℝ → ℝ) :
    leftBoundaryStencilErr a b 0 w = 0 := by
  simp only [leftBoundaryStencilErr_apply, mul_zero, add_zero]; ring

/-- Interior symmetric five-point fourth-order finite-difference truncation error expression at `x`
on `[a, b]`:
`(w(x - 2h) - 4 w(x - h) + 6 w(x) - 4 w(x + h) + w(x + 2h)) - h^4 w^{(4)}(x)`. -/
noncomputable def interiorStencilErr (a b x h : ℝ) (w : ℝ → ℝ) : ℝ :=
  (w (x - 2 * h) - 4 * w (x - h) + 6 * w x - 4 * w (x + h) + w (x + 2 * h)) -
    h ^ 4 * iteratedDerivWithin 4 w (Icc a b) x

/-- Definitional formula for `interiorStencilErr`. -/
theorem interiorStencilErr_def (a b x h : ℝ) :
    interiorStencilErr a b x h = fun w ↦
      (w (x - 2 * h) - 4 * w (x - h) + 6 * w x - 4 * w (x + h) + w (x + 2 * h)) -
        h ^ 4 * iteratedDerivWithin 4 w (Icc a b) x := rfl

/-- Pointwise evaluation formula for `interiorStencilErr`. -/
@[simp, grind =]
theorem interiorStencilErr_apply (a b x h : ℝ) (w : ℝ → ℝ) :
    interiorStencilErr a b x h w =
      (w (x - 2 * h) - 4 * w (x - h) + 6 * w x - 4 * w (x + h) + w (x + 2 * h)) -
        h ^ 4 * iteratedDerivWithin 4 w (Icc a b) x := rfl

/-- At zero step size `h = 0`, `interiorStencilErr` vanishes identically. -/
theorem interiorStencilErr_zero (a b x : ℝ) (w : ℝ → ℝ) :
    interiorStencilErr a b x 0 w = 0 := by
  simp only [interiorStencilErr_apply, mul_zero, sub_zero, add_zero]; ring

/-- Right-boundary fourth-order finite-difference truncation error expression at `x_N = b - h` on
`[a, b]`:
`(w(b - 3h) - 4 w(b - 2h) + 5 w(b - h) - 2 w(b)) + w''(b) h^2 - h^4 w^{(4)}(b - h) +`
`(1 / 12) h^4 w^{(4)}(b)`. -/
noncomputable def rightBoundaryStencilErr (a b h : ℝ) (w : ℝ → ℝ) : ℝ :=
  (w (b - 3 * h) - 4 * w (b - 2 * h) + 5 * w (b - h) - 2 * w b) +
    iteratedDerivWithin 2 w (Icc a b) b * h ^ 2 -
    h ^ 4 * iteratedDerivWithin 4 w (Icc a b) (b - h) +
    (1 / 12 : ℝ) * h ^ 4 * iteratedDerivWithin 4 w (Icc a b) b

/-- Definitional formula for `rightBoundaryStencilErr`. -/
theorem rightBoundaryStencilErr_def (a b h : ℝ) :
    rightBoundaryStencilErr a b h = fun w ↦
      (w (b - 3 * h) - 4 * w (b - 2 * h) + 5 * w (b - h) - 2 * w b) +
        iteratedDerivWithin 2 w (Icc a b) b * h ^ 2 -
        h ^ 4 * iteratedDerivWithin 4 w (Icc a b) (b - h) +
        (1 / 12 : ℝ) * h ^ 4 * iteratedDerivWithin 4 w (Icc a b) b := rfl

/-- Pointwise evaluation formula for `rightBoundaryStencilErr`. -/
@[simp, grind =]
theorem rightBoundaryStencilErr_apply (a b h : ℝ) (w : ℝ → ℝ) :
    rightBoundaryStencilErr a b h w =
      (w (b - 3 * h) - 4 * w (b - 2 * h) + 5 * w (b - h) - 2 * w b) +
        iteratedDerivWithin 2 w (Icc a b) b * h ^ 2 -
        h ^ 4 * iteratedDerivWithin 4 w (Icc a b) (b - h) +
        (1 / 12 : ℝ) * h ^ 4 * iteratedDerivWithin 4 w (Icc a b) b := rfl

/-- At zero step size `h = 0`, `rightBoundaryStencilErr` vanishes identically. -/
theorem rightBoundaryStencilErr_zero (a b : ℝ) (w : ℝ → ℝ) :
    rightBoundaryStencilErr a b 0 w = 0 := by
  simp only [rightBoundaryStencilErr_apply, mul_zero, sub_zero]; ring

/-- Congruence of `leftBoundaryStencilErr` under equality on `[a, b]`. -/
theorem leftBoundaryStencilErr_congr_eqOn {a b h : ℝ} {w₁ w₂ : ℝ → ℝ}
    (hh : 0 ≤ h) (hbh : a + 3 * h ≤ b) (hEq : EqOn w₁ w₂ (Icc a b)) :
    leftBoundaryStencilErr a b h w₁ = leftBoundaryStencilErr a b h w₂ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have ha1 : a + h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha2 : a + 2 * h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha3 : a + 3 * h ∈ Icc a b := ⟨by linarith, hbh⟩
  simp only [leftBoundaryStencilErr_apply, hEq ha, hEq ha1, hEq ha2, hEq ha3,
    iteratedDerivWithin_congr hEq ha, iteratedDerivWithin_congr hEq ha1]

/-- Congruence of `interiorStencilErr` under equality on `[a, b]`. -/
theorem interiorStencilErr_congr_eqOn {a b x h : ℝ} {w₁ w₂ : ℝ → ℝ}
    (hh : 0 ≤ h) (hax : a ≤ x - 2 * h) (hxb : x + 2 * h ≤ b) (hEq : EqOn w₁ w₂ (Icc a b)) :
    interiorStencilErr a b x h w₁ = interiorStencilErr a b x h w₂ := by
  have hx0 : x ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hxm1 : x - h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hxm2 : x - 2 * h ∈ Icc a b := ⟨hax, by linarith⟩
  have hxp1 : x + h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hxp2 : x + 2 * h ∈ Icc a b := ⟨by linarith, hxb⟩
  simp only [interiorStencilErr_apply, hEq hxm2, hEq hxm1, hEq hx0, hEq hxp1, hEq hxp2,
    iteratedDerivWithin_congr hEq hx0]

/-- Congruence of `rightBoundaryStencilErr` under equality on `[a, b]`. -/
theorem rightBoundaryStencilErr_congr_eqOn {a b h : ℝ} {w₁ w₂ : ℝ → ℝ}
    (hh : 0 ≤ h) (habh : a ≤ b - 3 * h) (hEq : EqOn w₁ w₂ (Icc a b)) :
    rightBoundaryStencilErr a b h w₁ = rightBoundaryStencilErr a b h w₂ := by
  have hb : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hb1 : b - h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hb2 : b - 2 * h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hb3 : b - 3 * h ∈ Icc a b := ⟨habh, by linarith⟩
  simp only [rightBoundaryStencilErr_apply, hEq hb3, hEq hb2, hEq hb1, hEq hb,
    iteratedDerivWithin_congr hEq hb, iteratedDerivWithin_congr hEq hb1]

/-- For a classical beam BVP solution `w`, `leftBoundaryStencilErr` rewrites the boundary data and
fourth derivatives in terms of `α₁`, `β₁`, `f(a, α₁)`, and `f(a + h, w(a + h))`. -/
theorem leftBoundaryStencilErr_of_isBeamBVPSol {a b α₁ α₂ β₁ β₂ h : ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℝ → ℝ} (hh : 0 ≤ h) (hbh : a + h ≤ b)
    (hw : IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w) :
    leftBoundaryStencilErr a b h w =
      (5 * w (a + h) - 4 * w (a + 2 * h) + w (a + 3 * h) - 2 * α₁) + β₁ * h ^ 2 -
        h ^ 4 * f (a + h) (w (a + h)) + (1 / 12 : ℝ) * h ^ 4 * f a α₁ := by
  rcases (isBeamBVPSol_iff _ _ _ _ _ _ _ _).mp hw with ⟨_, hwa, _, hw2a, _, hw4⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have ha1 : a + h ∈ Icc a b := ⟨by linarith, hbh⟩
  rw [leftBoundaryStencilErr_apply, hw4 ha1, hw4 ha]; dsimp only; rw [hwa, hw2a]

/-- For a classical beam BVP solution `w`, `interiorStencilErr` rewrites `w^{(4)}(x)` as
`f(x, w(x))` at any `x ∈ [a, b]`. -/
theorem interiorStencilErr_of_isBeamBVPSol {a b α₁ α₂ β₁ β₂ x h : ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℝ → ℝ} (hx : x ∈ Icc a b) (hw : IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w) :
    interiorStencilErr a b x h w =
      (w (x - 2 * h) - 4 * w (x - h) + 6 * w x - 4 * w (x + h) + w (x + 2 * h)) -
        h ^ 4 * f x (w x) := by
  rcases (isBeamBVPSol_iff _ _ _ _ _ _ _ _).mp hw with ⟨_, _, _, _, _, hw4⟩
  rw [interiorStencilErr_apply, hw4 hx]

/-- For a classical beam BVP solution `w`, `rightBoundaryStencilErr` rewrites the boundary data and
fourth derivatives in terms of `α₂`, `β₂`, `f(b, α₂)`, and `f(b - h, w(b - h))`. -/
theorem rightBoundaryStencilErr_of_isBeamBVPSol {a b α₁ α₂ β₁ β₂ h : ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℝ → ℝ} (hh : 0 ≤ h) (habh : a ≤ b - h)
    (hw : IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w) :
    rightBoundaryStencilErr a b h w =
      (w (b - 3 * h) - 4 * w (b - 2 * h) + 5 * w (b - h) - 2 * α₂) + β₂ * h ^ 2 -
        h ^ 4 * f (b - h) (w (b - h)) + (1 / 12 : ℝ) * h ^ 4 * f b α₂ := by
  rcases (isBeamBVPSol_iff _ _ _ _ _ _ _ _).mp hw with ⟨_, _, hwb, _, hw2b, hw4⟩
  have hb : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hb1 : b - h ∈ Icc a b := ⟨habh, by linarith⟩
  rw [rightBoundaryStencilErr_apply, hw4 hb1, hw4 hb]; dsimp only; rw [hwb, hw2b]

/-- When `2 ≤ N` and `a ≤ b`, `a + 3 * meshStep a b N ≤ b`. -/
theorem add_three_mul_meshStep_le {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N) :
    a + 3 * meshStep a b N ≤ b := by
  have h3 := monotone_gridNode hab N (show 3 ≤ N + 1 by omega)
  rwa [gridNode_succ_last, gridNode_def, Nat.cast_ofNat] at h3

/-- When `2 ≤ N` and `a ≤ b`, `a ≤ b - 3 * meshStep a b N`. -/
theorem le_sub_three_mul_meshStep {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N) :
    a ≤ b - 3 * meshStep a b N := by
  linarith [add_three_mul_meshStep_le hab hN]

/-- For any interior index `i : Fin N` with `0 < i.1` and `a ≤ b`,
`a ≤ interiorNode a b N i - 2 * meshStep a b N`. -/
theorem le_interiorNode_sub_two_mul_meshStep {a b : ℝ} (hab : a ≤ b) {N : ℕ} {i : Fin N}
    (hi : 0 < i.1) :
    a ≤ interiorNode a b N i - 2 * meshStep a b N := by
  have hh : 0 ≤ meshStep a b N := meshStep_nonneg hab N
  have hi1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi
  rw [interiorNode_def, gridNode_def, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- For any interior index `i : Fin N` with `i.1 + 1 < N` and `a ≤ b`,
`interiorNode a b N i + 2 * meshStep a b N ≤ b`. -/
theorem interiorNode_add_two_mul_meshStep_le {a b : ℝ} (hab : a ≤ b) {N : ℕ} {i : Fin N}
    (hi : i.1 + 1 < N) :
    interiorNode a b N i + 2 * meshStep a b N ≤ b := by
  have hh : 0 ≤ meshStep a b N := meshStep_nonneg hab N
  have hiN : (i.1 : ℝ) + 3 ≤ (N : ℝ) + 1 := by exact_mod_cast (show i.1 + 3 ≤ N + 1 by omega)
  have hlen : ((N : ℝ) + 1) * meshStep a b N = b - a := mul_meshStep_eq_sub a b N
  rw [interiorNode_def, gridNode_def, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- First interior node identity `x_1 = a + h` when `i.1 = 0`. -/
theorem interiorNode_eq_add_meshStep {a b : ℝ} {N : ℕ} {i : Fin N} (hi : i.1 = 0) :
    interiorNode a b N i = a + meshStep a b N := by
  rw [interiorNode_def, hi, zero_add, gridNode_def, Nat.cast_one, one_mul]

/-- Last interior node identity `x_N = b - h` when `i.1 + 1 = N`. -/
theorem interiorNode_eq_sub_meshStep {a b : ℝ} {N : ℕ} {i : Fin N} (hi : i.1 + 1 = N) :
    interiorNode a b N i = b - meshStep a b N := by
  have hlen : ((N : ℝ) + 1) * meshStep a b N = b - a := mul_meshStep_eq_sub a b N
  have hiR : (i.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hi
  rw [interiorNode_def, gridNode_def, Nat.cast_add, Nat.cast_one, hiR]
  linarith

/-- Nodal finite-difference truncation error vector `ℰ_N ∈ EuclideanSpace ℝ (Fin N)` assembling
`leftBoundaryStencilErr` at `i = 0`, `interiorStencilErr` at `0 < i < N - 1`, and
`rightBoundaryStencilErr` at `i = N - 1`. -/
noncomputable def stencilTruncationVec (a b : ℝ) (N : ℕ) (w : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    if i.1 = 0 then leftBoundaryStencilErr a b (meshStep a b N) w
    else if i.1 + 1 = N then rightBoundaryStencilErr a b (meshStep a b N) w
    else interiorStencilErr a b (interiorNode a b N i) (meshStep a b N) w

/-- Definitional formula for `stencilTruncationVec`. -/
theorem stencilTruncationVec_def (a b : ℝ) (N : ℕ) (w : ℝ → ℝ) :
    stencilTruncationVec a b N w =
      WithLp.toLp 2 fun i : Fin N ↦
        if i.1 = 0 then leftBoundaryStencilErr a b (meshStep a b N) w
        else if i.1 + 1 = N then rightBoundaryStencilErr a b (meshStep a b N) w
        else interiorStencilErr a b (interiorNode a b N i) (meshStep a b N) w := rfl

/-- Coordinate evaluation of `stencilTruncationVec`. -/
@[simp, grind =]
theorem stencilTruncationVec_apply (a b : ℝ) (N : ℕ) (w : ℝ → ℝ) (i : Fin N) :
    (stencilTruncationVec a b N w).ofLp i =
      if i.1 = 0 then leftBoundaryStencilErr a b (meshStep a b N) w
      else if i.1 + 1 = N then rightBoundaryStencilErr a b (meshStep a b N) w
      else interiorStencilErr a b (interiorNode a b N i) (meshStep a b N) w := rfl

/-- First coordinate (`i.1 = 0`) of `stencilTruncationVec`. -/
theorem stencilTruncationVec_apply_zero (a b : ℝ) {N : ℕ} (w : ℝ → ℝ) {i : Fin N}
    (hi : i.1 = 0) :
    (stencilTruncationVec a b N w).ofLp i = leftBoundaryStencilErr a b (meshStep a b N) w := by
  simp [stencilTruncationVec_apply, hi]

/-- Last coordinate (`i.1 + 1 = N`) of `stencilTruncationVec` when `2 ≤ N`. -/
theorem stencilTruncationVec_apply_last (a b : ℝ) {N : ℕ} (hN : 2 ≤ N) (w : ℝ → ℝ) {i : Fin N}
    (hi : i.1 + 1 = N) :
    (stencilTruncationVec a b N w).ofLp i = rightBoundaryStencilErr a b (meshStep a b N) w := by
  have hi0 : i.1 ≠ 0 := by omega
  simp [stencilTruncationVec_apply, hi0, hi]

/-- Interior coordinate (`0 < i.1` and `i.1 + 1 < N`) of `stencilTruncationVec`. -/
theorem stencilTruncationVec_apply_interior (a b : ℝ) {N : ℕ} (w : ℝ → ℝ) {i : Fin N}
    (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) :
    (stencilTruncationVec a b N w).ofLp i =
      interiorStencilErr a b (interiorNode a b N i) (meshStep a b N) w := by
  simp [stencilTruncationVec_apply, Nat.ne_of_gt hi0, Nat.ne_of_lt hiN]

private lemma sum_ite_val_eq_of_lt {N m : ℕ} (hm : m < N) (c : ℝ) (g : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 = m then c else 0) * g j) = c * g ⟨m, hm⟩ := by
  let j₀ : Fin N := ⟨m, hm⟩
  have hpt : ∀ j : Fin N, (if j.1 = m then c else 0) * g j =
      if j = j₀ then c * g j₀ else 0 := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simp [j₀]
    · simp [hj, show j.1 ≠ m from fun h ↦ hj (Fin.ext h)]
  simp_rw [hpt]; simp [j₀]

private lemma sum_ite_val_eq_of_ge {N m : ℕ} (hm : N ≤ m) (c : ℝ) (g : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 = m then c else 0) * g j) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ m by have := j.isLt; omega]

/-- Exact algebraic relation between `(beamMatrix N *ᵥ (nodalVec a b N w).ofLp) i` and
`stencilTruncationVec a b N w` for every `2 ≤ N` and `i : Fin N`. -/
theorem mulVec_beamMatrix_nodalVec_eq (a b : ℝ) {N : ℕ} (hN : 2 ≤ N) (w : ℝ → ℝ) (i : Fin N) :
    (beamMatrix N *ᵥ (nodalVec a b N w).ofLp) i =
      (if i.1 = 0 then
          2 * w a - iteratedDerivWithin 2 w (Icc a b) a * meshStep a b N ^ 2 -
            (1 / 12 : ℝ) * meshStep a b N ^ 4 * iteratedDerivWithin 4 w (Icc a b) a
        else 0) -
      (if i.1 = 1 then w a else 0) -
      (if i.1 + 2 = N then w b else 0) +
      (if i.1 + 1 = N then
          2 * w b - iteratedDerivWithin 2 w (Icc a b) b * meshStep a b N ^ 2 -
            (1 / 12 : ℝ) * meshStep a b N ^ 4 * iteratedDerivWithin 4 w (Icc a b) b
        else 0) +
      meshStep a b N ^ 4 * iteratedDerivWithin 4 w (Icc a b) (interiorNode a b N i) +
      (stencilTruncationVec a b N w).ofLp i := by
  have hlen : ((N : ℝ) + 1) * meshStep a b N = b - a := mul_meshStep_eq_sub a b N
  let g := (nodalVec a b N w).ofLp
  have hg : ∀ (m : ℕ) (hm : m < N), g ⟨m, hm⟩ = w (a + ((m : ℝ) + 1) * meshStep a b N) :=
    fun m hm ↦ by simp only [g, nodalVec_apply, interiorNode_def, gridNode_def, Nat.cast_add,
      Nat.cast_one]
  change (∑ j : Fin N, beamMatrix N i j * g j) = _
  by_cases hi0 : i.1 = 0
  · have hentry : ∀ j : Fin N, beamMatrix N i j =
        (if j.1 = 0 then (5 : ℝ) else 0) + (if j.1 = 1 then (-4 : ℝ) else 0) +
          (if j.1 = 2 then (1 : ℝ) else 0) := fun j ↦ by
      rw [beamMatrix_apply_of_two_le hN i j]
      have hj_lt : j.1 < N := j.isLt
      simp only [Fin.ext_iff]; split_ifs <;> norm_num <;> omega
    simp_rw [hentry, add_mul, Finset.sum_add_distrib,
      sum_ite_val_eq_of_lt (show 0 < N by omega), sum_ite_val_eq_of_lt (show 1 < N by omega),
      hg 0 (by omega), hg 1 (by omega), stencilTruncationVec_apply_zero a b w hi0,
      interiorNode_eq_add_meshStep hi0, leftBoundaryStencilErr_apply]
    set h := meshStep a b N
    simp only [hi0, Nat.reduceEqDiff, ↓reduceIte, zero_add, one_mul, show ¬(1 = N) by omega,
      Nat.cast_zero, Nat.cast_one]
    rw [show a + ((1 : ℝ) + 1) * h = a + 2 * h by ring]
    by_cases hN2 : 2 = N
    · rw [sum_ite_val_eq_of_ge (show N ≤ 2 by omega)]
      simp only [hN2, ↓reduceIte]
      have ha3 : a + 3 * h = b := by subst hN2; norm_num at hlen; linarith
      rw [ha3]; ring
    · have h2N : 2 < N := by omega
      rw [sum_ite_val_eq_of_lt h2N, hg 2 h2N]
      simp only [hN2, ↓reduceIte, Nat.cast_ofNat]
      rw [show a + ((2 : ℝ) + 1) * h = a + 3 * h by ring]; ring
  · by_cases hiN : i.1 + 1 = N
    · have hentry : ∀ j : Fin N, beamMatrix N i j =
          (if 3 ≤ N then (if j.1 = N - 3 then (1 : ℝ) else 0) else 0) +
            (if j.1 = N - 2 then (-4 : ℝ) else 0) +
            (if j.1 = N - 1 then (5 : ℝ) else 0) := fun j ↦ by
        rw [beamMatrix_apply_of_two_le hN i j]
        have hj_lt : j.1 < N := j.isLt
        simp only [Fin.ext_iff]; split_ifs <;> norm_num <;> omega
      simp_rw [hentry, add_mul, Finset.sum_add_distrib,
        sum_ite_val_eq_of_lt (show N - 2 < N by omega),
        sum_ite_val_eq_of_lt (show N - 1 < N by omega),
        hg (N - 2) (by omega), hg (N - 1) (by omega),
        stencilTruncationVec_apply_last a b hN w hiN, interiorNode_eq_sub_meshStep hiN,
        rightBoundaryStencilErr_apply]
      set h := meshStep a b N
      have hsub2 : a + (((N - 2 : ℕ) : ℝ) + 1) * h = b - 2 * h := by
        rw [Nat.cast_sub hN, Nat.cast_ofNat]; linarith
      have hsub1 : a + (((N - 1 : ℕ) : ℝ) + 1) * h = b - h := by
        rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]; linarith
      rw [hsub2, hsub1]
      simp only [hi0, hiN, ↓reduceIte, show ¬(i.1 + 2 = N) by omega]
      by_cases h3N : 3 ≤ N
      · have hNm3 : N - 3 < N := by omega
        simp only [h3N, ↓reduceIte, show i.1 ≠ 1 by omega]
        rw [sum_ite_val_eq_of_lt hNm3, hg (N - 3) hNm3]
        have hsub3 : a + (((N - 3 : ℕ) : ℝ) + 1) * h = b - 3 * h := by
          rw [Nat.cast_sub h3N, Nat.cast_ofNat]; linarith
        rw [hsub3]; ring
      · have hN2 : N = 2 := by omega
        simp only [h3N, ↓reduceIte, zero_mul, Finset.sum_const_zero, show i.1 = 1 by omega]
        have hb3 : b - 3 * h = a := by subst hN2; norm_num at hlen; linarith
        rw [hb3]; ring
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hi_lt : i.1 + 1 < N := lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) hiN
      have hentry : ∀ j : Fin N, beamMatrix N i j =
          (if j.1 + 2 = i.1 then (1 : ℝ) else 0) +
            (if j.1 = i.1 - 1 then (-4 : ℝ) else 0) +
            (if j.1 = i.1 then (6 : ℝ) else 0) +
            (if j.1 = i.1 + 1 then (-4 : ℝ) else 0) +
            (if j.1 = i.1 + 2 then (1 : ℝ) else 0) := fun j ↦ by
        rw [beamMatrix_apply_of_two_le hN i j]
        have hj_lt : j.1 < N := j.isLt
        simp only [Fin.ext_iff]; split_ifs <;> norm_num <;> omega
      simp_rw [hentry, add_mul, Finset.sum_add_distrib,
        sum_ite_val_eq_of_lt (show i.1 - 1 < N by omega), sum_ite_val_eq_of_lt i.isLt,
        sum_ite_val_eq_of_lt hi_lt, hg (i.1 - 1) (by omega), hg i.1 i.isLt, hg (i.1 + 1) hi_lt,
        stencilTruncationVec_apply_interior a b w hi_pos hi_lt, interiorStencilErr_apply]
      set h := meshStep a b N
      let x := interiorNode a b N i
      have hx : x = a + ((i.1 : ℝ) + 1) * h := by
        simp only [x, interiorNode_def, gridNode_def, Nat.cast_add, Nat.cast_one, h]
      have hxm1 : a + (((i.1 - 1 : ℕ) : ℝ) + 1) * h = x - h := by
        rw [hx, Nat.cast_sub hi_pos, Nat.cast_one]; ring
      have hxp1 : a + (((i.1 + 1 : ℕ) : ℝ) + 1) * h = x + h := by
        rw [hx, Nat.cast_add, Nat.cast_one]; ring
      rw [hxm1, hxp1, ← hx]
      simp only [hi0, hiN, ↓reduceIte]
      have hleft : (∑ j : Fin N, (if j.1 + 2 = i.1 then (1 : ℝ) else 0) * g j) =
          w (x - 2 * h) - if i.1 = 1 then w a else 0 := by
        by_cases hi2 : 2 ≤ i.1
        · have hm2 : i.1 - 2 < N := by omega
          have heq_sub : ∀ j : Fin N, (j.1 + 2 = i.1) ↔ (j.1 = i.1 - 2) := fun _ ↦ by omega
          simp_rw [heq_sub]
          simp only [show i.1 ≠ 1 by omega, ↓reduceIte, sub_zero]
          rw [sum_ite_val_eq_of_lt hm2, one_mul, hg (i.1 - 2) hm2]
          congr 1; rw [hx, Nat.cast_sub hi2, Nat.cast_ofNat]; ring
        · have hi1 : i.1 = 1 := by omega
          have hzero : (∑ j : Fin N, (if j.1 + 2 = i.1 then (1 : ℝ) else 0) * g j) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 2 ≠ i.1 by omega]
          rw [hzero]; simp only [hi1, ↓reduceIte]
          have hxm2 : x - 2 * h = a := by rw [hx, hi1, Nat.cast_one]; ring
          rw [hxm2, sub_self]
      have hright : (∑ j : Fin N, (if j.1 = i.1 + 2 then (1 : ℝ) else 0) * g j) =
          w (x + 2 * h) - if i.1 + 2 = N then w b else 0 := by
        by_cases hp2 : i.1 + 2 < N
        · rw [sum_ite_val_eq_of_lt hp2, one_mul, hg (i.1 + 2) hp2]
          simp only [show ¬(i.1 + 2 = N) by omega, ↓reduceIte, sub_zero]
          congr 1; rw [hx, Nat.cast_add, Nat.cast_ofNat]; ring
        · have hp2_eq : i.1 + 2 = N := by omega
          rw [sum_ite_val_eq_of_ge (show N ≤ i.1 + 2 by omega)]
          simp only [hp2_eq, ↓reduceIte]
          have hxp2 : x + 2 * h = b := by
            have hiR : (i.1 : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hp2_eq
            have hmul : ((i.1 : ℝ) + 3) * h = ((N : ℝ) + 1) * h := by rw [← hiR]; ring
            rw [hx]; linarith
          rw [hxp2, sub_self]
      rw [hleft, hright]; ring

/-! ### 2. Fourth-Order Taylor Expansion with Lipschitz Remainder and `O(h^5)` Stencil Bounds -/

private lemma iteratedDerivWithin_subset_eq {k : ℕ} {s t : Set ℝ} {w : ℝ → ℝ} {y : ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hw : ContDiffOn ℝ k w t) (hy : y ∈ s) :
    iteratedDerivWithin k w s y = iteratedDerivWithin k w t y := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht hw hy]

private lemma taylorWithinEval_three_eq {a b c t : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hct : c ≠ t) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    taylorWithinEval w 3 (uIcc c t) c t =
      w c + derivWithin w (Icc a b) c * (t - c) +
        iteratedDerivWithin 2 w (Icc a b) c / 2 * (t - c) ^ 2 +
        iteratedDerivWithin 3 w (Icc a b) c / 6 * (t - c) ^ 3 := by
  have hsub : uIcc c t ⊆ Icc a b := uIcc_subset_Icc hc ht
  have hud_sub : UniqueDiffOn ℝ (uIcc c t) := uniqueDiffOn_uIcc hct
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hc_sub : c ∈ uIcc c t := left_mem_uIcc
  have hd1 := iteratedDerivWithin_subset_eq hsub hud_sub hud (hw.of_le (by norm_num)) hc_sub
    (k := 1)
  have hd2 := iteratedDerivWithin_subset_eq hsub hud_sub hud (hw.of_le (by norm_num)) hc_sub
    (k := 2)
  have hd3 := iteratedDerivWithin_subset_eq hsub hud_sub hud (hw.of_le (by norm_num)) hc_sub
    (k := 3)
  simp only [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl] at *
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [smul_eq_mul]
  rw [hd1, hd2, hd3, show (1 + 1 + 1 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
    iteratedDerivWithin_one]
  norm_num [Nat.factorial]
  ring

private lemma integral_sub_cube_div_six (c t : ℝ) :
    ∫ s in c..t, (t - s) ^ 3 / 6 = (t - c) ^ 4 / 24 := by
  let F : ℝ → ℝ := fun s ↦ -(t - s) ^ 4 / 24
  have hd : ∀ s ∈ uIcc c t, HasDerivAt F ((t - s) ^ 3 / 6) s := fun s _ ↦ by
    have h4 : HasDerivAt (fun y : ℝ ↦ (t - y) ^ 4) (-(3 + 1 : ℝ) * (t - s) ^ 3) s :=
      monomial_has_deriv_aux s t 3
    exact (h4.neg.div_const 24).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) c t)]
  dsimp [F]; ring

/-- Third-order Taylor polynomial with fourth-derivative integral remainder on `[a, b]` for
`w ∈ C^4[a, b]` (`a < b`). -/
theorem eq_taylor_three_add_integral {a b c t : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    w t = w c + derivWithin w (Icc a b) c * (t - c) +
      iteratedDerivWithin 2 w (Icc a b) c / 2 * (t - c) ^ 2 +
      iteratedDerivWithin 3 w (Icc a b) c / 6 * (t - c) ^ 3 +
      ∫ s in c..t, (t - s) ^ 3 / 6 * iteratedDerivWithin 4 w (Icc a b) s := by
  rcases eq_or_ne c t with rfl | hct
  · simp
  have hsub : uIcc c t ⊆ Icc a b := uIcc_subset_Icc hc ht
  have hw_sub : ContDiffOn ℝ (3 + 1 : ℕ) w (uIcc c t) := by
    simpa using hw.mono hsub
  have htaylor := taylor_integral_remainder (n := 3) hw_sub
  rw [taylorWithinEval_three_eq hab hct hw hc ht] at htaylor
  have hint :
      (∫ s in c..t, ((t - s) ^ 3 / (Nat.factorial 3 : ℝ)) • iteratedDerivWithin 4 w (uIcc c t) s) =
      ∫ s in c..t, (t - s) ^ 3 / 6 * iteratedDerivWithin 4 w (Icc a b) s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [smul_eq_mul, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial],
      iteratedDerivWithin_subset_eq hsub (uniqueDiffOn_uIcc hct) (uniqueDiffOn_Icc hab) hw hs]
  rw [hint] at htaylor
  linarith

/-- Fourth-order Taylor expansion on `[a, b]` with centered fourth-derivative integral remainder
`∫_c^t ((t - s)^3 / 6) (w^{(4)}(s) - w^{(4)}(c)) ds` for `w ∈ C^4[a, b]` (`a < b`). -/
theorem eq_taylor_four_add_integral_sub {a b c t : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    w t = w c + derivWithin w (Icc a b) c * (t - c) +
      iteratedDerivWithin 2 w (Icc a b) c / 2 * (t - c) ^ 2 +
      iteratedDerivWithin 3 w (Icc a b) c / 6 * (t - c) ^ 3 +
      iteratedDerivWithin 4 w (Icc a b) c / 24 * (t - c) ^ 4 +
      ∫ s in c..t, (t - s) ^ 3 / 6 *
        (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) c) := by
  let w₄ := iteratedDerivWithin 4 w (Icc a b)
  have hw4_cont : ContinuousOn w₄ (uIcc c t) :=
    (hw.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).mono
      (uIcc_subset_Icc hc ht)
  have hint1 : IntervalIntegrable (fun s ↦ (t - s) ^ 3 / 6 * w₄ s) volume c t :=
    ((Continuous.continuousOn (by fun_prop)).mul hw4_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ (t - s) ^ 3 / 6 * w₄ c) volume c t :=
    Continuous.intervalIntegrable (by fun_prop) c t
  have hsub_int : (∫ s in c..t, (t - s) ^ 3 / 6 * (w₄ s - w₄ c)) =
      (∫ s in c..t, (t - s) ^ 3 / 6 * w₄ s) - w₄ c / 24 * (t - c) ^ 4 := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const,
      integral_sub_cube_div_six]
    ring
  have h3 := eq_taylor_three_add_integral hab hw hc ht
  dsimp only [w₄] at hsub_int
  linarith

private lemma integral_sub_cube_mul_sub_left (a₀ b₀ : ℝ) :
    ∫ s in a₀..b₀, (b₀ - s) ^ 3 * (s - a₀) = (b₀ - a₀) ^ 5 / 20 := by
  let F : ℝ → ℝ := fun s ↦ -(b₀ - a₀) * (b₀ - s) ^ 4 / 4 + (b₀ - s) ^ 5 / 5
  have hd : ∀ s ∈ uIcc a₀ b₀, HasDerivAt F ((b₀ - s) ^ 3 * (s - a₀)) s := fun s _ ↦ by
    have h4 : HasDerivAt (fun y : ℝ ↦ (b₀ - y) ^ 4) (-(3 + 1 : ℝ) * (b₀ - s) ^ 3) s :=
      monomial_has_deriv_aux s b₀ 3
    have h5 : HasDerivAt (fun y : ℝ ↦ (b₀ - y) ^ 5) (-(4 + 1 : ℝ) * (b₀ - s) ^ 4) s :=
      monomial_has_deriv_aux s b₀ 4
    exact (((h4.const_mul (-(b₀ - a₀))).div_const 4).fun_add (h5.div_const 5)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a₀ b₀)]
  dsimp [F]; ring

private lemma integral_sub_cube_mul_sub_right (a₀ b₀ : ℝ) :
    ∫ s in a₀..b₀, (s - a₀) ^ 3 * (b₀ - s) = (b₀ - a₀) ^ 5 / 20 := by
  let G : ℝ → ℝ := fun s ↦ (b₀ - a₀) * (s - a₀) ^ 4 / 4 - (s - a₀) ^ 5 / 5
  have hd : ∀ s ∈ uIcc a₀ b₀, HasDerivAt G ((s - a₀) ^ 3 * (b₀ - s)) s := fun s _ ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - a₀) 1 s := (hasDerivAt_id s).sub_const a₀
    exact ((((hsub.pow 4).const_mul (b₀ - a₀)).div_const 4).fun_sub
      ((hsub.pow 5).div_const 5)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a₀ b₀)]
  dsimp [G]; ring

/-- Sharp `(L / 120) |t - c|^5` estimate for the fourth-order Taylor integral remainder whenever
`w^{(4)}` is `L`-Lipschitz on `[a, b]`. -/
theorem abs_integral_taylor_four_sub_le {a b c t : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b))
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    |∫ s in c..t, (t - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) c)| ≤
      (L : ℝ) / 120 * |t - c| ^ 5 := by
  let w₄ := iteratedDerivWithin 4 w (Icc a b)
  let g : ℝ → ℝ := fun s ↦ (t - s) ^ 3 / 6 * (w₄ s - w₄ c)
  have hg_cont : ContinuousOn g (uIcc c t) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((hL.continuousOn.mono (uIcc_subset_Icc hc ht)).sub continuousOn_const)
  rcases le_total c t with hct | htc
  · rw [abs_of_nonneg (sub_nonneg.mpr hct)]
    have hg_abs_int : IntervalIntegrable (fun s ↦ |g s|) volume c t :=
      (hg_cont.abs.mono (by rw [uIcc_of_le hct])).intervalIntegrable_of_Icc hct
    calc |∫ s in c..t, g s|
        ≤ ∫ s in c..t, |g s| := intervalIntegral.abs_integral_le_integral_abs hct
      _ ≤ ∫ s in c..t, (L : ℝ) / 6 * ((t - s) ^ 3 * (s - c)) :=
          intervalIntegral.integral_mono_on hct hg_abs_int
            (Continuous.intervalIntegrable (by fun_prop) c t) fun s hs ↦ by
            have hs_ab : s ∈ Icc a b := ⟨hc.1.trans hs.1, hs.2.trans ht.2⟩
            have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
            have hsc : 0 ≤ s - c := sub_nonneg.mpr hs.1
            have hlip : |w₄ s - w₄ c| ≤ (L : ℝ) * (s - c) := by
              simpa only [Real.dist_eq, abs_of_nonneg hsc] using hL.dist_le_mul s hs_ab c hc
            dsimp only [g]
            rw [abs_mul, abs_div, abs_pow, abs_of_nonneg hts, show |(6 : ℝ)| = 6 by norm_num]
            exact (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq (by ring)
      _ = (L : ℝ) / 120 * (t - c) ^ 5 := by
          rw [intervalIntegral.integral_const_mul, integral_sub_cube_mul_sub_left]; ring
  · rw [abs_sub_comm t c, abs_of_nonneg (sub_nonneg.mpr htc), intervalIntegral.integral_symm t c,
      abs_neg]
    have hg_abs_int : IntervalIntegrable (fun s ↦ |g s|) volume t c :=
      (hg_cont.abs.mono (by rw [uIcc_of_ge htc])).intervalIntegrable_of_Icc htc
    calc |∫ s in t..c, g s|
        ≤ ∫ s in t..c, |g s| := intervalIntegral.abs_integral_le_integral_abs htc
      _ ≤ ∫ s in t..c, (L : ℝ) / 6 * ((s - t) ^ 3 * (c - s)) :=
          intervalIntegral.integral_mono_on htc hg_abs_int
            (Continuous.intervalIntegrable (by fun_prop) t c) fun s hs ↦ by
            have hs_ab : s ∈ Icc a b := ⟨ht.1.trans hs.1, hs.2.trans hc.2⟩
            have hst : 0 ≤ s - t := sub_nonneg.mpr hs.1
            have hcs : 0 ≤ c - s := sub_nonneg.mpr hs.2
            have hlip : |w₄ s - w₄ c| ≤ (L : ℝ) * (c - s) := by
              have hd := hL.dist_le_mul s hs_ab c hc
              rwa [Real.dist_eq, Real.dist_eq, abs_sub_comm s c, abs_of_nonneg hcs] at hd
            dsimp only [g]
            rw [abs_mul, abs_div, abs_pow, abs_sub_comm t s, abs_of_nonneg hst,
              show |(6 : ℝ)| = 6 by norm_num]
            exact (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq (by ring)
      _ = (L : ℝ) / 120 * (c - t) ^ 5 := by
          rw [intervalIntegral.integral_const_mul, integral_sub_cube_mul_sub_right]; ring

/-- Weakened `(L / 24) |t - c|^5` bound for the fourth-order Taylor integral remainder. -/
theorem abs_integral_taylor_four_sub_le_div_twenty_four {a b c t : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b))
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    |∫ s in c..t, (t - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) c)| ≤
      (L : ℝ) / 24 * |t - c| ^ 5 := by
  have hnonneg : 0 ≤ (L : ℝ) * |t - c| ^ 5 := by positivity
  linarith [abs_integral_taylor_four_sub_le hL hc ht]

/-- Exact representation of `leftBoundaryStencilErr` in terms of centered fourth-derivative Taylor
remainders for any `w ∈ C^4[a, b]` (`a < b`, `0 ≤ h`, `a + 3h ≤ b`). -/
theorem leftBoundaryStencilErr_eq_integral_sub {a b h : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hh : 0 ≤ h) (hbh : a + 3 * h ≤ b) (hw : ContDiffOn ℝ 4 w (Icc a b)) :
    leftBoundaryStencilErr a b h w =
      5 * (∫ s in a..(a + h), (a + h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) a)) -
        4 * (∫ s in a..(a + 2 * h), (a + 2 * h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) a)) +
        (∫ s in a..(a + 3 * h), (a + 3 * h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) a)) -
        h ^ 4 * (iteratedDerivWithin 4 w (Icc a b) (a + h) -
          iteratedDerivWithin 4 w (Icc a b) a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have ha1 : a + h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha2 : a + 2 * h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha3 : a + 3 * h ∈ Icc a b := ⟨by linarith, hbh⟩
  have ht1 := eq_taylor_four_add_integral_sub hab hw ha ha1
  have ht2 := eq_taylor_four_add_integral_sub hab hw ha ha2
  have ht3 := eq_taylor_four_add_integral_sub hab hw ha ha3
  rw [leftBoundaryStencilErr_apply, ht1, ht2, ht3]
  ring

private lemma mem_Icc_interior_stencil {a b x h : ℝ} (hh : 0 ≤ h) (hax : a ≤ x - 2 * h)
    (hxb : x + 2 * h ≤ b) :
    x ∈ Icc a b ∧ x - 2 * h ∈ Icc a b ∧ x - h ∈ Icc a b ∧
      x + h ∈ Icc a b ∧ x + 2 * h ∈ Icc a b :=
  ⟨⟨by linarith, by linarith⟩, ⟨hax, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, hxb⟩⟩

/-- Exact representation of `interiorStencilErr` in terms of centered fourth-derivative Taylor
remainders for any `w ∈ C^4[a, b]` (`a < b`, `0 ≤ h`, `a ≤ x - 2h`, `x + 2h ≤ b`). -/
theorem interiorStencilErr_eq_integral_sub {a b x h : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hh : 0 ≤ h) (hax : a ≤ x - 2 * h) (hxb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 4 w (Icc a b)) :
    interiorStencilErr a b x h w =
      (∫ s in x..(x - 2 * h), (x - 2 * h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) x)) -
        4 * (∫ s in x..(x - h), (x - h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) x)) -
        4 * (∫ s in x..(x + h), (x + h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) x)) +
        (∫ s in x..(x + 2 * h), (x + 2 * h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) x)) := by
  obtain ⟨hx0, hxm2, hxm1, hxp1, hxp2⟩ := mem_Icc_interior_stencil hh hax hxb
  have ht_m2 := eq_taylor_four_add_integral_sub hab hw hx0 hxm2
  have ht_m1 := eq_taylor_four_add_integral_sub hab hw hx0 hxm1
  have ht_p1 := eq_taylor_four_add_integral_sub hab hw hx0 hxp1
  have ht_p2 := eq_taylor_four_add_integral_sub hab hw hx0 hxp2
  rw [interiorStencilErr_apply, ht_m2, ht_m1, ht_p1, ht_p2]
  ring

/-- Exact representation of `rightBoundaryStencilErr` in terms of centered fourth-derivative Taylor
remainders for any `w ∈ C^4[a, b]` (`a < b`, `0 ≤ h`, `a ≤ b - 3h`). -/
theorem rightBoundaryStencilErr_eq_integral_sub {a b h : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hh : 0 ≤ h) (habh : a ≤ b - 3 * h) (hw : ContDiffOn ℝ 4 w (Icc a b)) :
    rightBoundaryStencilErr a b h w =
      (∫ s in b..(b - 3 * h), (b - 3 * h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) b)) -
        4 * (∫ s in b..(b - 2 * h), (b - 2 * h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) b)) +
        5 * (∫ s in b..(b - h), (b - h - s) ^ 3 / 6 *
          (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) b)) -
        h ^ 4 * (iteratedDerivWithin 4 w (Icc a b) (b - h) -
          iteratedDerivWithin 4 w (Icc a b) b) := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hb3 : b - 3 * h ∈ Icc a b := ⟨habh, by linarith⟩
  have hb2 : b - 2 * h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hb1 : b - h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ht3 := eq_taylor_four_add_integral_sub hab hw hb hb3
  have ht2 := eq_taylor_four_add_integral_sub hab hw hb hb2
  have ht1 := eq_taylor_four_add_integral_sub hab hw hb hb1
  rw [rightBoundaryStencilErr_apply, ht3, ht2, ht1]
  ring

/-- Uniform `O(h^5)` bound `|leftBoundaryStencilErr a b h w| ≤ (62 / 15) L h^5` whenever
`w ∈ C^4[a, b]` has `L`-Lipschitz fourth derivative on `[a, b]`. -/
theorem abs_leftBoundaryStencilErr_le {a b h : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hh : 0 ≤ h) (hbh : a + 3 * h ≤ b)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    |leftBoundaryStencilErr a b h w| ≤ (62 / 15 : ℝ) * (L : ℝ) * h ^ 5 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have ha1 : a + h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha2 : a + 2 * h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha3 : a + 3 * h ∈ Icc a b := ⟨by linarith, hbh⟩
  have hb1 : |∫ s in a..(a + h), (a + h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) a)| ≤
      (L : ℝ) / 120 * h ^ 5 := by
    simpa only [add_sub_cancel_left, abs_of_nonneg hh] using
      abs_integral_taylor_four_sub_le hL ha ha1
  have hb2 : |∫ s in a..(a + 2 * h), (a + 2 * h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) a)| ≤
      (32 / 120 : ℝ) * (L : ℝ) * h ^ 5 := by
    have h0 := abs_integral_taylor_four_sub_le hL ha ha2
    rwa [add_sub_cancel_left, abs_of_nonneg (by linarith : 0 ≤ 2 * h),
      show (L : ℝ) / 120 * (2 * h) ^ 5 = (32 / 120 : ℝ) * (L : ℝ) * h ^ 5 by ring] at h0
  have hb3 : |∫ s in a..(a + 3 * h), (a + 3 * h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) a)| ≤
      (243 / 120 : ℝ) * (L : ℝ) * h ^ 5 := by
    have h0 := abs_integral_taylor_four_sub_le hL ha ha3
    rwa [add_sub_cancel_left, abs_of_nonneg (by linarith : 0 ≤ 3 * h),
      show (L : ℝ) / 120 * (3 * h) ^ 5 = (243 / 120 : ℝ) * (L : ℝ) * h ^ 5 by ring] at h0
  have hd1 : |h ^ 4 * (iteratedDerivWithin 4 w (Icc a b) (a + h) -
      iteratedDerivWithin 4 w (Icc a b) a)| ≤ (L : ℝ) * h ^ 5 := by
    have hlip : |iteratedDerivWithin 4 w (Icc a b) (a + h) -
        iteratedDerivWithin 4 w (Icc a b) a| ≤ (L : ℝ) * h := by
      simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hh] using
        hL.dist_le_mul (a + h) ha1 a ha
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh 4)]
    exact (mul_le_mul_of_nonneg_left hlip (pow_nonneg hh 4)).trans_eq (by ring)
  rw [leftBoundaryStencilErr_eq_integral_sub hab hh hbh hw]
  exact abs_le.mpr ⟨by linarith [abs_le.mp hb1, abs_le.mp hb2, abs_le.mp hb3, abs_le.mp hd1],
    by linarith [abs_le.mp hb1, abs_le.mp hb2, abs_le.mp hb3, abs_le.mp hd1]⟩

/-- Sharp interior `O(h^5)` bound `|interiorStencilErr a b x h w| ≤ (3 / 5) L h^5` whenever
`w ∈ C^4[a, b]` has `L`-Lipschitz fourth derivative on `[a, b]`. -/
theorem abs_interiorStencilErr_le_three_fifths {a b x h : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hh : 0 ≤ h) (hax : a ≤ x - 2 * h) (hxb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    |interiorStencilErr a b x h w| ≤ (3 / 5 : ℝ) * (L : ℝ) * h ^ 5 := by
  obtain ⟨hx0, hxm2, hxm1, hxp1, hxp2⟩ := mem_Icc_interior_stencil hh hax hxb
  have hbm2 : |∫ s in x..(x - 2 * h), (x - 2 * h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) x)| ≤
      (32 / 120 : ℝ) * (L : ℝ) * h ^ 5 := by
    have h0 := abs_integral_taylor_four_sub_le hL hx0 hxm2
    rwa [show x - 2 * h - x = -(2 * h) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * h),
      show (L : ℝ) / 120 * (2 * h) ^ 5 = (32 / 120 : ℝ) * (L : ℝ) * h ^ 5 by ring] at h0
  have hbm1 : |∫ s in x..(x - h), (x - h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) x)| ≤
      (L : ℝ) / 120 * h ^ 5 := by
    have h0 := abs_integral_taylor_four_sub_le hL hx0 hxm1
    rwa [show x - h - x = -h by ring, abs_neg, abs_of_nonneg hh] at h0
  have hbp1 : |∫ s in x..(x + h), (x + h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) x)| ≤
      (L : ℝ) / 120 * h ^ 5 := by
    simpa only [add_sub_cancel_left, abs_of_nonneg hh] using
      abs_integral_taylor_four_sub_le hL hx0 hxp1
  have hbp2 : |∫ s in x..(x + 2 * h), (x + 2 * h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) x)| ≤
      (32 / 120 : ℝ) * (L : ℝ) * h ^ 5 := by
    have h0 := abs_integral_taylor_four_sub_le hL hx0 hxp2
    rwa [add_sub_cancel_left, abs_of_nonneg (by linarith : 0 ≤ 2 * h),
      show (L : ℝ) / 120 * (2 * h) ^ 5 = (32 / 120 : ℝ) * (L : ℝ) * h ^ 5 by ring] at h0
  rw [interiorStencilErr_eq_integral_sub hab hh hax hxb hw]
  exact abs_le.mpr ⟨by linarith [abs_le.mp hbm2, abs_le.mp hbm1, abs_le.mp hbp1, abs_le.mp hbp2],
    by linarith [abs_le.mp hbm2, abs_le.mp hbm1, abs_le.mp hbp1, abs_le.mp hbp2]⟩

/-- Uniform `O(h^5)` bound `|interiorStencilErr a b x h w| ≤ (62 / 15) L h^5` matching the
boundary stencil constant across the entire spatial mesh. -/
theorem abs_interiorStencilErr_le {a b x h : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hh : 0 ≤ h) (hax : a ≤ x - 2 * h) (hxb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    |interiorStencilErr a b x h w| ≤ (62 / 15 : ℝ) * (L : ℝ) * h ^ 5 := by
  have hnonneg : 0 ≤ (L : ℝ) * h ^ 5 := mul_nonneg L.coe_nonneg (pow_nonneg hh 5)
  linarith [abs_interiorStencilErr_le_three_fifths hab hh hax hxb hw hL]

/-- Uniform `O(h^5)` bound `|rightBoundaryStencilErr a b h w| ≤ (62 / 15) L h^5` whenever
`w ∈ C^4[a, b]` has `L`-Lipschitz fourth derivative on `[a, b]`. -/
theorem abs_rightBoundaryStencilErr_le {a b h : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hh : 0 ≤ h) (habh : a ≤ b - 3 * h)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    |rightBoundaryStencilErr a b h w| ≤ (62 / 15 : ℝ) * (L : ℝ) * h ^ 5 := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hb3 : b - 3 * h ∈ Icc a b := ⟨habh, by linarith⟩
  have hb2 : b - 2 * h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hb1 : b - h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hb3_le : |∫ s in b..(b - 3 * h), (b - 3 * h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) b)| ≤
      (243 / 120 : ℝ) * (L : ℝ) * h ^ 5 := by
    have h0 := abs_integral_taylor_four_sub_le hL hb hb3
    rwa [show b - 3 * h - b = -(3 * h) by ring, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 3 * h),
      show (L : ℝ) / 120 * (3 * h) ^ 5 = (243 / 120 : ℝ) * (L : ℝ) * h ^ 5 by ring] at h0
  have hb2_le : |∫ s in b..(b - 2 * h), (b - 2 * h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) b)| ≤
      (32 / 120 : ℝ) * (L : ℝ) * h ^ 5 := by
    have h0 := abs_integral_taylor_four_sub_le hL hb hb2
    rwa [show b - 2 * h - b = -(2 * h) by ring, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 2 * h),
      show (L : ℝ) / 120 * (2 * h) ^ 5 = (32 / 120 : ℝ) * (L : ℝ) * h ^ 5 by ring] at h0
  have hb1_le : |∫ s in b..(b - h), (b - h - s) ^ 3 / 6 *
      (iteratedDerivWithin 4 w (Icc a b) s - iteratedDerivWithin 4 w (Icc a b) b)| ≤
      (L : ℝ) / 120 * h ^ 5 := by
    have h0 := abs_integral_taylor_four_sub_le hL hb hb1
    rwa [show b - h - b = -h by ring, abs_neg, abs_of_nonneg hh] at h0
  have hd1 : |h ^ 4 * (iteratedDerivWithin 4 w (Icc a b) (b - h) -
      iteratedDerivWithin 4 w (Icc a b) b)| ≤ (L : ℝ) * h ^ 5 := by
    have hlip : |iteratedDerivWithin 4 w (Icc a b) (b - h) -
        iteratedDerivWithin 4 w (Icc a b) b| ≤ (L : ℝ) * h := by
      simpa only [Real.dist_eq, show b - h - b = -h by ring, abs_neg, abs_of_nonneg hh] using
        hL.dist_le_mul (b - h) hb1 b hb
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh 4)]
    exact (mul_le_mul_of_nonneg_left hlip (pow_nonneg hh 4)).trans_eq (by ring)
  rw [rightBoundaryStencilErr_eq_integral_sub hab hh habh hw]
  have h1 := abs_le.mp hb3_le; have h2 := abs_le.mp hb2_le
  have h3 := abs_le.mp hb1_le; have h4 := abs_le.mp hd1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform grid specialization of `abs_leftBoundaryStencilErr_le` for `h = meshStep a b N` with
`2 ≤ N`. -/
theorem abs_leftBoundaryStencilErr_meshStep_le {a b : ℝ} {N : ℕ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hN : 2 ≤ N) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    |leftBoundaryStencilErr a b (meshStep a b N) w| ≤
      (62 / 15 : ℝ) * (L : ℝ) * meshStep a b N ^ 5 :=
  abs_leftBoundaryStencilErr_le hab (meshStep_nonneg hab.le N)
    (add_three_mul_meshStep_le hab.le hN) hw hL

/-- Uniform grid specialization of `abs_interiorStencilErr_le` at `interiorNode a b N i` for
`0 < i.1` and `i.1 + 1 < N`. -/
theorem abs_interiorStencilErr_interiorNode_le {a b : ℝ} {N : ℕ} {i : Fin N} {w : ℝ → ℝ}
    {L : ℝ≥0} (hab : a < b) (hi0 : 0 < i.1) (hiN : i.1 + 1 < N)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    |interiorStencilErr a b (interiorNode a b N i) (meshStep a b N) w| ≤
      (62 / 15 : ℝ) * (L : ℝ) * meshStep a b N ^ 5 :=
  abs_interiorStencilErr_le hab (meshStep_nonneg hab.le N)
    (le_interiorNode_sub_two_mul_meshStep hab.le hi0)
    (interiorNode_add_two_mul_meshStep_le hab.le hiN) hw hL

/-- Uniform grid specialization of `abs_rightBoundaryStencilErr_le` for `h = meshStep a b N` with
`2 ≤ N`. -/
theorem abs_rightBoundaryStencilErr_meshStep_le {a b : ℝ} {N : ℕ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hN : 2 ≤ N) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    |rightBoundaryStencilErr a b (meshStep a b N) w| ≤
      (62 / 15 : ℝ) * (L : ℝ) * meshStep a b N ^ 5 :=
  abs_rightBoundaryStencilErr_le hab (meshStep_nonneg hab.le N)
    (le_sub_three_mul_meshStep hab.le hN) hw hL

/-- Coordinatewise uniform `O(h^5)` bound (`‖ℰ_N‖_∞ ≤ (62 / 15) L h^5`) on `stencilTruncationVec`
across all `i : Fin N` when `2 ≤ N`. -/
theorem abs_stencilTruncationVec_apply_le {a b : ℝ} {N : ℕ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hN : 2 ≤ N) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) (i : Fin N) :
    |(stencilTruncationVec a b N w).ofLp i| ≤
      (62 / 15 : ℝ) * (L : ℝ) * meshStep a b N ^ 5 := by
  rw [stencilTruncationVec_apply]
  split_ifs with hi0 hiN
  · exact abs_leftBoundaryStencilErr_meshStep_le hab hN hw hL
  · exact abs_rightBoundaryStencilErr_meshStep_le hab hN hw hL
  · exact abs_interiorStencilErr_interiorNode_le hab (Nat.pos_of_ne_zero hi0)
      (lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) hiN) hw hL

/-- Euclidean `O(h^{4.5})` norm bound (`‖ℰ_N‖_2 ≤ (62 / 15) √(b - a) L h^4 √h`) on
`stencilTruncationVec` for `2 ≤ N`. -/
theorem norm_stencilTruncationVec_le {a b : ℝ} {N : ℕ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hN : 2 ≤ N) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    ‖stencilTruncationVec a b N w‖ ≤
      (62 / 15 : ℝ) * Real.sqrt (b - a) * (L : ℝ) *
        (meshStep a b N ^ 4 * Real.sqrt (meshStep a b N)) := by
  let h := meshStep a b N
  have hh_pos : 0 < h := meshStep_pos hab N
  have hB : 0 ≤ (62 / 15 : ℝ) * (L : ℝ) * h ^ 5 := by positivity
  have h1 := norm_euclideanSpace_le_sqrt_mul (stencilTruncationVec a b N w) hB
    (abs_stencilTruncationVec_apply_le hab hN hw hL)
  have hN_le : (N : ℝ) * h ≤ b - a := by
    have hlen : ((N : ℝ) + 1) * h = b - a := mul_meshStep_eq_sub a b N
    linarith
  have hsqrt_mul : Real.sqrt (N : ℝ) * Real.sqrt h ≤ Real.sqrt (b - a) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
    exact Real.sqrt_le_sqrt hN_le
  have hh5 : h ^ 5 = Real.sqrt h * (h ^ 4 * Real.sqrt h) := by
    have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
    calc h ^ 5 = h ^ 4 * h := by ring
      _ = h ^ 4 * (Real.sqrt h * Real.sqrt h) := by rw [hsq]
      _ = Real.sqrt h * (h ^ 4 * Real.sqrt h) := by ring
  calc ‖stencilTruncationVec a b N w‖
      ≤ Real.sqrt (N : ℝ) * ((62 / 15 : ℝ) * (L : ℝ) * h ^ 5) := h1
    _ = (Real.sqrt (N : ℝ) * Real.sqrt h) *
          ((62 / 15 : ℝ) * (L : ℝ) * (h ^ 4 * Real.sqrt h)) := by rw [hh5]; ring
    _ ≤ Real.sqrt (b - a) * ((62 / 15 : ℝ) * (L : ℝ) * (h ^ 4 * Real.sqrt h)) :=
          mul_le_mul_of_nonneg_right hsqrt_mul (by positivity)
    _ = (62 / 15 : ℝ) * Real.sqrt (b - a) * (L : ℝ) * (h ^ 4 * Real.sqrt h) := by ring

/-! ### 3. Exact Fifth-Derivative Integral Remainder Identities -/

/-- On the open interval `(a, b)`, `iteratedDerivWithin 5 w (Icc a b)` coincides with the ordinary
derivative `deriv (iteratedDerivWithin 4 w (Icc a b))`. -/
theorem iteratedDerivWithin_five_eq_deriv_four_on_Ioo {a b : ℝ} {w : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ioo a b) :
    iteratedDerivWithin 5 w (Icc a b) s = deriv (iteratedDerivWithin 4 w (Icc a b)) s := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDerivWithin_succ]
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)

private lemma iteratedDerivWithin_five_uIcc_eq_on_uIoo {a b c t : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    EqOn (iteratedDerivWithin 5 w (uIcc c t)) (iteratedDerivWithin 5 w (Icc a b)) (uIoo c t) := by
  intro s hs
  have hct : c ≠ t := fun h_eq ↦ by subst h_eq; simp [uIoo] at hs
  have hsub : uIcc c t ⊆ Icc a b := uIcc_subset_Icc hc ht
  have hs_ab : s ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (le_min hc.1 ht.1) hs.1, lt_of_lt_of_le hs.2 (max_le hc.2 ht.2)⟩
  have h4_eq : EqOn (iteratedDerivWithin 4 w (uIcc c t))
      (iteratedDerivWithin 4 w (Icc a b)) (uIcc c t) := fun y hy ↦
    iteratedDerivWithin_subset_eq hsub (uniqueDiffOn_uIcc hct) (uniqueDiffOn_Icc hab) hw hy
  have hs_sub : s ∈ uIcc c t := Ioo_subset_Icc_self hs
  have hlhs : iteratedDerivWithin 5 w (uIcc c t) s =
      deriv (iteratedDerivWithin 4 w (Icc a b)) s := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDerivWithin_succ,
      derivWithin_congr h4_eq (h4_eq hs_sub),
      derivWithin_of_mem_nhds (show uIcc c t ∈ 𝓝 s from Icc_mem_nhds hs.1 hs.2)]
  rw [hlhs, iteratedDerivWithin_five_eq_deriv_four_on_Ioo hs_ab]

/-- Any `L`-Lipschitz function on `[a, b]` (`a ≤ b`) is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_lipschitzOnWith {a b : ℝ} {φ : ℝ → ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hL : LipschitzOnWith L φ (Icc a b)) :
    AbsolutelyContinuousOnInterval φ a b :=
  (show LipschitzOnWith L φ (uIcc a b) by rwa [uIcc_of_le hab]).absolutelyContinuousOnInterval

/-- Fundamental Theorem of Calculus for `w^{(5)} := iteratedDerivWithin 5 w (Icc a b)` whenever
`w^{(4)}` is absolutely continuous on `[a, b]` (`a < b`). -/
theorem integral_iteratedDerivWithin_five_eq_sub_of_absolutelyContinuous {a b c t : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hAC : AbsolutelyContinuousOnInterval (iteratedDerivWithin 4 w (Icc a b)) a b)
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ s in c..t, iteratedDerivWithin 5 w (Icc a b) s =
      iteratedDerivWithin 4 w (Icc a b) t - iteratedDerivWithin 4 w (Icc a b) c := by
  have hsub : uIcc c t ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hc ht
  have hcongr : EqOn (iteratedDerivWithin 5 w (Icc a b))
      (deriv (iteratedDerivWithin 4 w (Icc a b))) (uIoo c t) := fun s hs ↦
    iteratedDerivWithin_five_eq_deriv_four_on_Ioo
      ⟨lt_of_le_of_lt (le_min hc.1 ht.1) hs.1, lt_of_lt_of_le hs.2 (max_le hc.2 ht.2)⟩
  rw [intervalIntegral.integral_congr_uIoo hcongr, (hAC.mono hsub).integral_deriv_eq_sub]

/-- Fourth-order Taylor expansion on `[a, b]` with fifth-derivative integral remainder
`∫_c^t ((t - s)^4 / 24) w^{(5)}(s) ds` whenever `w ∈ C^4[a, b]` and `w^{(4)}` is absolutely
continuous on `[a, b]`. -/
theorem eq_taylor_four_add_integral_of_absolutelyContinuous {a b c t : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hAC : AbsolutelyContinuousOnInterval (iteratedDerivWithin 4 w (Icc a b)) a b)
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    w t = w c + derivWithin w (Icc a b) c * (t - c) +
      iteratedDerivWithin 2 w (Icc a b) c / 2 * (t - c) ^ 2 +
      iteratedDerivWithin 3 w (Icc a b) c / 6 * (t - c) ^ 3 +
      iteratedDerivWithin 4 w (Icc a b) c / 24 * (t - c) ^ 4 +
      ∫ s in c..t, (t - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s := by
  rcases eq_or_ne c t with rfl | hct
  · simp
  have hsub : uIcc c t ⊆ Icc a b := uIcc_subset_Icc hc ht
  have hsub_u : uIcc c t ⊆ uIcc a b := by rwa [uIcc_of_le hab.le]
  have h4_eq : EqOn (iteratedDerivWithin 4 w (Icc a b))
      (iteratedDerivWithin 4 w (uIcc c t)) (uIcc c t) := fun y hy ↦
    (iteratedDerivWithin_subset_eq hsub (uniqueDiffOn_uIcc hct) (uniqueDiffOn_Icc hab) hw hy).symm
  have hAC_sub : AbsolutelyContinuousOnInterval (iteratedDerivWithin 4 w (uIcc c t)) c t :=
    (hAC.mono hsub_u).congr h4_eq
  have htaylor := taylor_integral_remainder_of_absolutelyContinuous (hw.mono hsub) hAC_sub
  have hd4 : iteratedDerivWithin 4 w (uIcc c t) c = iteratedDerivWithin 4 w (Icc a b) c :=
    (h4_eq left_mem_uIcc).symm
  have ht4 : taylorWithinEval w 4 (uIcc c t) c t =
      w c + derivWithin w (Icc a b) c * (t - c) +
        iteratedDerivWithin 2 w (Icc a b) c / 2 * (t - c) ^ 2 +
        iteratedDerivWithin 3 w (Icc a b) c / 6 * (t - c) ^ 3 +
        iteratedDerivWithin 4 w (Icc a b) c / 24 * (t - c) ^ 4 := by
    have hstep := taylorWithinEval_succ w 3 (uIcc c t) c t
    rw [taylorWithinEval_three_eq hab hct hw hc ht] at hstep
    simp only [smul_eq_mul, show (3 + 1 : ℕ) = 4 from rfl] at hstep
    rw [hstep, hd4]
    norm_num [Nat.factorial]
    ring
  have hint :
      (∫ s in c..t, ((t - s) ^ 4 / (Nat.factorial 4 : ℝ)) *
        iteratedDerivWithin 5 w (uIcc c t) s) =
      ∫ s in c..t, (t - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s := by
    refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
    rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial],
      iteratedDerivWithin_five_uIcc_eq_on_uIoo hab hw hc ht hs]
  rw [ht4, show (4 + 1 : ℕ) = 5 from rfl, hint] at htaylor
  linarith

/-- Exact fifth-derivative integral identity for `leftBoundaryStencilErr` whenever `w ∈ C^4[a, b]`
and `w^{(4)}` is absolutely continuous on `[a, b]`. -/
theorem leftBoundaryStencilErr_eq_integral_of_absolutelyContinuous {a b h : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hh : 0 ≤ h) (hbh : a + 3 * h ≤ b)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hAC : AbsolutelyContinuousOnInterval (iteratedDerivWithin 4 w (Icc a b)) a b) :
    leftBoundaryStencilErr a b h w =
      -(h ^ 4 * ∫ s in a..(a + h), iteratedDerivWithin 5 w (Icc a b) s) +
        5 * (∫ s in a..(a + h), (a + h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) -
        4 * (∫ s in a..(a + 2 * h),
          (a + 2 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) +
        ∫ s in a..(a + 3 * h), (a + 3 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have ha1 : a + h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha2 : a + 2 * h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha3 : a + 3 * h ∈ Icc a b := ⟨by linarith, hbh⟩
  have ht1 := eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC ha ha1
  have ht2 := eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC ha ha2
  have ht3 := eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC ha ha3
  have hftc := integral_iteratedDerivWithin_five_eq_sub_of_absolutelyContinuous hab hAC ha ha1
  have hw4a1 : iteratedDerivWithin 4 w (Icc a b) (a + h) =
      iteratedDerivWithin 4 w (Icc a b) a +
        ∫ s in a..(a + h), iteratedDerivWithin 5 w (Icc a b) s := by linarith
  rw [leftBoundaryStencilErr_apply, ht1, ht2, ht3, hw4a1]; ring

/-- Exact fifth-derivative integral identity for `interiorStencilErr` whenever `w ∈ C^4[a, b]` and
`w^{(4)}` is absolutely continuous on `[a, b]`. -/
theorem interiorStencilErr_eq_integral_of_absolutelyContinuous {a b x h : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hh : 0 ≤ h) (hax : a ≤ x - 2 * h) (hxb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hAC : AbsolutelyContinuousOnInterval (iteratedDerivWithin 4 w (Icc a b)) a b) :
    interiorStencilErr a b x h w =
      -(∫ s in (x - 2 * h)..x, (x - 2 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) +
        4 * (∫ s in (x - h)..x, (x - h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) -
        4 * (∫ s in x..(x + h), (x + h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) +
        ∫ s in x..(x + 2 * h), (x + 2 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s := by
  obtain ⟨hx0, hxm2, hxm1, hxp1, hxp2⟩ := mem_Icc_interior_stencil hh hax hxb
  rw [interiorStencilErr_apply,
    eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC hx0 hxm2,
    eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC hx0 hxm1,
    eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC hx0 hxp1,
    eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC hx0 hxp2,
    intervalIntegral.integral_symm (x - 2 * h) x, intervalIntegral.integral_symm (x - h) x]; ring

/-- Exact fifth-derivative integral identity for `rightBoundaryStencilErr` whenever `w ∈ C^4[a, b]`
and `w^{(4)}` is absolutely continuous on `[a, b]`. -/
theorem rightBoundaryStencilErr_eq_integral_of_absolutelyContinuous {a b h : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hh : 0 ≤ h) (habh : a ≤ b - 3 * h)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hAC : AbsolutelyContinuousOnInterval (iteratedDerivWithin 4 w (Icc a b)) a b) :
    rightBoundaryStencilErr a b h w =
      h ^ 4 * (∫ s in (b - h)..b, iteratedDerivWithin 5 w (Icc a b) s) -
        5 * (∫ s in (b - h)..b, (b - h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) +
        4 * (∫ s in (b - 2 * h)..b,
          (b - 2 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) -
        ∫ s in (b - 3 * h)..b, (b - 3 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hb3 : b - 3 * h ∈ Icc a b := ⟨habh, by linarith⟩
  have hb2 : b - 2 * h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hb1 : b - h ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hftc := integral_iteratedDerivWithin_five_eq_sub_of_absolutelyContinuous hab hAC hb1 hb
  have hw4b1 : iteratedDerivWithin 4 w (Icc a b) (b - h) =
      iteratedDerivWithin 4 w (Icc a b) b -
        ∫ s in (b - h)..b, iteratedDerivWithin 5 w (Icc a b) s := by linarith
  rw [rightBoundaryStencilErr_apply,
    eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC hb hb3,
    eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC hb hb2,
    eq_taylor_four_add_integral_of_absolutelyContinuous hab hw hAC hb hb1, hw4b1,
    intervalIntegral.integral_symm (b - 3 * h) b, intervalIntegral.integral_symm (b - 2 * h) b,
    intervalIntegral.integral_symm (b - h) b]; ring

/-- Exact fifth-derivative integral identity for `leftBoundaryStencilErr` whenever `w ∈ C^4[a, b]`
has `L`-Lipschitz fourth derivative on `[a, b]`. -/
theorem leftBoundaryStencilErr_eq_integral {a b h : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hh : 0 ≤ h) (hbh : a + 3 * h ≤ b)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    leftBoundaryStencilErr a b h w =
      -(h ^ 4 * ∫ s in a..(a + h), iteratedDerivWithin 5 w (Icc a b) s) +
        5 * (∫ s in a..(a + h), (a + h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) -
        4 * (∫ s in a..(a + 2 * h),
          (a + 2 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) +
        ∫ s in a..(a + 3 * h), (a + 3 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s :=
  leftBoundaryStencilErr_eq_integral_of_absolutelyContinuous hab hh hbh hw
    (absolutelyContinuousOnInterval_of_lipschitzOnWith hab.le hL)

/-- Exact fifth-derivative integral identity for `interiorStencilErr` whenever `w ∈ C^4[a, b]` has
`L`-Lipschitz fourth derivative on `[a, b]`. -/
theorem interiorStencilErr_eq_integral {a b x h : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hh : 0 ≤ h) (hax : a ≤ x - 2 * h) (hxb : x + 2 * h ≤ b)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    interiorStencilErr a b x h w =
      -(∫ s in (x - 2 * h)..x, (x - 2 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) +
        4 * (∫ s in (x - h)..x, (x - h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) -
        4 * (∫ s in x..(x + h), (x + h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) +
        ∫ s in x..(x + 2 * h), (x + 2 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s :=
  interiorStencilErr_eq_integral_of_absolutelyContinuous hab hh hax hxb hw
    (absolutelyContinuousOnInterval_of_lipschitzOnWith hab.le hL)

/-- Exact fifth-derivative integral identity for `rightBoundaryStencilErr` whenever `w ∈ C^4[a, b]`
has `L`-Lipschitz fourth derivative on `[a, b]`. -/
theorem rightBoundaryStencilErr_eq_integral {a b h : ℝ} {w : ℝ → ℝ} {L : ℝ≥0}
    (hab : a < b) (hh : 0 ≤ h) (habh : a ≤ b - 3 * h)
    (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b)) :
    rightBoundaryStencilErr a b h w =
      h ^ 4 * (∫ s in (b - h)..b, iteratedDerivWithin 5 w (Icc a b) s) -
        5 * (∫ s in (b - h)..b, (b - h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) +
        4 * (∫ s in (b - 2 * h)..b,
          (b - 2 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s) -
        ∫ s in (b - 3 * h)..b, (b - 3 * h - s) ^ 4 / 24 * iteratedDerivWithin 5 w (Icc a b) s :=
  rightBoundaryStencilErr_eq_integral_of_absolutelyContinuous hab hh habh hw
    (absolutelyContinuousOnInterval_of_lipschitzOnWith hab.le hL)

/-! ### 4. Benchmark Vanishing on Quartic Polynomials and Contact-Force Specialization -/

/-- Exact vanishing of `stencilTruncationVec` whenever `w ∈ C^4[a, b]` has constant fourth
derivative on `[a, b]` (in particular for every polynomial of degree at most `4`). -/
theorem stencilTruncationVec_eq_zero_of_const_iteratedDerivWithin_four {a b M : ℝ} {N : ℕ}
    {w : ℝ → ℝ} (hab : a < b) (hN : 2 ≤ N) (hw : ContDiffOn ℝ 4 w (Icc a b))
    (hw4 : EqOn (iteratedDerivWithin 4 w (Icc a b)) (fun _ ↦ M) (Icc a b)) :
    stencilTruncationVec a b N w = 0 := by
  have hL : LipschitzOnWith 0 (iteratedDerivWithin 4 w (Icc a b)) (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by simp [hw4 hx, hw4 hy]
  ext i
  have hle := abs_stencilTruncationVec_apply_le hab hN hw hL i
  simp only [NNReal.coe_zero, mul_zero, zero_mul, abs_nonpos_iff] at hle
  simpa using hle

/-- Uniform coordinatewise `O(h^5)` and Euclidean `O(h^{4.5})` truncation bounds for any classical
solution `w` of the piecewise linear unilateral contact beam BVP when `g ∈ C^1[a, b]`. -/
theorem exists_stencilTruncationVec_bounds_of_pwlContactForce
    {a b α₁ α₂ β₁ β₂ : ℝ} (K : ℝ) {g w : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hw : IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
        |(stencilTruncationVec a b N w).ofLp i| ≤ C * meshStep a b N ^ 5) ∧
      (∀ N : ℕ, 2 ≤ N →
        ‖stencilTruncationVec a b N w‖ ≤
          C * Real.sqrt (b - a) * (meshStep a b N ^ 4 * Real.sqrt (meshStep a b N))) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_iteratedDerivWithin_four_of_pwlContactForce K hg hw
  have hw_cd : ContDiffOn ℝ 4 w (Icc a b) := ((isBeamBVPSol_iff _ _ _ _ _ _ _ _).mp hw).1
  refine ⟨(62 / 15 : ℝ) * (L : ℝ), by positivity,
    fun N hN i ↦ abs_stencilTruncationVec_apply_le hab hN hw_cd hL i, fun N hN ↦
      (norm_stencilTruncationVec_le hab hN hw_cd hL).trans_eq (by ring)⟩

end Papers.arxiv_2307_02597
