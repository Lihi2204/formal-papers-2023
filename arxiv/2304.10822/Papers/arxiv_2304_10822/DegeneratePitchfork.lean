module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov, "A topological perspective on singular canards
for critical sets with transverse intersections", arXiv:2304.10822 (v2),
https://arxiv.org/abs/2304.10822v2. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degenerate Pitchfork Singularity and Weighted Spherical Blow-Up

Formalization of the degenerate pitchfork example (`arXiv:2304.10822v2`, Section 2.2 and
Appendix B.1): the planar singularly perturbed vector field `X = X₀ + ε X₁` with critical variety
consisting of two lines and a parabola intersecting pairwise transversely at the origin, its
reduced flow along the parabola, its weighted spherical blow-up `(r, θ, φ)`, the induced flow
and equilibria on the invariant equator `φ = π / 2`, and the time-reversing reflection symmetry
across the meridian `θ = π / 2`.

## Main declarations

- **Planar vector field & reduced flow**:
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.branchPoly`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.branchGrad`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.X0`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.X1`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.X`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.parabolaTangent`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.reducedFlowParabola`:
    branch polynomials, gradients, planar vector fields, and reduced flow along `y = x²`.
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.X0_eq_zero_iff`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.branchGrad_det_origin_ne_zero`:
    critical variety decomposition and pairwise transversality at `(0, 0)`.
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.hasDerivAt_X0_fst_along_parabola`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.deriv_X0_fst_along_parabola_neg`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.deriv_X0_fst_along_parabola_pos`:
    attracting (`0 < x < 2`) and repelling (`-2 < x < 0`) stability along the parabola.
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.X1_origin_tangent_parabola`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.X1_origin_wedge_parabolaTangent`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.X1_origin_transverse_line0`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.X1_origin_transverse_line1`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.X1_parabola_proj`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.X1_parabola_proj_unique`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.contDiff_reducedFlowParabola`:
    tangency/transversality at `(0, 0)` and exact oblique projection onto `T V(y - x²)`.
- **Weighted spherical blow-up**:
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.blowupMap`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.rDotCoeff`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.thetaDot`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.phiDot`:
    weighted blow-up map `(r cos θ sin φ, r² sin θ sin φ, r⁴ cos φ)` and `r → 0` desingularized
    vector field on the sphere.
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.phiDot_denom_ge_four`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.phiDot_denom_pos`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.thetaDot_denom_neg`:
    strict sign bounds on the denominators of `phiDot` and `thetaDot`.
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.blowup_linear_system_minus_eps`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.blowup_linear_system_unique`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.erratum_appendix_b1_sign_mismatch`:
    exact solution of the `r → 0` weighted blow-up linear system for `X₁ = -(1, x)` and
    refutation of the `+ε, +ε x` signs printed in Appendix B.1.
- **Equatorial dynamics & equilibria**:
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.equatorDot`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.phiDot_pi_div_two`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.thetaDot_pi_div_two`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.equatorDot_eq_simplified`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.equatorDot_eq_zero_iff`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.equatorDot_eq_zero_iff_Ioo`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.arcsin_inv_goldenRatio_eq_arctan`,
    `DegeneratePitchfork.erratum_equatorDot_arctan_inv_goldenRatio_pos`,
    `DegeneratePitchfork.erratum_equatorDot_arctan_inv_goldenRatio_ne_zero`,
    `DegeneratePitchfork.erratum_equatorDot_pi_sub_arctan_inv_goldenRatio_ne_zero`:
    equatorial invariance, classification of equilibria (`sin θ = φ⁻¹`, equivalently
    `θ = arcsin φ⁻¹ = arctan (1 / √φ)` and `π - arcsin φ⁻¹`), and non-vanishing at
    `arctan (1 / φ)` and `π - arctan (1 / φ)`.
- **Meridian reflection symmetry**:
  - `Papers.arxiv_2304_10822.DegeneratePitchfork.thetaDot_reflect`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.phiDot_reflect`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.phiDot_meridian`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.thetaDot_meridian`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.thetaDot_meridian_pos`,
    `Papers.arxiv_2304_10822.DegeneratePitchfork.integralCurve_reflect_meridian`:
    reflection symmetry across `θ = π / 2` and induced time-reversing involution on integral
    curves.

## Source correspondence

- `\label{eq:x0_pitchfork}`, `\label{eq:x1_pitchfork}` (`sections/stratification.tex`):
  `X0`, `X1`, `X`, `branchPoly`, `X0_eq_zero_iff`, `branchGrad_det_origin_ne_zero`,
  `hasDerivAt_X0_fst_along_parabola`, `X1_parabola_proj`.
- `\label{eq:bu_pitchfork}` (`sections/appendix.tex`):
  `blowupMap`, `rDotCoeff`, `thetaDot`, `phiDot`, `blowup_linear_system_minus_eps`.
- `\label{eq:equatorial_pitchfork}` (`sections/appendix.tex`) and
  `\label{fig:degenerate_cases}` (`sections/stratification.tex`):
  `equatorDot`, `phiDot_pi_div_two`, `thetaDot_pi_div_two`, `equatorDot_eq_simplified`,
  `equatorDot_eq_zero_iff`, `equatorDot_eq_zero_iff_Ioo`, `arcsin_inv_goldenRatio_eq_arctan`.
- Appendix B.1 meridian reflection symmetry (`sections/appendix.tex`):
  `thetaDot_reflect`, `phiDot_reflect`, `thetaDot_meridian_pos`,
  `integralCurve_reflect_meridian`.

## Formalization Notes

1. **Sign discrepancy in Appendix B.1 (`sections/appendix.tex`, lines 43–44,
   `arXiv:2304.10822v2`)**:
   The unnumbered display rewrites the planar system from `\label{eq:x0_pitchfork}` and
   `\label{eq:x1_pitchfork}` with `+ ε` and `+ ε x`, whereas `\label{eq:x1_pitchfork}` specifies
   `X₁ = -(1, x)` (i.e., `- ε` and `- ε x`). The blown-up equations `\label{eq:bu_pitchfork}`
   match the `- ε, - ε x` system (`blowup_linear_system_minus_eps`) and disagree with the
   `+ ε, + ε x` system, e.g., at `(θ, φ) = (0, π / 4)` (`erratum_appendix_b1_sign_mismatch`).
2. **Equatorial parabola equilibria (`sections/stratification.tex`, line 269, and
   `sections/appendix.tex`, line 67, `arXiv:2304.10822v2`)**:
   The nontrivial equatorial equilibria of `\label{eq:equatorial_pitchfork}` in `(0, π)` are
   stated as `arctan (1 / φ)` and `π - arctan (1 / φ)` (where `φ` is the golden ratio). The
   actual equation `cos² θ = sin θ` yields `sin θ = φ⁻¹`, i.e.,
   `θ = arcsin φ⁻¹ = arctan (1 / √φ)` and `θ = π - arcsin φ⁻¹`
   (`equatorDot_eq_zero_iff_Ioo`, `arcsin_inv_goldenRatio_eq_arctan`), whereas `equatorDot` is
   strictly positive at both `arctan (1 / φ)` and `π - arctan (1 / φ)`
   (`erratum_equatorDot_arctan_inv_goldenRatio_pos`,
   `erratum_equatorDot_pi_sub_arctan_inv_goldenRatio_ne_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_10822.DegeneratePitchfork

/-! ### Planar Vector Field and Critical Variety -/

/-- The three defining polynomials `x + y / 2`, `x - y / 2`, and `y - x²` of the critical
variety of the degenerate pitchfork singularity. -/
def branchPoly : Fin 3 → MvPolynomial (Fin 2) ℝ
  | 0 => MvPolynomial.X 0 + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 1
  | 1 => MvPolynomial.X 0 - MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 1
  | 2 => MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2

@[simp]
theorem branchPoly_zero :
    branchPoly 0 = MvPolynomial.X 0 + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 1 := rfl

@[simp]
theorem branchPoly_one :
    branchPoly 1 = MvPolynomial.X 0 - MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 1 := rfl

@[simp]
theorem branchPoly_two :
    branchPoly 2 = MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 := rfl

/-- Gradient `(∂_x F_i, ∂_y F_i)` of the `i`-th branch polynomial at a point `p ∈ ℝ²`. -/
def branchGrad (i : Fin 3) (p : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (branchPoly i)),
    MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (branchPoly i)))

theorem branchGrad_def (i : Fin 3) (p : ℝ × ℝ) :
    branchGrad i p =
      (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (branchPoly i)),
        MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (branchPoly i))) := rfl

/-- Unperturbed fast planar vector field `X₀(x, y) = ((x + y / 2)(x - y / 2)(y - x²), 0)`. -/
def X0 (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2 / 2) * (p.1 - p.2 / 2) * (p.2 - p.1 ^ 2), 0)

theorem X0_def (p : ℝ × ℝ) :
    X0 p = ((p.1 + p.2 / 2) * (p.1 - p.2 / 2) * (p.2 - p.1 ^ 2), 0) := rfl

@[simp]
theorem X0_fst (p : ℝ × ℝ) :
    (X0 p).1 = (p.1 + p.2 / 2) * (p.1 - p.2 / 2) * (p.2 - p.1 ^ 2) := rfl

@[simp]
theorem X0_snd (p : ℝ × ℝ) : (X0 p).2 = 0 := rfl

/-- Slow perturbation vector field `X₁(x, y) = (-1, -x)`. -/
def X1 (p : ℝ × ℝ) : ℝ × ℝ := (-1, -p.1)

theorem X1_def (p : ℝ × ℝ) : X1 p = (-1, -p.1) := rfl

@[simp]
theorem X1_fst (p : ℝ × ℝ) : (X1 p).1 = -1 := rfl

@[simp]
theorem X1_snd (p : ℝ × ℝ) : (X1 p).2 = -p.1 := rfl

/-- Singularly perturbed planar vector field `X(ε, p) = X₀(p) + ε • X₁(p)`. -/
def X (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := X0 p + ε • X1 p

theorem X_def (ε : ℝ) (p : ℝ × ℝ) : X ε p = X0 p + ε • X1 p := rfl

@[simp]
theorem X_zero (p : ℝ × ℝ) : X 0 p = X0 p := by
  simp [X_def]

theorem X_fst (ε : ℝ) (p : ℝ × ℝ) :
    (X ε p).1 = (p.1 + p.2 / 2) * (p.1 - p.2 / 2) * (p.2 - p.1 ^ 2) - ε := by
  simp only [X_def, Prod.fst_add, Prod.smul_fst, X0_fst, X1_fst, smul_eq_mul]
  ring

theorem X_snd (ε : ℝ) (p : ℝ × ℝ) : (X ε p).2 = -ε * p.1 := by
  simp only [X_def, Prod.snd_add, Prod.smul_snd, X0_snd, X1_snd, smul_eq_mul]
  ring

/-- Tangent vector `(1, 2 x)` to the critical parabola `t ↦ (t, t²)` at `t = x`. -/
def parabolaTangent (x : ℝ) : ℝ × ℝ := (1, 2 * x)

theorem parabolaTangent_def (x : ℝ) : parabolaTangent x = (1, 2 * x) := rfl

@[simp]
theorem parabolaTangent_fst (x : ℝ) : (parabolaTangent x).1 = 1 := rfl

@[simp]
theorem parabolaTangent_snd (x : ℝ) : (parabolaTangent x).2 = 2 * x := rfl

/-- Reduced slow vector field `(-1 / 2, -x)` obtained by projecting `X₁` along the horizontal
fast direction `(1, 0)` onto the tangent line of the parabola `y = x²`. -/
def reducedFlowParabola (x : ℝ) : ℝ × ℝ := (-1 / 2, -x)

theorem reducedFlowParabola_def (x : ℝ) : reducedFlowParabola x = (-1 / 2, -x) := rfl

@[simp]
theorem reducedFlowParabola_fst (x : ℝ) : (reducedFlowParabola x).1 = -1 / 2 := rfl

@[simp]
theorem reducedFlowParabola_snd (x : ℝ) : (reducedFlowParabola x).2 = -x := rfl

/-- Evaluating the product of the three branch polynomials recovers the first component of `X0`. -/
theorem eval_branchPoly_prod (p : ℝ × ℝ) :
    MvPolynomial.eval ![p.1, p.2] (branchPoly 0 * branchPoly 1 * branchPoly 2) = (X0 p).1 := by
  simp only [branchPoly_zero, branchPoly_one, branchPoly_two, map_mul, map_add, map_sub,
    map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    X0_fst]
  ring

/-- All three branches of the critical variety pass through the origin `(0, 0)`. -/
theorem eval_branchPoly_origin (i : Fin 3) :
    MvPolynomial.eval ![(0 : ℝ), 0] (branchPoly i) = 0 := by
  fin_cases i <;>
    simp [branchPoly, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- The critical variety `{p | X0 p = 0}` is the union of the two lines `x = ± y / 2` and the
parabola `y = x²`. -/
theorem X0_eq_zero_iff (p : ℝ × ℝ) :
    X0 p = 0 ↔ p.1 = -p.2 / 2 ∨ p.1 = p.2 / 2 ∨ p.2 = p.1 ^ 2 := by
  rw [X0_def, Prod.mk_eq_zero]
  simp only [and_true, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · rintro (h | h | h)
    · left; left; linarith
    · left; right; linarith
    · right; linarith

@[simp]
theorem branchGrad_zero (p : ℝ × ℝ) : branchGrad 0 p = (1, 1 / 2) := by
  rw [branchGrad_def, branchPoly_zero]
  ext <;> simp [MvPolynomial.pderiv_X]

@[simp]
theorem branchGrad_one (p : ℝ × ℝ) : branchGrad 1 p = (1, -1 / 2) := by
  rw [branchGrad_def, branchPoly_one]
  ext
  · simp [MvPolynomial.pderiv_X]
  · simp [MvPolynomial.pderiv_X]
    ring

@[simp]
theorem branchGrad_two (p : ℝ × ℝ) : branchGrad 2 p = (-2 * p.1, 1) := by
  rw [branchGrad_def, branchPoly_two]
  ext <;> simp [MvPolynomial.pderiv_X]

/-- The three branches intersect pairwise transversely at `(0, 0)`: every pair of distinct branch
gradients at the origin has nonzero `2 × 2` determinant. -/
theorem branchGrad_det_origin_ne_zero {i j : Fin 3} (hij : i ≠ j) :
    (branchGrad i (0, 0)).1 * (branchGrad j (0, 0)).2 -
      (branchGrad i (0, 0)).2 * (branchGrad j (0, 0)).1 ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Along the horizontal fast fiber through `(x, x²)`, the linearization of `(X0 (u, x²)).1` at
`u = x` equals `-2 x³ (1 - x² / 4)`. -/
theorem hasDerivAt_X0_fst_along_parabola (x : ℝ) :
    HasDerivAt (fun u ↦ (X0 (u, x ^ 2)).1) (-2 * x ^ 3 * (1 - x ^ 2 / 4)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u + x ^ 2 / 2) 1 x :=
    (hasDerivAt_id x).add_const (x ^ 2 / 2)
  have h2 : HasDerivAt (fun u : ℝ ↦ u - x ^ 2 / 2) 1 x :=
    (hasDerivAt_id x).sub_const (x ^ 2 / 2)
  have h3 : HasDerivAt (fun u : ℝ ↦ x ^ 2 - u ^ 2) (-(2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_sub (x ^ 2)
  have hprod := (h1.fun_mul h2).fun_mul h3
  have hfn : (fun u ↦ (X0 (u, x ^ 2)).1) =
      fun u ↦ (u + x ^ 2 / 2) * (u - x ^ 2 / 2) * (x ^ 2 - u ^ 2) := rfl
  rw [hfn]
  exact hprod.congr_deriv (by ring)

/-- The parabola branch `y = x²` is attracting for `0 < x < 2`. -/
theorem deriv_X0_fst_along_parabola_neg {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    deriv (fun u ↦ (X0 (u, x ^ 2)).1) x < 0 := by
  rw [(hasDerivAt_X0_fst_along_parabola x).deriv]
  have hxsq : x ^ 2 < 4 := by nlinarith
  have hpos : 0 < 1 - x ^ 2 / 4 := by linarith
  have hcube : 0 < x ^ 3 := pow_pos hx0 3
  nlinarith

/-- The parabola branch `y = x²` is repelling for `-2 < x < 0`. -/
theorem deriv_X0_fst_along_parabola_pos {x : ℝ} (hx2 : -2 < x) (hx0 : x < 0) :
    0 < deriv (fun u ↦ (X0 (u, x ^ 2)).1) x := by
  rw [(hasDerivAt_X0_fst_along_parabola x).deriv]
  have hxsq : x ^ 2 < 4 := by nlinarith
  have hpos : 0 < 1 - x ^ 2 / 4 := by linarith
  have hcube : x ^ 3 < 0 := by nlinarith [sq_pos_of_neg hx0]
  nlinarith

/-- Derivative of the parabola parametrization `t ↦ (t, t²)` at `x`. -/
theorem hasDerivAt_parabola (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t, t ^ 2)) (parabolaTangent x) x := by
  simpa [parabolaTangent_def] using (hasDerivAt_id x).prodMk (hasDerivAt_pow 2 x)

/-- At `(0, 0)`, the perturbation `X1(0, 0) = (-1, 0)` is orthogonal to `∇(y - x²)(0, 0) = (0, 1)`,
hence tangent to the parabola branch. -/
theorem X1_origin_tangent_parabola :
    (branchGrad 2 (0, 0)).1 * (X1 (0, 0)).1 + (branchGrad 2 (0, 0)).2 * (X1 (0, 0)).2 = 0 := by
  simp

/-- At `(0, 0)`, the exterior product `X1(0, 0) ∧ parabolaTangent 0` vanishes. -/
theorem X1_origin_wedge_parabolaTangent :
    (X1 (0, 0)).1 * (parabolaTangent 0).2 - (X1 (0, 0)).2 * (parabolaTangent 0).1 = 0 := by
  simp

/-- At `(0, 0)`, `X1(0, 0)` is transverse to the line `x + y / 2 = 0`. -/
theorem X1_origin_transverse_line0 :
    (branchGrad 0 (0, 0)).1 * (X1 (0, 0)).1 + (branchGrad 0 (0, 0)).2 * (X1 (0, 0)).2 ≠ 0 := by
  simp

/-- At `(0, 0)`, `X1(0, 0)` is transverse to the line `x - y / 2 = 0`. -/
theorem X1_origin_transverse_line1 :
    (branchGrad 1 (0, 0)).1 * (X1 (0, 0)).1 + (branchGrad 1 (0, 0)).2 * (X1 (0, 0)).2 ≠ 0 := by
  simp

/-- Exact oblique projection identity on the parabola `y = x²`: subtracting `(-1 / 2) • (1, 0)`
from `X1(x, x²) = (-1, -x)` yields `(-1 / 2) • (1, 2 x) ∈ T_{(x, x²)} V(y - x²)`. -/
theorem X1_parabola_proj (x : ℝ) :
    X1 (x, x ^ 2) - (-1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) = (-1 / 2 : ℝ) • parabolaTangent x := by
  ext <;> simp <;> ring

/-- Away from `x = 0`, the horizontal projection of `X1(x, x²)` onto `span{(1, 2 x)}` is unique
and determines the reduced flow `reducedFlowParabola x = (-1 / 2, -x)`. -/
theorem X1_parabola_proj_unique {x a b : ℝ} (hx : x ≠ 0)
    (h : X1 (x, x ^ 2) - a • ((1 : ℝ), (0 : ℝ)) = b • parabolaTangent x) :
    a = -1 / 2 ∧ b = -1 / 2 := by
  have h1 : -1 - a = b := by
    simpa [X1_def, parabolaTangent_def] using congrArg Prod.fst h
  have h2 : -x = b * (2 * x) := by
    simpa [X1_def, parabolaTangent_def] using congrArg Prod.snd h
  have hb : b = -1 / 2 := by
    have : (2 * b + 1) * x = 0 := by linarith
    have : 2 * b + 1 = 0 := (mul_eq_zero.mp this).resolve_right hx
    linarith
  exact ⟨by linarith, hb⟩

/-- The reduced vector field along the parabola equals `(-1 / 2) • parabolaTangent x`. -/
theorem reducedFlowParabola_eq_smul_tangent (x : ℝ) :
    reducedFlowParabola x = (-1 / 2 : ℝ) • parabolaTangent x := by
  ext
  · simp
  · simp
    ring

/-- The reduced flow along the parabola has no equilibria anywhere on `ℝ`. -/
theorem reducedFlowParabola_ne_zero (x : ℝ) : reducedFlowParabola x ≠ 0 := by
  intro h
  have h1 : (-1 / 2 : ℝ) = 0 := by simpa [reducedFlowParabola_def] using congrArg Prod.fst h
  norm_num at h1

/-- The smooth extension `(-1 / 2, 0)` of the reduced flow across `x = 0` differs from
`X1(0, 0) = (-1, 0)` (though both point along `(-1, 0)`). -/
theorem reducedFlowParabola_zero_ne_X1_zero : reducedFlowParabola 0 ≠ X1 (0, 0) := by
  intro h
  have h1 : (-1 / 2 : ℝ) = -1 := by
    simpa [reducedFlowParabola_def, X1_def] using congrArg Prod.fst h
  norm_num at h1

/-- The reduced vector field on the parabola extends smoothly (`C^∞`) across `x = 0`. -/
theorem contDiff_reducedFlowParabola : ContDiff ℝ ⊤ reducedFlowParabola := by
  change ContDiff ℝ ⊤ (fun x : ℝ ↦ ((-1 / 2 : ℝ), -x))
  exact contDiff_const.prodMk contDiff_id.neg

/-! ### Weighted Spherical Blow-Up and Appendix B.1 Sign Discrepancy -/

/-- Weighted spherical blow-up map `(r, θ, φ) ↦ (r cos θ sin φ, r² sin θ sin φ, r⁴ cos φ)`. -/
def blowupMap (r θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.cos θ * Real.sin φ, r ^ 2 * Real.sin θ * Real.sin φ, r ^ 4 * Real.cos φ)

theorem blowupMap_def (r θ φ : ℝ) :
    blowupMap r θ φ =
      (r * Real.cos θ * Real.sin φ, r ^ 2 * Real.sin θ * Real.sin φ, r ^ 4 * Real.cos φ) := rfl

/-- Leading radial coefficient `lim_{r → 0} r' / r` of the desingularized blow-up vector field
on the sphere `r = 0`. -/
def rDotCoeff (θ φ : ℝ) : ℝ :=
  -(4 * Real.cos θ * Real.sin φ /
    (-2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11)) *
    (Real.cos θ ^ 4 * Real.sin φ ^ 4 -
      Real.sin θ * Real.cos θ ^ 2 * Real.sin φ ^ 3 +
      Real.sin θ * Real.sin φ * Real.cos φ + Real.cos φ)

theorem rDotCoeff_def (θ φ : ℝ) :
    rDotCoeff θ φ =
      -(4 * Real.cos θ * Real.sin φ /
        (-2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11)) *
        (Real.cos θ ^ 4 * Real.sin φ ^ 4 -
          Real.sin θ * Real.cos θ ^ 2 * Real.sin φ ^ 3 +
          Real.sin θ * Real.sin φ * Real.cos φ + Real.cos φ) := rfl

/-- Azimuthal component `θ̇` of the desingularized weighted spherical blow-up vector field on
the sphere `r = 0`. -/
def thetaDot (θ φ : ℝ) : ℝ :=
  -(2 * Real.sin θ * Real.cos θ ^ 4 * (5 * Real.sin φ + Real.sin (3 * φ)) -
    4 * Real.cos θ ^ 2 * (Real.sin θ ^ 2 * Real.cos (2 * φ) + Real.cos φ +
      4 * Real.cos φ * (Real.cos φ / Real.sin φ) ^ 2) +
    4 * Real.sin θ * (Real.cos (2 * φ) + 3) * (Real.cos φ / Real.sin φ) *
      (1 / Real.sin φ) ^ 2 -
    3 * Real.sin (2 * θ) ^ 2) /
    (2 * (Real.cos (2 * θ) - 8 * (1 / Real.sin φ) ^ 2 + 5))

theorem thetaDot_def (θ φ : ℝ) :
    thetaDot θ φ =
      -(2 * Real.sin θ * Real.cos θ ^ 4 * (5 * Real.sin φ + Real.sin (3 * φ)) -
        4 * Real.cos θ ^ 2 * (Real.sin θ ^ 2 * Real.cos (2 * φ) + Real.cos φ +
          4 * Real.cos φ * (Real.cos φ / Real.sin φ) ^ 2) +
        4 * Real.sin θ * (Real.cos (2 * φ) + 3) * (Real.cos φ / Real.sin φ) *
          (1 / Real.sin φ) ^ 2 -
        3 * Real.sin (2 * θ) ^ 2) /
        (2 * (Real.cos (2 * θ) - 8 * (1 / Real.sin φ) ^ 2 + 5)) := rfl

/-- Polar component `φ̇` of the desingularized weighted spherical blow-up vector field on the
sphere `r = 0`. -/
def phiDot (θ φ : ℝ) : ℝ :=
  -(16 * Real.cos θ * Real.cos φ /
    (-2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11)) *
    (Real.cos θ ^ 4 * Real.sin φ ^ 4 -
      Real.sin θ * Real.cos θ ^ 2 * Real.sin φ ^ 3 +
      Real.sin θ * Real.sin φ * Real.cos φ + Real.cos φ)

theorem phiDot_def (θ φ : ℝ) :
    phiDot θ φ =
      -(16 * Real.cos θ * Real.cos φ /
        (-2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11)) *
        (Real.cos θ ^ 4 * Real.sin φ ^ 4 -
          Real.sin θ * Real.cos θ ^ 2 * Real.sin φ ^ 3 +
          Real.sin θ * Real.sin φ * Real.cos φ + Real.cos φ) := rfl

/-- Chain rule for the weighted spherical blow-up transformation `blowupMap`. -/
theorem hasDerivAt_blowupMap {r θ φ : ℝ → ℝ} {r' θ' φ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ (blowupMap (r s) (θ s) (φ s)).1)
      (r' * Real.cos (θ t) * Real.sin (φ t) -
        r t * θ' * Real.sin (θ t) * Real.sin (φ t) +
        r t * φ' * Real.cos (θ t) * Real.cos (φ t)) t ∧
    HasDerivAt (fun s ↦ (blowupMap (r s) (θ s) (φ s)).2.1)
      (2 * r t * r' * Real.sin (θ t) * Real.sin (φ t) +
        r t ^ 2 * θ' * Real.cos (θ t) * Real.sin (φ t) +
        r t ^ 2 * φ' * Real.sin (θ t) * Real.cos (φ t)) t ∧
    HasDerivAt (fun s ↦ (blowupMap (r s) (θ s) (φ s)).2.2)
      (4 * r t ^ 3 * r' * Real.cos (φ t) - r t ^ 4 * φ' * Real.sin (φ t)) t := by
  have hcosθ : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * θ') t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsinθ : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * θ') t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  have hsinφ : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * φ') t :=
    (Real.hasDerivAt_sin (φ t)).comp t hφ
  have hcosφ : HasDerivAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ t) * φ') t :=
    (Real.hasDerivAt_cos (φ t)).comp t hφ
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun s ↦ (blowupMap (r s) (θ s) (φ s)).1) =
        fun s ↦ r s * Real.cos (θ s) * Real.sin (φ s) := rfl
    rw [hfn]
    exact ((hr.fun_mul hcosθ).fun_mul hsinφ).congr_deriv (by ring)
  · have hr2 : HasDerivAt (fun s ↦ r s ^ 2) (2 * r t ^ (2 - 1) * r') t := hr.fun_pow 2
    have hfn : (fun s ↦ (blowupMap (r s) (θ s) (φ s)).2.1) =
        fun s ↦ r s ^ 2 * Real.sin (θ s) * Real.sin (φ s) := rfl
    rw [hfn]
    exact ((hr2.fun_mul hsinθ).fun_mul hsinφ).congr_deriv (by ring)
  · have hr4 : HasDerivAt (fun s ↦ r s ^ 4) (4 * r t ^ (4 - 1) * r') t := hr.fun_pow 4
    have hfn : (fun s ↦ (blowupMap (r s) (θ s) (φ s)).2.2) =
        fun s ↦ r s ^ 4 * Real.cos (φ s) := rfl
    rw [hfn]
    exact (hr4.fun_mul hcosφ).congr_deriv (by ring)

/-- Pulling back the planar vector field `X` by `blowupMap` and dividing the `(x, y)` components
by `(r⁴, r⁵)` isolates the `r → 0` leading terms. -/
theorem blowup_X_rescaled {r θ φ : ℝ} (hr : r ≠ 0) :
    (X (r ^ 4 * Real.cos φ) (r * Real.cos θ * Real.sin φ, r ^ 2 * Real.sin θ * Real.sin φ)).1 /
        r ^ 4 =
      (Real.cos θ ^ 2 * Real.sin φ ^ 2 - r ^ 2 * Real.sin θ ^ 2 * Real.sin φ ^ 2 / 4) *
        (Real.sin θ * Real.sin φ - Real.cos θ ^ 2 * Real.sin φ ^ 2) - Real.cos φ ∧
    (X (r ^ 4 * Real.cos φ) (r * Real.cos θ * Real.sin φ, r ^ 2 * Real.sin θ * Real.sin φ)).2 /
        r ^ 5 =
      -Real.cos φ * Real.cos θ * Real.sin φ := by
  constructor
  · rw [X_fst]
    field_simp
    ring
  · rw [X_snd]
    field_simp

private theorem phiDot_denom_eq (θ φ : ℝ) :
    -2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11 =
      4 * ((1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_two_mul]
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  nlinarith

/-- The denominator of `phiDot` is bounded below by `4` everywhere. -/
theorem phiDot_denom_ge_four (θ φ : ℝ) :
    4 ≤ -2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11 := by
  rw [phiDot_denom_eq]
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  nlinarith [sq_nonneg (Real.sin θ * Real.sin φ), sq_nonneg (Real.cos φ)]

/-- The denominator of `phiDot` is strictly positive everywhere. -/
theorem phiDot_denom_pos (θ φ : ℝ) :
    0 < -2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11 :=
  lt_of_lt_of_le (by norm_num) (phiDot_denom_ge_four θ φ)

private theorem thetaDot_denom_eq {θ φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    2 * (Real.cos (2 * θ) - 8 * (1 / Real.sin φ) ^ 2 + 5) =
      -((-2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11) /
        Real.sin φ ^ 2) := by
  have hcos2φ : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq φ]
  rw [hcos2φ]
  field_simp
  ring

/-- Away from the poles `sin φ = 0`, the denominator factor of `thetaDot` is strictly negative. -/
theorem thetaDot_denom_neg {θ φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    Real.cos (2 * θ) - 8 * (1 / Real.sin φ) ^ 2 + 5 < 0 := by
  have hS2pos : 0 < Real.sin φ ^ 2 := sq_pos_of_ne_zero hφ
  have hDpos : 0 < -2 * Real.cos (2 * θ) * Real.sin φ ^ 2 + 5 * Real.cos (2 * φ) + 11 :=
    phiDot_denom_pos θ φ
  have hneg : 2 * (Real.cos (2 * θ) - 8 * (1 / Real.sin φ) ^ 2 + 5) < 0 := by
    rw [thetaDot_denom_eq hφ]
    exact neg_lt_zero.mpr (div_pos hDpos hS2pos)
  linarith

private theorem sin_three_mul_eq (φ : ℝ) :
    Real.sin (3 * φ) = 3 * Real.sin φ - 4 * Real.sin φ ^ 3 := by
  have h3 : 3 * φ = 2 * φ + φ := by ring
  rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have hφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  linear_combination 4 * Real.sin φ * hφ

private theorem thetaDot_compact {θ φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    thetaDot θ φ =
      (-2 * Real.sin θ * (Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2) *
          (Real.cos θ ^ 2 * Real.sin φ ^ 2 *
            (Real.sin θ * Real.sin φ - Real.cos θ ^ 2 * Real.sin φ ^ 2) - Real.cos φ) +
        Real.cos θ * (Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) *
          (-Real.cos φ * Real.cos θ * Real.sin φ)) /
        (Real.sin φ * ((1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2)) := by
  have hDpos : 0 < (1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2 := by
    have hD := phiDot_denom_eq θ φ
    linarith [phiDot_denom_pos θ φ]
  have hDne : (1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2 ≠ 0 := hDpos.ne'
  rw [thetaDot_def, thetaDot_denom_eq hφ, phiDot_denom_eq θ φ]
  have hnum :
      Real.sin φ ^ 3 *
        (2 * Real.sin θ * Real.cos θ ^ 4 * (5 * Real.sin φ + Real.sin (3 * φ)) -
          4 * Real.cos θ ^ 2 * (Real.sin θ ^ 2 * Real.cos (2 * φ) + Real.cos φ +
            4 * Real.cos φ * (Real.cos φ / Real.sin φ) ^ 2) +
          4 * Real.sin θ * (Real.cos (2 * φ) + 3) * (Real.cos φ / Real.sin φ) *
            (1 / Real.sin φ) ^ 2 -
          3 * Real.sin (2 * θ) ^ 2) =
      4 * (-2 * Real.sin θ * (Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2) *
          (Real.cos θ ^ 2 * Real.sin φ ^ 2 *
            (Real.sin θ * Real.sin φ - Real.cos θ ^ 2 * Real.sin φ ^ 2) - Real.cos φ) +
        Real.cos θ * (Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) *
          (-Real.cos φ * Real.cos θ * Real.sin φ)) := by
    rw [sin_three_mul_eq, Real.cos_two_mul, Real.sin_two_mul]
    have hφ2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq φ]
    have hφ3 : Real.cos φ ^ 3 = (1 - Real.sin φ ^ 2) * Real.cos φ := by
      linear_combination Real.cos φ * hφ2
    field_simp
    rw [hφ3, hφ2]
    ring
  rw [neg_div_neg_eq, div_div_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) * hnum

/-- For `sin φ ≠ 0`, the triple `(rDotCoeff θ φ, thetaDot θ φ, phiDot θ φ)` is an exact solution
of the `r → 0` weighted spherical blow-up linear system coming from `X₁ = -(1, x)`. -/
theorem blowup_linear_system_minus_eps {θ φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    rDotCoeff θ φ * Real.cos θ * Real.sin φ -
      thetaDot θ φ * Real.sin θ * Real.sin φ +
      phiDot θ φ * Real.cos θ * Real.cos φ =
        Real.cos θ ^ 2 * Real.sin φ ^ 2 *
          (Real.sin θ * Real.sin φ - Real.cos θ ^ 2 * Real.sin φ ^ 2) - Real.cos φ ∧
    2 * rDotCoeff θ φ * Real.sin θ * Real.sin φ +
      thetaDot θ φ * Real.cos θ * Real.sin φ +
      phiDot θ φ * Real.sin θ * Real.cos φ =
        -Real.cos φ * Real.cos θ * Real.sin φ ∧
    4 * rDotCoeff θ φ * Real.cos φ - phiDot θ φ * Real.sin φ = 0 := by
  set R₁ := Real.cos θ ^ 2 * Real.sin φ ^ 2 *
    (Real.sin θ * Real.sin φ - Real.cos θ ^ 2 * Real.sin φ ^ 2) - Real.cos φ
  set R₂ := -Real.cos φ * Real.cos θ * Real.sin φ
  set D := (1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2
  have hDpos : 0 < D := by
    have hD := phiDot_denom_eq θ φ
    linarith [phiDot_denom_pos θ φ]
  have hDne : D ≠ 0 := hDpos.ne'
  have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hlin :
      Real.cos θ * R₁ + Real.sin θ * R₂ =
        -Real.cos θ * (Real.cos θ ^ 4 * Real.sin φ ^ 4 -
          Real.sin θ * Real.cos θ ^ 2 * Real.sin φ ^ 3 +
          Real.sin θ * Real.sin φ * Real.cos φ + Real.cos φ) := by
    simp only [R₁, R₂]
    ring
  have hu : rDotCoeff θ φ = Real.sin φ * (Real.cos θ * R₁ + Real.sin θ * R₂) / D := by
    rw [rDotCoeff_def, phiDot_denom_eq, hlin]
    change -(4 * Real.cos θ * Real.sin φ / (4 * D)) * _ = _
    field_simp
  have hw : phiDot θ φ = 4 * Real.cos φ * (Real.cos θ * R₁ + Real.sin θ * R₂) / D := by
    rw [phiDot_def, phiDot_denom_eq, hlin]
    change -(16 * Real.cos θ * Real.cos φ / (4 * D)) * _ = _
    field_simp
    ring
  have hv : thetaDot θ φ =
      (-2 * Real.sin θ * (Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2) * R₁ +
        Real.cos θ * (Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) * R₂) / (Real.sin φ * D) :=
    thetaDot_compact hφ
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, hv, hw]
    field_simp
    change _ = R₁ * ((1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2)
    linear_combination R₁ * (Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) * hsq
  · rw [hu, hv, hw]
    field_simp
    change _ = R₂ * ((1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2)
    linear_combination R₂ * (Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) * hsq
  · rw [hu, hw]
    ring

/-- Uniqueness of solutions to the `3 × 3` weighted blow-up linear system whenever `sin φ ≠ 0`. -/
theorem blowup_linear_system_unique {θ φ u₁ v₁ w₁ u₂ v₂ w₂ R₁ R₂ : ℝ} (hφ : Real.sin φ ≠ 0)
    (h1₁ : u₁ * Real.cos θ * Real.sin φ - v₁ * Real.sin θ * Real.sin φ +
      w₁ * Real.cos θ * Real.cos φ = R₁)
    (h2₁ : 2 * u₁ * Real.sin θ * Real.sin φ + v₁ * Real.cos θ * Real.sin φ +
      w₁ * Real.sin θ * Real.cos φ = R₂)
    (h3₁ : 4 * u₁ * Real.cos φ - w₁ * Real.sin φ = 0)
    (h1₂ : u₂ * Real.cos θ * Real.sin φ - v₂ * Real.sin θ * Real.sin φ +
      w₂ * Real.cos θ * Real.cos φ = R₁)
    (h2₂ : 2 * u₂ * Real.sin θ * Real.sin φ + v₂ * Real.cos θ * Real.sin φ +
      w₂ * Real.sin θ * Real.cos φ = R₂)
    (h3₂ : 4 * u₂ * Real.cos φ - w₂ * Real.sin φ = 0) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  set du := u₁ - u₂
  set dv := v₁ - v₂
  set dw := w₁ - w₂
  have e1 : du * Real.cos θ * Real.sin φ - dv * Real.sin θ * Real.sin φ +
      dw * Real.cos θ * Real.cos φ = 0 := by linarith
  have e2 : 2 * du * Real.sin θ * Real.sin φ + dv * Real.cos θ * Real.sin φ +
      dw * Real.sin θ * Real.cos φ = 0 := by linarith
  have e3 : 4 * du * Real.cos φ - dw * Real.sin φ = 0 := by linarith
  have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have e4 : du * (1 + Real.sin θ ^ 2) * Real.sin φ + dw * Real.cos φ = 0 := by
    linear_combination Real.cos θ * e1 + Real.sin θ * e2 -
      (du * Real.sin φ + dw * Real.cos φ) * hsq
  have hDpos : 0 < (1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2 := by
    have hD := phiDot_denom_eq θ φ
    linarith [phiDot_denom_pos θ φ]
  have hdw0 : dw = 0 := by
    have hmul : dw * ((1 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) = 0 := by
      linear_combination 4 * Real.cos φ * e4 - (1 + Real.sin θ ^ 2) * Real.sin φ * e3
    exact (mul_eq_zero.mp hmul).resolve_right hDpos.ne'
  have hdu0 : du = 0 := by
    have hmul : du * (1 + Real.sin θ ^ 2) * Real.sin φ = 0 := by
      rw [hdw0, zero_mul, add_zero] at e4
      exact e4
    have h1s : (1 + Real.sin θ ^ 2 : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hφ)).resolve_right h1s
  have hdv0 : dv = 0 := by
    have hmul : dv * Real.sin φ = 0 := by
      rw [hdu0, hdw0] at e1 e2
      linear_combination -Real.sin θ * e1 + Real.cos θ * e2 - dv * Real.sin φ * hsq
    exact (mul_eq_zero.mp hmul).resolve_right hφ
  exact ⟨sub_eq_zero.mp hdu0, sub_eq_zero.mp hdv0, sub_eq_zero.mp hdw0⟩

/-- Exact value `thetaDot 0 (π / 4) = -√2 / 2`. -/
theorem thetaDot_zero_pi_div_four : thetaDot 0 (Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]
    positivity
  rw [thetaDot_compact hsin_ne, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [hsq]
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Exact value `phiDot 0 (π / 4) = -(4 + √2) / 5`. -/
theorem phiDot_zero_pi_div_four : phiDot 0 (Real.pi / 4) = -((4 + Real.sqrt 2) / 5) := by
  rw [phiDot_def, phiDot_denom_eq, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h4 : (Real.sqrt 2 / 2) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    norm_num
  rw [hsq, h4]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **Source Erratum 1 (non-vacuity & refutation of Appendix B.1 lines 43–44)**:
At `(θ, φ) = (0, π / 4)`, the `r → 0` weighted blow-up linear system for the `+ε, +ε x`
equations printed in Appendix B.1 has the unique solution
`(u, v, w) = ((4 - √2) / 20, √2 / 2, (4 - √2) / 5)`, whose angular components strictly disagree
with `(thetaDot 0 (π / 4), phiDot 0 (π / 4)) = (-√2 / 2, -(4 + √2) / 5)`. -/
theorem erratum_appendix_b1_sign_mismatch :
    ∃! p : ℝ × ℝ × ℝ,
      p.1 * Real.cos 0 * Real.sin (Real.pi / 4) -
        p.2.1 * Real.sin 0 * Real.sin (Real.pi / 4) +
        p.2.2 * Real.cos 0 * Real.cos (Real.pi / 4) =
          Real.cos 0 ^ 2 * Real.sin (Real.pi / 4) ^ 2 *
            (Real.sin 0 * Real.sin (Real.pi / 4) - Real.cos 0 ^ 2 * Real.sin (Real.pi / 4) ^ 2) +
            Real.cos (Real.pi / 4) ∧
      2 * p.1 * Real.sin 0 * Real.sin (Real.pi / 4) +
        p.2.1 * Real.cos 0 * Real.sin (Real.pi / 4) +
        p.2.2 * Real.sin 0 * Real.cos (Real.pi / 4) =
          Real.cos (Real.pi / 4) * Real.cos 0 * Real.sin (Real.pi / 4) ∧
      4 * p.1 * Real.cos (Real.pi / 4) - p.2.2 * Real.sin (Real.pi / 4) = 0 ∧
      p.2.1 = Real.sqrt 2 / 2 ∧
      p.2.2 = (4 - Real.sqrt 2) / 5 ∧
      p.2.1 ≠ thetaDot 0 (Real.pi / 4) ∧
      p.2.2 ≠ phiDot 0 (Real.pi / 4) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  refine ⟨((4 - Real.sqrt 2) / 20, Real.sqrt 2 / 2, (4 - Real.sqrt 2) / 5), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
    · simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_four, Real.cos_pi_div_four]
      nlinarith [show Real.sqrt 2 ^ 4 = 4 by nlinarith]
    · simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_four, Real.cos_pi_div_four]
      nlinarith
    · simp only [Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    · rw [thetaDot_zero_pi_div_four]
      linarith
    · rw [phiDot_zero_pi_div_four]
      linarith
  · rintro ⟨u, v, w⟩ ⟨h1, h2, h3, -, -, -, -⟩
    simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_four, Real.cos_pi_div_four] at h1 h2 h3
    have hw : w = 4 * u := by nlinarith
    have hv : v = Real.sqrt 2 / 2 := by nlinarith
    have hu : u = (4 - Real.sqrt 2) / 20 := by
      have h4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith
      nlinarith
    exact Prod.ext hu (Prod.ext hv (by linarith))

/-! ### Equatorial Invariance, Equilibria, and Erratum 2 -/

/-- Equatorial vector field `θ̇` on the invariant equator `φ = π / 2`. -/
def equatorDot (θ : ℝ) : ℝ :=
  -((-3 * Real.sin (2 * θ) ^ 2 + 8 * Real.sin θ * Real.cos θ ^ 4 +
      4 * Real.sin θ ^ 2 * Real.cos θ ^ 2) /
    (2 * (Real.cos (2 * θ) - 3)))

theorem equatorDot_def (θ : ℝ) :
    equatorDot θ =
      -((-3 * Real.sin (2 * θ) ^ 2 + 8 * Real.sin θ * Real.cos θ ^ 4 +
          4 * Real.sin θ ^ 2 * Real.cos θ ^ 2) /
        (2 * (Real.cos (2 * θ) - 3))) := rfl

/-- The equator `φ = π / 2` is invariant under the blown-up flow: `phiDot θ (π / 2) = 0`. -/
@[simp]
theorem phiDot_pi_div_two (θ : ℝ) : phiDot θ (Real.pi / 2) = 0 := by
  simp [phiDot_def]

/-- Restriction of `thetaDot` to the equator `φ = π / 2` recovers `equatorDot`. -/
@[simp]
theorem thetaDot_pi_div_two (θ : ℝ) : thetaDot θ (Real.pi / 2) = equatorDot θ := by
  rw [thetaDot_def, equatorDot_def]
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  have h3 : 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 := by ring
  rw [h2, h3, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_pi, Real.sin_add_pi_div_two,
    Real.cos_pi]
  ring

/-- Simplified factored form of `equatorDot`. -/
theorem equatorDot_eq_simplified (θ : ℝ) :
    equatorDot θ =
      2 * Real.sin θ * Real.cos θ ^ 2 * (Real.cos θ ^ 2 - Real.sin θ) /
        (1 + Real.sin θ ^ 2) := by
  rw [equatorDot_def, Real.sin_two_mul, Real.cos_two_mul]
  have hsq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hden : 2 * (2 * Real.cos θ ^ 2 - 1 - 3) = -4 * (1 + Real.sin θ ^ 2) := by linarith
  have hpos : (1 + Real.sin θ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [hden]
  field_simp
  ring

/-- Symmetry of the equatorial vector field under `θ ↦ π - θ`. -/
theorem equatorDot_pi_sub (θ : ℝ) : equatorDot (Real.pi - θ) = equatorDot θ := by
  simp [equatorDot_eq_simplified, Real.sin_pi_sub, Real.cos_pi_sub]

private theorem cos_sq_sub_sin_eq (θ : ℝ) :
    Real.cos θ ^ 2 - Real.sin θ =
      -(Real.sin θ - Real.goldenRatio⁻¹) * (Real.sin θ + Real.goldenRatio) := by
  have hsq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hadd : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
  have hmul : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
  rw [hsq, Real.inv_goldenRatio]
  linear_combination Real.sin θ * hadd + hmul

/-- Complete characterization of equilibria of `equatorDot` on `ℝ`. -/
theorem equatorDot_eq_zero_iff (θ : ℝ) :
    equatorDot θ = 0 ↔
      Real.sin θ = 0 ∨ Real.cos θ = 0 ∨ Real.sin θ = Real.goldenRatio⁻¹ := by
  rw [equatorDot_eq_simplified]
  have hden : (1 + Real.sin θ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  simp only [hden, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff]
  have hpos : Real.sin θ + Real.goldenRatio ≠ 0 := by
    have h1 : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have h2 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
    linarith
  rw [cos_sq_sub_sin_eq]
  simp only [mul_eq_zero, neg_eq_zero, sub_eq_zero, hpos, or_false, or_assoc]

/-- The golden-ratio equilibrium `arcsin φ⁻¹` lies strictly in `(0, π / 2)`. -/
theorem arcsin_inv_goldenRatio_mem_Ioo :
    Real.arcsin Real.goldenRatio⁻¹ ∈ Set.Ioo 0 (Real.pi / 2) := by
  have h0 : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have h1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  refine ⟨?_, ?_⟩
  · rw [Real.arcsin_pos]
    exact h0
  · rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) h1 le_rfl

/-- The reflected golden-ratio equilibrium `π - arcsin φ⁻¹` lies strictly in `(π / 2, π)`. -/
theorem pi_sub_arcsin_inv_goldenRatio_mem_Ioo :
    Real.pi - Real.arcsin Real.goldenRatio⁻¹ ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  have h := arcsin_inv_goldenRatio_mem_Ioo
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Classification of equilibria of `equatorDot` on the open semicircle `(0, π)`: the pole
`π / 2` and the two parabola equilibria `arcsin φ⁻¹` and `π - arcsin φ⁻¹`. -/
theorem equatorDot_eq_zero_iff_Ioo {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    equatorDot θ = 0 ↔
      θ = Real.pi / 2 ∨
      θ = Real.arcsin Real.goldenRatio⁻¹ ∨
      θ = Real.pi - Real.arcsin Real.goldenRatio⁻¹ := by
  rw [equatorDot_eq_zero_iff]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hinv_le : Real.goldenRatio⁻¹ ≤ 1 :=
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
  have hinv_ge : -1 ≤ Real.goldenRatio⁻¹ := by
    linarith [inv_pos.mpr Real.goldenRatio_pos]
  constructor
  · rintro (hsin | hcos | hsin)
    · exact absurd hsin hsin_pos.ne'
    · left
      have : Real.cos θ = Real.cos (Real.pi / 2) := by simpa using hcos
      exact Real.injOn_cos ⟨h0.le, hπ.le⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        this
    · right
      rcases le_or_gt θ (Real.pi / 2) with hle | hgt
      · left
        have hmem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], hle⟩
        exact (Real.arcsin_eq_of_sin_eq hsin hmem).symm
      · right
        have hmem : Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith, by linarith⟩
        have hsin' : Real.sin (Real.pi - θ) = Real.goldenRatio⁻¹ := by
          rw [Real.sin_pi_sub, hsin]
        have heq := (Real.arcsin_eq_of_sin_eq hsin' hmem).symm
        linarith
  · rintro (rfl | rfl | rfl)
    · right; left; exact Real.cos_pi_div_two
    · right; right; exact Real.sin_arcsin hinv_ge hinv_le
    · right; right
      rw [Real.sin_pi_sub]
      exact Real.sin_arcsin hinv_ge hinv_le

/-- `θ = arcsin φ⁻¹` is an equatorial equilibrium. -/
theorem equatorDot_arcsin_inv_goldenRatio :
    equatorDot (Real.arcsin Real.goldenRatio⁻¹) = 0 := by
  have h := arcsin_inv_goldenRatio_mem_Ioo
  rw [equatorDot_eq_zero_iff_Ioo h.1 (by linarith [h.2, Real.pi_pos])]
  right; left; rfl

/-- `θ = π - arcsin φ⁻¹` is an equatorial equilibrium. -/
theorem equatorDot_pi_sub_arcsin_inv_goldenRatio :
    equatorDot (Real.pi - Real.arcsin Real.goldenRatio⁻¹) = 0 := by
  rw [equatorDot_pi_sub]
  exact equatorDot_arcsin_inv_goldenRatio

/-- Exact arctangent form of the parabola equilibrium: `arcsin φ⁻¹ = arctan (1 / √φ)`. -/
theorem arcsin_inv_goldenRatio_eq_arctan :
    Real.arcsin Real.goldenRatio⁻¹ = Real.arctan (1 / Real.sqrt Real.goldenRatio) := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h0 : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hpos
  have h1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  rw [Real.arcsin_eq_arctan ⟨by linarith, h1⟩]
  congr 1
  have hsub : 1 - (Real.goldenRatio⁻¹) ^ 2 = Real.goldenRatio⁻¹ := by
    rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
    ring
  rw [hsub, Real.sqrt_inv, div_inv_eq_mul, one_div]
  have hsqrt_ne : Real.sqrt Real.goldenRatio ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  apply mul_right_cancel₀ hsqrt_ne
  rw [mul_assoc, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', inv_mul_cancel₀ hsqrt_ne]

/-- On `(0, π)`, `equatorDot θ > 0` whenever `cos θ ≠ 0` and `sin θ < φ⁻¹`. -/
theorem equatorDot_pos_of_sin_lt {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi)
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ < Real.goldenRatio⁻¹) :
    0 < equatorDot θ := by
  rw [equatorDot_eq_simplified, cos_sq_sub_sin_eq]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hcos_pos : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
  have hden : 0 < 1 + Real.sin θ ^ 2 := by positivity
  have hdiff : 0 < -(Real.sin θ - Real.goldenRatio⁻¹) * (Real.sin θ + Real.goldenRatio) :=
    mul_pos (by linarith) (by linarith [Real.goldenRatio_pos])
  exact div_pos (mul_pos (mul_pos (by positivity) hcos_pos) hdiff) hden

/-- On `(0, π)`, `equatorDot θ < 0` whenever `cos θ ≠ 0` and `φ⁻¹ < sin θ`. -/
theorem equatorDot_neg_of_sin_gt {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi)
    (hcos : Real.cos θ ≠ 0) (hsin : Real.goldenRatio⁻¹ < Real.sin θ) :
    equatorDot θ < 0 := by
  rw [equatorDot_eq_simplified, cos_sq_sub_sin_eq]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hcos_pos : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
  have hden : 0 < 1 + Real.sin θ ^ 2 := by positivity
  have hdiff : -(Real.sin θ - Real.goldenRatio⁻¹) * (Real.sin θ + Real.goldenRatio) < 0 := by
    have hpos : 0 < (Real.sin θ - Real.goldenRatio⁻¹) * (Real.sin θ + Real.goldenRatio) :=
      mul_pos (by linarith) (by linarith [Real.goldenRatio_pos])
    linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by positivity) hcos_pos) hdiff) hden

/-- **Source Erratum 2 (strict positivity at `arctan (1 / φ)`)**:
The angle `arctan (1 / φ)` stated in `arXiv:2304.10822v2` is not an equilibrium of
`equatorDot`; in fact, `0 < equatorDot (arctan (1 / φ))`. -/
theorem erratum_equatorDot_arctan_inv_goldenRatio_pos :
    0 < equatorDot (Real.arctan (1 / Real.goldenRatio)) := by
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have htpos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hφpos
  have h0 : 0 < Real.arctan (1 / Real.goldenRatio) := Real.arctan_pos.mpr (by positivity)
  have hπ2 : Real.arctan (1 / Real.goldenRatio) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two (1 / Real.goldenRatio)
  have hcos : Real.cos (Real.arctan (1 / Real.goldenRatio)) ≠ 0 :=
    (Real.cos_arctan_pos _).ne'
  refine equatorDot_pos_of_sin_lt h0 (by linarith [Real.pi_pos]) hcos ?_
  rw [Real.sin_arctan, one_div]
  have hsqrt_gt : 1 < Real.sqrt (1 + Real.goldenRatio⁻¹ ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    have : 0 < Real.goldenRatio⁻¹ ^ 2 := sq_pos_of_pos htpos
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 + Real.goldenRatio⁻¹ ^ 2) := by linarith
  rw [div_lt_iff₀ hsqrt_pos]
  nlinarith

/-- **Source Erratum 2**: `arctan (1 / φ)` is not an equilibrium of `equatorDot`. -/
theorem erratum_equatorDot_arctan_inv_goldenRatio_ne_zero :
    equatorDot (Real.arctan (1 / Real.goldenRatio)) ≠ 0 :=
  erratum_equatorDot_arctan_inv_goldenRatio_pos.ne'

/-- **Source Erratum 2**: `π - arctan (1 / φ)` is not an equilibrium of `equatorDot`. -/
theorem erratum_equatorDot_pi_sub_arctan_inv_goldenRatio_ne_zero :
    equatorDot (Real.pi - Real.arctan (1 / Real.goldenRatio)) ≠ 0 := by
  rw [equatorDot_pi_sub]
  exact erratum_equatorDot_arctan_inv_goldenRatio_ne_zero

/-! ### Reflection Symmetry Across the Meridian `θ = π / 2` -/

private theorem sin_two_mul_pi_sub (θ : ℝ) :
    Real.sin (2 * (Real.pi - θ)) = -Real.sin (2 * θ) := by
  have h : 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ := by ring
  rw [h, Real.sin_two_pi_sub]

private theorem cos_two_mul_pi_sub (θ : ℝ) :
    Real.cos (2 * (Real.pi - θ)) = Real.cos (2 * θ) := by
  have h : 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ := by ring
  rw [h, Real.cos_two_pi_sub]

/-- `thetaDot` is invariant under reflection `θ ↦ π - θ` across the meridian `θ = π / 2`. -/
theorem thetaDot_pi_sub (θ φ : ℝ) : thetaDot (Real.pi - θ) φ = thetaDot θ φ := by
  rw [thetaDot_def, thetaDot_def, Real.sin_pi_sub, Real.cos_pi_sub, sin_two_mul_pi_sub,
    cos_two_mul_pi_sub]
  ring

/-- `phiDot` changes sign under reflection `θ ↦ π - θ` across the meridian `θ = π / 2`. -/
theorem phiDot_pi_sub (θ φ : ℝ) : phiDot (Real.pi - θ) φ = -phiDot θ φ := by
  rw [phiDot_def, phiDot_def, Real.sin_pi_sub, Real.cos_pi_sub, cos_two_mul_pi_sub]
  ring

/-- `rDotCoeff` changes sign under reflection `θ ↦ π - θ` across the meridian `θ = π / 2`. -/
theorem rDotCoeff_pi_sub (θ φ : ℝ) : rDotCoeff (Real.pi - θ) φ = -rDotCoeff θ φ := by
  rw [rDotCoeff_def, rDotCoeff_def, Real.sin_pi_sub, Real.cos_pi_sub, cos_two_mul_pi_sub]
  ring

/-- Reflection symmetry of `thetaDot` in translated meridian coordinates `θ = π / 2 ± δ`. -/
theorem thetaDot_reflect (δ φ : ℝ) :
    thetaDot (Real.pi / 2 - δ) φ = thetaDot (Real.pi / 2 + δ) φ := by
  have h : Real.pi / 2 + δ = Real.pi - (Real.pi / 2 - δ) := by ring
  rw [h, thetaDot_pi_sub]

/-- Reflection antisymmetry of `phiDot` in translated meridian coordinates `θ = π / 2 ± δ`. -/
theorem phiDot_reflect (δ φ : ℝ) :
    phiDot (Real.pi / 2 - δ) φ = -phiDot (Real.pi / 2 + δ) φ := by
  have h : Real.pi / 2 + δ = Real.pi - (Real.pi / 2 - δ) := by ring
  rw [h, phiDot_pi_sub, neg_neg]

/-- Along the meridian `θ = π / 2`, the polar velocity `phiDot` vanishes identically. -/
@[simp]
theorem phiDot_meridian (φ : ℝ) : phiDot (Real.pi / 2) φ = 0 := by
  simp [phiDot_def]

/-- Along the meridian `θ = π / 2`, the radial coefficient `rDotCoeff` vanishes identically. -/
@[simp]
theorem rDotCoeff_meridian (φ : ℝ) : rDotCoeff (Real.pi / 2) φ = 0 := by
  simp [rDotCoeff_def]

/-- Along the meridian `θ = π / 2` away from the poles (`sin φ ≠ 0`), `thetaDot` simplifies to
`cos φ / sin φ`. -/
theorem thetaDot_meridian {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    thetaDot (Real.pi / 2) φ = Real.cos φ / Real.sin φ := by
  rw [thetaDot_compact hφ, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hpos : Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2 ≠ 0 := by
    have hsq : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    nlinarith [sq_nonneg (Real.cos φ)]
  have hpos' : (1 + (1 : ℝ) ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2 ≠ 0 := by
    have : (1 + (1 : ℝ) ^ 2) * Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2 =
        2 * (Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2) := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero hpos
  field_simp
  ring

/-- On the upper hemisphere `0 < φ < π / 2`, the blown-up flow crosses the meridian `θ = π / 2`
transversely in the increasing `θ` direction (`0 < thetaDot (π / 2) φ`, moving from the
attracting parabola equilibrium `arcsin φ⁻¹ < π / 2` toward the repelling parabola equilibrium
`π - arcsin φ⁻¹ > π / 2`). -/
theorem thetaDot_meridian_pos {φ : ℝ} (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    0 < thetaDot (Real.pi / 2) φ := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  rw [thetaDot_meridian hsin.ne']
  exact div_pos hcos hsin

/-- Time-reversing reflection symmetry of integral curves across the meridian `θ = π / 2`: if
`(θ, φ)` is a solution of `(θ̇, φ̇) = (thetaDot, phiDot)` on `I`, then
`(t ↦ π - θ (-t), t ↦ φ (-t))` is a solution on `-I`. -/
theorem integralCurve_reflect_meridian {I : Set ℝ} {θ φ : ℝ → ℝ}
    (hθ : ∀ t ∈ I, HasDerivAt θ (thetaDot (θ t) (φ t)) t)
    (hφ : ∀ t ∈ I, HasDerivAt φ (phiDot (θ t) (φ t)) t) :
    (∀ t ∈ Neg.neg ⁻¹' I,
      HasDerivAt (fun s ↦ Real.pi - θ (-s))
        (thetaDot (Real.pi - θ (-t)) (φ (-t))) t) ∧
    (∀ t ∈ Neg.neg ⁻¹' I,
      HasDerivAt (fun s ↦ φ (-s))
        (phiDot (Real.pi - θ (-t)) (φ (-t))) t) := by
  constructor
  · intro t ht
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hcomp : HasDerivAt (fun s ↦ θ (-s)) (thetaDot (θ (-t)) (φ (-t)) * (-1)) t :=
      (hθ (-t) ht).comp t hneg
    have hsub := hcomp.const_sub Real.pi
    convert hsub using 1
    rw [thetaDot_pi_sub]
    ring
  · intro t ht
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hcomp : HasDerivAt (fun s ↦ φ (-s)) (phiDot (θ (-t)) (φ (-t)) * (-1)) t :=
      (hφ (-t) ht).comp t hneg
    convert hcomp using 1
    rw [phiDot_pi_sub]
    ring

/-- If an integral curve `(θ, φ)` crosses the meridian `θ = π / 2` at `t = 0`, its reflected
curve `(t ↦ π - θ (-t), t ↦ φ (-t))` satisfies the same initial condition at `t = 0`. -/
theorem integralCurve_reflect_meridian_init {θ φ : ℝ → ℝ} (h0 : θ 0 = Real.pi / 2) :
    Real.pi - θ (-0) = θ 0 ∧ φ (-0) = φ 0 := by
  simp only [neg_zero, h0, and_true]
  ring

end Papers.arxiv_2304_10822.DegeneratePitchfork

end

end
