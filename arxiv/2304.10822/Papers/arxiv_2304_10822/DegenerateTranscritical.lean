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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Degenerate Transcritical Singularity and Spherical Blow-Up

This module formalizes the degenerate transcritical singularity example from Bonetto and
Jardón-Kojakhmetov (`arXiv:2304.10822v2`), including the planar vector field, pairwise
transversality of its four critical branches, stability exchange along the canard branch
`y = x / 2`, exact invariance of the line `y = x / 2`, the desingularized spherical blow-up
equations, equatorial invariance and equilibria, and the invariant canard geodesic meridian.

## Main declarations

* `branchPoly`, `unperturbedPoly`, `X0`, `X1`, `X`: the four linear factors, unperturbed
  polynomial, unperturbed vector field, perturbation vector field, and perturbed system.
* `X0_eq_zero_iff`: characterization of the critical variety as the union of four lines.
* `branchPoly_grad_det_ne_zero`: pairwise transversality of the four branch gradients at `(0, 0)`.
* `hasDerivAt_X0_fst_x`, `canardBranch_attracting`, `canardBranch_repelling`: normal derivative
  `(3 / 8) * x ^ 3` along `y = x / 2`, negative for `x < 0` and positive for `x > 0`.
* `branchTangent`, `wedge2`, `wedge2_X1_branchTangent_eq_zero_iff`: tangency of `X1 (0, 0)`
  exclusively to the branch `y = x / 2`.
* `canardCurve`, `hasDerivAt_canardCurve`: exact invariance of `y = x / 2` under the flow of `X ε`.
* `thetaDot`, `phiDot`, `rDotCoeff`, `phiDot_denom_pos`, `blowup_pullback`: exact verification of
  the desingularized spherical blow-up pullback.
* `equatorDot`, `phiDot_pi_div_two`, `thetaDot_pi_div_two`, `equatorDot_eq_factored`,
  `equatorDot_eq_zero_iff`: equatorial invariance and full characterization of the ten equilibria.
* `thetaDot_arctan_half`, `thetaDot_neg_pi_add_arctan_half`, `phiDot_arctan_half_pos`,
  `phiDot_neg_pi_add_arctan_half_neg`: invariance and direction of flow along the canard meridian.
* `neg_pi_add_arctan_half_eq`, `thetaDot_pi_sub_arctan_half_ne_zero`,
  `erratum_appendix_b1_endpoints_mismatch`: verification of the Appendix B.1 endpoint discrepancy.

## Source correspondence

* Section 2 (`sec:examples`), equations `(eq:x0_transcritical)` and `(eq:x1_transcritical)`,
  Remark on invariance of `y = x / 2`, and Figure 4c (`fig:mult_transcritical`).
* Appendix B.1 (`sec:blowup_examples`), equations `(eq:bu_transcritical)` and
  `(eq:equator_transcritical)`.

## Formalization Notes

In Appendix B.1 (`sec:blowup_examples`, line 38 of `appendix.tex` in `arXiv:2304.10822v2`), the
text states that setting `θ = -π + arctan(1 / 2)` in `(eq:bu_transcritical)` gives the canard
connection between the points `±(π - arctan(1 / 2))`. While the minus-sign point
`-(π - arctan(1 / 2)) = -π + arctan(1 / 2)` lies on the invariant meridian and is congruent
modulo `2 * π` to `π + arctan(1 / 2)`, the plus-sign point `π - arctan(1 / 2)` does not lie on
this meridian (`thetaDot (π - arctan(1 / 2)) (π / 4) ≠ 0`). The antipodal endpoint on the
invariant meridian is instead `θ = arctan(1 / 2)`, matching the Figure 4 caption in Section 2.
-/

public section

namespace Papers.arxiv_2304_10822.DegenerateTranscritical

open MvPolynomial

/-! ### Planar Vector Field and Critical Variety -/

/-- The four linear polynomial factors defining the four critical lines through `(0, 0)`:
`y - x`, `y + x`, `y - x / 2`, and `y + x / 2`. -/
noncomputable def branchPoly (i : Fin 4) : MvPolynomial (Fin 2) ℝ :=
  match i with
  | 0 => MvPolynomial.X 1 - MvPolynomial.X 0
  | 1 => MvPolynomial.X 1 + MvPolynomial.X 0
  | 2 => MvPolynomial.X 1 - MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0
  | 3 => MvPolynomial.X 1 + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0

@[simp]
theorem branchPoly_zero : branchPoly 0 = MvPolynomial.X 1 - MvPolynomial.X 0 := by rfl

@[simp]
theorem branchPoly_one : branchPoly 1 = MvPolynomial.X 1 + MvPolynomial.X 0 := by rfl

@[simp]
theorem branchPoly_two :
    branchPoly 2 = MvPolynomial.X 1 - MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 := by rfl

@[simp]
theorem branchPoly_three :
    branchPoly 3 = MvPolynomial.X 1 + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 := by rfl

/-- The unperturbed quartic polynomial `(y - x)(y + x)(y - x / 2)(y + x / 2)`. -/
noncomputable def unperturbedPoly : MvPolynomial (Fin 2) ℝ :=
  branchPoly 0 * branchPoly 1 * branchPoly 2 * branchPoly 3

theorem unperturbedPoly_def :
    unperturbedPoly = branchPoly 0 * branchPoly 1 * branchPoly 2 * branchPoly 3 := by rfl

/-- `unperturbedPoly` is the product of the four linear branch polynomials. -/
theorem unperturbedPoly_eq_prod : unperturbedPoly = ∏ i : Fin 4, branchPoly i := by
  rw [unperturbedPoly_def, Fin.prod_univ_four]

/-- The unperturbed planar vector field
`X0 (x, y) = ((y - x)(y + x)(y - x / 2)(y + x / 2), 0)`. -/
noncomputable def X0 (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.2 - p.1) * (p.2 + p.1) * (p.2 - p.1 / 2) * (p.2 + p.1 / 2), 0)

theorem X0_def (p : ℝ × ℝ) :
    X0 p = ((p.2 - p.1) * (p.2 + p.1) * (p.2 - p.1 / 2) * (p.2 + p.1 / 2), 0) := by rfl

@[simp]
theorem X0_fst (p : ℝ × ℝ) :
    (X0 p).1 = (p.2 - p.1) * (p.2 + p.1) * (p.2 - p.1 / 2) * (p.2 + p.1 / 2) := by rfl

@[simp]
theorem X0_snd (p : ℝ × ℝ) : (X0 p).2 = 0 := by rfl

/-- Evaluating `unperturbedPoly` at `p = (x, y)` yields the first component of `X0 p`. -/
theorem eval_unperturbedPoly (p : ℝ × ℝ) :
    MvPolynomial.eval ![p.1, p.2] unperturbedPoly = (X0 p).1 := by
  simp only [unperturbedPoly_def, branchPoly_zero, branchPoly_one, branchPoly_two,
    branchPoly_three, map_mul, map_sub, map_add, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, X0_fst]
  ring

/-- The constant perturbation vector field `X1 (x, y) = (1, 1 / 2)`. -/
noncomputable def X1 (_p : ℝ × ℝ) : ℝ × ℝ := (1, 1 / 2)

theorem X1_def (p : ℝ × ℝ) : X1 p = (1, 1 / 2) := by rfl

@[simp]
theorem X1_fst (p : ℝ × ℝ) : (X1 p).1 = 1 := by rfl

@[simp]
theorem X1_snd (p : ℝ × ℝ) : (X1 p).2 = 1 / 2 := by rfl

/-- The singularly perturbed planar vector field `X ε = X0 + ε • X1`. -/
noncomputable def X (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := X0 p + ε • X1 p

theorem X_def (ε : ℝ) (p : ℝ × ℝ) : X ε p = X0 p + ε • X1 p := by rfl

@[simp]
theorem X_fst (ε : ℝ) (p : ℝ × ℝ) : (X ε p).1 = (X0 p).1 + ε := by
  simp [X_def]

@[simp]
theorem X_snd (ε : ℝ) (p : ℝ × ℝ) : (X ε p).2 = ε / 2 := by
  simp [X_def, div_eq_mul_inv]

/-- The critical variety `X0 p = 0` is the union of the four lines `y = ±x` and `y = ±x / 2`. -/
theorem X0_eq_zero_iff (p : ℝ × ℝ) :
    X0 p = 0 ↔ p.2 = p.1 ∨ p.2 = -p.1 ∨ p.2 = p.1 / 2 ∨ p.2 = -p.1 / 2 := by
  simp only [Prod.ext_iff, X0_fst, X0_snd, Prod.fst_zero, Prod.snd_zero, and_true, mul_eq_zero]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl (by linarith)))
    · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)

/-- Partial derivatives of the four branch polynomials with respect to `x` (`0`) and `y` (`1`). -/
private lemma pderiv_zero_branchPoly_eval (v : Fin 2 → ℝ) :
    (MvPolynomial.eval v (MvPolynomial.pderiv 0 (branchPoly 0)) = -1) ∧
    (MvPolynomial.eval v (MvPolynomial.pderiv 0 (branchPoly 1)) = 1) ∧
    (MvPolynomial.eval v (MvPolynomial.pderiv 0 (branchPoly 2)) = -(1 / 2 : ℝ)) ∧
    (MvPolynomial.eval v (MvPolynomial.pderiv 0 (branchPoly 3)) = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [branchPoly, pderiv_X]

private lemma pderiv_one_branchPoly_eval (i : Fin 4) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (MvPolynomial.pderiv 1 (branchPoly i)) = 1 := by
  fin_cases i <;> simp [branchPoly, pderiv_X]

/-- The gradients of any two distinct critical branches are linearly independent at `(0, 0)`,
so the four critical lines intersect pairwise transversely at the origin. -/
theorem branchPoly_grad_det_ne_zero {i j : Fin 4} (hij : i ≠ j) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv 0 (branchPoly i)) *
      MvPolynomial.eval 0 (MvPolynomial.pderiv 1 (branchPoly j)) -
    MvPolynomial.eval 0 (MvPolynomial.pderiv 1 (branchPoly i)) *
      MvPolynomial.eval 0 (MvPolynomial.pderiv 0 (branchPoly j)) ≠ 0 := by
  have h0 := pderiv_zero_branchPoly_eval 0
  rw [pderiv_one_branchPoly_eval j 0, pderiv_one_branchPoly_eval i 0]
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Along the canard branch `y = x / 2`, the horizontal partial derivative of `(X0 (u, x / 2)).1`
with respect to `u` at `u = x` equals `(3 / 8) * x ^ 3`. -/
theorem hasDerivAt_X0_fst_x (x : ℝ) :
    HasDerivAt (fun u ↦ (X0 (u, x / 2)).1) ((3 / 8 : ℝ) * x ^ 3) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ x / 2 - u) (-1) x := by
    simpa using (hasDerivAt_const x (x / 2)).fun_sub (hasDerivAt_id x)
  have h2 : HasDerivAt (fun u : ℝ ↦ x / 2 + u) 1 x := by
    simpa using (hasDerivAt_const x (x / 2)).fun_add (hasDerivAt_id x)
  have h3 : HasDerivAt (fun u : ℝ ↦ x / 2 - u / 2) (-(1 / 2 : ℝ)) x := by
    simpa using (hasDerivAt_const x (x / 2)).fun_sub ((hasDerivAt_id x).div_const 2)
  have h4 : HasDerivAt (fun u : ℝ ↦ x / 2 + u / 2) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_const x (x / 2)).fun_add ((hasDerivAt_id x).div_const 2)
  have hprod := ((h1.fun_mul h2).fun_mul h3).fun_mul h4
  have hfun : (fun u : ℝ ↦ (X0 (u, x / 2)).1) =
      fun u : ℝ ↦ (x / 2 - u) * (x / 2 + u) * (x / 2 - u / 2) * (x / 2 + u / 2) := by
    funext u
    exact X0_fst (u, x / 2)
  rw [hfun]
  convert hprod using 1
  ring

/-- The derivative of `u ↦ (X0 (u, x / 2)).1` at `x` is `(3 / 8) * x ^ 3`. -/
theorem deriv_X0_fst_x (x : ℝ) :
    deriv (fun u ↦ (X0 (u, x / 2)).1) x = (3 / 8 : ℝ) * x ^ 3 :=
  (hasDerivAt_X0_fst_x x).deriv

/-- For `x < 0`, the canard branch `y = x / 2` is normally attracting under the fast flow. -/
theorem canardBranch_attracting {x : ℝ} (hx : x < 0) :
    deriv (fun u ↦ (X0 (u, x / 2)).1) x < 0 := by
  rw [deriv_X0_fst_x]
  have hx3 : x ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hx
  linarith

/-- For `x > 0`, the canard branch `y = x / 2` is normally repelling under the fast flow. -/
theorem canardBranch_repelling {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun u ↦ (X0 (u, x / 2)).1) x := by
  rw [deriv_X0_fst_x]
  positivity

/-- Tangent vector generators of the four critical lines at `(0, 0)`. -/
noncomputable def branchTangent (i : Fin 4) : ℝ × ℝ :=
  match i with
  | 0 => (1, 1)
  | 1 => (1, -1)
  | 2 => (1, 1 / 2)
  | 3 => (1, -(1 / 2))

@[simp]
theorem branchTangent_zero : branchTangent 0 = (1, 1) := by rfl

@[simp]
theorem branchTangent_one : branchTangent 1 = (1, -1) := by rfl

@[simp]
theorem branchTangent_two : branchTangent 2 = (1, 1 / 2) := by rfl

@[simp]
theorem branchTangent_three : branchTangent 3 = (1, -(1 / 2)) := by rfl

/-- Each `branchTangent i` is orthogonal to the gradient of `branchPoly i` at `(0, 0)`,
so it spans the tangent space `T_{(0, 0)} V(branchPoly i)`. -/
theorem branchTangent_orth_grad (i : Fin 4) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv 0 (branchPoly i)) * (branchTangent i).1 +
    MvPolynomial.eval 0 (MvPolynomial.pderiv 1 (branchPoly i)) * (branchTangent i).2 = 0 := by
  have h0 := pderiv_zero_branchPoly_eval 0
  rw [pderiv_one_branchPoly_eval i 0]
  fin_cases i <;> simp_all

/-- The two-dimensional exterior product (determinant) `u₁ v₂ - u₂ v₁` on `ℝ × ℝ`. -/
noncomputable def wedge2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

theorem wedge2_def (u v : ℝ × ℝ) : wedge2 u v = u.1 * v.2 - u.2 * v.1 := by rfl

/-- The perturbation vector `X1 (0, 0) = (1, 1 / 2)` is tangent to the critical branch `i`
if and only if `i = 2` (the branch `y = x / 2`). -/
theorem wedge2_X1_branchTangent_eq_zero_iff (i : Fin 4) :
    wedge2 (X1 (0, 0)) (branchTangent i) = 0 ↔ i = 2 := by
  fin_cases i <;> simp [wedge2_def, X1_def, branchTangent] <;> norm_num

/-- `X1 (0, 0)` satisfies the tangency condition `X1(0, 0) ∧ T_{(0, 0)} V(y - x / 2) = 0`. -/
theorem wedge2_X1_canard_branch : wedge2 (X1 (0, 0)) (branchTangent 2) = 0 :=
  (wedge2_X1_branchTangent_eq_zero_iff 2).2 rfl

/-- `X1 (0, 0)` is transverse to the other three critical branches `i ≠ 2`. -/
theorem wedge2_X1_other_branches_ne_zero {i : Fin 4} (hi : i ≠ 2) :
    wedge2 (X1 (0, 0)) (branchTangent i) ≠ 0 := by
  rwa [ne_eq, wedge2_X1_branchTangent_eq_zero_iff]

/-- The exact canard trajectory `γ_ε(t) = (ε t, ε t / 2)` along the invariant line `y = x / 2`. -/
noncomputable def canardCurve (ε t : ℝ) : ℝ × ℝ := (ε * t, ε * t / 2)

theorem canardCurve_def (ε t : ℝ) : canardCurve ε t = (ε * t, ε * t / 2) := by rfl

@[simp]
theorem canardCurve_fst (ε t : ℝ) : (canardCurve ε t).1 = ε * t := by rfl

@[simp]
theorem canardCurve_snd (ε t : ℝ) : (canardCurve ε t).2 = ε * t / 2 := by rfl

/-- Every point of `canardCurve ε` lies on the critical branch `y = x / 2`. -/
theorem canardCurve_mem_branch (ε t : ℝ) :
    (canardCurve ε t).2 = (canardCurve ε t).1 / 2 := by rfl

/-- The unperturbed vector field `X0` vanishes identically along `canardCurve ε`. -/
theorem X0_canardCurve (ε t : ℝ) : X0 (canardCurve ε t) = 0 :=
  (X0_eq_zero_iff _).2 (Or.inr (Or.inr (Or.inl (canardCurve_mem_branch ε t))))

/-- For every `ε : ℝ`, `canardCurve ε` is an exact solution of the perturbed system `X ε`,
confirming exact invariance of the line `y = x / 2`. -/
theorem hasDerivAt_canardCurve (ε t : ℝ) :
    HasDerivAt (canardCurve ε) (X ε (canardCurve ε t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  have h2 : HasDerivAt (fun s : ℝ ↦ ε * s / 2) (ε / 2) t := by
    simpa using h1.div_const 2
  have hpair : HasDerivAt (canardCurve ε) (ε, ε / 2) t := h1.prodMk h2
  convert hpair using 1
  ext
  · simp [X0_canardCurve]
  · simp

/-! ### Spherical Blow-Up -/

/-- The angular `θ`-component of the desingularized vector field on the blow-up sphere. -/
noncomputable def thetaDot (θ φ : ℝ) : ℝ :=
  (1 / 16 : ℝ) *
    (Real.sin θ * (6 * Real.cos (2 * θ) - 5 * (Real.cos (4 * θ) + 1)) * Real.sin φ ^ 3 +
      8 * (Real.cos φ / Real.sin φ) * (Real.cos θ - 2 * Real.sin θ))

theorem thetaDot_def (θ φ : ℝ) :
    thetaDot θ φ =
      (1 / 16 : ℝ) *
        (Real.sin θ * (6 * Real.cos (2 * θ) - 5 * (Real.cos (4 * θ) + 1)) * Real.sin φ ^ 3 +
          8 * (Real.cos φ / Real.sin φ) * (Real.cos θ - 2 * Real.sin θ)) := by rfl

/-- The polar `φ`-component of the desingularized vector field on the blow-up sphere. -/
noncomputable def phiDot (θ φ : ℝ) : ℝ :=
  (Real.cos φ / (6 * Real.cos (2 * φ) + 10)) *
    (Real.cos θ * (-6 * Real.cos (2 * θ) + 5 * Real.cos (4 * θ) + 5) * Real.sin φ ^ 4 +
      8 * Real.cos φ * (Real.sin θ + 2 * Real.cos θ))

theorem phiDot_def (θ φ : ℝ) :
    phiDot θ φ =
      (Real.cos φ / (6 * Real.cos (2 * φ) + 10)) *
        (Real.cos θ * (-6 * Real.cos (2 * θ) + 5 * Real.cos (4 * θ) + 5) * Real.sin φ ^ 4 +
          8 * Real.cos φ * (Real.sin θ + 2 * Real.cos θ)) := by rfl

/-- The radial coefficient `ṙ / r^4` in the spherical blow-up
`x = r cos θ sin φ`, `y = r sin θ sin φ`, `ε = r^4 cos φ`, determined by `ε̇ = 0`. -/
noncomputable def rDotCoeff (θ φ : ℝ) : ℝ :=
  (Real.sin φ / (4 * (6 * Real.cos (2 * φ) + 10))) *
    (Real.cos θ * (-6 * Real.cos (2 * θ) + 5 * Real.cos (4 * θ) + 5) * Real.sin φ ^ 4 +
      8 * Real.cos φ * (Real.sin θ + 2 * Real.cos θ))

theorem rDotCoeff_def (θ φ : ℝ) :
    rDotCoeff θ φ =
      (Real.sin φ / (4 * (6 * Real.cos (2 * φ) + 10))) *
        (Real.cos θ * (-6 * Real.cos (2 * θ) + 5 * Real.cos (4 * θ) + 5) * Real.sin φ ^ 4 +
          8 * Real.cos φ * (Real.sin θ + 2 * Real.cos θ)) := by rfl

/-- The denominator `6 cos(2φ) + 10` of `phiDot` and `rDotCoeff` is strictly positive everywhere. -/
theorem phiDot_denom_pos (φ : ℝ) : 0 < 6 * Real.cos (2 * φ) + 10 := by
  have h : -1 ≤ Real.cos (2 * φ) := Real.neg_one_le_cos (2 * φ)
  linarith

private lemma trig_poly_eq (θ : ℝ) :
    -6 * Real.cos (2 * θ) + 5 * Real.cos (4 * θ) + 5 =
      16 * (Real.sin θ ^ 2 - Real.cos θ ^ 2) * (Real.sin θ ^ 2 - Real.cos θ ^ 2 / 4) := by
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    have := Real.cos_two_mul (2 * θ)
    have hmul : 2 * (2 * θ) = 4 * θ := by ring
    rwa [hmul] at this
  have h2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [h4, h2]
  nlinarith [hpyth]

private lemma phi_denom_eq (φ : ℝ) :
    6 * Real.cos (2 * φ) + 10 = 4 * (Real.sin φ ^ 2 + 4 * Real.cos φ ^ 2) := by
  have h2 : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := Real.cos_two_mul' φ
  have hpyth : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  rw [h2]
  linarith

private lemma blowup_radial_eq (θ φ : ℝ) :
    rDotCoeff θ φ * Real.sin φ + phiDot θ φ * Real.cos φ =
      (1 / 16 : ℝ) *
        (Real.cos θ * (-6 * Real.cos (2 * θ) + 5 * Real.cos (4 * θ) + 5) * Real.sin φ ^ 4 +
          8 * Real.cos φ * (Real.sin θ + 2 * Real.cos θ)) := by
  have hden : 6 * Real.cos (2 * φ) + 10 ≠ 0 := ne_of_gt (phiDot_denom_pos φ)
  have hph := phi_denom_eq φ
  rw [rDotCoeff_def, phiDot_def]
  field_simp [hden]
  rw [hph]
  ring

private lemma blowup_eps_eq (θ φ : ℝ) :
    4 * rDotCoeff θ φ * Real.cos φ - phiDot θ φ * Real.sin φ = 0 := by
  have hden : 6 * Real.cos (2 * φ) + 10 ≠ 0 := ne_of_gt (phiDot_denom_pos φ)
  rw [rDotCoeff_def, phiDot_def]
  field_simp [hden]
  ring

/-- Exact spherical blow-up pullback: if `(r, θ, φ)` satisfies the blown-up ODE
`ṙ = r^4 rDotCoeff(θ, φ)`, `θ̇ = r^3 thetaDot(θ, φ)`, `φ̇ = r^3 phiDot(θ, φ)` at a point where
`sin(φ t) ≠ 0`, then `x = r cos θ sin φ`, `y = r sin θ sin φ`, `ε = r^4 cos φ` satisfies the
original three-dimensional singularly perturbed system `(ẋ, ẏ, ε̇)`. -/
theorem blowup_pullback {r θ φ : ℝ → ℝ} {t : ℝ}
    (hsin : Real.sin (φ t) ≠ 0)
    (hr : HasDerivAt r (r t ^ 4 * rDotCoeff (θ t) (φ t)) t)
    (hθ : HasDerivAt θ (r t ^ 3 * thetaDot (θ t) (φ t)) t)
    (hφ : HasDerivAt φ (r t ^ 3 * phiDot (θ t) (φ t)) t) :
    let x := fun s ↦ r s * Real.cos (θ s) * Real.sin (φ s)
    let y := fun s ↦ r s * Real.sin (θ s) * Real.sin (φ s)
    let ε := fun s ↦ r s ^ 4 * Real.cos (φ s)
    HasDerivAt x
      ((y t - x t) * (y t + x t) * (y t - x t / 2) * (y t + x t / 2) + ε t) t ∧
    HasDerivAt y (ε t / 2) t ∧
    HasDerivAt ε 0 t := by
  dsimp only
  have hcosθ : HasDerivAt (fun s ↦ Real.cos (θ s))
      (-Real.sin (θ t) * (r t ^ 3 * thetaDot (θ t) (φ t))) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsinθ : HasDerivAt (fun s ↦ Real.sin (θ s))
      (Real.cos (θ t) * (r t ^ 3 * thetaDot (θ t) (φ t))) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  have hsinφ : HasDerivAt (fun s ↦ Real.sin (φ s))
      (Real.cos (φ t) * (r t ^ 3 * phiDot (θ t) (φ t))) t :=
    (Real.hasDerivAt_sin (φ t)).comp t hφ
  have hcosφ : HasDerivAt (fun s ↦ Real.cos (φ s))
      (-Real.sin (φ t) * (r t ^ 3 * phiDot (θ t) (φ t))) t :=
    (Real.hasDerivAt_cos (φ t)).comp t hφ
  have hr4 : HasDerivAt (fun s ↦ r s ^ 4)
      (4 * r t ^ 3 * (r t ^ 4 * rDotCoeff (θ t) (φ t))) t := by
    simpa [Nat.cast_ofNat] using hr.fun_pow 4
  have hrad := blowup_radial_eq (θ t) (φ t)
  have heps := blowup_eps_eq (θ t) (φ t)
  have htrig := trig_poly_eq (θ t)
  have hpyth := Real.sin_sq_add_cos_sq (θ t)
  have htheta_mul : Real.sin (φ t) * thetaDot (θ t) (φ t) =
      (1 / 16 : ℝ) *
        (Real.sin (θ t) * (6 * Real.cos (2 * θ t) - 5 * (Real.cos (4 * θ t) + 1)) *
            Real.sin (φ t) ^ 4 +
          8 * Real.cos (φ t) * (Real.cos (θ t) - 2 * Real.sin (θ t))) := by
    rw [thetaDot_def]
    field_simp [hsin]
  refine ⟨?_, ?_, ?_⟩
  · have hx := (hr.fun_mul hcosθ).fun_mul hsinφ
    convert hx using 1
    have hx_alg :
        (r t ^ 4 * rDotCoeff (θ t) (φ t) * Real.cos (θ t) +
            r t * (-Real.sin (θ t) * (r t ^ 3 * thetaDot (θ t) (φ t)))) * Real.sin (φ t) +
          r t * Real.cos (θ t) * (Real.cos (φ t) * (r t ^ 3 * phiDot (θ t) (φ t))) =
        r t ^ 4 *
          ((rDotCoeff (θ t) (φ t) * Real.sin (φ t) + phiDot (θ t) (φ t) * Real.cos (φ t)) *
              Real.cos (θ t) -
            Real.sin (φ t) * thetaDot (θ t) (φ t) * Real.sin (θ t)) := by
      ring
    rw [hx_alg, hrad, htheta_mul]
    have hcomb :
        (1 / 16 : ℝ) *
            (Real.cos (θ t) * (-6 * Real.cos (2 * θ t) + 5 * Real.cos (4 * θ t) + 5) *
                Real.sin (φ t) ^ 4 +
              8 * Real.cos (φ t) * (Real.sin (θ t) + 2 * Real.cos (θ t))) *
            Real.cos (θ t) -
          (1 / 16 : ℝ) *
            (Real.sin (θ t) * (6 * Real.cos (2 * θ t) - 5 * (Real.cos (4 * θ t) + 1)) *
                Real.sin (φ t) ^ 4 +
              8 * Real.cos (φ t) * (Real.cos (θ t) - 2 * Real.sin (θ t))) *
            Real.sin (θ t) =
        ((1 / 16 : ℝ) * (-6 * Real.cos (2 * θ t) + 5 * Real.cos (4 * θ t) + 5) *
              Real.sin (φ t) ^ 4 +
            Real.cos (φ t)) * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by
      ring
    rw [hcomb, hpyth, mul_one, htrig]
    ring
  · have hy := (hr.fun_mul hsinθ).fun_mul hsinφ
    convert hy using 1
    have hy_alg :
        (r t ^ 4 * rDotCoeff (θ t) (φ t) * Real.sin (θ t) +
            r t * (Real.cos (θ t) * (r t ^ 3 * thetaDot (θ t) (φ t)))) * Real.sin (φ t) +
          r t * Real.sin (θ t) * (Real.cos (φ t) * (r t ^ 3 * phiDot (θ t) (φ t))) =
        r t ^ 4 *
          ((rDotCoeff (θ t) (φ t) * Real.sin (φ t) + phiDot (θ t) (φ t) * Real.cos (φ t)) *
              Real.sin (θ t) +
            Real.sin (φ t) * thetaDot (θ t) (φ t) * Real.cos (θ t)) := by
      ring
    rw [hy_alg, hrad, htheta_mul]
    have hcomb :
        (1 / 16 : ℝ) *
            (Real.cos (θ t) * (-6 * Real.cos (2 * θ t) + 5 * Real.cos (4 * θ t) + 5) *
                Real.sin (φ t) ^ 4 +
              8 * Real.cos (φ t) * (Real.sin (θ t) + 2 * Real.cos (θ t))) *
            Real.sin (θ t) +
          (1 / 16 : ℝ) *
            (Real.sin (θ t) * (6 * Real.cos (2 * θ t) - 5 * (Real.cos (4 * θ t) + 1)) *
                Real.sin (φ t) ^ 4 +
              8 * Real.cos (φ t) * (Real.cos (θ t) - 2 * Real.sin (θ t))) *
            Real.cos (θ t) =
        (Real.cos (φ t) / 2) * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by
      ring
    rw [hcomb, hpyth, mul_one]
    ring
  · have hε := hr4.fun_mul hcosφ
    convert hε using 1
    have hε_alg :
        4 * r t ^ 3 * (r t ^ 4 * rDotCoeff (θ t) (φ t)) * Real.cos (φ t) +
          r t ^ 4 * (-Real.sin (φ t) * (r t ^ 3 * phiDot (θ t) (φ t))) =
        r t ^ 7 * (4 * rDotCoeff (θ t) (φ t) * Real.cos (φ t) -
          phiDot (θ t) (φ t) * Real.sin (φ t)) := by
      ring
    rw [hε_alg, heps, mul_zero]

/-! ### Equatorial Invariance and Equilibria -/

/-- The angular vector field on the invariant equator `φ = π / 2`. -/
noncomputable def equatorDot (θ : ℝ) : ℝ :=
  -(1 / 16 : ℝ) * Real.sin θ * (-6 * Real.cos (2 * θ) + 5 * Real.cos (4 * θ) + 5)

theorem equatorDot_def (θ : ℝ) :
    equatorDot θ =
      -(1 / 16 : ℝ) * Real.sin θ * (-6 * Real.cos (2 * θ) + 5 * Real.cos (4 * θ) + 5) := by rfl

/-- The equator `φ = π / 2` is invariant under the desingularized blow-up flow (`phiDot = 0`). -/
theorem phiDot_pi_div_two (θ : ℝ) : phiDot θ (Real.pi / 2) = 0 := by
  simp [phiDot_def, Real.cos_pi_div_two]

/-- On the equator `φ = π / 2`, `thetaDot` reduces to `equatorDot`. -/
theorem thetaDot_pi_div_two (θ : ℝ) : thetaDot θ (Real.pi / 2) = equatorDot θ := by
  rw [thetaDot_def, equatorDot_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- Factored trigonometric form of `equatorDot`. -/
theorem equatorDot_eq_factored (θ : ℝ) :
    equatorDot θ =
      -Real.sin θ * (Real.sin θ ^ 2 - Real.cos θ ^ 2) * (Real.sin θ ^ 2 - Real.cos θ ^ 2 / 4) := by
  rw [equatorDot_def, trig_poly_eq]
  ring

/-- Complete characterization of the equilibria on the equator `φ = π / 2`. -/
theorem equatorDot_eq_zero_iff (θ : ℝ) :
    equatorDot θ = 0 ↔
      Real.sin θ = 0 ∨ Real.sin θ ^ 2 = Real.cos θ ^ 2 ∨ 4 * Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
  rw [equatorDot_eq_factored]
  simp only [mul_eq_zero, neg_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)

private lemma cos_arctan_half : Real.cos (Real.arctan (1 / 2)) = 2 / Real.sqrt 5 := by
  rw [Real.cos_arctan]
  have h1 : (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
  rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, one_div_div]

private lemma sin_arctan_half : Real.sin (Real.arctan (1 / 2)) = 1 / Real.sqrt 5 := by
  rw [Real.sin_arctan]
  have h1 : (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
  rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  ring

private lemma sin_neg_pi_add_arctan_half :
    Real.sin (-Real.pi + Real.arctan (1 / 2)) = -(1 / Real.sqrt 5) := by
  rw [show -Real.pi + Real.arctan (1 / 2) = -(Real.pi - Real.arctan (1 / 2)) by ring,
    Real.sin_neg, Real.sin_pi_sub, sin_arctan_half]

private lemma cos_neg_pi_add_arctan_half :
    Real.cos (-Real.pi + Real.arctan (1 / 2)) = -(2 / Real.sqrt 5) := by
  rw [show -Real.pi + Real.arctan (1 / 2) = -(Real.pi - Real.arctan (1 / 2)) by ring,
    Real.cos_neg, Real.cos_pi_sub, cos_arctan_half]

/-- Equatorial equilibrium at `θ = 0`. -/
theorem equatorDot_zero : equatorDot 0 = 0 :=
  (equatorDot_eq_zero_iff 0).2 (Or.inl Real.sin_zero)

/-- Equatorial equilibrium at `θ = π`. -/
theorem equatorDot_pi : equatorDot Real.pi = 0 :=
  (equatorDot_eq_zero_iff Real.pi).2 (Or.inl Real.sin_pi)

/-- Equatorial equilibrium at `θ = π / 4`. -/
theorem equatorDot_pi_div_four : equatorDot (Real.pi / 4) = 0 := by
  rw [equatorDot_eq_zero_iff]
  exact Or.inr (Or.inl (by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]))

/-- Equatorial equilibrium at `θ = -π / 4`. -/
theorem equatorDot_neg_pi_div_four : equatorDot (-(Real.pi / 4)) = 0 := by
  rw [equatorDot_eq_zero_iff]
  exact Or.inr (Or.inl (by simp [Real.sin_pi_div_four, Real.cos_pi_div_four]))

/-- Equatorial equilibrium at `θ = 3 * π / 4`. -/
theorem equatorDot_three_pi_div_four : equatorDot (3 * Real.pi / 4) = 0 := by
  rw [equatorDot_eq_zero_iff]
  have h3 : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
  rw [h3, Real.sin_pi_sub, Real.cos_pi_sub]
  exact Or.inr (Or.inl (by simp [Real.sin_pi_div_four, Real.cos_pi_div_four]))

/-- Equatorial equilibrium at `θ = -(3 * π / 4)`. -/
theorem equatorDot_neg_three_pi_div_four : equatorDot (-(3 * Real.pi / 4)) = 0 := by
  rw [equatorDot_eq_zero_iff]
  have h3 : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
  rw [Real.sin_neg, Real.cos_neg, h3, Real.sin_pi_sub, Real.cos_pi_sub]
  exact Or.inr (Or.inl (by simp [Real.sin_pi_div_four, Real.cos_pi_div_four]))

/-- Equatorial equilibrium at `θ = arctan(1 / 2)`. -/
theorem equatorDot_arctan_half : equatorDot (Real.arctan (1 / 2)) = 0 := by
  rw [equatorDot_eq_zero_iff]
  exact Or.inr (Or.inr (by rw [sin_arctan_half, cos_arctan_half]; ring))

/-- Equatorial equilibrium at `θ = -arctan(1 / 2)`. -/
theorem equatorDot_neg_arctan_half : equatorDot (-Real.arctan (1 / 2)) = 0 := by
  rw [equatorDot_eq_zero_iff]
  exact Or.inr (Or.inr (by rw [Real.sin_neg, Real.cos_neg, sin_arctan_half, cos_arctan_half]; ring))

/-- Equatorial equilibrium at `θ = π - arctan(1 / 2)`. -/
theorem equatorDot_pi_sub_arctan_half : equatorDot (Real.pi - Real.arctan (1 / 2)) = 0 := by
  rw [equatorDot_eq_zero_iff]
  rw [Real.sin_pi_sub, Real.cos_pi_sub, sin_arctan_half, cos_arctan_half]
  exact Or.inr (Or.inr (by ring))

/-- Equatorial equilibrium at `θ = -(π - arctan(1 / 2))`. -/
theorem equatorDot_neg_pi_sub_arctan_half : equatorDot (-(Real.pi - Real.arctan (1 / 2))) = 0 := by
  rw [equatorDot_eq_zero_iff]
  rw [Real.sin_neg, Real.cos_neg, Real.sin_pi_sub, Real.cos_pi_sub, sin_arctan_half,
    cos_arctan_half]
  exact Or.inr (Or.inr (by ring))

/-! ### Invariant Canard Geodesic Meridian and Erratum Verification -/

private lemma trig_poly_arctan_half :
    -6 * Real.cos (2 * Real.arctan (1 / 2)) + 5 * Real.cos (4 * Real.arctan (1 / 2)) + 5 = 0 := by
  rw [trig_poly_eq, sin_arctan_half, cos_arctan_half]
  ring

private lemma trig_poly_neg_pi_add_arctan_half :
    -6 * Real.cos (2 * (-Real.pi + Real.arctan (1 / 2))) +
      5 * Real.cos (4 * (-Real.pi + Real.arctan (1 / 2))) + 5 = 0 := by
  rw [trig_poly_eq, sin_neg_pi_add_arctan_half, cos_neg_pi_add_arctan_half]
  ring

/-- The half-meridian `θ = arctan(1 / 2)` is invariant under the blown-up flow (`thetaDot = 0`). -/
theorem thetaDot_arctan_half (φ : ℝ) : thetaDot (Real.arctan (1 / 2)) φ = 0 := by
  rw [thetaDot_def]
  have h1 : 6 * Real.cos (2 * Real.arctan (1 / 2)) -
      5 * (Real.cos (4 * Real.arctan (1 / 2)) + 1) = 0 := by
    linarith [trig_poly_arctan_half]
  have h2 : Real.cos (Real.arctan (1 / 2)) - 2 * Real.sin (Real.arctan (1 / 2)) = 0 := by
    rw [cos_arctan_half, sin_arctan_half]
    ring
  rw [h1, h2]
  ring

/-- The antipodal half-meridian `θ = -π + arctan(1 / 2)` is invariant under the blown-up flow
(`thetaDot = 0`). -/
theorem thetaDot_neg_pi_add_arctan_half (φ : ℝ) :
    thetaDot (-Real.pi + Real.arctan (1 / 2)) φ = 0 := by
  rw [thetaDot_def]
  have h1 : 6 * Real.cos (2 * (-Real.pi + Real.arctan (1 / 2))) -
      5 * (Real.cos (4 * (-Real.pi + Real.arctan (1 / 2))) + 1) = 0 := by
    linarith [trig_poly_neg_pi_add_arctan_half]
  have h2 : Real.cos (-Real.pi + Real.arctan (1 / 2)) -
      2 * Real.sin (-Real.pi + Real.arctan (1 / 2)) = 0 := by
    rw [cos_neg_pi_add_arctan_half, sin_neg_pi_add_arctan_half]
    ring
  rw [h1, h2]
  ring

/-- Closed form of `phiDot` along the half-meridian `θ = arctan(1 / 2)`. -/
theorem phiDot_arctan_half (φ : ℝ) :
    phiDot (Real.arctan (1 / 2)) φ =
      8 * Real.sqrt 5 * Real.cos φ ^ 2 / (6 * Real.cos (2 * φ) + 10) := by
  rw [phiDot_def, trig_poly_arctan_half, sin_arctan_half, cos_arctan_half]
  have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : 1 / Real.sqrt 5 + 2 * (2 / Real.sqrt 5) = Real.sqrt 5 := by
    field_simp [h5]
    linarith [hsq]
  rw [mul_zero, zero_mul, zero_add, hsum]
  ring

/-- Closed form of `phiDot` along the half-meridian `θ = -π + arctan(1 / 2)`. -/
theorem phiDot_neg_pi_add_arctan_half (φ : ℝ) :
    phiDot (-Real.pi + Real.arctan (1 / 2)) φ =
      -(8 * Real.sqrt 5 * Real.cos φ ^ 2 / (6 * Real.cos (2 * φ) + 10)) := by
  rw [phiDot_def, trig_poly_neg_pi_add_arctan_half, sin_neg_pi_add_arctan_half,
    cos_neg_pi_add_arctan_half]
  have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : -(1 / Real.sqrt 5) + 2 * -(2 / Real.sqrt 5) = -Real.sqrt 5 := by
    field_simp [h5]
    linarith [hsq]
  rw [mul_zero, zero_mul, zero_add, hsum]
  ring

/-- Along the repelling half-meridian `θ = arctan(1 / 2)`, `phiDot` is strictly positive for
`0 ≤ φ < π / 2`, so the trajectory flows from the north pole `φ = 0` to the repelling equatorial
equilibrium at `θ = arctan(1 / 2)`. -/
theorem phiDot_arctan_half_pos {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < Real.pi / 2) :
    0 < phiDot (Real.arctan (1 / 2)) φ := by
  rw [phiDot_arctan_half]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  have hden : 0 < 6 * Real.cos (2 * φ) + 10 := phiDot_denom_pos φ
  positivity

/-- Along the attracting half-meridian `θ = -π + arctan(1 / 2)`, `phiDot` is strictly negative for
`0 ≤ φ < π / 2`, so the trajectory flows from the attracting equatorial equilibrium at
`θ = -π + arctan(1 / 2)` toward the north pole `φ = 0`. -/
theorem phiDot_neg_pi_add_arctan_half_neg {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < Real.pi / 2) :
    phiDot (-Real.pi + Real.arctan (1 / 2)) φ < 0 := by
  rw [phiDot_neg_pi_add_arctan_half, ← phiDot_arctan_half]
  linarith [phiDot_arctan_half_pos hφ0 hφ]

/-- The minus-sign endpoint `-(π - arctan(1 / 2))` of `±(π - arctan(1 / 2))` equals the
invariant meridian angle `-π + arctan(1 / 2)`. -/
theorem neg_pi_add_arctan_half_eq :
    -(Real.pi - Real.arctan (1 / 2)) = -Real.pi + Real.arctan (1 / 2) := by
  ring

/-- The plus-sign endpoint `θ = π - arctan(1 / 2)` does not define an invariant meridian of the
blown-up system: `thetaDot (π - arctan(1 / 2)) (π / 4) ≠ 0`. -/
theorem thetaDot_pi_sub_arctan_half_ne_zero :
    thetaDot (Real.pi - Real.arctan (1 / 2)) (Real.pi / 4) ≠ 0 := by
  rw [thetaDot_def]
  have hpoly :
      -6 * Real.cos (2 * (Real.pi - Real.arctan (1 / 2))) +
        5 * Real.cos (4 * (Real.pi - Real.arctan (1 / 2))) + 5 = 0 := by
    rw [trig_poly_eq, Real.sin_pi_sub, Real.cos_pi_sub, sin_arctan_half, cos_arctan_half]
    ring
  have htrig : 6 * Real.cos (2 * (Real.pi - Real.arctan (1 / 2))) -
      5 * (Real.cos (4 * (Real.pi - Real.arctan (1 / 2))) + 1) = 0 := by
    linarith [hpoly]
  rw [htrig, mul_zero, zero_mul, zero_add, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_sub, Real.sin_pi_sub, cos_arctan_half, sin_arctan_half]
  have hsqrt2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
  rw [div_self hsqrt2]
  have hsqrt5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hval : (1 / 16 : ℝ) * (8 * 1 * (-(2 / Real.sqrt 5) - 2 * (1 / Real.sqrt 5))) =
      -(2 / Real.sqrt 5) := by ring
  rw [hval]
  exact neg_ne_zero.2 (div_ne_zero (by norm_num) hsqrt5)

/-- Verification of the endpoint discrepancy in Appendix B.1 (`sec:blowup_examples`, line 38 of
`appendix.tex`): while `-(π - arctan(1 / 2)) = -π + arctan(1 / 2)` lies on the invariant canard
meridian, the plus-sign point `π - arctan(1 / 2)` is not invariant under the blown-up flow
(`thetaDot ≠ 0` at `φ = π / 4`), whereas the antipodal endpoint `arctan(1 / 2)` is invariant and
receives the geodesic connection from `-π + arctan(1 / 2)` across the north pole `φ = 0`. -/
theorem erratum_appendix_b1_endpoints_mismatch :
    -(Real.pi - Real.arctan (1 / 2)) = -Real.pi + Real.arctan (1 / 2) ∧
    thetaDot (Real.pi - Real.arctan (1 / 2)) (Real.pi / 4) ≠ 0 ∧
    (∀ φ : ℝ, thetaDot (-Real.pi + Real.arctan (1 / 2)) φ = 0) ∧
    (∀ φ : ℝ, thetaDot (Real.arctan (1 / 2)) φ = 0) :=
  ⟨neg_pi_add_arctan_half_eq, thetaDot_pi_sub_arctan_half_ne_zero,
    thetaDot_neg_pi_add_arctan_half, thetaDot_arctan_half⟩

end Papers.arxiv_2304_10822.DegenerateTranscritical

end
