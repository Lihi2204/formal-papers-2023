module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Boundary Basis Cubics and Shen's Compact Legendre Polynomial Basis

Formalization of the piecewise cubic boundary space `W₁` (Section 3.1.1 and Appendix A.1) and
Shen's compact Legendre polynomial basis for the homogeneous fourth-order boundary spaces
`X_{(a,b)}` and `X_{N(a,b)}` (Section 3.1.1 and Section 3.1.2) of Pei Zhang, Yanli Wang, and
Zhennan Zhou, *A spectral method for a Fokker-Planck equation in neuroscience with applications
in neural networks with learning rules* (`arXiv:2305.00275v1`), proved under standard Lean axioms:

- Piecewise cubic basis functions `basisG1`, `basisG2`, `basisG3` of `W₁` (Appendix A.1,
  Eqs. (3.5)–(3.10)), endpoint and one-sided reset derivatives, and verification of the reset-jump
  sign discrepancy in Eq. (3.2) (`basisG3_jump_sign_discrepancy`).
- Homogeneous polynomial spaces `homogPolySubmodule` (`X_{(a,b)}`) and `truncHomogPolySubmodule`
  (`X_{N(a,b)}`), quartic divisibility `(X - C a)² (X - C b)² ∣ p`, minimum degree `≥ 4`, and
  dimension `finrank = N`.
- Shen's compact Legendre polynomials `shenRefPoly`, `scaledLegendre`, and `shenIntervalPoly`,
  with `shenBasis` forming a `Module.Basis` of `truncHomogPolySubmodule N a b`.

## Main declarations

- `Papers.arxiv_2305_00275.basisG1`, `Papers.arxiv_2305_00275.basisG2`,
  `Papers.arxiv_2305_00275.basisG3`, `Papers.arxiv_2305_00275.w1Expansion`,
  `Papers.arxiv_2305_00275.w1Subspace`,
  `Papers.arxiv_2305_00275.basisG3_jump_sign_discrepancy`.
- `Papers.arxiv_2305_00275.homogPolySubmodule`,
  `Papers.arxiv_2305_00275.truncHomogPolySubmodule`,
  `Papers.arxiv_2305_00275.mem_homogPolySubmodule_iff_quartic_dvd`,
  `Papers.arxiv_2305_00275.four_le_natDegree_of_mem_homogPolySubmodule`,
  `Papers.arxiv_2305_00275.finrank_truncHomogPolySubmodule`.
- `Papers.arxiv_2305_00275.shenRefPoly`, `Papers.arxiv_2305_00275.scaledLegendre`,
  `Papers.arxiv_2305_00275.shenIntervalPoly`, `Papers.arxiv_2305_00275.shenBasis`,
  `Papers.arxiv_2305_00275.span_shenIntervalPoly_eq_truncHomogPolySubmodule`.

## Source correspondence

- `scheme.tex`:
  - Eq. (3.2) (`\label{boudary_condition}`, line 23): `basisG3_jump_sign_discrepancy`.
  - Eqs. (3.4)–(3.9) (`\label{eq:w1_expansion}`, lines 52–121): `basisG1`, `basisG2`, `basisG3`,
    `derivWithin_basisG1`, `derivWithin_basisG2`, `derivWithin_basisG3`, `w1Expansion`,
    `w1Subspace`.
  - Eqs. (3.11)–(3.15) (`\label{eq:X_ab}`, lines 142–160) and Eq. (3.23) (`\label{eq:X_N}`,
    line 244): `homogPolySubmodule`, `truncHomogPolySubmodule`, `shenRefPoly`, `scaledLegendre`,
    `shenIntervalPoly`, `shenBasis`.
- `appendix.tex`:
  - Appendix A.1 (`\label{app:basis}`, lines 10–25): `basisG1`, `basisG2`, `basisG3`.

## Formalization Notes

- In Eq. (3.2) (`scheme.tex`, line 23), the reset derivative jump is printed with a `+` sign as
  `∂_v p(V_R^-) = ∂_v p(V_R^+) + ∂_v p(V_F)`, whereas substituting `N = -a ∂_v p(V_F)` into
  Eq. (2.1) and the explicit cubic `g₃` in Appendix A.1 satisfy
  `∂_v p(V_R^-) = ∂_v p(V_R^+) - ∂_v p(V_F)` (`basisG3_jump_sign_discrepancy`).
-/

public section
noncomputable section

namespace Papers.arxiv_2305_00275

open Set Filter Topology Polynomial

/-! ### Private Piecewise-Polynomial Calculus Helpers -/

private def piecewisePoly (V_R : ℝ) (pL pR : ℝ[X]) (v : ℝ) : ℝ :=
  if v < V_R then pL.eval v else pR.eval v

private lemma piecewisePoly_of_lt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : v < V_R) :
    piecewisePoly V_R pL pR v = pL.eval v := by simp [piecewisePoly, hv]
private lemma piecewisePoly_of_ge {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : V_R ≤ v) :
    piecewisePoly V_R pL pR v = pR.eval v := by simp [piecewisePoly, not_lt.2 hv]

private lemma continuous_piecewisePoly {V_R : ℝ} {pL pR : ℝ[X]}
    (hcont : pL.eval V_R = pR.eval V_R) : Continuous (piecewisePoly V_R pL pR) := by
  have heq : piecewisePoly V_R pL pR = fun v ↦ if V_R ≤ v then pR.eval v else pL.eval v := by
    ext v; by_cases hv : v < V_R <;> simp [piecewisePoly, hv, le_of_not_gt, not_le_of_gt]
  rw [heq]; refine continuous_if_le continuous_const continuous_id pR.continuousOn
    pL.continuousOn fun v (hv : V_R = v) ↦ ?_
  rw [← hv, hcont]

private lemma hasDerivAt_piecewisePoly_of_lt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : v < V_R) :
    HasDerivAt (piecewisePoly V_R pL pR) (pL.derivative.eval v) v :=
  (pL.hasDerivAt v).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds hv] with w hw using piecewisePoly_of_lt pL pR hw)
private lemma hasDerivAt_piecewisePoly_of_gt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : V_R < v) :
    HasDerivAt (piecewisePoly V_R pL pR) (pR.derivative.eval v) v :=
  (pR.hasDerivAt v).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hv] with w hw using piecewisePoly_of_ge pL pR hw.le)

private lemma derivWithin_piecewisePoly_V_min {V_min V_R : ℝ} (hL : V_min < V_R) (pL pR : ℝ[X]) :
    derivWithin (piecewisePoly V_R pL pR) (Ici V_min) V_min = pL.derivative.eval V_min :=
  ((hasDerivAt_piecewisePoly_of_lt pL pR hL).hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_Ici V_min)
private lemma derivWithin_piecewisePoly_V_F {V_R V_F : ℝ} (hR : V_R < V_F) (pL pR : ℝ[X]) :
    derivWithin (piecewisePoly V_R pL pR) (Iic V_F) V_F = pR.derivative.eval V_F :=
  ((hasDerivAt_piecewisePoly_of_gt pL pR hR).hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_Iic V_F)
private lemma derivWithin_piecewisePoly_left_V_R {V_R : ℝ} {pL pR : ℝ[X]}
    (hcont : pL.eval V_R = pR.eval V_R) :
    derivWithin (piecewisePoly V_R pL pR) (Iio V_R) V_R = pL.derivative.eval V_R :=
  ((pL.hasDerivAt V_R).hasDerivWithinAt.congr (fun _ hw ↦ piecewisePoly_of_lt pL pR hw)
    (by simp [piecewisePoly, hcont])).derivWithin (uniqueDiffWithinAt_Iio V_R)
private lemma derivWithin_piecewisePoly_right_V_R (V_R : ℝ) (pL pR : ℝ[X]) :
    derivWithin (piecewisePoly V_R pL pR) (Ioi V_R) V_R = pR.derivative.eval V_R :=
  ((pR.hasDerivAt V_R).hasDerivWithinAt.congr (fun _ hw ↦ piecewisePoly_of_ge pL pR (le_of_lt hw))
    (piecewisePoly_of_ge pL pR le_rfl)).derivWithin (uniqueDiffWithinAt_Ioi V_R)

/-! ### Appendix A.1 Piecewise Cubics `g₁, g₂, g₃` and Boundary Space `W₁` -/

/-- First boundary basis function `g₁(v)` of `W₁` (Appendix A.1, `appendix.tex` lines 12–15). -/
def basisG1 (V_min V_R V_F v : ℝ) : ℝ :=
  if v < V_R then
    2 / (V_min - V_R) ^ 3 * v ^ 3 - 3 * (V_min + V_R) / (V_min - V_R) ^ 3 * v ^ 2 +
      6 * V_min * V_R / (V_min - V_R) ^ 3 * v - V_min ^ 2 * (3 * V_R - V_min) / (V_min - V_R) ^ 3
  else
    2 / (V_F - V_R) ^ 3 * v ^ 3 - 3 * (V_F + V_R) / (V_F - V_R) ^ 3 * v ^ 2 +
      6 * V_F * V_R / (V_F - V_R) ^ 3 * v - V_F ^ 2 * (3 * V_R - V_F) / (V_F - V_R) ^ 3

lemma basisG1_def (V_min V_R V_F v : ℝ) :
    basisG1 V_min V_R V_F v =
      if v < V_R then
        2 / (V_min - V_R) ^ 3 * v ^ 3 - 3 * (V_min + V_R) / (V_min - V_R) ^ 3 * v ^ 2 +
          6 * V_min * V_R / (V_min - V_R) ^ 3 * v -
          V_min ^ 2 * (3 * V_R - V_min) / (V_min - V_R) ^ 3
      else
        2 / (V_F - V_R) ^ 3 * v ^ 3 - 3 * (V_F + V_R) / (V_F - V_R) ^ 3 * v ^ 2 +
          6 * V_F * V_R / (V_F - V_R) ^ 3 * v -
          V_F ^ 2 * (3 * V_R - V_F) / (V_F - V_R) ^ 3 := by rfl

/-- Second boundary basis function `g₂(v)` of `W₁` (Appendix A.1, `appendix.tex` lines 16–19). -/
def basisG2 (V_min V_R V_F v : ℝ) : ℝ :=
  if v < V_R then
    1 / (V_min - V_R) ^ 2 * v ^ 3 - (2 * V_min + V_R) / (V_min - V_R) ^ 2 * v ^ 2 +
      V_min * (V_min + 2 * V_R) / (V_min - V_R) ^ 2 * v - V_min ^ 2 * V_R / (V_min - V_R) ^ 2
  else
    1 / (V_F - V_R) ^ 2 * v ^ 3 - (2 * V_F + V_R) / (V_F - V_R) ^ 2 * v ^ 2 +
      V_F * (V_F + 2 * V_R) / (V_F - V_R) ^ 2 * v - V_F ^ 2 * V_R / (V_F - V_R) ^ 2

lemma basisG2_def (V_min V_R V_F v : ℝ) :
    basisG2 V_min V_R V_F v =
      if v < V_R then
        1 / (V_min - V_R) ^ 2 * v ^ 3 - (2 * V_min + V_R) / (V_min - V_R) ^ 2 * v ^ 2 +
          V_min * (V_min + 2 * V_R) / (V_min - V_R) ^ 2 * v - V_min ^ 2 * V_R / (V_min - V_R) ^ 2
      else
        1 / (V_F - V_R) ^ 2 * v ^ 3 - (2 * V_F + V_R) / (V_F - V_R) ^ 2 * v ^ 2 +
          V_F * (V_F + 2 * V_R) / (V_F - V_R) ^ 2 * v - V_F ^ 2 * V_R / (V_F - V_R) ^ 2 := by rfl

/-- Third boundary basis function `g₃(v)` of `W₁` (Appendix A.1, `appendix.tex` lines 20–23). -/
def basisG3 (_V_min V_R V_F v : ℝ) : ℝ :=
  if v < V_R then 0
  else
    2 / (V_F - V_R) ^ 2 * v ^ 3 - 3 * (V_F + V_R) / (V_F - V_R) ^ 2 * v ^ 2 +
      ((V_F + V_R) ^ 2 + 2 * V_R * V_F) / (V_F - V_R) ^ 2 * v -
      V_F * V_R * (V_R + V_F) / (V_F - V_R) ^ 2

lemma basisG3_def (V_min V_R V_F v : ℝ) :
    basisG3 V_min V_R V_F v =
      if v < V_R then 0
      else
        2 / (V_F - V_R) ^ 2 * v ^ 3 - 3 * (V_F + V_R) / (V_F - V_R) ^ 2 * v ^ 2 +
          ((V_F + V_R) ^ 2 + 2 * V_R * V_F) / (V_F - V_R) ^ 2 * v -
          V_F * V_R * (V_R + V_F) / (V_F - V_R) ^ 2 := by rfl

/-- Cubic branch polynomial `(X - C V_end)² (2 X - C (3 V_R - V_end)) / (V_end - V_R)³` for `g₁`. -/
def basisG1BranchPoly (V_end V_R : ℝ) : ℝ[X] :=
  C (1 / (V_end - V_R) ^ 3) * ((X - C V_end) ^ 2 * (C 2 * X - C (3 * V_R - V_end)))

/-- Cubic branch polynomial `(X - C V_end)² (X - C V_R) / (V_end - V_R)²` for `g₂`. -/
def basisG2BranchPoly (V_end V_R : ℝ) : ℝ[X] :=
  C (1 / (V_end - V_R) ^ 2) * ((X - C V_end) ^ 2 * (X - C V_R))

/-- Right cubic branch polynomial for `g₃` on `[V_R, V_F]`. -/
def basisG3RightPoly (V_R V_F : ℝ) : ℝ[X] :=
  C (1 / (V_F - V_R) ^ 2) * ((X - C V_R) * (X - C V_F) * (C 2 * X - C (V_R + V_F)))

private lemma basisG1_eq_piecewisePoly (V_min V_R V_F : ℝ) :
    basisG1 V_min V_R V_F =
      piecewisePoly V_R (basisG1BranchPoly V_min V_R) (basisG1BranchPoly V_F V_R) := by
  ext v; simp only [basisG1, piecewisePoly, basisG1BranchPoly]; split_ifs <;> (simp; ring)
private lemma basisG2_eq_piecewisePoly (V_min V_R V_F : ℝ) :
    basisG2 V_min V_R V_F =
      piecewisePoly V_R (basisG2BranchPoly V_min V_R) (basisG2BranchPoly V_F V_R) := by
  ext v; simp only [basisG2, piecewisePoly, basisG2BranchPoly]; split_ifs <;> (simp; ring)
private lemma basisG3_eq_piecewisePoly (V_min V_R V_F : ℝ) :
    basisG3 V_min V_R V_F = piecewisePoly V_R 0 (basisG3RightPoly V_R V_F) := by
  ext v; simp only [basisG3, piecewisePoly, basisG3RightPoly]; split_ifs
  · simp
  · simp; ring

lemma basisG1_apply_eq_ite (V_min V_R V_F v : ℝ) :
    basisG1 V_min V_R V_F v =
      if v < V_R then (basisG1BranchPoly V_min V_R).eval v
      else (basisG1BranchPoly V_F V_R).eval v :=
  congr_fun (basisG1_eq_piecewisePoly V_min V_R V_F) v

lemma basisG2_apply_eq_ite (V_min V_R V_F v : ℝ) :
    basisG2 V_min V_R V_F v =
      if v < V_R then (basisG2BranchPoly V_min V_R).eval v
      else (basisG2BranchPoly V_F V_R).eval v :=
  congr_fun (basisG2_eq_piecewisePoly V_min V_R V_F) v

lemma basisG3_apply_eq_ite (V_min V_R V_F v : ℝ) :
    basisG3 V_min V_R V_F v =
      if v < V_R then 0 else (basisG3RightPoly V_R V_F).eval v := by
  have h := congr_fun (basisG3_eq_piecewisePoly V_min V_R V_F) v
  simpa [piecewisePoly] using h

/-- Branch polynomial agreement for `basisG1` on `(-∞, V_R)` and `[V_R, ∞)`. -/
theorem basisG1_eqOn_branchPoly (V_min V_R V_F : ℝ) :
    EqOn (basisG1 V_min V_R V_F) (fun v ↦ (basisG1BranchPoly V_min V_R).eval v) (Iio V_R) ∧
      EqOn (basisG1 V_min V_R V_F) (fun v ↦ (basisG1BranchPoly V_F V_R).eval v) (Ici V_R) :=
  basisG1_eq_piecewisePoly V_min V_R V_F ▸
    ⟨fun _ hv ↦ piecewisePoly_of_lt _ _ hv, fun _ hv ↦ piecewisePoly_of_ge _ _ hv⟩

/-- Branch polynomial agreement for `basisG2` on `(-∞, V_R)` and `[V_R, ∞)`. -/
theorem basisG2_eqOn_branchPoly (V_min V_R V_F : ℝ) :
    EqOn (basisG2 V_min V_R V_F) (fun v ↦ (basisG2BranchPoly V_min V_R).eval v) (Iio V_R) ∧
      EqOn (basisG2 V_min V_R V_F) (fun v ↦ (basisG2BranchPoly V_F V_R).eval v) (Ici V_R) :=
  basisG2_eq_piecewisePoly V_min V_R V_F ▸
    ⟨fun _ hv ↦ piecewisePoly_of_lt _ _ hv, fun _ hv ↦ piecewisePoly_of_ge _ _ hv⟩

/-- Branch polynomial agreement for `basisG3` on `(-∞, V_R)` and `[V_R, ∞)`. -/
theorem basisG3_eqOn_branchPoly (V_min V_R V_F : ℝ) :
    EqOn (basisG3 V_min V_R V_F) 0 (Iio V_R) ∧
      EqOn (basisG3 V_min V_R V_F) (fun v ↦ (basisG3RightPoly V_R V_F).eval v) (Ici V_R) :=
  ⟨fun _ (hv : _ < V_R) ↦ by simp [basisG3, hv],
    basisG3_eq_piecewisePoly V_min V_R V_F ▸ fun _ hv ↦ piecewisePoly_of_ge _ _ hv⟩

@[simp] lemma basisG1BranchPoly_eval_self (V_end V_R : ℝ) :
    (basisG1BranchPoly V_end V_R).eval V_end = 0 := by simp [basisG1BranchPoly]
lemma basisG1BranchPoly_eval_reset {V_end V_R : ℝ} (h : V_end ≠ V_R) :
    (basisG1BranchPoly V_end V_R).eval V_R = 1 := by
  simp [basisG1BranchPoly]; field_simp [sub_ne_zero.2 h]; ring
@[simp] lemma basisG1BranchPoly_deriv_eval_self (V_end V_R : ℝ) :
    (basisG1BranchPoly V_end V_R).derivative.eval V_end = 0 := by
  simp [basisG1BranchPoly, sq, derivative_mul]
@[simp] lemma basisG1BranchPoly_deriv_eval_reset (V_end V_R : ℝ) :
    (basisG1BranchPoly V_end V_R).derivative.eval V_R = 0 := by
  simp only [basisG1BranchPoly, sq, derivative_mul, derivative_sub, derivative_X, derivative_C,
    sub_zero, zero_mul, one_mul, mul_one, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_zero]
  ring

@[simp] lemma basisG2BranchPoly_eval_self (V_end V_R : ℝ) :
    (basisG2BranchPoly V_end V_R).eval V_end = 0 := by simp [basisG2BranchPoly]
@[simp] lemma basisG2BranchPoly_eval_reset (V_end V_R : ℝ) :
    (basisG2BranchPoly V_end V_R).eval V_R = 0 := by simp [basisG2BranchPoly]
@[simp] lemma basisG2BranchPoly_deriv_eval_self (V_end V_R : ℝ) :
    (basisG2BranchPoly V_end V_R).derivative.eval V_end = 0 := by
  simp [basisG2BranchPoly, sq, derivative_mul]
lemma basisG2BranchPoly_deriv_eval_reset {V_end V_R : ℝ} (h : V_end ≠ V_R) :
    (basisG2BranchPoly V_end V_R).derivative.eval V_R = 1 := by
  simp only [basisG2BranchPoly, sq, derivative_mul, derivative_sub, derivative_X, derivative_C,
    sub_zero, zero_mul, one_mul, mul_one, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_zero]
  field_simp [sub_ne_zero.2 h]; ring

@[simp] lemma basisG3RightPoly_eval_left (V_R V_F : ℝ) :
    (basisG3RightPoly V_R V_F).eval V_R = 0 := by simp [basisG3RightPoly]
@[simp] lemma basisG3RightPoly_eval_right (V_R V_F : ℝ) :
    (basisG3RightPoly V_R V_F).eval V_F = 0 := by simp [basisG3RightPoly]
lemma basisG3RightPoly_deriv_eval {V_R V_F : ℝ} (hR : V_R < V_F) :
    (basisG3RightPoly V_R V_F).derivative.eval V_R = 1 ∧
      (basisG3RightPoly V_R V_F).derivative.eval V_F = 1 := by
  constructor <;>
    (simp [basisG3RightPoly, derivative_mul]; field_simp [sub_ne_zero.2 hR.ne']; ring)

/-- Continuity of `basisG1` on `ℝ` when `V_min < V_R < V_F`. -/
theorem continuous_basisG1 {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) :
    Continuous (basisG1 V_min V_R V_F) :=
  basisG1_eq_piecewisePoly V_min V_R V_F ▸ continuous_piecewisePoly
    ((basisG1BranchPoly_eval_reset hL.ne).trans (basisG1BranchPoly_eval_reset hR.ne').symm)

/-- Continuity of `basisG2` on `ℝ`. -/
theorem continuous_basisG2 (V_min V_R V_F : ℝ) : Continuous (basisG2 V_min V_R V_F) :=
  basisG2_eq_piecewisePoly V_min V_R V_F ▸ continuous_piecewisePoly (by simp)

/-- Continuity of `basisG3` on `ℝ`. -/
theorem continuous_basisG3 (V_min V_R V_F : ℝ) : Continuous (basisG3 V_min V_R V_F) :=
  basisG3_eq_piecewisePoly V_min V_R V_F ▸ continuous_piecewisePoly (by simp)

@[simp] theorem basisG1_apply_V_min {V_min V_R V_F : ℝ} (hL : V_min < V_R) :
    basisG1 V_min V_R V_F V_min = 0 := by
  rw [basisG1_eq_piecewisePoly, piecewisePoly_of_lt _ _ hL]; simp
@[simp] theorem basisG1_apply_V_R {V_min V_R V_F : ℝ} (hR : V_R < V_F) :
    basisG1 V_min V_R V_F V_R = 1 := by
  rw [basisG1_eq_piecewisePoly, piecewisePoly_of_ge _ _ le_rfl, basisG1BranchPoly_eval_reset hR.ne']
@[simp] theorem basisG1_apply_V_F {V_min V_R V_F : ℝ} (hR : V_R < V_F) :
    basisG1 V_min V_R V_F V_F = 0 := by
  rw [basisG1_eq_piecewisePoly, piecewisePoly_of_ge _ _ hR.le]; simp
@[simp] theorem basisG2_apply_V_min {V_min V_R V_F : ℝ} (hL : V_min < V_R) :
    basisG2 V_min V_R V_F V_min = 0 := by
  rw [basisG2_eq_piecewisePoly, piecewisePoly_of_lt _ _ hL]; simp
@[simp] theorem basisG2_apply_V_R (V_min V_R V_F : ℝ) : basisG2 V_min V_R V_F V_R = 0 := by
  rw [basisG2_eq_piecewisePoly, piecewisePoly_of_ge _ _ le_rfl]; simp
@[simp] theorem basisG2_apply_V_F {V_min V_R V_F : ℝ} (hR : V_R < V_F) :
    basisG2 V_min V_R V_F V_F = 0 := by
  rw [basisG2_eq_piecewisePoly, piecewisePoly_of_ge _ _ hR.le]; simp
@[simp] theorem basisG3_apply_V_min {V_min V_R V_F : ℝ} (hL : V_min < V_R) :
    basisG3 V_min V_R V_F V_min = 0 := by simp [basisG3_def, hL]
@[simp] theorem basisG3_apply_V_R (V_min V_R V_F : ℝ) : basisG3 V_min V_R V_F V_R = 0 := by
  rw [basisG3_eq_piecewisePoly, piecewisePoly_of_ge _ _ le_rfl]; simp
@[simp] theorem basisG3_apply_V_F {V_min V_R V_F : ℝ} (hR : V_R < V_F) :
    basisG3 V_min V_R V_F V_F = 0 := by
  rw [basisG3_eq_piecewisePoly, piecewisePoly_of_ge _ _ hR.le]; simp

/-- One-sided derivatives of `g₁` at `V_min`, `V_R^-`, `V_R^+`, and `V_F^-` (Eq. (3.5)). -/
theorem derivWithin_basisG1 {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) :
    derivWithin (basisG1 V_min V_R V_F) (Ici V_min) V_min = 0 ∧
      derivWithin (basisG1 V_min V_R V_F) (Iio V_R) V_R = 0 ∧
      derivWithin (basisG1 V_min V_R V_F) (Ioi V_R) V_R = 0 ∧
      derivWithin (basisG1 V_min V_R V_F) (Iic V_F) V_F = 0 :=
  ⟨by rw [basisG1_eq_piecewisePoly, derivWithin_piecewisePoly_V_min hL]; simp,
   by rw [basisG1_eq_piecewisePoly, derivWithin_piecewisePoly_left_V_R
        ((basisG1BranchPoly_eval_reset hL.ne).trans (basisG1BranchPoly_eval_reset hR.ne').symm)]
      simp,
   by rw [basisG1_eq_piecewisePoly, derivWithin_piecewisePoly_right_V_R]; simp,
   by rw [basisG1_eq_piecewisePoly, derivWithin_piecewisePoly_V_F hR]; simp⟩

/-- One-sided derivatives of `g₂` at `V_min`, `V_R^-`, `V_R^+`, and `V_F^-` (Eq. (3.6)). -/
theorem derivWithin_basisG2 {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) :
    derivWithin (basisG2 V_min V_R V_F) (Ici V_min) V_min = 0 ∧
      derivWithin (basisG2 V_min V_R V_F) (Iio V_R) V_R = 1 ∧
      derivWithin (basisG2 V_min V_R V_F) (Ioi V_R) V_R = 1 ∧
      derivWithin (basisG2 V_min V_R V_F) (Iic V_F) V_F = 0 :=
  ⟨by rw [basisG2_eq_piecewisePoly, derivWithin_piecewisePoly_V_min hL]; simp,
   by rw [basisG2_eq_piecewisePoly, derivWithin_piecewisePoly_left_V_R (by simp),
        basisG2BranchPoly_deriv_eval_reset hL.ne],
   by rw [basisG2_eq_piecewisePoly, derivWithin_piecewisePoly_right_V_R,
        basisG2BranchPoly_deriv_eval_reset hR.ne'],
   by rw [basisG2_eq_piecewisePoly, derivWithin_piecewisePoly_V_F hR]; simp⟩

/-- One-sided derivatives of `g₃` at `V_min`, `V_R^-`, `V_R^+`, and `V_F^-` (Eqs. (3.7)–(3.8)). -/
theorem derivWithin_basisG3 {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) :
    derivWithin (basisG3 V_min V_R V_F) (Ici V_min) V_min = 0 ∧
      derivWithin (basisG3 V_min V_R V_F) (Iio V_R) V_R = 0 ∧
      derivWithin (basisG3 V_min V_R V_F) (Ioi V_R) V_R = 1 ∧
      derivWithin (basisG3 V_min V_R V_F) (Iic V_F) V_F = 1 :=
  ⟨by rw [basisG3_eq_piecewisePoly, derivWithin_piecewisePoly_V_min hL]; simp,
   by rw [basisG3_eq_piecewisePoly, derivWithin_piecewisePoly_left_V_R (by simp)]; simp,
   by rw [basisG3_eq_piecewisePoly, derivWithin_piecewisePoly_right_V_R,
        (basisG3RightPoly_deriv_eval hR).1],
   by rw [basisG3_eq_piecewisePoly, derivWithin_piecewisePoly_V_F hR,
        (basisG3RightPoly_deriv_eval hR).2]⟩

/-- Sign-discrepancy verification for Eq. (3.2) (`scheme.tex` line 23): `∂_v g₃(V_R^-) = 0` whereas
`∂_v g₃(V_R^+) + ∂_v g₃(V_F^-) = 2 ≠ 0`, confirming the `-` sign in the reset-jump condition. -/
theorem basisG3_jump_sign_discrepancy {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) :
    derivWithin (basisG3 V_min V_R V_F) (Iio V_R) V_R ≠
      derivWithin (basisG3 V_min V_R V_F) (Ioi V_R) V_R +
        derivWithin (basisG3 V_min V_R V_F) (Iic V_F) V_F := by
  have hd := derivWithin_basisG3 hL hR; rw [hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num

/-- Expansion `p₃(v) = lam₁ g₁(v) + lam₂ g₂(v) + lam₃ g₃(v)` in `W₁` (Eq. (3.9)). -/
def w1Expansion (V_min V_R V_F lam₁ lam₂ lam₃ v : ℝ) : ℝ :=
  lam₁ * basisG1 V_min V_R V_F v + lam₂ * basisG2 V_min V_R V_F v + lam₃ * basisG3 V_min V_R V_F v

lemma w1Expansion_def (V_min V_R V_F lam₁ lam₂ lam₃ v : ℝ) :
    w1Expansion V_min V_R V_F lam₁ lam₂ lam₃ v =
      lam₁ * basisG1 V_min V_R V_F v + lam₂ * basisG2 V_min V_R V_F v +
        lam₃ * basisG3 V_min V_R V_F v := by rfl

/-- Three-dimensional boundary subspace `W₁ = span{g₁, g₂, g₃}` (`scheme.tex` line 52). -/
def w1Subspace (V_min V_R V_F : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    (Set.range ![basisG1 V_min V_R V_F, basisG2 V_min V_R V_F, basisG3 V_min V_R V_F])

lemma w1Subspace_def (V_min V_R V_F : ℝ) :
    w1Subspace V_min V_R V_F =
      Submodule.span ℝ
        (Set.range ![basisG1 V_min V_R V_F, basisG2 V_min V_R V_F, basisG3 V_min V_R V_F]) := by rfl

/-! ### Homogeneous Polynomial Spaces `X_{(a,b)}` and `X_{N(a,b)}` -/

/-- Homogeneous boundary polynomial space `X_{(a,b)}` (Eq. (3.11)). -/
def homogPolySubmodule (a b : ℝ) : Submodule ℝ ℝ[X] where
  carrier := {p : ℝ[X] |
    p.eval a = 0 ∧ p.eval b = 0 ∧ p.derivative.eval a = 0 ∧ p.derivative.eval b = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
    simp [derivative_add, h1, h2, h3, h4, g1, g2, g3, g4]
  smul_mem' := by rintro c p ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]

@[simp] lemma mem_homogPolySubmodule_iff {a b : ℝ} {p : ℝ[X]} :
    p ∈ homogPolySubmodule a b ↔
      p.eval a = 0 ∧ p.eval b = 0 ∧ p.derivative.eval a = 0 ∧ p.derivative.eval b = 0 := Iff.rfl

/-- Truncated homogeneous polynomial space `X_{N(a,b)} = P_{N+3} ∩ X_{(a,b)}` (Eq. (3.23)). -/
def truncHomogPolySubmodule (N : ℕ) (a b : ℝ) : Submodule ℝ ℝ[X] :=
  Polynomial.degreeLE ℝ (N + 3) ⊓ homogPolySubmodule a b

lemma truncHomogPolySubmodule_def (N : ℕ) (a b : ℝ) :
    truncHomogPolySubmodule N a b = Polynomial.degreeLE ℝ (N + 3) ⊓ homogPolySubmodule a b := by rfl

@[simp] lemma mem_truncHomogPolySubmodule_iff {N : ℕ} {a b : ℝ} {p : ℝ[X]} :
    p ∈ truncHomogPolySubmodule N a b ↔
      p ∈ Polynomial.degreeLE ℝ (N + 3) ∧ p ∈ homogPolySubmodule a b := Iff.rfl

private def boundaryQuartic (a b : ℝ) : ℝ[X] := (X - C a) ^ 2 * (X - C b) ^ 2
private lemma monic_boundaryQuartic (a b : ℝ) : (boundaryQuartic a b).Monic :=
  ((monic_X_sub_C a).pow 2).mul ((monic_X_sub_C b).pow 2)
private lemma natDegree_boundaryQuartic (a b : ℝ) : (boundaryQuartic a b).natDegree = 4 := by
  rw [boundaryQuartic, ((monic_X_sub_C a).pow 2).natDegree_mul ((monic_X_sub_C b).pow 2),
    natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]

/-- Quartic divisibility characterization of `homogPolySubmodule a b` when `a < b`. -/
theorem mem_homogPolySubmodule_iff_quartic_dvd {a b : ℝ} (hab : a < b) {p : ℝ[X]} :
    p ∈ homogPolySubmodule a b ↔ (X - C a) ^ 2 * (X - C b) ^ 2 ∣ p := by
  constructor
  · rintro ⟨hpa, hpb, hpda, hpdb⟩
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hpa
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 (by simpa [derivative_mul] using hpda : q.eval a = 0)
    have hne : (b - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hab.ne')
    obtain ⟨s, rfl⟩ := dvd_iff_isRoot.2 ((mul_eq_zero.1
      (by simpa [sq, mul_assoc] using hpb : (b - a) ^ 2 * r.eval b = 0)).resolve_left hne)
    obtain ⟨t, rfl⟩ := dvd_iff_isRoot.2 ((mul_eq_zero.1
      (by simpa [sq, derivative_mul, mul_assoc] using hpdb :
        (b - a) ^ 2 * s.eval b = 0)).resolve_left hne)
    exact ⟨t, by ring⟩
  · rintro ⟨t, rfl⟩; simp [sq, derivative_mul, mul_assoc]

/-- Every nonzero polynomial in `homogPolySubmodule a b` (`a < b`) has degree at least `4`. -/
theorem four_le_natDegree_of_mem_homogPolySubmodule {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (hp : p ∈ homogPolySubmodule a b) (hp0 : p ≠ 0) : 4 ≤ p.natDegree := by
  obtain ⟨t, rfl⟩ := (mem_homogPolySubmodule_iff_quartic_dvd hab).1 hp
  change 4 ≤ (boundaryQuartic a b * t).natDegree
  rw [natDegree_mul (monic_boundaryQuartic a b).ne_zero (right_ne_zero_of_mul hp0),
    natDegree_boundaryQuartic]; omega

/-- At truncation order `N = 0`, `truncHomogPolySubmodule 0 a b` is trivial when `a < b`. -/
theorem truncHomogPolySubmodule_zero {a b : ℝ} (hab : a < b) :
    truncHomogPolySubmodule 0 a b = ⊥ := by
  rw [eq_bot_iff]; rintro p ⟨hdeg, hhom⟩; by_contra hp0
  have hle : p.natDegree ≤ 3 := natDegree_le_of_degree_le (by simpa using mem_degreeLE.1 hdeg)
  have hge := four_le_natDegree_of_mem_homogPolySubmodule hab hhom hp0; omega

private lemma mul_boundaryQuartic_mem_trunc_iff {a b : ℝ} (hab : a < b) (N : ℕ) (t : ℝ[X]) :
    boundaryQuartic a b * t ∈ truncHomogPolySubmodule N a b ↔ t ∈ Polynomial.degreeLT ℝ N := by
  have hhom : boundaryQuartic a b * t ∈ homogPolySubmodule a b :=
    (mem_homogPolySubmodule_iff_quartic_dvd hab).2 ⟨t, rfl⟩
  rw [mem_truncHomogPolySubmodule_iff, and_iff_left hhom, mem_degreeLE, mem_degreeLT]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hq0 : boundaryQuartic a b ≠ 0 := (monic_boundaryQuartic a b).ne_zero
    rw [degree_eq_natDegree (mul_ne_zero hq0 ht0), degree_eq_natDegree ht0,
      natDegree_mul hq0 ht0, natDegree_boundaryQuartic]; norm_cast; omega

/-- Linear isomorphism `degreeLT ℝ N ≃ₗ[ℝ] truncHomogPolySubmodule N a b`. -/
def truncHomogPolyEquivDegreeLT {a b : ℝ} (hab : a < b) (N : ℕ) :
    Polynomial.degreeLT ℝ N ≃ₗ[ℝ] truncHomogPolySubmodule N a b :=
  LinearEquiv.ofBijective
    ({ toFun := fun q ↦
         ⟨boundaryQuartic a b * q.1, (mul_boundaryQuartic_mem_trunc_iff hab N q.1).2 q.2⟩
       map_add' := fun p q ↦ Subtype.ext (mul_add _ p.1 q.1)
       map_smul' := fun c p ↦ Subtype.ext (by simp [Algebra.smul_def, mul_left_comm]) } :
      Polynomial.degreeLT ℝ N →ₗ[ℝ] truncHomogPolySubmodule N a b)
    ⟨fun _ _ h ↦ Subtype.ext
        (mul_left_cancel₀ (monic_boundaryQuartic a b).ne_zero (congr_arg Subtype.val h)),
      fun ⟨_, hp⟩ ↦ by
        obtain ⟨t, rfl⟩ := (mem_homogPolySubmodule_iff_quartic_dvd hab).1 hp.2
        exact ⟨⟨t, (mul_boundaryQuartic_mem_trunc_iff hab N t).1 hp⟩, rfl⟩⟩

/-- Dimension `dim X_{N(a,b)} = N` when `a < b` (`scheme.tex` line 246). -/
theorem finrank_truncHomogPolySubmodule {a b : ℝ} (hab : a < b) (N : ℕ) :
    Module.finrank ℝ (truncHomogPolySubmodule N a b) = N := by
  rw [← (truncHomogPolyEquivDegreeLT hab N).finrank_eq,
    (Polynomial.degreeLTEquiv ℝ N).finrank_eq, Module.finrank_fin_fun]

/-! ### Shen's Compact Legendre Basis `ĥ_k` -/

/-- Endpoint derivative evaluation `L_n'(1) = n(n + 1) / 2` of the Legendre polynomial. -/
theorem legendre_derivative_eval_one (n : ℕ) :
    (Polynomial.legendre n).derivative.eval 1 = (n : ℝ) * (n + 1) / 2 := by
  have h := congr_arg (Polynomial.eval 1) (Polynomial.legendre_ode n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X, eval_zero,
    Polynomial.legendre_eval_one] at h; linarith

/-- Endpoint derivative evaluation `L_n'(-1) = (-1)^{n+1} n(n + 1) / 2`. -/
theorem legendre_derivative_eval_neg_one (n : ℕ) :
    (Polynomial.legendre n).derivative.eval (-1) =
      (-1 : ℝ) ^ (n + 1) * ((n : ℝ) * (n + 1) / 2) := by
  have h := congr_arg (Polynomial.eval 1) (Polynomial.iterate_derivative_legendre_comp_neg n 1)
  simpa [Function.iterate_one, eval_comp, legendre_derivative_eval_one] using h

/-- Shen's compact Legendre polynomial on `[-1, 1]` (`scheme.tex` lines 151–160). -/
def shenRefPoly (k : ℕ) : ℝ[X] :=
  Polynomial.legendre k -
    C ((4 * (k : ℝ) + 10) / (2 * (k : ℝ) + 7)) * Polynomial.legendre (k + 2) +
    C ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 7)) * Polynomial.legendre (k + 4)

lemma shenRefPoly_def (k : ℕ) :
    shenRefPoly k =
      Polynomial.legendre k -
        C ((4 * (k : ℝ) + 10) / (2 * (k : ℝ) + 7)) * Polynomial.legendre (k + 2) +
        C ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 7)) * Polynomial.legendre (k + 4) := by rfl

/-- Homogeneous boundary membership `shenRefPoly k ∈ X_{(-1, 1)}`. -/
theorem shenRefPoly_mem_homogPolySubmodule (k : ℕ) :
    shenRefPoly k ∈ homogPolySubmodule (-1) 1 := by
  have hden : (2 * (k : ℝ) + 7) ≠ 0 := by positivity
  rw [mem_homogPolySubmodule_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [shenRefPoly, eval_add, eval_sub, eval_mul, eval_C, Polynomial.legendre_eval_neg_one,
      pow_add]; field_simp [hden]; ring
  · simp only [shenRefPoly, eval_add, eval_sub, eval_mul, eval_C, Polynomial.legendre_eval_one]
    field_simp [hden]; ring
  · simp [shenRefPoly, derivative_add, derivative_sub, legendre_derivative_eval_neg_one, pow_add]
    field_simp [hden]; ring
  · simp [shenRefPoly, derivative_add, derivative_sub, legendre_derivative_eval_one]
    field_simp [hden]; ring

@[simp] theorem natDegree_shenRefPoly (k : ℕ) : (shenRefPoly k).natDegree = k + 4 := by
  rw [shenRefPoly_def]
  have htop : (C ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 7)) * Polynomial.legendre (k + 4)).natDegree =
      k + 4 := by rw [natDegree_C_mul (by positivity), Polynomial.natDegree_legendre]
  have hlow : (Polynomial.legendre k -
      C ((4 * (k : ℝ) + 10) / (2 * (k : ℝ) + 7)) * Polynomial.legendre (k + 2)).natDegree ≤
      k + 2 := (natDegree_sub_le _ _).trans (max_le
    (by rw [Polynomial.natDegree_legendre]; omega)
    ((natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_legendre])))
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega), htop]

private def affineScalePoly (a b : ℝ) : ℝ[X] := C (2 / (b - a)) * X - C ((a + b) / (b - a))
private lemma affineScalePoly_eval_endpoints {a b : ℝ} (hab : a < b) :
    (affineScalePoly a b).eval a = -1 ∧ (affineScalePoly a b).eval b = 1 := by
  constructor <;> (simp [affineScalePoly]; field_simp [sub_ne_zero.2 hab.ne']; ring)

/-- Scaled Legendre polynomial `𝓗_k(v)` on `[a, b]` (`scheme.tex` line 155). -/
def scaledLegendre (a b : ℝ) (k : ℕ) : ℝ[X] := (Polynomial.legendre k).comp (affineScalePoly a b)

/-- Pointwise evaluation formula for `scaledLegendre a b k` when `a < b`. -/
theorem scaledLegendre_eval {a b : ℝ} (hab : a < b) (k : ℕ) (v : ℝ) :
    (scaledLegendre a b k).eval v =
      (Polynomial.legendre k).eval ((v - (a + b) / 2) / ((b - a) / 2)) := by
  rw [scaledLegendre, eval_comp]; congr 1
  simp [affineScalePoly]; field_simp [sub_ne_zero.2 hab.ne']

/-- Shen's compact Legendre basis polynomial `ĥ_k` on `[a, b]` (`scheme.tex` lines 151–160). -/
def shenIntervalPoly (a b : ℝ) (k : ℕ) : ℝ[X] :=
  scaledLegendre a b k + C 0 * scaledLegendre a b (k + 1) +
    C (-(4 * (k : ℝ) + 10) / (2 * (k : ℝ) + 7)) * scaledLegendre a b (k + 2) +
    C 0 * scaledLegendre a b (k + 3) +
    C ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 7)) * scaledLegendre a b (k + 4)

lemma shenIntervalPoly_def (a b : ℝ) (k : ℕ) :
    shenIntervalPoly a b k =
      scaledLegendre a b k + C 0 * scaledLegendre a b (k + 1) +
        C (-(4 * (k : ℝ) + 10) / (2 * (k : ℝ) + 7)) * scaledLegendre a b (k + 2) +
        C 0 * scaledLegendre a b (k + 3) +
        C ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 7)) * scaledLegendre a b (k + 4) := by rfl

private lemma shenIntervalPoly_eq_comp (a b : ℝ) (k : ℕ) :
    shenIntervalPoly a b k = (shenRefPoly k).comp (affineScalePoly a b) := by
  simp only [shenIntervalPoly, shenRefPoly, scaledLegendre, neg_div, map_zero, C_neg, zero_mul,
    add_zero, neg_mul, sub_comp, add_comp, mul_comp, C_comp]; ring

/-- Homogeneous boundary membership `shenIntervalPoly a b k ∈ X_{(a,b)}` when `a < b`. -/
theorem shenIntervalPoly_mem_homogPolySubmodule {a b : ℝ} (hab : a < b) (k : ℕ) :
    shenIntervalPoly a b k ∈ homogPolySubmodule a b := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_homogPolySubmodule_iff.1 (shenRefPoly_mem_homogPolySubmodule k)
  obtain ⟨ha, hb⟩ := affineScalePoly_eval_endpoints hab
  rw [shenIntervalPoly_eq_comp, mem_homogPolySubmodule_iff]
  exact ⟨by rw [eval_comp, ha, h1], by rw [eval_comp, hb, h2],
    by simp [derivative_comp, ha, h3], by simp [derivative_comp, hb, h4]⟩

@[simp] theorem natDegree_shenIntervalPoly {a b : ℝ} (hab : a < b) (k : ℕ) :
    (shenIntervalPoly a b k).natDegree = k + 4 := by
  rw [shenIntervalPoly_eq_comp, natDegree_comp, natDegree_shenRefPoly, affineScalePoly,
    natDegree_sub_C, natDegree_C_mul_X _ (div_ne_zero two_ne_zero (sub_ne_zero.2 hab.ne')), mul_one]

/-- Truncated membership `shenIntervalPoly a b k ∈ X_{N(a,b)}` for `k < N` (`a < b`). -/
theorem shenIntervalPoly_mem_truncHomogPolySubmodule {a b : ℝ} (hab : a < b) {N k : ℕ}
    (hk : k < N) : shenIntervalPoly a b k ∈ truncHomogPolySubmodule N a b := by
  refine ⟨mem_degreeLE.2 ?_, shenIntervalPoly_mem_homogPolySubmodule hab k⟩
  rw [show ((N : WithBot ℕ) + 3) = ((N + 3 : ℕ) : WithBot ℕ) by norm_cast]
  exact degree_le_of_natDegree_le (by rw [natDegree_shenIntervalPoly hab]; omega)

private lemma shenIntervalPoly_ne_zero {a b : ℝ} (hab : a < b) (k : ℕ) :
    shenIntervalPoly a b k ≠ 0 := fun h ↦ by
  have hd := natDegree_shenIntervalPoly hab k; rw [h, natDegree_zero] at hd; omega

/-- Linear independence over `ℝ` of the full sequence `shenIntervalPoly a b` (`a < b`). -/
theorem linearIndependent_shenIntervalPoly_nat {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ (shenIntervalPoly a b) := by
  rw [linearIndependent_iff']; intro s g hsum i hi; by_contra hgi
  have hdeg : ∀ j, g j • shenIntervalPoly a b j ≠ 0 →
      (g j • shenIntervalPoly a b j).degree = (j + 4 : ℕ) := fun j hj ↦ by
    rw [Algebra.smul_def, algebraMap_eq, degree_C_mul (fun h0 ↦ hj (by simp [h0])),
      degree_eq_natDegree (shenIntervalPoly_ne_zero hab j), natDegree_shenIntervalPoly hab]
  have hdisj : Set.Pairwise {j | j ∈ s ∧ g j • shenIntervalPoly a b j ≠ 0}
      (Function.onFun Ne (degree ∘ fun j ↦ g j • shenIntervalPoly a b j)) := by
    rintro j₁ ⟨_, hj₁⟩ j₂ ⟨_, hj₂⟩ hne
    change (g j₁ • shenIntervalPoly a b j₁).degree ≠ (g j₂ • shenIntervalPoly a b j₂).degree
    rw [hdeg j₁ hj₁, hdeg j₂ hj₂]; exact fun h ↦ hne (by norm_cast at h; omega)
  have hsup : s.sup (fun j ↦ (g j • shenIntervalPoly a b j).degree) = ⊥ := by
    rw [← Polynomial.degree_sum_eq_of_disjoint _ s hdisj, hsum, degree_zero]
  have hle : (g i • shenIntervalPoly a b i).degree ≤ ⊥ :=
    hsup ▸ Finset.le_sup (f := fun j ↦ (g j • shenIntervalPoly a b j).degree) hi
  rw [hdeg i (smul_ne_zero hgi (shenIntervalPoly_ne_zero hab i))] at hle
  exact not_lt_of_ge hle (WithBot.bot_lt_coe _)

/-- Linear independence of `{ĥ_0, ..., ĥ_{N-1}}` when `a < b`. -/
theorem linearIndependent_shenIntervalPoly {a b : ℝ} (hab : a < b) (N : ℕ) :
    LinearIndependent ℝ (fun k : Fin N ↦ shenIntervalPoly a b k) :=
  (linearIndependent_shenIntervalPoly_nat hab).comp Fin.val Fin.val_injective

/-- Shen's compact Legendre basis of `truncHomogPolySubmodule N a b` (`X_{N(a,b)}`). -/
def shenBasis {a b : ℝ} (hab : a < b) (N : ℕ) :
    Module.Basis (Fin N) ℝ (truncHomogPolySubmodule N a b) := by
  have : FiniteDimensional ℝ (truncHomogPolySubmodule N a b) :=
    Module.Finite.equiv
      ((Polynomial.degreeLTEquiv ℝ N).symm.trans (truncHomogPolyEquivDegreeLT hab N))
  have hli : LinearIndependent ℝ (fun k : Fin N ↦
      (⟨shenIntervalPoly a b k, shenIntervalPoly_mem_truncHomogPolySubmodule hab k.isLt⟩ :
        truncHomogPolySubmodule N a b)) :=
    LinearIndependent.of_comp (truncHomogPolySubmodule N a b).subtype
      (linearIndependent_shenIntervalPoly hab N)
  exact basisOfLinearIndependentOfCardEqFinrank' _ hli
    (by rw [Fintype.card_fin, finrank_truncHomogPolySubmodule hab])

@[simp] lemma coe_shenBasis_apply {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin N) :
    ((shenBasis hab N k : truncHomogPolySubmodule N a b) : ℝ[X]) = shenIntervalPoly a b k := by
  simp [shenBasis]

/-- Span identity `span{ĥ_0, ..., ĥ_{N-1}} = X_{N(a,b)}` when `a < b`. -/
theorem span_shenIntervalPoly_eq_truncHomogPolySubmodule {a b : ℝ} (hab : a < b) (N : ℕ) :
    Submodule.span ℝ (Set.range (fun k : Fin N ↦ shenIntervalPoly a b k)) =
      truncHomogPolySubmodule N a b := by
  have himg := congr_arg (Submodule.map (truncHomogPolySubmodule N a b).subtype)
    (shenBasis hab N).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at himg
  simpa [← Set.range_comp, Function.comp_def] using himg

end Papers.arxiv_2305_00275

end
